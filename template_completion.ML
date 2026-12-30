(*  Title:      template_completion.ML

The completion at theory level: a rule declared on a theory, a change of its table of dest rules,
and what is met first where theories are merged reach the facts that the theory has handed over
before.
*)

signature TEMPLATE_COMPLETION =
sig
  (*at a rule that is declared; NONE: nothing is due*)
  val complete: Template_Store.rule -> theory -> theory option
  (*at a dest rule that is declared or deleted*)
  val complete_dest: thm -> theory -> theory option
  val complete_at_begin: theory -> theory option
end;

structure Template_Completion: TEMPLATE_COMPLETION =
struct

(** what is due **)

(* a change of the table of dest rules *)

(*with each theory the dest rules that its table lacks or lacked: the arguments in its record whose
  taking apart uses one of them, or reaches the dest limit.  What is settled at a part stays
  settled*)
fun changed_arguments block dest_rules context =
  let
    fun add_changed (former, rules) =
      let
        val context' = fold Template_Store.add_dest_rule rules context;
        val is_used = exists (member Thm.eq_thm_prop rules o #1) o #1;
        fun is_changed th =
          exists is_used (Template_Store.opened_parts context' (Thm.transfer'' context' th))
            handle Template_Store.DEST_LIMIT _ => true;
        val {walk = {reached, ...}, ...} = Template_Record.record_in block former;
      in reached |> Termtab.fold (fn (key, (th, _)) => is_changed th ? Termtab.insert_set key) end;
  in Termtab.build (fold add_changed dest_rules) end;


(* the facts *)

fun form_of context key =
  (case Forward_Walk.lookup_fact context key of
    SOME {by_hand = true, ...} => Forward_Walk.By_Hand
  | _ => Forward_Walk.Automatic);

fun is_saturated key ({walk = {facts, ...}, ...}: Template_Record.record) =
  is_some (Option.mapPartial #saturated (Termtab.lookup facts key));

(*the arguments that can be due: those whose parts have changed; by the index those that one of the
  rules may fit; and where an instance of one of the rules handed on something, those below a
  saturated fact.  Another record is asked only where a fact of this one was handed over there too:
  else its arguments belong to none*)
fun asked_arguments {only, changed} (record, others: Template_Record.record list) =
  let
    fun has_fact_of_record ({walk = {facts, ...}, ...}: Template_Record.record) =
      exists (Termtab.defined facts) (Template_Record.top_arguments record);
    val records = record :: others;
    val asked_records = record :: filter has_fact_of_record others;

    fun has_handed_on ({step = {given, ...}, ...}: Template_Record.record) =
      only |> exists (fn {key, ...}: Template_Store.rule =>
        (case Forward_Walk.Rule_Keys.lookup given key of
          SOME hands => Termtab.exists (not o null o #2) hands
        | NONE => false));

    fun fitting record =
      fold (fold Termtab.insert_set o Template_Record.retrieve_arguments record o
        Template_Store.trigger_concl) only;
    fun below_saturated ({walk = {reached, ...}, ...}: Template_Record.record) =
      reached |> Termtab.fold (fn (key, (_, roots)) =>
        Termtab.exists (fn (root, ()) => exists (is_saturated root) records) roots ?
          Termtab.insert_set key);
  in
    changed
    |> fold fitting asked_records
    |> exists has_handed_on records ? fold below_saturated asked_records
  end;

(*an argument is due where its parts have changed or one of the rules has not met it, and at a
  saturated fact also where the instance of such a rule handed on an argument that the walk of
  that fact has not reached, be it through nodes of other packages; the due arguments give their
  facts, each handed over again once*)
fun due_roots {only, changed} asked context =
  let
    val record as {walk = {reached, ...}, step = {given, ...}} = Template_Record.get_record context;
    val rule_keys = map #key only;
    val parts_of = Template_Application.parts_of context;

    fun is_reached root key =
      (case Termtab.lookup reached key of
        SOME (_, roots) => Termtab.defined roots root
      | NONE => false);

    val handed_on = Forward_Walk.handed_on context;
    val handed_on_by_rules =
      Forward_Walk.Node_Table.build (rule_keys |> fold (fn rule_key =>
        Termtab.fold (fold (Forward_Walk.Node_Table.insert_set o #id) o #2)
          (the_default Termtab.empty (Forward_Walk.Rule_Keys.lookup given rule_key))));
    fun by_rule ({id, ...}: Forward_Walk.hand) =
      Forward_Walk.Node_Table.defined handed_on_by_rules id;
    fun is_lacking root hand =
      let
        (*NONE: an argument is lacking*)
        fun visit _ NONE = NONE
          | visit ({id as (kind, key), ...}: Forward_Walk.hand) (SOME visited) =
              if kind = Forward_Walk.templatesN andalso not (is_reached root key) then NONE
              else if Forward_Walk.Node_Table.defined visited id then SOME visited
              else fold visit (handed_on id) (SOME (Forward_Walk.Node_Table.insert_set id visited));
      in is_none (visit hand (SOME Forward_Walk.Node_Table.empty)) end;

    fun roots_of key (th, roots) =
      let
        val parts = Lazy.lazy (fn () => parts_of th);
        fun has_rule handed_over form =
          not (null (Template_Application.due_rules
            {only = SOME rule_keys, form = form, handed_over = handed_over} context key
            (Lazy.force parts)));
        val by_hand = Lazy.lazy (fn () => has_rule false Forward_Walk.By_Hand);
        val automatic = Lazy.lazy (fn () => has_rule false Forward_Walk.Automatic);
        fun is_due root =
          Termtab.defined changed key orelse
          (if root aconv key then has_rule true (form_of context root)
           else if form_of context root = Forward_Walk.By_Hand then Lazy.force by_hand
           else Lazy.force automatic) orelse
          is_saturated root record andalso
            handed_on (Forward_Walk.templatesN, key) |> exists (fn hand =>
              by_rule hand andalso is_lacking root hand);
      in Termtab.fold (fn (root, ()) => is_due root ? Termtab.insert_set root) roots end;
  in
    Termtab.build (asked |> Termtab.fold (fn (key, ()) =>
      (case Termtab.lookup reached key of
        SOME argument => roots_of key argument
      | NONE => I)))
  end;

(*of the theory's own record, or of that under the name of a block, which is asked joined with the
  theory's own, as a context of the block has it; in the order of the record.  As in a walk the
  unifier says nothing*)
fun due_facts completion block context =
  let
    val record = Template_Record.record_in block context;
    val (others, joined) =
      (case block of
        NONE => ([], I)
      | SOME _ => ([Template_Record.get_record context], Template_Record.add_record record));
    val asked = asked_arguments completion (record, others);
  in
    if Termtab.is_empty asked then []
    else
      let
        val due =
          due_roots completion asked
            (Context_Position.set_visible_generic false (joined context));
      in filter (Termtab.defined due) (Template_Record.top_arguments record) end
  end;

(*each due fact in its own form, with its own depth and limit*)
fun hand_due key context =
  let
    val {thm, source, ...} = the (Template_Record.lookup_argument context key);
    val depth =
      (case Option.mapPartial #saturated (Forward_Walk.lookup_fact context key) of
        SOME n => Forward_Walk.Saturated n
      | NONE => Forward_Walk.First_Layer);
    val node =
      Template_Application.template_node source (SOME (form_of context key))
        (Thm.transfer'' context thm);
  in Forward_Walk.hand_over (SOME depth) node context end;



(** the completion **)

(*only: these template rules; dest_rules: see changed_arguments; cause: see Forward_Walk.options*)
type completion =
 {only: Template_Store.rule list, dest_rules: (Context.generic * thm list) list,
  cause: unit -> string};

(*block: NONE: the facts of the theory's own record, in one walk on the theory; SOME: those kept
  under the name of a block, which is opened on the theory once, where something is due. Whether
  something is due is asked of the theory with its table of dest rules; with concept that of the
  block is the same*)
fun complete_in ({only, dest_rules, cause}: completion) block thy =
  let
    val changed = changed_arguments block dest_rules (Context.Theory thy);
    val context = Template_Application.renew_index block changed (Context.Theory thy);
    val thy' = Context.the_theory context;
  in
    (case due_facts {only = only, changed = changed} block context of
      [] => if Termtab.is_empty changed then NONE else SOME thy'
    | keys =>
        let
          val options = {late = true, cause = SOME (cause ())};
          val hand_over = fold hand_due keys;
        in
          (case block of
            NONE => Context.theory_map (Forward_Walk.begin_walk options hand_over) thy'
          | SOME name =>
              Sign.local_path thy'
              |> Template_Record.open_block name
              |> Template_Instantiation.run options hand_over
              |> Local_Theory.exit_global
              |> Sign.restore_naming thy)
          |> SOME
        end)
  end;

(*the theory's own facts first, then the blocks in the order of their names*)
fun complete_all completion thy =
  let val blocks = map (SOME o #1) (Template_Record.block_records (Context.Theory thy))
  in perhaps_apply (map (complete_in completion) (NONE :: blocks)) thy end;

(*kind: "template rule", "template dest rule"*)
fun rule_cause kind (printed as (_, has_name)) =
  "with " ^ (if has_name then "" else "the ") ^ kind ^ Template_Names.print_rules ", " [printed];

fun complete rule thy =
  let
    fun cause () =
      rule_cause "template rule" (Template_Names.print_rule (Proof_Context.init_global thy) rule);
  in complete_all {only = [rule], dest_rules = [], cause = cause} thy end;

fun complete_dest rule thy =
  let
    fun cause () =
      rule_cause "template dest rule"
        (Template_Names.print_dest_rule (Proof_Context.init_global thy) rule);
  in complete_all {only = [], dest_rules = [(Context.Theory thy, [rule])], cause = cause} thy end;



(** the beginning of a theory **)

(*the long name of the theory at whose beginning the completion was made*)
structure Completed = Theory_Data
(
  type T = string;
  val empty = "";
  fun merge _ = "";
);

(*the template rules that not every parent has; the parents that lack dest rules, with these*)
fun lacking_rules parents context =
  Template_Store.rules_of context
  |> filter_out (fn rule => forall (fn parent => Template_Store.has_rule parent rule) parents);

fun lacking_dest_rules parents context =
  let val dest_rules = Template_Store.dest_rules_of context in
    map (fn parent => (parent, filter_out (Template_Store.has_dest_rule parent) dest_rules)) parents
    |> filter_out (null o #2)
  end;

(*of what a walk says only the cut of a saturated completion and the rounds that a template step
  cuts at a saturated fact are said here, as both are said whatever the visibility*)
fun complete_at_begin thy =
  let
    val name = Context.theory_long_name thy;
    val context = Context.Theory thy;
    val parents = map Context.Theory (Theory.parents_of thy);
  in
    if length parents <= 1 orelse Completed.get thy = name then NONE
    else
      (case (lacking_rules parents context, lacking_dest_rules parents context) of
        ([], []) => NONE
      | (only, dest_rules) =>
          thy
          |> Context_Position.set_visible_global false
          |> perhaps (complete_all
             {only = only, dest_rules = dest_rules,
              cause = K "when merging the imported theories, "})
          |> Context_Position.restore_visible_global thy
          |> Completed.put name
          |> SOME)
  end;

end;
