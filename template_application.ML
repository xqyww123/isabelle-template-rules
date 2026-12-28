(*  Title:      template_application.ML

The template step of the walk: the template rules applied to one argument, the names bound when
the walk ends; the hand-over of facts.
*)

signature TEMPLATE_APPLICATION =
sig
  val is_instance: thm -> bool

  val set_instance_count: (Forward_Walk.walk -> term -> int) -> Context.generic -> Context.generic
  val observe_instances: ((string * thm) list -> unit) -> Context.generic -> Context.generic

  (*an argument taken apart: its parts, and beside each what the way of fitting of concept gives at
    it for the rules of now; nothing where the dest limit does not let it be taken apart*)
  val parts_of: Context.generic -> thm -> ((thm * thm) list * thm) list
  (*the rules that an argument with these parts still has to try, each with the parts at which it
    has to and that have a unifier with it now; only: of these rules alone; handed_over: the
    argument is itself the fact handed over*)
  val due_rules:
    {only: Forward_Walk.rule_key list option, form: Forward_Walk.form, handed_over: bool} ->
    Context.generic -> term -> ('a * thm) list -> (Template_Store.rule * ('a * thm) list) list
  (*the index of the arguments of a theory, or of those that it keeps under the name of a block:
    these entered; these with the terms of now*)
  val enter_index: (string * string) option -> term list -> Context.generic -> Context.generic
  val renew_index: (string * string) option -> Termtab.set -> Context.generic -> Context.generic
  val template_node: Template_Record.source -> Forward_Walk.form option -> thm -> Forward_Walk.node
  (*NONE: a node of another package*)
  val node_source: Forward_Walk.node -> Template_Record.source option

  val binding_order: Template_Names.group list -> Template_Names.group list

  (*name: K; base: the proposition of the fact under which the names are given, else the fact's
    own*)
  val hand_fact: {depth: Forward_Walk.depth option, name: Thm_Name.T option, base: term option} ->
    Forward_Walk.form -> thm -> Context.generic -> Context.generic
  (*qualifier: of the names behind these entries, as that of a chain rule*)
  val hand_on: {fact: thm, name: binding option, qualifier: binding} -> thm list ->
    Context.generic -> Context.generic
end;

structure Template_Application: TEMPLATE_APPLICATION =
struct

(** context data **)

(*both states of the tag*)
fun is_instance th = Properties.defined (Thm.get_tags th) Forward_Walk.instanceN;

(*the rule without its i-th case, which may have no name*)
fun drop_case i context th =
  if Properties.defined (Thm.get_tags th) "case_names" then
    let
      val cases = map #1 (#1 (Rule_Cases.get th));
      val (names, hyp_names) = split_list (take (i - 1) cases @ drop i cases);
    in #1 (Thm.apply_attribute (Rule_Cases.cases_hyp_names names hyp_names) th context) end
  else th;

(*the instance with the tags of the rule, less the trigger premise: it was consumed, or a case*)
fun save_cases ({thm, trigger, ...}: Template_Store.rule) context inst =
  let val i = trigger - Rule_Cases.get_consumes thm in
    Rule_Cases.save thm inst
    |> (if i > 0 then drop_case i context else Rule_Cases.add_consumes ~1)
  end;


(* the list at an instance *)

(*whether an instance can change the list.  An attribute given by ML (Attrib.internal) is a
  function of the morphism: whether it has a term is not seen*)
fun gets_values list =
  Template_Store.list_values
    (fn Token.Term t => [Term.is_schematic t]
      | Token.Typ T => [Term.exists_subtype is_TVar T]
      | Token.Attribute _ => [true]
      | Token.Declaration _ => [true]
      | _ => []) list
  |> exists I;

(*the terms and types of the list get what the variables of the trigger premise stand for, as
  Eisbach gives the text of a match its values (match_method.ML).  A fact of the list has variables
  of its own, often with the names of these.  The variables of the instance and of the values are
  named from zero together: a note would name those of the instance alone*)
fun instantiate_list context ({values_thm, list, ...}: Template_Store.rule) (inst, values) =
  if not (gets_values list) then (inst, list)
  else
    (case Drule.zero_var_indexes_list [inst, Drule.mk_term values] of
      [inst', values'] =>
        let
          val variables =
            Thm.cprem_of (Drule.zero_var_indexes (Thm.transfer'' context values_thm)) 1;
          val (cinstT, cinst) = Thm.first_order_match (variables, Thm.cprop_of values');
          val instT = TVars.map (K Thm.typ_of) cinstT;
          val phi =
            Morphism.morphism "Template_Application.instantiate_list"
             {binding = [],
              typ = [K (Term_Subst.instantiateT instT)],
              term = [K (Term_Subst.instantiate_beta (instT, Vars.map (K Thm.term_of) cinst))],
              fact = []};
        in (inst', (map o map) (Token.transform phi) list) end
    | _ => raise Match);


(*what tells an instance from the others of its rule: its proposition, with the terms and types
  that its list has there; without these it is Forward_Walk.key_of*)
fun instance_key (inst, list) =
  Term_Subst.zero_var_indexes (Logic.mk_conjunction_list
    (Thm.full_prop_of inst :: map Logic.mk_term (Template_Store.list_terms list)));


(* the post-processing hook *)

fun post_process context (th, list) =
  (case Concept_Functions.lookup (Context.theory_of context) of
    NONE => (th, list)
  | SOME {post_processing, ...} =>
      let val phi = Morphism.set_context'' context (post_processing (Context.proof_of context) th)
      in (Morphism.thm phi th, (map o map) (Token.transform phi) list) end);


(* what one instance counts *)

structure Instance_Count = Generic_Data
(
  type T = (Forward_Walk.walk -> term -> int) option;
  val empty = NONE;
  val merge = merge_options;
);

val set_instance_count = Instance_Count.put o SOME;

fun instance_count context walk th =
  the_default Forward_Walk.curve (Instance_Count.get context) walk (Thm.prop_of th);


(* for tests and tools: called when a walk has ended, with the instances that it made *)

structure Observer = Generic_Data
(
  type T = ((string * thm) list -> unit) option;
  val empty = NONE;
  val merge = merge_options;
);

val observe_instances = Observer.put o SOME;



(** the instances of a walk that has ended **)

type instance = Template_Names.instance;

(*the names are fixed, once for the instances that are one fact, in the order of making of the
  first of them, by the questions asked of all of them together; only then are they entered under
  the fact, for the rest of the walk also the name of a block's own context*)
fun settle_names context0 =
  let
    fun settle (_, instances: instance list) context =
      let
        val {source, rule, ...} = hd instances;
        val (choice as {names, own, ...}, context') =
          Template_Names.choose_name source rule (map #thm instances) context;
        fun enter name ({result, ...}: instance) =
          Template_Record.enter_name (#named source) name result;
      in
        context'
        |> fold (Template_Names.add_instance o pair choice) instances
        |> fold (fn name => fold (enter name) instances) (names @ map #2 (the_list own))
      end;
  in fold settle (Template_Names.groups context0) (Template_Names.clear_instances context0) end;

(*the deeper levels first; within a level those behind more hand-ons at distance 0 first; among
  these in the order of making of the first instance; within a group by the place*)
fun binding_order groups =
  let
    fun order ({level, zero_steps, serial, ...}: instance) = (~ level, (~ zero_steps, serial));
    val instance_ord = prod_ord int_ord (prod_ord int_ord int_ord);
  in
    groups
    |> sort (instance_ord o apply2 (order o hd o #2))
    |> (map o apsnd) (sort (int_ord o apply2 (#place o #source)))
  end;

(*in a proof and on a theory by notes without attributes; the command notes its instances itself.
  In a proof the note is outside statement mode, so that no function on indexed facts runs at an
  instance*)
fun bind_instances context0 =
  let
    val context = settle_names context0;
    val groups = Template_Names.groups context;
    val _ =
      Observer.get context |> Option.app (fn observe =>
        observe (maps (fn ({full, ...}, instances) => map (pair full o #thm) instances) groups));
    val facts =
      binding_order groups |> map_filter (fn ({binding, ...}, instances) =>
        if Binding.is_empty binding then NONE
        else SOME ((binding, []), [(map #thm instances, [])]));
  in
    if is_some (Template_Names.command_of context) then context
    else
      context
      |> Template_Names.clear_instances
      |> Context.mapping
          (fn thy => thy
            |> Sign.local_path
            |> Global_Theory.note_thmss "" facts |> #2
            |> Sign.restore_naming thy)
          (fn ctxt => ctxt
            |> Proof_Context.map_naming (K Name_Space.local_naming)
            |> Proof_Context.set_stmt false
            |> Proof_Context.note_thmss "" facts |> #2
            |> Proof_Context.restore_stmt ctxt
            |> Proof_Context.restore_naming ctxt)
  end;



(** the template step **)

(*the data of a hand-on, on the node: names and terms*)
exception Hand_On of Template_Record.source;

fun node_source ({data = SOME (Hand_On source), ...}: Forward_Walk.node) = SOME source
  | node_source _ = NONE;


(* the parts of an argument *)

(*each part with the dest steps that took it out and with the rules that the way of fitting of
  concept gives for it: the way is asked here alone, once for each part*)
fun take_apart context =
  let
    val fitting =
      (case Concept_Functions.lookup (Context.theory_of context) of
        SOME {fitting, ...} => fitting (Context.proof_of context)
      | NONE => K []);
  in map (fn part => (part, fitting (#2 part))) o Template_Store.opened_parts context end;

(*the part and beside it what it gives by these rules, by those alone whose conclusion is asked for:
  one dest step more, behind which the way is not asked again*)
fun with_fitted is_asked context ((dests, part), rules) =
  (dests, part) ::
    map (fn dest => (dests @ [dest], #2 dest))
      (Template_Store.dest_results context part (filter (is_asked o Thm.concl_of) rules));

(*by those for whose conclusion there is a template rule now*)
fun fitted_parts context =
  maps (with_fitted (not o null o Template_Store.retrieve context) context);

fun parts_of context =
  let val taken_apart = take_apart context in
    fn th => fitted_parts context (taken_apart (Thm.transfer'' context th))
      handle Template_Store.DEST_LIMIT _ => []
  end;


(* the rules for an argument *)

(*a part with a schematic variable at the head: no rule is tried there*)
fun has_var_head th =
  is_Var (head_of (perhaps (try HOLogic.dest_Trueprop) (Thm.concl_of th)));

fun askable parts = filter_out (has_var_head o #2) parts;

(*the rules in the order of declaration, at each rule the parts in their order*)
fun candidates context parts =
  askable parts
  |> maps (fn part =>
      Template_Store.retrieve context (Thm.concl_of (#2 part))
      |> map (fn (number, rule) => (number, (rule, part))))
  |> Inttab.make_list |> Inttab.dest
  |> map (fn (_, entries) => (#1 (hd entries), map #2 entries));

fun due_rules {only, form, handed_over} context key parts =
  let
    fun is_asked ({key = rule_key, ...}: Template_Store.rule) =
      (case only of
        NONE => true
      | SOME rule_keys => member Forward_Walk.eq_rule_key rule_keys rule_key);
    fun is_settled ({key = rule_key, ...}: Template_Store.rule) (_, part) =
      (case Template_Record.lookup_argument context key of
        SOME {met, skipped, withheld, ...} =>
          let
            val part_rule = (Forward_Walk.key_of part, rule_key);
            fun is_in rules = Template_Record.Part_Rules.defined rules part_rule;
          in
            is_in met orelse form = Forward_Walk.Automatic andalso is_in skipped orelse
            not handed_over andalso is_in withheld
          end
      | NONE => false);
  in
    candidates context parts
    |> filter (is_asked o #1)
    |> map (fn (rule, parts) => (rule, parts |> filter (fn part =>
        not (is_settled rule part) andalso
        Template_Resolution.has_unifier context (#2 part) rule)))
    |> filter_out (null o #2)
  end;


(* the index of the arguments *)

(*the terms with which the store of rules is asked at the argument, all that the way of fitting
  gives included, for the rules that are declared later; where the dest limit lets it not be taken
  apart, a term that every rule finds, as another limit may let it be*)
fun index_terms context =
  let val taken_apart = take_apart context in
    fn th =>
      taken_apart (Thm.transfer'' context th)
      |> maps (with_fitted (K true) context) |> askable |> map (Thm.concl_of o #2)
        handle Template_Store.DEST_LIMIT _ => [Var (("A", 0), propT)]
  end;

(*those of the arguments that a walk at theory level has reached and that are not in the index;
  with concept also those that are, with their terms of now: its way of fitting may give more
  since, and the package is not told*)
fun enter_index block keys context =
  let
    val record as {walk = {reached, ...}, ...} = Template_Record.record_in block context;
    val terms = index_terms context;
    val has_way = is_some (Concept_Functions.lookup (Context.theory_of context));
    fun entry key =
      if not has_way andalso Template_Record.is_indexed record key then NONE
      else Termtab.lookup reached key |> Option.map (fn (th, _) => (key, terms th));
  in Template_Record.enter_index block (map_filter entry keys) context end;

fun renew_index block changed context =
  let
    val {walk = {reached, ...}, ...} = Template_Record.record_in block context;
    val terms = index_terms context;
    fun new_terms key = terms (#1 (the (Termtab.lookup reached key)));
  in Template_Record.renew_index block (Termtab.map (K o new_terms) changed) context end;


(* the messages of the form by hand *)

fun print_prop context th =
  Syntax.string_of_term (Context.proof_of context) (Thm.prop_of th);

(*as the walk names an argument, with the indexes of its variables set to zero*)
fun print_argument context th =
  quote (Syntax.string_of_term (Context.proof_of context) (Forward_Walk.key_of th));

fun several_unifiers_message context part rule =
  let
    val ctxt = Context.proof_of context;
    val printed as (_, has_name) = Template_Names.print_rule ctxt rule;
  in
    "Failed to apply " ^ (if has_name then "" else "the ") ^ "template rule" ^
    Template_Names.print_rules " " [printed] ^
    "to the following template argument\n  " ^ print_argument context part ^
    "\nbecause the argument and the trigger premise of the rule have multiple unifiers"
  end;

fun premises_error context parts =
  let
    val (arguments, contain) =
      if length parts = 1 then ("argument", "contains") else ("arguments", "contain");
    val premises =
      (case parts of
        [part] => if Thm.nprems_of part = 1 then "a premise" else "premises"
      | _ => "premises");
  in
    error (cat_lines
      (["Conditional template instantiation is not allowed. Your template " ^ arguments] @
        map (fn part => "  " ^ print_argument context part) parts @
        [contain ^ " " ^ premises ^ " that cannot be discharged."]))
  end;

(*of the fact handed over, by the rules of now and whatever the record says: every rule that the
  index gives at a part, met or due, is tried there for the messages only.  Several unifiers and an
  instance that is too large count as applied; and a rule that is applied to what the way of fitting
  gives at a part is applied to that part*)
fun speak_by_hand walk context th parts =
  let
    fun try_rule rule (_, part) =
      (case Template_Resolution.resolve context part rule of
        Template_Resolution.No_Unifier => false
      | Template_Resolution.Unifier NONE => false
      | Template_Resolution.Several_Unifiers =>
         (Forward_Walk.cond_warning walk (fn () => several_unifiers_message context part rule);
          true)
      | _ => true);
    fun try_part part =
      candidates context (fitted_parts context [part])
      |> maps (fn (rule, fitted) => map (try_rule rule) fitted)
      |> exists I;
    val (applied, not_applied) = apply2 (map (#2 o #1)) (List.partition try_part parts);
  in
    (case (filter_out Thm.no_prems not_applied, applied) of
      ([], []) =>
        Forward_Walk.cond_warning walk (fn () =>
          "No template rule applies to " ^ (if length parts = 1 then "" else "any part of ") ^
          "the template argument\n  " ^ print_argument context th)
    | ([], _) => ()
    | (refused, _) => premises_error context refused)
  end;

fun dest_limit_message context th stop =
  "Failed to take the following template argument apart\n  " ^ print_argument context th ^
  "\nafter " ^ Template_Store.print_dest_limit context ^
  "; no template rule is applied to it. It stopped at\n  " ^ quote (print_prop context stop) ^
  "\nRaise " ^ Config.name_of Template_Store.template_argument_dest_limit ^
  " if the fact is nested that deep; otherwise taking it apart does not end: \
    \remove a template dest rule with [template_argument_dest del]";


(* the loop detection *)

(*in the warning of a loop a rule stands with its name, else with its proposition*)
fun label withheld name th : Forward_Walk.label =
  let
    fun text ctxt =
      (case name ctxt of
        SOME a => a
      | NONE => quote (Forward_Walk.one_line ctxt (Thm.prop_of th)));
  in {text = text, withheld = withheld} end;

fun rule_label (rule: Template_Store.rule) =
  label true (fn ctxt => Template_Names.rule_name ctxt rule) (#thm rule);
fun dest_rule_label th = label false (fn ctxt => Template_Names.print_thm_name ctxt th) th;

(*the chain of a part that these dest steps took out.  The dest rules of conjunction and universal
  quantification are moves of the step that gave the argument; any other dest rule, and a rule of
  the way of fitting, is a step more, whose rule is never withheld.  The chain is kept in the
  record*)
fun part_chain walk th0 dests0 =
  let
    fun is_move th rule =
      member Thm.eq_thm_prop (Forward_Loop_Detection.opening_rules (Thm.concl_of th)) rule;
    fun steps extend (moves, th) [] = extend (rev moves, th)
      | steps extend (moves, th) ((rule, th') :: dests) =
          if is_move th rule then steps extend (rule :: moves, th') dests
          else
            let
              val chain = extend (rev moves, th);
              fun extend' (moves', part) =
                chain |> Forward_Walk.extend walk
                 {key = Template_Store.dest_rule_key rule, label = dest_rule_label rule,
                  rule = Thm.trim_context rule, moves = moves',
                  prop = Envir.beta_eta_contract (Thm.prop_of part)};
            in steps extend' ([], th') dests end;
  in steps (Forward_Walk.chain walk) ([], th0) dests0 end;

(*the step by which the rule gave the instance*)
fun step_origin (rule: Template_Store.rule) chain inst =
  #loop_rule rule |> Option.map (fn {key, thm, ...} =>
    Forward_Walk.Step
     {key = Lazy.force key, label = rule_label rule, rule = thm, from = chain,
      prop = Thm.concl_of inst});

(*whether the rule is withheld, as it would repeat a loop: asked where the hooks have left the
  conclusion that the rule gave, and no premise*)
fun is_withheld walk context (rule: Template_Store.rule) chain (inst0, inst) =
  (case #loop_rule rule of
    SOME {key, deepens, ...} =>
      Forward_Loop_Detection.used chain (Lazy.force key) andalso Lazy.force deepens andalso
      Forward_Walk.is_result (Thm.concl_of inst0) inst andalso
      Forward_Walk.loop_at walk (Context.proof_of context) chain (Lazy.force key)
  | NONE => false);


(* one instance *)

datatype outcome = Settled | Skipped | Withheld | Failed;

(*the attribute list applied to an instance. In the walk of the command it is evaluated once; the
  declarations left over are applied here and carried by the note: atts, and front: the facts
  that the evaluation puts in front of the instance*)
fun apply_list list th context =
  (case (context, Template_Names.command_of context) of
    (Context.Theory thy, _) =>
      let val (th', thy') = Thm.theory_attributes (map (Attrib.attribute_global thy) list) th thy
      in ({thm = th', atts = [], front = []}, Context.Theory thy') end
  | (Context.Proof ctxt, NONE) =>
      let val (th', ctxt') = Thm.proof_attributes (map (Attrib.attribute ctxt) list) th ctxt
      in ({thm = th', atts = [], front = []}, Context.Proof ctxt') end
  | (Context.Proof ctxt, SOME _) =>
      let
        (*a name, or an instance without a declaration would be dropped*)
        val fact = ((Binding.name "instance", list), [([th], [])]);
        val (facts, ((_, atts0), instance)) = split_last (Attrib.partial_evaluation ctxt [fact]);
        fun flat atts0 = maps (fn (ths, atts) => map (rpair (atts @ atts0)) ths);
        val front = maps (fn ((_, atts0), fact) => flat atts0 fact) facts;
        val (th', atts) = the_single (flat atts0 instance);
        fun declare (th, atts) ctxt =
          #2 (Thm.proof_attributes (map (Attrib.attribute ctxt) atts) th ctxt);
        val ctxt' = ctxt |> fold declare front |> declare (th', atts);
      in ({thm = th', atts = atts, front = front}, Context.Proof ctxt') end);

(*NONE: an error in the attribute list, the rule counts as met*)
fun make_instance walk (argument, source0) (rule: Template_Store.rule) origin given (inst, list)
    context0 =
  let
    val (source, context1) = Template_Names.name_source rule source0 context0;
    val shared = Template_Names.shared_choice context1 source rule;

    (*while the list runs the instance has the name that the questions give now*)
    val (choice0 as {full, ...}, context) =
      (case shared of
        SOME choice => (choice, context1)
      | NONE => Template_Names.choose_name source rule [inst] context1);
    val named_inst =
      inst |> full <> "" ?
        singleton (Global_Theory.name_thms Global_Theory.unofficial1 (full, Position.none));

    fun hand_result th =
      (case #chain rule of
        NONE => I
      | SOME {bang, qualifier} =>
          let
            val {named, quals, ...}: Template_Record.source = source;
            val quals' = quals @ Template_Store.qualifiers qualifier;
            val source' =
              {named = named, quals = quals', group = Forward_Walk.key_of th, place = 0};
          in
            Forward_Walk.hand_over_chain {rule = #key rule, bang = bang}
              (template_node source' NONE th)
          end);
    fun run_list context =
      let
        val ({thm, atts, front}, context') = apply_list list named_inst context;
        val th = Drule.flexflex_unique NONE thm;
      in ({thm = th, atts = atts, front = front}, hand_result th context') end;
  in
    (case Exn.result (Forward_Walk.collect origin run_list) context of
      Exn.Exn exn =>
       (Forward_Walk.cond_warning walk (fn () =>
          "Error in applying the attribute list to the template instance " ^
          cartouche (print_prop context inst) ^ ":\n" ^ Runtime.exn_message exn);
        NONE)
    | Exn.Res (({thm = th, atts, front}, hands), context') =>
        let
          val result = Forward_Walk.key_of th;
          val (choice, context'') =
            if is_some shared orelse Forward_Walk.key_of inst aconv result then (choice0, context')
            else Template_Names.choose_name source rule [th] context';
          val instance: instance =
           {level = Forward_Walk.level walk, zero_steps = Forward_Walk.zero_steps walk,
            serial = serial (), source = source, rule = rule, argument = argument, given = given,
            result = result, thm = Thm.tag_rule (Forward_Walk.instanceN, "") th, atts = atts,
            front = front};
          val _ =
            if not (Template_Names.has_instances context')
            then Forward_Walk.at_end walk bind_instances else ();
        in
          context''
          |> Template_Names.add_instance (choice, instance)
          |> Template_Record.enter_given (#key rule) (given, hands)
          |> SOME
        end)
  end


(* one rule at an argument *)

and apply_rule walk count (argument, source) (rule: Template_Store.rule, parts) =
  let
    val {key, ...} = rule;

    (*inst0: as the rule gave it; the loop detection is asked where another instance is about to be
      made*)
    fun finish chain inst0 (inst, list') context =
      let val given = instance_key (inst, list') in
        (case Template_Record.lookup_given context key given of
          SOME hands =>
            (*not made a second time; the walk goes on from what the first handed on*)
            (Settled, Forward_Walk.hand_again hands context)
        | NONE =>
            if is_withheld walk context rule (Lazy.force chain) (inst0, inst)
            then (Withheld, context)
            else
              (case make_instance walk (argument, source) rule
                  (step_origin rule (Lazy.force chain) inst0) given (inst, list') context of
                SOME context' => (Forward_Walk.add walk count; (Settled, context'))
              | NONE => (Settled, context)))
      end;

    fun apply_part (chain, part) context =
      (case Template_Resolution.resolve context part rule of
        Template_Resolution.Too_Large =>
         (Forward_Walk.too_large walk (key, fn ctxt => Template_Names.rule_name ctxt rule);
          (Settled, context))
      | Template_Resolution.Unifier (SOME {thm, values, leaves_open}) =>
          if leaves_open andalso Forward_Walk.form walk = Forward_Walk.Automatic
          then (Skipped, context)
          else
            let val (inst, list') = instantiate_list context rule (thm, values) in
              (case
                Exn.result (post_process context) (save_cases rule context inst, list')
               of
                Exn.Res res => finish chain inst res context
              | Exn.Exn exn =>
                 (Forward_Walk.cond_warning walk (fn () =>
                    "Error in post-processing the template instance " ^
                    cartouche (print_prop context inst) ^ ":\n" ^ Runtime.exn_message exn);
                  (Failed, context)))
            end
      | Template_Resolution.No_Unifier => (Failed, context)
      | _ => (Settled, context));  (*several unifiers, or a premise left*)
  in fold_map apply_part parts end


(* one argument *)

(*nothing is entered where the part has no unifier, which it may have when a type is an instance of
  more classes, or where the instance failed in a hook*)
and enter_outcome key ((_, part), outcome)
    ({thm, source, met, skipped, withheld}: Template_Record.argument) : Template_Record.argument =
  let
    val part_rule = (Forward_Walk.key_of part, key);
    fun enter outcome' = outcome = outcome' ? Template_Record.Part_Rules.insert_set part_rule;
  in
   {thm = thm, source = source, met = enter Settled met, skipped = enter Skipped skipped,
    withheld = enter Withheld withheld}
  end

(*source: the data of the hand-on, from which the argument takes its name when it is first opened
  through it. The functions of the node hold it too; the contract of a node is for another
  package*)
and template_node source form th : Forward_Walk.node =
  let
    fun handed_over walk = Forward_Walk.level walk = 0 andalso Forward_Walk.zero_steps walk = 0;
    fun due walk =
      due_rules
        {only = NONE, form = Forward_Walk.form walk, handed_over = handed_over walk};

    (*the parts are those of the moment when the level began; the rules are asked for anew: the
      argument may have been opened since*)
    fun open_argument th parts walk context0 =
      let
        val key = Forward_Walk.key_of th;
        val argument0 =
          (case Template_Record.lookup_argument context0 key of
            SOME argument => argument
          | NONE =>
             {thm = Thm.trim_context th, source = source, met = Template_Record.Part_Rules.empty,
              skipped = Template_Record.Part_Rules.empty,
              withheld = Template_Record.Part_Rules.empty});
        val parts' =
          fitted_parts context0 parts
          |> map (fn (dests, part) => (Lazy.lazy (fn () => part_chain walk th dests), part));
        val count = instance_count context0 walk th;

        fun apply (rule, parts) (context, argument: Template_Record.argument) =
          let
            val (outcomes, context') =
              apply_rule walk count (key, #source argument) (rule, parts) context;
          in (context', fold (enter_outcome (#key rule)) (parts ~~ outcomes) argument) end;
        val (context, argument) = fold apply (due walk context0 key parts') (context0, argument0);
      in Template_Record.update_argument key argument context end;

    fun one th walk context = SOME (instance_count context walk th);

    fun taken th walk context =
      let
        val parts = take_apart context th;
        (*by the table of dest rules as the walk leaves it*)
        val _ =
          if Context.cases (K true) (K false) context
          then Forward_Walk.at_end walk (enter_index NONE [Forward_Walk.key_of th]) else ();
        val _ =
          if handed_over walk andalso Forward_Walk.speaks_by_hand walk
          then speak_by_hand walk context th parts else ();
        (*recorded as handed over also where the walk passes it: another fact's walk opened its
          argument, and nothing is due; so is an entry, but not one that the limit refuses*)
        val _ =
          if handed_over walk orelse Forward_Walk.at_entry walk
          then Forward_Walk.at_end walk (Template_Record.enter_top (Forward_Walk.key_of th))
          else ();
        val rules = due walk context (Forward_Walk.key_of th) (fitted_parts context parts);
        val n = fold (fn (_, parts) => Integer.add (length parts)) rules 0;
      in SOME {all = SOME (n * instance_count context walk th), step = open_argument th parts} end
      handle Template_Store.DEST_LIMIT stop =>
       (Forward_Walk.cond_warning walk (fn () => dest_limit_message context th stop);
        (*nothing is recorded of it, nor the name under which it was handed over*)
        Forward_Walk.at_end walk (Template_Record.forget_fact (Forward_Walk.key_of th));
        NONE);
  in
    {kind = Forward_Walk.templatesN, fact = th, form = form, data = SOME (Hand_On source),
      one = one, taken = taken}
  end;



(** handing over **)

(*a name recorded with the fact holds, also against the name given*)
fun hand_fact {depth, name, base} form th context0 =
  let
    val context = Template_Record.enter_walk context0;
    val key = Forward_Walk.key_of th;
    val named =
      (case Template_Record.lookup_fact context key of
        SOME named => named
      | NONE =>
          (case name of SOME a => a | NONE => Template_Names.fact_name_in context th,
            the_default key base));
    val source = {named = named, quals = [], group = key, place = 0};
  in
    context
    |> Template_Record.enter_fact key named
    |> Forward_Walk.hand_over depth (template_node source (SOME form) th)
  end;

(*what another package has made of a fact: automatic arguments under the name of the fact, as one
  fact; where the record has the fact as an argument, under what that argument is named after*)
fun hand_on {fact = th, name, qualifier} ths context0 =
  let
    val context = Template_Record.enter_walk context0;
    val key = Forward_Walk.key_of th;
    val ((named, quals), context') =
      (case Template_Record.lookup_argument context key of
        SOME {source = {named, quals, ...}, ...} => ((named, quals), context)
      | NONE =>
          let
            val named =
              (case (name, Template_Record.lookup_fact context key) of
                (SOME b, _) => ((Binding.long_name_of b, 0), key)
              | (NONE, SOME named) => named
              | (NONE, NONE) => (Template_Names.fact_name_in context th, key));
          in ((named, []), Template_Record.enter_fact key named context) end);
    val quals' = quals @ Template_Store.qualifiers qualifier;
    fun hand_entry entry =
      let
        val source = {named = named, quals = quals', group = key, place = serial ()};
        val node = template_node source (SOME Forward_Walk.Automatic) entry;
      in Forward_Walk.hand_over NONE node end;
  in fold hand_entry ths context' end;

end;
