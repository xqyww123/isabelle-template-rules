(*  Title:      tests/checks.ML

Three checks: (a) on a state, (b) on a step between two states, (c) on theories that differ in the order of their parts.  Each gives
what is wrong, in words.  The bodies ask (a) and (b) at every command that they run and at every
hand-over from ML (common.ML).
*)

signature CHECKS =
sig
  (*(a): each instance in the record of the context is bound under its recorded name with that
    proposition*)
  val unbound: Context.generic -> string list
  (*(a) for the entries that a theory keeps under the names of blocks, and for its named locales*)
  val unbound_in_blocks: theory -> string list
  val unbound_in_locales: theory -> string list
  (*(a): the list of each instance in the record was applied, where it only declares*)
  val unapplied: Context.generic -> string list
  (*(a): each of these instances, which a walk has just made, is in one of the records, where the
    context has it*)
  val unrecorded: Template_Record.record list -> Context.generic -> (string * thm) list ->
    string list
  val records_of_locales: theory -> Template_Record.record list

  (*(b): a name that read an instance before still reads it, but for the cases listed at its
    definition; others: at a merge the records of the other parents*)
  val lost: {earlier: Context.generic, others: Template_Record.record list} -> Context.generic ->
    string list

  (*(c): the instances of each theory are those of the first*)
  val differing: (string * theory) list -> string list

  (*a test attribute: what it has received*)
  val received: Context.generic -> Termset.T

  type contexts = {thy: theory, ctxt: Proof.context option}
  (*made: by the walks of the step; closed: the context before it has ended*)
  type step =
   {text: string, earlier: contexts list, later: contexts, made: (string * thm) list, closed: bool}
  val step: step -> string list
end;

structure Checks: CHECKS =
struct

val key_of = Forward_Walk.key_of;
val mem = member (op aconv);

fun oneline s = String.translate (fn #"\n" => " " | c => str c) s;
fun print context t =
  Syntax.string_of_term (Config.put show_markup false (Context.proof_of context)) t
  |> oneline |> quote;
fun prints context = commas o map (print context);


(* what a name reads *)

fun fact_tables (Context.Theory thy) = [Global_Theory.facts_of thy]
  | fact_tables (Context.Proof ctxt) =
      [Proof_Context.facts_of ctxt, Global_Theory.facts_of (Proof_Context.theory_of ctxt)];

fun read_thms context name =
  fact_tables context
  |> get_first (fn facts => Facts.lookup context facts (Facts.intern facts name))
  |> (fn SOME {thms, ...} => thms | NONE => []);

val reads = map key_of oo read_thms;

(*of these names those that stand at the end of the full name of a fact that has the proposition:
  a theory, a locale or an interpretation can have put something in front*)
fun bound_somewhere is_form context names =
  let
    fun is_name full (name, prop) ths =
      (full = name orelse String.isSuffix (Long_Name.separator ^ name) full) andalso
        exists (fn th => is_form (key_of th, prop)) ths;
    fun visit (full, ths) (todo, found) =
      let val (found', todo') = List.partition (fn row => is_name full row ths) todo
      in (todo', found' @ found) end;
  in #2 (fold (Facts.fold_static visit) (fact_tables context) (names, [])) end;

(*in a block a name of the theory reads the exported form of the instance, with the premises of the
  block in front: in a block of a concept every name, in another one a name that
  the theory had already for the exported theorem*)
fun is_exported thy (exported, prop) =
  let
    val (prems, concl) = Logic.strip_horn exported;
    val n = length prems - length (Logic.strip_imp_prems prop);
  in n >= 0 andalso Pattern.matches thy (Logic.list_implies (drop n prems, concl), prop) end;


(* the record *)

(*the names given under a fact, with the propositions that have them*)
fun names_of ((names, _): Template_Record.names) = Symtab.dest names;

fun all_names ({step = {names, ...}, ...}: Template_Record.record) =
  Template_Record.Named.dest names;

fun full_name ((fact, _): Template_Record.named) a = Long_Name.append (Thm_Name.short fact) a;



(** (a) the record and the context **)

(*in a proof or a block a name that another statement has bound since is no fault: it reads no instance, or one
  that the record has under this name of another fact*)
fun unbound_names is_form context (record: Template_Record.record) =
  let
    fun is_replaced named name ths =
      is_some (Context.cases (K NONE) SOME context) andalso not (null ths) andalso
      (not (exists Template_Rules.is_instance ths) orelse
        all_names record |> exists (fn (named', names) =>
          not (is_equal (Template_Record.Named.Key.ord (named', named))) andalso
          names_of names |> exists (fn (a, props) =>
            full_name named' a = name andalso exists (mem props o key_of) ths)));
    fun row named (a, props) =
      let
        val name = full_name named a;
        val ths = read_thms context name;
        fun is_read prop = exists (fn th => is_form (key_of th, prop)) ths;
        val missing = filter_out is_read props;
      in if null missing orelse is_replaced named name ths then [] else map (pair name) missing end;
    val names = all_names record |> maps (fn (named, names) => maps (row named) (names_of names));
  in
    if null names then []
    else
      let val found = bound_somewhere is_form context names in
        subtract (eq_pair (op =) (op aconv)) found names
        |> map (fn (name, prop) =>
          "(a) the record has the instance " ^ print context prop ^ " under the name " ^
          quote name ^ ", which reads " ^
          (case reads context name of [] => "no fact" | ts => prints context ts))
      end
  end;

fun in_block (Context.Theory _) = false
  | in_block (Context.Proof ctxt) =
      is_some (Template_Record.block_of ctxt) orelse
      the_default 0 (try Local_Theory.level ctxt) > 1;

(*up to the names of schematic variables, as the package asks whether a name holds an instance*)
fun form_of context =
  let val thy = Context.theory_of context in
    if in_block context then fn (t, prop) => Pattern.equiv thy (t, prop) orelse
      is_exported thy (t, prop)
    else Pattern.equiv thy
  end;

fun unbound context = unbound_names (form_of context) context (Template_Rules.record_of context);

fun unbound_in_blocks thy =
  let val context = Context.Theory thy in
    Template_Rules.block_records_of context |> maps (fn ((_, name), record) =>
      unbound_names (is_exported thy) context record
      |> map (suffix (" (the block " ^ quote name ^ ")")))
  end;

val old_locales = Symset.make (Locale.get_locales \<^theory>);

fun contexts_of_locales thy =
  Locale.get_locales thy |> filter_out (Symset.member old_locales)
  |> map (fn locale => (locale, Context.Proof (Locale.init locale thy)));

val records_of_locales = map (Template_Rules.record_of o #2) o contexts_of_locales;

fun unbound_in_locales thy =
  contexts_of_locales thy |> maps (fn (locale, context) =>
    unbound context |> map (suffix (" (the locale " ^ quote locale ^ ")")));


(* the attribute lists *)

(*it collects what it receives*)
structure Received = Generic_Data
(
  type T = Termset.T;
  val empty = Termset.empty;
  val merge = Termset.merge;
);

val received = Received.get;

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>received\<close>
      (Scan.succeed (Thm.declaration_attribute (Received.map o Termset.insert o key_of))) "");

fun simp_rules context =
  Simplifier.dest_simps (Simplifier.simpset_of (Context.proof_of context))
  |> map (key_of o #2) |> Termset.make;

fun rewrite_rules context prop =
  Simplifier.mksimps (Context.proof_of context)
    (Skip_Proof.make_thm (Context.theory_of context) prop)
  |> map key_of;

(*of the lists that only declare, those with "simp" or "received": the instance is what the rule
  gave*)
val declares = ["simp", "intro", "elim", "dest", "received"];

fun attribute_name src =
  (case Token.args_of_src src of
    [] => Long_Name.base_name (#1 (Token.name_of_src src))
  | _ => "");

fun unapplied context =
  let
    val {step = {given, ...}, ...} = Template_Rules.record_of context;
    val simps = Lazy.lazy (fn () => simp_rules context);
    (*at a later opening of a block of a concept the exported form serves*)
    fun has props prop =
      Termset.member props prop orelse
        in_block context andalso
        Termset.exists (fn t => is_exported (Context.theory_of context) (t, prop)) props;
    fun is_applied "simp" prop = forall (has (Lazy.force simps)) (rewrite_rules context prop)
      | is_applied "received" prop = has (received context) prop
      | is_applied _ _ = true;
    fun check ({key, thm, list, ...}: Template_Store.rule) =
      let val names = map attribute_name list in
        if subset (op =) (names, declares) then
          Termtab.keys (the_default Termtab.empty (Forward_Walk.Rule_Keys.lookup given key))
          |> maps (fn prop => names |> filter_out (fn a => is_applied a prop) |> map (fn a =>
            "(a) the attribute " ^ quote a ^ " of the rule " ^ print context (Thm.prop_of thm) ^
            " has not received the instance " ^ print context prop))
        else []
      end;
  in maps check (Template_Rules.rules_of context) end;


(* the instances of a walk *)

(*Isabelle applies an attribute in contexts too that it drops: what a walk makes there is bound
  nowhere, and nothing is asked of it*)
fun unrecorded records context instances =
  let
    fun is_recorded prop =
      records |> exists (fn record as {step = {given, ...}, ...} =>
        Forward_Walk.Rule_Keys.exists (fn (_, tab) => Termtab.defined tab prop) given orelse
        all_names record |> exists (fn (_, names) =>
          exists (fn (_, props) => mem props prop) (names_of names)));
    fun is_bound (name, th) =
      fact_tables context |> exists (fn facts =>
        (case Facts.lookup context facts name of
          SOME {thms, ...} => mem (map key_of thms) (key_of th)
        | NONE => false));
  in
    instances |> filter is_bound |> filter_out (is_recorded o key_of o #2)
    |> map (fn (name, th) =>
      "(a) no record has the instance " ^ print context (key_of th) ^ ", bound as " ^ quote name)
  end;



(** (b) a step between two states **)

(*a name may read something else afterwards in these cases: the instance of another rule
  that ends alike, or of another fact with the same name, was bound since; a fact that is no
  instance; at a merge an instance that another parent has under this name; a name that only a
  hand-over in the header of a block had given and that the command, which reads the lasting record
  alone, gives anew.  Not: an instance of the same rule at the same fact*)
fun lost {earlier, others} later =
  let
    val record0 = Template_Rules.record_of earlier;
    val record1 = Template_Rules.record_of later;
    val rule_keys = Forward_Walk.Rule_Keys.keys (#given (#step record1));

    (*under the fact and by the rule, whatever stands in the name in place of "thy"; or under the
      very name*)
    fun given (record: Template_Record.record) named name =
      let
        val names = Template_Record.names_under record named;
        val whole = these (AList.lookup (op =) (names_of names) name);
        val by_rules =
          map (fn key => Template_Record.names_given names ("", (name, key))) rule_keys;
      in filter_out null (whole :: by_rules) end;

    val lasting1 = Template_Rules.record_of (Template_Record.lasting later);
    fun is_command_name named short prop ts1 =
      given lasting1 named short |> exists (fn ts => not (mem ts prop) andalso exists (mem ts) ts1);

    (*q.thy.t: with "thy" and without; the chain qualifiers q are not known here, so each beginning
      is tried, and a wrong one reads nothing*)
    fun short_forms a =
      let val (quals, last) = split_last (Long_Name.explode a) in
        a :: map (fn n => Long_Name.implode (take n quals @ [last])) (0 upto length quals - 1)
      end;

    fun check_name named (a, props) =
      short_forms a |> maps (fn short =>
        let
          val name = full_name named short;
          val ts0 = reads earlier name;
        in
          (case filter (mem ts0) props of
            [] => []
          | props0 =>
              let
                val ts1 = reads later name;
                val gone = filter_out (mem ts1) props0;
                fun is_fault prop =
                  null ts1 orelse
                  given record1 named short |> exists (fn ts =>
                    mem ts prop andalso exists (mem ts) ts1 andalso
                    not (is_command_name named short prop ts1) andalso
                    not (others |> exists (fn record =>
                      given record named short |> exists (fn ts' =>
                        not (mem ts' prop) andalso exists (mem ts') ts1))));
              in
                filter is_fault gone |> map (fn prop =>
                  "(b) the name " ^ quote name ^ " read the instance " ^ print earlier prop ^
                  " and now reads " ^ (if null ts1 then "no fact" else prints later ts1))
              end)
        end);

    fun check (named, names) =
      if pointer_eq (names, Template_Record.names_under record1 named) then []
      else maps (check_name named) (names_of names);
  in distinct (op =) (maps check (all_names record0)) end;



(** (c) orders **)

(*an instance with its rule*)
fun instances_of thy =
  let
    val context = Context.Theory thy;
    fun entries block ({step = {given, ...}, ...}: Template_Record.record) =
      Forward_Walk.Rule_Keys.dest given |> maps (fn (key as (rule, _), tab) =>
        Termtab.keys tab |> map (fn prop => ((block, key), (rule, prop))));
  in
    entries "" (Template_Rules.record_of context) @
    maps (fn ((_, name), record) => entries name record) (Template_Rules.block_records_of context)
  end;

val eq_instance =
  eq_pair (eq_pair (op =) Forward_Walk.eq_rule_key) (op aconv o apply2 #2);

fun differing [] = []
  | differing ((label0, thy0) :: rest) =
      let
        val instances0 = instances_of thy0;
        fun print_all thy what instances =
          instances |> map (fn (_, (rule, prop)) =>
            what ^ print (Context.Theory thy) prop ^ " by " ^ print (Context.Theory thy) rule);
        fun compare (label, thy) =
          let val instances = instances_of thy in
            (case
              print_all thy0 "lacks " (subtract eq_instance instances instances0) @
              print_all thy "has beside it " (subtract eq_instance instances0 instances) of
              [] => []
            | diffs => ["(c) against " ^ quote label0 ^ ", " ^ quote label ^ " " ^
                space_implode "; " diffs])
          end;
      in maps compare rest end;



(** the checks on a run **)

type contexts = {thy: theory, ctxt: Proof.context option};
type step =
 {text: string, earlier: contexts list, later: contexts, made: (string * thm) list, closed: bool};

(*the contexts of a state: that of the theory, and the local one*)
fun generics ({thy, ctxt}: contexts) = Context.Theory thy :: map Context.Proof (the_list ctxt);

(*what a theory has kept is asked again only where its record has changed*)
fun is_same context0 context =
  let
    val {step = step0, ...} = Template_Rules.record_of context0;
    val {step, ...} = Template_Rules.record_of context;
  in pointer_eq (#names step0, #names step) andalso pointer_eq (#given step0, #given step) end;

fun step ({text, earlier, later, made, closed}: step) =
  let
    val {thy, ctxt} = later;
    fun is_new context =
      not (earlier |> exists (fn {thy = thy0, ctxt = ctxt0} =>
        (case (context, ctxt0) of
          (Context.Theory _, _) => is_same (Context.Theory thy0) context
        | (Context.Proof _, SOME ctxt0) => is_same (Context.Proof ctxt0) context
        | _ => false)));
    val blocks = Template_Rules.block_records_of o Context.Theory;
    val eq_block =
      eq_pair (op =)
        (fn ({step = step0, ...}: Template_Record.record, {step, ...}: Template_Record.record) =>
          pointer_eq (#names step0, #names step));
    val new_blocks =
      not (exists (fn {thy = thy0, ...} => eq_list eq_block (blocks thy0, blocks thy)) earlier);
    (*the command "(in L)", after which the state is that of the theory*)
    val in_locale = not (null made) andalso is_none ctxt;
    val records =
      map Template_Rules.record_of (generics later) @ map #2 (blocks thy) @
      (if in_locale then records_of_locales thy else []);

    val others = map (fn {thy, ...} => Template_Rules.record_of (Context.Theory thy)) earlier;
    fun lost_from i ({thy = thy0, ctxt = ctxt0}: contexts) =
      let val others' = nth_drop i others in
        lost {earlier = Context.Theory thy0, others = others'} (Context.Theory thy) @
        (case (ctxt0, ctxt) of
          (_, NONE) => []
        | (NONE, SOME ctxt') =>
            lost {earlier = Context.Theory thy0, others = others'} (Context.Proof ctxt')
        | (SOME ctxt', SOME ctxt'') =>
            if closed then []
            else lost {earlier = Context.Proof ctxt', others = others'} (Context.Proof ctxt''))
      end;
    val faults =
      maps (fn context => if is_new context then unbound context @ unapplied context else [])
        (generics later) @
      (if new_blocks then unbound_in_blocks thy else []) @
      (if in_locale then unbound_in_locales thy else []) @
      (if closed then [] else unrecorded records (List.last (generics later)) made) @
      flat (map_index (uncurry lost_from) earlier);
  in map (suffix ("; after " ^ text)) (distinct (op =) faults) end;

end;
