(*  Title:      template_names.ML

The names of instances: K.t for the fact K and the template rule t, then K.t', K.t'1, ...;
a generated name in place of K where the fact has none.
*)

signature TEMPLATE_NAMES =
sig
  (*empty: the theorem has no name hint*)
  val fact_name: Proof.context -> thm -> Thm_Name.T
  (*of a fact handed over or handed on in the context, also of an instance that its walk has made
    and not bound yet*)
  val fact_name_in: Context.generic -> thm -> Thm_Name.T
  (*in front of the number, if any; whether symbols of the proposition are left out*)
  val generated_name: Proof.context -> term -> string * bool
  (*with the name of the fact, generated where it has none and the rule has one; in the record too*)
  val name_source: Template_Store.rule -> Template_Record.source -> Context.generic ->
    Template_Record.source * Context.generic
  (*a rule in a message, by the name under which the context reads its theorem, with the index of a
    theorem of a fact of several; NONE: the theorem has no name hint*)
  val print_thm_name: Proof.context -> thm -> string option
  (*without a name hint: the binding, if any*)
  val rule_name: Proof.context -> Template_Store.rule -> string option
  (*in quotes: the name, else the proposition; whether it is the name*)
  val print_rule: Proof.context -> Template_Store.rule -> string * bool
  val print_dest_rule: Proof.context -> thm -> string * bool
  (*behind "rule" or "rules" in a sentence: one rule that has a name in the line, then sep; else
    each on a line of its own*)
  val print_rules: string -> (string * bool) list -> string

  (*binding: empty where no name is bound; full: the full name, "" for a rule without a name;
    names: to be entered under the fact wherever the note binds; own: the name that a block with
    fixed variables or assumptions gets in its own context alone, where the note binds another or
    none*)
  type choice =
   {binding: binding, full: string, names: Template_Record.name list,
    own: (binding * Template_Record.name) option}

  (*argument: the one at which it was made; given: the proposition before the attribute list, with
    the terms and types of that list; result: the proposition as it came out of the list; for the
    note of the command: atts: the declarations left over; front: the facts in front of the
    instance*)
  type instance =
   {level: int, zero_steps: int, serial: serial, source: Template_Record.source,
    rule: Template_Store.rule, argument: term, given: term, result: term, thm: thm,
    atts: Token.src list, front: (thm * Token.src list) list}
  (*one fact: the instances that the parts of one argument, or the entries handed on under one
    fact with one qualifier, give at one rule, in the order of making*)
  type group = choice * instance list
  (*those of the running walk, in the order of making of the first instance of each*)
  val groups: Context.generic -> group list
  val has_instances: Context.generic -> bool
  val clear_instances: Context.generic -> Context.generic
  val add_instance: choice * instance -> Context.generic -> Context.generic
  (*the choice of the group of the rule at an argument with this source, where it has a binding*)
  val shared_choice: Context.generic -> Template_Record.source -> Template_Store.rule ->
    choice option

  (*the local theory of the command whose walk runs in the context*)
  val command_of: Context.generic -> local_theory option
  val put_command: local_theory -> Context.generic -> Context.generic

  (*the context keeps what the search has found of the sequence of names*)
  val choose_name: Template_Record.source -> Template_Store.rule -> thm list -> Context.generic ->
    choice * Context.generic
end;

structure Template_Names: TEMPLATE_NAMES =
struct

(** the name of the fact **)

(*of the shortest name that the fact of the name hint has in its name space, the shortest end under
  which the context reads a fact with this hint: so a locale reads its own facts, a block of a
  concept those of its default qualifiers.  Else, as for an instance not bound yet, the hint without
  the prefix of the context: one of these, or `local`, or the name of the theory*)
fun fact_name_under prefixes ctxt th =
  if not (Thm.has_name_hint th) then Thm_Name.empty
  else
    let
      val hint as (name, index) = Thm.get_name_hint th;
      fun reads a =
        (case try (Proof_Context.get_thms ctxt) a of
          SOME ths => exists (fn th' => Thm.get_name_hint th' = hint) ths
        | NONE => false);
      val facts = Proof_Context.facts_of_fact ctxt name;
      val shortest =
        if Facts.defined facts name then
          Name_Space.extern_shortest ctxt (Facts.space_of facts) name
          |> Long_Name.explode |> suffixes1 |> map Long_Name.implode |> find_first reads
        else NONE;

      val prefixes' =
        prefixes @ [Long_Name.localN, Context.theory_base_name (Proof_Context.theory_of ctxt)];
      fun strip prefix = try (unprefix (prefix ^ Long_Name.separator)) name;
      val stripped = the_default name (get_first strip prefixes');
    in (the_default stripped shortest, index) end;

val fact_name = fact_name_under [];


(* the generated name of a fact *)

(*the proposition symbol by symbol, as the context prints it, the head of an application before its
  arguments; each with whether it is a constant.  The order and the base names are those of
  Sledgehammer's name for a fact without one (crude_printed_term)*)
fun symbols_of ctxt prop =
  let
    val judgment = try Object_Logic.judgment_name ctxt;
    (*a constant of the context has a prefix that tells it from others*)
    fun const_name c =
      (case Long_Name.dest_local c of
        SOME a => space_implode "_" (Long_Name.explode a)
      | NONE => Long_Name.base_name c);
    fun add is_const a =
      cons (if Symbol_Pos.is_identifier a then a else Name.desymbolize NONE a, is_const);
    fun symbols _ (Const (c, _)) = SOME c <> judgment ? add true (const_name c)
      | symbols _ (Free (x, _)) = add false (Variable.revert_fixed ctxt x)
      | symbols _ (Var ((x, _), _)) = add false x
      | symbols bounds (Bound i) = add false (nth bounds i)
      | symbols bounds (Abs (x, _, t)) = symbols (x :: bounds) t
      | symbols bounds (t $ u) = symbols bounds t #> symbols bounds u;
  in rev (symbols [] (Print_Mode.setmp [] (Proof_Context.contract_abbrevs ctxt) prop) []) end;

val name_width = 24;

(*more than the width: the constants are left out, the last first and the first symbol never, until
  the rest fits; if it does not, the leading symbols that fit, the first always*)
fun generated_name ctxt prop =
  let
    val symbols = symbols_of ctxt prop;
    fun width a = Symbol.length (Symbol.explode a) + 1;  (*with a "_"*)
    val first = #1 (hd symbols);
    val room = name_width + 1 - width first;
    val excess = Integer.sum (map (width o #1) (tl symbols)) - room;

    fun leave_out (a, is_const) (names, excess) =
      if is_const andalso excess > 0 then (names, excess - width a) else (a :: names, excess);
    val (names, _) = fold_rev leave_out (tl symbols) ([], excess);
    fun fitting _ [] = []
      | fitting room (a :: names) =
          if width a > room then [] else a :: fitting (room - width a) names;
  in (space_implode "_" (first :: fitting room names), excess > 0) end;

fun numbered a n = if n = 1 then a else a ^ "_" ^ string_of_int n;

(*a fact first handed over without a name keeps the generated one, also where no instance has been
  made yet when it comes again with a name*)
fun name_source ({binding, ...}: Template_Store.rule) (source: Template_Record.source) context =
  let
    val {named = (fact, prop), quals, group, place} = source;
    fun generate () =
      let
        val (a, is_shortened) = generated_name (Context.proof_of context) prop;
        val (name, context') =
          if is_shortened then Template_Record.count_shortened a context |>> numbered a
          else (a, context);
      in (((name, 0), prop), Template_Record.name_fact prop (name, 0) context') end;
  in
    if Binding.is_empty binding orelse not (Thm_Name.is_empty fact) then (source, context)
    else
      (case Template_Record.lookup_fact context prop of
        SOME (named as (name, _)) =>
          if Thm_Name.is_empty name then generate () else (named, context)
      | NONE => generate ())
      |>> (fn named => {named = named, quals = quals, group = group, place = place})
  end;


(* the name of a rule in a message *)

fun print_thm_name ctxt th =
  if Thm.has_name_hint th then SOME (Thm_Name.print (fact_name ctxt th)) else NONE;

fun rule_name ctxt ({binding, thm, ...}: Template_Store.rule) =
  (case print_thm_name ctxt thm of
    NONE => if Binding.is_empty binding then NONE else SOME (Binding.long_name_of binding)
  | name => name);

fun print_named _ (SOME name) _ = (quote name, true)
  | print_named ctxt NONE th = (quote (Syntax.string_of_term ctxt (Thm.prop_of th)), false);

fun print_rule ctxt rule = print_named ctxt (rule_name ctxt rule) (#thm rule);
fun print_dest_rule ctxt th = print_named ctxt (print_thm_name ctxt th) th;

fun print_rules sep [(name, true)] = " " ^ name ^ sep
  | print_rules _ rules = implode (map (prefix "\n  " o #1) rules) ^ "\n";



(** the running walk **)

type choice =
 {binding: binding, full: string, names: Template_Record.name list,
  own: (binding * Template_Record.name) option};

type instance =
 {level: int, zero_steps: int, serial: serial, source: Template_Record.source,
  rule: Template_Store.rule, argument: term, given: term, result: term, thm: thm,
  atts: Token.src list, front: (thm * Token.src list) list};

type group = choice * instance list;

(*by the source, less the place, and the rule*)
structure Fact_Groups = Table
(
  type key = term * (Template_Record.named * (string list * Forward_Walk.rule_key));
  val ord =
    prod_ord Term_Ord.fast_term_ord
      (prod_ord Template_Record.Named.Key.ord
        (prod_ord (list_ord fast_string_ord) Forward_Walk.Rule_Keys.Key.ord));
);

fun fact_group ({group, named, quals, ...}: Template_Record.source)
    ({key, ...}: Template_Store.rule) =
  (group, (named, (quals, key)));

(*a sequence of names t, t', t'1, ...: the fact under which they are given and the first name*)
structure Sequences = Table
(
  type key = Template_Record.named * Template_Record.name;
  val ord =
    prod_ord Template_Record.Named.Key.ord
      (prod_ord fast_string_ord (prod_ord fast_string_ord Forward_Walk.Rule_Keys.Key.ord));
);

(*a theorem with other names for its schematic variables is the same theorem: an export names them
  after what a context fixed, a resolution after the rule, and two rules of one name may name one
  variable apart.  The questions of a name compare propositions in this form*)
val canonical = Forward_Loop_Detection.canonical;

(*groups: the instances of each latest first; pending: by the full name the results of the
  instances that have it; given: the names given in this walk, by the fact under which they are
  given; sequences: how many names, from the first without a gap, the walk has found given to
  other theorems, and the propositions that have them; results: those that have got a name in this
  walk since it found a sequence, the others being among the propositions of the sequence; both in
  canonical form*)
type walk_instances =
 {groups: group Fact_Groups.table, pending: term list Symtab.table,
  given: Template_Record.names Template_Record.Named.table, results: Termtab.set,
  sequences: (int * Termtab.set) Sequences.table};

val no_instances: walk_instances =
  {groups = Fact_Groups.empty, pending = Symtab.empty, given = Template_Record.Named.empty,
    results = Termtab.empty, sequences = Sequences.empty};

structure Instances = Generic_Data
(
  type T = walk_instances;
  val empty = no_instances;
  fun merge _ = no_instances;
);

fun groups context =
  Fact_Groups.dest (#groups (Instances.get context))
  |> map (apsnd rev o #2)
  |> sort (int_ord o apply2 (#serial o hd o #2));

val has_instances = not o Fact_Groups.is_empty o #groups o Instances.get;
val clear_instances = Instances.put no_instances;

fun add_instance (choice as {full, names, ...}: choice, instance: instance) =
  Instances.map (fn {groups, pending, given, results, sequences} =>
    let
      val {source, rule, result, ...} = instance;
      val give_names = fold (fn name => Template_Record.give_name name result) names;
    in
     {groups =
        groups |> Fact_Groups.map_default (fact_group source rule, (choice, []))
          (fn (_, instances) => (choice, instance :: instances)),
      pending = pending |> full <> "" ? Symtab.cons_list (full, result),
      given =
        given |> not (null names) ?
          Template_Record.Named.map_default (#named source, Template_Record.empty_names)
            give_names,
      results =
        results |> not (null names orelse Sequences.is_empty sequences) ?
          Termtab.insert_set (canonical result),
      sequences = sequences}
    end);

fun put_sequence sequence found =
  Instances.map (fn {groups, pending, given, results, sequences} =>
   {groups = groups, pending = pending, given = given, results = results,
    sequences = Sequences.update (sequence, found) sequences});

fun shared_choice context source rule =
  (case Fact_Groups.lookup (#groups (Instances.get context)) (fact_group source rule) of
    SOME (choice, _) => if Binding.is_empty (#binding choice) then NONE else SOME choice
  | NONE => NONE);



(** the name of an instance **)

(* the sequence t, t', t'1, ... *)

fun nth_name 0 name = name
  | nth_name 1 name = name ^ "'"
  | nth_name n name = name ^ "'" ^ string_of_int (n - 1);

fun nth_binding ({named = (fact, _), quals, ...}: Template_Record.source)
    ({binding, ...}: Template_Store.rule) n =
  Binding.map_name (nth_name n) binding
  |> fold_rev (Binding.qualify true) (Long_Name.explode (Thm_Name.short fact) @ quals);

(*relative to the fact*)
fun relative_name ({quals, ...}: Template_Record.source) (rule: Template_Store.rule) n =
  let val binding = Binding.map_name (nth_name n) (#binding rule) in
    (Long_Name.implode (quals @ [Binding.long_name_of binding]),
      (Long_Name.implode (quals @ [Binding.name_of binding]), #key rule))
  end;


(* where an instance is bound *)

(*holds: whether the name holds each of the theorems; replaces: whether a name bound before is
  replaced*)
type site =
 {full_name: binding -> string, is_fact: binding -> bool, holds: binding -> thm list -> bool,
  replaces: bool};

(*as canonical, of the theorems that a name holds*)
fun fact_holds context facts name ths =
  (case Facts.lookup context facts name of
    SOME {thms, ...} => forall (member (Thm.equiv_thm (Context.theory_of context)) thms) ths
  | NONE => false);

(*for a command in a named locale the questions are asked of the locale as well: its own context,
  which has nothing of an interpretation in the block; and only where the command's context has
  the name*)
fun command_site lthy: site =
  let
    val thy = Proof_Context.theory_of lthy;
    val theory_context = Proof_Context.init_global thy;
    val locale_context =
      Lazy.lazy (fn () =>
        Named_Target.bottom_locale_of lthy |> Option.map (fn locale => Locale.init locale thy));
    fun ask f binding =
      f theory_context (Local_Theory.full_name lthy binding) orelse
      let val name = Proof_Context.full_name lthy binding in
        Facts.defined (Proof_Context.facts_of lthy) name andalso
          (case Lazy.force locale_context of SOME ctxt => f ctxt name | NONE => false)
      end;
  in
   {full_name = Local_Theory.full_name lthy,
    is_fact = ask (Facts.defined o Proof_Context.facts_of),
    holds = fn binding => fn ths =>
      binding |> ask (fn ctxt => fn name =>
        fact_holds (Context.Proof ctxt) (Proof_Context.facts_of ctxt) name
          (map (Morphism.thm (Local_Theory.standard_morphism lthy ctxt)) ths)),
    replaces = false}
  end;

(*the site is made once: the local theory stays as it is while the walk runs*)
structure Command = Generic_Data
(
  type T = (local_theory * site) option;
  val empty = NONE;
  fun merge _ = NONE;
);

val command_of = Option.map #1 o Command.get;
fun put_command lthy = Command.put (SOME (lthy, command_site lthy));

(*the walk of a command has not bound its instances yet: the hint of one is the full name that the
  questions gave, and without the prefix of the command's naming it is the name under which the
  context will read the instance*)
fun fact_name_in context =
  let
    fun prefix_of lthy = Long_Name.qualifier (Local_Theory.full_name lthy (Binding.name "x"));
    val prefixes = map prefix_of (the_list (command_of context));
  in fact_name_under prefixes (Context.proof_of context) end;

fun site_of context: site =
  let
    fun site full_name facts replaces =
     {full_name = full_name, is_fact = Facts.defined facts o full_name,
      holds = fact_holds context facts o full_name, replaces = replaces};
  in
    (case (context, Command.get context) of
      (Context.Proof _, SOME (_, site)) => site
    | (Context.Proof ctxt, NONE) =>
        site (Name_Space.full_name Name_Space.local_naming) (Proof_Context.facts_of ctxt) true
    | (Context.Theory thy, _) =>
        site (Sign.full_name (Sign.local_path thy)) (Global_Theory.facts_of thy) false)
  end;

(*a block with fixed variables or assumptions; in a block of a concept an unnamed one inside it,
  since the names of the concept's block itself are bound in the theory alone*)
fun in_block lthy =
  let
    val base =
      (case Template_Record.block_level lthy of
        SOME (_, ctxt) => ctxt
      | NONE => Local_Theory.target_of lthy);
  in
    Local_Theory.level lthy > 1 andalso
      (not (null (Assumption.local_assms_of lthy base)) orelse
        length (Variable.dest_fixes lthy) > length (Variable.dest_fixes base))
  end;


(* the choice *)

(*the names given under the fact: those of this walk and of the record; for the command in a block
  of a concept also those of the theory's part for the block as it is now, since its names are bound
  in the theory alone*)
fun names_under context named =
  let
    fun block_record lthy =
      Template_Record.block_level lthy |> Option.mapPartial
        (Template_Record.lookup_block (Context.Theory (Proof_Context.theory_of lthy)) o #1);
    val records =
      Template_Record.get_record context ::
        the_list (Option.mapPartial block_record (command_of context));
  in
    the_list (Template_Record.Named.lookup (#given (Instances.get context)) named) @
      map (fn record => Template_Record.names_under record named) records
  end;

(*the first name of the sequence that was given to these very theorems, or that holds them:
  nothing is bound; or that was not given and is no fact. In a proof a name that another
  statement bound is replaced*)
fun choose_name source (rule: Template_Store.rule) ths context : choice * Context.generic =
  if Binding.is_empty (#binding rule) then
    ({binding = Binding.empty, full = "", names = [], own = NONE}, context)
  else
    let
      val props = map (canonical o Thm.full_prop_of) ths;
      val names = names_under context (#named source);
      fun given_to name =
        map canonical (maps (fn names => Template_Record.names_given names name) names);
      val {full_name, is_fact, holds, replaces} = site_of context;
      val command = command_of context;

      val {pending = pending_results, results, sequences, ...} = Instances.get context;

      (*the search begins behind the names found given.  Within them only a name given to these
        very theorems could end it, and there is none where no theorem has a name of the sequence
        found or one of this walk; else the names are gone through from the first*)
      fun pass (n, props') =
        let val given = given_to (relative_name source rule n) in
          if null given orelse subset (op aconv) (props, given) then (n, props')
          else pass (n + 1, fold Termtab.insert_set given props')
        end;
      val sequence = (#named source, relative_name source rule 0);
      val found = the_default (0, Termtab.empty) (Sequences.lookup sequences sequence);
      fun has_name prop = Termtab.defined (#2 found) prop orelse Termtab.defined results prop;
      val found' = pass (if exists has_name props then (0, Termtab.empty) else found);

      (*block: the name that a block with fixed variables or assumptions gets in its own context,
        where the theory takes a later one of the sequence or none*)
      fun search block n =
        let
          val binding = nth_binding source rule n;
          val full = full_name binding;
          val name = relative_name source rule n;
          val given = given_to name;
          (*a name given in this walk under another fact, not yet bound, counts as a fact, in a
            proof too*)
          val pending = map canonical (Symtab.lookup_list pending_results full);
          fun held () =
            if null pending then holds binding ths else subset (op aconv) (props, pending);

          fun own () =
            if is_some block then block
            else
              (case command of
                SOME lthy =>
                  if null pending andalso in_block lthy then SOME (binding, name) else NONE
              | NONE => NONE);

          fun choice b own = {binding = b, full = full, names = [name], own = own};
        in
          if subset (op aconv) (props, given) then
            {binding = Binding.empty, full = full, names = [name], own = NONE}
          else if not (null given) then search block (n + 1)
          else if null pending andalso not (is_fact binding)
          then choice binding block
          else if held () then choice Binding.empty (own ())
          else if replaces andalso null pending then choice binding block
          else search (own ()) (n + 1)
        end;
    in
      (search NONE (#1 found'),
        context |> #1 found' > #1 found ? put_sequence sequence found')
    end;

end;
