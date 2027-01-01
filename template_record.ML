(*  Title:      template_record.ML

The record of the template steps, beside that of the walk; the lasting record of a proof context;
the part of the record that a theory keeps under the name of a block of a concept.
*)

signature TEMPLATE_RECORD =
sig
  (*the fact under which names are given: its name, by which the context reads it, empty where it
    has none; and its proposition, of the fact that the reference of the command names, else of the
    fact handed over*)
  type named = Thm_Name.T * term
  structure Named: TABLE where type key = named
  (*what the instances at an argument are named after. quals: the qualifiers of the chain rules and
    of the entries of another package on the way; group: the argument, or the fact handed on by
    another package, whose instances at one rule are one fact; place: the place in the order handed
    on*)
  type source = {named: named, quals: string list, group: term, place: int}
  (*a rule at a part of an argument, the part by its proposition: another table of dest rules gives
    other parts*)
  structure Part_Rules: TABLE
  type argument =
   {thm: thm, source: source, met: Part_Rules.set, skipped: Part_Rules.set,
    withheld: Part_Rules.set}

  (*names given under a fact, relative to it, each with the propositions of the theorems it was
    given to; as they stand, and without the qualifiers of the rule but with its key*)
  type name = string * (string * Forward_Walk.rule_key)
  type names
  val empty_names: names
  val give_name: name -> term -> names -> names
  val names_given: names -> name -> term list
  (*as they stand, each with a proposition that it was given to*)
  val dest_names: names -> (string * term) list

  (*facts: the facts handed over, each with that under which its names are given. tops: the facts
    handed over and the entries of other packages, latest first. given: with each rule the
    instances it has given, each by its proposition with the terms and types of its list, and with
    what its list handed on. index: the arguments that a walk at theory level has reached, each
    with the terms with which the store of rules is asked at it. shortened: of the generated names
    that do not have the whole proposition how many facts have each*)
  type step_record =
   {arguments: argument Termtab.table,
    facts: named Termtab.table,
    names: names Named.table,
    tops: term Item_Net.T,
    given: Forward_Walk.hand list Termtab.table Forward_Walk.Rule_Keys.table,
    index: (term * term list) Item_Net.T,
    shortened: int Symtab.table}
  type record = {walk: Forward_Walk.record, step: step_record}
  val empty_record: record
  val get_record: Context.generic -> record
  val add_record: record -> Context.generic -> Context.generic
  (*as enter_name, in the lasting record too*)
  val add_name: named -> name -> term -> Context.generic -> Context.generic
  (*in a proof context: made and joined when the record of the context is next read. Whoever reads
    or writes the record of a proof context calls read_record first, by itself or by lasting or
    enter_walk, below; a walk that runs in the context has done so*)
  val add_record_later: (unit -> record) -> Context.generic -> Context.generic
  val read_record: Context.generic -> Context.generic

  val lookup_argument: Context.generic -> term -> argument option
  val lookup_fact: Context.generic -> term -> named option
  val lookup_given: Context.generic -> Forward_Walk.rule_key -> term ->
    Forward_Walk.hand list option
  val top_arguments: record -> term list
  val names_under: record -> named -> names
  (*by the index*)
  val is_indexed: record -> term -> bool
  val retrieve_arguments: record -> term -> term list
  val update_argument: term -> argument -> Context.generic -> Context.generic
  (*nothing where the record has no argument: at an entry that the limit refuses*)
  val enter_top: term -> Context.generic -> Context.generic
  val enter_fact: term -> named -> Context.generic -> Context.generic
  (*unless it was opened, or an argument is named after it*)
  val forget_fact: term -> Context.generic -> Context.generic
  val enter_name: named -> name -> term -> Context.generic -> Context.generic
  val name_fact: term -> Thm_Name.T -> Context.generic -> Context.generic
  (*one fact more that has the shortened name: how many they are*)
  val count_shortened: string -> Context.generic -> int * Context.generic
  val enter_given: Forward_Walk.rule_key -> term * Forward_Walk.hand list ->
    Context.generic -> Context.generic

  (*kind and name of the block of a concept that a context lies in; that block opened on a theory*)
  val block_of: Proof.context -> (string * string) option
  val block_level: local_theory -> ((string * string) * Proof.context) option
  val open_block: string * string -> theory -> local_theory
  val block_records: Context.generic -> ((string * string) * record) list
  val lookup_block: Context.generic -> string * string -> record option
  (*the record of the context, or that under the name of a block*)
  val record_in: (string * string) option -> Context.generic -> record
  (*into the index; the arguments of the table in it with other terms*)
  val enter_index: (string * string) option -> (term * term list) list ->
    Context.generic -> Context.generic
  val renew_index: (string * string) option -> term list Termtab.table ->
    Context.generic -> Context.generic
  val add_block_record: string * string -> record -> theory -> theory

  val read_block: Context.generic -> Context.generic
  val lasting: Context.generic -> Context.generic
  val enter_walk: Context.generic -> Context.generic
end;

structure Template_Record: TEMPLATE_RECORD =
struct

structure Rule_Keys = Forward_Walk.Rule_Keys;


(** tables **)

type named = Thm_Name.T * term;

structure Named = Table
(
  type key = named;
  val ord = Term_Ord.fast_term_ord o apply2 #2 ||| Thm_Name.ord o apply2 #1;
);

type source = {named: named, quals: string list, group: term, place: int};

structure Part_Rules = Table
(
  type key = term * Forward_Walk.rule_key;
  val ord = prod_ord Term_Ord.fast_term_ord Rule_Keys.Key.ord;
);

type argument =
 {thm: thm, source: source, met: Part_Rules.set, skipped: Part_Rules.set,
  withheld: Part_Rules.set};

fun join_argument _ (a: argument, b: argument): argument =
  if pointer_eq (a, b) then raise Termtab.SAME
  else
   {thm = #thm a, source = #source a, met = Part_Rules.merge (K true) (#met a, #met b),
    skipped = Part_Rules.merge (K true) (#skipped a, #skipped b),
    withheld = Part_Rules.merge (K true) (#withheld a, #withheld b)};


(* names given *)

structure Rule_Names = Table
(
  type key = string * Forward_Walk.rule_key;
  val ord = prod_ord fast_string_ord Rule_Keys.Key.ord;
);

type name = string * (string * Forward_Walk.rule_key);
type names = term list Symtab.table * term list Rule_Names.table;

val empty_names: names = (Symtab.empty, Rule_Names.empty);

fun names_given ((names, rule_names): names) ((name, rule_name): name) =
  distinct (op aconv) (Symtab.lookup_list names name @ Rule_Names.lookup_list rule_names rule_name);

fun dest_names ((names, _): names) = Symtab.dest_list names;

fun give_name (name, rule_name) prop ((names, rule_names): names): names =
 (Symtab.insert_list (op aconv) (name, prop) names,
  Rule_Names.insert_list (op aconv) (rule_name, prop) rule_names);

fun join_names ((names1, rule_names1): names, (names2, rule_names2): names): names =
 (Symtab.merge_list (op aconv) (names1, names2),
  Rule_Names.merge_list (op aconv) (rule_names1, rule_names2));


(* the record *)

fun join_fact _ (a: named, b: named) =
  if pointer_eq (a, b) then raise Termtab.SAME else if Thm_Name.is_empty (#1 a) then b else a;

type step_record =
 {arguments: argument Termtab.table,
  facts: named Termtab.table,
  names: names Named.table,
  tops: term Item_Net.T,
  given: Forward_Walk.hand list Termtab.table Rule_Keys.table,
  index: (term * term list) Item_Net.T,
  shortened: int Symtab.table};

type record = {walk: Forward_Walk.record, step: step_record};

(*the argument itself as first index term serves the merge of two theories, as in the store of
  rules.  An argument has an entry more where it is entered with other terms, as after an entailment
  of concept or by another parent of a merge, and is found by the terms of each*)
val empty_index: (term * term list) Item_Net.T =
  Item_Net.init (eq_pair (op aconv) (eq_set (op aconv)))
    (fn (key, ts) => key :: remove (op aconv) key ts);

val empty_step_record: step_record =
 {arguments = Termtab.empty, facts = Termtab.empty, names = Named.empty,
  tops = Item_Net.init (op aconv) single, given = Rule_Keys.empty, index = empty_index,
  shortened = Symtab.empty};

(*of two counts of a shortened name the larger: the next number is one that neither has given*)
fun join_step_record (a: step_record, b: step_record): step_record =
 {arguments = Termtab.join join_argument (#arguments a, #arguments b),
  facts = Termtab.join join_fact (#facts a, #facts b),
  names = Named.join (K join_names) (#names a, #names b),
  tops = Item_Net.merge (#tops a, #tops b),
  given = Rule_Keys.join (K (Termtab.merge (K true))) (#given a, #given b),
  index = Item_Net.merge (#index a, #index b),
  shortened = Symtab.join (K Int.max) (#shortened a, #shortened b)};

val empty_record: record = {walk = Forward_Walk.empty_record, step = empty_step_record};

fun join_record (a: record, b: record): record =
 {walk = Forward_Walk.join_record (#walk a, #walk b),
  step = join_step_record (#step a, #step b)};

structure Step_Record = Generic_Data
(
  type T = step_record;
  val empty = empty_step_record;
  val merge = join_step_record;
);

fun get_record context: record =
  {walk = Forward_Walk.get_record context, step = Step_Record.get context};

fun put_record ({walk, step}: record) =
  Forward_Walk.put_record walk #> Step_Record.put step;


(* access *)

fun map_step_record f ({arguments, facts, names, tops, given, index, shortened}: step_record) =
  let
    val (arguments', facts', names', tops', given', index', shortened') =
      f (arguments, facts, names, tops, given, index, shortened);
  in
    {arguments = arguments', facts = facts', names = names', tops = tops', given = given',
      index = index', shortened = shortened'}: step_record
  end;

fun map_arguments f =
  map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (f args, facts, names, tops, given, index, short));
fun map_facts f =
  Step_Record.map (map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (args, f facts, names, tops, given, index, short)));
fun map_names f =
  Step_Record.map (map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (args, facts, f names, tops, given, index, short)));
fun map_tops f =
  Step_Record.map (map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (args, facts, names, f tops, given, index, short)));
fun map_given f =
  Step_Record.map (map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (args, facts, names, tops, f given, index, short)));
fun map_index f =
  map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (args, facts, names, tops, given, f index, short));
fun map_shortened f =
  Step_Record.map (map_step_record (fn (args, facts, names, tops, given, index, short) =>
    (args, facts, names, tops, given, index, f short)));

val lookup_argument = Termtab.lookup o #arguments o Step_Record.get;
val lookup_fact = Termtab.lookup o #facts o Step_Record.get;

fun lookup_given context rule_key prop =
  Option.mapPartial (fn tab => Termtab.lookup tab prop)
    (Rule_Keys.lookup (#given (Step_Record.get context)) rule_key);

(*in the order of their first hand-over; at a merge the first import's first*)
fun top_arguments ({step = {tops, ...}, ...}: record) = rev (Item_Net.content tops);

fun names_under ({step = {names, ...}, ...}: record) =
  the_default empty_names o Named.lookup names;

fun retrieve_arguments ({step = {index, ...}, ...}: record) = map #1 o Item_Net.retrieve index;
fun is_indexed record key = member (op aconv) (retrieve_arguments record key) key;

fun update_argument key argument =
  Step_Record.map (map_arguments (Termtab.update (key, argument)));

fun enter_top key context =
  context |> is_some (lookup_argument context key) ?
    map_tops (fn tops => if Item_Net.member tops key then tops else Item_Net.update key tops);

fun enter_fact key named = map_facts (Termtab.default (key, named));

fun forget_fact key context =
  let val {arguments, ...} = Step_Record.get context in
    if Termtab.defined arguments key orelse
      Termtab.exists (fn (_, {source, ...}: argument) => #2 (#named source) aconv key) arguments
    then context
    else map_facts (Termtab.delete_safe key) context
  end;

fun enter_name named name prop =
  map_names (Named.map_default (named, empty_names) (give_name name prop));

fun name_fact key name = map_facts (Termtab.map_default (key, (name, key)) (apfst (K name)));

fun count_shortened name context =
  let val n = the_default 0 (Symtab.lookup (#shortened (Step_Record.get context)) name) + 1
  in (n, map_shortened (Symtab.update (name, n)) context) end;

fun enter_given rule_key (prop, hands) =
  map_given (Rule_Keys.map_default (rule_key, Termtab.empty) (Termtab.update (prop, hands)));



(** the lasting record **)

(*what a proof context has from the theory, with the block's part in a block of a concept, and
  what the declarations of commands wrote; kept apart from the moment that a walk which is not
  the command's begins in the context; NONE: the record of the context is the lasting one*)
structure Lasting = Generic_Data
(
  type T = record option;
  val empty = NONE;
  fun merge _ = NONE;
);

fun add_record record context =
  context
  |> put_record (join_record (get_record context, record))
  |> (Lasting.map o Option.map) (fn lasting => join_record (lasting, record));

fun add_name named name prop =
  let
    val names = Named.make [(named, give_name name prop empty_names)];
    val step =
      empty_step_record |> map_step_record (fn (args, facts, _, tops, given, index, short) =>
        (args, facts, names, tops, given, index, short));
  in add_record {walk = Forward_Walk.empty_record, step = step} end;


(* what is joined when the record is read *)

(*carried: what the declarations of commands have to add to the record of a proof context, latest
  first; joined: the record and the lasting record with all of it, made once for the contexts
  that are made from this one.  While it stands here the two are not written.  So Isabelle keeps the
  facts of a locale (locale.ML, "Potentially lazy notes").  It is one lazy value for all that is
  carried: with one for each declaration, in the data of the records themselves, a command in a
  locale takes up to 1.4 times as long (measured)*)
structure Carried = Generic_Data
(
  type T = {carried: (unit -> record) list, joined: (record * record option) lazy} option;
  val empty = NONE;
  fun merge _ = NONE;
);

fun read_record context =
  (case Carried.get context of
    SOME {joined, ...} =>
      let val (record, lasting) = Lazy.force joined
      in context |> put_record record |> Lasting.put lasting |> Carried.put NONE end
  | NONE => context);

fun add_record_later make context0 =
  let
    (*what has been joined for another context is taken up*)
    val context =
      (case Carried.get context0 of
        SOME {joined, ...} => if Lazy.is_finished joined then read_record context0 else context0
      | NONE => context0);
    val carried = make :: these (Option.map #carried (Carried.get context));
    val start = (get_record context, Lasting.get context);
    fun join make (record, lasting) =
      let val more = make ()
      in (join_record (record, more), Option.map (fn r => join_record (r, more)) lasting) end;
    val joined = Lazy.lazy (fn () => fold_rev join carried start);
  in Carried.put (SOME {carried = carried, joined = joined}) context end;

fun lasting context0 =
  let val context = read_record context0 in
    (case Lasting.get context of
      SOME record => context |> put_record record |> Lasting.put NONE
    | NONE => context)
  end;



(** blocks of a concept **)

(* what concept provides *)

fun block_of ctxt =
  Concept_Functions.lookup (Proof_Context.theory_of ctxt)
  |> Option.mapPartial (fn {block_of, ...} => block_of ctxt);

fun open_block name thy = #open_block (the (Concept_Functions.lookup thy)) name thy;

(*the block's own level*)
fun block_level lthy =
  block_of lthy |> Option.map (fn name => (name, Local_Theory.target_of lthy));


(* data *)

(*with each block the entries that commands handed over in it, as the block has them; a context
  has them as they were when it was made from the theory*)
structure Block_Records = Generic_Data
(
  type T = record Symreltab.table;
  val empty = Symreltab.empty;
  val merge = Symreltab.join (K join_record);
);

val block_records = Symreltab.dest o Block_Records.get;
val lookup_block = Symreltab.lookup o Block_Records.get;

fun add_block_record name record =
  (Context.theory_map o Block_Records.map)
    (Symreltab.map_default (name, empty_record) (fn record' => join_record (record', record)));

fun record_in NONE context = get_record context
  | record_in (SOME name) context = the_default empty_record (lookup_block context name);

fun map_step_in NONE f = Step_Record.map f
  | map_step_in (SOME name) f =
      (Block_Records.map o Symreltab.map_entry name)
        (fn {walk, step} => {walk = walk, step = f step});

fun enter_entry entry index =
  if Item_Net.member index entry then index else Item_Net.update entry index;

fun enter_index block args =
  not (null args) ? map_step_in block (map_index (fold enter_entry args));

(*built anew, as an item of the net is found by its own terms*)
fun renew_index block changed =
  not (Termtab.is_empty changed) ?
    map_step_in block (map_index (fn index =>
      fold_rev (fn (key, ts) =>
        enter_entry (key, the_default ts (Termtab.lookup changed key)))
        (Item_Net.content index) empty_index));

fun read_block (context as Context.Theory _) = context
  | read_block (context as Context.Proof ctxt) =
      (case Option.mapPartial (lookup_block context) (block_of ctxt) of
        SOME record => add_record record context
      | NONE => context);

(*before a walk that is not the command's writes the record of a proof context*)
fun enter_walk context0 =
  let val context = read_record context0 in
    if Context.cases (K true) (K false) context orelse
      Config.get_generic context Forward_Walk.running orelse
      is_some (Lasting.get context) then context
    else
      let val context' = read_block context
      in Lasting.put (SOME (get_record context')) context' end
  end;

end;
