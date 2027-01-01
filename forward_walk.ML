(*  Title:      forward_walk.ML

The walk of forward application: from the facts handed over, level by level, through what the
steps of the packages hand on. The walk fixes the levels, the order, the counts, the limits and
how far it goes below each fact, and keeps the record of what it has opened; a package supplies
the steps.
*)

signature FORWARD_WALK =
sig
  (*a rule as the walk tells it from another: its proposition, the values in its attribute list that
    can be compared, the rest of its key as text*)
  type rule_key = term * (term list * string)
  val eq_rule_key: rule_key * rule_key -> bool
  structure Rule_Keys: TABLE
  (*a proposition with the indexes of its schematic variables set to zero*)
  val key_of: thm -> term

  (*the loop detection.  A label is for the warning of a loop: what stands there after "by" for the
    rule of a step, and whether that rule may be withheld.  An origin says where a fact handed over
    comes from: the chain of steps that ends at it, or the step that gave prop from the end of a
    chain; the chain begins again where the fact has premises or another conclusion than prop.  The
    keys tell the rules of all packages apart*)
  type label = {text: Proof.context -> string, withheld: bool}
  type chain = label Forward_Loop_Detection.chain
  datatype origin =
    Chain of chain |
    Step of {key: string * int, label: label, rule: thm, from: chain, prop: term}
  val is_result: term -> thm -> bool

  datatype form = By_Hand | Automatic
  datatype depth = First_Layer | Under_Limit | Saturated of int
  type walk
  type step = walk -> Context.generic -> Context.generic
  (*kind: the package; form: its own form, or that of the node that hands it over; one: what one
    result of the step counts, NONE: the step bounds itself; taken: what the step is expected to
    count, NONE: no estimate, and the step; taken gives NONE: the node is dropped, nothing is
    recorded of it and it is not asked again in the walk.  A package passes the same two functions
    with every node of its kind; they hold no theorem.  data: what the package keeps with one
    hand-over, names and terms and no theorem; the walk does not look at it*)
  type node =
   {kind: string, fact: thm, form: form option, data: Any.T option,
    one: thm -> walk -> Context.generic -> int option,
    taken: thm -> walk -> Context.generic -> {all: int option, step: step} option}
  val templatesN: string
  (*a node handed on, id: its kind and proposition; the rules with "!" that handed it on; NONE: its
    chain begins there*)
  type hand = {id: string * term, node: node, bangs: rule_key list, origin: origin option}

  (*for a step.  limit, count and what "curve" compares with are those of the fact handed over; in a
    saturated application and in a walk of one layer the step of another package at another fact has
    its own (but not "one" and "taken" of its node)*)
  val form: walk -> form
  val level: walk -> int
  val zero_steps: walk -> int
  (*whether another package handed the node on at the fact handed over: a fact handed over to the
    templates*)
  val at_entry: walk -> bool
  (*whether the node is a fact handed over itself, at which the rules of its package always begin;
    not where the note of a command applies a list again (is_again)*)
  val is_handed_over: walk -> bool
  val limit: walk -> int
  val count: walk -> int
  val add: walk -> int -> unit
  val curve: walk -> term -> int
  (*the size of the largest proposition at which the curve lets a step begin*)
  val curve_bound: walk -> int
  val left: walk -> unit
  val at_end: walk -> (Context.generic -> Context.generic) -> unit
  (*the walk runs in a context that is not visible.  cond_warning: a warning of the step, given
    where the walk speaks.  is_visible: whether the context of the hand-over that began the walk
    is visible (Context_Position.is_visible_generic), also in a walk that says nothing (is_again,
    at_theory_level)*)
  val cond_warning: walk -> (unit -> string) -> unit
  val is_visible: walk -> bool
  (*whether the step gives the warnings of the form by hand*)
  val speaks_by_hand: walk -> bool
  (*the bound on one instance, a constant; an instance of the rule that was not made, as it is above
    the bound: said when the walk has ended, with the name of the rule, NONE: its proposition*)
  val size_bound: int
  val too_large: walk -> rule_key * (Proof.context -> string option) -> unit
  (*the chain that ends at the part of the node's fact which these moves took out; whether the rule
    of the key, about to be applied at the end of the chain, is withheld: it repeats a loop.  The
    number is the size past which the step applies no rule, where the detection tries no further
    round: curve_bound for a step that counts by the curve*)
  val chain: walk -> thm list * thm -> chain
  val extend: walk -> label Forward_Loop_Detection.step -> chain -> chain
  val loop_at: walk -> Proof.context -> int -> chain -> string * int -> bool
  (*also for the traversals of a package outside a walk.  is_choice: whether the rule of the first
    step of the round is the one to withhold; round_lines: the lines of the round in the warning of
    a loop, print: how a proposition of the round is printed; one_line: in one line, cut after 100
    symbols*)
  val is_choice: theory -> label Forward_Loop_Detection.loop -> bool
  val one_line: Proof.context -> term -> string
  val round_lines: Proof.context -> (term -> string) -> label Forward_Loop_Detection.loop ->
    string list

  (*the record. facts: with each argument its width; with each fact handed over the limit of the
    stop last said, the N of "(limit N)", the N of the saturated form and whether it was handed over
    by hand. nodes: by kind and proposition the nodes opened, what their steps handed on, the origin
    at the first opening.
    reached: the template arguments, each with the facts handed over whose walk reached it*)
  type fact_entry =
   {width: int, stopped: int option, limit: int option, saturated: int option, by_hand: bool}
  type node_entry =
   {fact: thm, handed: hand list, origin: origin option}
  structure Node_Table: TABLE
  type record =
   {facts: fact_entry Termtab.table,
    nodes: node_entry Node_Table.table,
    reached: (thm * Termtab.set) Termtab.table}
  val empty_record: record
  val join_record: record * record -> record
  val get_record: Context.generic -> record
  val put_record: record -> Context.generic -> Context.generic
  val lookup_fact: Context.generic -> term -> fact_entry option
  val lookup_node: Context.generic -> string * term -> node_entry option
  val handed_on: Context.generic -> string * term -> hand list
  val put_limit: term -> int option -> Context.generic -> Context.generic

  (*whether the header of a block is being elaborated; NONE: this Isabelle cannot tell*)
  val is_header: (Proof.context -> bool) option
  val forward_app_limit: int Config.T
  val forward_app_limit_at_context: int Config.T

  (*the tag of an instance: whether its attribute list is still running*)
  val instanceN: string
  val runningN: string

  (*walks. late: a completion; cause: of a completion, what it is for, in the warning where it is
    saturated and cut, up to "because it exceeds the limit"*)
  type options = {late: bool, cause: string option}
  (*from begin_queue on until the walk ends*)
  val running: bool Config.T
  (*what is handed over from here on is queued, as in a running walk; for a run whose context is
    dropped*)
  val begin_queue: Context.generic -> Context.generic
  val begin_walk: options -> (Context.generic -> Context.generic) ->
    Context.generic -> Context.generic
  val together: (Context.generic -> Context.generic) -> Context.generic -> Context.generic
  val hand_over: depth option -> node -> Context.generic -> Context.generic
  val hand_over_chain: {rule: rule_key, bang: bool} -> node -> Context.generic -> Context.generic
  val hand_again: hand list -> Context.generic -> Context.generic
  (*what is handed over inside comes from there*)
  val with_origin: origin -> (Context.generic -> Context.generic) ->
    Context.generic -> Context.generic
  val collect: origin option -> (Context.generic -> 'a * Context.generic) ->
    Context.generic -> ('a * hand list) * Context.generic
  val when_ended: (Context.generic -> Context.generic) -> Context.generic -> Context.generic
  (*for a command and for the completion in a block of a concept, whose context is not kept: their
    walks pass each node of another package that the record has, and speak as on a theory where
    they stop.  From here on the walks in the context keep the nodes that they see, with the facts
    handed over and every argument at which they count; these nodes; the facts handed over in the
    first of these walks and not dropped, in their order, each with how far its walk went and the
    nodes that it opened, passed or reached*)
  val keep_seen: Context.generic -> Context.generic
  val seen: Context.generic -> (string * term) list
  val handed_over: Context.generic -> (term * (depth * Node_Table.set)) list
  (*for the declaration of a command, whose note follows: the nodes of other packages that its walk
    opened*)
  val put_opened: (unit -> (string * term) list) -> Context.generic -> Context.generic
end;

structure Forward_Walk: FORWARD_WALK =
struct

(** nodes **)

type rule_key = term * (term list * string);

fun eq_rule_key ((t, (ts, s)): rule_key, (t', (ts', s'))) =
  s = s' andalso t aconv t' andalso eq_list (op aconv) (ts, ts');

structure Rule_Keys = Table
(
  type key = rule_key;
  val ord =
    prod_ord Term_Ord.fast_term_ord (prod_ord (list_ord Term_Ord.fast_term_ord) fast_string_ord);
);

fun key_of th = Term_Subst.zero_var_indexes (Thm.full_prop_of th);

structure Loop = Forward_Loop_Detection;

type label = {text: Proof.context -> string, withheld: bool};
type chain = label Loop.chain;
datatype origin =
  Chain of chain |
  Step of {key: string * int, label: label, rule: thm, from: chain, prop: term};

fun is_result prop th = Thm.no_prems th andalso key_of th aconv Term_Subst.zero_var_indexes prop;

datatype form = By_Hand | Automatic;
datatype depth = First_Layer | Under_Limit | Saturated of int;

structure Node_Table = Table
(
  type key = string * term;
  val ord = prod_ord fast_string_ord Term_Ord.fast_term_ord;
);

(*an instance that was not made: the rule and its name*)
type not_made = rule_key * (Proof.context -> string option);

(*a fact handed over in the running walk, with its own count.  ordinary: its limit without
  "(saturated N)"; again: see is_again; left, left_ordinary: whether work was left at the limit, and
  whether in a saturated application a step that has a limit of its own (step_root) left work at the
  ordinary one; loops: each with the kind of the node whose step it was stopped in; seen: with each
  node the fact handed over by which it is reached, this one or an entry (item)*)
type root =
 {key: term, size: int, depth: depth, limit: int, ordinary: int, again: bool,
  count: int Unsynchronized.ref, left: bool Unsynchronized.ref,
  left_ordinary: bool Unsynchronized.ref, seen: (thm * term) Node_Table.table Unsynchronized.ref,
  loops: (string * label Loop.loop) list Unsynchronized.ref,
  not_made: not_made list Unsynchronized.ref};

(*what a step sees.  root: the fact handed over, or what step_root gives in its place, then outer is
  the count of that fact; kind: of the node; counted: what is counted at the node, for the widths
  (walk_levels); used: the rules with "!" on the way from the fact handed over; zero_steps: how many
  hand-ons at distance 0 lie behind the node in its level; entry: see at_entry; visible: the walk
  speaks; context_visible: see is_visible*)
datatype walk = Walk of
 {root: root, outer: int Unsynchronized.ref option, counted: int Unsynchronized.ref, kind: string,
  level: int, zero_steps: int, entry: bool, form: form, used: rule_key list,
  origin: origin option, run: Loop.run, visible: bool, by_hand: bool, context_visible: bool,
  ends: ((int * int) * (Context.generic -> Context.generic)) list Unsynchronized.ref};

type step = walk -> Context.generic -> Context.generic;

type node =
 {kind: string, fact: thm, form: form option, data: Any.T option,
  one: thm -> walk -> Context.generic -> int option,
  taken: thm -> walk -> Context.generic -> {all: int option, step: step} option};

val templatesN = "templates";

type hand = {id: string * term, node: node, bangs: rule_key list, origin: origin option};


(* for a step *)

fun form (Walk {form, ...}) = form;
fun level (Walk {level, ...}) = level;
fun zero_steps (Walk {zero_steps, ...}) = zero_steps;
fun at_entry (Walk {entry, ...}) = entry;
fun is_handed_over (Walk {root = {again, ...}, level, zero_steps, ...}) =
  level = 0 andalso zero_steps = 0 andalso not again;
fun limit (Walk {root = {limit, ...}, ...}) = limit;
fun count (Walk {root = {count, ...}, ...}) = ! count;

fun add (Walk {root = {count, ...}, outer, counted, ...}) n =
  List.app (fn r => r := ! r + n) (count :: counted :: the_list outer);

val curve_width = 64;
fun curve (Walk {root = {size, ...}, ...}) t =
  1 + Int.max (0, size_of_term t - size) div curve_width;
fun curve_bound (Walk {root = {size, limit, ...}, ...}) = size + curve_width * limit;

fun left (Walk {root = {left, ...}, ...}) = left := true;

fun at_end (Walk {level, zero_steps, ends, ...}) f =
  Unsynchronized.change ends (cons ((level, zero_steps), f));

fun cond_warning (Walk {visible, ...}) msg = if visible then warning (msg ()) else ();
fun is_visible (Walk {context_visible, ...}) = context_visible;

fun speaks_by_hand (Walk {by_hand, form, ...}) = by_hand andalso form = By_Hand;

val size_bound = 100000;
fun too_large (Walk {root = {not_made, ...}, ...}) = Unsynchronized.change not_made o cons;


(* the loop detection *)

fun chain (Walk {origin, run, ...}) (moves, part) =
  let val prop = Envir.beta_eta_contract (Thm.prop_of part) in
    (case origin of
      NONE => Loop.start prop
    | SOME (Chain chain) => if null moves then chain else Loop.restart prop chain
    | SOME (Step {key, label, rule, from, ...}) =>
        Loop.extend run {key = key, label = label, rule = rule, moves = moves, prop = prop} from)
  end;

fun extend (Walk {run, ...}) = Loop.extend run;

(*concept's choice of the rule of a round that is withheld: the first step of the round, if it put a
  node above what grows inside the terms, and joined what grows with other terms where any step did;
  or if no step put such a node*)
fun is_choice thy (loop as {round, ...}: label Loop.loop) =
  (case Loop.round_origins thy loop of
    NONE => true
  | SOME {writers, joiners} =>
      let
        val may_withhold = filter (fn i => #withheld (#label (nth round (i - 1))));
        val (writers', joiners') = apply2 may_withhold (writers, joiners);
      in
        null writers' orelse
        member (op =) writers' 1 andalso (null joiners' orelse member (op =) joiners' 1)
      end);

(*asked for the step of another package in every form, since it is under a limit in every form; for
  a template step not below a fact handed over with its first layer only, where each way ends by
  itself.
  bound: of the detection, past which it tries no further round: the largest proposition at which
  the step applies a rule*)
fun loop_at (Walk {root = {depth, loops, ...}, kind, run, ...}) ctxt bound chain key =
  (kind <> templatesN orelse depth <> First_Layer) andalso
  (case
    Loop.find_loop ctxt run {bound = bound, accept = is_choice (Proof_Context.theory_of ctxt)}
      chain key
   of
    SOME loop => (Unsynchronized.change loops (cons (kind, loop)); true)
  | NONE => false);


(** the record **)

(* tables *)

type fact_entry =
 {width: int, stopped: int option, limit: int option, saturated: int option, by_hand: bool};

type node_entry =
 {fact: thm, handed: hand list, origin: origin option};

type record =
 {facts: fact_entry Termtab.table,
  nodes: node_entry Node_Table.table,
  reached: (thm * Termtab.set) Termtab.table};

val empty_record: record =
  {facts = Termtab.empty, nodes = Node_Table.empty, reached = Termtab.empty};

fun merge_max (SOME m, SOME n) = SOME (Int.max (m, n))
  | merge_max args = merge_options args;

(*an entry that two theories have from a common ancestor is one value and stays, with its part of
  the table*)
fun join_fact _ (a: fact_entry, b: fact_entry): fact_entry =
  if pointer_eq (a, b) then raise Termtab.SAME
  else
   {width = Int.max (#width a, #width b), stopped = merge_max (#stopped a, #stopped b),
    limit = merge_options (#limit a, #limit b),
    saturated = merge_max (#saturated a, #saturated b), by_hand = #by_hand a orelse #by_hand b};

(*each node once, by its first hand-on and in their order; the rules with "!" of all its hand-ons
  are joined*)
fun join_hands (hands: hand list) =
  let
    fun join (b: hand) (a: hand): hand =
      {id = #id a, node = #node a, bangs = Library.merge eq_rule_key (#bangs a, #bangs b),
        origin = #origin a};
    fun add (i, hand) = Node_Table.map_default (#id hand, (i, hand)) (apsnd (join hand));
  in
    Node_Table.build (fold_index add hands) |> Node_Table.dest |> map #2
    |> sort (int_ord o apply2 #1) |> map #2
  end;

fun join_node _ (a: node_entry, b: node_entry): node_entry =
  if pointer_eq (a, b) then raise Node_Table.SAME
  else {fact = #fact a, handed = join_hands (#handed a @ #handed b), origin = #origin a};

fun join_reached _ (a as (th, roots), b as (_: thm, roots')) =
  if pointer_eq (a, b) then raise Termtab.SAME
  else (th, Termtab.merge (K true) (roots, roots'));

fun join_record (a: record, b: record): record =
 {facts = Termtab.join join_fact (#facts a, #facts b),
  nodes = Node_Table.join join_node (#nodes a, #nodes b),
  reached = Termtab.join join_reached (#reached a, #reached b)};


(* data *)

structure Record = Generic_Data
(
  type T = record;
  val empty = empty_record;
  val merge = join_record;
);

val get_record = Record.get;
val put_record = Record.put;

fun map_facts f = Record.map (fn {facts, nodes, reached} =>
  {facts = f facts, nodes = nodes, reached = reached});
fun map_nodes f = Record.map (fn {facts, nodes, reached} =>
  {facts = facts, nodes = f nodes, reached = reached});
fun map_reached f = Record.map (fn {facts, nodes, reached} =>
  {facts = facts, nodes = nodes, reached = f reached});

val lookup_fact = Termtab.lookup o #facts o Record.get;
val lookup_node = Node_Table.lookup o #nodes o Record.get;

val no_fact: fact_entry =
  {width = 0, stopped = NONE, limit = NONE, saturated = NONE, by_hand = false};
fun fact_entry context = the_default no_fact o lookup_fact context;
fun map_fact key f = map_facts (Termtab.map_default (key, no_fact) f);

fun handed_on context = these o Option.map #handed o lookup_node context;

fun forget_fact key = map_facts (Termtab.delete_safe key);

fun put_limit key limit =
  map_fact key (fn {width, stopped, saturated, by_hand, ...} =>
    {width = width, stopped = stopped, limit = limit, saturated = saturated, by_hand = by_hand});


(* the running walk *)

(*queue: the hand-overs made while a step runs or inside "together", the latest first; later:
  what is to be done when the walk has ended*)
structure Running = Generic_Data
(
  type T =
   {queue: (hand * depth option) list, later: (Context.generic -> Context.generic) list} option;
  val empty = NONE;
  fun merge _ = NONE;
);

(*where the facts handed over now come from; a walk begins with NONE*)
structure Origin = Generic_Data
(
  type T = origin option;
  val empty = NONE;
  fun merge _ = NONE;
);

val running =
  Config.declare_bool ("template_rules_running", \<^here>) (is_some o Running.get);
val begin_queue = Running.put (SOME {queue = [], later = []});

fun map_queue f =
  (Running.map o Option.map) (fn {queue, later} => {queue = f queue, later = later});

fun queue_of context =
  (case Running.get context of SOME {queue, ...} => queue | NONE => []);

fun when_ended f context =
  if Config.get_generic context running then
    (Running.map o Option.map) (fn {queue, later} => {queue = queue, later = f :: later}) context
  else f context;

(*NONE: not kept; facts: those handed over, NONE: no walk has ended yet*)
structure Seen = Generic_Data
(
  type T = {nodes: Node_Table.set, facts: (term * (depth * Node_Table.set)) list option} option;
  val empty = NONE;
  fun merge _ = NONE;
);

val keep_seen = Seen.put (SOME {nodes = Node_Table.empty, facts = NONE});
(*also in the completion in a block of a concept*)
val is_command = is_some o Seen.get;
fun seen context =
  (case Seen.get context of SOME {nodes, ...} => Node_Table.keys nodes | NONE => []);
val handed_over = these o Option.mapPartial #facts o Seen.get;

(*those of put_opened, each until the note of the command has applied a list there: see is_again*)
structure Opened = Generic_Data
(
  type T = Node_Table.set lazy;
  val empty = Lazy.value Node_Table.empty;
  fun merge _ = empty;
);

fun put_opened ids = Opened.put (Lazy.lazy (Node_Table.make_set o ids));
fun forget_opened id = Opened.map (Lazy.map_finished (Node_Table.remove_set id));



(** the walk **)

(* options *)

val forward_app_limit = Attrib.setup_config_int \<^binding>\<open>forward_app_limit\<close> (K 100);

val forward_app_limit_at_context =
  Attrib.setup_config_int \<^binding>\<open>forward_app_limit_at_context\<close> (K 500);

(*the flag that "context ... begin" sets while it elaborates its header*)
val is_header =
  @{optional_feature Proof_Context.is_header :: \<open>Proof.context -> bool\<close>}
    (Context.the_global_context ());
val in_header = Context.cases (K false) (the_default (K false) is_header);

fun option_limit context =
  Config.get_generic context
    (if in_header context then forward_app_limit_at_context else forward_app_limit);


(* tags *)

val instanceN = "template_instance";
val runningN = "running";

fun list_running th = Properties.get (Thm.get_tags th) instanceN = SOME runningN;


(* items *)

(*counted: what the walk counts at the node, and when it has ended also what it counted below; up:
  that of the node that handed this one on, NONE: a fact handed over; above: the arguments of the
  nodes on the way before this one; behind: a template step lies on the way from the fact handed
  over, those at distance 0 not counted; entry: where the fact handed over is a node of another
  package, the template node, on the way or this one, that the step at that fact handed on: an entry
  is a fact handed over to the templates*)
type item =
 {id: string * term, node: node, origin: origin option, root: root,
  counted: int Unsynchronized.ref, up: int Unsynchronized.ref option, above: Termtab.set,
  form: form, used: rule_key list, behind: bool, zero_steps: int, entry: term option};

fun is_entry ({id = (_, key), entry, ...}: item) =
  (case entry of SOME key' => key aconv key' | NONE => false);

fun is_seen ({id, root, ...}: item) = Node_Table.defined (! (#seen root)) id;
fun see ({id, root, node, entry, ...}: item) =
  Unsynchronized.change (#seen root)
    (Node_Table.update (id, (#fact node, the_default (#key root) entry)));

(*what a node handed on: at distance 0 where a rule with "!" handed it on that is not used on the
  way; every rule with "!" that handed it on then counts as used behind it*)
fun child (item: item) ({id as (kind, key), node, bangs, origin}: hand) =
  let
    val zero = exists (not o member eq_rule_key (#used item)) bangs;
    val is_handed_over = is_none (#up item);
    val item': item =
     {id = id, node = node, origin = origin, root = #root item,
      counted = Unsynchronized.ref 0, up = SOME (#counted item),
      above = Termtab.insert_set (#2 (#id item)) (#above item),
      form = the_default (#form item) (#form node),
      used = if zero then fold (insert eq_rule_key) bangs (#used item) else #used item,
      behind = #behind item orelse #kind (#node item) = templatesN andalso not zero,
      zero_steps = if zero then #zero_steps item + 1 else 0,
      entry =
        if is_handed_over andalso #kind (#node item) <> templatesN andalso kind = templatesN
        then SOME key else #entry item};
  in (item', zero) end;

(*by the record: the nodes at distance 0 from a node, each once, the latest first, and what else
  they and the node itself handed on*)
fun at_zero context (item: item) =
  let
    fun collect (item: item) =
      handed_on context (#id item) |> fold (fn hand => fn (visited, (zeros, others)) =>
        let val (item' as {id, ...}, zero) = child item hand in
          if not zero then (visited, (zeros, item' :: others))
          else if Node_Table.defined visited id then (visited, (zeros, others))
          else collect item' (Node_Table.insert_set id visited, (item' :: zeros, others))
        end);
  in #2 (collect item (Node_Table.make_set [#id item], ([], []))) end;

(*what a node and the nodes at distance 0 from it have to do; NONE: no estimate*)
fun estimate take context item taken =
  let
    fun all_of NONE = SOME 0
      | all_of (SOME {all, step = _}) = all;
    fun add item' =
      Option.mapPartial (fn n => Option.map (Integer.add n) (all_of (take item' context)));
    val all = all_of taken;
  in if is_none all then NONE else fold_rev add (#1 (at_zero context item)) all end;


(* messages *)

fun print_fact context key = Syntax.string_of_term (Context.proof_of context) key;

(*cut after 100 symbols, with the number of all*)
fun one_line ctxt t =
  let
    val s =
      Pretty.unformatted_string_of (Syntax.pretty_term ctxt t) |> Protocol_Message.clean_output;
    val syms = Symbol.explode s;
  in
    if length syms <= 100 then s
    else implode (take 100 syms) ^ "\<dots> (" ^ string_of_int (length syms) ^ " symbols)"
  end;

fun round_lines ctxt print ({domain, image, start, round}: label Loop.loop) =
  let
    val (domain', image') = apply2 (one_line ctxt) (domain, image);
    (*a round that changes types only prints domain and image alike: what becomes of each type
      variable*)
    val types =
      if domain' <> image' then []
      else
        Vartab.dest (#1 (Pattern.first_order_match (Proof_Context.theory_of ctxt)
          (domain, image) (Vartab.empty, Vartab.empty)))
        handle Pattern.MATCH => [];
    fun type_line (a, (S, T)) =
      let val show = quote o Syntax.string_of_typ ctxt in
        if T = TVar (a, S) then NONE
        else SOME ("    the type " ^ show (TVar (a, S)) ^ " becomes " ^ show T)
      end;
  in
    ["  the round:", "    " ^ print start] @
    map (fn {label = {text, ...}, prop, ...} => "    by " ^ text ctxt ^ ": " ^ print prop) round @
    ["  in general: " ^ quote domain' ^ " becomes " ^ quote image'] @
    map_filter type_line types
  end;

fun saturated_error context key limit =
  error ("Failed to saturate the template application to the following fact\n  " ^
    quote (print_fact context key) ^ "\nbecause it exceeds the limit " ^ string_of_int limit ^
    "; nothing is instantiated. Use (saturated N) to raise the limit");

fun cut_warning context key cause limit =
  warning ("Failed to complete the saturated template application to the following fact\n  " ^
    quote (print_fact context key) ^ "\n" ^ cause ^ "because it exceeds the limit " ^
    string_of_int limit ^ "; the instances up to the limit are kept. Use template_instantiation \
      \(saturated N) to raise the limit");

(*one warning for each fact handed over whose walk stopped a round, as the stop is per fact*)
fun loop_warning context key loops =
  let
    val ctxt = Context.proof_of context;
    val n = length loops;
    val stopped =
      if n = 1 then
        "stopped a loop of rules after one round: repeated, the round below would make larger \
          \and larger facts without end"
      else
        "stopped loops of rules after one round, at " ^ string_of_int n ^
          " places: repeated, each round below would make larger and larger facts without end";
    val more =
      if n <= 3 then []
      else ["  and " ^ string_of_int (n - 3) ^ " more " ^ (if n = 4 then "place" else "places")];
  in
    warning (cat_lines
      (["The forward application to the following fact", "  " ^ quote (print_fact context key),
          stopped] @
        maps (round_lines ctxt (one_line ctxt)) (take 3 loops) @ more))
  end;

(*one warning for each fact handed over.  A rule by its name, or by its proposition on a line of its
  own; three rules or more one per line, and so are two of which one has no name; "31 times" at a
  rule without a name stands behind its proposition*)
fun bound_warning context key not_made =
  let
    val ctxt = Context.proof_of context;
    val rules = distinct (eq_rule_key o apply2 #1) not_made;
    val times =
      (case length not_made of
        1 => ""
      | n => if length rules = 1 then string_of_int n ^ " times " else "");
    fun line s = "\n  " ^ s;
    fun print ((prop, _), name) =
      quote (case name ctxt of SOME a => a | NONE => print_fact context prop);
    val which =
      (case map (fn rule => (print rule, is_some (#2 rule ctxt))) rules of
        [(a, true)] => "template rule " ^ a ^ " "
      | [(a, false)] => "the template rule" ^ line a ^ "\n"
      | [(a, true), (b, true)] => "template rules " ^ a ^ " and " ^ b ^ " "
      | printed =>
          let val n = length printed in
            string_of_int n ^ " template rules" ^ implode (map (line o #1) (take 5 printed)) ^
              (if n > 5 then line ("and " ^ string_of_int (n - 5) ^ " more") else "") ^ "\n"
          end);
  in
    warning ("Failed to apply " ^ which ^ times ^ "to the following fact" ^
      line (quote (print_fact context key)) ^ "\nbecause the " ^
      (if length not_made = 1 then "result is" else "results are") ^
      " too large (term size > " ^ string_of_int size_bound ^ ")")
  end;

(*the limit is named where it is raised.  written: the user wrote the attribute at the fact, which
  was handed over by hand or has the N of "(limit N)"; then, in a proof and in the header of a
  block, the attribute is named.  Else the option that the walk read, as on a theory and at the
  command, where the attribute cannot be written*)
fun stop_warning context written key limit =
  let
    val names_option =
      not written orelse Context.cases (K true) (K false) context orelse is_command context;
    val option = if in_header context then forward_app_limit_at_context else forward_app_limit;
    val way =
      if names_option then "declare [[" ^ Config.name_of option ^ " = N]]"
      else "apply_templates (limit N)";
  in
    warning ("Failed to complete the forward application to the following fact\n  " ^
      quote (print_fact context key) ^ "\nbecause it exceeds the limit " ^ string_of_int limit ^
      "; the facts made up to the limit are kept. Use " ^ way ^ " to raise the limit")
  end;

(*where a walk speaks: the context of the hand-over that begins it; the form by hand only in a proof
  context, and not in a completion*)
fun speaks (Context.Proof ctxt) = Context_Position.is_really_visible ctxt
  | speaks (Context.Theory thy) = Context_Position.is_visible_global thy;

(*at theory level Isabelle applies a declaration to the theory and to proof contexts of the local
  theory whose target it is, which end with the command.  A walk that a hand-over without a depth
  begins there does what the one on the theory does, one layer, and says nothing: that one speaks.
  The context of "context ... begin", which has a scope of its own, lasts until the end of the block
  and has the table of a context*)
fun at_theory_level (Context.Proof ctxt) =
      Named_Target.is_theory ctxt andalso is_none (Proof_Context.get_scope ctxt) andalso
      not (Variable.is_body ctxt orelse Proof_Context.is_stmt ctxt)
  | at_theory_level (Context.Theory _) = false;

fun default_depth context =
  if Context.cases (K true) (K false) context orelse at_theory_level context
  then First_Layer else Under_Limit;

fun speech late context =
  let
    val visible = speaks context;
    val by_hand = visible andalso not late andalso Context.cases (K false) (K true) context;
  in {visible = visible, by_hand = by_hand} end;


(* the facts handed over *)

(*the note of the command applies the list of an instance again: the walk of the command has applied
  it before and opened the instance as a node of the package to which the list hands it.  The first
  walk that the note begins there is no second hand-over: it counts from 0, its chain is that of
  the record, it says nothing and it writes no widths.  For another instance with the same fact, of
  this command or of a later one, the walk is that of any hand-over*)
fun is_again late context ({id, node, ...}: hand) =
  not late andalso list_running (#fact node) andalso
    Node_Table.defined (Lazy.force (Opened.get context)) id;

(*one fact has one depth in a walk; nothing is defined for two*)
fun make_root late context (hand as {id = (_, key), node, ...}: hand, depth): root =
  let
    val {width, limit, ...} = fact_entry context key;
    val again = is_again late context hand;
    val depth' =
      if not late andalso list_running (#fact node) then First_Layer
      else (case depth of SOME d => d | NONE => default_depth context);
    val ordinary = the_default (option_limit context) limit;
  in
   {key = key, size = size_of_term (Thm.prop_of (#fact node)), depth = depth',
    limit = (case depth' of Saturated n => n | _ => ordinary), ordinary = ordinary, again = again,
    count = Unsynchronized.ref (if again then 0 else width), left = Unsynchronized.ref false,
    left_ordinary = Unsynchronized.ref false, seen = Unsynchronized.ref Node_Table.empty,
    loops = Unsynchronized.ref [], not_made = Unsynchronized.ref []}
  end;

fun root_item late (root: root) ({id, node, origin, ...}: hand): item =
 {id = id, node = node, origin = origin, root = root,
  counted = Unsynchronized.ref 0, up = NONE, above = Termtab.empty,
  form = the_default Automatic (#form node), used = [],
  behind = not late andalso list_running (#fact node), zero_steps = 0, entry = NONE};

(*in a saturated application and in a walk of one layer the step of another package has a count and
  a limit of its own, except at the fact handed over itself: the count begins at the width of its
  fact; the limit is the ordinary one of the fact handed over, or the count at which N is used up,
  where that comes first.  What the step leaves is left at that one of the two (in a walk of one
  layer they are one); its loops and what it does not make are said for the fact handed over.  The
  second value: the count of that fact, to which "add" goes too*)
fun step_root context ({id = (kind, key), node, up, root, ...}: item) =
  let
    val {depth, ordinary, again, count, left, left_ordinary, seen, loops, not_made, ...} = root;
  in
    if kind = templatesN orelse is_none up orelse depth = Under_Limit then (root, NONE)
    else
      let
        val {width, ...} = fact_entry context key;
        val used_up = (case depth of Saturated n => width + n - ! count | _ => ordinary);
        val is_used_up_first = width < ordinary andalso used_up < ordinary;
        val own: root =
         {key = key, size = size_of_term (Thm.prop_of (#fact node)), depth = Under_Limit,
          limit = if is_used_up_first then used_up else ordinary, ordinary = ordinary,
          again = again, count = Unsynchronized.ref width,
          left = if is_used_up_first orelse depth = First_Layer then left else left_ordinary,
          left_ordinary = left_ordinary, seen = seen, loops = loops, not_made = not_made};
      in (own, SOME count) end
  end;


(* the levels *)

fun walk_levels context_visible {visible, by_hand} (items: item list) context0 =
  let
    (*the nodes that the walk has gone to, latest first, so each before the one that handed it on*)
    val gone = Unsynchronized.ref ([]: item list);
    val ends = Unsynchronized.ref ([]: ((int * int) * (Context.generic -> Context.generic)) list);
    val opened = Unsynchronized.ref Node_Table.empty;
    val dropped = Unsynchronized.ref Node_Table.empty;
    val run = Loop.new_run ();

    fun is_opened ({id, ...}: item) = Node_Table.defined (! opened) id;

    (*the chain of an argument is that of the step that first opened it, kept with the argument and
      not read on the way of the walk, but at a fact handed over it begins; not where the note
      applies a list again (is_again)*)
    fun origin_of context ({id, up, origin, root, ...}: item) =
      (case lookup_node context id of
        SOME {origin = origin', ...} =>
          if is_none up andalso not (#again root) then origin else origin'
      | NONE => origin);

    fun make_walk (root, outer) lev (item: item) context =
      let val {id = (kind, _), counted, form, used, zero_steps, ...} = item in
        Walk {root = root, outer = outer, counted = counted, kind = kind, level = lev,
          zero_steps = zero_steps, entry = is_entry item, form = form, used = used,
          origin = origin_of context item, run = run, visible = visible, by_hand = by_hand,
          context_visible = context_visible, ends = ends}
      end;
    fun walk_at lev (item: item) = make_walk (#root item, NONE) lev item;

    fun transferred context ({node, ...}: item) = Thm.transfer'' context (#fact node);
    fun take lev (item: item) context =
      if Node_Table.defined (! dropped) (#id item) then NONE
      else
        #taken (#node item) (transferred context item) (walk_at lev item context) context
        |> tap (fn taken =>
          if is_none taken then Unsynchronized.change dropped (Node_Table.insert_set (#id item))
          else ());
    fun count_one lev item context =
      #one (#node item) (transferred context item) (walk_at lev item context) context;

    fun fits ({root, ...}: item) one =
      (case one of NONE => true | SOME n => ! (#count root) + n <= #limit root);

    (*at a fact of the first layer the limit refuses no template step, the entries that another
      package handed on included*)
    fun is_free ({root, node, ...}: item) =
      #depth root = First_Layer andalso #kind node = templatesN;

    (*at a fact of the first layer no template node is opened behind a template step*)
    fun is_shut ({root, node, behind, ...}: item) =
      #depth root = First_Layer andalso #kind node = templatesN andalso behind;

    fun take_up lev context item =
      if is_seen item then NONE else (see item; SOME (item, take lev item context));

    (*for a node below the facts handed over: these begin whatever the limit*)
    fun prepare lev context (item, taken) =
      let
        val est = estimate (take lev) context item taken;
        val one =
          if is_free item orelse est = SOME 0 then NONE else count_one lev item context;
      in {item = item, taken = taken, one = one, est = est} end;

    (*one step*)
    fun run_step lev (item: item) step context =
      let
        val _ = Unsynchronized.change opened (Node_Table.insert_set (#id item));
        val walk = make_walk (step_root context item) lev item context;
        val context' = context |> map_queue (K []) |> step walk;
        val origin0 =
          (case lookup_node context (#id item) of
            SOME {origin, ...} => origin
          | NONE => #origin item);
        val handed = join_hands (handed_on context' (#id item) @ rev (map #1 (queue_of context')));
        val entry =
         {fact = Thm.trim_context (#fact (#node item)), handed = handed, origin = origin0};
      in context' |> map_queue (K []) |> map_nodes (Node_Table.update (#id item, entry)) end;

    (*a node begins or is passed, then what is at distance 0 from it, the nearer first; what else it
      handed on is of the next level. A node that is dropped is passed: what it handed on in earlier
      walks is taken up.  What the step of another package does in the walk of a command, or of the
      completion in a block of a concept, stays by the note alone, which follows only the instances
      that the walk makes: there a node of that package that the record has is passed.  An entry is
      opened as a fact handed over is, also where nothing is due at it.  next: the next level,
      latest first*)
    fun go lev queue (res as (context, next)) =
      if Queue.is_empty queue then res
      else
        let
          val ((item: item, taken), todo) = Queue.dequeue queue;
          val _ = Unsynchronized.change gone (cons item);
          val passed =
            is_opened item orelse
            is_command context0 andalso #kind (#node item) <> templatesN andalso
              is_some (lookup_node context (#id item)) orelse
            (case taken of
              NONE => true
            | SOME {all, ...} =>
                all = SOME 0 andalso (lev > 0 andalso not (is_entry item) orelse
                  #zero_steps item > 0 orelse is_some (lookup_node context (#id item))));
          val context' =
            if passed then context else run_step lev item (#step (the taken)) context;
          val (zeros, others) =
            List.partition #2 (map (child item) (handed_on context' (#id item)));
          val todo' = map_filter (take_up lev context' o #1) zeros;
        in go lev (fold Queue.enqueue todo' todo) (context', fold (cons o #1) others next) end;

    fun go_from lev todo = go lev (fold Queue.enqueue todo Queue.empty);

    fun visit lev {item, taken, one, est = _} (left_over, res) =
      if fits item one then (left_over, go_from lev [(item, taken)] res)
      else (item :: left_over, res);

    (*a node refused for the count, looked at once more when the level is done; where it is left,
      what it handed on in earlier walks is taken up*)
    fun look_again lev (item: item) (context, next) =
      if is_opened item then go_from lev [(item, take lev item context)] (context, next)
      else
        let val (zeros, others) = at_zero context item in
          #left (#root item) := true;
          Unsynchronized.change gone (append (zeros @ [item]));
          (context, others @ next)
        end;

    (*the smaller estimate first, none last*)
    val est_ord = rev_order o option_ord (rev_order o int_ord);

    fun levels _ [] context = context
      | levels lev items context =
          let
            val nodes = map_filter (take_up lev context) (filter_out is_shut items);
            val (left_over, res) =
              if lev = 0 then ([], go_from lev nodes (context, []))
              else
                fold (visit lev) (sort (est_ord o apply2 #est) (map (prepare lev context) nodes))
                  ([], (context, []));
            val (context', next) = fold (look_again lev) (rev left_over) res;
          in levels (lev + 1) (rev next) context' end;
    val context1 = levels 0 items context0;

    (*the widths: what is counted at a node counts once at every argument on its way from the fact
      handed over; summed here, by the nodes and then by argument, and not in "add", where a chain
      would cost by the square of its depth.  Where an argument has two nodes on one way, as where
      another package hands its fact on to the templates, the first has the sum of both*)
    val _ =
      ! gone |> List.app (fn {counted, up, ...}: item =>
        Option.app (fn r => r := ! r + ! counted) up);
    val added =
      Termtab.build (! gone |> fold (fn {id = (_, key), counted, above, ...}: item =>
        (! counted > 0 andalso not (Termtab.defined above key)) ?
          Termtab.map_default (key, 0) (fn n => n + ! counted)));
  in ((added, rev (! ends), ! dropped), context1) end;


(* one walk *)

type options = {late: bool, cause: string option};

(*stop_said: the limit of the stop that the walk says of a fact handed over, if any*)
fun record_walk stop_said added dropped by_hand_facts (roots: root list) =
  let
    fun record_width n ({width, stopped, limit, saturated, by_hand}: fact_entry) =
      {width = width + n, stopped = stopped, limit = limit, saturated = saturated,
        by_hand = by_hand};
    fun record_stop (root: root) ({width, stopped, limit, saturated, by_hand}: fact_entry) =
     {width = width,
      stopped =
        if ! (#left root) orelse ! (#left_ordinary root) then merge_max (stopped, stop_said root)
        else if is_some stopped andalso #limit root > the stopped then NONE
        else stopped,
      limit = limit,
      saturated =
        merge_max (saturated, case #depth root of Saturated n => SOME n | _ => NONE),
      by_hand = by_hand orelse Termtab.defined by_hand_facts (#key root)};
    fun record_reached (id as (kind, t), (th, key)) =
      (kind = templatesN andalso not (Node_Table.defined dropped id)) ?
        Termtab.map_default (t, (Thm.trim_context th, Termtab.empty))
          (apsnd (Termtab.insert_set key));
  in
    Termtab.fold (fn (key, n) => map_fact key (record_width n)) added #>
    fold (fn root => map_fact (#key root) (record_stop root)) roots #>
    map_reached (fold (fn {seen, ...} => Node_Table.fold record_reached (! seen)) roots)
  end;

fun run_walk ({late, cause}: options) handed context0 =
  let
    fun add_root hand (table, roots) =
      let val root = make_root late context0 hand in
        if Termtab.defined table (#key root) then (table, roots)
        else (Termtab.update (#key root, root) table, root :: roots)
      end;
    val (root_table, roots) = fold add_root handed (Termtab.empty, []) ||> rev;
    val items =
      handed |> map (fn (hand, _) =>
        root_item late (the (Termtab.lookup root_table (#2 (#id hand)))) hand);

    val again = forall #again roots;
    val ends_with_command =
      not late andalso forall (is_none o #2) handed andalso at_theory_level context0;
    val speech as {visible, ...} =
      if again orelse ends_with_command then {visible = false, by_hand = false}
      else speech late context0;

    (*the whole walk runs in a context that is not visible, the steps of every package included;
      what a step has to say it says by cond_warning; is_visible tells it what the context was*)
    val ((added, ends, dropped), context1) =
      walk_levels (Context_Position.is_visible_generic context0) speech items
        (context0 |> Context_Position.set_visible_generic false |> Origin.put NONE);

    (*of a fact that is dropped, and was not opened before, nothing is recorded, nor the N of its
      "(limit N)"*)
    val dropped_facts =
      Termtab.build (items |> fold (fn {id, ...} =>
        Node_Table.defined dropped id ? Termtab.insert_set (#2 id)));
    fun is_unopened ({key, ...}: root) =
      Termtab.defined dropped_facts key andalso
      not (Node_Table.exists (fn ((_, key'), _) => key' aconv key) (#nodes (get_record context1)));
    val (unopened, roots') = List.partition is_unopened roots;

    (*what a completion cuts at a saturated fact is said whatever the visibility: the fact is not
      whole*)
    fun is_always_said ({depth, ...}: root) =
      late andalso (case depth of Saturated _ => true | _ => false);
    fun stop_said (root as {limit, ordinary, left, left_ordinary, ...}: root) =
      if ! left andalso (visible orelse is_always_said root) then SOME limit
      else if ! left_ordinary andalso visible then SOME ordinary
      else NONE;

    val by_hand_facts =
      Termtab.build (items |> fold (fn {id = (kind, key), form, ...} =>
        (kind = templatesN andalso form = By_Hand) ? Termtab.insert_set key));

    val stopped = filter (! o #left) roots';
    val _ =
      if late then ()
      else
        stopped |> List.app
          (fn {key, depth = Saturated n, ...} => saturated_error context0 key n | _ => ());
    fun say_stop_at key limit =
      let
        val {stopped, limit = recorded, ...} = fact_entry context0 key;
        val said = (case stopped of SOME n => limit <= n | NONE => false);
        val written = is_some recorded orelse Termtab.defined by_hand_facts key;
      in if visible andalso not said then stop_warning context0 written key limit else () end;
    fun say_stop ({key, depth, limit, ...}: root) =
      (case (cause, depth) of
        (SOME what, Saturated _) => cut_warning context0 key what limit
      | _ => say_stop_at key limit);
    fun say_stop_ordinary ({key, ordinary, left_ordinary, ...}: root) =
      if ! left_ordinary then say_stop_at key ordinary else ();

    (*of the rounds cut at a saturated fact those that a template step cut are always said*)
    fun say_loops (root as {key, loops, ...}: root) =
      let
        val said =
          ! loops |> filter (fn (kind, _) =>
            visible orelse is_always_said root andalso kind = templatesN);
      in if null said then () else loop_warning context0 key (rev (map #2 said)) end;

    fun say_not_made ({key, not_made, ...}: root) =
      if null (! not_made) orelse not visible then ()
      else bound_warning context0 key (rev (! not_made));

    (*a node passed for what it handed on is not seen, but what is opened behind it counts at it*)
    val insert_seen =
      Termtab.fold (fn (key, _) => Node_Table.insert_set (templatesN, key)) added #>
      fold (Node_Table.insert_set o #id) items #>
      fold (fn {seen, ...} => Node_Table.fold (Node_Table.insert_set o #1) (! seen)) roots;
    fun seen_by ({key, depth, seen, ...}: root) =
      (key, (depth,
        Node_Table.build (! seen |> Node_Table.fold (fn (id, _) =>
          not (Node_Table.defined dropped id) ? Node_Table.insert_set id))));
    fun facts_seen () = map seen_by (filter_out (Termtab.defined dropped_facts o #key) roots);

    val later = (case Running.get context1 of SOME {later, ...} => rev later | NONE => []);
  in
    context1
    |> Running.put NONE
    |> fold (forget_fact o #key) unopened
    |> record_walk stop_said (if again then Termtab.empty else added) dropped by_hand_facts roots'
    |> fold (fn {id, root = {again, ...}, ...} => again ? forget_opened id) items
    |> (Seen.map o Option.map) (fn {nodes, facts} =>
        {nodes = insert_seen nodes, facts = merge_options (facts, SOME (facts_seen ()))})
    (*the deeper levels first; within a level more hand-ons at distance 0 first*)
    |> fold #2 (sort (prod_ord int_ord int_ord o swap o apply2 #1) ends)
    |> tap (fn _ =>
        (List.app say_stop stopped; List.app say_stop_ordinary roots'; List.app say_loops roots';
         List.app say_not_made roots'))
    |> Context_Position.restore_visible_generic context0
    |> fold I later
  end;


(* handing over *)

fun begin_walk options f context =
  if Config.get_generic context running then f context
  else
    let val context' = context |> begin_queue |> f
    in run_walk options (rev (queue_of context')) (map_queue (K []) context') end;

(*in a running walk "together f" is "f"*)
fun together f = begin_walk {late = false, cause = NONE} f;

fun enqueue {kind, fact, form, data, one, taken} bangs depth context =
  let
    val node =
     {kind = kind, fact = Thm.trim_context fact, form = form, data = data, one = one,
      taken = taken};
    val origin =
      (case Origin.get context of
        SOME (Step {from, prop, ...}) =>
          if is_result prop fact then Origin.get context
          else SOME (Chain (Loop.restart (Envir.beta_eta_contract (Thm.prop_of fact)) from))
      | origin => origin);
    val hand = {id = (kind, key_of fact), node = node, bangs = bangs, origin = origin};
  in map_queue (cons (hand, depth)) context end;

(*depth: how far the walk goes below the fact, NONE: one layer at theory level, under the limit
  elsewhere (default_depth); no effect in a running walk*)
fun hand_over depth node = together (enqueue node [] depth);

fun hand_over_chain {rule, bang} node = enqueue node (if bang then [rule] else []) NONE;

fun hand_again hands = map_queue (fold (fn hand => cons (hand, NONE)) hands);

fun with_origin origin f context =
  context |> Origin.put (SOME origin) |> f |> Origin.put (Origin.get context);

(*what f hands on in a running walk*)
fun collect origin f context =
  let
    val queue = queue_of context;
    val (x, context') = context |> map_queue (K []) |> Origin.put origin |> f;
    val queue' = queue_of context';
  in
    ((x, rev (map #1 queue')),
      context' |> map_queue (K (queue' @ queue)) |> Origin.put (Origin.get context))
  end;

end;
