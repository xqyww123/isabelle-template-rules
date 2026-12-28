(*  Title:      template_instantiation.ML

The command template_instantiation in a local theory: one walk, its record carried by one
declaration, its instances by one note.
*)

signature TEMPLATE_INSTANTIATION =
sig
  (*for the facts that the function hands over*)
  val run: Forward_Walk.options -> (Context.generic -> Context.generic) ->
    local_theory -> local_theory
  (*the saturated form with its limit, else the first layer of each fact*)
  val command: int option -> (Facts.ref * Token.src list) list -> local_theory -> local_theory
end;

structure Template_Instantiation: TEMPLATE_INSTANTIATION =
struct

(** the record of the command **)

(*what the declaration of the command holds, which has no context in it. step: the record of the
  walk; the rest is what is written of it; tops: latest first; made: of each instance the rule,
  that by which the record has it as given, the result and what the list handed on; names: the
  names given, each with the argument at which its instance was made, the fact under which it is
  given and the result; instance_names: with each instance, as a fact under which names are given,
  the fact under which it is itself named, and its name relative to that; nodes: of the nodes of
  other packages those that the walk opened; others: the facts of the nodes of other packages;
  seen: the arguments that the walk went through, which enter the index of the theory*)
type walked =
 {step: Template_Record.step_record,
  arguments: (term * Template_Record.argument) list,
  facts: (term * Template_Record.named) list,
  tops: term list,
  made: (Forward_Walk.rule_key * term * thm * Forward_Walk.hand list) list,
  names: (term * Template_Record.named * Template_Record.name * thm) list,
  instance_names: (Template_Record.named * string) Template_Record.Named.table,
  walk_facts: (term * Forward_Walk.fact_entry) list,
  nodes: ((string * term) * Forward_Walk.node_entry) list,
  others: thm list Termtab.table,
  reached: (term * (thm * term list)) list,
  seen: term list};

(*what the walk of a fact saw, so that it stands by itself in a context that lacks what the
  command's context had before; of what adds up from walk to walk (the rules, the hand-ons, the
  names, the widths, the limits of the stops) what this walk changed.  Of a fact whose walk changed
  nothing, nothing is written: a command written again costs by what is new, and so does each
  opening of its locale.  Gone through are the nodes that the walk has seen, the names under their
  facts, the facts handed over and the instances made, not the record, so that the cost does not
  grow with it*)
fun walked_of start context: walked =
  let
    val record0 as {walk = walk0, step = step0} = Template_Record.get_record start;
    val record1 as {walk = walk1, step = step1} = Template_Record.get_record context;
    val groups = Template_Names.groups context;
    val node_before = Forward_Walk.Node_Table.lookup (#nodes walk0);
    val node_after = Forward_Walk.Node_Table.lookup (#nodes walk1);
    fun roots_before key =
      the_default Termtab.empty (Option.map #2 (Termtab.lookup (#reached walk0) key));


    (* what this walk changed *)

    fun new_argument key {thm, source, met, skipped, withheld} : Template_Record.argument =
      let
        fun new get rules =
          (case Termtab.lookup (#arguments step0) key of
            SOME argument0 =>
              Template_Record.Part_Rules.fold (Template_Record.Part_Rules.remove_set o #1)
                (get argument0) rules
          | NONE => rules);
      in
       {thm = thm, source = source, met = new #met met, skipped = new #skipped skipped,
        withheld = new #withheld withheld}
      end;
    fun is_settled ({met, skipped, withheld, ...}: Template_Record.argument) =
      not (forall Template_Record.Part_Rules.is_empty [met, skipped, withheld]);

    (*the node is new, or its fact has another width, stop or form, or a rule was settled at it;
      without such a rule a node of before hands on nothing new*)
    fun is_changed (id as (_, key)) =
      is_none (node_before id) andalso is_some (node_after id) orelse
      Termtab.lookup (#facts walk0) key <> Termtab.lookup (#facts walk1) key orelse
      exists (is_settled o new_argument key) (the_list (Termtab.lookup (#arguments step1) key));
    val changed = Forward_Walk.Node_Table.make_set (filter is_changed (Forward_Walk.seen context));

    (*of the facts of this command each whose walk saw such a node, or an argument in whose set of
      facts it is new*)
    fun has_changed (root, (_, seen)) =
      Forward_Walk.Node_Table.exists (fn (id as (kind, key), _) =>
        Forward_Walk.Node_Table.defined changed id orelse
        kind = Forward_Walk.templatesN andalso not (Termtab.defined (roots_before key) root)) seen;
    val handed_over = filter has_changed (Forward_Walk.handed_over context);
    val find_walk = Termtab.lookup (Termtab.make handed_over);

    (*what their walks saw, and what was changed beside it*)
    val ids =
      Forward_Walk.Node_Table.keys (changed |> fold (fn (_, (_, seen)) =>
        Forward_Walk.Node_Table.fold (Forward_Walk.Node_Table.insert_set o #1) seen) handed_over);
    val opened = map_filter (fn id => Option.map (pair id) (node_after id)) ids;
    val others = opened |> filter (fn ((kind, _), _) => kind <> Forward_Walk.templatesN);

    (*a node of another package that the record had before was passed (Forward_Walk.keep_seen): its
      step has not run where that record is lacking*)
    fun is_passed (id as (kind, _)) =
      kind <> Forward_Walk.templatesN andalso is_some (node_before id);

    val keys = Termtab.keys (Termtab.build (fold (Termtab.insert_set o #2) ids));
    fun entries_of tab f =
      keys |> map_filter (fn key =>
        Option.mapPartial (Option.map (pair key) o f key) (Termtab.lookup tab key));


    (* the facts handed over *)

    (*those whose walk saw the argument, and what else is new in its set of facts*)
    fun new_roots key (thm, roots) =
      let
        val roots0 = roots_before key;
        fun is_written root =
          not (Termtab.defined roots0 root) orelse
          (case find_walk root of
            SOME (_, seen) => Forward_Walk.Node_Table.defined seen (Forward_Walk.templatesN, key)
          | NONE => false);
      in
        (case filter is_written (Termtab.keys roots) of
          [] => NONE
        | roots' => SOME (thm, roots'))
      end;
    val reached = entries_of (#reached walk1) new_roots;

    (*latest first; beside these facts what was handed over at the end of the walk, which like them
      is in its own set of facts*)
    val tops =
      map_filter (fn (key, (_, roots)) =>
        if is_none (find_walk key) andalso member (op aconv) roots key then SOME key else NONE)
        reached @ rev (map #1 handed_over);
    val is_top = Termtab.defined (Termtab.make_set tops);


    (* the arguments *)

    val root_of = #2 o #named: Template_Record.source -> term;

    (*the entries of a node that was passed are named after its fact, an instance of before; they
      are opened anew under the instance made there, and written only where this walk settled a rule
      at them*)
    val passed =
      others |> map_filter (fn (id as (_, key), _) =>
        if is_passed id andalso not (is_top key) then SOME key else NONE)
      |> Termtab.make_set;
    val arguments =
      entries_of (#arguments step1) (SOME oo new_argument)
      |> filter (fn (key, argument) =>
          is_top key orelse not (Termtab.defined passed (root_of (#source argument))) orelse
          is_settled argument);

    (*also where the list of an instance or the step of another package hands a fact over; a
      generated name is read at the fact by the later walks*)
    val hand_roots =
      opened |> maps (fn (_, {handed, ...}) =>
        map_filter (Option.map root_of o Template_Application.node_source o #node) handed);
    val facts =
      Termtab.build
       (fold Termtab.insert_set (filter_out (Termtab.defined passed) (keys @ hand_roots)) #>
        fold (fn (_, {source, ...}) => Termtab.insert_set (root_of source)) arguments)
      |> Termtab.keys
      |> map_filter (fn key => Option.map (pair key) (Termtab.lookup (#facts step1) key));


    (* the instances *)

    fun made ({rule = {key, ...}, given, thm, ...}: Template_Names.instance) =
      (key, given, Thm.trim_context thm,
        the (Termtab.lookup (the (Forward_Walk.Rule_Keys.lookup (#given step1) key)) given));
    (*given by this walk, and not before to the same theorem*)
    fun new_names ({names, ...}: Template_Names.choice)
        ({source = {named, ...}, argument, result, thm, ...}: Template_Names.instance) =
      let val names0 = Template_Record.names_under record0 named in
        names
        |> filter_out (fn name =>
            member (op aconv) (Template_Record.names_given names0 name) result)
        |> map (fn name => (argument, named, name, Thm.trim_context thm))
      end;
    val names = maps (fn (choice, instances) => maps (new_names choice) instances) groups;

    (*all names under the facts that the arguments seen are named after, also those that an earlier
      command gave: the declarations of all commands of a locale are to name an instance alike*)
    val named_facts =
      Template_Record.Named.make_set (keys |> map_filter (fn key =>
        Option.map (#named o #source) (Termtab.lookup (#arguments step1) key)));
    fun instances_under (named as (fact, _)) =
      Template_Record.dest_names (Template_Record.names_under record1 named)
      |> map (fn (name, prop) =>
          (((Long_Name.append (Thm_Name.short fact) name, 0), prop), (named, name)));
    val instance_names =
      Template_Record.Named.build
        (fold (fold Template_Record.Named.default o instances_under)
          (Template_Record.Named.keys named_facts));
  in
   {step = step1, arguments = arguments, facts = facts, tops = tops,
    made = maps (map made o #2) groups,
    names = names, instance_names = instance_names,
    (*of a fact its saturated form in this command, not joined with that of before*)
    walk_facts =
      entries_of (#facts walk1) (fn key => fn {width, stopped, limit, by_hand, ...} =>
        let
          val entry0 = Termtab.lookup (#facts walk0) key;
          val width' = if SOME width = Option.map #width entry0 then 0 else width;
          val stopped' = if SOME stopped = Option.map #stopped entry0 then NONE else stopped;
        in
          SOME
            (case find_walk key of
              SOME (depth, _) =>
               {width = width', stopped = stopped', limit = limit,
                saturated = (case depth of Forward_Walk.Saturated n => SOME n | _ => NONE),
                by_hand = by_hand}
            | NONE =>
               {width = width', stopped = NONE, limit = NONE, saturated = NONE, by_hand = false})
        end),
    nodes =
      opened |> filter_out (is_passed o #1) |> map (fn (id, {fact, handed, origin}) =>
        let
          val handed0 = these (Option.map #handed (node_before id));
          val bangs0 =
            Forward_Walk.Node_Table.make (map (fn {id, bangs, ...} => (id, bangs)) handed0);
          fun is_old ({id, bangs, ...}: Forward_Walk.hand) =
            Forward_Walk.Node_Table.member (subset Forward_Walk.eq_rule_key) bangs0 (id, bangs);
        in (id, {fact = fact, handed = filter_out is_old handed, origin = origin}) end),
    others =
      Termtab.build (others |> fold (fn ((_, key), {fact, ...}) => Termtab.cons_list (key, fact))),
    reached = reached,
    seen =
      map_filter (fn (kind, key) => if kind = Forward_Walk.templatesN then SOME key else NONE)
        (Forward_Walk.seen context)}
  end;

(*a theorem as the morphism is applied to it: with its tags*)
structure Tagged_Thms = Table
(
  type key = thm;
  val ord =
    Thm.thm_ord |||
      (list_ord (prod_ord fast_string_ord fast_string_ord) o apply2 Thm.get_tags);
);

(*what is written, for a context to which the morphism leads: the entries whose argument arrives
  there unchanged, by its theorem*)
fun carried_record (walked: walked) phi context : Template_Record.record =
  let
    val {step, arguments, facts, tops, made, names, instance_names, walk_facts, nodes, others,
      reached, ...} = walked;


    (* mapping by the morphism *)

    (*once for each theorem: an application can make a proof context from the theory
      (Local_Theory.standard_morphism)*)
    val map_thm =
      Tagged_Thms.apply_unsynchronized_cache (Morphism.thm phi o Thm.transfer'' context);
    fun map_trimmed th = Thm.trim_context (map_thm th);
    val map_prop =
      Termtab.apply_unsynchronized_cache (Term_Subst.zero_var_indexes o Morphism.term phi);
    fun map_rule_key ((t, (ts, s)): Forward_Walk.rule_key): Forward_Walk.rule_key =
      (map_prop t, (map map_prop ts, s));
    val map_part_rules =
      Template_Record.Part_Rules.make_set o map (apfst map_prop o apsnd map_rule_key) o
        Template_Record.Part_Rules.keys;

    (*the theorem and not the proposition: under an export with an assumption the proposition
      stays*)
    fun unchanged th = Forward_Walk.key_of (map_thm th) aconv Forward_Walk.key_of th;
    fun is_kept key =
      (case Termtab.lookup (#arguments step) key of
        SOME {thm, ...} => unchanged thm
      | NONE => false);
    (*the width and the name of the fact of another package's node go with the node: the count of
      its step begins there, and what it hands on is named under that fact*)
    fun is_kept_fact key = is_kept key orelse exists unchanged (Termtab.lookup_list others key);

    (*the shortest name, from the name as it is to the whole name through the morphism, under which
      the context reads the fact; if there is none, the name as it is.  The name of an instance
      follows that of the fact under which it is itself named: the context cannot read an instance
      of this walk yet, as the note comes behind the declaration*)
    fun map_name (named as (fact as (a, i), prop)) =
      (case Template_Record.Named.lookup instance_names named of
        SOME (named', name) => (Long_Name.append (Thm_Name.short (map_name named')) name, i)
      | NONE =>
          let
            val a' = Binding.long_name_of (Morphism.binding phi (Binding.qualified_name a));
            val ends =
              suffixes1 (Long_Name.explode a') |> drop (Long_Name.count a - 1)
              |> map Long_Name.implode;
            fun reads b =
              these (try (Proof_Context.get_thms (Context.proof_of context)) b)
              |> exists (fn th => Forward_Walk.key_of th aconv map_prop prop);
          in if a' = a then fact else (the_default a (find_first reads ends), i) end);
    val map_named =
      Template_Record.Named.apply_unsynchronized_cache (fn named as (_, prop) =>
        (map_name named, map_prop prop));
    fun map_source ({named, quals, group, place}: Template_Record.source) =
      {named = map_named named, quals = quals, group = map_prop group, place = place};

    (*what a rule handed on goes through the morphism as the instance does that the note gives.  A
      template node is made anew from the data of its hand-on, of a node of another package the
      functions stay.  A chain is carried as it is, not through the morphism: it is how the argument
      was reached where the command stands*)
    fun map_hand ({id = (kind, _), node, bangs, origin}: Forward_Walk.hand): Forward_Walk.hand =
      let
        val {fact, form, data, one, taken, ...} = node;
        val fact' = map_trimmed fact;
        val node' =
          (case Template_Application.node_source node of
            SOME source =>
              Template_Application.template_node (map_source source) form fact'
          | NONE =>
             {kind = kind, fact = fact', form = form, data = data, one = one, taken = taken});
      in
        {id = (kind, Forward_Walk.key_of fact'), node = node', bangs = map map_rule_key bangs,
          origin = origin}
      end;


    (* the entries *)

    val arguments' =
      arguments |> map_filter (fn (key, {thm, source, met, skipped, withheld}) =>
        if unchanged thm then
          SOME (key,
           {thm = map_trimmed thm, source = map_source source, met = map_part_rules met,
            skipped = map_part_rules skipped, withheld = map_part_rules withheld})
        else NONE);
    val facts' =
      Termtab.make (map (apsnd map_named) (filter (is_kept_fact o #1) facts));

    (*a name goes where its instance or the argument at which it was made arrives as it is.  Else
      the instance is made again there, and takes its name then*)
    fun is_named (argument, _, _, th) = unchanged th orelse is_kept argument;
    val names' =
      Template_Record.Named.build (filter is_named names |> fold
        (fn (_, named, (name, (name', rule_key)), th) =>
          Template_Record.Named.map_default (map_named named, Template_Record.empty_names)
            (Template_Record.give_name (name, (name', map_rule_key rule_key))
              (Forward_Walk.key_of (map_thm th)))));

    val empty_step = #step Template_Record.empty_record;
    val tops' = fold_rev (fn key => is_kept key ? Item_Net.update key) tops (#tops empty_step);

    (*of the instances given those that arrive unchanged*)
    val given =
      Forward_Walk.Rule_Keys.build (made |> fold (fn (rule_key, given, thm, hands) =>
        unchanged thm ?
          Forward_Walk.Rule_Keys.map_default (map_rule_key rule_key, Termtab.empty)
            (Termtab.update (map_prop given, map map_hand hands))));

    val nodes' =
      nodes |> map_filter (fn (id, {fact, handed, origin}) =>
        if unchanged fact then
          SOME (id,
           {fact = map_trimmed fact, handed = map map_hand handed, origin = origin})
        else NONE);
    val reached' =
      reached |> map_filter (fn (key, (thm, roots)) =>
        (case filter is_kept roots of
          [] => NONE
        | roots' =>
            if unchanged thm then SOME (key, (map_trimmed thm, Termtab.make_set roots'))
            else NONE));
  in
   {walk =
     {facts = Termtab.make (filter (is_kept_fact o #1) walk_facts),
      nodes = Forward_Walk.Node_Table.make nodes', reached = Termtab.make reached'},
    (*all counts of the shortened names, also where the fact is not kept: the note binds its
      instances under the name there too*)
    step =
     {arguments = Termtab.make arguments', facts = facts', names = names', tops = tops',
      given = given, index = #index empty_step, shortened = #shortened step}}
  end;

(*the nodes of other packages that the walk opened and whose fact arrives unchanged*)
fun opened_in ({walk = {nodes, ...}, ...}: Template_Record.record) =
  Forward_Walk.Node_Table.keys nodes |> filter (fn (kind, _) => kind <> Forward_Walk.templatesN);

(*one declaration; in an application on a theory nothing is kept where the command stands in a
  named locale or in a block of a concept, whose entries the theory keeps under the name of the
  block, as they are at the block's own level.  In a proof context the record is carried when it is
  next read: Isabelle applies the declaration at every opening of a locale; on a theory at once, for
  the index.  Behind it comes the note, which applies the lists again*)
fun carry_record walked lthy =
  let
    val block = Template_Record.block_level lthy;
    val nothing_on_theory = is_some (Named_Target.bottom_locale_of lthy) orelse is_some block;
    fun declare phi context =
      let
        val lazy_record = Lazy.lazy (fn () => carried_record walked phi context);
        fun record () = Lazy.force lazy_record;
        (*not a node that the context has already, as from another interpretation of the locale*)
        fun is_new id =
          is_none (Forward_Walk.lookup_node (Template_Record.read_record context) id);
        val put_opened = Forward_Walk.put_opened (filter is_new o opened_in o record);
      in
        (case context of
          Context.Proof _ => context |> Template_Record.add_record_later record |> put_opened
        | Context.Theory _ =>
            if nothing_on_theory then context
            else
              context
              |> Template_Record.add_record (record ())
              |> Template_Application.enter_index NONE (#seen walked)
              |> put_opened)
      end;
    fun keep_in_theory (name, ctxt) =
      let
        val record =
          carried_record walked (Local_Theory.standard_morphism lthy ctxt) (Context.Proof ctxt);
      in
        Local_Theory.background_theory
          (Template_Record.add_block_record name record
            #> Context.theory_map
                (Template_Application.enter_index (SOME name) (#seen walked)))
      end;

    (*a bundle, the one target that refuses definitions, holds the instances without their names
      (isar-ref, "bundle"), so it does not hold that they were made: there the record stays in the
      contexts of the body*)
    val declaration =
      if can (#define (Local_Theory.operations_of lthy)) false
      then Local_Theory.declaration {syntax = false, pervasive = false, pos = \<^here>}
      else Generic_Target.standard_declaration (K true) o Morphism.entity;
  in
    lthy
    |> declaration declare
    |> fold keep_in_theory (the_list block)
  end;



(** the command **)

(* the note *)

(*in a block or a locale the note drops the tags of the theorem: those of Rule_Cases are put back,
  "consumes" raised by the premises that an export puts in front*)
fun keep_cases th =
  let
    val save = Rule_Cases.save th;
    val n = Thm.nprems_of th;
    val counted = Properties.defined (Thm.get_tags th) "consumes";
  in fn th' => save th' |> counted ? Rule_Cases.add_consumes (Thm.nprems_of th' - n) end;

fun put_tag value =
  Thm.untag_rule Forward_Walk.instanceN #> Thm.tag_rule (Forward_Walk.instanceN, value);

(*the package's own tag has two states: in front of the declarations left over their list is
  running, behind them the final one*)
fun note_thm (th, atts) =
  let
    fun attribute f = Attrib.internal \<^here> (K (Thm.mixed_attribute (apsnd f)));
    val first = attribute (keep_cases th #> put_tag Forward_Walk.runningN);
  in ([th], first :: atts @ [attribute (put_tag "")]) end;

fun make_notes (({binding, ...}, instances): Template_Names.group) =
  map (fn fact => (Binding.empty_atts, [note_thm fact])) (maps #front instances) @
    [((binding, []), map (fn {thm, atts, ...} => note_thm (thm, atts)) instances)];

(*those of the command are printed as inductive_cases prints its theorems, which have no kind
  either*)
fun note_instances ({late, ...}: Forward_Walk.options) notes lthy =
  let
    val (res, lthy') = lthy
      |> Context_Position.set_visible false
      |> Specification.theorems {verbose = false, kind = ""} notes []
      ||> Context_Position.restore_visible lthy;
    val _ =
      Proof_Display.print_results {verbose = not late, pos = Position.thread_data ()} lthy'
        ((Thm.theoremK, ""), res);
  in lthy' end;

(*in the block's own context, where the note binds another name or none; the record has the name
  where it is bound*)
fun note_own_names groups lthy =
  let
    val level = Local_Theory.level lthy;
    fun note_own (({own, ...}, instances): Template_Names.group) =
      (case own of
        SOME (binding, name) =>
          let
            fun enter ({source, result, ...}: Template_Names.instance) =
              Template_Record.add_name (#named source) name result;
          in
            Proof_Context.note_thms "" ((binding, []), [(map #thm instances, [])]) #> #2 #>
            Context.proof_map (Template_Record.read_record #> fold enter instances)
          end
      | NONE => I);
  in Local_Theory.map_contexts (fn n => n >= level - 1 ? fold note_own groups) lthy end;


(* the steps *)

fun run options hand_over lthy =
  let
    val start =
      Context.Proof lthy |> Template_Record.lasting |> Template_Record.read_block;
    val context =
      start
      |> Template_Names.put_command lthy
      |> Forward_Walk.keep_seen
      |> Forward_Walk.begin_walk options hand_over;

    val groups = Template_Application.binding_order (Template_Names.groups context);
    val notes = maps make_notes groups;
  in
    lthy
    |> carry_record (walked_of start context)
    |> not (null notes) ? note_instances options notes
    |> note_own_names groups
  end;

(*the name and the proposition of each theorem that a reference names, before the attributes in its
  brackets act*)
fun read_facts lthy args =
  args |> maps (fn (fact, atts) =>
    map2 (fn th0 => fn th =>
        (Template_Names.fact_name lthy th0, Forward_Walk.key_of th0,
          Drule.flexflex_unique (SOME lthy) th))
      (Attrib.eval_thms lthy [(fact, [])]) (Attrib.eval_thms lthy [(fact, atts)]));

fun command saturated args lthy =
  let
    val depth =
      (case saturated of SOME n => Forward_Walk.Saturated n | NONE => Forward_Walk.First_Layer);
    fun hand_over (name, base, th) =
      Template_Application.hand_fact {depth = SOME depth, name = SOME name, base = SOME base}
        Forward_Walk.By_Hand th;
  in run {late = false, cause = NONE} (fold hand_over (read_facts lthy args)) lthy end;

end;
