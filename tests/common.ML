(*  Title:      tests/common.ML

What the bodies share: the package under the names that the bodies use; a second package that supplies a
step; the emulation of the block of a concept; the evaluation of texts and the count of expectations.
Evaluated in a theory on Template_Rules.
*)

fun oneline s = String.translate (fn #"\n" => " " | c => str c) s;

(*what is said under this body alone*)
structure Private_Output =
struct
  open Private_Output;
  val {warning_fn, writeln_fn, ...} = Test_Body.the_body ();
end;


(**** what the bodies observe ****)

(*the warnings of the package, latest first, by Isabelle's own channel; the walks that have ended with an
  instance*)
structure Walk_Log =
struct

val warnings = Unsynchronized.ref ([]: string list);
val walks = Unsynchronized.ref 0;

(*the messages of the form by hand ("No template rule applies ", several unifiers) are left out on
  purpose: the bodies rs4 and z5 hold them.  "The walk at a step" is the text of a step in t1*)
val texts =
  ["The walk at a step", "Error in post-processing the template instance ",
    "Error in applying the attribute list to the template instance ",
    "The template dest rule", "Failed to take the following template argument apart",
    "Failed to complete the saturated template application ",
    "Failed to complete the forward application ",
    "The forward application to the following fact ", "Failed to apply "];
fun is_several_unifiers s =
  String.isPrefix "Failed to apply " s andalso
  String.isSubstring "to the following template argument " s;

val warning_fn = ! Private_Output.warning_fn;
val _ =
  Private_Output.warning_fn := (fn ss =>
    let val s = oneline (XML.content_of (YXML.parse_body (implode ss))) in
      if exists (fn text => String.isPrefix text s) texts andalso not (is_several_unifiers s)
      then Unsynchronized.change warnings (cons s) else ();
      warning_fn ss
    end);

fun width context key =
  (case Termtab.lookup (#facts (#walk (Template_Rules.record_of context))) key of
    SOME {width, ...} => width
  | NONE => 0);

end;

structure Walk =
struct

type walk = Forward_Walk.walk;
datatype form = datatype Forward_Walk.form;
type node = Forward_Walk.node;
val key_of = Forward_Walk.key_of;
val forward_app_limit = Template_Rules.forward_app_limit;
val together = Template_Rules.together;
val hand_over = Template_Rules.hand_over;
val limit = Template_Rules.limit;
val count = Template_Rules.count;
val add = Template_Rules.add;
val left = Template_Rules.left;
val at_end = Template_Rules.at_end;

end;

structure Tpl =
struct

(* instances made *)

val made = Unsynchronized.ref 0;
val instances_made = Unsynchronized.ref ([]: (string * thm) list);   (*since the last step, below*)

fun observe instances =
 (made := ! made + length instances; Walk_Log.walks := ! Walk_Log.walks + 1;
  instances_made := instances @ ! instances_made);

val setup = Context.theory_map (Template_Rules.observe_instances observe);

fun reset () = (made := 0; Walk_Log.walks := 0; Walk_Log.warnings := []);

fun stats () =
  string_of_int (! made) ^ " made, " ^ string_of_int (length (! Walk_Log.warnings)) ^ " said";


(* rules *)

type chain = {bang: bool, qualifier: string} option;

fun rules_of context =
  Template_Rules.rules_of context |> map (fn {thm, binding, trigger, chain, list, ...} =>
    {th = thm, name = Binding.long_name_of binding, last = Binding.name_of binding, trigger = trigger,
      chain =
        Option.map (fn {bang, qualifier} =>
          {bang = bang, qualifier = Binding.long_name_of qualifier}) chain,
      list = list});

(*name: its qualifiers, optional, and its base name*)
fun registration {name, trigger, chain, list} : Template_Rules.registration =
 {binding =
    (case name of
      SOME (quals, last) => fold_rev (Binding.qualify false) quals (Binding.name last)
    | NONE => Binding.empty),
  trigger = trigger,
  chain =
    Option.map (fn {bang, qualifier} =>
      {bang = bang, qualifier = Binding.qualified_name qualifier}) (chain: chain),
  list = list};

val add_rule = Template_Rules.add_rule o registration;
val del_rule = Template_Rules.del_rule o registration;

(*"template" with a list of attributes without arguments*)
fun template_list names =
  Template_Declaration.declare_rule
    {chain = NONE, pattern = NONE,
      list = map (fn a => Token.make_src (a, Position.none) []) names};


(* facts handed over *)

val is_instance = Template_Rules.is_instance;
val instanceN = Forward_Walk.instanceN;
val key_of = Forward_Walk.key_of;

(*without a depth: how far the walk goes is for the context*)
fun hand form name =
  Template_Application.hand_fact
    {depth = NONE, name = Option.map (rpair 0) name, base = NONE} form;

fun apply_form form limit name =
  (case form of
    Walk.By_Hand => Template_Rules.apply_templates
  | Walk.Automatic => Template_Rules.apply_templates_query)
    limit (Option.map Binding.qualified_name name);

fun hand_on {fact, name} =
  Template_Rules.hand_on
    {fact = fact, name = Option.map Binding.qualified_name name, qualifier = Binding.empty};


(* the record *)

fun opened context = Termtab.keys (#arguments (#step (Template_Rules.record_of context)));
fun tops context = Item_Net.content (#tops (#step (Template_Rules.record_of context)));
fun given context =
  Forward_Walk.Rule_Keys.fold (fn (_, tab) => append (Termtab.keys tab))
    (#given (#step (Template_Rules.record_of context))) [];

(*the arguments that the theory keeps under the name of a block*)
fun kept_under_block thy name =
  (case AList.lookup (op =) (Template_Rules.block_records_of (Context.Theory thy)) ("concept", name) of
    SOME {step = {arguments, ...}, ...} => Termtab.keys arguments
  | NONE => []);

fun has_consumes th = Properties.defined (Thm.get_tags th) "consumes";

end;

(**** what concept provides ****)

(*the record Concept.template_rules: its functions read what the bodies put.  Only an Isabelle with the
  dynamic dispatcher has it; on another one what they put has no effect*)
structure Concept =
struct

(*by priority, the smaller earlier, and the theory that adds the function*)
structure Functions = Table(type key = int * string val ord = prod_ord int_ord fast_string_ord);
fun add_function priority f context =
  Functions.update_new ((priority, Context.theory_long_name (Context.theory_of context)), f);

structure Indexed_Facts = Generic_Data
(
  type T = (thm list -> Proof.context -> Proof.context) Functions.table;
  val empty = Functions.empty;
  val merge = Functions.merge (K true);
);
structure Post_Processing = Generic_Data
(
  type T = (Proof.context -> thm -> morphism) Functions.table;
  val empty = Functions.empty;
  val merge = Functions.merge (K true);
);
structure Fitting = Generic_Data
(
  type T = (Proof.context -> thm -> thm list) Functions.table;
  val empty = Functions.empty;
  val merge = Functions.merge (K true);
);
fun add_indexed_facts priority f context =
  Indexed_Facts.map (add_function priority f context) context;
fun add_post_processing priority hook context =
  Post_Processing.map (add_function priority hook context) context;
fun add_fitting priority way context = Fitting.map (add_function priority way context) context;

type block_functions =
 {block_of: Proof.context -> (string * string) option,
  open_block: string * string -> theory -> local_theory,
  coming_premises: Proof.context -> thm -> cterm list option};
structure Block_Functions = Theory_Data
(
  type T = block_functions option;
  val empty = NONE;
  val merge = merge_options;
);
val put_block_functions = Block_Functions.put;

(*the predicates of concepts; none unless the body adds them*)
structure Predicates = Theory_Data
(
  type T = Symset.T;
  val empty = Symset.empty;
  val merge = Symset.merge;
);
val add_predicate = Predicates.map o Symset.insert;

(*what a body has the record's provider do at the beginning of a theory*)
structure At_Begin = Theory_Data
(
  type T = (theory -> theory option) option;
  val empty = NONE;
  val merge = merge_options;
);
val put_at_begin = At_Begin.put o SOME;

fun post_processing ctxt th =
  Functions.fold (fn (_, hook) => fn phi => phi $> hook ctxt (Morphism.thm phi th))
    (Post_Processing.get (Context.Proof ctxt)) Morphism.identity;
fun of_block f ctxt = Option.mapPartial f (Block_Functions.get (Proof_Context.theory_of ctxt));
fun concept_positions ctxt th =
  let
    fun is_concept_premise i =
      (case head_of (Object_Logic.drop_judgment ctxt (Logic.concl_of_goal (Thm.prop_of th) i)) of
        Const (c, _) => Symset.member (Predicates.get (Proof_Context.theory_of ctxt)) c
      | _ => false);
  in filter is_concept_premise (1 upto Thm.nprems_of th) end;

val template_rules: Concept_Functions.functions =
 {indexed_facts = fn ths => fn ctxt =>
    Functions.fold (fn (_, f) => f ths) (Indexed_Facts.get (Context.Proof ctxt)) ctxt,
  post_processing = post_processing,
  fitting = fn ctxt => fn part =>
    maps (fn (_, way) => way ctxt part) (Functions.dest (Fitting.get (Context.Proof ctxt))),
  block_of = fn ctxt => of_block (fn {block_of, ...} => block_of ctxt) ctxt,
  open_block = fn name => fn thy => #open_block (the (Block_Functions.get thy)) name thy,
  coming_premises = fn ctxt => fn th =>
    of_block (fn {coming_premises, ...} => coming_premises ctxt th) ctxt,
  concept_positions = concept_positions};

(*as concept registers them: its own function of Theory.at_begin, then the package's completion,
  which the package leaves to the record's provider*)
val begin =
  perhaps_apply
   [fn thy => Option.mapPartial (fn f => f thy) (At_Begin.get thy),
    Template_Completion.complete_at_begin];

end;

val _ =
  if is_some (#lookupStruct ML_Env.name_space "Dynamic_Dispatcher") then
    ML_Context.eval_source ML_Compiler.flags
      (Input.string
        "val _ = Theory.setup (@{provide_feature Concept.template_rules} #> Theory.at_begin Concept.begin)")
  else ();


(**** a second package: its table, its step, its post-processing hook ****)

(*a hook that acts on the instance alone, not on the values of its list*)
fun instance_hook f ctxt inst =
  Morphism.thm_morphism "instance_hook"
    (fn th => if Thm.eq_thm_prop (th, inst) then f ctxt th else th);

structure Cpt =
struct

structure Preds = Generic_Data
(
  type T = string list;
  val empty = [];
  fun merge (a, b) = Library.union (op =) a b;
);
structure Known = Generic_Data
(
  type T = thm Termtab.table;
  val empty = Termtab.empty;
  val merge = Termtab.merge (K true);
);
val put = Unsynchronized.ref 0;
datatype known_by = At_Step | By_Node | At_End;
val known_by = Unsynchronized.ref At_Step;
structure Pending = Generic_Data
(
  type T = thm Termtab.table;
  val empty = Termtab.empty;
  val merge = Termtab.merge (K true);
);
fun enter th context =
  if Termtab.defined (Pending.get context) (Thm.prop_of th) then
    context |> Pending.map (Termtab.delete (Thm.prop_of th))
    |> Known.map (Termtab.update (Thm.prop_of th, th))
  else context;
fun is_fact context th =
  (case head_of (HOLogic.dest_Trueprop (Thm.concl_of th)) of
    Const (c, _) => member (op =) (Preds.get context) c
  | _ => false) handle TERM _ => false;
fun node fact : Walk.node =
  {kind = "concept", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
     if is_fact context th andalso Thm.nprems_of th = 0 andalso
       not (Termtab.defined (Known.get context) (Thm.prop_of th)) andalso
       not (Termtab.defined (Pending.get context) (Thm.prop_of th))
     then
       (Walk.add w 1; put := ! put + 1;
        (case ! known_by of At_End => Walk.at_end w (enter th) | _ => ());
        context
        |> (case ! known_by of
             At_Step => Known.map (Termtab.update (Thm.prop_of th, th))
           | _ => Pending.map (Termtab.update (Thm.prop_of th, th)))
        |> Tpl.hand_on {fact = th, name = NONE} [th])
     else context}};
fun extract th = Walk.hand_over (node th);
fun lookup_node fact : Walk.node =
  {kind = "concept_lookup_table", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn _ => enter th}};
fun lookup th = Walk.hand_over (lookup_node th);
fun hook ctxt inst =
  let val known = Known.get (Context.Proof ctxt) in
    (case get_index (fn prem => Termtab.lookup known prem) (Thm.prems_of inst) of
      SOME (i, fact) => hook ctxt (fact RSN (i + 1, inst))
    | NONE => inst)
  end;
val setup =
  Attrib.setup \<^binding>\<open>extract_cx\<close> (Scan.succeed (Thm.declaration_attribute extract)) "" #>
  Context.theory_map (Concept.add_post_processing 0 (instance_hook hook));

end;

structure Cpt2 =
struct

structure Rules = Generic_Data
(
  type T = thm list;
  val empty = [];
  fun merge (a, b) = Library.union Thm.eq_thm_prop a b;
);
structure Taken = Generic_Data
(
  type T = {applied: int, capped: int option} Termtab.table;
  val empty = Termtab.empty;
  val merge = Termtab.merge (K true);
);
val calls = Unsynchronized.ref 0;
val nothing = Unsynchronized.ref 0;
val entries = Unsynchronized.ref 0;
fun reset () = (calls := 0; nothing := 0; entries := 0);
fun node fact : Walk.node =
  {kind = "concept2", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
     let
       val _ = calls := ! calls + 1;
       val key = Thm.prop_of th;
       val rules = filter (fn r => can (fn () => th RS r) ()) (Rules.get context);
       val start =
         (case Termtab.lookup (Taken.get context) key of
           NONE => SOME 0
         | SOME {applied, capped = SOME l} => if Walk.limit w > l then SOME applied else NONE
         | SOME {capped = NONE, ...} => NONE);
     in
       (case start of
         NONE => (nothing := ! nothing + 1; context)
       | SOME n =>
           let
             fun go i [] context = (i, false, context)
               | go i (r :: rs) context =
                   if Walk.count w + 1 > Walk.limit w then (Walk.left w; (i, true, context))
                   else
                     (Walk.add w 1; entries := ! entries + 1;
                      go (i + 1) rs (Tpl.hand_on {fact = th, name = NONE} [th RS r] context));
             val (i, capped, context') = go n (drop n rules) context;
           in
             Taken.map (Termtab.update (key,
               {applied = i, capped = if capped then SOME (Walk.limit w) else NONE})) context'
           end)
     end}};
fun extract th = Walk.hand_over (node th);

end;

(*a package whose step is one traversal, as concept's extraction is: it registers its fact whatever the count, applies its rules
  to what they give while its count is below its limit, keeps what the limit stops, and goes on from that when it is called again.
  ask: whether it asks the loop detection.  put: the entries that its rules gave; began: at which facts its steps began, each with
  the count and the limit, latest first*)
structure Cpt5 =
struct

val rules = Unsynchronized.ref ([]: (string * thm) list);
val ask = Unsynchronized.ref false;
val put = Unsynchronized.ref 0;
val began = Unsynchronized.ref ([]: string list);
(*at which facts its steps began, each with whether it is the fact handed over itself, latest first*)
val handed_over = Unsynchronized.ref ([]: (string * bool) list);
fun reset () = (put := 0; began := []; handed_over := []);

structure Known = Generic_Data
(
  type T = Termtab.set;
  val empty = Termtab.empty;
  val merge = Termtab.merge (K true);
);
structure Kept = Generic_Data
(
  type T = thm list Termtab.table;
  val empty = Termtab.empty;
  val merge = Termtab.merge (K true);
);
fun is_known context th = Termtab.defined (Known.get context) (Thm.prop_of th);

fun step th w context0 =
  let
    val key = Thm.prop_of th;
    val ctxt = Context.proof_of context0;
    val _ =
      Unsynchronized.change began (cons
        (oneline (Syntax.string_of_term ctxt key) ^ ": " ^ string_of_int (Walk.count w) ^ " of " ^
          string_of_int (Walk.limit w)));
    val _ =
      Unsynchronized.change handed_over
        (cons (oneline (Syntax.string_of_term ctxt key), Template_Rules.is_handed_over w));
    fun enter th' context =
      (Walk.add w 1;
       context |> Known.map (Termtab.insert_set (Thm.prop_of th')) |> Tpl.hand_on {fact = th, name = NONE} [th']);
    fun apply_rule (p, chain) (i, (name, rule)) (new, context) =
      (case try (fn () => p RS rule) () of
        NONE => (new, context)
      | SOME inst =>
          if is_known context inst orelse ! ask andalso Template_Rules.loop_at w ctxt (Template_Rules.curve_bound w) chain ("cpt5", i)
          then (new, context)
          else
            let
              val _ = put := ! put + 1;
              val chain' =
                chain |> Template_Rules.extend w
                  {key = ("cpt5", i), label = {text = K name, withheld = true}, rule = rule, moves = [],
                    prop = Thm.prop_of inst};
            in ((inst, chain') :: new, context |> Template_Rules.with_origin (Template_Rules.Chain chain') (enter inst)) end);
    fun go [] context = ([], context)
      | go (p :: rest) context =
          if Walk.count w >= Walk.limit w then (Walk.left w; (map #1 (p :: rest), context))
          else
            let val (new, context') = fold_index (apply_rule p) (! rules) ([], context)
            in go (rest @ rev new) context' end;
    val start =
      (case Termtab.lookup (Kept.get context0) key of
        SOME ths => map (fn p => (p, Forward_Loop_Detection.start (Thm.prop_of p))) ths
      | NONE => if is_known context0 th then [] else [(th, Template_Rules.chain w ([], th))]);
    val (kept, context) = context0 |> not (is_known context0 th) ? enter th |> go start;
  in context |> Kept.map (if null kept then Termtab.delete_safe key else Termtab.update (key, kept)) end;

fun node fact : Walk.node =
  {kind = "concept5", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE,
   taken = fn th => fn _ => fn _ => SOME {all = NONE, step = step th}};
val setup =
  Attrib.setup \<^binding>\<open>extract5\<close>
    (Scan.succeed (Thm.declaration_attribute (Walk.hand_over o node))) "";

end;


(**** a block of a concept, emulated ****)

(*`concept_block C begin … end`: a local theory of its own with the elements that C has here, marked with C, its
  facts under the mandatory segment C.  As concept's `notes`, the attributes act on the theorem that is stored, in the
  theory and at every level; before that twice on the local form, in contexts that are dropped and that have the assumptions
  of the block, and of the contexts in it, as the premises still to come.  Where Isabelle evaluates the attributes of
  `lemmas`, `declare` or `bundle` in the block the answer is by the theorem, as concept's.  Otherwise than with concept:
  the export puts every assumption of the block in front of each fact of the block, where concept puts it in front of one that
  exists already, or of an instance, only where that depends on it; a name reads the local
  form in the opening that made it (concept: the stored form); at a later opening it reads the stored form, by the
  aliases made here*)
structure Block =
struct

structure Mark = Proof_Data(type T = string option  fun init _ = NONE);
structure Coming = Proof_Data(type T = cterm list option  fun init _ = NONE);
(*a theorem of the theory*)
fun is_global th =
  null (Thm.hyps_of th) andalso null (Thm.fold_terms {hyps = false} Term.add_frees th []);
fun coming_premises ctxt th =
  (case Coming.get ctxt of
    NONE =>
      if is_some (Mark.get ctxt) andalso
        not (Context_Position.is_really_visible (Context_Position.set_visible true ctxt)) andalso
        not (Variable.is_body ctxt) andalso not (Proof_Context.is_stmt ctxt)
      then SOME (if is_global th then [] else Assumption.all_assms_of ctxt) else NONE
  | coming => coming);
val content = Unsynchronized.ref ([]: (string * Element.context list) list);
val aliases = Unsynchronized.ref true;
(*concept hands the block's axiom over at each opening, at every level, here by apply_templates?*)
val hand_axiom = Unsynchronized.ref false;
fun axiom_over ctxt =
  (case try (Proof_Context.get_thm ctxt) "ax" of
    SOME ax => Context.proof_map (Thm.attribute_declaration (Tpl.apply_form Walk.Automatic NONE (SOME "ax")) ax) ctxt
  | NONE => ctxt);
fun rest_of name full =
  (case Long_Name.explode full of
    _ :: b :: rest => if b = name andalso not (null rest) then SOME (Long_Name.implode rest) else NONE
  | _ => NONE);
fun notes kind facts lthy =
  let
    val named =
      facts |> map (fn (a, thms) => (a,
        Thm_Name.expr (Local_Theory.full_name_pos lthy (#1 a)) thms
        |> (map o apfst o map) (uncurry (Global_Theory.name_thm Global_Theory.unofficial2))));
    val phi = Local_Theory.standard_morphism_theory lthy;
    (*a theorem of the theory that is declared again is stored as it is, as concept has it*)
    fun export th =
      (if kind = "" andalso is_global th then th else Morphism.thm phi th)
      |> Thm.has_name_hint th ? Thm.put_name_hint (Thm.get_name_hint th);
    val local_ctxt =
      Context_Position.not_really lthy
      |> kind <> "" ? Coming.put (SOME (Assumption.all_assms_of lthy));
    val stored =
      Attrib.partial_evaluation local_ctxt named
      |> (map o apsnd o map) (fn (ths, atts) => (map export ths, (map o map) (Token.transform phi) atts));
    val results = #1 (Attrib.local_notes kind named local_ctxt);
    val local_facts = map2 (fn ((b, _), _) => fn (_, ths) => ((b, []), [(ths, [])])) facts results;
    fun declare ctxt = ctxt
      |> Attrib.local_notes kind (Attrib.transform_facts (Local_Theory.standard_morphism lthy ctxt) local_facts) |> #2
      |> Attrib.local_notes kind (map (apfst (K Binding.empty_atts)) stored) |> #2;
  in
    lthy
    |> Local_Theory.background_theory (Attrib.global_notes kind stored #> #2)
    |> Local_Theory.map_contexts (K declare)
    |> pair results
  end;
fun begin_block name thy =
  let
    val elems = (case AList.lookup (op =) (! content) name of SOME es => es | NONE => error ("no block " ^ name));
    val facts = Global_Theory.facts_of thy;
    val old =
      if ! aliases then
        Facts.fold_static (fn (full, _) =>
          (case rest_of name full of SOME rest => cons (rest, full) | NONE => I)) facts []
      else [];
    fun setup thy =
      #4 (#1 (Expression.read_declaration ([], []) I elems (Proof_Context.init_global thy)))
      |> Mark.put (SOME name)
      |> fold (fn (rest, full) => Proof_Context.alias_fact (Binding.qualified_name rest) full) old;
    val {define, abbrev, declaration, theory_registration, locale_dependency, pretty, ...} =
      Local_Theory.operations_of (Named_Target.theory_init thy);
  in
    thy
    |> Local_Theory.init
        {background_naming = Name_Space.mandatory_path name (Sign.naming_of thy), setup = setup, conclude = I}
        {define = define, notes = notes, abbrev = abbrev, declaration = declaration,
          theory_registration = theory_registration, locale_dependency = locale_dependency, pretty = pretty}
    |> ! hand_axiom ? Local_Theory.map_contexts (K axiom_over)
  end;
(*the functions, for the theories below Probe; openings: those that the package makes*)
val openings = Unsynchronized.ref 0;
val functions: Concept.block_functions =
 {block_of = Option.map (pair "concept") o Mark.get,
  open_block = fn (_, name) => fn thy =>
    (openings := ! openings + 1; begin_block name thy),
  coming_premises = coming_premises};

(*concept's post-processing hook in short: a premise that is the axiom `ax` of the block is removed*)
fun hook ctxt th =
  let
    val axs = the_default [] (try (Proof_Context.get_thms ctxt) "ax");
    fun go i th =
      if i < 1 then th
      else
        (case find_first (fn ax => Thm.prop_of ax aconv nth (Thm.prems_of th) (i - 1)) axs of
          SOME ax =>
            go (i - 1) (Rule_Cases.save th (ax RSN (i, th))
              |> (Tpl.has_consumes th andalso i <= Rule_Cases.get_consumes th) ? Rule_Cases.add_consumes ~1)
        | NONE => go (i - 1) th);
  in go (Thm.nprems_of th) th end;
val setup = Context.theory_map (Concept.add_post_processing 1 (instance_hook hook));

end;


(*the theory Probe has the attribute and the command; every probe's theories are on it*)
val _ =
  Theory.setup
    (Tpl.setup #> Cpt.setup #> Cpt5.setup #> Concept.put_block_functions (SOME Block.functions)
      #> Thy_Header.add_keywords
        [(("concept_block", Position.none), Keyword.command_spec (Keyword.thy_decl_block, []))]);
val _ =
  Outer_Syntax.command ("concept_block", Position.none) "probe"
    (Parse.name --| Parse.begin >> (fn name => Toplevel.begin_main_target true (Block.begin_block name)));


(**** the checks (a) and (b) of checks.ML, at every command and at every hand-over from ML ****)

structure Steps =
struct

val steps = Unsynchronized.ref ([]: Checks.step list);
val text = Unsynchronized.ref "";

fun contexts_of st : Checks.contexts =
  {thy = Toplevel.theory_of st,
   ctxt = Context.cases (K NONE) SOME (Toplevel.generic_theory_of st)
     handle Toplevel.UNDEF => SOME (Toplevel.context_of st)};

fun enter what closed earlier later =
  let val made = ! Tpl.instances_made; val _ = Tpl.instances_made := [] in
    Unsynchronized.change steps (cons
      {text = what, earlier = earlier, later = later, made = made, closed = closed})
  end;

fun of_theory thy : Checks.contexts = {thy = thy, ctxt = NONE};
fun of_proof ctxt : Checks.contexts = {thy = Proof_Context.theory_of ctxt, ctxt = SOME ctxt};

(*asked at the end of the body, so that nothing in it is read or run in between*)
fun faults () = maps Checks.step (rev (! steps));

end;

structure Outer_Syntax =
struct
  open Outer_Syntax;
  fun parse_text thy init pos text =
    (Steps.text := text; Outer_Syntax.parse_text thy init pos text);
end;

structure Toplevel =
struct
  open Toplevel;
  fun command_errors tr st =
    let
      val res as (_, result) = Toplevel.command_errors tr st;
      val closed =
        member (op =) [Keyword.qed, Keyword.qed_script, Keyword.qed_block, Keyword.qed_global,
          Keyword.next_block, Keyword.prf_close, Keyword.thy_end] (Toplevel.kind_of tr);
    in
      (case result of
        SOME st' =>
          Steps.enter (Toplevel.name_of tr ^ " in " ^ quote (! Steps.text)) closed
            [Steps.contexts_of st] (Steps.contexts_of st')
      | NONE => Tpl.instances_made := []);
      res
    end;
end;

structure Context =
struct
  open Context;
  fun theory_map f thy =
    let val thy' = Context.theory_map f thy in
      Steps.enter "a hand-over from ML" false [Steps.of_theory thy] (Steps.of_theory thy'); thy'
    end;
  fun proof_map f ctxt =
    let val ctxt' = Context.proof_map f ctxt in
      Steps.enter "a hand-over from ML" false [Steps.of_proof ctxt] (Steps.of_proof ctxt'); ctxt'
    end;
end;


(**** what the bodies share ****)

structure J =
struct

fun label s st = (writeln s; st);
val failed = Unsynchronized.ref ([]: string list);   (*the commands that failed in exec*)
(*one text; at an error the state stays as it was before the text's failing command*)
fun exec text st =
  (writeln ("> " ^ text);
   fold (fn tr => fn st =>
     (case Toplevel.command_errors tr st of
       (_, SOME st') => st'
     | (errs, NONE) =>
         (Unsynchronized.change failed (cons (Toplevel.name_of tr));
          writeln ("   ERROR at the command " ^ quote (Toplevel.name_of tr) ^ ": " ^
            oneline (cat_lines (map (#2 o #1) errs))); st)))
     (Outer_Syntax.parse_text (Toplevel.theory_of st)
        (fn () => {skip_theory = false, theory = Toplevel.theory_of st}) Position.start text) st);
(*silent; whether every command went through, and the first error; if not, the state is as before*)
fun try_exec text st0 =
  let
    val (err, st') =
      fold (fn tr => fn (err, st) =>
        if is_some err then (err, st)
        else
          (case Toplevel.command_errors tr st of
            (_, SOME st') => (NONE, st')
          | (errs, NONE) => (SOME (oneline (cat_lines (map (#2 o #1) errs))), st)))
        (Outer_Syntax.parse_text (Toplevel.theory_of st0)
          (fn () => {skip_theory = false, theory = Toplevel.theory_of st0}) Position.start text)
        (NONE, st0);
  in (err, if is_none err then st' else st0) end;

(*the verdict of a case: every expectation beside it holds, or not*)
val {results, finished, ...} = Test_Body.the_body ();
fun verdict name ok = (Unsynchronized.change results (cons (name, ok));
  writeln ("   " ^ (if ok then "AGREES " else "DIFFERS") ^ "  " ^ name));
fun ask_checks () =
  let val faults = Steps.faults () in
    writeln ("\nCHECKS: " ^ string_of_int (length (! Steps.steps)) ^ " steps, " ^
      string_of_int (length faults) ^ " faults");
    faults |> List.app (fn fault => (writeln ("      <<< " ^ fault); verdict "the checks" false))
  end;
fun summary () =
  let
    val _ = ask_checks ();
    val rs = rev (! results); val bad = filter_out #2 rs;
    val _ = finished := true;
  in
    writeln ("\nSUMMARY: " ^ string_of_int (length rs) ^ " expectations, " ^ string_of_int (length bad) ^
      " differ" ^ (if null bad then "" else ": " ^ commas (map #1 bad)));
    writeln "ALL DONE"
  end;

val undef = "Undefined fact";
fun show ctxt th = oneline (Syntax.string_of_term (Config.put show_markup false ctxt) (Thm.prop_of th));
fun reads st n =
  let val ctxt = Toplevel.context_of st in
    (case try (Proof_Context.get_thms ctxt) n of
      SOME ths => commas (map (show ctxt) ths)
    | NONE => undef)
  end;
(*what names read, against what they should read*)
fun expect name rows st =
  let
    val res = map (fn (n, e) => (n, e, reads st n)) rows;
    val _ = res |> List.app (fn (n, e, r) =>
      writeln ("      " ^ n ^ " reads " ^ r ^ (if e = r then "" else "      <<< expected: " ^ e)));
  in verdict name (forall (fn (_, e, r) => e = r) res); st end;
fun check name ok st = (verdict name (ok st); st);
fun equal name shown expected st =
  let val s = shown st in
    writeln ("      " ^ s ^ (if s = expected then "" else "      <<< expected: " ^ expected));
    verdict name (s = expected); st
  end;
(*a text goes through; it fails, with whatever error*)
fun passes name text st =
  let val (err, st') = try_exec text st in
    writeln ("> " ^ text ^ "\n      " ^ (case err of NONE => "accepted" | SOME e => "FAILS: " ^ e));
    verdict name (is_none err); st'
  end;
fun fails name text st =
  let val (err, _) = try_exec text st in
    writeln ("> " ^ text ^ "\n      " ^ (case err of NONE => "accepted" | SOME e => "FAILS: " ^ e));
    verdict name (is_some err); st
  end;
(*it fails, with this in the error*)
fun fails_with name msg text st =
  let val (err, _) = try_exec text st in
    writeln ("> " ^ text ^ "\n      " ^ (case err of NONE => "accepted" | SOME e => "FAILS: " ^ e) ^
      (case err of SOME e => if String.isSubstring msg e then "" else "      <<< expected: " ^ msg
       | NONE => "      <<< expected: " ^ msg));
    verdict name (case err of SOME e => String.isSubstring msg e | NONE => false); st
  end;
(*every theory-level fact whose full name has the piece*)
fun facts_with piece st =
  Facts.dest_static false [] (Global_Theory.facts_of (Toplevel.theory_of st))
  |> filter (fn (n, _) => String.isSubstring piece n) |> sort_by #1;
fun fulls piece st =
  let val ctxt = Toplevel.context_of st; val facts = Global_Theory.facts_of (Toplevel.theory_of st) in
    List.app (fn (n, ths) => writeln ("      bound " ^ n ^ " = " ^ commas (map (show ctxt) ths) ^
      "   printed " ^ Facts.extern ctxt facts n)) (facts_with piece st); st
  end;
(*the theory-level facts whose full name has the piece: full name and printed name, against what is expected*)
fun expect_fulls name piece rows st =
  let
    val ctxt = Toplevel.context_of st; val facts = Global_Theory.facts_of (Toplevel.theory_of st);
    val got = map (fn (n, ths) => (n, Facts.extern ctxt facts n, commas (map (show ctxt) ths))) (facts_with piece st);
    val _ = got |> List.app (fn (n, p, t) => writeln ("      bound " ^ n ^ " = " ^ t ^ "   printed " ^ p));
    val ok = map (fn (n, p, _) => (n, p)) got = sort_by #1 rows;
    val _ = if ok then () else
      writeln ("      <<< expected: " ^ commas (map (fn (n, p) => n ^ " printed " ^ p) (sort_by #1 rows)));
  in verdict name ok; st end;
(*the full names alone*)
fun expect_names name piece names st =
  let val got = map #1 (facts_with piece st); val rows = sort_strings names in
    writeln ("      full names: " ^ space_implode " " got ^
      (if got = rows then "" else "      <<< expected: " ^ space_implode " " rows));
    verdict name (got = rows); st
  end;
(*no command failed since the last call*)
fun clean name st =
  let val bad = ! failed; val _ = failed := [] in verdict (name ^ ": every command passes") (null bad); st end;
fun full_names piece st = space_implode " " (map #1 (facts_with piece st));
fun state_of thy = Toplevel.make_state (SOME (Context.Theory thy));
fun begin name parents =
  let val thy = Theory.begin_theory (name, Position.none) parents in
    Steps.enter ("the beginning of the theory " ^ name) false (map Steps.of_theory parents)
      (Steps.of_theory thy);
    state_of thy
  end;
fun finish st = Theory.end_theory (Toplevel.theory_of st);
fun tag st n =
  (case try (Proof_Context.get_thm (Toplevel.context_of st)) n of
    SOME th => if Tpl.is_instance th then "yes" else "no" | NONE => undef);
fun consumes st n =
  (case try (Proof_Context.get_thm (Toplevel.context_of st)) n of
    SOME th => if Tpl.has_consumes th then string_of_int (Rule_Cases.get_consumes th) else "none" | NONE => undef);
fun load () = hd (split_lines (File.read (Path.explode "/proc/loadavg")));

end;
