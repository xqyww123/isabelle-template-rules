(*  Title:      template_rules.ML

The interface of the package; its attributes and its commands.
*)

signature TEMPLATE_RULES =
sig
  (*rules. trigger: the number of the trigger premise; chain: a chain rule, bang: with "!"; an
    empty binding: no name, for a rule that is registered: no change. The list has neither
    "apply_templates" nor "template_chain!", and names no fact with a hypothesis that a context
    of the registration lacks. A schematic variable in a term or type that the list carries is a
    variable of the theorem, under the name that Drule.zero_var_indexes gives it: at an instance
    those of the trigger premise get their values. The morphism of an attribute of Attrib.internal
    does the same to a term or type; a fact it leaves as it is*)
  type registration = Template_Store.registration
  val add_rule: registration -> thm -> Context.generic -> Context.generic
  val del_rule: registration -> thm -> Context.generic -> Context.generic
  (*the binding that "template" passes: from the name hint of the theorem, its qualifiers optional*)
  val rule_binding: thm -> binding

  (*the attributes, with the N of "(limit N)" and the name of the fact*)
  val apply_templates: int option -> binding option -> attribute
  val apply_templates_query: int option -> binding option -> attribute
  val is_instance: thm -> bool

  (*the step of a package: see forward_walk.ML.  key_of: the proposition by which the walk knows a
    fact*)
  val key_of: thm -> term
  type walk = Forward_Walk.walk
  type step = Forward_Walk.step
  type node = Forward_Walk.node
  datatype form = datatype Forward_Walk.form
  val form: walk -> form
  val level: walk -> int
  val is_handed_over: walk -> bool
  val limit: walk -> int
  val count: walk -> int
  val add: walk -> int -> unit
  val curve: walk -> term -> int
  val curve_bound: walk -> int
  val left: walk -> unit
  val at_end: walk -> (Context.generic -> Context.generic) -> unit
  (*the walk runs in a context that is not visible.  cond_warning: a warning of the step, given
    where the walk speaks.  is_visible: whether the context of the hand-over that began the walk
    is visible (Context_Position.is_visible_generic), also in a walk that says nothing, as the
    first that a command's note begins*)
  val cond_warning: walk -> (unit -> string) -> unit
  val is_visible: walk -> bool
  val together: (Context.generic -> Context.generic) -> Context.generic -> Context.generic
  val hand_over: node -> Context.generic -> Context.generic
  (*for what a package does where a list applies its attribute: whether a walk runs, true also
    while the list of a declaration is read, in a context that is dropped, and false where the
    note of a command applies the list; an action for the time when the running walk has ended,
    at once where none runs*)
  val running: bool Config.T
  val when_ended: (Context.generic -> Context.generic) -> Context.generic -> Context.generic
  (*what another package has made of a fact*)
  val hand_on: {fact: thm, name: binding option, qualifier: binding} -> thm list ->
    Context.generic -> Context.generic
  (*the loop detection: one run for a walk, for each node the chain of the steps that led to it; see
    forward_walk.ML and forward_loop_detection.ML*)
  type label = Forward_Walk.label
  type chain = Forward_Walk.chain
  datatype origin = datatype Forward_Walk.origin
  val chain: walk -> thm list * thm -> chain
  val extend: walk -> label Forward_Loop_Detection.step -> chain -> chain
  val loop_at: walk -> Proof.context -> int -> chain -> string * int -> bool
  val with_origin: origin -> (Context.generic -> Context.generic) ->
    Context.generic -> Context.generic
  (*also for the traversals of the package outside a walk*)
  val is_choice: theory -> label Forward_Loop_Detection.loop -> bool
  val one_line: Proof.context -> term -> string
  val round_lines: Proof.context -> (term -> string) -> label Forward_Loop_Detection.loop ->
    string list
  (*what one instance counts, by its argument; default: curve*)
  val set_instance_count: (walk -> term -> int) -> Context.generic -> Context.generic

  (*apply_templates_query at every fact that a context indexes; at the assumptions in the header of a
    block.  Both need the Pure patch of the feature template_rules*)
  val auto_apply_templates: bool Config.T
  val auto_apply_templates_at_context: bool Config.T
  val forward_app_limit: int Config.T
  val forward_app_limit_at_context: int Config.T
  (*how many dest steps in a row the taking apart of a template argument may make*)
  val template_argument_dest_limit: int Config.T

  (*what Minilang asks for, whose session does not import this one*)
  val minilang:
   {together: (Context.generic -> Context.generic) -> Context.generic -> Context.generic,
    apply_templates_query: attribute, is_instance: thm -> bool}

  (*for tests and tools*)
  val observe_instances: ((string * thm) list -> unit) -> Context.generic -> Context.generic
  val rules_of: Context.generic -> Template_Store.rule list
  val dest_rules_of: Context.generic -> thm list
  val record_of: Context.generic -> Template_Record.record
  val block_records_of: Context.generic -> ((string * string) * Template_Record.record) list
end;

structure Template_Rules: TEMPLATE_RULES =
struct

(** interface **)

type registration = Template_Store.registration;
val add_rule = Template_Declaration.add_rule;
val del_rule = Template_Declaration.del_rule;
val rule_binding = Template_Store.rule_binding;

val is_instance = Template_Application.is_instance;

val key_of = Forward_Walk.key_of;
type walk = Forward_Walk.walk;
type step = Forward_Walk.step;
type node = Forward_Walk.node;
datatype form = datatype Forward_Walk.form;
val form = Forward_Walk.form;
val level = Forward_Walk.level;
val is_handed_over = Forward_Walk.is_handed_over;
val limit = Forward_Walk.limit;
val count = Forward_Walk.count;
val add = Forward_Walk.add;
val curve = Forward_Walk.curve;
val curve_bound = Forward_Walk.curve_bound;
val left = Forward_Walk.left;
val at_end = Forward_Walk.at_end;
val cond_warning = Forward_Walk.cond_warning;
val is_visible = Forward_Walk.is_visible;
fun together f = Forward_Walk.together f o Template_Record.enter_walk;
fun hand_over node = Forward_Walk.hand_over NONE node o Template_Record.enter_walk;
val running = Forward_Walk.running;
val when_ended = Forward_Walk.when_ended;
val hand_on = Template_Application.hand_on;
type label = Forward_Walk.label;
type chain = Forward_Walk.chain;
datatype origin = datatype Forward_Walk.origin;
val chain = Forward_Walk.chain;
val extend = Forward_Walk.extend;
val loop_at = Forward_Walk.loop_at;
val with_origin = Forward_Walk.with_origin;
val is_choice = Forward_Walk.is_choice;
val one_line = Forward_Walk.one_line;
val round_lines = Forward_Walk.round_lines;
val set_instance_count = Template_Application.set_instance_count;

val forward_app_limit = Forward_Walk.forward_app_limit;
val forward_app_limit_at_context = Forward_Walk.forward_app_limit_at_context;
val template_argument_dest_limit = Template_Store.template_argument_dest_limit;

val observe_instances = Template_Application.observe_instances;
val rules_of = Template_Store.rules_of;
val dest_rules_of = Template_Store.dest_rules_of;
val record_of = Template_Record.get_record o Template_Record.read_record;
val block_records_of = Template_Record.block_records;



(** attributes **)

(* template, template_chain *)

val full_name = Sign.full_name \<^theory>;
val templateN = full_name \<^binding>\<open>template\<close>;
val template_chainN = full_name \<^binding>\<open>template_chain\<close>;
val apply_templatesN = full_name \<^binding>\<open>apply_templates\<close>;

local

val parse_pattern =
  Scan.option (Scan.lift (Args.$$$ "on" |-- Scan.ahead (Scan.one Token.not_eof)) --
    Scan.peek (fn context =>
      Args.named_term
        (Syntax.read_prop
          (Proof_Context.set_mode Proof_Context.mode_pattern (Context.proof_of context)))));

(*a quoted term is no qualifier, so a pattern without "on" is refused*)
val parse_qualifier =
  Scan.optional
    (Scan.unless (Args.$$$ "on" || Args.del)
      (Scan.ahead (Scan.one (Long_Name.is_identifier o Token.content_of)) |-- Parse.binding))
    Binding.empty;

datatype args = Del | Add of Template_Declaration.declaration;

val parse_template =
  parse_pattern -- Scan.lift Parse.opt_attribs
    >> (fn (pattern, list) => Add {chain = NONE, pattern = pattern, list = list});

val parse_template_chain =
  Scan.lift (Scan.optional (Args.bang >> K true) false -- parse_qualifier) --
    parse_pattern -- Scan.lift Parse.opt_attribs
    >> (fn (((bang, qualifier), pattern), list) =>
      Add {chain = SOME {bang = bang, qualifier = qualifier}, pattern = pattern, list = list});

fun check_outer (SOME outer) (Add {chain = SOME {bang = true, ...}, ...}) =
      error ("The attribute \"template_chain!\" cannot be used in " ^ quote outer ^
        "; use [template_chain!] directly and do not put it into the [" ^ outer ^ "]")
  | check_outer _ _ = ();

(*the attributes of the package in a list are parsed with their own parsers. outer: the attribute
  in whose list the text stands*)
fun parse_args outer name : args context_parser =
  (Scan.lift Args.del >> K Del ||
    (if name = templateN then parse_template else parse_template_chain))
  :|-- (fn args => fn (context, toks) =>
    let
      val here = Long_Name.base_name name;
      val _ = check_outer outer args;
      fun check_src src =
        let val inner = Attrib.check_name_generic context (Token.name_of_src src) in
          if inner = apply_templatesN then
            error ("The attribute \"apply_templates\" cannot be used in " ^ quote here ^ "; " ^
              (if name = templateN then "use \"template_chain\" to declare a chain rule"
               else "a chain rule does not need it"))
          else if inner = templateN orelse inner = template_chainN then
            let val parser = parse_args (SOME here) inner
            in ignore (Token.syntax_generic parser src context) end
          else ()
        end;
      val _ = (case args of Add {list, ...} => List.app check_src list | Del => ());
    in (args, (context, toks)) end);

fun template_attribute name =
  parse_args NONE name >>
    (fn Del => Template_Declaration.delete_rules
      | Add declaration => Template_Declaration.declare_rule declaration);

in

val _ =
  Theory.setup
   (Attrib.setup \<^binding>\<open>template\<close> (template_attribute templateN)
      "declaration of template rule" #>
    Attrib.setup \<^binding>\<open>template_chain\<close> (template_attribute template_chainN)
      "declaration of chain rule" #>
    Attrib.setup \<^binding>\<open>template_argument_dest\<close>
      (Attrib.add_del Template_Declaration.dest_add Template_Declaration.dest_del)
      "declaration of template dest rule" #>
    Attrib.setup \<^binding>\<open>template_parameter\<close>
      (Attrib.add_del Template_Declaration.parameter_add Template_Declaration.parameter_del)
      "declaration of template parameter");

end;


(* apply_templates *)

(*under the limit wherever it acts; the limit is that of the fact, in the context where it is
  written; by hand none is none*)
fun apply_attribute form limit name = Thm.declaration_attribute (fn th => fn context =>
  (case context of
    Context.Theory thy =>
      if Context_Position.is_visible_global thy then
        error "The attribute \"apply_templates\" can only be used in a proof or in the header of a \
          \context; use the command \"template_instantiation\" here"
      else context
  | Context.Proof _ =>
      if form = Automatic andalso is_instance th then context
      else
        context
        |> Template_Record.enter_walk
        |> (form = By_Hand orelse is_some limit) ?
            Forward_Walk.put_limit (Forward_Walk.key_of th) limit
        |> Template_Application.hand_fact
            {depth = SOME Forward_Walk.Under_Limit,
              name = Option.map (rpair 0 o Binding.long_name_of) name, base = NONE}
            form th));

val apply_templates = apply_attribute By_Hand;
val apply_templates_query = apply_attribute Automatic;

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>apply_templates\<close>
      (Scan.lift
        (Scan.optional (Args.query >> K true) false --
          Scan.option (Args.parens (Args.$$$ "limit" |-- Parse.nat)) -- Scan.option Parse.binding)
        >> (fn ((query, limit), name) =>
          (if query then apply_templates_query else apply_templates) limit name))
      "template application to fact");



(** commands **)

(*each rule as the attribute that declares it, with its trigger premise as the pattern*)
fun print_rules ctxt =
  let
    val context = Context.Proof ctxt;
    fun pretty_chain {bang, qualifier} =
      Pretty.str (if bang then "template_chain!" else "template_chain") ::
        (if Binding.is_empty qualifier then [] else [Binding.pretty qualifier]);
    fun pretty_rule (rule as {thm, trigger, chain, list, ...}: Template_Store.rule) =
      let
        val name = map Pretty.str (the_list (Template_Names.rule_name ctxt rule));
        val premise = Syntax.pretty_term ctxt (Logic.nth_prem (trigger, Thm.prop_of thm));
        val attribute =
          the_default [Pretty.str "template"] (Option.map pretty_chain chain) @
            [Pretty.str "on", Pretty.quote premise] @ Attrib.pretty_attribs ctxt list;
      in
        Pretty.item [Pretty.block (Pretty.breaks
          (name @ [Pretty.enclose "[" "]:" (Pretty.breaks attribute), Thm.pretty_thm ctxt thm]))]
      end;
  in
   [Pretty.big_list "template rules:" (map pretty_rule (rules_of context)),
    Pretty.big_list "template dest rules:"
      (map (Thm.pretty_thm_item ctxt) (dest_rules_of context))]
  end |> Pretty.chunks |> Pretty.writeln;

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>print_template_rules\<close>
    "print template rules and template dest rules"
    (Scan.succeed (Toplevel.keep (print_rules o Toplevel.context_of)));

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>template_instantiation\<close>
    "apply template rules to facts"
    (Scan.option
        (Args.parens (Args.$$$ "saturated" |-- Scan.optional Parse.nat 100000)) -- Parse.thms1
      >> uncurry Template_Instantiation.command);



(** the beginning of a theory **)

(*where concept's record is there, Concept registers the completion behind its own functions of
  Theory.at_begin, so that the instances are made with what concept has at the first command of
  the theory; this registration then does nothing*)
val _ =
  Theory.setup (Theory.at_begin (fn thy =>
    if is_some (Concept_Functions.lookup thy) then NONE
    else Template_Completion.complete_at_begin thy));



(** indexed facts **)

val add_indexed_facts =
  @{optional_feature Proof_Context.Indexed_Facts.add ::
    \<open>int -> (thm list -> Proof.context -> Proof.context) ->
      Context.generic -> Context.generic\<close>} (Context.the_global_context ());


(* flags *)

(*where the flag is not available its name is an attribute with the syntax of a boolean option that
  refuses to turn it on, so that a text which turns it off loads everywhere*)
fun setup_flag available binding =
  let
    val (config, register) = Attrib.config_bool binding (K false);
    val parse_value =
      Parse.$$$ "=" |-- (Args.$$$ "false" >> K false || Args.$$$ "true" >> K true) ||
      Scan.succeed true;
    fun refuse value = Thm.declaration_attribute (fn _ => fn context =>
      if value then
        error ("Cannot turn on " ^ Config.name_of config ^ ": this Isabelle lacks the feature \
          \\"template_rules\", run `conda install isabelle-template-rules`")
      else context);
    val _ =
      Theory.setup
        (if available then register
         else
          Attrib.setup binding (Scan.lift parse_value >> refuse)
            "configuration option (not available)");
  in config end;

val auto_apply_templates =
  setup_flag (is_some add_indexed_facts) \<^binding>\<open>auto_apply_templates\<close>;

val auto_apply_templates_at_context =
  setup_flag (is_some add_indexed_facts andalso is_some Forward_Walk.is_header)
    \<^binding>\<open>auto_apply_templates_at_context\<close>;


(* the function on indexed facts *)

(*concept's function first, whatever the flags of this package say: a premise about a concept that
  it learns from the facts is then not left on their instances.  In a header also the facts of the
  element "notes" are indexed, which are no assumptions.  The instances that a walk binds go to
  neither: what they handed on would escape the limit of the walk*)
fun take_indexed ths ctxt0 =
  if Template_Application.binds_instances ctxt0 then ctxt0
  else
    let
      val ctxt =
        (case Concept_Functions.lookup (Proof_Context.theory_of ctxt0) of
          SOME {indexed_facts, ...} => indexed_facts ths ctxt0
        | NONE => ctxt0);
      val is_header = the_default (K false) Forward_Walk.is_header;
      val is_due =
        if Config.get ctxt auto_apply_templates then K true
        else if Config.get ctxt auto_apply_templates_at_context andalso is_header ctxt
        then member Thm.eq_thm_prop (Assumption.all_prems_of ctxt)
        else K false;
      val apply = Thm.attribute_declaration (apply_templates_query NONE NONE);
    in
      (case filter is_due ths of
        [] => ctxt
      | due => Context.proof_map (together (fold apply due)) ctxt)
    end;

val _ =
  add_indexed_facts |> Option.app (fn add =>
    Theory.setup (Context.theory_map (add 0 take_indexed)));



(** for Minilang **)

val minilang =
 {together = together, apply_templates_query = apply_templates_query NONE NONE,
  is_instance = is_instance};

end;
