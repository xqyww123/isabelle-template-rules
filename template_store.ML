(*  Title:      template_store.ML

The store of template rules and the table of template argument dest rules.
*)

signature TEMPLATE_STORE =
sig
  (*trigger: the number of the trigger premise; chain: a chain rule, bang: with "!"*)
  type registration =
   {binding: binding, trigger: int, chain: {bang: bool, qualifier: binding} option,
    list: Token.src list}
  (*as the loop detection has a rule: with the trigger premise in front; deepens: whether it can
    make a fact deeper*)
  type loop_rule = {key: (string * int) lazy, thm: thm, deepens: bool lazy}
  (*values_thm: thm with one more premise in front, TERM (%z. z v1 ... vn), v1, ..., vn the
    variables of the trigger premise and its type variables, each as TYPE: in an instance it has
    their values.
    loop_rule: NONE where the trigger premise has parameters or assumptions*)
  type rule =
   {key: Forward_Walk.rule_key, thm: thm, values_thm: thm, binding: binding, trigger: int,
    chain: {bang: bool, qualifier: binding} option, list: Token.src list,
    loop_rule: loop_rule option}
  (*what the function gives for the values of the tokens of a list, also for those inside a source
    that is such a value*)
  val list_values: (Token.value -> 'a list) -> Token.src list -> 'a list
  (*the terms and the types among these values, a type as TYPE*)
  val list_terms: Token.src list -> term list
  val key_of_rule: registration -> thm -> Forward_Walk.rule_key
  val make_rule: registration -> thm -> rule
  val trigger_concl: rule -> term
  (*the binding that the name hint of a theorem gives, its qualifiers optional; none: empty*)
  val rule_binding: thm -> binding
  (*of the names behind a chain rule with this qualifier*)
  val qualifiers: binding -> string list
  (*for the loop detection*)
  val dest_rule_key: thm -> string * int

  (*in the order of declaration*)
  val rules_of: Context.generic -> rule list
  val has_rule: Context.generic -> rule -> bool
  (*each with its number in the order of declaration*)
  val retrieve: Context.generic -> term -> (int * rule) list
  val update_rule: rule -> Context.generic -> Context.generic
  val remove_rule: Forward_Walk.rule_key -> Context.generic -> Context.generic
  (*every rule of the theorem*)
  val remove_rules: thm -> Context.generic -> Context.generic

  val dest_rules_of: Context.generic -> thm list
  val has_dest_rule: Context.generic -> thm -> bool
  val add_dest_rule: thm -> Context.generic -> Context.generic
  val del_dest_rule: thm -> Context.generic -> Context.generic
  (*whether the dest rule opens the trigger premise; those of the table that do*)
  val opens_trigger: theory -> thm -> thm * int -> bool
  val rules_opening: Context.generic -> thm * int -> thm list
  (*what the fact gives at the first premise of each rule, its own variables fixed; a rule at which
    it gives nothing is passed over*)
  val dest_results: Context.generic -> thm -> thm list -> (thm * thm) list

  val template_argument_dest_limit: int Config.T
  (*for messages: "100 dest steps in a row (template_argument_dest_limit = 100)"*)
  val print_dest_limit: Context.generic -> string
  (*the taking apart of a fact; the exception, at the limit on its depth, has the fact at which it
    stopped*)
  exception DEST_LIMIT of thm
  val parts_of: Context.generic -> thm -> thm list
  (*each part with the dest steps that took it out: the dest rule and what it gave*)
  val opened_parts: Context.generic -> thm -> ((thm * thm) list * thm) list
  (*the taking apart of a dest rule with the table that has it; the exception, as soon as the rule
    itself opens a part of its own result*)
  exception OPENS_OWN
  val own_parts_of: Context.generic -> thm -> thm list
end;

structure Template_Store: TEMPLATE_STORE =
struct

(** template rules **)

type registration =
 {binding: binding, trigger: int, chain: {bang: bool, qualifier: binding} option,
  list: Token.src list};

type loop_rule = {key: (string * int) lazy, thm: thm, deepens: bool lazy};

type rule =
 {key: Forward_Walk.rule_key, thm: thm, values_thm: thm, binding: binding, trigger: int,
  chain: {bang: bool, qualifier: binding} option, list: Token.src list,
  loop_rule: loop_rule option};


(* the key *)

(*two lists are the same if the checked names and the contents of the argument tokens are equal, and
  the values that the tokens carry where they can be compared: facts by their propositions, terms,
  types*)

fun source_text src =
  space_implode "\001"
    (#1 (Token.name_of_src src) :: map Token.content_of (Token.args_of_src src));

fun list_values select =
  let
    fun values tok =
      (case Token.get_value tok of
        SOME (Token.Source src) => maps values src
      | SOME value => select value
      | NONE => []);
  in maps (maps values) end;

fun value_terms (Token.Term t) = [t]
  | value_terms (Token.Typ T) = [Logic.mk_type T]
  | value_terms _ = [];

val list_terms = list_values value_terms;

val key_values =
  list_values
    (fn Token.Fact (_, ths) => map Forward_Walk.key_of ths
      | value => map Term_Subst.zero_var_indexes (value_terms value));

fun chain_text NONE = "rule"
  | chain_text (SOME {bang = false, ...}) = "chain"
  | chain_text (SOME {bang = true, ...}) = "chain!";

(*a key of the loop detection is a string and a number: a text that is equal for equal keys*)
fun loop_key ((t, (ts, s)): Forward_Walk.rule_key) =
  let
    open XML.Encode;
    val encode_term = Term_XML.Encode.term_raw o Term.map_abs_vars (K "");
  in (YXML.string_of_body (triple encode_term (list encode_term) string (t, ts, s)), 0) end;

fun make_loop_rule key th trigger : loop_rule option =
  let val prem = nth (Thm.prems_of th) (trigger - 1) in
    if Logic.strip_assums_concl prem aconv prem then
      let val th' = Thm.trim_context (Thm.permute_prems 0 (trigger - 1) th) in
        SOME
         {key = Lazy.lazy (fn () => loop_key key), thm = th',
          deepens = Lazy.lazy (fn () => Forward_Loop_Detection.can_deepen th')}
      end
    else NONE
  end;

fun key_of_rule ({trigger, chain, list, ...}: registration) th : Forward_Walk.rule_key =
  (Forward_Walk.key_of th,
    (key_values list,
      space_implode "\002"
        (string_of_int trigger :: chain_text chain :: map source_text list)));

(*a goal of Isar keeps its schematic variables so (implicit_vars, Isar/proof.ML)*)
fun add_values th trigger =
  let
    val prem = Logic.nth_prem (trigger, Thm.prop_of th);
    val vars =
      map Var (rev (Term.add_vars prem [])) @
      map (Logic.mk_type o TVar) (rev (Term.add_tvars prem []));
    val values = Abs ("z", map fastype_of vars ---> propT, list_comb (Bound 0, vars));
    val premise = Thm.global_cterm_of (Thm.theory_of_thm th) (Logic.mk_term values);
  in Thm.implies_intr premise th end;

(*the variables of the list are named from zero, each term by itself, as Isabelle does at an
  interpretation (Expression.prep_goal): an export from a block gives a variable of the block the
  index 1 beside a variable of the rule*)
val zero_var_indexes =
  Token.transform (Morphism.morphism "Template_Store.zero_var_indexes"
   {binding = [], typ = [K (Logic.type_map Term_Subst.zero_var_indexes)],
    term = [K Term_Subst.zero_var_indexes], fact = []});

fun make_rule (registration as {binding, trigger, chain, list}) th : rule =
  let val key = key_of_rule registration th in
   {key = key, thm = Thm.trim_context th, values_thm = Thm.trim_context (add_values th trigger),
    binding = binding, trigger = trigger, chain = chain,
    list = (map o map) (Token.trim_context o zero_var_indexes) list,
    loop_rule = make_loop_rule key th trigger}
  end;

fun trigger_concl ({thm, trigger, ...}: rule) =
  Logic.strip_assums_concl (Logic.nth_prem (trigger, Thm.prop_of thm));

fun rule_binding th =
  if Thm.has_name_hint th then
    let
      val (name, index) = Thm.get_name_hint th;
      val name' = the_default name (Long_Name.dest_local name);
    in Binding.qualified_name (Thm_Name.short (name', index)) end
  else Binding.empty;

val qualifiers = Long_Name.explode o Binding.long_name_of;

fun dest_rule_key th = loop_key (Forward_Walk.key_of th, ([], "dest"));


(* data *)

(*the next number; the rules, each with its number in the order of declaration.  The whole rule is
  the first index term: a merge looks each rule up by it (Item_Net.member)*)
type rules = int * (int * rule) Item_Net.T;

fun add_rule rule ((next, rules): rules) : rules =
  (next + 1, Item_Net.update (next, rule) rules);

structure Rules = Generic_Data
(
  type T = rules;
  val empty =
    (0, Item_Net.init (Forward_Walk.eq_rule_key o apply2 (#key: rule -> Forward_Walk.rule_key) o
        apply2 #2)
      (fn (_, rule) => [#1 (#key rule), trigger_concl rule]));
  (*those that only the second has come behind, in their order*)
  fun merge (data1 as (_, rules1), data2 as (_, rules2)) =
    if pointer_eq (data1, data2) then data1
    else
      fold add_rule
        (order_list (filter_out (Item_Net.member rules1) (Item_Net.content rules2))) data1;
);

val get_rules = #2 o Rules.get;

val rules_of = order_list o Item_Net.content o get_rules;
fun has_rule context rule = Item_Net.member (get_rules context) (0, rule);
val retrieve = Item_Net.retrieve o get_rules;

(*an equal key: only the binding and the qualifier are replaced, in the place of the rule; the empty
  binding leaves the binding as it is*)
fun update_rule (rule: rule) =
  Rules.map (fn data as (next, rules) =>
    (case Item_Net.lookup rules (0, rule) of
      [] => add_rule rule data
    | (number, {key, thm, values_thm, binding, trigger, chain, list, loop_rule}) :: _ =>
        let val binding' = if Binding.is_empty (#binding rule) then binding else #binding rule in
          if binding' = binding andalso #chain rule = chain then data
          else
            (next, rules |> Item_Net.update (number,
             {key = key, thm = thm, values_thm = values_thm, binding = binding', trigger = trigger,
              chain = #chain rule, list = list, loop_rule = loop_rule}))
        end));

fun remove which =
  Rules.map (apsnd (Item_Net.filter (fn (_, {key, ...}: rule) => not (which key))));

fun remove_rule key = remove (fn key' => Forward_Walk.eq_rule_key (key, key'));
fun remove_rules th = remove (fn (prop, _) => prop aconv Forward_Walk.key_of th);



(** template argument dest rules **)

structure Dest_Rules = Generic_Data
(
  type T = thm Item_Net.T;
  val empty = Thm.item_net_elim;
  val merge = Item_Net.merge;
);

val dest_rules_of = rev o Item_Net.content o Dest_Rules.get;
val has_dest_rule = Item_Net.member o Dest_Rules.get;
val add_dest_rule = Dest_Rules.map o Item_Net.update o Thm.trim_context;
fun del_dest_rule th = not (Thm.no_prems th) ? Dest_Rules.map (Item_Net.remove th);


(* matching *)

fun opens thy t rule = Pattern.matches thy (Thm.major_prem_of rule, t);

(*in the order of declaration*)
fun matching context t =
  let val t' = Envir.beta_eta_contract t in
    rev (Item_Net.retrieve_matching (Dest_Rules.get context) t')
    |> filter (opens (Context.theory_of context) t')
  end;

(*the trigger premise is taken as a fact: its parameters as variables, its assumptions as premises.
  As free variables (Logic.concl_of_goal) they could be caught by a dest rule about a variable that
  the context fixes*)
fun trigger_fact (th, trigger) =
  let
    val prem = Logic.nth_prem (trigger, Thm.prop_of th);
    val i = maxidx_of_term prem + 1;
    val vars = map_index (fn (j, (x, T)) => Var ((x, i + j), T)) (Logic.strip_params prem);
  in subst_bounds (rev vars, Logic.strip_assums_concl prem) end;

fun opens_trigger thy rule trigger = opens thy (trigger_fact trigger) rule;
fun rules_opening context = matching context o trigger_fact;


(* taking apart *)

val template_argument_dest_limit =
  Attrib.setup_config_int \<^binding>\<open>template_argument_dest_limit\<close> (K 100);

fun print_dest_limit context =
  let val limit = Config.get_generic context template_argument_dest_limit in
    (if limit = 1 then "1 dest step" else string_of_int limit ^ " dest steps in a row") ^
    " (" ^ Config.name_of template_argument_dest_limit ^ " = " ^ string_of_int limit ^ ")"
  end;

(*the variables of the fact are fixed (Variable.trade), as Simpdata.mk_atomize does*)
fun dest_results _ _ [] = []
  | dest_results context th rules =
    let
      fun results th' =
        rules |> map_filter (fn rule =>
          Option.map (pair rule) (try (op RS) (th', Thm.transfer'' context rule)));
    in
      if Thm.maxidx_of (Thm.adjust_maxidx_thm ~1 th) = ~1 then results th
      else
        let
          val ctxt = Variable.declare_thm th (Context.proof_of context);
          val (th', ctxt') = Variable.import true [th] ctxt |>> (the_single o #2);
          val (rules', ths) = split_list (results th');
        in rules' ~~ Variable.export ctxt' ctxt ths end
    end;

(*one dest step applies each dest rule whose first premise matches the conclusion; the results
  replace the fact*)
fun dest_step context th = dest_results context th (matching context (Thm.concl_of th));

exception DEST_LIMIT of thm;
exception OPENS_OWN;

(*the recursion of Simpdata.mk_atomize, with the dest steps from the argument to the fact at hand,
  latest first; own: the dest rule under registration*)
fun take_apart own context =
  let
    val limit = Config.get_generic context template_argument_dest_limit;
    fun is_own (rule, _) = eq_option Thm.eq_thm_prop (own, SOME rule);
    fun parts dests th =
      (case dest_step context th of
        [] => [(rev dests, th)]
      | results =>
          if exists is_own results then raise OPENS_OWN
          else if length dests >= limit then raise DEST_LIMIT th
          else maps (fn dest => parts (dest :: dests) (#2 dest)) results);
  in parts [] end;

val opened_parts = take_apart NONE;
val parts_of = map #2 oo opened_parts;
fun own_parts_of context th = map #2 (take_apart (SOME th) context th);

end;
