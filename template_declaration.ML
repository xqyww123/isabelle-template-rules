(*  Title:      template_declaration.ML

The declaration of template rules and of template argument dest rules.
*)

signature TEMPLATE_DECLARATION =
sig
  val add_rule: Template_Store.registration -> thm -> Context.generic -> Context.generic
  val del_rule: Template_Store.registration -> thm -> Context.generic -> Context.generic

  (*as the user writes it: chain: a chain rule; pattern: selects the trigger premise, with its
    token*)
  type declaration =
   {chain: {bang: bool, qualifier: binding} option, pattern: (Token.T * term) option,
    list: Token.src list}
  val declare_rule: declaration -> attribute
  (*every rule of the theorem*)
  val delete_rules: attribute

  val dest_add: attribute
  val dest_del: attribute

  (*the mark at the constant that an equation is about; a premise with a marked constant is the
    trigger premise of a rule without a pattern*)
  val parameter_add: attribute
  val parameter_del: attribute
end;

structure Template_Declaration: TEMPLATE_DECLARATION =
struct

(** from ML **)

(*a registration on a theory is completed; one that the list of an instance makes while a walk
  runs on the theory, when that walk has ended*)
fun add_rule registration th =
  let val rule = Template_Store.make_rule registration th in
    Template_Store.update_rule rule #>
    Forward_Walk.when_ended
      (Context.mapping (perhaps (Template_Completion.complete rule)) I)
  end;

fun del_rule registration th =
  Template_Store.remove_rule (Template_Store.key_of_rule registration th);



(** what concept provides **)

(*not asked at an instance of a walk, which can have more hypotheses than those of the block*)
fun coming_premises ctxt th =
  if Config.get ctxt Forward_Walk.running then NONE
  else
    Concept_Functions.lookup (Proof_Context.theory_of ctxt)
    |> Option.mapPartial (fn {coming_premises, ...} => coming_premises ctxt th);



(** the checks of a declaration **)

(*what is still to be done with a theorem when it is stored: the premises that come in front of
  it, as the context states them, and the definitions of the context to expand*)
type storing = {to_come: cterm list, expand: term -> term};

val as_it_is: storing = {to_come = [], expand = I};

(*in the reading of a list (own_instance)*)
structure Reading = Proof_Data(type T = storing option; fun init _ = NONE);

(*the errors of a declaration are raised where the user writes it, in a list where that is read: no
  later application reads it again.  The other applications that Isabelle makes of the attribute say
  nothing, and there is then no rule*)
fun is_users (Context.Theory _) = false
  | is_users (Context.Proof ctxt) = Context_Position.is_really_visible ctxt;

fun check context f x =
  SOME (f x) handle ERROR msg =>
    if is_users context orelse is_some (Reading.get (Context.proof_of context)) then error msg
    else NONE;

(*whether Isabelle still exports the theorem from the context. In a block of a concept it does not:
  concept applies the attribute to the theorem that it stores, at every level; what is given
  before that has coming_premises*)
fun is_exported ctxt =
  Local_Theory.level ctxt > 0 andalso
  not (Variable.is_body ctxt) andalso not (Proof_Context.is_stmt ctxt) andalso
  is_none (Template_Record.block_of ctxt);

(*a check is made a second time on the theorem as Isabelle exports it to the target*)
fun export_morphism context =
  (case context of
    Context.Proof ctxt =>
      if is_users context andalso is_exported ctxt
      then SOME (Local_Theory.target_morphism ctxt) else NONE
  | Context.Theory _ => NONE);

fun print_term ctxt t = "\n  " ^ quote (Syntax.string_of_term ctxt t);
fun print_thm ctxt = print_term ctxt o Thm.prop_of;



(** template parameters **)

structure Parameters = Generic_Data
(
  type T = Symset.T;
  val empty = Symset.empty;
  val merge = Symset.merge;
);

(*the constant that a proposition is about: the one at its head, of "t : C ..." C; none of an
  equation, which an abbreviation as "surj f" can stand for*)
fun constant_of prop =
  let
    val t =
      (case perhaps (try HOLogic.dest_Trueprop) prop of
        \<^Const_>\<open>Set.member _ for _ A\<close> => A
      | t => t);
  in
    (case head_of t of
      Const (\<^const_name>\<open>HOL.eq\<close>, _) => NONE
    | Const (c, _) => SOME c
    | _ => NONE)
  end;

(*of the premises with these numbers those whose conclusion is about a marked constant*)
fun parameters_of ctxt prop =
  let
    val marked = Parameters.get (Context.Proof ctxt);
    fun is_parameter i =
      (case constant_of (Logic.concl_of_goal prop i) of
        SOME c => Symset.member marked c
      | NONE => false);
  in filter is_parameter end;

(*the constant that the equation is about.  In the command that defines it in a local theory the
  theorem has a variable in its place, for which the export puts the constant*)
fun constant_of_equation context th =
  let
    val exported = the_default I (Option.map Morphism.thm (export_morphism context)) th;
    val lhs =
      (case Logic.strip_assums_concl (Thm.prop_of exported) of
        \<^Const_>\<open>Trueprop for \<^Const_>\<open>HOL.eq _ for t _\<close>\<close> => SOME t
      | \<^Const_>\<open>Pure.eq _ for t _\<close> => SOME t
      | _ => NONE);
  in
    (case Option.mapPartial constant_of lhs of
      SOME c => c
    | NONE =>
        error ("Bad template parameter: the conclusion is not an equation with a constant other \
          \than \"=\" at the head of its left side" ^ print_thm (Context.proof_of context) th))
  end;

fun change_parameters update = Thm.declaration_attribute (fn th => fn context =>
  (case check context (constant_of_equation context) th of
    SOME c => Parameters.map (update c) context
  | NONE => context));

val parameter_add = change_parameters Symset.insert;
val parameter_del = change_parameters Symset.remove;



(** template rules **)

(* the trigger premise *)

(*the variables of the rule count under their names, on both sides*)
val unvarify =
  Term.map_aterms (fn Var ((x, 0), T) => Free (x, T) | t => t) #>
  Term.map_types (Term.map_atyps (fn TVar ((a, 0), S) => TFree (a, S) | T => T));

(*a pattern with parameters or assumptions is one for the whole premise, another for its conclusion,
  with the parameters under the names that Isabelle prints*)
fun fits thy names pattern prop i =
  let
    val pattern' =
      pattern |> Term.map_aterms
        (fn t as Var ((x, _), T) => if member (op =) names x then Free (x, T) else t | t => t);
    val is_whole =
      not (null (Logic.strip_params pattern) andalso null (Logic.strip_assums_hyp pattern));
    val t = if is_whole then Logic.nth_prem (i, prop) else Logic.concl_of_goal prop i;
  in Pattern.matches thy (pattern', unvarify t) end;

(*the proposition of a theorem as it is stored; to_come: its first premises, which are the
  context's and still to come at the theorem at hand, as the context states them*)
type stored = {prop: term, to_come: cterm list};

(*the premises among which a rule without a pattern has its trigger premise; where they are more
  than one it needs a pattern.  The template parameters; without one the first premise, but every
  premise where premises of the context are still to come*)
fun default_premises ctxt ({prop, to_come}: stored) =
  let val premises = 1 upto Logic.count_prems prop in
    (case parameters_of ctxt prop premises of
      [] => if null to_come then take 1 premises else premises
    | parameters => parameters)
  end;

(*the number of the first premise that the pattern fits; without a pattern the one that
  default_premises gives, of several that require_pattern lets pass the first that is not the
  context's.
  The variables count under the names that Isabelle gives them when it stores the theorem: a rule
  attribute can have left an index at them.  The pattern is printed as the term that is matched,
  not as its text was written: that shows how the text was read, and on the exported theorem no
  text denotes it*)
fun select_premise ctxt pattern (stored as {prop, to_come}: stored) =
  (case pattern of
    NONE =>
      (case default_premises ctxt stored of
        [] =>
          error ("The template rule" ^ print_term ctxt prop ^
            "\nhas no premise that could be its trigger premise")
      | is as i :: _ => the_default i (find_first (fn i => i > length to_come) is))
  | SOME t =>
      let
        val prop' = Term_Subst.zero_var_indexes prop;
        val names = map_filter (fn ((x, 0), _) => SOME x | _ => NONE) (Term.add_vars prop' []);
        val fits_premise = fits (Proof_Context.theory_of ctxt) names t prop';
      in
        (case find_first fits_premise (1 upto Logic.count_prems prop') of
          NONE =>
            error ("The pattern" ^ print_term ctxt (Term.show_dummy_patterns t) ^
              "\nfits no premise of the template rule" ^ print_term ctxt prop')
        | SOME i => i)
      end);

(*the trigger premise has neither a schematic variable nor a parameter at its head, and no dest rule
  opens it*)
fun check_premise context (th, trigger) =
  let
    val ctxt = Context.proof_of context;
    val prem = Logic.nth_prem (trigger, Thm.prop_of th);
    val concl = Logic.strip_assums_concl prem;
    val is_plain = concl aconv prem;

    fun refuse msg = error ("The trigger premise" ^ print_term ctxt prem ^ "\n" ^ msg);
    fun refuse_head what =
      refuse ("has " ^ what ^ " at " ^
        (if is_plain then "its head" else "the head of its conclusion"));
    fun refuse_opened rules =
      let val one = length rules = 1 in
        refuse ("is not atomic: the template dest " ^ (if one then "rule" else "rules") ^
          Template_Names.print_rules " " (map (Template_Names.print_dest_rule ctxt) rules) ^
          (if one then "opens " else "open ") ^ (if is_plain then "it" else "its conclusion"))
      end;
  in
    (case head_of (perhaps (try HOLogic.dest_Trueprop) concl) of
      Var _ => refuse_head "a schematic variable"
    | Bound _ => refuse_head "one of its parameters"
    | _ =>
        (case Template_Store.rules_opening context (th, trigger) of
          [] => ()
        | rules => refuse_opened rules))
  end;


(* the theorem that a context keeps *)

(*the assumptions of the unnamed contexts around, as they are stated, that the export puts in front
  of a theorem, in order: a definition is no premise*)
fun context_premises ctxt =
  Local_Defs.export ctxt (Local_Theory.target_of ctxt) Drule.dummy_thm
  |> #1 |> #2 |> map Thm.cprop_of;

(*the assumption is the last premise: Isabelle counts the premises that a rule consumes, and its
  cases, from the first one on*)
fun put_back th A = Thm.permute_prems 0 1 (Thm.implies_intr A th);

fun storing_of ctxt th =
  (case Reading.get ctxt of
    SOME storing => storing
  | NONE =>
      (case coming_premises ctxt th of
        SOME premises =>  (*concept stores the theorem in the theory*)
          let val thy_ctxt = Proof_Context.init_global (Proof_Context.theory_of ctxt)
          in {to_come = premises, expand = Assumption.export_term ctxt thy_ctxt} end
      | NONE =>
          if is_exported ctxt then
           {to_come = context_premises ctxt,
            expand = Assumption.export_term ctxt (Local_Theory.target_of ctxt)}
          else as_it_is));

fun stored_form ctxt ({to_come, expand}: storing) th : stored =
  let
    val norm = Drule.norm_hhf (Proof_Context.theory_of ctxt) o expand o Thm.term_of;
    val prop = Logic.list_implies (map norm to_come, expand (Thm.prop_of th));
  in {prop = prop, to_come = to_come} end;

(*for a rule without a pattern, where the user writes it: in a visible proof context, also one that
  Isabelle or concept drops afterwards, as at a bundle, since the later applications are not
  visible; where its list has not been read; in the reading of a list.  The other applications, as
  at an interpretation in an unnamed context and at an instance, go by select_premise*)
fun require_pattern context list th (stored as {prop, to_come}: stored) =
  let
    val ctxt = Context.proof_of context;
    val is_written =
      Context.cases (K false) Context_Position.is_visible context orelse
      not (forall Token.checked_src list) orelse is_some (Reading.get ctxt);
    fun refuse reason premises =
      error ("The template rule" ^ print_thm ctxt th ^ "\nneeds a pattern: " ^ reason ^
        implode (map (print_term ctxt) premises) ^ "\nWrite the trigger premise after \"on\"");
  in
    (case (if is_written then default_premises ctxt stored else []) of
      is as _ :: _ :: _ =>
        if null (parameters_of ctxt prop is) then
          refuse ("its context has the " ^ (if length to_come = 1 then "premise" else "premises"))
            (map Thm.term_of to_come)
        else
          refuse "several of its premises are template parameters"
            (map (fn i => Logic.nth_prem (i, prop)) is)
    | _ => ())
  end;

(*where the trigger premise is one still to come, that one alone is put back*)
fun select_rule context pattern th (stored as {to_come, ...}: stored) =
  let
    val added = length to_come;
    val i = select_premise (Context.proof_of context) pattern stored;
    val rule =
      if i > added then (th, i - added)
      else
        let
          val th' =
            put_back th (nth to_come (i - 1))
            |> Rule_Cases.save th
            |> Thm.has_name_hint th ? Thm.put_name_hint (Thm.get_name_hint th);
        in (th', Thm.nprems_of th') end;
  in (tap (check_premise context) rule) end;


(* the names of the rule *)

(*in the text of the attribute a name that the context does not fix and that a variable of the rule
  has, with its type, is that variable.  It is kept as such: left free, a locale or a block that
  fixes the name would put something else for it*)
fun close_names ctxt th =
  let
    val vars =
      Vars.build (Thm.fold_terms {hyps = false} Vars.add_vars (Drule.zero_var_indexes th));
    fun close (t as Free (x, T)) =
          if Vars.defined vars ((x, 0), T) andalso not (Variable.is_fixed ctxt x)
          then Var ((x, 0), T) else t
      | close t = t;
  in Term.map_aterms close end;


(* the attribute list *)

(*the instance that the rule gives at its own trigger premise: in the body of a proof, where a "for"
  of the list can fix the same names again, the variables of the premise fixed, with their types,
  and the premise assumed.  It is discharged without lifting: its assumptions close the premises of
  an argument and do not come back as premises.  It has come: a template rule in the list does not
  get it any more*)
fun own_instance ctxt {to_come, expand} (th, trigger) =
  let
    val premise = Logic.nth_prem (trigger, Thm.prop_of th);
    (*the type variables under their own names too, where import_inst invents names: so the text of
      the list can name them, and a type variable that only the text has gets another name*)
    val tvars = Term.add_tvars premise [];
    val tfrees = Variable.variant_names ctxt (map (apfst #1) tvars);
    val instT = TVars.make (tvars ~~ map TFree tfrees);
    val ((_, inst), ctxt1) =
      Variable.import_inst true [Term_Subst.instantiate (instT, Vars.empty) premise] ctxt;
    val th' =
      Thm.instantiate
        (TVars.map (K (Thm.ctyp_of ctxt1)) instT, Vars.map (K (Thm.cterm_of ctxt1)) inst) th;
    val cprem = Thm.cprem_of th' trigger;
    val (prem, ctxt2) = ctxt1
      |> Variable.declare_term (Thm.term_of cprem)
      |> Reading.put (SOME {to_come = remove (op aconvc) cprem to_come, expand = expand})
      |> Thm.assume_hyps cprem;
    (*the names of the rule's other variables have their types, as those of the premise have: not a
      name that the context has, nor a type with a type variable left open, which no text can give*)
    fun constrain (Var ((x, _), T)) =
          not (Variable.is_declared ctxt2 x orelse Term.exists_subtype is_TVar T) ?
            Variable.declare_constraints (Free (x, T))
      | constrain _ = I;
    val ctxt3 = Term.fold_aterms constrain (Thm.prop_of th') ctxt2;
  in ((Drule.compose (prem, trigger, th'), (instT, inst)), Variable.set_body true ctxt3) end;

(*read once, where it is written: by one run on this instance, with nothing visible, in which a
  hand-over begins no walk; every source keeps the values that this run assigns.  Their terms and
  types are put back to the variables of the rule, as Eisbach closes the text of a match
  (match_method.ML), so that each instance can give them its own
  (Template_Application.instantiate_list); a variable of the rule that this run has not fixed is
  taken by its name (close_names).  The variables are named from zero, as a local theory names
  those of the rule before it applies the attribute again.
  An attribute that check_src gives no name comes from a source that Isabelle has closed without
  values: it was evaluated where no trigger premise was found.  attribute: named in the message*)
fun read_list ctxt attribute storing (th, trigger) list0 =
  if forall Token.checked_src list0 then list0
  else
    let
      fun print ctxt = cartouche o Syntax.string_of_term ctxt o Thm.prop_of;
      val list = map (Attrib.check_src ctxt) list0;
      val _ =
        if forall Token.checked_src list then ()
        else
          error ("The attribute list of the template rule " ^ print ctxt th ^
            " could not be read: Isabelle has evaluated it\nbefore the trigger premise was there.\n\
              \Declare the stored theorem in a command of its own: \"lemmas x = ...\" and then \
              \\"declare x [" ^ attribute ^ " ...]\"");

      val th0 = Drule.zero_var_indexes th;
      val ((inst, insts), ctxt') = own_instance ctxt storing (th0, trigger);
      val reverts = Variable.import_inst_revert insts;
      val phi =
        Morphism.morphism "Template_Declaration.read_list"
         {binding = [],
          typ = [K (Term_Subst.instantiateT_frees (#1 reverts))],
          term = [K (close_names ctxt th0 o Term_Subst.instantiate_frees reverts)],
          fact = []};
      fun close tok =
        let val tok' = Token.transform phi (Token.closure tok)
        in ignore (Token.assign (Token.get_value tok') tok); tok' end;
      fun read () =
        let
          val list' = (map o map) Token.init_assignable list;
          val _ =
            Thm.proof_attributes (map (Attrib.attribute ctxt) list') inst
              (Context.proof_map Forward_Walk.begin_queue
                (Context_Position.set_visible false ctxt'));
        in (map o map) close list' end;
      fun refuse msg =
        error ("Error in the attribute list of the template rule " ^ print ctxt th ^
          ", applied to its instance " ^ print ctxt' inst ^ ":\n" ^ msg);
    in
      (case Exn.result read () of
        Exn.Res list' => list'
      | Exn.Exn (THM (msg, _, _)) => refuse msg
      | Exn.Exn exn => refuse (Runtime.exn_message exn))
    end;

val list_facts = Template_Store.list_values (fn Token.Fact (_, ths) => ths | _ => []);

(*where the target is a theory, its copy of the rule gets the list as it was read in the block*)
fun check_list context th list =
  let
    val ctxt = Context.proof_of context;
    val facts =
      distinct Thm.eq_thm_prop (map (Thm.transfer'' context) (list_facts list));
    val terms = distinct (op aconv) (Template_Store.list_terms list);
    fun has_hyps context' = not o null o Thm.undeclared_hyps context';
    fun refuse _ [] = ()
      | refuse (singular, plural) printed =
          let val one = length printed = 1 in
            error ("The attribute list of the template rule" ^ print_thm ctxt th ^
              "\nuses the " ^ (if one then singular else plural) ^ implode printed ^
              "\nwhich " ^ (if one then "depends" else "depend") ^
              " on this context; the rule cannot be kept outside it. \
                \Declare the rule in a locale, or with \"notes\" in the header of the context")
          end;
    val refuse_facts = refuse ("fact", "facts") o map (print_thm ctxt);
    val refuse_terms = refuse ("term", "terms") o map (print_term ctxt);
    (*a term also with a type variable of the block: the copy has a schematic one in its place, so
      that no instance would give the term its values*)
    fun check_block ctxt =
      let
        val target = Local_Theory.target_of ctxt;
        val is_fixed = Variable.is_newly_fixed ctxt target;
        fun is_declared a = Variable.is_declared ctxt a andalso not (Variable.is_declared target a);
        fun fact_depends th =
          has_hyps (Context.Proof target) th orelse
          exists is_fixed (Thm.fold_terms {hyps = true} Term.add_free_names th []);
        fun term_depends t =
          exists is_fixed (Term.add_free_names t []) orelse
          exists is_declared (Term.add_tfree_names t []);
      in (refuse_facts (filter fact_depends facts); refuse_terms (filter term_depends terms)) end;
    val _ = refuse_facts (filter (has_hyps context) facts);
  in
    (case (context, export_morphism context) of
      (Context.Proof ctxt, SOME _) =>
        if is_none (Named_Target.bottom_locale_of ctxt) then check_block ctxt else ()
    | _ => ())
  end;


(* the declaration *)

type declaration =
 {chain: {bang: bool, qualifier: binding} option, pattern: (Token.T * term) option,
  list: Token.src list};

fun declare_rule ({chain, pattern = pattern0, list = list0}: declaration) =
  Thm.declaration_attribute (fn th => fn context =>
    let
      val ctxt = Context.proof_of context;
      val pattern = Option.map #2 pattern0;
      val storing = storing_of ctxt th;
      val stored = stored_form ctxt storing th;
      val _ = if is_none pattern then require_pattern context list0 th stored else ();
      (*the source that Isabelle keeps has the pattern over the variables of the rule*)
      fun close_pattern (tok, t) =
        ignore (Token.assign (SOME (Token.Term (close_names ctxt th t))) tok);

      fun check_exported () =
        export_morphism context |> Option.app (fn phi =>
          let
            val pattern' = Option.map (Morphism.term phi) pattern;
            val th' = Morphism.thm phi th;
          in
            check_premise context
              (th', select_premise ctxt pattern' (stored_form ctxt as_it_is th'))
          end);
    in
      (case check context (select_rule context pattern th) stored of
        NONE => context
      | SOME (rule as (th', trigger)) =>
          let
            val _ = Option.app close_pattern pattern0;
            val attribute = if is_some chain then "template_chain" else "template";
            val list = read_list ctxt attribute storing rule list0;
          in
            (case check context (check_exported o check_list context th') list of
              NONE => context
            | SOME () =>
                add_rule
                 {binding = Template_Store.rule_binding th, trigger = trigger, chain = chain,
                  list = list} th' context)
          end)
    end);

(*every form in which a context can have kept the theorem*)
val delete_rules = Thm.declaration_attribute (fn th => fn context =>
  let
    val assms =
      (case context of Context.Proof ctxt => Assumption.all_assms_of ctxt | Context.Theory _ => []);
    val forms = th :: map (put_back th) assms;
  in fold Template_Store.remove_rules forms context end);



(** template argument dest rules **)

(*a change of the table on a theory is completed; one that the list of an instance makes while a
  walk runs on the theory, when that walk has ended*)
fun change_dest_rules update rule context =
  let
    val context' = update rule context;
    val is_unchanged =
      eq_set Thm.eq_thm_prop (apply2 Template_Store.dest_rules_of (context, context'));
    val complete = Template_Completion.complete_dest rule;
  in
    context'
    |> not is_unchanged ? Forward_Walk.when_ended (Context.mapping (perhaps complete) I)
  end;


(* the checks *)

(*the guard: the rule itself is taken apart with the table that has it; the limit ends a loop among
  the rules that were in the table*)
fun check_dest_rule context th =
  if Thm.no_prems th then
    error ("The template dest rule" ^ print_thm (Context.proof_of context) th ^
      "\nhas no premise")
  else
    let val context' = Template_Store.add_dest_rule th context in
      ignore (Template_Store.own_parts_of context' (Thm.transfer'' context' th))
        handle Template_Store.OPENS_OWN =>
          error ("The template dest rule" ^ print_thm (Context.proof_of context) th ^
            "\nis not registered: it opens its own result, \
              \so taking a fact apart with it does not end")
        | Template_Store.DEST_LIMIT _ =>
          error ("The template dest rule" ^ print_thm (Context.proof_of context) th ^
            "\nis not registered: taking its own result apart has not ended after " ^
            Template_Store.print_dest_limit context)
    end;

fun check_exported_dest_rule context th th' =
  let val ctxt = Context.proof_of context in
    (case context_premises ctxt of
      [] => check_dest_rule context th'
    | A :: _ =>
        error ("The template dest rule" ^ print_thm ctxt th ^
          "\ncannot be declared in a context with assumptions: \
            \outside the context its first premise would be" ^ print_term ctxt (Thm.term_of A) ^
          "\nDeclare it in the theory or in a locale, or with \"notes\" in the header of the \
            \context"))
  end;

(*the template rules whose trigger premise the dest rule opens, in one of its forms*)
fun warn_disabled context th exported =
  let
    val ctxt = Context.proof_of context;
    fun is_disabled ({thm, trigger, ...}: Template_Store.rule) =
      th :: the_list exported |> exists (fn dest_rule =>
        Template_Store.opens_trigger (Context.theory_of context) dest_rule (thm, trigger));
    val printed =
      filter is_disabled (Template_Store.rules_of context)
      |> map (Template_Names.print_rule ctxt) |> distinct (op =);
    val n = length printed;
    val more = if n <= 5 then [] else [("and " ^ string_of_int (n - 5) ^ " more", false)];
    val (premises, rules, them) =
      if n = 1 then ("premise", "rule", "it") else ("premises", "rules", "them");
  in
    if n = 0 then ()
    else
      warning ("The template dest rule" ^ print_thm ctxt th ^
        "\nopens the trigger " ^ premises ^ " of the template " ^ rules ^
        Template_Names.print_rules " " (take 5 printed @ more) ^
        "and disables " ^ them ^ " in every context that has the dest rule")
  end;


(* the declaration *)

val dest_add = Thm.declaration_attribute (fn th => fn context =>
  let
    val exported = Option.map (fn phi => Morphism.thm phi th) (export_morphism context);
    fun check_forms () =
     (check_dest_rule context th; Option.app (check_exported_dest_rule context th) exported);
  in
    (case check context check_forms () of
      NONE => context
    | SOME () =>
       (if is_users context then warn_disabled context th exported else ();
        change_dest_rules Template_Store.add_dest_rule th context))
  end);

val dest_del = Thm.declaration_attribute (change_dest_rules Template_Store.del_dest_rule);

end;
