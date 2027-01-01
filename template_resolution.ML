(*  Title:      template_resolution.ML

One template rule at one argument: the probe of the size of the instance, RS, the premises of the
argument closed by the assumptions of the trigger premise or kept, the values that the variables
of the trigger premise have then.
*)

signature TEMPLATE_RESOLUTION =
sig
  (*Too_Large: above Forward_Walk.size_bound; Unifier: one, and not too large*)
  datatype 'a answer = No_Unifier | Several_Unifiers | Too_Large | Unifier of 'a
  (*the argument at the premise with this number: the symbols of the proposition that RSN would
    give, each beta-step of its normalization counted as one more*)
  val probe: Context.generic -> thm -> int * thm -> int answer
  val has_unifier: Context.generic -> thm -> Template_Store.rule -> bool
  (*how many premises of the argument an instance keeps where the trigger premise stood, as with OF:
    all of them, or none.  None at a trigger premise with parameters or assumptions, which close
    them, nor in the place of a case with a name*)
  val kept: Template_Store.rule -> thm -> int
  (*the instance, NONE where a premise of the argument is left that it does not keep; values: what
    the variables of the trigger premise stand for, as in values_thm; leaves_open: one of them
    stands for a variable, or for a term with a variable at its head*)
  val resolve: Context.generic -> thm -> Template_Store.rule ->
    {thm: thm, values: cterm, leaves_open: bool} option answer
end;

structure Template_Resolution: TEMPLATE_RESOLUTION =
struct

datatype 'a answer = No_Unifier | Several_Unifiers | Too_Large | Unifier of 'a;


(* the probe *)

exception TOO_LARGE;

(*what a bound variable stands for: a term with the values of its own bound variables, or nothing,
  where the normal form has the bound variable*)
datatype value = Value of term * value list | No_Value;

(*counted in the beta-normal form under the unifier, which is not built*)
fun normal_size env t0 =
  let
    fun count n = if n < Forward_Walk.size_bound then n + 1 else raise TOO_LARGE;

    fun size (t $ u, values) args n = size (t, values) ((u, values) :: args) n
      | size (Abs (_, _, t), values) (arg :: args) n = size (t, Value arg :: values) args (count n)
      | size (Abs (_, _, t), values) [] n = size (t, No_Value :: values) [] (count n)
      | size (Bound i, values) args n =
          (case nth values i of
            Value closure => size closure args n
          | No_Value => size_args args (count n))
      | size (Var v, _) args n =
          (case Envir.lookup env v of
            SOME t => size (t, []) args n
          | NONE => size_args args (count n))
      | size _ args n = size_args args (count n)
    and size_args args n = fold (fn arg => size arg []) args n;
  in size (t0, []) [] 0 end;

(*the disagreement pairs and the first environment are those of RSN (Thm.bicompose_aux)*)
fun probe context arg (i, rule) =
  let
    val prems = Thm.prems_of rule;
    val trigger = nth prems (i - 1);
    val inc = Thm.maxidx_of rule + 1;
    val lift_abs = Logic.lift_abs inc trigger;
    val (arg_prems, arg_concl) = Logic.strip_horn (Thm.prop_of arg);

    val trigger_concl =
      Logic.rlist_abs (rev (Logic.strip_params trigger), Logic.strip_assums_concl trigger);
    val pairs =
      (lift_abs arg_concl, trigger_concl) ::
        map (apply2 lift_abs) (Thm.tpairs_of arg) @ Thm.tpairs_of rule;
    val env0 = Envir.empty (Thm.maxidx_of arg + inc);

    val inst_prems = take (i - 1) prems @ map (Logic.lift_all inc trigger) arg_prems @ drop i prems;
    val inst_prop = Logic.list_implies (inst_prems, Thm.concl_of rule);
  in
    (case Seq.chop 2 (Unify.unifiers (context, env0, pairs)) of
      ([], _) => No_Unifier
    | ([(env, _)], _) => (Unifier (normal_size env inst_prop) handle TOO_LARGE => Too_Large)
    | _ => Several_Unifiers)
  end;

fun has_unifier context arg ({thm, trigger, ...}: Template_Store.rule) =
  (case probe context arg (trigger, thm) of No_Unifier => false | _ => true);


(* the premises of the argument *)

(*whether the trigger premise is a case with a name; the cases behind the named ones have none*)
fun is_named_case ({thm, trigger, ...}: Template_Store.rule) =
  Properties.defined (Thm.get_tags thm) "case_names" andalso
    let val i = trigger - Rule_Cases.get_consumes thm
    in 0 < i andalso i <= length (#1 (Rule_Cases.get thm)) end;

(*loop_rule: NONE where the trigger premise has parameters or assumptions*)
fun kept (rule as {loop_rule, ...}: Template_Store.rule) arg =
  if is_some loop_rule andalso not (is_named_case rule) then Thm.nprems_of arg else 0;

(*premise p by its assumption a alone: the others are deleted, as filter_prems_tac deletes
  assumptions; not where the two have several unifiers*)
fun assume_only ctxt a p st =
  let
    val n = length (Logic.strip_assums_hyp (Logic.get_goal (Thm.prop_of st) p));
    val tac =
      rotate_tac a p THEN
      REPEAT_DETERM_N (n - 1) (eresolve_tac ctxt [Drule.thin_rl] p) THEN
      assume_tac ctxt p;
  in (case Seq.chop 2 (tac st) of ([st'], _) => SOME st' | _ => NONE) end;

(*the k premises from premise i on, the last first, each by one of the m assumptions of the trigger
  premise: the last tries m, ..., 1; behind a premise that assumption a has closed the next tries
  a - 1, ..., 1, m, ..., a.  NONE as soon as no assumption closes a premise*)
fun close_premises ctxt (i, k, m) =
  let
    fun close 0 _ st = SOME st
      | close j a st =
          ((a downto 1) @ (m downto a + 1))
          |> get_first (fn b => Option.map (pair b) (assume_only ctxt b (i + j - 1) st))
          |> Option.mapPartial (fn (b, st') => close (j - 1) (if b = 1 then m else b - 1) st');
  in close k m end;


(* the instance *)

(*the first premise has the values, as in values_thm*)
fun discharge_values th =
  let
    val values = Thm.dest_arg (Thm.cprem_of th 1);
    val (_, ts) = strip_comb (Term.strip_abs_body (Thm.term_of values));
  in
   {thm = Thm.implies_elim th (Drule.mk_term values), values = values,
    leaves_open = exists (is_Var o head_of o Term.strip_abs_body) ts}
  end;

(*the probe does not count the premise of the values, which is no part of the instance*)
fun resolve context arg (rule as {thm, trigger, values_thm, ...}: Template_Store.rule) =
  let
    (*as RSN, which has the unifier read its options and its visibility from the theory; here it
      reads them from the context of the walk, as in the probe*)
    fun rsn (tha, (i, thb)) =
      (case Seq.chop 2
          (Thm.biresolution (Context.cases (K NONE) SOME context) false [(false, tha)] i thb) of
        ([th], _) => SOME (Thm.solve_constraints th)
      | _ => NONE);
    fun close inst =
      if kept rule arg = Thm.nprems_of arg then SOME inst
      else
        let val m = length (Logic.strip_assums_hyp (nth (Thm.prems_of thm) (trigger - 1)))
        in close_premises (Context.proof_of context) (trigger + 1, Thm.nprems_of arg, m) inst end;
    fun instance () =
      rsn (Thm.transfer'' context arg, (trigger + 1, Thm.transfer'' context values_thm))
      |> Option.mapPartial close
      |> Option.map (Drule.flexflex_unique NONE #> discharge_values);
  in
    (case probe context arg (trigger, thm) of
      Unifier _ => Unifier (instance ())
    | No_Unifier => No_Unifier
    | Several_Unifiers => Several_Unifiers
    | Too_Large => Too_Large)
  end;

end;
