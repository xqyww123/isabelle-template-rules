(* p7: the same instances in every order of the declarations and the command, where two ways lead to one argument that have used
   different rules with `!`: a rule with `!` counts as used on the way of each walk *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

val thy1 = Context.the_global_context ();
val nat = string_of_int;
fun given_of st =
  let val thy = Toplevel.theory_of st in
    Tpl.given (Context.Theory thy)
    |> map (oneline o Syntax.string_of_term_global thy) |> sort_strings
  end;
fun dec n a = "declare " ^ n ^ " [" ^ a ^ "]";
fun cmd n = "template_instantiation " ^ n;
fun perms [] = [[]]
  | perms xs = maps (fn x => map (cons x) (perms (remove (op =) x xs))) xs;
fun quiet text st = (case try_exec text st of (NONE, st') => st' | (SOME e, _) => error e);
(*the instances in every order; how many orders differ from `reference`*)
fun survey steps st = map (fn p => (given_of (fold quiet p st), p)) (perms steps);
fun print_classes rs =
  AList.group (op =) rs |> List.app (fn (r, ps) => writeln ("      in " ^ nat (length ps) ^ " orders " ^ nat (length r) ^ " instances: " ^
    commas_quote r ^ "\n         e.g. " ^ space_implode "; " (hd ps)));
(*6 instances in all 120 orders (H); one result in all 720 (G2)*)
fun one name steps st n =
  let
    val _ = writeln ("\n" ^ name ^ "  the distance asked on the way of each walk");
    val rs = survey steps st; val _ = print_classes rs;
    val reference = #1 (hd rs);
    val _ = verdict (name ^ " the same instances in all " ^ nat (length rs) ^ " orders") (forall (fn (r, _) => r = reference) rs);
    val _ = (case n of SOME n => verdict (name ^ " " ^ nat n ^ " instances") (length reference = n) | NONE => ());
  in () end;
(*from g0: G 0, way 1: grow to G 1; way 2: gb to B 0, brg to G 1.  On way 2 grow is not used, so it is applied at G 1 there*)
val gst = state_of thy1
  |> exec "consts G :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\" f1 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where grow: \"G x \<Longrightarrow> G (Suc x)\" and g0: \"G 0\" and gb: \"G 0 \<Longrightarrow> B 0\" and brg: \"B x \<Longrightarrow> G (Suc 0)\" and qlaw: \"G x \<Longrightarrow> f1 x = x\"";
val steps = [dec "grow" "template_chain!", dec "gb" "template_chain!", dec "brg" "template_chain!", dec "qlaw" "template", cmd "g0"];
val _ = one "H" steps gst (SOME 6);
(*two facts and three rules with `!`*)
val gst2 = state_of thy1
  |> exec "consts G :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\" c :: nat f1 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where grow: \"G x \<Longrightarrow> G (Suc x)\" and g0: \"G 0\" and b0: \"B c\" and brg: \"B x \<Longrightarrow> G (Suc 0)\" and gb: \"G (Suc (Suc 0)) \<Longrightarrow> B 0\" and qlaw: \"G x \<Longrightarrow> f1 x = x\"";
val steps2 = [dec "grow" "template_chain!", dec "brg" "template_chain!", dec "gb" "template_chain!", dec "qlaw" "template", cmd "g0", cmd "b0"];
val _ = one "G2" steps2 gst2 NONE;
val _ = summary ();
