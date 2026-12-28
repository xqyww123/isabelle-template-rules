(* x1: an error in the attribute list of a rule is an error of the declaration: an undefined fact, a list that cannot work on an instance.
   The list fails at the first application, whose context is not really visible. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

val st0 = state_of (Context.the_global_context ()) |> exec "axiomatization A :: \"nat \<Rightarrow> bool\" and B :: \"nat \<Rightarrow> bool\" and S :: \"nat \<Rightarrow> bool\" where ab: \"A x \<Longrightarrow> B x\" and sc: \"S 0\" and asb: \"A x \<Longrightarrow> S y \<Longrightarrow> B x\"";
(*wrong lists fail at the command and the right one passes; a misspelt name is in p2*)
val _ = st0 |> fails "[where x = 0], x fixed by the trigger premise" "declare ab [template [where x = 0]]" |> fails "[OF sc]" "declare ab [template [OF sc]]"
  |> fails "[THEN sc]" "declare ab [template [THEN sc]]" |> fails "[OF nofact]" "declare ab [template [OF nofact]]"
  |> fails "[where z = 0]" "declare asb [template [where z = 0]]" |> passes "[where y = 0]" "declare asb [template [where y = 0]]";
val _ = summary ();
