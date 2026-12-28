(* s0: smoke test of emul_j.ML *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";
val thy1 = Context.the_global_context ();

val _ =
  state_of thy1
  |> exec "axiomatization P :: \"nat \<Rightarrow> bool\" and Q :: \"nat \<Rightarrow> bool\" and e :: nat where pe: \"P e\" and r1 [template]: \"P x \<Longrightarrow> Q x\""
  |> exec "template_instantiation pe"
  |> expect "smoke-theory" [("pe.r1", "Q e")]
  |> check "tag" (fn st => tag st "pe.r1" = "yes")
  |> fulls "Probe.pe."
  |> exec "lemma assumes h: \"P 3\" shows True"
  |> exec "proof -"
  |> exec "note h [apply_templates]"
  |> expect "smoke-proof" [("h.r1", "Q 3")];
val _ = summary ();
