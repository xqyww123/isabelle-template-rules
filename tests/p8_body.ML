(* p8: a rule made by a list in a block with assumptions: nothing is completed below theory level *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val comp = begin "E" [probe]
  |> exec "consts hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" A0 :: nat B0 :: nat C0 :: nat f0 :: \"nat \<Rightarrow> nat\" g0 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where comp: \"hom A B f \<Longrightarrow> hom B C g \<Longrightarrow> hom A C (\<lambda>x. g (f x))\""
  |> exec "declare comp [template [template [simp]]]";
fun has st = Bool.toString (can (fn () => Goal.prove (Toplevel.context_of st) [] [] (Syntax.read_prop (Toplevel.context_of st) "hom A0 C0 (\<lambda>x. g0 (f0 x))")
  (fn {context, ...} => HEADGOAL (asm_full_simp_tac context))) ());
(*an inner template without a pattern takes the block's first assumption for its trigger premise, so the instance of two facts is never made*)
fun blk texts (expected: bool * bool) = comp |> label ("\nblock  " ^ space_implode "; " texts)
  |> exec "context assumes hf: \"hom A0 B0 f0\" and hg: \"hom B0 C0 g0\" begin" |> fold exec texts
  |> equal ("blk " ^ space_implode "; " texts ^ ": the composite by simp in the block") has (Bool.toString (#1 expected))
  |> exec "template_instantiation hg hf" |> equal ("blk " ^ space_implode "; " texts ^ ", the command again") has (Bool.toString (#2 expected));
val _ = blk ["template_instantiation hf hg"] (false, false);
val _ = blk ["template_instantiation hg hf"] (false, false);
(*here the inner template has a pattern that names the instance's own premise*)
val comp2 = begin "E2" [probe]
  |> exec "consts hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" A0 :: nat B0 :: nat C0 :: nat f0 :: \"nat \<Rightarrow> nat\" g0 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where comp: \"hom A B f \<Longrightarrow> hom B C g \<Longrightarrow> hom A C (\<lambda>x. g (f x))\""
  |> exec "declare comp [template [template on \"hom _ C g\" [simp]]]";
(*the composite is made only for facts that arrive in that order, since nothing is completed there; the command written again makes what is lacking*)
fun blk2 texts (expected: bool * bool) = comp2 |> label ("\nblock, the inner template with the pattern \"hom _ C g\":  " ^ space_implode "; " texts)
  |> exec "context assumes hf: \"hom A0 B0 f0\" and hg: \"hom B0 C0 g0\" begin" |> fold exec texts
  |> equal ("blk2 " ^ space_implode "; " texts ^ ": the composite by simp in the block") has (Bool.toString (#1 expected))
  |> exec "template_instantiation hg hf" |> equal ("blk2 " ^ space_implode "; " texts ^ ", the command again") has (Bool.toString (#2 expected));
val _ = blk2 ["template_instantiation hf hg"] (true, true);
val _ = blk2 ["template_instantiation hg hf"] (false, true);
val _ = blk2 ["template_instantiation hf", "template_instantiation hg"] (true, true);
val _ = blk2 ["template_instantiation hg", "template_instantiation hf"] (false, true);
val _ = summary ();
