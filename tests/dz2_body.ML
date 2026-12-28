(* dz2: the chain that a command's declaration carries, as it is: a later walk under the
   limit goes on from it, in the locale, and behind an interpretation where the argument arrives unchanged. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
val g_gen = ("G ?x", "G (Suc ?x)");
fun g_loop fact start next = loop_text fact [(start, [("up", next)], g_gen)];
val lib = begin "Lib" [probe]
  |> x "consts G :: `nat => bool` W :: `nat => bool`"
  |> axioms ["g0: `G 0`", "up: `G x ==> G (Suc x)`", "law: `G x ==> W x`"]
  |> limit 20 |> finish;
fun T () = begin "T" [lib] |> x "locale L = fixes n :: nat assumes h: `G n`" |> x "declare law [template]" |> x "declare up [template_chain]";
val loop0 = g_loop "G 0" "G 0" "G (Suc 0)";

val _ = writeln "\nW1  the command in a locale, then a proof in the locale";
val _ = T () |> zero |> cmd "(in L) h" |> clean "W1" |> gives "W1 the command in the locale" 2 []
  |> x "lemma (in L) True" |> x "proof -" |> zero |> x "note h [apply_templates]"
  |> gives "W1' a proof in the locale goes on from the chain: the law, and the round stopped" 1 [g_loop "G n" "G n" "G (Suc n)"];

val _ = writeln "\nW2  the same command, then a proof that interprets the locale: the fact arrives changed, nothing of the record is there";
val _ = T () |> cmd "(in L) h" |> x "lemma True" |> x "proof -" |> x "interpret j: L 0 by standard (rule g0)" |> zero |> x "note j.h [apply_templates]"
  |> clean "W2" |> gives "W2 one round from the fact" 3 [loop0];

val _ = writeln "\nW3  a fact of the theory handed over in the locale, then a proof that interprets the locale: the entry and its chain are there";
val _ = T () |> zero |> cmd "(in L) g0" |> clean "W3" |> gives "W3 the command in the locale at a fact of the theory" 2 []
  |> x "lemma True" |> x "proof -" |> x "interpret j: L 0 by standard (rule g0)" |> zero |> x "note g0 [apply_templates]"
  |> clean "W3'" |> gives "W3' the walk goes on from the carried chain: the law, and the round stopped" 1 [loop0];
val _ = T () |> x "lemma True" |> x "proof -" |> x "interpret j: L 0 by standard (rule g0)" |> zero |> x "note g0 [apply_templates]"
  |> clean "W3''" |> gives "W3'' without the command: one round" 3 [loop0];
val _ = summary ();
