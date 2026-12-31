(* sl1: the second package's step stops at the fact handed over and also at an instance below it: one stop of one fact, said once in every form *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rx_pre.ML");
val _ = writeln "BODY";
val base1 = begin "Base1" [base] |> x "consts E :: `nat => bool`" |> axioms ["gk: `gr a`", "ee: `E x ==> E (ff x)`", "e2: `gr x ==> E x`"] |> finish;
fun T name = begin name [base1] |> x "declare e2 [template [extract5]]" |> limit 5 |> anew;

val _ = second_rules base1 ["pgrow", "gp", "ee"];
val _ = writeln "\nA  on a theory";
val _ = T "A" |> x "declare gk [extract5]" |> says "A" [limit_text' "gr a" 5] |> clean "A";
val _ = writeln "\nB  in a proof";
val _ = T "B" |> x "notepad begin" |> x "note gk [extract5]" |> says "B" [limit_text' "gr a" 5] |> clean "B";
val _ = writeln "\nC  the command, in both forms";
val _ = T "C" |> x "declare tg [template [extract5]]" |> anew |> cmd "h" |> says "C the default form" [limit_text' "H a" 5] |> clean "C";
val _ = T "C'" |> x "declare tg [template [extract5]]" |> anew |> cmd "(saturated 50) h" |> says "C the saturated form" [limit_text' "H a" 5] |> clean "C'";

val _ = second_rules base1 ["ee"];
val _ = writeln "\nD  it stops at the instance alone";
val _ = T "D" |> x "declare gk [extract5]" |> says "D" [limit_text' "gr a" 5] |> clean "D";
val _ = summary ();
