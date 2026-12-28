(* pp1: the parameters of a trigger premise against names that are fixed in the context. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "C0" [probe]
  |> x "axiomatization P :: `nat => bool` and Q :: `nat => bool` and R :: bool and P2 :: `nat => nat => bool` and S :: `nat => bool` and V :: `nat => bool` where pq: `P n ==> Q n` and r: `(!!x. P x) ==> R` and pall: `P n` and r0: `(!!i. P2 i j) ==> S j` and r00: `V j ==> (!!i. P2 i j) ==> S j` and v: `V (Suc i)`"
  |> x "locale L = fixes x :: nat begin lemma d: `P x ==> Q x` by (rule pq) end"
  |> x "locale I = fixes i :: nat" |> finish;
fun T () = begin "T" [st0];
fun count n want = equal n here want;

(*the dest rule is about the fixed x alone; the trigger premise is for every x and is not opened by it*)
val _ = T () |> label "\nA  a dest rule about the fixed x, then the rule whose parameter is x" |> x "context L begin"
  |> ok "A dest rule" "declare d [template_argument_dest]" |> ok "A the rule is accepted" "declare r [template]"
  |> count "A one rule" "(!!x. P x) ==> R" |> zero |> cmd "pall" |> made "A" 1;
val _ = T () |> label "\nA'  the same with another name of the parameter" |> x "context L begin"
  |> ok "A' dest rule" "declare d [template_argument_dest]" |> ok "A' the rule is accepted" "declare r [rename_abs y, template]"
  |> count "A' one rule" "(!!y. P y) ==> R";
val _ = T () |> label "\nB  the rule first: no warning that it is disabled" |> x "context L begin"
  |> ok "B the rule" "declare r [template]" |> zero |> ok "B dest rule" "declare d [template_argument_dest]" |> said "B nothing said" [];

(*patterns where the premise has a free variable with the name of its parameter: Isabelle prints the parameter as ia*)
val _ = T () |> label "\nD  in a locale that fixes i: as printed" |> x "context I begin"
  |> ok "D as printed" "declare r0 [where j = i, template on `P2 ia i`]" |> count "D" "(!!ia. P2 ia i) ==> S i";
val _ = T () |> label "\nD'" |> x "context I begin" |> ok "D' P2 _ i" "declare r0 [where j = i, template on `P2 _ i`]";
val _ = T () |> label "\nE  in an unnamed context that fixes i" |> x "context fixes i :: nat begin" |> ok "E P2 _ i" "lemmas r1 [template on `P2 _ i`] = r0 [where j = i]";
(*the schematic variable and the parameter have one name: Isabelle prints both as they are*)
val _ = T () |> label "\nF  on the theory: as printed"
  |> ok "F as printed" "declare r00 [OF v, template on `P2 i (Suc ?i)`]" |> count "F" "(!!i. P2 i (Suc ?i)) ==> S (Suc ?i)";
val _ = summary ();
