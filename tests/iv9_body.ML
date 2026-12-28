(* iv9: two instances of one rule with one proposition and different values in the list are two instances; without a term in the
   list they are one *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
fun T' () = T ()
  |> x "consts Q2 :: `nat => nat => bool` axiomatization where q2: `Q2 x z ==> S x y` and a1: `Q2 d 1` and a2: `Q2 d 2` and a12: `Q2 d 1 & Q2 d 2`";
val _ = T' () |> label "\nA  a rule attribute" |> x "lemma r [template [put_y `g x z`]]: `Q2 x z ==> S x y` by (rule q2)"
  |> cmd "a1" |> cmd "a2" |> expect "A1" [("a1.r", "S d (g d 1)"), ("a2.r", "S d (g d 2)")];
val _ = T' () |> label "\nB  a declaration" |> x "lemma r [template [shows_arg `g x z`]]: `Q2 x z ==> S x y` by (rule q2)" |> forget
  |> cmd "a1" |> args_are "B1" "g d 1 at S d ?y" |> zero |> cmd "a2" |> args_are "B2" "g d 2 at S d ?y" |> made "B2" 1
  |> zero |> cmd "a2" |> args_are "B3 the command again" "" |> made "B3" 0;
val _ = T' () |> label "\nC  in a proof, one fact with two parts" |> x "lemma r [template [put_y `g x z`]]: `Q2 x z ==> S x y` by (rule q2)"
  |> x "notepad begin" |> x "note a12 [apply_templates]" |> expect "C1" [("a12.r", "S d (g d 1), S d (g d 2)")] |> x "end";
val _ = T' () |> label "\nD  without a term in the list: one instance, one name" |> x "lemma r [template [simp]]: `Q2 x z ==> S x y` by (rule q2)"
  |> zero |> cmd "a1" |> cmd "a2" |> made "D1" 1 |> expect "D1" [("a1.r", "S d ?y"), ("a2.r", undef)];
val _ = T' () |> label "\nE  a rule of a locale: what was given is carried with the values of the list"
  |> x "lemma (in L) r [template [shows_arg `g z x`]]: `Q2 x v ==> S x y` by (rule q2)"
  |> x "context L begin" |> forget |> cmd "a1" |> args_are "E1" "g z d at S d ?y" |> x "end"
  |> x "context L begin" |> zero |> cmd "a1" |> made "E2 the locale opened again" 0 |> x "end"
  |> x "notepad begin" |> x "interpret l: L 5 ." |> forget |> zero
  |> x "note a1 [apply_templates]" |> made "E3 at an interpretation in a proof" 0
  |> zero |> x "note a2 [apply_templates]" |> made "E4 another fact, the same value" 0 |> x "end";
val _ = summary ();
