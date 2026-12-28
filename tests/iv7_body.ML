(* iv7: a rule stated in a block inside a locale, its list with the variable of the block: the values after the block, in the
   locale opened again and at an interpretation *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
fun T' () = T ()
  |> x "consts Q2 :: `nat => nat => bool` e :: nat axiomatization where q2: `Q2 x z ==> S x y` and q2d: `Q2 d (f e)`"
  |> x "consts RR :: `'a => 'a => bool` axiomatization where rrs: `RR x z ==> R x y` and rrn: `RR (3::nat) 4`";
fun block lemma = x "context L begin" #> x "context fixes w :: nat begin" #> x lemma #> x "end";
val _ = T' () |> label "\nA  the block's variable in the trigger premise"
  |> block "lemma r1 [template [shows_arg `g x w`]]: `Q2 x w ==> S x y` by (rule q2)" |> forget
  |> cmd "q2d" |> args_are "A1 after the block, in the locale" "g d (f e) at S d ?y"
  |> x "end" |> x "interpretation l: L 5 ." |> forget |> cmd "q2d" |> args_are "A2 at an interpretation" "g d (f e) at S d ?y";
val _ = T' () |> label "\nB  the locale opened again"
  |> block "lemma r1 [template [shows_arg `g x w`]]: `Q2 x w ==> S x y` by (rule q2)" |> x "end"
  |> x "context L begin" |> forget |> cmd "q2d" |> args_are "B1" "g d (f e) at S d ?y" |> x "end";
val _ = T' () |> label "\nC  the block's variable alone in the term"
  |> block "lemma r1 [template [shows_arg `f w`]]: `Q2 x w ==> S x y` by (rule q2)" |> forget
  |> cmd "q2d" |> args_are "C1" "f (f e) at S d ?y" |> x "end";
val _ = T' () |> label "\nD  a rule attribute"
  |> block "lemma r1 [template [put_y `g x w`]]: `Q2 x w ==> S x y` by (rule q2)"
  |> cmd "q2d" |> expect "D1" [("q2d.r1", "S d (g d (f e))")] |> x "end";
val _ = T' () |> label "\nE  an instance made in a block of the locale, its list with an inner template"
  |> x "declare ts [template [template on `S x v` [shows_arg `g x v`]]]"
  |> x "context L begin" |> x "context fixes w :: nat assumes h: `P w` begin" |> cmd "h" |> x "end" |> forget
  |> cmd "sd7" |> args_are "E1" "g d 7 at P d ==> Q 7" |> x "end";
val _ = T' () |> label "\nF  a type variable of the block"
  |> x "context L begin" |> x "context fixes w :: `'a` begin"
  |> x "lemma r1 [template [shows_ty `RR x w`, shows_typ `'a list`]]: `RR x w ==> R x y` by (rule rrs)" |> x "end" |> forget
  |> cmd "rrn" |> args_are "F1" "RR 3 4 :: bool at R 3 ?y | nat list at R 3 ?y" |> x "end";
val _ = T' () |> label "\nG  known: the rule has a variable of its own with the name of the block's"
  |> x "consts R2 :: `nat => nat => bool` axiomatization where fw: `R2 n m ==> S w m` and fv: `R2 n m ==> S v m` and r34: `R2 3 4`"
  |> x "context L begin" |> x "context fixes w :: nat begin" |> x "lemmas rw [template [shows_arg `f w`]] = fw [where m = w]" |> x "end" |> forget
  |> cmd "r34" |> args_are "G1 the term has the name of the rule's own variable" "f ?w at S ?w 4" |> x "end";
val _ = T' () |> label "   the control: the rule's own variable has another name"
  |> x "consts R2 :: `nat => nat => bool` axiomatization where fw: `R2 n m ==> S w m` and fv: `R2 n m ==> S v m` and r34: `R2 3 4`"
  |> x "context L begin" |> x "context fixes w :: nat begin" |> x "lemmas rv [template [shows_arg `f w`]] = fv [where m = w]" |> x "end" |> forget
  |> cmd "r34" |> args_are "G2" "f 4 at S ?v 4" |> x "end";
val _ = summary ();
