(* fm1: a family of facts under a premise, the examples of the README: declared a chain rule it gives the laws of the member for each
   index that is a fact; the law cited with the family serves a goal without such a fact. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe]
  |> x "definition additive :: `(nat => nat) => bool` where `additive f = (ALL x y. f (x + y) = f x + f y)`"
  |> x "lemma map_add [template [simp]]: `additive f ==> f (x + y) = f x + f y` by (simp add: additive_def)"
  |> clean "the example" |> finish;
fun T () = begin "T" [st0];
val _ = T () |> label "\nA  the family as a chain rule"
  |> x "lemma assumes F [template_chain!]: `!!i. i < n ==> additive (F i)` and i [apply_templates]: `i < n` shows `F i (a + b) = F i b + F i a` by simp"
  |> x "lemma assumes F [template_chain!]: `!!i. i < n ==> additive (F i)` and i [apply_templates]: `i < n` shows True proof -"
  |> expect "A" [("i.F", "additive (F i)"), ("i.map_add", "F i (?x + ?y) = F i ?x + F i ?y")] |> clean "A";
val _ = T () |> label "\nB  the family before the index, and after it"
  |> x "lemma assumes i [apply_templates]: `i < n` and F [template_chain!]: `!!i. i < n ==> additive (F i)` shows True proof -"
  |> expect "B" [("i.F", undef), ("i.map_add", undef)] |> clean "B";
val _ = T () |> label "\nC  no fact for the index: the law cited with the family"
  |> x "lemma assumes F: `!!i. i < n ==> additive (F i)` shows `ALL i<n. F i (a + b) = F i b + F i a` by (simp add: map_add [OF F])" |> clean "C";
val _ = T () |> label "\nD  the automatic form passes the family over, without a word"
  |> x "lemma assumes F [apply_templates?]: `!!i. i < n ==> additive (F i)` shows True proof -"
  |> expect "D" [("F.map_add", undef)] |> clean "D";
val _ = summary ();
