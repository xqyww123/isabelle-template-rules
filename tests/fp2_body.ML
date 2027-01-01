(* fp2: the README's examples of a fact with a premise by hand: the laws under the premise (R1); beside it what the family as a chain rule (fm1) and the
   automatic form do not reach (R2) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe]
  |> x "definition additive :: `(nat => nat) => bool` where `additive f = (ALL x y. f (x + y) = f x + f y)`"
  |> x "lemma map_add [template [simp]]: `additive f ==> f (x + y) = f x + f y` by (simp add: additive_def)"
  |> x "lemma map_le [template on `mono _` [dest]]: `x <= y ==> mono f ==> f x <= f y` for f :: `nat => nat` by (rule monoD)"
  |> clean "the example" |> finish;
fun T () = begin "T" [st0];
val _ = T () |> label "\nR1 by hand: the laws under the premise"
  |> ok "R1 under a quantifier" ("lemma assumes F [apply_templates]: `!!i. i < n ==> additive (F i)` shows `ALL i<n. F i (a + b) = F i b + F i a` by simp")
  |> ok "R1 the index chained" ("lemma assumes F [apply_templates]: `!!i. i < n ==> additive (F i)` and i: `i < n` shows `F i (a + b) = F i b + F i a` using i by simp")
  |> no "R1 the index not chained" "Failed" ("lemma assumes F [apply_templates]: `!!i. i < n ==> additive (F i)` and i: `i < n` shows `F i (a + b) = F i b + F i a` by simp")
  |> x "lemma assumes F [apply_templates]: `!!i. i < n ==> additive (F i)` shows True proof -"
  |> expect "R1 the instance" [("F.map_add", "?i1 < n ==> F ?i1 (?x + ?y) = F ?i1 ?x + F ?i1 ?y")] |> clean "R1";
val _ = T () |> label "\nR1 the trigger premise behind: the first premise of the instance is that of the rule"
  |> x "lemma assumes F [apply_templates]: `!!i. i < n ==> mono (F i :: nat => nat)` shows True proof -"
  |> expect "R1 the trigger premise behind" [("F.map_le", "[| ?x <= ?y; ?i1 < n |] ==> F ?i1 ?x <= F ?i1 ?y")] |> clean "R1 the trigger premise behind";
val _ = T () |> label "\nR2 not reached: under a quantifier by the chain rule; an index that is chained by the automatic form"
  |> no "R2 the chain rule" "Failed" ("lemma assumes F [template_chain!]: `!!i. i < n ==> additive (F i)` shows `ALL i<n. F i (a + b) = F i b + F i a` by simp")
  |> no "R2 automatic" "Failed" ("lemma assumes F [apply_templates?]: `!!i. i < n ==> additive (F i)` and i: `i < n` shows `F i (a + b) = F i b + F i a` using i by simp")
  |> clean "R2";
val _ = summary ();
