(* fp3: a part with a premise whose instance would be too large: the automatic form, which makes no instance there, says nothing; the form by
   hand gives the warning of the bound *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val f8 = "g2 (g2 (g2 x x) (g2 x x)) (g2 (g2 x x) (g2 x x))";
val six = "f (f (f (f (f (f c0)))))";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts M :: `(nat => nat) => bool` Q2 :: `nat => nat => bool` g2 :: `nat => nat => nat` c0 :: nat d0 :: nat"
  |> axioms ["b1: `M f ==> Q2 c0 (" ^ six ^ ")`", "hp: `c0 = d0 ==> M (%x. " ^ f8 ^ ")`"]
  |> x "declare b1 [template]" |> clean "the rule" |> finish;
val large = "Failed to apply template rule `b1` to the following fact\n  `c0 = d0 ==> M (%x. " ^ f8 ^ ")`\nbecause the result is too large (term size > 100000)";
val _ = begin "T" [st0] |> silent |> x "lemma True proof -" |> label "\nZ1 automatic" |> x "note hp [apply_templates?]" |> gives "Z1 automatic" 0 []
  |> label "\nZ2 by hand" |> x "note hp [apply_templates]" |> gives "Z2 by hand" 0 [large] |> clean "Z";
val _ = summary ();
