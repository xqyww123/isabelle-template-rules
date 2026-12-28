(* wf3_patched: the way of fitting at the predicate of all concepts, each row a fact handed over in a proof at one rule.
   cpt: the predicate of all concepts, polymorphic; sub: an instance
   term.  The instances at one rule are one fact, in the order in which the way gives its rules. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/wf_pre.ML");
val _ = writeln "BODY";
val base = begin "Base3" [base]
  |> x "consts cpt :: `'a => bool` sub :: `G => nat => G` QA :: `'a => bool` QM :: `M => bool` QV :: `G => bool` QS :: `G => nat => bool` QT :: `S => bool` M0 :: M"
  |> axioms ["grp_c0: `grp x ==> cpt x`", "grp_c1: `grp x ==> cpt (gm x)`", "grp_c2: `grp x ==> cpt (ms (gm x))`",
      "monv_c0: `mon (gm x) ==> cpt x`", "monv_c1: `mon (gm x) ==> cpt (gm x)`", "monv_c2: `mon (gm x) ==> cpt (ms (gm x))`", "monv_sg: `mon (gm x) ==> sg (ms (gm x))`",
      "mon_c0: `mon y ==> cpt y`", "mon_c1: `mon y ==> cpt (ms y)`"]
  |> axioms ["tA: `cpt X ==> QA X`", "tM: `cpt (N::M) ==> QM N`", "tV: `cpt (gm H) ==> QV H`", "tS: `cpt (sub H n) ==> QS H n`", "tT: `cpt (T::S) ==> QT T`", "c0: `cpt (F 0) ==> W0`"]
  |> axioms ["hS: `grp (sub G0 3)`", "hV: `mon (gm G0)`", "hM0: `mon M0`"] |> clean "the constants" |> finish;
val of_grp = ["grp_c0", "grp_c1", "grp_c2", "grp_mon", "grp_sg"];
val of_view = ["monv_c0", "monv_c1", "monv_c2", "monv_sg"];
val of_mon = ["mon_c0", "mon_c1", "mon_sg"];
fun row (fact, ents, rule, instances) =
  begin "T" [base] |> label ("\n" ^ fact ^ " at " ^ rule) |> entails ents |> templates [rule] |> silent |> proof |> hand fact
  |> made (fact ^ " at " ^ rule) (length instances) |> expect (fact ^ " at " ^ rule) [(fact ^ "." ^ rule, if null instances then undef else commas instances)]
  |> clean (fact ^ " at " ^ rule) |> K ();
val _ = List.app row
 [("hG", of_grp, "tA", ["QA G0", "QA (gm G0)", "QA (ms (gm G0))"]), ("hG", of_grp, "tM", ["QM (gm G0)"]), ("hG", of_grp, "tV", ["QV G0"]), ("hG", of_grp, "tT", ["QT (ms (gm G0))"]),
  ("hG", of_grp, "tS", []), ("hS", of_grp, "tS", ["QS G0 3"]), ("hS", of_grp, "tA", ["QA (sub G0 3)", "QA (gm (sub G0 3))", "QA (ms (gm (sub G0 3)))"]),
  ("hV", of_view, "tA", ["QA G0", "QA (gm G0)", "QA (ms (gm G0))"]), ("hV", of_view, "tM", ["QM (gm G0)"]), ("hV", of_view, "tV", ["QV G0"]),
  ("hM0", of_mon, "tA", ["QA M0", "QA (ms M0)"]), ("hM0", of_mon, "tM", ["QM M0"]), ("hM0", of_mon, "tT", ["QT (ms M0)"]), ("gen", of_grp, "c0", ["W0"])];
val _ = begin "T" [base] |> label "\ngen at tM" |> entails of_grp |> templates ["tM"] |> silent |> proof |> hand "gen" |> made "gen at tM" 1 |> expect0 "gen at tM" [("gen.tM", "QM (gm (F ?n))")] |> clean "gen at tM";
(*two rules of the way that give the same: one instance*)
val _ = begin "T" [base] |> label "\nhV at tM, the same twice" |> entails (of_view @ of_mon) |> templates ["tM"] |> silent |> proof |> hand "hV" |> made "hV, the same twice" 1 |> expect "hV, the same twice" [("hV.tM", "QM (gm G0)")] |> clean "hV, the same twice";
val _ = summary ();
