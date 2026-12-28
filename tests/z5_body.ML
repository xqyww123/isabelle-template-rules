(* z5: where the messages of the form by hand are given: the command stands before the rule; a named locale, where nothing
   is completed; the header of a block; an assumption of a goal.  And the warning for several unifiers at a rule without a name. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat => bool` L :: `nat => bool` M :: `(nat => nat) => bool` W3 :: `(nat => nat) => (nat => nat) => nat => bool` a :: nat c0 :: nat p :: `nat => nat` I :: `nat set`"
  |> axioms ["zh: `hom a`", "law: `hom x ==> L x`", "fam: `i : I ==> hom i`", "sev3: `M (%x. u (v x)) ==> W3 u v c`", "mp: `M p`"]
  |> clean "the constants" |> finish;
val none = "No template rule applies to the template argument\n  ";
val err = "Conditional template instantiation is not allowed. Your template argument\n  `?i : I ==> hom ?i`\ncontains a premise that cannot be discharged.";
fun T () = begin "T" [st0] |> silent;

val _ = writeln "\nA   the command before the rule, on a theory: the warning; the completion makes the instance and says nothing";
val _ = T () |> cmd "zh" |> gives "A the command" 0 [none ^ "`hom a`"] |> x "declare law [template]" |> gives "A the rule later" 1 [] |> expect "A" [("zh.law", "L a")]
  |> cmd "zh" |> gives "A the command again" 0 [] |> clean "A";
val _ = T () |> x "declare law [template]" |> cmd "zh" |> gives "A the rule first" 1 [] |> expect "A the rule first" [("zh.law", "L a")] |> clean "A the rule first";
(*the error stands in the same order: a fact with a premise before the rule that would close it*)
val _ = T () |> label "\nA   a fact with a premise before any rule" |> errs "A the error at the command" err "template_instantiation fam";

val _ = writeln "\nB   in a named locale nothing is completed: the warning, and the command written again brings the rule in";
val _ = T () |> x "locale Lc = fixes n :: nat assumes hn: `hom n` begin" |> cmd "hn" |> gives "B the command" 0 [none ^ "`hom n`"]
  |> x "end" |> x "declare law [template]" |> gives "B the rule later" 0 [] |> x "context Lc begin" |> expect "B not completed" [("hn.law", undef)]
  |> cmd "hn" |> gives "B the command again" 1 [] |> expect "B" [("hn.law", "L n")] |> x "end" |> clean "B";

val _ = writeln "\nC   the attribute: the header of a block, an assumption of a goal, a proof";
val _ = T () |> x "context fixes n :: nat assumes hn [apply_templates]: `hom n` begin" |> gives "C the header" 0 [none ^ "`hom n`"] |> x "end" |> clean "C the header";
val _ = T () |> x "lemma assumes hn [apply_templates]: `hom n` shows True" |> gives "C an assumption of a goal" 0 [none ^ "`hom n`"];
val _ = T () |> x "lemma True proof -" |> x "note zh [apply_templates]" |> gives "C a proof" 0 [none ^ "`hom a`"] |> x "note zh [apply_templates?]" |> gives "C a proof, automatic" 0 [];

val _ = writeln "\nD   several unifiers at a rule without a name";
val _ = T () |> x "declare sev3[of _ _ c0, template]" |> x "lemma True proof -" |> silent |> x "note mp [apply_templates]"
  |> gives "D" 0 ["Failed to apply the template rule\n  `M (%x. ?u (?v x)) ==> W3 ?u ?v c0`\nto the following template argument\n  `M p`\nbecause the argument and the trigger premise of the rule have multiple unifiers"] |> clean "D";
val _ = summary ();
