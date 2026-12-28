(* sn1: a sequence of names that goes on from the record of an earlier walk, where a theorem that has a name already comes behind new ones: it keeps
   its name, and a new theorem gets the first name of the sequence that is not given and is no fact.  The rules of C are declared on the theory, since
   `declare` in a locale leaves a rule without a name. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]" |> x "consts P :: `nat => bool` Q :: `nat => bool` L :: `nat => bool`"
  |> axioms ["p: `P 0`", "c0: `P 0 ==> P 1`", "c1: `P 1 ==> P 2`", "c2: `P 2 ==> P 3`", "b0: `P 0 ==> P 10`", "b1: `P 10 ==> P 11`", "l: `P x ==> L x`",
      "q0: `P 0 ==> Q 2`", "q1: `Q 2 ==> Q 5`", "lq: `Q x ==> L x`"]
  |> x "declare c0 [template_chain] c1 [template_chain] c2 [template_chain] l [template]" |> clean "the base" |> finish;
val first = [("p.l", "L 0"), ("p.l'", "L 1"), ("p.l'1", "L 2"), ("p.l'2", "L 3"), ("p.l'3", undef)];
(*l with another list is another rule, so it makes its six instances anew, in one walk: `L 0`; `L 1`, `L 10`; `L 2`, `L 11`; `L 3`.  `L 10` and `L 11` get the next names; `L 2` and `L 3` come behind them and have theirs*)
val second = [("p.l", "L 0"), ("p.l'", "L 1"), ("p.l'1", "L 2"), ("p.l'2", "L 3"), ("p.l'3", "L 10"), ("p.l'4", "L 11"), ("p.l'5", undef)];

val _ = writeln "\nT  on a theory, by completions";
val t = begin "T" [base] |> silent |> cmd "(saturated 50) p" |> made "T the first walk" 7 |> expect "T the first walk" first
  |> x "declare l [template del]" |> x "declare b0 [template_chain]" |> x "declare b1 [template_chain]" |> made "T two chain rules more, without the law" 2
  |> x "declare l [template [simp]]" |> made "T the law again" 6 |> expect "T the law again" second |> clean "T";
(*once more: every theorem has its name*)
val _ = t |> x "declare l [template del]" |> silent |> x "declare l [template [intro]]" |> made "T the law a third time" 6 |> expect "T the law a third time" second |> clean "T a third time";

val _ = writeln "\nP  in a proof";
val _ = begin "P" [base] |> silent |> x "lemma True" |> x "proof -" |> x "note p [apply_templates]" |> made "P the first walk" 7 |> expect "P the first walk" first
  |> x "note l [template del]" |> x "note b0 [template_chain]" |> x "note b1 [template_chain]" |> x "note l [template [simp]]" |> x "note p [apply_templates]" |> made "P the second walk" 8 |> expect "P the second walk" second |> clean "P";

val _ = writeln "\nC  by the command in a named locale";
(*the rules are declared on the theory, where they have their names; the theory has nothing of the fact*)
val _ = begin "C" [base] |> silent |> x "locale K = fixes c :: nat" |> x "context K begin" |> cmd "(saturated 50) p" |> made "C the first command" 7 |> expect "C the first command" first |> x "end"
  |> x "declare l [template del]" |> x "declare b0 [template_chain]" |> x "declare b1 [template_chain]" |> x "declare l [template [simp]]" |> made "C the rules on the theory" 0
  |> x "context K begin" |> cmd "(saturated 50) p" |> made "C the second command" 8
  |> expect "C the second command" second |> x "end" |> x "context K begin" |> cmd "(saturated 50) p" |> made "C where the locale is opened again" 0 |> expect "C where the locale is opened again" second |> clean "C";

(*two rules with one name: `L 2` is given by lq at `Q 2`, one level before l gives it at `P 2`*)
val _ = writeln "\nN  two rules with one name: a theorem that got its name in the same walk";
fun rule name th st =
  let val thy = Toplevel.theory_of st
  in state_of (Context.theory_map (Tpl.add_rule {name = SOME ([], name), trigger = 1, chain = NONE, list = []} (Global_Theory.get_thm thy th)) thy) end;
val _ = begin "N" [base] |> x "declare l [template del]" |> rule "l" "l" |> rule "l" "lq" |> x "declare q0 [template_chain] q1 [template_chain]" |> silent |> cmd "(saturated 50) p" |> made "N the walk" 11
  |> expect "N the names" [("p.l", "L 0"), ("p.l'", "L 1"), ("p.l'1", "L 2"), ("p.l'2", "L 5"), ("p.l'3", "L 3"), ("p.l'4", undef)] |> clean "N";
val _ = summary ();
