(* b6: a merge of a parent that has a fact handed over saturated with one that has it in the default form: what the second parent handed on and did not
   open is opened at the merge, so the instances are the same in every order of declarations and of imports.  In N the argument handed on goes through
   a node of the second package. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts hom :: `nat => bool` grp :: `nat => bool` mon :: `nat => bool` LG :: `nat => bool` LM :: `nat => bool` a :: nat"
  |> x "axiomatization where zh: `hom a` and dom: `hom x ==> grp x` and law: `grp x ==> LG x` and g2m: `hom x ==> mon x` and lawm: `mon x ==> LM x`"
  |> (fn st => state_of (Context.theory_map (Cpt.Preds.map (cons "Base.grp")) (Toplevel.theory_of st)))
  |> finish;
val laws = x "declare law [template] lawm [template]";
val dom = x "declare dom [template [extract_cx]]"; val chain = x "declare g2m [template_chain]";
fun props st = commas (sort_distinct string_ord (given_of st));

(*N: through a node of the second package*)
val one = begin "One" [base] |> label "\nN  one theory, the rules first, the saturated form" |> laws |> dom |> cmd "(saturated) zh" |> clean "N one theory" |> equal "N one theory" props "LG a, grp a";
val ta = begin "TA" [base] |> laws |> cmd "(saturated) zh" |> finish;
val tb = begin "TB" [base] |> laws |> dom |> cmd "zh" |> equal "N the other parent, the default form: the entry is not opened" props "grp a" |> finish;
val _ = Tpl.reset ();
val _ = begin "TC" [ta, tb] |> label "   the merge, TA TB" |> equal "N the merge TA TB: what one theory has" props "LG a, grp a" |> made "N TA TB: the law made at the merge" 1;
val _ = Tpl.reset ();
val _ = begin "TC" [tb, ta] |> label "   the merge, TB TA" |> equal "N the merge TB TA: what one theory has" props "LG a, grp a" |> made "N TB TA: the law made at the merge" 1;
(*P: by a chain rule without `!`*)
val one' = begin "One" [base] |> label "\nP  the same through a chain rule without `!`" |> laws |> chain |> cmd "(saturated) zh" |> equal "P one theory" props "LM a, mon a";
val pa = begin "PA" [base] |> laws |> cmd "(saturated) zh" |> finish;
val pb = begin "PB" [base] |> laws |> chain |> cmd "zh" |> equal "P the other parent" props "mon a" |> finish;
val _ = Tpl.reset ();
val pc = begin "PC" [pa, pb] |> label "   the merge, PA PB" |> equal "P the merge PA PB" props "LM a, mon a" |> made "P PA PB: the law made at the merge" 1 |> finish;
val _ = Tpl.reset ();
val pc' = begin "PC2" [pb, pa] |> label "   the merge, PB PA" |> equal "P the merge PB PA" props "LM a, mon a" |> made "P PB PA: the law made at the merge" 1 |> finish;
(*a theory further down has nothing due: both parents have every rule*)
val _ = (Tpl.reset (); Walk_Log.walks := 0);
val _ = begin "PD" [pc, pc'] |> label "   a theory further down" |> made "P further down: nothing made" 0 |> check "P further down: no walk" (fn _ => ! Walk_Log.walks = 0);
(*Q: both parents with the default form: nothing is due, the entry stays handed on and not opened*)
val qa = begin "QA" [base] |> laws |> cmd "zh" |> finish;
val _ = Tpl.reset ();
val _ = begin "QC" [qa, pb] |> label "\nQ  both parents by the default form" |> equal "Q the merge: nothing below the chain rule" props "mon a" |> made "Q nothing made" 0;
val _ = summary ();
