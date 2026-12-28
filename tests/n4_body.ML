(* n4: two parents of a merge that have a fact, or an argument made of a fact, under two names: the names given under each go on by themselves, in
   both import orders. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts D :: `nat => bool` L :: `nat => bool` P :: `nat => bool` Q :: `nat => bool` Q2 :: `nat => bool`"
  |> x "axiomatization where d3: `D (Suc (Suc (Suc 0)))` and dn: `D (Suc x) ==> D x` and law: `D x ==> L x` and foo: `P x` and r: `P x ==> Q x` and r2: `P x ==> Q2 x`"
  |> finish;
fun parent name texts = fold x texts (begin name [base]) |> finish;
val h1 = "lemma h1: `D (Suc (Suc (Suc 0)))` by (rule d3)"; val h2 = "lemma h2: `D (Suc (Suc (Suc 0)))` by (rule d3)";
val l3 = "L (Suc (Suc (Suc 0)))"; val l2 = "L (Suc (Suc 0))"; val l1 = "L (Suc 0)"; val l0 = "L 0";
fun case_ name ps texts rows = begin "T" ps |> label ("\n" ^ name) |> fold x texts |> clean name |> expect name rows;

val a = parent "TA" [h1, "template_instantiation h1"];
val b = parent "TB" [h2, "declare dn [template_chain]", "template_instantiation (saturated 9) h2"];
val _ = case_ "N1 a law declared in the merge, imports TA TB" [a, b] ["declare law [template]"]
  [("h1.law", l3), ("h1.law'", undef), ("h2.law", l2), ("h2.law'", l1), ("h2.law'1", l0), ("h2.law'2", undef)];
val _ = case_ "N1 imports TB TA" [b, a] ["declare law [template]"]
  [("h1.law", undef), ("h2.law", l3), ("h2.law'", l2), ("h2.law'1", l1), ("h2.law'2", l0)];

val b = parent "TB" [h2, "declare dn [template_chain] law [template]", "template_instantiation h2"];
val rows = [("h2.law", l3), ("h2.law'", l2), ("h2.law'1", l1), ("h2.law'2", l0), ("h1.law", undef)];
val _ = case_ "N2 the walk goes on under h2, imports TA TB" [a, b] ["template_instantiation (saturated 9) h2"] rows;
val _ = case_ "N2 imports TB TA" [b, a] ["template_instantiation (saturated 9) h2"] rows;

val a' = parent "TA" ["declare r [template]", "template_instantiation foo[of 1]"];
val b' = parent "TB" ["lemma g: `P 1` by (rule foo)", "declare r2 [template]", "template_instantiation g"];
val rows = [("foo.r", "Q 1"), ("foo.r'", "Q 2"), ("foo.r2", "Q2 2"), ("foo.r2'", undef), ("g.r", undef), ("g.r2", "Q2 1")];
val _ = case_ "N3 foo[of 2] where a parent has `P 1` as g, imports TA TB" [a', b'] ["template_instantiation foo[of 2]"] rows;
val _ = case_ "N3 imports TB TA" [b', a'] ["template_instantiation foo[of 2]"] rows;

val b = parent "TB" [h2, "declare law [template]", "template_instantiation h2"];
val _ = case_ "N4 a second list on a law that one parent has, imports TA TB" [a, b] ["declare law [template [simp]]"] [("h1.law", l3), ("h2.law", l3), ("h2.law'", undef)];
val _ = case_ "N4 imports TB TA" [b, a] ["declare law [template [simp]]"] [("h1.law", undef), ("h2.law", l3), ("h2.law'", undef)];
val _ = summary ();
