(* s09: the name of a further instance of a rule of a locale: in proofs of the locale and of its children, and at an interpreted fact *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts R :: `nat => bool` M :: `nat => bool` W :: `nat => bool` ad :: `nat => nat` mu :: `nat => nat` e :: nat"
  |> x "axiomatization where re: `R e` and to_a: `R x ==> M (ad x)` and to_m: `R x ==> M (mu x)` and lw0: `M x ==> W x` and ms: `M x ==> M (mu x)`"
  |> x "locale base = fixes n :: nat assumes h: `R n`" |> x "locale mb = fixes n :: nat assumes hm: `M n`" |> finish;
fun T1 () = begin "T1" [lib];
val law = x "lemma (in mb) lw [template]: `M x ==> W x` by (rule lw0)" #> x "declare ms [template_chain]" #> cmd "(in mb) hm";
val walk = x "note hm [apply_templates (limit 4)]";
val pf = x "lemma True" #> x "proof -";
val want = [("hm.lw", "W n"), ("hm.lw'", "W (mu n)")];
(*in a proof of a child locale as in the locale itself: hm.lw keeps W n and hm.lw' is W (mu n)*)
val _ = T1 () |> label "\nA  a proof of a child locale" |> law |> x "locale C1 = mb" |> x "context C1 begin" |> pf |> walk |> clean "A" |> expect "A" want;
val _ = T1 () |> label "\nA'  a proof of the locale itself" |> law |> x "context mb begin" |> pf |> walk |> expect "A'" want;
val _ = T1 () |> label "\nA''  the child adds a parameter and an assumption" |> law |> x "locale C2 = mb + fixes k :: nat assumes d: `R k`" |> x "context C2 begin" |> pf |> walk |> expect "A''" want;
val _ = T1 () |> label "\nC  below a sublocale with a prefix" |> law |> x "locale D0 = fixes n :: nat assumes d: `M n`" |> x "sublocale D0 < s: mb n by standard (rule d)" |> x "context D0 begin" |> pf
  |> x "note s.hm [apply_templates (limit 4)]" |> clean "C" |> expect "C" [("s.hm.lw", "W n"), ("s.hm.lw'", "W (mu n)")];
(*and as for a law declared on the theory*)
val _ = T1 () |> label "\nB  a law of the theory" |> x "lemma lw [template]: `M x ==> W x` by (rule lw0)" |> x "declare ms [template_chain]" |> cmd "(in mb) hm" |> x "locale C1 = mb" |> x "context C1 begin" |> pf |> walk |> expect "B" want;
(*for a rule declared in the locale itself, the command at i.h on the theory binds a second full name (i.h.base.lw beside i.h.i.lw), and the short form i.h.lw reads the one bound last*)
fun D () = T1 () |> x "lemma (in base) lw [template]: `R x ==> M (ad x)` by (rule to_a)" |> cmd "(in base) h" |> x "interpretation i: base e by standard (rule re)";
val _ = D () |> label "\nD  the command at the interpreted fact" |> check "D before the command the interpretation's" (fn st => (writeln ("      before: i.h.lw " ^ reads st "i.h.lw" ^ "; names " ^ commas (map #1 (facts_with "i.h" st))); reads st "i.h.lw" = "M (ad e)")) |> cmd "i.h" |> clean "D"
  |> expect "D the short form" [("i.h.lw", "M (ad e)")] |> check "D the second full name" (fn st => reads st "i.h.base.lw" = "M (ad e)" andalso reads st "i.h.i.lw" = "M (ad e)");
(*lemmas ih = i.h stated first, and the command at ih*)
val _ = D () |> label "\nE  the way round" |> x "lemmas ih = i.h" |> cmd "ih" |> clean "E" |> expect "E" [("ih.lw", "M (ad e)"), ("i.h.lw", "M (ad e)")];
val _ = summary ();
