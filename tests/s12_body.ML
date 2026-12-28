(* s12: the command in a locale after the command at an interpreted fact: Isabelle's error "Duplicate fact declaration", and the ways round it *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` e :: nat e2 :: nat"
  |> x "axiomatization where pe: `P e` and pe2: `P e2` and r1 [template]: `P x ==> Q x` and r2: `P x ==> U x`"
  |> x "locale base = fixes n :: nat assumes h: `P n`" |> finish;
fun T1 () = begin "T1" [lib];
val int = x "interpretation i: base e by standard (rule pe)"; val r2 = x "declare r2 [template]";
val r3 = x "lemma r3 [template]: `P x ==> Q x & U x` by (simp add: r1 r2)";
val inb = cmd "(in base) h"; val dup = "Duplicate fact declaration \"T1.i.h.Lib.r2\"";
(*a rule declared later binds i.h.r2 on the theory, and the command written again in the locale then fails*)
val e1 = T1 () |> label "\nE1" |> inb |> int |> cmd "i.h" |> expect "E1 no second name" [("i.h.r1", "Q e"), ("i.h.r1'", undef)] |> r2 |> clean "E1 before the command" |> expect "E1 the late rule on the theory" [("i.h.r2", "U e")]
  |> no "E1 the command in the locale fails" dup "template_instantiation (in base) h" |> expect "E1 nothing of it stays" [("base.h.r2", undef), ("i.h.r2", "U e")];
(*lemmas (in base) hr = r2[OF h] gives the locale the law*)
val _ = e1 |> label "\nE2" |> x "lemmas (in base) hr = r2[OF h]" |> clean "E2" |> expect "E2" [("i.hr", "U e"), ("base.hr", "base ?n ==> U ?n")];
(*the command in the next theory passes, since the theory's name stands in the full name*)
val _ = begin "T2" [e1 |> finish] |> label "\nE4" |> inb |> clean "E4" |> check "E4 the names" (fn st => reads st "T2.i.h.Lib.r2" = "U e" andalso reads st "T1.i.h.Lib.r2" = "U e")
  |> expect "E4 the locale's law" [("base.h.r2", "base ?n ==> U ?n")];
(*the way that always holds: the interpreted fact is stated under a name of its own before it is handed over; two rules are declared later, with the locale's command written again
  after each, and every command passes*)
val _ = T1 () |> label "\nE6" |> inb |> int |> x "lemmas ih = i.h" |> cmd "ih" |> r2 |> inb |> r3 |> inb |> clean "E6"
  |> expect "E6" [("ih.r1", "Q e"), ("ih.r2", "U e"), ("ih.r3", "Q e & U e"), ("i.h.r1", "Q e"), ("i.h.r2", "U e"), ("i.h.r3", "Q e & U e")];
(*or lemmas (in base) hb = h and the command at hb, which gives i.hb.r1*)
val _ = T1 () |> label "\nE6'" |> int |> cmd "i.h" |> x "lemmas (in base) hb = h" |> cmd "(in base) hb" |> r2 |> cmd "(in base) hb" |> clean "E6'" |> expect "E6'" [("i.hb.r1", "Q e"), ("i.hb.r2", "U e"), ("i.h.r1", "Q e"), ("i.h.r2", "U e")];
(*stated afterwards it does not help: a fact whose proposition was reached before gets no names of its own*)
val _ = T1 () |> label "\nAF  stated afterwards" |> inb |> int |> cmd "i.h" |> x "lemmas ih = i.h" |> cmd "ih" |> r2 |> expect "AF no names of its own" [("ih.r1", undef), ("ih.r2", undef), ("i.h.r2", "U e")] |> no "AF the command in the locale fails" dup "template_instantiation (in base) h";
val _ = summary ();
