(* s13: an instance handed over by its own name: the names of its instances begin with the shortest name that reads it *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` V :: `nat => bool` e :: nat"
  |> x "axiomatization where pe: `P e` and r1 [template]: `P x ==> Q x` and qv [template]: `Q x ==> V x`"
  |> x "locale base = fixes n :: nat assumes h: `P n`" |> finish;
fun T1 () = begin "T1" [lib]; val out = x "end"; fun inn l = x ("context " ^ l ^ " begin");
val int = x "interpretation i: base e by standard (rule pe)";
(*on the theory pe.r1.qv, in a proof hf.r1.qv, in a locale h.r1.qv, outside it base.h.r1.qv, after an interpretation i.h.r1.qv*)
val _ = T1 () |> label "\nA  an instance by its own name, on the theory" |> cmd "pe" |> cmd "pe.r1" |> clean "A" |> expect "A" [("pe.r1.qv", "V e"), ("pe.Lib.r1.qv", undef)];
val _ = T1 () |> label "\nA'  written pe.Lib.r1" |> cmd "pe" |> cmd "pe.Lib.r1" |> clean "A'" |> expect "A'" [("pe.r1.qv", "V e"), ("pe.Lib.r1.qv", undef)];
val _ = T1 () |> label "\nB  in a proof" |> x "notepad begin" |> x "have hf [apply_templates]: `P e` by (rule pe)" |> expect "B before" [("hf.r1", "Q e"), ("hf.r1.qv", undef)] |> x "note hf.r1 [apply_templates]" |> clean "B" |> expect "B" [("hf.r1.qv", "V e"), ("hf.Lib.r1.qv", undef)];
val _ = T1 () |> label "\nC  in a locale" |> cmd "(in base) h" |> cmd "(in base) h.r1" |> inn "base" |> expect "C in the locale" [("h.r1.qv", "V n"), ("h.Lib.r1.qv", undef)] |> out |> int |> clean "C" |> expect "C outside" [("base.h.r1.qv", "base ?n ==> V ?n"), ("i.h.r1.qv", "V e")];
val _ = T1 () |> label "\nC2  the instance handed over on the theory after the interpretation" |> cmd "(in base) h" |> int |> cmd "i.h.r1" |> clean "C2" |> expect "C2" [("i.h.r1.qv", "V e")];
val _ = T1 () |> label "\nG2  an unnamed context with an assumption" |> x "context fixes a :: nat assumes g: `P a` begin" |> cmd "g" |> cmd "g.r1" |> expect "G2 in the block" [("g.r1.qv", "V a")] |> out |> clean "G2" |> expect "G2 after end" [("g.r1.qv", "P ?a ==> V ?a")];
(*below sublocale M < s?: base k and interpretation j: M e, both j.h and j.s.h give j.h.r1*)
val M = x "locale M = fixes k :: nat assumes hk: `P k`" #> x "sublocale M < s?: base k by standard (rule hk)" #> x "interpretation j: M e by standard (rule pe)";
val _ = T1 () |> label "\nD  a fact below an optional prefix" |> M |> cmd "j.h" |> clean "D" |> expect "D" [("j.h.r1", "Q e")];
val _ = T1 () |> label "\nD'  written j.s.h" |> M |> cmd "j.s.h" |> clean "D'" |> expect "D'" [("j.h.r1", "Q e"), ("j.s.h.r1", undef)];
(*where pe.r1 reads another rule's instance, the name keeps the segment: pe.Lib.r1*)
val lib2 = begin "Lib2" [lib] |> x "axiomatization W :: `nat => bool` where r1 [template]: `P x ==> W x` and wv [template]: `W x ==> V (Suc x)`" |> finish;
val _ = begin "T1" [lib2] |> label "\nE  two rules named r1" |> cmd "pe" |> expect "E before" [("pe.r1", "W e"), ("pe.Lib.r1", "Q e")] |> cmd "pe.Lib.r1" |> cmd "pe.Lib2.r1" |> clean "E" |> expect "E" [("pe.Lib.r1.qv", "V e"), ("pe.r1.wv", "V (Suc e)"), ("pe.r1.qv", undef)];
val _ = summary ();
