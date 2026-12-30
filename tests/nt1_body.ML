(* nt1: the name of a fact that the context reads from the table of the theory alone, as a block of a concept reads its facts; another form of a
   fact that keeps the name hint, as concept's of_concept gives one; a fact beside another one of the same proposition *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => bool` R :: `nat => bool` W :: `nat => bool`"
  |> x "axiomatization where r: `P x ==> Q x` and r2: `Q x ==> R x` and p0: `P 0` and pw: `P 1 & W 1`"
  |> x "declare r [template] r2 [template]"
  |> x "attribute_setup left = \<open>Scan.succeed (Thm.rule_attribute [] (fn _ => fn th => Thm.put_name_hint (Thm.get_name_hint th) (th RS @{thm conjunct1})))\<close>"
  |> x "locale L = fixes m :: nat assumes a: `W m`" |> x "lemma (in L) k: `P m & W m` sorry"
  |> finish;
fun T name = begin "T" [base] |> label ("\n" ^ name);

(*stored in the theory from an open context, under cc.O.h with a segment O that can be left out; the context has no entry for it*)
val store =
  x "local_setup \<open>Local_Theory.background_theory (snd o Global_Theory.note_thms \"\" ((Binding.qualify true \"cc\" (Binding.qualify false \"O\" (Binding.name \"h\")), []), [([@{thm p0}], [])]))\<close>";
val _ = T "A  a fact in the table of the theory alone" |> x "context begin" |> store
  |> check "A the context has no entry" (fn st => not (Facts.defined (Proof_Context.facts_of (Toplevel.context_of st)) "T.cc.O.h"))
  |> cmd "cc.h" |> expect "A in the context" [("cc.h.r", "Q 0"), ("cc.O.h.r", undef)]
  |> cmd "cc.h.r" |> expect "A the instance by its own name" [("cc.h.r.r2", "R 0")]
  |> x "end" |> clean "A" |> expect "A after end" [("cc.h.r", "Q 0"), ("cc.h.r.r2", "R 0")];
val _ = T "A  the same in a proof" |> x "context begin" |> store |> x "lemma True" |> x "proof -" |> x "note cc.h [apply_templates]"
  |> expect "A in a proof" [("cc.h.r", "Q 0")];

val _ = T "B  another form of a fact, with its name hint" |> x "context L begin" |> x "lemma True" |> x "proof -" |> x "note k[left, apply_templates]"
  |> expect "B in a proof of the locale" [("k.r", "Q m"), ("L.k.r", undef)];
val _ = T "B  on the theory" |> x "notepad begin" |> x "note pw[left, apply_templates]" |> expect "B a fact of the theory" [("pw.r", "Q 1")];
val _ = T "B  a later theory" |> finish |> (fn thy => begin "T2" [thy]) |> x "notepad begin" |> x "note pw[left, apply_templates]"
  |> expect "B a fact of a parent" [("pw.r", "Q 1"), ("Base.pw.r", undef)];

(*the name is that of the fact handed over, not of another fact that has its proposition under a shorter name*)
val _ = T "C  another fact of the same proposition" |> x "interpretation i: L 1 sorry" |> x "lemmas k = i.k" |> cmd "i.k"
  |> clean "C" |> expect "C" [("i.k.r", "Q 1"), ("k.r", undef)];
val _ = summary ();
