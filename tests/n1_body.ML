(* n1: names of instances in named locales, classes and blocks: related locales with the command in each (A, B, T, U, Q, K, DX, TD),
   unnamed blocks (R5), a block inside a locale (NB), a fact of a theory handed over in a locale (GL) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val lib = begin "Lib" [probe]
  |> exec "consts P :: \"nat \<Rightarrow> bool\" Q :: \"nat \<Rightarrow> bool\" U :: \"nat \<Rightarrow> bool\" e :: nat"
  |> exec "axiomatization where pe: \"P e\" and r1 [template]: \"P x \<Longrightarrow> Q x\" and r2: \"P x \<Longrightarrow> U x\""
  |> exec "locale base = fixes n :: nat assumes h: \"P n\""
  |> finish;
val T1 = fn _ => begin "T1" [lib];

(*Isabelle's error where an interpretation would bind a name twice*)
fun dup n = "Duplicate fact declaration \"" ^ n ^ "\"";

(*the command for one fact in two locales that a third one joins: a later theory-level interpretation of the join fails with Isabelle's error*)
val _ = T1 () |> label "\nA1  siblings, one theory"
  |> exec "locale B1 = base" |> exec "locale B2 = base"
  |> exec "template_instantiation (in B1) h" |> exec "template_instantiation (in B2) h"
  |> exec "locale C = B1 + B2" |> clean "A1"
  |> fails_with "A1 the interpretation of the join" (dup "T1.c.h.Lib.r1") "interpretation c: C e by standard (rule pe)"
  |> expect "A1 reads" [("B1.h.r1", "B1 ?n ==> Q ?n"), ("B2.h.r1", "B2 ?n ==> Q ?n")]
  |> expect_fulls "A1 full names" "h.Lib.r1" [("T1.B1.h.Lib.r1", "B1.h.r1"), ("T1.B2.h.Lib.r1", "B2.h.r1")]
  |> exec "context C begin" |> clean "A1 in C" |> expect "A1 in C" [("h.r1", "Q n")];
(*the same with lemmas alone*)
val _ = T1 () |> label "\nA1l siblings, two lemmas of one name"
  |> exec "locale B1 = base" |> exec "locale B2 = base"
  |> exec "lemma (in B1) foo: \"Q n\" by (rule r1[OF h])" |> exec "lemma (in B2) foo: \"Q n\" by (rule r1[OF h])" |> exec "locale C = B1 + B2" |> clean "A1l"
  |> fails_with "A1l the interpretation of the join" (dup "T1.c.foo") "interpretation c: C e by standard (rule pe)";
(*the same for a child and then its parent*)
val _ = T1 () |> label "\nA2  the child, then the parent, one theory"
  |> exec "locale B1 = base" |> exec "template_instantiation (in B1) h" |> exec "template_instantiation (in base) h" |> clean "A2"
  |> fails_with "A2 the interpretation of the child" (dup "T1.b.h.Lib.r1") "interpretation b: B1 e by standard (rule pe)"
  |> expect_fulls "A2 full names" "h.Lib.r1" [("T1.B1.h.Lib.r1", "B1.h.r1"), ("T1.base.h.Lib.r1", "base.h.r1")];
(*the same where the interpretation of the child exists before the parent's command*)
val _ = T1 () |> label "\nA2i the child, its interpretation, then the parent"
  |> exec "locale B1 = base" |> exec "template_instantiation (in B1) h" |> exec "interpretation b: B1 e by standard (rule pe)" |> clean "A2i"
  |> fails_with "A2i the command in the parent" (dup "T1.b.h.Lib.r1") "template_instantiation (in base) h";
(*the record is there again in a locale that extends it: in the child nothing is made again*)
val _ = Tpl.reset ();
val _ = T1 () |> label "\nA3  the parent, then the child, one theory"
  |> exec "locale B1 = base" |> exec "template_instantiation (in base) h" |> exec "template_instantiation (in B1) h"
  |> check "A3 one instance made" (fn _ => ! Tpl.made = 1)
  |> exec "interpretation b: B1 e by standard (rule pe)"
  |> clean "A3" |> expect "A3 reads" [("b.h.r1", "Q e")]
  |> expect_fulls "A3 full names" "h.Lib.r1" [("T1.base.h.Lib.r1", "base.h.r1"), ("T1.b.h.Lib.r1", "b.h.r1")];
(*the theory's fact i.h first, then h in its locale: the locale's instance arrives at the interpretation as T1.i.h.Lib.r1, which is a fact*)
val _ = T1 () |> label "\nB   the theory's i.h, then the locale"
  |> exec "interpretation i: base e by standard (rule pe)" |> exec "template_instantiation i.h" |> clean "B"
  |> fails_with "B the command in the locale" (dup "T1.i.h.Lib.r1") "template_instantiation (in base) h"
  |> expect_names "B full names" "h.Lib.r1" ["T1.i.h.Lib.r1"];
(*the other order: handed over on the theory, i.h gets its instance again, under the name that the interpreted instance has, so nothing is bound*)
val _ = Tpl.reset ();
val _ = T1 () |> label "\nBi  the locale, an interpretation, then i.h on the theory"
  |> exec "template_instantiation (in base) h" |> exec "interpretation i: base e by standard (rule pe)" |> check "Bi made in the locale" (fn _ => ! Tpl.made = 1)
  |> exec "template_instantiation i.h" |> clean "Bi" |> check "Bi made on the theory again" (fn _ => ! Tpl.made = 2)
  |> expect "Bi reads" [("i.h.r1", "Q e"), ("i.h.r1'", undef)] |> expect_names "Bi full names" "h.Lib.r1" ["T1.base.h.Lib.r1", "T1.i.h.Lib.r1"];
(*the same with a list that changes the theorem*)
val _ = T1 () |> label "\nBs  the same, the rule's list changes the theorem"
  |> exec "axiomatization where rs [template [simplified]]: \"P x \<Longrightarrow> U x \<and> True\""
  |> exec "template_instantiation (in base) h" |> exec "interpretation i: base e by standard (rule pe)" |> expect "Bs the interpretation" [("i.h.rs", "U e")]
  |> exec "template_instantiation i.h" |> clean "Bs"
  |> expect "Bs reads" [("i.h.rs", "U e"), ("i.h.rs'", undef)] |> fulls ".rs";
(*one locale given the command in two theories that a third imports*)
val t1 = T1 () |> label "\nT   one locale, the command in T1 and in T2; T3 imports both" |> exec "template_instantiation (in base) h" |> finish;
val t2 = begin "T2" [lib] |> exec "template_instantiation (in base) h" |> finish;
val _ = begin "T3" [t1, t2] |> fails_with "T the interpretation" (dup "T3.c.h.Lib.r1") "interpretation c: base e by standard (rule pe)"
  |> expect "T reads" [("base.h.r1", "base ?n ==> Q ?n"), ("T1.base.h.r1", "base ?n ==> Q ?n")]
  |> expect_names "T full names" "h.Lib.r1" ["T1.base.h.Lib.r1", "T2.base.h.Lib.r1"]
  |> exec "context base begin" |> expect "T in base" [("h.r1", "Q n")] |> exec "end"
  |> label "    a rule declared in T3 and the command written again"
  |> exec "declare r2 [template]" |> exec "template_instantiation (in base) h"
  |> clean "T again" |> expect "T again reads" [("base.h.r2", "base ?n ==> U ?n"), ("base.h.r1'", undef)]
  |> expect_names "T again full names" ".r2" ["Lib.r2", "T3.base.h.Lib.r2"];
(*the same without a prefix, with an optional prefix, below a sublocale*)
val _ = begin "T3" [t1, t2] |> label "\nU1  T3 again: an interpretation without a prefix"
  |> fails_with "U1" (dup "T3.h.Lib.r1") "interpretation base e by standard (rule pe)";
val _ = begin "T3" [t1, t2] |> label "\nU2  T3 again: an optional prefix"
  |> fails_with "U2" (dup "T3.i.h.Lib.r1") "interpretation i?: base e by standard (rule pe)";
val _ = begin "T3" [t1, t2] |> label "\nU3  T3 again: below a sublocale"
  |> exec "locale M = fixes m :: nat assumes hm: \"P m\"" |> exec "sublocale M < s: base m by standard (rule hm)" |> clean "U3 the sublocale"
  |> fails_with "U3" (dup "T3.j.s.h.Lib.r1") "interpretation j: M e by standard (rule pe)";
(*Q: a child and then its parent, the child by a sublocale with a prefix; Q': the parent first: nothing is made
  again below the sublocale*)
val _ = T1 () |> label "\nQ   the command at the sublocale's fact s.h, then at h in its locale"
  |> exec "locale D0 = fixes n :: nat assumes d: \"P n\"" |> exec "sublocale D0 < s: base n by standard (rule d)"
  |> exec "template_instantiation (in D0) s.h" |> exec "template_instantiation (in base) h" |> clean "Q"
  |> fails_with "Q the interpretation" (dup "T1.c.s.h.Lib.r1") "interpretation c: D0 e by standard (rule pe)" |> fulls ".r1";
val _ = Tpl.reset ();
val _ = T1 () |> label "\nQ'  the parent's h, then s.h below the sublocale"
  |> exec "locale D0 = fixes n :: nat assumes d: \"P n\"" |> exec "sublocale D0 < s: base n by standard (rule d)"
  |> exec "template_instantiation (in base) h" |> exec "template_instantiation (in D0) s.h" |> check "Q' one instance made" (fn _ => ! Tpl.made = 1)
  |> exec "interpretation c: D0 e by standard (rule pe)" |> clean "Q'" |> expect "Q' reads" [("c.s.h.r1", "Q e")];
(*the same for a diamond of classes*)
val _ = T1 () |> label "\nK   a diamond of classes"
  |> exec "consts G :: \"'a::type \<Rightarrow> bool\" G' :: \"'a::type \<Rightarrow> bool\""
  |> exec "axiomatization where rr [template]: \"G x \<Longrightarrow> G' x\" and gn: \"G (0::nat)\""
  |> exec "class ca = fixes xx :: 'a assumes hc: \"G xx\"" |> exec "class cb1 = ca" |> exec "class cb2 = ca"
  |> exec "template_instantiation (in cb1) hc" |> exec "template_instantiation (in cb2) hc"
  |> exec "class cc = cb1 + cb2" |> clean "K the classes and the commands"
  |> fails_with "K the interpretation of the join" (dup "T1.k.hc.T1.rr") "interpretation k: cc \"0::nat\" by standard (rule gn)" |> fulls ".rr";

val lib' = begin "Lib'" [lib] |> exec "locale B1 = base" |> finish;
val ta = begin "TA" [lib'] |> label "\nDX  TA: the command in the child B1; TB: the command in the parent base; TC imports both"
  |> exec "template_instantiation (in B1) h" |> finish;
val tb = begin "TB" [lib'] |> exec "template_instantiation (in base) h" |> finish;
val _ = begin "TC" [ta, tb] |> clean "DX TC begins" |> fails_with "DX the interpretation" (dup "TC.b.h.Lib.r1") "interpretation b: B1 e by standard (rule pe)";
(*interpret in a proof is accepted*)
val _ = begin "T3" [t1, t2] |> label "\nTD  T3: interpret in a proof" |> exec "notepad begin" |> exec "interpret c: base e by standard (rule pe)"
  |> clean "TD" |> expect "TD reads" [("c.h.r1", "Q e")];

(*in the block the instance has its name; on the theory it has the same, or, where that is a fact there already, the next name of the sequence*)
val _ = T1 () |> label "\nR5n two unnamed blocks, each with an assumption h and the command at it"
  |> exec "context fixes n :: nat assumes h: \"P n\" begin" |> exec "template_instantiation h" |> expect "R5n block 1" [("h.r1", "Q n")]
  |> exec "end" |> expect "R5n after block 1" [("h.r1", "P ?n ==> Q ?n")]
  |> exec "context fixes n :: nat assumes h: \"P (Suc n)\" begin" |> exec "template_instantiation h"
  |> expect "R5n block 2" [("h.r1", "Q (Suc n)")]
  |> exec "context begin" |> expect "R5n a block nested in block 2" [("h.r1", "Q (Suc n)")] |> exec "end"
  |> exec "end" |> clean "R5n" |> expect "R5n after block 2" [("h.r1", "P ?n ==> Q ?n"), ("h.r1'", "P (Suc ?n) ==> Q (Suc ?n)")]
  |> expect_fulls "R5n full names" "h.Lib.r1" [("T1.h.Lib.r1", "h.r1"), ("T1.h.Lib.r1'", "h.r1'")];
(*two blocks with the same assumption: the theory's h.r1 holds the very theorem that the second block's instance is stored as, so nothing more is bound*)
val _ = T1 () |> label "\nR5s two unnamed blocks with the same assumption h: P n"
  |> exec "context fixes n :: nat assumes h: \"P n\" begin" |> exec "template_instantiation h" |> expect "R5s block 1" [("h.r1", "Q n")] |> exec "end"
  |> exec "context fixes n :: nat assumes h: \"P n\" begin" |> exec "template_instantiation h" |> clean "R5s" |> expect "R5s block 2" [("h.r1", "Q n")] |> exec "end"
  |> expect "R5s after block 2" [("h.r1", "P ?n ==> Q ?n"), ("h.r1'", undef)];
(*a second list of the rule binds nothing more*)
val _ = T1 () |> label "\nR5t the rule with two lists, two blocks with an assumption h: P n, P (Suc n)" |> exec "declare r1 [template [simp]]"
  |> exec "context fixes n :: nat assumes h: \"P n\" begin" |> exec "template_instantiation h" |> exec "end"
  |> exec "context fixes n :: nat assumes h: \"P (Suc n)\" begin" |> exec "template_instantiation h" |> clean "R5t" |> expect "R5t block 2" [("h.r1", "Q (Suc n)"), ("h.r1'1", undef)] |> exec "end"
  |> expect "R5t after block 2" [("h.r1", "P ?n ==> Q ?n"), ("h.r1'", "P (Suc ?n) ==> Q (Suc ?n)"), ("h.r1'1", undef)];
(*the same at a fact of the theory, handed over in two blocks with one assumption*)
val _ = T1 () |> label "\nR5p pe handed over in two unnamed blocks with the same assumption"
  |> exec "context assumes h: \"U 0\" begin" |> exec "template_instantiation pe" |> expect "R5p block 1" [("pe.r1", "Q e")] |> exec "end"
  |> exec "context assumes h: \"U 0\" begin" |> exec "template_instantiation pe" |> clean "R5p" |> expect "R5p block 2" [("pe.r1", "Q e")] |> exec "end"
  |> expect "R5p after block 2" [("pe.r1", "U 0 ==> Q e"), ("pe.r1'", undef)];
(*a block inside a named locale: the names have the locale's segment*)
val _ = T1 () |> label "\nNB  a block inside the named locale base"
  |> exec "context base begin" |> exec "context fixes m :: nat assumes g: \"P m\" begin" |> exec "template_instantiation g"
  |> expect "NB in the block" [("g.r1", "Q m")] |> exec "end" |> expect "NB in base" [("g.r1", "P ?m ==> Q ?m")] |> exec "end"
  |> exec "interpretation c: base e by standard (rule pe)" |> clean "NB"
  |> expect "NB reads" [("c.g.r1", "P ?m ==> Q ?m"), ("base.g.r1", "[| base ?n; P ?m |] ==> Q ?m")]
  |> expect_fulls "NB full names" "g.Lib.r1" [("T1.base.g.Lib.r1", "base.g.r1"), ("T1.c.g.Lib.r1", "c.g.r1")];
(*pe.r1 in the locale, base.pe.r1 outside it, c.pe.r1 after `interpretation c:`*)
val _ = T1 () |> label "\nGL  the fact pe of the theory Lib handed over in the locale base, in T1"
  |> exec "template_instantiation (in base) pe" |> exec "interpretation c: base e by standard (rule pe)" |> clean "GL"
  |> expect "GL reads" [("c.pe.r1", "Q e"), ("base.pe.r1", "base ?n ==> Q e"), ("pe.r1", undef)]
  |> expect_fulls "GL full names" "pe.Lib.r1" [("T1.base.pe.Lib.r1", "base.pe.r1"), ("T1.c.pe.Lib.r1", "c.pe.r1")]
  |> exec "context base begin" |> expect "GL in base" [("pe.r1", "Q e")];

val _ = writeln ("\nload " ^ load ());
val _ = summary ();
