(* q1: names in special cases: the command itself fails with "Duplicate fact declaration", and the way round (B, A2i); the name in the block's own
   context where the note on the theory does not bind it, in a third block (R5); a name that the running walk gave under another fact, in a proof (C6) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val lib = begin "Lib" [probe]
  |> exec "consts P :: \"nat \<Rightarrow> bool\" Q :: \"nat \<Rightarrow> bool\" U :: \"nat \<Rightarrow> bool\" e :: nat e2 :: nat"
  |> exec "axiomatization where pe: \"P e\" and pe2: \"P e2\" and r1 [template]: \"P x \<Longrightarrow> Q x\" and r2: \"P x \<Longrightarrow> U x\""
  |> exec "locale base = fixes n :: nat assumes h: \"P n\""
  |> finish;
val T1 = fn _ => begin "T1" [lib];
fun dup n = "Duplicate fact declaration \"" ^ n ^ "\"";

(** the theory's i.h first, then the command in the locale: Isabelle's error at the command; nothing of the command stays;
    the fact stated under another name in the locale passes **)
val _ = Tpl.reset ();
val b = T1 () |> label "\nB   the theory's i.h, then the locale: the command fails"
  |> exec "interpretation i: base e by standard (rule pe)" |> exec "template_instantiation i.h" |> clean "B"
  |> fails_with "B the command in the locale" (dup "T1.i.h.Lib.r1") "template_instantiation (in base) h"
  |> expect "B nothing of the failed command stays" [("i.h.r1", "Q e"), ("base.h.r1", undef)];
val _ = b |> label "    the way round: the fact stated under another name in the locale"
  |> exec "lemmas (in base) hb = h" |> exec "template_instantiation (in base) hb" |> clean "B the way round"
  |> expect "B the way round reads" [("i.hb.r1", "Q e"), ("base.hb.r1", "base ?n ==> Q ?n"), ("i.h.r1", "Q e")]
  |> exec "interpretation j: base e2 by standard (rule pe2)" |> clean "B a later interpretation" |> expect "B a later interpretation reads" [("j.hb.r1", "Q e2"), ("j.h.r1", undef)];
(*the same failure with lemmas alone, Isabelle's own: the child, its interpretation, then a lemma of one name in the parent*)
val _ = T1 () |> label "\nBl  the same with lemmas alone: a lemma in the child, the child's interpretation, a lemma of that name in the parent"
  |> exec "locale B1 = base" |> exec "lemma (in B1) foo: \"Q n\" by (rule r1[OF h])" |> exec "interpretation b: B1 e by standard (rule pe)" |> clean "Bl"
  |> fails_with "Bl the lemma in the parent" (dup "T1.b.foo") "lemma (in base) foo: \"Q n\" by (rule r1[OF h])";
(*the way on the theory's side: the interpreted fact stated under a name of its own before it is handed over*)
val _ = T1 () |> label "\nB'  the interpreted fact stated under its own name on the theory, then the locale"
  |> exec "interpretation i: base e by standard (rule pe)" |> exec "lemmas ih = i.h" |> exec "template_instantiation ih"
  |> exec "template_instantiation (in base) h" |> clean "B'"
  |> expect "B' reads" [("ih.r1", "Q e"), ("i.h.r1", "Q e"), ("base.h.r1", "base ?n ==> Q ?n")]
  |> expect_names "B' full names" ".Lib.r1" ["T1.base.h.Lib.r1", "T1.i.h.Lib.r1", "T1.ih.Lib.r1"];
(*the other order passes*)
val _ = T1 () |> label "\nBi  the locale first, then the interpretation, then i.h on the theory"
  |> exec "template_instantiation (in base) h" |> exec "interpretation i: base e by standard (rule pe)" |> exec "template_instantiation i.h" |> clean "Bi"
  |> expect "Bi reads" [("i.h.r1", "Q e"), ("i.h.r1'", undef)];
(*the child, its interpretation, then the parent: the same error*)
val _ = T1 () |> label "\nA2i the child, its interpretation, then the parent"
  |> exec "locale B1 = base" |> exec "template_instantiation (in B1) h" |> exec "interpretation b: B1 e by standard (rule pe)" |> clean "A2i"
  |> fails_with "A2i the command in the parent" (dup "T1.b.h.Lib.r1") "template_instantiation (in base) h"
  |> label "    the way round" |> exec "lemmas (in base) hb = h" |> exec "template_instantiation (in base) hb" |> clean "A2i the way round"
  |> expect "A2i the way round reads" [("b.h.r1", "Q e"), ("b.hb.r1", "Q e")];

(** three blocks: h: P n; h: P (Suc n); h: P (Suc n) again.  In the third the theory's h.r1' holds the exported theorem, and
    h.r1 is the first block's: the block's own context gets h.r1 **)
val _ = T1 () |> label "\nR5u three unnamed blocks with an assumption h: P n, P (Suc n), P (Suc n)"
  |> exec "context fixes n :: nat assumes h: \"P n\" begin" |> exec "template_instantiation h" |> exec "end"
  |> exec "context fixes n :: nat assumes h: \"P (Suc n)\" begin" |> exec "template_instantiation h" |> expect "R5u block 2" [("h.r1", "Q (Suc n)")] |> exec "end"
  |> exec "context fixes n :: nat assumes h: \"P (Suc n)\" begin" |> exec "template_instantiation h" |> clean "R5u" |> expect "R5u block 3" [("h.r1", "Q (Suc n)")]
  |> exec "template_instantiation h" |> expect "R5u block 3, the command again" [("h.r1", "Q (Suc n)")]
  |> exec "lemma \"Q (Suc n)\" by (rule h.r1)" |> clean "R5u block 3, h.r1 used"
  |> exec "end"
  |> expect "R5u after block 3" [("h.r1", "P ?n ==> Q ?n"), ("h.r1'", "P (Suc ?n) ==> Q (Suc ?n)"), ("h.r1'1", undef)];
(*`context begin ... end`: the theorem is the same on the theory and in the block: nothing more is bound*)
val _ = T1 () |> label "\nR5c context begin ... end twice at pe"
  |> exec "context begin" |> exec "template_instantiation pe" |> exec "end" |> exec "context begin" |> exec "template_instantiation pe" |> clean "R5c" |> expect "R5c block 2" [("pe.r1", "Q e")] |> exec "end"
  |> expect "R5c after" [("pe.r1", "Q e"), ("pe.r1'", undef)];

(** in a proof, two facts handed over together whose instances get one full name (two theorems with one name hint): the later takes
    the next name; one after the other, the later replaces **)
fun note_named st = st
  |> exec "notepad begin" |> exec "have h: \"P e\" by (rule pe)" |> exec "note k = h" |> exec "have h: \"P e2\" by (rule pe2)";
val _ = T1 () |> label "\nC6  in a proof: two facts under the name h, one after the other" |> note_named
  |> exec "note k [apply_templates h]" |> expect "C6 the first walk" [("h.r1", "Q e")] |> exec "note h [apply_templates]"
  |> expect "C6 one after the other: the later replaces" [("h.r1", "Q e2"), ("h.r1'", undef)];
val _ = T1 () |> label "    together, by ML" |> note_named
  |> (fn st =>
      let
        val ctxt = Toplevel.context_of st;
        val (k, h) = (Proof_Context.get_thm ctxt "k", Proof_Context.get_thm ctxt "h");
        val ctxt' = Context.proof_map (Walk.together (Tpl.hand Walk.By_Hand (SOME "h") k #> Tpl.hand Walk.By_Hand (SOME "h") h)) ctxt;
        fun reads n = (case try (Proof_Context.get_thms ctxt') n of SOME ths => commas (map (show ctxt') ths) | NONE => undef);
        val got = [("h.r1", reads "h.r1"), ("h.r1'", reads "h.r1'")];
        val _ = List.app (fn (n, r) => writeln ("      " ^ n ^ " reads " ^ r)) got;
        val _ = verdict "C6 together: the later takes the next name" (got = [("h.r1", "Q e"), ("h.r1'", "Q e2")]);
      in st end);
val _ = writeln ("\nload " ^ load ());
val _ = summary ();
