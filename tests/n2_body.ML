(* n2: names of instances: the sequence t, t', t'1 kept relative to the fact (N3, M, N4, R, S, LK, LM, SQ), and two facts
   with one base name in two theories (G0-G7, E, P, GP); one theorem with several lists (L2 to L4), a name replaced in a proof (RP) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val lib = begin "Lib" [probe]
  |> exec "consts ring_hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" monoid_hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" car :: \"nat \<Rightarrow> nat set\""
  |> exec "consts addm :: \"nat \<Rightarrow> nat\" mulm :: \"nat \<Rightarrow> nat\" opm :: \"nat \<Rightarrow> nat\" ZZ :: nat Z5 :: nat red :: \"nat \<Rightarrow> nat\" H :: \"nat \<Rightarrow> bool\" D :: \"nat \<Rightarrow> bool\""
  |> exec ("axiomatization where to_add: \"ring_hom A B f \<Longrightarrow> monoid_hom (addm A) (addm B) f\"" ^
      " and to_mult: \"ring_hom A B f \<Longrightarrow> monoid_hom (mulm A) (mulm B) f\"" ^
      " and to_op: \"ring_hom A B f \<Longrightarrow> monoid_hom (opm A) (opm B) f\"" ^
      " and hom_closed: \"monoid_hom A B f \<Longrightarrow> x \<in> car A \<Longrightarrow> f x \<in> car B\"" ^
      " and law: \"H x \<Longrightarrow> x < Suc x\" and up: \"H x \<Longrightarrow> H (Suc x)\"" ^
      (*for R: a chain rule that meets its own instance and ends by itself*)
      " and lawd: \"D x \<Longrightarrow> x < Suc x\" and dn: \"D (Suc x) \<Longrightarrow> D x\" and d4: \"D (Suc (Suc (Suc (Suc 0))))\"" ^
      " and zh0: \"ring_hom ZZ Z5 red\" and h0: \"H 0\" and h5: \"H 5\"")
  |> exec "locale rh = fixes g :: \"nat \<Rightarrow> nat\" assumes zg: \"ring_hom ZZ Z5 g\""
  |> finish;
fun law c f = "?x : car (" ^ c ^ " ZZ) ==> " ^ f ^ " ?x : car (" ^ c ^ " Z5)";
val add = law "addm" "red"; val mul = law "mulm" "red"; val op_ = law "opm" "red";
val zh = exec "lemma zh: \"ring_hom ZZ Z5 red\" by (rule zh0)";
val rules = exec "declare to_add [template_chain!]" o exec "declare hom_closed [template]" o I;
fun rules st = st |> exec "declare to_add [template_chain!]" |> exec "declare hom_closed [template]";
val tinst = fn s => exec ("template_instantiation " ^ s);

(*a rule declared in a later theory: zh.hom_closed stays, and zh.hom_closed' is the new one, bound in TB*)
val ta = begin "TA" [lib] |> label "\nN3  TA: to_add!, the law, the fact, the command; TB (imports TA): to_mult!"
  |> rules |> zh |> tinst "zh" |> finish;
val tb = begin "TB" [ta] |> expect "N3 before" [("zh.hom_closed", add)] |> exec "declare to_mult [template_chain!]" |> clean "N3"
  |> expect "N3 reads" [("zh.hom_closed", add), ("zh.hom_closed'", mul), ("TA.zh.Lib.hom_closed", add), ("TB.zh.Lib.hom_closed'", mul), ("TA.zh.hom_closed", add)]
  |> expect_fulls "N3 full names" "zh.Lib.hom_closed" [("TA.zh.Lib.hom_closed", "zh.hom_closed"), ("TB.zh.Lib.hom_closed'", "zh.hom_closed'")]
  |> finish;
(*a theory that imports both begins without an error; the short form reads the later import's, TB.zh.hom_closed' and TC.zh.hom_closed' each
  its own*)
val _ = label "\nM   TC (imports TA): to_op!; TD imports TB TC" ();
val tc = begin "TC" [ta] |> exec "declare to_op [template_chain!]" |> expect "M in TC" [("zh.hom_closed", add), ("zh.hom_closed'", op_)] |> finish;
val _ = Tpl.reset ();
val _ = begin "TD" [tb, tc] |> clean "M" |> check "M nothing made in TD" (fn _ => ! Tpl.made = 0)
  |> expect "M reads" [("zh.hom_closed", add), ("zh.hom_closed'", op_), ("TB.zh.hom_closed'", mul), ("TC.zh.hom_closed'", op_), ("zh.hom_closed'1", undef)]
  |> expect_names "M full names" "zh.Lib.hom_closed" ["TA.zh.Lib.hom_closed", "TB.zh.Lib.hom_closed'", "TC.zh.Lib.hom_closed'"];
(*the same in a proof*)
val _ = begin "TA" [lib] |> label "\nN4  a theory (to_add!, to_mult without !), then a proof at the same fact"
  |> exec "declare to_add [template_chain!]" |> exec "declare to_mult [template_chain]" |> exec "declare hom_closed [template]"
  |> zh |> tinst "zh" |> expect "N4 theory" [("zh.hom_closed", add), ("zh.hom_closed'", undef)]
  |> exec "notepad begin" |> exec "note zh [apply_templates]" |> clean "N4"
  |> expect "N4 proof" [("zh.hom_closed", add), ("zh.hom_closed'", mul), ("TA.zh.Lib.hom_closed", add)];
(*the sequence of names of a fact goes on over its later walks: lawd, lawd', lawd'1*)
(*the chain rule of R ends by itself, dn: D (Suc x) ==> D x: a rule that makes its fact larger is stopped by the loop detection after one
  round at every limit*)
val four = "Suc (Suc (Suc (Suc 0))) < Suc (Suc (Suc (Suc (Suc 0))))"; val three = "Suc (Suc (Suc 0)) < Suc (Suc (Suc (Suc 0)))"; val two = "Suc (Suc 0) < Suc (Suc (Suc 0))";
val pd = begin "TR" [lib] |> label "\nR   one law, one chain rule (no !) that meets its own instance and ends by itself: the command, then a proof, limit 3"
  |> exec "declare lawd [template]" |> exec "declare dn [template_chain]" |> exec "lemma h: \"D (Suc (Suc (Suc (Suc 0))))\" by (rule d4)" |> tinst "h"
  |> expect "R theory" [("h.lawd", four), ("h.dn", "D (Suc (Suc (Suc 0)))")] |> exec "declare [[forward_app_limit = 3]]";
val _ = pd |> exec "notepad begin" |> exec "note h [apply_templates]" |> clean "R"
  |> expect "R proof" [("h.lawd", four), ("h.lawd'", three), ("h.dn", "D (Suc (Suc (Suc 0)))"), ("h.dn'", "D (Suc (Suc 0))"), ("TR.h.Lib.lawd", four)]
  |> label "      (the limit raised)" |> exec "note [[forward_app_limit = 5]]" |> exec "note h [apply_templates]"
  |> expect "R names of the sequence" [("h.lawd", four), ("h.lawd'", three), ("h.lawd'1", two), ("h.dn'1", "D (Suc 0)")];
val p0 = begin "TR" [lib] |> exec "declare law [template]" |> exec "declare up [template_chain]" |> exec "lemma h: \"H 0\" by (rule h0)" |> tinst "h" |> exec "declare [[forward_app_limit = 3]]";
(*a name that an earlier statement bound is bound again in a proof, which replaces it*)
val _ = p0 |> label "\nS   in a proof another fact under the name h: it replaces"
  |> exec "notepad begin" |> exec "have h [apply_templates]: \"H 5\" by (rule h5)" |> clean "S"
  |> expect "S reads" [("h.law", "5 < Suc 5"), ("h.law'", "Suc 5 < Suc (Suc 5)"), ("TR.h.Lib.law", "0 < Suc 0")];
(*the command for a locale in T1, a chain rule and the command again in T2: accepted*)
val r_law = fn c => "[| rh ?g; ?x : car (" ^ c ^ " ZZ) |] ==> ?g ?x : car (" ^ c ^ " Z5)";
val lk = begin "T1" [lib] |> label "\nLK  a locale: the command in T1; in T2 (imports T1) to_mult! and the command again"
  |> rules |> tinst "(in rh) zg" |> finish;
val _ = begin "T2" [lk] |> exec "declare to_mult [template_chain!]" |> tinst "(in rh) zg" |> exec "interpretation r: rh red by standard (rule zh0)" |> clean "LK"
  |> expect "LK reads" [("r.zg.hom_closed", add), ("r.zg.hom_closed'", mul), ("rh.zg.hom_closed", r_law "addm"), ("rh.zg.hom_closed'", r_law "mulm")]
  |> exec "context rh begin" |> expect "LK in rh" [("zg.hom_closed", law "addm" "g"), ("zg.hom_closed'", law "mulm" "g")];
(*at a fact of a named locale the two instances have one name in the locale, so a later theory-level interpretation in a theory that imports both
  fails with Isabelle's Duplicate fact declaration*)
val _ = label "\nLM  one locale; T1: to_add!, the law, the command; T2: to_mult! and the command; T3: to_op! and the command; T4 imports T2 T3" ();
val m2 = begin "T2" [lk] |> exec "declare to_mult [template_chain!]" |> tinst "(in rh) zg" |> finish;
val m3 = begin "T3" [lk] |> exec "declare to_op [template_chain!]" |> tinst "(in rh) zg" |> finish;
val _ = begin "T4" [m2, m3] |> clean "LM T4 begins"
  |> fails_with "LM the interpretation" "Duplicate fact declaration \"T4.r.zg.Lib.hom_closed'\"" "interpretation r: rh red by standard (rule zh0)"
  |> expect "LM reads" [("rh.zg.hom_closed", r_law "addm"), ("rh.zg.hom_closed'", r_law "opm"), ("T2.rh.zg.hom_closed'", r_law "mulm"), ("T3.rh.zg.hom_closed'", r_law "opm")]
  |> expect_names "LM full names" "zg.Lib.hom_closed" ["T1.rh.zg.Lib.hom_closed", "T2.rh.zg.Lib.hom_closed'", "T3.rh.zg.Lib.hom_closed'"];
(*below a sublocale the fact is s.zg, and its sequence goes on*)
val _ = begin "T1" [lib] |> label "\nSQ  the command in rh; sublocale D1 < s: rh; to_mult!; the command in D1 at s.zg"
  |> rules |> tinst "(in rh) zg" |> exec "locale D1 = fixes g :: \"nat \<Rightarrow> nat\" assumes d: \"rh g\"" |> exec "sublocale D1 < s: rh g by standard (rule d[unfolded rh_def])"
  |> exec "declare to_mult [template_chain!]" |> tinst "(in D1) s.zg"
  |> exec "context D1 begin" |> expect "SQ in D1" [("s.zg.hom_closed", law "addm" "g"), ("s.zg.hom_closed'", law "mulm" "g"), ("zg.hom_closed'", undef)] |> exec "end"
  |> exec "interpretation k: D1 red by standard (unfold_locales, rule zh0)" |> clean "SQ" |> expect "SQ reads" [("k.s.zg.hom_closed", add), ("k.s.zg.hom_closed'", mul)] |> fulls "zg.Lib.hom_closed";

(** two facts with one base name **)
val libc = begin "Lib" [probe]
  |> exec "consts R0 :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> bool\" S0 :: \"nat \<Rightarrow> bool\" a0 :: nat a1 :: nat ad :: \"nat \<Rightarrow> nat\" mu :: \"nat \<Rightarrow> nat\""
  |> exec ("axiomatization where lw: \"R0 x \<Longrightarrow> W x\" and f0: \"R0 a0\" and f1: \"R0 a1\"" ^
      " and to_a: \"S0 x \<Longrightarrow> R0 (ad x)\" and to_m: \"S0 x \<Longrightarrow> R0 (mu x)\" and s0: \"S0 a0\" and s1: \"S0 a1\"")
  |> finish;
fun fact a st = st |> exec ("lemma fa: \"R0 a" ^ a ^ "\" by (rule f" ^ a ^ ")");
fun handed a st = st |> fact a |> tinst "fa";
val lw = exec "declare lw [template]";
(*two facts of one base name whose instances are bound in a third theory get their names in the order of binding: fa.lw is W a0 while fa reads
  R0 a1, and the other instance is fa.lw'; a completion takes the facts in the order of their first hand-over, at a merge the first import's first*)
fun two (fst, last) = [("fa", "R0 a" ^ last), ("fa.lw", "W a" ^ fst), ("fa.lw'", "W a" ^ (if fst = "0" then "1" else "0")), ("fa.lw'1", undef)];
val both = [("D.fa.Lib.lw", "fa.lw"), ("D.fa.Lib.lw'", "fa.lw'")];
val one = [("fa", "R0 a0"), ("fa.lw", "W a0"), ("fa.lw'", undef), ("D.fa.Lib.lw", "W a0")];
val ca = begin "TA" [libc] |> handed "0" |> finish;
val cb = begin "TB" [libc] |> handed "1" |> finish;
val cl = begin "TL" [libc] |> lw |> finish;
val _ = begin "D" [ca] |> label "\nG0  D imports TA; the law" |> lw |> clean "G0" |> expect "G0 reads" one |> expect_fulls "G0 full names" "fa.Lib.lw" [("D.fa.Lib.lw", "fa.lw")];
val _ = begin "D" [ca, cb] |> label "\nG1  D imports TA TB; the law" |> lw |> clean "G1" |> expect "G1 reads" (two ("0", "1")) |> expect_fulls "G1 full names" "fa.Lib.lw" both;
val _ = begin "D" [cb, ca] |> label "\nG2  D imports TB TA; the law" |> lw |> clean "G2" |> expect "G2 reads" (two ("1", "0")) |> expect_fulls "G2 full names" "fa.Lib.lw" both;
val _ = begin "D" [ca] |> label "\nG3  D imports TA; the law, then D's own fa: R0 a1" |> lw |> handed "1" |> clean "G3" |> expect "G3 reads" (two ("0", "1"));
val _ = begin "D" [ca] |> label "\nG3' D imports TA; D's own fa: R0 a1, then the law" |> handed "1" |> lw |> clean "G3'" |> expect "G3' reads" (two ("0", "1"));
val _ = label "\nG4  D imports TL TA TB, nothing written" ();
val _ = begin "D" [cl, ca, cb] |> clean "G4" |> expect "G4 reads" (two ("0", "1")) |> expect_fulls "G4 full names" "fa.Lib.lw" both;
val _ = label "\nG4' D imports TB TL TA, nothing written" ();
val _ = begin "D" [cb, cl, ca] |> clean "G4'" |> expect "G4' reads" (two ("1", "0")) |> expect_fulls "G4' full names" "fa.Lib.lw" both;
(*each theory has its own instance; the short form reads the one bound last*)
val _ = label "\nG5  the law first, each theory its own fa; D imports both (no completion)" ();
val ca' = begin "TA" [cl] |> handed "0" |> finish;
val cb' = begin "TB" [cl] |> handed "1" |> finish;
val _ = Tpl.reset ();
val _ = begin "D" [ca', cb'] |> clean "G5" |> expect "G5 reads" [("fa", "R0 a1"), ("fa.lw", "W a1"), ("fa.lw'", undef), ("TA.fa.lw", "W a0"), ("TB.fa.lw", "W a1")]
  |> check "G5 nothing made in D" (fn _ => ! Tpl.made = 0) |> expect_names "G5 full names" "fa.Lib.lw" ["TA.fa.Lib.lw", "TB.fa.Lib.lw"];
(*two theories that each complete the fact leave two facts with one proposition in a theory that imports both*)
val _ = label "\nE   the diamond: E1 and E2 each import TA and declare the law; F imports both" ();
val e1 = begin "E1" [ca] |> lw |> finish; val e2 = begin "E2" [ca] |> lw |> finish;
val _ = Tpl.reset ();
val _ = begin "F" [e1, e2] |> clean "E" |> expect "E reads" [("fa.lw", "W a0"), ("E1.fa.lw", "W a0"), ("E2.fa.lw", "W a0")]
  |> check "E nothing made in F" (fn _ => ! Tpl.made = 0) |> expect_names "E full names" "fa.Lib.lw" ["E1.fa.Lib.lw", "E2.fa.Lib.lw"];
(*where the context reads the fact only as TA.fa, TA.fa.lw reads its instance and fa.lw does not*)
val a0 = begin "TA" [libc] |> fact "0" |> finish; val b0 = begin "TB" [libc] |> fact "1" |> finish;
val _ = begin "D" [a0, b0] |> label "\nG6  facts not handed over in TA, TB; D imports both: the law, then the command at TA.fa and at fa"
  |> lw |> tinst "TA.fa" |> expect "G6 after TA.fa" [("TA.fa.lw", "W a0"), ("fa.lw", undef)]
  |> tinst "fa" |> clean "G6" |> expect "G6 reads" [("TA.fa.lw", "W a0"), ("fa", "R0 a1"), ("fa.lw", "W a1"), ("fa.lw'", undef)]
  |> expect_fulls "G6 full names" "fa.Lib.lw" [("D.TA.fa.Lib.lw", "TA.fa.lw"), ("D.fa.Lib.lw", "fa.lw")];
val _ = begin "D" [a0] |> label "\nG7  D imports TA alone: the law, then the command at fa" |> lw |> tinst "fa" |> clean "G7" |> expect "G7 reads" one
  |> expect_fulls "G7 full names" "fa.Lib.lw" [("D.fa.Lib.lw", "fa.lw")];
(*in a proof the name has no segment of the fact's theory*)
val _ = begin "D" [a0] |> label "\nP   D imports TA alone: the law; in a proof, note fa [apply_templates]" |> lw |> exec "notepad begin" |> exec "note fa [apply_templates]"
  |> clean "P" |> expect "P reads" [("fa.lw", "W a0"), ("TA.fa.Lib.lw", undef), ("local.fa.Lib.lw", "W a0")];
val _ = label "\nGP  with a sequence: TA and TB each: to_a!, the law, a fact sa, the command; D imports both: to_m!" ();
fun th n s = begin n [libc] |> exec "declare to_a [template_chain!]" |> lw |> exec ("lemma sa: \"S0 a" ^ s ^ "\" by (rule s" ^ s ^ ")") |> tinst "sa" |> finish;
val _ = begin "D" [th "TA" "0", th "TB" "1"] |> exec "declare to_m [template_chain!]" |> clean "GP"
  (*both facts are completed in one walk; the sequence of each goes by its own relative names, and at theory
    level a name that another fact's instance has is passed over*)
  |> expect "GP reads" [("sa", "S0 a1"), ("TA.sa.lw", "W (ad a0)"), ("TB.sa.lw", "W (ad a1)"), ("sa.lw", "W (ad a1)"),
       ("sa.to_m", "R0 (mu a0)"), ("sa.to_m'", "R0 (mu a1)"), ("sa.lw'", "W (mu a0)"), ("sa.lw'1", "W (mu a1)"), ("sa.lw'2", undef)]
  |> expect_names "GP full names" "sa.Lib.lw" ["TA.sa.Lib.lw", "TB.sa.Lib.lw", "D.sa.Lib.lw'", "D.sa.Lib.lw'1"];

(*one theorem has one name, however many lists it has*)
val _ =
  begin "TA" [libc] |> label "\nL2  one theorem declared with two lists ([simp], then [intro])"
  |> exec "declare lw [template [simp]]" |> exec "declare lw [template [intro]]" |> handed "0" |> clean "L2"
  |> expect "L2" [("fa.lw", "W a0"), ("fa.lw'", undef)];

(*the same where the fact's instance has the name fa.lw' because another fact has fa.lw*)
val _ =
  begin "D" [ca, cb] |> label "\nL3  two facts fa, one theorem declared with two lists"
  |> exec "declare lw [template [simp]]" |> exec "declare lw [template [intro]]" |> clean "L3"
  |> expect "L3" [("fa.lw", "W a0"), ("fa.lw'", "W a1"), ("fa.lw'1", undef)];

(*the first h's instance is made again for a further list after another statement took its name; no name is bound, and h.lw reads the later statement's*)
val _ = begin "D" [libc] |> label "\nRP  in a proof: h: R0 a0, then h: R0 a1, then a further list and the first fact again" |> lw |> exec "notepad begin" |> exec "have h [apply_templates]: \"R0 a0\" by (rule f0)" |> exec "note k = h"
  |> exec "have h [apply_templates]: \"R0 a1\" by (rule f1)" |> expect "RP replaced" [("h.lw", "W a1")] |> exec "note lw [template [simp]]" |> exec "note k [apply_templates]" |> clean "RP"
  |> expect "RP" [("h.lw", "W a1"), ("h.lw'", undef), ("k.lw", undef)] |> passes "RP the further list acts" "have \"W a0\" by simp";
(*two lists of which one changes the theorem: two theorems, so two names*)
val lists = begin "TA" [libc] |> exec "axiomatization where lt: \"R0 x \<Longrightarrow> W x \<and> True\"" |> fact "0";
val _ = lists |> label "\nL4  one theorem declared with [simplified], then with an empty list" |> exec "declare lt [template [simplified]]" |> exec "declare lt [template]" |> tinst "fa" |> clean "L4"
  |> expect "L4 [simplified], then []" [("fa.lt", "W a0"), ("fa.lt'", "W a0 & True")];
val _ = lists |> label "\nL4' one theorem declared with an empty list, then with [simplified]" |> exec "declare lt [template]" |> exec "declare lt [template [simplified]]" |> tinst "fa" |> clean "L4'"
  |> expect "L4' [], then [simplified]" [("fa.lt", "W a0 & True"), ("fa.lt'", "W a0")];

val _ = writeln ("\nload " ^ load ());
val _ = summary ();
