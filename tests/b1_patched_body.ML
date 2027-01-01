(* b1: the block of a concept, emulated: `concept_block C begin` opens a nested context with `fixes S assumes ax: "mon S"` under the mandatory
   segment C; the fact of the block is idh: hom S S id.  Two things are otherwise than with concept: in the opening that made it the name reads the
   local form (concept: the stored form); by simp the block's axiom has to be given (`ax`). *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
val _ = Block.content :=
  [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])]]),
   ("Dk", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])]]),
   ("inst", [])];
val lib = begin "Lib" [probe]
  |> exec "consts mon :: \"nat \<Rightarrow> bool\" hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" M :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" BB :: \"nat \<Rightarrow> bool\""
  |> exec "consts C1 :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" C2 :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" CM :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" e :: nat g0 :: \"nat \<Rightarrow> nat\""
  |> exec ("axiomatization where idh0: \"mon S \<Longrightarrow> hom S S id\" and pe: \"hom e e g0\"" ^
      " and law1: \"mon S \<Longrightarrow> hom S K f \<Longrightarrow> C1 S K f\" and law2: \"hom A K f \<Longrightarrow> C2 A K f\"" ^
      " and ch: \"mon S \<Longrightarrow> hom S K f \<Longrightarrow> M S K f\" and mlaw: \"M A K f \<Longrightarrow> CM A K f\"" ^
      " and ch2: \"hom A K f \<Longrightarrow> M (Suc A) (Suc K) f\"" ^
      " and comp: \"hom A B f \<Longrightarrow> hom B D g \<Longrightarrow> C2 A D (\<lambda>x. g (f x))\"" ^
      " and cr0: \"mon S \<Longrightarrow> hom S K f \<Longrightarrow> (K = S \<Longrightarrow> BB x) \<Longrightarrow> (K \<noteq> S \<Longrightarrow> BB x) \<Longrightarrow> BB x\"")
  |> (fn st => state_of (Block.setup (Toplevel.theory_of st)))
  |> finish;
val on = " on \"hom _ _ _\"";
val r1 = exec ("declare law1 [template" ^ on ^ "]");
val r2 = exec "declare law2 [template [simp]]";
val rch = exec ("declare ch [template_chain!" ^ on ^ "]");
val rm = exec "declare mlaw [template]";
fun rules st = st |> r1 |> r2 |> rch |> rm;
val blk = exec "concept_block C begin";
val idh = exec "lemma idh: \"hom S S id\" by (rule idh0[OF ax])";
val cmd = fn s => exec ("template_instantiation " ^ s);
val end_ = exec "end";
fun reset st = (Tpl.reset (); Block.openings := 0; st);
fun made name n st = (writeln ("      " ^ Tpl.stats ()); verdict (name ^ ": " ^ string_of_int n ^ " made") (! Tpl.made = n); Tpl.reset (); st);
fun opened name n st = (verdict (name ^ ": " ^ string_of_int n ^ " openings by the completion") (! Block.openings = n);
  writeln ("      openings " ^ string_of_int (! Block.openings)); Block.openings := 0; st);
fun simp yes name goal st =
  let val (err, _) = try_exec ("lemma \"" ^ goal ^ "\" by simp") st in
    writeln ("      by simp: " ^ goal ^ (if is_none err then "   proved" else "   FAILS")); verdict name (is_none err = yes); st end;
fun T n parents = begin n parents |> reset;
fun recorded context = Tpl.opened context
  |> map (oneline o Syntax.string_of_term (Config.put show_markup false (Context.proof_of context))) |> sort_strings |> space_implode ", ";
fun on_theory st = recorded (Context.Theory (Toplevel.theory_of st));
(*by simp in a block, its axiom given*)
fun simp_ax yes name goal st =
  let val (err, _) = try_exec ("lemma \"" ^ goal ^ "\" by (simp add: ax)") st in
    writeln ("      by (simp add: ax): " ^ goal ^ (if is_none err then "   proved" else "   FAILS")); verdict name (is_none err = yes); st end;
(*the four rules as lemmas of the block*)
val l1 = exec "lemma l1 [template on \"hom _ _ _\"]: \"hom S K f \<Longrightarrow> C1 S K f\" by (rule law1[OF ax])";
val l2 = exec "lemma l2 [template on \"hom _ _ _\" [simp]]: \"hom S K f \<Longrightarrow> C2 S K f\" by (rule law2)";
val lch = exec "lemma lch [template_chain! on \"hom _ _ _\"]: \"hom S K f \<Longrightarrow> M S K f\" by (rule ch[OF ax])";
val lm = exec "lemma lm [template on \"M _ _ _\"]: \"M S K f \<Longrightarrow> CM S K f\" by (rule mlaw)";
(*what the theory keeps under the name of a block: the arguments opened*)
fun kept name st =
  let val thy = Toplevel.theory_of st in
    Tpl.kept_under_block thy name |> map (oneline o Syntax.string_of_term (Config.put show_markup false (Proof_Context.init_global thy))) |> sort_strings |> space_implode ", "
  end;
val stored = [("C.idh.law1", "mon ?S ==> C1 ?S ?S id"), ("C.idh.law2", "mon ?S ==> C2 ?S ?S id"), ("C.idh.ch", "mon ?S ==> M ?S ?S id"), ("C.idh.mlaw", "mon ?S ==> CM ?S ?S id"),
  ("C.idh.law1'", undef), ("C.idh.law2'", undef)];
val names = ["T1.C.idh.Lib.law1", "T1.C.idh.Lib.law2", "T1.C.idh.Lib.ch", "T1.C.idh.Lib.mlaw"];

(** A: the rules first, then the command: the instances are stored with the block's premise in front, once, under the segment of the block **)
val _ = T "T1" [lib] |> label "\nA   the rules, then the command in the block" |> rules |> blk |> idh |> cmd "idh"
  |> made "A" 4 |> expect "A in the block" [("idh.law1", "C1 S S id"), ("idh.law2", "C2 S S id"), ("idh.mlaw", "CM S S id")]
  |> simp_ax true "A [simp] in the block" "C2 S S id"
  |> equal "A kept under the block" (kept "C") "M S S id, hom S S id" |> equal "A the theory's own record" on_theory ""
  |> end_ |> clean "A" |> expect "A after end" stored |> expect_names "A full names" ".C.idh." names |> simp true "A [simp] after end" "mon a \<Longrightarrow> C2 a a id" |> opened "A" 0;

(** B: the command, then the rules on the theory: the same instances as in A; a declaration with something due opens the block once **)
val b = T "T1" [lib] |> label "\nB   the command in the block; after end the rules on the theory" |> blk |> idh |> cmd "idh" |> made "B the command" 0
  |> equal "B kept under the block" (kept "C") "hom S S id" |> end_ |> rules |> clean "B" |> made "B the completions" 4 |> opened "B" 4
  |> expect "B" stored |> expect_names "B full names" ".C.idh." names |> simp true "B [simp]" "mon a \<Longrightarrow> C2 a a id" |> equal "B the theory's own record" on_theory "";
(*a rule that fits no fact of the block opens nothing; a rule declared again makes nothing twice*)
val _ = b |> exec "axiomatization where other: \"BB x \<Longrightarrow> BB (Suc x)\"" |> exec "declare other [template]" |> r1 |> made "B a rule that fits nothing; law1 declared again" 0 |> opened "B a rule that fits nothing" 0;
(*the other order of the rules: the law of M before the chain rule*)
val _ = T "T1" [lib] |> label "\nB'  the same, the rules in the other order" |> blk |> idh |> cmd "idh" |> end_ |> rm |> rch |> r2 |> r1 |> clean "B'" |> made "B'" 4 |> opened "B'" 3
  |> expect "B'" stored |> expect_names "B' full names" ".C.idh." names;

(** D: a later opening: the command written again makes only what is new, and its names continue the fact's sequence; a hand-over of the fact in a
    proof of the block finds the fact and its first layer made **)
val _ = b |> label "\nD   a later opening" |> blk |> cmd "idh[OF ax]" |> made "D the command again" 0
  |> exec "lemma True" |> exec "proof -" |> exec "note idh[OF ax, apply_templates]" |> made "D a hand-over in a proof" 0 |> exec "show ?thesis by simp" |> exec "qed"
  |> simp_ax true "D [simp] in the later opening" "C2 S S id"
  |> exec "lemma lc2 [template_chain! on \"hom _ _ _\"]: \"hom S K f \<Longrightarrow> M (Suc S) (Suc K) f\" by (rule ch2)" |> made "D a chain rule declared in the opening" 2 |> opened "D" 1
  (*the open block has its record as of its opening, so the command makes the two again, without names; written once more it makes nothing*)
  |> simp_ax false "D the completed [simp]-less chain: CM not by simp before the command" "CM (Suc S) (Suc S) id"
  |> cmd "idh[OF ax]" |> made "D the command again in the opening of the declaration: 2 made again, no names" 2 |> cmd "idh[OF ax]" |> made "D the command once more" 0
  |> end_ |> clean "D" |> expect "D the sequence goes on" [("C.idh.lc2", "mon ?S ==> M (Suc ?S) (Suc ?S) id"), ("C.idh.mlaw'", "mon ?S ==> CM (Suc ?S) (Suc ?S) id"), ("C.idh.mlaw", "mon ?S ==> CM ?S ?S id")];
(*the first command at a later opening: the instances of `idh[OF ax]` are named after idh*)
val _ = T "T1" [lib] |> label "\nD'  the first command at a later opening" |> rules |> blk |> idh |> end_ |> blk |> cmd "idh[OF ax]" |> made "D'" 4 |> end_ |> clean "D'" |> expect "D'" stored |> expect_names "D' full names" ".C.idh." names;

(** O: the rules declared in the block that is open: the instances read by name at once, their declarations act after end **)
val stored_l = [("C.idh.l1", "mon ?S ==> C1 ?S ?S id"), ("C.idh.l2", "mon ?S ==> C2 ?S ?S id"), ("C.idh.lch", "mon ?S ==> M ?S ?S id"), ("C.idh.lm", "mon ?S ==> CM ?S ?S id")];
val o_ = T "T1" [lib] |> label "\nO   the command, then the rules in the open block" |> blk |> idh |> cmd "idh" |> l1 |> l2 |> lch |> lm |> clean "O" |> made "O the completions" 4 |> opened "O" 4
  |> expect "O by name at once" stored_l |> simp_ax false "O [simp] does not act before end" "C2 S S id";
val _ = o_ |> end_ |> expect "O after end" stored_l |> expect_names "O full names" ".C.idh." ["T1.C.idh.T1.C.l1", "T1.C.idh.T1.C.l2", "T1.C.idh.T1.C.lch", "T1.C.idh.T1.C.lm"]
  |> simp true "O [simp] after end" "mon a \<Longrightarrow> C2 a a id" |> blk |> simp_ax true "O [simp] at the next opening" "C2 S S id";
(*three ways to have the instances act in the rest of the block: cite one, hand the fact over in the proof, write the command again*)
val _ = o_ |> passes "O way 1: cite the instance" "lemma \"C2 S S id\" by (simp add: C.idh.l2[OF ax])";
val _ = o_ |> passes "O way 2: the fact handed over in a proof" "lemma \"C2 S S id\" using idh [apply_templates] ax by simp";
(*the command written again makes what the record of its own context lacks and binds no name, and its list acts; once more, it makes nothing;
  after end and at the next opening each instance has one name*)
val _ = o_ |> reset |> cmd "idh" |> made "O way 3: the command again makes the four again, without names" 4 |> simp_ax true "O way 3: the command again, its list acts in the block" "C2 S S id"
  |> cmd "idh" |> made "O way 3: the command written once more makes nothing" 0
  |> end_ |> clean "O way 3" |> expect "O way 3 after end: one name each" (stored_l @ [("C.idh.l2'", undef), ("C.idh.l1'", undef)]) |> simp true "O way 3 [simp] after end" "mon a \<Longrightarrow> C2 a a id"
  |> blk |> reset |> cmd "idh[OF ax]" |> made "O way 3 at the next opening the command makes nothing" 0;
(*the same at a fact of the theory in `context begin ... end`*)
val oo = T "T1" [lib] |> label "\nO'  the same at theory level: pe, an open context, a rule declared in it" |> cmd "pe" |> exec "context begin" |> r2 |> clean "O'" |> made "O' the completion" 1 |> simp false "O' [simp] does not act before end" "C2 e e g0";
val _ = oo |> passes "O' way 2" "lemma \"C2 e e g0\" using pe [apply_templates] by simp" |> reset;
val _ = oo |> cmd "pe" |> made "O' way 3: the command again makes the instance" 1 |> simp true "O' way 3: its list acts" "C2 e e g0";

(** M: a merge: one opening at the beginning of TC, whose name the instances have; the same in the other import order; a theory that imports both
    merging theories opens nothing and has both facts with one proposition **)
val ta = T "TA" [lib] |> label "\nM   TA: the command in the block; TB: law1 and law2; TC imports both" |> blk |> idh |> cmd "idh" |> end_ |> finish;
val tb = T "TB" [lib] |> r1 |> r2 |> finish;
fun merge n parents = T n parents |> (fn st => st) |> clean n;
val _ = reset ();
val tc = begin "TC" [ta, tb] |> made "M TA TB" 2 |> opened "M TA TB" 1 |> expect "M TA TB" [("C.idh.law1", "mon ?S ==> C1 ?S ?S id"), ("C.idh.law2", "mon ?S ==> C2 ?S ?S id")]
  |> expect_names "M TA TB full names" ".C.idh." ["TC.C.idh.Lib.law1", "TC.C.idh.Lib.law2"] |> simp true "M [simp]" "mon a \<Longrightarrow> C2 a a id" |> finish;
val _ = reset ();
val tc' = begin "TD" [tb, ta] |> made "M TB TA" 2 |> opened "M TB TA" 1 |> expect_names "M TB TA full names" ".C.idh." ["TD.C.idh.Lib.law1", "TD.C.idh.Lib.law2"] |> finish;
val _ = reset ();
val _ = begin "TE" [tc, tc'] |> label "      TE imports TC and TD" |> made "M TC TD" 0 |> opened "M TC TD" 0
  |> expect_names "M TC TD full names" ".C.idh." ["TC.C.idh.Lib.law1", "TC.C.idh.Lib.law2", "TD.C.idh.Lib.law1", "TD.C.idh.Lib.law2"] |> clean "M"
  |> blk |> cmd "idh[OF ax]" |> made "M the command in TE" 0;
(*both parents handed the fact over, each with a rule of its own*)
val tf = begin "TF" [ta] |> r1 |> finish; val tg = begin "TG" [ta] |> r2 |> finish;
val _ = reset ();
val _ = begin "TH" [tf, tg] |> label "      TF and TG have the entry and a rule each; TH imports both" |> made "M TF TG" 0 |> opened "M TF TG" 0 |> expect_names "M TF TG full names" ".C.idh." ["TF.C.idh.Lib.law1", "TG.C.idh.Lib.law2"];

(** P: a fact of the theory handed over in the block is kept under the block and completed there; the theory's own record does not have it.  Handed
    over on the theory as well, it has the theory's instances too, under other names **)
val _ = T "T1" [lib] |> label "\nP   pe handed over in the block, a rule before and a rule after; then pe on the theory" |> r2 |> blk |> cmd "pe" |> made "P in the block" 1 |> expect "P in the block" [("pe.law2", "C2 e e g0")]
  |> end_ |> equal "P kept under the block" (kept "C") "hom e e g0" |> equal "P the theory's own record" on_theory ""
  |> exec "declare ch2 [template_chain!]" |> rm |> clean "P" |> made "P completed in the block" 2 |> opened "P" 2
  |> expect_names "P full names" "pe.Lib" ["T1.C.pe.Lib.law2", "T1.C.pe.Lib.ch2", "T1.C.pe.Lib.mlaw"]
  |> cmd "pe" |> clean "P on the theory" |> made "P on the theory" 3 |> expect "P on the theory" [("pe.law2", "C2 e e g0"), ("pe.law2'", undef)]
  |> expect_names "P both" "pe.Lib" ["T1.C.pe.Lib.law2", "T1.C.pe.Lib.ch2", "T1.C.pe.Lib.mlaw", "T1.pe.Lib.law2", "T1.pe.Lib.ch2", "T1.pe.Lib.mlaw"];
(*the other order: the theory's own first.  A context of the block has the theory's record too, so with the rule first the block's command makes
  nothing; with the rule last the result is the same*)
val _ = T "T1" [lib] |> label "\nP'  pe on the theory, then in the block, then the rule"
  |> cmd "pe" |> blk |> cmd "pe" |> end_ |> r2 |> clean "P'" |> expect_names "P' the rule last" "pe.Lib" ["T1.pe.Lib.law2"];
val _ = T "T1" [lib] |> label "\nP'  the rule, then pe on the theory, then in the block" |> r2 |> cmd "pe" |> blk |> cmd "pe" |> end_ |> clean "P' the rule first" |> expect_names "P' the rule first" "pe.Lib" ["T1.pe.Lib.law2"];

(*two blocks: each has its own entries*)
val _ = T "T1" [lib] |> label "\nP2  pe handed over in the block C and in the block Dk, then the rule" |> blk |> cmd "pe" |> end_ |> exec "concept_block Dk begin" |> cmd "pe" |> end_ |> r2 |> clean "P2" |> made "P2" 2 |> opened "P2" 2
  |> expect_names "P2 full names" "pe.Lib" ["T1.C.pe.Lib.law2", "T1.Dk.pe.Lib.law2"];

(** S: by its plain name the fact is its stored form, with the block's premise: the instances of that form keep it, in the block as on the theory; twice
    where the rule has it too **)
val stored = [("C.idh.law1", "[| mon ?K; mon ?K |] ==> C1 ?K ?K id"), ("C.idh.law2", "mon ?A ==> C2 ?A ?A id"),
  ("C.idh.ch", "[| mon ?K; mon ?K |] ==> M ?K ?K id"), ("C.idh.mlaw", "[| mon ?A; mon ?A |] ==> CM ?A ?A id")];
val st = T "T1" [lib] |> label "\nS   the stored form handed over on the theory" |> rules |> blk |> idh |> end_;
val _ = st |> cmd "C.idh" |> made "S on the theory" 4 |> expect "S on the theory" stored |> clean "S on the theory";
val _ = st |> blk |> cmd "idh" |> made "S in the block" 4 |> end_ |> expect "S in the block" stored |> clean "S in the block";

(** U: an unnamed context inside the block.  With an assumption, what is handed over in it is kept until it ends, the block's own fact idh too, since
    the export puts the assumption on it.  Where it only fixes a variable, idh is unchanged at the block's own level and is kept under the block **)
val _ = T "T1" [lib] |> label "\nU   in an unnamed context with an assumption inside the block: h and the block's fact idh" |> r1 |> blk |> idh |> exec "context assumes h: \"hom S e g0\" begin"
  |> cmd "h idh" |> made "U" 2 |> cmd "h idh" |> made "U again" 0 |> equal "U kept under the block" (kept "C") "" |> end_ |> end_ |> r2 |> clean "U" |> made "U a rule later" 0
  |> expect "U" [("C.h.law1", "[| mon ?S; hom ?S e g0 |] ==> C1 ?S e g0"), ("C.h.law2", undef), ("C.idh.law2", undef)];
val _ = T "T1" [lib] |> label "    an unnamed context that only fixes a variable: idh" |> r1 |> blk |> idh |> exec "context fixes z :: nat begin"
  |> cmd "idh" |> made "U fixes" 1 |> equal "U fixes, kept under the block" (kept "C") "hom S S id" |> end_ |> end_ |> r2 |> clean "U fixes" |> made "U fixes, a rule later" 1
  |> expect "U fixes" [("C.idh.law1", "mon ?S ==> C1 ?S ?S id"), ("C.idh.law2", "mon ?S ==> C2 ?S ?S id")];

(** H: how deep: nothing below a chain rule without `!` **)
val rch' = exec ("declare ch [template_chain" ^ on ^ "]");
val _ = T "T1" [lib] |> label "\nH   a chain rule without `!`: rules first" |> rch' |> rm |> blk |> idh |> cmd "idh" |> made "H rules first" 1 |> end_ |> clean "H" |> expect_names "H rules first" ".C.idh." ["T1.C.idh.Lib.ch"];
val _ = T "T1" [lib] |> label "    the command first" |> blk |> idh |> cmd "idh" |> end_ |> rm |> rch' |> made "H the command first" 1 |> expect_names "H the command first" ".C.idh." ["T1.C.idh.Lib.ch"]
  |> rch |> clean "H" |> label "    then the rule with `!`" |> made "H then `!`" 2 |> expect "H then `!`" [("C.idh.mlaw", "mon ?S ==> CM ?S ?S id"), ("C.idh.ch'", undef)];

(** N: a rule declared inside another open block: the instance is bound under its fact, T1.C.idh, without the segment of the open block in front;
    so is one at a fact of the theory **)
val _ = T "T1" [lib] |> label "\nN   the rule declared inside the open block Dk" |> blk |> idh |> cmd "idh" |> end_ |> cmd "pe" |> exec "concept_block Dk begin"
  |> exec "lemma lw [template on \"hom _ _ _\"]: \"hom S K f \<Longrightarrow> C1 S K f\" by (rule law1[OF ax])" |> clean "N" |> made "N" 2
  |> expect_names "N full names" ".lw" ["T1.C.idh.T1.Dk.lw", "T1.pe.T1.Dk.lw", "T1.Dk.lw"] |> exec "definition \"dd = S\"" |> end_ |> exec "lemma after_: True by simp" |> clean "N later commands"
  |> expect_names "N the block's naming afterwards" ".dd_def" ["T1.Dk.dd_def"] |> check "N the theory's naming afterwards" (fn st => Facts.defined (Global_Theory.facts_of (Toplevel.theory_of st)) "T1.after_");

(** L: a rule made by a list: comp at two facts of the block, idh: hom S S id and k: hom S S g1, gives C2 for the four pairs in both orders of the
    commands **)
val rcomp = exec "declare comp [template [template on \"hom _ _ _\" [simp]]]";
fun c2s st = facts_with "" st |> maps (fn (_, ths) => filter Tpl.is_instance ths) |> map (show (Toplevel.context_of st)) |> filter (String.isSubstring "==> C2 ?S ?S") |> filter_out (String.isSubstring "hom") |> sort_distinct string_ord |> space_implode "; ";
fun nested rules_first texts = T "T1" [lib] |> label ("\nL   a nested template; " ^ (if rules_first then "the rule first; " else "the rule last; ") ^ space_implode "; " texts)
  |> rules_first ? rcomp |> exec "consts g1 :: \"nat \<Rightarrow> nat\"" |> exec "axiomatization where g1: \"mon S \<Longrightarrow> hom S S g1\"" |> blk |> idh |> exec "lemma k: \"hom S S g1\" by (rule g1[OF ax])" |> fold cmd texts |> end_
  |> not rules_first ? rcomp |> clean "L" |> (fn st => (writeln ("      " ^ Tpl.stats ()); st))
  |> equal ("L " ^ (if rules_first then "rule first, " else "rule last, ") ^ space_implode "; " texts) c2s
      "mon ?S ==> C2 ?S ?S (%x. g1 (g1 x)); mon ?S ==> C2 ?S ?S (%x. g1 (id x)); mon ?S ==> C2 ?S ?S (%x. id (g1 x)); mon ?S ==> C2 ?S ?S (%x. id (id x))";
val _ = nested true ["idh k"]; val _ = nested true ["k idh"]; val _ = nested true ["idh", "k"]; val _ = nested false ["idh", "k"];


(** Q: consumes counts the block's premise, which stands in front once **)
val rcr = exec ("lemma cr [consumes 2, case_names same other, template" ^ on ^ "]: \"mon S \<Longrightarrow> hom S K f \<Longrightarrow> (K = S \<Longrightarrow> BB x) \<Longrightarrow> (K \<noteq> S \<Longrightarrow> BB x) \<Longrightarrow> BB x\" by (rule cr0)");
val _ = T "T1" [lib] |> label "\nQ   a case rule: the rule first" |> rcr |> blk |> idh |> cmd "idh" |> equal "Q consumes in the block" (fn st => consumes st "idh.cr") "0" |> end_ |> clean "Q" |> equal "Q consumes, the rule first" (fn st => consumes st "C.idh.cr") "1";
val _ = T "T1" [lib] |> label "    the command first" |> blk |> idh |> cmd "idh" |> end_ |> rcr |> clean "Q" |> equal "Q consumes, the command first" (fn st => consumes st "C.idh.cr") "1" |> equal "Q the tag" (fn st => tag st "C.idh.cr") "yes";

(** I: an instance context without assumption or fixed variable: as a block of a concept, under the instance's name **)
val _ = T "T1" [lib] |> label "\nI   an instance context without assumption or fixed variable" |> exec "concept_block inst begin" |> cmd "pe" |> end_ |> equal "I kept under the block" (kept "inst") "hom e e g0" |> equal "I the theory's own record" on_theory ""
  |> r2 |> clean "I" |> made "I" 1 |> opened "I" 1 |> expect_fulls "I" "pe.Lib" [("T1.inst.pe.Lib.law2", "inst.pe.law2")] |> expect "I reads" [("inst.pe.law2", "C2 e e g0")];

(** R: only the command writes into the theory: a hand-over in a proof of the block does not **)
val _ = T "T1" [lib] |> label "\nR   a hand-over in a proof of the block, then a rule" |> r1 |> blk |> idh |> exec "lemma True" |> exec "proof -" |> exec "note idh [apply_templates]" |> made "R the proof" 1 |> exec "show ?thesis by simp" |> exec "qed"
  |> equal "R kept under the block" (kept "C") "" |> cmd "idh" |> made "R the command after the proof" 1 |> end_ |> clean "R" |> expect "R" [("C.idh.law1", "mon ?S ==> C1 ?S ?S id")];

(** F: without concept's two functions for blocks the package knows no such block: nothing is completed **)
val _ = T "T1" [lib] |> (fn st => state_of (Concept.put_block_functions NONE (Toplevel.theory_of st))) |> label "\nF   without the two functions" |> r1 |> blk |> idh |> cmd "idh" |> made "F the command" 1 |> end_ |> r2 |> clean "F" |> made "F nothing completed" 0;
val _ = writeln ("\nload " ^ load ());
val _ = summary ();
