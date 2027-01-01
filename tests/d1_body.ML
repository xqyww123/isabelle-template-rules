(* d1: declarations inside a context: a wrong rule where the user writes the attribute and where not (A1, B, G6), statements, headers and unnamed contexts (G),
   the pattern (PT), lists in lists (c1), a rule that a nested template makes (comp). *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
fun rules_in context =
  Tpl.rules_of context |> map (fn r => (if #trigger r = 1 then "" else string_of_int (#trigger r) ^ ": ") ^
    show (Context.proof_of context) (Thm.transfer'' context (#th r)));
(*the rules of the context at hand; the rules of the theory*)
fun here st = space_implode "; " (rules_in (Context.Proof (Toplevel.context_of st)));
fun on_theory st = space_implode "; " (rules_in (Context.Theory (Toplevel.theory_of st)));
val st0 = begin "D" [probe]
  |> exec "consts A :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\" C :: \"nat \<Rightarrow> bool\""
  |> exec "locale Carr = fixes S :: \"nat set\" and f assumes cl: \"x \<in> S \<Longrightarrow> f x \<in> S\""
  |> exec "locale L = fixes P :: \"nat \<Rightarrow> bool\""
  |> exec "axiomatization where bad_conj: \"A x \<and> B x \<Longrightarrow> A x\" and good: \"A x \<Longrightarrow> A x\" and ab: \"A x \<Longrightarrow> B x\" and abc: \"A x \<Longrightarrow> B y \<Longrightarrow> C x\""
  |> exec "bundle bun = bad_conj [template]";

(*at an interpretation where its trigger premise becomes a conjunction the lemma is silently no rule; the lemma and the interpreted fact exist*)
val _ = st0 |> label "\nA1  the lemma of ordering in plain Main (gcd_nat has the strict order as a conjunction)"
  |> passes "A1 the lemma passes" "lemma (in ordering) st [template]: \"less a b \<Longrightarrow> less_eq a b\" by (rule strict_implies_order)"
  |> passes "A1 both facts exist" "thm ordering.st gcd_nat.st"
  |> check "A1 at gcd_nat no rule, at the orders a rule" (fn st =>
       let val rs = rules_in (Context.Theory (Toplevel.theory_of st)) in
         writeln ("      the theory's rules: " ^ space_implode "; " rs);
         not (exists (String.isSubstring "dvd") rs) andalso exists (String.isSubstring "?a < ?b") rs
       end);
(*the declaring command fails and nothing of it stays*)
val _ = st0 |> label "\nB1-B5  where the user writes the attribute, a wrong rule is an error"
  |> fails "B1 the assumption of an unnamed context" "context assumes h [template]: \"A x \<and> B x \<Longrightarrow> A x\" begin"
  |> fails "B2 the assumption of a statement" "lemma assumes h [template]: \"A x \<and> B x \<Longrightarrow> A x\" shows True by simp"
  |> fails "B3 the assumption of a locale" "locale LW = fixes x :: nat assumes h [template]: \"A x \<and> B x \<Longrightarrow> A x\""
  |> fails "B4 note in a proof" "notepad begin note k1 [template] = bad_conj"
  |> fails "B4 have in a proof" "notepad begin have k2 [template]: \"A x \<and> B x \<Longrightarrow> A x\" for x by (rule bad_conj)"
  |> fails "B4 assume in a proof" "notepad begin assume k3 [template]: \"\<And>x. A x \<and> B x \<Longrightarrow> A x\""
  |> fails "B5 declare (in Carr)" "declare (in Carr) bad_conj [template]"
  |> fails "B5 lemmas (in Carr)" "lemmas (in Carr) w2 [template] = bad_conj"
  |> fails "B5 declare in the context Carr" "context Carr begin declare bad_conj [template]"
  |> fails "B5' declare at theory level" "declare bad_conj [template]"
  |> equal "B1-B5 nothing stays" on_theory "";
(*a wrong rule in a bundle is silently no rule*)
val _ = st0 |> label "\nB6  a bundle"
  |> passes "B6 including at a lemma" "lemma True including bun by simp"
  |> passes "B6 context includes" "context includes bun begin end"
  |> passes "B6 unbundle in a locale" "context Carr begin unbundle bun end"
  |> passes "B6 unbundle at theory level" "unbundle bun" |> equal "B6 no rule" on_theory "";
val _ = st0 |> label "\nB7  interpret in a proof, sublocale: the interpreted form is wrong"
  |> passes "B7 the lemma" "lemma (in L) e [template]: \"P x \<Longrightarrow> P x\" by assumption"
  |> passes "B7 interpret" "lemma True proof - interpret j: L \"\<lambda>x. A x \<and> B x\" . show ?thesis by simp qed"
  |> passes "B7 sublocale" "locale M = fixes Q :: \"nat \<Rightarrow> bool\" sublocale M \<subseteq> s: L \"\<lambda>x. Q x \<and> B x\" ." |> equal "B7 no rule" on_theory "";
val _ = st0 |> label "\nB8  a right rule in the same places"
  |> passes "B8 header" "context assumes h [template]: \"A x \<Longrightarrow> A x\" begin end"
  |> passes "B8 statement" "lemma assumes h [template]: \"A x \<Longrightarrow> A x\" shows True by simp"
  |> passes "B8 proof" "lemma True proof - note k1 [template] = good show ?thesis by simp qed";

(*an assumption h: P ==> Q of a header or of a goal declared with template is the rule P ==> Q*)
val _ = st0 |> label "\nG1  statements and headers"
  |> passes "G1 a statement, a fixed head" "lemma fixes R :: \"nat \<Rightarrow> bool\" assumes h [template]: \"\<And>x. R x \<Longrightarrow> R x\" shows True by simp"
  |> exec "context fixes R :: \"nat \<Rightarrow> bool\" assumes h [template]: \"\<And>x. R x \<Longrightarrow> B x\" begin" |> clean "G1 a header"
  |> equal "G1 the rule of the header" here "R ?x ==> B ?x" |> exec "end" |> equal "G1 nothing on the theory" on_theory "";
(*a rule that is right in the block and wrong as it is stored is an error at its command, at theory level and inside a locale alike*)
val _ = st0 |> label "\nG2  an unnamed context that fixes the head"
  |> exec "context fixes Q :: \"nat \<Rightarrow> bool\" begin" |> fails "G2 at theory level" "lemma m1 [template]: \"Q x \<Longrightarrow> Q x\" by assumption" |> exec "end"
  |> exec "context L begin" |> exec "context fixes Q :: \"nat \<Rightarrow> bool\" begin" |> fails "G2 in a locale" "lemma n1 [template]: \"Q x \<Longrightarrow> Q x\" by assumption";
(*z is fixed, and there are two assumptions*)

val az = "context fixes z :: nat assumes az: \"A z\" and bz: \"B z\" begin";
(*the lemmas of G3 only stand for statements*)
val g3 = st0 |> exec "declare [[quick_and_dirty = true]]" |> label "\nG3  an unnamed context with assumptions: the form kept in the block, the form stored" |> exec az;
val _ = g3 |> fails "G3 no pattern: the context has two assumptions" "lemma n3 [template]: \"C z\" sorry";
val _ = g3 |> exec "lemma n3 [template on \"A z\"]: \"C z\" sorry" |> clean "G3 n3"
  |> equal "G3 n3: only the first assumption is put back" here "A z ==> C z"
  |> exec "end" |> equal "G3 n3 on the theory" on_theory "[| A ?z; B ?z |] ==> C ?z";
val _ = g3 |> exec "lemma n3 [template on \"B z\"]: \"C z\" sorry" |> clean "G3 on B z"
  |> equal "G3 the second assumption selected by a pattern" here "B z ==> C z"
  |> exec "end" |> equal "G3 on B z, on the theory (trigger 2)" on_theory "2: [| A ?z; B ?z |] ==> C ?z";
val _ = g3 |> exec "lemma n4 [template on \"C _\"]: \"C x \<Longrightarrow> B x\" sorry" |> clean "G3 n4"
  |> equal "G3 n4: the lemma as it stands, trigger i - k" here "C ?x ==> B ?x"
  |> exec "end" |> equal "G3 n4 on the theory (trigger 3)" on_theory "3: [| A ?z; B ?z; C ?x |] ==> B ?x";
(*nested blocks: k counts the premises of all enclosing unnamed contexts*)
val _ = g3 |> exec "context fixes w :: nat assumes cw: \"C w\" begin" |> exec "lemma n5 [template on \"C w\"]: \"B w\" sorry" |> clean "G3 nested"
  |> equal "G3 nested, the inner assumption" here "C w ==> B w" |> exec "end" |> exec "end" |> equal "G3 nested, on the theory" on_theory "3: [| A ?z; B ?z; C ?w |] ==> B ?w";
(*the lemma's name hint and its Rule_Cases tags are kept where a premise is put back; it is put back as the last one, so the number of consumed premises stays*)
val _ = g3 |> exec "lemma n6 [consumes 1, case_names c1, template on \"A _\"]: \"C x \<Longrightarrow> (C x \<Longrightarrow> B x) \<Longrightarrow> B x\" sorry" |> clean "G3 n6"
  |> check "G3 n6: name and tags of the put-back form" (fn st =>
       let
         val [r] = Tpl.rules_of (Context.Proof (Toplevel.context_of st));
         val th = #th r;
         val hint = if Thm.has_name_hint th then #1 (Thm.get_name_hint th) else "none";
         val _ = writeln ("      hint " ^ hint ^ ", consumes " ^ string_of_int (Rule_Cases.get_consumes th) ^ ", cases " ^
           commas (map (#1 o #1) (#1 (Rule_Cases.get th))));
       in Long_Name.base_name hint = "n6" andalso Rule_Cases.get_consumes th = 1 andalso map (#1 o #1) (#1 (Rule_Cases.get th)) = ["c1"] end);
(*the assumptions of the context stay hypotheses: an instance made in the block has none of them as a premise*)
val _ = g3 |> exec "lemma n7 [template on \"C _\"]: \"C x \<Longrightarrow> B x\" sorry" |> exec "lemma cz: \"C 7\" sorry" |> exec "template_instantiation cz"
  |> clean "G3 n7" |> expect "G3 an instance in the block" [("cz.n7", "B 7")] |> exec "end" |> expect "G3 the instance after end" [("cz.n7", "[| A ?z; B ?z |] ==> B 7")];

val _ = st0 |> label "\nG4  an assumption that is a conjunction: wrong as stored, and right with a pattern for the lemma's own premise"
  |> exec "context fixes z :: nat assumes az: \"A z \<and> B z\" begin"
  |> fails "G4 no pattern" "lemma n5 [template]: \"B x \<Longrightarrow> B x\" by assumption"
  |> passes "G4 on B _" "lemma n5 [template on \"B _\"]: \"B x \<Longrightarrow> B x\" by assumption";
val _ = st0 |> label "\nG5  in a proof inside an unnamed context that fixes the head"
  |> exec "context fixes Q :: \"nat \<Rightarrow> bool\" begin"
  |> passes "G5" "lemma True proof - have k [template]: \"Q x \<Longrightarrow> Q x\" for x by assumption show ?thesis by simp qed";
(*a wrong rule is silently no rule where the attributes are applied in no really visible context*)
val _ = writeln "\nG6  the attributes once in a context of the theory that is not really visible, then on the theory";
val thy5 = Toplevel.theory_of st0;
fun facts5 th = [((Binding.name "hdr", [Token.make_src ("template", Position.none) []]), [([th], [])])] : Attrib.fact list;
fun g6 th = \<^try>\<open>(ignore (Attrib.local_notes "" (map (fn ((b, atts), f) => ((b, map (Attrib.check_src (Proof_Context.init_global thy5)) atts), f)) (facts5 th)) (Context_Position.not_really (Proof_Context.init_global thy5)));
  ignore (Attrib.global_notes "" (map (fn ((b, atts), f) => ((b, map (Attrib.check_src (Proof_Context.init_global thy5)) atts), f)) (facts5 th)) thy5); "accepted") catch exn => "FAILS: " ^ oneline (Runtime.exn_message exn)\<close>;
val _ = st0 |> equal "G6 a wrong rule" (fn _ => g6 @{thm conjunct1}) "accepted"
  |> equal "G6 a right rule" (fn _ => g6 (Global_Theory.get_thm thy5 "ab")) "accepted";
(*what such a context is: no local theory, so it has no target*)
val _ = writeln ("      not is_body andalso not is_stmt there: " ^
  (let val c = Proof_Context.init_global thy5 in Bool.toString (not (Variable.is_body c) andalso not (Proof_Context.is_stmt c)) ^
    "; Local_Theory.level " ^ string_of_int (Local_Theory.level c) ^ "; Local_Theory.target_of: " ^
    \<^try>\<open>(ignore (Local_Theory.target_of c); "a context") catch exn => "EXN " ^ oneline (Runtime.exn_message exn)\<close> end));

(*patterns that fit no premise, a lemma without premises, a second pattern*)

val _ = st0 |> label "\nPT  the pattern"
  |> fails "PT fits no premise" "declare ab [template on \"C _\"]" |> fails "PT no premise at all" "lemma t [template]: True by simp"
  |> fails "PT a second pattern" "declare abc [template on \"A _\" on \"B _\"]"
  |> passes "PT the second premise" "declare abc [template on \"B _\"]" |> equal "PT stored" (fn _ => "ok") "ok"
  |> exec "declare abc [template on \"B y\"]" |> equal "PT trigger 2" on_theory "2: [| A ?x; B ?y |] ==> C ?x";

(*the texts for apply_templates in a list*)
val own = "The attribute \"apply_templates\" cannot be used in \"template\"; use \"template_chain\" to declare a chain rule";
val own_chain = "The attribute \"apply_templates\" cannot be used in \"template_chain\"; a chain rule does not need it";
(*the name of the outer attribute stands in both places: where lists are nested deeper, that of the attribute in whose list it stands*)
fun bang_in a = "The attribute \"template_chain!\" cannot be used in \"" ^ a ^ "\"; use [template_chain!] directly and do not put it into the [" ^ a ^ "]";
val bang = bang_in "template";
val _ = st0 |> label "\nc1  template, template_chain, template_chain!, apply_templates in a list"
  |> passes "c1 1" "declare abc [template [simp]]" |> passes "c1 2" "declare abc [template [template [simp]]]"
  |> passes "c1 3" "declare abc [template_chain! [template [simp]]]"
  |> passes "c1 3'" "declare abc [template [template_chain [simp]]]"
  |> fails_with "c1 4" bang "declare abc [template [template_chain!]]" |> fails_with "c1 5" bang "declare abc [template [simp, template_chain! [simp]]]"
  |> fails_with "c1 6" bang "declare abc [template [template [template_chain!]]]" |> fails_with "c1 7" bang "declare abc [template_chain! [template [template_chain! [simp]]]]"
  |> fails_with "c1 7'" (bang_in "template_chain") "declare abc [template_chain [template_chain!]]"
  |> fails_with "c1 7''" (bang_in "template_chain") "declare abc [template [template_chain [template_chain!]]]"
  |> fails_with "c1 8" own "declare abc [template [apply_templates]]" |> fails_with "c1 9" own "declare abc [template [template [apply_templates]]]"
  (*the text is that of the attribute in whose list it stands, not of the outermost*)
  |> fails_with "c1 9a" own_chain "declare abc [template_chain [simp, apply_templates]]" |> fails_with "c1 9b" own_chain "declare abc [template_chain! [apply_templates?]]"
  |> fails_with "c1 9c" own_chain "declare abc [template [template_chain [apply_templates]]]" |> fails_with "c1 9d" own "declare abc [template_chain [template [apply_templates]]]"
  |> fails_with "c1 10" bang "lemma (in L) k [template [template_chain!]]: \"A x \<Longrightarrow> A y \<Longrightarrow> B x\" by (rule ab)"
  |> fails_with "c1 11" bang "notepad begin note abc [template [template_chain!]]" |> fails_with "c1 12" bang "bundle bb = abc [template [template_chain!]]"
  |> fails "c1 a misspelt attribute" "declare ab [template [simpp]]"
  |> fails "c1 a list that cannot work on an instance" "declare ab [template [where x = 0]]";

(*comp [template [template [simp]]] gives hom A C (g o f) for hf then hg; on a theory the completion gives it in both orders*)
val comp = begin "E" [probe]
  |> exec "consts hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" A0 :: nat B0 :: nat C0 :: nat f0 :: \"nat \<Rightarrow> nat\" g0 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where comp: \"hom A B f \<Longrightarrow> hom B C g \<Longrightarrow> hom A C (\<lambda>x. g (f x))\" and hf: \"hom A0 B0 f0\" and hg: \"hom B0 C0 g0\"";
fun has_comp st = Bool.toString (exists (exists (fn th => Tpl.is_instance th andalso show (Toplevel.context_of st) th = "hom A0 C0 (%x. g0 (f0 x))") o #2) (facts_with "" st));
fun inst name texts st = st |> label ("\ncomp  " ^ name) |> exec "declare comp [template [template [simp]]]" |> fold exec texts |> clean ("comp " ^ name)
  |> equal ("comp " ^ name ^ ": hom A0 C0 (g0 o f0) on the theory") has_comp "true" |> fulls ".E.comp";

val _ = comp |> inst "hf, then hg" ["template_instantiation hf", "template_instantiation hg"];
val _ = comp |> inst "hg, then hf" ["template_instantiation hg", "template_instantiation hf"];
val _ = comp |> inst "one command, hf hg" ["template_instantiation hf hg"];
(*then the command again with the facts in the other order*)
val _ = comp |> inst "one command, hg hf" ["template_instantiation hg hf"] |> label "      (the command again)" |> exec "template_instantiation hg hf"
  |> equal "comp one command, hg hf, written again" has_comp "true";
(*the rule declared after both facts*)
val _ = comp |> label "\ncomp  the rule declared after both commands" |> exec "template_instantiation hf" |> exec "template_instantiation hg" |> exec "declare comp [template [template [simp]]]" |> clean "comp, the rule last"
  |> equal "comp the rule last" has_comp "true" |> passes "comp the rule last, its list acts" "lemma \"hom A0 C0 (\<lambda>x. g0 (f0 x))\" by simp" |> fulls ".E.comp";
(*after hf and hg the composite is bound E.hg.E.hf.E.comp; its short forms take hg.comp and the full name E.hg.E.comp, so
  hg's own instance of comp reads by no name*)
val _ = comp |> label "\ncomp  the names after hf and hg" |> exec "declare comp [template [template [simp]]]" |> exec "template_instantiation hf" |> exec "template_instantiation hg"
  |> check "comp the composite is bound E.hg.E.hf.E.comp" (fn st => member (op =) (map #1 (facts_with "hg.E.hf.E.comp" st)) "E.hg.E.hf.E.comp")
  |> expect "comp names" [("hg.comp", "hom A0 C0 (%x. g0 (f0 x))"), ("E.hg.E.comp", "hom A0 C0 (%x. g0 (f0 x))")] |> fulls ".E.comp";
(*in a proof the instance of comp at hf is a rule for the facts handed over after it*)
val _ = comp |> label "\ncomp  in a proof" |> exec "declare comp [template [template [simp]]]" |> exec "notepad begin" |> exec "note hf [apply_templates]" |> exec "note hg [apply_templates]"
  |> passes "comp in a proof, hf then hg" "have \"hom A0 C0 (\<lambda>x. g0 (f0 x))\" by simp";
(*in a proof the composite is made only for facts that arrive in that order; handing hg over again makes what is lacking*)
val _ = comp |> exec "declare comp [template [template [simp]]]" |> exec "notepad begin" |> exec "note hg [apply_templates]" |> exec "note hf [apply_templates]"
  |> fails "comp in a proof, hg then hf" "have \"hom A0 C0 (\<lambda>x. g0 (f0 x))\" by simp" |> exec "note hg [apply_templates]"
  |> passes "comp in a proof, hg then hf, hg again" "have \"hom A0 C0 (\<lambda>x. g0 (f0 x))\" by simp";
val _ = writeln ("\nload " ^ load ());
val _ = summary ();
