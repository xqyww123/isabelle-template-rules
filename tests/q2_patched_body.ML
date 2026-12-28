(* q2: one theorem declared with `!` under two lists that meets its own instance (TL); a list that changes the theorem (L5 to L7); two blocks with the same
   assumption inside a named locale (NB2); a fact of the theory handed over in the open block of a concept, a rule declared there, the command again (PO) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
fun given_of st =
  let val thy = Toplevel.theory_of st in
    Tpl.given (Context.Theory thy)
    |> map (oneline o Syntax.string_of_term_global thy) |> sort_strings |> commas_quote
  end;

val g = begin "G" [probe]
  |> exec "consts G :: \"nat \<Rightarrow> bool\" f1 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where grow: \"G x \<Longrightarrow> G (Suc x)\" and g0: \"G 0\" and qlaw: \"G x \<Longrightarrow> f1 x = x\"";
val _ =
  g |> label "\nTL  grow [template_chain!] and grow [template_chain! [simp]], a law, the command at G 0"
  |> exec "declare qlaw [template]" |> exec "declare grow [template_chain!]" |> exec "declare grow [template_chain! [simp]]" |> exec "template_instantiation g0"
  |> equal "TL the instances" given_of
      (*the law at G 0 and at G (Suc 0): the theorem grow is applied once below the fact, whatever its lists*)
      "\"G (Suc (Suc 0))\", \"G (Suc (Suc 0))\", \"G (Suc 0)\", \"G (Suc 0)\", \"f1 (Suc 0) = Suc 0\", \"f1 0 = 0\"";


val libc = begin "Lib" [probe]
  |> exec "consts R0 :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> bool\" a0 :: nat"
  |> exec "axiomatization where lt: \"R0 x \<Longrightarrow> W x \<and> True\" and f0: \"R0 a0\""
  |> finish;
val fa = exec "lemma fa: \"R0 a0\" by (rule f0)";
val _ = begin "TA" [libc] |> label "\nL5  in a proof: lt [template [simplified]], then lt [template]; note fa [apply_templates]" |> fa
  |> exec "declare lt [template [simplified]]" |> exec "declare lt [template]" |> exec "notepad begin" |> exec "note fa [apply_templates]" |> clean "L5"
  |> expect "L5 in a proof" [("fa.lt", "W a0"), ("fa.lt'", "W a0 & True"), ("fa.lt'1", undef)];
val _ = begin "TA" [libc] |> label "\nL6  the command first, then the two lists: the completion" |> fa |> exec "template_instantiation fa"
  |> exec "declare lt [template [simplified]]" |> exec "declare lt [template]" |> clean "L6"
  |> expect "L6 by the completion" [("fa.lt", "W a0"), ("fa.lt'", "W a0 & True"), ("fa.lt'1", undef)];
(*[intro] and not [simp] as the first list, by which `simplified` would rewrite the second instance to True*)
val _ = begin "TA" [libc] |> label "\nL7  one list [intro], a second list [simplified] in a later theory" |> fa |> exec "declare lt [template [intro]]" |> exec "template_instantiation fa" |> finish
  |> (fn ta => begin "TB" [ta]) |> exec "declare lt [template [simplified]]" |> clean "L7"
  |> expect "L7" [("fa.lt", "W a0 & True"), ("fa.lt'", "W a0"), ("TB.fa.Lib.lt'", "W a0")];

val lib = begin "Lib2" [probe]
  |> exec "consts P :: \"nat \<Rightarrow> bool\" Q :: \"nat \<Rightarrow> bool\" e :: nat"
  |> exec "axiomatization where pe: \"P e\" and r1 [template]: \"P x \<Longrightarrow> Q x\""
  |> exec "locale base = fixes n :: nat assumes h: \"P n\""
  |> finish;
val _ = begin "T1" [lib] |> label "\nNB2 two blocks with the same assumption inside the named locale base"
  |> exec "context base begin" |> exec "context fixes m :: nat assumes g: \"P m\" begin" |> exec "template_instantiation g" |> expect "NB2 block 1" [("g.r1", "Q m")] |> exec "end"
  |> exec "context fixes m :: nat assumes g: \"P m\" begin" |> exec "template_instantiation g" |> clean "NB2" |> expect "NB2 block 2" [("g.r1", "Q m")] |> exec "end"
  |> expect "NB2 in base" [("g.r1", "P ?m ==> Q ?m"), ("g.r1'", undef)];

val _ = Block.content :=
  [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])]])];
val libb = begin "Lib3" [probe]
  |> exec "consts mon :: \"nat \<Rightarrow> bool\" hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" C3 :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" e :: nat g0 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where pe: \"hom e e g0\" and law3: \"mon S \<Longrightarrow> hom A K f \<Longrightarrow> C3 S K f\""
  |> (fn st => state_of (Block.setup (Toplevel.theory_of st)))
  |> finish;
fun made name n st = (writeln ("      " ^ Tpl.stats ()); verdict (name ^ ": " ^ string_of_int n ^ " made") (! Tpl.made = n); Tpl.reset (); st);
fun simp yes name goal st =
  let val (err, _) = try_exec ("lemma \"" ^ goal ^ "\" by (simp add: ax)") st in
    writeln ("      by (simp add: ax): " ^ goal ^ (if is_none err then "   proved" else "   FAILS")); verdict name (is_none err = yes); st end;
val _ = Tpl.reset ();
val _ = begin "T1" [libb] |> label "\nPO  pe handed over in the open block of a concept; a rule declared in the block; the ways"
  |> exec "concept_block C begin" |> exec "template_instantiation pe" |> made "PO the command" 0
  (*the rule names S: without it the emulated block leaves a premise `mon ?S` whose variable nothing gives a value; its instance at pe holds for every ?S*)
  |> exec "lemma lz [template on \"hom _ _ _\" [simp]]: \"hom A K f \<Longrightarrow> C3 S K f\" by (rule law3[OF ax])" |> clean "PO" |> made "PO the completion" 1
  |> simp false "PO [simp] does not act before end" "C3 S e g0"
  |> passes "PO way 2: the fact handed over in a proof" "lemma \"C3 S e g0\" using pe [apply_templates] ax by simp"
  |> (fn st => (Tpl.reset (); st))
  |> exec "template_instantiation pe" |> made "PO way 3: the command again makes it, without a name" 1 |> simp true "PO way 3: its list acts" "C3 S e g0"
  |> exec "template_instantiation pe" |> made "PO the command once more" 0
  |> exec "end" |> clean "PO end" |> expect_names "PO one name" "pe.T1" ["T1.C.pe.T1.C.lz"];
val _ = writeln ("\nload " ^ load ());
val _ = summary ();
