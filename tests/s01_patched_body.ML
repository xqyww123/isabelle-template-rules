(* s01: the lasting record: a hand-over in a header, in a context with `notes`, below an interpretation in a block or a proof, below a sublocale and
   at the axiom of a concept's block, and what the command makes there and after `end` *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` D :: `nat => bool` c :: nat d :: nat e :: nat"
  |> x "axiomatization where k: `P c` and k2: `P d` and k3: `P e` and ra: `P x ==> Q x` and rb: `Q x ==> U x` and rd: `P x ==> D x`"
  |> x "locale L = fixes n :: nat assumes h: `P n`"
  |> finish;
fun T () = begin "T" [base] |> x "declare ra [template_chain! [simp]] rb [template [simp]]" |> zero;

(*with and without a hand-over of h in the header the command gives the theory h.ra: P ?n ==> Q ?n; in the block it makes the instances of the header's
  hand-over a second time*)
fun hdr att n = T () |> label ("\nH  context fixes n assumes h" ^ att ^ ", the command at h, end")
  |> x ("context fixes n :: nat assumes h" ^ att ^ ": `P n` begin") |> made ("H" ^ att ^ " the header") n
  |> cmd "h" |> made ("H" ^ att ^ " the command") 2 |> expect ("H" ^ att ^ " in the block") [("h.ra", "Q n"), ("h.rb", "U n")]
  |> x "end" |> clean ("H" ^ att)
  |> expect ("H" ^ att ^ " after end") [("h.ra", "P ?n ==> Q ?n"), ("h.rb", "P ?n ==> U ?n")]
  |> expect_names ("H" ^ att ^ " full names") "T.h." ["T.h.Base.ra", "T.h.Base.rb"];
val _ = hdr "" 0; val _ = hdr " [apply_templates?]" 2; val _ = hdr " [apply_templates]" 2;

(*walks in a proof read the context's record: after the header's hand-over a hand-over in a proof of the block makes nothing*)
val _ = T () |> label "\nHP  the header hands h over, then a proof in the block" |> x "context fixes n :: nat assumes h [apply_templates?]: `P n` begin" |> zero
  |> x "lemma True" |> x "proof -" |> x "note h [apply_templates]" |> made "HP the proof" 0;

(*after `end` the command written again makes nothing, and later rules complete the fact*)
val _ = T () |> label "\na  context notes k [apply_templates] = k begin, the command at k, end"
  |> x "context notes k [apply_templates] = k begin" |> made "a the header" 2 |> cmd "k" |> made "a the command in the block" 2 |> x "end"
  |> clean "a" |> expect "a after end" [("k.ra", "Q c"), ("k.rb", "U c")]
  |> cmd "k" |> made "a the command again" 0 |> x "declare rd [template [simp]]" |> made "a a rule declared later completes" 1 |> expect "a the later rule" [("k.rd", "D c")]
  |> ok "a simp has them" "lemma `Q c & U c & D c` by simp";
val _ = T () |> label "\na'  the same without the command in the block"
  |> x "context notes k [apply_templates] = k begin" |> x "end" |> zero |> expect "a' nothing on the theory" [("k.ra", undef)]
  |> cmd "k" |> made "a' the command on the theory" 2 |> expect "a' the command's" [("k.ra", "Q c"), ("k.rb", "U c")];

(*below the interpretation the command makes nothing in the block; after `end` it makes the instances on the theory*)
val _ = T () |> label "\nb  template_instantiation (in L) k2; a block-only interpretation of L; the command at k2"
  |> cmd "(in L) k2" |> zero |> x "context begin" |> x "interpretation i: L e by standard (rule k3)" |> expect "b in the block" [("i.k2.ra", "Q d")]
  |> zero |> cmd "k2" |> made "b the command in the block" 0 |> x "end" |> expect "b after end" [("k2.ra", undef), ("i.k2.ra", undef)]
  |> cmd "k2" |> made "b the command after end" 2 |> clean "b" |> expect "b its instances" [("k2.ra", "Q d"), ("k2.rb", "U d")];
(*the theory gets what this command's walk itself settled, and nothing else: of two rules only the new one is met there, and the other is made by the command after `end`.
  In the block and on the theory the new instance is named under the fact handed over, k2*)
val _ = T () |> label "\nb'  the same with a rule that the locale's record does not have"
  |> cmd "(in L) k2" |> x "declare rd [template]" |> x "context begin" |> x "interpretation i: L e by standard (rule k3)" |> zero
  |> cmd "k2" |> made "b' the command in the block" 1 |> expect "b' in the block" [("k2.rd", "D d"), ("i.k2.ra", "Q d"), ("i.k2.rd", undef)] |> x "end"
  |> (fn st => (List.app (fn n => writeln ("      after end " ^ n ^ " reads " ^ reads st n)) ["i.k2", "i.k2.rd", "k2.rd"]; st))
  |> expect "b' after end: what the block's command made, alone" [("k2.rd", "D d"), ("k2.ra", undef), ("i.k2.rd", undef)] |> expect_names "b' full names after end" "k2.Base.rd" ["T.k2.Base.rd"]
  |> cmd "k2" |> made "b' the command after end" 2 |> clean "b'" |> expect "b' the names of the command after end" [("k2.ra", "Q d"), ("k2.rb", "U d")];
(*the same in a proof that interprets L: a rule declared later is named under the fact as the proof reads it*)
val _ = T () |> label "\nb''  in a proof: interpret j: L e, a rule declared in the proof, note k2 [apply_templates]"
  |> cmd "(in L) k2" |> x "notepad begin" |> x "interpret j: L e by standard (rule k3)" |> zero |> x "note k2 [apply_templates]" |> made "b'' met through the interpretation" 0
  |> x "note rd [template]" |> x "note k2 [apply_templates]" |> made "b'' the later rule" 1 |> expect "b'' the names in the proof" [("k2.rd", "D d"), ("j.k2.ra", "Q d"), ("j.k2.rd", undef), ("k2.ra", undef)];
(*the second theorem of a fact of the locale, whose name is g_2: the fact is asked for by its name*)
val _ = T () |> label "\nb4  the second theorem of a fact of the locale below a sublocale with a prefix"
  |> x "locale L2 = fixes n :: nat assumes g: `U n` `P n`" |> cmd "(in L2) g" |> x "locale M2 = fixes n :: nat assumes gm: `U n` `P n`" |> x "sublocale M2 < s: L2 n by standard (rule gm)+"
  |> x "declare rd [template]" |> x "context M2 begin" |> expect "b4 the sublocale's" [("s.g_2.ra", "Q n")] |> zero |> cmd "s.g" |> made "b4 the later rule" 1 |> expect "b4 named under s.g_2" [("s.g_2.rd", "D n"), ("g_2.rd", undef)];
(*a fact of the locale keeps the name that the morphism gives: below sublocale M < s: L with the parameter unchanged the fact is s.h*)
val _ = T () |> label "\nb3  a fact of the locale below a sublocale with a prefix, the parameter unchanged"
  |> cmd "(in L) h" |> x "locale M = fixes n :: nat assumes hm: `P n`" |> x "sublocale M < s: L n by standard (rule hm)" |> x "declare rd [template]" |> x "context M begin" |> expect "b3 the sublocale's" [("s.h.ra", "Q n")]
  |> zero |> cmd "s.h" |> made "b3 the later rule" 1 |> expect "b3 named under s.h" [("s.h.rd", "D n"), ("h.rd", undef)];

(*inside a named locale: the command in the inner block after the header's hand-over, then in the locale*)
val _ = T () |> label "\nl  context L begin, context notes h [apply_templates] = h begin, the command at h, end, end"
  |> x "context L begin" |> x "context notes h [apply_templates] = h begin" |> zero |> cmd "h" |> made "l the command in the inner block" 2 |> x "end" |> cmd "h" |> made "l the command in L" 0
  |> expect "l in L" [("h.ra", "Q n")] |> x "end" |> clean "l" |> expect "l outside" [("L.h.ra", "L ?n ==> Q ?n")];

(*the block of a concept, emulated: its axiom is handed over at each opening.  After the command at the axiom a later opening does not make ax.u again, since the
  stored C.ax.u serves*)
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])]])];
val clib = begin "CLib" [probe]
  |> x "consts mon :: `nat => bool` U :: `nat => bool` W :: `nat => bool`"
  |> x "axiomatization where u: `mon S ==> U S` and w: `mon S ==> W S`"
  |> (fn st => state_of (Block.setup (Toplevel.theory_of st))) |> finish;
val _ = Block.hand_axiom := true;
val cs = begin "TC" [clib] |> x "declare u [template on `mon _` [simp]]" |> label "\nC  the block of a concept, its axiom handed over at each opening"
  |> x "concept_block C begin" |> expect "C the opening" [("ax.u", "U S")] |> zero |> cmd "ax" |> made "C the command at the axiom" 1 |> x "end" |> clean "C"
  |> expect "C stored" [("C.ax.u", "mon ?S ==> U ?S")] |> zero |> x "concept_block C begin" |> made "C the next opening" 0 |> x "end";
val _ = cs |> label "   a rule declared later: the completion opens the block, whose axiom is handed over at that opening too"
  |> x "declare w [template on `mon _`]" |> clean "C late" |> expect "C the completion makes it" [("C.ax.w", "mon ?S ==> W ?S")];
val _ = Block.hand_axiom := false;
val _ = summary ();
