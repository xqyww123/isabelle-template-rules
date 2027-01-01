(* li1: the instance on which the attribute list of a rule is read where it is declared: that of the rule at its own trigger premise, with the assumptions
   of that premise closed; for a list inside a list the instance of the inner rule, wherever the declaration stands; and that the applications see the same. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val sl = begin "Sl" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => bool` R :: `nat => bool` U :: `nat => bool` A :: `nat => nat => bool` H :: `(nat => nat) => nat => bool` J :: `(nat => nat) => bool` c0 :: nat c1 :: nat g0 :: `nat => nat`"
  |> x "axiomatization where p0: `P c0` and q0: `Q c0` and u1: `U c1` and fam: `A i c0 ==> H g0 i` and cl: `(!!i. A i c ==> H h i) ==> P c0 ==> J h` and cl2: `U c1 ==> (!!i. A i c ==> H h i) ==> P c0 ==> J h` and r3: `P x ==> Q x ==> U c1 ==> R x` and dd: `P x ==> P x & Q x ==> Q x`"
  |> finish;
fun T () = begin "T" [sl] |> x "declare [[quick_and_dirty = true]]";
val none = "OF: no unifiers"; val on2 = "on `!!i. A i _ ==> H _ i`";

val _ = T () |> label "\n1  the trigger premise has assumptions" |> x "declare cl [template [OF p0]] " |> x ("declare cl2 [template " ^ on2 ^ " [OF u1 p0]]")
  |> no "1 its assumptions are no premises" none "declare cl [template [OF _ p0]]" |> no "1 no premise fits" none "declare cl [template [OF u1]]"
  |> cmd "fam" |> made "1" 2 |> said "1" [] |> expect "1 the instances" [("fam.cl", "J g0"), ("fam.cl2", "J g0")] |> clean "1";
(*lifted, the premise would have several unifiers with itself*)
val _ = T () |> label "\n1  a function as the parameter" |> ok "1 a function as the parameter" "lemma w' [template [simp]]: `(!!f :: nat => nat. J f ==> P (f c0)) ==> R (Suc 0)` sorry";
val _ = T () |> label "\n1  in a proof, a locale, a bundle, a statement" |> x "locale L = fixes n :: nat assumes ln: `P n`"
  |> x "lemma (in L) u [template [OF ln]]: `(!!i. A i c ==> H h i) ==> P n ==> J h` sorry" |> x "bundle b = cl [template [OF p0]]" |> x "unbundle b" |> x "interpretation i: L c0 by standard (rule p0)"
  |> cmd "fam" |> expect "1 the interpretation" [("fam.cl", "J g0"), ("fam.i.u", "J g0")]
  |> x "lemma assumes a [template [OF p0]]: `!!h c. (!!i. A i c ==> H h i) ==> P c0 ==> J h` shows True" |> x "proof -" |> x "note cl [template [OF p0]]" |> clean "1 elsewhere";
(*an assumption of a block, kept as it is stated*)
val _ = T () |> label "\n1  the assumption of a block" |> x "context fixes g assumes h: `A c0 c0 ==> (!!i. H g i)` begin" |> x "lemma u [template on `H _ _` [OF p0]]: `P c0 ==> J g` sorry" |> x "end" |> clean "1 a block";

val inner = "[template [template [OF u1]]]";
val _ = T () |> label "\n2  a list inside a list: at the theory" |> x ("declare r3 " ^ inner) |> cmd "p0" |> cmd "q0" |> said "2" []
  |> expect "2 the instances" [("p0.r3", "[| Q c0; U c1 |] ==> R c0"), ("q0.r3", "R c0")] |> no "2 no premise fits" none "declare r3 [template [template [OF q0]]]" |> clean "2";
val _ = T () |> label "\n2  a lemma, a locale, a block with a variable, a proof" |> x ("lemma r [template [template [OF u1]]]: `P x ==> Q x ==> U c1 ==> R x` sorry")
  |> x "locale L = fixes n :: nat assumes ln: `P n`" |> x "context L begin" |> x ("declare r3 " ^ inner) |> x "end" |> x "context fixes n :: nat begin" |> x ("declare r3 " ^ inner) |> x "end"
  |> x "lemma True" |> x "proof -" |> x ("note r3 " ^ inner) |> clean "2 elsewhere";
val _ = T () |> label "\n2  a block with an assumption: the inner premise is written" |> x "context fixes n :: nat assumes un: `U n` begin"
  |> x "declare r3 [template on `P _` [template on `Q _` [OF u1]]]" |> cmd "p0" |> cmd "q0" |> said "2 a block" [] |> x "end" |> clean "2 a block";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("P S", [])])]])];
val _ = T () |> label "\n2  a block of a concept" |> x "concept_block C begin" |> x "declare r3 [template [template [simp]]]" |> x "declare r3 [template [template_chain]]"
  |> x "declare dd [template [template_argument_dest]]" |> x "end" |> clean "2 a block of a concept";

(*what the attribute "see" of the list receives, at the declaration and at the command*)
val _ = writeln "\n3  the instance at the declaration against those of the applications";
val seen = Unsynchronized.ref ([]: string list);
fun sees name props st =
  let val s = distinct (op =) (rev (! seen)); val _ = seen := [] in
    writeln ("      sees: " ^ space_implode " | " s); verdict name (s = props); st end;
val st0 = begin "S3" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool`" |> x "consts Q :: `nat => bool`" |> x "consts A :: `nat => bool`" |> x "consts R :: `nat => bool`"
  |> x "lemma a0: `A 0` sorry" |> x "lemma g1: `P x ==> Q x` sorry" |> x "lemma g2: `Q x` sorry"
  |> (fn st => state_of (Toplevel.theory_of st
    |> Attrib.setup (Binding.name "see") (Scan.succeed (Thm.rule_attribute [] (fn context => fn th =>
        (Unsynchronized.change seen (cons (show (Context.proof_of context) th)); th)))) ""));
fun both name rule fact props =
  ignore (st0 |> ok (name ^ ": the declaration") rule |> sees (name ^ ": the list is read on") props
    |> cmd fact |> sees (name ^ ": at " ^ fact) props);
val _ = both "assumptions" "lemma r1 [template [see]]: `(!!x. P x ==> Q x) ==> A y ==> R y` sorry" "g1" ["A ?y ==> R ?y"];
val _ = both "a function" "lemma r2 [template [see]]: `(!!f x. Q (f x)) ==> A y ==> R y` sorry" "g2" ["A ?y ==> R ?y"];
val _ = both "OF behind assumptions" "lemma r3 [template [OF a0, see]]: `(!!x. P x ==> Q x) ==> A 0 ==> R 0` sorry" "g1" ["R 0"];
val _ = both "second premise" "lemma r4 [template on `Q _` [OF a0, see]]: `A 0 ==> (!!x. P x ==> Q x) ==> R 0` sorry" "g1" ["R 0"];
val _ = summary ();
