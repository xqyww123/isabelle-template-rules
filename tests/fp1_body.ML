(* fp1: a template argument with a premise.  By hand the instance has the premises of the argument where the trigger premise stood (P);
   the automatic form passes it over, and the form by hand makes it afterwards (A); a trigger premise with assumptions that do not
   close them, and a trigger premise that is a case with a name (H); consumes, the major premise (L); an instance of a chain rule that has a premise (W);
   the command on a theory and a rule declared later (T).  What is said: rs4 *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat set => nat set => (nat => nat) => bool` img :: `nat set => nat set => (nat => nat) => bool` DS :: `nat set => (nat => nat set) => nat set` ds :: `nat set => (nat => nat => nat) => nat => nat` ij :: `(nat => nat) => bool` tw :: `(nat => nat) => nat => nat` ev :: `nat => bool` q :: `nat => bool`"
  |> x "consts A :: `nat set` B :: `nat set` J :: `nat set` g :: `nat => nat` Gf :: `nat => nat set` ff :: `nat => nat => nat` S :: `(nat => nat) set`"
  |> axioms ["hom_img: `hom A' B' f' ==> img A' B' f'`", "hom_mem: `x : A' ==> hom A' B' f' ==> f' x : B'`",
       "hom_ds: `(!!i. i : I ==> hom (G i) K (f i)) ==> hom (DS I G) K (ds I f)`",
       "hom_inj: `hom A' B' f' ==> B' ~= {} ==> ij f'`", "inj_eq: `ij f' ==> (f' x = f' y) = (x = y)`",
       "hom_d: `hom A' B' f' ==> x : A' ==> f' x : B'`",
       "hom_le: `hom A' B' f' ==> x <= y ==> f' x <= f' y`", "le_hom: `x <= y ==> hom A' B' f' ==> f' x <= f' y`",
       "hom_iff: `hom A' B' f' ==> (f' x : B') = (x : A')`", "hom_tw: `hom A' B' f' ==> hom A' B' (tw f')`",
       "hom_tw1: `hom A' B' f' ==> A' ~= {} ==> hom A' B' (tw f')`"]
  |> x "lemma hom_cs [consumes 2, case_names yes no]: `hom A' B' f' ==> x : A' ==> (ev (f' x) ==> R) ==> (~ ev (f' x) ==> R) ==> R` by blast"
  |> x "lemma hom_cf [consumes 2, case_names yes no]: `x : A' ==> hom A' B' f' ==> (ev (f' x) ==> R) ==> (~ ev (f' x) ==> R) ==> R` by blast"
  |> x "lemma hom_ct [case_names yes]: `(ev (f' 0) | ~ ev (f' 0) ==> R) ==> hom A' B' f' ==> R` by blast"
  |> x "lemma hom_cn [case_names hom yes]: `hom A' B' f' ==> (ev (f' 0) | ~ ev (f' 0) ==> R) ==> R` by blast"
  |> axioms ["fam: `i : J ==> hom (Gf i) B (ff i)`", "fam2: `i : J ==> q i ==> hom (Gf i) B (ff i)`",
       "mem: `h : S ==> hom A B h`", "cond: `0 < n ==> hom {n} B g`", "plain: `hom A B g`", "own: `hom A B g ==> hom A B g`"]
  |> clean "the constants" |> finish;
val none = "No template rule applies to the template argument\n  ";
fun T rules = begin "T" [st0] |> fold (fn r => x ("declare " ^ r)) rules |> silent;
fun proof st = x "lemma True proof -" st;
fun hand a = x ("note " ^ a ^ " [apply_templates]");
fun auto a = x ("note " ^ a ^ " [apply_templates?]");
val img = ["hom_img [template]"];

(*the premises of the argument stand where the trigger premise stood, as with OF*)
val _ = writeln "\nP   by hand";
val _ = T img |> proof |> label "\nP1 one premise" |> hand "fam" |> gives "P1" 1 [] |> expect "P1" [("fam.hom_img", "?i1 : J ==> img (Gf ?i1) B (ff ?i1)")]
  |> hand "fam" |> gives "P1 again" 0 [] |> clean "P1";
val _ = T img |> proof |> label "\nP2 two premises" |> hand "fam2" |> gives "P2" 1 [] |> expect "P2" [("fam2.hom_img", "[| ?i1 : J; q ?i1 |] ==> img (Gf ?i1) B (ff ?i1)")] |> clean "P2";
val _ = T ["hom_mem [template on `hom _ _ _`]"] |> proof |> label "\nP3 the trigger premise is the second" |> hand "fam" |> gives "P3" 1 []
  |> expect "P3" [("fam.hom_mem", "[| ?x : Gf ?i1; ?i1 : J |] ==> ff ?i1 ?x : B")] |> clean "P3";
(*by hand there is no R3*)
val _ = T img |> proof |> label "\nP5 the members of a set" |> hand "mem" |> gives "P5" 1 [] |> expect "P5" [("mem.hom_img", "?f' : S ==> img A B ?f'")] |> clean "P5";
val _ = T img |> proof |> label "\nP6 its own conclusion" |> hand "own" |> gives "P6" 1 [] |> expect "P6" [("own.hom_img", "hom A B g ==> img A B g")] |> clean "P6";

(*the automatic form makes no instance that keeps a premise of the argument and says nothing; the form by hand makes it afterwards*)
val _ = writeln "\nA   automatic";
val _ = T ["hom_ds [template]", "hom_img [template]"] |> proof |> label "\nA1 closed at one rule, passed over at the other, then by hand"
  |> auto "fam" |> gives "A1 automatic" 1 [] |> expect "A1 automatic" [("fam.hom_ds", "hom (DS J Gf) B (ds J ff)"), ("fam.hom_img", undef)]
  |> auto "fam" |> gives "A1 automatic again" 0 [] |> hand "fam" |> gives "A1 by hand" 1 [] |> expect "A1 by hand" [("fam.hom_img", "?i1 : J ==> img (Gf ?i1) B (ff ?i1)")]
  |> auto "fam" |> gives "A1 automatic after it" 0 [] |> clean "A1";
val _ = T img |> proof |> label "\nA2 a condition without a variable of the conclusion; members of a set" |> auto "cond" |> auto "mem" |> auto "own" |> gives "A2" 0 [] |> clean "A2";

(*not made: a premise left under the parameter of a trigger premise; premises in the place of a case with a name*)
val _ = writeln "\nH   not made";
val _ = T ["hom_ds [template]"] |> proof |> label "\nH1 a premise that the assumption of the trigger premise does not close" |> hand "fam2"
  |> gives "H1" 0 [none ^ "`[| ?i : J; q ?i |] ==> hom (Gf ?i) B (ff ?i)`"] |> auto "fam2" |> gives "H1 automatic" 0 [] |> clean "H1";
val _ = T ["hom_cn [template]"] |> proof |> label "\nH2 the trigger premise is a case with a name" |> hand "fam"
  |> gives "H2 with a premise" 0 [none ^ "`?i : J ==> hom (Gf ?i) B (ff ?i)`"] |> hand "plain" |> gives "H2 without" 1 []
  |> expect "H2 without" [("plain.hom_cn", "(ev (g 0) | ~ ev (g 0) ==> ?R) ==> ?R")] |> clean "H2";
(*behind the cases with names it is none*)
val _ = T ["hom_ct [template on `hom _ _ _`]"] |> proof |> label "\nH3 the trigger premise behind the cases with names" |> hand "fam" |> gives "H3" 1 []
  |> expect "H3" [("fam.hom_ct", "[| ev (ff ?i1 0) | ~ ev (ff ?i1 0) ==> ?R; ?i1 : J |] ==> ?R")]
  |> ok "H3 the case keeps its name" "fix k assume `k : J` have True proof (cases rule: fam.hom_ct [of k]) case yes show ?thesis .. next show `k : J` by fact qed"
  |> clean "H3";

(*the premises of the argument are consumed where the trigger premise was*)
val _ = writeln "\nL   consumes";
val _ = T ["hom_cs [template]"] |> proof |> label "\nL1 consumes" |> hand "plain" |> hand "fam" |> hand "fam2" |> gives "L1" 3 []
  |> expect "L1" [("plain.hom_cs", "[| ?x : A; ev (g ?x) ==> ?R; ~ ev (g ?x) ==> ?R |] ==> ?R"),
       ("fam.hom_cs", "[| ?i1 : J; ?x : Gf ?i1; ev (ff ?i1 ?x) ==> ?R; ~ ev (ff ?i1 ?x) ==> ?R |] ==> ?R"),
       ("fam2.hom_cs", "[| ?i1 : J; q ?i1; ?x : Gf ?i1; ev (ff ?i1 ?x) ==> ?R;    ~ ev (ff ?i1 ?x) ==> ?R |] ==> ?R")]
  |> equal "L1 consumes" (fn st => commas (map (consumes st) ["plain.hom_cs", "fam.hom_cs", "fam2.hom_cs"])) "1, 2, 3"
  (*the cases keep their names*)
  |> x "fix k a assume k: `k : J` and a: `a : Gf k`" |> ok "L1 the cases" "from k a have True proof (cases rule: fam.hom_cs) case yes show ?thesis .. next case no show ?thesis .. qed"
  |> clean "L1";

(*the form that the attribute forward_format of concept gives a rule: the premises that the user's facts prove, the trigger premise, the cases.  The premises
  of the argument are consumed behind the rule's own*)
val _ = T ["hom_cf [template on `hom _ _ _`]"] |> proof |> label "\nL3 the trigger premise behind the major premise" |> hand "plain" |> hand "fam" |> hand "fam2" |> gives "L3" 3 []
  |> expect "L3" [("plain.hom_cf", "[| ?x : A; ev (g ?x) ==> ?R; ~ ev (g ?x) ==> ?R |] ==> ?R"),
       ("fam.hom_cf", "[| ?x : Gf ?i1; ?i1 : J; ev (ff ?i1 ?x) ==> ?R; ~ ev (ff ?i1 ?x) ==> ?R |] ==> ?R"),
       ("fam2.hom_cf", "[| ?x : Gf ?i1; ?i1 : J; q ?i1; ev (ff ?i1 ?x) ==> ?R;    ~ ev (ff ?i1 ?x) ==> ?R |] ==> ?R")]
  |> equal "L3 consumes" (fn st => commas (map (consumes st) ["plain.hom_cf", "fam.hom_cf", "fam2.hom_cf"])) "1, 2, 3"
  |> x "fix k a assume k: `k : J` and a: `a : Gf k`"
  |> ok "L3 the cases" "from a k have True proof (cases rule: fam.hom_cf) case yes show ?thesis .. next case no show ?thesis .. qed"
  |> clean "L3";

(*the list is applied to the instance as it is: an attribute reads the first premise of the argument where it read the trigger premise's
  place.  With the trigger premise behind the major premise, the major premise stays*)
val _ = T ["hom_d [template [dest]]", "hom_mem [template on `hom _ _ _` [dest]]", "hom_iff [template [iff]]"] |> proof |> label "\nL2 dest, iff" |> hand "fam" |> gives "L2" 3 []
  |> expect "L2" [("fam.hom_d", "[| ?i1 : J; ?x : Gf ?i1 |] ==> ff ?i1 ?x : B"), ("fam.hom_mem", "[| ?x : Gf ?i1; ?i1 : J |] ==> ff ?i1 ?x : B"),
       ("fam.hom_iff", "?i1 : J ==> (ff ?i1 ?x : B) = (?x : Gf ?i1)")]
  |> x "fix k a assume k: `k : J` and a: `a : Gf k`"
  |> ok "L2 dest with the major premise kept" "from a k have `ff k a : B` by (elim fam.hom_mem [elim_format]) simp"
  |> ok "L2 the major premise by drule" "have `b : Gf k ==> k : J ==> ff k b : B` for b by (drule fam.hom_mem)"
  |> ok "L2 the simp half of iff" "from k have `ff k b : B ==> b : Gf k` for b by simp" |> clean "L2";
(*OF does not fit the premise of the argument: a warning, no instance*)
val _ = T ["hom_le [template [OF le0]]", "le_hom [template on `hom _ _ _` [OF le0]]"] |> proof |> label "\nL4 OF" |> hand "fam" |> made "L4" 1 |> silent
  |> expect "L4" [("fam.hom_le", undef), ("fam.le_hom", "?i1 : J ==> ff ?i1 0 <= ff ?i1 ?y")] |> clean "L4";
(*an instance of a chain rule that has a premise is an argument with a premise*)
val _ = writeln "\nW   a chain rule";
val chain = ["hom_inj [template_chain!]", "inj_eq [template [simp]]"];
val _ = T chain |> proof |> label "\nW1 the rule's own premise" |> auto "plain" |> gives "W1 automatic" 1 []
  |> expect "W1 automatic" [("plain.hom_inj", "B ~= {} ==> ij g"), ("plain.inj_eq", undef)]
  |> hand "plain" |> gives "W1 by hand" 1 [] |> expect "W1 by hand" [("plain.inj_eq", "B ~= {} ==> (g ?x = g ?y) = (?x = ?y)")]
  |> ok "W1 the law is a simp rule" "have `B ~= {} ==> g a = g b ==> a = b` for a b by simp" |> clean "W1";
val _ = T chain |> proof |> label "\nW2 at a family" |> hand "fam" |> gives "W2" 2 []
  |> expect "W2" [("fam.hom_inj", "[| ?i1 : J; B ~= {} |] ==> ij (ff ?i1)"), ("fam.inj_eq", "[| ?i2 : J; B ~= {} |] ==> (ff ?i2 ?x = ff ?i2 ?y) = (?x = ?y)")] |> clean "W2";

(*a loop of a chain rule through an argument with a premise is not cut after a round: it goes up to the limit*)
val _ = T ["hom_tw [template_chain]"] |> proof |> label "\nW3 a loop" |> x "note [[forward_app_limit = 6]]" |> hand "plain" |> made "W3 without a premise: one round" 1 |> silent
  |> hand "fam" |> made "W3 with a premise: up to the limit" 6 |> silent |> clean "W3";
(*nor is one through a rule that keeps a premise of its own, also at a fact without a premise*)
val own_premise = T ["hom_tw1 [template_chain]"] |> x "declare [[forward_app_limit = 6]]" |> silent;
val _ = own_premise |> proof |> label "\nW4 a loop, the rule with a premise of its own" |> auto "plain" |> made "W4 automatic" 1 |> silent
  |> hand "plain" |> made "W4 by hand: up to the limit" 5 |> silent |> clean "W4";
val _ = own_premise |> label "\nW4 the command" |> cmd "plain" |> gives "W4 the command" 1 [] |> clean "W4 the command";
val _ = own_premise |> label "\nW4 the command, saturated" |> no "W4 the command, saturated" "Failed to saturate" "template_instantiation (saturated 6) plain";

(*the command is by hand; a rule declared later on the theory meets the fact in that form*)
val _ = writeln "\nT   on a theory";
val _ = T img |> label "\nT1 the command" |> cmd "fam" |> gives "T1" 1 [] |> expect "T1" [("fam.hom_img", "?i : J ==> img (Gf ?i) B (ff ?i)")]
  |> x "declare hom_inj [template_chain!]" |> gives "T1 a rule declared later" 1 [] |> expect "T1 a rule declared later" [("fam.hom_inj", "[| ?i1 : J; B ~= {} |] ==> ij (ff ?i1)")]
  |> x "declare inj_eq [template [simp]]" |> gives "T1 a law below it" 1 [] |> expect "T1 a law below it" [("fam.inj_eq", "[| ?i2 : J; B ~= {} |] ==> (ff ?i2 ?x = ff ?i2 ?y) = (?x = ?y)")]
  |> clean "T1";

(*two theories merged, the fact handed over in one and the rule declared in the other*)
val tha = begin "A" [st0] |> silent |> cmd "fam" |> gives "T2 the command without a rule" 0 [none ^ "`?i : J ==> hom (Gf ?i) B (ff ?i)`"] |> finish;
val thb = begin "B" [st0] |> x "declare hom_img [template]" |> finish;
val _ = begin "C" [tha, thb] |> label "\nT2 a merge" |> expect "T2 a merge" [("fam.hom_img", "?i1 : J ==> img (Gf ?i1) B (ff ?i1)")] |> clean "T2";
val _ = summary ();
