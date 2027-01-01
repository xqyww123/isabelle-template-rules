(* jn1_patched: together what bd2, fp1 and lf1 have apart: a rule before which the premise of a concept's block or of an unnamed context stands, or whose
   trigger premise, a concept premise, is its second one, at a fact with premises by hand; the instance found by its proposition; the tags of the cases.
   M and N are the predicates of concepts.  (jn1 is about something else, the join of two records.) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("M S", [])])]])];
(*at what concept's function on indexed facts is called*)
val calls = Unsynchronized.ref ([]: string list);
fun note_call ths ctxt = (Unsynchronized.change calls (cons (commas (map (show ctxt) ths))); ctxt);
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty]]"
  |> x "consts M :: `nat => bool` N :: `nat => bool` K :: `nat => nat => bool` L :: `nat => bool` B :: `nat => bool` W :: `nat => bool` R :: `nat => nat => bool` J :: `nat => bool` G :: `nat => bool` h :: `nat => nat` c :: nat d :: nat"
  |> axioms ["mc: `M c`", "nc: `N c`", "jc: `J c`", "jm: `J i ==> M (h i)`", "jm2: `J i ==> G i ==> M (h i)`", "jn: `J i ==> N (h i)`", "jn2: `J i ==> G i ==> N (h i)`",
       "jk: `J i ==> N j`", "jl: `J i ==> L (h i)`", "rn: `K x y ==> N x ==> W y ==> B y`", "nm: `L x ==> N x ==> M x`", "mw: `M x ==> W x`"]
  |> (fn st => state_of (Toplevel.theory_of st
    |> fold (fn c => Concept.add_predicate (Sign.full_bname (Toplevel.theory_of st) c)) ["M", "N"]
    |> Context.theory_map (Concept.add_indexed_facts 0 note_call)))
  |> clean "the constants" |> finish;
val none = "No template rule applies to the template argument\n  ";
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty]]" |> silent;
fun C () = T () |> x "concept_block C begin";
fun lemma_ n a prop = x ("lemma " ^ n ^ " [" ^ a ^ "]: `" ^ prop ^ "` sorry");
fun both name e st = st |> equal (name ^ ", here") here e |> equal (name ^ ", on the theory") on_thy e;
fun proof st = x "lemma True proof -" st;
fun qed st = x "show True .. qed" st;
fun hand a = x ("note " ^ a ^ " [apply_templates]");
fun auto a = x ("note " ^ a ^ " [apply_templates?]");
(*by the method and as a literal fact*)
fun found name prop literal st = st |> ok (name ^ ", fact") ("have " ^ prop ^ " by fact") |> ok (name ^ ", a literal fact") ("note \<open>" ^ literal ^ "\<close>");
fun numbers name ns e = equal (name ^ ", consumes") (fn st => commas (map (consumes st) ns)) e;

(*the premises of the fact stand where the premise of the block stood, in the block and after it*)
val _ = writeln "\nA   a rule declared in the block of a concept";
val stored = "[| M ?S; L ?x |] ==> R ?S ?x"; val jm_v = ("jm.v", "[| J ?i1; L ?x |] ==> R (h ?i1) ?x");
val _ = C () |> label "\nA1 the premise of the block" |> lemma_ "v" "template on `M _` [dest]" "L x ==> R S x" |> both "A1" stored
  |> proof |> hand "jm" |> gives "A1 in the block" 1 [] |> expect "A1 in the block" [jm_v] |> found "A1 in the block" "`J i ==> L x ==> R (h i) x` for i x" "J c ==> L d ==> R (h c) d" |> qed |> x "end"
  |> proof |> hand "jm" |> hand "jm2" |> hand "mc" |> gives "A1 after it" 3 [] |> expect "A1 after it" [jm_v, ("jm2.v", "[| J ?i1; G ?i1; L ?x |] ==> R (h ?i1) ?x"), ("mc.v", "L ?x ==> R c ?x")]
  |> found "A1 after it" "`J i ==> L x ==> R (h i) x` for i x" "J c ==> L d ==> R (h c) d" |> found "A1 two premises" "`J i ==> G i ==> L x ==> R (h i) x` for i x" "J c ==> G c ==> L d ==> R (h c) d"
  |> ok "A1 the list" "have `J c ==> L d ==> R (h c) d` by fast" |> qed
  |> no "A1 after the proof" "Failed" "lemma `J i ==> L x ==> R (h i) x` by fact" |> clean "A1";
val _ = C () |> label "\nA2 automatic, then by hand" |> lemma_ "v" "template on `M _`" "L x ==> R S x" |> proof |> auto "jm" |> gives "A2 automatic" 0 [] |> no "A2 not found" "Failed" "have `J c ==> L d ==> R (h c) d` by fact"
  |> hand "jm" |> gives "A2 by hand" 1 [] |> expect "A2" [jm_v] |> qed |> x "end" |> clean "A2";
val _ = C () |> label "\nA3 the lemma's own premise" |> lemma_ "v" "template on `L _`" "L x ==> R S x" |> both "A3" ("2: " ^ stored) |> x "end"
  |> proof |> hand "jl" |> gives "A3" 1 [] |> expect "A3" [("jl.v", "[| M ?S; J ?i1 |] ==> R ?S (h ?i1)")] |> clean "A3";
val _ = C () |> label "\nA4 the command" |> lemma_ "v" "template on `M _`" "L x ==> R S x" |> x "end" |> cmd "jm" |> gives "A4" 1 [] |> expect "A4" [("jm.v", "[| J ?i; L ?x |] ==> R (h ?i) ?x")] |> clean "A4";
val _ = T () |> label "\nA4 the command before the block" |> cmd "jm" |> gives "A4 no rule yet" 0 [none ^ "`J ?i ==> M (h ?i)`"] |> x "concept_block C begin" |> lemma_ "v" "template on `M _`" "L x ==> R S x" |> x "end"
  |> gives "A4 the rule later" 1 [] |> expect "A4 the rule later" [jm_v] |> clean "A4 the rule later";
(*the pattern of the inner rule gets the values of the instance and passes the premise of the fact*)
val _ = C () |> label "\nA5 a rule in the list, with a pattern" |> lemma_ "v" "template on `M _` [template on `K S x`]" "K S x ==> L x ==> B x" |> x "end" |> proof |> hand "jm" |> gives "A5" 1 []
  |> equal "A5 the two rules" here "[| M ?S; K ?S ?x; L ?x |] ==> B ?x; 2: [| J ?i; K (h ?i) ?x; L ?x |] ==> B ?x" |> clean "A5";

(*its premise in front stays the first one of the instance*)
val _ = writeln "\nB   the trigger premise is the second one";
val jn_rn = "[| K (h ?i1) ?y; J ?i1; W ?y |] ==> B ?y";
fun found_rn name = found name "`K (h i) y ==> J i ==> W y ==> B y` for i y" "K (h c) d ==> J c ==> W d ==> B d";
val _ = T () |> label "\nB1 on the theory" |> x "declare rn [template on `N _` [dest]]" |> equal "B1" on_thy "2: [| K ?x ?y; N ?x; W ?y |] ==> B ?y" |> proof |> hand "jn" |> hand "jn2" |> gives "B1" 2 []
  |> expect "B1" [("jn.rn", jn_rn), ("jn2.rn", "[| K (h ?i1) ?y; J ?i1; G ?i1; W ?y |] ==> B ?y")] |> found_rn "B1"
  |> ok "B1 the first premise takes the first fact" "{ assume k: `K (h c) d` from k jc have `W d ==> B d` by (rule jn.rn) }"
  |> no "B1 not the premise of the fact" "Failed" "{ assume k: `K (h c) d` from jc k have `W d ==> B d` by (rule jn.rn) }" |> hand "jm" |> gives "B1 no rule applies" 0 [none ^ "`J ?i ==> M (h ?i)`"] |> clean "B1";
val _ = T () |> label "\nB2 in an unnamed context" |> x "context fixes k assumes k: `L k` begin" |> lemma_ "v" "template on `N x`" "K x y ==> N x ==> R k y" |> equal "B2 in the context" here "2: [| K ?x ?y; N ?x |] ==> R k ?y"
  |> equal "B2 on the theory" on_thy "3: [| L ?k; K ?x ?y; N ?x |] ==> R ?k ?y" |> proof |> hand "jn" |> gives "B2 in the context" 1 [] |> expect "B2 in the context" [("jn.v", "[| K (h ?i1) ?y; J ?i1 |] ==> R k ?y")]
  |> found "B2 in the context" "`K (h i) y ==> J i ==> R k y` for i y" "K (h c) d ==> J c ==> R k d" |> qed |> x "end"
  |> proof |> hand "jn" |> gives "B2 after it" 1 [] |> expect "B2 after it" [("jn.v", "[| L ?k; K (h ?i1) ?y; J ?i1 |] ==> R ?k ?y")] |> clean "B2";
(*the assumption stands behind in the context, and so do the premises of the fact; on the theory in front*)
val _ = T () |> label "\nB3 the assumption of an unnamed context" |> x "context fixes k assumes k: `N k` begin" |> lemma_ "v" "template on `N _`" "K k y ==> R k y" |> equal "B3 in the context" here "2: [| K k ?y; N k |] ==> R k ?y"
  |> equal "B3 on the theory" on_thy "[| N ?k; K ?k ?y |] ==> R ?k ?y" |> proof |> hand "jk" |> gives "B3 in the context" 1 [] |> expect "B3 in the context" [("jk.v", "[| K k ?y; J ?i1 |] ==> R k ?y")]
  |> found "B3 in the context" "`K k y ==> J i ==> R k y` for i y" "K k d ==> J c ==> R k d" |> qed |> x "end"
  |> proof |> hand "jn" |> gives "B3 after it" 1 [] |> expect "B3 after it" [("jn.v", "[| J ?i1; K (h ?i1) ?y |] ==> R (h ?i1) ?y")] |> clean "B3";
val _ = T () |> label "\nB4 in a proof" |> proof |> x "note rn [template on `N _`]" |> equal "B4" here "2: [| K ?x ?y; N ?x; W ?y |] ==> B ?y" |> hand "jn" |> gives "B4" 1 [] |> expect "B4" [("jn.rn", jn_rn)] |> found_rn "B4" |> clean "B4";
val _ = T () |> label "\nB4 in a statement" |> x "lemma assumes r [template on `N _`]: `!!x y. K x y ==> N x ==> B y` and f [apply_templates]: `!!i. J i ==> N (h i)` shows True proof -" |> gives "B4 in a statement" 1 []
  |> expect "B4 in a statement" [("f.r", "[| K (h ?i1) ?y; J ?i1 |] ==> B ?y")] |> found "B4 in a statement" "`K (h i) y ==> J i ==> B y` for i y" "K (h c) d ==> J c ==> B d" |> clean "B4 in a statement";
val _ = T () |> label "\nB5 a chain rule, and a law below it" |> x "declare nm [template_chain on `N _`] mw [template]" |> equal "B5" on_thy "2: [| L ?x; N ?x |] ==> M ?x; M ?x ==> W ?x" |> proof |> hand "jn" |> gives "B5" 2 []
  |> expect "B5" [("jn.nm", "[| L (h ?i1); J ?i1 |] ==> M (h ?i1)"), ("jn.mw", "[| L (h ?i2); J ?i2 |] ==> W (h ?i2)")] |> found "B5" "`L (h i) ==> J i ==> W (h i)` for i" "L (h c) ==> J c ==> W (h c)" |> clean "B5";
(*the instance that a walk binds goes neither to concept's function nor to the automatic form*)
val _ = T () |> label "\nB6 the flag on" |> x "declare rn [template on `N _`]" |> x "declare [[auto_apply_templates]]" |> proof |> (fn st => (calls := []; silent st)) |> x "note g = jn" |> gives "B6 automatic" 0 []
  |> hand "jn" |> gives "B6 by hand" 1 [] |> equal "B6 concept's function" (fn _ => space_implode " | " (rev (! calls))) "J ?i ==> N (h ?i) | J ?i ==> N (h ?i)" |> found_rn "B6" |> clean "B6";

(*a number from the end counts the premise that comes in front; the premises of the fact are consumed where the trigger premise was*)
val _ = writeln "\nC   consumes and case_names";
val tags = "consumes - 2, case_names yes no, ";
fun two_cases facts rule rest = "from " ^ facts ^ " have True proof (cases rule: " ^ rule ^ ") case yes show ?thesis .. next case no show ?thesis .. " ^ rest ^ "qed";
val _ = C () |> label "\nC1 the premise of the block" |> lemma_ "v" (tags ^ "template on `M _`") "K S x ==> (L x ==> Q) ==> (L S ==> Q) ==> Q" |> both "C1" "[| M ?S; K ?S ?x; L ?x ==> ?Q; L ?S ==> ?Q |] ==> ?Q" |> x "end"
  |> numbers "C1 the rule" ["C.v"] "2" |> proof |> hand "mc" |> hand "jm" |> hand "jm2" |> gives "C1" 3 [] |> numbers "C1" ["mc.v", "jm.v", "jm2.v"] "1, 2, 3"
  |> expect "C1" [("mc.v", "[| K c ?x; L ?x ==> ?Q; L c ==> ?Q |] ==> ?Q"), ("jm.v", "[| J ?i1; K (h ?i1) ?x; L ?x ==> ?Q; L (h ?i1) ==> ?Q |] ==> ?Q")]
  |> x "fix a z assume j: `J a` and k: `K (h a) z`" |> ok "C1 the cases" (two_cases "j k" "jm.v" "") |> clean "C1";
val _ = T () |> label "\nC2 the assumption of an unnamed context" |> x "context fixes k assumes k: `N k` begin" |> lemma_ "v" (tags ^ "template on `N _`") "K k x ==> (L x ==> Q) ==> (L k ==> Q) ==> Q"
  |> equal "C2 in the context" here "4: [| K k ?x; L ?x ==> ?Q; L k ==> ?Q; N k |] ==> ?Q" |> equal "C2 on the theory" on_thy "[| N ?k; K ?k ?x; L ?x ==> ?Q; L ?k ==> ?Q |] ==> ?Q"
  |> proof |> hand "jk" |> gives "C2 in the context" 1 [] |> numbers "C2 in the context" ["jk.v"] "1" |> expect "C2 in the context" [("jk.v", "[| K k ?x; L ?x ==> ?Q; L k ==> ?Q; J ?i1 |] ==> ?Q")]
  |> x "{ fix z assume z: `K k z`" |> ok "C2 the cases in the context" (two_cases "z" "jk.v" "next show `J c` by (fact jc) ") |> x "}" |> qed |> x "end"
  |> proof |> hand "jn" |> gives "C2 after it" 1 [] |> numbers "C2 after it" ["jn.v"] "2" |> expect "C2 after it" [("jn.v", "[| J ?i1; K (h ?i1) ?x; L ?x ==> ?Q; L (h ?i1) ==> ?Q |] ==> ?Q")]
  |> x "fix a z assume j: `J a` and k: `K (h a) z`" |> ok "C2 the cases after it" (two_cases "j k" "jn.v" "") |> clean "C2";
val _ = T () |> label "\nC3 the second premise, consumed" |> lemma_ "v" "consumes 2, case_names yes no, template on `N _`" "K x y ==> N x ==> (L x ==> Q) ==> (L y ==> Q) ==> Q"
  |> proof |> hand "nc" |> hand "jn" |> hand "jn2" |> gives "C3" 3 [] |> numbers "C3" ["nc.v", "jn.v", "jn2.v"] "1, 2, 3"
  |> expect "C3" [("jn.v", "[| K (h ?i1) ?y; J ?i1; L (h ?i1) ==> ?Q; L ?y ==> ?Q |] ==> ?Q")] |> x "fix a z assume j: `J a` and k: `K (h a) z`" |> ok "C3 the cases" (two_cases "k j" "jn.v" "") |> clean "C3";
val _ = T () |> label "\nC4 the second premise, a case with a name" |> lemma_ "v" "consumes 1, case_names n yes, template on `N _`" "K x y ==> N x ==> (L x ==> Q) ==> Q" |> proof |> hand "jn" |> gives "C4 with a premise" 0 [none ^ "`J ?i ==> N (h ?i)`"]
  |> hand "nc" |> gives "C4 without" 1 [] |> numbers "C4 without" ["nc.v"] "1" |> expect "C4 without" [("nc.v", "[| K c ?y; L c ==> ?Q |] ==> ?Q")]
  |> ok "C4 the case that is left" "fix z assume k: `K c z` from k have True proof (cases rule: nc.v) case yes show ?thesis .. qed" |> clean "C4";
(*the note of the command raises the number by the premise that the export puts in front of the instance*)
val _ = T () |> label "\nC5 the command in an unnamed context" |> lemma_ "v" "consumes 2, case_names yes no, template on `N _`" "K x y ==> N x ==> (L x ==> Q) ==> (L y ==> Q) ==> Q" |> x "context fixes k assumes k: `L k` begin" |> x "lemma p: `J i ==> N k` sorry"
  |> cmd "p" |> gives "C5 in the context" 1 [] |> numbers "C5 in the context" ["p.v"] "2" |> expect "C5 in the context" [("p.v", "[| K k ?y; J ?i; L k ==> ?Q; L ?y ==> ?Q |] ==> ?Q")] |> x "end"
  |> numbers "C5 after it" ["p.v"] "3" |> expect "C5 after it" [("p.v", "[| L ?k; K ?k ?y; J ?i; L ?k ==> ?Q; L ?y ==> ?Q |] ==> ?Q")]
  |> proof |> x "fix a b z assume l: `L a` and k: `K a z` and j: `J b`" |> ok "C5 the cases after it" (two_cases "l k j" "p.v" "") |> clean "C5";
val _ = summary ();
