(* g2: the declaration of a dest rule: the errors (E), the warning for the template rules that it disables (W), "del" and declaring again (R);
   the test that a trigger premise is atomic (A) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` Q :: `nat => bool` C1 :: `nat => bool` R :: `nat => nat => bool` c0 :: nat g :: `nat => nat` S0 :: `nat set` T0 :: `nat set` sub :: `nat set => nat set => bool` hom :: `nat => nat => nat => bool` grp :: `nat => bool` mem :: `nat => nat => bool` prd :: `nat => nat => nat`"
  |> x "axiomatization where rnd: `R c0 y ==> R y c0` and rr: `R x y ==> R y x` and int1: `x : X Int Y ==> sub X Z ==> x : Z` and int2: `x : X Int Y ==> sub Y Z ==> x : Z` and int3: `(!!x. x : X ==> x : Y Int Z) ==> sub X Y` and plain: `x : X ==> sub X Z ==> x : Z` and st: `c0 : S0 Int T0` and sz: `sub S0 X`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
val defaults = [@{thm conjunct1}, @{thm conjunct2}, @{thm spec}, @{thm mp}, @{thm bspec}];
fun table_of context = commas (map (show (Context.proof_of context)) (filter_out (member Thm.eq_thm_prop defaults) (Template_Rules.dest_rules_of context)));
fun table st = table_of (Context.Theory (Toplevel.theory_of st)); fun table_here st = table_of (Context.Proof (Toplevel.context_of st));
fun refused name msg text st = st |> no name msg text |> equal (name ^ ": nothing is registered") table "";
val d = " [template_argument_dest]";

(*a theorem without a premise is no dest rule: an error*)
val _ = T () |> label "\nE1  no premise" |> refused "E1" "The template dest rule   \"?t = ?t\" has no premise" ("declare refl" ^ d);
(*a rule that opens a part of its own result: an error at once and at any limit*)
val _ = T () |> label "\nE2  a rule that goes round" |> refused "E2 sym"
    "The template dest rule   \"?s = ?t ==> ?t = ?s\" is not registered: it opens its own result, so taking a fact apart with it does not end" ("declare sym" ^ d)
  |> refused "E2 the first premise a variable" "is not registered" ("declare conjI" ^ d)
  |> ok "E2 it goes round on an instance alone: registered" ("declare rnd" ^ d) |> ok "E2 its instance in a fact" "lemma r: `R c0 (g c0)` sorry";
val _ = T () |> label "\nE2'  one step" |> x "declare [[template_argument_dest_limit = 1]]" |> refused "E2' the same error" "is not registered: it opens its own result, so taking a fact apart with it does not end" ("declare sym" ^ d);
(*two rules that go round together: with the first in the table the second is an error*)
val _ = T () |> label "\nE3  two rules of one theory" |> x "lemma qc: `Q x ==> C1 x` sorry" |> x "lemma cq: `C1 x ==> Q x` sorry" |> ok "E3 the first" ("declare qc" ^ d) |> no "E3 the second" "is not registered" ("declare cq" ^ d) |> equal "E3 the table" table "Q ?x ==> C1 ?x";

(*the checks are made a second time on the theorem as Isabelle exports it to the target: a rule that is right in the block and wrong as exported is an error at its command; in a
  locale the variable stays fixed*)
val bad = "lemma l [template_argument_dest]: `R c y ==> R y c` sorry";
val _ = T () |> label "\nE4  right in the block, wrong as exported" |> x "context fixes c :: nat begin" |> no "E4" "is not registered" bad |> equal "E4 nothing in the block" table_here "" |> out |> equal "E4 nothing on the theory" table "";
val _ = T () |> label "\nE4'  the same in a locale" |> x "locale lc = fixes c :: nat" |> ok "E4'" ("lemma (in lc) l [template_argument_dest]: `R c y ==> R y c` sorry") |> x "context lc begin" |> equal "E4' the locale's table" table_here "R c ?y ==> R ?y c" |> out
  |> x "interpretation i: lc c0 ." |> clean "E4'" |> equal "E4' the theory's, by the interpretation" table "R c0 ?y ==> R ?y c0";
(*at an activation of a locale's facts and in a bundle nothing is said: a wrong rule is not registered in that context*)
val _ = T () |> label "\nE5  wrong at an interpretation" |> x "locale lf = fixes f :: `nat => nat` assumes q: `Q (f 0)`" |> ok "E5 in the locale" "lemma (in lf) l [template_argument_dest]: `Q (f x) ==> Q x` sorry" |> x "lemma q0: `Q 0` sorry"
  |> ok "E5 the interpretation passes" "interpretation i: lf `%x. x` by standard (rule q0)" |> equal "E5 silently no rule" table "" |> equal "E5 the fact exists" (fn st => reads st "i.l") "Q ?x ==> Q ?x";
val _ = T () |> label "\nE6  a bundle" |> ok "E6 its definition" ("bundle bn = sym" ^ d) |> x "lemma True including bn proof -" |> equal "E6 included: silently no rule" table_here "" |> x "show True .. qed" |> ok "E6 on the theory" "unbundle bn" |> equal "E6 on the theory: silently no rule" table "";

(*the export would put the assumption of the block in front of the rule*)
val _ = T () |> label "\nE7  a block with an assumption" |> x "context fixes G assumes g: `grp G` begin"
  |> refused "E7" "The template dest rule   \"mem ?x (prd G ?H) ==> mem ?x G\" cannot be declared in a context with assumptions: outside the context its first premise would be   \"grp G\" Declare it in the theory or in a locale, or with \"notes\" in the header of the context"
    "lemma mem_prd1 [template_argument_dest]: `mem x (prd G H) ==> mem x G` sorry"
  (*level 0 of a local theory, a proof: the theorem as it stands; the assumptions of a block are no question there*)
  |> x "lemma True proof -" |> ok "E7 in a proof of the block" "note IntD1 [template_argument_dest]" |> equal "E7 the proof's table" table_here "?c : ?A Int ?B ==> ?c : ?A" |> x "show True .. qed" |> equal "E7 after the proof" table_here "";

(*with G fixed it ends; as exported it opens its own result, and doubles the fact at each step*)
val dbl = "l [template_argument_dest]: `mem x G ==> mem x (prd G G) & grp G` sorry";
val _ = T () |> label "\nE8  a rule that doubles where its variable is not fixed" |> x "context fixes G :: nat begin" |> no "E8 in a block that fixes G" "The template dest rule   \"mem ?x ?G ==> mem ?x (prd ?G ?G) & grp ?G\" is not registered: it opens its own result, so taking a fact apart with it does not end" ("lemma " ^ dbl) |> out |> equal "E8 nothing is registered" table ""
  |> x "locale lg = fixes G :: nat" |> ok "E8 in a locale, where G stays fixed" ("lemma (in lg) " ^ dbl);

(*a warning, not an error, given in a really visible proof context only; one rule with a name stands in the line*)
val _ = T () |> label "\nW1  one template rule" |> x "declare int1 [template] plain [template]" |> zero |> ok "W1 no error" ("declare IntD1" ^ d)
  |> said "W1 once, the singular" ["The template dest rule   \"?c : ?A Int ?B ==> ?c : ?A\" opens the trigger premise of the template rule \"int1\" and disables it in every context that has the dest rule"]
  |> equal "W1 it is registered" table "?c : ?A Int ?B ==> ?c : ?A";
(*a trigger premise with parameters: its conclusion is read; ?x : ?A stays atomic*)
val _ = T () |> label "\nW2  several, one with a parameter, one not opened, one without a name" |> x "declare int1 [template] int2 [template] int3 [template] plain [template] int1[of _ _ _ S0, template]" |> zero |> ok "W2 no error" ("declare IntD2" ^ d)
  |> said "W2 once, the plural" ["The template dest rule   \"?c : ?A Int ?B ==> ?c : ?B\" opens the trigger premises of the template rules   \"int1\"   \"int2\"   \"int3\"   \"[| ?x : ?X Int ?Y; sub ?X S0 |] ==> ?x : S0\" and disables them in every context that has the dest rule"];
val _ = T () |> label "\nW3  silent elsewhere" |> x "declare int1 [template]" |> x "locale li = fixes X :: `nat set`" |> x "lemma (in li) l [template_argument_dest]: `x : X Int Y ==> x : Y` sorry" |> zero |> x "interpretation i: li S0 ." |> said "W3 an interpretation" [] |> zero
  |> x "bundle b1 = IntD1 [template_argument_dest]" |> x "unbundle b1" |> clean "W3" |> said "W3 a bundle" [] |> equal "W3 both are registered" table "?x : S0 Int ?Y ==> ?x : ?Y, ?c : ?A Int ?B ==> ?c : ?A";
(*in a proof the user writes the declaration there*)
val _ = T () |> label "\nW4  in a proof" |> x "declare int1 [template]" |> x "lemma True proof -" |> zero |> x "note IntD1 [template_argument_dest]" |> said "W4 the warning" ["\"int1\""];

(*del checks nothing and says nothing, also where the rule is not in the table; the template rules that the dest rule had disabled work again*)
val c0S = "note st [apply_templates]";
val _ = T () |> label "\nR1  del" |> ok "R1 a rule that is not in the table" "declare IntD1 [template_argument_dest del]" |> ok "R1 a theorem without a premise" "declare refl [template_argument_dest del]" |> x "declare int1 [template]" |> zero
  |> x "lemma True proof -" |> x c0S |> made "R1 the rule at the whole fact" 1 |> x "show True .. qed" |> x ("declare IntD1" ^ d) |> x "lemma True proof -" |> x c0S |> made "R1 disabled" 0 |> x "show True .. qed" |> zero |> x "declare IntD1 [template_argument_dest del]" |> said "R1 nothing said" []
  |> equal "R1 the table" table "" |> x "lemma True proof -" |> x c0S |> made "R1 it works again" 1 |> x "show True .. qed" |> clean "R1";
val _ = T () |> label "\nR2  del in a header and in a proof" |> x ("declare IntD1" ^ d) |> x "context notes IntD1 [template_argument_dest del] begin" |> equal "R2 in the block" table_here "" |> out |> equal "R2 after it" table "?c : ?A Int ?B ==> ?c : ?A"
  |> x "declare conjunct1 [template_argument_dest del]" |> check "R2 a default rule too" (fn st => not (member Thm.eq_thm_prop (Template_Rules.dest_rules_of (Context.Theory (Toplevel.theory_of st))) @{thm conjunct1})) |> clean "R2";
(*a deletion does not survive a later merge with a theory that has the rule*)
val _ =
  let
    val a = begin "TA" [st0] |> x ("declare IntD1" ^ d) |> finish; val b = begin "TB" [a] |> x "declare IntD1 [template_argument_dest del]" |> finish; val c = begin "TC" [a] |> finish;
  in begin "TD" [b, c] |> label "\nR3  a merge with a theory that has the rule" |> equal "R3" table "?c : ?A Int ?B ==> ?c : ?A" end;
(*declared again it moves to the end, as Calculation keeps its rules*)
val _ = T () |> label "\nR4  declared again" |> x ("declare IntD1" ^ d) |> x ("declare IntD2" ^ d) |> x ("declare IntD1" ^ d) |> equal "R4" table "?c : ?A Int ?B ==> ?c : ?B, ?c : ?A Int ?B ==> ?c : ?A";

(*the atomic check: a premise that the default dest rules take apart is refused*)
fun atomic name text st = st |> ok ("A " ^ name) ("lemma [template]: `" ^ text ^ " ==> C1 c0` sorry");
fun not_atomic name text st = st |> no ("A " ^ name) "not atomic" ("lemma [template]: `" ^ text ^ " ==> C1 c0` sorry");
val _ = T () |> label "\nA  the atomic check" |> atomic "hom" "hom M L u" |> atomic "membership" "x : X" |> not_atomic "a conjunction" "A x & Q x" |> not_atomic "Ball" "(ALL x:S0. A x)" |> not_atomic "All" "(ALL x. R x y)" |> not_atomic "implies" "(A x --> Q x)"
  |> atomic "a parameter and an assumption" "(!!i. i : I ==> hom (G i) L (f i))" |> atomic "a parameter alone in the conclusion" "(!!x. x : X ==> x : Y)"
  |> not_atomic "a conjunction under a parameter" "(!!i. i : I ==> A (f i) & Q (f i))" |> not_atomic "implies under a parameter" "(!!i. A (f i) --> Q (f i))" |> not_atomic "Ball under a parameter" "(!!i. i : I ==> ALL x:X i. A x)"
  |> not_atomic "two parameters" "(!!i j. ALL x. R i x & R x j)" |> atomic "a connective in the assumption" "(!!i. A i & Q i ==> C1 (f i))"
  |> x ("declare IntD1" ^ d) |> atomic "membership, with IntD1" "x : X" |> atomic "Int in the assumption" "(!!i. i : I Int J ==> hom (G i) L (f i))" |> not_atomic "Int under a parameter" "(!!x. x : X ==> x : Y Int Z)" |> not_atomic "Int" "x : X Int Y";
val _ = summary ();
