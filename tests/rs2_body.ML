(* rs2: the automatic form passes over a rule at an argument where a variable of the trigger premise is left open; by hand the instance is made.  A row has the
   instance and whether it is left open (Open) or not (Made). *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat set => nat set => (nat => nat) => bool` phom :: `'a set => 'b set => ('a => 'b) => bool` DS :: `int set => (int => nat set) => nat set` ds :: `int set => (int => nat => nat) => nat => nat` DSall :: `(int => nat set) => nat set` dsall :: `(int => nat => nat) => nat => nat` DS2 :: `int set => int set => (int => int => nat set) => nat set` ds2 :: `int set => int set => (int => int => nat => nat) => nat => nat` DSc :: `(int => nat set) => nat set`"
  |> x "consts grp :: `nat set => bool` addg :: `nat set => nat set` W :: `nat set => nat set => (nat => nat) => bool` mul :: `nat set => nat => nat => nat` cpt :: `nat set => bool` subg :: `nat set => nat set => nat set` PP :: `nat set => bool` magma :: `nat set => (nat => nat => nat) => bool` P0 :: bool P1 :: bool"
  |> x "consts G :: `int => nat set` K :: `nat set` f :: `int => nat => nat` I :: `int set` J :: `int set` G0 :: `nat set` f0 :: `nat => nat` G2 :: `int => int => nat set` f2 :: `int => int => nat => nat` h :: `nat => nat` S0 :: `nat set` S :: `(nat => nat) set` c0 :: nat gg :: `nat => nat`"
  |> clean "the constants" |> finish;
val ax = ax_in st0;
val context = Context.Theory st0;
fun R3 (name, rule, arg, e) = row true context name (rule, 1) (ax arg) e;

val r1 = ax "hom ?M ?K ?f ==> ?x : ?M ==> ?f ?x : ?K";
val r1p = Thm.varifyT_global (ax "phom ?M ?K ?f ==> ?x : ?M ==> ?f ?x : ?K");
val rS = ax "hom (addg ?R) ?K ?f ==> W ?R ?K ?f";
val rW = ax "cpt (subg ?S ?H) ==> ?x : ?H ==> ?y : ?H ==> mul ?S ?x ?y : ?H";
val _ = writeln "\nT, B, E, U  a trigger premise without parameters";
val _ = List.app R3
 [("T1", r1, "hom G0 K f0", Made "?x : G0 ==> f0 ?x : K"),
  ("T8", r1, "hom ?A ?A (%x. x)", Open "(?x::nat) : ?K ==> ?x : ?K"),
  (*a variable that the instantiation did not touch*)
  ("B1", rS, "hom ?A ?A (%x. x)", Open "W ?R (addg ?R) (%x. x)"),
  (*a value headed by a variable: hom (?F ?n) K f0 gives ?M := ?F1 ?n1*)
  ("E1", r1, "hom (?F (?n::nat)) K f0", Open "?x : ?F1 (?n1::nat) ==> f0 ?x : K"),
  ("E2", rS, "hom (?F (?n::nat)) K f0", Open "W (?R2 (?n1::nat)) K f0"),
  ("E3", rS, "hom (?F (?A::nat set)) K f0", Several),
  ("U7", rW, "cpt (subg G0 K)", Made "?x : K ==> ?y : K ==> mul G0 ?x ?y : K"),
  ("U8", r1, "hom G0 K (%x. ?c)", Open "?x : G0 ==> ?f2 : K"),
  ("U9", r1, "hom G0 K (%x. ?k (gg x))", Open "?x : G0 ==> ?k1 (gg ?x) : K"),
  ("U10", r1, "hom G0 K (?k o gg)", Made "?x : G0 ==> ((?k1::nat=>nat) o gg) ?x : K"),
  (*not left open: a value headed by a constant or a fixed variable, with or without variables inside*)
  ("a constant with a variable inside", r1, "hom (G ?i) K (f ?i)", Made "?x : G ?i1 ==> f ?i1 ?x : K"),
  ("no variable in the trigger premise", ax "P0 ==> ?x : S0", "P0", Made "?x : S0")];
val _ = row true context "U12" (r1p, 1) (Thm.varifyT_global (ax "phom ?A ?A (%x. x)")) (Open "(?x :: ?'a) : ?K ==> ?x : ?K");
val _ = R3 ("U14", ax "PP (?u c0) ==> grp (?u c0)", "PP (?F (?n::int))", Open "grp ?u");

val rH = ax "(!!i. i : ?I ==> hom (?G i) ?K (?f i)) ==> hom (DS ?I ?G) ?K (ds ?I ?f)";
val rH2 = ax "(!!j i. j : ?J ==> i : ?I ==> hom (?G j i) ?K (?f j i)) ==> hom (DS2 ?J ?I ?G) ?K (ds2 ?J ?I ?f)";
val rA = ax "(!!i. hom (?G i) ?K (?f i)) ==> hom (DSall ?G) ?K (dsall ?f)";
val rA1 = ax "(!!i. hom (?G i) ?K ?f) ==> hom (DSc ?G) ?K ?f";
val rM = ax "(!!x y. x : ?S ==> y : ?S ==> ?op x y : ?S) ==> magma ?S ?op";
val _ = writeln "\nH   a trigger premise with parameters: after its assumptions have closed premises, the variables of the assumptions included";
val _ = List.app R3
 [("H1", rH, "?i : I ==> hom (G ?i) K (f ?i)", Made "hom (DS I G) K (ds I f)"),
  ("H2", rH, "hom G0 K f0", Open "hom (DS ?I (%i. G0)) K (ds ?I (%i. f0))"),
  ("H3", rH, "hom (G ?i) K (f ?i)", Open "hom (DS ?I (%i. G (?i1 i))) K (ds ?I (%i. f (?i1 i)))"),
  ("H8", rH, "?i : I ==> hom G0 K f0", Made "hom (DS I (%i. G0)) K (ds I (%i. f0))"),
  ("H9a", rH, "?i : ?L ==> hom (G ?i) K (f ?i)", Open "hom (DS ?I G) K (ds ?I f)"),
  ("H-gen", rH, "?i : I ==> hom ?A K (f ?i)", Open "hom (DS I ?G) K (ds I f)"),
  ("H7a", rH2, "?j : J ==> ?i : I ==> hom (G2 ?j ?i) K (f2 ?j ?i)", Made "hom (DS2 J I G2) K (ds2 J I f2)"),
  ("H7c", rH2, "?i : I ==> hom (G ?i) K (f ?i)", Open "hom (DS2 ?J I (%j. G)) K (ds2 ?J I (%j. f))"),
  (*a trigger premise with a parameter and no assumption takes a plain fact as a constant family: not left open*)
  ("H10a", rA, "hom (G ?i) K (f ?i)", Made "hom (DSall (%i. G (?i1 i))) K (dsall (%i. f (?i1 i)))"),
  ("H10b", rA, "hom G0 K f0", Made "hom (DSall (%i. G0)) K (dsall (%i. f0))"),
  ("H12", rA1, "hom (G ?i) K h", Made "hom (DSc (%i. G (?i1 i))) K h"),
  (*its assumptions give the variables their values*)
  ("A4", rM, "c0 : S0", Made "magma S0 (%x y. c0)")];

(*passed over means: no instance, and nothing is said*)
val _ = writeln "\nW   whole hand-overs";
val stW = begin "SW" [st0] |> x "declare [[quick_and_dirty = true]]"
  |> x "axiomatization where idh: `hom A A (%x. x)` and pl: `hom G0 K f0` and fv: `hom G0 K (%x. k (gg x))` and var: `hom (F (n::nat)) K f0` and gen: `i : I ==> hom A K (f i)`"
  |> x "lemma r1 [template]: `hom M K' f' ==> x : M ==> f' x : K'` sorry" |> x "lemma rS [template]: `hom (addg R) K' f' ==> W R K' f'` sorry"
  |> x "lemma rH [template]: `(!!i. i : II ==> hom (GG i) KK (ff i)) ==> hom (DS II GG) KK (ds II ff)` sorry" |> clean "the rules" |> finish;
fun T () = begin "T" [stW] |> silent |> x "lemma True proof -";
fun both name fact auto hand = T () |> label ("\nW " ^ name) |> x ("note " ^ fact ^ " [apply_templates?]") |> gives (name ^ ", automatic") (length (filter (fn (_, s) => s <> undef) auto)) []
  |> expect (name ^ ", automatic") (map (apfst (prefix (fact ^ "."))) auto)
  (*handed over by hand afterwards, the fact gets the instances that the automatic form passed over*)
  |> x ("note " ^ fact ^ " [apply_templates]") |> gives (name ^ ", then by hand") (length (filter (fn (n, s) => s <> undef andalso not (member (op =) auto (n, s))) hand)) []
  |> expect (name ^ ", then by hand") (map (apfst (prefix (fact ^ "."))) hand) |> clean name;
(*by hand also a constant family at rH*)
val _ = both "the identity" "idh" [("r1", undef), ("rS", undef), ("rH", undef)]
  [("r1", "?x : ?K' ==> ?x : ?K'"), ("rS", "W ?R (addg ?R) (%x. x)"), ("rH", "hom (DS ?II (%i. ?GG2)) ?GG2 (ds ?II (%i x. x))")];
val _ = both "a plain fact" "pl" [("r1", "?x : G0 ==> f0 ?x : K"), ("rH", undef)]
  [("r1", "?x : G0 ==> f0 ?x : K"), ("rH", "hom (DS ?II (%i. G0)) K (ds ?II (%i. f0))")];
val _ = both "a variable under an abstraction" "fv" [("r1", undef), ("rH", undef)]
  [("r1", "?x : G0 ==> ?k1 (gg ?x) : K"), ("rH", "hom (DS ?II (%i. G0)) K (ds ?II (%i x. ?k1 i (gg x)))")];
(*by hand also the rules that keep its premise*)
val _ = both "a family open in its structure" "gen" [("rH", undef), ("r1", undef), ("rS", undef)]
  [("rH", "hom (DS I ?GG) K (ds I f)"), ("r1", "[| ?i1 : I; ?x : ?M |] ==> f ?i1 ?x : K"), ("rS", "?i1 : I ==> W ?R K (f ?i1)")];
val _ = summary ();
