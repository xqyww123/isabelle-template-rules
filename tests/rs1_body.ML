(* rs1: one rule at one argument: the premises of the argument are closed by the assumptions of the trigger premise; where one is left, no instance is
   made (Left).  At a trigger premise without parameters and assumptions they stay on the instance, where the trigger premise stood.  S: arguments and trigger premises of many forms; P: special trigger premises; W: whole hand-overs. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat set => nat set => (nat => nat) => bool` DS :: `int set => (int => nat set) => nat set` ds :: `int set => (int => nat => nat) => nat => nat` DSp :: `'i set => ('i => nat set) => nat set` dsp :: `'i set => ('i => nat => nat) => nat => nat` DSall :: `(int => nat set) => nat set` dsall :: `(int => nat => nat) => nat => nat` DS2 :: `int set => int set => (int => int => nat set) => nat set` ds2 :: `int set => int set => (int => int => nat => nat) => nat => nat`"
  |> x "consts img :: `nat set => nat set => (nat => nat) => bool` magma :: `nat set => (nat => nat => nat) => bool` tern :: `nat set => (nat => nat => nat => nat) => bool` cmx :: `nat set => nat set => bool` CR :: `int set => (int => nat set) => bool` WQ :: `int => nat set => nat set => (nat => nat) => bool` HF :: `nat set => nat set => ((nat => nat) => nat set) => nat set => bool` maps :: `nat set => nat set => (nat => nat) => bool` Q :: `int => bool` P0 :: bool"
  |> x "consts G :: `int => nat set` K :: `nat set` f :: `int => nat => nat` I :: `int set` J :: `int set` G0 :: `nat set` f0 :: `nat => nat` G2 :: `int => int => nat set` f2 :: `int => int => nat => nat` a :: int h :: `nat => nat` N :: `int set` Ix :: `int => int set` Gn :: `int => int => nat set` fn :: `int => int => nat => nat`"
  |> x "consts opn :: `nat => nat => nat` S0 :: `nat set` t3 :: `nat => nat => nat => nat` F0 :: `(nat => nat) => nat set` R0 :: `nat set` Kx :: `nat => nat set` fx :: `nat => int => nat => nat` c0 :: nat"
  |> clean "the constants" |> finish;
val ax = ax_in st0;
val context = Context.Theory st0;

val rH = ax "(!!i. i : ?I ==> hom (?G i) ?K (?f i)) ==> hom (DS ?I ?G) ?K (ds ?I ?f)";
val rA = ax "(!!i. hom (?G i) ?K (?f i)) ==> hom (DSall ?G) ?K (dsall ?f)";
val rH2 = ax "(!!j i. j : ?J ==> i : ?I ==> hom (?G j i) ?K (?f j i)) ==> hom (DS2 ?J ?I ?G) ?K (ds2 ?J ?I ?f)";
val rM = ax "(!!x y. x : ?S ==> y : ?S ==> ?op x y : ?S) ==> magma ?S ?op";
val rT = ax "(!!x y z. x : ?S ==> y : ?S ==> z : ?S ==> ?t x y z : ?S) ==> tern ?S ?t";
val rC = ax "(!!i j. i : ?I ==> j : ?I ==> i ~= j ==> cmx (?A i) (?A j)) ==> CR ?I ?A";
val rQ = ax "(Q ?c ==> hom ?M ?K ?f) ==> WQ ?c ?M ?K ?f";
val rF = ax "(!!g. (!!x. x : ?S ==> g x : ?T) ==> hom (?F g) ?K g) ==> HF ?S ?T ?F ?K";
val rMf = ax "(!!x. x : ?A ==> ?g x : ?B) ==> maps ?A ?B ?g";
val r1 = ax "hom ?M ?K ?f ==> ?x : ?M ==> ?f ?x : ?K";
val rHp = Thm.varifyT_global (ax "(!!i. i : ?I ==> hom (?G i) ?K (?f i)) ==> hom (DSp ?I ?G) ?K (dsp ?I ?f)");
val rP = ax "(P0 ==> hom ?M ?K ?f) ==> WQ 0 ?M ?K ?f";
val rNp = ax "(!!i. Q (?c (?d i)) ==> hom (?G i) ?K (?f i)) ==> WQ (?c (?d 0)) (?G 0) ?K (?f 0)";
val rDup = ax "(!!x. x : ?S ==> x : ?S ==> ?g x : ?S) ==> maps ?S ?S ?g";

fun S (name, rule, arg, e) = row false context ("S " ^ name) (rule, 1) (ax arg) e;
val _ = writeln "\nS   arguments with premises at trigger premises with parameters and assumptions";
val fam = "?i : I ==> hom (G ?i) K (f ?i)";
val hG = "hom (DS I G) K (ds I f)";
val _ = List.app S
 [("1", rH, fam, Made hG),
  ("2", rH, "hom G0 K f0", Made "hom (DS ?I (%i. G0)) K (ds ?I (%i. f0))"),
  ("3", rH, "hom (G ?i) K (f ?i)", Made "hom (DS ?I (%i. G (?i1 i))) K (ds ?I (%i. f (?i1 i)))"),
  ("4a", rH, "?i : I ==> Q ?i ==> hom (G ?i) K (f ?i)", Left),
  ("4b", rH, "Q ?i ==> ?i : I ==> hom (G ?i) K (f ?i)", Left),
  ("4c", rH, "P0 ==> ?i : I ==> hom (G ?i) K (f ?i)", Left),
  ("4d", rH, "?i : I ==> P0 ==> hom (G ?i) K (f ?i)", Left),
  ("8", rH, "?i : I ==> hom G0 K f0", Made "hom (DS I (%i. G0)) K (ds I (%i. f0))"),
  ("9a", rH, "?i : ?L ==> hom (G ?i) K (f ?i)", Made "hom (DS ?I G) K (ds ?I f)"),
  ("9b", rH, "?n : N ==> ?i : Ix ?n ==> hom (Gn ?n ?i) K (fn ?n ?i)", Left),
  ("9c", rH, "a : I ==> hom (G a) K (f a)", Left),
  ("N5", rH, "?x : J ==> ?i : I ==> hom (G ?i) K (f ?i)", Left),
  ("N9", rH, "?i : I ==> ?i : I ==> hom (G ?i) K (f ?i)", Made hG),
  ("N10", rH, "?i : I ==> ?j : I ==> hom (G2 ?i ?j) K (f2 ?i ?j)", Made "hom (DS I (%i. G2 i i)) K (ds I (%i. f2 i i))"),
  ("N11", rH, "hom (G ?i) K (f ?i) ==> hom (G ?i) K (f ?i)", Left),
  ("N7b", rH, "(!!x. x : G ?i ==> x : G0) ==> ?i : I ==> hom (G ?i) K (f ?i)", Left),
  ("N14", rH, "?p ?i : I ==> hom (G ?i) K (f ?i)", Left),
  ("N5p", rHp, "?x : R0 ==> ?i : I ==> hom (G ?i) (Kx ?x) (fx ?x ?i)", Left),
  ("1p", rHp, fam, Made "hom (DSp I G) K (dsp I f)"),
  ("7a", rH2, "?j : J ==> ?i : I ==> hom (G2 ?j ?i) K (f2 ?j ?i)", Made "hom (DS2 J I G2) K (ds2 J I f2)"),
  ("7b", rH2, "?i : I ==> ?j : J ==> hom (G2 ?j ?i) K (f2 ?j ?i)", Made "hom (DS2 I J (%j i. G2 i j)) K (ds2 I J (%j i. f2 i j))"),
  ("7c", rH2, fam, Made "hom (DS2 ?J I (%j. G)) K (ds2 ?J I (%j. f))"),
  ("N1", rH2, "?j : I ==> ?i : I ==> hom (G2 ?j ?i) K (f2 ?j ?i)", Made "hom (DS2 I I G2) K (ds2 I I f2)"),
  ("10a", rA, "hom (G ?i) K (f ?i)", Made "hom (DSall (%i. G (?i1 i))) K (dsall (%i. f (?i1 i)))"),
  ("10c", rA, fam, Left),
  ("N2", rM, "?x : S0 ==> ?y : S0 ==> opn ?x ?y : S0", Made "magma S0 opn"),
  ("N2b", rM, "?y : S0 ==> ?x : S0 ==> opn ?x ?y : S0", Made "magma S0 (%x y. opn y x)"),
  ("N2c", rM, "?y : S0 ==> opn c0 ?y : S0", Made "magma S0 (%x. opn c0)"),
  ("N3", rT, "?x : S0 ==> ?y : S0 ==> ?z : S0 ==> t3 ?x ?y ?z : S0", Made "tern S0 t3"),
  ("N4", rC, "?i : I ==> ?j : I ==> ?i ~= ?j ==> cmx (G ?i) (G ?j)", Made "CR I G"),
  ("N4b", rC, "?i : I ==> ?j : I ==> cmx (G ?i) (G ?j)", Made "CR I G"),
  ("N6", rQ, "Q a ==> hom G0 K f0", Made "WQ a G0 K f0"),
  ("N6b", rQ, "Q ?n ==> hom (G ?n) K (f ?n)", Made "WQ ?c (G ?c) K (f ?c)"),
  ("N8", rF, "(!!x. x : G0 ==> ?g x : K) ==> hom (F0 ?g) K ?g", Left),
  ("N12", rMf, "?y : G0 ==> h ?y : K", Made "maps G0 K h"),
  ("N13", r1, fam, Made "?i : I ==> ?x : G ?i ==> f ?i ?x : K"),
  ("N7", r1, "(!!x. x : ?A ==> x : G0) ==> hom ?A K f0", Open "(!!x. x : ?A ==> x : G0) ==> ?x : ?A ==> f0 ?x : K"),
  ("E1", rP, "P0 ==> hom G0 K f0", Made "WQ 0 G0 K f0"),
  ("E2", rNp, "Q (?c (?d ?i)) ==> hom (G ?i) K (f ?i)", Open "WQ (?c::int) (G ((?i1::'a::zero=>int) 0)) K (f (?i1 0))"),
  ("E3", rNp, "Q (a + ?i) ==> hom (G ?i) K (f ?i)", Made "WQ (a + (?i2::'b=>int) ((?d::'a::zero=>'b) 0)) (G (?i2 (?d 0))) K (f (?i2 (?d 0)))"),
  ("E4", rDup, "?y : S0 ==> h ?y : S0", Made "maps S0 S0 h"),
  ("E5", rDup, "?y : S0 ==> ?y : S0 ==> h ?y : S0", Made "maps S0 S0 h"),
  ("E6", rH, "?i : I ==> ?p ?i : I ==> hom (G ?i) K (f ?i)", Left)];

val _ = writeln "\nP   special trigger premises";
fun P (name, rule, arg, e) = row false context ("P " ^ name) rule (ax arg) e;
val _ = List.app P
 [(*a trigger premise whose assumption is PROP ?P: the premise of the argument stays on the instance*)
  ("M3", (ax "(PROP ?P ==> hom ?M ?K ?f) ==> PROP ?P ==> img ?M ?K ?f", 1), fam, Made "?i : I ==> img (G ?i) K (f ?i)"),
  (*a plain fact at a trigger premise with parameters: a constant family*)
  ("A4", (rM, 1), "c0 : S0", Made "magma S0 (%x y. c0)"),
  (*the premises in front of the trigger premise and behind it stay, in their order*)
  ("second premise", (ax "P0 ==> (!!i. i : ?I ==> hom (?G i) ?K (?f i)) ==> Q ?c ==> hom (DS ?I ?G) ?K (ds ?I ?f)", 2), fam, Made ("P0 ==> Q ?c ==> " ^ hG)),
  ("last premise", (ax "P0 ==> (!!x y. x : ?S ==> y : ?S ==> ?op x y : ?S) ==> magma ?S ?op", 2), "?x : S0 ==> ?y : S0 ==> opn ?x ?y : S0", Made "P0 ==> magma S0 opn"),
  (*an argument one of whose premises is its own conclusion*)
  ("own conclusion", (r1, 1), "hom G0 K f0 ==> hom G0 K f0", Made "hom G0 K f0 ==> ?x : G0 ==> f0 ?x : K"),
  (*a trigger premise with a parameter and no assumption has nothing that closes a premise*)
  ("no assumption", (rA, 1), "P0 ==> hom G0 K f0", Left),
  (*no unifier: nothing is made*)
  ("no unifier", (rM, 1), "hom G0 K f0", None)];

(*the same in a proof context*)
val _ = row false (Context.Proof (Proof_Context.init_global st0)) "P in a proof context" (rH, 1) (ax fam) (Made hG);

val _ = writeln "\nW   whole hand-overs";
val stW = begin "SW" [st0] |> x ("axiomatization where fam: `i : I ==> hom (G i) K (f i)` and fam2: `i : I ==> Q i ==> hom (G i) K (f i)` and clo: `x : S0 ==> y : S0 ==> opn x y : S0` and allf: `ALL i:I. hom (G i) K (f i)` and allc: `ALL x:S0. ALL y:S0. opn x y : S0`")
  |> x "lemma rds [template]: `(!!i. i : II ==> hom (GG i) KK (ff i)) ==> hom (DS II GG) KK (ds II ff)` sorry"
  |> x "lemma rmag [template]: `(!!x y. x : S ==> y : S ==> opr x y : S) ==> magma S opr` sorry"
  |> x "lemma rimg [template]: `hom MM KK gg ==> img MM KK gg` sorry" |> clean "the rules" |> finish;
fun T () = begin "T" [stW] |> silent |> x "lemma True proof -";
(*one rule closes the premise, another keeps it: by hand both instances, automatically the first alone*)
fun form_gives name cmd form reads_ =
  T () |> x ("note " ^ cmd ^ " [" ^ form ^ "]") |> gives (name ^ " " ^ form) (length (filter (fn (_, s) => s <> undef) reads_)) []
  |> expect (name ^ " " ^ form) reads_ |> clean (name ^ " " ^ form);
val _ = List.app (fn (name, cmd, closed, kept) =>
   (label ("\nW " ^ name) (); form_gives name cmd "apply_templates" (closed @ kept);
    form_gives name cmd "apply_templates?" (closed @ map (apsnd (K undef)) kept); ()))
 [("the family", "fam", [("fam.rds", hG)], [("fam.rimg", "?i1 : I ==> img (G ?i1) K (f ?i1)")]),
  ("the closure", "clo", [("clo.rmag", "magma S0 opn")], []),
  (*a quantified fact is taken apart first*)
  ("the family with ALL", "allf", [("allf.rds", hG)], [("allf.rimg", "?x1 : I ==> img (G ?x1) K (f ?x1)")]),
  ("the closure with ALL", "allc", [("allc.rmag", "magma S0 opn")], [])];
(*with a premise more the automatic form makes no instance and says nothing*)
val _ = T () |> label "\nW a premise more" |> x "note fam2 [apply_templates?]" |> gives "W a premise more, automatic" 0 [] |> clean "W a premise more";
(*the command on a theory; the completion at a rule declared later makes what the rule would have made*)
val _ = begin "T" [stW] |> silent |> label "\nW the command" |> cmd "fam" |> gives "W the command" 2 [] |> expect "W the command" [("fam.rds", hG), ("fam.rimg", "?i : I ==> img (G ?i) K (f ?i)")]
  |> x "lemma rds2 [template]: `(!!i. i : II ==> hom (GG i) KK (ff i)) ==> hom (DS II GG) KK f0` sorry" |> gives "W a rule later" 1 [] |> expect "W a rule later" [("fam.rds2", "hom (DS I G) K f0")] |> clean "W the command";
val _ = summary ();
