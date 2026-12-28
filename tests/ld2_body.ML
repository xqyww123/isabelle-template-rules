(* ld2: the loop detection in a walk under the limit, in proofs: which rules make a loop, how many instances are made and what is said *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` Q2 :: `nat => nat => bool` LW :: `nat => bool` ff :: `nat => nat` gg :: `nat => nat` f2 :: `nat => nat => nat` isoP :: `nat => nat => (nat => nat) => bool` invf :: `nat => (nat => nat) => nat => nat` isoL :: `nat => (nat => nat) => bool` R :: `nat => nat => bool` RH :: `nat => bool` MH :: `nat => bool` ex :: `nat list => bool` adj :: `nat => nat => bool`"
  |> limit 64 |> finish;
fun T () = begin "T" [base];
val leD = x "lemma leD [template]: `mono (f::nat => nat) ==> f 0 <= f (Suc 0)` by (erule monoD) simp";
val c1 = x "lemma c1 [template_chain]: `mono (f::nat => nat) ==> mono (%x. f x + 1)` by (simp add: mono_def)";
val mono_p = in_proof "assumes a: `mono (p::nat => nat)`";
fun have_ n prop = x ("have " ^ n ^ " [apply_templates]: `" ^ prop ^ "` by (rule a)");
fun again n = zero #> x ("note [apply_templates] = " ^ n);
fun round start steps gen = [(start, steps, gen)];

(*the instance, the law at both facts, and one warning*)
val mono_gen = ("mono ?f", "mono (%x. ?f x + 1)");
val d1 = T () |> label "\nD1  mono f ==> mono (%x. f x + 1), a law at mono" |> leD |> c1 |> mono_p |> zero |> have_ "h" "mono p"
  |> gives "D1" 3 [loop_text "mono p" (round "mono p" [("c1", "mono (%x. p x + 1)")] mono_gen)]
  |> expect "D1 the instances" [("h.leD", "p 0 <= p (Suc 0)"), ("h.c1", "mono (%x. p x + 1)"), ("h.leD'", "p 0 + 1 <= p (Suc 0) + 1"), ("h.c1'", undef)];
(*handed over itself, under its instance name or stated anew, the last fact of the round is opened with a chain that begins there: the next round and no more*)
val _ = d1 |> again "h" |> gives "D1a the same fact again" 0 [] |> zero
  |> x "have k [apply_templates]: `mono (%x. p x + 1)` using a by (simp add: mono_def)"
  |> gives "D1b the last fact of the round stated anew" 2 [loop_text "mono (%x. p x + 1)" (round "mono (%x. p x + 1)" [("c1", "mono (%x. p x + 1 + 1)")] mono_gen)]
  |> again "k" |> gives "D1c it again" 0 [] |> again "h" |> gives "D1d the first fact again" 0 [] |> clean "D1";
(*after a law declared later the first fact gives the law's instances alone; the rule stays withheld, and nothing is said*)
val _ = d1 |> x "have leD2: `mono (f::nat => nat) ==> f 0 <= f (Suc (Suc 0))` for f by (erule monoD) simp" |> x "note [template] = leD2"
  |> again "h" |> gives "E2 a law declared later, the fact again" 2 []
  |> again "h.c1" |> gives "E3 the last fact of the round under its name: the next round" 3
       [loop_text "mono (%x. p x + 1)" (round "mono (%x. p x + 1)" [("c1", "mono (%x. p x + 1 + 1)")] mono_gen)]
  |> again "h.c1" |> gives "E4 it again" 0 [] |> again "h" |> gives "E5 the first fact again" 0 [] |> clean "E";

(*a round that exchanges two arguments and makes the third larger*)
val _ = T () |> label "\nD2  isoP G H h ==> isoP H G (invf G h), a law" |> axioms ["iso_sym [template_chain]: `isoP G H h ==> isoP H G (invf G h)`", "iso_law [template]: `isoP G H h ==> isoL G h`"]
  |> in_proof "fixes G H :: nat and h :: `nat => nat` assumes a: `isoP G H h`" |> zero |> have_ "i" "isoP G H h" |> clean "D2"
  |> gives "D2" 3 [loop_text "isoP G H h" (round "isoP G H h" [("iso_sym", "isoP H G (invf G h)")] ("isoP ?G ?H ?h", "isoP ?H ?G (invf ?G ?h)"))];
(*it comes back to the first fact and ends*)
val _ = T () |> label "\nD3  R a b ==> R b a, a law" |> axioms ["swap [template_chain]: `R a b ==> R b a`", "sw_law [template]: `R a b ==> Q2 a b`"]
  |> in_proof "fixes u v :: nat assumes a: `R u v`" |> zero |> have_ "s" "R u v" |> clean "D3" |> gives "D3" 4 [];
(*the loop detection does not see a rule that doubles a function; the limit ends it*)
val _ = T () |> label "\nD4  mono f ==> mono (%x. f (f x)): the limit ends it" |> leD |> x "lemma dbl [template_chain]: `mono (f::nat => nat) ==> mono (%x. f (f x))` by (simp add: mono_def)"
  |> mono_p |> zero |> have_ "h" "mono p" |> clean "D4" |> says "D4 the limit's warning alone" [limit_text "mono p" 64];
(*a variable that stands twice in the result*)
val _ = T () |> label "\nD5  P x ==> P (f2 x x), a law" |> axioms ["dq [template_chain]: `P x ==> P (f2 x x)`", "p_law [template]: `P x ==> LW x`"]
  |> in_proof "fixes u :: nat assumes a: `P u`" |> zero |> have_ "s" "P u" |> clean "D5"
  |> gives "D5" 3 [loop_text "P u" (round "P u" [("dq", "P (f2 u u)")] ("P ?x", "P (f2 ?x ?x)"))];
(*it makes the fact smaller at each step: no loop*)
val _ = T () |> label "\nD7  the descent through a list of 5, a law at each" |> axioms ["desc [template_chain]: `ex (x # y # l) ==> ex (y # l)`", "ex_adj [template]: `ex (x # y # l) ==> adj x y`"]
  |> in_proof "assumes a: `ex [1, 2, 3, 4, 5]`" |> zero |> have_ "e" "ex [1, 2, 3, 4, 5]" |> clean "D7" |> gives "D7" 8 [];
(*10 rounds that end: no loop*)
val _ = T () |> label "\nT1c a counter that ends" |> axioms ["down [template_chain]: `P (Suc x) ==> P x`"]
  |> in_proof ("fixes u :: nat assumes a: `P (" ^ implode (replicate 10 "Suc (") ^ "u" ^ implode (replicate 11 ")") ^ "`")
  |> zero |> x "note [apply_templates] = a" |> clean "T1c" |> gives "T1c" 10 [];
(*the whole round is made, with the law at the new fact; `lift` is withheld*)
val _ = T () |> label "\nD10 a round through two rules" |> axioms ["to_mh [template_chain]: `RH x ==> MH x`", "lift [template_chain]: `MH x ==> RH (ff x)`", "mh_law [template]: `MH x ==> LW x`"]
  |> in_proof "fixes u :: nat assumes a: `RH u`" |> zero |> have_ "r" "RH u" |> clean "D10"
  |> gives "D10" 5 [loop_text "RH u" (round "MH u" [("lift", "RH (ff u)"), ("to_mh", "MH (ff u)")] ("MH ?x", "MH (ff ?x)"))]
  |> expect "D10 the round is whole" [("r.to_mh'", "MH (ff u)"), ("r.mh_law'", "LW (ff u)")];
(*3 instances: the rule that is withheld is the one that made the fact deeper*)
val _ = T () |> label "\nD11 a round through two rules that can both make a fact deeper" |> axioms ["pz [template_chain]: `P x ==> Q2 x z`", "zp [template_chain]: `Q2 x z ==> P (ff x)`"]
  |> in_proof "fixes u :: nat assumes a: `P u`" |> zero |> have_ "r" "P u" |> clean "D11"
  |> gives "D11" 3 [loop_text "P u" (round "Q2 u ?z" [("zp", "P (ff u)"), ("pz", "Q2 (ff u) ?z")] ("Q2 ?x ?z", "Q2 (ff ?x) ?z1"))];
(*the round goes through a part of the instance; one loop each*)
val _ = T () |> label "\nD14 an instance that is a conjunction" |> axioms ["pc [template_chain]: `P x ==> Q x & P (ff x)`", "q_law [template]: `Q x ==> LW x`"]
  |> in_proof "fixes u :: nat assumes a: `P u`" |> zero |> have_ "r" "P u" |> clean "D14" |> said "D14 one loop" ["\"P ?x\" becomes \"P (ff ?x)\""] |> made "D14" 2;
val _ = T () |> label "\nD15 an instance that is a universal quantification" |> axioms ["pa [template_chain]: `P x ==> ALL y. P (f2 x y)`", "p_law [template]: `P x ==> LW x`"]
  |> in_proof "fixes u :: nat assumes a: `P u`" |> zero |> have_ "r" "P u" |> clean "D15" |> said "D15 one loop" ["\"P ?x\" becomes \"P (f2 ?x ?x1)\""] |> made "D15" 3;
(*the list would change a later instance, so that the rule would end after two rounds with 4 instances; it is stopped after one, with 3*)
val _ = T () |> label "\nD16 R a b ==> R (gg b) (gg a) with simplified, gg (gg x) = x" |> axioms ["gg_gg [simp]: `gg (gg x) = x`", "ng [template_chain [simplified]]: `R a b ==> R (gg b) (gg a)`", "r_law [template]: `R a b ==> Q2 a b`"]
  |> in_proof "fixes u v :: nat assumes a: `R u v`" |> zero |> have_ "s" "R u v" |> clean "D16" |> said "D16 one loop" ["\"R ?a ?b\" becomes \"R (gg ?b) (gg ?a)\""] |> made "D16" 3;
val _ = T () |> label "\nD17 P x ==> P (ff x) with simplified, ff (ff x) = ff x" |> axioms ["ff_ff [simp]: `ff (ff x) = ff x`", "up [template_chain [simplified]]: `P x ==> P (ff x)`", "p_law [template]: `P x ==> LW x`"]
  |> in_proof "fixes u :: nat assumes a: `P u`" |> zero |> have_ "s" "P u" |> clean "D17" |> said "D17 one loop" ["\"P ?x\" becomes \"P (ff ?x)\""] |> made "D17" 3;
(*the hierarchy beside the loop is complete: 63 instances, and the limit is not reached*)
fun law pred tag i = "law_" ^ tag ^ "_" ^ nat i ^ " [template]: `" ^ pred ^ " x ==> Q2 (" ^ nat i ^ ") x`";
val _ = T () |> label "\nD18 a hierarchy of 53 instances beside a loop"
  |> x ("consts " ^ implode_space (map (fn k => "L" ^ nat k ^ " :: `nat => bool`") (1 upto 6)) ^ " S :: `nat => bool`")
  |> axioms (maps (fn k => map (law ("L" ^ nat k) (nat k)) (1 upto 8)) (1 upto 6))
  |> axioms (map (fn k => "ch_" ^ nat k ^ " [template_chain]: `L" ^ nat k ^ " x ==> L" ^ nat (k + 1) ^ " (gg x)`") (1 upto 5))
  |> axioms (["side [template_chain]: `L1 x ==> S x`", "s_loop [template_chain]: `S x ==> S (ff x)`"] @ map (law "S" "s") (1 upto 4))
  |> in_proof "fixes u :: nat assumes a: `L1 u`" |> zero |> have_ "r" "L1 u" |> clean "D18"
  |> gives "D18" 63 [loop_text "L1 u" (round "S u" [("s_loop", "S (ff u)")] ("S ?x", "S (ff ?x)"))]
  |> expect "D18 the last level" [("r.law_6_8", "Q2 8 (gg (gg (gg (gg (gg u)))))")];
val _ = summary ();
