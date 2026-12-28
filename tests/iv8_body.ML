(* iv8: in the text of the attribute a name that the context does not fix and that a variable of the rule has is that variable:
   in a term of the list, in the pattern of an inner template and in the pattern of the rule itself; an argument, a locale, a
   child locale and a proof that have the name *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
fun T' () = T ()
  |> x "consts RR :: `'a => 'a => bool` axiomatization where tp: `RR x x ==> RR x v ==> R x v` and rrn: `RR (3::nat) 4` and rr3: `RR (3::nat) 3` and pvy: `P (Suc y)`";

val term = x "declare ps [template [shows_arg `g x y`]]" #> forget;
val _ = T' () |> label "\nA  a term: an argument with a variable of that name" |> term
  |> cmd "pvy" |> args_are "A1" "g (Suc ?ya) ?y at S (Suc ?ya) ?y";
val _ = T' () |> label "\nB  a term: a locale whose parameter has that name, and its interpretation" |> term
  |> x "locale N = fixes y :: nat assumes h: `P y`" |> x "context N begin" |> cmd "h" |> args_are "B1 in the locale" "g y ?y at S y ?y" |> x "end"
  |> x "interpretation n: N c by unfold_locales (rule pc)" |> args_are "B2 at the interpretation" "g c ?y at S c ?y";
val _ = T' () |> label "\nC  a term: a proof that fixes that name" |> term
  |> x "notepad begin" |> x "fix y :: nat assume h [apply_templates]: `P y`" |> args_are "C1" "g y ?y at S y ?y" |> x "end";
val _ = T' () |> label "\nD  a term read where the context fixes the name: the context's"
  |> x "locale N = fixes y :: nat" |> x "declare (in N) ps [template [shows_arg `g x y`]]" |> x "interpretation n: N 5 ." |> forget
  |> cmd "pd" |> args_are "D1" "g d 5 at S d ?y";
val _ = T' () |> label "\nE  a name that the rule does not have stays free, and in the pattern of an inner template it fits nothing"
  |> x "declare ps [template [shows_arg `g x q`]]" |> forget |> cmd "pd" |> args_are "E1" "g d q at S d ?y"
  |> x "declare ts [template [template on `S x w` [simp]]]" |> cmd "pd" |> cmd "sd7" |> expect "E2" [("pd.ts", "S d ?v ==> Q ?v"), ("sd7.ts", undef)];

fun inner pattern a = T' () |> x ("declare ts [template [template on `" ^ pattern ^ "` [shows_arg `g x v`]]]")
  |> x ("locale M1 = fixes " ^ a ^ " :: nat assumes hv: `P " ^ a ^ "`") |> x "context M1 begin" |> cmd "hv" |> x "end"
  |> x "interpretation m: M1 d by unfold_locales (rule pd)" |> forget |> cmd "sd7";
val _ = label "\nF  the pattern of an inner template: a locale whose parameter is v, and its interpretation" ()
  |> (fn () => inner "S x v" "v") |> args_are "F1" "g d 7 at Q 7" |> expect "F1" [("sd7.ts", "Q 7")];
val _ = label "\nG  the control: the parameter w; the pattern S _ _" ()
  |> (fn () => inner "S x v" "w") |> args_are "G1" "g d 7 at Q 7" |> expect "G1" [("sd7.ts", "Q 7")];
val _ = inner "S _ _" "v" |> args_are "G2" "g d 7 at Q 7" |> expect "G2" [("sd7.ts", "Q 7")];
val _ = T' () |> label "\nH  the locale opened again has the inner rule"
  |> x "declare ts [template [template on `S x v` [shows_arg `g x v`]]]"
  |> x "locale M1 = fixes v :: nat assumes hv: `P v` and sv7: `S v 7`" |> x "context M1 begin" |> cmd "hv" |> x "end"
  |> x "context M1 begin" |> forget |> cmd "sv7" |> args_are "H1" "g v 7 at Q 7" |> x "end";

fun poly a = T' () |> x "declare tp [template [template on `RR x v` [shows_ty `RR x v`]]]"
  |> x ("locale M2 = fixes " ^ a ^ " :: nat assumes hv: `RR " ^ a ^ " " ^ a ^ "`") |> x "context M2 begin" |> cmd "hv" |> x "end"
  |> x "interpretation m: M2 3 by unfold_locales (rule rr3)" |> forget |> cmd "rrn";
val _ = label "\nI  the pattern of an inner template of a polymorphic rule: the parameter v; w" ()
  |> (fn () => poly "v") |> args_are "I1" "RR 3 4 :: bool at R 3 4" |> expect "I1" [("rrn.tp", "R 3 4")];
val _ = poly "w" |> args_are "I2" "RR 3 4 :: bool at R 3 4" |> expect "I2" [("rrn.tp", "R 3 4")];
val own = x "lemma (in L) r [template on `S x v`]: `P x ==> S x v ==> Q v` by (rule ts)";
val _ = T' () |> label "\nJ  the pattern of a rule of a locale: a child locale whose parameter has the name, interpreted; a sublocale" |> own
  |> x "locale C = L + fixes v :: nat" |> x "interpretation c: C 5 6 ." |> cmd "sd7" |> expect "J1" [("sd7.r", "P d ==> Q 7")];
val _ = T' () |> own |> x "locale D = fixes v :: nat" |> x "sublocale D < s: L v ." |> x "interpretation d: D 6 ."
  |> cmd "sd7" |> expect "J2" [("sd7.r", "P d ==> Q 7")];
fun poly2 rule text = T' () |> x "consts PP :: `'a => bool` TT :: `'a => 'b => bool` h2 :: `'b => nat` e :: nat"
  |> x "axiomatization where tt: `PP (x::'a) ==> TT x (y::'b)`" |> x "axiomatization where uu: `PP (x::nat) ==> TT x (y::nat)`"
  |> x "axiomatization where vv: `PP (x::'a) ==> TT x (y::'a)` and pe: `PP e`"
  |> x ("declare " ^ rule ^ " [template [shows_ty `" ^ text ^ "`]]") |> forget |> cmd "pe";
val _ = label "\nK  a name whose type the text leaves open has the type of the rule's variable" () |> (fn () => poly2 "uu" "h2 y")
  |> args_are "K1" "h2 ?y :: nat at TT e ?y";
val _ = label "   the control: the text gives the type" () |> (fn () => poly2 "uu" "h2 (y::nat)")
  |> args_are "K1'" "h2 ?y :: nat at TT e ?y";
val _ = label "   also a type with a type variable of the trigger premise" () |> (fn () => poly2 "vv" "h2 y")
  |> args_are "K2" "h2 ?y :: nat at TT e ?y";
val _ = label "   known: not a type with a type variable that the trigger premise lacks" () |> (fn () => poly2 "tt" "h2 y")
  |> args_are "K3" "h2 y :: nat at TT e ?y";
val _ = T' () |> label "   the name at another type is an error of the text"
  |> no "K4" "Error in the attribute list" "declare ps [template [shows_arg `if y then c else d`]]";
val _ = T' () |> label "   a name that the context has stays the context's" |> x "declare [[quick_and_dirty]]"
  |> x "notepad begin" |> x "have h: `y = True` sorry" |> x "note ps [template [shows_arg `if y then c else d`]]" |> forget
  |> x "note pd [apply_templates]" |> args_are "K5" "if y then c else d at S d ?y" |> x "end";
val _ = summary ();
