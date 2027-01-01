(* iv2: a list with terms and types as a locale, a block and a bundle carry it; what the theory's copy of a rule of a block
   cannot keep *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
fun depends what term = "uses the " ^ what ^ "   `" ^ term ^ "` which depends on this context; the rule cannot be kept outside it. Declare the rule in a locale, or with `notes` in the header of the context" |> bq;

(*the locale's morphism gives the terms the locale's side, the instance the rule's*)
val _ = T () |> label "\nL  a locale"
  |> x "lemma (in L) s3 [template [put_y `g z x`, shows_arg `g x z`]]: `P x ==> S x y` by (rule ps)" |> forget
  |> x "interpretation l: L 5 ." |> forget |> cmd "pc" |> args_are "L1 the declaration" "g c 5 at S c (g 5 c)" |> expect "L1 the instance" [("pc.s3", "S c (g 5 c)")]
  |> x "interpretation l2: L `Suc c` ." |> forget |> cmd "pv"
  |> args_are "L2 two interpretations, an argument with a variable" "g (Suc ?u) (Suc c) at S (Suc ?u) (g (Suc c) (Suc ?u)) | g (Suc ?u) 5 at S (Suc ?u) (g 5 (Suc ?u))"
  |> expect "L2 the instances" [("pv.l.s3", "S (Suc ?u) (g 5 (Suc ?u))"), ("pv.l2.s3", "S (Suc ?u) (g (Suc c) (Suc ?u))")];
val _ = T () |> label "\nL3 inside the locale" |> x "context L begin" |> x "lemma s3 [template [shows_arg `g x z`]]: `P x ==> S x y` by (rule ps)" |> forget |> cmd "pd"
  |> args_are "L3" "g d z at S d ?y" |> x "end";
val _ = T () |> label "\nM  a locale with a type variable"
  |> x "lemma (in M) s4 [template [shows_arg `R a m`]]: `R (a::'a) a ==> R a b` by (rule rr)" |> forget
  |> x "interpretation i: M True ." |> forget |> cmd "r0" |> args_are "M1 at bool" "R True True at R True ?b"
  |> x "interpretation j: M `0::nat` ." |> forget |> cmd "r1" |> args_are "M2 at nat" "R 0 0 at R 0 ?b";
(*the equation of `rewrites` acts on the locale's side of a term, as on the theorem*)
val _ = T () |> label "\nR  an interpretation with rewrites"
  |> x "axiomatization where ff: `f 5 = c`" |> x "locale N = fixes z :: nat begin definition kz where `kz = f z` end"
  |> x "lemma (in N) s5 [template [put_y `g kz x`, shows_arg `g x kz`]]: `P x ==> S x y` by (rule ps)" |> forget
  |> x "interpretation l: N 5 rewrites `N.kz 5 = c` by unfold_locales (simp add: N.kz_def ff)" |> forget |> quiet "template_instantiation pd pv"
  |> args_are "R1 the declaration" "g (Suc ?u) c at S (Suc ?u) (g c (Suc ?u)) | g d c at S d (g c d)"
  |> expect "R1 the instances" [("pd.s5", "S d (g c d)"), ("pv.s5", "S (Suc ?u) (g c (Suc ?u))")];
val _ = T () |> label "\nV  a sublocale"
  |> x "lemma (in L) s3 [template [put_y `g z x`, shows_arg `g x z`]]: `P x ==> S x y` by (rule ps)" |> x "locale LL = fixes w :: nat"
  |> x "sublocale LL < s: L `Suc w` ." |> x "context LL begin" |> forget |> cmd "pd"
  |> args_are "V1 inside the locale" "g d (Suc w) at S d (g (Suc w) d)" |> expect "V1 the instance" [("pd.s3", "S d (g (Suc w) d)")] |> x "end"
  |> x "interpretation i: LL 5 ." |> args_are "V2 the instance of the locale, at an interpretation" "g d (Suc 5) at S d (g (Suc 5) d)"
  |> cmd "pv" |> args_are "V3 an instance at the interpretation" "g (Suc ?u) (Suc 5) at S (Suc ?u) (g (Suc 5) (Suc ?u))"
  |> expect "V3 the instance" [("pv.s3", "S (Suc ?u) (g (Suc 5) (Suc ?u))")];

val _ = T () |> label "\nB  a block: a list without anything of the block"
  |> x "context fixes w :: nat begin" |> x "lemmas s13 [template [shows_arg `f x`]] = ps" |> forget |> cmd "pc" |> args_are "B1 in the block" "f c at S c ?y"
  |> x "end" |> forget |> cmd "pd" |> args_are "B2 the theory's copy" "f d at S d ?y";
val _ = T () |> label "\nB3 a lemma of the block, its statement with the variable of the block"
  |> x "context fixes w :: nat begin" |> x "lemma s14 [template [shows_arg `g x x`]]: `P x ==> S x w` by (rule ps)" |> x "end" |> forget |> cmd "pv"
  |> args_are "B3" "g (Suc ?u) (Suc ?u) at S (Suc ?u) ?w";
(*the variable of the block is ?xb in the theory: behind ?x and ?xa, which keep their names*)
val _ = T () |> label "\nB4 the variable of the block has the name of one of the rule"
  |> x "consts S3 :: `nat => nat => nat => bool` axiomatization where a3: `S x xa ==> S3 x xa y`"
  |> x "context fixes x :: nat begin" |> x "lemmas s26 [where y = x, template [shows_arg `g x xa`]] = a3" |> x "end" |> forget |> cmd "sd7"
  |> args_are "B4" "g d 7 at S3 d 7 ?xb";
val _ = T () |> label "\nC  the theory's copy cannot keep a term with a variable or a type variable of the block" |> x "context fixes w :: nat and v :: `'a` begin"
  |> no "C1 a variable" (depends "term" "g ?x w") "lemmas s15 [template [shows_arg `g x w`]] = ps"
  |> no "C2 a variable, in a lemma" (depends "term" "R ?a v") "lemma s16 [template [shows_arg `R a v`]]: `R (a::'a) a ==> R a b` by (rule rr)"
  |> no "C3 the type variable alone" (depends "term" "R ?a") "lemma s17 [template [shows_arg `R a`]]: `R (a::'a) a ==> R a b` by (rule rr)"
  |> no "C4 two terms" ("uses the terms   `f w`   `g ?x w` which depend on this context" |> bq) "lemmas s20 [template [shows_arg `f w`, shows_arg `g x w`]] = ps"
  |> no "C5 a type" (depends "term" "TYPE('a list)") "lemmas s21 [template [shows_typ `'a list`]] = ps"
  |> ok "C6 another type variable" "lemma s18 [template [shows_arg `R a`]]: `R (a::'c) a ==> R a b` by (rule rr)"
  |> ok "C7 a rule that is general in the block" "lemmas s19 [template [shows_arg `R a`]] = rr" |> forget |> cmd "r1" |> args_are "C7 in the block" "R 0 at R 0 ?b"
  |> x "end" |> forget |> cmd "r0" |> args_are "C7 the theory's copy" "R True at R True ?b";
val _ = T () |> label "\nC8 the pattern of an inner template; a block in a locale" |> x "context fixes w :: nat begin"
  |> no "C8 the pattern with a variable of the block" (depends "term" "Q w") "lemma s23 [template [template on `Q w` [simp]]]: `P x ==> Q w ==> S x w` by (rule qs)"
  |> ok "C9 the pattern with a variable of the rule" "lemmas s24 [template [template on `Q v` [simp]]] = qs" |> x "end"
  |> x "context L begin" |> x "context fixes w :: nat begin" |> ok "C10 a block in a locale: the locale keeps the rule" "lemmas s25 [template [shows_arg `g z w`]] = ps" |> x "end" |> x "end";
(*as with a fact of the block: with notes in the header the rule lives in the block alone.  The note of the
  instance carries the declaration to the theory too, where Isabelle has the variable of the block as ?w*)
val _ = T () |> label "\nN  notes in the header" |> x "context fixes w :: nat notes s22 [template [shows_arg `g x w`]] = ps begin" |> forget |> cmd "pc"
  |> args_are "N1 in the block" "g c ?w at S c ?y | g c w at S c ?y"
  |> x "end" |> equal "N2 no rule after it" on_thy "";
val _ = T () |> label "\nP  in a proof, a fixed variable" |> x "notepad begin" |> x "fix n :: nat" |> x "note ps [template [shows_arg `g x n`]]" |> forget |> x "assume h [apply_templates]: `P 2`"
  |> args_are "P1" "g 2 n at S 2 ?y" |> x "end";
val _ = T () |> label "\nU  a bundle" |> x "bundle b = ps [template [shows_arg `f x`]]" |> forget |> x "notepad begin" |> x "include b" |> x "assume h [apply_templates]: `P 2`"
  |> args_are "U1" "f 2 at S 2 ?y" |> x "end";
val _ = summary ();
