(* iv3: the "where" and "of" of Eisbach (HOL/Eisbach/eisbach_rule_insts.ML) keep their terms as values, as a pair of the
   variable and the term: in a list they get the values of every instance *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "~~/src/HOL/Eisbach/parse_tools.ML");
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "~~/src/HOL/Eisbach/eisbach_rule_insts.ML");
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
val _ = T () |> label "\nE  at the instance"
  |> equal "E0 the attributes are not Pure's" (fn st => Attrib.check_name (Toplevel.context_of st) ("where", Position.none) ^ " " ^ Attrib.check_name (Toplevel.context_of st) ("of", Position.none)) "Probe.where Probe.of"
  |> x "lemma s1 [template [where y = `f x`]]: `P x ==> S x y` by (rule ps)"
  (*of counts the variables of the instance, which has none for x*)
  |> x "lemma s2 [template [of `g x x`]]: `P x ==> S x y` by (rule ps)" |> x "lemma s3 [template [where y = `f c`]]: `P x ==> S x y` by (rule ps)"
  |> quiet "template_instantiation pd pv"
  |> expect "E1 where, with the variable of the rule" [("pd.s1", "S d (f d)"), ("pv.s1", "S (Suc ?u) (f (Suc ?u))")]
  |> expect "E2 of" [("pd.s2", "S d (g d d)"), ("pv.s2", "S (Suc ?u) (g (Suc ?u) (Suc ?u))")]
  |> expect "E3 a term without a variable" [("pd.s3", "S d (f c)")];
val _ = T () |> label "\nF  in a locale, in a proof"
  |> x "lemma (in L) s4 [template [where y = `g x z`]]: `P x ==> S x y` by (rule ps)" |> x "interpretation l: L 5 ." |> x "interpretation l2: L `Suc c` ." |> quiet "template_instantiation pc"
  |> expect "F1 two interpretations" [("pc.l.s4", "S c (g c 5)"), ("pc.l2.s4", "S c (g c (Suc c))")]
  |> x "notepad begin" |> x "fix n :: nat" |> x "note ps [template [where y = `g x n`]]" |> x "assume h [apply_templates]: `P 2`" |> expect "F2 in a proof" [("h.ps", "S 2 (g 2 n)")] |> x "end";
(*the term of the pair is instantiated; an instance's own variable is another variable in the fact, as in every fact*)
val _ = T () |> label "\nG  at a fact of the list"
  |> x "lemma s6 [template [OF qw[of `f x`]]]: `P x ==> Q v ==> S x v` by (rule qs)" |> quiet "template_instantiation pd pv"
  |> expect "G1 the fact's variable has another name" [("pd.s6", "S d (f d)"), ("pv.s6", "S (Suc ?u) (f (Suc ?ua))")];
(*qx is Q ?x: the pair names the variable ?x of the fact, which the instantiation takes for the rule's*)
val _ = T () |> label "\nG2 at a fact whose variable has the name and the type of the rule's"
  |> x "lemma s5 [template [OF qx[of `f x`]]]: `P x ==> Q v ==> S x v` by (rule qs)" |> zero |> quiet "template_instantiation pd"
  |> said "G2 an error at the instance" ["dest_Var"]
  |> equal "G2 no instance" (fn st => reads st "pd.s5") undef;
(*the block's variable is seen in the pair*)
val _ = T () |> label "\nH  in a block" |> x "context fixes w :: nat begin"
  |> no "H1" ("uses the term   `TERM ?y &&& TERM g ?x w` which depends on this context" |> bq) "lemmas s7 [template [where y = `g x w`]] = ps";
val _ = summary ();
