(* iv1: the terms and types that an attribute list carries get, at every instance, what the variables of the trigger premise
   stand for there; a fact of the list is taken as it is *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";

val _ = T () |> label "\nA  a term, in a declaration and in a rule attribute"
  |> x "lemma s0 [template [put_y `g x x`, shows_arg `f x`]]: `P x ==> S x y` by (rule ps)" |> args_are "A0 where the list is read" "f x at S x (g x x)"
  |> cmd "pd" |> args_are "A1 the declaration at P d" "f d at S d (g d d)" |> expect "A1 the instance" [("pd.s0", "S d (g d d)")]
  (*the values have the variables of the instance as it is bound*)
  |> cmd "pv" |> args_are "A2 at an argument with a variable of its own" "f (Suc ?u) at S (Suc ?u) (g (Suc ?u) (Suc ?u))"
  |> expect "A2 the instance" [("pv.s0", "S (Suc ?u) (g (Suc ?u) (Suc ?u))")];
val _ = T () |> label "\nA3 in a proof" |> x "declare ps [template [shows_arg `f x`]]" |> forget |> x "notepad begin" |> x "note pv [apply_templates]"
  |> args_are "A3 the declaration" "f (Suc ?u) at S (Suc ?u) ?y" |> expect "A3 the instance" [("pv.ps", "S (Suc ?u) ?y")] |> x "end";

val _ = T () |> label "\nB  types"
  |> x "lemma s4 [template [shows_arg `R a`, shows_typ `'a list`]]: `R (a::'a) a ==> R a b` by (rule rr)" |> forget |> x "template_instantiation r0 r1"
  |> args_are "B1 a type variable of a variable" "R 0 at R 0 ?b | R True at R True ?b | bool list at R True ?b | nat list at R 0 ?b"
  |> x "lemma s4b [template [shows_typ `'a list`]]: `K TYPE('a) ==> R (k::'a) b` by (rule kk)" |> forget |> cmd "kb"
  |> args_are "B2 a type variable that no variable of the premise has" "bool list at R k ?b";
val _ = T () |> label "\nB3 a type variable with a class" |> x "lemmas s4c [template [shows_arg `R a`, shows_typ `'a list`]] = le" |> forget |> cmd "l0"
  |> args_are "B3" "R 0 at R 0 ?b | nat list at R 0 ?b";
val _ = T () |> label "\nC  a function" |> x "lemma s5 [template [shows_arg `h (h 1)`]]: `H h ==> S (h 0) y` by (rule hs)" |> forget |> cmd "hh"
  |> args_are "C1 the value is applied" "Suc (Suc (Suc (Suc 1))) at S (Suc (Suc 0)) ?y";
(*the fact's variable is a function of the parameter in the instance, and in the term of the list*)
val _ = T () |> label "\nC2 a trigger premise with a parameter" |> x "lemmas s5p [template [shows_arg `h (h 1)`]] = pa" |> forget |> quiet "template_instantiation psn"
  |> args_are "C2" "Suc (?n (Suc (?n 1))) at S (Suc (?n 0)) ?y";
(*y is no variable of the trigger premise: it gets no value, and in the list it is the instance's own ?y*)
val _ = T () |> label "\nD  a variable of the rule that the trigger premise does not have" |> x "lemma s6 [template [shows_arg `f y`]]: `P x ==> S x y` by (rule ps)" |> forget |> cmd "pd"
  |> args_are "D1 it is the instance's variable" "f ?y at S d ?y";
(*qx is Q ?x, with the name and the type of the rule's variable*)
val _ = T () |> label "\nE  a fact of the list has variables of its own" |> x "lemma s7 [template [OF qx]]: `P x ==> Q v ==> S x v` by (rule qs)" |> cmd "pd"
  |> expect "E1 OF qx" [("pd.s7", "S d ?v")];
(*the attribute is applied to P ?x1 ==> P ?x1 first, to the stored P ?x ==> P ?x afterwards*)
val _ = T () |> label "\nF  a rule whose variables have an index where the list is read" |> x "lemmas s8 [THEN conjunct1, template [shows_arg `g x x`]] = pp" |> forget |> cmd "pc"
  |> args_are "F1" "g c c at P c";
val _ = T () |> label "\nG  a chain rule" |> x "lemmas s9 [template_chain [shows_arg `f x`]] = psuc" |> forget |> quiet "template_instantiation (saturated 3) pd"
  |> args_are "G1" "f d at P (Suc d)";
val _ = T () |> label "\nH  an inner template"
  |> x "lemma s10 [template [template on `Q v` [shows_arg `g x v`]]]: `P x ==> Q v ==> S x v` by (rule qs)" |> forget |> quiet "template_instantiation pd qd q7"
  |> args_are "H1 the outer variable and the inner one" "g d 7 at S d 7 | g d d at S d d"
  |> quiet "template_instantiation pv" |> args_are "H2 the outer argument has a variable" "g (Suc ?u) 7 at S (Suc ?u) 7 | g (Suc ?u) d at S (Suc ?u) d";
val _ = T () |> label "\nH3 the pattern of the inner template names the outer variable"
  |> x "lemma s11 [template [template on `S x v` [shows_arg `g x v`]]]: `P x ==> S x v ==> Q v` by (rule ts)" |> forget |> quiet "template_instantiation pd sd7"
  |> args_are "H3" "g d 7 at Q 7" |> expect "H3 the instances" [("pd.s11", "S d ?v ==> Q ?v"), ("sd7.s11", "Q 7")];
(*the key has the values over the variables of the rule, whatever names the reading fixed*)
val _ = T () |> label "\nI  the key of a rule" |> x "declare ps [template [shows_arg `f x`]]" |> x "notepad begin" |> x "fix x :: nat" |> x "note ps [template [shows_arg `f x`]]"
  |> equal "I1 one rule" here "P ?x ==> S ?x ?y" |> forget |> x "assume h [apply_templates]: `P 2`" |> args_are "I2 one instance" "f 2 at S 2 ?y" |> x "end";
(*the instantiation first, the morphisms of the hooks after it*)
val d_to_c = Morphism.term_morphism "d_to_c" (Term.map_aterms (fn Const (c, T) => Const (if Long_Name.base_name c = "d" then Long_Name.qualify (Long_Name.qualifier c) "c" else c, T) | t => t));
val _ = T () |> label "\nK  a post-processing hook" |> x "declare ps [template [shows_arg `f x`]]" |> forget
  |> (fn st => begin "Hook" [Theory.end_theory (Context.theory_map (Concept.add_post_processing 5 (fn _ => fn _ => d_to_c)) (Toplevel.theory_of st))])
  |> cmd "pd" |> args_are "K1" "f c at S d ?y";
val _ = T () |> label "\nL  a schematic variable cannot be written in a term" |> no "L1" "Unbound schematic variable: ?q" "declare ps [template [shows_arg `f ?q`]]";
val _ = summary ();
