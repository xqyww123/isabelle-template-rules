(* iv10: when an instance is already given, where the list of the rule has a term: at the parts of one fact, at a chain rule, at a
   loop, with an attribute given by ML, at a merge, and with a hook that changes the term *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
fun T' () = T ()
  |> x "consts Q2 :: `nat => nat => bool` T2 :: `nat => nat => bool` H2 :: `nat => nat => bool`"
  |> x "axiomatization where q2: `Q2 x z ==> S x y` and a1: `Q2 d 1` and a2: `Q2 d 2` and a12: `Q2 d 1 & Q2 d 2` and st: `S x w ==> T2 x w`"
  |> x "axiomatization where ha: `H2 0 0` and hc: `H2 (Suc 0) 7` and col: `H2 x y ==> H2 (Suc x) 0` and q2': `Q2 z x ==> S x y` and b1: `Q2 c 1`";

val _ = T' () |> label "\nA  one fact of two parts, a declaration with the value: the name has the theorem of each instance"
  |> x "lemma r [template [shows_arg `g x z`]]: `Q2 x z ==> S x y` by (rule q2)" |> forget |> zero
  |> cmd "a12" |> args_are "A1" "g d 1 at S d ?y | g d 2 at S d ?y" |> made "A1" 2 |> expect "A1" [("a12.r", "S d ?y, S d ?y")];
val _ = T' () |> label "\nB  a term that the proposition determines: one instance" |> x "lemma r [template [shows_arg `f x`]]: `Q2 x z ==> S x y` by (rule q2)"
  |> forget |> zero |> cmd "a1" |> cmd "a2" |> args_are "B1" "f d at S d ?y" |> made "B1" 1 |> expect "B1" [("a1.r", "S d ?y"), ("a2.r", undef)];

val _ = T' () |> label "\nC  a chain rule whose list makes the result" |> x "lemma c [template_chain [put_y `g x z`]]: `Q2 x z ==> S x y` by (rule q2)"
  |> x "declare st [template]" |> zero |> cmd "(saturated 5) a1" |> cmd "(saturated 5) a2" |> made "C1" 4
  |> expect "C1" [("a1.c", "S d (g d 1)"), ("a2.c", "S d (g d 2)"), ("a1.st", "T2 d (g d 1)"), ("a2.st", "T2 d (g d 2)")];
val _ = T' () |> label "\nD  a chain rule whose list declares with the value: nothing behind the second instance is made again"
  |> x "lemma c [template_chain [shows_arg `g x z`]]: `Q2 x z ==> S x y` by (rule q2)" |> x "declare st [template]"
  |> forget |> zero |> cmd "(saturated 5) a1" |> made "D1 the first fact" 2 |> cmd "(saturated 5) a2" |> args_are "D2" "g d 1 at S d ?y | g d 2 at S d ?y"
  |> made "D2 the second fact" 1 |> expect "D2" [("a1.c", "S d ?y"), ("a2.c", "S d ?y"), ("a1.st", "T2 d ?w"), ("a2.st", undef)];

(*at ha the rule gives H2 (Suc 0) 0; the instance behind that has the proposition of the one at hc, with another value, and the
  loop is said only where an instance is about to be made*)
fun loop name list = T' () |> label ("\n" ^ name) |> x ("declare col [template_chain" ^ list ^ "]") |> forget
  |> x "lemma True proof -" |> zero |> x "note hc [apply_templates]";
val _ = loop "E  a loop, the value in the list" " [shows_arg `y`]" |> args_are "E1" "7 at H2 (Suc (Suc 0)) 0" |> made "E1" 1
  |> x "note ha [apply_templates]" |> args_are "E2" "0 at H2 (Suc 0) 0" |> said "E2" ["stopped a loop of rules after one round"] |> made "E2" 1;
val _ = loop "F  the same without a term" "" |> made "F1" 1 |> x "note ha [apply_templates]" |> said "F2" [] |> made "F2" 1;

(*it maps its term by the morphism, which the package does not see*)
fun maps_term text st =
  let val t = Proof_Context.read_term_schematic (Toplevel.context_of st) (bq text) in
    Attrib.internal Position.none (fn phi => Thm.declaration_attribute (fn th => fn context =>
      (record context (fn ctxt => Syntax.string_of_term ctxt (Morphism.term phi t)) th; context)))
  end;
fun add_rule text st =
  let val registration = {binding = Binding.name "ml", trigger = 1, chain = NONE, list = [maps_term text st]}
  in state_of (Context.theory_map (Template_Rules.add_rule registration (Global_Theory.get_thm (Toplevel.theory_of st) "q2")) (Toplevel.theory_of st)) end;
val _ = T' () |> label "\nG  an attribute given by ML: the values are not compared" |> add_rule "g ?x ?z" |> forget |> zero |> cmd "a1" |> cmd "a2"
  |> args_are "G1" "g d 1 at S d ?y" |> made "G1" 1;

val base = T' () |> finish;
fun parent name fact = begin name [base] |> x "lemma r [template [put_y `g x z`]]: `Q2 x z ==> S x y` by (rule q2)" |> cmd fact |> finish;
val parent1 = parent "A" "a1"; val parent2 = parent "B" "a2";
fun merge name parents = begin name parents |> label ("\n" ^ name ^ "  a merge: the instances of both parents, none is made again") |> zero
  |> expect name [("a1.r", "S d (g d 1)"), ("a2.r", "S d (g d 2)")] |> cmd "a1 a2" |> made name 0;
val _ = merge "H1" [parent1, parent2]; val _ = merge "H2" [parent2, parent1];

(*a hook whose morphism puts c for d*)
fun is_d c = Long_Name.base_name c = "d";
fun hook _ _ = Morphism.term_morphism "hook"
  (Term.map_aterms (fn Const (c, T) => Const (if is_d c then Long_Name.map_base_name (K "c") c else c, T) | t => t));
fun two_values st = st |> x "lemma r [template [shows_arg `f z`]]: `Q2 z x ==> S x y` by (rule q2')" |> forget |> zero |> cmd "a1" |> cmd "b1";
val _ = T' () |> label "\nI  two values, no hook" |> two_values |> args_are "I1" "f c at S 1 ?y | f d at S 1 ?y" |> made "I1" 2;
val _ = T' () |> label "\nJ  a hook that makes them one"
  |> (fn st => state_of (Context.theory_map (Concept.add_post_processing 5 hook) (Toplevel.theory_of st)))
  |> two_values |> args_are "J1" "f c at S 1 ?y" |> made "J1" 1;
val _ = summary ();
