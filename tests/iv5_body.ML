(* iv5: a rule whose list carries a term, at a merge of theories and given from ML *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";

val base = T () |> finish;
fun declares name t = begin name [base] |> x ("declare ps [template [shows_arg `" ^ t ^ "`]]") |> forget |> finish;
val a = declares "A" "f x";
val b = declares "B" "f x";
val c = declares "C" "g x x";
val facts = begin "F" [base] |> quiet "template_instantiation pd pv" |> finish;
val _ = begin "AB" [a, b] |> label "\nM  a merge" |> equal "M1 the same list in both: one rule" on_thy "P ?x ==> S ?x ?y"
  |> forget |> cmd "pd" |> args_are "M1 its instance" "f d at S d ?y" |> expect "M1 the name" [("pd.ps", "S d ?y")];
val _ = begin "AC" [a, c] |> equal "M2 two lists: two rules" on_thy "P ?x ==> S ?x ?y; P ?x ==> S ?x ?y"
  |> forget |> cmd "pd" |> args_are "M2 the instance of each" "f d at S d ?y | g d d at S d ?y";
(*the instances are made when the merged theory begins*)
val _ = begin "AF" [a, facts] |> args_are "M3 the rule from one theory, the facts from the other" "f (Suc ?u) at S (Suc ?u) ?y | f d at S d ?y"
  |> expect "M3 the names" [("pd.ps", "S d ?y"), ("pv.ps", "S (Suc ?u) ?y")];
val _ = begin "FA" [facts, a] |> args_are "M4 the other order" "f (Suc ?u) at S (Suc ?u) ?y | f d at S d ?y";

(*a source of an attribute with one argument, its value given*)
fun source name value st =
  Attrib.check_src (Toplevel.context_of st)
    (Token.make_src (name, Position.none) [Token.assign (SOME value) (Token.make_string ("arg", Position.none))]);
fun term text st = Token.Term (Proof_Context.read_term_schematic (Toplevel.context_of st) (bq text));
fun add th list st =
  state_of (Context.theory_map (Template_Rules.add_rule {binding = Binding.name "ml", trigger = 1, chain = NONE, list = map (fn src => src st) list} th)
    (Toplevel.theory_of st));
fun source_of name value st = source name (value st) st;
fun M () = begin "ML" [base];
val ps = Global_Theory.get_thm base "ps"; val rr = Global_Theory.get_thm base "rr";
val _ = M () |> label "\nA  add_rule" |> add ps [source_of "put_y" (term "g ?x ?x"), source_of "shows_arg" (term "f ?x")] |> forget |> quiet "template_instantiation pd pv"
  |> args_are "A1 a term over a variable of the theorem" "f (Suc ?u) at S (Suc ?u) (g (Suc ?u) (Suc ?u)) | f d at S d (g d d)"
  |> expect "A1 the instances" [("pd.ml", "S d (g d d)"), ("pv.ml", "S (Suc ?u) (g (Suc ?u) (Suc ?u))")];
val _ = M () |> add (Thm.incr_indexes 3 ps) [source_of "shows_arg" (term "f ?x")] |> forget |> cmd "pd" |> args_are "A2 a theorem over ?x3: the list has ?x" "f d at S d ?y";
val _ = M () |> add rr [source_of "shows_typ" (K (Token.Typ (TVar (("'a", 0), \<^sort>\<open>type\<close>))))] |> forget |> cmd "r0" |> args_are "A3 a type variable of the theorem" "bool at R True ?b";
val _ = M () |> add ps [source_of "shows_arg" (term "f ?y")] |> forget |> cmd "pd" |> args_are "A4 a variable that the trigger premise does not have" "f ?y at S d ?y";
(*an attribute given by ML is a function of the morphism: its term gets the values, alone in the list and beside a term of the
  list; qx is Q ?x, a fact with a variable of the rule's name, and stays as it is*)
fun maps_term text st =
  let val t = Proof_Context.read_term_schematic (Toplevel.context_of st) (bq text); val qx = Global_Theory.get_thm base "qx" in
    Attrib.internal Position.none (fn phi => Thm.declaration_attribute (fn th => fn context =>
      (record context (fn ctxt => Syntax.string_of_term ctxt (Morphism.term phi t) ^ " and " ^
        Syntax.string_of_term ctxt (Thm.prop_of (Morphism.thm phi qx))) th; context)))
  end;
val _ = M () |> add ps [maps_term "g ?x ?x"] |> forget |> cmd "pd" |> args_are "A5 an attribute of Attrib.internal, alone" "g d d and Q ?x at S d ?y";
val _ = M () |> add ps [maps_term "g ?x ?x", source_of "shows_arg" (term "f ?x")] |> forget |> cmd "pd"
  |> args_are "A5 beside a term of the list" "f d at S d ?y | g d d and Q ?x at S d ?y";
(*the form in which Isabelle gives a declaration that knows its morphism, without the theorem*)
val _ =
  let
    val t = Proof_Context.read_term_schematic (Toplevel.context_of (M ())) (bq "g ?x ?x");
    val declaration = Morphism.entity (fn phi => fn context =>
      (record context (fn ctxt => Syntax.string_of_term ctxt (Morphism.term phi t)) Drule.dummy_thm; context));
    val [(_, [src])] = Attrib.internal_declaration Position.none declaration;
  in M () |> add ps [K src] |> forget |> cmd "pd" |> args_are "A6 a declaration of Attrib.internal_declaration, alone" "g d d at TERM _" end;
val _ = summary ();
