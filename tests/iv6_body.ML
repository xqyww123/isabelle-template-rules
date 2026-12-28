(* iv6: a type variable that the text of a list has of its own is not one of the rule's; a rule whose trigger premise is an
   assumption of an unnamed block *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
(*rrb is R ?a ?a ==> R ?a ?b over ?'b; K is K :: 'a itself => bool, and nothing in the list says at which type*)
fun T' () = T () |> x "axiomatization where rrb: `R (a::'b) a ==> R a b`";
val _ = T' () |> label "\nT  a type variable of the text's own"
  |> x "lemmas s13 [template [shows_ty `K`]] = rrb" |> forget |> cmd "r0" |> args_are "T1 a rule over ?'b" "K :: ?'a itself => bool at R True ?b"
  |> x "lemmas s14 [template [shows_typ `'b list`]] = rrb" |> forget |> cmd "r1" |> args_are "T2 the rule's type variable by its name" "K :: ?'a itself => bool at R 0 ?b | nat list at R 0 ?b";
val _ = T' () |> x "lemmas s15 [template [shows_ty `K`]] = rr" |> forget |> cmd "r0" |> args_are "T3 a rule over ?'a" "K :: ?'b itself => bool at R True ?b";
val _ = T' () |> x "context fixes w :: nat begin" |> x "lemmas s16 [template [shows_ty `K`]] = rrb" |> x "end" |> forget |> cmd "r0"
  |> args_are "T4 in an unnamed block" "K :: ?'a itself => bool at R True ?b";
(*in the block the rule is P x ==> S x ?y with the block's x, on the theory P ?x ==> S ?x ?y; the theory's copy would keep f x*)
val _ = T' () |> label "\nG  the trigger premise is an assumption of an unnamed block" |> x "context fixes x :: nat assumes a: `P x` begin"
  |> no "G1 a term with the block's variable" ("uses the term   `f x` which depends on this context" |> bq) "lemma g1 [template on `P x` [shows_arg `f x`]]: `S x y` by (rule ps[OF a])"
  |> ok "G2 without the list" "lemma g2: `S x y` by (rule ps[OF a])" |> x "end"
  |> ok "G3 after the block the variable is the rule's" "declare g2 [template on `P x` [shows_arg `f x`]]" |> forget |> cmd "pd"
  |> args_are "G3 its instance" "f d at S d ?y";
val _ = summary ();
