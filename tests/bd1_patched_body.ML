(* bd1: a declaration in a block of a concept: concept applies the attribute to the theorem that it stores, in the theory and at every level;
   so the block has the theory's rule, also in an unnamed context inside it, and `del` removes it. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("M S", [])])]])];
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty]]" |> x "consts M :: `nat => bool` A :: `nat => nat => bool` B :: `nat => nat => bool`"
  |> x "axiomatization where ab: `A x y ==> B x y`" |> finish;
fun both name e st = st |> equal (name ^ ", in the block") here e |> equal (name ^ ", on the theory") on_thy e;
fun dests_in context = Template_Rules.dest_rules_of context |> map (fn th => show (Context.proof_of context) (Thm.transfer'' context th)) |> filter (String.isSubstring "B ");
fun dests name e st = st |> equal (name ^ ", in the block") (fn st => space_implode "; " (dests_in (Context.Proof (Toplevel.context_of st)))) e
  |> equal (name ^ ", on the theory") (fn st => space_implode "; " (dests_in (Context.Theory (Toplevel.theory_of st)))) e;
val lem = "A S x ==> B S x";
fun lemma_ n a = x ("lemma " ^ n ^ " [" ^ a ^ "]: `" ^ lem ^ "` by (rule ab)");
val _ = begin "T1" [base] |> label "\n1  in the block" |> x "concept_block C begin"
  |> lemma_ "v" "template on `M _`" |> both "1 the premise of the block" "[| M ?S; A ?S ?x |] ==> B ?S ?x" |> x "declare v [template del]" |> both "1 del" ""
  |> lemma_ "u" "template on `A S x`" |> both "1 its own premise" "2: [| M ?S; A ?S ?x |] ==> B ?S ?x" |> x "declare u [template del]" |> both "1 del again" ""
  |> no "1 the error has the stored form" "fits no premise of the template rule   \"[| M ?S; A ?S ?x |] ==> B ?S ?x\"" ("lemma w [template on `B S x`]: `" ^ lem ^ "` by (rule ab)")
  |> x "declare ab [template]" |> x "end" |> equal "1 after end" on_thy "A ?x ?y ==> B ?x ?y";
val nested = "[| M ?S; A ?k ?k; A ?S ?x |] ==> B ?S ?x";
val _ = begin "T2" [base] |> label "\n2  in an unnamed context inside the block" |> x "concept_block C begin" |> x "context fixes k assumes k: `A k k` begin"
  |> lemma_ "v" "template on `M _`" |> both "2 the premise of the block" nested |> x "declare v [template del]" |> both "2 del" ""
  |> lemma_ "u" "template on `A S x`" |> both "2 its own premise" ("3: " ^ nested) |> x "end" |> both "2 after the end of the context" ("3: " ^ nested) |> x "end";
val _ = begin "T3" [base] |> label "\n3  a dest rule" |> x "concept_block C begin" |> x "context fixes k assumes k: `A k k` begin"
  |> lemma_ "v" "template_argument_dest" |> dests "3 the dest rule" nested |> x "declare v [template_argument_dest del]" |> dests "3 del" "" |> x "end" |> x "end";
val _ = summary ();
