(* b: three cases that have nothing to do with each other.  B1: what a node that is now dropped handed on in earlier walks is taken up.  B3: whether a
   block has something due is asked of the theory, with the theory's table of dest rules (here a dest rule that the block alone has, by notes in its header).
   D1: template_argument_dest in the list of a template rule. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [Element.Fixes [(Binding.name "S", SOME "nat", NoSyn)], Element.Assumes [((Binding.name "ax", []), [("mon S", [])])],
  Element.Notes ("", [((Binding.empty, [Token.make_src ("template_argument_dest", Position.none) []]), [(Facts.named "IntD1", [])])])])];
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` L :: `nat => bool` Q :: `nat => bool` P :: `nat => bool` N :: `nat => bool` M :: `nat => nat set => bool` R :: `nat => nat => bool` Sa :: `nat set` Tb :: `nat set` a0 :: nat c0 :: nat mon :: `nat => bool`"
  |> x "axiomatization where chA: `A x ==> B x` and lawB: `B x ==> L x` and lawB2: `B x ==> Q x` and t2: `A 1 & A 2` and mem_r: `(x::nat) : X ==> M x X` and toN: `x : Sa ==> N x` and fa: `a0 : Sa Int Tb` and pa: `P a0` and rnd: `R c0 y ==> R y c0` and mk: `P x ==> y : Sa Int Tb ==> y : Sa`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
val d = " [template_argument_dest]"; val dl = " [template_argument_dest del]";
val slow = "Failed to take the following template argument apart   \"A 1 & A 2\" after 0 dest steps in a row (template_argument_dest_limit = 0); no template rule is applied to it. It stopped at   \"A 1 & A 2\"";

(*B1*)
val _ = T () |> label "\nB1  in a proof: a fact opened, then the table at fault, a rule declared, the fact again" |> x "declare chA [template_chain] lawB [template]" |> x "lemma True proof -" |> zero
  |> x "note t2 [apply_templates]" |> made "B1 first" 4 |> x "note [[template_argument_dest_limit = 0]]" |> x "note lawB2 [template]" |> zero |> x "note t2 [apply_templates]"
  |> said "B1 the warning" [slow] |> made "B1 what it handed on before is taken up" 2 |> expect "B1 the instances" [("t2.lawB2", "Q 1"), ("t2.lawB2'", "Q 2")];
val _ = T () |> label "\nB1'  on a theory, a saturated fact: a rule declared while the table is at fault" |> x "declare chA [template_chain] lawB [template]" |> zero |> cmd "(saturated) t2" |> made "B1' first" 4
  |> x "declare [[template_argument_dest_limit = 0]]" |> zero |> x "declare lawB2 [template]" |> said "B1' the warning of the completion" [slow] |> made "B1' the completion goes on below the dropped fact" 2;

(*D1*)
val _ = T () |> label "\nD1  template_argument_dest in the list of a template rule" |> x "declare mem_r [template]" |> cmd "fa" |> zero |> ok "D1 the declaration" "declare mk [template [template_argument_dest]]" |> made "D1 nothing yet" 0
  |> cmd "pa" |> clean "D1" |> made "D1 the instance, and the completion at the table" 2 |> equal "D1" props_of "?y : Sa Int Tb ==> ?y : Sa, M a0 (Sa Int Tb), M a0 Sa"
  |> equal "D1 the table" (fn st => commas (map (show (Toplevel.context_of st)) (drop 5 (Template_Rules.dest_rules_of (Context.Theory (Toplevel.theory_of st)))))) "?y : Sa Int Tb ==> ?y : Sa";
val _ = T () |> label "\nD1'  in a proof" |> x "declare mem_r [template] mk [template [template_argument_dest]]" |> x "lemma True proof -" |> zero |> x "note pa [apply_templates] fa [apply_templates]" |> made "D1' the dest rule first" 2
  |> expect "D1'" [("fa.mem_r", "M a0 Sa")];

(*B3*)
fun opened name n st = (writeln ("      openings " ^ nat (! Block.openings)); verdict (name ^ ": " ^ nat n ^ " openings") (! Block.openings = n); Block.openings := 0; st);
val _ = T () |> label "\nB3  a dest rule that the block alone has (the emulation: notes in the block's header)" |> x "declare mem_r [template]" |> x "concept_block C begin" |> x "lemma kk: `S : Sa Int Tb` sorry" |> x "template_instantiation kk" |> out
  |> expect "B3 the block's instance, of the part" [("C.kk.mem_r", "mon ?S ==> M ?S Sa")] |> opened "B3" 0 |> zero |> x "declare toN [template]" |> made "B3 a rule that fits the part alone: asked of the theory, nothing is due" 0 |> opened "B3 the block is not opened" 0;

val _ = summary ();
