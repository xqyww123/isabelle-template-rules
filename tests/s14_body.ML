(* s14: deletion of a rule in a block *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "axiomatization R0 :: `nat => bool` and W :: `nat => bool` and V :: `nat => bool` where law: `R0 x ==> W x` and lawt: `V x ==> W x`" |> finish;
fun T () = begin "T" [st0]; val out = x "end";
fun rules name want st = equal name lists_here want st;
val blk = x "context fixes p :: nat assumes h: `R0 p` begin"; val l = x "lemma l [template [intro]]: `W p` by (rule law[OF h])";
(*in an unnamed block whose assumption is the rule's trigger premise, declare l [template del] removes the rule in the block, in nested blocks and in a proof there;
  declare l [template del, template [simp]] leaves the new list alone active at once, not only after `end`*)
val _ = T () |> label "\nA  del in the block" |> blk |> l |> rules "A the lemma" "[intro]" |> x "declare l [template del]" |> rules "A after del" "" |> out |> clean "A" |> equal "A after end" lists_thy "";
val _ = T () |> label "\nB  replacement" |> blk |> l |> x "declare l [template del, template [simp]]" |> rules "B in the block" "[simp]" |> out |> clean "B" |> equal "B after end" lists_thy "[simp]";
val _ = T () |> label "\nE  two assumptions, the second the trigger; del in a nested block" |> x "context fixes p q :: nat assumes h: `R0 p` and k: `V q` begin" |> x "lemma l [template on `V _` [intro]]: `W p` by (rule law[OF h])" |> rules "E the lemma" "[intro]"
  |> x "context fixes r :: nat begin" |> x "declare l [template del]" |> rules "E the inner block" "" |> out |> rules "E the outer block" "" |> out |> clean "E" |> equal "E after end" lists_thy "";
val _ = T () |> label "\nF  del in a proof in the block" |> blk |> l |> x "lemma `W p`" |> x "proof -" |> x "note l [template del]" |> rules "F in the proof" "" |> x "show ?thesis by (rule l)" |> x "qed" |> clean "F" |> rules "F after the proof" "[intro]";
(*a rule of the theory deleted inside a block with an assumption is back after `end`*)
val _ = T () |> label "\nD  a rule of the theory" |> x "lemma t [template [intro]]: `V x ==> W x` by (rule lawt)" |> blk |> rules "D in the block" "[intro]" |> x "declare t [template del]" |> rules "D after del" "" |> out |> clean "D" |> equal "D after end" lists_thy "[intro]";
(*the ML function del_rule takes the theorem as given*)
val _ = T () |> label "\nX  del_rule from ML takes the theorem as given" |> blk |> l |> (fn st =>
  let val ctxt = Toplevel.context_of st; val r = the_single (Tpl.rules_of (Context.Proof ctxt)); val th = Proof_Context.get_thm ctxt "l";
      fun left th = length (Tpl.rules_of (Tpl.del_rule {name = NONE, trigger = #trigger r, chain = NONE, list = #list r} th (Context.Proof ctxt)));
  in verdict "X the lemma as it stands: the rule stays" (left th = 1); verdict "X the rule's theorem: removed" (left (Thm.transfer (Proof_Context.theory_of ctxt) (#th r)) = 0); st end);
val _ = summary ();
