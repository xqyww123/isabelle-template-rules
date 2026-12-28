(* p2: an error while the list of a rule is read, also in the places where the first application is not the last:
   a lemma in an unnamed block whose list names a fact of the block (Isabelle reads the text again at the theory), and a bundle *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


fun rules st = (List.app (fn r => writeln ("      rule " ^ string_of_int (#trigger r) ^ ": " ^ show (Toplevel.context_of st) (Thm.transfer (Toplevel.theory_of st) (#th r)) ^ "  name " ^ #last r ^ "  list " ^ commas (map (#1 o Token.name_of_src) (#list r)))) (Tpl.rules_of (Context.Proof (Toplevel.context_of st))); writeln ("      " ^ string_of_int (length (Tpl.rules_of (Context.Proof (Toplevel.context_of st)))) ^ " rules here"); st);
val st0 = begin "T" [Theory.end_theory (Context.the_global_context ())]
  |> exec "axiomatization A :: \"nat \<Rightarrow> bool\" and B :: \"nat \<Rightarrow> bool\" and S :: \"nat \<Rightarrow> bool\" where ab: \"A x \<Longrightarrow> B x\" and sc: \"S 0\" and asb: \"A x \<Longrightarrow> S y \<Longrightarrow> B x\"";
fun count st = string_of_int (length (Tpl.rules_of (Context.Proof (Toplevel.context_of st))));
fun wrong n = fails_with n "the attribute list";
val _ = st0
  |> wrong "[where x = 0]" "declare ab [template [where x = 0]]" |> wrong "[OF sc]" "declare ab [template [OF sc]]"
  |> wrong "[THEN sc]" "declare ab [template [THEN sc]]" |> wrong "[OF nofact]" "declare ab [template [OF nofact]]"
  |> fails "[nosuchattribute]" "declare ab [template [nosuchattribute]]"
  |> wrong "[where z = 0]" "declare asb [template [where z = 0]]" |> passes "[where y = 0]" "declare asb [template [where y = 0]]";
(*a lemma in an unnamed block whose list names a fact of the block: "Undefined fact" at that lemma, as for every
  attribute*)
val asb2 = "lemma asb2 [template on \"A x\" [OF pos]]: \"A x \<Longrightarrow> S y \<Longrightarrow> B x\" by (rule asb)";
val in_block = st0 |> exec "context fixes c :: nat assumes pos: \"S c\" begin";
val _ = in_block |> fails_with "a lemma in a block, [OF pos]" "Undefined fact: \"pos\"" asb2;
(*lemmas and declare read the list once, and the theory's copy gets it as read in the block: `pos` is there the block's own theorem, with the hypothesis S c: an error at the command; a fact that
  does not rest on the block passes*)
val _ = in_block |> fails_with "lemmas in a block, [OF pos]" "uses the fact   \"S c\" which depends on this context; the rule cannot be kept outside it" "lemmas asb3 [template on \"A x\" [OF pos]] = asb"
  |> equal "lemmas, no rule in the block" count "0"
  |> passes "lemmas in a block, a fact of the theory in the list" "lemmas asb4 [template on \"A x\" [OF sc]] = asb"
  |> equal "lemmas, one rule in the block" count "1" |> rules
  |> exec "end" |> equal "lemmas, one rule after end" count "1" |> rules;
(*a bundle: the error comes at its definition*)
val _ = st0 |> fails "a bundle with a wrong list" "bundle bb = ab [template [OF nofact]]";
val _ = summary ();
