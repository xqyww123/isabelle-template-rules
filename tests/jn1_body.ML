(* jn1: the join of the record at a merge: of the hand-ons of one node that two parents have each once, by the first import, in the order of the first hand-on,
   the rules with "!" joined; an entry of a common ancestor that neither parent changed is the ancestor's value after the merge *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => bool` S :: `nat => bool` RA :: `nat => bool` RB :: `nat => bool` U :: `nat => bool` V :: `nat => bool` a :: nat"
  |> x "axiomatization where p: `P a` and u: `U a` and s0: `P x ==> S x` and q1: `P x ==> Q x` and q2: `P x ==> Q a` and ra: `P x ==> RA x` and rb: `P x ==> RB x` and uv: `U x ==> V x`"
  |> x (dec "s0" "template_chain") |> x (dec "uv" "template_chain") |> cmd "p" |> cmd "u" |> clean "the base" |> finish;
val ta = begin "TA" [base] |> x (dec "q1" "template_chain!") |> x (dec "ra" "template_chain") |> clean "TA" |> finish;
val tb = begin "TB" [base] |> x (dec "rb" "template_chain") |> x (dec "q2" "template_chain!") |> clean "TB" |> finish;
fun record thy = Template_Record.get_record (Context.Theory thy);
fun node thy (r: Forward_Walk.record) t =
  the (Forward_Walk.Node_Table.lookup (#nodes r) (Forward_Walk.templatesN, HOLogic.mk_Trueprop (Syntax.read_term_global thy t)));
fun hands_in thy r = #handed (node thy r "P a") |> map (fn {node = {fact, ...}, bangs, ...} =>
  oneline (Syntax.string_of_term_global thy (Thm.prop_of fact)) ^ " (" ^ nat (length bangs) ^ ")") |> commas;
fun hands st = let val thy = Toplevel.theory_of st in hands_in thy (#walk (record thy)) end;
fun shows name e s = (writeln ("      " ^ s); verdict name (s = e));
val _ = shows "TA" "S a (0), Q a (1), RA a (0)" (hands_in ta (#walk (record ta)));
val _ = shows "TB" "S a (0), RB a (0), Q a (1)" (hands_in tb (#walk (record tb)));
fun join (thy1, thy2) = Forward_Walk.join_record (#walk (record thy1), #walk (record thy2));
val _ = shows "the join, TA TB" "S a (0), Q a (2), RA a (0), RB a (0)" (hands_in ta (join (ta, tb)));
val _ = shows "the join, TB TA" "S a (0), RB a (0), Q a (2), RA a (0)" (hands_in ta (join (tb, ta)));
fun merged name parents e = begin name parents |> clean name |> equal name hands e;
val m1 = merged "M1" [ta, tb] "S a (0), Q a (2), RA a (0), RB a (0)";
val m2 = merged "M2" [tb, ta] "S a (0), RB a (0), Q a (2), RA a (0)";
val _ = verdict "the entry of the common ancestor" (pointer_eq (node base (#walk (record base)) "U a", node base (#walk (record (Toplevel.theory_of m1))) "U a"));
(*the command again at the fact: nothing is doubled*)
val _ = m1 |> cmd "p" |> clean "the command again" |> equal "the command again" hands "S a (0), Q a (2), RA a (0), RB a (0)";
val _ = summary ();
