(* ca: what the attribute "received" of checks.ML, which collects what it receives, has received from the list of a rule in each kind of context.
   The checks themselves run at the end of every body. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe] |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` a :: nat e :: nat"
  |> x "axiomatization where ha: `A a` and ab: `A x ==> B x` and bc: `B x ==> C x`" |> finish;
fun T name = begin name [lib] |> x "declare [[quick_and_dirty = true]]";
val rules = x "declare ab [template_chain! [received]] bc [template [simp, received]]";
val ha = cmd "ha";
fun received_in context =
  Termset.dest (Checks.received context) |> map (oneline o Syntax.string_of_term (Config.put show_markup false (Context.proof_of context)))
  |> sort_strings |> commas;
fun here st = received_in (Context.Proof (Toplevel.context_of st));
fun on_thy st = received_in (Context.Theory (Toplevel.theory_of st));

val _ = T "T1" |> label "\nA  a theory" |> rules |> ha |> equal "A the rules, the command" on_thy "B a, C a";
val _ = T "T1" |> ha |> equal "A the command alone" on_thy "" |> rules |> equal "A the command, the rules" on_thy "B a, C a";

val ta = T "TA" |> rules |> finish; val tb = T "TB" |> ha |> finish;
val _ = begin "TC" [ta, tb] |> label "\nM  a merge" |> equal "M the rules, the command" on_thy "B a, C a";
val _ = begin "TC" [tb, ta] |> equal "M the command, the rules" on_thy "B a, C a";

(*the list acts in the block and, on the exported instance, after its end*)
val _ = T "T1" |> label "\nB  a block with an assumption" |> rules |> x "context fixes n :: nat assumes h: `A n` begin" |> cmd "h"
  |> equal "B in the block" here "B n, C n" |> x "end" |> clean "B" |> equal "B after the end" on_thy "A ?n ==> B ?n, A ?n ==> C ?n";

val _ = T "T1" |> label "\nL  a named locale" |> rules |> x "locale L = fixes n :: nat assumes h: `A n`" |> cmd "(in L) h"
  |> equal "L on the theory" on_thy "" |> x "context L begin" |> equal "L in the locale" here "B n, C n" |> x "end"
  |> x "interpretation i: L a by standard (rule ha)" |> clean "L" |> equal "L an interpretation" on_thy "B a, C a";
val _ = T "T1" |> x "locale L = fixes n :: nat assumes h: `A n`" |> rules |> cmd "(in L) h" |> x "lemma True" |> x "proof -"
  |> x "interpret i: L a by standard (rule ha)" |> clean "L" |> equal "L in a proof that interprets it" here "B a, C a";

val _ = T "T1" |> label "\nP  a proof" |> rules |> x "lemma True" |> x "proof -" |> x "have g: `A e` sorry" |> x "note g [apply_templates]"
  |> equal "P in the proof" here "B e, C e" |> x "show ?thesis .." |> x "qed" |> clean "P" |> equal "P on the theory" on_thy "";
val _ = summary ();
