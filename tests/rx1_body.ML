(* rx1: what the theory gets of a fact that a block-only interpretation has brought with its record, where the command in the block settles a rule at it:
   the counts, the argument opened, the form, the completion *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` R1 :: `nat => bool` R2 :: `nat => bool` R3 :: `nat => bool` a :: nat"
  |> axioms ["f: `A a`", "ca: `A x ==> B x`", "cb: `B x ==> C x`", "r1: `A x ==> R1 x`", "r2: `B x ==> R2 x`", "r3: `C x ==> R3 x`"]
  |> x "declare ca [template_chain] cb [template_chain]" |> clean "the base" |> finish;

(*of the theory's own record*)
fun print st t = oneline (Syntax.string_of_term_global (Toplevel.theory_of st) t);
fun record st = Template_Record.get_record (Context.Theory (Toplevel.theory_of st));
fun reached st =
  Termtab.dest (#reached (#walk (record st))) |> map (fn (key, (_, roots)) => print st key ^ ": " ^ commas (map (print st) (Termtab.keys roots))) |> sort_strings |> space_implode "; ";
fun opened st = Termtab.keys (#arguments (#step (record st))) |> map (print st) |> sort_strings |> commas;
fun is_saturated st = Termtab.exists (fn (_, {saturated, ...}: Forward_Walk.fact_entry) => is_some saturated) (#facts (#walk (record st)));

val _ = begin "T" [base] |> silent |> x "locale L = fixes c :: nat"
  (*the saturated form gives `B a` and `C a`; nothing handed over in a named locale is completed on the theory, a fact of the theory included*)
  |> x "context L begin" |> cmd "(saturated 9) f" |> x "end" |> made "in the locale" 2 |> equal "nothing on the theory" reached ""
  (*the command makes something there, for a rule that the locale has not met*)
  |> x "context begin" |> x "interpretation i: L 0 sorry" |> expect "in the block" [("i.f.ca", "B a")] |> x "declare r1 [template]" |> silent |> cmd "f" |> made "the command in the block: the new rule alone" 1 |> x "end"
  (*written is the argument at which the walk settled a rule, with that rule and its set of facts*)
  |> equal "the argument opened" opened "A a"
  (*what the walk did not settle is not written, though the record in the block has more of the fact: not `B a` and `C a`*)
  |> equal "what f reaches" reached "A a: A a"
  (*the command in the block was of the default form*)
  |> check "f is not saturated on the theory" (not o is_saturated)
  (*r2 fits `B a` alone: declared later it makes nothing, and the command at `f` on the theory makes `f.ca`*)
  |> silent |> x "declare r2 [template]" |> made "a rule declared later that fits B a" 0 |> expect "after the completion" [("f.ca", undef), ("f.r2", undef), ("f.ca.r2", undef)]
  |> equal "the instances on the theory" (space_implode "; " o bound) ""
  (*r3 fits `C a` alone*)
  |> silent |> x "declare r3 [template]" |> made "a rule that fits C a" 0
  |> silent |> cmd "f" |> made "the command on the theory: the rest of the first layer" 1 |> expect "after the command" [("f.ca", "B a"), ("f.ca.r2", undef)] |> clean "every step";
val _ = summary ();
