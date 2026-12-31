(* cb1: a fact handed to the second package by its attribute in `context ... begin`, which has a scope of its own and is not at theory level: the walk is
   under the limit, here 6, opens two of the three entries and says the stop for the third, `p3 a`; a walk of one layer would open all three. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts gr :: `nat => bool` p1 :: `nat => bool` p2 :: `nat => bool` p3 :: `nat => bool` M1 :: `nat => bool` M2 :: `nat => bool` M3 :: `nat => bool` a :: nat"
  |> axioms ["gk: `gr a`", "c1: `gr x ==> p1 x`", "c2: `gr x ==> p2 x`", "c3: `gr x ==> p3 x`", "m1: `p1 x ==> M1 x`", "m2: `p2 x ==> M2 x`", "m3: `p3 x ==> M3 x`"]
  |> x "declare m1 [template] m2 [template] m3 [template]" |> limit 6 |> finish;
val _ = (Cpt5.ask := false; second_rules lib ["c1", "c2", "c3"]);
fun T () = begin "T" [lib];
fun print st t = oneline (Syntax.string_of_term (Toplevel.context_of st) t);
(*the entries at which the context of the state has an argument*)
fun opened st =
  let val {step = {arguments, ...}, ...} = Template_Record.get_record (Context.Proof (Toplevel.context_of st))
  in commas (sort_strings (map (print st o #1) (Termtab.dest arguments))) end;
val all_three = "gr a, p1 a, p2 a, p3 a"; val two = "gr a, p1 a, p2 a";
val stop = limit_text' "gr a" 6;

val _ = writeln "\nA  at theory level: the local theory of the command ends with it; the theory has one layer, nothing said";
val _ = T () |> anew |> x "declare gk [extract5]" |> says "A nothing is said" [] |> clean "A";
val _ = writeln "\nB  in `context begin … end`, no fixed variable and no assumption";
val _ = T () |> x "context begin" |> anew |> x "declare gk [extract5]" |> equal "B what the block has: under the limit" opened two |> says "B the stop is said once" [stop] |> x "end" |> clean "B";
val _ = writeln "\nC  in a block with a fixed variable and an assumption: the table of a context, under the limit";
val _ = T () |> x "context fixes n :: nat assumes ax: `n = n` begin" |> anew |> x "declare gk [extract5]" |> equal "C what the block has: under the limit" opened two
  |> says "C the stop is said once" [stop] |> x "end" |> clean "C";
val _ = writeln "\nD  the same two inside each other";
val _ = T () |> x "context begin" |> x "context begin" |> anew |> x "declare gk [extract5]" |> equal "D no elements, two deep: under the limit" opened two |> says "D the stop is said once" [stop] |> x "end" |> x "end" |> clean "D";
val _ = T () |> x "context begin" |> x "context fixes n :: nat begin" |> anew |> x "declare gk [extract5]" |> equal "D' a fixed variable in the inner one: under the limit" opened two
  |> says "D' the stop is said once" [stop] |> x "end" |> x "end" |> clean "D'";
val _ = writeln "\nE  in a named locale: under the limit, as before";
val _ = T () |> x "locale L = fixes c :: nat" |> x "context L begin" |> anew |> x "declare gk [extract5]" |> equal "E what the locale's context has" opened two |> says "E the stop is said once" [stop]
  |> x "end" |> clean "E";
val _ = writeln "\nF  the theory after a block: one layer, by the application on the theory";
val _ = T () |> x "context begin" |> anew |> x "declare gk [extract5]" |> x "end"
  |> equal "F the theory has all three entries" (fn st => commas (sort_strings (map (print st o #1) (Termtab.dest (#arguments (#step (Template_Record.get_record (Context.Theory (Toplevel.theory_of st))))))))) all_three |> clean "F";
val _ = summary ();
