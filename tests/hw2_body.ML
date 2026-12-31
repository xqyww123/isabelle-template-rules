(* hw2: hand_on where no walk runs, on a theory: each entry is a fact handed over to the templates, with its first layer,
   under the name of the fact given; where the record has that fact as an argument, under what the argument is named after;
   the index of a name hint stays; a rule declared later reaches the entry; no node stands above it. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts K :: `nat => bool` A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` LA :: `nat => bool` LB :: `nat => bool` LC :: `nat => bool` a :: nat"
  |> axioms ["k0: `K a`", "ea: `A a`", "eb: `B a`", "ec: `C a`", "la: `A x ==> LA x`", "lb: `B x ==> LB x`", "lc: `C x ==> LC x`", "ab: `A x ==> B x`"]
  |> x "lemmas kk = ea eb" |> finish;
fun T () = begin "T" [lib];
fun thms st name = Proof_Context.get_thms (Toplevel.context_of st) name;
fun on_thy f st = state_of (Context.theory_map f (Toplevel.theory_of st));
fun hand_on fact qual entries st =
  on_thy (Template_Rules.hand_on
    {fact = fact st, name = NONE, qualifier = if qual = "" then Binding.empty else Binding.name qual} (maps (thms st) entries)) st;
fun the_thm name st = the_single (thms st name);
fun kinds st =
  commas (sort_distinct string_ord (map (#1 o #1)
    (Forward_Walk.Node_Table.dest (#nodes (#walk (Template_Rules.record_of (Context.Theory (Toplevel.theory_of st))))))));
fun tops st = commas (sort_strings (map (oneline o Syntax.string_of_term_global (Toplevel.theory_of st)) (Tpl.tops (Context.Theory (Toplevel.theory_of st)))));

val _ = writeln "\nA  an entry under a fact, with a qualifier: its first layer, the name, the record";
val _ = T () |> x "declare la [template] ab [template_chain]" |> zero |> hand_on (the_thm "k0") "add" ["ea"]
  |> made "A one instance and the chain rule's, whose result is not opened" 2 |> expect "A" [("k0.add.la", "LA a"), ("k0.add.ab", "B a")]
  |> equal "A the kinds of the nodes" kinds "templates" |> equal "A the facts handed over to the templates" tops "A a" |> clean "A";
val _ = writeln "\nB  a rule declared later reaches the entry";
val _ = T () |> zero |> hand_on (the_thm "k0") "" ["eb"] |> made "B nothing yet" 0 |> x "declare lb [template]" |> made "B the completion" 1
  |> expect "B" [("k0.lb", "LB a")] |> clean "B";
val _ = writeln "\nC  an entry under an entry: under what that argument is named after, with its qualifiers";
val _ = T () |> x "declare la [template] lc [template]" |> zero |> hand_on (the_thm "k0") "add" ["ea"] |> hand_on (the_thm "ea") "" ["ec"]
  |> made "C" 2 |> expect "C" [("k0.add.la", "LA a"), ("k0.add.lc", "LC a")] |> equal "C the facts handed over to the templates" tops "A a, C a" |> clean "C";
val _ = writeln "\nD  the name of the fact by its name hint, with the index";
val _ = T () |> x "declare lb [template]" |> zero |> hand_on (fn st => nth (thms st "kk") 1) "" ["eb"] |> made "D" 1 |> expect "D" [("kk_2.lb", "LB a")] |> clean "D";
val _ = T () |> x "declare lb [template]" |> zero
  |> hand_on (fn st => Thm.put_name_hint ("Lib.kk", 2) (Drule.zero_var_indexes (the_thm "eb" st RS @{thm asm_rl}))) "" ["eb"]
  |> made "D' the hint put on a theorem without one" 1 |> expect "D'" [("kk_2.lb", "LB a")] |> clean "D'";
val _ = summary ();
