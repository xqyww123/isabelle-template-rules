(* re1: an entry that a walk under the limit refuses is not recorded as handed over.  The second package's step at `gr a` gives three entries (count 4 of 6);
   the rules m1, m2 are applied at two of them (count 6); the third, `p3 a`, is refused.  A: from ML, on a theory, then a later rule that fits it;
   B to E: in a proof, a block of a concept, a nested context, a named locale with an interpretation. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val _ = Block.content := [("C", [])];
val lib0 = begin "Lib" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts gr :: `nat => bool` p1 :: `nat => bool` p2 :: `nat => bool` p3 :: `nat => bool` M1 :: `nat => bool` M2 :: `nat => bool` M3 :: `nat => bool` N3 :: `nat => bool` a :: nat"
  |> axioms ["gk: `gr a`", "c1: `gr x ==> p1 x`", "c2: `gr x ==> p2 x`", "c3: `gr x ==> p3 x`", "m1: `p1 x ==> M1 x`", "m2: `p2 x ==> M2 x`", "m3: `p3 x ==> M3 x`", "n3: `p3 x ==> N3 x`"]
  |> x "declare m1 [template] m2 [template] m3 [template]" |> limit 6 |> finish;
val lib =
  Theory.begin_theory ("Lib2", Position.none) [lib0]
  |> Attrib.setup (Binding.name "under5")
      (Scan.succeed (Thm.declaration_attribute (fn th =>
        Forward_Walk.hand_over (SOME Forward_Walk.Under_Limit) (Cpt5.node th) o Template_Record.enter_walk))) ""
  |> Theory.end_theory;
val _ = (Cpt5.ask := false; second_rules lib ["c1", "c2", "c3"]);
fun T () = begin "T" [lib];
fun print st t = oneline (Syntax.string_of_term (Toplevel.context_of st) t);
fun record_of there st =
  if there then Template_Record.get_record (Context.Proof (Toplevel.context_of st))
  else Template_Record.get_record (Context.Theory (Toplevel.theory_of st));
fun tops there st = commas (map (print st) (Template_Record.top_arguments (record_of there st)));
fun arguments there st = commas (sort_strings (map (print st o #1) (Termtab.dest (#arguments (#step (record_of there st))))));
fun lacking there st =
  let val {step = {arguments, ...}, ...} = record_of there st in
    commas (map (print st) (filter_out (Termtab.defined arguments) (Template_Record.top_arguments (record_of there st))))
  end;
fun shows there what st =
 (writeln ("   [" ^ what ^ "] handed over: " ^ tops there st ^ " | arguments: " ^ arguments there st);
  writeln ("   [" ^ what ^ "] handed over without an argument: " ^ (case lacking there st of "" => "none" | s => s)); st);
fun none there name = equal (name ^ ": no fact handed over lacks its argument") (lacking there) "";
val stop_thy = limit_text' "gr a" 6; val stop_proof = limit_text "gr a" 6;
fun count name st = (writeln ("   [" ^ name ^ "] " ^ nat (! Tpl.made) ^ " made; said: " ^
  (case rev (! Walk_Log.warnings) of [] => "nothing" | ws => space_implode " | " ws)); st);

val _ = writeln "\nA  from ML, with the depth \"under the limit\", on a theory; then a rule that fits the refused entry";
val _ = T () |> anew |> x "declare gk [under5]" |> count "A the hand-over" |> shows false "A" |> anew
  |> x "declare n3 [template]" |> count "A the later rule" |> shows false "A after the rule" |> clean "A a later rule ends in no exception"
  |> none false "A" |> limit 20 |> anew |> x "declare gk [under5]" |> count "A with the limit 20 the fact handed over again" |> shows false "A at the end"
  |> equal "A at the end the refused entry has its instances" (commas o bound) "T.gk.Lib.m1: M1 a, T.gk.Lib.m2: M2 a, T.gk.Lib.m3: M3 a, T.gk.Lib.n3: N3 a";

val _ = writeln "\nB  a user's way: in a proof";
val _ = T () |> x "lemma True" |> x "proof -" |> anew |> x "note gk [extract5]" |> count "B the hand-over" |> shows true "B in the proof"
  |> x "note [[forward_app_limit = 20]]" |> anew |> x "note gk [extract5]" |> gives "B with the limit 20 the entry is opened" 1 [] |> shows true "B at the end" |> none true "B" |> clean "B";

val _ = writeln "\nC  a user's way: in a block of a concept (emulated), a command in it, the end, then a rule on the theory";
val _ = T () |> x "concept_block C begin" |> anew |> x "declare gk [extract5]" |> count "C the hand-over in the block" |> shows true "C in the block (what lasts there is the application at level 1, of one layer)" |> shows false "C on the theory"
  |> x "lemma gk2: `gr a` by (rule gk)" |> anew |> cmd "gk2" |> count "C a command in the block" |> shows true "C in the block after the command" |> x "end"
  |> (fn st => (writeln ("   [C] kept under the block: handed over " ^
        commas (map (print st) (maps (Template_Record.top_arguments o #2) (Template_Rules.block_records_of (Context.Theory (Toplevel.theory_of st)))))); st))
  |> anew |> x "declare n3 [template]" |> count "C the later rule" |> shows false "C at the end" |> none false "C" |> clean "C";

val _ = writeln "\nD  a user's way: a nested context with an assumption";
val _ = T () |> x "context fixes n :: nat assumes ax: `n = n` begin" |> anew |> x "declare gk [extract5]" |> count "D the hand-over" |> shows true "D in the context" |> x "end"
  |> shows false "D on the theory" |> anew |> x "declare n3 [template]" |> count "D the later rule" |> none false "D" |> clean "D";

val _ = writeln "\nE  a user's way: a named locale, then an interpretation on the theory and a rule";
val _ = T () |> x "locale L = fixes c :: nat" |> anew |> x "declare (in L) gk [extract5]" |> count "E in the locale" |> shows false "E on the theory"
  |> x "interpretation i: L 0 ." |> count "E the interpretation" |> shows false "E after the interpretation" |> anew |> x "declare n3 [template]" |> count "E the later rule"
  |> none false "E" |> clean "E";
val _ = summary ();
