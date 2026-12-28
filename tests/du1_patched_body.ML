(* du1: what a block of a concept or a merge has due through the record of another part: single cases, each held against the order in which the rules come
   first.  An argument stands in the record of the part whose walk reached it alone; a saturated fact has to be completed also where the argument that
   is lacking lies behind one that it has reached. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ix_scen.ML");
val _ = writeln "BODY";
fun T () = begin "T" [scen] |> silent;
fun blk text = x ("concept_block K begin " ^ text ^ " end");
fun R30 st = filter (String.isSubstring "R 3 (s a)") (given_of st |> distinct (op =)) @ filter (String.isSubstring "R 3 (s a)") (bound st);
fun show_it name st = (writeln ("   " ^ name ^ ": given " ^ commas (R30 st) ^ "; all given " ^ commas (sort_distinct string_ord (given_of st)));
  verdict (name ^ ": R 3 (s a) is made") (exists (String.isSubstring "R 3 (s a)") (map #2 [("", commas (bound st))])); Tpl.reset (); st);
val _ = writeln "\nP   the theory has A a in the default form, the block has it saturated";
val c1b = x "declare c1 [template_chain!]"; val c2 = x "declare c2 [template_chain]"; val r3 = x "declare r3 [template]";
val _ = T () |> c1b |> c2 |> r3 |> cmd "f1" |> blk "template_instantiation (saturated 9) f1" |> show_it "P0 the rules first" |> clean "P0";
val _ = T () |> c1b |> r3 |> cmd "f1" |> blk "template_instantiation (saturated 9) f1" |> c2 |> show_it "P1 c2 late, at an argument that only the theory's record has" |> clean "P1";
val _ = T () |> r3 |> blk "template_instantiation (saturated 9) f1" |> cmd "f1" |> c1b |> c2 |> show_it "P2 the block first, c1 and c2 late" |> clean "P2";
val _ = T () |> r3 |> cmd "f1" |> blk "template_instantiation (saturated 9) f1" |> c1b |> c2 |> show_it "P3 the theory first, c1 and c2 late" |> clean "P3";
val _ = writeln "\nS   the block shares no fact with the theory, but an argument";
(* the theory's own fact f7: B b; the block's f6' : A b saturated, chain c1: A b ==> B b; c2 late *)
val scen2 = begin "Scen2" [scen] |> x "declare [[quick_and_dirty = true]]" |> x "lemma ab: `A b` sorry" |> finish;
fun T2 () = begin "T" [scen2] |> silent;
fun show_b name st = (writeln ("   " ^ name ^ ": " ^ commas (bound st)); verdict (name ^ ": R 3 (s b) is made") (String.isSubstring "R 3 (s b)" (commas (bound st))); Tpl.reset (); st);
val _ = T2 () |> c1b |> r3 |> c2 |> cmd "f7" |> blk "template_instantiation (saturated 9) ab" |> show_b "S0 the rules first" |> clean "S0";
val _ = T2 () |> c1b |> r3 |> cmd "f7" |> blk "template_instantiation (saturated 9) ab" |> c2 |> show_b "S1 c2 late, met at B b on the theory" |> clean "S1";
val _ = writeln "\nM   a merge: one parent has the rules and A a in the default form, the other A a saturated and no chain rule";
val a = begin "A" [scen] |> c1b |> c2 |> r3 |> cmd "f1" |> finish;
val b = begin "B" [scen] |> r3 |> cmd "(saturated 9) f1" |> finish;
val _ = begin "M1" [a, b] |> show_it "M1" |> clean "M1";
val _ = begin "M2" [b, a] |> show_it "M2 the other order" |> clean "M2";
val _ = begin "M0" [a] |> cmd "(saturated 9) f1" |> show_it "M0 the rules first";
val _ = writeln "\nL   the argument that is lacking lies behind one that the fact has reached";
val _ = T () |> c2 |> r3 |> cmd "f1" |> blk "template_instantiation (saturated 9) f1" |> c1b |> show_it "P4 c1! late, c2 and r3 early" |> clean "P4";
val _ = T () |> c2 |> r3 |> c1b |> cmd "f1" |> blk "template_instantiation (saturated 9) f1" |> show_it "P4' the rules first" |> clean "P4'";
val _ = writeln "\n    and at a merge";
val c0 = begin "C0" [scen] |> c2 |> r3 |> finish;
val a = begin "A" [c0] |> c1b |> cmd "f1" |> finish;
val b = begin "B" [c0] |> cmd "(saturated 9) f1" |> finish;
val _ = begin "M3" [a, b] |> show_it "M3 c1! new to the parent with the saturated fact, c2 and r3 in both" |> clean "M3";
val _ = begin "M4" [b, a] |> show_it "M4 the other order" |> clean "M4";
val _ = summary ();
