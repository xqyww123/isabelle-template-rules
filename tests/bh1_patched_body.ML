(* bh1: the form by hand of a fact handed over, in the orders of the rule, the command and the hand-over of another package; what is
   compared are the propositions that the rules have given on the theory *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val fails = Unsynchronized.ref false;
fun failing _ inst =
  if ! fails andalso exists_Const (fn (c, _) => Long_Name.base_name c = "N") (Thm.prop_of inst) then error "hook" else inst;
val lib = begin "Lib" [probe]
  |> x "consts gr :: `nat => bool` pr :: `nat => bool` M :: `nat => bool` N :: `nat => bool` M2 :: `nat => nat => bool` fam :: `nat => nat => nat` c :: nat"
  |> axioms ["w: `gr x`", "law: `gr x ==> M x`", "l0: `gr x ==> N x`", "v: `pr c`", "ch: `pr x ==> gr (fam x y)`", "wv: `gr (fam c y)`", "law2: `gr (fam x y) ==> M2 x y`", "l1: `gr (fam c c) ==> N c`"]
  |> (fn st => state_of (Context.theory_map (Concept.add_post_processing 2 (instance_hook failing)) (Toplevel.theory_of st)))
  |> clean "the base" |> finish;
val _ = Cpt5.ask := false; val _ = Cpt5.rules := [];
val law = x "declare law [template]";
val cpt = x "declare w [extract5]";
fun same name st0 = equal (name ^ ": the instances of the rule declared first") props_of (props_of st0);

val _ = writeln "\nF1  the rule, the other package's hand-over, the command";
val f1 = begin "F1" [lib] |> law |> cpt |> anew |> cmd "w" |> made "F1" 1 |> clean "F1";
val _ = writeln "\nF2  the other package's hand-over, the command, the rule";
val _ = begin "F2" [lib] |> cpt |> cmd "w" |> anew |> law |> made "F2" 1 |> same "F2" f1 |> clean "F2";
val _ = writeln "\nF3  the command, the other package's hand-over, the rule";
val _ = begin "F3" [lib] |> cmd "w" |> cpt |> anew |> law |> made "F3" 1 |> same "F3" f1 |> clean "F3";
val _ = writeln "\nF4  automatic alone: passed over";
val _ = begin "F4" [lib] |> cpt |> anew |> law |> made "F4" 0 |> clean "F4";

val _ = writeln "\nH1  a rule whose instance fails in a hook: it, the rule, the other package's hand-over and the command, the hook mended, the command";
val _ = fails := true;
val h1 = begin "H1" [lib] |> x "declare l0 [template]" |> law |> cmd "w" |> cpt |> (fn st => (fails := false; st)) |> cmd "w" |> clean "H1";
val _ = writeln "\nH2  the same, the rule after the two";
val _ = fails := true;
val h2 = begin "H2" [lib] |> x "declare l0 [template]" |> cmd "w" |> cpt |> (fn st => (fails := false; st)) |> law |> same "H2" h1 |> clean "H2";

val _ = writeln "\nV1  a fact reached before by the walk of another fact that is automatic: the rule first";
val v1 = begin "V1" [lib] |> x "declare ch [template_chain!] l1 [template]" |> x "declare law2 [template]" |> x "declare v [extract5]" |> cmd "wv" |> clean "V1";
val _ = writeln "\nV2  the rule last";
val _ = begin "V2" [lib] |> x "declare ch [template_chain!] l1 [template]" |> x "declare v [extract5]" |> cmd "wv" |> anew |> x "declare law2 [template]" |> made "V2" 1 |> same "V2" v1 |> clean "V2";

val _ = Block.content := [("C", [])];
val blk = exec "concept_block C begin";
val _ = writeln "\nB1  in a block of a concept: the rule first";
val b1 = begin "B1" [lib] |> law |> blk |> cpt |> cmd "w" |> x "end" |> clean "B1";
val _ = writeln "\nB2  the rule last";
val _ = begin "B2" [lib] |> blk |> cpt |> cmd "w" |> x "end" |> anew |> law |> made "B2" 1 |> clean "B2"
  |> equal "B2: the instances by name" (commas o map (unprefix "B2.") o bound) (commas (map (unprefix "B1.") (bound b1)));

val _ = writeln "\nM   automatic in an ancestor, the command in one of two parents, the rule in the merge, in both orders";
val ma = begin "MA" [lib] |> cpt |> finish;
val mb = begin "MB" [ma] |> cmd "w" |> finish;
val mc = begin "MC" [ma] |> x "declare l0 [template]" |> finish;
val _ = begin "MD" [mb, mc] |> anew |> law |> made "M B C" 1 |> clean "M B C";
val _ = begin "ME" [mc, mb] |> anew |> law |> made "M C B" 1 |> clean "M C B";
val _ = summary ();
