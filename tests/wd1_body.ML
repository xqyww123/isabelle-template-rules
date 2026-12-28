(* wd1: the width that a walk records of an argument with two nodes on one way: another package's node and the template node; next to
  each other, with another argument between them, and below the fact handed over.  A width is what the walk counted under the argument,
  so that of a fact handed over once is the count that its walk ended with. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
fun width name th n st =
  let
    val context = Context.Proof (Toplevel.context_of st);
    val w = Walk_Log.width context (Walk.key_of (Proof_Context.get_thm (Context.proof_of context) th));
  in
    writeln ("      the width of " ^ th ^ ": " ^ nat w ^ (if w = n then "" else "      <<< expected: " ^ nat n));
    verdict name (w = n); st
  end;

(*a package whose step hands on what its rules give at the fact, and not the fact itself; ended: the count at the end of the walk*)
val x_rules = Unsynchronized.ref ([]: thm list);
val ended = Unsynchronized.ref 0;
fun x_step th w context =
  let val results = map_filter (fn r => try (fn () => th RS r) ()) (! x_rules) in
    Walk.add w (length results);
    Walk.at_end w (tap (fn _ => ended := Walk.count w));
    Tpl.hand_on {fact = th, name = NONE} results context
  end;
fun x_node fact : Walk.node =
  {kind = "conceptx", fact = fact, form = NONE, data = NONE,
   one = fn _ => fn _ => fn _ => NONE, taken = fn th => fn _ => fn _ => SOME {all = NONE, step = x_step th}};
val _ = Theory.setup (Attrib.setup \<^binding>\<open>extract_x\<close>
  (Scan.succeed (Thm.declaration_attribute (Walk.hand_over o x_node))) "");
fun count_is name n st =
  (writeln ("      the count at the end: " ^ nat (! ended)); verdict name (! ended = n); st);

val probe = Theory.end_theory (Context.the_global_context ());
val _ = Theory.setup I;
val laws = map (fn i => "l" ^ nat i ^ " [template]: `gr x ==> L " ^ nat i ^ " x`") (1 upto 40);
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` L :: `nat => nat => bool` gr :: `nat => bool` M :: `nat => bool` N :: `nat => bool` pp :: `nat => bool` a :: nat"
  |> axioms (["h0: `H a`", "g0: `gr a`", "tg: `H x ==> gr x`", "gp: `gr x ==> pp x`", "pg: `pp x ==> gr x`", "toM: `gr x ==> M x`", "toN: `M x ==> N x`"] @ laws)
  |> finish;
val _ = Cpt5.ask := false;
val _ = Cpt5.rules := [];
fun T () = begin "T" [lib];
fun in_block st = st |> anew |> x "notepad begin";

val _ = writeln "\nA  the fact handed to the second package, which hands it on: 1 of its step and 40 laws, on a theory and in a proof";
val _ = T () |> x "declare g0 [extract5]" |> width "A on a theory" "g0" 41
  |> in_block |> x "note toM [template_chain]" |> x "note toN [template]" |> zero |> x "note g0 [apply_templates]" |> gives "A, then M a and N a" 2 []
  |> width "A at the end" "g0" 43 |> x "end";
val _ = T () |> in_block |> x "note g0 [extract5]" |> width "A' in a proof" "g0" 41 |> x "end";

val _ = writeln "\nB  the same below a fact handed over";
val _ = T () |> x "declare tg [template [extract5]]" |> in_block |> x "note h0 [apply_templates]" |> gives "B gr a and 40 laws" 41 []
  |> width "B H a" "h0" 42 |> width "B gr a" "h0.tg" 41 |> x "end";

val _ = writeln "\nC  another argument between the two nodes: gr a to the second package, pp a, by a chain rule gr a again, 40 laws there";
val _ = x_rules := [Global_Theory.get_thm lib "gp"];
val _ = T () |> x "declare pg [template_chain]" |> in_block |> x "note g0 [extract_x]" |> count_is "C the count at the end" 42
  |> width "C gr a, its count: pp a, gr a, 40 laws" "g0" 42 |> x "end";
val _ = T () |> x "declare pg [template_chain]" |> x "declare tg [template [extract_x]]" |> in_block |> x "note h0 [apply_templates]"
  |> width "C' H a: gr a, pp a, gr a, 40 laws" "h0" 43 |> width "C' gr a" "h0.tg" 42 |> x "end";
val _ = writeln "\nD  the two nodes on two ways, neither behind the other: what is counted at both is summed: 40 laws, 1 of the step";
val _ = T () |> x "declare tg [template_chain, template [extract5]]" |> in_block |> x "note h0 [apply_templates]"
  |> width "D gr a" "h0.tg" 41 |> x "end";
val _ = T () |> x "declare tg [template_chain]" |> x "lemma tg2 [template [extract5]]: `H x ==> gr x` by (rule tg)" |> in_block |> x "note h0 [apply_templates]"
  |> width "D' gr a" "h0.tg" 41 |> x "end";
val _ = summary ();
