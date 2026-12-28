(* sa2: the count of the step of another package in a saturated application begins at the width that its fact had before the
   command (U1, U2); the curve is against its fact (U3) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val gs = map (fn i => "g" ^ nat i) (1 upto 25);
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` LG :: `nat => nat => bool` gr :: `nat => bool` grp :: `nat => bool` M :: `nat => bool` a :: nat"
  |> axioms (["h0: `H a`", "ga: `gr a`", "tg: `H x ==> gr x`", "mgp: `grp x ==> M x`", "cend: `gr x ==> grp x`"] @ map (fn i => "g" ^ nat i ^ ": `gr x ==> LG " ^ nat i ^ " x`") (1 upto 25))
  |> limit 20 |> finish;
val _ = second_rules lib ["cend"];
(*25 laws at gr, one at grp*)
fun T () = begin "T" [lib] |> templates (gs @ ["mgp"]) |> anew;

val _ = writeln "\nU1  `gr a` is handed on by a chain rule and by its list to the second package: 25 instances at `gr a` in the same walk take nothing from the step";
val _ = T () |> x "declare tg [template_chain [extract5]]" |> anew |> cmd "(saturated) h0" |> clean "U1" |> begins "U1" (replicate 6 "gr a: 0 of 20")
  |> gives "U1 gr a, 25 laws, M a" 27 [] |> puts "U1 grp a at each call" 6;

val _ = writeln "\nU2  `gr a` was handed over itself before, 25 instances; the step has no room: registered, its rule not begun, the stop said for `H a`";
val _ = T () |> x "declare tg [template [extract5]]" |> cmd "ga" |> anew |> cmd "(saturated) h0" |> clean "U2" |> begins "U2" ("gr a: 25 of 20" :: replicate 5 "gr a: 0 of 20")
  |> gives "U2 gr a" 1 [limit_text' "H a" 20] |> puts "U2 grp a at the 5 calls of the note" 5;

(*`gr` at an argument larger than that of `H a` by more than 64 symbols: against `H a` one instance of its size would count 2.  In both forms the step has a count of its own*)
val _ = writeln "\nU3  the curve";
val curves = Unsynchronized.ref ([]: int list);
fun curve_node fact : Walk.node =
 {kind = "curve", fact = fact, form = NONE, data = NONE, one = fn _ => fn _ => fn _ => NONE,
  taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
    (Unsynchronized.change curves (cons (Template_Rules.curve w (Thm.prop_of th))); context)}};
val set_up = Attrib.setup \<^binding>\<open>curve\<close> (Scan.succeed (Thm.declaration_attribute (Walk.hand_over o curve_node))) "";
fun large 0 = "x" | large n = "Suc (" ^ large (n - 1) ^ ")";
val curve_thy = T () |> (fn st => state_of (set_up (Toplevel.theory_of st))) |> axioms ["tl: `H x ==> gr (" ^ large 100 ^ ")`"] |> x "declare tl [template [curve]]" |> finish;
fun in_walk command = (curves := []; begin "C" [curve_thy] |> anew |> cmd command |> clean "U3"; List.last (! curves));
val _ = verdict "U3 the default form: against the fact of the step" (in_walk "h0" = 1);
val _ = verdict "U3 the saturated form: against the fact of the step" (in_walk "(saturated) h0" = 1);
val _ = summary ();
