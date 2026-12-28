(* dd1: a dest rule declared while the dest limit lets a recorded fact not be taken apart *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val sc = begin "Sc" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => nat => bool` Z :: `nat => bool` W :: `nat => bool` V :: `nat => bool` a :: nat b :: nat"
  |> axioms ["f: `P a`", "d1: `P x ==> Q x b & Z x`", "d3: `Z x ==> Q x x`", "rr: `Q x x ==> W x`", "rl: `Q x x ==> V x`"]
  |> clean "the constants" |> finish;
fun T () = begin "T" [sc] |> silent;
fun told st = (writeln ("      said: " ^ (case rev (! Said.log) of [] => "nothing" | ws => space_implode " | " (map oneline ws))); st);
val _ = writeln "\nB1  the dest rule declared at the limit 100";
val _ = T () |> x "declare d1 [template_argument_dest]" |> x "declare rr [template]" |> cmd "f" |> made "B1 before: rr has no unifier at `Q a b`" 0
  |> x "declare d3 [template_argument_dest]" |> made "B1 the dest rule gives the part `Q a a`" 1 |> expect "B1" [("f.rr", "W a")];
val _ = writeln "\nB2  the same dest rule declared at the limit 1, the limit raised afterwards";
val _ = T () |> x "declare d1 [template_argument_dest]" |> x "declare rr [template]" |> cmd "f" |> made "B2 before" 0
  |> x "declare [[template_argument_dest_limit = 1]]" |> silent |> x "declare d3 [template_argument_dest]" |> told |> made "B2 at the limit 1" 0
  |> x "declare [[template_argument_dest_limit = 100]]" |> silent |> cmd "f" |> told |> made "B2 the command again at the limit 100" 1
  |> expect "B2" [("f.rr", "W a")]
  |> silent |> x "declare rl [template]" |> told |> made "B2 a rule declared then" 1 |> expect "B2 the late rule" [("f.rl", "V a")];
val _ = writeln "\nB3  a second change of the table while the fact cannot be taken apart";
val _ = T () |> x "declare d1 [template_argument_dest]" |> x "declare rr [template]" |> cmd "f"
  |> x "declare [[template_argument_dest_limit = 1]]" |> silent |> x "declare d3 [template_argument_dest]" |> told
  |> silent |> x "declare d3 [template_argument_dest del]" |> told |> silent |> x "declare d3 [template_argument_dest]" |> told |> made "B3" 0;
val _ = summary ();
