(* dp1: a rule at the parts of an argument that a later change of the table of dest rules gives, below theory level and on it: each case holds what the
   other order gives.  In a proof, in a locale, at a locale opened later, at locales joined in both orders, at a merge of theories, at `del`;
   and a part that a dest rule of a locale gives with the parameter of the locale: the morphism carries it with the rule met at it *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val sc = begin "Sc" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` W :: `nat => bool` R :: `nat => bool` S :: `nat => bool` a :: nat m :: `nat => nat set => bool` T :: `nat => nat set => bool` A :: `nat set` B :: `nat set` hm :: `(nat => nat) => bool` ev :: `nat => bool`"
  |> axioms ["f: `P a & W a`", "w: `W x ==> P (Suc x)`", "r: `P x ==> R x`", "s: `P x ==> S x`",
       "g: `m a (A Int B)`", "i1: `m x (X Int Y) ==> m x X`", "t: `m x X ==> T x X`"]
  |> x "declare r [template] t [template]" |> clean "the constants" |> finish;
fun T () = begin "T" [sc] |> x "declare [[quick_and_dirty = true]]" |> silent;
fun under names st =
  sort_strings (maps (fn n => case reads st n of "Undefined fact" => [] | s => [s]) names) |> commas;
fun both name e = equal name (under ["f.r", "f.r'"]) e;
val dest = x "declare w [template_argument_dest]";
val proof = x "lemma True" #> x "proof -";
val all = "R (Suc a), R a"; val whole = "R a, R (Suc a)";

val _ = writeln "\n1  a proof";
val _ = T () |> proof |> x "note w [template_argument_dest]" |> x "note f [apply_templates]" |> both "1 the dest rule first" whole;
val _ = T () |> proof |> x "note f [apply_templates]" |> made "1 before" 1 |> x "note w [template_argument_dest]" |> x "note f [apply_templates]"
  |> made "1 the fact again" 1 |> both "1 the fact, the dest rule, the fact again" all |> x "note f [apply_templates]" |> made "1 once more" 0;
val _ = T () |> cmd "f" |> made "1' before" 1 |> proof |> x "note w [template_argument_dest]" |> x "note f [apply_templates]"
  |> made "1' the command on the theory, the rest in a proof" 1 |> both "1'" all;
val _ = writeln "\n2  a locale";
val la = T () |> x "locale LA = fixes k :: nat" |> x "context LA begin" |> cmd "f" |> x "end" |> silent;
val _ = la |> x "context LA begin" |> dest |> cmd "f" |> made "2 the command, the dest rule, the command (two applications)" 1 |> both "2" all |> cmd "f" |> made "2 again" 0;
val _ = writeln "\n3  the dest rule on the theory, after the locale";
val _ = la |> dest |> x "context LA begin" |> cmd "f" |> made "3 the command again in the locale" 1 |> both "3" all;
val _ = writeln "\n4  two locales joined";
val lb = la |> x "locale LB = fixes j :: nat" |> x "declare (in LB) w [template_argument_dest]";
val _ = lb |> x "locale LC = LA + LB" |> x "context LC begin" |> cmd "f" |> made "4 LA + LB" 1 |> both "4 LA + LB" all;
val _ = lb |> x "locale LC = LB + LA" |> x "context LC begin" |> cmd "f" |> made "4 LB + LA" 1 |> both "4 LB + LA" all;
val _ = lb |> proof |> x "interpret b: LB 0 ." |> x "interpret a: LA 0 ." |> silent |> x "note f [apply_templates]" |> made "4 interpreted in a proof, LB first" 1;
val _ = lb |> proof |> x "interpret a: LA 0 ." |> x "interpret b: LB 0 ." |> silent |> x "note f [apply_templates]" |> made "4 interpreted in a proof, LA first" 1;
val _ = writeln "\n5  a theory: the change completes by itself";
val th = T () |> cmd "f" |> made "5 before" 1 |> dest |> made "5 the dest rule" 1 |> both "5" all |> clean "5";
val _ = th |> x "declare w [template_argument_dest del]" |> made "5 del" 0 |> dest |> made "5 declared again" 0 |> cmd "f" |> made "5 the command again" 0 |> clean "5 del";
val _ = writeln "\n6  a merge";
val pa = begin "PA" [sc] |> silent |> cmd "f" |> finish; val pb = begin "PB" [sc] |> dest |> finish;
val pc = begin "PC" [sc] |> dest |> cmd "f" |> finish;
val _ = begin "M1" [pa, pb] |> made "6 PA PB (1 of the parent's command)" 4 |> clean "6";
val _ = silent (T ());
val _ = begin "M2" [pb, pa] |> made "6 PB PA" 1 |> cmd "f" |> made "6 then the command" 0;
val _ = begin "M3" [pa, pc] |> made "6 PA PC, met in one at both parts" 0 |> clean "6'";
val _ = begin "M4" [pc, pa] |> made "6 PC PA" 0;
val _ = writeln "\n7  del in a proof: the whole fact is a part again";
val _ = T () |> x "declare i1 [template_argument_dest]" |> cmd "g" |> made "7 before" 1 |> proof |> x "note i1 [template_argument_dest del]" |> x "note g [apply_templates]"
  |> made "7 the whole fact" 1 |> equal "7" (under ["g.t", "g.t'"]) "T a (A Int B), T a A";
val _ = writeln "\nL   a part with the parameter of a locale";
val sc = begin "Sc2" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts W :: `nat => bool` Q :: `nat => nat => bool` R :: `nat => nat => bool` a :: nat"
  |> axioms ["f: `W a`", "r: `Q x y ==> R x y`"] |> x "declare r [template]"
  |> x "locale LA = fixes k :: nat assumes d [template_argument_dest]: `W x ==> Q x k`" |> clean "the constants" |> finish;
fun T () = begin "T" [sc] |> x "declare [[quick_and_dirty = true]]" |> silent;
val la = T () |> cmd "(in LA) f" |> made "L1 in the locale" 1 |> clean "L1";
val _ = la |> x "context LA begin" |> cmd "f" |> made "L1 again" 0 |> equal "L1" (fn st => reads st "f.r") "R a k" |> clean "L1 again";
val _ = la |> x "lemma True" |> x "proof -" |> x "interpret i: LA 0 sorry" |> equal "L2 the instance of the locale" (fn st => reads st "i.f.r") "R a 0"
  |> silent |> x "note f [apply_templates]" |> made "L2 the part `Q a 0` is met" 0
  |> x "interpret j: LA 1 sorry" |> silent |> x "note f [apply_templates]" |> made "L2 a second interpretation, by its record met" 0;
val _ = la |> x "locale LB = fixes k :: nat assumes d: `W x ==> Q x k`" |> x "lemma True" |> x "proof -" |> x "interpret i: LA 0 sorry"
  |> x "interpret b: LB 1 sorry" |> x "note b.d [template_argument_dest]" |> silent |> x "note f [apply_templates]" |> made "L3 the part `Q a 1` is not" 1
  |> equal "L3 the sequence of names goes on from the record" (fn st => reads st "f.r'") "R a 1";
val _ = summary ();
