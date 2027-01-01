(* z7: a fact of several theorems handed over by hand, a rule at some of its theorems and none at the others.
   Each theorem is a fact handed over of its own: the messages are decided theorem by theorem, by the command as by the attribute. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts U :: `nat => bool` V :: `nat => bool` P :: `nat => bool` Q :: `nat => bool` a :: nat"
  |> axioms ["gu: `U a`", "gv: `V a`", "gp: `P a`", "ra: `P x ==> Q x`", "c: `U a & P a`", "c1: `0 < n ==> U n`", "c2: `0 < n ==> V n`"]
  |> x "lemmas g = gu gp" |> x "lemmas g0 = gu gv" |> x "lemmas gc = c1 gp c2" |> x "declare ra [template]" |> clean "the constants" |> finish;
val none = "No template rule applies to the template argument\n  ";
fun T () = begin "T" [st0] |> silent;
fun proof st = x "lemma True proof -" st;

val _ = writeln "\nA   the command at a fact of two theorems, a rule at the second only";
val _ = T () |> cmd "g" |> gives "A the command" 1 [none ^ "`U a`"] |> expect "A" [("g_2.ra", "Q a"), ("g_1.ra", undef)] |> cmd "g" |> gives "A again" 0 [none ^ "`U a`"] |> clean "A";
val _ = T () |> cmd "(saturated) g" |> gives "A saturated" 1 [none ^ "`U a`"] |> clean "A saturated";
val _ = T () |> label "\nA   the two theorems as two references" |> cmd "gu gp" |> gives "A two references" 1 [none ^ "`U a`"] |> clean "A two references";
val _ = T () |> label "\nA   the theorem that is meant" |> cmd "g(2)" |> gives "A g(2)" 1 [] |> expect "A g(2)" [("g_2.ra", "Q a")] |> clean "A g(2)";
val _ = T () |> label "\nA   the same as one theorem, a conjunction" |> cmd "c" |> gives "A the conjunction" 1 [] |> clean "A the conjunction";

val _ = writeln "\nB   the attribute, which Isabelle applies theorem by theorem";
val _ = T () |> proof |> silent |> x "note g [apply_templates]" |> gives "B by hand" 1 [none ^ "`U a`"] |> x "note g [apply_templates?]" |> gives "B automatic" 0 [] |> clean "B";
val _ = T () |> proof |> silent |> x "note g [apply_templates?]" |> gives "B automatic, first" 1 [] |> clean "B automatic";

val _ = writeln "\nC   no theorem of the fact has a rule: one warning for each";
val _ = T () |> cmd "g0" |> gives "C the command" 0 [none ^ "`U a`", none ^ "`V a`"] |> clean "C";
val _ = T () |> proof |> silent |> x "note g0 [apply_templates]" |> gives "C the attribute" 0 [none ^ "`U a`", none ^ "`V a`"] |> clean "C the attribute";

val _ = writeln "\nD   two theorems with a premise and no rule: one warning for each, and the instance of the other";
val none_each = [none ^ "`0 < ?n ==> U ?n`", none ^ "`0 < ?n ==> V ?n`"];
val _ = T () |> cmd "gc" |> gives "D the command" 1 none_each |> expect "D the command" [("gc_2.ra", "Q a")] |> clean "D the command";
val _ = T () |> proof |> silent |> x "note gc [apply_templates]" |> gives "D the attribute" 1 none_each |> expect "D the attribute" [("gc_2.ra", "Q a")] |> clean "D the attribute";
val _ = summary ();
