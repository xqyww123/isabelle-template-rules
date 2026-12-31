(* hw1: is_handed_over, as the step of another package reads it: at the fact handed to that package itself; at an instance
   that a list hands to it, in the walk of a proof and in the walk of the command; where the note of the command applies the
   list again; for a second instance with the same fact, which is a hand-over as any other.  The warning of a stop names
   the option where no attribute was written at the fact; the first line of the warning of a loop.  Where a list is read, at the
   declaration of its rule, nothing is handed to a walk. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` K :: `nat => bool` gr :: `nat => bool` grp :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["h0: `H a`", "k0: `K a`", "ga: `gr a`", "tg: `H x ==> gr x`", "tk: `K x ==> gr x`", "cend: `gr x ==> grp x`", "grow: `gr x ==> gr (ff x)`"]
  |> limit 20 |> finish;
fun second ask names = (Cpt5.ask := ask; second_rules lib names);
fun T () = begin "T" [lib] |> x "declare tg [template [extract5]] tk [template [extract5]]";
fun proof st = x "lemma True proof -" st;
(*at which facts the steps of the second package began since the last call, each with what is_handed_over said*)
fun steps st =
  let val log = rev (! Cpt5.handed_over); val _ = Cpt5.handed_over := []
  in commas (map (fn (fact, b) => fact ^ (if b then " yes" else " no")) log) end;
fun yes n fact = replicate n (fact ^ " yes"); fun no n fact = replicate n (fact ^ " no");

val _ = writeln "\nA  the fact handed to the second package itself";
val _ = second true ["cend"];
val _ = T () |> anew |> proof |> x "note ga [extract5]" |> equal "A in a proof" steps (commas (yes 1 "gr a")) |> clean "A";
val _ = writeln "\nB  an instance that a list hands to it, in a proof: below the fact handed over";
val _ = T () |> anew |> proof |> x "note h0 [apply_templates]" |> equal "B in a proof" steps (commas (no 1 "gr a")) |> clean "B";
(*the attribute of the stand-in acts in every context; that of concept in the walk and on the theory alone*)
val _ = writeln "\nC  the command on a theory: in its walk, and where its note applies the list again";
val _ = T () |> anew |> cmd "h0" |> equal "C the command" steps (commas (no 6 "gr a")) |> clean "C";
val _ = writeln "\nD  two instances of one command with one fact: the second is a hand-over as any other";
val _ = T () |> anew |> cmd "h0 k0" |> (fn st => (writeln ("      " ^ steps st); st)) |> clean "D";

val _ = writeln "\nE  the warning of a stop: the option where no attribute was written at the fact, the attribute where it was";
val _ = second false ["grow"];
val _ = T () |> anew |> proof |> x "note ga [extract5]" |> says "E a fact handed to the second package in a proof" [limit_text' "gr a" 20] |> clean "E";
val _ = T () |> anew |> proof |> x "note h0 [apply_templates]" |> says "E by hand in a proof" [limit_text "H a" 20] |> clean "E by hand";
val _ = T () |> anew |> proof |> x "note h0 [apply_templates?]" |> says "E automatic in a proof" [limit_text' "H a" 20] |> clean "E automatic";
val _ = T () |> anew |> proof |> x "note h0 [apply_templates? (limit 7)]" |> says "E automatic with (limit N)" [limit_text "H a" 7] |> clean "E with N";
val _ = T () |> anew |> proof |> x "note ga [apply_templates? (limit 7)]" |> x "note ga [extract5]"
  |> says "E (limit N) written at the fact, then the fact to the second package" [limit_text "gr a" 7] |> clean "E N then the package";

val _ = writeln "\nF  the first line of the warning of a loop, where only a rule of the second package goes round";
val _ = second true ["grow"];
val _ = T () |> anew |> proof |> x "note ga [extract5]"
  |> says "F" [loop_text "gr a" [("gr a", [("grow", "gr (ff a)")], ("gr ?x", "gr (ff ?x)"))]] |> clean "F";

val _ = writeln "\nG  the reading of a list, where its rule is declared, hands nothing to a walk; an instance then does";
val _ = second true ["cend"];
val _ = begin "T" [lib] |> anew |> x "declare tg [template [extract5]]" |> equal "G declare" steps ""
  |> x "lemma tl [template [extract5]]: `K x ==> gr x` by (rule tk)" |> equal "G lemma" steps ""
  |> proof |> x "note tk [template [extract5]]" |> equal "G in a proof" steps ""
  |> x "note h0 [apply_templates]" |> equal "G an instance" steps (commas (no 1 "gr a")) |> clean "G";
val _ = summary ();
