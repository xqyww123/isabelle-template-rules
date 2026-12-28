(* on1: two instances with one fact, which their lists hand to one node of the second package: of one command, and of two commands.  The first walk that
   the note begins at a node which the walk of the command opened is the same application of the list again; every other one is a hand-over as any
   other, from the width, and says its own stop. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` K :: `nat => bool` gr :: `nat => bool` grp :: `nat => bool` M :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["h0: `H a`", "k0: `K a`", "tg: `H x ==> gr x`", "tk: `K x ==> gr x`", "mg: `gr x ==> M x`", "mgp: `grp x ==> M x`", "cend: `gr x ==> grp x`", "grow: `gr x ==> gr (ff x)`"]
  |> limit 20 |> finish;
fun second ask names = (Cpt5.ask := ask; second_rules lib names);
fun T () = begin "T" [lib] |> x "declare tg [template [extract5]] tk [template [extract5]]";
fun width name fact n st =
  let
    val key = Tpl.key_of (Proof_Context.get_thm (Toplevel.context_of st) fact);
    val got = (case Forward_Walk.lookup_fact (Context.Theory (Toplevel.theory_of st)) key of SOME {width, stopped, ...} => (width, stopped) | NONE => (0, NONE));
  in
    writeln ("      recorded of " ^ fact ^ ": width and stop " ^ @{make_string} got ^ (if got = n then "" else "      <<< expected: " ^ @{make_string} n));
    verdict (name ^ ": the width of " ^ fact) (got = n); st
  end;
fun began st = (writeln ("      began at " ^ commas (rev (! Cpt5.began))); Cpt5.began := []; st);
val stop_h = limit_text' "H a" 20;
(*a stop counts as said only where it was said: the first walk of the note at gr a says nothing, so the next one, a hand-over as any other, says it*)
val stop_gr = limit_text' "gr a" 20;

val _ = writeln "\nA  one command, two facts, the second package's rules do not end";
val _ = second false ["grow"];
val _ = T () |> x "declare mg [template]" |> anew |> cmd "(saturated) h0 k0" |> began |> gives "A the command: the stop of each fact once" 22 [stop_h, stop_gr] |> has_entries "A the command" 20
  |> width "A (the saturated walk counts the instances below it too)" "h0.tg" (40, SOME 20)
  |> cmd "(saturated) h0 k0" |> began |> gives "A the command again" 0 [] |> has_entries "A the command again" 20 |> clean "A";
val _ = T () |> anew |> cmd "h0 k0" |> began |> gives "A' the default form: the stop of each fact once" 2 [stop_h, stop_gr] |> has_entries "A' the default form" 20
  |> cmd "h0 k0" |> began |> gives "A' again" 0 [] |> has_entries "A' again" 20 |> clean "A'";

val _ = writeln "\nB  two commands, the default form";
val _ = T () |> anew |> cmd "h0" |> began |> gives "B the first: the stop" 1 [stop_h] |> has_entries "B the first" 20
  |> cmd "k0" |> began |> gives "B the second: the stop of gr a" 1 [stop_gr] |> has_entries "B the second" 20 |> width "B" "h0.tg" (20, SOME 20) |> clean "B";
val _ = writeln "\nB' two commands, the saturated form";
val _ = T () |> x "declare mg [template]" |> anew |> cmd "(saturated) h0" |> began |> gives "B' the first: the stop" 21 [stop_h] |> has_entries "B' the first" 20
  |> cmd "(saturated) k0" |> began |> gives "B' the second: the stop of gr a" 1 [stop_gr] |> has_entries "B' the second" 20 |> clean "B'";

val _ = writeln "\nC  two commands, the limit raised between them: the second instance is a new hand-over of the fact";
val _ = T () |> anew |> cmd "h0" |> gives "C the first: the stop" 1 [stop_h] |> has_entries "C the first" 20 |> limit 50 |> anew
  |> cmd "k0" |> began |> gives "C the second" 1 [limit_text' "gr a" 50] |> has_entries "C the second: on from the width 20 to the limit 50" 50 |> width "C" "h0.tg" (50, SOME 50) |> clean "C";
val _ = writeln "\nC' the same by the instance handed to the second package itself";
val _ = T () |> anew |> cmd "h0" |> gives "C' the command: the stop" 1 [stop_h] |> has_entries "C' the command" 20 |> limit 50 |> anew
  |> x "declare h0.tg [extract5]" |> began |> gives "C' the instance handed over itself" 0 [limit_text' "gr a" 50] |> has_entries "C' on to 50" 50 |> clean "C'";

val _ = writeln "\nD  the rules end: the second instance of the command begins at the width";
val _ = second true ["cend"];
val _ = T () |> x "declare mgp [template]" |> anew |> cmd "(saturated) h0 k0" |> began |> gives "D gr a twice, M a" 3 [] |> equal "D the table" registered "gr a, grp a"
  |> width "D" "h0.tg" (3, NONE) |> clean "D";

val _ = writeln "\nE  in a named locale";
val _ = second false ["grow"];
val _ = T () |> x "locale L = fixes c :: nat" |> anew |> cmd "(in L) h0 k0" |> began |> gives "E the command in the locale: the stop once" 2 [stop_h]
  |> x "context L begin" |> began |> (fn st => (writeln ("      known in the locale: " ^ nat (Termtab.size (Cpt5.Known.get (Context.Proof (Toplevel.context_of st))))); st))
  |> check "E 20 entries where the locale is opened" (fn st => Termtab.size (Cpt5.Known.get (Context.Proof (Toplevel.context_of st))) = 20) |> x "end" |> clean "E";
val _ = summary ();
