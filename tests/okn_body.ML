(* okn: a node of the second package that the context has already is not opened by a declaration that comes later: the locale interpreted a second
   time, or the fact handed over before.  The rule of the second package does not end, so its entries show from where each step counts: the first
   begins at 0, each later one at the width that the first left, at the limit, and puts nothing. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts H :: `nat => bool` K :: `nat => bool` gr :: `nat => bool` ff :: `nat => nat` a :: nat b :: nat d :: nat"
  |> axioms ["h0: `H a`", "k0: `K a`", "tg: `H x ==> gr x`", "tk: `K x ==> gr x`", "grow: `gr x ==> gr (ff x)`"]
  |> x "locale L = fixes c :: nat assumes hc: `H c` and kc: `K c`" |> limit 20 |> x "declare tg [template [extract5]] tk [template [extract5]]" |> finish;
val _ = second_rules lib ["grow"];
fun T name = begin "T" [lib] |> label ("\n" ^ name) |> anew;
fun here f st = f (Context.Proof (Toplevel.context_of st));
val table = here (nat o Termtab.size o Cpt5.Known.get);
fun widths st = st |> here (fn context =>
  Termtab.dest (#facts (#walk (Template_Rules.record_of context))) |> map (fn (key, {width, ...}) =>
    oneline (Syntax.string_of_term (Context.proof_of context) key) ^ " " ^ nat width) |> sort_strings |> commas);
fun state name steps entries ws =
  begins name steps #> equal (name ^ ": the table of the second package") table (nat entries) #> equal (name ^ ": the widths") widths ws
  #> says (name ^ ": what is said") [];
fun commands facts st = st |> fold (fn fact => cmd ("(in L) " ^ fact)) facts |> anew;
val opened = "gr a: 0 of 20" and passed = "gr a: 20 of 20";
val both = "H a 21, K a 1, gr a 20";

val _ = T "A  a proof that interprets the locale twice" |> commands ["h0", "k0"] |> x "notepad begin" |> x "interpret i: L b sorry" |> state "A i" [opened, passed] 20 both
  |> x "interpret j: L d sorry" |> state "A j" [passed, passed] 20 both |> clean "A";
val _ = T "B  the same with one command for both facts" |> commands ["h0 k0"] |> x "notepad begin" |> x "interpret i: L b sorry" |> state "B i" [opened, passed] 20 both
  |> x "interpret j: L d sorry" |> state "B j" [passed, passed] 20 both |> clean "B";
val _ = T "C  a locale that imports it twice" |> commands ["h0", "k0"] |> x "locale N = i: L b + j: L d for u :: nat" |> anew |> x "context N begin"
  |> state "C" [opened, passed, passed, passed, opened, passed, passed, passed] 20 both |> x "end" |> clean "C";
val _ = T "D  the fact handed over in the proof before" |> commands ["h0"] |> x "notepad begin" |> x "have g: `gr a` sorry" |> x "note g [extract5]" |> anew
  |> x "interpret i: L b sorry" |> state "D" [passed] 20 "H a 21, gr a 20" |> clean "D";
val _ = T "E  on a theory" |> commands ["h0", "k0"] |> x "interpretation i: L b sorry" |> x "interpretation j: L d sorry"
  |> equal "E: the table on the theory" (nat o number_registered) "20" |> clean "E";
val _ = summary ();
