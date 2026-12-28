(* on2: the walks that the notes of two commands begin where their locale is opened or interpreted, with one fact, `gr a`, handed to the second package, which
   stops at the limit: the note of the command that opened the node counts from 0, that of the other begins at the width.  Neither writes a width or
   says a stop. *)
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

val _ = T "A  the locale opened again" |> commands ["h0", "k0"] |> x "context L begin" |> state "A" [opened, passed, opened, passed] 20 both |> x "end" |> clean "A";
val _ = T "B  a proof that interprets it" |> commands ["h0", "k0"] |> x "notepad begin" |> x "interpret i: L b sorry" |> state "B" [opened, passed] 20 both |> clean "B";
val _ = T "C  the same with one command for both facts" |> commands ["h0 k0"] |> x "notepad begin" |> x "interpret i: L b sorry" |> state "C" [opened, passed] 20 both |> clean "C";
val _ = T "D  one command" |> commands ["h0"] |> x "notepad begin" |> x "interpret i: L b sorry" |> state "D" [opened] 20 "H a 21, gr a 20" |> clean "D";
val _ = T "E  a locale below" |> commands ["h0", "k0"] |> x "locale M = i: L b" |> anew |> x "context M begin" |> state "E" [opened, passed, opened, passed] 20 both |> x "end" |> clean "E";
val _ = T "F  facts that the interpretation changes: no command has opened their nodes, each note is a hand-over" |> commands ["hc", "kc"] |> x "notepad begin"
  |> x "interpret i: L b sorry" |> state "F i" ["gr b: 0 of 20", "gr b: 20 of 20"] 20 "gr b 20"
  |> x "interpret j: L d sorry" |> state "F j" ["gr d: 0 of 20", "gr d: 20 of 20"] 40 "gr b 20, gr d 20" |> clean "F";
val _ = T "G  the instance handed over in the proof: from its width" |> commands ["h0", "k0"] |> x "notepad begin" |> x "interpret i: L b sorry" |> anew
  |> x "note i.h0.tg [extract5]" |> begins "G" [passed] |> equal "G: the table of the second package" table "20"
  |> x "note [[forward_app_limit = 30]]" |> anew |> x "note i.h0.tg [extract5]" |> begins "G, the limit raised" ["gr a: 20 of 30"]
  |> equal "G, the limit raised: the table of the second package" table "30" |> clean "G";
val _ = summary ();
