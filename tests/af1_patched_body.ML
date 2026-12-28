(* af1_patched: the flag auto_apply_templates.  Every fact that a context indexes is handed over in the automatic form, each
   theorem that is no instance: a note, using, assume, the result of have, a result that a block exports; the facts of a
   header, those of the element notes included; nothing on a theory. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` D :: `nat => bool` c :: nat d :: nat e :: nat"
  |> x "axiomatization where k: `P c` and k2: `P d` and k3: `P e` and ra: `P x ==> Q x` and rb: `Q x ==> U x` and rd: `P x ==> D x` and all: `D y` and du: `D x ==> U x`"
  |> x "declare ra [template_chain [simp]] rb [template [simp]]"
  |> x "bundle bb = k2 [simp]" |> x "locale L = fixes n :: nat assumes h: `P n`" |> finish;
val on = x "declare [[auto_apply_templates]]";
fun T () = begin "T" [base] |> zero;
fun proof st = st |> x "notepad begin" |> zero;
(*the facts handed over in this context*)
fun tops st =
  Tpl.tops (Context.Proof (Toplevel.context_of st)) |> map (oneline o Syntax.string_of_term (Toplevel.context_of st))
  |> sort_strings |> commas;
fun walks name n st = let val m = ! Walk_Log.walks in writeln ("      " ^ nat m ^ " walks"); verdict (name ^ ": " ^ nat n ^ " walks") (m = n); st end;

val _ = T () |> label "\nO  the flag off, as it is at first: nothing" |> proof |> x "note a = k" |> x "assume b: `P e`"
  |> x "have True using k2 by simp" |> x "{" |> x "fix y assume y: `P y`" |> x "have `U y` using y by (simp add: ra rb)" |> x "}"
  |> made "O" 0 |> equal "O the facts handed over" tops "" |> x "end" |> clean "O";

val _ = T () |> on |> label "\nN  note, using, assume, have" |> proof
  |> x "note a = k" |> made "N note" 2 |> expect "N note" [("a.ra", "Q c"), ("a.rb", "U c")]
  |> x "note k" |> made "N a second note of it, under no name" 0
  |> x "have True using k2 by simp" |> made "N using" 2 |> expect "N using, gone with the proof of the have" [("k2.ra", undef)]
  |> x "have t: True using k2" |> made "N using, seen in that proof" 2 |> expect "N using, there" [("k2.ra", "Q d"), ("k2.rb", "U d")] |> x "by simp"
  |> x "assume b: `P e`" |> made "N assume" 2 |> expect "N assume" [("b.ra", "Q e"), ("b.rb", "U e")]
  |> x "fix z assume `P z`" |> made "N assume without a name" 2 |> x "have `U z` by simp"
  |> zero |> x "have h: `P d` by (rule k2)" |> made "N have" 2 |> expect "N have" [("h.ra", "Q d"), ("h.rb", "U d")]
  |> x "note i = h.ra" |> made "N an instance is not handed over" 0
  |> x "end" |> clean "N";
val _ = T () |> on |> label "\nN2  the facts of one command go one note after the other: a walk for each" |> proof
  |> x "assume a: `P c` and b: `P d`" |> walks "N2 assume" 2 |> made "N2 assume" 4 |> x "end" |> clean "N2";

(*the result of a block is indexed as it is exported, in a context that is not visible*)
val _ = T () |> on |> label "\nE  a result that a block exports" |> proof |> x "{"
  |> x "have `P c` by (rule k)" |> zero |> x "}" |> made "E handed over again outside the block, whose record is gone" 2
  |> x "end" |> clean "E";
val _ = T () |> on |> x "declare [[forward_app_limit = 1]] rd [template]" |> label "\nE2  the limit cuts: said at the note, not at the exported result"
  |> proof |> x "{" |> x "have g: `P c` by (rule k)" |> said "E2 the result of have" ["because it exceeds the limit 1"]
  |> zero |> x "}" |> said "E2 the exported result" [] |> x "end" |> clean "E2";

val _ = T () |> on |> label "\nG  the assumes of a goal; a lemma of the theory; the opening of a locale" |> x "lemma g: assumes a: `P c` shows `U c`"
  |> made "G assumes" 2 |> expect "G assumes" [("a.ra", "Q c")] |> x "by simp" |> zero
  |> x "lemma t1: `P c` by (rule k)" |> x "lemmas t2 = k2" |> x "context begin" |> x "lemma t3: `P e` by (rule k3)" |> x "end"
  |> x "context L begin" |> x "end" |> made "G facts of a theory and the opening of a locale are not indexed" 0 |> expect "G nothing on the theory" [("t1.ra", undef), ("t2.ra", undef), ("t3.ra", undef)] |> clean "G";

val header = "context includes bb fixes n :: nat and dd :: nat assumes h: `P n` and `P (Suc n)` and hc: `P 1 & P 2` and hall: `!!x. P x ==> P (x + n)` " ^
  "defines dd: `dd == n + 1` notes K' = k begin";
val _ = T () |> on |> label "\nH  a header: the facts of the element notes too, those of the bundle not" |> x header
  |> (fn st => (writeln ("      handed over: " ^ tops st); st))
  |> check "H six facts handed over" (fn st => length (Tpl.tops (Context.Proof (Toplevel.context_of st))) = 6)
  |> expect "H" [("h.ra", "Q n"), ("hc.ra", "Q 1, Q 2"), ("K'.ra", "Q c"), ("k2.ra", undef)]
  |> x "end" |> clean "H";

val _ = T () |> on |> label "\nF  turned off: what was made stays, nothing new" |> proof |> x "note a = k" |> x "note [[auto_apply_templates = false]]" |> zero
  |> x "note b = k2" |> made "F" 0 |> expect "F" [("a.ra", "Q c"), ("b.ra", undef)]
  |> x "note b [apply_templates]" |> made "F by hand" 2 |> x "end" |> clean "F";

(*the attribute comes before the hand-over of its note*)
val _ = T () |> on |> label "\nB  the attribute by hand with the flag on" |> proof |> x "have a [apply_templates]: `P c` by (rule k)" |> walks "B the second walk makes nothing" 1 |> made "B" 2
  |> x "have b [apply_templates b']: `P d` by (rule k2)" |> made "B the name written" 2 |> expect "B the name written" [("b'.ra", "Q d"), ("b.ra", undef)] |> x "end" |> clean "B";
(*the automatic form: a rule whose trigger premise gets a variable is passed over, and nothing is said of a fact that no rule fits*)
val _ = T () |> on |> x "declare du [template]" |> label "\nR  the automatic form" |> proof |> x "note a = all" |> said "R the note" [] |> expect "R" [("a.du", undef)]
  |> x "note a [apply_templates]" |> expect "R by hand" [("a.du", "U ?x")] |> x "note t = TrueI" |> said "R no rule fits" [] |> x "end" |> clean "R";
val _ = summary ();
