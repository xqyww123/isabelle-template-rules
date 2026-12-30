(* af5_patched: the premises of a goal under auto_apply_templates.  A premise of "have", "show" and "when" is handed over
   once, under its own name, as in the statement of a lemma: "that" is bound and not indexed, so it names no instance. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` P2 :: `nat => bool` Q2 :: `nat => bool` W :: bool c :: nat d :: nat"
  |> x "axiomatization where ra: `P x ==> Q x` and r2: `P x ==> P2 x` and rb: `P2 x ==> Q2 x`"
  |> x "declare ra [template] rb [template]" |> finish;
fun T () = begin "T" [base] |> x "declare [[auto_apply_templates, quick_and_dirty]]" |> zero;
fun proof st = st |> x "notepad begin" |> zero;

val _ = T () |> label "\nA  have, when and show: the name of the premise" |> proof
  |> x "have W if f: `P c`" |> made "A one premise" 1 |> expect "A one premise" [("f.ra", "Q c"), ("that.ra", undef), ("that", "P c")] |> x "sorry"
  |> x "have W if f: `P c` and g: `P d`" |> made "A two premises" 2
  |> expect "A two premises" [("f.ra", "Q c"), ("g.ra", "Q d"), ("that_1.ra", undef), ("that_2.ra", undef), ("that", "P c, P d")] |> x "sorry"
  |> x "have W when f: `P c`" |> made "A when" 1 |> expect "A when" [("f.ra", "Q c"), ("that.ra", undef)] |> x "sorry"
  |> x "have W if f: `P c` `P d`" |> made "A one name, two theorems" 2 |> expect "A one name, two theorems" [("f_1.ra", "Q c"), ("f_2.ra", "Q d"), ("that_1.ra", undef)] |> x "sorry"
  |> x "end" |> x "lemma `P c ==> W`" |> x "proof -" |> zero
  |> x "show W if f: `P c`" |> made "A show" 1 |> expect "A show" [("f.ra", "Q c"), ("that.ra", undef)] |> x "sorry" |> x "qed" |> clean "A";

val _ = T () |> label "\nB  a premise without a name: the generated name, as at an assumes without a name" |> proof
  |> x "have W if `P c`" |> made "B" 1 |> expect "B" [("P_c.ra", "Q c"), ("that.ra", undef), ("that", "P c")] |> x "sorry"
  |> x "have W if f: `P c` and `P d`" |> made "B beside a named one" 2 |> expect "B beside a named one" [("f.ra", "Q c"), ("P_d.ra", "Q d"), ("that_2.ra", undef)] |> x "sorry"
  |> x "end" |> clean "B";

val _ = T () |> label "\nC  nested goals: each premise keeps its instance" |> proof
  |> x "have W if f: `P c`" |> x "proof -" |> zero |> x "have W if g: `P d`" |> made "C" 1
  |> expect "C" [("f.ra", "Q c"), ("g.ra", "Q d"), ("that.ra", undef), ("that", "P d")] |> x "sorry"
  |> x "show ?thesis sorry" |> x "qed" |> x "end" |> clean "C";

val _ = T () |> label "\nD  a premise that the user calls that" |> proof
  |> x "have W if that: `P c` and g: `P d`" |> made "D" 2 |> expect "D" [("that", "P c"), ("that.ra", "Q c"), ("g.ra", "Q d"), ("that_1.ra", undef)] |> x "sorry"
  |> x "end" |> clean "D";

val _ = T () |> label "\nE  attributes at the premise" |> proof
  |> x "have W if f [apply_templates]: `P c`" |> made "E by hand" 1 |> expect "E by hand" [("f.ra", "Q c"), ("that.ra", undef)] |> x "sorry"
  |> x "have W if f [apply_templates k]: `P c`" |> made "E the name written" 1 |> expect "E the name written" [("k.ra", "Q c"), ("f.ra", undef), ("that.ra", undef)] |> x "sorry"
  |> x "have W if f [auto_apply_templates = false]: `P c`" |> made "E the flag turned off at the premise" 0
  |> expect "E the flag turned off at the premise" [("f.ra", undef), ("that.ra", undef)]
  |> x "proof -" |> x "note f [apply_templates]" |> made "E then by hand" 1 |> expect "E then by hand" [("f.ra", "Q c")] |> x "show ?thesis sorry" |> x "qed"
  |> x "have W if f [THEN r2]: `P c`" |> made "E an attribute that changes the theorem: the premise as written is not handed over" 1
  |> expect "E an attribute that changes the theorem" [("f", "P2 c"), ("f.rb", "Q2 c"), ("that", "P c"), ("that.ra", undef)] |> x "sorry"
  |> x "end" |> clean "E";

val _ = T () |> label "\nG  the statement of a lemma gives the same names" |> zero
  |> x "lemma W if f: `P c` and g: `P d`" |> made "G if" 2 |> expect "G if" [("f.ra", "Q c"), ("g.ra", "Q d"), ("that_1.ra", undef)] |> x "sorry"
  |> x "lemma W if `P c`" |> made "G if without a name" 1 |> expect "G if without a name" [("P_c.ra", "Q c"), ("that.ra", undef)] |> x "sorry"
  |> x "lemma assumes f [THEN r2]: `P c` shows W" |> made "G an attribute that changes the theorem" 1
  |> expect "G an attribute that changes the theorem" [("f.rb", "Q2 c"), ("assms.ra", undef)] |> x "sorry" |> clean "G";

val _ = T () |> label "\nH  a proposition handed over before; the flag off" |> proof
  |> x "assume a: `P c`" |> zero |> x "have W if f: `P c`" |> made "H a fact of the proof has the proposition" 0
  |> expect "H a fact of the proof has the proposition" [("a.ra", "Q c"), ("f.ra", undef), ("that.ra", undef)] |> x "sorry"
  |> x "note [[auto_apply_templates = false]]" |> zero |> x "have W if f [apply_templates]: `P d`" |> made "H the flag off, by hand" 1
  |> expect "H the flag off, by hand" [("f.ra", "Q d"), ("that.ra", undef)] |> x "sorry" |> x "end" |> clean "H";
val _ = summary ();
