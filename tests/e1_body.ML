(* e1: the command template_instantiation on a theory and in a local theory: what it binds, what its lists do, what is recorded and completed later.
   rspy: a rule attribute that counts its runs. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

val runs = Unsynchronized.ref 0;
val _ = Theory.setup (Attrib.setup \<^binding>\<open>rspy\<close>
  (Scan.succeed (Thm.rule_attribute [] (fn _ => fn th => (runs := ! runs + 1; th)))) "");
val probe = Theory.end_theory (Context.the_global_context ());
val base = begin "Base" [probe]
  |> exec "consts P :: \"'a \<Rightarrow> bool\" Q :: \"'a \<Rightarrow> bool\" Q2 :: \"'a \<Rightarrow> bool\" U :: \"'a \<Rightarrow> bool\" D :: \"'a \<Rightarrow> bool\" BB :: \"nat \<Rightarrow> bool\" c :: nat d :: nat e :: nat f :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where k: \"P c\" and k2: \"P d\" and k3: \"P e\" and ra: \"P x \<Longrightarrow> Q x \<and> True\" and rb: \"Q x \<Longrightarrow> U x\" and rd: \"P x \<Longrightarrow> D x\" and foo: \"P x \<Longrightarrow> P (f x)\" and all: \"P (f x)\""
  |> exec "lemma rc [consumes 2, case_names z nz]: \"P (x::nat) \<Longrightarrow> Q2 x \<Longrightarrow> (x = 0 \<Longrightarrow> BB y) \<Longrightarrow> (x \<noteq> 0 \<Longrightarrow> BB y) \<Longrightarrow> BB y\" by blast"
  |> exec "locale L = fixes n :: nat assumes h: \"P n\""
  |> finish;
val rules = exec "declare ra [template_chain! [rspy, simplified, simp]] rb [template [rspy, simp]] rc [template]";
val T = fn () => begin "T" [base] |> exec "declare ra [template_chain! [rspy, simplified, simp]] rb [template [rspy, simp]] rc [template]" |> (fn st => (runs := 0; Tpl.reset (); st));
val cmd = fn s => exec ("template_instantiation " ^ s);
fun ran name n st = (verdict (name ^ ": the rule attributes ran " ^ string_of_int (! runs) ^ " times") (! runs = n); runs := 0; st);
fun made name n st = (verdict (name ^ ": " ^ string_of_int (! Tpl.made) ^ " made") (! Tpl.made = n); Tpl.reset (); st);
fun simp yes name goal st =
  let val (err, _) = try_exec ("lemma \"" ^ goal ^ "\" by simp") st in
    writeln ("      by simp: " ^ goal ^ (if is_none err then "   proved" else "   FAILS")); verdict (name ^ (if yes then ": simp" else ": no simp")) (is_none err = yes); st end;
fun tags name rows st = (List.app (fn (n, t, c) =>
    let val t' = tag st n; val c' = consumes st n in
      writeln ("      " ^ n ^ ": tag " ^ t' ^ ", consumes " ^ c');
      verdict (name ^ " " ^ n ^ ": tag " ^ t ^ ", consumes " ^ c) (t = t' andalso c = c') end) rows; st);
(*the arguments opened in the record of the context at hand; of the theory*)
fun recorded context = Tpl.opened context
  |> map (oneline o Syntax.string_of_term (Config.put show_markup false (Context.proof_of context))) |> sort_strings |> space_implode ", ";
fun here st = recorded (Context.Proof (Toplevel.context_of st));
fun on_theory st = recorded (Context.Theory (Toplevel.theory_of st));

(*each rule attribute of a list runs once for an instance (2 runs for 2 instances); the named theorem is the one handed on;
  consumes is 1 in the block and 2 after end; the tag is there in the block, after end, in the locale and at the
  interpretation; [simp] acts in all*)
val _ = T () |> label "\nA   at theory level" |> cmd "k" |> clean "A" |> ran "A" 2 |> made "A" 3
  |> expect "A" [("k.ra", "Q c"), ("k.rb", "U c")] |> tags "A" [("k.ra", "yes", "none"), ("k.rb", "yes", "none"), ("k.rc", "yes", "1")]
  |> simp true "A" "Q c \<and> U c" |> equal "A the record of the theory" on_theory "P c, Q c";
val _ = T () |> label "\nB   context begin ... end" |> exec "context begin" |> cmd "k" |> clean "B" |> ran "B" 2
  |> expect "B inside" [("k.ra", "Q c"), ("k.rb", "U c")] |> tags "B inside" [("k.ra", "yes", "none"), ("k.rc", "yes", "1")] |> simp true "B inside" "Q c \<and> U c"
  |> equal "B the record inside" here "P c, Q c" |> equal "B the record of the theory" on_theory "P c, Q c"
  |> exec "end" |> expect "B after end" [("k.ra", "Q c"), ("k.rb", "U c")] |> tags "B after end" [("k.ra", "yes", "none"), ("k.rc", "yes", "1")] |> simp true "B after end" "Q c \<and> U c"
  (*a fact of the theory is recorded on the theory and in the block, and is completed later*)
  |> exec "declare rd [template [simp]]" |> expect "B completed later" [("k.rd", "D c")];
val block = "context fixes n :: nat assumes h: \"P n\" begin";
(*the instances go to the theory in the exported form; the block's own assumption is recorded in the block alone*)
val _ = T () |> label "\nC   a block with fixes and an assumption: the command at the block's own assumption" |> exec block |> cmd "h" |> clean "C" |> ran "C" 2
  |> expect "C inside" [("h.ra", "Q n"), ("h.rb", "U n")] |> tags "C inside" [("h.ra", "yes", "none"), ("h.rc", "yes", "1")] |> simp true "C inside" "Q n \<and> U n"
  |> equal "C the record inside" here "P n, Q n" |> equal "C the record of the theory" on_theory ""
  |> exec "end" |> expect "C after end" [("h.ra", "P ?n ==> Q ?n"), ("h.rb", "P ?n ==> U ?n")] |> tags "C after end" [("h.ra", "yes", "none"), ("h.rc", "yes", "2")]
  |> simp true "C after end" "P (m::nat) \<Longrightarrow> Q m \<and> U m" |> exec "declare rd [template [simp]]" |> expect "C nothing completed" [("h.rd", undef)];
val _ = T () |> label "\nC2  the same block: the command at a fact of the theory" |> exec block |> cmd "k" |> clean "C2" |> ran "C2" 2
  |> expect "C2 inside" [("k.ra", "Q c"), ("k.rb", "U c")] |> tags "C2 inside" [("k.ra", "yes", "none"), ("k.rc", "yes", "1")] |> simp true "C2 inside" "Q c \<and> U c"
  |> equal "C2 the record inside" here "P c, Q c" |> equal "C2 the record of the theory" on_theory ""
  |> exec "end" |> expect "C2 after end" [("k.ra", "P ?n ==> Q c"), ("k.rb", "P ?n ==> U c")] |> tags "C2 after end" [("k.ra", "yes", "none"), ("k.rc", "yes", "2")]
  (*on a theory, where a name cannot be bound again, the next name of the sequence is taken*)
  |> label "      (then the command at k on the theory)" |> cmd "k" |> clean "C2 on the theory" |> expect "C2 on the theory" [("k.ra", "P ?n ==> Q c"), ("k.ra'", "Q c")];
(*the named theorem is the one handed on, also in a block with a simp rule of its own*)
val _ = T () |> label "\nC4  a block with a simp rule of its own" |> exec "context assumes eq [simp]: \"c = d\" begin" |> cmd "k" |> clean "C4" |> ran "C4" 2
  |> expect "C4 inside" [("k.ra", "Q d"), ("k.rb", "U d")] |> exec "end" |> expect "C4 after end" [("k.ra", "c = d ==> Q d"), ("k.rb", "c = d ==> U d")] |> ran "C4 after end" 0;
(*in a block that only fixes variables a fact of the theory arrives unchanged and is recorded on the theory*)
val _ = T () |> label "\nC3  a block that only fixes a variable: the command at a fact of the theory" |> exec "context fixes n :: nat begin" |> cmd "k" |> clean "C3"
  |> equal "C3 the record of the theory" on_theory "P c, Q c" |> exec "end" |> expect "C3 after end" [("k.ra", "Q c"), ("k.rb", "U c")]
  |> exec "declare rd [template [simp]]" |> expect "C3 completed later" [("k.rd", "D c")];

(*in a named locale*)
fun locale name st = st |> label ("\nD   a named locale" ^ name) |> cmd "(in L) h" |> clean "D" |> ran "D" 2 |> equal "D the record of the theory" on_theory ""
  |> exec "context L begin" |> expect "D in L" [("h.ra", "Q n"), ("h.rb", "U n")] |> tags "D in L" [("h.ra", "yes", "none"), ("h.rc", "yes", "1")] |> simp true "D in L" "Q n \<and> U n"
  |> equal "D the record in L" here "P n, Q n" |> exec "end"
  |> exec "interpretation i: L e by standard (rule k3)" |> clean "D interpretation" |> ran "D interpretation" 0
  |> expect "D i" [("i.h.ra", "Q e"), ("i.h.rb", "U e")] |> tags ("D at the interpretation" ^ name) [("i.h.ra", "yes", "none"), ("i.h.rb", "yes", "none"), ("i.h.rc", "yes", "1")]
  |> simp true "D i" "Q e \<and> U e" |> equal "D the record of the theory after the interpretation" on_theory ""
  |> exec "notepad begin" |> exec "interpret j: L c by standard (rule k)" |> clean "D interpret"   (*not L e: that instance is subsumed by i*)
  |> expect "D j" [("j.h.ra", "Q c"), ("j.h.rb", "U c")] |> tags ("D at interpret" ^ name) [("j.h.ra", "yes", "none"), ("j.h.rc", "yes", "1")];
val _ = T () |> locale "";

(*a fact of the theory handed over in a named locale: the theory's record does not have it, and a later rule does not complete it*)
fun exception_case st =
  st |> label "\nX   a theory that interprets L; the command (in L) at the theory's fact k2; then a rule declared on the theory"
  |> exec "interpretation i: L e by standard (rule k3)" |> cmd "(in L) k2" |> clean "X"
  |> expect "X the interpretation's facts" [("i.k2.rq", "Q d"), ("k2.rq", undef)]
  |> equal "X the theory's record does not know k2" on_theory ""
  |> exec "declare rd [template [simp]]" |> expect "X nothing completed" [("k2.rd", undef), ("i.k2.rd", undef)]
  |> cmd "k2" |> clean "X the command on the theory" |> expect "X the command on the theory" [("k2.rq", "Q d"), ("k2.rd", "D d"), ("i.k2.rq", "Q d")]
  |> exec "declare foo [template [simp]]" |> expect "X later rules complete k2" [("k2.foo", "P (f d)")];
(*here ra without `simplified`: the interpretation's Q d is [simp] on the theory and would turn a second Q d & True into True*)
val TX = fn () => begin "T" [base] |> exec "axiomatization where rq: \"P x \<Longrightarrow> Q x\"" |> exec "declare rq [template_chain! [simp]] rb [template [simp]]";
val _ = TX () |> exception_case;
(*k2 handed over in a proof that interprets L makes nothing: its instances are the interpretation's, under j.k2, and k2.rq is no name there*)
(*in a proof that does not interpret L it makes them*)
val x3 = TX () |> label "\nX3  the command (in L) at k2; then k2 handed over in a proof" |> cmd "(in L) k2";
val _ = x3 |> exec "notepad begin" |> exec "note k2 [apply_templates]" |> expect "X3 a proof that does not interpret L" [("k2.rq", "Q d")];
val _ = x3 |> exec "notepad begin" |> exec "interpret j: L e by standard (rule k3)" |> equal "X3 the record in the proof that interprets L" here "P d, Q d"
  |> exec "note k2 [apply_templates]" |> expect "X3 a proof that interprets L" [("j.k2.rq", "Q d"), ("k2.rq", undef)]
  (*the instance of a rule declared later in such a proof is named under k2, not under j.k2*)
  |> exec "note rd [template [simp]]" |> exec "note k2 [apply_templates]" |> clean "X3" |> expect "X3 a rule declared later in that proof" [("k2.rd", "D d"), ("j.k2.rd", undef)];
(*the same below a sublocale with a prefix*)
val _ = x3 |> exec "locale M = fixes m :: nat assumes hm: \"P m\"" |> exec "sublocale M < s: L m by standard (rule hm)" |> cmd "(in M) k2" |> clean "X4"
  |> exec "context M begin" |> expect "X4 the command (in M) at k2 below sublocale M < s: L" [("s.k2.rq", "Q d"), ("k2.rq", undef)];

(*the command written again in the block*)
val _ = T () |> label "\nW   the command written again in the same block after a rule was declared (its own assumption)" |> exec block |> cmd "h" |> made "W first" 3
  |> exec "lemma re [template on \"P x\" [simp]]: \"P x \<Longrightarrow> D x\" for x :: nat by (rule rd)" |> expect "W before" [("h.re", undef)] |> made "W at the declaration" 0 |> cmd "h" |> clean "W" |> made "W the second" 1
  |> expect "W after" [("h.ra", "Q n"), ("h.ra'", undef), ("h.re", "D n")] |> simp true "W" "D n" |> cmd "h" |> made "W the third" 0
  |> exec "end" |> clean "W end" |> expect "W after end" [("h.re", "P ?n ==> D ?n"), ("h.ra'", undef)] |> simp true "W after end" "P (m::nat) \<Longrightarrow> D m";
val _ = T () |> label "\nW2  the theory's fact k handed over before; in an open block a rule is declared" |> cmd "k" |> made "W2 first" 3 |> exec "context begin"
  |> exec "declare rd [template [simp]]" |> made "W2 the completion" 1 |> expect "W2 by name at once" [("k.rd", "D c")] |> simp false "W2 in the block" "D c"
  |> cmd "k" |> clean "W2 again" |> made "W2 again" 1 |> expect "W2 no second name" [("k.rd", "D c"), ("k.rd'", undef)] |> simp true "W2 after the command" "D c"
  |> cmd "k" |> made "W2 once more" 0 |> exec "end" |> simp true "W2 after end" "D c";

(*the instances are named after the reference before its brackets*)
val _ = T () |> label "\nK   K before the brackets" |> exec "lemmas laws = k k2" |> exec "lemmas g = foo"
  |> cmd "foo[OF k]" |> expect "K foo[OF h]" [("foo.ra", "Q (f c)"), ("foo.rb", "U (f c)")]
  |> cmd "all[of 6]" |> expect "K all[of 6]" [("all.ra", "Q (f 6)")]
  |> cmd "laws" |> expect "K laws" [("laws_1.ra", "Q c"), ("laws_2.ra", "Q d")]
  |> cmd "g[OF k2]" |> expect "K g[OF h]" [("g.ra", "Q (f d)")] |> clean "K";
val _ = T () |> exec "declare [[quick_and_dirty = true]]" |> exec "lemma two: \"P (0::nat)\" \"P (f x)\" sorry" |> cmd "two(2)[of 6]" |> clean "K two(2)"
  |> expect "K two(2)[of x]" [("two_2.ra", "Q (f 6)"), ("two_2.rb", "U (f 6)")];
val _ = T () |> label "      two arguments of one fact" |> cmd "foo[OF k] foo[OF k2]" |> clean "K two arguments"
  |> expect "K two arguments of one fact" [("foo.ra", "Q (f c)"), ("foo.ra'", "Q (f d)"), ("foo.rb", "U (f c)"), ("foo.rb'", "U (f d)")];
val _ = T () |> label "      in two commands" |> cmd "foo[OF k]" |> cmd "foo[OF k2]" |> clean "K two commands"
  |> expect "K two commands at one fact" [("foo.ra", "Q (f c)"), ("foo.ra'", "Q (f d)")];

(** the tag of an instance after an interpretation **)
(*without rc: behind its `consumes`, a mixed attribute, a rule attribute makes the note fail*)
fun tag_case st =
  st |> label "\nTAG  the tag as a mixed attribute"
  |> exec "declare ra [template_chain! [rspy, simplified, simp]] rb [template [rspy, simp]]"
  |> cmd "(in L) h";
fun after_ st =
  st |> exec "print_locale! L" |> exec "context L begin" |> tags "TAG mixed in L" [("h.ra", "yes", "none")] |> exec "end"
  |> exec "interpretation i: L e by standard (rule k3)" |> tags "TAG mixed interpretation" [("i.h.ra", "yes", "none"), ("i.h.rb", "yes", "none")]
  |> exec "notepad begin" |> exec "interpret j: L c by standard (rule k)" |> tags "TAG mixed interpret" [("j.h.ra", "yes", "none")];
val _ = begin "T" [base] |> tag_case |> clean "TAG mixed" |> after_;

val _ = writeln ("\nload " ^ load ());
val _ = summary ();
