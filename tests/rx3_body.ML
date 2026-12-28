(* rx3: what a theory gets after `end` of a block with a block-only interpretation: two facts in one command whose reaches cross (X); a stop said in a
   block (K); a node of another package below the fact, in a block and in a named locale (N); the count of a fact (L); one rule at two places (O).
   Whether an entry of another package keeps the mark of an entry (N4, N5) reaches no user: printed only. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rx_pre.ML");
val _ = writeln "BODY";
fun T name = begin name [base] |> x "locale L = fixes c :: nat" |> anew;
fun in_locale text = x "context L begin" #> cmd text #> x "end";
fun in_block prepare text = x "context begin" #> x "interpretation i: L 0 sorry" #> prepare #> anew #> cmd text;

(**** two facts whose reaches cross ****)

(*f: `A a` and g: `D a` give `B a`, by ca and da.  r2 fits `B a`, which the walk of f opens and that of g passes: both are in its set of facts, and
  both walks saw `C a` too*)
val _ = writeln "\nX1  two facts that both reach the argument at which the rule of the block is settled";
val x1 = T "X1" |> x "declare da [template_chain]" |> in_locale "(saturated 9) f g" |> made "X1 in the locale" 3 |> state "X1 after the locale" nothing
  |> in_block (x "declare r2 [template]") "(saturated 9) f g" |> made "X1 the command in the block" 1 |> expect "X1 in the block" [("i.f.ca", "B a"), ("i.g.da", "B a")] |> x "end"
  |> state "X1 after end" {tops = "A a, D a", arguments = "A a (0 met), B a (1 met), D a (0 met)", nodes = "A a (0 handed on), B a (0 handed on), D a (0 handed on)",
      reached = "A a: A a; B a: A a, D a; C a: A a, D a; D a: D a", widths = "A a 3 by hand saturated 9, B a 2, D a 0 by hand saturated 9", names = "A a as f, D a as g"} |> clean "X1";
(*each of the two facts is handed over again once: ca, da, cb and r4*)
val _ = x1 |> zero |> x "declare r4 [template]" |> made "X1 a later rule at B a completes both facts" 4
  |> state "X1 after the later rule" {tops = "A a, D a", arguments = "A a (1 met), B a (3 met), D a (1 met)", nodes = "A a (1 handed on), B a (1 handed on), D a (1 handed on)",
      reached = "A a: A a; B a: A a, D a; C a: A a, D a; D a: D a", widths = "A a 6 by hand saturated 9, B a 4, D a 1 by hand saturated 9", names = "A a as f, D a as g"}
  |> expect "X1 the names" [("f.ca", "B a"), ("g.da", "B a")] |> clean "X1 later";

val _ = writeln "\nX2  one fact below the other";
val _ = T "X2" |> in_locale "(saturated 9) f fb" |> made "X2 in the locale" 2 |> in_block (x "declare r2 [template]") "(saturated 9) f fb" |> made "X2 the command in the block" 1 |> x "end"
  |> state "X2 after end" {tops = "A a, B a", arguments = "A a (0 met), B a (1 met)", nodes = "A a (0 handed on), B a (0 handed on)", reached = "A a: A a; B a: A a, B a; C a: A a, B a",
      widths = "A a 0 by hand saturated 9, B a 2 by hand saturated 9", names = "A a as f, B a as fb"} |> clean "X2";

(*the first layer of f does not reach `B a`: the walk of f changes nothing, and f is not written*)
val _ = writeln "\nX3  the same in the default form";
val _ = T "X3" |> in_locale "f fb" |> made "X3 in the locale" 2 |> in_block (x "declare r2 [template]") "f fb" |> made "X3 the command in the block" 1 |> x "end"
  |> state "X3 after end" {tops = "B a", arguments = "B a (1 met)", nodes = "B a (0 handed on)", reached = "B a: B a", widths = "B a 2 by hand", names = "B a as fb"} |> clean "X3";

(*a fact that is new to the theory's record is written as handed over, with its own argument; the argument has the name of the hand-on through which it was first opened*)
val _ = writeln "\nX4  a fact handed over in the block alone, at an argument below the fact of the locale; no new rule";
val _ = T "X4" |> in_locale "(saturated 9) f" |> in_block I "fb" |> made "X4 the command in the block" 0 |> x "end"
  |> state "X4 after end" {tops = "B a", arguments = "B a (0 met)", nodes = "B a (0 handed on)", reached = "B a: B a", widths = "B a 0 by hand", names = "A a as f, B a as fb"}
  |> zero |> x "declare r2 [template]" |> made "X4 a later rule completes the fact: cb and r2" 2 |> expect "X4 the names" [("f.r2", "R2 a"), ("f.cb", "C a"), ("fb.r2", undef)] |> clean "X4";

(*a fact that another command handed over: this walk settles a rule at it, and does not hand it over*)
val _ = writeln "\nX5  the argument below the fact is itself a fact handed over by the locale's command";
val _ = T "X5" |> in_locale "fb" |> in_locale "(saturated 9) f" |> in_block (x "declare r2 [template]") "(saturated 9) f" |> made "X5 the command in the block" 1 |> x "end"
  |> state "X5 after end" {tops = "A a", arguments = "A a (0 met), B a (1 met)", nodes = "A a (0 handed on), B a (0 handed on)", reached = "A a: A a; B a: A a; C a: A a",
      widths = "A a 2 by hand saturated 9, B a 2", names = "A a as f, B a as fb"} |> clean "X5";


(**** a stop said in a block ****)

(*the rules of the second package do not end; tg hands `gr a` to it*)
val _ = second_rules base ["gp", "pgrow"];
fun S name = begin name [base] |> x "declare tg [template [extract5]]" |> limit 20 |> x "locale L = fixes c :: nat" |> anew;
fun said_of fact st = (length (filter (fn s => String.isSubstring ("\"" ^ fact ^ "\"") s) (! Walk_Log.warnings)));
fun stops name n st = (verdict (name ^ ": the stop of H a is said " ^ nat n ^ " times") (said_of "H a" st = n); st);

(*the theory gets the width of the fact and the limit of its stop, as the walk left them*)
val _ = writeln "\nK1  the stop is said in the block and not again after it";
val _ = S "K1" |> x "context begin" |> cmd "h" |> stops "K1 in the block" 1 |> made "K1 in the block" 1 |> x "end" |> recorded "K1" "h" (NONE, SOME 20)
  |> zero |> cmd "h" |> stops "K1 again" 0 |> made "K1 the command again on the theory" 0 |> clean "K1";
val _ = writeln "\nK2  the locale's command has said it: in the block nothing is said and nothing written; the theory's own first stop is said";
val k = S "K2" |> cmd "(in L) h" |> stops "K2 in the locale" 1 |> made "K2 in the locale" 1;
val _ = k |> in_block I "h" |> stops "K2 in the block" 0 |> made "K2 in the block" 0 |> x "end" |> recorded "K2" "h" (NONE, NONE) |> equal "K2 the facts handed over" tops ""
  |> zero |> cmd "h" |> stops "K2 on the theory" 1 |> made "K2 on the theory" 1 |> clean "K2";
val _ = writeln "\nK3  a rule new in the block at the fact: the stop that the locale's command said is not the theory's";
val _ = k |> in_block (x "declare mh [template]") "h" |> stops "K3 in the block" 0 |> made "K3 in the block" 1 |> x "end" |> recorded "K3" "h" (NONE, NONE) |> equal "K3 the arguments" arguments "H a (1 met)"
  |> zero |> cmd "h" |> stops "K3 on the theory" 1 |> made "K3 on the theory" 1 |> clean "K3";
(*the walk of the command passes the node of the second package that the record has, also under a raised limit: the command written again says nothing,
  and as its walk leaves nothing at 30 the stop at 20 is given up*)
val _ = writeln "\nK4  the limit is raised in the block, the command written again and no rule new: the stop given up there is all that is new";
val _ = k |> in_block (limit 30) "h" |> stops "K4 in the block" 0 |> made "K4 in the block" 0 |> x "end" |> recorded "K4" "h" (NONE, NONE) |> equal "K4 the facts handed over" tops "H a"
  |> equal "K4 the arguments" arguments "H a (0 met)" |> clean "K4";
val _ = writeln "\nK5  the limit is raised in the block before the command is first written there: the stop said there is written with the limit of the block";
val _ = S "K5" |> in_block (limit 30) "h" |> stops "K5 in the block" 1 |> made "K5 in the block" 1 |> x "end" |> recorded "K5" "h" (NONE, SOME 30) |> equal "K5 the facts handed over" tops "H a" |> clean "K5";


(**** a node of another package below the fact ****)

(*the rules of the second package end: `gr a` gives `grp a`; both are entries under the instance `gr a`.  On a theory the note hands `gr a` over once more, so the last form of its node is automatic*)
val _ = second_rules base ["gp"];
fun N name = begin name [base] |> x "declare tg [template [extract5]]" |> x "locale L = fixes c :: nat" |> anew;
val _ = writeln "\nN1  in a block: the node and what it handed on are the theory's, and a later law at an entry completes the fact";
val _ = N "N1" |> x "context begin" |> cmd "(saturated 50) h" |> made "N1 in the block" 1 |> x "end"
  |> equal "N1 the facts handed over" tops "H a" |> equal "N1 the arguments" arguments "H a (1 met)" |> equal "N1 the nodes" nodes "H a (1 handed on), concept5 gr a (2 handed on)"
  |> equal "N1 the sets of facts" reached "H a: H a; gr a: H a; grp a: H a" |> zero |> x "declare mgp [template]" |> made "N1 a later law at the entry" 1 |> clean "N1";
val _ = writeln "\nN2  in a named locale: nothing on the theory; the locale has it, also where it is opened again";
val n = N "N2" |> cmd "(in L) (saturated 50) h" |> made "N2 in the locale" 1 |> state "N2 on the theory" nothing;
val _ = n |> x "context L begin" |> zero |> cmd "(saturated 50) h" |> made "N2 again in the locale" 0 |> x "declare mgp [template]" |> cmd "(saturated 50) h" |> made "N2 a rule of the locale at the entry" 1 |> x "end"
  |> state "N2 on the theory" nothing |> clean "N2";
(*the walk passed the node of the second package, whose step has not run on the theory: it is not written; what the walk saw behind it is in the sets of facts*)
val _ = writeln "\nN3  the locale's command, a block-only interpretation, a rule new at the fact";
val _ = n |> in_block (x "declare mh [template]") "(saturated 50) h" |> made "N3 in the block" 1 |> x "end"
  |> equal "N3 the facts handed over" tops "H a" |> equal "N3 the arguments" arguments "H a (1 met)" |> equal "N3 the nodes" nodes "H a (0 handed on)" |> equal "N3 the sets of facts" reached "H a: H a; gr a: H a; grp a: H a"
  |> zero |> cmd "(saturated 50) h" |> made "N3 the rest on the theory" 1 |> equal "N3 the nodes at the end" nodes "H a (1 handed on), concept5 gr a (2 handed on)" |> clean "N3";
val later_rule = axioms ["mgp3: `grp x ==> R4 x`"] #> zero #> x "declare mgp3 [template]";
val _ = writeln "\nN4  the same, a rule new at the entry of the second package";
val _ = n |> in_block (x "declare mgp [template]") "(saturated 50) h" |> made "N4 in the block" 1 |> x "end"
  |> (fn st => (writeln ("      (no expectation) the facts handed over and the entries: " ^ tops st); st)) |> equal "N4 the arguments" arguments "H a (0 met), grp a (1 met)" |> equal "N4 the nodes" nodes "H a (0 handed on), grp a (0 handed on)"
  |> equal "N4 the sets of facts" reached "H a: H a; gr a: H a; grp a: H a"
  (*what a user gets is the same in N4 and N5: the instance of tg and its own*)
  |> later_rule |> made "N4 a rule declared later at the entry" 2 |> clean "N4";
val _ = writeln "\nN5  as N4, where a rule of the locale has opened the entry before";
val _ = N "N5" |> x "context L begin" |> x "declare mgp2 [template]" |> cmd "(saturated 50) h" |> made "N5 in the locale" 2 |> x "end"
  |> in_block (x "declare mgp [template]") "(saturated 50) h" |> made "N5 in the block" 1 |> x "end" |> (fn st => (writeln ("      (no expectation) the facts handed over and the entries: " ^ tops st); st))
  |> equal "N5 the arguments" arguments "H a (0 met), grp a (1 met)" |> equal "N5 the nodes" nodes "H a (0 handed on), grp a (0 handed on)" |> equal "N5 the sets of facts" reached "H a: H a; gr a: H a; grp a: H a"
  |> later_rule |> made "N5 a rule declared later at the entry" 2 |> clean "N5";
(*the walk in the block changes nothing, so nothing is written; the command on the theory opens the node itself and reaches the entry, under the names of the theory's own instance*)
val _ = writeln "\nN6  as N3, the law at the entry declared before the locale's command, no new rule; then the command on the theory, or a later rule at the entry";
val n6 = begin "N6" [base] |> x "declare tg [template [extract5]] mgp [template]" |> x "locale L = fixes c :: nat" |> anew |> cmd "(in L) (saturated 50) h" |> made "N6 in the locale" 2
  |> in_block I "(saturated 50) h" |> made "N6 in the block" 0 |> x "end" |> equal "N6 the nodes" nodes "" |> equal "N6 the arguments" arguments "";
val _ = n6 |> zero |> cmd "(saturated 50) h" |> made "N6 the command on the theory" 2 |> instances "N6 the command on the theory" ["N6.h.Base.tg.Base.mgp: R1 a", "N6.h.Base.tg: gr a"] |> clean "N6";
val _ = n6 |> later_rule |> made "N6 a rule declared later at the entry" 0 |> zero |> cmd "(saturated 50) h" |> made "N6 the command after the later rule" 3
  |> instances "N6 the command after the later rule" ["N6.h.Base.tg.Base.mgp: R1 a", "N6.h.Base.tg.N6.mgp3: R4 a", "N6.h.Base.tg: gr a"] |> clean "N6 later";


(**** the count of a fact ****)

(*"nothing is instantiated" would be said, were the locale's 2 instances counted on the theory*)
val _ = writeln "\nL1  the N of the saturated form is just what the fact needs: the command on the theory after the block";
val _ = T "L1" |> in_locale "(saturated 2) f" |> in_block I "(saturated 2) f" |> made "L1 the command in the block" 0 |> x "end" |> zero |> cmd "(saturated 2) f" |> made "L1 the command on the theory" 2 |> clean "L1";


(**** one rule at two places ****)

(*declared before the block, the rule is new to the walk in the block, which makes its instance.  Declared after it, it finds nothing on the theory, as the walk in the block changed
  nothing; the command on the theory makes the instance*)
val _ = writeln "\nO  a rule before the block, and after it";
fun order name rule text =
  let
    val start = T name |> in_locale text |> zero; val d = x ("declare " ^ rule ^ " [template]");
    val instance = "f." ^ rule; val made = [(instance, if rule = "r1" then "R1 a" else "R2 a")];
  in
    start |> d |> in_block I text |> x "end" |> expect (name ^ " the rule before the block") made |> clean name;
    start |> in_block I text |> x "end" |> d |> expect (name ^ " the rule after the block") [(instance, undef)]
      |> cmd text |> expect (name ^ " then the command on the theory") made |> clean name
  end;
val _ = order "O1" "r1" "f";
val _ = order "O2" "r1" "(saturated 9) f";
val _ = order "O3" "r2" "(saturated 9) f";
val _ = summary ();
