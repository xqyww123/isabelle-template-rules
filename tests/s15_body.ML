(* s15: rules with one theorem and one text of the list, whose facts in the list differ, are different rules *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
fun count n name st = (verdict (name ^ ": " ^ nat n ^ " rules") (length (Tpl.rules_of (Context.Theory (Toplevel.theory_of st))) = n); writeln ("      rules: " ^ on_thy st); st);
val st0 = begin "S0" [probe]
  |> x "axiomatization hm :: `(nat => nat) => bool` and c1 :: nat and c2 :: nat and d1 :: nat and d2 :: nat and f0 :: `nat => nat` and L2 :: `nat => nat => bool` where k0: `hm f0` and e1: `c1 = d1` and e2: `c2 = d2` and lw: `hm f ==> L2 (f c1) (f c2)` and sc: `hm f ==> x = y ==> f x = f y`"
  |> x "locale L = fixes c :: nat and d :: nat assumes eq: `c = d`" |> finish;
fun T () = begin "T" [st0];
val ints = x "interpretation a: L c1 d1 by standard (rule e1)" #> x "interpretation b: L c2 d2 by standard (rule e2)";
(*each interpretation gives its own law under its own name*)
val app = [("k0.a.app", "f0 c1 = f0 d1"), ("k0.b.app", "f0 c2 = f0 d2")];
val ap = x "context L begin" #> x "lemmas app [template [OF eq]] = sc" #> x "end";
val _ = T () |> label "\nU2  a closed rule with a list that names a fact of the locale, two interpretations" |> ap |> ints |> count 2 "U2" |> cmd "k0" |> clean "U2" |> expect "U2" app;
val _ = T () |> label "\nU2'  the command first" |> ap |> cmd "k0" |> ints |> clean "U2'" |> expect "U2'" app;
(*one law at two interpretations: its second instance is k0.b.lwL*)
val _ = T () |> label "\nA  one law at two interpretations whose list values differ" |> x "context L begin" |> x "lemmas lwL [template [simplified eq]] = lw" |> x "end" |> ints |> cmd "k0" |> clean "A" |> expect "A" [("k0.a.lwL", "L2 (f0 d1) (f0 c2)"), ("k0.b.lwL", "L2 (f0 c1) (f0 d2)"), ("k0.b.lwL'", undef)];
(*two sibling theories with a fact defs each: the merge has both lists, in either import order*)
val t = T () |> finish;
fun side n e = begin n [t] |> x ("lemmas defs = " ^ e) |> x "declare lw [template [simplified defs]]" |> finish;
val (ta, tb) = (side "TA" "e1", side "TB" "e2");
val (l1, l2) = ("L2 (f0 d1) (f0 c2)", "L2 (f0 c1) (f0 d2)");
val _ = begin "M1" [ta, tb] |> label "\nB1  imports TA TB" |> count 2 "B1" |> cmd "k0" |> clean "B1" |> expect "B1" [("k0.lw", l1), ("k0.lw'", l2)];
val _ = begin "M2" [tb, ta] |> label "\nB2  imports TB TA" |> count 2 "B2" |> cmd "k0" |> clean "B2" |> expect "B2" [("k0.lw", l2), ("k0.lw'", l1)];
(*equal text with equal facts stays one rule*)
val _ = begin "U4" [t] |> label "\nU4  equal text, equal facts" |> x "declare lw [template [simplified e1]]" |> x "declare lw [template [ simplified  e1 ]]" |> count 1 "U4";
fun same n = begin n [t] |> x "declare lw [template [simplified e1]]" |> finish;
val _ = begin "SM" [same "SA", same "SB"] |> label "\nU4m  in two theories and their merge" |> count 1 "U4m";
val _ = T () |> label "\nU4i  two interpretations at one instance" |> ap |> x "interpretation a: L c1 d1 by standard (rule e1)" |> x "interpretation b: L c1 d1 by standard (rule e1)" |> count 1 "U4i" |> cmd "k0" |> clean "U4i";
val _ = summary ();
