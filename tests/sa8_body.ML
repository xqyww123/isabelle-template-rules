(* sa8: a fact handed to another package itself, on a theory: each entry that the package's step hands on there is a fact handed over to the templates,
   and is completed by a rule declared later and at a merge.  J has them with the count of its own that the step has at an entry's instance; P an entry
   that the walk passes. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rx_pre.ML");
val _ = writeln "BODY";
val ps = map (fn i => "p" ^ nat i) (1 upto 22);
val lib = begin "Lib" [probe]
  |> x "consts gr :: `nat => bool` grp :: `nat => bool` q :: `nat => bool` qp :: `nat => bool` LG :: `nat => bool` LP :: `nat => nat => bool` LQ :: `nat => bool` H :: `nat => bool` a :: nat"
  |> axioms (["gk: `gr a`", "h0: `H a`", "cend: `gr x ==> grp x`", "cq: `q x ==> qp x`", "mg: `gr x ==> LG x`", "gc: `grp x ==> q x`", "mq: `q x ==> LQ x`", "tg: `H x ==> gr x`", "hg: `H x ==> grp x`",
       "tq: `grp x ==> q x`"] @ map (fn i => "p" ^ nat i ^ ": `grp x ==> LP " ^ nat i ^ " x`") (1 upto 22))
  |> limit 20 |> finish;
val _ = (Cpt5.ask := false; second_rules lib ["cend", "cq"]);
fun T () = begin "T" [lib] |> anew;
val gk = x "declare gk [extract5]";
fun law name = x ("declare " ^ name ^ " [template]");
val chain = x "declare gc [template_chain!]";
fun has name props = equal (name ^ ": the instances") props_of props;

val _ = writeln "\nX1  the law first (the control)";
val _ = T () |> law "p1" |> gk |> has "X1" "LP 1 a";
val _ = writeln "\nX2  the fact, then a law at the entry `grp a`";
val _ = T () |> gk |> equal "X2 the facts handed over to the templates" tops "gr a, grp a" |> equal "X2 the sets of facts" reached "gr a: gr a; grp a: grp a"
  |> zero |> law "p1" |> gives "X2 the law" 1 [] |> has "X2" "LP 1 a" |> clean "X2";
val _ = T () |> law "mg" |> gk |> equal "X2' the sets of facts" reached "gr a: gr a; grp a: grp a" |> zero |> law "p1" |> gives "X2' with a law at `gr a` before the fact" 1 [] |> has "X2'" "LG a, LP 1 a";
val _ = writeln "\nX3  the fact, then a law at the fact, which is an entry too";
val _ = T () |> gk |> zero |> law "mg" |> gives "X3 the law" 1 [] |> has "X3" "LG a";
val _ = writeln "\nX4  a chain rule with `!` at the entry, a law at what it gives at distance 0";
val _ = T () |> chain |> law "mq" |> gk |> has "X4 the rules first" "LQ a, q a";
val _ = T () |> chain |> gk |> equal "X4 the sets of facts" reached "gr a: gr a; grp a: grp a; q a: grp a" |> zero |> law "mq" |> gives "X4 the law later" 1 [] |> has "X4 the law later" "LQ a, q a";
val _ = T () |> gk |> zero |> chain |> gives "X4' the chain rule later" 1 [] |> law "mq" |> gives "X4' the law after it" 1 [] |> has "X4'" "LQ a, q a" |> clean "X4";
val _ = writeln "\nX5  a merge of the fact and the law";
fun merge parents = (Cpt5.reset (); Tpl.reset (); begin "TC" parents);
val ta = begin "TA" [lib] |> gk |> finish; val tb = begin "TB" [lib] |> law "p1" |> finish;
val _ = merge [ta, tb] |> gives "X5" 1 [] |> has "X5" "LP 1 a";
val _ = merge [tb, ta] |> gives "X5 the other order" 1 [] |> has "X5 the other order" "LP 1 a";
(*what the package hands on for an instance is behind the first layer*)
val _ = writeln "\nX6  the entry of an instance that a list handed to the package, in the default form of the command";
val _ = T () |> x "declare tg [template [extract5]]" |> zero |> cmd "h0" |> gives "X6 the command" 1 [] |> law "p1" |> gives "X6 a law at the entry: not completed" 0 [];

(*22 laws at the entry `grp a`, above the limit, and tq, whose list hands its instance `q a` to the package: the
  same in the three.  The step at `q a` begins at the width of `q a`, 0*)
val _ = writeln "\nJ  the count of its own at an instance of an entry: the rule first, the rule later, a merge";
val tq = x "declare tq [template [extract5]]";
val laws = templates ps;
val j1 = T () |> laws |> tq |> anew |> gk |> says "J the rule first: nothing is said" [] |> equal "J the rule first: the table" registered "q a, gr a, qp a, grp a";
val props = props_of j1;
val _ = verdict "J the rule first: 22 laws and q a" (length (given_of j1) = 23);
fun same name = equal (name ^ ": the table") registered (registered j1) #> has name props;
val at_q = "q a: 0 of 20";
val _ = T () |> laws |> gk |> anew |> tq |> begins "J the rule later" ["q x: 0 of 20", at_q] |> gives "J the rule later" 1 [] |> same "J the rule later";
val ta = begin "TA" [lib] |> laws |> gk |> finish; val tb = begin "TB" [lib] |> tq |> finish;
val _ = merge [ta, tb] |> begins "J a merge" [at_q] |> gives "J a merge" 1 [] |> same "J a merge";
val _ = merge [tb, ta] |> begins "J a merge, the other order" [at_q] |> gives "J a merge, the other order" 1 [] |> same "J a merge, the other order";

(*an entry whose argument the walk of another fact opened before: the walk passes it, and it is recorded as handed over all the same.
  hg and gc reach `grp a` and `q a` from `H a`, two instances: at N = 2 the count of `H a` is full*)
val _ = writeln "\nP  an entry that the walk passes";
val h0 = cmd "(saturated 2) h0";
fun P prepare = T () |> x "declare hg [template_chain] gc [template_chain]" |> prepare |> anew;
val with_law = "LP 1 a, grp a, q a";
val _ = P (law "p1") |> h0 |> gk |> has "P the law first" with_law;
val _ = P I |> h0 |> gk |> equal "P the sets of facts" reached "H a: H a; gr a: gr a; grp a: H a, grp a; q a: H a" |> equal "P the facts handed over" tops "H a, gr a, grp a" |> zero |> law "p1" |> gives "P the law later" 1 [] |> has "P the law later" with_law |> clean "P";
val _ = P (law "p1") |> gk |> h0 |> has "P' the other order, the law first" with_law;
val _ = P I |> gk |> h0 |> equal "P' the facts handed over" tops "gr a, grp a, H a" |> zero |> law "p1" |> gives "P' the law later" 1 [] |> has "P' the other order, the law later" with_law |> clean "P'";
val ta = begin "TA" [lib] |> x "declare hg [template_chain] gc [template_chain]" |> h0 |> gk |> finish; val tb = begin "TB" [lib] |> law "p1" |> finish;
val _ = merge [ta, tb] |> has "P a merge brings the law" with_law;
val _ = merge [tb, ta] |> has "P a merge brings the law, the other order" with_law;
(*at distance 0 from the entry: reached by it too*)
val _ = T () |> x "declare hg [template_chain] gc [template_chain!]" |> anew |> h0 |> gk |> equal "P0 the sets of facts" reached "H a: H a; gr a: gr a; grp a: H a, grp a; q a: H a, grp a"
  |> law "mq" |> has "P0 a law at what lies at distance 0 from the entry" "LQ a, grp a, q a" |> clean "P0";
val _ = summary ();
