(* ld1: the loop detection's file alone, as the package loads it: 24 chains of steps, each with the answers of the detection *)
(*By (name, rule, k): the first premise of the rule is resolved with the fact, the other premises stay; the k-th part of the product.
  Given (name, rule, inst): the host says that the rule gave inst.
  Ask (name, rule): only the question.
  One answer for each question: "first": the rule is not on the chain; "none": it is, and no loop; else the loop in general, and whether
  the choice of the rule to withhold withholds it*)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
structure Loop = Forward_Loop_Detection;

val st = begin "T" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` ff :: `nat => nat` gg :: `nat => nat` f2 :: `nat => nat => nat` M :: `(nat => nat) => bool` isoP :: `nat => nat => (nat => nat) => bool` invf :: `nat => (nat => nat) => nat => nat` R :: `nat => nat => bool` hom :: `nat => nat => (nat => nat) => bool` grp :: `nat => bool` img :: `nat => (nat => nat) => nat => nat` ex :: `nat list => bool` gh :: `nat => nat => bool` sg :: `nat => nat => bool` res :: `nat => nat => nat` triv :: `nat => nat` P4 :: `nat => nat => bool` hh :: `nat => nat => nat` ap :: `(nat => nat) => nat` myconj :: `bool => bool => bool`"
  |> x ("axiomatization where " ^ space_implode " and "
      ["a1h: `M f ==> M (%x. f x + 1)`", "a1f: `isoP G H h ==> isoP H G (invf G h)`", "a2: `R a b ==> R b a`",
       "a9h: `M f ==> M (%x. f (f x))`", "a9f: `P x ==> P (f2 x x)`", "tr: `R a b ==> R b c ==> R a c`",
       "comp: `hom G K f ==> hom K L g ==> hom G L (%x. g (f x))`", "desc: `ex (x # y # l) ==> ex (y # l)`",
       "restr: `gh G y ==> sg I G ==> gh (res G I) y`", "pq: `P x ==> Q x`", "qp: `Q x ==> P (ff x)`",
       "a8: `hom G K f ==> grp G ==> grp K ==> hom G (img K f G) f`", "a8b: `grp G ==> hom G K f ==> grp K ==> hom G (img K f G) f`",
       "pc: `P x ==> Q x & P (ff x)`", "pa: `P x ==> ALL y. P (f2 x y)`", "r3: `P4 (hh (hh u1 u2) x) w ==> P4 (hh x (hh z u1)) (ff w)`",
       "un: `P4 (ff x) w ==> P4 v (gg w)`", "ng: `R a b ==> R (gg b) (gg a)`", "al: `(!!i. P (k i)) ==> P (ap k)`", "sgt: `sg (triv G) G`",
       "tp: `P x ==> myconj (Q x) (P (ff x))`", "d2: `myconj A B ==> B`", "ti: `P x ==> Q x --> P (ff x)`"])
  |> x ("lemma fixes p f g h :: `nat => nat` and a b c d e G H K L :: nat assumes " ^ space_implode " and "
       ["m0: `M p`", "i0: `isoP G H h`", "r_ab: `R a b`", "r_bc: `R b c`", "p0: `P a`", "h0: `hom G G f`", "hGK: `hom G K f`",
        "hKL: `hom K L g`", "e0: `ex [1, 2, 3, 4, 5]`", "g0: `gh G a`", "grpG: `grp G`", "grpK: `grp K`",
        "q4: `P4 (hh (hh a b) (hh c d)) e`", "u0: `P4 (ff a) b`"] ^ " shows True")
  |> x "proof -" |> clean "the axioms";
val ctxt = Toplevel.context_of st;
val thy = Proof_Context.theory_of ctxt;
val get = Proof_Context.get_thm ctxt;
val line = Pretty.unformatted_string_of o Syntax.pretty_term (Config.put show_markup false ctxt);

datatype spec = By of string * thm * int | Given of string * thm * thm | Ask of string * thm;
(*every step may be withheld*)
fun chosen loop =
  (case Loop.round_origins thy loop of
    SOME {writers, joiners} => (member (op =) writers 1 andalso (null joiners orelse member (op =) joiners 1)) orelse null writers
  | NONE => true);
fun ask run chain name =
  if not (Loop.used chain (name, 0)) then "first"
  else
    (case Loop.find_loop ctxt run {bound = 1000000, accept = K true} chain (name, 0) of
      NONE => "none"
    | SOME (loop as {domain, image, ...}) =>
        (if chosen loop then "withheld: " else "applied: ") ^ line domain ^ " becomes " ^ line image);
fun go _ [] _ = []
  | go run (Ask (name, _) :: rest) (th, chain) = ask run chain name :: go run rest (th, chain)
  | go run (spec :: rest) (th, chain) =
      let
        val (name, rule, which, prod) =
          (case spec of
            By (name, rule, k) => (name, rule, k, fn () => Loop.normal ctxt (th RS rule))
          | Given (name, rule, inst) => (name, rule, 0, fn () => inst)
          | Ask _ => raise Match);
        val answer = ask run chain name;
        val (moves, part) = nth (Loop.open_moves (prod ())) which;
        val chain' = Loop.extend run {key = (name, 0), label = name, rule = rule, moves = moves, prop = Thm.prop_of part} chain;
      in answer :: go run rest (part, chain') end;
fun case_from title fact specs wanted =
  let val got = go (Loop.new_run ()) specs (fact, Loop.start (Thm.prop_of fact)) in
    writeln ("\n" ^ title); List.app (fn s => writeln ("      " ^ s)) got;
    if got = wanted then () else List.app (fn s => writeln ("      <<< expected: " ^ s)) wanted;
    verdict title (got = wanted)
  end;
fun case_ title fact = case_from title (get fact);
fun by k n = By (n, get n, k);
fun ask_ n = Ask (n, get n);
val none = "none"; val first = "first";
fun held a b = "withheld: " ^ a ^ " becomes " ^ b;
fun applied a b = "applied: " ^ a ^ " becomes " ^ b;
fun times n a = replicate n a;

val _ = case_ "L1  A1: mono f ==> mono (%x. f x + 1), a loop of one step" "m0" (times 3 (by 0 "a1h")) (first :: times 2 (held "M ?f" "M (%x. ?f x + 1)"));
val _ = case_ "L2  A1 first-order" "i0" (times 3 (by 0 "a1f")) (first :: times 2 (held "isoP ?G ?H ?h" "isoP ?H ?G (invf ?G ?h)"));
val _ = case_ "L3  A2: R a b ==> R b a" "r_ab" (times 3 (by 0 "a2")) [first, none, none];
val _ = case_ "L4  A9: %x. f (f x) is not seen" "m0" (times 4 (by 0 "a9h")) (first :: times 3 none);
val _ = case_ "L5  A9 first-order" "p0" (times 3 (by 0 "a9f")) (first :: times 2 (held "P ?x" "P (f2 ?x ?x)"));
val _ = case_ "L6  F2: the descent through a list" "e0" (times 4 (by 0 "desc")) (first :: times 3 none);
val _ = case_ "L7  two rules" "p0" (map (by 0) ["pq", "qp", "pq", "qp", "pq"])
  [first, first, applied "P ?x" "P (ff ?x)", held "Q ?x" "Q (ff ?x)", applied "P ?x" "P (ff ?x)"];
val a8_loop = held "hom ?G ?K ?f" "[| grp ?G; grp ?K |] ==> hom ?G (img ?K ?f ?G) ?f";
val _ = case_ "L8  A8, the other premises left" "hGK" (times 3 (by 0 "a8")) (first :: times 2 a8_loop);
val _ = case_ "L9  A8, the other premises removed" "hGK" [Given ("a8", get "a8", get "a8" OF map get ["hGK", "grpG", "grpK"]), ask_ "a8"] [first, a8_loop];
val a8b = Thm.permute_prems 0 1 (get "a8b");
val _ = case_ "L10 the trigger premise second" "hGK" [Given ("a8b", a8b, get "a8b" OF map get ["grpG", "hGK", "grpK"]), Ask ("a8b", a8b)]
  [first, held "hom ?G ?K ?f" "[| grp ?K; grp ?G |] ==> hom ?G (img ?K ?f ?G) ?f"];
val ac = get "tr" OF map get ["r_ab", "r_bc"];
val _ = case_ "L11 F1, a step recorded as one by tr itself" "r_ab" [Given ("tr", get "tr", ac), ask_ "tr"] [first, held "R ?a ?b" "R ?b ?c ==> R ?a ?c"];
val w_ab = get "r_ab" RS get "tr"; val w_ac = ac RS get "tr";
val _ = case_ "L12 F1, each partly filled rule a rule of its own" "r_bc" [By ("w_ab", w_ab, 0), Ask ("w_ab", w_ab), Ask ("w_ac", w_ac)] [first, none, first];
val _ = case_ "L13 a composition, a step recorded as one by comp itself" "hGK" [Given ("comp", get "comp", get "comp" OF map get ["hGK", "hKL"]), ask_ "comp"]
  [first, held "hom ?G ?K ?f" "hom ?K ?L ?g ==> hom ?G ?L (%x. ?g (?f x))"];
val _ = case_ "L14 a composition at hom G G f, partly filled" "h0" (times 3 (By ("w1", get "h0" RS get "comp", 0))) [first, none, none];
val _ = case_ "L15 F4 with a family in the second premise" "g0" (times 3 (By ("wt", get "sgt" RSN (2, get "restr"), 0)))
  (first :: times 2 (held "gh ?G ?y" "gh (res ?G (triv ?G)) ?y"));
val _ = case_ "L16 an instance that is a conjunction, its second part" "p0" (times 3 (by 1 "pc")) (first :: times 2 (held "P ?x" "P (ff ?x)"));
val _ = case_ "L17 an instance that is a universal quantification" "p0" (times 3 (by 0 "pa")) (first :: times 2 (held "P ?x" "P (f2 ?x ?x1)"));
val _ = case_ "L18 a rule that brings in a variable (§3.4 (b))" "q4" (times 3 (by 0 "r3"))
  (first :: times 2 (held "P4 (hh (hh ?u1.0 ?u2.0) (hh ?u1.2 ?u2.2)) ?w" "P4 (hh (hh ?u1.2 ?u2.2) (hh ?z ?u1.0)) (ff ?w)"));
val _ = case_ "L19 a round that goes on by unification alone" "u0" (times 4 (by 0 "un")) (first :: times 3 none);
val _ = case_ "L20 R a b ==> R (gg b) (gg a) (§3.4 (a))" "r_ab" [by 0 "ng", by 0 "ng", ask_ "ng"] (first :: times 2 (held "R ?a ?b" "R (gg ?b) (gg ?a)"));
val fam = (get "pa" OF [get "p0"]) RS @{thm spec};
val i1 = fam RS get "al"; val i2 = i1 RS get "al";
val _ = case_from "L21 a trigger premise with a parameter: nothing found, no exception" fam [Given ("al", get "al", i1), Given ("al", get "al", i2), ask_ "al"] [first, none, none];
val _ = equal "L22 can_deepen, can_grow" (fn _ => commas (map (fn n => n ^ " " ^ Bool.toString (Loop.can_deepen (get n)) ^ " " ^ Bool.toString (Loop.can_grow (get n))) ["pq", "desc", "a2", "tr"]))
  "pq false false, desc true false, a2 false false, tr true true" st;
val _ = case_ "L23 a dest rule a step of its own" "p0" (map (by 0) ["tp", "d2", "tp", "d2"] @ [ask_ "tp"])
  [first, first, held "P ?x" "P (ff ?x)", applied "myconj ?A (P ?x1)" "myconj (Q ?x1) (P (ff ?x1))", held "P ?x" "P (ff ?x)"];
val by_mp = By ("mp", @{thm mp}, 0);
val _ = case_ "L24 mp a step of its own" "p0" [by 0 "ti", by_mp, by 0 "ti", by_mp, ask_ "ti"]
  [first, first, held "P ?x" "Q ?x ==> P (ff ?x)", applied "?P --> P ?x1" "?P ==> Q ?x1 --> P (ff ?x1)", held "P ?x" "Q ?x ==> P (ff ?x)"];
val _ = summary ();
