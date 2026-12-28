(* sa6: the step of another package below a fact handed over with its first layer only: at an instance it has a count of its own, in every walk of
   one layer; the command written again passes the instance.  A to D on a theory, L in a named locale, K in a block. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val ls = map (fn i => "l" ^ nat i) (1 upto 25); val ps = map (fn i => "p" ^ nat i) (1 upto 22);
val lib = begin "Lib" [probe]
  |> x "consts H :: `nat => bool` L :: `nat => nat => bool` LP :: `nat => nat => bool` gr :: `nat => bool` grp :: `nat => bool` q :: `nat => bool` qp :: `nat => bool` kk :: `nat => nat` ff :: `nat => nat` a :: nat"
  |> axioms (["h0: `H a`", "tg: `H x ==> gr x`", "gk: `gr a`", "tq: `grp x ==> q x`", "cq: `q x ==> qp x`", "cend: `gr x ==> grp x`", "grow: `gr x ==> gr (ff x)`",
       "cup: `gr x ==> grp (kk x)`", "cdown: `grp (kk x) ==> gr (ff x)`"] @
     map (fn i => "l" ^ nat i ^ ": `H x ==> L " ^ nat i ^ " x`") (1 upto 26) @ map (fn i => "p" ^ nat i ^ ": `grp x ==> LP " ^ nat i ^ " x`") (1 upto 22))
  |> limit 20 |> finish;
fun second ask names = (Cpt5.ask := ask; second_rules lib names);
(*25 laws at H, so that the count of `H a` is 26 when the step at the instance `gr a` begins*)
fun T () = begin "T" [lib] |> templates ls;
val tg = x "declare tg [template [extract5]]";
val at_a = "gr a: 0 of 20";
val entries = nat o number_registered;
val stop = limit_text' "H a" 20;

(*the rule first, the rule later, a merge: the same instances and the same facts of the second package on the theory; a stop and a loop are said at the command and
  at the declaration, and not at the merge.  At a declaration the list is read once on an instance of its own, `gr x`*)
fun case_ name (ask, names) said (shown, table) =
  let
    val _ = second ask names;
    val first = T () |> tg |> anew |> cmd "h0" |> begins (name ^ " the rule, then the command") (replicate 6 at_a)
      |> gives (name ^ " the rule, then the command: 25 laws and gr a") 26 said |> equal (name ^ " the rule, then the command: the table") shown table;
    val props = props_of first;
    fun same name = equal (name ^ ": the instances") props_of props #> equal (name ^ ": the table") shown table;
    val _ = T () |> cmd "h0" |> anew |> tg |> begins (name ^ " the command, then the rule") ["gr x: 0 of 20", at_a]
      |> gives (name ^ " the command, then the rule") 1 said |> same (name ^ " the command, then the rule");
    val ta = begin "TA" [lib] |> templates ls |> cmd "h0" |> finish; val tb = begin "TB" [lib] |> tg |> finish;
    fun merge parents = (Cpt5.reset (); Tpl.reset (); begin "TC" parents |> begins (name ^ " a merge") [at_a] |> gives (name ^ " a merge") 1 [] |> same (name ^ " a merge"));
    val _ = merge [ta, tb]; val _ = merge [tb, ta];
  in first |> clean name |> anew end;

val _ = writeln "\nA  the rules of the second package end";
val a = case_ "A" (false, ["cend"]) [] (registered, "gr a, grp a");
val _ = a |> cmd "h0" |> begins "A again" [] |> gives "A again" 0 [];
(*in a proof one count holds for the whole walk: the instance is registered, and its rule does not begin*)
val _ = T () |> tg |> x "lemma True" |> x "proof -" |> anew |> x "note h0 [apply_templates]" |> begins "A in a proof, the theory without the command" ["gr a: 26 of 20"]
  |> gives "A in a proof" 26 [limit_text "H a" 20] |> puts "A in a proof" 0;

val _ = writeln "\nB  they do not end, and the loop detection does not see them";
val b = case_ "B" (false, ["grow"]) [stop] (entries, "20");
(*the walk of the command passes `gr a`; the instance handed to the second package itself goes on from its width, 20*)
val _ = b |> cmd "h0" |> begins "B again" [] |> gives "B again" 0 []
  |> limit 100 |> cmd "h0" |> begins "B the limit at 100, the command again" [] |> gives "B the limit at 100, the command again" 0 [] |> equal "B the limit at 100: the entries" entries "20"
  |> x "declare h0.tg [extract5]" |> begins "B then the instance handed to the second package itself" (replicate 5 "gr a: 20 of 100") |> equal "B then the instance itself: the entries" entries "100";
val _ = b |> anew |> x "declare l26 [template]" |> begins "B a law of H declared later" ["gr a: 20 of 20"] |> gives "B a law of H declared later" 1 [] |> puts "B a law of H declared later" 0 |> clean "B";

val _ = writeln "\nC  they go round";
val c = case_ "C" (true, ["cup", "cdown"]) [loop_text "H a" [("grp (kk a)", [("cdown", "gr (ff a)"), ("cup", "grp (kk (ff a))")], ("grp (kk ?x)", "grp (kk (ff ?x))"))]]
  (registered, "gr a, gr (ff a), grp (kk a), grp (kk (ff a))");
val _ = c |> cmd "h0" |> begins "C again" [] |> gives "C again" 0 [] |> clean "C again";

(*22 laws at the entry `grp a` and tq, whose instance `q a` its list hands to the second package again; the count of `gr a` is 25 then*)
val _ = writeln "\nD  an entry that the second package hands over on a theory";
val _ = second false ["cend", "cq"];
fun D () = begin "T" [lib] |> templates ps |> x "declare tq [template [extract5]]" |> anew;
val table = "q a, gr a, qp a, grp a";
fun on_theory name st =
  let val thy = Toplevel.theory_of st in state_of (Context.theory_map (Walk.hand_over (Cpt5.node (Global_Theory.get_thm thy name))) thy) end;
val _ = D () |> on_theory "gk" |> begins "D on the theory" [at_a, "q a: 0 of 20"] |> gives "D on the theory: 22 laws and q a" 23 [] |> equal "D on the theory: the table" registered table;
val _ = D () |> x "declare gk [extract5]" |> clean "D" |> equal "D by a declaration: the table" registered table;

val _ = writeln "\nL  the default form in a named locale";
val lo = x "locale lo = fixes n :: nat" #> anew;
fun in_locale name said =
  T () |> tg |> lo |> cmd "(in lo) h0" |> begins (name ^ " in a locale") (replicate 5 at_a) |> gives (name ^ " in a locale") 26 said |> equal (name ^ " in a locale: nothing on the theory") registered ""
  (*where the locale is opened the list is applied once more; the command passes `gr a`*)
  |> cmd "(in lo) h0" |> begins (name ^ " again in the locale") [at_a] |> gives (name ^ " again in the locale") 0 [] |> clean (name ^ " in a locale");
val _ = second false ["cend"]; val _ = in_locale "L the rules end," [];
val _ = second false ["grow"]; val _ = in_locale "L the rules do not end," [stop];

val _ = writeln "\nK  the default form in a block";
(*how often the note applies the list in a block is only printed*)
fun begin_there name st =
  let val steps = ! Cpt5.began; val _ = Cpt5.began := [] in
    writeln ("      began " ^ nat (length steps) ^ " times, at " ^ commas (distinct (op =) steps));
    verdict (name ^ ": each step with its own count") (not (null steps) andalso forall (fn s => s = at_a) steps); st
  end;
fun in_block name said (shown, table) =
  T () |> tg |> x "context fixes n :: nat begin" |> anew |> cmd "h0" |> begin_there (name ^ " in a block") |> gives (name ^ " in a block") 26 said
  |> cmd "h0" |> begins (name ^ " again in the block") [] |> gives (name ^ " again in the block") 0 []
  |> x "end" |> equal (name ^ " after the block: the table") shown table |> clean (name ^ " in a block");
val _ = second false ["cend"]; val _ = in_block "K the rules end," [] (registered, "gr a, grp a");
val _ = second false ["grow"]; val _ = in_block "K the rules do not end," [stop] (entries, "20");
val _ = summary ();
