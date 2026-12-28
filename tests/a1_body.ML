(* a1: a dest rule that opens a part of its own result is refused at its declaration, at any limit on the dest steps; what is accepted;
   a loop among rules that are already in the table. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` C1 :: `nat => bool` Q :: `nat => bool` R :: `nat => nat => bool` R3 :: `nat => nat => nat => bool` pr2 :: `nat => nat => nat` c0 :: nat c1 :: nat grp :: `nat => bool` mem :: `nat => nat => bool` prd :: `nat => nat => nat`"
  |> x "axiomatization where lin: `Q x ==> Q (Suc x)` and dq: `Q x ==> Q (pr2 x x)` and qc: `Q x ==> C1 x` and cq: `C1 x ==> Q x` and q1: `Q x ==> A (pr2 x x)` and aq: `A x ==> Q x` and dm: `mem x G ==> mem x (prd G G) & grp G` and deep: `A x ==> B x & (ALL y. R x y --> A y & B y)`"
  |> x "axiomatization where down: `Q (Suc x) ==> Q x` and rnd: `R c0 y ==> R y c0` and inst: `R3 x x y ==> R3 c0 x (pr2 y y)` and bq: `B x ==> Q x` and lr3: `R3 x y z ==> B x`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]"; val out = x "end";
val defaults = [@{thm conjunct1}, @{thm conjunct2}, @{thm spec}, @{thm mp}, @{thm bspec}];
fun table_of context = commas (map (show (Context.proof_of context)) (filter_out (member Thm.eq_thm_prop defaults) (Template_Rules.dest_rules_of context)));
fun table st = table_of (Context.Theory (Toplevel.theory_of st)); fun table_here st = table_of (Context.Proof (Toplevel.context_of st));
val d = " [template_argument_dest]";
fun declare n = "declare " ^ n ^ d;

(*the whole error, its lines joined*)
fun error_is name msg text st = (writeln ("> " ^ bq text); equal name (the_default "accepted" o #1 o try_exec (bq text)) msg st);
(*no full stop at the end of the text*)
fun refused name prop = error_is name
  ("The template dest rule   \"" ^ prop ^ "\" is not registered: it opens its own result, so taking a fact apart with it does not end");
(*the error comes at any limit: at the default one, 100, and at 1*)
fun at_limits f =
 (T () |> label "\nat the default limit" |> f 100 ", the default limit";
  T () |> label "\nat the limit 1" |> x "declare [[template_argument_dest_limit = 1]]" |> f 1 ", the limit 1");

(*refused: sym, conjI, Q ?x ==> Q (Suc ?x), the second of two rules that go round together, both doubling rules, two rules that double
  together; each of two rules is the second in one of the orders*)
val rows =
 [("sym", [], "?s = ?t ==> ?t = ?s"), ("conjI", [], "[| ?P; ?Q |] ==> ?P & ?Q"), ("lin", [], "Q ?x ==> Q (Suc ?x)"),
  ("cq", ["qc"], "C1 ?x ==> Q ?x"), ("qc", ["cq"], "Q ?x ==> C1 ?x"),
  ("dq", [], "Q ?x ==> Q (pr2 ?x ?x)"), ("aq", ["q1"], "A ?x ==> Q ?x"), ("q1", ["aq"], "Q ?x ==> A (pr2 ?x ?x)")];
val _ = at_limits (fn _ => fn at => fn st =>
  rows |> List.app (fn (n, firsts, prop) =>
    st |> fold (fn n' => ok ("O1 " ^ n' ^ ", the first" ^ at) (declare n')) firsts |> refused ("O1 " ^ n ^ at) prop (declare n) |> K ()));

(*the text by lines: the proposition in quotes, after two spaces, on a line of its own*)
val _ = verdict "O1 the text by lines"
  (((Thm.attribute_declaration Template_Declaration.dest_add @{thm sym} (Context.Proof (Proof_Context.init_global st0)); "accepted")
    handle ERROR msg => XML.content_of (YXML.parse_body msg)) =
      "The template dest rule\n  \"?s = ?t ==> ?t = ?s\"\nis not registered: it opens its own result, so taking a fact apart with it does not end");

(*a rule that doubles the fact at each step is an error at its command, as written or in its exported form; it is accepted where G stays fixed:
  in a locale, and by notes [template_argument_dest] = ... in the header of a block*)
val dbl = "l [template_argument_dest]: `mem x G ==> mem x (prd G G) & grp G` sorry"; val fixed = "mem ?x G ==> mem ?x (prd G G) & grp G";
val _ = at_limits (fn _ => fn at => fn st =>
  st |> x "context fixes G :: nat begin" |> refused ("O2 in a block that fixes G" ^ at) "mem ?x ?G ==> mem ?x (prd ?G ?G) & grp ?G" ("lemma " ^ dbl) |> out |> equal ("O2 nothing on the theory" ^ at) table ""
  |> x "locale lg = fixes G :: nat" |> ok ("O2 in a locale" ^ at) ("lemma (in lg) " ^ dbl) |> x "context lg begin" |> equal ("O2 the locale's table" ^ at) table_here fixed |> out
  |> ok ("O2 notes in the header" ^ at) "context fixes G :: nat notes [template_argument_dest] = dm[of _ G] begin" |> equal ("O2 the block's table" ^ at) table_here fixed |> out
  |> equal ("O2 the theory's table" ^ at) table "" |> clean ("O2" ^ at) |> K ());
(*a bundle on the theory: nothing is said, and there is no rule*)
val _ = T () |> label "\nO3  a rule that doubles, where nothing is said" |> ok "O3 the bundle" ("bundle bn = dq" ^ d) |> ok "O3 on the theory" "unbundle bn" |> equal "O3 silently no rule" table "";

(*accepted: the five default rules, IntD1, IntD2, Q (Suc ?x) ==> Q ?x, R c0 ?y ==> R ?y c0, and a rule that goes round and doubles on an instance
  alone, R3 x x y ==> R3 c0 x (pr2 y y)*)
val names = ["conjunct1", "conjunct2", "spec", "mp", "bspec"]; val others = ["IntD1", "IntD2", "down", "rnd", "inst"];
val _ = T () |> label "\nO4  still accepted" |> fold (fn n => x ("declare " ^ n ^ " [template_argument_dest del]")) names |> check "O4 no dest rule" (null o Template_Rules.dest_rules_of o Context.Theory o Toplevel.theory_of)
  |> fold (fn n => ok ("O4 " ^ n) (declare n)) (names @ others) |> clean "O4"
  |> check "O4 the default rules" (fn st => eq_list Thm.eq_thm_prop (take 5 (Template_Rules.dest_rules_of (Context.Theory (Toplevel.theory_of st))), defaults))
  |> equal "O4 the others" table "?c : ?A Int ?B ==> ?c : ?A, ?c : ?A Int ?B ==> ?c : ?B, Q (Suc ?x) ==> Q ?x, R c0 ?y ==> R ?y c0, R3 ?x ?x ?y ==> R3 c0 ?x (pr2 ?y ?y)";
(*at an application the limit ends such a rule; it is small here, since the fact doubles*)
val _ = T () |> label "\nO5  the last of them at an application" |> x "declare lr3 [template]" |> x (declare "inst") |> x "lemma r3: `R3 c0 c0 c1` sorry" |> x "lemma True proof -" |> x "note [[template_argument_dest_limit = 3]]" |> clean "O5" |> zero
  |> ok "O5 the command goes on" "note r3 [apply_templates]" |> said "O5 the guard's warning" ["Failed to take the following template argument apart   \"R3 c0 c0 c1\" after 3 dest steps in a row (template_argument_dest_limit = 3); no template rule is applied to it. It stopped at   \"R3 c0 c0 (pr2 (pr2 (pr2 c1 c1)"] |> made "O5" 0;

(*two rules that a merge has brought together go round; a third rule that leads to them meets the limit on the depth*)
val merged =
  let val a = begin "TA" [st0] |> ok "O6 the one" (declare "qc") |> finish; val b = begin "TB" [st0] |> ok "O6 the other" (declare "cq") |> finish;
  in begin "TC" [a, b] |> label "\nO6  a loop among rules already in the table" |> equal "O6 the table" table "Q ?x ==> C1 ?x, C1 ?x ==> Q ?x" end;
fun at_the_limit steps = "The template dest rule   \"B ?x ==> Q ?x\" is not registered: taking its own result apart has not ended after " ^ steps;
val _ = merged |> error_is "O6 the default limit" (at_the_limit "100 dest steps in a row (template_argument_dest_limit = 100)") (declare "bq")
  |> x "declare cq [template_argument_dest del]" |> ok "O6 one of the two removed" (declare "bq") |> equal "O6 the table after it" table "Q ?x ==> C1 ?x, B ?x ==> Q ?x";
val _ = merged |> x "declare [[template_argument_dest_limit = 1]]" |> error_is "O6 the limit 1" (at_the_limit "1 dest step (template_argument_dest_limit = 1)") (declare "bq") |> clean "O6";

(*a rule that opens its own result only after four dest steps of the default rules; below that depth the limit ends it first: an error in either case*)
val _ = at_limits (fn n => fn at => fn st =>
  (if n = 100 then refused ("O7 deep" ^ at) "A ?x ==> B ?x & (ALL y. R ?x y --> A y & B y)" (declare "deep") st else no ("O7 deep" ^ at) "is not registered" (declare "deep") st) |> K ());

(*CPU time of the test alone, and beside it of the whole registration by the attribute in a visible proof context; no expectation*)
fun thm n = Global_Theory.get_thm st0 n;
fun time f = let val start = Timing.start (); val _ = f (); val {cpu, elapsed, ...} = Timing.result start in (Time.toMicroseconds cpu, Time.toMicroseconds elapsed) end;
fun least f = fold (fn _ => fn (c, e) => let val (c', e') = time f in (Int.min (c, c'), Int.min (e, e')) end) (2 upto 50) (time f);
fun print_time (cpu, elapsed) = "cpu " ^ nat cpu ^ " us, elapsed " ^ nat elapsed ^ " us";
fun row (name, table) =
  let
    val th = thm name; val context = fold (Template_Store.add_dest_rule o thm) table (Context.Proof (Proof_Context.init_global st0));
    fun test () = (Template_Store.own_parts_of (Template_Store.add_dest_rule th context) th; "ends") handle Template_Store.OPENS_OWN => "opens its own result";
    fun register () = (if Template_Store.has_dest_rule (Thm.attribute_declaration Template_Declaration.dest_add th context) th then "registered" else "SILENTLY NO RULE") handle ERROR _ => "the error";
  in writeln ("ROW " ^ name ^ implode (map (prefix " after ") table) ^ " | " ^ test () ^ ": " ^ print_time (least test) ^ " | " ^ register () ^ ": " ^ print_time (least register)) end;
val _ = writeln ("\nTIMES, the least of 50; load " ^ load ());
val _ = List.app row (map (fn (n, firsts, _) => (n, firsts)) rows @ [("dm", []), ("deep", [])] @ map (rpair []) (names @ others));
val _ = writeln ("load " ^ load ());
val _ = summary ();
