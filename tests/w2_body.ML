(* w2: the walk and its record on a theory: the merge of two records (MG, MJ), two facts that reach one argument (D), a rule declared late (T),
   the same instances in every order (G, TW).  Commands as Isar text. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";
val thy1 = Context.the_global_context ();
val nat = string_of_int;
fun given_of st =
  let val thy = Toplevel.theory_of st in
    Tpl.given (Context.Theory thy)
    |> map (oneline o Syntax.string_of_term_global thy) |> sort_strings
  end;
fun n_given st = nat (length (given_of st));
fun made_by name n text st =
  let val _ = Tpl.reset (); val st' = exec text st in
    writeln ("      " ^ Tpl.stats ()); verdict (name ^ ": " ^ nat (! Tpl.made) ^ " made") (! Tpl.made = n); st'
  end;
fun dec n a = "declare " ^ n ^ " [" ^ a ^ "]";
fun cmd n = "template_instantiation " ^ n;

(** MG: T0 = Probe: the rules, fa.  TA: a law of R0, fb.  TB: a law of A.  TC imports both **)

fun mfix ch = state_of thy1
  |> exec "consts sc :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" R0 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" A :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\""
  |> exec ("axiomatization q0 :: \"nat \<Rightarrow> nat\" and q1 :: \"nat \<Rightarrow> nat\" where fa: \"R0 q0\" and fb: \"R0 q1\"" ^
      " and law_r_1 [template [simp]]: \"R0 f \<Longrightarrow> f (sc 1 x) = sc 1 (f x)\"" ^
      " and law_r_2 [template [simp]]: \"R0 f \<Longrightarrow> f (sc 2 x) = sc 2 (f x)\"" ^
      " and to_a [" ^ ch ^ "]: \"R0 f \<Longrightarrow> A f\"" ^
      " and law_a_1 [template [simp]]: \"A f \<Longrightarrow> f (sc 1 x) = sc 1 (f x)\"" ^
      " and law_r_8: \"R0 f \<Longrightarrow> f (sc 8 x) = sc 8 (f x)\" and law_a_8: \"A f \<Longrightarrow> f (sc 8 x) = sc 8 (f x)\"");
fun names_of st = facts_with ".f" st |> filter (fn (n, ths) => exists Tpl.is_instance ths) |> map #1 |> space_implode " ";
fun mg title ch [a0, a1, a2, a3, a4, a5, a6, a7] at_begin after_ =
  let
    val _ = writeln ("\nMG  to_a is [" ^ ch ^ "]");
    val t0 = mfix ch |> made_by (title ^ " T0 fa") a0 (cmd "fa") |> made_by (title ^ " T0 fa again") 0 (cmd "fa") |> finish;
    val ta = begin "TA" [t0] |> made_by (title ^ " TA the law of R0 declared: the completion at fa") a1 (dec "law_r_8" "template [simp]")
      |> made_by (title ^ " TA fa") a2 (cmd "fa") |> made_by (title ^ " TA fb") a3 (cmd "fb") |> finish;
    val tb = begin "TB" [t0] |> made_by (title ^ " TB the law of A declared") a4 (dec "law_a_8" "template [simp]")
      |> made_by (title ^ " TB fa") a5 (cmd "fa") |> finish;
    val _ = Tpl.reset ();
    val tc = begin "TC" [ta, tb];
    val _ = writeln ("      TC begins: " ^ Tpl.stats ());
    val _ = verdict (title ^ " TC at its beginning: " ^ nat (! Tpl.made) ^ " made") (! Tpl.made = a6);
    val _ = tc |> equal (title ^ " TC names at its beginning") names_of at_begin
      |> made_by (title ^ " TC fa") a7 (cmd "fa") |> made_by (title ^ " TC fb") 0 (cmd "fb")
      |> equal (title ^ " TC names") names_of after_;
  in () end;
(*one layer on a theory: the law of A reaches neither fa nor fb.  An instance is named under the theory in which it is bound*)
val _ = mg "MG" "template_chain" [3, 1, 0, 4, 0, 0, 0, 0]
  "Probe.fa.Probe.law_r_1 Probe.fa.Probe.law_r_2 Probe.fa.Probe.to_a TA.fa.Probe.law_r_8 TA.fb.Probe.law_r_1 TA.fb.Probe.law_r_2 TA.fb.Probe.law_r_8 TA.fb.Probe.to_a"
  "Probe.fa.Probe.law_r_1 Probe.fa.Probe.law_r_2 Probe.fa.Probe.to_a TA.fa.Probe.law_r_8 TA.fb.Probe.law_r_1 TA.fb.Probe.law_r_2 TA.fb.Probe.law_r_8 TA.fb.Probe.to_a";
(*with `!` the first layer includes what lies at distance 0; an instance is made once for the theory*)
val _ = mg "MG!" "template_chain!" [4, 1, 0, 5, 1, 0, 1, 0]
  "Probe.fa.Probe.law_a_1 Probe.fa.Probe.law_r_1 Probe.fa.Probe.law_r_2 Probe.fa.Probe.to_a TA.fa.Probe.law_r_8 TA.fb.Probe.law_a_1 TA.fb.Probe.law_r_1 TA.fb.Probe.law_r_2 TA.fb.Probe.law_r_8 TA.fb.Probe.to_a TB.fa.Probe.law_a_8 TC.fb.Probe.law_a_8"
  "Probe.fa.Probe.law_a_1 Probe.fa.Probe.law_r_1 Probe.fa.Probe.law_r_2 Probe.fa.Probe.to_a TA.fa.Probe.law_r_8 TA.fb.Probe.law_a_1 TA.fb.Probe.law_r_1 TA.fb.Probe.law_r_2 TA.fb.Probe.law_r_8 TA.fb.Probe.to_a TB.fa.Probe.law_a_8 TC.fb.Probe.law_a_8";

(** D: zh and gh, two facts that reach one argument **)
val hom = state_of thy1
  |> exec "consts ring_hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" monoid_hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" group_hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\""
  |> exec "consts car :: \"nat \<Rightarrow> nat set\" addm :: \"nat \<Rightarrow> nat\" ZZ :: nat Z5 :: nat red :: \"nat \<Rightarrow> nat\" u :: \"nat \<Rightarrow> nat\" pl :: \"nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat\""
  |> exec ("axiomatization where to_add: \"ring_hom A B f \<Longrightarrow> monoid_hom (addm A) (addm B) f\"" ^
      " and g2m: \"group_hom A B f \<Longrightarrow> monoid_hom A B f\"" ^
      " and hom_closed: \"monoid_hom R S f \<Longrightarrow> x \<in> car R \<Longrightarrow> f x \<in> car S\"" ^
      " and zh: \"ring_hom ZZ Z5 red\" and gh: \"group_hom (addm ZZ) (addm Z5) red\"" ^
      " and hom_add: \"ring_hom R S f \<Longrightarrow> f (pl R x y) = pl S (f x) (f y)\" and hom_one: \"ring_hom R S f \<Longrightarrow> f (u R) = u S\"" ^
      " and to_monoid: \"ring_hom R S f \<Longrightarrow> monoid_hom R S f\" and hom_mult: \"monoid_hom R S f \<Longrightarrow> f (pl R x y) = pl S (f x) (f y)\"");
val law_gh = "?x : car (addm ZZ) ==> red ?x : car (addm Z5)";
val c1 = [dec "to_add" "template_chain", dec "g2m" "template_chain!"];
val lw = [dec "hom_closed" "template"];
fun case_ name n steps st =
  (writeln ("\n" ^ name); Tpl.reset ();
   st |> fold exec steps
   |> equal (name ^ ": instances in the theory") n_given n);
(*gh.hom_closed is made in both orders, and adding a chain rule without ! never removes a law: the instances of
  to_add and g2m, one proposition by two rules, and the law: 3*)
val both = [("gh.hom_closed", law_gh), ("zh.hom_closed", undef)];
val _ = hom |> case_ "D1 the rules, zh, gh" "3" (c1 @ lw @ [cmd "zh", cmd "gh"]) |> expect "D1 names" both;
val _ = hom |> case_ "D2 the rules, gh, zh" "3" (c1 @ lw @ [cmd "gh", cmd "zh"]) |> expect "D2 names" both;
val _ = hom |> case_ "D1' the two chain rules in the other order, zh, gh" "3" (rev c1 @ lw @ [cmd "zh", cmd "gh"]) |> expect "D1' names" both;
val _ = hom |> case_ "D2' the two chain rules in the other order, gh, zh" "3" (rev c1 @ lw @ [cmd "gh", cmd "zh"]) |> expect "D2' names" both;
val _ = hom |> case_ "D3 zh, gh, the law late" "3" (c1 @ [cmd "zh", cmd "gh"] @ lw) |> expect "D3 names" both;
val _ = hom |> case_ "D4 zh, gh, g2m late" "3" ([hd c1] @ lw @ [cmd "zh", cmd "gh", dec "g2m" "template_chain!"]) |> expect "D4 names" both;
(*a chain rule without !: its result is recorded as handed on, not opened*)
val _ = hom |> case_ "D5 zh alone" "1" (c1 @ lw @ [cmd "zh"]) |> expect "D5 names" [("zh.hom_closed", undef), ("zh.to_add", "monoid_hom (addm ZZ) (addm Z5) red")];
(*one command with both facts, in both orders: the same*)
val _ = hom |> case_ "D6 one command, zh gh" "3" (c1 @ lw @ [cmd "zh gh"]) |> expect "D6 names" both;
val _ = hom |> case_ "D7 one command, gh zh" "3" (c1 @ lw @ [cmd "gh zh"]) |> expect "D7 names" both;
(*an argument is opened wherever a walk reaches it at distance 0, also one that the record has as handed on and
  not opened by another way, here at a later hand-over; the first layer is made whatever the limit*)
val _ = writeln "\nP  a proof, the limit 1: zh leaves the argument, then gh";
val _ = hom |> fold exec (c1 @ lw) |> exec "declare [[forward_app_limit = 1]]" |> exec "notepad begin"
  |> exec "note zh [apply_templates]" |> expect "P after zh" [("zh.hom_closed", undef)]
  |> exec "note gh [apply_templates]" |> expect "P after gh" both;

(** T: a law or the chain rule declared after the command: the default form makes 3
    instances in each of the four orders, with ! 5 **)
fun four ch n =
  let
    val rs = [dec "hom_add" "template", dec "hom_one" "template", dec "to_monoid" ch, dec "hom_mult" "template", dec "hom_closed" "template"];
    fun late i = nth_drop i rs @ [cmd "zh", nth rs i];
  in
    [("all first", rs @ [cmd "zh"]), ("hom_one late", late 1), ("to_monoid late", late 2), ("hom_closed late", late 4)]
    |> List.app (fn (s, ss) => ignore (hom |> case_ ("T " ^ ch ^ ", " ^ s) n ss))
  end;
val _ = four "template_chain" "3";
val _ = four "template_chain!" "5";

(** G: a rule with ! that applies to its own result, and a second way: the same instances in all 120 orders **)
val gst = state_of thy1
  |> exec "consts G :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\" c :: nat f1 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where grow: \"G x \<Longrightarrow> G (Suc x)\" and g0: \"G 0\" and b0: \"B c\" and brg: \"B x \<Longrightarrow> G (Suc 0)\" and qlaw: \"G x \<Longrightarrow> f1 x = x\"";
fun perms [] = [[]]
  | perms xs = maps (fn x => map (cons x) (perms (remove (op =) x xs))) xs;
fun quiet text st = (case try_exec text st of (NONE, st') => st' | (SOME e, _) => error e);
fun survey name steps st =
  let
    val rs = map (fn p => (given_of (fold quiet p st), p)) (perms steps);
    val classes = AList.group (op =) rs;
    val _ = List.app (fn (r, ps) => writeln ("      in " ^ nat (length ps) ^ " orders " ^ nat (length r) ^ " instances: " ^
      commas_quote r ^ "\n         e.g. " ^ space_implode "; " (hd ps))) classes;
  in classes |> map (fn (r, ps) => nat (length ps) ^ " orders " ^ nat (length r)) |> sort_strings |> commas end;
val steps = [dec "grow" "template_chain!", dec "brg" "template_chain!", dec "qlaw" "template", cmd "g0", cmd "b0"];
val _ = writeln "\nG  the distance asked on the way of the walk";
val _ = gst |> equal "G by the way" (survey "G" steps) "120 orders 7"
  |> equal "G g0 only by the way" (survey "G" [nth steps 0, nth steps 2, nth steps 3]) "6 orders 4";
val rules_first = [dec "grow" "template_chain!", dec "brg" "template_chain!", dec "qlaw" "template"];

val _ = gst |> fold exec (rules_first @ [cmd "g0", cmd "b0"]) |> equal "G the rules first, g0 then b0" n_given "7";

(** MJ: one argument handed on without ! in one parent and with ! in the other, or twice by the same step: the two are
    joined, and a law declared in the merging theory reaches it, in both import orders; where neither has ! it does not **)
val mj0 = state_of thy1 |> exec "consts H :: \"nat \<Rightarrow> bool\" N :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> bool\" c :: nat"
  |> exec "axiomatization where h: \"H c\" and hn: \"H x \<Longrightarrow> N x\" and hn2: \"H y \<Longrightarrow> N y\" and nw: \"N x \<Longrightarrow> W x\"" |> exec (cmd "h") |> finish;
val ma = begin "MA" [mj0] |> exec (dec "hn" "template_chain") |> finish; val mb = begin "MB" [mj0] |> exec (dec "hn" "template_chain!") |> finish;
val mc = begin "MC" [mj0] |> exec (dec "hn" "template_chain [simp]") |> finish;
fun mj n parents e = begin "MD" parents |> label ("\nMJ  " ^ n) |> exec (dec "nw" "template") |> clean ("MJ " ^ n) |> expect ("MJ " ^ n) [("h.nw", e)];
val _ = mj "MA (no !), MB (!)" [ma, mb] "W c"; val _ = mj "MB (!), MA (no !)" [mb, ma] "W c"; val _ = mj "MA, MC (both without !)" [ma, mc] undef;
val _ = begin "ME" [mj0] |> label "\nMJ  the same step hands on twice, in one theory" |> exec (dec "hn" "template_chain") |> exec (dec "nw" "template") |> expect "MJ before" [("h.nw", undef)] |> exec (dec "hn" "template_chain!") |> clean "MJ" |> expect "MJ then with !" [("h.nw", "W c"), ("h.hn", "N c"), ("h.hn'", undef)];

(** TW: two rules with ! that hand one argument on from one node.  r1: A x ==> B x, r2: A (s x) ==> B (s x),
    bk: B x ==> A (t x), all with !.  From a0: A (s c): r1 and r2 both hand on B (s c); behind it bk gives A (t (s c)), where r1 fits and r2 does not.
    One result in all orders **)
val tw = state_of thy1
  |> exec "consts A :: \"nat \<Rightarrow> bool\" B :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> bool\" s :: \"nat \<Rightarrow> nat\" t :: \"nat \<Rightarrow> nat\" c :: nat"
  |> exec "axiomatization where r1: \"A x \<Longrightarrow> B x\" and r2: \"A (s x) \<Longrightarrow> B (s x)\" and bk: \"B x \<Longrightarrow> A (t x)\" and bw: \"B x \<Longrightarrow> W x\" and a0: \"A (s c)\"";
val tw_steps = [dec "r1" "template_chain!", dec "r2" "template_chain!", dec "bk" "template_chain!", dec "bw" "template", cmd "a0"];
val _ = writeln "\nTW  two rules with ! that hand on one argument";
val _ = tw |> check "TW the same instances in all 120 orders" (fn st =>
  let val r = survey "TW" tw_steps st in writeln ("      " ^ r); not (String.isSubstring "," r) end);

val _ = writeln ("\nload " ^ load ());
val _ = summary ();
