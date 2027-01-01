(* rs3: the size of an instance is counted before RS makes it, and one above the bound of 100,000 is refused.  N: the size of what RSN gives beside the count,
   which is that size and one for each beta-step; the steps are counted by hand where the rule is resolved without parameters.  B: the bound itself; U: the
   unifier's own bound; D: rules that make their fact larger; X: the texts of the warning, word for word; Y: what else holds at the bound. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat => nat => (nat => nat) => bool` DS :: `nat set => (nat => nat) => nat` ds :: `nat set => (nat => nat => nat) => nat => nat` magma :: `nat set => (nat => nat => nat) => bool` closed :: `nat set => (nat => nat) => bool` M :: `(nat => nat) => bool` MP :: `('a => nat) => 'a => bool` MF :: `((nat => nat) => nat) => bool` MC :: `(((nat => nat) => nat => nat) => (nat => nat) => nat => nat) => ((nat => nat) => nat => nat) => bool`"
  |> x "consts Q :: `nat => bool` Q2 :: `nat => nat => bool` B0 :: `nat => bool` B1 :: `nat => bool` W :: `(nat => nat) => (nat => nat) => bool` Qi :: `nat => bool` PN :: `nat => bool` g2 :: `nat => nat => nat` gg :: `nat => nat` sc :: `nat => nat => nat` c0 :: nat d0 :: nat p :: `nat => nat`"
  |> x "consts S0 :: `nat set` A0 :: `nat set` I0 :: `nat set` opn :: `nat => nat => nat` G0 :: `nat => nat` K0 :: nat f0 :: `nat => nat => nat` G2 :: `nat => nat => nat` f2 :: `nat => nat => nat => nat` Gc :: nat fc :: `nat => nat`"
  |> clean "the constants" |> finish;
val ax = ax_in st0;
val context = Context.Theory st0 |> Context_Position.set_visible_generic false;
val ctxt0 = Proof_Context.init_global st0;
fun rd s = Syntax.read_term ctxt0 (bq s);
fun mk t = Skip_Proof.make_thm st0 (HOLogic.mk_Trueprop t);
val natT = HOLogic.natT;
val g2 = rd "g2"; val c0 = rd "c0"; val gg = rd "gg";
fun bal leaf 1 = leaf | bal leaf k = g2 $ bal leaf (k div 2) $ bal leaf (k - k div 2);
fun lam t = Abs ("x", natT, t);
val size_thm = size_of_term o Thm.prop_of;

(*the size of what RSN gives; the count of the probe where the steps are known, else at least that size*)
fun N (name, rule, i, arg, size, steps) =
  let
    val rsn = size_thm (arg RSN (i, rule));
    val a = R.probe context arg (i, rule);
    val ok =
      rsn = size andalso
      (case (a, steps) of
        (R.Too_Large, _) => size + the_default 0 steps > 100000
      | (R.Unifier n, SOME k) => n = size + k
      | (R.Unifier n, NONE) => n >= size andalso n <= 100000
      | _ => false);
  in
    writeln ("== " ^ name ^ ": argument " ^ nat (size_thm arg) ^ ", RSN " ^ nat rsn ^ ", the probe " ^
      (case a of R.Too_Large => "too large" | R.Unifier n => nat n | R.No_Unifier => "no unifier" | R.Several_Unifiers => "several unifiers") ^
      (if ok then "" else "      <<< expected: " ^ nat size ^ (case steps of SOME k => " and " ^ nat k ^ " steps" | NONE => "")));
    verdict ("N " ^ name) ok
  end;
val dsr = ax "(!!i. i : ?I ==> hom (?G i) ?K (?f i)) ==> hom (DS ?I ?G) ?K (ds ?I ?f)";
val par = ax "(!!i. hom (?G i) ?K (?f i)) ==> hom (DS UNIV ?G) ?K (ds UNIV ?f)";
val mag = ax "(!!x y. x : ?S ==> y : ?S ==> ?opr x y : ?S) ==> magma ?S ?opr";
val clo = ax "(!!x. x : ?A ==> ?f x : ?A) ==> closed ?A (%x. ?f (?f x))";
val cl1 = ax "(!!x. x : ?A ==> ?f x : ?A) ==> closed ?A (%x. g2 (?f x) (?f x))";
val asn = ax "(!!x. ?f (?f x) : ?A ==> ?f x : ?A) ==> closed ?A ?f";
val pol = Thm.varifyT_global (ax "MP ?f ?x ==> Q (?f ?x)");
val pos = ax "B0 ?y ==> M ?f ==> B1 ?z ==> Q2 (?f ?y) (?f ?z)";
val sev = ax "M (%x. ?f (?g x)) ==> W ?f ?g";
val idm = ax "M ?f ==> ?f (?f ?x) = ?f ?x";
val fam = ax "?i : I0 ==> hom (G0 ?i) K0 (f0 ?i)"; val fam2 = ax "?i : I0 ==> Qi ?i ==> hom (G0 ?i) K0 (f0 ?i)";
val famv = ax "hom (G0 ?i) K0 (f0 ?i)"; val fam22 = ax "?i : I0 ==> ?j : I0 ==> hom (G2 ?i ?j) K0 (f2 ?i ?j)";
val plain = ax "hom Gc K0 fc"; val opc = ax "?x : S0 ==> ?y : S0 ==> opn ?x ?y : S0"; val a2 = ax "?x : A0 ==> g2 ?x ?x : A0";
val msc = ax "M (%x. sc 0 (sc 1 x))"; val mcond = ax "Qi ?n ==> M (%x. sc ?n x)"; val mp = ax "M p";
fun famk m k =
  let val i = Var (("i", 0), natT) in
    Skip_Proof.make_thm st0 (Logic.mk_implies (HOLogic.mk_Trueprop (HOLogic.mk_mem (i, rd "I0")),
      HOLogic.mk_Trueprop (rd "hom" $ bal i m $ rd "K0" $ lam (g2 $ bal i (k div 2) $ bal (Bound 0) (k div 2)))))
  end;
fun ak k =
  let val x = Var (("x", 0), natT) in
    Skip_Proof.make_thm st0 (Logic.mk_implies (HOLogic.mk_Trueprop (HOLogic.mk_mem (x, rd "A0")), HOLogic.mk_Trueprop (HOLogic.mk_mem (bal x k, rd "A0"))))
  end;
val _ = writeln "\nN   the count beside what RSN gives";
val _ = List.app N
 [("fam at dsr", dsr, 1, fam, 28, NONE), ("fam2 at dsr", dsr, 1, fam2, 40, NONE), ("famv at dsr", dsr, 1, famv, 15, NONE), ("fam22 at dsr", dsr, 1, fam22, 45, NONE),
  ("plain at dsr", dsr, 1, plain, 11, NONE), ("a family 8, 8", dsr, 1, famk 8 8, 65, NONE), ("a family 64, 64", dsr, 1, famk 64 64, 373, NONE),
  ("a family 512, 512", dsr, 1, famk 512 512, 2837, NONE), ("famv at par", par, 1, famv, 15, NONE), ("fam at par", par, 1, fam, 23, NONE), ("plain at par", par, 1, plain, 11, NONE),
  ("opc at mag", mag, 1, opc, 54, NONE), ("a2 at clo", clo, 1, a2, 30, NONE), ("8 at clo", clo, 1, ak 8, 216, NONE), ("64 at clo", clo, 1, ak 64, 12368, NONE),
  ("256 at clo", clo, 1, ak 256, 196880, NONE), ("8 at cl1", cl1, 1, ak 8, 64, NONE), ("64 at cl1", cl1, 1, ak 64, 400, NONE), ("256 at cl1", cl1, 1, ak 256, 1552, NONE),
  (*the count is of the whole proposition that RS would give, the assumptions of the trigger premise too, also where no instance is made in the end: 197,646
  symbols from an argument of 519*)
  ("8 at asn", asn, 1, ak 8, 238, NONE), ("64 at asn", asn, 1, ak 64, 12558, NONE), ("256 at asn", asn, 1, ak 256, 197646, NONE),
  (*one step at Q (?f ?x), and at the second type 2 ^ 8 - 1 for the eight applications of (%y. g2 y y), each in both arguments of the g2 above it*)
  ("pol at nat", pol, 1, mk (rd "MP :: (nat => nat) => nat => bool" $ lam (bal (Bound 0) 8) $ bal c0 8), 129, SOME 1),
  ("pol at nat => nat", pol, 1, mk (rd "MP :: ((nat => nat) => nat) => (nat => nat) => bool" $ Abs ("h", natT --> natT, funpow 8 (fn t => Bound 0 $ t) c0) $ lam (g2 $ Bound 0 $ Bound 0)), 513, SOME 256),
  (*a constant applied has no step; an abstraction one for each application that the normal form does*)
  ("p at pos", pos, 2, mp, 14, SOME 0), ("msc at pos", pos, 2, msc, 20, SOME 2), ("mcond at pos", pos, 2, mcond, 20, SOME 2),
  ("msc at idm", idm, 1, msc, 16, SOME 3), ("mcond at idm", idm, 1, mcond, 14, SOME 3)];
fun answers name (rule, i) arg e = row false context ("N " ^ name) (rule, i) arg e;
val _ = answers "sc at sev" (sev, 1) msc Several;
val _ = answers "p at sev" (sev, 1) mp Several;
val _ = answers "no unifier" (idm, 1) plain None;

val _ = writeln "\nB   the bound: above 100,000, each beta-step one symbol";
(*T, a proposition's 2 symbols and a term of 2 m - 1, or 2 m under gg*)
val pn = ax "PN ?a ==> Q ?a"; val mq = ax "M ?f ==> Q (?f c0)";
fun one name rule t size steps = N ("B " ^ name, rule, 1, mk t, size, SOME steps);
val _ = one "100,000 symbols, no step" pn (rd "PN" $ (gg $ bal c0 49999)) 100000 0;
val _ = one "100,001 symbols" pn (rd "PN" $ bal c0 50000) 100001 0;
val _ = one "99,999 symbols and one step" mq (rd "M" $ lam (bal (Bound 0) 49999)) 99999 1;
(*so an instance of at most 100,000 symbols is refused where its symbols and beta-steps together pass 100,000*)
val _ = one "100,000 symbols and one step" mq (rd "M" $ lam (gg $ bal (Bound 0) 49999)) 100000 1;
fun large name th i arg =
  let val {cpu, elapsed, ...} = #1 (Timing.timing (fn () => Timeout.apply (Time.fromSeconds 20) (fn () => answers name (th, i) arg Large) ()) ())
  in writeln ("      " ^ Time.toString cpu ^ " s cpu"); verdict ("N " ^ name ^ ", under 1 s")
    (Time.toReal cpu < 1.0 orelse Time.toReal elapsed < 1.0) (*cpu is that of the process, of other bodies at once too*) end;
(*a law that would give 2,097,153 symbols at a fact of 24*)
val mf = ax "MF ?F ==> Q (?F (%y. g2 y y))";
val mf20 = mk (rd "MF" $ Abs ("h", natT --> natT, funpow 20 (fn t => Bound 0 $ t) c0));
val _ = verdict "B MF: 24 symbols, RSN gives 2,097,153" (size_thm mf20 = 24 andalso size_thm (mf20 RSN (1, mf)) = 2097153);
val _ = large "B MF" mf 1 mf20;
(*Church numerals: a fact of 44 symbols, where the steps alone pass the bound*)
fun church T k = Abs ("f", T --> T, Abs ("x", T, funpow k (fn t => Bound 1 $ t) (Bound 0)));
val chn = mk (rd "MC" $ church (natT --> natT) 18 $ church natT 18);
val _ = verdict "B Church numerals: 44 symbols" (size_thm chn = 44);
val _ = large "B Church numerals" (ax "MC ?n ?m ==> Q (?n ?m (%x. x) c0)") 1 chn;

(*the unifier is called in a context that is not visible, since in a visible one it prints*)
val _ = writeln "\nU   the unifier's own bound";
val deep = ax "Q (?f c0) ==> Q (?f d0)"; val qd = mk (rd "Q (gg d0)");
val low = Config.put_generic Unify.search_bound 0;
fun no_unifier context = (fn _ => (case R.probe context qd (1, deep) of R.No_Unifier => true | _ => false));
val _ = begin "T" [st0] |> silent |> check "U not visible: no unifier" (no_unifier (low context)) |> says "U not visible" []
  |> check "U visible: no unifier" (no_unifier (low (Context.Theory st0))) |> says "U visible, for comparison" ["Unification bound exceeded -- see unify trace for details"];
val _ = begin "T" [st0] |> x "declare [[unify_search_bound = 0]]" |> x "axiomatization where deep [template]: `Q (f c0) ==> Q (f d0)` and qd: `Q (gg d0)`" |> silent |> x "lemma True proof -"
  |> x "note qd [apply_templates?]" |> gives "U in a walk" 0 [] |> clean "U";

val _ = writeln "\nD   rules that make their fact larger end at the bound";
fun law i = "l" ^ nat i ^ ": `M f ==> f (sc " ^ nat i ^ " x) = sc " ^ nat i ^ " (f x)`";
val stD = begin "SD" [st0] |> axioms (map law (1 upto 4)) |> axioms ["dbl: `M f ==> M (%x. f (f x))`", "tri: `M f ==> M (%x. f (f (f x)))`", "sqq: `M f ==> M (%x. f (g2 (f x) (f (f x))))`", "h: `M (%x. g2 x x)`"]
  |> x "declare l1 [template] l2 [template] l3 [template] l4 [template]" |> clean "D the rules" |> finish;
fun one_text rule fact = "Failed to apply template rule `" ^ rule ^ "` to the following fact\n  `" ^ fact ^ "`\nbecause the result is too large (term size > 100000)";
fun D rule n = begin "T" [stD] |> silent |> label ("\nD  " ^ rule) |> x ("declare " ^ rule ^ " [template_chain]") |> cmd "(saturated) h" |> gives ("D " ^ rule) n [one_text rule "M (%x. g2 x x)"] |> clean ("D " ^ rule);
val _ = D "dbl" 19; val _ = D "tri" 14; val _ = D "sqq" 14;

val _ = writeln "\nX   the texts";
(*eight leaves: at a rule that applies f six times 8 ^ 6 leaves*)
val f8 = "g2 (g2 (g2 x x) (g2 x x)) (g2 (g2 x x) (g2 x x))"; val f8' = "g2 (g2 (g2 x x) (g2 x x)) (g2 (g2 x x) (g2 x c0))";
val six = "f (f (f (f (f (f c0)))))"; val six' = "?f (?f (?f (?f (?f (?f c0)))))";
val names = map (fn i => "b" ^ nat i) (1 upto 17);
val stX = begin "SX" [st0] |> axioms (map_index (fn (i, b) => b ^ ": `M f ==> Q2 (sc " ^ nat i ^ " c0) (" ^ six ^ ")`") names)
  |> axioms ["v: `M f ==> Q2 y (" ^ six ^ ")`", "small: `M f ==> Q (f c0)`", "h: `M (%x. " ^ f8 ^ ")`", "h2: `M (%x. " ^ f8 ^ ") & M (%x. g2 x " ^ "(" ^ f8 ^ "))`", "k: `M (%x. g2 c0 (" ^ f8 ^ "))`", "cond: `c0 = d0 ==> B0 d0`", "hc: `M (%x. " ^ f8 ^ ") & (ALL x. x = d0 --> B0 x)`"]
  |> clean "X the rules" |> finish;
fun fact st a = Syntax.string_of_term (Config.put show_markup false (Toplevel.context_of st)) (Thm.prop_of (Proof_Context.get_thm (Toplevel.context_of st) a));
val stX0 = state_of (Theory.begin_theory ("Y", Position.none) [stX]);
val h = fact stX0 "h"; val h2 = fact stX0 "h2"; val k = fact stX0 "k";
val _ = verdict "X the fact stands on one line" (h = "M (%x. " ^ f8 ^ ")");
fun T rules = begin "T" [stX] |> silent |> fold (fn r => x ("declare " ^
  (if String.isSubstring "[" r then unsuffix "]" r ^ ", template]" else r ^ " [template]"))) rules;
fun last fact n = "to the following fact\n  `" ^ fact ^ "`\nbecause the " ^ (if n = 1 then "result is" else "results are") ^ " too large (term size > 100000)";
fun list n rows = "Failed to apply " ^ nat n ^ " template rules\n" ^ cat_lines (map (prefix "  ") rows) ^ "\n";
val q = enclose "`" "`";
(*the text is the same in both forms of the attribute and at the command*)
fun in_all name rules a text = List.app (fn (form, f) => ignore (T rules |> label ("\nX " ^ name ^ ", " ^ form) |> silent |> f |> gives ("X " ^ name ^ ", " ^ form) 0 [text] |> clean ("X " ^ name)))
 [("by hand", x "lemma True proof -" #> x ("note " ^ a ^ " [apply_templates]")), ("automatic", x "lemma True proof -" #> x ("note " ^ a ^ " [apply_templates?]")), ("the command", cmd a), ("saturated", cmd ("(saturated) " ^ a))];
val _ = in_all "one" ["b1"] "h" ("Failed to apply template rule `b1` " ^ last h 1);
val _ = in_all "one rule twice" ["b1"] "h2" ("Failed to apply template rule `b1` 2 times " ^ last h2 2);
val _ = in_all "two" ["b2", "b1"] "h" ("Failed to apply template rules `b2` and `b1` " ^ last h 2);
val _ = in_all "three, in the order of application" ["b3", "b1", "b2"] "h" (list 3 [q "b3", q "b1", q "b2"] ^ last h 3);
val _ = in_all "five" (take 5 names) "h" (list 5 (map q (take 5 names)) ^ last h 5);
val _ = in_all "six" (take 6 names) "h" (list 6 (map q (take 5 names) @ ["and 1 more"]) ^ last h 6);
val _ = in_all "seventeen" names "h" (list 17 (map q (take 5 names) @ ["and 12 more"]) ^ last h 17);
(*three rules at two parts: the number is that of the rules*)
val _ = in_all "three rules at two parts" ["b1", "b2", "b3"] "h2" (list 3 [q "b1", q "b2", q "b3"] ^ last h2 6);
(*a rule without a name*)
val nameless = "v[of _ c0]"; val nameless2 = "v[of _ d0]";
fun prop y = q ("M ?f ==> Q2 " ^ y ^ " (" ^ six' ^ ")");
val _ = in_all "without a name" [nameless] "h" ("Failed to apply the template rule\n  " ^ prop "c0" ^ "\n" ^ last h 1);
val _ = in_all "without a name, in a list" ["b1", nameless, "b2"] "h" (list 3 [q "b1", prop "c0", q "b2"] ^ last h 3);
val _ = in_all "without a name, twice" [nameless] "h2" ("Failed to apply the template rule\n  " ^ prop "c0" ^ "\n2 times " ^ last h2 2);
val _ = in_all "two, one without a name" ["b1", nameless] "h" (list 2 [q "b1", prop "c0"] ^ last h 2);

val _ = writeln "\nY   what else holds at the bound";
val txt = "Failed to apply template rule `b1` " ^ last h 1;
fun proof st = x "lemma True proof -" st;
(*the other rules at that argument go on; the walk goes on and is not recorded as stopped*)
val _ = T ["b1", "small"] |> label "\nY1 another rule" |> silent |> proof |> x "note h [apply_templates]" |> gives "Y1 another rule goes on" 1 [txt] |> clean "Y1";
(*the rule is met at that argument: a later hand-over does not count again*)
val _ = T ["b1"] |> label "\nY2 handed over again" |> silent |> proof |> x "note h [apply_templates]" |> gives "Y2 the first time" 0 [txt] |> x "note h [apply_templates]" |> gives "Y2 by hand again" 0 []
  |> x "note h [apply_templates?]" |> gives "Y2 automatic" 0 [] |> x "note small [template]" |> x "note h [apply_templates?]" |> gives "Y2 a rule more" 1 [] |> clean "Y2";
(*"No template rule applies" is not said where the bound refused the only instantiation, by hand either; nothing is said of another part, which has a premise and
  no rule; a fact that no rule fits has that warning alone*)
val _ = T ["b1"] |> label "\nY3 another part that no rule fits" |> silent |> proof |> x "note hc [apply_templates]" |> gives "Y3 by hand" 0 ["Failed to apply template rule `b1` " ^ last (fact stX0 "hc") 1] |> clean "Y3 by hand";
val _ = T ["b1"] |> silent |> proof |> x "note hc [apply_templates?]" |> gives "Y3 automatic" 0 ["Failed to apply template rule `b1` " ^ last (fact stX0 "hc") 1];
(*said only where the context of the hand-over is really visible*)
val _ = T ["b1"] |> label "\nY4 a context that is not visible" |> silent |> x "bundle bn = h [apply_templates?]" |> says "Y4 the bundle" [] |> proof |> x "include bn" |> gives "Y4 included" 0 [] |> clean "Y4";
(*a completion, on the theory; the beginning of a theory says nothing*)
val _ = T ["small"] |> label "\nY5 a rule declared later" |> silent |> cmd "h" |> gives "Y5 the command" 1 [] |> x "declare b1 [template]" |> gives "Y5 the completion" 0 [txt] |> clean "Y5";
val _ =
  let
    val a = begin "TA" [stX] |> x "declare small [template]" |> cmd "h" |> finish;
    val b = begin "TB" [stX] |> x "declare b1 [template]" |> finish;
    val _ = Said.log := [];
  in begin "TC" [a, b] |> label "\nY6 the beginning of a theory" |> says "Y6 nothing is said" [] |> cmd "h" |> says "Y6 the rule is met" [] |> clean "Y6" end;
(*one warning for each fact handed over, which it prints*)
val _ = T ["b1"] |> label "\nY7 two facts in one command" |> silent |> cmd "h k" |> gives "Y7 one for each fact" 0 [txt, "Failed to apply template rule `b1` " ^ last k 1] |> clean "Y7";
val _ = summary ();
