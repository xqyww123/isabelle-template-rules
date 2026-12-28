(* eq2: two different rules that give one proposition under one fact: each makes its instance, counts it, applies its list
   and binds its name, in every order of the declarations, of the command and of the imports. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/eq_pre.ML");
val _ = writeln "BODY";

val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` P :: `nat => bool` c :: nat"
  |> axioms ["ab: `A x ==> B x`", "r1: `A x ==> P x`", "r2: `B x ==> P x`", "k: `A c`"] |> finish;
val both = [("k.r1", "P c"), ("k.r2", "P c"), ("k.ab", "B c")];
fun simp_rules st =
  let
    val ctxt = Toplevel.context_of st;
    val prop = HOLogic.dest_Trueprop (Thm.concl_of (Proof_Context.get_thm ctxt "k.r1"));
    fun rewrites (_, th) =
      (case try Logic.dest_equals (Thm.concl_of th) of SOME (lhs, _) => lhs aconv prop | NONE => false);
  in nat (length (filter rewrites (Simplifier.dest_simps (simpset_of ctxt)))) end;
val d_ab = "declare ab [template_chain!]"; val d_r1 = "declare r1 [template [simp]]"; val d_r2 = "declare r2 [template [simp]]";
fun case_ name steps =
  begin "T" [base] |> label ("\n" ^ name) |> zero |> fold x steps |> made name 3 |> expect name both
  |> equal (name ^ ": the simp rules with this proposition") simp_rules "1" |> clean name;

val _ = writeln "\nS  on a theory, in the orders of the declarations and the command";
val _ = case_ "S1 the rules, the command" [d_ab, d_r1, d_r2, "template_instantiation k"];
val _ = case_ "S2 the command, the rules" ["template_instantiation k", d_ab, d_r1, d_r2];
val _ = case_ "S3 the second rule first" [d_r2, d_ab, "template_instantiation k", d_r1];
val _ = case_ "S4 the law of the argument last" [d_r1, "template_instantiation k", d_r2, d_ab];
val _ = case_ "S5 the saturated form" [d_ab, d_r1, d_r2, "template_instantiation (saturated) k"];

val _ = writeln "\nM  two theories that each have one of the rules, in both import orders";
val ta = begin "TA" [base] |> x d_ab |> x d_r1 |> finish;
val tb = begin "TB" [base] |> x d_ab |> x d_r2 |> finish;
val _ = begin "M1" [ta, tb] |> zero |> x "template_instantiation k" |> made "M1 A, B" 3 |> expect "M1 A, B" both |> clean "M1";
val _ = begin "M2" [tb, ta] |> zero |> x "template_instantiation k" |> made "M2 B, A" 3 |> expect "M2 B, A" both |> clean "M2";
(*each parent has the fact handed over and its own rule: the merge gives each fact the rule that it lacks*)
val ua = begin "UA" [base] |> x d_ab |> x d_r1 |> x "template_instantiation k" |> finish;
val ub = begin "UB" [base] |> x d_ab |> x d_r2 |> x "template_instantiation k" |> finish;
val _ = begin "M3" [ua, ub] |> expect "M3 A, B" both |> equal "M3 the simp rules" simp_rules "1" |> clean "M3";
val _ = begin "M4" [ub, ua] |> expect "M4 B, A" both |> equal "M4 the simp rules" simp_rules "1" |> clean "M4";

val _ = writeln "\nD  the lists differ, a rule is deleted";
val _ = begin "D1" [base] |> x d_ab |> x d_r1 |> x "declare r2 [template [intro]]" |> zero |> x "template_instantiation k"
  |> made "D1 two lists" 3 |> expect "D1 two lists" both |> ok "D1 the second list acts" "lemma `P c` by (rule k.r2)"
  |> x "declare r1 [template del]" |> expect "D1 after del: nothing is taken back" both |> clean "D1";

val _ = writeln "\nP  in a proof, in a block, in a locale";
val rules = x d_ab #> x d_r1 #> x d_r2;
val _ = begin "P1" [base] |> rules |> x "lemma True" |> x "proof -" |> zero |> x "note k [apply_templates]" |> made "P1 a proof" 3
  |> expect "P1 a proof" both |> clean "P1";
val h_both = [("h.r1", "P n"), ("h.r2", "P n"), ("h.ab", "B n")];
val _ = begin "P2" [base] |> rules |> x "context fixes n :: nat assumes h: `A n` begin" |> zero |> x "template_instantiation h"
  |> made "P2 a block" 3 |> expect "P2 a block" h_both |> x "end" |> clean "P2";
val _ = begin "P3" [base] |> rules |> x "locale L = fixes n :: nat assumes h: `A n`" |> x "context L begin" |> zero
  |> x "template_instantiation h" |> made "P3 a locale" 3 |> expect "P3 a locale" h_both |> x "end"
  |> x "interpretation i: L c by unfold_locales (rule k)" |> expect "P3 the interpretation" [("i.h.r1", "P c"), ("i.h.r2", "P c")] |> clean "P3";

val _ = writeln "\nE  a library of rings, k = 30, under forward_app_limit = 100; um: a law of the user's at subring, declared last";
fun site_counts () =
  let
    val names = map #1 (! Tpl.instances_made);
    fun count piece = nat (length (filter (String.isSubstring piece) names));
  in
    commas (map (fn (text, piece) => text ^ " " ^ count piece)
      [("central_subring", ".central_subring_"), ("full_subring", ".full_subring_"), ("subring", ".subring_"),
       ("subgroup", ".sg_"), ("submonoid", ".sm_"), ("the user's law", ".um"), ("chain rules", ".to_")])
  end;
fun e_case way expected =
  let
    val st = eq_base 30 |> register way "[simp, intro]" 30 |> x "declare um [template]" |> x "lemma True" |> x "proof -";
    fun row (name, expectation) =
      let
        val _ = (Tpl.reset (); Tpl.instances_made := []);
        val ctxt' = hand_by way name (Toplevel.context_of st);
        val made = ! Tpl.made;
        val different = length (distinct (op aconv) (Tpl.given (Context.Proof ctxt')));
        val said = rev (! Walk_Log.warnings);
        val has_um = exists (String.isSubstring ".um" o #1) (! Tpl.instances_made);
        val _ =
          writeln ("=| " ^ way ^ ", " ^ name ^ ": " ^ nat made ^ " made, " ^ nat different ^ " different (" ^
            site_counts () ^ "); said: " ^ (if null said then "nothing" else space_implode " | " said));
      in
        (case expectation of
          SOME (stops, um) =>
            verdict ("E " ^ way ^ ", " ^ name ^ ": " ^ (if stops then "the stop said" else "nothing said") ^
                (if um then ", the user's law made" else ", the user's law not made"))
              (length said = (if stops then 1 else 0) andalso has_um = um)
        | NONE => ())
      end;
  in List.app row (["K", "KF", "KC"] ~~ expected) end;
(*no expectation where every site registers: the instances of the sites handed on count as the others do; as run, at
  the nested facts the walk is past the limit when it comes to `subring R S`, the stop is said, and what only the
  rules of that site give is not made*)
val _ = e_case "every" [NONE, NONE, NONE];
val _ = e_case "once" (replicate 3 (SOME (false, true)));
val _ = e_case "chain" (replicate 3 (SOME (false, true)));

val _ = writeln "\nN  the names in the library of rings, k = 0";
fun names way hand =
  let
    val st = eq_base 0 |> register way "[simp, intro]" 0 |> x "lemma True" |> x "proof -";
    val ctxt = hand "K" (Toplevel.context_of st);
    val named =
      Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)] (Proof_Context.facts_of ctxt)
      |> filter (fn (_, ths) => exists Tpl.is_instance ths) |> sort_by #1;
    val _ = writeln ("=| " ^ way ^ ": " ^ nat (length named) ^ " names");
    val _ = List.app (fn (name, ths) => writeln ("=|    " ^ name ^ ": " ^ commas (map (show ctxt) ths))) named;
  in map #1 named end;
fun has name piece n names = verdict name (length (filter (String.isSubstring piece) names) = n);
val every = names "every" hand_e;
val _ = verdict "N every site: 14 names for 7 propositions" (length every = 14);
val once = names "once" hand_e;
val _ = verdict "N one site: 7 names" (length once = 7);
val chain = names "chain" hand_a;
val _ = has "N chain rules: the qualifier in the names behind to_add" ".K.add." 4 chain;
val _ = verdict "N chain rules: 9 names" (length chain = 9);
(*the entry of concept opens the argument first, and it has no qualifier*)
val _ = writeln "=| the chain rules, the fact handed over as concept hands it over";
val both = names "chain" hand_e;
val _ = has "N chain rules and concept's hand-on: no qualifier" ".K.add." 0 both;

val _ = writeln "\nQ  the entries of concept with the qualifier of the nested instance";
val once_q = names "once" hand_q;
val _ = has "Q one site: the qualifier in the names behind the entry" ".K.add." 4 once_q;
val _ = verdict "Q one site: 7 names" (length once_q = 7);
val chain_q = names "chain" hand_q;
val _ = verdict "Q chain rules and concept's hand-on: the names of the chain rules alone" (chain_q = chain);
val every_q = names "every" hand_q;
val _ = writeln ("=| every site: " ^ nat (length every_q) ^ " names");

val _ = writeln "\nC  one site and chain rules with !, on a theory: the command, a law declared later";
val add_closed = "[| ?x : S; ?y : S |] ==> add R ?x ?y : S";
val _ = eq_base 0 |> register "chain" "[simp, intro]" 0 |> zero |> x "template_instantiation KC" |> made "C the default form" 11
  |> expect "C the default form" [("KC.add.sg_g_closed", add_closed), ("KC.to_full", "full_subring R S"), ("KC.to_add", "subgroup (addg R) S")]
  |> x "declare um [template]" |> made "C a law declared later" 1 |> expect "C a law declared later" [("KC.um", "U R S")] |> clean "C";
val _ = eq_base 0 |> zero |> x "template_instantiation KC" |> register "chain" "[simp, intro]" 0 |> made "C the command first" 11
  |> expect "C the command first" [("KC.add.sg_g_closed", add_closed), ("KC.to_full", "full_subring R S")] |> clean "C the command first";
val _ = summary ();
