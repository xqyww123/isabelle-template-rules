(* ld3: the loop detection in the forms of an application (1), in the record (2), with several loops (3), in completions and merges (4), at what a
   command carries out of a target and in a block of a concept (5), after the hooks and at dest rules (6), and through two packages (7) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
val g_gen = ("G ?x", "G (Suc ?x)");
fun g_loop fact start next = loop_text fact [(start, [("up", next)], g_gen)];
val lib = begin "Lib" [probe]
  |> x "consts G :: `nat => bool` B :: `nat => bool` W :: `nat => bool` P :: `nat => bool` Q :: `nat => bool` ff :: `nat => nat` gg :: `nat => nat`"
  |> axioms ["g0: `G 0`", "b0: `B 0`", "up: `G x ==> G (Suc x)`", "law: `G x ==> W x`", "bg: `B x ==> G (Suc x)`", "p0: `P 0`", "pf: `P x ==> P (ff x)`", "pq: `P x ==> Q x`"]
  |> limit 20 |> finish;
fun T () = begin "T" [lib]; val law = x "declare law [template]"; val up = x "declare up [template_chain]"; val up' = x "declare up [template_chain!]";
val loop0 = g_loop "G 0" "G 0" "G (Suc 0)"; val loop1 = g_loop "G (Suc 0)" "G (Suc 0)" "G (Suc (Suc 0))";
val pf = x "lemma True" #> x "proof -" #> zero;

val _ = writeln "\n1  the forms";
(*a loop is said in both forms*)
val _ = T () |> law |> up |> pf |> x "note g0 [apply_templates]" |> gives "1a by hand" 3 [loop0];
val _ = T () |> law |> up |> pf |> x "note g0 [apply_templates?]" |> gives "1b automatic" 3 [loop0];
(*it is said only where the context is really visible*)
val _ =
  let
    val st = T () |> law |> up |> pf; val ctxt = Toplevel.context_of st;
    fun go vis = ignore (Context.proof_map (Thm.attribute_declaration (Tpl.apply_form Walk.By_Hand NONE NONE) (Proof_Context.get_thm ctxt "g0")) (Context_Position.set_visible vis ctxt));
  in go false; gives "1c a context that is not visible" 3 [] st; go true; gives "1c' the same, visible" 3 [loop0] st end;
(*the command makes the first layer of the fact alone: the instance of a chain rule without ! is recorded as handed on and not opened*)
val _ = T () |> law |> up |> zero |> cmd "g0" |> clean "1d" |> gives "1d the command, without !" 2 [];
(*with "!" G (Suc 0) is opened in the first layer; the loop detection is not asked for a template step below a fact handed over with its first
  layer only, so up gives its instance once more, not opened, and nothing is said*)
val _ = T () |> law |> up' |> zero |> cmd "g0" |> clean "1e" |> gives "1e the command, with !" 4 [] |> equal "1e the propositions" props_of "G (Suc (Suc 0)), G (Suc 0), W (Suc 0), W 0";
(*a loop in a saturated application is cut after one round with the warning of a loop, and the application goes on and ends*)
val _ = T () |> law |> up |> zero |> cmd "(saturated 20) g0" |> clean "1f" |> gives "1f saturated: one round, the loop is said" 3 [loop0] |> equal "1f the propositions" props_of "G (Suc 0), W (Suc 0), W 0";
(*a rule that goes round and would end by its list is cut too, as under the limit*)
fun idem st = st |> axioms ["ff_ff [simp]: `ff (ff x) = ff x`"] |> x "declare pf [template_chain [simplified]] pq [template]" |> zero;
val _ = T () |> idem |> cmd "(saturated 20) p0" |> clean "1g" |> gives "1g saturated, a round that a list would end" 3 [loop_text "P 0" [("P 0", [("pf", "P (ff 0)")], ("P ?x", "P (ff ?x)"))]];
val _ = T () |> idem |> pf |> x "note p0 [apply_templates]" |> made "1g' the same under the limit" 3;
(*a rule with `!` that goes round: the default form and then the saturated one give a round more than the saturated one alone*)
val _ = T () |> law |> up' |> cmd "g0" |> zero |> cmd "(saturated 20) g0" |> clean "1h" |> gives "1h the default form, then the saturated one: the round is cut one place later" 1 [g_loop "G 0" "G (Suc 0)" "G (Suc (Suc 0))"]
  |> equal "1h the propositions" props_of "G (Suc (Suc 0)), G (Suc 0), W (Suc (Suc 0)), W (Suc 0), W 0";

val _ = writeln "\n2  the record";
(*an argument is recorded with its chain and the rules withheld at it; the chain is that of the step that first opens it: the command records G (Suc 0) as
  handed on, the proof opens it*)
val _ = T () |> law |> up |> cmd "g0" |> pf |> x "note g0 [apply_templates]" |> clean "2a" |> gives "2a the command, then a proof" 1 [loop0]
  |> x "note g0 [apply_templates]" |> gives "2a' again" 0 []
  |> x "note g0.up [apply_templates]" |> gives "2a'' the next round" 2 [loop1];
(*at the limit 3 the count is full; at G (Suc 0) only the withheld rule is left, so the argument is passed and no stop is said*)
val _ = T () |> law |> up |> limit 3 |> pf |> x "note g0 [apply_templates]" |> gives "2c at the limit 3" 3 [loop0] |> x "note g0 [apply_templates]" |> gives "2c' again: nothing left" 0 [];
(*two chains lead to G (Suc 0): the one that reaches it first counts*)
val bg = x "declare bg [template_chain]";
val _ = T () |> law |> up |> bg |> pf |> x "note g0 [apply_templates]" |> gives "2d G 0 first" 3 [loop0] |> x "note b0 [apply_templates]" |> clean "2d" |> gives "2d then B 0: the chain of the first step" 1 [];
val _ = T () |> law |> up |> bg |> pf |> x "note b0 [apply_templates]" |> gives "2e B 0 first" 4 [g_loop "B 0" "G (Suc 0)" "G (Suc (Suc 0))"] |> x "note g0 [apply_templates]" |> clean "2e" |> gives "2e then G 0" 2 [];
(*one theorem under two lists is two rules for the loop detection: at G 0 both are applied, at G (Suc 0) the second alone, at G (Suc (Suc 0)) neither*)
val _ = T () |> up |> x "declare up [template_chain [simp]]" |> pf |> x "note g0 [apply_templates]" |> clean "2f" |> said "2f three places" ["at 3 places"] |> made "2f one theorem under two lists" 3;

val _ = writeln "\n3  what is said for several loops";
(*with two or three places every block is shown and there is no last line; with four the last line is `  and 1 more place`*)
fun several k =
  let
    val ks = 1 upto k; val text = Unsynchronized.ref "";
    fun count s = length (filter (fn i => String.isPrefix s (String.extract (! text, i, NONE))) (0 upto size (! text) - 1));
  in
    begin ("S" ^ nat k) [lib] |> x ("consts " ^ implode_space (map (fn i => "S" ^ nat i ^ " :: `nat => bool`") ks))
    |> axioms (maps (fn i => ["to" ^ nat i ^ " [template_chain]: `P x ==> S" ^ nat i ^ " x`", "l" ^ nat i ^ " [template_chain]: `S" ^ nat i ^ " x ==> S" ^ nat i ^ " (ff x)`"]) ks)
    |> pf |> x "note p0 [apply_templates]" |> clean ("3 " ^ nat k)
    |> check ("3 " ^ nat k ^ " loops: one warning") (fn _ => (case ! Walk_Log.warnings of [s] => (text := s; true) | _ => false))
    |> check ("3 " ^ nat k ^ " loops: the number of places") (fn _ => count ("at " ^ nat k ^ " places: repeated, each round below would make") = 1)
    |> check ("3 " ^ nat k ^ " loops: three blocks at most") (fn _ => count "  the round:" = Int.min (3, k))
    |> check ("3 " ^ nat k ^ " loops: the rest") (fn _ =>
        if k <= 3 then count " more place" = 0 else String.isSuffix (if k = 4 then "  and 1 more place" else "  and " ^ nat (k - 3) ^ " more places") (! text))
    |> made ("3 " ^ nat k ^ " loops") (2 * k)
  end;
val _ = List.app (ignore o several) [2, 3, 4, 5];
(*several facts in one walk: a warning for each, in the order in which they were handed over*)
val _ =
  let
    val st = T () |> up |> x "declare pf [template_chain]" |> pf; val ctxt = Toplevel.context_of st;
    fun att n = Thm.attribute_declaration (Tpl.apply_form Walk.By_Hand NONE NONE) (Proof_Context.get_thm ctxt n);
    val _ = Context.proof_map (Walk.together (att "g0" #> att "p0")) ctxt;
  in st |> gives "3 two facts in one walk" 2 [loop0, loop_text "P 0" [("P 0", [("pf", "P (ff 0)")], ("P ?x", "P (ff ?x)"))]] end;

(*a rule without a name is printed as its proposition*)
val _ =
  let
    val st0 = T (); val th = Thm.put_name_hint Thm_Name.empty (Global_Theory.get_thm (Toplevel.theory_of st0) "up");
    val add = Template_Rules.add_rule {binding = Binding.empty, trigger = 1, chain = SOME {bang = false, qualifier = Binding.empty}, list = []} th;
  in
    begin "T'" [Theory.end_theory (Context.theory_map add (Toplevel.theory_of st0))] |> pf |> x "note g0 [apply_templates]" |> clean "3 a rule without a name"
    |> says "3 a rule without a name: what is said" [loop_text "G 0" [("G 0", [("\"G ?x ==> G (Suc ?x)\"", "G (Suc 0)")], g_gen)]]
  end;

val _ = writeln "\n4  completions";
(*no template step of a completion asks the loop detection, so no loop is said, whether the theory is visible or not*)
val vis = x "setup \<open>Context_Position.set_visible_global false\<close>";
val _ = T () |> law |> cmd "g0" |> zero |> up' |> clean "4a" |> gives "4a a chain rule declared late" 3 [] |> cmd "g0" |> gives "4a' the command again" 0 [];
val _ = T () |> law |> cmd "g0" |> vis |> zero |> up' |> clean "4b" |> gives "4b the theory not visible" 3 [];
(*a law declared late: made at the two arguments that the command opened*)
val _ = T () |> up' |> cmd "g0" |> zero |> law |> clean "4c" |> gives "4c a law declared late" 2 [];
(*at the beginning of a theory no loop is said either*)
val ta = T () |> law |> finish;
val t1 = begin "TA" [ta] |> cmd "g0" |> finish; val t2 = begin "TB" [ta] |> up' |> finish;
(*3 at the merge, and nothing said where the instance of the rule with ! is handed over itself*)
fun merge n ps = (Tpl.reset (); begin "D" ps |> clean ("4d " ^ n) |> gives ("4d " ^ n) 3 [] |> equal ("4d " ^ n ^ ": as in one theory") props_of "G (Suc (Suc 0)), G (Suc 0), W (Suc 0), W 0"
  |> cmd "g0" |> gives ("4d " ^ n ^ ", the command again") 0 [] |> cmd "g0.up" |> clean ("4d " ^ n) |> gives ("4d " ^ n ^ ", the next round") 2 []);
val _ = merge "TA TB" [t1, t2]; val _ = merge "TB TA" [t2, t1];
(*both parents have the fact: the rules met and withheld in either count, and nothing is made at the merge*)
val tu = T () |> law |> up' |> finish;
val u1 = begin "UA" [tu] |> cmd "g0" |> finish; val u2 = begin "UB" [tu] |> cmd "g0" |> cmd "g0.up" |> finish; val u3 = begin "UC" [tu] |> bg |> cmd "b0" |> finish;
fun joined n ps = (Tpl.reset (); begin "D" ps |> gives ("4e " ^ n) 0 [] |> cmd "g0" |> clean ("4e " ^ n) |> gives ("4e " ^ n ^ ", the command again") 0 []);
val _ = joined "UA UC" [u1, u3]; val _ = joined "UC UA" [u3, u1]; val _ = joined "UA UB" [u1, u2]; val _ = joined "UB UA" [u2, u1];

val _ = writeln "\n5  what a command carries out of a target";
(*the commands withhold nothing and say no loop*)
val _ = T () |> x "locale L = fixes n :: nat assumes h: `G n`" |> law |> up' |> zero |> cmd "(in L) h" |> clean "5a"
  |> says "5a in a locale: what is said" [] |> zero |> cmd "(in L) h" |> gives "5a' again" 0 []
  |> cmd "(in L) h.up" |> clean "5a''" |> says "5a'' the next round: what is said" [];
val _ = T () |> law |> up' |> x "context begin" |> zero |> cmd "g0" |> gives "5b in an unnamed context" 4 [] |> cmd "g0" |> gives "5b' again" 0 [] |> x "end" |> cmd "g0" |> clean "5b" |> gives "5b'' after end" 0 []
  |> cmd "g0.up" |> gives "5b''' the next round" 2 [];

(*the block of a concept keeps its part of the record; a rule declared late is completed in the block*)
val _ = Block.content := [("K1", [Element.Fixes [(\<^binding>\<open>n\<close>, SOME "nat", NoSyn)], Element.Assumes [((\<^binding>\<open>ax\<close>, []), [("G n", [])])]])];
fun TB () = begin "TB" [Theory.end_theory (Block.setup (Toplevel.theory_of (T ())))]; val blk = x "concept_block K1 begin";
val _ = TB () |> law |> up' |> blk |> zero |> cmd "ax" |> says "5c in the block of a concept: what is said" [] |> x "end" |> blk |> zero |> cmd "ax" |> clean "5c" |> gives "5c' the block opened again" 0 []
  |> x "lemma k: `G (Suc n)` by (rule up [OF ax])" |> cmd "k" (*stated anew: in the emulation ax.up reads the exported form here*) |> clean "5c''" |> says "5c'' the next round: what is said" [];
val _ = TB () |> law |> blk |> cmd "ax" |> x "end" |> zero |> up' |> clean "5d" |> says "5d a chain rule declared after the block: what is said" [] |> blk |> zero |> cmd "ax" |> clean "5d'" |> gives "5d' the block opened again" 0 [];

val _ = writeln "\n6  the place, and where a chain begins again";
(*an instance is a step of the chain only where it is handed on as the rule gave it; where a hook or the list changes it, the chain begins again, and
  the limit ends the walk*)
fun hooked f st = begin "H" [Theory.end_theory (Context.theory_map (Concept.add_post_processing 5 (instance_hook f)) (Toplevel.theory_of st))];
val six = T () |> axioms ["ff_gg: `ff x = gg x`"];
fun unfold ctxt = rewrite_rule ctxt [mk_meta_eq (Proof_Context.get_thm ctxt "ff_gg")];
val _ = six |> hooked unfold |> x "declare pf [template_chain]" |> limit 5 |> pf |> x "note p0 [apply_templates]" |> clean "6a" |> says "6a a hook that changes the instance: the limit alone" [limit_text "P 0" 5] |> made "6a" 5;
val _ = six |> x "declare ff_gg [simp] pf [template_chain [simplified]]" |> limit 5 |> pf |> x "note p0 [apply_templates]" |> clean "6b" |> says "6b a list that changes each instance: the limit alone" [limit_text "P 0" 5] |> made "6b" 5;
(*a trigger premise with parameters: no loop is found, and no exception comes*)
val _ = T () |> x "consts ap :: `(nat => nat) => nat` f2 :: `nat => nat => nat`" |> axioms ["fam: `P (f2 0 y)`", "al [template_chain]: `(!!i. P (k i)) ==> P (ap k)`"] |> limit 5 |> pf |> x "note fam [apply_templates]" |> clean "6c"
  |> check "6c a trigger premise with a parameter: no loop is said" (fn _ => forall (fn s => not (String.isSubstring "a loop" s)) (! Walk_Log.warnings));
(*a part that a dest rule other than those of conjunction and universal quantification takes out is one step more, by that dest rule*)
val _ = T () |> x "consts myconj :: `bool => bool => bool`" |> axioms ["tp [template_chain]: `P x ==> myconj (Q x) (P (ff x))`", "d1 [template_argument_dest]: `myconj A C ==> A`", "d2 [template_argument_dest]: `myconj A C ==> C`", "qw [template]: `Q x ==> W x`"]
  |> pf |> x "note p0 [apply_templates]" |> clean "6d" |> gives "6d a dest rule on the chain" 2 [loop_text "P 0" [("P 0", [("tp", "myconj (Q 0) (P (ff 0))"), ("d2", "P (ff 0)")], ("P ?x", "P (ff ?x)"))]];

val _ = writeln "\n7  a loop through two packages";
(*one chain for a node through both packages: one instance, and the round names the rules of both.  With chains begun anew no loop is seen, and the limit ends it*)
structure Cpt3 =
struct
val rules = Unsynchronized.ref ([]: (string * thm) list); val pass = Unsynchronized.ref true; val put = Unsynchronized.ref 0;
fun node fact : Forward_Walk.node =
 {kind = "concept3", fact = fact, form = NONE, data = NONE, one = fn _ => fn _ => fn _ => NONE,
  taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
    let
      val chain = if ! pass then Template_Rules.chain w ([], th) else Forward_Loop_Detection.start (Thm.prop_of th);
      fun go (name, rule) context =
        (case try (fn () => th RS rule) () of
          NONE => context
        | SOME inst =>
            if Template_Rules.loop_at w (Context.proof_of context) (Template_Rules.curve_bound w) chain ("cpt3", length (! rules)) then context
            else if Template_Rules.count w + 1 > Template_Rules.limit w then (Template_Rules.left w; context)
            else
              let
                val chain' = chain |> Template_Rules.extend w
                 {key = ("cpt3", length (! rules)), label = {text = K name, withheld = true}, rule = rule, moves = [], prop = Thm.prop_of inst};
                val hand = Template_Rules.hand_on {fact = th, name = NONE, qualifier = Binding.empty} [inst];
              in put := ! put + 1; Template_Rules.add w 1; context |> (if ! pass then Template_Rules.with_origin (Template_Rules.Chain chain') hand else hand) end);
    in fold go (! rules) context end}};
fun hand th = Template_Rules.hand_over (node th);
end;
val probe3 = Theory.end_theory (Attrib.setup \<^binding>\<open>extract3\<close> (Scan.succeed (Thm.declaration_attribute Cpt3.hand)) "" (Toplevel.theory_of (begin "Probe3" [lib])));
val x1 = begin "X1" [probe3] |> x "consts gr :: `nat => bool` grp :: `nat => bool` kk :: `nat => nat` a :: nat"
  |> axioms ["ga: `gr a`", "ka: `grp (kk a)`", "cup: `gr x ==> grp (kk x)`", "down [template [extract3]]: `grp (kk x) ==> gr (ff x)`"] |> clean "7";
val _ = Cpt3.rules := [("up", Proof_Context.get_thm (Toplevel.context_of x1) "cup")];
fun through st = (Tpl.reset (); Cpt3.put := 0; let val ctxt = Toplevel.context_of st in ignore (Context.proof_map (Cpt3.hand (Proof_Context.get_thm ctxt "ga")) ctxt) end; writeln ("      put: " ^ nat (! Cpt3.put)); st);
val _ = x1 |> pf |> through |> gives "7a the chain passed through both" 1 [loop_text "gr a" [("grp (kk a)", [("down", "gr (ff a)"), ("up", "grp (kk (ff a))")], ("grp (kk ?x)", "grp (kk (ff ?x))"))]] |> check "7a the entries that up gives" (fn _ => ! Cpt3.put = 2);
val _ = Cpt3.pass := false;
val _ = x1 |> pf |> through |> says "7b chains begun anew: the limit alone" [limit_text' "gr a" 20] |> check "7b more than one instance" (fn _ => ! Tpl.made > 1);
val _ = Cpt3.pass := true;
(*a round through both packages in a saturated application is cut after one round and said once, whichever rule the detection withholds, a template
  rule (7c) or a rule of the second package (7d)*)
val _ = x1 |> zero |> cmd "(saturated 20) ka" |> clean "7c" |> gives "7c saturated, the rule to withhold is the template rule" 1
  [loop_text "grp (kk a)" [("grp (kk a)", [("down", "gr (ff a)"), ("up", "grp (kk (ff a))")], ("grp (kk ?x)", "grp (kk (ff ?x))"))]];
val x2 = begin "X2" [probe3] |> x "consts gr :: `nat => bool` grp :: `nat => bool` kk :: `nat => nat` a :: nat"
  |> axioms ["ka: `grp (kk a)`", "cup: `gr x ==> grp (kk (ff x))`", "down [template [extract3]]: `grp (kk x) ==> gr x`"] |> clean "7d";
val _ = Cpt3.rules := [("up", Proof_Context.get_thm (Toplevel.context_of x2) "cup")];
val _ = x2 |> zero |> cmd "(saturated 20) ka" |> clean "7d" |> gives "7d saturated, the rule to withhold is that of the second package" 2
  [loop_text "grp (kk a)" [("gr a", [("up", "grp (kk (ff a))"), ("down", "gr (ff a)")], ("gr ?x", "gr (ff ?x)"))]];
val _ = summary ();
