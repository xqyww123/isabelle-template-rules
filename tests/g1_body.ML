(* g1: the taking apart of an argument by the dest rules, and the limit on its depth: where it is reached, where the warning is given, what is dropped and
   when it is tried again *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` L :: `nat => bool` Q :: `nat => bool` C1 :: `nat => bool` R :: `nat => nat => bool` c0 :: nat c1 :: nat g :: `nat => nat` S :: `nat set` H :: `nat => bool` H2 :: `nat => bool` K :: `nat => bool`"
  |> x "axiomatization where law: `A x ==> L x` and rnd: `R c0 y ==> R y c0` and qc: `Q x ==> C1 x` and cq: `C1 x ==> Q x` and lr: `R x y ==> K x`"
  |> finish;
fun T () = begin "T" [st0] |> x "declare [[quick_and_dirty = true]]" |> x "declare law [template]";
val right = space_implode " & " o map (fn i => "A " ^ nat i);
fun conjs m n = right (m upto n);
fun left n = fold (fn i => fn s => "(" ^ s ^ ") & A " ^ nat i) (2 upto n) "A 1";
val by = " sorry";
fun parts_in context th = SOME (Template_Store.parts_of context (Thm.transfer'' context th))
  handle Template_Store.DEST_LIMIT th => (writeln ("      stopped at " ^ show (Context.proof_of context) th); NONE);
fun parts n st =
  let val ctxt = Toplevel.context_of st in
    (case parts_in (Context.Proof ctxt) (Proof_Context.get_thm ctxt n) of
      SOME ths => commas (map (show ctxt) ths) | NONE => "the limit") end;
fun stops_at n st =
  let val context = Context.Proof (Toplevel.context_of st) in
    (Template_Store.parts_of context (Proof_Context.get_thm (Context.proof_of context) n); "no limit")
      handle Template_Store.DEST_LIMIT th => show (Context.proof_of context) th end;
fun count n st = (case parts_in (Context.Proof (Toplevel.context_of st)) (Proof_Context.get_thm (Toplevel.context_of st) n) of SOME ths => nat (length ths) | NONE => "the limit");
fun opened st = nat (length (Tpl.opened (Context.Proof (Toplevel.context_of st))));
fun walk_record st = #walk (Template_Rules.record_of (Context.Proof (Toplevel.context_of st)));
fun step_record st = #step (Template_Rules.record_of (Context.Proof (Toplevel.context_of st)));
fun nothing_recorded st =
  let val {facts, nodes, reached} = walk_record st; val {arguments, facts = names, given, ...} = step_record st in
    Termtab.is_empty facts andalso Forward_Walk.Node_Table.is_empty nodes andalso Termtab.is_empty reached andalso
    Termtab.is_empty arguments andalso Termtab.is_empty names andalso Forward_Walk.Rule_Keys.is_empty given end;
val slow = "Failed to take the following template argument apart";
fun slow_at arg steps stop = slow ^ "   \"" ^ arg ^ "\" after " ^ steps ^ "; no template rule is applied to it. It stopped at   \"" ^ stop ^
  "\" Raise template_argument_dest_limit if the fact is nested that deep; otherwise taking it apart does not end: remove a template dest rule with [template_argument_dest del]";

(*one dest step applies each dest rule whose first premise matches the fact's conclusion, in the order of declaration, by RS with the fact's variables fixed; a rule that RS refuses is
  passed over.  The results replace the fact; a fact that no rule applies to is a part.  With the default rules that is what mk_atomize gives*)
val pairs = [(@{const_name HOL.conj}, [@{thm conjunct1}, @{thm conjunct2}]), (@{const_name All}, [@{thm spec}]), (@{const_name implies}, [@{thm mp}]), (@{const_name Ball}, [@{thm bspec}])];
fun as_atomize n st =
  let val ctxt = Toplevel.context_of st; val th = Proof_Context.get_thm ctxt n;
    val a = Simpdata.mk_atomize ctxt pairs th; val b = Template_Store.parts_of (Context.Proof ctxt) th;
  in writeln ("      " ^ commas (map (show ctxt) b)); eq_list Thm.eq_thm_prop (a, b) end;
val _ = T () |> label "\nD  one dest step"
  |> x ("axiomatization where d1: `ALL x:S. A x --> R x c0 & Q x` and d2: `(A c0 & Q c0) & B c0` and d3: `A c0 & Q c0 & B c0` and d4: `Q x ==> A x & R x y` and d5: `(ALL x. A x) --> (ALL y:S. Q y & (A y --> C1 y))` and d6: `A c0` and d7: `Ball S A`")
  |> (fn st => fold (fn n => check ("D what mk_atomize gives, " ^ n) (as_atomize n)) ["d1", "d2", "d3", "d4", "d5", "d6", "d7"] st)
  |> equal "D d2" (parts "d2") "A c0, Q c0, B c0"
  (*the fact's variables fixed: at a fact outside the patterns nothing of it is given a value, and no constraint is left*)
  |> x "lemma v: `ALL x. Q (h (g x))` sorry" |> check "D a variable of the fact outside the patterns stays" (fn st =>
      let val ctxt = Toplevel.context_of st; val [th] = Template_Store.parts_of (Context.Proof ctxt) (Proof_Context.get_thm ctxt "v");
      in writeln ("      " ^ show ctxt th); null (Thm.tpairs_of th) andalso Pattern.equiv (Proof_Context.theory_of ctxt) (HOLogic.dest_Trueprop (Thm.prop_of th),
        Logic.varify_global (Syntax.read_term (Variable.set_body false ctxt) "Q ((h :: nat => nat) (g (x::nat)))")) end)
  (*RS refuses two unifiers: the rule is passed over, the other one opens the fact*)
  |> x "lemma two: `Q (h c0) ==> C1 (h c1)` sorry" |> x "lemma one: `Q x ==> B x` sorry" |> x "declare two [template_argument_dest] one [template_argument_dest]" |> x "lemma q: `Q (g c0)` sorry" |> clean "D"
  |> equal "D a rule that RS refuses is passed over" (parts "q") "B (g c0)";

(*the default limit is 100: 101 conjuncts nested to one side pass, 102 do not*)
val big = T () |> label "\nG1  the limit on the depth" |> x ("lemma c101: `" ^ conjs 1 101 ^ "`" ^ by) |> x ("lemma c102: `" ^ conjs 1 102 ^ "`" ^ by) |> x ("lemma l101: `" ^ left 101 ^ "`" ^ by) |> x ("lemma l102: `" ^ left 102 ^ "`" ^ by)
  |> clean "G1" |> equal "G1 101 conjuncts to the right" (count "c101") "101" |> equal "G1 101 conjuncts to the left" (count "l101") "101"
  |> equal "G1 102 conjuncts to the right: the fact where it stops" (stops_at "c102") "A 101 & A 102" |> equal "G1 102 conjuncts to the left" (stops_at "l102") "A 1 & A 2";
(*the limit is on the depth, not on the steps over the whole fact: these 40 conjuncts are 119 steps at depth 41*)
val _ = big |> x ("lemma m40: `" ^ space_implode " & " (map (fn i => "(ALL x:S. A x --> R x " ^ nat i ^ ")") (1 upto 40)) ^ "`" ^ by) |> clean "G1 40 conjuncts of quantified facts" |> equal "G1 40 conjuncts of quantified facts" (count "m40") "40";

(*a warning, and the argument is dropped, by hand too: no part of it is tried on any rule, nothing is recorded, and the command goes on*)
val pf = big |> x "lemma True proof -" |> zero;
val _ = pf |> label "\nG2  at an application" |> ok "G2 automatic: the command goes on" "note c102 [apply_templates?]"
  |> said "G2 automatic: the warning" [slow_at (reads pf "c102") "100 dest steps in a row (template_argument_dest_limit = 100)" "A 101 & A 102"]
  |> made "G2 automatic: no part is tried" 0 |> check "G2 automatic: nothing is recorded" nothing_recorded |> ok "G2 by hand: the command goes on" "note c102 [apply_templates]" |> said "G2 by hand: the warning" [slow] |> made "G2 by hand" 0 |> check "G2 by hand: nothing is recorded" nothing_recorded
  (*so the fact handed over again tries it again; the option is read where the attribute is applied*)
  |> x "note [[template_argument_dest_limit = 101]]" |> zero |> ok "G2 the option raised in the proof" "note c102 [apply_templates?]" |> said "G2 the option raised: nothing said" [] |> made "G2 the option raised: the first layer" 102;
val _ = pf |> label "\nG2'  what was given with a hand-over that was dropped" |> x "note c102 [apply_templates (limit 3) old]" |> said "G2' the warning" [slow] |> check "G2' neither the N nor the name is recorded" nothing_recorded
  |> x "note [[template_argument_dest_limit = 101]]" |> x "note c102 [apply_templates new]" |> check "G2' the name given now" (fn st => reads st "new.law" <> undef andalso reads st "old.law" = undef);
(*a fact opened before keeps what it has*)
val _ = pf |> label "\nG2''  a fact opened before the table was at fault" |> zero |> x "note c101 [apply_templates? k]" |> made "G2'' first" 101 |> x "note [[template_argument_dest_limit = 5]]" |> zero |> x "note c101 [apply_templates?]" |> said "G2'' the warning" [slow] |> made "G2'' dropped" 0
  |> check "G2'' its instances stay" (fn st => reads st "k.law" <> undef) |> x "note [[template_argument_dest_limit = 100]]" |> zero |> x "note c101 [apply_templates?]" |> said "G2'' again: nothing said" [] |> made "G2'' again: nothing new" 0;
(*the form for one step*)
val _ = pf |> label "\nG3  one step" |> x "note [[template_argument_dest_limit = 1]]" |> x "note TrueI" |> x "have t3: `A 1 & A 2 & A 3` sorry" |> x "have t2: `A 1 & A 2` sorry" |> zero |> x "note t3 [apply_templates?]"
  |> said "G3 the singular" [slow_at "A 1 & A 2 & A 3" "1 dest step (template_argument_dest_limit = 1)" "A 2 & A 3"] |> made "G3" 0 |> zero |> x "note t2 [apply_templates?]" |> said "G3 one step passes" [] |> made "G3 one step passes" 2;
(*said only where the context is really visible: at a locale's activation nothing is said*)
val _ = big |> label "\nG4  where it is said" |> zero |> x ("lemma True using c102 [apply_templates?] by simp") |> said "G4 among the facts of a method's proof: once" [slow]
  |> zero |> x ("bundle bn = c102 [apply_templates?]") |> said "G4 a bundle: nothing" [];

(*an argument that was dropped is not tried a second time in the walk; here a chain rule hands it on, by the command*)
val two = T () |> x "axiomatization where ha: `H c1` and ha2: `H2 c1` and hr: `H x ==> R c0 c0` and hr2: `H2 x ==> R c0 c0` and hl: `H x ==> B x`" |> x "declare rnd [template_argument_dest]" |> x "declare hl [template]";
val _ = two |> label "\nG5  an argument handed on by two facts of one command" |> x "declare hr [template_chain!] hr2 [template_chain!]" |> clean "G5" |> zero |> ok "G5 the command goes on" "template_instantiation ha ha2"
  |> said "G5 the warning, once in the walk" [slow] |> made "G5 the other instances" 3 |> equal "G5 what is recorded" opened "2" |> zero |> cmd "ha" |> said "G5 the command again: tried again" [slow] |> made "G5 the command again" 0;
(*in the saturated form too a warning, not the error of its own limit*)
val _ = two |> label "\nG6  the saturated form" |> x "declare hr [template_chain]" |> zero |> ok "G6 no error" "template_instantiation (saturated) ha" |> said "G6 the warning" [slow] |> made "G6 the other instances" 2;

(*what the test at the declaration of a dest rule does not find: a rule that goes round only on an instance, R c0 ?y ==> R ?y c0 on R c0 c0, and two rules
  that meet by a merge of theories*)
val _ = T () |> label "\nG7  a rule that goes round on an instance" |> x "declare lr [template]" |> ok "G7 it is registered" "declare rnd [template_argument_dest]" |> x "lemma r00: `R c0 c0` sorry" |> x "lemma r01: `R c0 c1` sorry"
  |> equal "G7 another instance" (parts "r01") "R c1 c0" |> equal "G7 R c0 c0" (stops_at "r00") "R c0 c0" |> x "lemma True proof -" |> zero |> x "note r00 [apply_templates?] r01 [apply_templates?]" |> said "G7 the warning at the one" [slow] |> made "G7 the instance at the other" 1;
val _ =
  let
    val a = begin "TA" [st0] |> ok "G8 the one" "declare qc [template_argument_dest]" |> finish; val b = begin "TB" [st0] |> ok "G8 the other" "declare cq [template_argument_dest]" |> finish;
    val c = begin "TC" [a, b] |> x "declare [[quick_and_dirty = true]]" |> label "\nG8  two rules that meet by a merge" |> x "lemma qa: `Q c1` sorry" |> x "lemma ca: `C1 c1 & A c0` sorry";
    val _ = c |> equal "G8 Q c1" (parts "qa") "the limit" |> equal "G8 C1 c1 & A c0" (parts "ca") "the limit" |> clean "G8"
      (*the way out where a merge of theories made two rules go round*)
      |> ok "G8 del" "declare qc [template_argument_dest del]" |> equal "G8 after del, Q c1" (parts "qa") "Q c1" |> equal "G8 after del, C1 c1 & A c0" (parts "ca") "Q c1, A c0";
    val _ = c |> x "lemma True proof -" |> x "note qc [template_argument_dest del]" |> equal "G8 del in a proof" (parts "qa") "Q c1" |> x "show True ..  qed" |> equal "G8 after the proof" (parts "qa") "the limit";
  in () end;
val _ = summary ();
