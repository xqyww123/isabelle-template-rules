(* nu1: a rule that has no unifier with a fact at the types and classes of now, and has one after an `instantiation`: every way of handing the fact over
   again makes the instance, also at a merge followed by the command; a rule at another type is nothing that is left to do at a limit. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe] |> x "declare [[quick_and_dirty]]"
  |> x "consts P :: `'a => bool` Q :: `'a => bool` R :: `'a => bool` S :: `'a => bool`"
  |> x "axiomatization where pp: `P x` and pq: `P x ==> Q x` and qr: `Q x ==> R x`" |> x "axiomatization where ub: `Q (x::bool) ==> S x`"
  |> x "class cc = fixes z :: `'a`" |> x "lemma zz: `P (x::'a::cc) ==> Q (z::'a, x)` by (rule pq[OF pp])" |> x "lemma n5: `P (5::nat)` by (rule pp)"
  |> x "lemma bn: `P (5::nat) & P True` by (simp add: pp)" |> finish;
fun inst_of T = x ("instantiation " ^ T ^ " :: cc begin definition `z = (undefined::" ^ T ^ ")` instance .. end") #> zero;
val inst = inst_of "nat"; val instb = inst_of "bool";
val zz = [("n5.zz", "Q (z, 5)")];

(*the rule, the command, the instantiation*)
fun start name = begin "T" [lib] |> label ("\n" ^ name) |> x "declare zz [template]" |> cmd "n5" |> made (name ^ ", before") 0 |> inst;
fun after name n st = st |> made name n |> expect name zz |> clean name;
val _ = start "1 the command again" |> cmd "n5" |> after "1" 1 |> cmd "n5" |> made "1 once more" 0;
val _ = start "2 the rule declared again" |> x "declare zz [template]" |> after "2" 1;
val _ = start "3 the saturated form" |> cmd "(saturated 50) n5" |> after "3" 1;
val _ = start "4 in a proof, by hand" |> x "notepad begin" |> x "note n5 [apply_templates]" |> after "4" 1;
val _ = start "5 in a proof, automatic" |> x "notepad begin" |> x "note n5 [apply_templates?]" |> after "5" 1;
val _ = start "6 the warning by hand" |> cmd "n5" |> said "6" [];
val _ = begin "T" [lib] |> label "\n7 a locale" |> x "declare zz [template]" |> x "locale L = assumes l: `P (7::nat)`" |> cmd "(in L) l" |> inst |> cmd "(in L) l" |> made "7" 1
  |> expect "7" [("L.l.zz", "L ==> Q (z, 7)")] |> clean "7";
val _ = begin "T" [lib] |> label "\n8 a locale at a type variable, interpreted at a type that has the class since" |> x "declare zz [template]" |> x "locale L = fixes a :: `'a` assumes l: `P a`"
  |> cmd "(in L) l" |> inst |> x "interpretation i: L `7::nat` by unfold_locales (rule pp)" |> cmd "i.l" |> made "8" 1 |> expect "8" [("i.l.zz", "Q (z, 7)")] |> clean "8";
val _ = begin "T" [lib] |> label "\n9 below a chain rule" |> x "declare pq [template_chain!]" |> x "lemma qq: `Q (x::'a::cc) ==> R (z::'a, x)` by (rule qr[OF pq[OF pp]])" |> x "declare qq [template]"
  |> cmd "n5" |> inst |> cmd "n5" |> made "9" 1 |> expect "9" [("n5.pq", "Q 5"), ("n5.qq", "R (z, 5)")] |> clean "9";
val _ = begin "T" [lib] |> label "\n10 two parts, the rule first at one of them" |> instb |> x "declare zz [template]" |> cmd "bn" |> made "10 the first" 1 |> inst |> cmd "bn" |> made "10 the second" 1
  |> expect "10" [("bn.zz", "Q (z, True)"), ("bn.zz'", "Q (z, 5)")] |> clean "10";
val _ = start "11 a later rule of another kind hands the fact over, and the rule of now is tried" |> x "declare pq [template]" |> made "11" 2 |> expect "11" (("n5.pq", "Q 5") :: zz) |> clean "11";

val ta = begin "TA" [lib] |> x "declare zz [template]" |> cmd "n5" |> finish; val tb = begin "TB" [lib] |> inst |> finish;
val _ = begin "TC" [ta, tb] |> label "\n12 a merge: the rule is new to one parent" |> expect "12" zz |> zero |> cmd "n5" |> made "12 the command" 0 |> clean "12";
val r = begin "R" [lib] |> x "declare zz [template]" |> finish; val ra = begin "RA" [r] |> cmd "n5" |> finish; val rb = begin "RB" [r] |> inst |> finish;
val _ = begin "RC" [ra, rb] |> label "\n13 a merge: both parents have the rule" |> zero |> expect "13 the merge" [("n5.zz", undef)] |> cmd "n5" |> after "13 the command" 1;

(*under a limit*)
fun lim name = begin "T" [lib] |> label ("\n" ^ name) |> x "declare pq [template_chain]" |> x "declare qr [template]" |> x "declare ub [template]";
fun twice name att = lim (name ^ " the limit 2, two instances, a rule at another type below; the fact twice, " ^ att) |> x "declare [[forward_app_limit = 2]]" |> x "notepad begin" |> zero
  |> x ("note n5 [" ^ att ^ "]") |> said name [] |> made name 2 |> x ("note n5 [" ^ att ^ "]") |> said (name ^ " again") [] |> made (name ^ " again") 0;
val _ = twice "14" "apply_templates"; val _ = twice "15" "apply_templates?";
val _ = lim "16 saturated 2, twice" |> cmd "(saturated 2) n5" |> made "16" 2 |> cmd "(saturated 2) n5" |> made "16 again" 0 |> expect "16" [("n5.pq", "Q 5"), ("n5.qr", "R 5")] |> clean "16";
val _ = begin "T" [lib] |> label "\n17 saturated 1, a rule at another type below" |> x "declare pq [template_chain]" |> x "declare ub [template]" |> cmd "(saturated 1) n5" |> made "17" 1 |> clean "17";

(*the question for a unifier in a completion says nothing of the bound of the unifier*)
val ua = begin "UA" [probe] |> label "\n18 the bound of the unifier" |> x "consts G :: `nat => bool` W :: `(nat => nat) => bool`" |> x "axiomatization where g: `G (Suc 0)` and ho: `G (h (k 0)) ==> W h`" |> cmd "g"
  |> x "declare [[unify_search_bound = 1]]" |> zero |> x "declare ho [template]" |> said "18 the declaration" [] |> cmd "g" |> clean "18" |> finish;
val ub = begin "UB" [probe] |> x "declare [[unify_search_bound = 1]]" |> finish;
val _ = Tpl.reset ();
val _ = begin "UC" [ua, ub] |> said "18 a merge" [];
val _ = summary ();
