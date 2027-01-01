(* lf1: an instance made in a proof context is found by its proposition, as a fact that the user notes: by the method "fact" and as a literal fact, in a
   proof, at an assumption of a goal, in the header of a context and in the context; not that of a rule without a name.  The command at theory level: as
   any theorem of a theory it is found by its name only. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts P :: `nat => bool` Q :: `nat => bool` R :: `nat => bool` N :: `nat => bool` S :: `nat => bool` L :: `nat => nat => bool` c :: nat"
  |> axioms ["pq: `P x ==> Q x`", "qr: `Q x ==> R x`", "pn: `P x ==> N x`", "pl: `P x ==> L x y`", "ps: `P x ==> S x`", "k: `P c`", "fam: `0 < x ==> P x`"]
  |> x "declare pq [template_chain] qr [template] pl [template]" |> x "declare pn[of x for x, template]" |> clean "the rules" |> finish;
val failed = "Failed";
fun T () = begin "T" [st0] |> silent;
fun proof st = x "lemma True proof -" st;
(*the rules at x: pq and qr below it, pl with a variable, pn without a name*)
fun found name t st = st
  |> ok (name ^ ", fact") ("have `Q " ^ t ^ "` by fact") |> ok (name ^ ", below a chain rule") ("have `R " ^ t ^ "` by fact")
  |> ok (name ^ ", an instance with a variable") ("have `L " ^ t ^ " 7` by fact") |> ok (name ^ ", a literal fact") ("note \<open>Q " ^ t ^ "\<close>")
  |> no (name ^ ", the rule without a name") failed ("have `N " ^ t ^ "` by fact") |> no (name ^ ", no rule") failed ("have `S " ^ t ^ "` by fact");

val _ = writeln "\nA   in a proof";
val _ = T () |> proof |> x "note k [apply_templates]" |> gives "A" 4 [] |> expect "A the names" [("k.pq", "Q c"), ("k.qr", "R c"), ("k.pl", "L c ?y")] |> found "A" "c" |> clean "A";
val _ = T () |> proof |> x "fix n assume h [apply_templates?]: `P n`" |> gives "A automatic" 4 [] |> found "A automatic" "n" |> clean "A automatic";
(*before the templates are applied; behind the block in which they were applied*)
val _ = T () |> proof |> x "fix n assume h: `P n`" |> no "A before" failed "have `Q n` by fact" |> x "{ note h [apply_templates]" |> ok "A inside a block" "have `Q n` by fact"
  |> x "}" |> no "A after the block" failed "have `R n` by fact" |> clean "A blocks";
(*with a premise of the fact*)
val _ = T () |> proof |> x "note fam [apply_templates]" |> gives "A a premise" 4 [] |> ok "A a premise, fact" "have `0 < z ==> Q z` for z by fact" |> clean "A a premise";

val _ = writeln "\nB   at an assumption of a goal";
val _ = T () |> ok "B fact" "lemma assumes h [apply_templates]: `P n` shows `Q n` by fact"
  |> ok "B a literal fact" "lemma assumes h [apply_templates]: `P n` shows `Q n` using \<open>Q n\<close> ."
  |> no "B the rule without a name" failed "lemma assumes h [apply_templates]: `P n` shows `N n` by fact"
  |> proof |> ok "B an assumption of have" "have `Q n` if h [apply_templates]: `P n` for n by fact";

val _ = writeln "\nC   in the header of a context, found in the context; not after its end";
val _ = T () |> x "context fixes n :: nat assumes h [apply_templates]: `P n` begin" |> gives "C" 4 [] |> ok "C fact" "lemma `Q n` by fact" |> ok "C an instance with a variable" "lemma `L n 7` by fact"
  |> no "C the rule without a name" failed "lemma `N n` by fact" |> proof |> found "C in a proof" "n" |> x "show True .. qed" |> x "end" |> no "C after the end" failed "lemma `P n ==> Q n` by fact" |> clean "C";
val _ = T () |> x "context begin" |> proof |> x "note k [apply_templates]" |> found "C a proof in a context without a header" "c" |> x "show True .. qed" |> x "end" |> clean "C a proof in a context";

val _ = writeln "\nD   by the command, as any theorem of the theory";
val _ = T () |> cmd "k" |> gives "D" 3 [] |> no "D fact" failed "lemma `Q c` by fact" |> no "D the fact handed over" failed "lemma `P c` by fact" |> ok "D by its name" "lemma `Q c` by (fact k.pq)" |> clean "D";

val _ = writeln "\nE   the README's example";
val _ = T () |> x "definition additive :: `(nat => nat) => bool` where `additive f = (ALL x y. f (x + y) = f x + f y)`"
  |> x "lemma map_add [template [simp]]: `additive f ==> f (x + y) = f x + f y` by (simp add: additive_def)"
  |> ok "E fact" "lemma assumes h [apply_templates]: `additive f` shows `f (a + b) = f a + f b` by fact"
  |> ok "E a literal fact" "lemma assumes h [apply_templates]: `additive f` shows `f (a + b) = f a + f b` using \<open>f (a + b) = f a + f b\<close> ." |> clean "E";
val _ = summary ();
