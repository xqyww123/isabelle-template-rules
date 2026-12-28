(* af2_patched: the flag auto_apply_templates_at_context: the assumptions of a header are handed over, those of defines
   included, and nothing else is. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` R :: `nat => nat => bool` S :: `nat => bool` c :: nat d :: nat"
  |> x "axiomatization where k: `P c` and k2: `P d` and ra: `P x ==> Q x` and rb: `Q x ==> U x` and rr: `R x y ==> S y`"
  |> x "declare ra [template_chain [simp]] rb [template [simp]] rr [template]"
  |> x "bundle bb = k2 [simp]" |> x "locale L = fixes n :: nat assumes h: `P n`" |> finish;
val on = x "declare [[auto_apply_templates_at_context]]";
val both = x "declare [[auto_apply_templates, auto_apply_templates_at_context]]";
fun T () = begin "T" [base] |> zero;
(*the facts handed over in this context; that of hall has a variable, which the automatic form passes over*)
fun tops st =
  let val ctxt = Toplevel.context_of st in
    Tpl.tops (Context.Proof ctxt) |> map (oneline o Syntax.string_of_term (Config.put show_markup false ctxt))
    |> sort_strings |> space_implode "; "
  end;
fun handed name props = equal name tops (space_implode "; " (sort_strings props));
fun walks name n st = let val m = ! Walk_Log.walks in writeln ("      " ^ nat m ^ " walks"); verdict (name ^ ": " ^ nat n ^ " walks") (m = n); st end;

val header = "context includes bb fixes n :: nat and dd :: nat " ^
  "assumes h: `P n` and `R n n` and h2: `P (Suc n)` `P (Suc (Suc n))` and hc: `P 0 & P d` and hall: `!!x. R x n` " ^
  "defines dd: `dd == n + n` notes K' = k and [simp] = k begin";
val assumptions = ["P n", "R n n", "P (Suc n)", "P (Suc (Suc n))", "P 0 & P d", "R ?x n", "dd == n + n"];

val _ = T () |> label "\nC1  the flag off, as it is at first" |> x header |> made "C1" 0 |> handed "C1" [] |> x "end";
val _ = T () |> on |> label "\nC2  every assumption, named or not, and the definition; no fact of notes, none of the bundle" |> x header |> handed "C2" assumptions
  |> expect "C2" [("h.ra", "Q n"), ("h.rb", "U n"), ("h2_1.ra", "Q (Suc n)"), ("h2_2.ra", "Q (Suc (Suc n))"), ("hc.ra", "Q 0, Q d"), ("hall.rr", undef), ("K'.ra", undef), ("k.ra", undef), ("k2.ra", undef)]
  |> x "lemma `Q n & U (Suc n) & U d` by simp" |> x "end" |> expect "C2 after end" [("h.ra", undef)] |> clean "C2";
val _ = T () |> both |> label "\nC3  with auto_apply_templates too: the facts of notes as well" |> x header |> handed "C3" (assumptions @ ["P c"]) |> expect "C3" [("h.ra", "Q n"), ("K'.ra", "Q c"), ("k2.ra", undef)] |> x "end";

val _ = T () |> on |> label "\nC4  no header: a goal, a proof, a locale, its opening, an interpretation" |> x "lemma assumes g: `P x` shows `P x`" |> x "proof -"
  |> x "note k" |> x "{ assume a: `P y`" |> x "have `P x` using g by simp" |> x "}" |> x "show `P x` by (rule g)" |> x "qed"
  |> x "locale M = fixes n :: nat assumes hm: `P n`" |> x "context M begin" |> handed "C4 context M begin" [] |> x "end" |> x "interpretation i: L c by standard (rule k)"
  |> made "C4" 0 |> x "context M begin" |> x "context fixes i :: nat assumes g: `P i` begin" |> made "C4 a block in the locale" 2 |> handed "C4 a block in the locale" ["P i"] |> x "end" |> x "end" |> clean "C4";

val _ = T () |> on |> label "\nC5  a nested block: its own assumption; an assumption of the outer block noted again was opened before"
  |> x "context fixes n :: nat assumes h: `P n` begin" |> made "C5 the outer" 2 |> x "context fixes m :: nat assumes g: `P m` notes h' = h begin" |> made "C5 the nested" 2 |> handed "C5" ["P m", "P n"]
  |> expect "C5" [("g.ra", "Q m"), ("h.ra", "Q n"), ("h'.ra", undef)] |> x "end" |> expect "C5 after end" [("h.ra", "Q n"), ("g.ra", undef)] |> x "end" |> clean "C5";

val _ = T () |> on |> label "\nC6  the attribute by hand: at a fact of notes; at an assumption, before the hand-over of the flag, which finds nothing to do"
  |> x "context fixes n :: nat assumes h [apply_templates]: `P n` begin" |> walks "C6 at an assumption" 1 |> made "C6 at an assumption" 2 |> x "end"
  |> x "context fixes n :: nat assumes h [apply_templates g]: `P n` begin" |> made "C6 the name written" 2 |> expect "C6 the name written" [("g.ra", "Q n"), ("h.ra", undef)] |> x "end"
  |> x "context notes K' [apply_templates] = k and K'' = k2 begin" |> made "C6 at a fact of notes" 2 |> expect "C6 at a fact of notes, under the name of the fact that the attribute gets" [("k.ra", "Q c"), ("K'.ra", undef), ("k2.ra", undef), ("K''.ra", undef)] |> x "end" |> clean "C6";

val _ = T () |> label "\nC7  turned on by the header itself: for the elements after it, and in the block"
  |> x "context fixes n m :: nat assumes h: `P n` notes [[auto_apply_templates_at_context]] assumes g: `P m` begin" |> handed "C7" ["P m"] |> zero
  |> x "context fixes i :: nat assumes a: `P i` begin" |> made "C7 a nested block" 2 |> x "end" |> x "end" |> x "context fixes i :: nat assumes a: `P i` begin" |> made "C7 after end" 0 |> x "end"
  |> x "bundle fl = [[auto_apply_templates_at_context]]" |> x "context includes fl fixes n :: nat assumes h: `P n` begin" |> made "C7 by an included bundle" 2 |> x "end" |> clean "C7";

(*the function on indexed facts goes by the flag of the header, whoever set it*)
val _ = T () |> on |> label "\nC8  the flag of the header set by a command of another package" |> (fn st =>
  let
    val ctxt = Toplevel.context_of st;
    fun assume set =
      ctxt |> set |> Proof_Context.set_stmt true
      |> Proof_Context.add_assms Assumption.assume_export [((Binding.name "a", []), [(Syntax.read_prop ctxt "P z", [])])] |> #2;
    val _ = Tpl.reset ();
    val _ = assume I; val _ = verdict "C8 not set" (! Tpl.made = 0);
    val _ = assume (Proof_Context.set_header true); val _ = verdict "C8 set" (! Tpl.made = 2);
  in st end);
val _ = summary ();
