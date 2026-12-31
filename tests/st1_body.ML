(* st1: a stop is recorded where it is said: the opening of a locale, an interpretation, a merge and the note of the command stop without a word, and the next
   hand-over that speaks says it.  The cut of a saturated completion is always said, and so recorded. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");
val _ = writeln "BODY";
val laws = map (fn i => "l" ^ nat i) (1 upto 8);
val lib = begin "Lib" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` G :: `nat => bool` L :: `nat => nat => bool` H :: `nat => bool` gr :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms (["p0: `P a`", "pc: `P x ==> G x`", "pq: `G x ==> Q x`", "q1: `Q x ==> L 50 x`", "h0: `H a`", "tg: `H x ==> gr x`", "grow: `gr x ==> gr (ff x)`", "m1: `H x ==> L 99 x`"] @
      map_index (fn (i, l) => l ^ ": `G x ==> L " ^ nat (i + 1) ^ " x`") laws)
  |> finish;
val _ = Cpt5.ask := false; val _ = second_rules lib ["grow"];

val _ = writeln "\nA  template rules alone, limit 5: the attribute on the assumption of a locale";
val rules = templates ("q1" :: laws) o x "declare pc [template_chain] pq [template_chain]";
val lo = begin "A" [lib] |> rules |> limit 5 |> anew
  |> x "locale lo = fixes n :: nat assumes p [apply_templates]: `P n`" |> says "A1 the locale is declared" [limit_text "P n" 5, limit_text "P n" 5] |> anew;
val inside = lo |> x "context lo begin" |> says "A2 the locale is opened" [] |> anew;
val _ = inside |> anew |> x "notepad begin" |> x "note p [apply_templates]" |> says "A3 by hand in a proof there" [limit_text "P n" 5]
  |> anew |> x "note p [apply_templates]" |> says "A3 a second time in that proof" [] |> x "note p [apply_templates?]" |> says "A3 and the automatic form" [];
val _ = inside |> anew |> x "notepad begin" |> x "note p [apply_templates?]" |> says "A4 the automatic form alone" [limit_text' "P n" 5];
val _ = lo |> anew |> x "notepad begin" |> x "interpret i: lo a by (unfold_locales; rule p0)" |> says "A5 interpret in a proof" [] |> anew
  |> x "note i.p [apply_templates]" |> says "A5 the fact by hand, never said for P a" [limit_text "P a" 5];
val _ = lo |> anew |> x "notepad begin" |> x "note p0 [apply_templates]" |> says "A6 the same fact without the interpret" [limit_text "P a" 5];
val _ = lo |> anew |> x "notepad begin" |> x "interpret i: lo a by (unfold_locales; rule p0)" |> anew
  |> x "note i.p [apply_templates (limit 50)]" |> says "A7 with a limit that suffices" [];

val _ = writeln "\nB  a merge, limit 20: TA has the fact, TB the rule";
val base = begin "B" [lib] |> limit 20 |> finish;
val ta = begin "TA" [base] |> cmd "h0" |> finish; val tb = begin "TB" [base] |> x "declare tg [template [extract5]]" |> finish;
val _ = Tpl.reset ();
val tc = begin "TC" [ta, tb] |> says "B1 the beginning of TC" [] |> recorded "B1" "h0" (NONE, NONE) |> anew;
val _ = tc |> x "declare m1 [template]" |> says "B2 a law declared in TC" [limit_text' "H a" 20] |> anew;
val _ = tc |> x "notepad begin" |> x "note h0 [apply_templates]" |> says "B3 by hand in a proof of TC" [limit_text "H a" 20] |> anew;
val td = begin "TD" [finish tc] |> says "B4 a theory on TC has nothing due" [];

val _ = writeln "\nC  the note of the command: the stop is of H a, none was said for gr a";
val c = begin "C" [base] |> x "declare tg [template [extract5]]" |> anew |> cmd "h0" |> says "C1 the command" [limit_text' "H a" 20]
  |> recorded "C1 h0" "h0" (NONE, SOME 20) |> recorded "C1 gr a" "h0.tg" (NONE, NONE) |> anew;
val _ = c |> cmd "h0" |> says "C2 the command again" [] |> anew;
val _ = c |> x "declare h0.tg [extract5]" |> says "C3 the instance itself on the theory" [limit_text' "gr a" 20] |> anew
  |> x "declare h0.tg [extract5]" |> says "C3 again" [];

val _ = writeln "\nD  the cut of a saturated completion at a merge is always said, so recorded";
val b3 = begin "D" [lib] |> templates ("q1" :: laws) |> x "declare pq [template_chain]" |> finish;
val da = begin "DA" [b3] |> cmd "(saturated 5) p0" |> finish; val db = begin "DB" [b3] |> x "declare pc [template_chain]" |> finish;
val _ = Tpl.reset ();
val dc = begin "DC" [da, db] |> check "D1 one warning at the merge" (fn _ => length (! Walk_Log.warnings) = 1 andalso
    String.isPrefix "Failed to complete the saturated template application" (hd (! Walk_Log.warnings)))
  |> recorded "D1" "p0" (SOME 5, SOME 5) |> anew;
val _ = dc |> x "notepad begin" |> x "note p0 [apply_templates (limit 5)]" |> says "D2 in a proof at the same limit" [] |> anew
  |> x "note p0 [apply_templates (limit 6)]" |> says "D3 above it" [limit_text "P a" 6];
val _ = summary ();
