(* dd3: the counts of shortened names of a command in a named locale: what an interpretation on a theory and one in a proof get *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "definition ff :: `nat => nat` where `ff x = x`" |> x "definition gg :: `nat => nat` where `gg x = x + x`"
  |> x "lemma leD [template]: `mono (f::nat => nat) ==> f 0 <= f (Suc 0)` by (erule monoD) simp"
  |> clean "the base" |> finish;
fun T () = begin "T" [base] |> x "declare [[quick_and_dirty = true]]" |> silent;
fun lem prop st =
  let val thy = Toplevel.theory_of st; val th = Skip_Proof.make_thm thy (Syntax.read_prop_global thy (bq prop))
  in state_of (Context.theory_map (Tpl.hand Walk.Automatic NONE th) thy) end;
(*four propositions with one shortened name*)
fun arg (a, b) e = "ff (gg " ^ e ^ ") + gg (" ^ a ^ " (" ^ b ^ " " ^ e ^ "))";
fun mono p = "mono (%x::nat. " ^ arg p "x" ^ " :: nat)";
fun law p = arg p "0" ^ " <= " ^ arg p "(Suc 0)";
val p1 = ("ff", "ff"); val p2 = ("gg", "ff"); val p3 = ("ff", "gg"); val p4 = ("gg", "gg");
val stem = "mono_plus_ff_gg_x_gg_x";
fun counts_in ctxt =
  (case Symtab.dest (#shortened (#step (Template_Rules.record_of (Context.Proof ctxt)))) of
    [] => "none" | cs => commas (map (fn (a, n) => a ^ " " ^ nat n) cs));
val counts = counts_in o Toplevel.context_of;
(*the command's steps at the assumptions of the locale, without their names: a literal fact in a locale is "Failed to retrieve literal fact"*)
fun in_locale st =
  let
    val thy = Toplevel.theory_of st;
    val lthy = Named_Target.init [] (Locale.check_global thy ("L", Position.none)) thy;
    val ths = map (Thm.map_tags (K []) o Proof_Context.get_thm lthy) ["h1", "h2"];
    val hand = fold (Template_Application.hand_fact {depth = SOME Forward_Walk.First_Layer, name = NONE, base = NONE} Forward_Walk.By_Hand) ths;
    val lthy' = Template_Instantiation.run {late = false, cause = NONE} hand lthy;
    val _ = equal "the counts in the locale after the command" counts_in (stem ^ " 2") lthy';
  in state_of (Local_Theory.exit_global lthy') end;
val _ = T () |> x ("locale L = fixes c :: nat assumes h1: `" ^ mono p1 ^ "` and h2: `" ^ mono p2 ^ "`") |> in_locale |> made "the command in the locale" 2
  |> equal "on the theory after the locale's command" counts "none" |> x "interpretation i: L 0 sorry" |> equal "on the theory after the interpretation" counts "none"
  |> expect "the instances of the interpretation" [("i." ^ stem ^ ".leD", law p1), ("i." ^ stem ^ "_2.leD", law p2), (stem ^ ".leD", undef), (stem ^ "_2.leD", undef)]
  |> lem (mono p3) |> equal "on the theory after a fact of its own" counts (stem ^ " 1") |> expect "the theory's own fact" [(stem ^ ".leD", law p3), (stem ^ "_3.leD", undef)]
  |> x "lemma True" |> x "proof -" |> equal "in a proof" counts (stem ^ " 1") |> x "interpret j: L 1 sorry" |> equal "in the proof after interpret" counts (stem ^ " 2")
  |> x ("have [apply_templates]: `" ^ mono p4 ^ "` sorry") |> equal "in the proof after a fact of its own" counts (stem ^ " 3")
  |> expect "in the proof" [(stem ^ ".leD", law p3), (stem ^ "_2.leD", undef), (stem ^ "_3.leD", law p4), ("j." ^ stem ^ ".leD", law p1), ("j." ^ stem ^ "_2.leD", law p2)]
  |> clean "the locale";
val _ = summary ();
