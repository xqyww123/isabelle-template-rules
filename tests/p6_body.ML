(* p6: the limit in a batch: two facts handed over together, one with a (limit N) recorded *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";

val nat = string_of_int;
val last = Unsynchronized.ref (0, [] : string list);
fun saying who att = Thm.declaration_attribute (fn th => fn context =>
  let
    val _ = Tpl.reset ();
    val context' = Thm.attribute_declaration att th context;
    val _ = writeln ("      " ^ who ^ ":  " ^ nat (! Tpl.made) ^ " made, " ^ nat (length (! Walk_Log.warnings)) ^ " said" ^
      (if null (! Walk_Log.warnings) then "" else " (" ^ space_implode "; " (! Walk_Log.warnings) ^ ")"));
    val _ = last := (! Tpl.made, ! Walk_Log.warnings);
  in context' end);
val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>hook\<close> (Scan.succeed (saying "the hook" (Thm.declaration_attribute (Tpl.hand Walk.Automatic NONE)))) "" #>
   Attrib.setup \<^binding>\<open>batch\<close> (Attrib.thms >> (fn ths => saying "the batch, automatic"
     (Thm.declaration_attribute (fn _ => Walk.together (fold (Tpl.hand Walk.Automatic NONE) ths))))) "" #>
   Attrib.setup \<^binding>\<open>at\<close> (Scan.lift (Scan.optional (Args.query >> K true) false --
     Scan.option (Args.parens (Args.$$$ "limit" |-- Parse.nat))) >> (fn (q, l) =>
       saying ("apply_templates" ^ (if q then "?" else "") ^ (case l of NONE => "" | SOME n => " (limit " ^ nat n ^ ")"))
         (Tpl.apply_form (if q then Walk.Automatic else Walk.By_Hand) l NONE))) "");
val base = state_of (Context.the_global_context ())
  |> exec "consts sc :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" R0 :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" C :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\" EC :: \"(nat \<Rightarrow> nat) \<Rightarrow> bool\"";
fun axioms specs st =
  (case try_exec ("axiomatization where " ^ space_implode " and " specs) st of (NONE, st') => st' | (SOME e, _) => error e);
fun law_as flags pred tag i = "law_" ^ tag ^ "_" ^ nat i ^ " " ^ flags ^ ": \"" ^ pred ^ " f \<Longrightarrow> f (sc " ^ nat i ^ " x) = sc " ^ nat i ^ " (f x)\"";
val law = law_as "[template [simp]]";
fun chain name from to = name ^ " [template_chain]: \"" ^ from ^ " f \<Longrightarrow> " ^ to ^ " f\"";
val small = base |> axioms (map (law "R0" "r") (1 upto 4) @ [chain "to_C" "R0" "C"] @ map (law "C" "C") (1 upto 2) @
    [chain "down_C" "C" "EC"] @ map (law "EC" "EC") (1 upto 3) @ map (law_as "" "C" "late") (1 upto 15) @ map (law_as "" "EC" "later") (1 upto 15));
val late_rules = "note " ^ implode_space (map (fn i => "law_late_" ^ nat i ^ " [template [simp]]") (1 upto 15) @ map (fn i => "law_later_" ^ nat i ^ " [template [simp]]") (1 upto 15));
val st = small |> label "\nBT  h1 with (limit 20), h2 without; 30 rules declared; then h1 and h2 handed over together (the option is 100)"
  |> exec "lemma assumes a: \"R0 p\" and b: \"R0 q\" shows True" |> exec "proof -"
  |> exec "have h1 [at (limit 20)]: \"R0 p\" by (rule a)" |> exec "have h2 [at]: \"R0 q\" by (rule b)"
  |> exec late_rules;
(*count, limit and stop belong to the fact handed over: h1 with (limit 20) stops at 20 in both orders of the batch.
  h2 has 9 instances before; with the 30 late laws all of its fit under 100*)
fun stops_for_h1 name st =
  let val (_, said) = ! last in
    check name (fn _ => length said = 1 andalso String.isSubstring "R0 p" (hd said) andalso String.isSubstring "exceeds the limit 20;" (hd said)) st end;
val _ = st |> exec "note TrueI [batch h1 h2]" |> stops_for_h1 "BT the batch h1 h2: the stop at 20 for h1 alone";
val _ = st |> label "   one after the other" |> exec "note h1 [hook]" |> stops_for_h1 "BT h1 alone" |> exec "note h2 [hook]" |> check "BT h2 alone: no stop" (fn _ => null (#2 (! last)));
val _ = st |> label "   the other order of the batch" |> exec "note TrueI [batch h2 h1]" |> stops_for_h1 "BT the batch h2 h1: the stop at 20 for h1 alone";
val _ = summary ();

