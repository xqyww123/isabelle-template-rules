(* s08: two arguments with equal estimates: the chain rule declared first decides which is opened first *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts rh :: `nat => bool` M :: `nat => bool` P :: `nat => nat => bool` ad :: `nat => nat` mu :: `nat => nat` r :: nat"
  |> x ("axiomatization where r0: `rh r` and to_add: `rh x ==> M (ad x)` and to_mul: `rh x ==> M (mu x)` and " ^ space_implode " and " (map (fn i => "m" ^ nat i ^ ": `M x ==> P " ^ nat i ^ " x`") (1 upto 8))) |> finish;
fun q first second =
  let
    val st = begin "T1" [base] |> fold quiet (map (fn n => dec n "template_chain") [first, second] @ map (fn i => dec ("m" ^ nat i) "template") (1 upto 8) @ ["lemma True", "proof -"]);
    fun go l ctxt = (Tpl.reset (); Context.proof_map (Tpl.hand Walk.Automatic NONE (Proof_Context.get_thm ctxt "r0")) (Config.put Walk.forward_app_limit l ctxt));
    fun rd ctxt n = (case try (Proof_Context.get_thms ctxt) n of SOME ths => commas (map (show ctxt) ths) | NONE => undef);
    fun at ctxt = if String.isSubstring "ad r" (rd ctxt "r0.m1") then "to_add" else "to_mul";
    fun line l = writeln ("      " ^ first ^ " first, limit " ^ l ^ ": " ^ Tpl.stats ());
    val c10 = go 10 (Toplevel.context_of st); val _ = line "10";
    (*at the limit 10 the argument of the chain rule declared first is opened, and the stop is said*)
    val _ = verdict (first ^ " first: at 10 its argument is opened") (at c10 = first andalso ! Tpl.made = 10);
    val _ = verdict (first ^ " first: the stop is said") (length (! Walk_Log.warnings) = 1);
    (*the fact handed over again at 100 makes the 8 laws left*)
    val c100 = go 100 c10; val _ = line "then 100"; val _ = verdict (first ^ " first: again at 100, the 8 laws left") (! Tpl.made = 8 andalso null (! Walk_Log.warnings));
    val _ = verdict (first ^ " first: the names") (rd c100 "r0.m1" = "P 1 (" ^ (if first = "to_add" then "ad" else "mu") ^ " r)" andalso rd c100 "r0.m1'" = "P 1 (" ^ (if first = "to_add" then "mu" else "ad") ^ " r)");
    (*at the default 100 all 18 instances are made*)
    val _ = go 100 (Toplevel.context_of st); val _ = line "100"; val _ = verdict (first ^ " first: at 100 all 18") (! Tpl.made = 18 andalso null (! Walk_Log.warnings));
  in () end;
val _ = q "to_add" "to_mul"; val _ = q "to_mul" "to_add";
val _ = summary ();
