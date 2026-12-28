(* s17: from ML, del_rule takes the record of add_rule and removes the one rule with that key *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "axiomatization M :: `nat => bool` and W :: `nat => bool` and V :: `nat => bool` where law: `M x ==> W x ==> V x` and m0: `M 0` and m7: `M 7`" |> finish;
fun T () = begin "T" [st0];
fun srcs names st = map (fn n => Attrib.check_src (Toplevel.context_of st) [Token.make_string (n, Position.none)]) names;
fun ml f st = state_of (Context.theory_map (f (Global_Theory.get_thm (Toplevel.theory_of st) "law") st) (Toplevel.theory_of st));
fun add r names = ml (fn th => fn st => Tpl.add_rule (r (srcs names st)) th);
fun del r names = ml (fn th => fn st => Tpl.del_rule (r (srcs names st)) th);
fun plain list = {name = NONE, trigger = 1, chain = NONE, list = list};
fun trig list = {name = NONE, trigger = 2, chain = NONE, list = list};
fun chain b q list = {name = NONE, trigger = 1, chain = SOME {bang = b, qualifier = q}, list = list};
fun rules name want = equal name lists_thy want;
fun start () = T () |> add plain ["simp", "dest"] |> x "declare law [template [intro]]" |> cmd "m0" |> rules "the start" "[simp, dest], [intro]";
(*a caller that deletes and then adds keeps a user's own [template [intro]] on the same theorem*)
val _ = start () |> label "\nB  the caller's list [simp, dest] becomes [simp]" |> del plain ["simp", "dest"] |> rules "B after the deletion" "[intro]" |> add plain ["simp"] |> rules "B after the addition" "[intro], [simp]"
  |> cmd "m7" |> ok "B the user's [intro]" "lemma `W 7 ==> V 7` by rule";
val _ = start () |> label "\nB'  the caller's [simp]" |> del plain ["simp", "dest"] |> add plain ["simp"] |> cmd "m7" |> ok "B' by simp" "lemma `W 7 ==> V 7` by simp";
val _ = T () |> label "\nC  nothing of the caller's registered: the user's stays" |> x "declare law [template [intro]]" |> del plain ["simp"] |> rules "C" "[intro]";
val _ = T () |> label "\nE  two lists of the caller, one deleted" |> add plain ["simp"] |> add plain ["intro"] |> del plain ["simp"] |> rules "E" "[intro]";
(*a user's list that is the same as the caller's is one rule with it, and goes with the caller's deletion*)
val _ = T () |> label "\nK  the user's list is the caller's" |> x "declare law [template [simp]]" |> add plain ["simp"] |> rules "K one rule" "[simp]" |> del plain ["simp"] |> rules "K" "";
(*the key: the trigger premise, whether chain, whether with `!`; the qualifier is no part of it*)
val _ = T () |> label "\nN  the other parts of the key" |> add plain [] |> add trig [] |> add (chain false "q") [] |> add (chain true "") [] |> rules "N four rules" "[], [], [] chain q, []!"
  |> del (chain false "other") [] |> rules "N the qualifier is not compared" "[], [], []!" |> del trig [] |> rules "N the trigger is" "[], []!" |> del (chain true "") [] |> rules "N with !" "[]" |> del plain [] |> rules "N the last" "";
(*the attribute `template del` removes every rule of the theorem*)
val _ = start () |> label "\nF  the attribute" |> x "declare law [template del]" |> clean "F" |> rules "F" "";
val _ = summary ();
