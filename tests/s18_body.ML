(* s18: one theorem with `!` under two lists *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val st1 = begin "S1" [probe] |> x "axiomatization G :: `nat => bool` and W :: `nat => bool` where up: `G n ==> G (n + 1)` and s: `G (n + 1) ==> G (Suc n)` and wg: `G x ==> W x` and g0: `G 0`"
  |> x "lemma up2: `G n ==> G (Suc n)` by (rule up [THEN s])" |> finish;
val law = "declare wg [template]"; val go = "template_instantiation g0"; val up = "declare up [template_chain!]";
fun laws st = commas (sort_distinct string_ord (filter (String.isPrefix "W") (given_of st)));
fun one name cmds n = let val st = begin "T" [st1]; val _ = Tpl.reset (); val st' = fold quiet cmds st in made name n st' |> laws end;
fun survey name a b =
  let
    val rs = map (fn cmds => laws (fold quiet cmds (begin "T" [st1]))) (perms [law, a, b, go]);
    val ds = sort_distinct string_ord rs;
  in List.app (fn d => writeln ("      " ^ nat (length (filter (fn r => r = d) rs)) ^ " orders: " ^ d)) ds; verdict (name ^ ": one result in all 24 orders") (length rs = 24 andalso length ds = 1); hd ds end;
(*up under the lists [] and [THEN s], and up with the separately proved lemma up2, each give 15 instances and the same five laws, one result in all 24 orders of the command and the rules*)
val _ = writeln "\nTHEN  up under [] and [THEN s]";
val a = one "up under [] and [THEN s]" [law, up, "declare up [template_chain! [THEN s]]", go] 15;
val a' = survey "up under [] and [THEN s]" up "declare up [template_chain! [THEN s]]";
val _ = writeln "\nLEMMA  up and up2";
val b = one "up and up2" [law, up, "declare up2 [template_chain!]", go] 15;
val b' = survey "up and up2" up "declare up2 [template_chain!]";
val _ = List.app (fn s => writeln ("      laws: " ^ s)) [a, a', b, b'];
val _ = verdict "the same five laws" (a = b andalso a = a' andalso b = b' andalso length (space_explode "," a) = 5);
(*under [] and [intro] 6 instances, laws at 0 and 0 + 1*)
val _ = writeln "\nINTRO  up under [] and [intro]";
val c = one "up under [] and [intro]" [law, up, "declare up [template_chain! [intro]]", go] 6;
val _ = verdict "up under [] and [intro]: laws at 0 and 0 + 1" (c = "W (0 + 1), W 0");
val _ = survey "up under [] and [intro]" up "declare up [template_chain! [intro]]";
val _ = summary ();
