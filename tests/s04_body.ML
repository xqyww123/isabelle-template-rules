(* s04: the set of facts of an argument: the facts that a rule declared late, or a merge, hands over again *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val fix = begin "Fix" [probe]
  |> x "consts GH :: `nat => bool` RH :: `nat => bool` KH :: `nat => bool` MH :: `nat => bool` SH :: `nat => bool` QQ :: `nat => bool` MA :: `nat => bool` L :: `nat => nat => bool` red :: nat"
  |> x ("axiomatization where gh: `GH red` and rh: `RH red` and kh: `KH red` and g2m: `GH f ==> MH f` and r2m: `RH f ==> MH f` and k2m: `KH f ==> MH f`" ^
     " and m2s: `MH f ==> SH f` and g2q: `GH f ==> QQ f` and s2a: `SH f ==> MA f` and lm: `MH f ==> L 1 f` and ls: `SH f ==> L 2 f` and lq: `QQ f ==> L 3 f` and la: `MA f ==> L 4 f` and lm2: `MH f ==> L 5 f`")
  |> finish;
val bang = x (dec "g2m" "template_chain!");
val rules = bang #> x "declare r2m [template_chain] k2m [template_chain] m2s [template_chain] g2q [template_chain] lm [template] ls [template] lq [template] la [template]";
fun T () = begin "T1" [fix] |> zero;
val s2a = x "declare s2a [template_chain]"; val lm2 = x "declare lm2 [template]";
val gh = cmd "gh"; val rh = cmd "(saturated) rh"; val kh = cmd "(saturated) kh";
fun number st = nat (length (sort_distinct string_ord (given_of st)));

(*gh by the default form, rh saturated, a rule declared late: the 7 propositions that the rules declared first give*)
val _ = writeln "\nC1";
val f1 = T () |> rules |> s2a |> gh |> rh |> equal "C1 the rules first" number "7";
val one1 = props_of f1;
val _ = T () |> rules |> gh |> rh |> s2a |> clean "C1" |> equal "C1 s2a late" number "7" |> equal "C1 the propositions of the rules first" props_of one1;
val _ = T () |> rules |> rh |> gh |> s2a |> equal "C1 rh first, s2a late" props_of one1;
(*the merge in both import orders: 5; with a further law declared late 6 in both*)
val _ = writeln "\nC2";
val T0 = T () |> rules |> finish;
val ua = begin "UA" [T0] |> gh |> finish; val ub = begin "UB" [T0] |> rh |> finish;
val one = begin "U1" [T0] |> gh |> rh; val one2 = props_of (one |> lm2); val one0 = props_of one;
fun merge n ps = begin "U2" ps |> equal ("C2 " ^ n) number "5" |> equal ("C2 " ^ n ^ ": what one theory has") props_of one0 |> lm2 |> clean ("C2 " ^ n) |> equal ("C2 " ^ n ^ ", lm2 late") number "6" |> equal ("C2 " ^ n ^ ", lm2 late: what one theory has") props_of one2;
val _ = merge "UA UB" [ua, ub]; val _ = merge "UB UA" [ub, ua];
(*rh with (saturated 2), kh saturated, a law declared late: each is completed under its own limit.  A node that rh may not begin is looked at once more; kh has
  opened it by then, so it is passed and nothing is said*)
val _ = writeln "\nC3";
val rules3 = x "declare r2m [template_chain] k2m [template_chain] lm [template]";
val c3 = T () |> rules3 |> lm2 |> cmd "(saturated 2) rh" |> kh |> equal "C3 the rules first" props_of "L 1 red, L 5 red, MH red";
val _ = T () |> rules3 |> cmd "(saturated 2) rh" |> kh |> zero |> lm2 |> clean "C3" |> equal "C3 lm2 late" props_of "L 1 red, L 5 red, MH red" |> said "C3 nothing said" [];
val _ = T () |> rules3 |> kh |> cmd "(saturated 2) rh" |> zero |> lm2 |> equal "C3 kh first, lm2 late" props_of "L 1 red, L 5 red, MH red" |> said "C3 kh first: nothing said" [];
(*the same with rh alone: the completion goes on until rh's own limit is passed and then warns*)
val _ = T () |> rules3 |> cmd "(saturated 2) rh" |> zero |> lm2 |> clean "C3 rh alone" |> equal "C3 rh alone, lm2 late" props_of "L 1 red, MH red" |> said "C3 rh alone: the warning at its own limit" ["because it exceeds the limit 2;"];
val _ = summary ();
