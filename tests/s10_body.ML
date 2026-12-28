(* s10: a name that the parent locale has given is not given again in a child, in a block of it or below a sublocale *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` e :: nat e2 :: nat"
  |> x "axiomatization where pe: `P e` and pe2: `P e2` and foo: `P x ==> P (Suc x)` and r1 [template]: `P x ==> Q x` and r2: `P x ==> U x`"
  |> x "locale base = fixes n :: nat assumes h: `P n`" |> finish;
fun T1 () = begin "T1" [lib];
val inn = fn l => x ("context " ^ l ^ " begin"); val out = x "end";
val b1 = x "locale B1 = base + fixes m :: nat assumes h2: `P m`"; val c1 = x "interpretation c: B1 e e2 by standard (rule pe, rule pe2)";
(*in the child foo[OF h2] gets foo.r1', and foo.r1 keeps its theorem there; the child can be interpreted at theory level*)
val _ = T1 () |> label "\nF  foo[OF h] in the parent, foo[OF h2] in the child" |> cmd "(in base) foo[OF h]" |> b1 |> cmd "(in B1) foo[OF h2]" |> inn "B1" |> expect "F in the child" [("foo.r1", "Q (Suc n)"), ("foo.r1'", "Q (Suc m)")] |> out
  |> c1 |> clean "F" |> expect "F the interpretation" [("c.foo.r1", "Q (Suc e)"), ("c.foo.r1'", "Q (Suc e2)")];
(*so can a child in which a block's assumption is named like the parent's fact; in the block h.r1 is that block's instance*)
val _ = T1 () |> label "\nUB  in the child a block with an assumption h of its own" |> cmd "(in base) h" |> b1 |> inn "B1" |> x "context assumes h: `P (Suc m)` begin" |> cmd "h" |> expect "UB in the block" [("h.r1", "Q (Suc m)")] |> out
  |> expect "UB in the child" [("h.r1", "Q n"), ("h.r1'", "P (Suc m) ==> Q (Suc m)")] |> out |> c1 |> clean "UB" |> expect "UB the interpretation" [("c.h.r1", "Q e")];
(*where the locale instantiates a parameter of its parent the record does not arrive; the command there makes the instances again, under the names that the locale has*)
val _ = T1 () |> label "\nI  a locale that imports the parent at an instance" |> cmd "(in base) h" |> x "locale C = s: base `Suc k` for k" |> x "declare r2 [template]" |> zero |> cmd "(in C) s.h" |> made "I the instances again" 2
  |> inn "C" |> expect "I in the child" [("s.h.r1", "Q (Suc k)"), ("s.h.r1'", undef), ("s.h.r2", "U (Suc k)")] |> out |> x "interpretation c: C e by standard (rule foo[OF pe])" |> clean "I" |> expect "I the interpretation" [("c.s.h.r1", "Q (Suc e)"), ("c.s.h.r2", "U (Suc e)")];
(*with different variable names in parent and child, and with the same*)
fun sub v = T1 () |> label ("\nQ' " ^ v ^ "  the parent's h, then s.h below the sublocale, whose parameter is " ^ v) |> x ("locale D0 = fixes " ^ v ^ " :: nat assumes d: `P " ^ v ^ "`") |> x ("sublocale D0 < s: base " ^ v ^ " by standard (rule d)")
  |> cmd "(in base) h" |> cmd "(in D0) s.h" |> inn "D0" |> expect ("Q' " ^ v ^ " in D0") [("s.h.r1", "Q " ^ v), ("s.h.r1'", undef)] |> out |> x "interpretation c: D0 e by standard (rule pe)" |> clean ("Q' " ^ v) |> expect ("Q' " ^ v ^ " the interpretation") [("c.s.h.r1", "Q e"), ("c.s.h.r1'", undef)];
val _ = sub "n"; val _ = sub "k";
(*a name that comes only from an interpretation in the block does not count*)
val _ = T1 () |> label "\nRA  context begin, an interpretation in it, the command at i.h" |> cmd "(in base) h" |> x "context begin" |> x "interpretation i: base e by standard (rule pe)" |> cmd "i.h" |> expect "RA in the block" [("i.h.r1", "Q e")] |> out |> clean "RA" |> expect "RA after end" [("i.h.r1", "Q e")];
val _ = T1 () |> label "\nRB  a named locale opened, an interpretation in it, the command at i.h" |> cmd "(in base) h" |> x "locale D0 = fixes k :: nat assumes d: `P k`" |> inn "D0" |> x "interpretation i: base k by standard (rule d)" |> cmd "i.h" |> out
  |> inn "D0" |> clean "RB" |> expect "RB the locale opened again" [("i.h.r1", "Q k")] |> out;
val _ = summary ();
