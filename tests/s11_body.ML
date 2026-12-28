(* s11: names where one theorem is instantiated in several ways (foo[OF h], foo[OF h2]) or two facts have one name *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` U :: `nat => bool` e :: nat e2 :: nat"
  |> x "axiomatization where pe: `P e` and pe2: `P e2` and foo: `P x ==> P (Suc x)` and r1 [template]: `P x ==> Q x` and r2: `P x ==> U x`"
  |> x "locale base = fixes n :: nat assumes h: `P n`" |> finish;
fun T1 () = begin "T1" [lib];
val out = x "end"; val two = x "context fixes n m :: nat assumes h: `P n` and h2: `P m` begin";
fun after st = (List.app (fn n => writeln ("      (printed) after end " ^ n ^ " reads " ^ reads st n)) ["foo.r1", "foo.r1'", "foo.r1'1"]; st);
val both = [("foo.r1", "Q (Suc n)"), ("foo.r1'", "Q (Suc m)"), ("foo.r1'1", undef)];
(*two commands in one block give the names that one command for both gives*)
val _ = T1 () |> label "\nW1  one block, two commands" |> two |> cmd "foo[OF h]" |> cmd "foo[OF h2]" |> clean "W1" |> expect "W1" both |> out |> after;
val _ = T1 () |> label "\nW2  one block, one command" |> two |> cmd "foo[OF h] foo[OF h2]" |> clean "W2" |> expect "W2" both |> out |> after;
(*the same in a later theory*)
val ta = begin "TA" [lib] |> cmd "foo[OF pe]" |> finish;
val _ = begin "TB" [ta] |> label "\nW8  foo[OF pe] in TA, foo[OF pe2] in TB" |> cmd "foo[OF pe2]" |> clean "W8" |> expect "W8" [("foo.r1", "Q (Suc e)"), ("foo.r1'", "Q (Suc e2)")];
(*a block's own assumption h inside a locale or a block that has an h keeps h.r1 for the inner instance*)
val _ = T1 () |> label "\nW6  h of the locale, a block in it with its own h" |> x "context base begin" |> cmd "h" |> x "context fixes m :: nat assumes h: `P (Suc m)` begin" |> cmd "h" |> clean "W6" |> expect "W6 the inner block" [("h.r1", "Q (Suc m)")] |> out |> expect "W6 the locale" [("h.r1", "Q n")] |> out;
val _ = T1 () |> label "\nW7  h of a block, a nested block with its own h" |> x "context fixes n :: nat assumes h: `P n` begin" |> cmd "h" |> x "context fixes m :: nat assumes h: `P (Suc m)` begin" |> cmd "h" |> clean "W7" |> expect "W7 the inner block" [("h.r1", "Q (Suc m)")] |> out |> expect "W7 the outer block" [("h.r1", "Q n")] |> out;
(*after `lemmas g = foo` an instance of g is named after g*)
val _ = T1 () |> label "\nG  the alias g" |> x "lemmas g = foo" |> cmd "foo[OF pe]" |> cmd "g[OF pe2]" |> clean "G" |> expect "G" [("foo.r1", "Q (Suc e)"), ("foo.r1'", undef), ("g.r1", "Q (Suc e2)")];
(*in a second block of a theory the second argument is foo.r1'1, since foo.r1' is the first argument's name on the theory*)
val _ = T1 () |> label "\nW5  a second block of the theory, foo by two commands" |> two |> cmd "foo[OF h]" |> out |> x "context fixes n m :: nat assumes h: `P (n + n)` and h2: `P (m * m)` begin" |> cmd "foo[OF h]" |> expect "W5 the first argument" [("foo.r1", "Q (Suc (n + n))")]
  |> cmd "foo[OF h2]" |> clean "W5" |> expect "W5 both" [("foo.r1", "Q (Suc (n + n))"), ("foo.r1'1", "Q (Suc (m * m))")] |> out |> after;
(*the names of a rule declared later go by the same two facts: on the theory the completion makes them*)
val _ = T1 () |> label "\nC1  the theory, two commands, a rule declared later" |> cmd "foo[OF pe]" |> cmd "foo[OF pe2]" |> x "declare r2 [template]" |> clean "C1"
  |> expect "C1" [("foo.r1", "Q (Suc e)"), ("foo.r1'", "Q (Suc e2)"), ("foo.r2", "U (Suc e)"), ("foo.r2'", "U (Suc e2)")];
val _ = summary ();
