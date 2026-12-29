(* iv11: a rule whose variables have an index where the attribute is written, as THEN leaves them: the pattern after "on" reads
   the names that the stored theorem has *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/iv_pre.ML");
val _ = writeln "BODY";
fun T' () = T ()
  |> x "consts HH :: `nat => nat => (nat => nat) => bool` CC :: `nat => nat => bool` DD :: `nat => nat => bool`"
  |> x "axiomatization where hk: `HH j z h ==> CC j x ==> CC z (h x)` and cd: `CC z x ==> DD z x` and h0: `HH 3 4 f`";
fun gives name fact rule st =
  let val got = reads st (fact ^ "." ^ rule) in equal name (K got) "CC 3 ?x ==> DD 4 (f ?x)" st end;
val _ = T' () |> label "\nA  on the theory"
  |> ok "A1" "lemmas r [template on `HH j z h` [shows_arg `h j`]] = hk [THEN cd]" |> forget
  |> cmd "h0" |> args_are "A2 the list too has the names" "f 3 at CC 3 ?x ==> DD 4 (f ?x)" |> gives "A3" "h0" "r";
val _ = T' () |> label "\nB  in a locale: a name that it fixes, and two of the rule"
  |> x "locale Z = fixes z :: nat begin"
  |> ok "B1" "lemmas r [template on `HH j z h` [shows_arg `h z`]] = hk [where z = z, THEN cd]" |> x "end"
  |> x "interpretation i: Z 4 ." |> forget |> cmd "h0" |> args_are "B2" "f 4 at CC 3 ?x ==> DD 4 (f ?x)" |> gives "B3" "h0" "r";
val _ = T' () |> label "\nC  the rule attribute in the same list"
  |> ok "C1" "lemmas r [THEN cd, template on `HH j z h` [shows_arg `h j`]] = hk" |> forget
  |> cmd "h0" |> args_are "C2" "f 3 at CC 3 ?x ==> DD 4 (f ?x)";
val _ = T' () |> label "\nD  the second premise, by its names"
  |> x "axiomatization where c3: `CC 3 7`"
  |> ok "D1" "lemmas r [template on `CC j x` [shows_arg `f x`]] = hk [THEN cd]" |> forget
  |> cmd "c3" |> args_are "D2" "f 7 at HH 3 ?z ?h ==> DD ?z (?h 7)";
val _ = T' () |> label "\nE  a pattern that fits no premise is refused, and the error has the names that count"
  |> no "E1" "fits no premise of the template rule" "lemmas r [template on `HH j j h` [simp]] = hk [THEN cd]"
  |> no "E2" "HH ?j ?z ?h" "lemmas r [template on `HH j j h` [simp]] = hk [THEN cd]";
val _ = T' () |> label "\nF  in a proof"
  |> x "lemma True" |> x "proof -"
  |> ok "F1" "note r [template on `HH j z h` [shows_arg `h j`]] = hk [THEN cd]" |> forget
  |> x "note h0 [apply_templates]" |> args_are "F2" "f 3 at CC 3 ?x ==> DD 4 (f ?x)";
val _ = T' () |> label "\nG  an inner template behind a rule attribute of the list"
  |> x "axiomatization where c3: `CC 3 7`"
  |> ok "G1" "lemma r [template [THEN cd, template on `CC j x` [shows_arg `h x`]]]: `HH j z h ==> CC j x ==> CC z (h x)` by (rule hk)" |> forget
  |> quiet "template_instantiation h0 c3" |> args_are "G2" "f 7 at DD 4 (f 7)";
val _ = summary ();
