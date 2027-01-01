(* rs4: what the form by hand says, word for word, and that the automatic form is silent: nothing of a part with a premise at which an instance is made
   (E, C), the warning where no rule applies (N), several unifiers (S), a fact handed over again (R), where nothing is said (V) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = writeln "BODY";
val st0 = begin "S0" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts hom :: `nat set => nat set => (nat => nat) => bool` img :: `nat set => nat set => (nat => nat) => bool` DS :: `nat set => (nat => nat set) => nat set` ds :: `nat set => (nat => nat => nat) => nat => nat` grp :: `nat set => bool` q :: `nat => bool` W :: `(nat => nat) => (nat => nat) => bool` M :: `(nat => nat) => bool` ap :: `nat set => bool`"
  |> x "consts A :: `nat set` B :: `nat set` J :: `nat set` g :: `nat => nat` Gf :: `nat => nat set` ff :: `nat => nat => nat` p :: `nat => nat` sc :: `nat => nat => nat`"
  |> axioms ["hom_img: `hom A' B' f' ==> img A' B' f'`", "hom_ds: `(!!i. i : I ==> hom (G i) K (f i)) ==> hom (DS I G) K (ds I f)`", "sev: `M (%x. u (v x)) ==> W u v`", "chn: `hom A' B' f' ==> ap A'`"]
  |> axioms ["cond: `0 < n ==> hom {n} B g`", "cond2: `x : J ==> q x ==> hom (Gf x) A (ff x)`", "both: `(ALL n. 0 < n --> hom {n} B g) & (ALL x. x : J --> q x --> hom (Gf x) A (ff x))`",
       "part: `hom A B g & (ALL i:J. q i)`", "fam: `ALL i:J. hom (Gf i) B (ff i)`", "gA: `grp A`", "gAB: `grp A & grp B`", "gAh: `grp A & hom B B g`", "gall: `ALL x. grp (Gf x)`", "plain: `hom A B g`",
       "fals: `False ==> P`", "own: `grp A ==> grp A`", "mp: `M p`", "msc: `M (%x. sc 0 (sc 1 x))`", "mpq: `M p & grp A`", "deep: `(ALL i:J. grp (Gf i)) & grp B`"]
  |> clean "the constants" |> finish;
val none = "No template rule applies to the template argument\n  ";
val none_any = "No template rule applies to any part of the template argument\n  ";
fun unif rule arg = "Failed to apply template rule `" ^ rule ^ "` to the following template argument\n  `" ^ arg ^ "`\nbecause the argument and the trigger premise of the rule have multiple unifiers";
fun T rules = begin "T" [st0] |> fold (fn r => x ("declare " ^ r ^ " [template]")) rules |> silent;
fun proof st = x "lemma True proof -" st;
fun hand a = x ("note " ^ a ^ " [apply_templates]");
fun auto a = x ("note " ^ a ^ " [apply_templates?]");
val two = ["hom_img", "hom_ds"];

(*the fact by hand in a note, before a goal, behind the fact plain, and after the automatic form, which makes only the instances without a premise of the fact*)
val _ = writeln "\nE   a part with a premise";
fun E name rules a (n_auto, n, n_both) text rows = T rules |> proof |> label ("\nE " ^ name)
  |> hand a |> gives ("E " ^ name) n text |> expect ("E " ^ name) rows |> clean ("E " ^ name)
  |> (fn _ => T rules) |> proof |> ok ("E " ^ name ^ ", using") ("have True using " ^ a ^ " [apply_templates]") |> gives ("E " ^ name ^ ", using") n text
  |> (fn _ => T rules) |> proof |> x ("note plain [apply_templates?] " ^ a ^ " [apply_templates]") |> gives ("E " ^ name ^ ", behind another fact") n_both text
  |> clean ("E " ^ name ^ ", behind another fact")
  |> (fn _ => T rules) |> proof |> auto a |> gives ("E " ^ name ^ ", automatic") n_auto [] |> hand a |> gives ("E " ^ name ^ ", then by hand") (n - n_auto) text
  |> expect ("E " ^ name ^ ", then by hand") rows |> clean ("E " ^ name ^ ", then by hand");
val _ = E "one premise" ["hom_img"] "cond" (0, 1, 2) [] [("cond.hom_img", "0 < ?n1 ==> img {?n1} B g")];
val _ = E "several premises" two "cond2" (0, 1, 2) [] [("cond2.hom_img", "[| ?x1 : J; q ?x1 |] ==> img (Gf ?x1) A (ff ?x1)"), ("cond2.hom_ds", undef)];
(*two parts, each with premises*)
val _ = E "several arguments" two "both" (0, 2, 3) [] [("both.hom_img", "0 < ?x4 ==> img {?x4} B g, [| ?x7 : J; q ?x7 |] ==> img (Gf ?x7) A (ff ?x7)"), ("both.hom_ds", undef)];
(*nothing is said of the part to which no rule applies; the other part is the fact plain*)
val _ = E "one part of two" ["hom_img"] "part" (1, 1, 1) [] [("part.hom_img", "img A B g")];
(*no rule at all*)
val _ = E "no rule at all" [] "cond" (0, 0, 0) [none ^ "`0 < ?n ==> hom {?n} B g`"] [];
(*no rule is tried at a variable as conclusion; then an argument one of whose premises is its own conclusion*)
val _ = E "a variable as conclusion" two "fals" (0, 0, 1) [none ^ "`False ==> ?P`"] [("fals.hom_img", undef)];
val _ = E "its own conclusion" ["hom_img"] "own" (0, 0, 1) [none ^ "`grp A ==> grp A`"] [];
(*the command is by hand, in both its forms*)
val _ = T two |> label "\nE the command" |> cmd "cond" |> gives "E the command" 1 [] |> expect "E the command" [("cond.hom_img", "0 < ?n ==> img {?n} B g")] |> clean "E the command";
val _ = T two |> cmd "(saturated) cond" |> gives "E the command, saturated" 1 [] |> clean "E the command, saturated";
val _ = T two |> cmd "plain cond2" |> gives "E the command, behind another fact" 3 []
  |> expect "E the command, behind another fact" [("plain.hom_img", "img A B g"), ("cond2.hom_img", "[| ?x : J; q ?x |] ==> img (Gf ?x) A (ff ?x)")] |> clean "E the command, behind another fact";

(*one rule closes the premise of the part, another keeps it*)
val _ = writeln "\nC   closed at one rule and kept at another";
val closed = ("fam.hom_ds", "hom (DS J Gf) B (ds J ff)"); val image = "?x1 : J ==> img (Gf ?x1) B (ff ?x1)";
val _ = T two |> proof |> label "\nC by hand" |> hand "fam" |> gives "C by hand" 2 [] |> expect "C by hand" [closed, ("fam.hom_img", image)] |> clean "C by hand";
val _ = T two |> proof |> label "\nC automatic" |> auto "fam" |> gives "C automatic" 1 [] |> expect "C automatic" [closed, ("fam.hom_img", undef)] |> clean "C automatic";
val _ = T ["hom_img"] |> proof |> label "\nC without the rule that closes it" |> hand "fam" |> gives "C without the rule that closes it" 1 [] |> expect "C without the rule that closes it" [("fam.hom_img", image)]
  |> x "note hom_ds [template]" |> hand "fam" |> gives "C with it" 1 [] |> expect "C with it" [closed] |> clean "C with it";

(*the warning where no rule is applied to any part*)
val _ = writeln "\nN   no rule applies";
fun N name rules a text n = T rules |> proof |> label ("\nN " ^ name) |> hand a |> gives ("N " ^ name) n text |> hand a |> gives ("N " ^ name ^ ", again") 0 text |> auto a |> gives ("N " ^ name ^ ", automatic") 0 [] |> clean ("N " ^ name);
val _ = N "one argument" two "gA" [none ^ "`grp A`"] 0;
val _ = N "two parts" two "gAB" [none_any ^ "`grp A & grp B`"] 0;
val _ = N "no rule at all" [] "gA" [none ^ "`grp A`"] 0;
(*parts without premises to which no rule applies are ignored where a rule applies to another part*)
val _ = N "one of two parts" ["hom_img"] "gAh" [] 1;
(*one part taken out by dest rules is one argument; printed is the fact*)
val _ = N "one part taken out" two "gall" [none ^ "`ALL x. grp (Gf x)`"] 0;
val _ = T two |> label "\nN the command" |> cmd "gA" |> gives "N the command" 0 [none ^ "`grp A`"] |> cmd "(saturated) gAB" |> gives "N the command, saturated" 0 [none_any ^ "`grp A & grp B`"] |> cmd "gA gAB" |> gives "N two facts" 0 [none ^ "`grp A`", none_any ^ "`grp A & grp B`"] |> clean "N the command";

(*two unifiers: no instance is made, by hand the warning; it counts as applied*)
val _ = writeln "\nS   several unifiers";
val _ = N "S several unifiers" ["sev"] "msc" [unif "sev" "M (%x. sc 0 (sc 1 x))"] 0;
val _ = N "S several unifiers at a constant" ["sev"] "mp" [unif "sev" "M p"] 0;
val _ = N "S in one part of two" ["sev"] "mpq" [unif "sev" "M p"] 0;

(*what is said is decided at each hand-over by hand from the fact and the rules of now*)
val _ = writeln "\nR   the fact handed over again";
val _ = T two |> proof |> label "\nR automatic, then by hand" |> auto "cond" |> gives "R automatic" 0 [] |> hand "cond" |> gives "R then by hand" 1 [] |> hand "cond" |> gives "R by hand again" 0 []
  |> auto "gA" |> hand "gA" |> gives "R nothing applies" 0 [none ^ "`grp A`"] |> auto "plain" |> gives "R plain" 1 [] |> hand "plain" |> gives "R plain by hand: hom_ds, which the automatic form passed over" 1 [] |> hand "plain" |> gives "R plain once more" 0 [] |> clean "R";
(*after a hand-over at a lower limit*)
val _ = T ["hom_img"] |> proof |> label "\nR the limit raised" |> x "note [[forward_app_limit = 0]]" |> hand "plain" |> says "R at the limit 0" [] |> x "note [[forward_app_limit = 100]]" |> hand "plain" |> says "R raised" [] |> clean "R the limit";
(*a rule more that does not fit*)
val _ = T ["hom_img"] |> proof |> label "\nR a rule that does not fit" |> hand "plain" |> says "R before" [] |> x "note sev [template]" |> hand "plain" |> says "R after" [] |> clean "R a rule that does not fit";

(*said only where the context is really visible*)
val _ = writeln "\nV   where nothing is said";
val _ = T two |> label "\nV a bundle" |> x "bundle bn = cond [apply_templates] gA [apply_templates]" |> says "V a bundle" [] |> silent |> proof |> x "include bn" |> gives "V included" 1 [] |> expect "V included" [("cond.hom_img", "0 < ?n1 ==> img {?n1} B g")] |> clean "V a bundle";
(*in the locale the fact has no premise; the applications that Isabelle makes at the other levels say nothing*)
val _ = T two |> label "\nV a locale" |> x "locale L = fixes n :: nat assumes pos: `0 < n` begin" |> x "lemma K [apply_templates]: `hom {n} B g` by (rule cond, rule pos)" |> says "V a lemma in a locale" [] |> x "end" |> x "context L begin" |> says "V the locale again" [] |> x "end" |> clean "V a locale";
(*below the fact handed over: silent, at what a chain rule hands on*)
val _ = T ["hom_img"] |> x "declare chn [template_chain]" |> proof |> label "\nV below the fact" |> hand "plain" |> gives "V a chain rule" 2 [] |> clean "V a chain rule";
(*at the dest limit its own warning, no error or warning on top*)
val _ = T two |> proof |> label "\nV the dest limit" |> x "note [[template_argument_dest_limit = 1]]" |> hand "deep"
  |> says "V the dest limit: one warning, its own" ["Failed to take the following template argument apart\n  `(ALL i:J. grp (Gf i)) & grp B`\nafter 1 dest step (template_argument_dest_limit = 1); no template rule is applied to it. It stopped at\n  `ALL i:J. grp (Gf i)`\nRaise template_argument_dest_limit if the fact is nested that deep; otherwise taking it apart does not end: remove a template dest rule with [template_argument_dest del]"]
  |> clean "V the dest limit";
(*a completion says nothing of the form by hand*)
val _ = T ["hom_img"] |> label "\nV a completion" |> cmd "plain" |> gives "V the command" 1 [] |> x "declare sev [template]" |> says "V a rule that does not fit" [] |> x "declare chn [template_chain]" |> gives "V a chain rule later" 1 [] |> clean "V a completion";
val _ = summary ();
