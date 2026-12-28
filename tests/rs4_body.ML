(* rs4: what the form by hand says, word for word, and that the automatic form is silent: the error for a part with a premise that no rule closes (E, C), the
   warning where no rule applies (N), several unifiers (S), a fact handed over again (R), where nothing is said (V) *)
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
val err = "Conditional template instantiation is not allowed. Your template argument";
val cond = "`0 < ?n ==> hom {?n} B g`"; val cond2 = "`[| ?x : J; q ?x |] ==> hom (Gf ?x) A (ff ?x)`";
val one = err ^ "\n  " ^ cond ^ "\ncontains a premise that cannot be discharged.";
val several = err ^ "\n  " ^ cond2 ^ "\ncontains premises that cannot be discharged.";
val none = "No template rule applies to the template argument\n  ";
val none_any = "No template rule applies to any part of the template argument\n  ";
fun unif rule arg = "Failed to apply template rule `" ^ rule ^ "` to the following template argument\n  `" ^ arg ^ "`\nbecause the argument and the trigger premise of the rule have multiple unifiers";
fun T rules = begin "T" [st0] |> fold (fn r => x ("declare " ^ r ^ " [template]")) rules |> silent;
fun proof st = x "lemma True proof -" st;
fun hand a = x ("note " ^ a ^ " [apply_templates]");
fun auto a = x ("note " ^ a ^ " [apply_templates?]");
val two = ["hom_img", "hom_ds"];

(*the error, in its forms; the automatic form at the same fact: nothing; nothing of the command is left*)
val _ = writeln "\nE   a part with a premise that no rule closes";
fun E name rules a text n = T rules |> proof |> label ("\nE " ^ name)
  |> errs ("E " ^ name) text ("note " ^ a ^ " [apply_templates]") |> says ("E " ^ name ^ ": nothing else is said") []
  |> errs ("E " ^ name ^ ", using") text ("have True using " ^ a ^ " [apply_templates]")
  |> errs ("E " ^ name ^ ", behind a fact that passes") text ("note plain [apply_templates] " ^ a ^ " [apply_templates]") |> says ("E " ^ name ^ ": nothing is said of the first") []
  |> check ("E " ^ name ^ ": no instance is left") (fn st => reads st "plain.hom_img" = undef andalso reads st (a ^ ".hom_img") = undef)
  |> silent |> auto a |> gives ("E " ^ name ^ ", automatic") n [] |> clean ("E " ^ name);
val _ = E "one premise" ["hom_img"] "cond" one 0;
val _ = E "several premises" two "cond2" several 0;
(*the variables have the name that the dest rule spec gives*)
val _ = E "several arguments" two "both" (err ^ "s\n  `0 < ?x ==> hom {?x} B g`\n  " ^ cond2 ^ "\ncontain premises that cannot be discharged.") 0;
(*only the refused part is listed; with ? the fact is stored and the image is made*)
val _ = E "one part of two" ["hom_img"] "part" (err ^ "\n  `?x : J ==> q ?x`\ncontains a premise that cannot be discharged.") 1;
(*no rule at all*)
val _ = T [] |> proof |> label "\nE no rule at all" |> errs "E no rule at all" one "note cond [apply_templates]" |> auto "cond" |> gives "E no rule at all, automatic" 0 [] |> clean "E no rule at all";
(*a variable as conclusion: no error of its own, since such a theorem always has a premise; then an argument one of whose premises is its own conclusion*)
val _ = T two |> proof |> label "\nE a variable as conclusion" |> errs "E a variable as conclusion" (err ^ "\n  `False ==> ?P`\ncontains a premise that cannot be discharged.") "note fals [apply_templates]" |> auto "fals" |> gives "E a variable as conclusion, automatic" 0 [] |> clean "E R2";
val _ = T ["chn"] |> proof |> label "\nE its own conclusion" |> errs "E its own conclusion" (err ^ "\n  `grp A ==> grp A`\ncontains a premise that cannot be discharged.") "note own [apply_templates]";
(*the command is by hand, in both its forms*)
val _ = T two |> label "\nE the command" |> errs "E the command" one "template_instantiation cond" |> errs "E the command, saturated" one "template_instantiation (saturated) cond"
  |> errs "E the command, behind a fact that passes" several "template_instantiation plain cond2" |> check "E the command: nothing is left" (fn st => reads st "plain.hom_img" = undef) |> says "E the command: nothing is said" [];

(*a part that makes an instance at one rule and is not closed at another is no error*)
val _ = writeln "\nC   closed at one rule and not at another";
val _ = List.app (fn (form, f) => ignore (T two |> proof |> label ("\nC " ^ form) |> f "fam" |> gives ("C " ^ form) 1 [] |> expect ("C " ^ form) [("fam.hom_ds", "hom (DS J Gf) B (ds J ff)"), ("fam.hom_img", undef)] |> clean ("C " ^ form))) [("by hand", hand), ("automatic", auto)];
val _ = T ["hom_img"] |> proof |> label "\nC without the rule that closes it" |> errs "C without the rule that closes it" (err ^ "\n  `?x : J ==> hom (Gf ?x) B (ff ?x)`\ncontains a premise that cannot be discharged.") "note fam [apply_templates]"
  (*another template rule can remove the error*)
  |> x "note hom_ds [template]" |> hand "fam" |> gives "C with it" 1 [] |> clean "C with it";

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
val _ = T two |> proof |> label "\nR automatic, then by hand" |> auto "cond" |> gives "R automatic" 0 [] |> errs "R then by hand" one "note cond [apply_templates]" |> errs "R by hand again" one "note cond [apply_templates]"
  |> auto "gA" |> hand "gA" |> gives "R nothing applies" 0 [none ^ "`grp A`"] |> auto "plain" |> gives "R plain" 1 [] |> hand "plain" |> gives "R plain by hand: hom_ds, which the automatic form passed over" 1 [] |> hand "plain" |> gives "R plain once more" 0 [] |> clean "R";
(*after a hand-over at a lower limit*)
val _ = T ["hom_img"] |> proof |> label "\nR the limit raised" |> x "note [[forward_app_limit = 0]]" |> hand "plain" |> says "R at the limit 0" [] |> x "note [[forward_app_limit = 100]]" |> hand "plain" |> says "R raised" [] |> clean "R the limit";
(*a rule more that does not fit*)
val _ = T ["hom_img"] |> proof |> label "\nR a rule that does not fit" |> hand "plain" |> says "R before" [] |> x "note sev [template]" |> hand "plain" |> says "R after" [] |> clean "R a rule that does not fit";

(*said only where the context is really visible*)
val _ = writeln "\nV   where nothing is said";
val _ = T two |> label "\nV a bundle" |> x "bundle bn = cond [apply_templates] gA [apply_templates]" |> says "V a bundle" [] |> proof |> x "include bn" |> gives "V included" 0 [] |> clean "V a bundle";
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
