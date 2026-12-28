(* nm1: the names under a fact whose proposition a morphism changes (an interpretation, a locale below, the end of a block), while an instance or an argument
   below it arrives as it is: the sequence of names goes on where the command in the locale left it, as it does without that command. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts md :: `nat => nat => bool` rg :: `nat => bool` gr :: `nat => bool` ad :: `nat => nat` mu :: `nat => nat` W :: `nat => bool` X :: `nat => nat => bool` V :: `nat => bool` T :: `nat => bool` a :: nat b :: nat zz :: nat yy :: nat"
  |> x "axiomatization where ma: `md zz a` and mb: `md zz b` and tall: `T k` and tdom: `T k ==> rg zz` and dom: `md r m ==> rg r` and to_ad: `rg r ==> gr (ad r)` and to_mu: `rg r ==> gr (mu r)` and glaw: `gr g ==> W g` and lw: `md r m ==> X r m` and rl: `md r m ==> V r` and bk: `rg zz ==> md yy b`"
  |> x "locale zmod = fixes m :: nat assumes h: `md zz m`"
  |> x "locale zmod2 = fixes m n :: nat assumes h1: `md zz m` and h2: `md zz n`"
  |> finish;
fun scen name c = label ("\n" ^ name ^ "   " ^ (if c = "" then "(no command in the locale)" else c)) #> (if c = "" then I else x c);
val forms = ["", "template_instantiation (in zmod) h", "template_instantiation (in zmod) (saturated 9) h"];

(* 1: an argument below the fact arrives as it is *)
fun one c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template]" |> scen "1" c
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "note i.h [apply_templates]"
  |> expect ("1 first walk " ^ c) [("i.h.glaw", "W (ad zz)"), ("i.h.glaw'", undef)]
  |> x "note to_mu [template_chain]" |> x "note i.h [apply_templates]"
  |> expect ("1 second walk " ^ c) [("i.h.glaw", "W (ad zz)"), ("i.h.glaw'", "W (mu zz)"), ("i.h.glaw'1", undef)];
val _ = List.app (fn c => (one c; ())) forms;

(* 2: no argument arrives, but an instance made at the fact itself does (rl drops the parameter) *)
fun two c = begin "T" [base] |> x "declare rl [template]" |> scen "2" c
  |> x "declare dom [template_chain] bk [template_chain]"
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "note i.h [apply_templates]"
  |> expect ("2 " ^ c) [("i.h.rl", "V zz"), ("i.h.rl'", "V yy"), ("i.h.rl'1", undef)];
val _ = List.app (fn c => (two c; ())) forms;

(* 3: another fact with the proposition of the interpreted one, under its own name *)
fun three c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "3" c
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "note ma [apply_templates]"
  |> expect ("3 " ^ c) [("ma.lw", "X zz a")];
val _ = List.app (fn c => (three c; ())) forms;

(* 4: a block with a fixed variable, the theory and a later theory *)
fun four block =
  let val ta = begin "TA" [base] |> x "declare tdom [template_chain] to_ad [template_chain] glaw [template]"
        |> label ("\n4   " ^ (if block then "k in a block that fixes n" else "k on the theory"))
        |> (if block then x "context fixes n :: nat begin" #> x "lemma k: `T n` by (rule tall)" #> x "template_instantiation (saturated 9) k" #> x "end"
            else x "lemma k: `T n` by (rule tall)" #> x "template_instantiation (saturated 9) k")
        |> expect ("4 TA " ^ Bool.toString block) [("k", "T ?n"), ("k.glaw", "W (ad zz)"), ("k.glaw'", undef)] |> finish;
  in begin "TB" [ta] |> x "declare to_mu [template_chain]" |> x "template_instantiation (saturated 9) k"
    |> expect ("4 TB " ^ Bool.toString block) [("k.glaw", "W (ad zz)"), ("k.glaw'", "W (mu zz)"), ("k.glaw'1", undef)] end;
val _ = four false; val _ = four true;

(* 5: two interpretations in one proof; the argument goes by the first *)
fun five c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "5" c
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "interpret j: zmod b by standard (rule mb)"
  |> x "note j.h [apply_templates]" |> x "note i.h [apply_templates]" |> x "note to_mu [template_chain]" |> x "note j.h [apply_templates]"
  |> expect ("5 " ^ c) (if c = "" then [("j.h.glaw", "W (ad zz)"), ("j.h.glaw'", "W (mu zz)"), ("j.h.lw", "X zz b"), ("i.h.lw", "X zz a")]
       else [("i.h.glaw", "W (ad zz)"), ("i.h.glaw'", "W (mu zz)"), ("j.h.lw", "X zz b"), ("i.h.lw", "X zz a"), ("j.h.lw'", undef), ("i.h.lw'", undef)]);
val _ = List.app (fn c => (five c; ())) forms;

(* 6: two facts of the locale that become one proposition: one fact, under the name of the first *)
fun six c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "6" c
  |> x "notepad begin" |> x "interpret i: zmod2 a a by (rule zmod2.intro) (rule ma)+" |> x "note i.h2 [apply_templates]" |> x "note i.h1 [apply_templates]"
  |> x "note to_mu [template_chain]" |> x "note i.h1 [apply_templates]"
  |> expect ("6 " ^ c) (if c = "" then [("i.h2.glaw", "W (ad zz)"), ("i.h2.glaw'", "W (mu zz)"), ("i.h2.lw", "X zz a"), ("i.h2.lw'", undef), ("i.h1.glaw", undef), ("i.h1.lw", undef)]
       else [("i.h1.glaw", "W (ad zz)"), ("i.h1.glaw'", "W (mu zz)"), ("i.h2.glaw", undef), ("i.h1.lw", "X zz a"), ("i.h1.lw'", undef), ("i.h2.lw", "X zz a"), ("i.h2.lw'", undef)]);
val _ = List.app (fn c => (six c; ())) ["", "template_instantiation (in zmod2) h1 h2", "template_instantiation (in zmod2) (saturated 9) h1 h2"];
(* 7: a block that assumes h, then a lemma h of the same proposition on the theory: the theory's h.glaw has the premise *)
val _ = begin "T" [base] |> label "\n7" |> x "declare tdom [template_chain] to_ad [template_chain] glaw [template]"
  |> x "context fixes n :: nat assumes h: `T n` begin" |> x "template_instantiation (saturated 9) h" |> x "end"
  |> x "lemma h: `T n` by (rule tall)" |> x "template_instantiation (saturated 9) h"
  |> expect "7" [("h.glaw", "T ?n ==> W (ad zz)"), ("h.glaw'", "W (ad zz)"), ("h.glaw'1", undef)];
(* 8: below a sublocale, by the command there and in a proof there *)
fun eight c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "8" c
  |> x "locale M = fixes k :: nat assumes k: `T k`" |> x "sublocale M < s: zmod a by standard (rule ma)"
  |> x "context M begin" |> x "lemma True" |> x "proof -" |> x "note s.h [apply_templates]" |> x "note to_mu [template_chain]" |> x "note s.h [apply_templates]"
  |> expect ("8 proof " ^ c) [("s.h.glaw", "W (ad zz)"), ("s.h.glaw'", "W (mu zz)"), ("s.h.lw", "X zz a"), ("s.h.lw'", undef)];
fun eight' c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "8'" c
  |> x "locale M = fixes k :: nat assumes k: `T k`" |> x "sublocale M < s: zmod a by standard (rule ma)"
  |> x "template_instantiation (in M) (saturated 9) s.h" |> x "declare to_mu [template_chain]" |> x "template_instantiation (in M) (saturated 9) s.h"
  |> x "context M begin" |> expect ("8' command " ^ c) [("s.h.glaw", "W (ad zz)"), ("s.h.glaw'", "W (mu zz)"), ("s.h.lw", "X zz a"), ("s.h.lw'", undef)]
  |> x "end" |> x "notepad begin" |> x "fix k" |> x "assume k: `T k`" |> x "interpret q: M k by standard (rule k)"
  |> x "note glaw [template]" |> x "note bk [template_chain]" |> x "note q.s.h [apply_templates]"
  |> expect ("8' in a proof " ^ c) [("q.s.h.glaw", "W (ad zz)"), ("q.s.h.glaw'", "W (mu zz)"), ("q.s.h.glaw'1", "W (ad yy)"), ("q.s.h.glaw'2", "W (mu yy)"), ("q.s.h.lw", "X zz a"), ("q.s.h.lw'", "X yy b")];
val _ = List.app (fn c => (eight c; eight' c; ())) forms;
(* 9: another fact of the proof with the proposition of the interpreted one, after the walk of that one *)
fun nine c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "9" c
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "note i.h [apply_templates]" |> x "note to_mu [template_chain]" |> x "note ma [apply_templates]"
  |> expect ("9 " ^ c) [("i.h.glaw", "W (ad zz)"), ("i.h.glaw'", "W (mu zz)"), ("ma.glaw", undef), ("i.h.lw", "X zz a"), ("ma.lw", undef)];
val _ = List.app (fn c => (nine c; ())) forms;
val _ = begin "T" [base] |> label "\n10 rewrites" |> x "declare dom [template_chain] to_ad [template_chain] glaw [template]" |> x "consts f :: `nat => nat`" |> x "axiomatization where fa: `f a = b`"
  |> x "template_instantiation (in zmod) h" |> x "notepad begin" |> x "interpret i: zmod `f a` rewrites `f a = b` by (simp_all add: fa zmod_def mb)"
  |> x "note i.h [apply_templates]" |> x "note to_mu [template_chain]" |> x "note i.h [apply_templates]"
  |> expect "10" [("i.h", "md zz b"), ("i.h.glaw", "W (ad zz)"), ("i.h.glaw'", "W (mu zz)")];
(* 11: an optional prefix *)
fun eleven c = begin "T" [base] |> x "declare dom [template_chain] to_ad [template_chain] glaw [template] lw [template]" |> scen "11" c
  |> x "notepad begin" |> x "interpret i?: zmod a by standard (rule ma)" |> x "note h [apply_templates]" |> x "note to_mu [template_chain]" |> x "note h [apply_templates]"
  |> expect ("11 " ^ c) [("h.glaw", "W (ad zz)"), ("h.glaw'", "W (mu zz)"), ("h.lw", "X zz a"), ("h.lw'", undef)];
val _ = List.app (fn c => (eleven c; ())) forms;
(* 12: the second theorem of a fact *)
val _ = begin "T" [base] |> label "\n12" |> x "declare dom [template_chain] to_ad [template_chain] glaw [template]" |> x "template_instantiation (in zmod2) h2" |> x "context zmod2 begin" |> x "lemmas g = h1 h2" |> x "end"
  |> x "template_instantiation (in zmod2) g(2)" |> x "notepad begin" |> x "interpret i: zmod2 a b by (rule zmod2.intro, rule ma, rule mb)" |> x "note i.g(2) [apply_templates]" |> x "note to_mu [template_chain]" |> x "note i.g(2) [apply_templates]"
  |> expect "12" [("i.h2.glaw", "W (ad zz)"), ("i.h2.glaw'", "W (mu zz)"), ("i.g_2.glaw", undef)];
(* 13: an argument arrives as it is, and an instance at it has the parameter: the rule counts as met there, so the instance is not made again *)
fun thirteen c = begin "T" [base] |> x "axiomatization sc :: `nat => nat` where tosc: `rg r ==> rg (sc r)` and xall: `X r m`" |> x "declare dom [template_chain]"
  |> x "lemma (in zmod) pl [template]: `rg r ==> X r m` by (rule xall)" |> scen "13" c
  |> x "notepad begin" |> x "interpret i: zmod a by standard (rule ma)" |> x "note i.h [apply_templates]" |> x "note tosc [template_chain]" |> x "note i.h [apply_templates]"
  |> expect ("13 " ^ c) [("i.h.pl", "X zz a"), ("i.h.pl'", "X (sc zz) a"), ("i.h.pl'1", undef)];
val _ = List.app (fn c => (thirteen c; ())) forms;
val _ = clean "all" (state_of base);
val _ = summary ();

