(* dz1: where the loop detection is asked and where not: a rule with `!` in the default form and in a proof, a rule that ends by its list, the saturated form,
   a rule whose next instance was given before, and the step of another package below a fact handed over with its first layer only. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
val g_gen = ("G ?x", "G (Suc ?x)");
fun g_loop fact start next = loop_text fact [(start, [("up", next)], g_gen)];
val lib = begin "Lib" [probe]
  |> x "consts G :: `nat => bool` W :: `nat => bool` R :: `nat => nat => bool` Q2 :: `nat => nat => bool` gg :: `nat => nat` u :: nat v :: nat H :: `nat => nat => bool`"
  |> axioms ["g0: `G 0`", "up: `G x ==> G (Suc x)`", "law: `G x ==> W x`", "r0: `R u v`", "gg_gg [simp]: `gg (gg x) = x`", "ng: `R a b ==> R (gg b) (gg a)`", "r_law: `R a b ==> Q2 a b`",
       "ha: `H 0 0`", "hc: `H (Suc 0) 7`", "col: `H x y ==> H (Suc x) 0`"]
  |> limit 20 |> finish;
fun T () = begin "T" [lib]; val law = x "declare law [template]"; val up = x "declare up [template_chain]"; val up' = x "declare up [template_chain!]";
val loop0 = g_loop "G 0" "G 0" "G (Suc 0)";
val pf = x "lemma True" #> x "proof -" #> zero;

val _ = writeln "\nZ1  a rule with ! that fits its own instance again: the default form, then a proof";
val z1 = T () |> law |> up' |> zero |> cmd "g0" |> clean "Z1" |> gives "Z1 the command, with !" 4 []
  |> equal "Z1 the propositions" props_of "G (Suc (Suc 0)), G (Suc 0), W (Suc 0), W 0";
val _ = z1 |> pf |> x "note g0 [apply_templates]"
  |> gives "Z1' then a proof: the law at what the command recorded as handed on, and the round stopped there" 1 [g_loop "G 0" "G (Suc 0)" "G (Suc (Suc 0))"];
val _ = T () |> law |> up' |> pf |> x "note g0 [apply_templates]" |> gives "Z1'' in a proof alone, with !" 3 [loop0];
val _ = T () |> law |> up |> pf |> x "note g0 [apply_templates]" |> gives "Z1''' in a proof alone, without !" 3 [loop0];

val _ = writeln "\nZ2  a rule with ! that ends by its list (simplified, gg (gg x) = x): the default form";
fun sym st = st |> x "declare ng [template_chain! [simplified]] r_law [template]" |> zero;
val _ = T () |> sym |> cmd "r0" |> clean "Z2" |> equal "Z2 the propositions, as the rules gave them" props_of "Q2 (gg v) (gg u), Q2 u v, R (gg (gg u)) (gg (gg v)), R (gg v) (gg u)" |> gives "Z2 the command" 4 [];
val _ = T () |> sym |> pf |> x "note r0 [apply_templates]" |> said "Z2' under the limit (the accepted shape): one loop said" ["stopped a loop of rules after one round"] |> made "Z2' under the limit" 3;

(*the saturated form cuts the round: after the default form with "!" one place later than where it is written first; after a walk in
  the header of a block as where it is written first, since a walk under the limit writes no lasting record*)
val _ = writeln "\nZ3  the default form, then the saturated one; a header's walk, then the saturated command";
val _ = T () |> law |> up' |> cmd "g0" |> zero |> cmd "(saturated 20) g0" |> clean "Z3" |> gives "Z3 after the default form: the round after its own is cut" 1 [g_loop "G 0" "G (Suc 0)" "G (Suc (Suc 0))"];
val _ = T () |> law |> up' |> zero |> cmd "(saturated 20) g0" |> clean "Z3'" |> gives "Z3' written first: one round" 3 [loop0];
val z3 = T () |> law |> up |> zero |> x "context fixes n :: nat assumes h [apply_templates]: `G n` begin"
  |> gives "Z3'' the header's walk, under the limit" 3 [g_loop "G n" "G n" "G (Suc n)"];
val _ = z3 |> zero |> cmd "(saturated 20) h" |> clean "Z3''" |> gives "Z3'' then the saturated command in the block: one round" 3 [g_loop "G n" "G n" "G (Suc n)"];
val _ = z3 |> zero |> cmd "h" |> clean "Z3'''" |> gives "Z3''' then the default form in the block: its first layer" 2 [];

val _ = writeln "\nZ4  a rule on the chain whose next instance was given before";
val z4 = T () |> x "declare col [template_chain]" |> pf |> x "note hc [apply_templates]"
  |> gives "Z4 H (Suc 0) 7" 1 [loop_text "H (Suc 0) 7" [("H (Suc 0) 7", [("col", "H (Suc (Suc 0)) 0")], ("H ?x ?y", "H (Suc ?x) 0"))]]
  |> x "note ha [apply_templates]" |> gives "Z4' then H 0 0: its instance; nothing is said, since nothing more would be made" 1 [];

val _ = writeln "\nZ5  a step of another package that goes round inside itself, on a theory (a walk of one layer)";
structure Cpt4 =
struct
val put = Unsynchronized.ref 0;
fun node rule fact : Forward_Walk.node =
 {kind = "concept4", fact = fact, form = NONE, data = NONE, one = fn _ => fn _ => fn _ => NONE,
  taken = fn th => fn _ => fn _ => SOME {all = NONE, step = fn w => fn context =>
    let
      val key = ("cpt4", 0);
      fun go th chain =
        (case try (fn () => th RS rule) () of
          NONE => ()
        | SOME inst =>
            if Template_Rules.loop_at w (Context.proof_of context) (Template_Rules.curve_bound w) chain key then ()
            else if Template_Rules.count w + 1 > Template_Rules.limit w then Template_Rules.left w
            else
             (put := ! put + 1; Template_Rules.add w 1;
              go inst (chain |> Template_Rules.extend w
                {key = key, label = {text = K "up", withheld = true}, rule = rule, moves = [], prop = Thm.prop_of inst})));
    in go th (Template_Rules.chain w ([], th)); context end}};
end;
val _ =
  let
    val st = T (); val thy = Toplevel.theory_of st;
    val rule = Global_Theory.get_thm thy "up"; val fact = Global_Theory.get_thm thy "g0";
    val _ = (Tpl.reset (); Cpt4.put := 0);
    val _ = Context.theory_map (Template_Rules.hand_over (Cpt4.node rule fact)) thy;
  in
    writeln ("      put: " ^ nat (! Cpt4.put));
    st |> check "Z5 one round, as under the limit" (fn _ => ! Cpt4.put = 1)
    |> says "Z5 the loop is said" [loop0]
  end;
val _ = summary ();
