(*  Title:      tests/ix_scen.ML

Scenarios of the completion, drawn from a fixed seed: facts, template rules, chain rules and dest rules in random order on a theory,
in blocks of a concept, and on theories that merge two others.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/rs_pre.ML");
val _ = Block.content := [("K", [Element.Assumes [((Binding.name "ax", []), [("A a", [])])]])];

val scen = begin "Scen" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` D :: `nat => bool` E :: `nat => bool` F :: `nat => bool` R :: `nat => nat => bool` s :: `nat => nat` a :: nat b :: nat"
  |> axioms ["f1: `A a`", "f2: `A b & B a`", "f3: `ALL x. C x`", "f4: `D a`", "f5: `E b`", "f6: `F a & D b`", "f7: `B b`",
    "r1: `A x ==> R 1 x`", "r2: `B x ==> R 2 x`", "r3: `C x ==> R 3 x`", "r4: `A (s x) ==> R 4 x`", "r5: `C (s (s x)) ==> R 5 x`", "r6: `C x ==> A x ==> R 6 x`", "r7: `F a ==> R 7 a`",
    "c1: `A x ==> B x`", "c2: `B x ==> C (s x)`", "c3: `C x ==> A x`", "c4: `F x ==> A x`",
    "d1: `D x ==> A x`", "d2: `E x ==> B x & C x`", "d3: `F x ==> C x`"]
  |> clean "the constants" |> finish;

(*numbers from a seed*)
val seed = Unsynchronized.ref 1;
fun next n = (seed := (! seed * 1103515245 + 12345) mod 2147483648; (! seed div 65536) mod n);
fun pick xs = nth xs (next (length xs));

val facts = map (fn i => "f" ^ nat i) (1 upto 7);
val rules = map (fn i => "r" ^ nat i) (1 upto 7) @ ["r1[of a]", "r3[of `s a`]"];
val chains = ["c1", "c2", "c3", "c4"];
val dests = ["d1", "d2", "d3"];
fun operation () =
  (case next 20 of
    0 => "template_instantiation " ^ pick facts ^ " " ^ pick facts
  | 1 => "template_instantiation " ^ pick facts
  | 2 => "template_instantiation " ^ pick facts
  | 3 => "template_instantiation (saturated " ^ nat (1 + next 12) ^ ") " ^ pick facts
  | 4 => "template_instantiation (saturated " ^ nat (1 + next 12) ^ ") " ^ pick facts
  | 5 => "template_instantiation (saturated " ^ nat (1 + next 12) ^ ") " ^ pick facts
  | 6 => dec (pick rules) "template del"
  | 7 => dec (pick chains) "template_chain"
  | 8 => dec (pick chains) "template_chain"
  | 9 => dec (pick dests) "template_argument_dest"
  | 10 => dec (pick dests) "template_argument_dest"
  | 11 => dec (pick dests) "template_argument_dest del"
  | 12 => "declare [[template_argument_dest_limit = " ^ nat (pick [1, 2, 100]) ^ "]]"
  | 13 => "concept_block K begin lemma k" ^ nat (next 3) ^ ": `" ^ pick ["D b", "A b & B a", "E a"] ^ "` sorry template_instantiation " ^
      pick ["", "(saturated 6) "] ^ "ax end"
  | 14 => dec (pick rules) "template [simp]"
  | _ => dec (pick rules) "template");
fun operations n = map (fn _ => operation ()) (1 upto n);

(*one operation, silent; the error if it fails*)
fun operate text st = (Said.log := []; Tpl.reset (); try_exec (bq text) st);
(*what an operation has left: the instances with their names, the propositions given, what was said*)
fun outcome (err, st) =
  let val r = (the_default "" err, bound st, given_of st, rev (! Said.log), ! Tpl.made) in (r, st) end;
