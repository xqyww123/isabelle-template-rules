(* dz3: what is at distance 0 from a node, by the record: where the node is left at the limit, and in its estimate. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/ld_pre.ML");
val _ = writeln "BODY";
fun again n = x ("note h [apply_templates (limit " ^ nat n ^ ")]");
fun start lib = begin "T" [lib] |> x "notepad begin" |> x "note h [apply_templates]" |> clean "the start";
val stop = single o limit_text "F 0";

(*an instance at `U big x` counts 4, any other 1*)
val big = space_implode " + " (replicate 100 "x");
fun lib specs = begin "Lib" [probe]
  |> x "consts F :: `nat => bool` U :: `nat => nat => bool` M :: `nat => bool` Z :: `nat => bool` N :: `nat => bool` L1 :: `nat => nat => bool` L2 :: `nat => bool` L3 :: `nat => bool`"
  |> axioms (["h: `F 0`", "fu [template_chain]: `F x ==> U (" ^ big ^ ") x`", "uz [template_chain!]: `U y x ==> Z x`",
      "lu: `U y x ==> L1 y x`", "lz: `Z x ==> L2 x`", "ln: `N x ==> L3 x`"] @ specs) |> finish;

val _ = writeln "\nL1  U is left with work; Z, at distance 0 from it, is reached on a second way too, where its law fits";
val _ = start (lib ["fm [template_chain]: `F x ==> M x`", "mz [template_chain]: `M x ==> Z x`"])
  |> x "note lu [template] lz [template]" |> zero |> again 9 |> gives "L1" 1 (stop 9) |> expect "L1" [("h.lz", "L2 0")];
val _ = writeln "\nL2  U is left with work; N, of the next level behind Z, is taken up";
val _ = start (lib ["zn [template_chain]: `Z x ==> N x`"])
  |> x "note lu [template] ln [template]" |> zero |> again 9 |> gives "L2" 1 (stop 9) |> expect "L2" [("h.ln", "L3 0")];

val _ = writeln "\nL3  20 diamonds of rules with ! behind a node that is left: each node is gone through once";
fun p a i = a ^ nat i;
val diamonds = begin "Lib" [probe]
  |> x ("consts F :: `nat => bool` W :: `nat => bool` " ^
      implode_space (maps (fn i => map (fn a => p a i ^ " :: `nat => bool`") ["U", "A", "B"]) (0 upto 20)))
  |> axioms (["h: `F 0`", "fu [template_chain]: `F x ==> U0 x`", "late: `U20 x ==> W x`"] @
      maps (fn i => map (fn (a, b) => a ^ b ^ " [template_chain!]: `" ^ a ^ " x ==> " ^ b ^ " x`")
        [(p "U" i, p "A" i), (p "U" i, p "B" i), (p "A" i, p "U" (i + 1)), (p "B" i, p "U" (i + 1))]) (0 upto 19)) |> finish;
val _ = start diamonds |> x "note late [template]" |> zero
  |> (fn st => let val (t, st') = Timing.timing (again 1) st
       in verdict "L3 below 1 s (2^20 ways otherwise)" (#cpu t < Time.fromSeconds 1); st' end) |> gives "L3" 0 (stop 1);

val _ = writeln "\nD1  a node that is dropped, with work at distance 0 from it, at a full count: the work is left and the stop said";
val _ = begin "Lib" [probe] |> x "consts F :: `nat => bool` U :: `nat => bool` V :: `nat => bool` Z :: `nat => bool` L2 :: `nat => bool`"
  |> axioms ["h: `F 0`", "fu [template_chain]: `F x ==> U x & V x`", "uz [template_chain!]: `U x ==> Z x`", "lz: `Z x ==> L2 x`"] |> finish
  |> start |> x "note lz [template]" |> x "note [[template_argument_dest_limit = 0]]" |> zero |> again 2
  |> (fn st => (verdict "D1 what is said" (length (! Walk_Log.warnings) = 2); st)) |> made "D1 nothing beyond the limit" 0 |> again 3
  |> made "D1 with room it is made" 1;
val _ = summary ();
