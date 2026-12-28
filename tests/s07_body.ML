(* s07: facts handed over together: a law is named after the fact itself, not after one from which a chain rule leads to it *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts fh :: `nat => bool` gh :: `nat => bool` mh :: `nat => bool` L :: `nat => bool` red :: nat"
  |> x "axiomatization where f2g: `fh x ==> gh x` and g2m: `gh x ==> mh x` and closed: `mh x ==> L x` and ff: `fh red` and fg: `gh red` and fm: `mh red`" |> finish;
val it = "template_instantiation ";
(*in every order in which the facts are listed, the law declared before or after the command, with and without `!`*)
fun all title chain =
  let
    val g2m = dec "g2m" chain; val law = dec "closed" "template";
    fun row (name, texts) = begin "T1" [base] |> label ("\n" ^ title ^ ", " ^ name) |> fold quiet texts
      |> expect (title ^ ", " ^ name) [("fm.closed", "L red"), ("fg.closed", undef)];
  in List.app (ignore o row)
    [("fg fm", [g2m, law, it ^ "fg fm"]), ("fm fg", [g2m, law, it ^ "fm fg"]),
     ("fg fm, the law late", [g2m, it ^ "fg fm", law]), ("fm fg, the law late", [g2m, it ^ "fm fg", law]),
     ("fg fm, all late", [it ^ "fg fm", g2m, law]), ("fm fg, all late", [it ^ "fm fg", g2m, law])] end;
val _ = all "with !" "template_chain!"; val _ = all "without !" "template_chain";
(*three facts along the chain, the six orders: each law at the fact itself*)
val _ = List.app (fn p => ignore (begin "T1" [base] |> fold quiet [dec "f2g" "template_chain!", dec "g2m" "template_chain!", dec "closed" "template", it ^ space_implode " " p]
  |> label ("\nthree facts, " ^ space_implode " " p) |> expect ("three facts " ^ space_implode " " p) [("fm.closed", "L red"), ("fg.closed", undef), ("ff.closed", undef)])) (perms ["ff", "fg", "fm"]);
(*in a proof, a batch handed over by a hook*)
val _ = List.app (fn p =>
  let
    val st = begin "T1" [base] |> fold quiet [dec "g2m" "template_chain!", dec "closed" "template", "lemma True", "proof -"];
    val ctxt = Toplevel.context_of st;
    val ctxt' = Context.proof_map (Walk.together (fold (fn n => Tpl.hand Walk.Automatic NONE (Proof_Context.get_thm ctxt n)) p)) ctxt;
    fun rd n = (case try (Proof_Context.get_thms ctxt') n of SOME ths => commas (map (show ctxt') ths) | NONE => undef);
  in writeln ("   a batch in a proof, " ^ space_implode " " p ^ ": fm.closed " ^ rd "fm.closed" ^ ", fg.closed " ^ rd "fg.closed"); verdict ("a batch in a proof, " ^ space_implode " " p) (rd "fm.closed" = "L red" andalso rd "fg.closed" = undef) end)
  (perms ["fg", "fm"]);
val _ = summary ();
