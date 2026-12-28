(* w1: the walk and its record in a proof: the cases of scen.ML.  Beside each: how many instances are made, how often something is said. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
val _ = writeln "BODY";
val stated = Unsynchronized.ref (
 [(*the instances at the limits 100, 64, 32, 16 and 0; the stop is said*)
  ("I1 limit 100", (97, 0)), ("I1 limit 64", (85, 1)), ("I1 limit 32", (44, 1)), ("I1 limit 16", (18, 1)), ("I1 limit 0", (8, 1)),
  (*a stop is said once for a limit and not again at the next hand-over; the fact again at a
    higher limit passes the nodes opened before and takes the others: 97 - 44*)
  ("I2 R0 p handed over at 32", (44, 1)), ("I2 the same again", (0, 0)), ("I2 again at the limit 100", (53, 0)), ("I2 and again", (0, 0)),
  (*a law declared at the deepest level of 97 instances costs 1 instantiation*)
  ("I3 R0 p handed over", (97, 0)), ("I3 a law of ED declared, R0 p again", (1, 0)), ("I3 and again", (0, 0)),
  (*an automatic application passes a tagged theorem over*)
  ("I4 R0 p handed over", (7, 0)), ("I4 a.to_a (a tagged instance) handed over with apply_templates?", (0, 0)),
  (*where the dest limit is reached the warning is given and the argument is dropped; nothing is recorded of it, so that the fact
    handed over again tries it again*)
  ("I5 R0 p handed over", (3, 1)), ("I5 the same again (the table still at fault)", (0, 1)),
  ("I5 again, the table mended", (4, 0)), ("I5 and again", (0, 0)),
  (*a rule whose instance failed in a hook is not recorded and is tried again*)
  ("I6 R0 p handed over", (4, 3)), ("I6 the same again (the hook still fails)", (0, 3)),
  ("I6 again, the hook mended", (3, 0)), ("I6 and again", (0, 0)),
  (*a step begun is completed (3 + 3 at the limit 5, EA p left); A p handed over itself goes on;
    a law of the fact itself, declared after the fact's count has reached the limit, is made*)
  ("I7 R0 p handed over", (6, 1)), ("I7 A p handed over", (1, 0)),
  ("I7 a law of R0 declared, the limit now 7, R0 p again", (1, 0)),
  (*opened with apply_templates? and then applied with apply_templates, for the instantiations that the automatic form
    passed over; what is handed on is applied automatically, so the law of cg is not made*)
  ("I8 w handed over with apply_templates?", (0, 0)), ("I8 w with apply_templates? again", (0, 0)),
  ("I8 w handed over with apply_templates", (6, 0)), ("I8 w with apply_templates again", (0, 0)),
  ("I8 w with apply_templates? after it", (0, 0)),
  (*what the second package handed on in earlier walks is taken up as the record has it*)
  ("S1 h handed to the second package", (2, 0)), ("S1 h again, nothing declared", (0, 0)),
  ("S1 a law of A declared, h again", (1, 0)), ("S1 h again", (0, 0)),
  (*the second package refuses work for the count: the stop is said*)
  ("S2 limit 3, h handed to the second package", (0, 1)), ("S2 limit 3, h again", (0, 0)),
  ("S2 limit 100, h again", (4, 0)), ("S2 limit 100, h again", (0, 0)),
  (*facts handed over together begin one walk*)
  ("S3 the table written in the step; every fact to the second package, then every fact to the templates", (1, 0)),
  ("S3 the table written at the end of the walk (at_end); the same hand-overs", (1, 0)),
  ("S3 the table written by a node of a second kind, handed over between the two halves", (1, 0)),
  ("S3 the same, the second package alone takes the facts (no half of the templates)", (1, 0)),
  ("S3 the table written at the end of the walk; the second package alone takes the facts", (1, 0)),
  (*with the hook the two instances are one proposition, made once*)
  ("S4 no post-processing hook", (2, 0)), ("S4 a post-processing hook that rewrites wr ?f to ?f", (1, 0)),
  ("S5 h handed to the second package", (2, 0)),
  ("S5 then k: A p, stated by the user, handed to the templates (apply_templates?)", (0, 0)),
  (*a node without an estimate: its step is called in each walk that reaches it and answers from its own record*)
  ("T1 the step says nothing of itself, hand-over 1", (2, 0)), ("T1 the step says nothing of itself, hand-over 2", (0, 0)),
  ("T1 the step says nothing of itself, hand-over 3", (0, 0)),
  ("T2 the law declared first, then h handed to the second package", (4, 0)),
  ("T2 h first, then the law; the two recorded arguments handed over again together", (4, 0)),
  ("T2 h first, then the law; the two recorded arguments handed over again one after the other", (4, 0)),
  (*a fact that is finished at its limit says nothing after the declaration of a rule about an unrelated predicate*)
  ("U1 first", (7, 0)), ("U1 again", (0, 0)), ("U1 a rule about W declared, again", (0, 0)), ("U1 the limit 1000, again", (0, 0)),
  (*an argument whose width is at the limit gets nothing from a rule declared later, until the limit is
    raised; the stop is said where a node is left with work, once for a limit*)
  ("U2 first", (7, 0)), ("U2 again", (0, 0)), ("U2 a law of A declared, again at 7", (0, 1)), ("U2 again at 7", (0, 0)), ("U2 at the limit 8", (1, 0)),
  (*nor is it said again at a lower limit*)
  ("U2b first", (7, 0)), ("U2b a law of A declared, again at 7", (0, 1)), ("U2b at the limit 5", (0, 0)),
  ("U2b at the limit 7 again", (0, 0)), ("U2b at the limit 5 again", (0, 0)), ("U2b at the limit 7 a third time", (0, 0)),
  (*the first layer is always whole*)
  ("FL first", (7, 0)), ("FL a law of R0 declared, again at 7", (1, 0)), ("FL again at 7", (0, 0)),
  ("FL a law of A declared, again at 7", (0, 1)), ("FL again at 7 after it", (0, 0)),
  (*each fact handed over has its own count and goes through the nodes it reaches itself; both
    orders of the batch give the same instances and nothing is said*)
  ("B7 big first in the batch: big handed over alone", (5, 1)), ("B7 big first in the batch: the batch", (4, 0)),
  ("B7 big first in the batch: small handed over alone after it", (0, 0)),
  ("B7 small first in the batch: big handed over alone", (5, 1)), ("B7 small first in the batch: the batch", (4, 0)),
  ("B7 small first in the batch: small handed over alone after it", (0, 0)),
  ("B7b big first in the batch: the batch", (9, 0)), ("B7b big first in the batch: small handed over alone after it", (0, 0)),
  ("B7b small first in the batch: the batch", (9, 0)), ("B7b small first in the batch: small handed over alone after it", (0, 0)),
  (*a step that says again that it holds work which it refused in an earlier walk: the stop is said once*)
  ("Z4 the step is silent about work it holds: limit 3, h handed over", (0, 1)), ("Z4 the step is silent about work it holds: limit 3, h again", (0, 0)),
  ("Z4 the step says left again for work it holds: limit 3, h handed over", (0, 1)), ("Z4 the step says left again for work it holds: limit 3, h again", (0, 0)),
  ("Z4 the step says left again for work it holds: a law of A declared, limit 3, h again", (0, 0)),
  ("Z4 the step says left again for work it holds: limit 3, h once more", (0, 0)),
  ("Z4 the step says left again for work it holds: a law of D declared, limit 100, h again", (2, 0)),
  ("Z4 the step says left again for work it holds: limit 100, h once more", (0, 0))] : (string * (int * int)) list);
fun compare_stated label made said =
  (case AList.lookup (op =) (! stated) label of
    SOME (m, s) => (Unsynchronized.change stated (AList.delete (op =) label);   (*a label may stand twice*)
      J.verdict (label ^ ": " ^ string_of_int made ^ " made, " ^ string_of_int said ^ " said") (m = made andalso s = said))
  | NONE => ());
val variant = "J";
fun say_unfinished (_: Walk.walk) = ();
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/scen.ML");
val _ = J.summary ();
