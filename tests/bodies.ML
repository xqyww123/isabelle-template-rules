(*  Title:      tests/bodies.ML

A body of expectations, run in a new theory Probe on the theory in which this file is loaded.
Several bodies can run at once in one process, so what a body says and what it finds are kept with
its own theory.
*)

structure Test_Body =
struct

(** what belongs to one body **)

(*results: the expectations, each with whether it holds, latest first; finished: the body has
  reached its summary*)
type body =
 {warning_fn: (string list -> unit) Unsynchronized.ref,
  writeln_fn: (string list -> unit) Unsynchronized.ref,
  results: (string * bool) list Unsynchronized.ref,
  finished: bool Unsynchronized.ref};

structure Body = Theory_Data
(
  type T = body option;
  val empty = NONE;
  val merge = merge_options;
);

fun the_body () = the (Body.get (Context.the_global_context ()));

(*a channel of the process gives what is said under a body to that body; forked tasks have the
  context of the task that forks them*)
fun redirect channel (own: body -> (string list -> unit) Unsynchronized.ref) =
  let val output = ! channel in
    channel := (fn ss =>
      (case Option.mapPartial (Body.get o Context.theory_of) (Context.get_generic_context ()) of
        SOME body => ! (own body) ss
      | NONE => output ss))
  end;

val warning_fn = ! Private_Output.warning_fn;
val writeln_fn = ! Private_Output.writeln_fn;
val _ = redirect Private_Output.warning_fn (fn {warning_fn, ...} => warning_fn);
val _ = redirect Private_Output.writeln_fn (fn {writeln_fn, ...} => writeln_fn);



(** running bodies **)

val tests_dir = Unsynchronized.ref Path.current;
val body_suffix = "_body.ML";

(*the expectations are texts as the console prints them; a build has other print modes*)
fun evaluate body name =
  let
    val base = Theory.end_theory (Context.the_global_context ());
    val thy = Theory.begin_theory ("Probe", Position.none) [base] |> Body.put (SOME body);
  in
    Context.setmp_generic_context (SOME (Context.Theory thy)) (fn () =>
      Print_Mode.setmp [Print_Mode.ASCII] (fn () =>
        ML_Context.eval_file ML_Compiler.flags (! tests_dir + Path.basic (name ^ body_suffix))) ()) ()
  end;

(*in the console*)
fun run name =
  evaluate
   {warning_fn = Unsynchronized.ref warning_fn, writeln_fn = Unsynchronized.ref writeln_fn,
    results = Unsynchronized.ref [], finished = Unsynchronized.ref false} name;

(*in a session: the lines in which the body sums up, and what is wrong, with the lines that say it*)
fun outcome name =
  let
    val lines = Synchronized.var "lines" ([]: string list);
    fun keep ss = Synchronized.change lines (append (rev (split_lines (implode ss))));
    val body as {results, finished, ...}: body =
     {warning_fn = Unsynchronized.ref ignore, writeln_fn = Unsynchronized.ref keep,
      results = Unsynchronized.ref [], finished = Unsynchronized.ref false};
    val exns =
      (case Exn.result (evaluate body) name of
        Exn.Res () => if ! finished then [] else ["the body ends without its summary"]
      | Exn.Exn exn => [Runtime.exn_message exn]);

    fun lines_with test = filter test (rev (Synchronized.value lines));
    fun is_sum line = exists (fn s => String.isPrefix s line) ["CHECKS: ", "SUMMARY: "];
    fun is_fault line = exists (fn s => String.isSubstring s line) ["DIFFERS", "<<<"];
    val failure =
      if null exns andalso forall #2 (! results) then []
      else ("The body " ^ quote name ^ ":") :: map (prefix "  ") (exns @ lines_with is_fault);
  in (name ^ "  " ^ space_implode "; " (lines_with is_sum), failure) end;

(*every body is run; the error has what is wrong in all of them*)
fun run_all names =
  let val (sums, failures) = split_list (Par_List.map outcome names) in
    writeln (cat_lines sums);
    if forall null failures then () else error (cat_lines (flat failures))
  end;

end;


(* what the bodies see *)

(*a body names its helpers by an environment variable, which a build does not have*)
structure Path =
struct
  open Path;
  fun explode s =
    (case try (unprefix "$TEMPLATE_RULES_TESTS/") s of
      SOME name => ! Test_Body.tests_dir + Path.basic name
    | NONE => Path.explode s);
end;
