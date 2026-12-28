(*  Title:      tests/rs_pre.ML

What the bodies rs1 to rs4 share: one rule at one argument by Template_Resolution; what is said, word for word with its lines.
In the texts a backquote stands for a quote.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
fun axioms specs = x ("axiomatization where " ^ space_implode " and " specs);
fun content s = XML.content_of (YXML.parse_body s);
fun indent s = String.translate (fn #"\n" => "\n        " | c => str c) s;


(* one rule at one argument *)

structure R = Template_Resolution;

fun reader thy =
  let val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic (Proof_Context.init_global thy)
  in fn s => Syntax.read_prop ctxt (bq s) end;
fun ax_in thy s = Skip_Proof.make_thm thy (reader thy s);
fun rule_of th i : Template_Store.rule =
  Template_Store.make_rule {binding = Binding.empty, trigger = i, chain = NONE, list = []} th;
fun resolved context (th, i) arg = R.resolve context arg (rule_of th i);

(*up to renaming of schematic variables*)
fun canonical t0 =
  let
    val t = Envir.beta_eta_contract t0;
    val tvs = rev (Term.add_tvars t []);
    val t1 = t |> Term.map_types (Term.map_type_tvar (fn (xi, S) =>
      TVar (("'v", find_index (fn (xi', _) => xi = xi') tvs), S)));
    val vs = rev (Term.add_vars t1 []);
  in t1 |> Term.map_aterms (fn Var (xi, T) => Var (("v", find_index (fn (xi', _) => xi = xi') vs), T) | u => u) end;
fun same (t, t') = canonical t aconv canonical t';

datatype expected = Made of string | Open of string | Left | None | Several | Large;
fun print_answer ctxt a =
  (case a of
    R.No_Unifier => "no unifier"
  | R.Several_Unifiers => "several unifiers"
  | R.Too_Large => "too large"
  | R.Unifier NONE => "a premise is left"
  | R.Unifier (SOME {thm, leaves_open, values = _}) => (if leaves_open then "left open: " else "made: ") ^ show ctxt thm);
fun print_expected e =
  (case e of
    None => "no unifier" | Several => "several unifiers" | Large => "too large" | Left => "a premise is left"
  | Open s => "left open: " ^ s | Made s => "made: " ^ s);
(*with_open: a variable of the trigger premise that is left open counts too, as in the automatic form*)
fun row with_open context name rule arg e =
  let
    val thy = Context.theory_of context; val ctxt = Context.proof_of context;
    val a = resolved context rule arg;
    fun is s th = same (Thm.prop_of th, reader thy s);
    val ok =
      (case (e, a) of
        (Made s, R.Unifier (SOME {thm, leaves_open, values = _})) => is s thm andalso not (with_open andalso leaves_open)
      | (Open s, R.Unifier (SOME {thm, leaves_open, values = _})) => is s thm andalso leaves_open
      | (Left, R.Unifier NONE) => true
      | (None, R.No_Unifier) => true | (Several, R.Several_Unifiers) => true | (Large, R.Too_Large) => true
      | _ => false);
  in
    writeln ("== " ^ name ^ ":  " ^ show ctxt arg ^ "\n      " ^ print_answer ctxt a ^
      (if ok then "" else "      <<< expected: " ^ print_expected e));
    verdict name ok
  end;


(* what is said *)

structure Said =
struct
val log = Unsynchronized.ref ([]: string list);
val texts = ["No template rule applies ", "Unification bound exceeded"] @ Walk_Log.texts;
val warning_fn = ! Private_Output.warning_fn;
val _ =
  Private_Output.warning_fn := (fn ss =>
    let val s = content (implode ss) in
      if exists (fn text => String.isPrefix text s) texts then Unsynchronized.change log (cons s) else ();
      warning_fn ss
    end);
end;
fun silent st = (Said.log := []; Tpl.reset (); st);
(*all that was said since the last call, with the lines*)
fun says name texts st =
  let val ws = rev (! Said.log); val texts' = map bq texts; val _ = Said.log := [] in
    writeln ("      said: " ^ (if null ws then "nothing" else indent (space_implode "\n--\n" ws)));
    if ws = texts' then ()
    else writeln ("      <<< expected: " ^ (if null texts' then "nothing" else indent (space_implode "\n--\n" texts')));
    verdict name (ws = texts'); st
  end;
(*what was made and said*)
fun gives name n texts = says (name ^ ": what is said") texts #> made name n;
(*the command fails with this error and nothing else; the state is as before*)
fun errs name text cmd st =
  let
    fun go [] _ = NONE
      | go (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            (_, SOME st') => go trs st'
          | (errs, NONE) => SOME (content (cat_lines (map (#2 o #1) errs))));
    val err = go (Outer_Syntax.parse_text (Toplevel.theory_of st)
      (fn () => {skip_theory = false, theory = Toplevel.theory_of st}) Position.start (bq cmd)) st;
    val text' = bq text;
    val ok = (case err of SOME e => e = text' orelse String.isPrefix (text' ^ "\nAt command ") e | NONE => false);
  in
    writeln ("> " ^ cmd ^ "\n      " ^ (case err of NONE => "accepted" | SOME e => "FAILS: " ^ indent e) ^
      (if ok then "" else "\n      <<< expected: " ^ indent text'));
    verdict name ok; st
  end;
fun in_proof text = x ("lemma " ^ text ^ " shows True") #> x "proof -";
