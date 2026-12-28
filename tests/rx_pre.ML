(*  Title:      tests/rx_pre.ML

What the bodies rx2, rx3, sa8 and ne1 share: the record that a theory has of its own, as text.  The second package is
Cpt5, as in sa1 to sa4.
*)

val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/sa_pre.ML");

fun print st t = oneline (Syntax.string_of_term_global (Toplevel.theory_of st) t);
fun record st = Template_Record.get_record (Context.Theory (Toplevel.theory_of st));
fun entries f st dest = dest |> map (f st) |> sort_strings |> commas;

(*in the order of their first hand-over*)
fun tops st = Template_Record.top_arguments (record st) |> map (print st) |> commas;
fun arguments st = Termtab.dest (#arguments (#step (record st))) |> entries (fn st => fn (key, {met, ...}: Template_Record.argument) =>
  print st key ^ " (" ^ nat (length (Template_Record.Part_Rules.keys met)) ^ " met)") st;
(*the kind of a node of another package stands in front*)
fun nodes st = Forward_Walk.Node_Table.dest (#nodes (#walk (record st))) |> entries (fn st => fn ((kind, key), {handed, ...}: Forward_Walk.node_entry) =>
  (if kind = Forward_Walk.templatesN then "" else kind ^ " ") ^ print st key ^ " (" ^ nat (length handed) ^ " handed on)") st;
fun reached st = Termtab.dest (#reached (#walk (record st))) |> map (fn (key, (_, roots)) =>
  print st key ^ ": " ^ commas (map (print st) (Termtab.keys roots))) |> sort_strings |> space_implode "; ";
fun widths st = Termtab.dest (#facts (#walk (record st))) |> entries (fn st => fn (key, {saturated, width, stopped, by_hand, ...}: Forward_Walk.fact_entry) =>
  print st key ^ " " ^ nat width ^ (if by_hand then " by hand" else "") ^ (case saturated of SOME n => " saturated " ^ nat n | NONE => "") ^
  (case stopped of SOME n => " stopped at " ^ nat n | NONE => "")) st;
(*the facts with K*)
fun names st = Termtab.dest (#facts (#step (record st))) |> entries (fn st => fn (key, (name, _): Template_Record.named) =>
  print st key ^ " as " ^ Thm_Name.print name) st;

type state = {tops: string, arguments: string, nodes: string, reached: string, widths: string, names: string};
val nothing: state = {tops = "", arguments = "", nodes = "", reached = "", widths = "", names = ""};
fun state name (e: state) st =
  st |> equal (name ^ ": the facts handed over") tops (#tops e) |> equal (name ^ ": the arguments") arguments (#arguments e)
  |> equal (name ^ ": the hand-ons") nodes (#nodes e) |> equal (name ^ ": the sets of facts") reached (#reached e)
  |> equal (name ^ ": the widths and the forms of the facts") widths (#widths e) |> equal (name ^ ": the names of the facts") names (#names e);
fun instances name rows = equal (name ^ ": the instances on the theory") (commas o bound) (commas rows);

val base = begin "Base" [probe] |> x "declare [[quick_and_dirty = true]]"
  |> x "consts A :: `nat => bool` B :: `nat => bool` C :: `nat => bool` D :: `nat => bool` H :: `nat => bool` gr :: `nat => bool` grp :: `nat => bool` R1 :: `nat => bool` R2 :: `nat => bool` R3 :: `nat => bool` R4 :: `nat => bool` ff :: `nat => nat` a :: nat"
  |> axioms ["f: `A a`", "g: `D a`", "fb: `B a`", "ca: `A x ==> B x`", "da: `D x ==> B x`", "cb: `B x ==> C x`", "r1: `A x ==> R1 x`", "r2: `B x ==> R2 x`", "r3: `C x ==> R3 x`", "r4: `B x ==> R4 x`",
      "h: `H a`", "tg: `H x ==> gr x`", "gp: `gr x ==> grp x`", "pgrow: `grp x ==> grp (ff x)`", "mgp: `grp x ==> R1 x`", "mgp2: `grp x ==> R3 x`", "mh: `H x ==> R2 x`"]
  |> x "declare ca [template_chain] cb [template_chain]" |> clean "the base" |> finish;
