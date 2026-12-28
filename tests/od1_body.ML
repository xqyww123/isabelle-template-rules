(* od1: the order of declaration at an argument with several parts, seen by which instance gets the plain name: the rules in their order whichever part they
   fit; a rule declared again keeps its place, one deleted and declared again is the latest; at a merge those that only a later import has come behind,
   and a rule declared then is behind all *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe] |> x "consts P :: `nat => bool` Q :: `nat => bool` R1 :: `nat => bool` R2 :: `nat => bool` R3 :: `nat => bool` R4 :: `nat => bool` a :: nat"
  |> x "axiomatization where p1: `P x ==> R1 x` and q2: `Q x ==> R2 x` and p3: `P x ==> R3 x` and q4: `Q x ==> R4 x` and pq: `P a & Q a` and qp: `Q a & P a`"
  |> finish;
fun thm n = Global_Theory.get_thm base n;
fun reg name : Template_Rules.registration = {binding = Binding.name name, trigger = 1, chain = NONE, list = []};
fun add name n = Context.theory_map (Template_Rules.add_rule (reg name) (thm n));
fun del n = Context.theory_map (Template_Rules.del_rule (reg "") (thm n));
fun thy name imports = Theory.begin_theory (name, Position.none) imports;
val done = Theory.end_theory;
(*the instances at a fact in the order of their making, by the names that they get where all rules have one name*)
fun names fact thy0 =
  let
    val thy = thy0 |> Context.theory_map (Tpl.hand Walk.Automatic (SOME "h") (thm fact));
    val facts = Global_Theory.facts_of thy;
    fun get n = (case Facts.lookup (Context.Theory thy) facts (Sign.full_name thy (Binding.qualify true "h" (Binding.name n))) of
      SOME {thms = [th], ...} => (case HOLogic.dest_Trueprop (Thm.concl_of th) of Const (c, _) $ _ => Long_Name.base_name c | _ => "?")
    | SOME {thms, ...} => nat (length thms) ^ " theorems" | NONE => "-");
  in space_implode " " (map get ["f", "f'", "f'1", "f'2"]) end;
fun is name text thy =
  (app (fn fact => let val s = names fact thy in
    writeln ("== " ^ name ^ ", at " ^ fact ^ ": " ^ s ^ (if s = text then "" else "      <<< expected: " ^ text)); verdict (name ^ " at " ^ fact) (s = text) end) ["pq", "qp"]; thy);
val f = "f";
val _ = thy "T1" [base] |> add f "q2" |> add f "p1" |> add f "q4" |> add f "p3" |> is "the order of declaration" "R2 R1 R4 R3"
  |> add "g" "p1" |> add f "p1" |> is "declared again under another name and back: its place" "R2 R1 R4 R3"
  |> del "q2" |> add f "q2" |> is "deleted and declared again: the latest" "R1 R4 R3 R2";
val s = thy "S" [base] |> add f "q4" |> done;
val a = thy "A" [s] |> add f "p3" |> add f "q2" |> done;
val b = thy "B" [s] |> add f "p1" |> add f "q2" |> done;
val _ = thy "M1" [a, b] |> is "a merge, A first" "R4 R3 R2 R1";
val _ = thy "M2" [b, a] |> is "a merge, B first" "R4 R1 R2 R3";
val c = thy "C" [base] |> add f "p1" |> done;
val _ = thy "M3" [c, a] |> is "a merge, the first has one rule" "R1 R4 R3 R2" |> del "q4" |> add f "q4" |> is "and one declared then" "R1 R3 R2 R4";
val _ = summary ();
