(*  Title:      tests/load.ML

A theory run in the console from its file as a build runs it; a body run in a new theory on the
theory Template_Rules, whose parents are Main and, from its file too, Performant_Isabelle_ML.
*)

fun load_theory dir theory parents =
  let
    val path = dir + Path.basic (theory ^ ".thy");
    val pos = Position.file (File.symbolic_path path);
    val text = File.read path;
    val {name = (name, name_pos), keywords = new_keywords, ...} = Thy_Header.read pos text;
    fun init () =
     {skip_theory = false,
      theory =
        Resources.begin_theory
         {name =
            {node = File.symbolic_path path, master_dir = dir, theory = Long_Name.append name name},
          pos = name_pos, imports = [], options = [], keywords = new_keywords,
          condition_bad = (false, ""), errors = [], initiators = []} parents};
    val keywords =
      Keyword.add_keywords new_keywords
        (foldr1 Keyword.merge_keywords (map Thy_Header.get_keywords parents));
    fun run span st =
      (case Toplevel.command_errors (Command.read_span keywords st dir init span) st of
        (_, SOME st') => st'
      | (errs, NONE) => error (cat_lines (map (#2 o #1) errs)));
    val spans =
      Outer_Syntax.parse_spans (Keyword.command_kind keywords) (Token.explode keywords pos text);
  in Toplevel.end_theory pos (fold run spans (Toplevel.make_state NONE)) end;

(*the ML names of the package are those of the theory Probe*)
fun run_body name =
  let
    val tests = Path.expand (Path.explode "$TEMPLATE_RULES_TESTS");
    val performant =
      load_theory (Path.explode "$PERFORMANT_ISABELLE_ML") "Performant_Isabelle_ML"
        [Build.get_theory "Pure"];
    val thy =
      load_theory (Path.dir tests) "Template_Rules" [Build.get_theory "Main", performant];
  in
    Context.setmp_generic_context
      (SOME (Context.Theory (Theory.begin_theory ("Test_Base", Position.none) [thy])))
      (fn () =>
       (List.app (fn file => ML_Context.eval_file ML_Compiler.flags (tests + Path.basic file))
          ["bodies.ML", "checks.ML"];
        ML_Context.eval_source ML_Compiler.flags (Input.string
          ("Test_Body.tests_dir := Path.explode " ^
            ML_Syntax.print_string (Path.implode tests) ^
            "; Test_Body.run " ^ ML_Syntax.print_string name ^ ";")))) ()
  end;
