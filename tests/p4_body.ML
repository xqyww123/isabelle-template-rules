(* p4: the command where the list of a rule registers a rule (a nested template): the composite of two facts in every order; a rule made in the walk
   that fits a fact recorded before *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/common.ML");
open J;
val _ = writeln "BODY";


val probe = Theory.end_theory (Context.the_global_context ());
fun insts st = facts_with "" st |> filter (fn (_, ths) => exists Tpl.is_instance ths)
  |> map (fn (n, ths) => n ^ " = " ^ commas (map (show (Toplevel.context_of st)) ths)) |> space_implode ";  ";
(*comp with a nested template, the two facts in one command, in both orders*)
val comp = begin "E" [probe]
  |> exec "consts hom :: \"nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool\" A0 :: nat B0 :: nat C0 :: nat f0 :: \"nat \<Rightarrow> nat\" g0 :: \"nat \<Rightarrow> nat\""
  |> exec "axiomatization where comp: \"hom A B f \<Longrightarrow> hom B C g \<Longrightarrow> hom A C (\<lambda>x. g (f x))\" and hf: \"hom A0 B0 f0\" and hg: \"hom B0 C0 g0\"";
fun has_comp st = Bool.toString (exists (exists (fn th => Tpl.is_instance th andalso show (Toplevel.context_of st) th = "hom A0 C0 (%x. g0 (f0 x))") o #2) (facts_with "" st));
fun one texts =
  comp |> label ("\ncomp  " ^ space_implode "; " texts)
  |> exec "declare comp [template [template [simp]]]" |> fold exec texts |> clean ("comp " ^ space_implode "; " texts)
  |> equal ("comp " ^ space_implode "; " texts ^ ": the composite on the theory") has_comp "true";
val _ = List.app (ignore o one)
  [["template_instantiation hf hg"], ["template_instantiation hg hf"], ["template_instantiation hf", "template_instantiation hg"],
   ["template_instantiation hg", "template_instantiation hf"]];
(*a fact recorded before, reached again in the walk of a command that makes the rule which fits it*)
val dup = begin "F" [probe]
  |> exec "consts Pg :: \"nat \<Rightarrow> bool\" Pf :: \"nat \<Rightarrow> bool\" W :: \"nat \<Rightarrow> nat \<Rightarrow> bool\" a :: nat"
  |> exec "axiomatization where g: \"Pg a\" and f: \"Pf a\" and c: \"Pg x \<Longrightarrow> Pf x\" and nest: \"Pg x \<Longrightarrow> Pf y \<Longrightarrow> W x y\""
  |> exec "declare nest [template [template [simp]]] c [template_chain!]";
(*no instance is made a second time; the three are nest at g, c at g and the rule made by nest at f*)
val _ = Tpl.reset ();
val _ =
  dup |> label "\ndup   f handed over; then g, whose step makes a rule that fits f and reaches f at distance 0"
  |> exec "template_instantiation f" |> exec "template_instantiation g" |> clean "dup"
  |> check "dup: 3 made" (fn _ => ! Tpl.made = 3)
  |> (fn st => (writeln ("      " ^ Tpl.stats () ^ "\n      instances: " ^ insts st); st))
  |> exec "template_instantiation g f" |> (fn st => (writeln ("      (both again) instances: " ^ insts st); st));
val _ = summary ();
