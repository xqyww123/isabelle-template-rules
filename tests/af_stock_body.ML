(* af_stock: the package on an Isabelle without the Pure patch of the feature: it loads, a text that turns one of the
   two flags on fails with the reason, a text that turns it off goes through, no option is listed; the header of a block
   has the ordinary limit; nothing is provided for Minilang. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val _ = verdict "this Isabelle has no flag of the header" (is_none Forward_Walk.is_header);
val _ = verdict "the option of the limit in a header is there" (Config.get_global probe Template_Rules.forward_app_limit_at_context = 500);

(*the message alone, without the position of the command*)
fun message flag =
  "Cannot turn on " ^ flag ^ ": this Isabelle lacks the feature \"template_rules\", run `conda install isabelle-template-rules`";
fun errors_of text st =
  (case Outer_Syntax.parse_text (Toplevel.theory_of st)
      (fn () => {skip_theory = false, theory = Toplevel.theory_of st}) Position.none (bq text) of
    [tr] => map (XML.content_of o YXML.parse_body o #2 o #1) (#1 (Toplevel.command_errors tr st))
  | _ => error "one command");
fun refused flag name text st =
  let val errs = errors_of text st in
    writeln ("> " ^ text ^ "\n      " ^ commas errs);
    verdict (flag ^ ": " ^ name) (map (hd o split_lines) errs = [message flag]); st
  end;

val base = begin "Base" [probe]
  |> x "consts P :: `nat => bool` Q :: `nat => bool` c :: nat"
  |> x "axiomatization where k: `P c` and ra: `P x ==> Q x`"
  |> x "declare ra [template]" |> x "locale L = fixes n :: nat assumes h: `P n`"
  |> finish;
val options = ["auto_apply_templates", "auto_apply_templates_at_context"];

fun listed st =
  let
    val texts = Unsynchronized.ref ([]: string list);
    val _ =
      Unsynchronized.setmp Private_Output.writeln_fn (fn ss => texts := implode ss :: ! texts)
        (fn () => Attrib.print_options true (Toplevel.context_of st)) ();
    val s = XML.content_of (YXML.parse_body (implode (! texts)));
  in filter (fn a => exists (String.isPrefix (a ^ ":") o Symbol.trim_blanks) (split_lines s)) (options @ ["forward_app_limit_at_context"]) end;
val _ = begin "T0" [base] |> equal "print_options lists neither flag" (commas o listed) "forward_app_limit_at_context";

val _ = options |> List.app (fn flag =>
  let val T = begin "T" [base] |> label ("\n" ^ flag) in
    T |> refused flag "by its name alone" ("declare [[" ^ flag ^ "]]")
      |> refused flag "= true" ("declare [[" ^ flag ^ " = true]]")
      |> ok (flag ^ ": = false") ("declare [[" ^ flag ^ " = false]]")
      |> no (flag ^ ": = 1, as at a boolean option") "Bad arguments for attribute" ("declare [[" ^ flag ^ " = 1]]")
      |> refused flag "in a bundle" ("bundle b = [[" ^ flag ^ "]]")
      |> ok (flag ^ ": = false in a bundle") ("bundle b = [[" ^ flag ^ " = false]]")
      |> refused flag "in a locale" ("declare (in L) [[" ^ flag ^ "]]")
      |> refused flag "by the element notes of a header" ("context notes [[" ^ flag ^ "]] begin")
      |> x "notepad begin" |> refused flag "in a proof" ("note [[" ^ flag ^ "]]")
      |> ok (flag ^ ": = false in a proof") ("note [[" ^ flag ^ " = false]]")
      |> zero |> x "note k" |> x "assume a: `P e`" |> made (flag ^ ": no fact is handed over") 0
      |> x "end" |> clean flag |> K ()
  end);

(*the attribute by hand works; its limit in a header is that of a proof, and where that cuts, the warning says so*)
val many = begin "Many" [base]
  |> x ("consts " ^ implode_space (map (fn i => "R" ^ nat i ^ " :: `nat => bool`") (1 upto 120)))
  |> x ("axiomatization where " ^ space_implode " and " (map (fn i => "r" ^ nat i ^ ": `" ^ (if i = 1 then "P" else "R" ^ nat (i - 1)) ^ " x ==> R" ^ nat i ^ " x`") (1 upto 120)))
  |> x ("declare " ^ implode_space (map (fn i => "r" ^ nat i ^ " [template_chain]") (1 upto 120))) |> finish;
val _ = begin "T1" [many] |> label "\nthe header of a block, by hand" |> zero
  |> x "context fixes n assumes h [apply_templates]: `P n` begin" |> said "the stop is said" ["because it exceeds the limit 100"]
  |> made "the ordinary limit" 100 |> x "end" |> clean "by hand";

(*what a package asks for in the dynamic dispatcher's way*)
val get_minilang =
  @{optional_feature Template_Rules.minilang ::
    \<open>{together: (Context.generic -> Context.generic) -> Context.generic -> Context.generic,
      apply_templates_query: attribute, is_instance: thm -> bool}\<close>};
val _ = verdict "Minilang gets nothing" (is_none (get_minilang (Context.the_global_context ())));
val _ = summary ();
