(* af4_patched: the two flags are options like any other: the syntax, the listing, scope, bundle, locale, import, merge. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";

val options = [("auto_apply_templates", Template_Rules.auto_apply_templates), ("auto_apply_templates_at_context", Template_Rules.auto_apply_templates_at_context)];
fun listed st =
  let
    val texts = Unsynchronized.ref ([]: string list);
    val _ =
      Unsynchronized.setmp Private_Output.writeln_fn (fn ss => texts := implode ss :: ! texts)
        (fn () => Attrib.print_options true (Toplevel.context_of st)) ();
    val s = XML.content_of (YXML.parse_body (implode (! texts)));
  in filter (String.isPrefix "auto_apply_templates" o Symbol.trim_blanks) (split_lines s) |> map (Symbol.trim_blanks) |> commas end;
val base = begin "Base" [probe] |> x "consts P :: `nat => bool` c :: nat" |> x "axiomatization where k: `P c`" |> x "locale L = fixes n :: nat assumes h: `P n`"
  |> equal "print_options lists them, off" listed "auto_apply_templates: bool = false, auto_apply_templates_at_context: bool = false" |> finish;

val _ = options |> List.app (fn (flag, config) =>
  let
    val _ = writeln ("\n" ^ flag);
    fun is name v st = check (flag ^ ": " ^ name) (fn st => Config.get (Toplevel.context_of st) config = v) st;
    val on = x ("declare [[" ^ flag ^ "]]"); val off = x ("declare [[" ^ flag ^ " = false]]");
    val ta = begin "TA" [base] |> is "off at first" false |> on |> is "turned on" true |> finish;
    val _ = begin "T1" [base] |> x ("declare [[" ^ flag ^ " = true]]") |> is "= true" true |> off |> is "= false" false
      |> no (flag ^ ": = 1") "Bad arguments for attribute" ("declare [[" ^ flag ^ " = 1]]");
    val _ = begin "T2" [ta] |> is "a theory that imports it" true |> off |> is "turned off there" false;
    val tb = begin "TB" [base] |> finish; val tf = begin "TF" [base] |> off |> finish; val tf2 = begin "TF2" [ta] |> off |> finish;
    fun merge name parents v = begin "TM" parents |> is ("merge, " ^ name) v |> K ();
    val _ = merge "on and never set" [ta, tb] true; val _ = merge "never set and on" [tb, ta] true;
    val _ = merge "on first, off by a theory beside it" [ta, tf] true; val _ = merge "off by a theory beside it, first" [tf, ta] false;
    val _ = merge "on first, off by a theory above it" [ta, tf2] false; val _ = merge "off by a theory above it, first" [tf2, ta] false;
    val _ = begin "T3" [base] |> x "notepad begin" |> x "{" |> x ("note [[" ^ flag ^ "]]") |> is "in a proof block" true |> x "have True .." |> x "}" |> is "after the proof block" false |> x "end"
      |> x "context begin" |> on |> is "in a block" true |> x "end" |> is "declared in a block without fixes, after end" true |> clean flag;
    val _ = begin "T4" [base] |> x ("bundle b = [[" ^ flag ^ "]]") |> is "a bundle declared" false |> x "context includes b begin" |> is "a bundle included" true |> x "end" |> is "after end" false
      |> x "unbundle b" |> is "a bundle opened" true |> clean flag;
    val _ = begin "T5" [base] |> x ("declare (in L) [[" ^ flag ^ "]]") |> is "declared in a locale" false |> x "context L begin" |> is "in the locale" true |> x "end" |> is "after end" false
      |> x "context begin" |> x "interpretation i: L c by standard (rule k)" |> is "interpreted in a block" true |> x "end" |> is "after end" false
      |> x "interpretation i: L c by standard (rule k)" |> is "interpreted" true |> clean flag;
  in () end);
val _ = summary ();
