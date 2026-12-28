(* co: the same set of instances in every order of the declarations, the imports and the commands.  D, the default form, no cycle among the rules
   with `!`: the first layer with what rules with `!` give below it.  S, the saturated form: the instances at a saturated fact, at every value of
   forward_app_limit.  No list with `simplified`, no limit passed, no round. *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val lib = begin "Lib" [probe]
  |> x "consts R :: `nat => bool` G :: `nat => bool` M :: `nat => bool` S :: `nat => bool` W :: `nat => bool` V :: `nat => bool` u :: `nat => nat` a :: nat"
  |> x ("axiomatization where ra: `R a` and gu: `G (u a)` and r2g: `R x ==> G (u x)` and g2m: `G x ==> M x` and m2s: `M x ==> S x`" ^
    " and law: `S x ==> V x ==> W x`") |> finish;
fun number thy = length (sort_distinct string_ord (given_of (state_of thy)));

(*every order in one theory; every way to put the steps into two theories, each with those of the other in the
  other import order, since the ways come with their complements*)
fun theories base steps =
  let
    fun thy_of name parents = finish o (fn texts => fold quiet texts (begin name parents));
    fun parts [] = [([], [])]
      | parts (s :: ss) = maps (fn (ls, rs) => [(s :: ls, rs), (ls, s :: rs)]) (parts ss);
    val text = space_implode "; ";
  in
    map (fn p => (text p, thy_of "T" [base] p)) (perms steps) @
    map (fn (ls, rs) => ("the import of " ^ quote (text ls) ^ " and of " ^ quote (text rs),
      thy_of "TC" [thy_of "TA" [base] ls, thy_of "TB" [base] rs] [])) (parts steps)
  end;
fun same name thys n =
  let val diffs = Checks.differing thys in
    writeln ("      " ^ nat (length thys) ^ " theories, " ^ nat (number (#2 (hd thys))) ^ " instances in the first");
    app (fn s => writeln ("      <<< " ^ s)) (take 3 diffs);
    verdict (name ^ ": the same instances in all " ^ nat (length thys)) (null diffs);
    verdict (name ^ ": " ^ nat n ^ " instances") (number (#2 (hd thys)) = n)
  end;

(*`r2g` has no `!`: ra gives G (u a) and nothing below it; gu gives M, S and W there*)
val chains = [dec "r2g" "template_chain", dec "g2m" "template_chain! [received]", dec "m2s" "template_chain!", dec "law" "template [intro]"];
val _ = writeln "\nD  the default form";
val _ = same "D ra and gu" (theories lib (chains @ ["template_instantiation ra", "template_instantiation gu"])) 4;
val _ = same "D ra alone" (theories lib (chains @ ["template_instantiation ra"])) 1;

val plain = [dec "r2g" "template_chain", dec "g2m" "template_chain [received]", dec "m2s" "template_chain", dec "law" "template [intro]"];
val _ = writeln "\nS  the saturated form, at the limits 0, 1 and 64";
val limits = [0, 1, 64] |> maps (fn n =>
  theories (begin ("Limit" ^ nat n) [lib] |> x ("declare [[forward_app_limit = " ^ nat n ^ "]]") |> finish)
    (plain @ ["template_instantiation (saturated) ra"])
  |> map (apfst (prefix ("forward_app_limit = " ^ nat n ^ ": "))));
val _ = same "S ra" limits 4;
(*beside it the default form at a fact that meets it at an argument*)
val _ = same "S ra, gu by the default form" (theories lib (plain @ ["template_instantiation (saturated) ra", "template_instantiation gu"])) 4;
val _ = summary ();
