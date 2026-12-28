(* s05: each fact handed over has its own depth and limit: in a completion (A, B), in a batch (L), and in every order of the rules (O) *)
val _ = ML_Context.eval_file ML_Compiler.flags (Path.explode "$TEMPLATE_RULES_TESTS/pre.ML");
val _ = writeln "BODY";
val base = begin "Base" [probe]
  |> x "consts G :: `nat => bool` H :: `nat => bool` K :: `nat => bool` L :: `nat => bool` D :: `nat => bool` P1 :: `nat => bool` P2 :: `nat => bool` P3 :: `nat => bool` P4 :: `nat => bool` a :: nat b :: nat c :: nat"
  |> x "axiomatization where h1: `G a` and h2: `G b` and h3: `G c` and toH: `G x ==> H x` and lawH: `H x ==> P1 x` and toK: `G x ==> K x` and lawK: `K x ==> P2 x` and toL: `K x ==> L x` and lawL: `L x ==> P3 x`"
  |> x ("axiomatization where toD: `L x ==> D (" ^ implode (replicate 50 "Suc (") ^ "x" ^ implode (replicate 50 ")") ^ ")` and lawD: `D x ==> P4 x` and down: `D (Suc x) ==> D x`")
  |> x "declare toH [template_chain] lawH [template] lawK [template] toL [template_chain] lawL [template]" |> finish;
fun T () = begin "T1" [base] |> zero;
val toK = x "declare toK [template_chain]";
val cmds = cmd "(saturated 2000) h1" #> cmd "(saturated) h2" #> cmd "h3";
(*one late chain rule that fits all three facts is completed in one walk: each saturated fact to the end under its own limit, h3 with its first layer, and the names those of the rules declared first*)
val _ = writeln "\nA";
val rf = T () |> toK |> cmds |> check "A the rules first: h3 has its first layer" (fn st => reads st "h3.toH" = "H c" andalso reads st "h3.toK" = "K c" andalso reads st "h3.toL" = undef)
  |> expect "A the rules first: the saturated facts to the end" [("h1.lawL", "P3 a"), ("h2.lawL", "P3 b"), ("h3.lawL", undef)];
fun walks n name st = (writeln ("      walks: " ^ nat (! Walk_Log.walks)); verdict name (! Walk_Log.walks = n); st);
val _ = T () |> cmds |> zero |> (fn st => (Walk_Log.walks := 0; st)) |> toK |> clean "A" |> walks 1 "A one walk" |> said "A nothing said" []
  |> check "A toK late: the theorems and names of the rules first" (fn st => (writeln ("      late:  " ^ commas (bound st)); writeln ("      first: " ^ commas (bound rf)); bound st = bound rf));
(*two saturated limits, 20 and 40, that both cut in one completion, each at its own fact.  A step begins only if the count and what one result of it counts are together not above the
  limit, and a step begun is completed: the chain of `down` is longer than the limits; at `D (Suc^n a)` a step makes two, after 8 + 1: the last begins at 19, or 39: 21 and 41
  instances at the two facts; h3 its first layer alone, toH and toK*)
val _ = writeln "\nB";
fun about t st = nat (length (filter (fn s => member (op =) (String.tokens (not o Char.isAlpha) s) t) (given_of st)));
val toD = x "declare toD [template_chain] lawD [template]";
val _ = T () |> toK |> toD |> cmd "(saturated 20) h1" |> cmd "(saturated 40) h2" |> cmd "h3" |> zero |> (fn st => (Walk_Log.walks := 0; st)) |> x "declare down [template_chain]" |> clean "B" |> walks 1 "B one walk"
  |> said "B two warnings, each fact at its own limit" ["\"G a\" with template rule \"down\", because it exceeds the limit 20;", "\"G b\" with template rule \"down\", because it exceeds the limit 40;"]
  |> equal "B at h1" (about "a") "21" |> equal "B at h2" (about "b") "41" |> equal "B at h3" (about "c") "2";
(*at the command a saturated application that uses its N up is an error; nothing is instantiated*)
val _ = T () |> toK |> toD |> x "declare down [template_chain]" |> no "B' at the command the error" "Failed to saturate the template application to the following fact" "template_instantiation (saturated 20) h1"
  |> equal "B' nothing is instantiated" props_of "" |> cmd "h1" |> ok "B' the default form" "template_instantiation h1";

(*(limit N) belongs to its fact also inside a `together` that an ML author writes: ga reaches three arguments with five laws each; at the limit 4
  its own step counts 3, one argument is opened (3 + 1 is not above 4), the others left: 8 of 18*)
val _ = writeln "\nL";
val st = begin "T2" [probe]
  |> x "consts G :: `nat => bool` M :: `nat => nat => bool` P :: `nat => nat => nat => bool` a :: nat b :: nat"
  |> x ("axiomatization where ga: `G a` and gb: `G b` and " ^ space_implode " and " (map (fn i => "c" ^ nat i ^ " [template_chain]: `G x ==> M " ^ nat i ^ " x`") (1 upto 3)) ^
     " and " ^ space_implode " and " (map (fn i => "l" ^ nat i ^ " [template]: `M k x ==> P " ^ nat i ^ " k x`") (1 upto 5)))
  |> x "lemma True" |> x "proof -";
val ctxt = Toplevel.context_of st;
fun att l n = Thm.attribute_declaration (Tpl.apply_form Walk.By_Hand l NONE) (Proof_Context.get_thm ctxt n);
fun go name fs n = (Tpl.reset (); ignore (Context.proof_map fs ctxt); writeln ("   " ^ name ^ ": " ^ Tpl.stats ()); made name n st; ());
fun warned name = verdict name (! Walk_Log.warnings =
  ["Failed to complete the forward application to the following fact   \"G a\" because it exceeds the limit 4; the facts made up to the limit are kept. Use apply_templates (limit N) to raise the limit"]);
val _ = go "L one after the other" (att (SOME 4) "ga" #> att NONE "gb") 26;
val run = (Tpl.reset (); Context.proof_map (Walk.together (att (SOME 4) "ga" #> att NONE "gb")) ctxt);
val _ = (writeln ("   inside a together: " ^ Tpl.stats () ^ "; said: " ^ space_implode " | " (! Walk_Log.warnings)); warned "L inside a together: the stop at 4 for ga alone"; made "L inside a together" 26 st);
val run = (Tpl.reset (); Context.proof_map (Walk.together (att NONE "gb" #> att (SOME 4) "ga")) ctxt);
val _ = (warned "L the other order: the stop at 4 for ga alone"; made "L the other order" 26 st);

(*the same theorems whatever the order: every order of the five rules, 0 to 4 of them declared before the commands*)
val _ = writeln "\nO  a default and a saturated fact that meet at one argument";
val base2 = begin "Base2" [probe]
  |> x "consts D :: `nat => bool` S :: `nat => bool` X :: `nat => bool` Y :: `nat => bool` P1 :: `nat => bool` P2 :: `nat => bool`"
  |> x "axiomatization where d: `D 0` and s: `S 0` and dX: `D x ==> X x` and sX: `S x ==> X x` and xY: `X x ==> Y x` and lx: `X x ==> P1 x` and ly: `Y x ==> P2 x`" |> finish;
val decls = [dec "dX" "template_chain", dec "sX" "template_chain", dec "xY" "template_chain", dec "lx" "template", dec "ly" "template"];
fun run order cmds =
  let
    fun go decl_first late = begin "T3" [base2] |> fold quiet decl_first |> fold quiet cmds |> fold quiet late;
    val r0 = bound (go decls []);
    fun props r = sort_strings (map (fn s => case first_field ": " s of SOME (_, p) => p | NONE => s) r);
    val rs = maps (fn p => map (fn k => (take k p, drop k p)) (0 upto 4)) (perms decls) |> map (fn (a, b) => bound (go a b));
    fun n f = length (filter f rs);
  in writeln ("   " ^ order ^ ", the rules first: " ^ commas r0); writeln ("   " ^ nat (length rs) ^ " orders; the same theorems " ^ nat (n (fn r => props r = props r0)) ^ ", the same names too " ^ nat (n (fn r => r = r0)));
    verdict ("O " ^ order ^ ": the same theorems in all 600") (length rs = 600 andalso n (fn r => props r = props r0) = 600);
    verdict ("O " ^ order ^ ": the same names in all 600") (n (fn r => r = r0) = 600) end;
val dd = "template_instantiation d"; val ss = "template_instantiation (saturated 2000) s";
val _ = run "d then s" [dd, ss];
val _ = run "s then d" [ss, dd];
val _ = summary ();
