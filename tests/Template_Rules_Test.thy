(*  Title:      tests/Template_Rules_Test.thy

The tests of the package: every body, each in a theory of its own and several at once, with the
checks (a), (b) and (c) of checks.ML.  Of the bodies whose name says that they need an Isabelle with
the Pure patch of the feature, or one without it, those run that fit the Isabelle at hand.
*)

theory Template_Rules_Test
  imports Template_Rules.Template_Rules
  keywords "test_body" :: thy_load
begin

ML_file \<open>bodies.ML\<close>
ML_file \<open>checks.ML\<close>

text \<open>What the bodies load.\<close>

external_file \<open>common.ML\<close>
external_file \<open>pre.ML\<close>
external_file \<open>scen.ML\<close>
external_file \<open>rs_pre.ML\<close>
external_file \<open>rx_pre.ML\<close>
external_file \<open>sa_pre.ML\<close>
external_file \<open>ld_pre.ML\<close>
external_file \<open>iv_pre.ML\<close>
external_file \<open>ix_scen.ML\<close>
external_file \<open>eq_pre.ML\<close>
external_file \<open>wf_pre.ML\<close>
external_file \<open>~~/src/HOL/Eisbach/parse_tools.ML\<close>
external_file \<open>~~/src/HOL/Eisbach/eisbach_rule_insts.ML\<close>

ML \<open>
structure Bodies = Theory_Data
(
  type T = string list;
  val empty = [];
  val merge = Library.merge (op =);
);

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>test_body\<close>
    "a body, run at the end of the theory"
    (Resources.parse_file >> (fn get_file => Toplevel.theory (fn thy =>
      Bodies.map (cons (Path.file_name (#src_path (get_file thy)))) thy)));
\<close>

test_body \<open>a1_body.ML\<close>
test_body \<open>a34_body.ML\<close>
test_body \<open>af_stock_body.ML\<close>
test_body \<open>af1_patched_body.ML\<close>
test_body \<open>af2_patched_body.ML\<close>
test_body \<open>af3_patched_body.ML\<close>
test_body \<open>af4_patched_body.ML\<close>
test_body \<open>af5_patched_body.ML\<close>
test_body \<open>b_patched_body.ML\<close>
test_body \<open>b1_patched_body.ML\<close>
test_body \<open>b3_body.ML\<close>
test_body \<open>b6_body.ML\<close>
test_body \<open>bd1_patched_body.ML\<close>
test_body \<open>bd2_patched_body.ML\<close>
test_body \<open>bh1_patched_body.ML\<close>
test_body \<open>bk1_patched_body.ML\<close>
test_body \<open>bu1_body.ML\<close>
test_body \<open>c1_body.ML\<close>
test_body \<open>c2_body.ML\<close>
test_body \<open>ca_body.ML\<close>
test_body \<open>cb1_body.ML\<close>
test_body \<open>co_body.ML\<close>
test_body \<open>cr_stock_body.ML\<close>
test_body \<open>cr1_patched_body.ML\<close>
test_body \<open>cw1_patched_body.ML\<close>
test_body \<open>d1_body.ML\<close>
test_body \<open>dd1_body.ML\<close>
test_body \<open>dd2_body.ML\<close>
test_body \<open>dd3_body.ML\<close>
test_body \<open>dp1_body.ML\<close>
test_body \<open>du1_patched_body.ML\<close>
test_body \<open>dz1_body.ML\<close>
test_body \<open>dz2_body.ML\<close>
test_body \<open>dz3_body.ML\<close>
test_body \<open>e1_body.ML\<close>
test_body \<open>eh1_body.ML\<close>
test_body \<open>eq2_patched_body.ML\<close>
test_body \<open>ff1_body.ML\<close>
test_body \<open>fm1_body.ML\<close>
test_body \<open>fp1_body.ML\<close>
test_body \<open>fp2_body.ML\<close>
test_body \<open>fp3_body.ML\<close>
test_body \<open>g1_body.ML\<close>
test_body \<open>g2_body.ML\<close>
test_body \<open>g3_patched_body.ML\<close>
test_body \<open>ge1_body.ML\<close>
test_body \<open>gn1_body.ML\<close>
test_body \<open>hd1_patched_body.ML\<close>
test_body \<open>ho1_body.ML\<close>
test_body \<open>hw1_body.ML\<close>
test_body \<open>hw2_body.ML\<close>
test_body \<open>hw3_patched_body.ML\<close>
test_body \<open>hw4_body.ML\<close>
test_body \<open>iv1_patched_body.ML\<close>
test_body \<open>iv2_body.ML\<close>
test_body \<open>iv3_body.ML\<close>
test_body \<open>iv4_body.ML\<close>
test_body \<open>iv5_body.ML\<close>
test_body \<open>iv6_body.ML\<close>
test_body \<open>iv7_body.ML\<close>
test_body \<open>iv8_body.ML\<close>
test_body \<open>iv9_body.ML\<close>
test_body \<open>iv10_patched_body.ML\<close>
test_body \<open>iv11_body.ML\<close>
test_body \<open>ix1_patched_body.ML\<close>
test_body \<open>ix2_patched_body.ML\<close>
test_body \<open>jn1_body.ML\<close>
test_body \<open>jn1_patched_body.ML\<close>
test_body \<open>k1_body.ML\<close>
test_body \<open>kx1_body.ML\<close>
test_body \<open>l1_body.ML\<close>
test_body \<open>ld1_body.ML\<close>
test_body \<open>ld2_body.ML\<close>
test_body \<open>ld3_patched_body.ML\<close>
test_body \<open>ld4_body.ML\<close>
test_body \<open>lf1_body.ML\<close>
test_body \<open>lf2_patched_body.ML\<close>
test_body \<open>li1_patched_body.ML\<close>
test_body \<open>lp1_body.ML\<close>
test_body \<open>lz1_body.ML\<close>
test_body \<open>ml1_patched_body.ML\<close>
test_body \<open>mo1_patched_body.ML\<close>
test_body \<open>n1_body.ML\<close>
test_body \<open>n2_body.ML\<close>
test_body \<open>n3_body.ML\<close>
test_body \<open>n4_body.ML\<close>
test_body \<open>na1_body.ML\<close>
test_body \<open>nb1_body.ML\<close>
test_body \<open>vn1_body.ML\<close>
test_body \<open>nc_body.ML\<close>
test_body \<open>ne1_patched_body.ML\<close>
test_body \<open>nh1_body.ML\<close>
test_body \<open>nk1_body.ML\<close>
test_body \<open>nm1_body.ML\<close>
test_body \<open>nn1_body.ML\<close>
test_body \<open>nq1_body.ML\<close>
test_body \<open>nt1_body.ML\<close>
test_body \<open>nu1_body.ML\<close>
test_body \<open>od1_body.ML\<close>
test_body \<open>okn_body.ML\<close>
test_body \<open>on1_body.ML\<close>
test_body \<open>on2_body.ML\<close>
test_body \<open>p1_body.ML\<close>
test_body \<open>p2_body.ML\<close>
test_body \<open>p4_body.ML\<close>
test_body \<open>p5_body.ML\<close>
test_body \<open>p6_body.ML\<close>
test_body \<open>p7_body.ML\<close>
test_body \<open>p8_body.ML\<close>
test_body \<open>pp1_body.ML\<close>
test_body \<open>pr1_body.ML\<close>
test_body \<open>q1_body.ML\<close>
test_body \<open>q2_patched_body.ML\<close>
test_body \<open>re1_patched_body.ML\<close>
test_body \<open>rs1_body.ML\<close>
test_body \<open>rs2_body.ML\<close>
test_body \<open>rs3_body.ML\<close>
test_body \<open>rs4_body.ML\<close>
test_body \<open>rx1_body.ML\<close>
test_body \<open>rx2_body.ML\<close>
test_body \<open>rx3_body.ML\<close>
test_body \<open>s0_body.ML\<close>
test_body \<open>s01_patched_body.ML\<close>
test_body \<open>s02_body.ML\<close>
test_body \<open>s03_body.ML\<close>
test_body \<open>s04_body.ML\<close>
test_body \<open>s05_body.ML\<close>
test_body \<open>s06_body.ML\<close>
test_body \<open>s07_body.ML\<close>
test_body \<open>s08_body.ML\<close>
test_body \<open>s09_body.ML\<close>
test_body \<open>s10_body.ML\<close>
test_body \<open>s11_body.ML\<close>
test_body \<open>s12_body.ML\<close>
test_body \<open>s13_body.ML\<close>
test_body \<open>s14_body.ML\<close>
test_body \<open>s15_body.ML\<close>
test_body \<open>s16_body.ML\<close>
test_body \<open>s17_body.ML\<close>
test_body \<open>s18_body.ML\<close>
test_body \<open>s19_body.ML\<close>
test_body \<open>s20_body.ML\<close>
test_body \<open>s21_body.ML\<close>
test_body \<open>sa1_body.ML\<close>
test_body \<open>sa2_body.ML\<close>
test_body \<open>sa3_body.ML\<close>
test_body \<open>sa4_body.ML\<close>
test_body \<open>sa5_body.ML\<close>
test_body \<open>sa6_body.ML\<close>
test_body \<open>sa7_body.ML\<close>
test_body \<open>sa8_body.ML\<close>
test_body \<open>sa9_body.ML\<close>
test_body \<open>sl1_body.ML\<close>
test_body \<open>sn1_body.ML\<close>
test_body \<open>st1_body.ML\<close>
test_body \<open>t1_patched_body.ML\<close>
test_body \<open>t2_body.ML\<close>
test_body \<open>tg1_body.ML\<close>
test_body \<open>tg2_body.ML\<close>
test_body \<open>tg3_body.ML\<close>
test_body \<open>tg4_patched_body.ML\<close>
test_body \<open>tp1_body.ML\<close>
test_body \<open>w1_patched_body.ML\<close>
test_body \<open>w2_body.ML\<close>
test_body \<open>wd1_body.ML\<close>
test_body \<open>wf1_patched_body.ML\<close>
test_body \<open>wf2_patched_body.ML\<close>
test_body \<open>wf3_patched_body.ML\<close>
test_body \<open>wf4_patched_body.ML\<close>
test_body \<open>x1_body.ML\<close>
test_body \<open>x2_body.ML\<close>
test_body \<open>z1_body.ML\<close>
test_body \<open>z5_body.ML\<close>
test_body \<open>z6_body.ML\<close>
test_body \<open>z7_body.ML\<close>
test_body \<open>zq1_body.ML\<close>
test_body \<open>zt4_body.ML\<close>

ML \<open>
let
  val dir = Resources.master_directory \<^theory>;
  val files = rev (Bodies.get \<^theory>);
  val all_files = filter (String.isSuffix Test_Body.body_suffix) (File.read_dir dir);
  val _ =
    (case subtract (op =) files all_files of
      [] => ()
    | missing => error ("Not in this theory: " ^ commas_quote missing));
in
  Test_Body.tests_dir := dir;
  map (unsuffix Test_Body.body_suffix) files
  |> filter_out (String.isSuffix (if is_some Forward_Walk.is_header then "_stock" else "_patched"))
  |> Test_Body.run_all
end
\<close>

end
