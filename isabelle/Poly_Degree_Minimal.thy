theory Poly_Degree_Minimal
  imports Setup
  keywords "poly_degree" :: thy_defn
begin

(* SNIPPET proving-example *)
definition P :: "int mpoly" where
  "P \<equiv> ConstP 3 * VarP 0 + VarP 0 * VarP 1"

definition P_degree :: "nat" where
  "P_degree = max (0 + 1) (1 + 1)"

lemma "total_degree P \<le> P_degree"
  unfolding P_def P_degree_def
  (* GOAL: total_degree (Const 3 * Var 0 + Var 0 * Var 1)
    \<le> max (0 + 1) (1 + 1) *)
(* SNIPPETEND *)
  oops

(* SNIPPET proving-example-complete *)
lemma "total_degree P \<le> P_degree"
  unfolding P_def P_degree_def
  apply (intro le_trans[OF total_degree_add max.mono]
               le_trans[OF total_degree_mult add_mono])
  by simp_all
(* SNIPPETEND *)

ML\<open>
(* SNIPPET get-poly-info *)
fun get_poly_info (poly_name : string) (lthy : local_theory) 
    : thm * term * term * string =
  let
    val poly_def = Proof_Context.get_thm lthy (Thm.def_name poly_name)
    val poly_const = Thm.lhs_of poly_def |> Thm.term_of
    val poly_expr = Thm.rhs_of poly_def |> Thm.term_of
    val short_name = Long_Name.base_name poly_name
  in
    (poly_def, poly_const, poly_expr, short_name)
  end
(* SNIPPETEND *)

(* SNIPPET compute-degree-term *)
fun compute_degree_term (term : term) : term =
  case term of
    @{Const "ConstP _ for _"} => @{term "0::nat"}
  | @{Const "VarP _ for _"} => @{term "1::nat"}
  | @{Const "plus _ for s t"} =>
      @{const max(nat)} $ compute_degree_term s $ compute_degree_term t
  | @{Const "times _ for s t"} =>
      @{const plus(nat)} $ compute_degree_term s $ compute_degree_term t
  | @{Const "power _ for s n"} =>
      @{const times(nat)} $ n $ compute_degree_term s
  | x => error ("Unsupported term in polynomial: " ^ @{make_string} x)
(* SNIPPETEND *)

(* SNIPPET mk-correctness-thm *)
fun mk_correctness_thm (poly_term : term) (degree_term : term) : term =
  let
    val lhs = @{const total_degree(int)} $ poly_term
    val rhs = degree_term
  in
    HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less_eq} (lhs, rhs))
  end            
(* SNIPPETEND *)

(* SNIPPET define-degree-const *)
fun define_degree_const (short_name : string) (poly_expr : term) (lthy : local_theory)
    : term * thm * local_theory =
  let
    val degree_term = compute_degree_term poly_expr
    val binding = Binding.name (short_name ^ "_degree")
    val ((degree_const : term, (_, degree_def : thm)), lthy') = 
      Local_Theory.define ((binding, NoSyn), ((Thm.def_binding binding, []), degree_term)) lthy
  in
    (degree_const, degree_def, lthy')
  end
(* SNIPPETEND *)

(* SNIPPET prove-correctness-tactic *)
val composite_degree_theorems : thm list = [
  @{thm le_trans[OF total_degree_add max.mono]},
  @{thm le_trans[OF total_degree_mult add_mono]},
  @{thm le_trans[OF total_degree_pow mult_le_mono2]}
]

fun degree_correctness_tac (ctxt : Proof.context) (definitions : thm list) : tactic =
  Local_Defs.unfold_tac ctxt definitions
  THEN REPEAT (SOMEGOAL (resolve_tac ctxt composite_degree_theorems))
  THEN ALLGOALS (simp_tac ctxt)
(* SNIPPETEND *)

(* SNIPPET prove-correctness-setup *)
fun prove_correctness (correctness_thm : term) (definitions : thm list) (lthy : local_theory) : thm = 
  Goal.prove lthy [] [] correctness_thm 
    (fn {context : Proof.context, ...} => degree_correctness_tac context definitions)
(* SNIPPETEND *)
               
(* SNIPPET note-correctness-thm *)
fun note_correctness_thm (short_name : string) (proven_thm : thm) (lthy : local_theory) : local_theory =
  let
    val binding = Binding.name (short_name ^ "_degree_correct")
    val (_, lthy') = Local_Theory.note ((binding, []), [proven_thm]) lthy
  in
    lthy'
  end
(* SNIPPETEND *)

(* SNIPPET poly-degree-cmd *)
fun poly_degree (def_thm : thm, poly_const : term, poly_expr : term, short_name : string)
    (lthy : local_theory) : local_theory =
  let
    val (degree_const, degree_def, lthy') = define_degree_const short_name poly_expr lthy;
    val correctness_thm = mk_correctness_thm poly_const degree_const;
    val proven_thm = prove_correctness correctness_thm [def_thm, degree_def] lthy'
    val lthy'' = note_correctness_thm short_name proven_thm lthy'
  in
    lthy''
  end;

fun poly_degree_cmd (poly_name : string) (lthy : local_theory) : local_theory =
  poly_degree (get_poly_info poly_name lthy) lthy;

Outer_Syntax.local_theory \<^command_keyword>\<open>poly_degree\<close>
  "find the upper bound of the total degree of a multivariate polynomial and prove correctness"
  (Parse.name >> poly_degree_cmd)
(* SNIPPETEND *)
\<close>

(* register the tactic as a method *)
method_setup degree_correctness = \<open>
  Attrib.thms >> (fn thms => fn ctxt => 
    SIMPLE_METHOD (degree_correctness_tac ctxt thms))
\<close> "prove degree correctness using resolution and simplification"

section \<open>Tests\<close>

subsection \<open>Basic polynomials\<close>

text \<open>Constant polynomial\<close>
definition test_const :: "int mpoly" where
  "test_const \<equiv> ConstP 5"

poly_degree test_const

lemma "total_degree test_const = 0"
  using test_const_degree_correct test_const_degree_def by auto

text \<open>Extraction with full name\<close>
definition test_const2 :: "int mpoly" where
  "test_const2 \<equiv> ConstP 5"

poly_degree Poly_Degree_Minimal.test_const2

text \<open>Single variable\<close>
definition test_var :: "int mpoly" where
  "test_var \<equiv> VarP 0"

poly_degree test_var

lemma "total_degree test_var \<le> 1"
  using test_var_degree_correct test_var_degree_def by auto

subsection \<open>Addition and subtraction\<close>

text \<open>Sum of variables\<close>
definition test_add :: "int mpoly" where
  "test_add \<equiv> VarP 0 + VarP 1 + VarP 2"

poly_degree test_add

lemma "total_degree test_add \<le> 1"
  using test_add_degree_correct test_add_degree_def by auto

subsection \<open>Multiplication\<close>

text \<open>Product of variables\<close>
definition test_mult :: "int mpoly" where
  "test_mult \<equiv> VarP 0 * VarP 1"

poly_degree test_mult

thm test_mult_degree_correct

lemma "total_degree test_mult \<le> 2"
  using test_mult_degree_correct unfolding test_mult_degree_def by (auto)

text \<open>Quadratic polynomial\<close>
definition test_quadratic :: "int mpoly" where
  "test_quadratic \<equiv> VarP 0 * VarP 0 + ConstP 3 * VarP 0 * VarP 1 + VarP 1 * VarP 1"

poly_degree test_quadratic

lemma "total_degree test_quadratic \<le> 2"
  using test_quadratic_degree_correct unfolding test_quadratic_degree_def by auto

subsection \<open>Powers\<close>

text \<open>Cubic term\<close>
definition test_cubic :: "int mpoly" where
  "test_cubic \<equiv> VarP 0 * VarP 0  * VarP 0"

poly_degree test_cubic

lemma "total_degree test_cubic \<le> 3"
  using test_cubic_degree_correct test_cubic_degree_def by presburger

subsection \<open>Exponentiation\<close>

text \<open>Variable squared\<close>
definition test_pow_var :: "int mpoly" where
  "test_pow_var \<equiv> VarP 0 ^ 3"

poly_degree test_pow_var

lemma "total_degree test_pow_var \<le> 3"
  using test_pow_var_degree_correct test_pow_var_degree_def by auto

text \<open>Sum raised to a power\<close>
definition test_pow_sum :: "int mpoly" where
  "test_pow_sum \<equiv> (VarP 0 + VarP 1) ^ 2"

poly_degree test_pow_sum

lemma "total_degree test_pow_sum \<le> 2"
  using test_pow_sum_degree_correct test_pow_sum_degree_def by auto

subsection \<open>Testing the degree_correctness method\<close>

definition test_method1 :: "int mpoly" where
  "test_method1 \<equiv> VarP 0 * VarP 0 + VarP 1"

lemma "total_degree test_method1 \<le> max (1 + 1) 1"
  unfolding test_method1_def
  by (degree_correctness)

end
