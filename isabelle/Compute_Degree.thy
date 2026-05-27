(* SNIPPET theory-header *)
theory Compute_Degree
  imports Setup
  keywords "poly_degree0" :: thy_defn
begin
(* SNIPPETEND *)

ML \<open>
(* SNIPPET compute-degree-function *)
fun compute_degree (t : term) : int =
  case t of
    @{Const "ConstP _ for _"} => 0
  | @{Const "VarP _ for _"} => 1
  | @{Const "plus _ for t1 t2"} => Int.max (compute_degree t1, compute_degree t2)
  | @{Const "times _ for t1 t2"} => compute_degree t1 + compute_degree t2
  | x => error ("Cannot calculate degree bound for " ^ @{make_string} x)
(* SNIPPETEND *)
\<close>

ML \<open>
(* SNIPPET test-compute-degree *)
compute_degree @{term "VarP 0 * VarP 1 + ConstP 3"};
(* SNIPPETEND *)
\<close>

definition P :: "int mpoly" where
  "P \<equiv> VarP 0 + ConstP 3 + VarP 1 * VarP 2"

ML \<open>
(* SNIPPET compute-degree-example *)
val P_def : thm = @{thm P_def};
val P_def_term : term = Thm.prop_of P_def;
val (lhs, rhs) = Logic.dest_equals P_def_term;
@{print} compute_degree rhs;
(* SNIPPETEND *)

(* SNIPPET compute-degree-succinct *)
val (_, rhs) = @{thm P_def} |> Thm.prop_of |> Logic.dest_equals
(* SNIPPETEND *)
\<close>

ML\<open>
(* SNIPPET poly-degree0-command *)
fun poly_degree0_cmd (term_string : string) (lthy : local_theory) : local_theory =
  let
    val t : term = Syntax.read_term lthy term_string;
    val degree : int = compute_degree t;
    val _ = writeln (Int.toString degree);
  in lthy end;

Outer_Syntax.local_theory \<^command_keyword>\<open>poly_degree0\<close>
  "calculate the degree of a given polynomial term"
  (Parse.term >> poly_degree0_cmd)
(* SNIPPETEND *)
\<close>

(* SNIPPET run-poly-degree0 *)
poly_degree0 "ConstP 3 + VarP 0 * VarP 1"
(* SNIPPETEND *)
poly_degree0 "VarP 0 :: int mpoly"
poly_degree0 "VarP 0 + VarP 1 :: int mpoly"
poly_degree0 "VarP 0 * VarP 1 :: int mpoly"

end
