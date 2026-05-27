theory Getting_Started 
  imports Setup
begin

(* SNIPPET polynomial-example *)
definition P :: "int mpoly" where
  "P \<equiv> VarP 1 ^ 2 * VarP 2 + VarP 0 + ConstP 3"
(* SNIPPETEND *)

(* SNIPPET happy-birthday *)
ML\<open>
  writeln "happy birthday"
\<close>
(* SNIPPETEND *)

ML\<open>
val t = @{term "(x :: int)"};


(* SNIPPET one-plus-x-antiquotation *)
val t = @{term "1 + (x :: nat)"};
(* SNIPPETEND *)
\<close>

end