theory Setup 
  imports Diophantine_Universal_Pairs.Total_Degree
begin

definition ConstP :: "'a::zero \<Rightarrow> 'a mpoly" where 
  "ConstP \<equiv> Const"

lemma total_degree_ConstP[simp]: "total_degree (ConstP x) = 0"
  unfolding ConstP_def by simp

definition VarP :: "nat \<Rightarrow> 'a::{zero, one} mpoly" where 
  "VarP \<equiv> Var"

find_theorems "total_degree (Var _)"

lemma total_degree_VarP[simp]: 
  "total_degree ((VarP v):: 'a::comm_semiring_1 mpoly) = 1"
  unfolding VarP_def by simp

end