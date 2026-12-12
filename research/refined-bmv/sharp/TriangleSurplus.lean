import TriangleTrace

/-! Evaluate the gap average using its ten weak compositions. -/
namespace SharpBMV.Triangle
open Matrix NormedSpace RefinedBMVShift Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

set_option maxHeartbeats 2400000 in
private theorem gaps_three : gaps 3 3 =
    {![0,0,3],![0,1,2],![0,2,1],![0,3,0],![1,0,2],![1,1,1],![1,2,0],![2,0,1],![2,1,0],![3,0,0]} := by
  ext k
  simp [Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ]
  omega

set_option maxHeartbeats 1200000 in
private theorem gap_sum (x : Fin 3 → ℝ) :
    H 3 x = Real.exp (dot ![0,0,3] x) +
      Real.exp (dot ![0,1,2] x) +
      Real.exp (dot ![0,2,1] x) +
      Real.exp (dot ![0,3,0] x) +
      Real.exp (dot ![1,0,2] x) +
      Real.exp (dot ![1,1,1] x) +
      Real.exp (dot ![1,2,0] x) +
      Real.exp (dot ![2,0,1] x) +
      Real.exp (dot ![2,1,0] x) +
      Real.exp (dot ![3,0,0] x) := by
  unfold H
  rw [gaps_three]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

private theorem omitted_three (x : Fin 3 → ℝ) :
    Y (3/2) x =
      (Real.exp (x 0/2))^3*(Real.exp (x 1/2))^3 +
      (Real.exp (x 0/2))^3*(Real.exp (x 2/2))^3 +
      (Real.exp (x 1/2))^3*(Real.exp (x 2/2))^3 := by
  unfold Y omitExp
  simp only [Fin.sum_univ_three,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

set_option maxHeartbeats 1800000 in
theorem surplus_three (x : Fin 3 → ℝ) : surplus 3 x =
    F (Real.exp (x 0/2)) (Real.exp (x 1/2)) (Real.exp (x 2/2))/10 := by
  have hm : mass 3 3 = 10 := by rw [mass,gaps_three]; norm_cast
  have he (u : ℝ) : Real.exp u = (Real.exp (u/2))^2 := by
    rw [sq,← Real.exp_add,add_halves]
  have ho : Y ((3:ℕ) / ((3:ℕ)-1:ℝ)) x = Y (3/2) x := by norm_num
  rw [surplus,hm,gap_sum,ho,omitted_three]
  simp only [dot,K,Fin.sum_univ_three,show (2 : Fin 3) = (1 : Fin 2).succ from rfl,cons_val_succ,cons_val_one,cons_val_zero,Real.exp_add,Real.exp_nat_mul]
  norm_num [geometric,factor,probZero,F,Fin.sum_univ_three,Real.exp_add]
  rw [he (x 0),he (x 1),he (x 2)]
  ring

#print axioms surplus_three
end
end SharpBMV.Triangle
