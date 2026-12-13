import FourFinal

/-! The complete homogeneous polynomial at the 35 gap patterns. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

theorem count : mass 4 4 = 35 := by
  have h₀ := recurrence (m:=4) (by decide) 0
  have h₁ := recurrence (m:=4) (by decide) 1
  have h₂ := recurrence (m:=4) (by decide) 2
  have h₃ := recurrence (m:=4) (by decide) 3
  norm_num [show mass 4 0 = 1 by simp [mass,gaps_zero]] at h₀ h₁ h₂ h₃
  linarith

set_option maxHeartbeats 4000000 in
private theorem patterns : gaps 4 4 =
    {![0,0,0,4],![0,0,1,3],![0,0,2,2],![0,0,3,1],![0,0,4,0],![0,1,0,3],
    ![0,1,1,2],![0,1,2,1],![0,1,3,0],![0,2,0,2],![0,2,1,1],![0,2,2,0],
    ![0,3,0,1],![0,3,1,0],![0,4,0,0],![1,0,0,3],![1,0,1,2],![1,0,2,1],
    ![1,0,3,0],![1,1,0,2],![1,1,1,1],![1,1,2,0],![1,2,0,1],![1,2,1,0],
    ![1,3,0,0],![2,0,0,2],![2,0,1,1],![2,0,2,0],![2,1,0,1],![2,1,1,0],
    ![2,2,0,0],![3,0,0,1],![3,0,1,0],![3,1,0,0],![4,0,0,0]} := by
  have h : (gaps 4 4).card = 35 := by
    have hc := count
    unfold mass at hc
    exact_mod_cast hc
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,Fin.sum_univ_succ]
  · rw [h]
    decide

def complete (a b c e : ℝ) :=
  e^4 + c*e^3 + c^2*e^2 + c^3*e + c^4 + b*e^3 +
    b*c*e^2 + b*c^2*e + b*c^3 + b^2*e^2 + b^2*c*e + b^2*c^2 +
    b^3*e + b^3*c + b^4 + a*e^3 + a*c*e^2 + a*c^2*e +
    a*c^3 + a*b*e^2 + a*b*c*e + a*b*c^2 + a*b^2*e + a*b^2*c +
    a*b^3 + a^2*e^2 + a^2*c*e + a^2*c^2 + a^2*b*e + a^2*b*c +
    a^2*b^2 + a^3*e + a^3*c + a^3*b + a^4

set_option maxHeartbeats 3000000 in
private theorem enumerate (x : Fin 4 → ℝ) :
    H 4 x = Real.exp (dot ![0,0,0,4] x) +
      Real.exp (dot ![0,0,1,3] x) +
      Real.exp (dot ![0,0,2,2] x) +
      Real.exp (dot ![0,0,3,1] x) +
      Real.exp (dot ![0,0,4,0] x) +
      Real.exp (dot ![0,1,0,3] x) +
      Real.exp (dot ![0,1,1,2] x) +
      Real.exp (dot ![0,1,2,1] x) +
      Real.exp (dot ![0,1,3,0] x) +
      Real.exp (dot ![0,2,0,2] x) +
      Real.exp (dot ![0,2,1,1] x) +
      Real.exp (dot ![0,2,2,0] x) +
      Real.exp (dot ![0,3,0,1] x) +
      Real.exp (dot ![0,3,1,0] x) +
      Real.exp (dot ![0,4,0,0] x) +
      Real.exp (dot ![1,0,0,3] x) +
      Real.exp (dot ![1,0,1,2] x) +
      Real.exp (dot ![1,0,2,1] x) +
      Real.exp (dot ![1,0,3,0] x) +
      Real.exp (dot ![1,1,0,2] x) +
      Real.exp (dot ![1,1,1,1] x) +
      Real.exp (dot ![1,1,2,0] x) +
      Real.exp (dot ![1,2,0,1] x) +
      Real.exp (dot ![1,2,1,0] x) +
      Real.exp (dot ![1,3,0,0] x) +
      Real.exp (dot ![2,0,0,2] x) +
      Real.exp (dot ![2,0,1,1] x) +
      Real.exp (dot ![2,0,2,0] x) +
      Real.exp (dot ![2,1,0,1] x) +
      Real.exp (dot ![2,1,1,0] x) +
      Real.exp (dot ![2,2,0,0] x) +
      Real.exp (dot ![3,0,0,1] x) +
      Real.exp (dot ![3,0,1,0] x) +
      Real.exp (dot ![3,1,0,0] x) +
      Real.exp (dot ![4,0,0,0] x) := by
  unfold H
  rw [patterns]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

set_option maxHeartbeats 3000000 in
theorem complete_eval (x : Fin 4 → ℝ) :
    H 4 x = complete (Real.exp (x 0)) (Real.exp (x 1)) (Real.exp (x 2)) (Real.exp (x 3)) := by
  rw [enumerate]
  simp only [dot,K,Fin.sum_univ_succ,cons_val_succ,cons_val_zero,Real.exp_add,Real.exp_nat_mul]
  norm_num [complete]
  rw [show (2:Fin 3).succ = 3 by rfl]
  ring

end
end SharpBMV.EqualFour
