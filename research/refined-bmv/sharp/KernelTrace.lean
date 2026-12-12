import KernelSplit

/-! Summing kernel contributions with the symmetric real trace of three
positive semidefinite matrices. The labels can have any finite cardinality. -/
namespace SharpBMV.Kernel
open Matrix NormedSpace RefinedBMVShift Finset Triangle
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

theorem trace_gram {X : CMatrix d} (hx : X.PosSemidef) {P : I → CMatrix d}
    (hp : ∀ i, (P i).PosSemidef) :
    Gram (fun i j => tri X (P i) (P j)) := by
  intro f
  let Y := ∑ i, f i • P i
  have hy : Y.IsHermitian := by
    unfold Y IsHermitian
    rw [conjTranspose_sum]
    exact sum_congr rfl fun i _ =>
      ((hp i).isHermitian.smul (show IsSelfAdjoint (f i) from rfl)).eq
  have h := twice hx hy
  unfold tri Y at h
  have he : X * (∑ i, f i • P i) = ∑ i, X * (f i • P i) := by rw [Matrix.mul_sum]
  rw [he,Matrix.sum_mul,trace_sum,Complex.re_sum] at h
  refine h.trans_eq (sum_congr rfl ?_)
  intro i _
  rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  simp only [tri,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul]
  ring

theorem rotate (w : I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, w j k i) = ∑ i, ∑ j, ∑ k, w i j k := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

theorem triple_sum (f : I → I → I → ℝ) :
    ∑ g : Fin 3 → I, f (g 0) (g 1) (g 2) =
    ∑ i, ∑ j, ∑ k, f i j k := by
  let e : (I × I × I) ≃ (Fin 3 → I) :=
    { toFun := fun p => ![p.1,p.2.1,p.2.2]
      invFun := fun g => (g 0,g 1,g 2)
      left_inv := by intro p; rfl
      right_inv := by intro g; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  rfl

theorem unrestricted_sum {P : I → CMatrix d} (hp : ∀ i, (P i).PosSemidef)
    {a : I → ℝ} (ha : ∀ i, 0 < a i) :
    0 ≤ ∑ f : Fin 3 → I,
      F (a (f 0)) (a (f 1)) (a (f 2)) * tri (P (f 0)) (P (f 1)) (P (f 2)) := by
  let w := fun i j k => tri (P i) (P j) (P k) * part (a i) (a j) (a k)
  have h : 0 ≤ ∑ i, ∑ j, ∑ k, w i j k :=
    sum_nonneg fun i _ => part_good (ha i) a ha _ (trace_gram (hp i) hp)
  have h₁ : 0 ≤ ∑ i, ∑ j, ∑ k, w j k i := by rw [rotate w]; exact h
  have h₂ : 0 ≤ ∑ i, ∑ j, ∑ k, w k i j := by
    rw [rotate (fun i j k => w j k i)]
    exact h₁
  have he (i j k : I) : F (a i) (a j) (a k) * tri (P i) (P j) (P k) =
      w i j k + w j k i + w k i j := by
    unfold w
    rw [split_three (ha i) (ha j) (ha k),rot (P k) (P i) (P j),rot (P j) (P k) (P i)]
    ring
  rw [triple_sum (fun i j k => F (a i) (a j) (a k) * tri (P i) (P j) (P k))]
  simp only [he,sum_add_distrib]
  exact add_nonneg (add_nonneg h h₁) h₂

#print axioms unrestricted_sum
end
end SharpBMV.Kernel
