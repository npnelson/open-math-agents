import BasisTransfer

/-! The two signs of the off-diagonal spectral weights. We use p=r-1
for both count orders after putting the smaller count first. -/
namespace RefinedBMVShift
open Real
noncomputable section
variable {ι : Type} [Fintype ι]

def roots (p : ℝ) (x : ι → ℝ) := fun i => rootT p (x i)

def L (p : ℝ) (x : ι → ℝ) (i j : ι) :=
  (2*avg (roots p x) i j + resolventGram p (x i) (x j))/(2+p)

omit [Fintype ι] in
theorem L_diag (p : ℝ) (hp : -1 < p) (x : ι → ℝ) (i : ι) :
    L p x i i = roots p x i ^ 2 := by
  unfold L avg roots resolventGram
  rw [if_pos rfl, div_eq_iff (show 2+p ≠ 0 by linarith)]
  ring

private theorem flip_gram (p x y : ℝ) :
    resolventGram p x y = loewner p (exp (-x)) (exp (-y)) * exp (-x) * exp (-y) := by
  unfold resolventGram loewner
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, if_pos rfl, ← exp_mul, rootT, pow_two, ← exp_add,
      mul_assoc p, ← exp_add, mul_assoc p, ← exp_add]
    congr 2
    ring
  · have hne : exp (-x) ≠ exp (-y) := fun he => h (neg_injective (exp_injective he))
    rw [if_neg h, if_neg hne, ← exp_mul, ← exp_mul, show -x*p = -p*x by ring,
      show -y*p = -p*y by ring, exp_neg x, exp_neg y]
    have hx := (exp_pos x).ne'
    have hy := (exp_pos y).ne'
    have he := sub_ne_zero.mpr (show exp x ≠ exp y from fun e => h (exp_injective e))
    have ha : (exp x)⁻¹ - (exp y)⁻¹ = -(exp x - exp y)/(exp x * exp y) := by
      field_simp
      ring
    rw [ha, div_div_eq_mul_div, div_neg, ← neg_div, ← neg_mul, neg_sub]
    field_simp

private theorem neg_gram (p x y : ℝ) :
    resolventGram p x y = -loewner (-p) (exp x) (exp y) := by
  unfold resolventGram loewner
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, if_pos rfl, ← exp_mul, rootT, pow_two, ← exp_add,
        neg_mul p, neg_neg]
    congr 2
    ring
  · rw [if_neg h, if_neg (fun e => h (exp_injective e)), ← exp_mul, ← exp_mul,
      show x * -p = -p*x by ring, show y * -p = -p*y by ring, ← neg_div, neg_sub]

theorem signed_weight {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p : ℝ) (hp : -1 < p) (x : ι → ℝ) (k l : ι) (hne : k ≠ l) :
    (2+p)*weight U (L p x) k l = weight U (fun i j => resolventGram p (x i) (x j)) k l := by
  have he (i j : ι) (c : ℝ) :
      (2+p)*(L p x i j*c) = 2*(avg (roots p x) i j*c) + resolventGram p (x i) (x j)*c := by
    unfold L
    rw [← mul_assoc, mul_div_cancel₀ _ (show 2+p ≠ 0 by linarith)]
    ring
  unfold weight
  simp only [Finset.mul_sum, he, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [show (∑ i, ∑ j, avg (roots p x) i j * innerR (proj U i j k) (proj U i j l)) = 0
    from weight_avg hu _ k l hne, mul_zero, zero_add]

theorem equal_sign {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (x : ι → ℝ) (k l : ι) (hne : k ≠ l) :
    0 ≤ weight U (L p x) k l := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2+p by linarith)
  rw [signed_weight hu p (by linarith) x k l hne]
  apply weight_pos
  intro z
  have h := loewner_positive hp.le hp' (fun i => exp (-x i)) (fun _ => exp_pos _)
    (fun i => exp (-x i)*z i)
  refine le_of_le_of_eq h ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [flip_gram]
  ring

theorem unequal_sign {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p : ℝ) (hp : -1 < p) (hp' : p ≤ 0) (x : ι → ℝ) (k l : ι) (hne : k ≠ l) :
    weight U (L p x) k l ≤ 0 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2+p by linarith)
  rw [signed_weight hu p hp x k l hne, mul_zero]
  have h := weight_pos (loewner_positive (neg_nonneg.mpr hp') (show -p ≤ 1 by linarith)
    (fun i => exp (x i)) (fun _ => exp_pos _)) U k l
  simp only [weight, neg_gram, neg_mul, Finset.sum_neg_distrib]
  exact neg_nonpos.mpr h

#print axioms equal_sign
#print axioms unequal_sign
end
end RefinedBMVShift
