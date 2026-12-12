import KernelSigns

/-! The finite stage of the proof, starting with the integrated right
side of (6). x and y are the logarithms of the spectra of A and C.
The sum is over ordered pairs, so no multiplicity factors are implicit. -/
namespace RefinedBMVShift
open Real
noncomputable section
variable {ι : Type} [Fintype ι]

def halfPowers (m : ℝ) (y : ι → ℝ) := fun k => exp (m*y k/2)

def pairMoment (m l k : ℝ) :=
  (m*exp ((m-1)*l+k) - (m-2)*exp (m*l))/2

def integrated (m : ℝ) (y : ι → ℝ) (k l : ι) :=
  pairMoment m (max (y k) (y l)) (min (y k) (y l))

def middle (U : ι → ι → ℂ) (a v : ι → ℝ) :=
  entryForm U (fun i j => a i * a j) v

def energy (U : ι → ι → ℂ) (a v : ι → ℝ) :=
  entryForm U (fun i j => (a i - a j)^2) v

private theorem pair_bounds (m l k : ℝ) (hm : 2 ≤ m) :
    let a := exp (m*l/2)
    let b := exp (m*k/2)
    let d := (a^2+b^2)/2
    d+(m-1)*(a*b-d) ≤ pairMoment m l k ∧ pairMoment m l k ≤ d := by
  dsimp only
  have h₁ : exp (m*l) = exp (m*l/2)^2 := by
    rw [pow_two, ← exp_add, show m*l/2+m*l/2 = m*l by ring]
  have h₂ : exp (m*k) = exp (m*k/2)^2 := by
    rw [pow_two, ← exp_add, show m*k/2+m*k/2 = m*k by ring]
  have h₃ := mul_le_mul_of_nonneg_left (tangent (m*l) ((m-1)*l+k))
    (show 0 ≤ m-1 by linarith)
  have h₄ := tangent (m*k) ((m-1)*l+k)
  have h₅ := pair_loss m l k hm
  unfold pairMoment
  rw [h₁] at h₃ ⊢
  rw [h₂] at h₄
  rw [h₁, h₂] at h₅
  constructor
  · linarith only [h₅]
  · linarith only [h₃, h₄]

omit [Fintype ι] in
private theorem sorted_bounds (m : ℝ) (hm : 2 ≤ m) (y : ι → ℝ) (k l : ι) :
    let v := halfPowers m y
    avg v k l + (m-1)*(v k*v l-avg v k l) ≤ integrated m y k l ∧
      integrated m y k l ≤ avg v k l := by
  unfold integrated avg halfPowers
  rcases le_total (y l) (y k) with h|h
  · rw [max_eq_left h, min_eq_right h]
    exact pair_bounds m _ _ hm
  · rw [max_eq_right h, min_eq_left h]
    dsimp only
    rw [add_comm (exp (m*y k/2)^2), mul_comm (exp (m*y k/2))]
    exact pair_bounds m _ _ hm

private theorem interpolate {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p m b : ℝ) (hp : -1 < p) (hm : 2 ≤ m) (x y : ι → ℝ)
    (hb : (p ≤ 0 ∧ b = 0) ∨ (0 < p ∧ p ≤ 1 ∧ b = m-1)) :
    let a := roots p x
    let v := halfPowers m y
    entryForm U (avg a) v + b*(entryForm U (L p x) v - entryForm U (avg a) v) ≤
      spectralForm U (L p x) (integrated m y) := by
  let v := halfPowers m y
  have hd := diagonal_transfer hu (L p x) (roots p x) v (L_diag p hp x)
  change entryForm U (avg (roots p x)) v + b * (entryForm U (L p x) v - _) ≤ _
  rw [← hd, ← entry_eq]
  unfold spectralForm
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro l _
  have h := sorted_bounds m hm y k l
  dsimp only at h
  by_cases hkl : k = l
  · subst l
    have he : integrated m y k k = avg v k k := by
      have ha : v k * v k = avg v k k := by unfold avg; ring
      change avg v k k + (m-1)*(v k*v k-avg v k k) ≤ _ ∧ _ ≤ avg v k k at h
      rw [ha, sub_self, mul_zero, add_zero] at h
      exact le_antisymm h.2 h.1
    rw [he, show v k*v k = avg v k k by unfold avg; ring]
    linarith
  rcases hb with ⟨hn, hb⟩ | ⟨he,hp',hb⟩
  · rw [hb, zero_mul, add_zero]
    exact mul_le_mul_of_nonpos_left h.2 (unequal_sign hu p hp hn x k l hkl)
  · rw [hb]
    have ht := mul_le_mul_of_nonneg_left h.1 (equal_sign hu p he hp' x k l hkl)
    change weight U (L p x) k l * (avg v k l + (m-1)*(v k*v l-avg v k l)) ≤ _ at ht
    linarith only [ht]

private theorem charge (U : ι → ι → ℂ) (a v : ι → ℝ) (D : ι → ι → ℝ) (b c : ℝ)
    (h : ∀ i j, a i*a j+c*(a i-a j)^2 ≤ avg a i j+b*(D i j-avg a i j)) :
    middle U a v + c*energy U a v ≤
      entryForm U (avg a) v + b*(entryForm U D v - entryForm U (avg a) v) := by
  unfold middle energy entryForm
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  linarith only [mul_le_mul_of_nonneg_right (h i j) (Complex.normSq_nonneg (component U v i j))]

/-- Section 5 after moment integration, including r = 1. -/
theorem unequal_finite {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p m : ℝ) (hp : -1 < p) (hp' : p ≤ 0) (hm : 2 ≤ m) (x y : ι → ℝ) :
    middle U (roots p x) (halfPowers m y) + (1/2)*energy U (roots p x) (halfPowers m y) ≤
      spectralForm U (L p x) (integrated m y) := by
  refine le_trans (charge U _ _ (L p x) 0 _ ?_)
    (interpolate hu p m 0 hp hm x y (.inl ⟨hp',rfl⟩))
  intro i j
  unfold avg
  exact le_of_eq (by ring)

/-- Section 6 with the improved constant, before the trace comparison. -/
theorem equal_finite {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p m : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hm : 2 ≤ m) (hpm : (m-1)*p = 1)
    (x y : ι → ℝ) :
    middle U (roots p x) (halfPowers m y) +
      ((m+2)/(6*m))*energy U (roots p x) (halfPowers m y) ≤
      spectralForm U (L p x) (integrated m y) := by
  refine le_trans (charge U _ _ (L p x) (m-1) _ ?_)
    (interpolate hu p m (m-1) (by linarith) hm x y (.inr ⟨hp,hp',rfl⟩))
  intro i j
  have hs := sharp_kernel p (x i) (x j) hp hp'
  have h₁ : m*p = 1+p := by linarith only [hpm]
  have hh : 3*m*(avg (roots p x) i j - L p x i j) ≤
      (roots p x i - roots p x j)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*p*(2+p) by positivity)
    unfold L
    rw [show ∀ a R : ℝ, 2*p*(2+p)*(3*m*(a-(2*a+R)/(2+p))) = 6*(m*p)*(p*a-R) by
      intro a R
      field_simp
      ring, h₁]
    unfold avg roots
    linarith only [hs]
  apply le_of_mul_le_mul_left _ (show 0 < 6*m by linarith)
  have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ m-1 by linarith)
  rw [mul_add, ← mul_assoc (6*m) ((m+2)/(6*m)), mul_div_cancel₀ _ (show 6*m ≠ 0 by linarith)]
  unfold avg at ht ⊢
  linarith only [ht]

#print axioms unequal_finite
#print axioms equal_finite
end
end RefinedBMVShift
