import MiddleStep
import Araki

/-! A conditional reduction to one analytic input, stated as a hypothesis. The word and matrix definitions are those of the
proposed statement in lefttosolve2/open-math-agents#217870. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

/-- The missing representation step. See PencilComparison for the precise
quadratic identity required for each smaller positive spectrum, and
LayerMeasure for the pushforward convention. This has no conclusion comparing
the word mean to a matrix power, trace exponential or spectral lower bound. -/
def WordRepresentation (d : ℕ) : Prop :=
  ∀ (n m : ℕ), 0 < n → n ≤ m → 2 ≤ m → ∀ (H K : CMatrix d),
    H.IsHermitian → K.IsHermitian →
    ∀ F : Frame H K (offset n m),
    ∃ (R : ℝ) (P : PencilData (F.U : CMatrix d) (L (offset n m) F.x) F.y R),
      weightedMoment (P.μ (fun i => Real.exp (F.y i))) m = averageTrace n m (exp H) (exp K)

def gap (n m : ℕ) := if n < m then (1/2:ℝ) else ((m:ℝ)+2)/(6*m:ℝ)

private theorem cases_offset {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m) :
    (n < m ∧ -1 < offset n m ∧ offset n m ≤ 0) ∨
    (n = m ∧ 0 < offset n m ∧ offset n m ≤ 1 ∧ ((m:ℝ)-1)*offset n m = 1) := by
  have h₁ : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : (0:ℝ) < (m:ℝ)-1 := by linarith
  unfold offset
  rcases h.eq_or_lt with he|hl
  · subst n
    right
    have hp : (m:ℝ)/((m:ℝ)-1)-1 = 1/((m:ℝ)-1) := by field_simp; ring
    rw [hp]
    exact ⟨rfl, by positivity, (div_le_iff₀ h₃).mpr (by linarith),
      mul_div_cancel₀ _ h₃.ne'⟩
  · have h₄ : (n:ℝ)+1 ≤ m := by exact_mod_cast hl
    left
    exact ⟨hl, by linarith only [div_pos h₁ h₃],
      sub_nonpos.mpr ((div_le_iff₀ h₃).mpr (by linarith))⟩

/-- Both a measure on thresholds and a direct layer integral can supply
the same finite comparison. -/
def IntegratedBound (d : ℕ) : Prop :=
  ∀ (n m : ℕ), 0 < n → n ≤ m → 2 ≤ m → ∀ (H K : CMatrix d),
    H.IsHermitian → K.IsHermitian → ∀ F : Frame H K (offset n m),
    spectralForm (F.U : CMatrix d) (L (offset n m) F.x) (integrated m F.y) ≤
      averageTrace n m (exp H) (exp K)

theorem WordRepresentation.integrated_bound (rep : WordRepresentation d) :
    IntegratedBound d := by
  intro n m hn h hm H K hH hK F
  obtain ⟨R,P,hP⟩ := rep n m hn h hm H K hH hK F
  exact (pencil_comparison P m hm).trans_eq hP

/-- The quantitative product bound retains all the slack from section 6. -/
theorem quantitative_of_integrated (rep : IntegratedBound d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  have hu := rotation_relations F.U
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans (add_le_add (product_le_middle (alt_proved d) n m hm F) (le_refl _)) ?_
  refine le_trans ?_ (rep n m hn h hm H K hH hK F)
  unfold gap
  rcases cases_offset hn h hm with ⟨hl,hp,hp'⟩|⟨he,hp,hp',hpm⟩
  · rw [if_pos hl]
    exact unequal_finite hu _ _ hp hp' hm' F.x F.y
  · rw [if_neg (not_lt.mpr he.ge)]
    exact equal_finite hu _ _ hp hp' hm' hpm F.x F.y

theorem ordered_of_integrated (rep : IntegratedBound d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  apply le_trans (exp_le_product (alt_proved d) hH hK n m (hn.trans_le h))
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_of_integrated rep hn h hm hH hK F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single, single_pair]

/-- The proposed target, conditional on IntegratedBound. -/
theorem general_of_integrated (d n m : ℕ) (_hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (rep : IntegratedBound d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  rcases le_total n m with h|h
  · exact ordered_of_integrated rep hn h hH hK
  · rw [exchange, add_comm (n • H)]
    exact ordered_of_integrated rep hm h hK hH

/-- The quantitative product bound retains all the slack from section 6. -/
theorem quantitative_of_inputs (rep : WordRepresentation d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) :=
  quantitative_of_integrated rep.integrated_bound hn h hm hH hK F

theorem ordered_of_inputs (rep : WordRepresentation d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) :=
  ordered_of_integrated rep.integrated_bound hn h hH hK

/-- The proposed target, conditional on WordRepresentation. -/
theorem general_of_inputs (d n m : ℕ) (_hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (rep : WordRepresentation d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_integrated d n m _hd hn hm H K hH hK rep.integrated_bound

/-- Unconditional product-to-exponential comparison in arbitrary dimension. -/
theorem exponential_le_product {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (n m : ℕ) (hm : 0 < m) :
    (exp (n • H + m • K)).trace.re ≤ testProduct H K n m :=
  exp_le_product (alt_proved d) hH hK n m hm

/-- The first noncommutative case of the proposed statement, without extra inputs. -/
theorem one_each {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (H+K)).trace.re ≤ averageTrace 1 1 (exp H) (exp K) := by
  have h := exponential_le_product hH hK 1 1 Nat.one_pos
  rw [one_smul, one_smul, product_single] at h
  rw [single_pair]
  exact h

#print axioms exponential_le_product
#print axioms one_each
#print axioms quantitative_of_inputs
#print axioms general_of_inputs
end
end RefinedBMVShift
