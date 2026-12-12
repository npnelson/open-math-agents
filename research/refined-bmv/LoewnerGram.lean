import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar Loewner matrix including the diagonal. Use the integral of
the pointwise supporting lines to obtain a supporting line for x^p.
Its slope must be the derivative, without differentiating the integral. -/

namespace RefinedBMVShift
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

def loewner (p x y : ℝ) :=
  if x = y then p * x ^ (p-1) else (x^p-y^p)/(x-y)

def positiveForm {ι : Type} [Fintype ι] (K : ι → ι → ℝ) : Prop :=
  ∀ z : ι → ℝ, 0 ≤ ∑ i, ∑ j, K i j * z i * z j

private def dk (p x y t : ℝ) := t^p / ((t+x)*(t+y))

private theorem dk_diff {x y t p : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y = (x-y)*dk p x y t := by
  unfold rpowIntegrand₀₁ dk
  field_simp
  ring

private theorem gram_data {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ μ : Measure ℝ, (∀ᵐ t ∂μ, 0 < t) ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      Integrable (dk p x y) μ ∧ loewner p x y = ∫ t, dk p x y t ∂μ := by
  obtain ⟨ν,hν⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  let μ := ν.restrict (Ioi 0)
  have ht : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hi (x : ℝ) (hx : 0 < x) : Integrable (fun t => rpowIntegrand₀₁ p t x) μ :=
    (hν x hx.le).1
  have hd (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Integrable (dk p x y) μ := by
    apply ((hi x hx).div_const x).mono' (by apply Measurable.aestronglyMeasurable; unfold dk; fun_prop)
    filter_upwards [ht] with t h
    rw [Real.norm_of_nonneg (show 0 ≤ dk p x y t by unfold dk; positivity)]
    unfold dk rpowIntegrand₀₁
    field_simp
    linarith only [mul_pos hx hy]
  have he (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x^p-y^p = (x-y)*(∫ t, dk p x y t ∂μ) := by
    rw [(hν x hx.le).2, (hν y hy.le).2, ← integral_sub (hi x hx) (hi y hy),
      ← integral_const_mul]
    exact integral_congr_ae (ht.mono fun _ h => dk_diff hx hy h)
  refine ⟨μ, ht, fun x y hx hy => ⟨hd x y hx hy, ?_⟩⟩
  unfold loewner
  split
  · next h =>
    subst y
    let d := ∫ t, dk p x x t ∂μ
    have hmax : IsLocalMax (fun y => y^p - y*d) x := by
      filter_upwards [lt_mem_nhds hx] with y hy
      change y^p - y*d ≤ x^p - x*d
      have hi' : (y-x)*(∫ t, dk p y x t ∂μ) ≤ (y-x)*d := by
        unfold d
        rw [← integral_const_mul, ← integral_const_mul]
        apply integral_mono_ae ((hd y x hy hx).const_mul _) ((hd x x hx hx).const_mul _)
        filter_upwards [ht] with t h
        unfold dk
        have hh : 0 < y := hy
        field_simp
        linarith only [sq_nonneg (y-x)]
      linarith only [hi', he y x hy hx]
    have hd' := hmax.hasDerivAt_eq_zero
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).sub
        ((hasDerivAt_id' x).mul_const d))
    change _ = d
    linarith only [hd']
  · next h =>
    exact (div_eq_iff (sub_ne_zero.mpr h)).2 ((he x y hx hy).trans (mul_comm _ _))


variable {ι : Type} [Fintype ι]

/-- Positivity for every real power in [0,1], with arbitrary repetitions. -/
theorem loewner_positive {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    positiveForm (fun i j => loewner p (x i) (x j)) := by
  intro z
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [loewner]
  rcases hp'.eq_or_lt with h'|h'
  · subst p
    have he (i j) : loewner 1 (x i) (x j) = 1 := by
      unfold loewner
      split
      · simp
      · next hn => simp [div_self (sub_ne_zero.mpr hn)]
    simp only [he, one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  obtain ⟨μ,ht,hμ⟩ := gram_data (show p ∈ Ioo 0 1 from ⟨h,h'⟩)
  let f := fun i j t => dk p (x i) (x j) t * z i * z j
  have hi (i j) : Integrable (f i j) μ :=
    (((hμ _ _ (hx i) (hx j)).1.mul_const _).mul_const _)
  have he (i j) : loewner p (x i) (x j) * z i * z j = ∫ t, f i j t ∂μ := by
    unfold f
    rw [(hμ _ _ (hx i) (hx j)).2, integral_mul_const, integral_mul_const]
  have hi' (i) : Integrable (fun t => ∑ j, f i j t) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [he, ← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => hi' i)]
  apply integral_nonneg_of_ae
  filter_upwards [ht] with t hpos
  have hh : 0 ≤ t^p * (∑ i, z i / (t+x i))^2 := by positivity
  refine le_of_le_of_eq hh ?_
  symm
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f dk
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

#print axioms loewner_positive
end
end RefinedBMVShift
