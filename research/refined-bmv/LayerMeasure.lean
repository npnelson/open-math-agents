import ClippingIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Push the density part forward by (a,b) ↦ a^r b with weight 2a^r.
An atom (a,b) contributes density 2 a^(-r) (a^r b-z)₊ on z>0.
Consequently all the upper tails are ordinary tails of a single measure.
This file handles the moment calculation for any such measure. -/
namespace RefinedBMVShift
open MeasureTheory Set
noncomputable section

def tail (μ : Measure ℝ) (u : ℝ) := μ.real (Ici u)

theorem tail_int (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    IntervalIntegrable (tail μ) volume 0 R := by
  have h : Antitone (tail μ) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  exact h.intervalIntegrable

private theorem tail_swap (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ z ∂μ, z ∈ Icc 0 R) (d : ℕ) :
    (∫ u in (0:ℝ)..R, u^d * tail μ u) = (∫ z, z^(d+1) ∂μ)/(d+1:ℝ) := by
  let ν := volume.restrict (Ioc (0:ℝ) R)
  let F := fun u z : ℝ => if u ≤ z then u^d else 0
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    have h₁ : Integrable (fun u : ℝ => u^d) ν :=
      ((continuous_pow d).intervalIntegrable 0 R).1
    have h₂ : Integrable (fun z : ℝ × ℝ => z.1^d * (1:ℝ)) (ν.prod μ) :=
      h₁.mul_prod (integrable_const (1:ℝ))
    have he : Function.uncurry F =
        {z : ℝ × ℝ | z.1 ≤ z.2}.indicator (fun z => z.1^d * (1:ℝ)) := by
      funext z
      simp [Function.uncurry, F, Set.indicator]
    rw [he]
    exact h₂.indicator (show MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} from
        measurableSet_le measurable_fst measurable_snd)
  have h₁ (u : ℝ) : u^d * tail μ u = ∫ z, F u z ∂μ := by
    have he : F u = (Ici u).indicator (fun _ => u^d) := by ext; simp [F, Set.indicator]
    rw [he, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
    rfl
  have h₂ (z : ℝ) (hz : z ∈ Icc 0 R) : (∫ u, F u z ∂ν) = z^(d+1)/(d+1:ℝ) := by
    have he : (fun u => F u z) = (Iic z).indicator (fun u => u^d) := by
      ext; simp [F, Set.indicator]
    rw [he, integral_indicator measurableSet_Iic]
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hz.2,
        ← intervalIntegral.integral_of_le hz.1, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero]
  rw [intervalIntegral.integral_of_le hR]
  simp_rw [h₁]
  rw [integral_integral_swap hi, ← integral_div]
  exact integral_congr_ae (hs.mono fun z hz => h₂ z hz)

def weightedMoment (μ : Measure ℝ) (m : ℕ) :=
  (m:ℝ)*(m-1:ℝ)/2 * ∫ z, z^(m-2) ∂μ

theorem layer_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ z ∂μ, z ∈ Icc 0 R) (m : ℕ) (hm : 2 ≤ m) :
    layer m R (tail μ) = weightedMoment μ m := by
  unfold layer weightedMoment
  split
  · next h =>
    subst m
    have h₀ : tail μ 0 = ∫ _ : ℝ, (1:ℝ) ∂μ := by
      unfold tail
      rw [← integral_indicator_one measurableSet_Ici]
      exact integral_congr_ae (hs.mono fun z hz => Set.indicator_of_mem
        (show z ∈ Ici 0 from hz.1) (1 : ℝ → ℝ))
    norm_num [h₀]
  · next h =>
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [show m = d+3 by omega, Nat.add_sub_cancel, tail_swap μ R hR hs,
        show d+3-2 = d+1 by omega]
    push_cast
    field_simp
    ring

#print axioms layer_tail
end
end RefinedBMVShift
