import UpperRay
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

open scoped ComplexOrder

theorem upper_limit {t : ℝ} (hb : B.PosDef) (ha : ∀ i, a i ≠ t)
    (hr : quotientRoots (inverseCut a t) B r)
    (ht : ∀ i, Tendsto (scaled r i) (cobounded ℂ) (𝓝 (↑((a i-t)⁻¹):ℂ))) :
    upperChoice r a t := by
  let D := diagR (fun i => a i - t)
  have hd : D.IsHermitian := by
    unfold D diagR
    simp [IsHermitian]
  have hi : D * inverseCut a t = 1 := by
    unfold D inverseCut diagR
    rw [diagonal_mul_diagonal]
    have e : (fun i => (↑(a i-t) : ℂ) * ↑((a i-t)⁻¹)) = (fun _ => (1:ℂ)) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (ha i)), Complex.ofReal_one]
    rw [e, diagonal_one]
  have he : ∀ᶠ z in cobounded ℂ, ∀ i, 0 < (scaled r i z).re ↔ t < a i := by
    refine eventually_all.mpr fun i => ?_
    have h : Tendsto (fun z => (scaled r i z).re) (cobounded ℂ) (𝓝 ((a i-t)⁻¹)) :=
      (Complex.continuous_re.tendsto _).comp (ht i)
    rcases (ha i).lt_or_gt with ha'|ha'
    · have hn : (a i-t)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ha')
      filter_upwards [h.eventually (gt_mem_nhds hn)] with z hz
      exact iff_of_false (not_lt_of_ge hz.le) (not_lt_of_ge ha'.le)
    · have hp : 0 < (a i-t)⁻¹ := inv_pos.mpr (sub_pos.mpr ha')
      filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz
      exact iff_of_true hz ha'
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp ((upper_ray hb hi hd hr).and he)
  refine ⟨R,fun z hz hu i => ?_⟩
  obtain ⟨h1,h2⟩ := @hR z hu.le
  exact (h1 hz i).trans (h2 i)

#print axioms upper_limit
end
end RefinedBMVShift
