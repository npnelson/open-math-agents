import PlaneLimit
import SlopeLimit
import TransferBound

/-! Transfer from a line marginal of a positive planar measure. No
smooth approximation, density of the planar measure or cutoff-null
assumption is needed. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Topology Real
noncomputable section
variable {d : ℕ} {r u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
  {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ]

theorem lower_marginal (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u) (hζ : InBox ζ)
    {x y : ℝ → Fin d → ℝ} (hx : Rays x) (hy : Rays y)
    (hm : ∀ s : ℝ, 0 < s → LineMarginal ζ s (x s) (y s)) :
    2 * (∫ z, planeCut r u z ∂ζ) =
      lo (betaKernel ν r) x u - lo (betaKernel ν r) y u := by
  have ht := (plane_limit hr hζ u).const_mul 2
  have hv := (cut_trace_tendsto hr hn hu.le hx).sub (cut_trace_tendsto hr hn hu.le hy)
  refine tendsto_nhds_unique (ht.congr' ?_) hv
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [plane_swap hr hn hu hζ hh', ← mul_sub,
    ← integral_sub (cut_trace_int hr hn hu.le hx hh') (cut_trace_int hr hn hu.le hy hh')]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  exact marginal_difference (hm s hs) (inner_integrable hr hn u hs) hh'

def atomPencil (a b : Fin d → ℝ) (s : ℝ) (i : Fin d) := s*a i + b i

theorem atom_rays {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Rays (atomPencil a b) where
  meas i := by unfold atomPencil; fun_prop
  floor i := ⟨a i,b i,ha i,hb i,fun _ _ => le_rfl⟩

theorem atom_lower (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u)
    {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    lo (betaKernel ν r) (atomPencil a b) u =
      ∑ i, (max (u - (a i)^r*b i) 0)^2/(a i)^r := by
  unfold lo pencilSum atomPencil
  rw [integral_finsetSum _ (fun i _ => ((square_data hr hn (ha i) (hb i) hu).1.const_mul 2))]
  exact Finset.sum_congr rfl fun i _ => square_hinge hr hn (ha i) (hb i) hu

theorem pinching_lower {p : ℝ} (hp : -1 < p) (hn : BinLaw (1+p) ν) (hu : 0 ≤ u)
    (hζ : InBox ζ) {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin d → ℝ} (hx : Rays x)
    (hm : ∀ s : ℝ, 0 < s → LineMarginal ζ s (x s) (atomPencil a b s)) :
    (∑ i, lowerTest p u (a i,b i)) + 2 * (∫ z, planeCut (1+p) u z ∂ζ) =
      lo (betaKernel ν (1+p)) x u := by
  have hr : 0 < 1+p := by linarith
  have he (i) : lowerTest p u (a i,b i) =
      (max (u-(a i)^(1+p)*b i) 0)^2/(a i)^(1+p) := by
    simp only [lowerTest, threshold, factor, Real.rpow_def_of_pos (ha i), mul_comm (1+p)]
  simp_rw [he]
  rcases hu.eq_or_lt with hz|hu
  · subst u
    have h₁ : (∫ z, planeCut (1+p) 0 z ∂ζ) = 0 := by
      obtain ⟨_,_,hs⟩ := hζ
      refine (integral_congr_ae ?_).trans (integral_zero (ℝ × ℝ) ℝ (μ := ζ))
      filter_upwards [hs] with z hz
      rw [planeCut, if_neg (not_lt.mpr (mul_nonneg (rpow_nonneg hz.1.1.le _) hz.2.1.le))]
    have h₂ (i) : max (0-(a i)^(1+p)*b i) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (mul_nonneg (rpow_nonneg (ha i).le _) (hb i).le))
    simp_rw [h₂]
    simp [h₁,lo,pencilSum,betaKernel]
  rw [lower_marginal hr hn hu hζ hx (atom_rays ha hb) hm, atom_lower hr hn hu ha hb]
  ring

#print axioms lower_marginal
#print axioms pinching_lower
end
end RefinedBMVShift
