import ForwardProjection
import Mathlib.MeasureTheory.Integral.Prod

/-! The two applications of dominated convergence use unrelated bounds.
Here the majorant is the sum of the two original pencil traces. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

abbrev slopes := volume.restrict (Ioi (0:ℝ))
variable {ι : Type} [Fintype ι] {ζ : Measure (ℝ × ℝ)}
  {e a : ℝ → ι → ℝ} {J : ℝ → ℝ → ℝ} {h : ℕ → ℝ}

def lineSum (J : ℝ → ℝ → ℝ) (e : ℝ → ι → ℝ) (s : ℝ) := ∑ i, J s (e s i)
def diffLine (J : ℝ → ℝ → ℝ) (h : ℝ) (s : ℝ) (z : ℝ × ℝ) := delta2 h (J s) (s*z.1+z.2)

private theorem sum_shift (J : ℝ → ℝ) (hj : Continuous J)
    (hl : Tendsto h atTop (𝓝 0)) (e : ι → ℝ) :
    Tendsto (fun n => ∑ i, J (e i+h n+h n)) atTop (𝓝 (∑ i, J (e i))) := by
  apply tendsto_finsetSum
  intro i _
  apply (hj.tendsto _).comp
  simpa using ((tendsto_const_nhds (x := e i)).add hl).add hl

theorem smooth_limit [IsFiniteMeasure ζ] (proj : ∀ s, 0 < s → SmoothLine ζ s (e s) (a s))
    (hc : ∀ s, 0 < s → Continuous (J s)) (hm : ∀ s, 0 < s → Antitone (J s))
    (hp : ∀ s, 0 < s → ∀ t, 0 ≤ J s t)
    (he : Integrable (lineSum J e) slopes) (ha : Integrable (lineSum J a) slopes)
    (hh : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hint : ∀ n, Integrable (Function.uncurry (diffLine J (h n))) (slopes.prod ζ)) :
    Tendsto (fun n => ∫ s, ∫ z, diffLine J (h n) s z ∂ζ ∂slopes) atTop
      (𝓝 ((∫ s, lineSum J e s ∂slopes) - ∫ s, lineSum J a s ∂slopes)) := by
  rw [← integral_sub he ha]
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (hint n).integral_prod_left.aestronglyMeasurable) (he.add ha)
  · intro n
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro s hs
    obtain ⟨l,r⟩ := delta_line (proj s hs) (hc s hs) (hm s hs) (hh n)
    have hn (v : ι → ℝ) : 0 ≤ ∑ i, J s (v i) := Finset.sum_nonneg fun _ _ => hp s hs _
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply, lineSum]
    constructor
    · exact le_trans (by linarith only [hn (e s), hn (fun i => a s i), hn (fun i => e s i+h n+h n)]) l
    · exact le_trans r (by linarith only [hn (a s), hn (fun i => a s i+h n+h n)])
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro s hs
    have l := (sum_shift (J s) (hc s hs) hl (e s)).sub
      (tendsto_const_nhds (x := ∑ i, J s (a s i)))
    have r := (tendsto_const_nhds (x := ∑ i, J s (e s i))).sub
      (sum_shift (J s) (hc s hs) hl (a s))
    exact l.squeeze r (fun n => (delta_line (proj s hs) (hc s hs) (hm s hs) (hh n)).1)
      (fun n => (delta_line (proj s hs) (hc s hs) (hm s hs) (hh n)).2)

#print axioms smooth_limit
end
end RefinedBMVShift
