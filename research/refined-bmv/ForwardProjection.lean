import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-! Transfer a continuous decreasing test through a smooth projection.
Two forward differences of its second primitive admit pointwise bounds
by shifted copies of the original test. -/
namespace RefinedBMVShift
open MeasureTheory Set
noncomputable section

def fwd (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h)-f x)/h
def delta2 (h : ℝ) (f : ℝ → ℝ) := fwd h (fwd h f)

theorem fwd_deriv {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x) (h x : ℝ) :
    HasDerivAt (fwd h f) (fwd h g x) x :=
  (((hg (x+h)).comp_add_const x h).sub (hg x)).div_const h

theorem delta_deriv {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x) (h x : ℝ) :
    HasDerivAt (delta2 h f) (delta2 h g x) x :=
  fwd_deriv (fwd_deriv hg h) h x

theorem fwd_value {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x)
    {h : ℝ} (hh : 0 < h) (x : ℝ) : ∃ t ∈ Ioo x (x+h), g t = fwd h f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  simpa only [add_sub_cancel_left, fwd] using
    exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right x hh) hc.continuousOn (fun t _ => hg t)

theorem delta_value {f g j : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x)
    (hj : ∀ x, HasDerivAt g (j x) x) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ t ∈ Ioo x (x+h+h), j t = delta2 h f x := by
  obtain ⟨v,hv,he⟩ := fwd_value (fwd_deriv hg h) hh x
  obtain ⟨t,ht,ht'⟩ := fwd_value hj hh v
  exact ⟨t, ⟨hv.1.trans ht.1,ht.2.trans (by linarith [hv.2])⟩,ht'.trans he⟩

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

variable {ι : Type} [Fintype ι] {ζ : Measure (ℝ × ℝ)} {s : ℝ} {e a : ι → ℝ}

def SmoothLine (ζ : Measure (ℝ × ℝ)) (s : ℝ) (e a : ι → ℝ) : Prop :=
  ∀ f g j : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) → (∀ x, HasDerivAt g (j x) x) →
    Continuous j → (∫ z, j (s*z.1+z.2) ∂ζ) = (∑ i, f (e i)) - ∑ i, f (a i)

theorem delta_line (proj : SmoothLine ζ s e a) {j : ℝ → ℝ} (hc : Continuous j)
    (hm : Antitone j) {h : ℝ} (hh : 0 < h) :
    (∑ i, j (e i+h+h)) - (∑ i, j (a i)) ≤ (∫ z, delta2 h j (s*z.1+z.2) ∂ζ) ∧
    (∫ z, delta2 h j (s*z.1+z.2) ∂ζ) ≤ (∑ i, j (e i)) - ∑ i, j (a i+h+h) := by
  have hj := prim_deriv hc
  have hg := prim_deriv (show Continuous (prim j) from
    continuous_iff_continuousAt.mpr fun x => (hj x).continuousAt)
  have ht : Continuous (delta2 h j) := by unfold delta2 fwd; fun_prop
  rw [proj _ _ _ (delta_deriv hg h) (delta_deriv hj h) ht]
  have hb (x : ℝ) : j (x+h+h) ≤ delta2 h (prim (prim j)) x ∧ delta2 h (prim (prim j)) x ≤ j x := by
    obtain ⟨t,ht,he⟩ := delta_value hg hj hh x
    rw [← he]
    exact ⟨hm ht.2.le, hm ht.1.le⟩
  exact ⟨sub_le_sub (Finset.sum_le_sum fun _ _ => (hb _).1) (Finset.sum_le_sum fun _ _ => (hb _).2),
    sub_le_sub (Finset.sum_le_sum fun _ _ => (hb _).2) (Finset.sum_le_sum fun _ _ => (hb _).1)⟩

#print axioms delta_line
end
end RefinedBMVShift
