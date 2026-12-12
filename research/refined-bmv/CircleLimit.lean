import JensenLoss
import Mathlib.Analysis.Calculus.DSlope

/-! Limit of the weighted circle formula with h = 1/R.
The eigenvalues may move. No separation from the imaginary axis is required. -/
namespace RefinedBMVShift
open Filter Real Topology
noncomputable section

def scaledLog (h : ℝ) (z : ℂ) : ℝ := Real.log ‖1 + (h:ℂ)*z‖ / h

private theorem scaledLog_eq {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    scaledLog h z = (z.re + h/2 * ‖z‖^2) * dslope Real.log 1 (‖1 + (h:ℂ)*z‖^2) := by
  let x := ‖1 + (h:ℂ)*z‖^2
  have he : x-1 = 2*h*(z.re + h/2*‖z‖^2) := by
    simp only [x, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have ht := sub_smul_dslope Real.log 1 x
  rw [smul_eq_mul, Real.log_one, sub_zero, he] at ht
  unfold x at ht
  rw [Real.log_pow] at ht
  push_cast at ht
  unfold scaledLog
  rw [div_eq_iff hh]
  linarith

theorem scaledLog_limit {α : Type*} {L : Filter α} {h : α → ℝ} {z : α → ℂ} {w : ℂ}
    (ht : Tendsto h L (𝓝 0)) (hn : ∀ᶠ i in L, h i ≠ 0) (hz : Tendsto z L (𝓝 w)) :
    Tendsto (fun i => scaledLog (h i) (z i)) L (𝓝 w.re) := by
  have hs : ContinuousAt (dslope Real.log 1) 1 :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
  have hv : Tendsto (fun i => ‖1 + (h i:ℂ)*z i‖^2) L (𝓝 1) := by
    simpa using (((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul hz).const_add
      (1:ℂ)).norm.pow 2
  have hh := ((Complex.continuous_re.continuousAt.tendsto.comp hz).add
    ((ht.div_const 2).mul (hz.norm.pow 2))).mul (hs.tendsto.comp hv)
  simp only [zero_div,zero_mul,add_zero,dslope_same,Real.deriv_log,inv_one,mul_one] at hh
  exact hh.congr' (hn.mono fun i hi => (scaledLog_eq hi (z i)).symm)

variable {d : ℕ}

def circleExpression (h : ℝ) (e r : Fin d → ℂ) :=
  (∑ j, scaledLog h (e j)) + (∑ j, max 0 (scaledLog h (-r j))) -
    ∑ j, max (scaledLog h (e j)) (scaledLog h (-e j))

theorem circleExpression_limit {α : Type*} {L : Filter α} {h : α → ℝ}
    (ht : Tendsto h L (𝓝 0)) (hn : ∀ᶠ i in L, h i ≠ 0)
    (e : Fin d → ℂ) {r : α → Fin d → ℂ} {v : Fin d → ℝ}
    (hr : ∀ j, Tendsto (fun i => r i j) L (𝓝 ((2:ℂ)*(v j:ℂ))))
    (he : ∑ j, (e j).re = ∑ j, v j) :
    Tendsto (fun i => circleExpression (h i) e (r i)) L
      (𝓝 ((∑ j, |v j|) - ∑ j, |(e j).re|)) := by
  have ha (w : ℂ) := scaledLog_limit ht hn (tendsto_const_nhds (x := w))
  have hb := (tendsto_finsetSum Finset.univ fun j _ => ha (e j)).add
    (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_const_nhds (x := (0:ℝ))).max (scaledLog_limit ht hn (hr j).neg))
  have hc := hb.sub (tendsto_finsetSum Finset.univ fun j _ => (ha (e j)).max (ha (-e j)))
  have hab (x : ℝ) : x + max 0 (-(2*x)) = |x| := by
    rw [abs_eq_max_neg]
    grind
  simpa only [circleExpression, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero, he, ← Finset.sum_add_distrib,
    hab, ← abs_eq_max_neg] using hc

#print axioms circleExpression_limit
end
end RefinedBMVShift
