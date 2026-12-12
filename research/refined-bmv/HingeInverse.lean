import Mathlib.Analysis.Calculus.Deriv.Inv
import HingeArc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Any continuous choice of an upper root is automatically smooth in
the interior. Use the complex inverse function theorem at the root, then
restrict the inverse to the real line. -/

namespace RefinedBMVShift
open Set Filter
open scoped Topology
noncomputable section

private def slopeAt (a b r u : ℝ) (w : ℂ) :=
  ((b:ℂ) * (w^2)^(r:ℂ) - u) / ((w^2)^(r:ℂ) * (w^2-a))

private theorem root_value {a b r u s : ℝ} {w : ℂ}
    (hi : 0 < (w^2).im)
    (he : (w^2)^(r:ℂ) * ((s:ℂ)*(w^2-a)-b) + u = 0) : slopeAt a b r u w = s := by
  have ht : w^2 ≠ (a:ℂ) := fun h => by rw [h, Complex.ofReal_im] at hi; exact lt_irrefl _ hi
  have hz : w^2 ≠ 0 := fun h => by rw [h, Complex.zero_im] at hi; exact lt_irrefl _ hi
  unfold slopeAt
  apply (div_eq_iff (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))
    (sub_ne_zero.mpr ht))).mpr
  linear_combination -he

private theorem simple {a b r s : ℝ} {t : ℂ} (hi : 0 < t.im) (hr : 0 < r) (hs : 0 < s) :
    (r:ℂ) * ((b:ℂ) - s * (t-a)) - s*t ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    add_zero, sub_zero, Complex.zero_im] at he
  have hh := mul_pos hr (mul_pos hs hi)
  linarith [mul_pos hs hi]

private theorem quotient_nz {t a b r u s v k d : ℂ}
    (ht : t ≠ a) (hv : v ≠ 0) (hk : k ≠ 0) (hd : d ≠ 0)
    (he : v*(s*(t-a)-b)+u=0) (hs : r*(b-s*(t-a))-s*t ≠ 0)
    (hvk : k*t=v) :
    (b*(r*k*d)* (v*(t-a)) - (b*v-u)*(r*k*d*(t-a) + v*d))/(v*(t-a))^2 ≠ 0 := by
  have hz : b*v-u=s*(v*(t-a)) := by linear_combination -he
  rw [hz]
  apply div_ne_zero _ (pow_ne_zero _ (mul_ne_zero hv (sub_ne_zero.mpr ht)))
  have heq : b*(r*k*d)* (v*(t-a)) - s*(v*(t-a))*(r*k*d*(t-a) + v*d) =
      v*(t-a)*k*d*(r*(b-s*(t-a))-s*t) := by
    rw [← hvk]
    ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv (sub_ne_zero.mpr ht)) hk) hd) hs

private theorem local_slope {a b r u s : ℝ} {w : ℂ} (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < w.re) (hi : 0 < (w^2).im)
    (he : (w^2)^(r:ℂ) * ((s:ℂ)*(w^2-a)-b) + u = 0) :
    ∃ d : ℂ, HasStrictDerivAt (slopeAt a b r u) d w ∧ d ≠ 0 := by
  have ht : w^2 ≠ (a:ℂ) := fun h => by rw [h, Complex.ofReal_im] at hi; exact lt_irrefl _ hi
  have hz : w^2 ≠ 0 := fun h => by rw [h, Complex.zero_im] at hi; exact lt_irrefl _ hi
  have hw : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hp; exact lt_irrefl _ hp
  have hv : (w^2)^(r:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hz)
  have hk : (w^2)^((r:ℂ)-1) * w^2 = (w^2)^(r:ℂ) := by
    rw [Complex.cpow_sub _ _ hz, Complex.cpow_one, div_mul_cancel₀ _ hz]
  have h₂ : HasStrictDerivAt (fun z : ℂ => z^2) (2*w) w := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_def, mul_one]
      using (hasStrictDerivAt_id w).pow 2
  have h₁ := h₂.cpow_const (c := (r:ℂ)) (lift_slit hp)
  have hd := HasStrictDerivAt.div ((h₁.const_mul (b:ℂ)).sub_const (u:ℂ))
    (h₁.mul (h₂.sub_const (a:ℂ))) (mul_ne_zero hv (sub_ne_zero.mpr ht))
  exact ⟨_, hd, quotient_nz ht hv (Complex.cpow_ne_zero_iff.mpr (.inl hz))
    (mul_ne_zero two_ne_zero hw) he (simple hi hr hs) hk⟩

theorem arc_smooth {a b r u l h : ℝ} {w : ℝ → ℂ} (hr : 0 < r) (hl : 0 ≤ l)
    (hc : ContinuousOn w (Icc l h)) (hp : ∀ s ∈ Icc l h, 0 < (w s).re)
    (hi : ∀ s ∈ Ioo l h, 0 < ((w s)^2).im)
    (he : ∀ s ∈ Ioo l h, ((w s)^2)^(r:ℂ) * ((s:ℂ)*((w s)^2-a)-b) + u = 0)
    (s : ℝ) (hs : s ∈ Ioo l h) : DifferentiableAt ℝ w s := by
  have hm := Ioo_subset_Icc_self hs
  obtain ⟨d,hd,hn⟩ := local_slope hr (hl.trans_lt hs.1) (hp s hm) (hi s hs) (he s hs)
  have hf := hd.to_localInverse hn
  rw [root_value (hi s hs) (he s hs)] at hf
  have hw : ContinuousAt w s := hc.continuousAt (Icc_mem_nhds hs.1 hs.2)
  refine hf.hasDerivAt.comp_ofReal.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [hw.eventually (hd.eventually_left_inverse hn), isOpen_Ioo.mem_nhds hs]
    with v hv hv'
  rw [root_value (hi v hv') (he v hv')] at hv
  exact hv.symm

/-- Scalar integration assuming only the existence of a continuous
lift of the sector root between the two cutoffs. -/
theorem continuous_arc_identity {a b r u l h : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hl : 0 ≤ l) (hlh : l < h) (w : ℝ → ℂ) (hc : ContinuousOn w (Icc l h))
    (hp : ∀ s ∈ Icc l h, 0 < (w s).re)
    (hend : ∃ x y : ℝ, w l = x ∧ w h = y ∧ a < x^2 ∧ y^2 < a)
    (hi : ∀ s ∈ Ioo l h, 0 < ((w s)^2).im)
    (he : ∀ s ∈ Ioo l h, ((w s)^2)^(r:ℂ) * ((s:ℂ)*((w s)^2-a)-b) + u = 0) :
    (∫ s in l..h, (hingePower r ((w s)^2)).im / Real.pi) = u-b*a^r :=
  arc_identity ha hr w ⟨hlh,hc,hp,hend,hi,arc_smooth hr hl hc hp hi he,he⟩

#print axioms continuous_arc_identity
end
end RefinedBMVShift
