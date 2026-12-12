import ForwardProjection
import MomentDensity

/-! Taylor remainder as a positive linear functional on continuous
second derivatives, based at the common lower endpoint. -/
namespace RefinedBMVShift
open Set MeasureTheory
noncomputable section
variable {l h x : ℝ}

def remAt (l x : ℝ) (j : ℝ → ℝ) := ∫ t in l..x, (x-t)*j t

theorem taylor_line {f g j : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (j x) x) (hj : Continuous j) (l x : ℝ) :
    remAt l x j = f x - (f l + (x-l)*g l) := by
  have hd (t : ℝ) : HasDerivAt (fun w => f w + (x-w)*g w) ((x-t)*j t) t := by
    have ht := (hf t).add (((hasDerivAt_id' t).const_sub x).mul (hg t))
    rw [show (x-t)*j t = g t + (-(1:ℝ)*g t + (x-t)*j t) by ring]
    exact ht
  have hc : Continuous (fun t => (x-t)*j t) := by fun_prop
  rw [remAt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable l x), sub_self, zero_mul, add_zero]

theorem rem_pow (n : ℕ) (l x : ℝ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*remAt l x (fun t => t^n) =
      x^(n+2) - (l^(n+2)+(x-l)*(((n:ℝ)+2)*l^(n+1))) := by
  let f := fun t : ℝ => t^(n+2)
  let g := fun t : ℝ => ((n:ℝ)+2)*t^(n+1)
  let j := fun t : ℝ => ((n:ℝ)+2)*((n:ℝ)+1)*t^n
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hs := (hasDerivAt_id' t).pow (n+2)
    simp only [Nat.cast_add, Nat.cast_ofNat, mul_one, show n+2-1=n+1 by omega] at hs
    exact hs
  have hg (t : ℝ) : HasDerivAt g (j t) t := by
    simpa [g,j,mul_assoc] using ((hasDerivAt_id' t).pow (n+1)).const_mul ((n:ℝ)+2)
  rw [← taylor_line hf hg (by unfold j; fun_prop)]
  unfold remAt j
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem rem_pos (hx : x ∈ Icc l h) : IntervalPositive (Icc l h) (remAt l x) := by
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) :
      IntervalIntegrable (fun t => (x-t)*f t) volume l x :=
    ((continuousOn_const.sub continuousOn_id).mul
      (hf.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  constructor
  · intro f g hf hg
    unfold remAt
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add (hi f hf) (hi g hg)]
  · intro c f _
    unfold remAt
    simp_rw [mul_left_comm (_-_) c]
    rw [intervalIntegral.integral_const_mul]
  · intro f g hf hg he
    apply intervalIntegral.integral_mono_on hx.1 (hi f hf) (hi g hg)
    exact fun t ht => mul_le_mul_of_nonneg_left
      (he t ⟨ht.1,ht.2.trans hx.2⟩) (sub_nonneg.mpr ht.2)

theorem interval_pos_add {F G : (ℝ → ℝ) → ℝ} (hf : IntervalPositive (Icc l h) F)
    (hg : IntervalPositive (Icc l h) G) : IntervalPositive (Icc l h) (fun f => F f + G f) := by
  constructor
  · intro f g h₁ h₂
    rw [hf.add f g h₁ h₂, hg.add f g h₁ h₂]
    ring
  · intro c f h₁
    rw [hf.scale c f h₁, hg.scale c f h₁, mul_add]
  · intro f g h₁ h₂ he
    exact add_le_add (hf.mono f g h₁ h₂ he) (hg.mono f g h₁ h₂ he)

theorem rem_sum_pos {ι : Type} [Fintype ι] {e : ι → ℝ} (he : ∀ i, e i ∈ Icc l h) :
    IntervalPositive (Icc l h) (fun f => ∑ i, remAt l (e i) f) := by
  constructor
  · intro f g h₁ h₂
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (rem_pos (he i)).add f g h₁ h₂
  · intro c f h₁
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (rem_pos (he i)).scale c f h₁
  · intro f g h₁ h₂ hh
    exact Finset.sum_le_sum fun i _ => (rem_pos (he i)).mono f g h₁ h₂ hh

#print axioms rem_pow
end
end RefinedBMVShift
