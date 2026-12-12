import DensityMoments
import HingeUpper

/-! Transport a density through arbitrary finite differences in the second coordinate. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R u v : ℝ} {M : MomentArray} {D : ℝ → ℝ}

def quadDensity (l R u v : ℝ) (M : MomentArray) (D : ℝ → ℝ) :=
  ∀ k : ℕ, (∫ t in l..R, t^k * D t) = quadAt M u v k

theorem quadDensity.mul (h : quadDensity l R u v M D) (hc : Continuous D) (w z : ℝ) (n : ℕ) :
    quadDensity l R u v ((dy w z)^[n] M) (fun t => (w*t+z)^n*D t) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro k
    let D' := fun t => (w*t+z)^n*D t
    have hd : Continuous D' := by unfold D'; fun_prop
    have hi : Continuous (fun t => w*(t^(k+1)*D' t)) := by fun_prop
    have hj : Continuous (fun t => z*(t^k*D' t)) := by fun_prop
    have he : (fun t => t^k*((w*t+z)^(n+1)*D t)) =
        fun t => w*(t^(k+1)*D' t) + z*(t^k*D' t) := by
      funext t
      unfold D'
      ring
    rw [he, intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ih (k+1), ih k, Function.iterate_succ_apply']
    unfold quadAt dy
    ring

def yWeight (l R : ℝ) (γ δ : ℕ) (t : ℝ) := (t-l)^γ * (R-t)^δ
def yDiff (l R : ℝ) (γ δ : ℕ) (M : MomentArray) :=
  (dy 1 (-l))^[γ] ((dy (-1) R)^[δ] M)

variable {U : Rotation d} {y : Fin d → ℝ}
theorem quad_eq (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v : ℝ) (γ δ : ℕ) :
    quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) u v 0 =
    ∫ t in l..R, yWeight l R γ δ t * sqDensity U y (fun i => u*a i+v) t := by
  have h : quadDensity l R u v (mixedMoment a (synth U y)) (sqDensity U y (fun i => u*a i+v)) :=
    density_moment hl hy hb a u v
  have hc := density_cont U y (fun i => u*a i+v)
  have e := ((h.mul hc (-1) R δ).mul (by fun_prop) 1 (-l) γ) 0
  simpa only [one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg, pow_zero, yWeight,
    yDiff, mul_assoc] using e.symm

theorem yWeight_pos (γ δ : ℕ) {t : ℝ} (ht : t ∈ Icc l R) :
    0 ≤ yWeight l R γ δ t :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.1) _) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem quad_pos (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v : ℝ) (γ δ : ℕ) :
    0 ≤ quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) u v 0 := by
  rw [quad_eq hl hy hb]
  exact intervalIntegral.integral_nonneg hl fun _ ht =>
    mul_nonneg (yWeight_pos _ _ ht) (sqDensity_nonneg _ _ _ _)

theorem quad_le (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v r : ℝ)
    (hc : ∀ i, (u*a i+v)^2 ≤ r^2) (γ δ : ℕ) :
    quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) u v 0 ≤
      quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) 0 r 0 := by
  rw [quad_eq hl hy hb, quad_eq hl hy hb]
  simp only [zero_mul, zero_add]
  have hi (c : Fin d → ℝ) : Continuous (fun t => yWeight l R γ δ t * sqDensity U y c t) :=
    (show Continuous (yWeight l R γ δ) by unfold yWeight; fun_prop).mul (density_cont U y c)
  exact intervalIntegral.integral_mono_on hl ((hi _).intervalIntegrable _ _)
    ((hi _).intervalIntegrable _ _) fun t ht =>
      mul_le_mul_of_nonneg_left (sqDensity_le U y _ r hc t) (yWeight_pos _ _ ht)

#print axioms quad_pos
#print axioms quad_le
end
end RefinedBMVShift
