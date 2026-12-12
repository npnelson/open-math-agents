import JetExtension
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Use only ordinary powers of the pencil. Construct the functional
and its extensions to continuous coefficients from its planar formula. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Set MeasureTheory
noncomputable section
variable {d : ℕ} {x : Fin d → ℝ} {B : CMatrix d}

structure PowerSheet (x : Fin d → ℝ) (B : CMatrix d) where
  a : Fin d → ℝ
  b : Fin d → ℝ
  l : ℝ
  R : ℝ
  left : 0 < l
  right : 0 < R
  spec : ∀ i, exp (x i) ∈ Icc l R
  atoms : ∀ i, a i ∈ Icc l R ∧ b i ∈ Icc l R
  ζ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ζ
  support : ∀ᵐ z ∂ζ, z.1 ∈ Icc l R ∧ z.2 ∈ Icc l R
  powers : ∀ (s t : ℝ) (n : ℕ), ((s • firstMatrix x + t • B)^n).trace.re =
    (∑ i, (s*a i+t*b i)^n) + (t^2*(n:ℝ)*(n-1:ℝ)) *
      (∫ z, (s*z.1+t*z.2)^(n-2) ∂ζ)

private theorem affine_jet (f : ℝ → ℝ) (s t : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    secondB (fun v => f v.1 * (s*v.1+t*v.2)^n) z =
      t^2*(n:ℝ)*(n-1:ℝ) * (f z.1 * (s*z.1+t*z.2)^(n-2)) := by
  have hd (a b : ℝ) : HasDerivAt (fun w => s*a+t*w) t b := by
    simpa using ((hasDerivAt_id' b).const_mul t).const_add (s*a)
  apply secondB_deriv (g := fun v => (f v.1*n*t) * (s*v.1+t*v.2)^(n-1))
  · intro a b
    apply (((hd a b).fun_pow n).const_mul (f a)).congr_deriv
    ring
  · apply (((hd z.1 z.2).fun_pow (n-1)).const_mul (f z.1*n*t)).congr_deriv
    rw [show n-1-1=n-2 by omega]
    cases n <;> push_cast <;> ring

namespace PowerSheet
variable (D : PowerSheet x B)

theorem compact_int {g : Tests} (hg : ContinuousOn g (Icc D.l D.R ×ˢ Icc D.l D.R)) :
    Integrable g D.ζ := by
  have := D.finite
  have hi := hg.integrableOn_compact (μ := D.ζ) (isCompact_Icc.prod isCompact_Icc)
  have hs : ∀ᵐ z ∂D.ζ, z ∈ Icc D.l D.R ×ˢ Icc D.l D.R := D.support
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

theorem jets (f : ℝ → ℝ) (hf : ContinuousOn f (Icc D.l D.R)) (s t : ℝ) (n : ℕ) :
    planarW D.a D.b D.ζ (fun z => f z.1 * (s*z.1+t*z.2)^n) =
      (∑ i, f (D.a i) * (s*D.a i+t*D.b i)^n) + (t^2*(n:ℝ)*(n-1:ℝ)) *
        (∫ z, f z.1 * (s*z.1+t*z.2)^(n-2) ∂D.ζ) := by
  have h : ContinuousOn (fun z : ℝ × ℝ => f z.1) (Icc D.l D.R ×ˢ Icc D.l D.R) :=
    hf.comp continuous_fst.continuousOn fun _ hz => hz.1
  rw [planarW_apply _ _ _ _ _ (affine_jet f s t n) (D.compact_int
    (continuousOn_const.mul (h.mul (by fun_prop)))), integral_const_mul]

theorem lines : powerLines (planarW D.a D.b D.ζ) (firstMatrix x) B := by
  intro s t n
  rw [D.powers s t n]
  simpa only [one_mul] using D.jets (fun _ => 1) continuousOn_const s t n

theorem degree (k : ℕ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc D.l D.R)) :
    atDegree (planarW D.a D.b D.ζ) k f = (∑ i, f (D.a i)*D.b i^k) +
      (k:ℝ)*(k-1:ℝ)*(∫ z, f z.1*z.2^(k-2) ∂D.ζ) := by
  simpa only [zero_mul, one_mul, zero_add, one_pow, atDegree] using D.jets f hf 0 1 k

def toPinching {e : ℝ → Fin d → ℝ}
    (hm : ∀ s : ℝ, 0 < s → LineMarginal D.ζ s (e s) (atomPencil D.a D.b s)) :
    PinchingLaw x B e where
  a := D.a
  b := D.b
  l := D.l
  R := D.R
  left := D.left
  right := D.right
  spec := D.spec
  atoms := D.atoms
  ζ := D.ζ
  finite := D.finite
  support := D.support
  W := planarW D.a D.b D.ζ
  lines := D.lines
  degree := D.degree
  marginal := hm

end PowerSheet
#print axioms PowerSheet.toPinching
end
end RefinedBMVShift
