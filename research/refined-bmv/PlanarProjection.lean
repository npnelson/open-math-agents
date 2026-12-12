import Reduction
import QuadraticStep

/-! The pushforward and the exact remaining analytic data. W is only
used on the span of the tests displayed below. Linear extension to the
ambient space of all real functions need not preserve positivity outside
that span. The measure σ incorporates the factor 2 a^r, see Lean.md. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real MeasureTheory Set
noncomputable section
variable {d : ℕ}

def upperTest (p u : ℝ) : Tests := fun z =>
  (max (threshold p z-u) 0)^2 / factor p z.1
def lowerTest (p u : ℝ) : Tests := fun z =>
  (max (u-threshold p z) 0)^2 / factor p z.1

theorem test_split (p u : ℝ) : upperTest p u + lowerTest p u = squareTest p u := by
  funext z
  simp only [Pi.add_apply, upperTest, lowerTest, squareTest]
  rcases le_total u (threshold p z) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

theorem threshold_measurable (p : ℝ) : Measurable (threshold p) := by
  unfold threshold factor
  fun_prop

private theorem change_weight (n m : ℕ) (hm : 2 ≤ m) (z : ℝ × ℝ) (hz : 0 < z.1) :
    threshold (offset n m) z ^ (m-2) =
      z.1^n * z.2^(m-2) / factor (offset n m) z.1 := by
  have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (0:ℝ) < (m:ℝ)-1 := by linarith
  have he : factor (offset n m) z.1 ^ (m-2) * factor (offset n m) z.1 = z.1^n := by
    unfold factor
    rw [← exp_nat_mul, ← exp_add]
    have hx : (↑(m-2 : ℕ) : ℝ) * ((1+offset n m)*log z.1) + (1+offset n m)*log z.1 =
        (n:ℝ)*log z.1 := by
      rw [Nat.cast_sub hm]
      unfold offset
      push_cast
      field_simp
      ring
    rw [hx, exp_nat_mul, exp_log hz]
  unfold threshold
  rw [mul_pow, eq_div_iff (show factor (offset n m) z.1 ≠ 0 from (exp_pos _).ne'),
      mul_right_comm, he]

/-- A projection on ordinary polynomials and its second-derivative rule
on monomials divisible by the second variable squared. -/
structure PlanarRule (A B : CMatrix d) (p : ℝ) (W : Functional) (σ : Measure (ℝ × ℝ)) : Prop where
  projection : projects W A B
  positive : ∀ᵐ z ∂σ, 0 < z.1
  monomial : ∀ (j k : ℕ), 2 ≤ k →
    W (mon j k) = (k:ℝ)*((k:ℝ)-1)/2 * ∫ z, z.1^j * z.2^(k-2) / factor p z.1 ∂σ

theorem pushed_moment (A B : CMatrix d) (n m : ℕ) (hm : 2 ≤ m)
    (W : Functional) (σ : Measure (ℝ × ℝ)) (h : PlanarRule A B (offset n m) W σ) :
    weightedMoment (σ.map (threshold (offset n m))) m = averageTrace n m A B := by
  rw [← word_formula W A B h.projection, h.monomial n m hm]
  unfold weightedMoment
  rw [integral_map (threshold_measurable _).aemeasurable
    (show AEStronglyMeasurable (fun u : ℝ => u^(m-2)) _ from
      (continuous_pow _).aestronglyMeasurable)]
  congr 1
  exact integral_congr_ae (h.positive.mono fun z hz => change_weight n m hm z hz)

#print axioms pushed_moment

/-- Residual analytic obligations in scalar test-function form. Only the
base input needs a moment rule. At smaller spectra we only need positivity
of the upper tail, here supplied by a positive measure. -/
structure PlanarInputs {H K : CMatrix d} {p : ℝ} (F : Frame H K p) where
  R : ℝ
  radius : 0 ≤ R
  bound : ∀ i, exp (F.y i) ≤ R
  kernel : LowerKernel (Fin d)
  W : (Fin d → ℝ) → Functional
  σ : (Fin d → ℝ) → Measure (ℝ × ℝ)
  finite : ∀ V, IsFiniteMeasure (σ V)
  support : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), threshold p z ∈ Icc 0 R
  base : PlanarRule (NormedSpace.exp H) (NormedSpace.exp K) p
    (W (fun i => exp (F.y i))) (σ (fun i => exp (F.y i)))
  tests : ∀ (u : ℝ) (V : Fin d → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < V i) →
    V ≤ (fun i => exp (F.y i)) →
    W V (upperTest p u) = (σ V).real (threshold p ⁻¹' Ici u) ∧
    W V (lowerTest p u) = lo kernel.K (kernel.pencil V) u ∧
    QuadraticRule F.U p F.x V (W V)

def from_planar {H K : CMatrix d} {p : ℝ} {F : Frame H K p} (hp : -1 < p) (D : PlanarInputs F) :
    PencilData (F.U : CMatrix d) (L p F.x) F.y D.R where
  toLowerKernel := D.kernel
  radius := D.radius
  bound := D.bound
  μ := fun V => (D.σ V).map (threshold p)
  finite := by
    intro V
    let _ := D.finite V
    infer_instance
  support := (ae_map_iff (threshold_measurable _).aemeasurable measurableSet_Icc).mpr D.support
  split := by
    intro u V hu hr hv h
    obtain ⟨h₁,h₂,h₃⟩ := D.tests u V hu hr hv h
    unfold tail
    rw [map_measureReal_apply (threshold_measurable _) measurableSet_Ici,
      ← h₁, ← h₂, ← map_add, test_split, quadratic_test F.U p hp F.x V _ h₃]

/-- Only existence of the analytic data remains. This proposition contains
no word averages, matrix trace inequalities or desired conclusions. -/
def PlanarExistence (d : ℕ) : Prop :=
  ∀ (H K : CMatrix d), H.IsHermitian → K.IsHermitian →
    ∀ (p : ℝ), -1 < p → p ≤ 1 → ∀ F : Frame H K p, Nonempty (PlanarInputs F)

theorem representation_of_planar (h : PlanarExistence d) : WordRepresentation d := by
  intro n m hn hnm hm H K hH hK F
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : (0:ℝ) < (m:ℝ)-1 := by linarith
  have h₀ : -1 < offset n m := by unfold offset; linarith [div_pos hn' hd]
  have h₁ : offset n m ≤ 1 := by
    unfold offset
    exact sub_le_iff_le_add.mpr ((div_le_iff₀ hd).mpr (by linarith))
  obtain ⟨D⟩ := h H K hH hK _ h₀ h₁ F
  exact ⟨D.R, from_planar h₀ D, pushed_moment _ _ _ _ hm _ _ D.base⟩

/-- Conditional theorem for all dimensions and positive counts. -/
theorem general_of_planar (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : PlanarExistence d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_inputs d n m hd hn hm H K hH hK (representation_of_planar h)

#print axioms general_of_planar
end
end RefinedBMVShift
