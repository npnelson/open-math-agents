import SpectralFrame
import ProductLimit

/-! Use one trace inequality twice. ALT below is the spectral form of
Araki–Lieb–Thirring with positive integer outer powers, in the direction
needed here. Araki.lean discharges this hypothesis. The limiting argument is proved. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Filter
open scoped Topology
noncomputable section
variable {d : ℕ}

def SpectralPath (X : ℝ → CMatrix d) : Prop :=
  ∃ (U : Rotation d) (x : Fin d → ℝ), ∀ t, X t = synth U (fun i => Real.exp (t*x i))

def ALT (d : ℕ) : Prop :=
  ∀ (X Y : ℝ → CMatrix d), SpectralPath X → SpectralPath Y →
    ∀ (M Q : ℕ) (z : ℝ), 0 < Q → Q ≤ M → (M:ℝ)*z = Q →
      ((X z * Y z * X z)^M).trace.re ≤ ((X 1 * Y 1 * X 1)^Q).trace.re

def testProduct (H K : CMatrix d) (n m : ℕ) :=
  let E := exp (((n:ℝ)/(2*m:ℝ)) • H)
  ((E * exp K * E)^m).trace.re

theorem hermitian_path {H : CMatrix d} (h : H.IsHermitian) :
    SpectralPath (fun t : ℝ => exp (t • H)) := by
  refine ⟨h.eigenvectorUnitary,h.eigenvalues, fun t => ?_⟩
  let V : CMatrix d := h.eigenvectorUnitary
  have hu : V * star V = 1 := h.eigenvectorUnitary.property.2
  unfold synth
  rw [← scaled_spectral h t]
  change _ = V * (star V * _ * V) * star V
  rw [← Matrix.mul_assoc V (star V * _) V, ← Matrix.mul_assoc V (star V), hu,
    Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

open scoped Matrix.Norms.Operator in
theorem exp_le_product (alt : ALT d) {H K : CMatrix d} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (n m : ℕ) (hm : 0 < m) :
    (exp (n • H + m • K)).trace.re ≤ testProduct H K n m := by
  let a := (n:ℝ)/(2*m:ℝ)
  let X := a • H
  have hx : X.IsHermitian := hH.smul (show IsSelfAdjoint a from rfl)
  have hs : m • (X+K+X) = n • H + m • K := by
    have h₁ : (m:ℝ)*a + (m:ℝ)*a = n := by
      unfold a
      field_simp
      ring
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ n,
        ← Nat.cast_smul_eq_nsmul ℝ m K, smul_add, smul_add, add_right_comm]
    unfold X
    rw [smul_smul, ← add_smul, h₁]
  have ht := (symmetric_product_limit X K).pow m
  erw [← NormedSpace.exp_nsmul m (X+K+X), hs] at ht
  have hc : Continuous (fun A : CMatrix d => A.trace.re) := by
    simp only [Matrix.trace, diag_apply]
    fun_prop
  refine le_of_tendsto ((hc.tendsto _).comp ht) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
  have hz : (↑(j*m) : ℝ)*(j:ℝ)⁻¹ = m := by rw [Nat.cast_mul]; field_simp
  have h := alt _ _ (hermitian_path hx) (hermitian_path hK) (j*m) m (j:ℝ)⁻¹ hm
    (Nat.le_mul_of_pos_left _ hj) hz
  simp only [one_smul, pow_mul] at h
  exact h

theorem product_single (H K : CMatrix d) :
    testProduct H K 1 1 = (exp H * exp K).trace.re := by
  let a : ℝ := (↑(1:ℕ) : ℝ)/(2*(↑(1:ℕ) : ℝ))
  change ((exp (a • H) * exp K * exp (a • H))^1).trace.re = _
  rw [pow_one, Matrix.trace_mul_cycle, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, show a+a = 1 by unfold a; norm_num, one_smul]

#print axioms exp_le_product
end
end RefinedBMVShift
