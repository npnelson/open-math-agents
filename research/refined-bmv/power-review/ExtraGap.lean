import Reflection

/-! A dyadic refinement of the product formula. The loss in each doubling
splits into a reversal square and a nonnegative reflection remainder. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Filter
open scoped Topology
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

def slice (H K : CMatrix d) (m : ℕ) : ℝ :=
  let P := exp (((m:ℝ)⁻¹ / 2) • H)
  ((P * exp ((m:ℝ)⁻¹ • K) * P)^m).trace.re

def halfWord (H K : CMatrix d) (m : ℕ) :=
  (exp (((m:ℝ)⁻¹ / 2) • K) * exp (((m:ℝ)⁻¹ / 2) • H))^m

def reversal (H K : CMatrix d) (m : ℕ) : ℝ :=
  let W := halfWord H K m
  hsSquare (Wᴴ - W) / 2

def remainderHS (H K : CMatrix d) (m : ℕ) : ℝ :=
  slice H K m - hsSquare (halfWord H K m)

theorem reversal_nonneg (H K : CMatrix d) (m : ℕ) : 0 ≤ reversal H K m :=
  div_nonneg (hsSquare_nonneg _) (by norm_num)

private theorem half_square (H : CMatrix d) (r : ℝ) :
    exp ((r/2) • H) * exp ((r/2) • H) = exp (r • H) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
    show r / 2 + r / 2 = r by ring]

theorem remainder_nonneg (hH : H.IsHermitian) (hK : K.IsHermitian) (m : ℕ) :
    0 ≤ remainderHS H K m := by
  apply sub_nonneg.mpr
  let t := (m:ℝ)⁻¹ / 2
  let Q := exp (t • K)
  let P := exp (t • H)
  have hq : Qᴴ = Q := (hK.smul (show IsSelfAdjoint t from rfl)).exp
  have hp : Pᴴ = P := (hH.smul (show IsSelfAdjoint t from rfl)).exp
  have hqq : Q * Q = exp ((m:ℝ)⁻¹ • K) := half_square _ _
  have hb := Reflection.power_hs (Q*P) m
  rw [conjTranspose_mul, hp, hq, ← Matrix.mul_assoc, Matrix.mul_assoc P, hqq] at hb
  exact hb

theorem dyadic_step (H K : CMatrix d) (m : ℕ) :
    slice H K m - slice H K (2*m) = reversal H K m + remainderHS H K m := by
  let t := (m:ℝ)⁻¹ / 2
  let E := exp ((t/2) • H)
  let Q := exp (t • K)
  let W := halfWord H K m
  have ht : ((↑(2*m) : ℝ))⁻¹ = t := by
    unfold t
    rw [Nat.cast_mul,Nat.cast_ofNat,_root_.mul_inv_rev,div_eq_mul_inv]
  have he : slice H K (2*m) = (W * W).trace.re := by
    unfold slice
    rw [ht]
    change ((E*Q*E)^(2*m)).trace.re = _
    rw [Matrix.mul_assoc, trace_swap_pow E, Matrix.mul_assoc, show E * E = exp (t • H)
      from half_square H t, two_mul, pow_add]
    rfl
  have hw : hsSquare Wᴴ = hsSquare W := by
    rw [hsSquare, hsSquare, conjTranspose_conjTranspose, trace_mul_comm]
  have h := hs_sub Wᴴ W
  rw [hw, conjTranspose_conjTranspose] at h
  rw [he]
  change _ = hsSquare (Wᴴ - W) / 2 + (slice H K m - hsSquare W)
  rw [h]
  ring

open scoped Matrix.Norms.Operator in
theorem slice_limit (H K : CMatrix d) :
    Tendsto (slice H K) atTop (𝓝 (exp (H+K)).trace.re) := by
  have ht := symmetric_product_limit ((1/2:ℝ) • H) K
  have he : (1/2:ℝ) • H + K + (1/2:ℝ) • H = H + K := by
    rw [add_right_comm, ← add_smul, show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  rw [he] at ht
  have hc : Continuous (fun A : CMatrix d => A.trace.re) := by
    simp only [Matrix.trace, diag_apply]
    fun_prop
  simp only [smul_smul, mul_one_div] at ht
  exact (hc.tendsto _).comp ht

theorem slice_test (H K : CMatrix d) (n m : ℕ) (hm : 0 < m) :
    slice (n • H) (m • K) m = testProduct H K n m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  unfold slice testProduct
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ m K, smul_smul, smul_smul,
    inv_mul_cancel₀ hp.ne', one_smul, show (m:ℝ)⁻¹ / 2 * n = n / (2*m:ℝ) by field_simp]

end
end RefinedBMVShift
#print axioms RefinedBMVShift.dyadic_step
#print axioms RefinedBMVShift.remainder_nonneg
#print axioms RefinedBMVShift.slice_limit
