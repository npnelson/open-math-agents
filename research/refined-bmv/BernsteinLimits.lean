import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bernstein convergence in the algebraic dual of polynomials.
No continuity hypothesis on the functional is needed. -/
namespace RefinedBMVShift
open Filter Finset
open scoped Topology
noncomputable section

def meshPt (n i : ℕ) := (i:ℝ)/n
def bern (n i : ℕ) (x : ℝ) := (n.choose i : ℝ) * x^i * (1-x)^(n-i)
abbrev UniDual := (ℝ → ℝ) →ₗ[ℝ] ℝ
def gridValue (L : UniDual) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), f (meshPt n i) * L (bern n i)
def shiftDual (L : UniDual) : UniDual where
  toFun f := L (fun x => x * f x)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext x
    simp [mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp [mul_left_comm]

theorem bern_total (n : ℕ) : (∑ i ∈ range (n+1), bern n i) = fun _ => 1 := by
  funext x
  rw [Finset.sum_apply]
  trans (x+(1-x))^n
  · rw [add_pow]
    exact sum_congr rfl fun i _ => by unfold bern; ring
  · simp

theorem bern_step (n i : ℕ) :
    meshPt (n+1) (i+1) • bern (n+1) (i+1) = fun x => x * bern n i x := by
  have h : ((n:ℝ)+1)*n.choose i = ((n+1).choose (i+1):ℝ) * ((i:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, meshPt, bern, Nat.cast_succ,
    Nat.add_sub_add_right, pow_succ]
  field_simp
  linear_combination -x*x^i*(1-x)^(n-i)*h

private def weights (n k j : ℕ) :=
  ((n:ℝ)/(n+1:ℝ))^j * (1/(n+1:ℝ))^(k-j) * k.choose j

private theorem evalStep (L : UniDual) (k n : ℕ) (hn : 0 < n) :
    gridValue L (fun x => x^(k+1)) (n+1) =
      ∑ j ∈ range (k+1), weights n k j * gridValue (shiftDual L) (fun x => x^j) n := by
  unfold gridValue
  rw [sum_range_succ']
  have he : meshPt (n+1) 0 = 0 := by simp [meshPt]
  simp only [he, zero_pow (Nat.succ_ne_zero _), zero_mul, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := range (k+1))]
  refine sum_congr rfl (fun i _ => ?_)
  have hm : meshPt (n+1) (i+1) * L (bern (n+1) (i+1)) = shiftDual L (bern n i) := by
    change _ = L _
    rw [← smul_eq_mul, ← map_smul, bern_step]
  rw [pow_succ, mul_assoc, hm]
  have hx : meshPt (n+1) (i+1) = (n:ℝ)/(n+1:ℝ)*meshPt n i + 1/(n+1:ℝ) := by
    unfold meshPt
    push_cast
    field_simp
  rw [hx, add_pow, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by unfold weights; rw [mul_pow]; ring

theorem gridPower (k : ℕ) (L : UniDual) :
    Tendsto (gridValue L (fun x => x^k)) atTop (𝓝 (L (fun x => x^k))) := by
  induction k using Nat.strong_induction_on generalizing L with
  | h k ih =>
    cases k with
    | zero =>
      have he (n : ℕ) : gridValue L (fun x => x^0) n = L (fun _ => 1) := by
        simp only [gridValue, pow_zero, one_mul, ← map_sum, bern_total]
      rw [funext he]
      simpa only [pow_zero] using (tendsto_const_nhds (x := L (fun _ => 1)) (f := (atTop : Filter ℕ)))
    | succ k =>
      have hu : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hv : Tendsto (fun n : ℕ => (n:ℝ)/(n+1:ℝ)) atTop (𝓝 1) := by
        have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hu
        simp only [sub_zero] at hh
        exact hh.congr' (Eventually.of_forall fun n => by field_simp; ring)
      have hh := tendsto_finsetSum (range (k+1)) (fun j hj =>
        ((((hv.pow j).mul (hu.pow (k-j))).mul (tendsto_const_nhds (x := (k.choose j:ℝ)))).mul
          (ih j (mem_range.mp hj) (shiftDual L))))
      apply (tendsto_add_atTop_iff_nat 1).mp
      have ht : (∑ j ∈ range (k+1), (1:ℝ)^j * 0^(k-j) * k.choose j *
          shiftDual L (fun x => x^j)) = L (fun x => x^(k+1)) := by
        rw [sum_eq_single k]
        · simp only [one_pow, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
          change L (fun x => x*x^k) = _
          simp_rw [pow_succ']
        · intro j hj hne
          have ht := mem_range.mp hj
          simp [zero_pow (show k-j ≠ 0 by omega)]
        · simp
      rw [ht] at hh
      exact hh.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => (evalStep L k n hn).symm)

#print axioms gridPower
end
end RefinedBMVShift
