import ScaledProduct

/-! Truncation to order n leaves a polynomial residual divisible by
w^(n+1). Multiplication by z^n at w = 1/z still leaves a vanishing error. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

def approxRoot (f : PowerSeries ℂ) (n : ℕ) (z : ℂ) := (trunc (n+1) f).eval z⁻¹

theorem approx_limit (f : PowerSeries ℂ) (n : ℕ) :
    Tendsto (approxRoot f n) (cobounded ℂ) (𝓝 (constantCoeff f)) := by
  have he : (trunc (n+1) f).eval 0 = constantCoeff f := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,coeff_trunc,if_pos (Nat.succ_pos n),
      coeff_zero_eq_constantCoeff]
  rw [← he]
  exact ((trunc (n+1) f).continuous.tendsto 0).comp tendsto_inv₀_cobounded

theorem residual_limit (hr : quotientRoots E B r) {f : PowerSeries ℂ}
    (hf : scaledDet C E B X f = 0) (n : ℕ) :
    Tendsto (fun z => z^n * ∏ i, (approxRoot f n z - scaled r i z))
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨p,hp⟩ := scaled_residual hf (n+1)
  have hi : Tendsto (fun z : ℂ => z⁻¹ * p.eval z⁻¹) (cobounded ℂ) (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using (tendsto_inv₀_cobounded (α := ℂ)).mul
      ((p.continuous.tendsto 0).comp tendsto_inv₀_cobounded)
  apply hi.congr'
  filter_upwards [far_ne] with z hz
  have he := map_scaled Polynomial.C (Polynomial.evalRingHom z⁻¹) (RingHom.id ℂ)
    (by simp) E B Polynomial.X (trunc (n+1) f)
  rw [hp,map_mul,map_pow] at he
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_X] at he
  rw [← hr.product z hz,approxRoot,← he,pow_succ]
  rw [← mul_assoc,← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow,one_mul]

theorem closest_limit (hr : quotientRoots E B r) {f : PowerSeries ℂ}
    (hf : scaledDet C E B X f = 0) (ι : ℂ → Fin d)
    (h : ∀ z j, ‖constantCoeff f - scaled r (ι z) z‖ ≤ ‖constantCoeff f - scaled r j z‖) :
    Tendsto (fun z => scaled r (ι z) z) (cobounded ℂ) (𝓝 (constantCoeff f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := (residual_limit hr hf 0).eventually (Metric.ball_mem_nhds (0:ℂ)
    (pow_pos hε d))
  filter_upwards [he] with z hz
  rw [dist_comm,dist_eq_norm]
  by_contra! hu
  have hy : approxRoot f 0 z = constantCoeff f := by
    simp [approxRoot,trunc_succ]
  rw [dist_zero_right,pow_zero,one_mul,hy,norm_prod] at hz
  apply hz.not_ge
  calc
    _ = ∏ _i : Fin d, ε := by simp
    _ ≤ _ := prod_le_prod (by intros; positivity) (fun j _ => hu.trans (h z j))

#print axioms closest_limit
end
end RefinedBMVShift
