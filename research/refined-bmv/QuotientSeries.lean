import SubstituteRoot
import ScaledRoot

/-! The formal reciprocal obtained by series reversion is a root of the
scaled quotient pencil. The determinant identity holds before truncation. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

variable {L : Fin d → PowerSeries ℝ} {V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)}

theorem formalColumns.quotient (hf : formalColumns a B L V) (j : Fin d)
    {h g : PowerSeries ℝ} {t : ℝ} (ha : ∀ i, a i ≠ t)
    (hg : h*g = 1) (he : subst (X*h) (L j-C t) = h) :
    scaledDet C (inverseCut a t) B X (toComplexSeries g) = 0 := by
  let H := toComplexSeries h
  let G := toComplexSeries g
  let E := (inverseCut a t).map (C : ℂ →+* PowerSeries ℂ)
  let M := (H + C (t:ℂ)) • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) -
      (diagonal (fun i => C (a i:ℂ)) + (X * H) • B.map C)
  have hm : M.det = 0 := hf.substituted j he
  have eh : H*G = 1 := by unfold H G; rw [← map_mul,hg,map_one]
  have hE : E = diagonal (fun i => C (↑((a i-t)⁻¹):ℂ)) := by
    ext i k : 1
    by_cases e : i = k <;> simp [E,inverseCut,diagR,e]
  have e : G • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) - E +
      (X : PowerSeries ℂ) • (inverseCut a t * B).map C = (-G) • (E*M) := by
    rw [Matrix.map_mul]
    change _ - E + (X : PowerSeries ℂ) • (E * B.map C) = _
    rw [hE]
    ext i k : 1
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,diagonal_mul,smul_eq_mul,M,Matrix.map_apply]
    let u := C (↑((a i-t)⁻¹):ℂ)
    have hn : u * (C (a i:ℂ) - C (t:ℂ)) = 1 := by
      unfold u
      rw [← map_sub, ← Complex.ofReal_sub,← map_mul,← Complex.ofReal_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr (ha i)), Complex.ofReal_one,map_one]
    by_cases hik : i = k
    · subst k
      simp only [one_apply_eq,diagonal_apply_eq]
      change G*1 - u + X*(u*C (B i i)) =
        (-G)*(u*((H+C (t:ℂ))*1-(C (a i:ℂ)+X*H*C (B i i))))
      linear_combination (u-X*u*C (B i i))*eh - G*hn
    · simp only [one_apply_ne hik,diagonal_apply_ne _ hik]
      unfold u at *
      linear_combination -X*C (↑((a i-t)⁻¹):ℂ)*C (B i k)*eh
  change (G • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) - E +
      (X : PowerSeries ℂ) • (inverseCut a t * B).map C).det = _
  rw [e,det_smul,det_mul,hm,mul_zero,mul_zero]

#print axioms formalColumns.quotient
end
end RefinedBMVShift
