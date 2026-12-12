import FormalColumns
import SeriesInverse

namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

variable {L : Fin d → PowerSeries ℝ} {V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)}

theorem formalColumns.root (hf : formalColumns a B L V) (j : Fin d) :
    (toComplexSeries (L j) • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) -
      pencilSeries a B).det = 0 := by
  let v := fun k => V k j
  have hj : constantCoeff (v j) = 1 := by
    change (V.map constantCoeff) j j = 1
    rw [hf.1,one_apply_eq]
  refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := j) ?_
    (isUnit_iff_constantCoeff.mpr (by rw [hj]; exact isUnit_one)).mem_nonZeroDivisors
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  funext i
  have e := congrArg (fun M => M i j) hf.2.1
  change (pencilSeries a B * V) i j = (V * diagonal (fun k => toComplexSeries (L k))) i j at e
  rw [mul_diagonal,mul_apply] at e
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  exact e.symm

theorem formalColumns.substituted (hf : formalColumns a B L V) (j : Fin d)
    {h : PowerSeries ℝ} {t : ℝ} (he : subst (X*h) (L j-C t) = h) :
    ((toComplexSeries h + C (t:ℂ)) • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) -
      (diagonal (fun i => C (a i:ℂ)) + (X * toComplexSeries h) • B.map C)).det = 0 := by
  have hs : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  have hz : HasSubst (X * toComplexSeries h) := HasSubst.of_constantCoeff_zero' (by simp)
  let e : PowerSeries ℂ →+* PowerSeries ℂ := (substAlgHom (R := ℂ) hz).toRingHom
  have ev (x : PowerSeries ℂ) : e x = subst (X * toComplexSeries h) x := by
    rw [← coe_substAlgHom hz]
    rfl
  have eC (x : ℂ) : e (C x) = C x := by rw [ev,subst_C]; rfl
  have eX : e X = X * toComplexSeries h := by rw [ev,subst_X hz]
  have eh : e (toComplexSeries (L j)) = toComplexSeries h + C (t:ℂ) := by
    have he' := congrArg toComplexSeries he
    have hh : toComplexSeries (subst (X*h) (L j-C t)) =
        subst (toComplexSeries (X*h)) (toComplexSeries (L j-C t)) :=
      map_subst hs (h := Complex.ofRealHom) _
    rw [hh,map_mul,show toComplexSeries X = X from PowerSeries.map_X _,map_sub] at he'
    rw [← ev] at he'
    rw [map_sub,show toComplexSeries (C t) = C (t:ℂ) by simp [toComplexSeries],eC] at he'
    exact sub_eq_iff_eq_add.mp he'
  have ho := congrArg e (hf.root j)
  rw [RingHom.map_det,map_zero] at ho
  refine Eq.trans ?_ ho
  congr 1
  ext i k : 1
  change _ = e _
  by_cases hik : i = k <;> simp [pencilSeries,one_apply,hik,eC,eX,eh]

#print axioms formalColumns.substituted
end
end RefinedBMVShift
