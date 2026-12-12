import RotateDiagonal

/-! Pull word moments through an affine substitution and a unitary rotation. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

theorem shifted_power {W : Functional} {A B : CMatrix d} (hw : powerLines W A B)
    (s t r : ℝ) (n : ℕ) :
    W (fun z => (s*z.1+t*z.2+r)^n) =
      (((s • A+t • B)+r • (1 : CMatrix d))^n).trace.re := by
  let M := s • A + t • B
  have he : Commute M (r • (1 : CMatrix d)) := by
    show M * _ = _ * M
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hp : (fun z : ℝ × ℝ => (s*z.1+t*z.2+r)^n) =
      ∑ k ∈ range (n+1), (r^(n-k) * (n.choose k : ℝ)) •
        (fun z : ℝ × ℝ => (s*z.1+t*z.2)^k) := by
    funext z
    rw [add_pow, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hp, map_sum, he.add_pow, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, hw, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one,
      ← nsmul_eq_mul' (r^(n-k) • M ^ k) (n.choose k), trace_smul, trace_smul]
  simp [M, -Complex.ofReal_pow]
  ring

def affinePull (W : Functional) (u v : ℝ) : Functional where
  toFun f := W (fun z => f (z.2,u*z.1+v))
  map_add' f g := map_add W (fun z => f (z.2,u*z.1+v)) (fun z => g (z.2,u*z.1+v))
  map_smul' r f := map_smul W r (fun z => f (z.2,u*z.1+v))

theorem affine_power (U : Rotation d) (y a : Fin d → ℝ) (u v : ℝ) :
    powerLines (affinePull (wordDual (diagR a) (synth U y)) u v) (diagR y)
      (synth (star U) (fun i => u*a i+v)) := by
  let G := Unitary.conjStarAlgAut ℝ (CMatrix d) (star U)
  have he (M : CMatrix d) : G M = star (U : CMatrix d) * M * (U : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  have hy : G (synth U y) = diagR y := by
    rw [he, synth, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (star _) _,
      show star (U : CMatrix d)*(U : CMatrix d) = 1 from U.property.1,
      Matrix.one_mul, Matrix.mul_one]
  have ha : G (u • diagR a + v • (1 : CMatrix d)) = synth (star U) (fun i => u*a i+v) := by
    have e : u • diagR a + v • (1 : CMatrix d) = diagR (fun i => u*a i+v) := by
      ext i j
      by_cases e : i = j <;> simp [diagR,e]
    rw [e, he, synth]
    change _ = star (U : CMatrix d) * _ * star (star (U : CMatrix d))
    rw [star_star]
  intro s t n
  change wordDual _ _ (fun z => (s*z.2+t*(u*z.1+v))^n) = _
  rw [← hy, ← ha, ← map_smul, ← map_smul, ← map_add, ← map_pow, he, Matrix.trace_mul_cycle,
    show (U : CMatrix d) * star (U : CMatrix d) = 1 from U.property.2, Matrix.one_mul,
    smul_add, smul_smul, smul_smul, ← add_assoc, add_comm (s • _),
    ← shifted_power (wordDual_power _ _)]
  congr 1
  funext z
  ring

#print axioms affine_power
end
end RefinedBMVShift
