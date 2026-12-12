import Boundary
import Mathlib.Tactic.FinCases

/-! Two by two rank-one calculation at the boundary. -/
namespace SharpBMV.Example
open Matrix NormedSpace RefinedBMVShift Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section

def vec (t : ℝ) : Fin 2 → ℂ := ![1,(t:ℂ)]
def dyad (u v : ℝ) : CMatrix 2 := vecMulVec (vec u) (star (vec v))
def diag2 (s : ℝ) := diagR ![1,s]
def gen (s : ℝ) := diagR ![0,s]

theorem gen_herm (s : ℝ) : (gen s).IsHermitian := by simp [gen,diagR,Matrix.IsHermitian]

theorem exp_gen (s a : ℝ) : exp (a • gen s) = diag2 (Real.exp (a*s)) := by
  have he : a • gen s = gen (a*s) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gen,diagR,Complex.real_smul]
  rw [he,gen,exp_diag,diag2]
  congr 1
  funext i
  fin_cases i <;> simp

theorem positive (t : ℝ) : (dyad t t).PosSemidef := posSemidef_vecMulVec_self_star _

theorem dyad_entry (u v : ℝ) (i j : Fin 2) :
    dyad u v i j = (if i = 0 then (1:ℂ) else ↑u) * (if j = 0 then (1:ℂ) else ↑v) := by
  change vec u i * star (vec v j) = _
  fin_cases i <;> fin_cases j <;> simp [vec]

theorem dyad_trace (u v : ℝ) : (dyad u v).trace.re = 1+u*v := by
  simp [Matrix.trace,diag_apply,Fin.sum_univ_two,dyad_entry]

theorem dyad_mul (u v w t : ℝ) :
    dyad u v * dyad w t = (1+v*w) • dyad u t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,dyad_entry,Complex.real_smul] <;> ring

theorem scale_left (s u v : ℝ) : diag2 s * dyad u v = dyad (s*u) v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2,diagR,diagonal_mul,dyad_entry]
  ring

theorem sandwich (s t : ℝ) : diag2 s * dyad t t * diag2 s = dyad (s*t) (s*t) := by
  rw [scale_left]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2,diagR,mul_diagonal,dyad_entry] <;> ring

theorem dpow (t : ℝ) (k : ℕ) :
    (dyad t t)^(k+1) = ((1+t^2)^k) • dyad t t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (dyad t t) (k+1),ih,Matrix.smul_mul,dyad_mul,smul_smul,pow_succ (1+t^2)]
    simp [pow_two]

theorem raw_ge (s t : ℝ) (n m : ℕ) (hm : 0 < m) :
    1 ≤ raw (gen s) (dyad t t) n m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  dsimp only [raw]
  rw [exp_gen,sandwich,dpow,Matrix.trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,dyad_trace,← pow_two,← pow_succ]
  exact one_le_pow₀ (by nlinarith [sq_nonneg (Real.exp ((n:ℝ)/(2*(k.succ:ℝ))*s)*t)])

theorem gap_calc (s z b : ℝ) :
    hsSquare (diag2 s * (b • dyad z z) - (b • dyad z z) * diag2 s) =
    2 * b^2 * ((s-1)*z)^2 := by
  simp [hsSquare,Matrix.trace,diag_apply,Matrix.smul_apply,Fin.sum_univ_two,diag2,diagR,Matrix.mul_apply,
    Matrix.conjTranspose_apply,diagonal_apply,dyad_entry,Complex.real_smul]
  ring

theorem gap_ge (s t r : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    2 * (1-Real.exp (r/2*s))^2 * t^2 ≤ rawGap (gen s) (dyad t t) r m := by
  obtain ⟨k,rfl⟩ : ∃ k, m=k+1+1 := ⟨m-2,by omega⟩
  let z := Real.exp (r/2*s)*t
  let w := Real.exp (-r/2*s)
  let b := Real.sqrt ((1+z^2)^k)
  have hb : b^2 = (1+z^2)^k := Real.sq_sqrt (by positivity)
  have hy : CFC.sqrt ((dyad z z)^(k+1+1)) = b • dyad z z := by
    apply CFC.sqrt_unique
    · rw [dpow,Matrix.smul_mul,Matrix.mul_smul,dyad_mul,smul_smul,← pow_two b,hb,
        smul_smul,← pow_two z,pow_succ (1+z^2)]
    · exact ((positive z).smul (show 0 ≤ b from Real.sqrt_nonneg _)).nonneg
  have he : (w-1)*z = (1-Real.exp (r/2*s))*t := by
    have h : w*Real.exp (r/2*s)=1 := by
      unfold w
      rw [← Real.exp_add,show -r/2*s+r/2*s=0 by ring,Real.exp_zero]
    unfold z
    rw [sub_mul,← mul_assoc,h]
    ring
  dsimp only [rawGap]
  rw [exp_gen,exp_gen,sandwich]
  change _ ≤ hsSquare (diag2 w * CFC.sqrt ((dyad z z)^(k+1+1)) -
    CFC.sqrt ((dyad z z)^(k+1+1)) * diag2 w)
  rw [hy,gap_calc,he,mul_pow,hb]
  have hpow : 1 ≤ (1+z^2)^k := one_le_pow₀ (by nlinarith)
  nlinarith only [mul_le_mul_of_nonneg_right hpow
    (by positivity : 0 ≤ (1-Real.exp (r/2*s))^2 * t^2)]
end
end SharpBMV.Example
