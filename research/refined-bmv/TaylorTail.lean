import RootError
import SeriesReality

/-! Reverse the finite polynomial of a Taylor approximation. Its real
coefficients preserve the boundary imaginary part. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

theorem reverse_approx (g : PowerSeries ℝ) (n : ℕ) :
    ∃ p : Polynomial ℂ, realAxis p ∧ ∀ z : ℂ, z ≠ 0 →
      z^n * approxRoot (toComplexSeries g) n z = z*p.eval z + ↑(coeff n g) := by
  induction n with
  | zero =>
    refine ⟨0,fun z _ => by simp,fun z _ => ?_⟩
    simp [approxRoot,trunc_succ,toComplexSeries,coeff_map]
  | succ n ih =>
    obtain ⟨p,hp,h⟩ := ih
    refine ⟨Polynomial.X * p + Polynomial.C (↑(coeff n g):ℂ),?_,?_⟩
    · intro z hz
      simp [Complex.mul_im,hp z hz,hz]
    intro z hz
    have hh : approxRoot (toComplexSeries g) (n+1) z =
        approxRoot (toComplexSeries g) n z + (↑(coeff (n+1) g):ℂ)*(z⁻¹)^(n+1) := by
      unfold approxRoot
      rw [trunc_succ _ (n+1),Polynomial.eval_add,Polynomial.eval_monomial,toComplexSeries,coeff_map]
      rfl
    rw [hh,mul_add]
    have ee : z^(n+1)*((↑(coeff (n+1) g):ℂ)*(z⁻¹)^(n+1)) = (↑(coeff (n+1) g):ℂ) := by
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz,one_pow,mul_one]
    rw [ee, pow_succ',mul_assoc z (z^n),h z hz,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]

theorem tail_of_match {g : PowerSeries ℝ} {i : Fin d}
    (h : ∀ n : ℕ, Tendsto (fun z => z^n * (approxRoot (toComplexSeries g) n z - scaled r i z))
      (cobounded ℂ) (𝓝 0)) : branchTail (fun z => r z i) g := by
  intro k
  obtain ⟨p,hp,he⟩ := reverse_approx g (k+2)
  refine ⟨p,hp,?_⟩
  intro ε hε
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    ((h (k+2)).eventually (Metric.ball_mem_nhds (0:ℂ) hε))
  refine ⟨max R 0,fun z _ hz => ?_⟩
  rw [max_lt_iff] at hz
  have hn := norm_pos_iff.mp hz.2
  have hx := @hR z hz.1.le
  rw [dist_zero_right,mul_sub,he z hn, scaled,pow_add,show z^k*z^2*(z⁻¹*r z i) =
    z*(z^k*r z i) by field_simp] at hx
  rw [Complex.ofReal_neg,← norm_neg,show -(z*(z^k*r z i-p.eval z)+ -(↑(coeff (k+2) g):ℂ)) =
    z*p.eval z + (↑(coeff (k+2) g):ℂ) - z*(z^k*r z i) by ring]
  exact hx

#print axioms tail_of_match
end
end RefinedBMVShift
