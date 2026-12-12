import WordProjection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Independently of positivity, prescribe arbitrary mixed monomial
moments on the plane. Only polynomial evaluations are used below. -/
namespace RefinedBMVShift
noncomputable section
open MvPolynomial

theorem functional_exists (M : ℕ → ℕ → ℝ) :
    ∃ T : Functional, ∀ j k, T (mon j k) = M j k := by
  let val := fun (z : ℝ × ℝ) (i : Bool) => if i then z.2 else z.1
  let E : MvPolynomial Bool ℝ →ₗ[ℝ] Tests :=
    { toFun := fun p z => eval (val z) p
      map_add' := fun p q => by funext z; simp
      map_smul' := fun c p => by funext z; simp [Algebra.smul_def] }
  have hi : Function.Injective E := by
    intro p q h
    apply MvPolynomial.funext
    intro v
    have he : val (v false,v true) = v := by funext i; cases i <;> rfl
    have hh := congrFun h (v false,v true)
    change eval (val _) _ = eval (val _) _ at hh
    rwa [he] at hh
  obtain ⟨R,hR⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := basisMonomials Bool ℝ
  let m := fun e : Bool →₀ ℕ => M (e false) (e true)
  refine ⟨(B.constr ℝ m).comp R,fun j k => ?_⟩
  let e := Finsupp.single false j + Finsupp.single true k
  have he : E (B e) = mon j k := by
    have hp : B e = X false ^ j * X true ^ k := by
      rw [show B e = monomial e 1 from rfl]
      unfold e
      rw [monomial_add_single, X_pow_eq_monomial, X_pow_eq_monomial]
    rw [hp]
    funext z
    change eval (val z) _ = z.1^j*z.2^k
    rw [map_mul, map_pow, map_pow, eval_X, eval_X]
    rfl
  have hr : R (E (B e)) = B e := LinearMap.congr_fun hR _
  rw [← he, LinearMap.comp_apply, hr, Module.Basis.constr_basis]
  simp [m,e]

def momentFunctional (M : ℕ → ℕ → ℝ) := (functional_exists M).choose

theorem momentFunctional_mon (M : ℕ → ℕ → ℝ) (j k : ℕ) :
    momentFunctional M (mon j k) = M j k := (functional_exists M).choose_spec j k

#print axioms momentFunctional_mon
end
end RefinedBMVShift
