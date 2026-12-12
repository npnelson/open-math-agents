import FormalConjectures.OpenQuantumProblems.«40»
import Positive

/-! Compare the strengthened lower bound with the original Boolean average.
This optional check imports the project file containing the conjectures.
Only the last type comparison mentions its lower conjecture. -/
open scoped Matrix ComplexOrder
open RefinedBMVShift
namespace OpenQuantumProblem40

theorem quantitative_lower {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (ha : A.PosDef) (hb : B.PosDef) (n m l : ℕ) :
    let z := (cfc Real.exp ((n:ℝ) • cfc Real.log A + (m:ℝ) • cfc Real.log B)).trace.re
    let g := positiveCorrection A B n m l
    0 ≤ g ∧ z + g ≤ (wordTraceAverage A B n m).re ∧
      (g = 0 ↔ n = 0 ∨ m = 0 ∨ Commute A B) ∧
      ((wordTraceAverage A B n m).re = z ↔ n = 0 ∨ m = 0 ∨ Commute A B) ∧
      ((wordTraceAverage A B n m).re = z + g ↔ n = 0 ∨ m = 0 ∨ Commute A B) := by
  have hw : (wordTraceAverage A B n m).re =
      OMA.Physics.refined_bmv_general_lower_bound.averageTrace n m A B :=
    bool_mean A B n m
  dsimp only
  rw [hw]
  exact positive_all ha hb n m l

theorem lower_from_quantitative :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef → ∀ n m : ℕ,
      (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
        (wordTraceAverage A B n m).re := by
  intro d A B ha hb n m
  have h := quantitative_lower A B ha hb n m 0
  exact (le_add_of_nonneg_right h.1).trans h.2.1

#check quantitative_lower
#print axioms quantitative_lower
#print axioms lower_from_quantitative
#check (fun {P : Prop} (_ _ : P) => True) lower_from_quantitative refined_bmv.parts.lower
end OpenQuantumProblem40
