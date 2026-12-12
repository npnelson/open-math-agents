import LevelCut

/-! Combine individual expansions only after selecting the appropriate
side of the cut. Every finite sum preserves the uniform remainder. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

variable {r : ℂ → Fin d → ℂ} {g h : Fin d → PowerSeries ℝ} {t : ℝ}

def branchTail (f : ℂ → ℂ) (g : PowerSeries ℝ) :=
  ∀ k : ℕ, ∃ H : Polynomial ℂ, realAxis H ∧
    upperTail (fun z => z^k * f z - H.eval z) (-(coeff (k+2) g))

def upperChoice (r : ℂ → Fin d → ℂ) (a : Fin d → ℝ) (t : ℝ) :=
  ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ∀ i, 0 < (r z i).im ↔ t < a i

theorem branchTail.sum (h : ∀ i, branchTail (fun z => r z i) (g i)) (s : Finset (Fin d)) :
    ∀ k : ℕ, ∃ H : Polynomial ℂ, realAxis H ∧
      upperTail (fun z => z^k * (∑ i ∈ s, r z i) - H.eval z)
        (-(∑ i ∈ s, coeff (k+2) (g i))) := by
  intro k
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,by intro z _; simp,?_⟩
    intro ε he
    exact ⟨0,fun z _ _ => by simpa using he⟩
  | @insert i s hi ih =>
    obtain ⟨H,hH,ht⟩ := ih
    obtain ⟨A,hA,ha⟩ := h i k
    refine ⟨A+H,?_,?_⟩
    · intro z hz
      simp only [Polynomial.eval_add, Complex.add_im, hA z hz, hH z hz, add_zero]
    · have he := ha.linear ht 1 1
      simp only [Complex.ofReal_one,one_mul] at he
      simp only [sum_insert hi, Polynomial.eval_add, mul_add, neg_add, ← sub_add_sub_comm]
      exact he

theorem branch_combination (ht : 0 < t) (ha : ∀ i, a i ≠ t)
    (he : reciprocalData L h g t) (hc : upperChoice r a t)
    (hs : ∀ i, branchTail (fun z => r z i) (g i)) :
    tailMoments r 1 (cutTable a (seriesTable a L) t) := by
  intro k
  obtain ⟨H,hH,hq⟩ := branchTail.sum hs (univ.filter (fun i => t < a i)) k
  refine ⟨H,hH,?_⟩
  obtain ⟨R,hR⟩ := hc
  simp only [table_from_series he ht ha, ← Finset.sum_filter]
  intro ε hε
  obtain ⟨S,hS⟩ := hq ε hε
  refine ⟨max R S,fun z hz hw => ?_⟩
  have he' := hR z hz (lt_of_le_of_lt (le_max_left _ _) hw)
  have hset : upperSet (r z) = univ.filter (fun i => t < a i) :=
    Finset.ext fun i => by simp [upperSet, he' i]
  rw [weighted, upper_eq, hset, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
  exact hS z hz (lt_of_le_of_lt (le_max_right _ _) hw)

#print axioms branch_combination
end
end RefinedBMVShift
