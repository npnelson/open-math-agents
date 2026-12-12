import FiniteStages
import GramBox

/-! Cofinal finite sign tests suffice for both the target and its quantitative refinement. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open Filter

def GridSigns (d : ℕ) := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ FiniteStage d n

theorem mixed_of_grid (h : GridSigns d) : MixedSigns d := by
  intro a B ha hb
  obtain ⟨p,hp,hq,hl,hr,ha',hy,hb'⟩ := gram_box ha hb
  refine ⟨leftEnd p,rightEnd p,hl,hr,ha',hy,hb',?_⟩
  intro α β γ δ _ _
  rw [← hp, ← hq]
  by_contra! hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 (negative_persists p hr α β γ δ hn)
  obtain ⟨n,hn',hs⟩ := h N
  exact hN n hn' hs

open NormedSpace in
theorem quantitative_of_grid (rep : GridSigns d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable (countable_of_mixed (mixed_of_grid rep))) hn h hm F

theorem general_of_grid (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : GridSigns d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable (countable_of_mixed (mixed_of_grid geom)))

/-- Any violation of the target forces failures at *every* sufficiently large stage. -/
theorem grid_failure {n m : ℕ} (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) <
      ((NormedSpace.exp (n • H + m • K)).trace).re) :
    ∀ᶠ k in atTop, ¬ FiniteStage d k := by
  have hg : ¬ GridSigns d := fun hs => h.not_ge (general_of_grid d n m hd hn hm H K hH hK hs)
  unfold GridSigns at hg
  push Not at hg
  exact eventually_atTop.2 hg

#check general_of_grid
#print axioms quantitative_of_grid
#print axioms general_of_grid
#print axioms grid_failure
end
end RefinedBMVShift
