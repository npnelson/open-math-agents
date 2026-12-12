import BoxDifferences

/-! One balanced bidegree controls the entire rectangle below it.
The proof only uses the two partitions of R-l. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

def stage (M : MomentArray) (l R : ℝ) (n : ℕ) :=
  ∀ α β γ δ : ℕ, α+β = n → γ+δ = n → 0 ≤ differenceTest M l R α β γ δ

theorem stage.lower {M : MomentArray} {l R : ℝ} {n : ℕ} (h : stage M l R n)
    (hl : l < R) (α β γ δ : ℕ) (hx : α+β ≤ n) (hy : γ+δ ≤ n) :
    0 ≤ differenceTest M l R α β γ δ := by
  let L := momentFunctional M
  have hs : ∀ i j k m, i+j = n → k+m = n → 0 ≤ L (boxTerm l R i j k m) := by
    intro i j k m hi hk
    rw [← difference_eq (momentFunctional_mon M)]
    exact h i j k m hi hk
  rw [difference_eq (momentFunctional_mon M)]
  change 0 ≤ L _
  suffices ∀ r : ℕ, ∀ i j k m : ℕ, i+j ≤ n → k+m ≤ n → i+j+k+m+r = n+n →
      0 ≤ L (boxTerm l R i j k m) from this (n+n-(α+β+γ+δ)) α β γ δ hx hy (by omega)
  intro r
  induction r with
  | zero =>
    intro i j k m hi hk hr
    exact hs i j k m (by omega) (by omega)
  | succ r ih =>
    intro i j k m hi hk hr
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hl)
    rw [← smul_eq_mul, ← map_smul]
    by_cases e : i+j < n
    · have he : (R-l) • boxTerm l R i j k m =
          boxTerm l R (i+1) j k m + boxTerm l R i (j+1) k m := by
        funext z
        simp only [boxTerm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [he, map_add]
      exact add_nonneg (ih _ _ _ _ (by omega) hk (by omega)) (ih _ _ _ _ (by omega) hk (by omega))
    · have he : (R-l) • boxTerm l R i j k m =
          boxTerm l R i j (k+1) m + boxTerm l R i j k (m+1) := by
        funext z
        simp only [boxTerm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [he, map_add]
      exact add_nonneg (ih _ _ _ _ hi (by omega) (by omega)) (ih _ _ _ _ hi (by omega) (by omega))

#print axioms stage.lower
end
end RefinedBMVShift
