import RootTuples

/-! The sum with largest imaginary part among all subsets is strict when
there are no real roots. The sum itself is invariant under relabelling. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

def upperPart (x : ℂ) := if 0 < x.im then x else 0
def upperSum (v : Fin d → ℂ) := ∑ i, upperPart (v i)
def upperSet (v : Fin d → ℂ) := Finset.univ.filter (fun i => 0 < (v i).im)

theorem sum_of_entries {v w : Fin d → ℂ} (h : entries v = entries w) :
    upperSum v = upperSum w := by
  have he := congrArg (fun s : Multiset ℂ => (s.map upperPart).sum) h
  simp only [entries, Multiset.map_map] at he
  exact he

theorem entries_property {v w : Fin d → ℂ} (h : entries v = entries w)
    {P : ℂ → Prop} (hp : ∀ i, P (w i)) (i : Fin d) : P (v i) := by
  have he : v i ∈ entries v := Multiset.mem_map.mpr ⟨i, Finset.mem_univ i,rfl⟩
  rw [h] at he
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp he
  rw [← hj]
  exact hp j

theorem upper_eq (v : Fin d → ℂ) : upperSum v = ∑ i ∈ upperSet v, v i := by
  simp only [upperSet, Finset.sum_filter, upperSum, upperPart]

theorem upper_unique {v : Fin d → ℂ} (hn : ∀ i, (v i).im ≠ 0)
    {S : Finset (Fin d)} (he : upperSum v = ∑ i ∈ S, v i) : S = upperSet v := by
  have hi := congrArg Complex.im he
  have ht : (∑ i ∈ S, v i) = ∑ i, if i ∈ S then v i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [upperSum, ht, Complex.im_sum, Complex.im_sum] at hi
  have hle (i : Fin d) (_ : i ∈ Finset.univ) :
      (if i ∈ S then v i else (0:ℂ)).im ≤ (upperPart (v i)).im := by
    unfold upperPart
    split_ifs <;> simp_all only [Complex.zero_im] <;> linarith
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp hi.symm
  ext i
  have h := hh i (Finset.mem_univ _)
  have hz := hn i
  simp only [upperSet, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold upperPart at h
  split_ifs at h <;> simp_all only [Complex.zero_im]
  tauto

theorem stable_set {v : Fin d → ℂ} (hn : ∀ i, (v i).im ≠ 0) :
    ∀ᶠ w in 𝓝 v, upperSet w = upperSet v := by
  have h : ∀ᶠ w in 𝓝 v, ∀ i, 0 < (w i).im ↔ 0 < (v i).im := by
    apply eventually_all.mpr
    intro i
    have hc := (Complex.continuous_im.comp (continuous_apply i)).tendsto v
    rcases (hn i).lt_or_gt with e|e
    · filter_upwards [hc.eventually (gt_mem_nhds e)] with w hw
      exact iff_of_false (not_lt.mpr (le_of_lt hw)) (not_lt.mpr e.le)
    · filter_upwards [hc.eventually (lt_mem_nhds e)] with w hw
      exact iff_of_true hw e
  filter_upwards [h] with w hw
  exact Finset.ext fun i => by simp [upperSet, hw i]

#print axioms upper_unique
end
end RefinedBMVShift
