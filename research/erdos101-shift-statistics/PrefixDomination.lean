import Mathlib.Tactic

namespace PrefixDomination

/-- Each factor sum below the sample size contributes the available starting positions. -/
def score : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, n => (n-x) + score xs n

private theorem score_zero (xs : List ℕ) (n : ℕ) (low : ∀ x ∈ xs, n≤x) :
    score xs n = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [score, Nat.sub_eq_zero_of_le (low x (by simp)),
      ih (fun y hy => low y (by simp [hy]))]

private theorem prefix_bound (xs : List ℕ) (n j : ℕ) (hj : j≤xs.length) :
    j*n ≤ (xs.take j).sum + score xs n := by
  induction xs generalizing j with
  | nil => simp_all
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      have bound := ih j (by simpa using hj)
      simp only [List.take_succ_cons, List.sum_cons, score, Nat.succ_mul]
      omega

private theorem sharp_for_size (xs : List ℕ) (ord : xs.Pairwise (·≤·)) (n : ℕ) :
    ∃ j≤xs.length, j*n = (xs.take j).sum + score xs n := by
  induction xs with
  | nil => exact ⟨0,by simp,by simp [score]⟩
  | cons x xs ih =>
    obtain ⟨low, sorted⟩ := List.pairwise_cons.mp ord
    by_cases hx : x≤n
    · obtain ⟨j,hj,he⟩ := ih sorted
      refine ⟨j+1,by simpa using hj,?_⟩
      simp only [List.take_succ_cons, List.sum_cons, score, Nat.succ_mul]
      omega
    · refine ⟨0,by simp,?_⟩
      have ht := score_zero xs n (fun y hy => le_trans (by omega : n≤x) (low y hy))
      simp [score,ht,Nat.sub_eq_zero_of_le (by omega : n≤x)]

private theorem sharp_for_rank (xs : List ℕ) (ord : xs.Pairwise (·≤·))
    (j L : ℕ) (hj : j≤xs.length) (low : ∀ x ∈ xs, L≤x) :
    ∃ n≥L, j*n = (xs.take j).sum + score xs n := by
  induction xs generalizing j L with
  | nil =>
    have : j=0 := by simpa using hj
    exact ⟨L,le_rfl,by simp [this,score]⟩
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨L,le_rfl,by simp [score_zero _ _ low]⟩
    | succ j =>
      obtain ⟨hx, sorted⟩ := List.pairwise_cons.mp ord
      obtain ⟨n,hn,he⟩ := ih sorted j x (by simpa using hj) hx
      refine ⟨n,le_trans (low x (by simp)) hn,?_⟩
      simp only [List.take_succ_cons, List.sum_cons, score, Nat.succ_mul]
      omega

/-- One record works at every integer sample size exactly when it wins every prefix sum. -/
theorem domination_iff (record challenger : List ℕ)
    (hr : record.Pairwise (·≤·)) (hc : challenger.Pairwise (·≤·))
    (lengths : challenger.length ≤ record.length) :
    (∀ n, score challenger n ≤ score record n) ↔
      ∀ j≤challenger.length, (record.take j).sum ≤ (challenger.take j).sum := by
  constructor
  · intro wins j hj
    obtain ⟨n,_,hn⟩ := sharp_for_rank record hr j 0 (le_trans hj lengths) (by simp)
    have bound := prefix_bound challenger n j hj
    have comp := wins n
    omega
  · intro prefixes n
    obtain ⟨j,hj,he⟩ := sharp_for_size challenger hc n
    have bound := prefix_bound record n j (le_trans hj lengths)
    have comp := prefixes j hj
    omega

/-- The factor sum decreases as the smaller divisor increases up to the square root. -/
private def gapsThrough (k bound : ℕ) : List ℕ :=
  (((List.range (bound+1)).filter fun a =>
    0<a ∧ k%a=0 ∧ a<k/a).map fun a => a+k/a).reverse

def factorGaps (k : ℕ) := gapsThrough k k.sqrt

theorem mem_factorGaps {k s : ℕ} : s ∈ factorGaps k ↔
    ∃ a b : ℕ, 0<a ∧ a<b ∧ a*b=k ∧ a+b=s := by
  simp only [factorGaps, gapsThrough, List.mem_reverse, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨_,ha,hd,hab⟩,hs⟩
    exact ⟨a,k/a,ha,hab,by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)],hs⟩
  · rintro ⟨a,b,ha,hab,rfl,rfl⟩
    have hroot : a≤(a*b).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left a hab.le)
    exact ⟨a,by simp [Nat.mul_div_cancel_left _ ha, ha, hab, hroot]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obstruction_pair_all_sizes (n : ℕ) :
    score (factorGaps 30240) n ≤ score (factorGaps 27720) n := by
  simp only [factorGaps, show Nat.sqrt 27720=166 by norm_num, show Nat.sqrt 30240=173 by norm_num]
  apply (domination_iff (gapsThrough 27720 166) (gapsThrough 30240 173)
    (by decide) (by decide) (by decide)).mpr _ n
  have certificate : ∀ j : Fin ((gapsThrough 30240 173).length+1),
      ((gapsThrough 27720 166).take j.val).sum ≤ ((gapsThrough 30240 173).take j.val).sum := by decide
  intro j hj
  exact certificate ⟨j,by omega⟩

end PrefixDomination
