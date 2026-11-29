import FiniteFeasibility
import SemiprimeCriterion

namespace SemiprimeProbes

open Feasibility FactorSwap

private def natPoint {d} (y : Fin d → ℕ) : Form d := fun i => (y i:ℚ)
private def score {d} (S : Finset ℕ) (f : ℕ → Form d) (x : Form d) :=
  ∑ i ∈ S, max 0 (val (f i) x)

private def advantage {d} (A B : Finset ℕ) (f g : ℕ → Form d) : Form d := fun i =>
  (∑ a ∈ A, f a i) - ∑ b ∈ B, g b i

private theorem advantage_val {d} (A B : Finset ℕ) (f g : ℕ → Form d) (x : Form d) :
    val (advantage A B f g) x = (∑ a ∈ A, val (f a) x) - ∑ b ∈ B, val (g b) x := by
  simp only [val,advantage,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_comm

private theorem bound {d} {A S : Finset ℕ} (ha : A⊆S) (f : ℕ → Form d) (x : Form d) :
    (∑ a ∈ A, val (f a) x) ≤ score S f x :=
  (Finset.sum_le_sum (fun _ _ => le_max_right _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => le_max_left _ _))

private theorem sharp {d} (S : Finset ℕ) (f : ℕ → Form d) (x : Form d) :
    ∃ A ∈ S.powerset, (∑ a ∈ A, val (f a) x) = score S f x := by
  refine ⟨S.filter (fun i => 0<val (f i) x),Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  rw [Finset.sum_filter,score]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

private def choices : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | i::is => let rest := choices is; rest ++ rest.map (insert i)

private theorem mem_choices {A : Finset ℕ} (xs : List ℕ) : A ∈ choices xs ↔ A⊆xs.toFinset := by
  induction xs generalizing A with
  | nil => simp [choices]
  | cons i xs ih =>
    simp only [choices,List.mem_append,List.mem_map,List.toFinset_cons,ih]
    constructor
    · rintro (h|⟨B,hB,rfl⟩)
      · exact h.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert i hB
    · intro h
      by_cases hi : i∈A
      · right
        refine ⟨A.erase i,?_,Finset.insert_erase hi⟩
        intro a ha
        exact (Finset.mem_insert.mp (h (Finset.mem_erase.mp ha).2)).resolve_left (Finset.mem_erase.mp ha).1
      · exact Or.inl fun a ha => (Finset.mem_insert.mp (h ha)).resolve_left (fun eq => hi (eq ▸ ha))

private def subsets (S : Finset ℕ) := choices (S.sort (·≤·))

@[local simp] private theorem mem_subsets {A S : Finset ℕ} : A ∈ subsets S ↔ A⊆S := by
  simp [subsets,mem_choices]

private def systems {d} (A H : Finset ℕ) (f g : ℕ → Form d) (extra : List (Form d)) :=
  extra ++ (subsets H).map (fun B => advantage A B f g)

private def dominates {d} (S H : Finset ℕ) (f g : ℕ → Form d) (extra : List (Form d)) :=
  !((subsets S).any fun A => test d (systems A H f g extra))

private theorem dominates_iff {d} (S H : Finset ℕ) (f g : ℕ → Form d) (extra : List (Form d)) :
    dominates S H f g extra = true ↔ ∀ y : Fin d → ℕ,
      (∀ t ∈ extra, 0 < val t (natPoint y)) → score S f (natPoint y) ≤ score H g (natPoint y) := by
  have bad : (∃ A ∈ S.powerset, feasible (systems A H f g extra)) ↔ ∃ y : Fin d → ℕ,
      (∀ t ∈ extra, 0 < val t (natPoint y)) ∧ score H g (natPoint y) < score S f (natPoint y) := by
    constructor
    · rintro ⟨A,hA,h⟩
      obtain ⟨y,all⟩ := (natural_iff _).mp h
      obtain ⟨B,hB,eq⟩ := sharp H g (natPoint y)
      refine ⟨y,fun t ht => all t (List.mem_append_left _ ht),?_⟩
      have win := all (advantage A B f g) (by simp [systems]; exact Or.inr ⟨B,Finset.mem_powerset.mp hB,rfl⟩)
      change 0 < val _ (natPoint y) at win
      rw [advantage_val,eq] at win
      exact lt_of_lt_of_le (by linarith) (bound (Finset.mem_powerset.mp hA) f (natPoint y))
    · rintro ⟨y,extra_ok,win⟩
      obtain ⟨A,hA,eq⟩ := sharp S f (natPoint y)
      refine ⟨A,hA,(natural_iff _).mpr ⟨y,?_⟩⟩
      intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact extra_ok t h
      · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
        have hsub : B⊆H := mem_subsets.mp hB
        change 0 < val _ (natPoint y)
        rw [advantage_val,eq]
        linarith [bound hsub g (natPoint y)]
  simpa [dominates,List.any_eq_true,test_iff,not_exists,not_and] using not_congr bad

private def gap (s t : ℕ) : Form 3 := ![-(s:ℚ),-(t:ℚ),1]
private def unitX : Form 3 := ![1,0,0]

private theorem gap_hinge (a b : ℕ) (y : Fin 3 → ℕ) :
    max 0 (val (gap a b) (natPoint y)) = ((y 2-(y 0*a+y 1*b):ℕ):ℚ) := by
  simp only [val,Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,gap,natPoint]
  simp
  by_cases h : y 0*a+y 1*b≤y 2
  · rw [Nat.cast_sub h]
    push_cast
    have h' : (y 0:ℚ)*a+(y 1:ℚ)*b≤y 2 := by exact_mod_cast h
    rw [max_eq_right (by nlinarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
    have h' : (y 2:ℚ) ≤ (y 0:ℚ)*a+(y 1:ℚ)*b := by exact_mod_cast (Nat.le_of_not_ge h)
    nlinarith

private def ordered (k : ℕ) (d : ℕ) := gap d (k/d)
private def central (k : ℕ) (d : ℕ) := gap (d+k/d) 0
private def unequal (k : ℕ) := k.divisors.filter (fun d => d ≠ k/d)

private theorem oriented (k : ℕ) (y : Fin 3 → ℕ) :
    score k.divisors (ordered k) (natPoint y) = (W k (y 0) (y 1) (y 2) : ℚ) := by
  simp [score,ordered,gap_hinge,W,divisorEval]

private theorem scaled (k : ℕ) (y : Fin 3 → ℕ) (hy : 0<y 0) :
    score (unequal k) (central k) (natPoint y) = (divisorEval k (off (y 2)) (y 0) (y 0) : ℚ) := by
  simp only [score,unequal,central,gap_hinge,Finset.sum_filter,divisorEval,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : a=k/a
  · simp only [if_neg (not_not_intro h),off,if_pos (congrArg (y 0*·) h),Nat.cast_zero]
  · simp [h,off,hy.ne',Nat.mul_add]

/-- A finite decision on the two shifts. The prefix algorithm in experiment.py is faster for scans. -/
def uniformTest (h k : ℕ) : Bool :=
  dominates (unequal k) (unequal h) (central k) (central h) [unitX] &&
  dominates k.divisors h.divisors (ordered k) (ordered h) []

theorem uniformTest_iff {h k : ℕ} (hh : 0<h) (hk : 0<k) :
    uniformTest h k = true ↔ Uniform h k := by
  rw [uniform_iff_directional hh hk]
  simp only [uniformTest,Bool.and_eq_true,dominates_iff,List.mem_singleton,List.not_mem_nil,
    false_implies,implies_true,forall_const,forall_eq]
  have unit_val (y : Fin 3 → ℕ) : val unitX (natPoint y) = (y 0:ℚ) := by
    simp [val,unitX,Fin.sum_univ_succ,natPoint]
  simp only [unit_val,Nat.cast_pos,oriented,Nat.cast_le]
  constructor
  · rintro ⟨cen,dir⟩
    constructor
    · intro n
      let y : Fin 3 → ℕ := ![1,0,n]
      have hy : 0<y 0 := by exact Nat.zero_lt_one
      have c := cen y hy
      rw [scaled _ _ hy,scaled _ _ hy] at c
      change ((divisorEval k (off n) 1 1:ℕ):ℚ) ≤ (divisorEval h (off n) 1 1:ℕ) at c
      rw [←twice_count,←twice_count,Nat.cast_le] at c
      omega
    · exact fun u v n => dir ![u,v,n]
  · rintro ⟨base,dir⟩
    constructor
    · intro y hy
      rw [scaled _ _ hy,scaled _ _ hy,Nat.cast_le,center _ _ _ hy,center _ _ _ hy]
      gcongr <;> apply base
    · exact fun y => dir _ _ _

end SemiprimeProbes
