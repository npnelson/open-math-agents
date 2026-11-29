import RadixPaths

/-! Long runs of forced rows constrain even laws with an anticipatory split.
At most two uniform words' worth of mass can split an isolated neutral row
unequally when all other rows in the block are forced. -/

namespace Erdos142.RadixPaths.ForcedRuns
open Finset

def marked {n : ℕ} (j : Fin 6) (k : Fin (n+1)) : Word n 6 :=
  fun i => if i.val=k.val then j else 5

private lemma injective {n : ℕ} (j : Fin 6) (hj : j≠5) : Function.Injective (@marked n j) := by
  intro k l he
  have witness (a b : Fin (n+1)) (h : marked j a=marked j b) (ha : a.val<n) : a.val=b.val := by
    have q := congrFun h (⟨a.val,ha⟩ : Fin n)
    by_contra hab; simp [marked,hab,hj] at q
  apply Fin.ext
  by_cases hk : k.val<n
  · exact witness k l he hk
  by_cases hl : l.val<n
  · exact (witness l k he.symm hl).symm
  omega

private lemma pure {n : ℕ} (j : Fin 6) : marked j (Fin.last n)=(fun _ => 5) := by
  funext i; simp [marked,Nat.ne_of_lt i.isLt]

private lemma role {n} (r : Fin 3) (j : Fin 6) (pair : r=0 ∧ j=2 ∨ r=2 ∧ j=0)
    (e : Fin 2) (w : Word n 6) (ok : ∀ i,w i=5 ∨ w i=j) :
    output r e w=(fun _ => if e=0 then 2 else 0) := by
  have tab : ∀ (r : Fin 3) (j : Fin 6), (r=0 ∧ j=2 ∨ r=2 ∧ j=0) →
      ∀ (e : Fin 2) (k : Fin 6), (k=5 ∨ k=j) →
      letter r e k=(if e=0 then 2 else 0) ∧ next e k=e := by decide
  induction n generalizing e with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have t := tab r j pair e (w 0) (ok 0)
    have v := ih e (fun i => w i.succ) (fun i => ok i.succ)
    funext i; refine Fin.cases ?_ (fun a => ?_) i
    · exact t.1
    · simpa only [output,Fin.cons_succ,t.2] using congrFun v a

private lemma mid_pure {n} (e : Fin 2) (w : Word n 6) :
    output 1 e w=(fun _ => 1) ↔ w=(fun _ => 5) := by
  have tab : ∀ (e : Fin 2) (j : Fin 6),letter 1 e j=1 ↔ j=5 := by decide
  induction n generalizing e with
  | zero => exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    constructor
    · intro h; apply funext; refine Fin.cases ((tab e _).mp (congrFun h 0)) ?_
      have ht : output 1 (next e (w 0)) (fun i => w i.succ)=(fun _ => 1) :=
        funext fun a => by simpa only [output,Fin.cons_succ] using congrFun h a.succ
      exact fun a => congrFun ((ih _ _).mp ht) a
    · rintro rfl; funext i; refine Fin.cases ((tab e 5).mpr rfl) ?_ i
      exact fun a => congrFun ((ih (next e 5) (fun _ => 5)).mpr rfl) a

/-- The inequality requires only unconditional uniform marginals of the
three words. The mass of one word in any role is a. -/
theorem isolated_split {n : ℕ} (p : Fin 2 → Word n 6 → ℝ) (hp : ∀ e w,0≤p e w)
    (a : ℝ) (uniform : ∀ (r : Fin 3) (v : Word n 3),
      (∑ e : Fin 2,∑ w : Word n 6,if output r e w=v then p e w else 0)=a) :
    (∑ e : Fin 2,∑ i : Fin n,(p e (marked 0 i.castSucc)+p e (marked 2 i.castSucc))) ≤ 2*a := by
  have waitMass := uniform 1 (fun _ => 1)
  simp_rw [mid_pure] at waitMass
  simp only [sum_ite_eq',mem_univ,if_true] at waitMass
  have bound (r : Fin 3) (j : Fin 6) (pair : r=0 ∧ j=2 ∨ r=2 ∧ j=0) :
      (∑ e : Fin 2,∑ k : Fin (n+1),p e (marked j k))≤2*a := by
    let pay (e : Fin 2) (v : Word n 3) (w : Word n 6) := if output r e w=v then p e w else 0
    let f (e : Fin 2) (w : Word n 6) := pay e (fun _ => 0) w+pay e (fun _ => 2) w
    have pos (e v w) : 0≤pay e v w := by unfold pay; split <;> simp [hp]
    have jj : j≠5 := by rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
    have localBound (e : Fin 2) : (∑ k : Fin (n+1),p e (marked j k))≤∑ w,f e w := by
      calc
        _ ≤ ∑ k : Fin (n+1),f e (marked j k) := by
          apply sum_le_sum; intro k _
          have h := role r j pair e (marked j k) (fun i => by unfold marked; split <;> simp)
          by_cases he : e=0
          · simp only [he,if_true] at h
            have hit : pay e (fun _ => 2) (marked j k)=p e (marked j k) := by simp [pay,he,h]
            exact hit ▸ le_add_of_nonneg_left (pos e (fun _ => 0) (marked j k))
          · simp only [he,if_false] at h
            have hit : pay e (fun _ => 0) (marked j k)=p e (marked j k) := by simp [pay,h]
            exact hit ▸ le_add_of_nonneg_right (pos e (fun _ => 2) (marked j k))
        _ = ∑ w ∈ univ.image (marked j),f e w := (sum_image (fun _ _ _ _ q => injective j jj q)).symm
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun w => add_nonneg (pos _ _ w) (pos _ _ w)
    have h := sum_le_sum (s:=univ) (fun e _ => localBound e)
    have total (v : Word n 3) : (∑ e : Fin 2,∑ w : Word n 6,pay e v w)=a := uniform r v
    simp only [f,sum_add_distrib,total] at h; linarith
  have x := bound 0 2 (Or.inl ⟨rfl,rfl⟩); have z := bound 2 0 (Or.inr ⟨rfl,rfl⟩)
  simp_rw [Fin.sum_univ_castSucc (fun k : Fin (n+1) => p _ (marked _ k))] at x z
  simp only [pure,sum_add_distrib,waitMass] at x z
  simp only [sum_add_distrib]; linarith

/-- Every non-forced row chooses the same one of the two unequal neutral splits. -/
def monochrome {n : ℕ} (j : Fin 6) (w : Word n 6) : Prop :=
  w≠(fun _ => 5) ∧ ∀ i,w i=5 ∨ w i=j

private instance {n} (j : Fin 6) (w : Word n 6) : Decidable (monochrome j w) := by
  unfold monochrome; infer_instance

/-- The same budget covers all nonempty placements and all multiplicities
of the exceptional row, for both choices of orientation combined. -/
theorem all_placements {n : ℕ} (p : Fin 2 → Word n 6 → ℝ) (hp : ∀ e w,0≤p e w)
    (a : ℝ) (uniform : ∀ (r : Fin 3) (v : Word n 3),
      (∑ e : Fin 2,∑ w : Word n 6,if output r e w=v then p e w else 0)=a) :
    (∑ e : Fin 2,∑ w : Word n 6,if monochrome 0 w ∨ monochrome 2 w then p e w else 0)≤2*a := by
  let pay (r : Fin 3) (v : Word n 3) (e : Fin 2) (w : Word n 6) :=
    if output r e w=v then p e w else 0
  let cost (r : Fin 3) (e : Fin 2) (w : Word n 6) :=
    pay r (fun _ => 0) e w + pay r (fun _ => 2) e w
  have pos (r v e w) : 0≤pay r v e w := by unfold pay; split <;> simp [hp]
  have nn (r e w) : 0≤cost r e w := add_nonneg (pos _ _ _ _) (pos _ _ _ _)
  have cover (r : Fin 3) (j : Fin 6) (e : Fin 2) (w : Word n 6)
      (pair : r=0 ∧ j=2 ∨ r=2 ∧ j=0) (moves : ∀ i,w i=5 ∨ w i=j) : p e w≤cost r e w := by
    have h := role r j pair e w moves
    by_cases he : e=0
    · simp only [he,if_true] at h
      have hit : pay r (fun _ => 2) e w=p e w := by simp [pay,he,h]
      exact hit ▸ le_add_of_nonneg_left (pos r (fun _ => 0) e w)
    · simp only [he,if_false] at h
      have hit : pay r (fun _ => 0) e w=p e w := by simp [pay,h]
      exact hit ▸ le_add_of_nonneg_right (pos r (fun _ => 2) e w)
  have point (e : Fin 2) (w : Word n 6) :
      (if monochrome 0 w ∨ monochrome 2 w then p e w else 0) +
        2*(if w=(fun _ => 5) then p e w else 0) ≤ cost 0 e w+cost 2 e w := by
    by_cases wait : w=(fun _ => 5)
    · have x := cover 0 2 e w (Or.inl ⟨rfl,rfl⟩) (fun i => Or.inl (congrFun wait i))
      have z := cover 2 0 e w (Or.inr ⟨rfl,rfl⟩) (fun i => Or.inl (congrFun wait i))
      have no : ¬(monochrome 0 w ∨ monochrome 2 w) :=
        fun q => q.elim (fun t => t.1 wait) (fun t => t.1 wait)
      rw [if_neg no,if_pos wait,zero_add]; linarith
    · simp only [wait,if_false,mul_zero,add_zero]
      split_ifs with h
      · rcases h with z|x
        · linarith [cover 2 0 e w (Or.inr ⟨rfl,rfl⟩) z.2,nn 0 e w]
        · linarith [cover 0 2 e w (Or.inl ⟨rfl,rfl⟩) x.2,nn 2 e w]
      · exact add_nonneg (nn _ _ _) (nn _ _ _)
  have h := sum_le_sum (s:=univ) (fun e _ => sum_le_sum (s:=univ) (fun w _ => point e w))
  have pureMass := uniform 1 (fun _ => 1)
  simp_rw [mid_pure] at pureMass
  have total (r v) : (∑ e : Fin 2,∑ w : Word n 6,pay r v e w)=a := uniform r v
  simp only [cost,sum_add_distrib,←mul_sum,total,pureMass] at h
  linarith

end Erdos142.RadixPaths.ForcedRuns
