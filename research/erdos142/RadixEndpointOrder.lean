import Mathlib

/-! Two admissible endpoint kernels bracket the uniform word law at every
upper-half threshold. All counts read digits from most to least significant. -/

namespace Erdos142.RadixPaths.EndpointOrder
open Finset

abbrev Counts := Fin 9 → ℕ

/-- States 0..7 record the high carry, whether the endpoints have already
separated, and their orientation. State 8 generates a uniform ternary word. -/
def emit : Fin 9 → Fin 3 → Fin 3 :=
  ![![1,2,1],![1,2,2],![2,2,2],![0,2,1],![0,0,1],![1,0,1],![1,0,2],![0,0,0],![0,1,2]]
def dest : Fin 9 → Fin 3 → Fin 9 :=
  ![![0,0,6],![1,1,7],![2,2,6],![3,3,7],![2,4,4],![3,5,5],![2,6,6],![3,7,7],![8,8,8]]
def mate : Fin 9 → Fin 9 := ![1,0,3,2,5,4,7,6,8]
def carry (s : Fin 9) : ℕ := s.val/4
def mid (s : Fin 9) (j : Fin 3) : Fin 3 := if j=1 then 1 else if carry s=0 then 0 else 2

theorem compatible : ∀ s : Fin 9, s ≠ 8 → ∀ j : Fin 3,
    dest s j ≠ 8 ∧ dest (mate s) j=mate (dest s j) ∧
    ((emit s j).val:ℤ)+(emit (mate s) j).val-2*(mid s j).val =
      2+(carry (dest s j):ℤ)-5*(carry s:ℤ) := by decide

/-- For either side and either split flag, the six reverse choices are
in bijection with the six pairs (low carry, middle digit). -/
theorem middle_bijection : ∀ a : Fin 4, ∀ e : Fin 2, ∀ y : Fin 3,
    ∃! p : Fin 2 × Fin 3,
      let s : Fin 9 := ⟨4*p.1.val+a.val,by have := p.1.isLt; have := a.isLt; omega⟩
      carry (dest s p.2)=e.val ∧ mid s p.2=y := by unfold ExistsUnique; decide

theorem carry_independent : ∀ s t : Fin 9, s≠8 → t≠8 → carry s=carry t → ∀ j,
    mid s j=mid t j ∧ carry (dest s j)=carry (dest t j) := by decide

def reflectState : Fin 9 → Fin 9 := ![5,4,7,6,1,0,3,2,8]
theorem reflection : ∀ (s : Fin 9) (j : Fin 3),
    emit (reflectState s) (Fin.rev j)=Fin.rev (emit s j) ∧
    dest (reflectState s) (Fin.rev j)=reflectState (dest s j) := by decide

private def mass (v : Counts) := ∑ s, v s
private def after (v : Counts) (d : Fin 3) (t : Fin 9) :=
  ∑ s, ∑ j : Fin 3, if emit s j=d ∧ dest s j=t then v s else 0
private def larger (v : Counts) (d : Fin 3) :=
  ∑ a : Fin 3, if d<a then mass (after v a) else 0

private def swapCarry : Fin 9 → Fin 9 := ![4,5,6,7,0,1,2,3,8]

theorem relabel_carry : ∀ s : Fin 9, s≠8 →
    carry (swapCarry s)=1-carry s ∧ (swapCarry s).val%4=s.val%4 := by decide

private def adjust (flip : Bool) (v : Counts) : Counts := if flip then v ∘ swapCarry else v

private lemma mass_adjust (flip : Bool) (v : Counts) : mass (adjust flip v)=mass v := by
  cases flip
  · rfl
  · let E : Equiv.Perm (Fin 9) := ⟨swapCarry,swapCarry,by decide,by decide⟩
    exact Equiv.sum_comp E v

private lemma adjust_mono (flip : Bool) {v u : Counts} (h : v ≤ u) : adjust flip v ≤ adjust flip u := by
  cases flip
  · exact h
  · exact fun s => h (swapCarry s)

/-- Numerator of the strict upper-tail probability for the word threshold,
with one initial path for each unit of the state counts. -/
def above (v : Counts) (flip : ℕ → Bool) : List (Fin 3) → ℕ
  | [] => 0
  | d::w => larger v d * 3^w.length + above (adjust (flip w.length) (after v d)) flip w

private lemma conserved (v : Counts) : (∑ d : Fin 3, mass (after v d)) = 3*mass v := by
  unfold mass after
  have localSum (s : Fin 9) (j : Fin 3) :
      (∑ d : Fin 3, ∑ t : Fin 9, if emit s j=d ∧ dest s j=t then v s else 0)=v s := by
    simp [ite_and]
  calc
    _ = ∑ s, ∑ j, ∑ d, ∑ t, if emit s j=d ∧ dest s j=t then v s else 0 := by
      conv_lhs => enter [2,d]; rw [sum_comm]; enter [2,s]; rw [sum_comm]
      rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]
    _ = _ := by simp [localSum,←mul_sum]

private lemma partition (v : Counts) (d : Fin 3) :
    larger v d + mass (after v d) ≤ 3*mass v := by
  rw [←conserved]; unfold larger
  fin_cases d <;> simp [Fin.sum_univ_three,show (1:Fin 3)<2 by decide,
    show (0:Fin 3)<2 by decide,show ¬(2:Fin 3)<1 by decide] <;> omega

private lemma after_mono {v u : Counts} (h : v ≤ u) (d : Fin 3) : after v d ≤ after u d := by
  intro t; unfold after
  exact sum_le_sum fun s _ => sum_le_sum fun j _ => by split <;> simp_all [h s]

private lemma above_mono (flip : ℕ → Bool) {v u : Counts} (h : v ≤ u) (w : List (Fin 3)) :
    above v flip w ≤ above u flip w := by
  induction w generalizing v u with
  | nil => rfl
  | cons d w ih =>
    have main : larger v d ≤ larger u d := by
      apply sum_le_sum; intro a _; split
      · exact sum_le_sum fun s _ => after_mono h a s
      · rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ main) (ih (adjust_mono _ (after_mono h d)))

private lemma capacity (v : Counts) (flip : ℕ → Bool) (w : List (Fin 3)) : above v flip w ≤ mass v * 3^w.length := by
  induction w generalizing v with
  | nil => simp [above]
  | cons d w ih =>
    calc
      _ ≤ larger v d * 3^w.length + mass (after v d)*3^w.length :=
        by simpa only [above,mass_adjust] using Nat.add_le_add_left (ih (adjust (flip w.length) (after v d))) (larger v d * 3^w.length)
      _ = (larger v d + mass (after v d))*3^w.length := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (partition v d)).trans_eq (by simp; ring)

def flat : Counts := ![0,0,0,0,0,0,0,0,4]
def closePair : Counts := ![1,1,0,0,1,1,0,0,0]
def widePair : Counts := ![0,0,1,1,0,0,1,1,0]

/-- Number of ternary words strictly above the threshold in lexicographic order. -/
def uniformAbove : List (Fin 3) → ℕ
  | [] => 0
  | d::w => (2-d.val)*3^w.length + uniformAbove w

private theorem uniform_digit : ∀ d, (∀ s,after flat d s=flat s) ∧
    larger flat d=4*(2-d.val) := by decide

theorem uniform_count (flip : ℕ → Bool) (w : List (Fin 3)) : above flat flip w=4*uniformAbove w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have adj : ∀ b, adjust b flat=flat := by intro b; funext s; revert b s; decide
    rw [above,uniformAbove,funext (uniform_digit d).1,adj,(uniform_digit d).2,ih]; ring

private structure Row where
  left : Counts
  right : Counts
  slack : ℕ
  pastMiddle : Bool

private def rows : Fin 33 → Row := ![
  ⟨closePair,flat,0,false⟩,
  ⟨![1,1,0,1,1,1,1,0,0],flat,1,false⟩,
  ⟨![1,1,1,0,1,1,0,1,0],flat,1,false⟩,
  ⟨![1,1,0,0,0,0,0,1,0],flat,0,true⟩,
  ⟨![0,0,0,1,1,1,0,0,0],flat,0,true⟩,
  ⟨![1,1,1,1,1,1,1,1,0],flat,2,false⟩,
  ⟨![1,1,0,1,0,0,1,1,0],flat,3,true⟩,
  ⟨![0,0,1,1,1,1,0,1,0],flat,3,true⟩,
  ⟨![1,1,2,0,0,0,1,1,0],flat,3,true⟩,
  ⟨![0,0,1,1,1,1,2,0,0],flat,3,true⟩,
  ⟨![0,0,0,1,0,0,0,2,0],flat,2,true⟩,
  ⟨![0,0,0,2,0,0,0,1,0],flat,2,true⟩,
  ⟨![1,1,0,0,0,0,1,0,0],flat,1,true⟩,
  ⟨![0,0,1,0,1,1,0,0,0],flat,1,true⟩,
  ⟨![1,1,2,1,0,0,2,1,0],flat,6,true⟩,
  ⟨![0,0,2,1,1,1,2,1,0],flat,6,true⟩,
  ⟨![0,0,0,1,0,0,1,2,0],flat,3,true⟩,
  ⟨![0,0,1,2,0,0,0,1,0],flat,3,true⟩,
  ⟨![1,1,4,0,0,0,3,1,0],flat,9,true⟩,
  ⟨![0,0,3,1,1,1,4,0,0],flat,9,true⟩,
  ⟨flat,widePair,0,false⟩,
  ⟨flat,![0,0,1,0,0,0,0,1,0],1,false⟩,
  ⟨flat,![0,0,0,1,0,0,1,0,0],1,false⟩,
  ⟨flat,![0,0,2,1,0,0,2,0,0],0,true⟩,
  ⟨flat,![0,0,2,0,0,0,2,1,0],0,true⟩,
  ⟨flat,![0,0,0,0,0,0,0,0,0],2,false⟩,
  ⟨flat,![0,0,2,0,0,0,1,0,0],3,true⟩,
  ⟨flat,![0,0,1,0,0,0,2,0,0],3,true⟩,
  ⟨flat,![0,0,0,1,0,0,1,0,0],3,true⟩,
  ⟨flat,![0,0,1,0,0,0,0,1,0],3,true⟩,
  ⟨flat,![0,0,0,1,0,0,2,2,0],2,true⟩,
  ⟨flat,![0,0,2,2,0,0,0,1,0],2,true⟩,
  ⟨flat,![0,0,4,0,0,0,4,0,0],0,true⟩]

private def allowed (b : Bool) (d : Fin 3) := b || decide (1≤d)
private def advance (b : Bool) (d : Fin 3) := b || decide (d=2)

private def NextOK (p : Row) (d : Fin 3) (flip : Bool) (q : Row) : Prop :=
  q.pastMiddle=advance p.pastMiddle d ∧ (∀ s,adjust flip (after p.left d) s ≤ q.left s) ∧ (∀ s,q.right s ≤ adjust flip (after p.right d) s) ∧
  larger p.left d + q.slack ≤ 3*p.slack + larger p.right d

private instance (p : Row) (d : Fin 3) (flip : Bool) (q : Row) : Decidable (NextOK p d flip q) := by
  unfold NextOK; infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
private theorem certificate : ∀ (i : Fin 33) (d : Fin 3) (flip : Bool), allowed (rows i).pastMiddle d=true →
    larger (rows i).left d + mass (after (rows i).left d) ≤ 3*(rows i).slack+larger (rows i).right d ∨
    ∃ j : Fin 33, NextOK (rows i) d flip (rows j) := by decide +kernel

/-- A word is on the upper half when its first digit different from one is
two. The all-ones threshold belongs to the upper half as well. -/
def upper : Bool → List (Fin 3) → Bool
  | _, [] => true
  | b,d::w => allowed b d && upper (advance b d) w

private lemma invariant (flip : ℕ → Bool) (w : List (Fin 3)) (i : Fin 33) (h : upper (rows i).pastMiddle w=true) :
    above (rows i).left flip w ≤ (rows i).slack*3^w.length + above (rows i).right flip w := by
  induction w generalizing i with
  | nil => simp [above]
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := Bool.and_eq_true_iff.mp h
    rcases certificate i d (flip w.length) hd with stop | ⟨j,past,left,right,slack⟩
    · have a := Nat.mul_le_mul_right (3^w.length) stop
      have b := capacity (adjust (flip w.length) (after (rows i).left d)) flip w
      rw [mass_adjust] at b
      simp only [above,List.length_cons,pow_succ]
      nlinarith only [a,b,Nat.zero_le (above (adjust (flip w.length) (after (rows i).right d)) flip w)]
    · have a := Nat.mul_le_mul_right (3^w.length) slack
      have b := (above_mono flip left w).trans (ih j (past ▸ hw))
      have c := above_mono flip right w
      simp only [above,List.length_cons,pow_succ]
      nlinarith only [a,b,c]

/-- The common endpoint law from the closest split has smaller upper tails
than uniform. The widest split gives the reverse inequality at every rank.
The carry may switch labels between any successive positions, allowing arbitrary
coordinatewise reflections before comparing words. -/
theorem sandwich (flip : ℕ → Bool) (w : List (Fin 3)) (h : upper false w=true) :
    above closePair flip w ≤ 4*uniformAbove w ∧ 4*uniformAbove w ≤ above widePair flip w := by
  have a := invariant flip w 0 h; have b := invariant flip w 20 h
  change above closePair flip w ≤ 0*3^w.length+above flat flip w at a
  change above flat flip w ≤ 0*3^w.length+above widePair flip w at b
  simpa [uniform_count] using And.intro a b

end Erdos142.RadixPaths.EndpointOrder
