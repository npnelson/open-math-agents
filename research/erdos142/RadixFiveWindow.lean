import RadixPaths

/-! An eight-word certificate forces an interval with digit-sum difference
at least three inside a five-digit crossing. Words are read low digit first. -/

namespace Erdos142.RadixPaths.FiveWindow
open Finset

/-- Ternary word index, with the first processed digit written on the left. -/
def code : {n : ℕ} → Word n 3 → ℕ
  | 0,_ => 0
  | n+1,w => (w 0).val*3^n+code (fun i => w i.succ)

def extreme (v : Word 5 3) : ℕ :=
  if code v ∈ [8,35,72,89,153,170,207,234] then 1 else 0
def neighbour (e : Fin 2) (v : Word 5 3) : ℕ :=
  let y := if e=0 then code v else 242-code v
  if y ∈ [16,34,43,64,88,97,115,124,142,145,178,199,208,226] then 1 else 0

/-- Minimum and maximum of the endpoint difference over all prefixes,
including the empty prefix. Removing the first digit shifts every later sum. -/
def prefixRange : {n : ℕ} → Word n 3 → Word n 3 → ℤ × ℤ
  | 0,_,_ => (0,0)
  | _+1,x,z =>
    let d := (x 0).val - ((z 0).val : ℤ)
    let (l,h) := prefixRange (fun i => x i.succ) (fun i => z i.succ)
    (min 0 (d+l), max 0 (d+h))

def excursion {n : ℕ} (e : Fin 2) (w : Word n 6) : ℕ :=
  let (l,h) := prefixRange (output 0 e w) (output 2 e w)
  if h-l ≥ 3 then 1 else 0

private def check (e : Fin 2) (w : Word 5 6) : Prop :=
  extreme (output 0 e w)+extreme (output 2 e w) ≤
    neighbour e (output 1 e w)+2*excursion e w
private instance (e : Fin 2) (w : Word 5 6) : Decidable (check e w) := by unfold check; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate (e : Fin 2) (w : Word 5 6) : check e w := by
  have all : ∀ (e : Fin 2) (a b c d j : Fin 6), check e ![a,b,c,d,j] := by decide +kernel
  have rep : w = ![w 0,w 1,w 2,w 3,w 4] := by funext i; fin_cases i <;> rfl
  exact rep.symm ▸ all e (w 0) (w 1) (w 2) (w 3) (w 4)

theorem edge_bound (e : Fin 2) (w : Word 5 6) :
    extreme (output 0 e w)+extreme (output 2 e w) ≤
      neighbour e (output 1 e w)+2*excursion e w := certificate e w

set_option maxRecDepth 100000 in
private theorem card_extreme : (∑ v : Word 5 3, extreme v)=8 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem card_neighbour : ∀ e, (∑ v : Word 5 3, neighbour e v)=14 := by decide +kernel

private lemma integrate {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (p : I → ℝ) (F : I → V) (c g : V → ℝ) (h : ∀ v,(∑ i,if F i=v then p i else 0)=c v) :
    (∑ i,p i*g (F i))=∑ v,c v*g v := by
  simp_rw [←h,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
  simp [ite_mul]

/-- With uniform endpoints and a uniform middle word conditional on its
incoming carry, the exceptional paths have mass at least that of one word.
This is at least 1/243 of the total mass. -/
theorem excursion_mass {I : Type*} [Fintype I] (w : I → Word 5 6) (e : I → Fin 2)
    (p : I → ℝ) (hp : ∀ i,0≤p i) (c : Fin 2 → ℝ)
    (middle : ∀ v : Fin 2 × Word 5 3,
      (∑ i, if (e i,output 1 (e i) (w i))=v then p i else 0)=c v.1)
    (ends : ∀ r : Fin 3, r=0 ∨ r=2 → ∀ v : Word 5 3,
      (∑ i, if output r (e i) (w i)=v then p i else 0)=c 0+c 1) :
    c 0+c 1 ≤ ∑ i,p i*(excursion (e i) (w i) : ℝ) := by
  have endCount (r : Fin 3) (hr : r=0 ∨ r=2) := integrate p (fun i => output r (e i) (w i))
    (fun _ => c 0+c 1) (fun v => (extreme v : ℝ)) (ends r hr)
  have x := endCount 0 (Or.inl rfl); have z := endCount 2 (Or.inr rfl)
  have m := integrate p (fun i => (e i,output 1 (e i) (w i))) (fun v => c v.1)
    (fun v => (neighbour v.1 v.2 : ℝ)) middle
  rw [Fintype.sum_prod_type,Fin.sum_univ_two] at m
  simp only [←mul_sum,←Nat.cast_sum,card_extreme,card_neighbour] at x z m
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (show (extreme (output 0 (e i) (w i)) : ℝ)+extreme (output 2 (e i) (w i)) ≤
      neighbour (e i) (output 1 (e i) (w i))+2*(excursion (e i) (w i) : ℝ) by
        exact_mod_cast certificate (e i) (w i)) (hp i))
  simp only [mul_add,sum_add_distrib,show ∀ a b : ℝ,a*(2*b)=2*(a*b) by intros; ring,←mul_sum] at h
  norm_num at x z m
  linarith

end Erdos142.RadixPaths.FiveWindow
