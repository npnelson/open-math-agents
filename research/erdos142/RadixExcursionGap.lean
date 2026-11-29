import RadixFiveWindow
import RadixUniform

/-! A six-digit cover valid even if the incoming carry depends on the middle
word. Concatenating blocks gives an exponential loss for a matching that
avoids excursions in the indicated five-digit windows. -/

namespace Erdos142.RadixPaths.FiveWindow
open Finset

private def tail {n q} (w : Word (n+1) q) : Word n q := fun i => w i.succ
private def endHit (x : Word 6 3) := extreme (tail x)
private def midHit (y : Word 6 3) :=
  if y 0=0 then neighbour 0 (tail y) else if y 0=2 then neighbour 1 (tail y)
  else max (neighbour 0 (tail y)) (neighbour 1 (tail y))

/-- A quiet block has no interval of displacement three among its last five digits. -/
def quiet (e : Fin 2) (w : Word 6 6) : Prop := excursion (next e (w 0)) (tail w)=0

private lemma tail_out {n} (r : Fin 3) (e : Fin 2) (w : Word (n+1) 6) :
    tail (output r e w)=output r (next e (w 0)) (tail w) := by funext i; rfl

private lemma mid_le (e : Fin 2) (w : Word 6 6) :
    neighbour (next e (w 0)) (tail (output 1 e w)) ≤ midHit (output 1 e w) := by
  have reset : ∀ (e : Fin 2) (j : Fin 6),
      (letter 1 e j=0 → next e j=0) ∧ (letter 1 e j=2 → next e j=1) := by decide
  have head : output 1 e w 0=letter 1 e (w 0) := rfl
  unfold midHit
  split_ifs with h k
  · rw [(reset e (w 0)).1 (head ▸ h)]
  · rw [(reset e (w 0)).2 (head ▸ k)]
  · generalize next e (w 0) = t
    fin_cases t
    · exact le_max_left ..
    · exact le_max_right ..

private lemma six_bound (e : Fin 2) (w : Word 6 6) (h : quiet e w) :
    endHit (output 0 e w)+endHit (output 2 e w) ≤ midHit (output 1 e w) := by
  have a := edge_bound (next e (w 0)) (tail w)
  rw [show excursion (next e (w 0)) (tail w)=0 from h,Nat.mul_zero,Nat.add_zero] at a
  have m := mid_le e w
  rw [tail_out] at m
  simpa only [endHit,tail_out] using a.trans m

set_option maxRecDepth 100000 in
private theorem counts : (∑ x : Word 6 3,endHit x)=24 ∧ (∑ y : Word 6 3,midHit y)=46 := by
  decide +kernel

private lemma small (x : Word 6 3) : endHit x≤1 ∧ midHit x≤1 := by
  have a (z : Word 5 3) : extreme z≤1 := by unfold extreme; split <;> decide
  have b (e : Fin 2) (z : Word 5 3) : neighbour e z≤1 := by unfold neighbour; dsimp; split_ifs <;> decide
  exact ⟨a _,by unfold midHit; split_ifs <;> simp [b]⟩

private noncomputable def leftWeight (x : Word 6 3) : ℝ := (1561/1560)*(1-endHit x/51)
private noncomputable def midWeight (x : Word 6 3) : ℝ := (1560/1561)^2*(1+midHit x/50)
private noncomputable def weights (r : Fin 3) := if r=1 then midWeight else leftWeight

/-- Three small word sets cover every concatenation of quiet blocks. In a
matching, injectivity in each role bounds its size by three times the bound. -/
theorem quiet_cover (k : ℕ) :
    ∃ E : Fin 3 → Finset (Fin k → Word 6 3),
      (∀ r, ((E r).card : ℝ) ≤ (728999/1000 : ℝ)^k) ∧
      ∀ W : Fin 3 → Fin k → Word 6 3,
        (∀ i, ∃ e w, quiet e w ∧ ∀ r, W r i=output r e w) → ∃ r,W r ∈ E r := by
  let ρ : ℝ := (728999/1000)/729
  have norm : (3:ℝ)^6*ρ=728999/1000 := by norm_num [ρ]
  have pos (r : Fin 3) (x : Word 6 3) : 0 ≤ weights r x := by
    have a : (endHit x:ℝ) ≤ 1 := by exact_mod_cast (small x).1
    have b : (0:ℝ) ≤ midHit x := by positivity
    unfold weights; split <;> dsimp [leftWeight,midWeight] <;> linarith
  have sums (r : Fin 3) : (∑ x, weights r x) ≤ 3^6*ρ := by
    have a : (∑ x : Word 6 3,(endHit x:ℝ))=24 := by exact_mod_cast counts.1
    have b : (∑ x : Word 6 3,(midHit x:ℝ))=46 := by exact_mod_cast counts.2
    rw [norm]; by_cases h : r=1 <;>
      simp [weights,h,leftWeight,midWeight,←mul_sum,sum_sub_distrib,sum_add_distrib,
        ←sum_div,a,b,Word] <;> norm_num
  have edge (e : Fin 2) (w : Word 6 6) (h : quiet e w) :
      1 ≤ ∏ r,weights r (output r e w) := by
    have hx := (small (output 0 e w)).1
    have hz := (small (output 2 e w)).1
    have hm := (small (output 1 e w)).2
    have hh := six_bound e w h
    simp only [Fin.prod_univ_three,weights,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,
      if_false,if_true,leftWeight,midWeight]
    generalize endHit (output 0 e w)=x at *
    generalize endHit (output 2 e w)=z at *
    generalize midHit (output 1 e w)=y at *
    interval_cases x <;> interval_cases z <;> interval_cases y <;> norm_num at *
  simpa only [norm] using Uniform.block_cover_on quiet weights ρ pos sums edge k

end Erdos142.RadixPaths.FiveWindow
