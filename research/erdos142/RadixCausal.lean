import RadixPaths

/-! If the left and middle digits are uniform at every prefix, the right
endpoint has a prescribed, nonzero adjacent product moment as soon as its
one-digit centre frequency is correct. -/

namespace Erdos142.RadixPaths.Causal
open Finset

def full (e : Fin 2) (p : Fin 6 → ℝ) : Prop :=
  ∀ r : Fin 3,r=0 ∨ r=1 → ∀ d,(∑ j,if letter r e j=d then p j else 0)=1/3
def z (e : Fin 2) (j : Fin 6) : ℤ := (letter 2 e j).val-1
private def spin (e : Fin 2) : ℤ := if e=0 then 1 else -1
private lemma six (f : Fin 6 → ℝ) : (∑ j,f j)=f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp [Fin.sum_univ_succ]

private lemma shape (e : Fin 2) (p : Fin 6 → ℝ) (h : full e p) :
    p 2=0 ∧ p 5=1/3 ∧ p 0+p 1=1/3 ∧ p 1=p 3 ∧ p 4=p 0 := by
  have tab : ∀ (e : Fin 2) j,
      (letter 0 e j=letter 0 e 0 ↔ j=0 ∨ j=3) ∧
      (letter 0 e j=letter 0 e 5 ↔ j=2 ∨ j=5) ∧
      (letter 1 e j=letter 1 e 0 ↔ j=0 ∨ j=1 ∨ j=2) ∧
      (letter 1 e j=letter 1 e 3 ↔ j=3 ∨ j=4) ∧
      (letter 1 e j=letter 1 e 5 ↔ j=5) := by decide
  have a := h 0 (Or.inl rfl) (letter 0 e 0)
  have b := h 0 (Or.inl rfl) (letter 0 e 5)
  have c := h 1 (Or.inr rfl) (letter 1 e 0)
  have d := h 1 (Or.inr rfl) (letter 1 e 3)
  have f := h 1 (Or.inr rfl) (letter 1 e 5)
  simp_rw [(tab e _).1,six] at a
  simp_rw [(tab e _).2.1,six] at b
  simp_rw [(tab e _).2.2.1,six] at c
  simp_rw [(tab e _).2.2.2.1,six] at d
  simp_rw [(tab e _).2.2.2.2,six] at f
  norm_num [Fin.ext_iff] at a b c d f
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

private lemma mean (e : Fin 2) (p : Fin 6 → ℝ) (h : full e p) :
    (∑ j,p j*(z e j:ℝ))=(spin e:ℝ)/3 := by
  obtain ⟨a,b,c,d,f⟩ := shape e p h
  have t : ∀ (e : Fin 2),
      z e 0=spin e ∧ z e 1=0 ∧ z e 2= -(spin e) ∧
      z e 3=0 ∧ z e 4= -(spin e) ∧ z e 5=spin e := by decide
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := t e
  rw [six,h0,h1,h2,h3,h4,h5]
  push_cast
  linear_combination (spin e : ℝ) * (f.symm - a + b)

/-- For any mixture over initial states the displayed identity persists.
If the first right digit is uniform its centre probability is 1/3, forcing
the adjacent centred product to have mean 2/9. -/
theorem adjacent (e : Fin 2) (p : Fin 6 → ℝ) (q : Fin 6 → Fin 6 → ℝ)
    (h : full e p) (ht : ∀ j,full (next e j) (q j)) :
    3*(∑ j,p j*(z e j : ℝ)*(∑ k,q j k*(z (next e j) k:ℝ)))+
      (∑ j,if letter 2 e j=1 then p j else 0)=1 := by
  obtain ⟨a,b,c,d,f⟩ := shape e p h
  have table : ∀ e j,spin (next e j)*z e j+(if letter 2 e j=1 then 1 else 0)=
      (if j=2 then -1 else 1) := by decide
  have per (j : Fin 6) :
      3*(p j*(z e j:ℝ)*((spin (next e j):ℝ)/3))+(if letter 2 e j=1 then p j else 0)=p j := by
    by_cases special : j=2
    · subst j; simp [a]
    · have t := table e j
      by_cases zero : letter 2 e j=1 <;> simp only [zero,special,if_true,if_false] at t ⊢
      · have v : (spin (next e j):ℝ)*(z e j:ℝ)+1=1 := by exact_mod_cast t
        linear_combination p j*v
      · have v : (spin (next e j):ℝ)*(z e j:ℝ)+0=1 := by exact_mod_cast t
        linear_combination p j*v
  simp_rw [mean _ _ (ht _)]
  rw [mul_sum,←sum_add_distrib]; simp only [per]; rw [six]; linarith

end Erdos142.RadixPaths.Causal
