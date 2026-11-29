import RadixPaths

/-! Exact displacement moment forced by three uniform word marginals and a
uniform future middle word conditional on the incoming carry. -/

namespace Erdos142.RadixPaths.Displacement
open Finset

private def centered (d : Fin 3) : ℚ := (d.val : ℚ) - 1
def digitSum {n : ℕ} (v : Word n 3) : ℚ := ∑ i, centered (v i)

private def advance (e : Fin 2) (d : Fin 3) : Fin 2 :=
  if d = 0 then 0 else if d = 1 then e else 1
private def sDigit (e : Fin 2) (d : Fin 3) : ℚ :=
  if e = 0 then (if d = 0 then 0 else if d = 1 then 2 else -1)
  else (if d = 0 then 1 else if d = 1 then -2 else 0)
private theorem read : ∀ e j, advance e (letter 1 e j) = next e j ∧
    centered (letter 0 e j)+centered (letter 2 e j)=sDigit e (letter 1 e j) := by decide +kernel

private def combined : {n : ℕ} → Fin 2 → Word n 3 → ℚ
  | 0, _, _ => 0
  | _+1, e, y => sDigit e (y 0) + combined (advance e (y 0)) (fun i => y i.succ)

private lemma combined_eq {n : ℕ} (e : Fin 2) (w : Word n 6) :
    digitSum (output 0 e w)+digitSum (output 2 e w)=combined e (output 1 e w) := by
  induction n generalizing e with
  | zero => simp [digitSum,combined]
  | succ n ih =>
    have tail := ih (next e (w 0)) (fun i => w i.succ)
    simp only [digitSum,Fin.sum_univ_succ,output,Fin.cons_zero,Fin.cons_succ,combined,(read e (w 0)).1]
    dsimp [digitSum] at tail; linarith [tail,(read e (w 0)).2]

private lemma split_word {n : ℕ} (f : Word (n+1) 3 → ℚ) :
    ∑ w, f w = ∑ d, ∑ v : Word n 3, f (Fin.cons d v) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)
  exact (E.sum_comp f).symm.trans (Fintype.sum_prod_type _)

private lemma moment_step {n : ℕ} (a : ℚ) (g : Word n 3 → ℚ) :
    (∑ v, (a+g v)^2) = 3^n*a^2+2*a*(∑ v, g v)+(∑ v, g v^2) := by
  simp only [add_sq,sum_add_distrib,←mul_sum]; simp [Word]

private lemma first_step {n : ℕ} (a : ℚ) (g : Word n 3 → ℚ) :
    (∑ v : Word n 3, (a+g v)) = 3^n*a+(∑ v, g v) := by simp [sum_add_distrib,Word]

private lemma endpoint_moments (n : ℕ) :
    (∑ v : Word n 3,digitSum v)=0 ∧
    3*(∑ v : Word n 3,digitSum v^2)=2*n*3^n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    have d (j : Fin 3) (v : Word n 3) : digitSum (Fin.cons j v : Word (n+1) 3)=centered j+digitSum v := by
      simp [digitSum,Fin.sum_univ_succ]
    constructor
    · rw [split_word]; simp_rw [d,first_step]; norm_num [Fin.sum_univ_three,centered,ih.1]
    · rw [split_word]; simp_rw [d,moment_step]
      norm_num [Fin.sum_univ_three,centered,ih.1,pow_succ (3:ℚ) n]
      nlinarith [ih.2]

private lemma combined_moments (n : ℕ) : ∀ e : Fin 2,
    2*(∑ y : Word n 3,combined e y)=(if e=0 then 1 else -1)*((3:ℚ)^n-1) ∧
    6*(∑ y : Word n 3,combined e y^2)=16*n*3^n-9*((3:ℚ)^n-1) := by
  induction n with
  | zero => simp [combined]
  | succ n ih =>
    have h0 := ih 0; have h1 := ih 1
    norm_num at h0 h1
    have d0 : (2 : Fin 3) ≠ 0 := by decide
    have d1 : (2 : Fin 3) ≠ 1 := by decide
    rintro e
    constructor
    · rw [split_word]; simp only [combined,Fin.cons_zero,Fin.cons_succ]
      simp_rw [first_step]
      fin_cases e <;> norm_num [Fin.sum_univ_three,advance,sDigit,d0,d1,pow_succ (3:ℚ) n] <;> linarith [h0.1,h1.1]
    · rw [split_word]; simp only [combined,Fin.cons_zero,Fin.cons_succ]
      simp_rw [moment_step]
      fin_cases e <;> norm_num [Fin.sum_univ_three,advance,sDigit,d0,d1,pow_succ (3:ℚ) n] <;> nlinarith [h0.1,h1.1,h0.2,h1.2]

private lemma integrate {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (p : I → ℚ) (F : I → V) (c g : V → ℚ) (h : ∀ v,(∑ i,if F i=v then p i else 0)=c v) :
    (∑ i, p i*g (F i))=∑ v,c v*g v := by
  simp_rw [←h,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
  simp [ite_mul]

/-- Each endpoint word has the same mass. At each incoming carry, all middle
words have equal mass. The sum of squared endpoint displacements is then fixed.
Dividing by the total mass gives (3/2)(1-3^(-n)). -/
theorem moment {I : Type*} [Fintype I] (n : ℕ) (w : I → Word n 6) (e : I → Fin 2)
    (p : I → ℚ) (c : Fin 2 → ℚ)
    (middle : ∀ v : Fin 2 × Word n 3,
      (∑ i, if (e i,output 1 (e i) (w i))=v then p i else 0)=c v.1)
    (ends : ∀ r : Fin 3, r=0 ∨ r=2 → ∀ v : Word n 3,
      (∑ i, if output r (e i) (w i)=v then p i else 0)=c 0+c 1) :
    2 * (∑ i, p i * (digitSum (output 0 (e i) (w i))-digitSum (output 2 (e i) (w i)))^2)
      = 3*(c 0+c 1)*((3:ℚ)^n-1) := by
  let X (i : I) := digitSum (output 0 (e i) (w i))
  let Z (i : I) := digitSum (output 2 (e i) (w i))
  have extMom (r : Fin 3) (hr : r=0 ∨ r=2) :=
    integrate p (fun i => output r (e i) (w i)) (fun _ => c 0+c 1) (fun v => digitSum v^2) (ends r hr)
  have ex := extMom 0 (Or.inl rfl); have ez := extMom 2 (Or.inr rfl)
  rw [←mul_sum] at ex ez
  have mid := integrate p (fun i => (e i,output 1 (e i) (w i))) (fun v => c v.1)
    (fun v => combined v.1 v.2 ^ 2) middle
  rw [Fintype.sum_prod_type,Fin.sum_univ_two] at mid
  simp only [←mul_sum] at mid
  have identity (i : I) : p i*((X i-Z i)^2)=
      2*(p i*(X i)^2)+2*(p i*(Z i)^2)-p i*(combined (e i) (output 1 (e i) (w i)))^2 := by
    rw [←combined_eq]; dsimp [X,Z]; ring
  change 2*(∑ i, p i*((X i-Z i)^2))=_
  simp only [identity,sum_sub_distrib,sum_add_distrib,←mul_sum]
  dsimp [X,Z]; rw [ex,ez,mid]
  linear_combination (8/3)*(c 0+c 1)*(endpoint_moments n).2 -
    (c 0/3)*(combined_moments n 0).2 - (c 1/3)*(combined_moments n 1).2

end Erdos142.RadixPaths.Displacement
