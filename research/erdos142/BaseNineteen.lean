import HilbertCube

/-! A radix-19 product of the subset sums of 1, 7, 8. -/

namespace Erdos142.HilbertCube
open Finset Erdos142.TernaryRigidity

def alphabet : Finset ℤ := {0,1,7,8,9,15,16}
private def sums19 : Finset ℤ := {0,1,2,7,8,9,10,14,15,16,17,18,22,23,24,25,30,31,32}

private lemma sum_mem (x y : ℤ) (hx : x∈alphabet) (hy : y∈alphabet) : x+y∈sums19 :=
  (show ∀ x∈alphabet, ∀ y∈alphabet, x+y∈sums19 by decide) x hx y hy

private lemma same_mod (x y : ℤ) (hx : x∈sums19) (hy : y∈sums19)
    (eq : x%19=y%19) : x=y :=
  (show ∀ x∈sums19, ∀ y∈sums19, x%19=y%19 → x=y by decide) x hx y hy eq

private lemma alphabet_free : FourFree (alphabet : Set ℤ) := by
  rintro a d h0 h1 h2 h3
  have e : ∀ a∈alphabet, ∀ b∈alphabet, 2*b-a∈alphabet → 3*b-2*a∈alphabet → a=b := by decide
  have := e a h0 (a+d) h1 (by rwa [show 2*(a+d)-a=a+2*d by ring])
    (by rwa [show 3*(a+d)-2*a=a+3*d by ring])
  omega

private def radixStep (A : Set ℤ) : Set ℤ := {a | ∃ x∈alphabet, ∃ y∈A, a=x+19*y}

private theorem radixStep_free {A : Set ℤ} (hf : FourFree A) : FourFree (radixStep A) := by
  rintro a d ⟨x,hx,p,hp,e0⟩ ⟨y,hy,q,hq,e1⟩ ⟨z,hz,s,hs,e2⟩ ⟨w,hw,t,ht,e3⟩
  have l := same_mod (x+z) (y+y) (sum_mem _ _ hx hz) (sum_mem _ _ hy hy) (by omega)
  have r := same_mod (y+w) (z+z) (sum_mem _ _ hy hw) (sum_mem _ _ hz hz) (by omega)
  have zero : y-x=0 := alphabet_free x (y-x) hx (by rwa [show x+(y-x)=y by omega])
    (by rwa [show x+2*(y-x)=z by omega]) (by rwa [show x+3*(y-x)=w by omega])
  have highZero := hf p (q-p) hp (by rwa [show p+(q-p)=q by omega])
    (by rwa [show p+2*(q-p)=s by omega]) (by rwa [show p+3*(q-p)=t by omega])
  omega

def axis19 (j : ℕ) : ℤ :=
  (if j%3=0 then 1 else if j%3=1 then 7 else 8)*19^(j/3)

private lemma axis_succ3 (j : ℕ) : axis19 (j+3)=19*axis19 j := by
  simp [axis19,pow_succ]; ring

private lemma small_digit {x y z : ℤ} (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) (hz : 0≤z ∧ z≤1) :
    x+7*y+8*z∈alphabet := by
  obtain ⟨xl,xu⟩ := hx; obtain ⟨yl,yu⟩ := hy; obtain ⟨zl,zu⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide

private lemma cube_next (n : ℕ) : Cube (fun i : Fin (n+3) => axis19 i.val) 0 ⊆
    radixStep (Cube (fun i : Fin n => axis19 i.val) 0) := by
  rintro _ ⟨x,hx,rfl⟩
  let y (i : Fin n) := x i.succ.succ.succ
  refine ⟨x 0+7*x 1+8*x 2,small_digit (hx _) (hx _) (hx _),value (fun i : Fin n => axis19 i.val) y,
    ⟨y,fun i => hx i.succ.succ.succ,by simp⟩,?_⟩
  simp only [zero_add,value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fin.sum_univ_succ,
    Fin.val_zero,Fin.val_succ,show axis19 0=1 by decide,show axis19 1=7 by decide,
    show axis19 2=8 by decide,axis_succ3]
  change _=x 0+7*x 1+8*x 2+19*∑ i : Fin n, y i*axis19 i.val
  rw [mul_sum]
  have eq : (∑ i : Fin n, y i*(19*axis19 i.val))=∑ i : Fin n,19*(y i*axis19 i.val) := by
    apply sum_congr rfl; intro; intros; ring
  rw [show (0 : Fin (n+2)).succ=1 by apply Fin.ext; simp,
    show ((0 : Fin (n+1)).succ.succ : Fin (n+3))=2 by apply Fin.ext; simp]
  linear_combination eq

theorem radix19_free (n : ℕ) : FourFree (Cube (fun i : Fin n => axis19 i.val) 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 3≤n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
      have step := radixStep_free (ih j (by omega))
      exact fun a d h0 h1 h2 h3 => step a d (cube_next j h0) (cube_next j h1)
        (cube_next j h2) (cube_next j h3)
    · have sub : Cube (fun i : Fin n => axis19 i.val) 0 ⊆ (alphabet:Set ℤ) := by
        rintro _ ⟨x,hx,rfl⟩
        interval_cases n <;> simp [value,Fin.sum_univ_succ,axis19,alphabet] <;>
          (have := hx 0; have := hx 1; omega)
      exact fun a d h0 h1 h2 h3 => alphabet_free a d (sub h0) (sub h1) (sub h2) (sub h3)

theorem axis19_pos (j : ℕ) : 0<axis19 j := by
  unfold axis19; split_ifs <;> positivity

private lemma coef_bounds (j : ℕ) : (19:ℤ)^(j/3)≤axis19 j ∧ axis19 j≤8*19^(j/3) := by
  unfold axis19; split_ifs <;> constructor <;> nlinarith only [show 0≤(19:ℤ)^(j/3) by positivity]

theorem axis19_injective : Function.Injective axis19 := by
  intro i j eq
  have notLess (a b : ℕ) (e : axis19 a=axis19 b) : ¬a/3<b/3 := by
    intro lt
    have le : (19:ℤ)^(a/3+1)≤19^(b/3) := pow_le_pow_right₀ (by decide) lt
    have := (coef_bounds a).2
    have := (coef_bounds b).1
    rw [pow_succ] at le
    have pos : 0<(19:ℤ)^(a/3) := by positivity
    omega
  have same : i/3=j/3 := by have := notLess i j eq; have := notLess j i eq.symm; omega
  unfold axis19 at eq
  rw [same] at eq
  have p : (19:ℤ)^(j/3)≠0 := by positivity
  have := mul_right_cancel₀ p eq
  split_ifs at this <;> omega

theorem axis19_upper (n : ℕ) (i : Fin (n+1)) : axis19 i.val ≤ 8*(19:ℤ)^(n/3) :=
  (coef_bounds i.val).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by decide) (Nat.div_le_div_right (by omega))) (by decide))

end Erdos142.HilbertCube
