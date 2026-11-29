import RadixIntegerMatching

/-! Weighted collisions of two independent paths through the carry automaton. -/

namespace Erdos142.RadixPaths.Collision
open Finset

def rowWeight : Fin 6 → ℕ := ![23,37,23,42,42,69]

private def potential (r : Fin 3) (e f : Fin 2) : ℕ :=
  if r = 1 ∨ e = f then 45 else 43

private theorem step_bound : ∀ r e f,
    (∑ j : Fin 6, ∑ k : Fin 6, if letter r e j = letter r f k then
      rowWeight j * rowWeight k * potential r (next e j) (next f k) else 0)
      ≤ 18706 * potential r e f := by decide

private def mass {n : ℕ} (w : Word n 6) := ∏ i, rowWeight (w i)

private lemma total (n : ℕ) : (∑ w : Word n 6, mass w) = 236 ^ n := by
  have h : (∑ j, rowWeight j) = 236 := by decide
  simpa [Word, mass, h] using
    (Fintype.prod_sum (fun (_ : Fin n) (j : Fin 6) => rowWeight j)).symm

private def same {V : Type*} [DecidableEq V] (x y : V) : ℕ := if x=y then 1 else 0

private def energy (n : ℕ) (r : Fin 3) (e f : Fin 2) : ℕ :=
  ∑ u : Word n 6, ∑ v : Word n 6,
    mass u * mass v * same (output r e u) (output r f v)

private lemma split_word {n q : ℕ} (g : Word (n+1) q → ℕ) :
    ∑ w, g w = ∑ j, ∑ u : Word n q, g (Fin.cons j u) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Fin q)
  exact (E.sum_comp g).symm.trans (Fintype.sum_prod_type _)

private lemma same_cons {n : ℕ} (j k : Fin 3) (u v : Word n 3) :
    same (Fin.cons j u : Word (n+1) 3) (Fin.cons k v : Word (n+1) 3) = same j k * same u v := by
  by_cases hj : j=k <;> by_cases hw : u=v <;> simp [same,Fin.cons_inj,hj,hw]

private lemma energy_step (n : ℕ) (r : Fin 3) (e f : Fin 2) :
    energy (n+1) r e f = ∑ j : Fin 6, ∑ k : Fin 6,
      (rowWeight j * rowWeight k * same (letter r e j) (letter r f k)) *
        energy n r (next e j) (next f k) := by
  unfold energy
  rw [split_word]
  apply sum_congr rfl
  intro j _
  simp_rw [split_word (q := 6) (n := n)]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mass, Fin.prod_univ_succ,output,Fin.cons_zero,Fin.cons_succ,same_cons,mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

private lemma energy_bound (n : ℕ) (r : Fin 3) (e f : Fin 2) :
    43 * energy n r e f ≤ 18706 ^ n * potential r e f := by
  induction n generalizing e f with
  | zero =>
    have h : energy 0 r e f = 1 := by simp [energy,mass,output,same,Word]
    rw [h]; simp [potential]; split <;> decide
  | succ n ih =>
    rw [energy_step,pow_succ]
    let a (j k : Fin 6) := rowWeight j * rowWeight k * same (letter r e j) (letter r f k)
    calc
      _ = ∑ j, ∑ k, a j k * (43 * energy n r (next e j) (next f k)) := by
        simp only [a,mul_sum]; apply sum_congr rfl; intro j _; apply sum_congr rfl
        intro k _; ring
      _ ≤ ∑ j, ∑ k, a j k * (18706^n * potential r (next e j) (next f k)) :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => Nat.mul_le_mul_left _ (ih _ _)
      _ = 18706^n * ∑ j, ∑ k, if letter r e j=letter r f k then
            rowWeight j * rowWeight k * potential r (next e j) (next f k) else 0 := by
        simp only [mul_sum]; apply sum_congr rfl; intro j _; apply sum_congr rfl
        intro k _; dsimp [a,same]; split <;> simp_all; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (step_bound r e f)).trans_eq (by ring)

private def degree {n : ℕ} (r : Fin 3) (x : Word n 3) :=
  ∑ w : Word n 6, mass w * same (output r 0 w) x

private lemma energy_eq (n : ℕ) (r : Fin 3) :
    (∑ x : Word n 3, degree r x ^ 2) = energy n r 0 0 := by
  simp only [degree,sq,sum_mul,mul_sum,energy]
  rw [sum_comm]; apply sum_congr rfl; intro u _
  rw [sum_comm]; apply sum_congr rfl; intro v _
  simp [same,mul_ite,ite_mul,eq_comm,Nat.mul_comm]

/-- All ranks admit role-disjoint crossings at the indicated rational rate. -/
theorem weighted_matching (n : ℕ) :
    ∃ S : Finset (Word n 6), Good S ∧ 43 * (236^2)^n ≤ 405 * 18706^n * S.card := by
  classical
  obtain ⟨S,_,gs,cover⟩ := maximal_cover (univ : Finset (Word n 6))
  let U : Finset (Fin 3 × Word n 3) := univ.biUnion fun r =>
    (S.image (output r 0)).image (Prod.mk r)
  have size : U.card ≤ 3 * S.card := by
    calc
      _ ≤ ∑ r : Fin 3, ((S.image (output r 0)).image (Prod.mk r)).card := card_biUnion_le
      _ ≤ ∑ _r : Fin 3, S.card := sum_le_sum fun _ _ => card_image_le.trans card_image_le
      _ = _ := by simp
  let d (p : Fin 3 × Word n 3) := degree p.1 p.2
  have hit : 236 ^ n ≤ ∑ p ∈ U, d p := by
    rw [← total]; simp only [d,degree]; rw [sum_comm]
    apply sum_le_sum; intro w _
    obtain ⟨v,hv,r,eq⟩ := cover w (mem_univ _)
    have mem : (r,output r 0 w) ∈ U := mem_biUnion.mpr ⟨r,mem_univ _,
      mem_image.mpr ⟨_,mem_image.mpr ⟨v,hv,eq.symm⟩,rfl⟩⟩
    exact (by simp [same] : mass w = mass w * same (output r 0 w) (output r 0 w)).le.trans
      (single_le_sum (f := fun p : Fin 3 × Word n 3 => mass w * same (output p.1 0 w) p.2)
        (fun _ _ => Nat.zero_le _) mem)
  have bound : 43 * (∑ p, d p ^ 2) ≤ 3 * (18706^n * 45) := by
    rw [Fintype.sum_prod_type,mul_sum]
    simp only [d,energy_eq]
    exact (sum_le_sum (fun r _ => energy_bound n r 0 0)).trans_eq (by simp [potential])
  have h := (Nat.pow_le_pow_left hit 2).trans (sq_sum_le_card_mul_sum_sq.trans
    (Nat.mul_le_mul size (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))))
  refine ⟨S,gs,?_⟩
  calc
    43 * (236^2)^n = 43 * (236^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 n]
    _ ≤ 43 * ((3*S.card) * ∑ p, d p ^ 2) := Nat.mul_le_mul_left _ h
    _ = (3*S.card) * (43 * ∑ p, d p ^ 2) := by ring
    _ ≤ (3*S.card) * (3*(18706^n*45)) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

open Erdos142.TernaryRigidity Erdos142.RadixCrossing

theorem integer_weighted (n : ℕ) :
    ∃ (L : ℤ) (A : Set ℤ) (S : Finset (Word n 6)) (P : S × Fin 3 → ℤ),
      FourFree A ∧ Function.Injective P ∧ 43 * (236^2)^n ≤ 405 * 18706^n * S.card ∧
      (∀ w r, P (w,r) ∈ A ∧ P (w,r) ∈ grid ((![0,L+translation n,2*L] : Fin 3 → ℤ) r)
        (fun i : Fin (n+1) => 2*radix i)) ∧
      ∀ w, P (w,0)+P (w,2)=2*P (w,1) := by
  obtain ⟨S,gs,bound⟩ := weighted_matching n
  have decode (r : Fin 3) : Set.InjOn (@fullWord n r) (S : Set (Word n 6)) := by
    intro u hu v hv eq; apply gs r hu hv
    exact funext fun i => by simpa [fullWord] using congrFun eq i.castSucc
  obtain ⟨L,A,P,hf,inj,mem,eq⟩ := embed_words S decode
  exact ⟨L,A,S,P,hf,inj,bound,mem,eq⟩

end Erdos142.RadixPaths.Collision
