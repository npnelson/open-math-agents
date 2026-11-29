import RadixPathTypes
import RadixCrossingHost

/-! The type-count matching embedded as actual disjoint integer progressions. -/

namespace Erdos142.RadixPaths
open Finset Erdos142.TernaryRigidity Erdos142.RadixCrossing

theorem embed_words {n : ℕ} (S : Finset (Word n 6))
    (decode : ∀ r, Set.InjOn (@fullWord n r) (S : Set (Word n 6))) :
    ∃ (L : ℤ) (A : Set ℤ) (P : S × Fin 3 → ℤ),
      FourFree A ∧ Function.Injective P ∧
      (∀ w r,P (w,r)∈A ∧ P (w,r)∈grid ((![0,L+translation n,2*L] : Fin 3 → ℤ) r)
        (fun i : Fin (n+1) => 2*radix i)) ∧
      ∀ w,P (w,0)+P (w,2)=2*P (w,1) := by
  obtain ⟨L,A,dist,hf,complete⟩ := chain_host n
  let b : Fin 3 → ℤ := ![0,L+translation n,2*L]
  let h (i : Fin (n+1)) := 2*radix i
  let P (p : S × Fin 3) := b p.2+value h (ternary (fullWord p.2 p.1.val))
  have member (r : Fin 3) : b r∈origins n L := by fin_cases r <;> simp [b,origins]
  have pos : 0 < L := lt_of_le_of_lt (abs_nonneg _) dist
  have bn : Function.Injective b := by
    intro r t eq
    have bd := abs_lt.mp dist
    fin_cases r <;> fin_cases t <;> first | rfl | (simp [b] at eq; omega)
  have boxed (u : Word (n+1) 3) : Box 2 (ternary u) :=
    fun i => by have := ternary_box u i; omega
  have nz (i) : h i≠0 := by dsimp [h,radix]; positivity
  refine ⟨L,A,P,hf,?_,?_,?_⟩
  · rintro ⟨u,r⟩ ⟨v,t⟩ same
    obtain ⟨c,words⟩ := enlarged_injective hf nz (complete _ (member r)) (complete _ (member t))
      (boxed _) (boxed _) same
    obtain rfl := bn c
    have eqw : fullWord r u.val=fullWord r v.val := by
      funext i; apply Fin.ext; have a := congrFun words i; dsimp [ternary] at a; omega
    exact Prod.ext (Subtype.ext (decode r u.property v.property eqw)) rfl
  · intro w r
    exact ⟨complete _ (member r) _ (ternary_box _),_,ternary_box _,rfl⟩
  · intro w
    have expand (v : Word (n+1) 3) : value h (ternary v)=2*number v-2*∑ i : Fin (n+1),radix i := by
      simp [number,value,ternary,h,sub_mul,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intros; ring
    change b 0+value h (ternary (fullWord 0 w.val))+(b 2+value h (ternary (fullWord 2 w.val)))=_
    simp only [P,expand]; change 0+_+(2*L+_)=2*(L+translation n+_)
    have identity := actual_crossing w.val; linarith

theorem integer_matching (k : ℕ) :
    let n := 12*k
    ∃ (L : ℤ) (A : Set ℤ) (S : Finset (Word n 6)) (P : S × Fin 3 → ℤ),
      FourFree A ∧ Function.Injective P ∧
      n.choose (5*k)*(7*k).choose (4*k)*3888^k≤3*4096^k*S.card ∧
      (∀ w r,P (w,r)∈A ∧ P (w,r)∈grid ((![0,L+translation n,2*L] : Fin 3 → ℤ) r)
        (fun i : Fin (n+1) => 2*radix i)) ∧
      ∀ w,P (w,0)+P (w,2)=2*P (w,1) := by
  intro n
  obtain ⟨S,bound,decode,_⟩ := five_four_three k
  obtain ⟨L,A,P,hf,inj,mem,eq⟩ := embed_words S decode
  exact ⟨L,A,S,P,hf,inj,bound,mem,eq⟩

end Erdos142.RadixPaths
