import Ququart24
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The elementary lower bound, together with the existence theorem.
This file is separate from the proof of the proposed Left to Solve statement. -/
namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis
open scoped Classical
noncomputable section

def cut {m : ℕ} (x y z : Fin m → Local) : Prop :=
  ∀ (u : Local) (w : PairState), u ≠ 0 → w ≠ 0 →
    ∃ i, overlap u (x i) * overlap w (pairState (y i) (z i)) ≠ 0

def attainable (m : ℕ) : Prop :=
  ∃ a b c : Fin m → Local,
    (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
    (∀ i j, i ≠ j →
      overlap (a i) (a j) * overlap (b i) (b j) * overlap (c i) (c j) = 0) ∧
    cut a b c ∧ cut b c a ∧ cut c a b

theorem sixteen {m : ℕ} {x y z : Fin m → Local} (h : cut x y z)
    (u : Local) (hu : u ≠ 0) :
    16 ≤ ∑ j, if overlap u (x j) ≠ 0 then (1:ℕ) else 0 := by
  let s := Finset.univ.filter (fun j => overlap u (x j) ≠ 0)
  let f : PairState →ₗ[ℂ] (↥s → ℂ) := {
    toFun := fun v j => ∑ k, v k * pairState (y j.1) (z j.1) k
    map_add' := by intro a b; funext j; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro a b; funext j; simp [mul_assoc,Finset.mul_sum] }
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hn
    let w : PairState := fun k => star (a k - b k)
    have hw : w ≠ 0 := by
      intro he
      apply hn
      funext k
      have e := congrFun he k
      apply (starRingEnd ℂ).injective
      simpa [w, sub_eq_zero] using e
    obtain ⟨j,hj⟩ := h u w hu hw
    have ha : overlap u (x j) ≠ 0 := left_ne_zero_of_mul hj
    have hmem : j ∈ s := by simp [s,ha]
    have he := congrFun hab (⟨j,hmem⟩ : ↥s)
    apply hj
    apply mul_eq_zero_of_right
    simpa [f,overlap,w,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using he
  have hh := LinearMap.finrank_le_finrank_of_injective hf
  have hc : 16 ≤ s.card := by
    simpa [PairState,Module.finrank_pi,Fintype.card_prod] using hh
  simpa [s,Finset.card_filter] using hc

theorem lower {m : ℕ} (h : attainable m) : 24 ≤ m := by
  obtain ⟨a,b,c,nz,orth,ha,hb,hc⟩ := h
  obtain ⟨i,_⟩ := ha (fun _ => 1) (fun _ => 1)
    (by intro he; simpa using congrFun he 0)
    (by intro he; simpa using congrFun he (0,0))
  have h1 := sixteen ha (a i) (nz i).1
  have h2 := sixteen hb (b i) (nz i).2.1
  have h3 := sixteen hc (c i) (nz i).2.2
  have h4 : (∑ j, ((if overlap (a i) (a j) ≠ 0 then (1:ℕ) else 0) +
                 (if overlap (b i) (b j) ≠ 0 then 1 else 0) +
                 (if overlap (c i) (c j) ≠ 0 then 1 else 0))) ≤
                 ∑ j : Fin m, (2 + if i = j then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · simp only [if_pos e]; split_ifs <;> decide
    · have q := orth i j e
      simp only [mul_eq_zero] at q
      split_ifs <;> simp_all
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h4
  omega

theorem exact_minimum : IsLeast {m : ℕ | attainable m} 24 := by
  exact ⟨main, fun _ h => lower h⟩
#print axioms exact_minimum
end
end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
