import TriangleTrace

/-! Group the 27 ordered triples by their repeated or distinct labels. -/
namespace SharpBMV.Triangle
open Matrix NormedSpace RefinedBMVShift Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

private theorem sum_triples (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ g : Fin 3 → Fin 3, f (g 0) (g 1) (g 2) =
    ∑ i, ∑ j, ∑ k, f i j k := by
  let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
    { toFun := fun p => ![p.1,p.2.1,p.2.2]
      invFun := fun g => (g 0,g 1,g 2)
      left_inv := by intro p; rfl
      right_inv := by intro g; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  rfl

theorem group_three (f : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h₀ : ∀ i, f i i i = 0)
    (h : ∀ i j k, f i j k = f k i j) (hf : f 0 2 1 = f 0 1 2) :
    ∑ g : Fin 3 → Fin 3, f (g 0) (g 1) (g 2) =
      3*(f 0 1 1 + f 0 2 2 + f 1 0 0 + f 1 2 2 + f 2 0 0 + f 2 1 1 + 2*f 0 1 2) := by
  rw [sum_triples]
  simp only [Fin.sum_univ_three,h₀]
  rw [h 1 0 1,h 1 1 0,
    h 2 0 2,h 2 2 0,
    h 0 1 0,h 0 0 1,
    h 2 1 2,h 2 2 1,
    h 0 2 0,h 0 0 2,
    h 1 2 1,h 1 1 2,
    h 2 0 1,h 1 2 0,h 1 0 2,h 2 1 0,hf]
  ring

theorem summed {P : Fin 3 → CMatrix d} (hp : ∀ i, (P i).PosSemidef)
    {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ g : Fin 3 → Fin 3,
      F (a (g 0)) (a (g 1)) (a (g 2)) * tri (P (g 0)) (P (g 1)) (P (g 2)) := by
  let f := fun i j k => F (a i) (a j) (a k) * tri (P i) (P j) (P k)
  have hz (i) : f i i i = 0 := by unfold f F; ring
  have hr (i j k) : f i j k = f k i j := by
    unfold f F
    rw [rot (P i)]
    ring
  have hf : f 0 2 1 = f 0 1 2 := by
    unfold f F
    rw [flip (hp 0).isHermitian (hp 2).isHermitian (hp 1).isHermitian]
    ring
  change 0 ≤ ∑ g : Fin 3 → Fin 3, f (g 0) (g 1) (g 2)
  rw [group_three f hz hr hf]
  apply mul_nonneg (by norm_num)
  unfold f
  linarith only [triple_cost (hp 0) (hp 1) (hp 2) (ha 0) (ha 1) (ha 2)]

#print axioms summed
end
end SharpBMV.Triangle
