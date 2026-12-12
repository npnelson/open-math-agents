import GapCounts

/-! Lower bounds for the mixed marked sum. Only the terms with zero or
one ball in the j-th bin are needed. -/
namespace SharpBMV
open Finset Real
noncomputable section
variable {m : ℕ}

def pair (i j : Fin m) (q : ℕ) (x : Fin m → ℝ) :=
  ∑ k ∈ gaps m q, (K k i + 1)*(K k j + 1)*exp (dot k x)

def floorTerm (i j : Fin m) (q : ℕ) (x : Fin m → ℝ) (r : ℝ) :=
  (q:ℝ)*x i+r*((∑ l, x l) - x j + x i - m*x i)

theorem tangent_exp (a b : ℝ) : exp a * (1 + (b-a)) ≤ exp b := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add, show a + (b-a) = b by ring, add_comm (b-a)] at h
  exact h

theorem drop_bound (hm : 0 < m) (q : ℕ) {i j : Fin m} (h : i ≠ j)
    (x : Fin m → ℝ) (hx : ∀ l, x l ≤ x i) {r : ℝ} (hr : (q:ℝ)/m ≤ r) :
    mass m q * exp (floorTerm i j q x r) ≤ deleted i j q (fun k => exp (dot k x)) := by
  let z := fun l => x l + if l = j then x i - x j else 0
  let a := floorTerm i j q x r
  have hi : z i = z j := by simp [z,h]
  have hz : (∑ l, z l) = (∑ l, x l) - x j + x i := by
    simp [z,sum_add_distrib]
    ring
  have ht : a ≤ (q:ℝ)/m * ∑ l, z l := by
    have hc : ∑ l, z l ≤ (m:ℝ)*x i := by
      calc
        _ ≤ ∑ _l : Fin m, x i := by
          refine sum_le_sum fun l _ => ?_
          by_cases he : l = j
          · subst l; simp [z]
          · simpa [z,he] using hx l
        _ = _ := by simp
    have hm' : (m:ℝ) ≠ 0 := by positivity
    unfold a floorTerm
    rw [← hz]
    have hd := mul_le_mul_of_nonpos_right hr (sub_nonpos.mpr hc)
    rw [mul_sub ((q:ℝ)/m), ← mul_assoc, div_mul_cancel₀ _ hm'] at hd
    linarith
  let f (k : Box m) := exp a * (1+(dot k z-a))
  have hf (k) : f (bump i k) = f (bump j k) := by simp only [f,dot_bump,hi]
  calc
    _ ≤ deleted i j q f := by
      rw [delete_eq h _ _ hf]
      unfold f
      rw [← mul_sum,sum_add_distrib,sum_sub_distrib,total_dot hm]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      change mass m q * exp a ≤ exp a * (mass m q + (_ - mass m q * a))
      have hn : 0 ≤ mass m q := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hn) (exp_pos a).le]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      split
      · rename_i hk
        have he : dot k z = dot k x := by
          unfold dot
          refine sum_congr rfl fun l _ => ?_
          by_cases hl : l = j
          · subst l; simp [K,hk]
          · simp [z,hl]
        exact mul_le_mul_of_nonneg_left (show f k ≤ exp (dot k x) by rw [← he]; exact tangent_exp _ _)
          (by unfold K; positivity)
      · exact le_rfl

theorem first_layer (i j : Fin m) (q : ℕ) (x : Fin m → ℝ) :
    deleted i j q (fun k => exp (dot k x)) ≤ pair i j q x := by
  refine sum_le_sum fun k _ => ?_
  split
  · rename_i hk
    simp [K,hk]
  · unfold K; positivity

theorem two_layers {i j : Fin m} (h : i ≠ j) (q : ℕ) (x : Fin m → ℝ) :
    deleted i j (q+1) (fun k => exp (dot k x)) +
      2 * exp (x j) * deleted i j q (fun k => exp (dot k x)) ≤ pair i j (q+1) x := by
  let f (k : Box m) := if k j = 1 then (K k i+1)*2*exp (dot k x) else 0
  have he : 2 * exp (x j) * deleted i j q (fun k => exp (dot k x)) =
      ∑ k ∈ gaps m (q+1), if k j = 0 then 0 else f k := by
    rw [shift,deleted,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [f,bump_there h,dot_bump,exp_add,
      show bump j k j = 1 ↔ k j = 0 by simp [bump]]
    split <;> ring
  rw [he,deleted,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases h₀ : k j = 0
  · simp [K,h₀]
  by_cases h₁ : k j = 1
  · simp [K,f,h₁]
    norm_num
  · simp only [if_neg h₀, f, if_neg h₁, add_zero]
    unfold K
    positivity

end
end SharpBMV
