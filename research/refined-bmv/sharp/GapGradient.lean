import GapLayers

/-! Pairwise derivative comparison at a largest coordinate. -/
namespace SharpBMV
open Finset Real
noncomputable section
variable {m : ℕ}

def omitExp (r : ℝ) (x : Fin m → ℝ) (j : Fin m) :=
  exp (r*((∑ l, x l)-x j))

def partialH (q : ℕ) (x : Fin m → ℝ) (i : Fin m) :=
  ∑ k ∈ gaps m (q+1), K k i * exp (dot k x)

theorem derivative_pair (q : ℕ) (x : Fin m → ℝ) {i j : Fin m} (h : i ≠ j) :
    partialH q x i - partialH q x j = (exp (x i) - exp (x j))*pair i j q x := by
  let w (k : Box m) := exp (dot k x)
  have aux (i j : Fin m) (h : j ≠ i) :
      partialH q x i + (∑ k ∈ gaps m (q+1), K k i * K k j * w k) =
        exp (x i) * pair i j q x := by
    unfold partialH
    rw [← sum_add_distrib]
    have ht := marked q i (fun k => (K k j+1)*w k)
    calc
      _ = ∑ k ∈ gaps m (q+1), K k i * ((K k j+1)*w k) := by
        refine sum_congr rfl fun k _ => ?_
        unfold w
        ring
      _ = _ := by
        rw [ht,pair,mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [bump_there h]
        unfold w
        rw [dot_bump,exp_add]
        ring
  have hj := aux j i h
  have he : pair j i q x = pair i j q x := by
    unfold pair
    exact sum_congr rfl fun k _ => by rw [mul_comm (K k j+1)]
  simp_rw [he, mul_comm (K _ j) (K _ i)] at hj
  rw [sub_mul]
  linarith only [aux i j h.symm,hj]

private theorem exp_bound (a b c r k u v : ℝ) (hb : b ≤ a) (hr : r ≤ k)
    (hu : a+c = r*(u-b)) (hv : v = a+c + k*(b-a)) :
    exp (r*(u-b)) - exp (r*(u-a)) ≤ exp (a+c) - exp v := by
  rw [← hu]
  apply sub_le_sub_left
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonpos_right hr (sub_nonpos.mpr hb)])

theorem pair_bound (hm : 2 ≤ m) (q : ℕ) (hn : q+1 ≤ m)
    {r : ℝ} (hr : r*((m:ℝ)-1) = (q:ℝ)+1)
    (x : Fin m → ℝ) {i : Fin m} (hx : ∀ l, x l ≤ x i) (j : Fin m) :
    mass m q * (omitExp r x j - omitExp r x i) ≤ partialH q x i - partialH q x j := by
  by_cases h : i = j
  · subst j; simp
  rw [derivative_pair q x h]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := by linarith
  have hm0 : 0 < m := by omega
  have ha : (q:ℝ) + 1 ≤ m := by exact_mod_cast hn
  have hp : 0 < r := pos_of_mul_pos_left (by rw [hr]; positivity : 0 < r*((m:ℝ)-1))
    (by linarith)
  have hq : (q:ℝ)/m ≤ r := (div_le_iff₀ hmp).mpr (by linarith)
  have he : x i + floorTerm i j q x r = r*((∑ l, x l) - x j) := by
    unfold floorTerm
    linarith only [congrArg (fun u => u * x i) hr]
  have hh := drop_bound hm0 q h x hx hq
  have hd := sub_nonneg.mpr (exp_le_exp.mpr (hx j))
  have hmz : 0 ≤ mass m q := Nat.cast_nonneg _
  rcases lt_or_eq_of_le hn with hl|hl
  · have hle : (q:ℝ)+1 ≤ (m:ℝ)-1 := by
      have : (q:ℝ)+1+1 ≤ m := by exact_mod_cast (show q+1+1 ≤ m by omega)
      linarith
    have hr' : r ≤ 1 := le_of_mul_le_mul_right (by rw [hr,one_mul]; exact hle)
      (by linarith : (0:ℝ) < m-1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans (first_layer _ _ _ _)) hd)
    have ht := exp_bound _ _ _ _ _ _ (x j + floorTerm i j q x r) (hx j) hr' he (by ring)
    rw [exp_add,exp_add] at ht
    unfold omitExp
    convert mul_le_mul_of_nonneg_left ht hmz using 1
    ring
  · have hr' : r ≤ 2 := le_of_mul_le_mul_right (by linarith) (by linarith : (0:ℝ) < m-1)
    have h0 : 0 < q := by omega
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hq' : (p:ℝ)/m ≤ r := by
      apply le_trans _ hq
      exact div_le_div_of_nonneg_right (by simp) hmp.le
    have hc : 2 * mass m p = mass m (p+1) := by
      have ht := recurrence hm0 p
      have he' : (m:ℝ) = p+1+1 := by exact_mod_cast hl.symm
      apply mul_left_cancel₀ (by positivity : (p:ℝ)+1 ≠ 0)
      rw [ht,he']
      ring
    have hg := mul_le_mul_of_nonneg_left (drop_bound hm0 p h x hx hq') (by positivity : 0 ≤ 2*exp (x j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((add_le_add hh hg).trans (two_layers h p x)) hd)
    have ht := exp_bound _ _ _ _ _ _ (x j + floorTerm i j p x r + x j)
      (hx j) hr' he (by unfold floorTerm; push_cast; ring)
    have hf : floorTerm i j (p+1) x r = floorTerm i j p x r + x i := by
      unfold floorTerm
      push_cast
      ring
    unfold omitExp
    rw [hf,exp_add,exp_add,exp_add,exp_add] at ht
    rw [hf,exp_add]
    convert mul_le_mul_of_nonneg_left ht hmz using 1
    rw [← hc]
    ring

end
end SharpBMV
