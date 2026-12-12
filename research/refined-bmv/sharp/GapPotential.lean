import MaxTest

namespace SharpBMV
open Finset Real
noncomputable section
variable {m : ℕ}

def H (n : ℕ) (x : Fin m → ℝ) := ∑ k ∈ gaps m n, exp (dot k x)
def Y (r : ℝ) (x : Fin m → ℝ) := ∑ j, omitExp r x j
def centered (q : ℕ) (r : ℝ) (x : Fin m → ℝ) :=
  exp (-(((q:ℝ)+1)/m)*(∑ l, x l)) * (H (q+1) x - mass m q / r * Y r x)

theorem sum_partial (q : ℕ) (x : Fin m → ℝ) :
    ∑ j, partialH q x j = ((q:ℝ)+1) * H (q+1) x := by
  unfold partialH H
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul]
  unfold K
  rw [← Nat.cast_sum,mem.mp hk,Nat.cast_add,Nat.cast_one]

theorem dH (q : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t => H (q+1) (move x i t)) (partialH q x i) 0 := by
  unfold H partialH
  refine HasDerivAt.fun_sum fun k _ => ?_
  simp_rw [move_dot]
  simpa [mul_comm] using (((hasDerivAt_id' (0:ℝ)).const_mul (K k i)).const_add (dot k x)).exp

theorem dY (r : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t => Y r (move x i t)) (r * (Y r x - omitExp r x i)) 0 := by
  have he : r * (Y r x - omitExp r x i) =
      ∑ j, (if j = i then 0 else r * omitExp r x j) := by
    unfold Y
    have hh : (∑ j, if j = i then r * omitExp r x j else 0) = r * omitExp r x i := by simp
    rw [mul_sub,mul_sum,← hh,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  rw [he]
  unfold Y
  refine HasDerivAt.fun_sum fun j _ => ?_
  unfold omitExp
  simp_rw [move_sum]
  by_cases h : j = i
  · subst j
    have he' (t) : (∑ l, x l) + t - move x i t i = (∑ l, x l) - x i := by simp [move]
    simp_rw [he',if_true]
    exact hasDerivAt_const _ _
  · have he' (t) : (∑ l, x l) + t - move x i t j = (∑ l, x l) - x j + t := by
      simp [move,h]
      ring
    simp_rw [he',if_neg h]
    simpa [mul_comm] using (((hasDerivAt_id' (0:ℝ)).const_add ((∑ l, x l) - x j)).const_mul r).exp

theorem centered_max (hm : 2 ≤ m) (q : ℕ) (hn : q+1 ≤ m)
    {r : ℝ} (hr : r*((m:ℝ)-1) = (q:ℝ)+1)
    (x : Fin m → ℝ) (i : Fin m) (hx : ∀ l, x l ≤ x i) :
    ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt (fun t => centered q r (move x i t)) a 0 := by
  let d := ((q:ℝ)+1)/m
  let M := mass m q
  let P := H (q+1) x - M / r * Y r x
  let g := partialH q x i - M / r * (r * (Y r x - omitExp r x i))
  have hp : (0:ℝ) < m := by positivity
  have hrp : 0 < r := pos_of_mul_pos_left (by rw [hr]; positivity : 0 < r*((m:ℝ)-1))
    (by have : (2:ℝ) ≤ m := by exact_mod_cast hm
        linarith)
  have hb : 0 ≤ g - d*P := by
    have hh := sum_le_sum (s := univ) (fun j _ => pair_bound hm q hn hr x hx j)
    rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_partial] at hh
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    apply nonneg_of_mul_nonneg_left _ hp
    have hd : (m:ℝ)*d = (q:ℝ)+1 := by unfold d; field_simp
    have he : (m:ℝ)*(g-d*P) =
        m * partialH q x i - ((q:ℝ)+1)*H (q+1) x -
        M*(Y r x - m*omitExp r x i) := by
      rw [mul_sub, ← mul_assoc, hd]
      unfold g P
      rw [← hr]
      field_simp
      ring
    rw [mul_comm,he]
    exact sub_nonneg.mpr hh
  refine ⟨exp (-d * ∑ j, x j)*(g-d*P),mul_nonneg (exp_pos _).le hb,?_⟩
  have ht : HasDerivAt (fun t => exp (-d*(∑ l, move x i t l)))
      (exp (-d*∑ l, x l)*(-d)) 0 := by
    simp_rw [move_sum]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (∑ l, x l)).const_mul (-d)).exp
  have hu := ht.mul ((dH q x i).sub ((dY r x i).const_mul (M/r)))
  refine hu.congr_deriv ?_
  simp only [Pi.sub_apply,move_zero]
  unfold g P
  ring

end
end SharpBMV
