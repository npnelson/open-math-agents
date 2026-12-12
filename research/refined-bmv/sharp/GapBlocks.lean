import ScalarSharp
import RefinedBMVQuantitative

/-! Recover the uniform gap expansion of the actual word average by
marking the final B and comparing coefficients in the marked pencil. -/
namespace SharpBMV
open Finset Matrix RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d m : ℕ}

def block (A B : CMatrix d) (k : Box m) :=
  (List.ofFn fun i => A^(k i)*B).prod

def blocks (A B : CMatrix d) (n m : ℕ) :=
  ∑ k ∈ gaps m n, block A B k

theorem gaps_zero (m : ℕ) : gaps m 0 = {0} := by
  ext k
  simp [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),funext_iff]

theorem zero_first (A B : CMatrix d) (m : ℕ) : blocks A B 0 m = B^m := by
  simp [blocks,gaps_zero,block,List.ofFn_const]

theorem zero_last (A B : CMatrix d) (n : ℕ) : blocks A B (n+1) 0 = 0 := by
  have he : gaps 0 (n+1) = ∅ := by ext k; simp
  simp [blocks,he]

theorem step_blocks (A B : CMatrix d) (n m : ℕ) :
    blocks A B (n+1) (m+1) = A * blocks A B n (m+1) + B * blocks A B (n+1) m := by
  have hs := sum_filter_add_sum_filter_not (gaps (m+1) (n+1))
    (fun k => k 0 = 0) (block A B)
  unfold blocks
  rw [← hs,add_comm, Matrix.mul_sum,Matrix.mul_sum]
  congr 1
  · symm
    refine sum_bij (fun k _ => bump 0 k) ?_ ?_ ?_ ?_
    · intro k hk
      simp [bump,sum_add_distrib,mem.mp hk]
    · intro k _ l _ he
      funext j
      exact Nat.add_right_cancel (congrFun he j)
    · intro l hl
      obtain ⟨hl,hi⟩ := mem_filter.mp hl
      let k : Box (m+1) := fun j => l j - if j = 0 then 1 else 0
      have he : bump 0 k = l := by
        funext j
        by_cases h : j = 0
        · subst j; simp [bump,k]; omega
        · simp [bump,k,h]
      refine ⟨k,?_,he⟩
      have h := mem.mp hl
      rw [← he] at h
      simp [bump,sum_add_distrib] at h
      exact mem.mpr h
    · intro k _
      simp [block,List.ofFn_succ,bump,pow_succ',Matrix.mul_assoc]
  · symm
    let c (k : Box m) : Box (m+1) := Fin.cons 0 k
    refine sum_bij' (fun k _ => c k) (fun k _ => Fin.tail k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp [c,Fin.sum_univ_succ,mem.mp hk]
    · intro k hk
      obtain ⟨hk,hz⟩ := mem_filter.mp hk
      have he := mem.mp hk
      rw [Fin.sum_univ_succ,hz,zero_add] at he
      exact mem.mpr he
    · intro k _; funext l; simp [c,Fin.tail]
    · intro k hk
      unfold c
      rw [← (mem_filter.mp hk).2,Fin.cons_self_tail]
    · intro k _
      simp [block,c,List.ofFn_succ]

theorem marked_blocks (A B : CMatrix d) (N : ℕ) (t : ℝ) :
    (A + t • B)^N * B =
      ∑ i ∈ range (N+1), (t^i) • blocks A B (N-i) (i+1) := by
  induction N with
  | zero => simp [zero_first]
  | succ N ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,Matrix.add_mul,Matrix.mul_sum,Matrix.mul_sum]
    let f (i : ℕ) := if i = N+1 then (0 : CMatrix d) else A * ((t^i) • blocks A B (N-i) (i+1))
    let g (i : ℕ) := (t^i) • (B * blocks A B (N+1-i) i)
    have hf : ∑ i ∈ range (N+1), A * ((t^i) • blocks A B (N-i) (i+1)) =
        ∑ i ∈ range (N+1+1), f i := by
      rw [sum_range_succ f]
      simp only [f,if_true,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [if_neg (mem_range.mp hi).ne]
    have hg : ∑ i ∈ range (N+1), (t • B) * ((t^i) • blocks A B (N-i) (i+1)) =
        ∑ i ∈ range (N+1+1), g i := by
      rw [sum_range_succ' g]
      simp only [g,Nat.add_sub_add_right,Nat.sub_zero,zero_last,Matrix.mul_zero,smul_zero,add_zero]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']
    rw [hf,hg,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : i = N+1
    · subst i
      simp [f,g,zero_first,pow_succ']
    · have he : N+1-i = N-i+1 := by have := mem_range.mp hi; omega
      simp only [f,g,if_neg h,he,step_blocks,Matrix.mul_smul,smul_add]

open Polynomial in
theorem trace_blocks (A B : CMatrix d) (n m : ℕ) :
    (blocks A B n (m+1)).trace.re = mass (m+1) n * averageTrace n (m+1) A B := by
  have hd (k : ℕ) : mass (m+1) k = ((k+m).choose m : ℝ) := by
    induction k with
    | zero => simp [mass,gaps_zero]
    | succ k ih =>
      have hh := recurrence (Nat.succ_pos m) k
      rw [ih,Nat.cast_succ] at hh
      rw [show k+1+m=k+m+1 by omega]
      have he := Nat.choose_mul_succ_eq (k+m) m
      rw [show k+m+1-m=k+1 by omega] at he
      have he' : ((k+m).choose m:ℝ)*(k+m+1:ℝ) = ((k+m+1).choose m:ℝ)*(k+1:ℝ) := by
        exact_mod_cast he
      apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
      linarith only [he',hh]
  let p : ℝ[X] := ∑ i ∈ range (n+m+1), C (blocks A B (n+m-i) (i+1)).trace.re * X^i
  have he (t : ℝ) : p.eval t = ((A + t • B)^(n+m) * B).trace.re := by
    rw [marked_blocks,Matrix.trace_sum,Complex.re_sum]
    simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Matrix.trace_smul,
      Complex.real_smul,Complex.re_ofReal_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hc := marked_coeff A B (n+m) p he m (by omega)
  rw [hd]
  simpa [p,finsetSum_coeff,Nat.lt_succ_of_le (Nat.le_add_left m n)] using hc
end
end SharpBMV
