import RankTwo

/-! Exact limiting word average. Each empty gap between successive
second letters contributes one factor of (1+t²). -/
namespace SharpBMV.Example
open Finset Matrix NormedSpace RefinedBMVShift Filter
open scoped Topology
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section

def empties {m : ℕ} (k : Box m) := (univ.filter (fun i => k i = 0)).card

def poly (n m : ℕ) (u : ℝ) := ∑ k ∈ gaps m n, (1+u)^empties k

theorem p_pow (q : ℕ) (t : ℝ) :
    (diag2 0)^q * dyad t t = dyad (if q = 0 then t else 0) t := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ',Matrix.mul_assoc,ih,scale_left]; simp

def row (q : ℕ) (t : ℝ) := if q = 0 then t else 0

theorem prefix_row (u t : ℝ) {m : ℕ} (k : Box m) :
    dyad u t * block (diag2 0) (dyad t t) k =
      (∏ i, (1+t*row (k i) t)) • dyad u t := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block,List.ofFn_succ,List.prod_cons,← Matrix.mul_assoc,p_pow,dyad_mul,
      Matrix.smul_mul,Fin.prod_univ_succ]
    change (1+t*row (k 0) t) • (dyad u t * block (diag2 0) (dyad t t) (fun i : Fin m => k i.succ)) = _
    rw [ih,smul_smul]

theorem block_trace (t : ℝ) (m : ℕ) (k : Box (m+1)) :
    (block (diag2 0) (dyad t t) k).trace.re = (1+t^2)^empties k := by
  have he : (1+t^2)^empties k = ∏ i, (1+t*row (k i) t) := by
    unfold empties
    rw [← prod_const,prod_filter]
    refine prod_congr rfl fun i _ => ?_
    unfold row
    split <;> simp [pow_two]
  rw [he,block,List.ofFn_succ,List.prod_cons,p_pow,Fin.prod_univ_succ]
  change (dyad (row (k 0) t) t * block (diag2 0) (dyad t t) (fun i : Fin m => k i.succ)).trace.re = _
  rw [prefix_row,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,dyad_trace]
  ring

theorem limit_mean (t : ℝ) (n m : ℕ) (hm : 0 < m) :
    mass m n * averageTrace n m (diag2 0) (dyad t t) = poly n m (t^2) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← trace_blocks,blocks,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl (fun k _ => block_trace t p k)

theorem count_empty (q m : ℕ) :
    (∑ k ∈ gaps m (q+1), (empties k : ℝ)) =
      m * (mass m (q+1) - mass m q) := by
  have hc (k : Box m) : (empties k:ℝ) = ∑ i, (1 - if k i = 0 then (0:ℝ) else 1) := by
    unfold empties
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    split <;> norm_num
  simp_rw [hc]
  rw [sum_comm]
  have hh (i : Fin m) : (∑ k ∈ gaps m (q+1), (1 - if k i = 0 then (0:ℝ) else 1)) =
      mass m (q+1) - mass m q := by
    rw [sum_sub_distrib,shift q i (fun _ => 1)]
    simp [mass]
  simp_rw [hh]
  simp [mul_sub]

theorem poly_deriv (q m : ℕ) :
    HasDerivAt (poly (q+1) m) (m * (mass m (q+1) - mass m q)) 0 := by
  rw [← count_empty]
  unfold poly
  refine HasDerivAt.fun_sum fun k _ => ?_
  simpa [Pi.pow_def] using (((hasDerivAt_id' (0:ℝ)).const_add 1).pow (empties k))

theorem poly_zero (n m : ℕ) : poly n m 0 = mass m n := by simp [poly,mass]

#print axioms limit_mean
#print axioms poly_deriv
end
end SharpBMV.Example
