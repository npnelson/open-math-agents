import HilbertSpectrum
import BaseNineteen

/-! The four-term rate in the Erdős–Sárközy subset-sum problem, proved in the
September 2026 manuscript linked in HilbertCube.md. -/

namespace Erdos142.HilbertCube
open Erdos142.TernaryRigidity Filter
open scoped Topology

/-- Distinct positive generators in [1,M] whose entire subset-sum set is four-free. -/
def Admissible (n M : ℕ) := ∃ h : Fin n → ℤ, Function.Injective h ∧
  (∀ i, 0<h i) ∧ (∀ i, h i≤M) ∧ FourFree (Cube h 0)

private lemma upper_rate (n : ℕ) : Admissible n (8*19^((n-1)/3)) := by
  refine ⟨fun i => axis19 i.val,axis19_injective.comp Fin.val_injective,
    fun i => axis19_pos _,?_,radix19_free _⟩
  intro i
  cases n with
  | zero => exact i.elim0
  | succ n => simpa using axis19_upper n i

private lemma exists_admissible (n : ℕ) : ∃ M, Admissible n M := ⟨_,upper_rate n⟩

noncomputable def g4 (n : ℕ) : ℕ := by classical exact Nat.find (exists_admissible n)

theorem g4_bounds (n : ℕ) : 19^n≤(2*n*g4 n+1)^3 ∧ g4 n≤8*19^((n-1)/3) := by
  classical
  have adm : Admissible n (g4 n) := Nat.find_spec (exists_admissible _)
  obtain ⟨h,inj,pos,bd,free⟩ := adm
  exact ⟨interval_nineteen free pos inj bd,Nat.find_min' (exists_admissible _) (upper_rate _)⟩

private lemma positive_g4 {n : ℕ} (hn : 0<n) : 0<g4 n := by
  classical
  obtain ⟨h,_,pos,bound,_⟩ := (show Admissible n (g4 n) from Nat.find_spec (exists_admissible _))
  have a := pos ⟨0,hn⟩; have b := bound ⟨0,hn⟩; omega

private lemma log_bounds {n : ℕ} (hn : 0<n) :
    Real.log 19/3-Real.log 3/n-Real.log n/n ≤ Real.log (g4 n)/n ∧
    Real.log (g4 n)/n ≤ Real.log 19/3+Real.log 8/n := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have Mpos : (0:ℝ)<g4 n := by exact_mod_cast positive_g4 hn
  have lo : (19:ℝ)^n≤(2*(n:ℝ)*g4 n+1)^3 := by exact_mod_cast (g4_bounds n).1
  have nb : 1≤n*g4 n := Nat.mul_pos hn (positive_g4 hn)
  have nb' : 1≤(n:ℝ)*g4 n := by exact_mod_cast nb
  have coarse : (19:ℝ)^n≤(3*(n:ℝ)*g4 n)^3 :=
    lo.trans (pow_le_pow_left₀ (by positivity) (by linarith only [nb']) _)
  have l := Real.log_le_log (by positivity) coarse
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) Mpos.ne',
    Real.log_mul (by norm_num) pos.ne'] at l
  have up : (g4 n:ℝ)≤8*(19:ℝ)^((n-1)/3) := by exact_mod_cast (g4_bounds n).2
  have u := Real.log_le_log Mpos up
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at u
  have q : 3*((n-1)/3)≤n := by omega
  have q' : 3*(((n-1)/3:ℕ):ℝ)≤n := by exact_mod_cast q
  have prod := mul_le_mul_of_nonneg_right q' (Real.log_nonneg (by norm_num : (1:ℝ)≤19))
  norm_num at l
  constructor <;> field_simp <;> nlinarith only [l,u,prod]

theorem korsky_four_rate : Tendsto (fun n : ℕ => (g4 n:ℝ)^(1/(n:ℝ))) atTop
    (𝓝 ((19:ℝ)^(1/(3:ℝ)))) := by
  have logsmall : Tendsto (fun n : ℕ => Real.log (n:ℝ)/n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have L : Tendsto (fun n : ℕ => Real.log (g4 n)/n) atTop (𝓝 (Real.log 19/3)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g:=fun n : ℕ => Real.log 19/3-Real.log 3/n-Real.log n/n)
      (h:=fun n : ℕ => Real.log 19/3+Real.log 8/n)
    · simpa using (tendsto_const_nhds (x:=Real.log 19/3)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3)) |>.sub logsmall
    · simpa using (tendsto_const_nhds (x:=Real.log 19/3)).add
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log 8))
    · filter_upwards [eventually_gt_atTop 0] with n hn using (log_bounds hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn using (log_bounds hn).2
  rw [Real.rpow_def_of_pos (by norm_num),mul_one_div]
  apply (Real.continuous_exp.continuousAt.tendsto.comp L).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (0:ℝ)<g4 n := by exact_mod_cast positive_g4 hn
  simp [Real.rpow_def_of_pos pos,div_eq_mul_inv]

end Erdos142.HilbertCube
