import EmptyGaps

/-! Optimality for every admissible count pair. A larger constant fails
on two-by-two matrices already. The proof tests the inequality on
positive definite matrices and takes two limits. -/
namespace SharpBMV
open Finset Matrix NormedSpace RefinedBMVShift Filter
open scoped Topology
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {n m : ℕ} {c : ℝ}

namespace Example

theorem projected_bound (hn : 0 < n) (hm : 2 ≤ m)
    (hc : Admissible n m c) (hp : 0 ≤ c) (t : ℝ) :
    1 + c * (2*t^2) ≤ averageTrace n m (diag2 0) (dyad t t) := by
  let r := (n:ℝ)/(m-1:ℝ)
  have hr : 0 < r/2 := by
    have hv : (2:ℝ) ≤ m := by exact_mod_cast hm
    have : 0 < (m:ℝ)-1 := by linarith
    unfold r
    positivity
  have hd : Continuous diag2 := by
    unfold diag2 diagR
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hl : Tendsto (fun s : ℝ => Real.exp (r/2*s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).mpr tendsto_id)
  have ht : Tendsto (fun s : ℝ => 1+c*(2*(1-Real.exp (r/2*s))^2*t^2))
      atBot (𝓝 (1+c*(2*t^2))) := by
    have h := (((((hl.const_sub 1).pow 2).const_mul 2).mul_const (t^2)).const_mul c).const_add 1
    simpa using h
  have hx := average_continuous hd (show Continuous (fun _ : ℝ => dyad t t) from continuous_const) n m
  apply le_of_tendsto_of_tendsto ht ((hx.tendsto 0).comp Real.tendsto_exp_atBot)
  filter_upwards with s
  have hh := extend_psd hc (gen_herm s) (positive t)
  have he : exp (gen s) = diag2 (Real.exp s) := by simpa using exp_gen s 1
  rw [he] at hh
  exact le_trans (add_le_add (raw_ge s t n m (by omega))
    (mul_le_mul_of_nonneg_left (gap_ge s t r m hm) hp)) hh

theorem slope_bound (hm : 2 ≤ m) {q : ℕ} (hc : Admissible (q+1) m c) (hp : 0 ≤ c) :
    mass m (q+1) * (2*c) ≤ m * (mass m (q+1) - mass m q) := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp (poly_deriv q m)).mono_left (nhdsGT_le_nhdsNE _)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  have h := mul_le_mul_of_nonneg_left (projected_bound (Nat.succ_pos q) hm hc hp (Real.sqrt u))
    (mass_pos (by omega : 0 < m) (q+1)).le
  rw [limit_mean _ _ _ (by omega), Real.sq_sqrt hu'.le] at h
  rw [slope_def_field,sub_zero,poly_zero,le_div_iff₀ hu']
  linarith only [h]
end Example

theorem upper (hn : 0 < n) (hm : 2 ≤ m) (hc : Admissible n m c) :
    c ≤ sharpCoeff n m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ)-1 := by linarith
  have hm0 : 0 < m := by omega
  rcases le_total c 0 with h|h
  · refine h.trans ?_
    unfold sharpCoeff
    rw [add_sub_assoc]
    positivity
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hs := Example.slope_bound hm hc h
  have he := recurrence hm0 q
  have hd := mass_pos hm0 (q+1)
  have hg : 0 < (q+m:ℝ) := by positivity
  unfold sharpCoeff
  rw [Nat.cast_succ,show (q:ℝ)+1+m-1=q+m by ring,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_right hs hg.le,congrArg (fun z => (m:ℝ)*z) he]

/-- No positivity or cycle hypotheses on the two-by-two inputs. -/
theorem optimal_two (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m) :
    IsGreatest {c : ℝ | Admissible n m c} (sharpCoeff n m) :=
  ⟨fun _ _ ha hb => sharp_two_by_two ha hb hn hm hl,fun _ hc => upper hn hm hc⟩

theorem admissible_iff (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m) :
    Admissible n m c ↔ c ≤ (m:ℝ)*(m-1:ℝ)/(2*(n+m-1:ℝ)) := by
  refine ⟨upper hn hm,fun hc A B ha hb => ?_⟩
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (hsSquare_nonneg _)))
    (sharp_two_by_two ha hb hn hm hl)

#check optimal_two
#check admissible_iff
#print axioms optimal_two
#print axioms admissible_iff
end
end SharpBMV
