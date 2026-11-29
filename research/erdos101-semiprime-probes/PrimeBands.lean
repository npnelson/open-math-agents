import PrimeNumberTheoremAnd.Wiener

open Filter Real ArithmeticFunction
open scoped Topology

namespace SemiprimeProbes

theorem theta_ratio : Tendsto (fun n : ℕ => Chebyshev.theta n / n) atTop (𝓝 1) := by
  have hpsi : Tendsto (fun n : ℕ => Chebyshev.psi n / n) atTop (𝓝 1) := by
    have shift := WeakPNT.comp (tendsto_add_atTop_nat 1)
    have corr := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1
    have L := shift.mul corr
    simp only [add_zero,mul_one] at L
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have sum : cumsum ArithmeticFunction.vonMangoldt (n+1) = Chebyshev.psi n := by
      simp [cumsum,Chebyshev.psi_eq_sum_Icc,Nat.range_eq_Icc_zero_sub_one]
    change cumsum _ (n+1) / ((n+1:ℕ):ℝ) * (1+1/(n:ℝ)) = _
    rw [sum,Nat.cast_add,Nat.cast_one]
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    field_simp
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have err : Tendsto (fun n : ℕ => (Chebyshev.psi n - Chebyshev.theta n) / n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=C)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    · exact Eventually.of_forall fun n => div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (by positivity)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have hs := Real.sqrt_pos.mpr hn'
      have hh := div_le_div_of_nonneg_right (hC n) hn'.le
      refine hh.trans_eq ?_
      change C * Real.sqrt n / n = C / Real.sqrt n
      field_simp
      nlinarith [Real.sq_sqrt hn'.le, mul_assoc C (Real.sqrt n) (Real.sqrt n),
        congrArg (C*·) (Real.sq_sqrt hn'.le)]
  simpa only [←sub_div,sub_sub_cancel,sub_zero] using hpsi.sub err

private theorem theta_scaled (a : ℕ) (ha : 0<a) :
    Tendsto (fun l : ℕ => Chebyshev.theta (a*l : ℕ) / l) atTop (𝓝 (a:ℝ)) := by
  have growth : Tendsto (fun l : ℕ => a*l) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_left l ha) tendsto_id
  have lim := (theta_ratio.comp growth).mul_const (a:ℝ)
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
  dsimp
  push_cast
  have ha' : (a:ℝ) ≠ 0 := by positivity
  field_simp

/-- Every sufficiently large integer dilation of a fixed positive rational interval contains a prime. -/
theorem prime_band {a b : ℕ} (ha : 0<a) (hab : a<b) :
    ∀ᶠ l : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ a*l<p ∧ p≤b*l := by
  have comp := (theta_scaled a ha).eventually_lt (theta_scaled b (ha.trans hab))
    (show (a:ℝ)<b by exact_mod_cast hab)
  filter_upwards [comp,eventually_gt_atTop (0:ℕ)] with l hl hpos
  by_contra! bad
  have same : Nat.primesLE (b*l) = Nat.primesLE (a*l) := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · intro hp
      by_contra! contra
      grind
    · intro hp
      have := Nat.mul_le_mul_right l hab.le
      grind
  change Chebyshev.theta (a*l:ℕ) / l < Chebyshev.theta (b*l:ℕ) / l at hl
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,same] at hl
  exact hl.false

end SemiprimeProbes
