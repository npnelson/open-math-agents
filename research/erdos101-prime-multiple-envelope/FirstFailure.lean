import Obstruction
import PrimeNumberTheoremAnd.Wiener

open Filter Real
open scoped Topology

namespace PrimeEnvelope

/-- A positive line count requires its strict factor pair to fit inside the sampling interval. -/
theorem locked_size_bound {p b : ℕ} (hp : p.Prime) (hb : 0<b) (lock : Locked p b) :
    L b < p*(b+1)^2 := by
  have best := ((lock _).mpr rfl).2 1 (by decide)
  have one : 0<T p 1 (p*(b+1)) := by
    rw [T,FactorSwap.prime_lift (by decide) hp hp.one_lt]
    simp
    have := Nat.le_mul_of_pos_right p hb
    have := hp.two_le
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have pos := one.trans_le best
  by_contra! big
  have square : (p*(b+1))^2 ≤ p*L b := by
    exact le_trans (by ring_nf; rfl : (p*(b+1))^2 ≤ p*(p*(b+1)^2)) (Nat.mul_le_mul_left p big)
  have zero : T p (L b) (p*(b+1))=0 := by
    rw [T,ParabolaLines.exact_count]
    apply Finset.sum_eq_zero
    intro z hz
    have prod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hz).1).1
    apply Nat.sub_eq_zero_of_le
    by_contra! lt
    have both := lt_of_le_of_lt (Nat.mul_le_mul_left z.1 (by omega : z.2≤p*(b+1)))
      (Nat.mul_lt_mul_of_pos_right (by omega : z.1<p*(b+1)) (Nat.mul_pos hp.pos (by omega)))
    rw [prod,←pow_two] at both
    omega
  omega

/-- Chebyshev's LCM identity converts the pinned weak prime number theorem to this form. -/
theorem log_lcm_ratio : Tendsto (fun b : ℕ => log (L b) / b) atTop (𝓝 1) := by
  have h := (WeakPNT.comp (tendsto_add_atTop_nat 1)).mul
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1)
  simp only [add_zero,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb
  have sum : cumsum ArithmeticFunction.vonMangoldt (b+1) = log (L b) := by
    rw [←Chebyshev.psi_eq_log_lcmUpto]
    simp [cumsum,Chebyshev.psi_eq_sum_Icc,Nat.range_eq_Icc_zero_sub_one]
  change cumsum _ (b+1) / ((b+1:ℕ):ℝ) * (1+1/(b:ℝ)) = _
  rw [sum,Nat.cast_add,Nat.cast_one]
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  field_simp

private theorem log_succ_ratio :
    Tendsto (fun b : ℕ => log ((b:ℝ)+1) / b) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (tendsto_add_atTop_nat 1))
  simpa [Function.comp_def] using h

private theorem log_ratio : Tendsto (fun b : ℕ => log (b:ℝ) / b) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

noncomputable def firstMiss (p : ℕ) := sInf {b : ℕ | 0<b ∧ ¬Locked p b}

private theorem miss_exists {p : ℕ} (hp : p.Prime) : ∃ b, 0<b ∧ ¬Locked p b := by
  have small := (tendsto_const_div_atTop_nhds_zero_nat (log (p:ℝ))).add (log_succ_ratio.const_mul 2)
  simp only [mul_zero,add_zero] at small
  obtain ⟨b,hb,lt⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (small.eventually_lt log_lcm_ratio zero_lt_one)).exists
  refine ⟨b,hb,fun lock => ?_⟩
  have bound := locked_size_bound hp hb lock
  have B : (L b:ℝ) ≤ (p:ℝ)*((b:ℝ)+1)^2 := by exact_mod_cast bound.le
  have logs := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos b) B
  rw [Real.log_mul (by exact_mod_cast hp.ne_zero) (by positivity),Real.log_pow] at logs
  have divided := div_le_div_of_nonneg_right logs (by positivity : 0≤(b:ℝ))
  change log p / b + 2*(log ((b:ℝ)+1)/b) < log (L b) / b at lt
  rw [add_div,mul_div_assoc] at divided
  linarith

theorem firstMiss_spec {p : ℕ} (hp : p.Prime) :
    0<firstMiss p ∧ ¬Locked p (firstMiss p) ∧
      ∀ b, 0<b → b<firstMiss p → Locked p b := by
  have H := Nat.sInf_mem (show {b : ℕ | 0<b ∧ ¬Locked p b}.Nonempty from miss_exists hp)
  refine ⟨H.1,H.2,fun b hb lt => ?_⟩
  by_contra bad
  exact lt.not_ge (Nat.sInf_le (s:={j : ℕ | 0<j ∧ ¬Locked p j}) ⟨hb,bad⟩)

private theorem lcm_mono {i j : ℕ} (le : i≤j) : L i≤L j :=
  Nat.le_of_dvd (Nat.lcmUpto_pos _) (lcm_dvd.mpr (fun d hd => member_dvd (by simp at hd ⊢; omega)))

private theorem miss_grows (P : ℕ → ℕ) (prime : ∀ i,(P i).Prime) (grow : Tendsto P atTop atTop) :
    Tendsto (fun i => firstMiss (P i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [grow.eventually_gt_atTop ((j+1)*L j)] with i big
  obtain ⟨pos,bad,_⟩ := firstMiss_spec (prime i)
  by_contra! lt
  have le := Nat.mul_le_mul (Nat.add_le_add_right lt.le 1) (lcm_mono lt.le)
  exact bad (locked_of_large (prime i) pos (le.trans_lt big))

/-- The first failing index locates the prime to within polynomial factors of the LCM. -/
theorem bracket {p : ℕ} (hp : p.Prime) (large : 2≤firstMiss p) :
    p ≤ (firstMiss p+1)*L (firstMiss p) ∧ L (firstMiss p) < p*(firstMiss p)^3 := by
  let b := firstMiss p
  obtain ⟨pos,bad,prev⟩ := firstMiss_spec hp
  refine ⟨le_of_not_gt (fun h => bad (locked_of_large hp pos h)),?_⟩
  have hb : 2≤b := large
  have good := prev (b-1) (by omega) (by change b-1<b; omega)
  have size := locked_size_bound hp (by omega : 0<b-1) good
  have step := lcm_step_le (b-1)
  rw [Nat.sub_add_cancel (by omega : 1≤b)] at size step
  calc
    L b ≤ b*L (b-1) := step
    _ < b*(p*b^2) := Nat.mul_lt_mul_of_pos_left size (by omega)
    _ = p*b^3 := by ring

/-- Along every unbounded sequence of primes tending to infinity, the first losing
LCM occurs at an index asymptotic to the natural logarithm of the prime. -/
theorem firstMiss_asymptotic (P : ℕ → ℕ) (prime : ∀ i,(P i).Prime) (grow : Tendsto P atTop atTop) :
    Tendsto (fun i => (firstMiss (P i):ℝ) / log (P i)) atTop (𝓝 1) := by
  let m := fun i => firstMiss (P i)
  have mg := miss_grows P prime grow
  have core := log_lcm_ratio.comp mg
  have lower := core.sub ((log_ratio.comp mg).const_mul 3)
  have upper := core.add (log_succ_ratio.comp mg)
  simp only [mul_zero,sub_zero,add_zero] at lower upper
  have lim : Tendsto (fun i => log (P i) / (m i:ℝ)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    · filter_upwards [mg.eventually_ge_atTop 2] with i hi
      obtain ⟨_,h⟩ := bracket (prime i) hi
      have hc : (L (m i):ℝ) ≤ (P i:ℝ)*(m i:ℝ)^3 := by exact_mod_cast h.le
      have mpos : 0<(m i:ℝ) := by exact_mod_cast (firstMiss_spec (prime i)).1
      have lp := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos (m i)) hc
      rw [Real.log_mul (by exact_mod_cast (prime i).ne_zero) (by positivity),Real.log_pow] at lp
      norm_num at lp
      change log (L (m i))/(m i:ℝ) - 3*(log (m i)/(m i:ℝ)) ≤ _
      rw [←mul_div_assoc,←sub_div]
      apply div_le_div_of_nonneg_right _ mpos.le
      linarith
    · filter_upwards [mg.eventually_ge_atTop 2] with i hi
      obtain ⟨h,_⟩ := bracket (prime i) hi
      have hc : (P i:ℝ) ≤ ((m i:ℝ)+1)*(L (m i):ℝ) := by exact_mod_cast h
      have lp := Real.log_le_log (by exact_mod_cast (prime i).pos) hc
      rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.lcmUpto_pos (m i)).ne')] at lp
      change _ ≤ log (L (m i))/(m i:ℝ) + log ((m i:ℝ)+1)/(m i:ℝ)
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
  simpa [m] using lim.inv₀ one_ne_zero

end PrimeEnvelope
