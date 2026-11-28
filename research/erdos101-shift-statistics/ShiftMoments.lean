import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ShiftMoments

open scoped BigOperators Interval
open MeasureTheory

abbrev Pair := ℕ × ℕ

def mass (pairs : Finset Pair) (w : Pair → ℕ) (k : ℕ) : ℕ :=
  ∑ p ∈ pairs, if p.1 * p.2 = k then w p else 0

/-- Product-fiber correlations count weighted solutions of the determinant equation. -/
theorem correlation_eq (pairs : Finset Pair) (w : Pair → ℕ) (K : Finset ℕ)
    (covered : ∀ p ∈ pairs, p.1 * p.2 ∈ K) (h : ℕ) :
    ∑ k ∈ K, mass pairs w k * mass pairs w (k+h) =
      ∑ p ∈ pairs, ∑ q ∈ pairs,
        if p.1*p.2+h = q.1*q.2 then w p*w q else 0 := by
  simp only [mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single_of_mem (p.1*p.2) (covered p hp)]
  · simp only [if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases e : p.1*p.2+h = q.1*q.2 <;> simp [e, eq_comm]
  · intro k hk hne
    simp [Ne.symm hne]

/-- Fixing the two first factors forces their gcd to divide the offset. -/
theorem gcd_dvd_offset {a b c d h : ℕ} (eq : a*b+h=c*d) : a.gcd c ∣ h := by
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a c) b)).mp
  rw [eq]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a c) d

/-- The canonical primitive rectangle at offset zero, including uniqueness of its scale. -/
theorem zero_offset_rectangle {a b c d : ℕ} (ha : 0<a) (hc : 0<c) :
    a*b=c*d ↔ ∃! s : ℕ, b=(c/a.gcd c)*s ∧ d=(a/a.gcd c)*s := by
  let g := a.gcd c
  let u := a/g
  let v := c/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left c ha
  have hau : g*u=a := by
    dsimp [g,u]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a c)]
  have hcv : g*v=c := by
    dsimp [g,v]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a c)]
  have hv : 0<v := by
    apply Nat.pos_of_ne_zero
    intro hv
    rw [hv, Nat.mul_zero] at hcv
    omega
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  change a*b=c*d ↔ ∃! s : ℕ, b=v*s ∧ d=u*s
  constructor
  · intro eq
    have e : u*b=v*d := Nat.mul_left_cancel hg (by simpa [←mul_assoc,hau,hcv] using eq)
    obtain ⟨s, hs⟩ := cop.symm.dvd_of_dvd_mul_left (show v ∣ u*b from ⟨d,e⟩)
    have hd : d=u*s := Nat.mul_left_cancel hv (by rw [←e,hs]; ring)
    refine ⟨s, ⟨hs,hd⟩, ?_⟩
    intro j hj
    exact Nat.mul_left_cancel hv (hj.1.symm.trans hs)
  · rintro ⟨s,⟨hb,hd⟩,_⟩
    rw [←hau,←hcv,hb,hd]
    ring

/-- Integrate transverse to the diagonal on one half of the support polygon. -/
theorem transverse_integral (t z : ℝ) :
    (∫ r in (0:ℝ)..z, (z-r)*(z-t*r)) = z^3*(3-t)/6 := by
  let F := fun r : ℝ => z^2*r-z*(1+t)*r^2/2+t*r^3/3
  have deriv (r : ℝ) : HasDerivAt F ((z-r)*(z-t*r)) r := by
    dsimp [F]
    have hr := hasDerivAt_id r
    convert (((hr.const_mul (z^2)).sub
      (((hr.pow 2).const_mul (z*(1+t))).div_const 2)).add
      (((hr.pow 3).const_mul t).div_const 3)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := (0:ℝ)) (b := z) (fun r _ => deriv r)
    ((by fun_prop : Continuous (fun r : ℝ => (z-r)*(z-t*r))).intervalIntegrable 0 z)
  rw [h]
  dsimp [F]
  ring

/-- The full polygon integral after slicing along the diagonal. -/
theorem polygon_integral (t : ℝ) (ht : 0 ≤ t) :
    2 * (∫ s in (0:ℝ)..1/(1+t),
      ∫ r in (0:ℝ)..1-(1+t)*s, (1-(1+t)*s-r)*(1-(1+t)*s-t*r)) =
      (3-t)/(12*(1+t)) := by
  simp_rw [transverse_integral]
  let F := fun s : ℝ => -(1-(1+t)*s)^4*(3-t)/(24*(1+t))
  have deriv (s : ℝ) : HasDerivAt F ((1-(1+t)*s)^3*(3-t)/6) s := by
    dsimp [F]
    have hs : HasDerivAt (fun s : ℝ => 1-(1+t)*s) (0-(1+t)*1) s :=
      (hasDerivAt_const s 1).sub ((hasDerivAt_id s).const_mul (1+t))
    convert ((((hs.pow 4).neg).mul_const (3-t)).div_const (24*(1+t))) using 1 <;>
      first | rfl | (field_simp [show 1+t ≠ 0 by linarith]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ => deriv s)
      ((by fun_prop : Continuous (fun s : ℝ => (1-(1+t)*s)^3*(3-t)/6)).intervalIntegrable _ _)]
  dsimp [F]
  field_simp [show 1+t ≠ 0 by linarith]
  ring

/-- Coprime slopes in the Riemann sum average this polygon mass. -/
theorem mean_polygon_mass :
    (∫ t in (0:ℝ)..1, (3-t)/(12*(1+t))) = (4*Real.log 2-1)/12 := by
  let F := fun t : ℝ => (4*Real.log (1+t)-t)/12
  have deriv (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt F ((3-t)/(12*(1+t))) t := by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hn : 1+t ≠ 0 := by linarith [ht.1]
    have hlog := (Real.hasDerivAt_log hn).comp t ((hasDerivAt_const t 1).add (hasDerivAt_id t))
    dsimp [F]
    convert (((hlog.const_mul 4).sub (hasDerivAt_id t)).div_const 12) using 1 <;>
      first | rfl | (field_simp [hn]; ring)
  have cont : ContinuousOn (fun t : ℝ => (3-t)/(12*(1+t))) (Set.Icc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have : 0 ≤ t := ht.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) deriv
    (cont.intervalIntegrable_of_Icc (by norm_num))]
  norm_num [F]

def shortFactors (k B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter fun a =>
    0<a ∧ k%a=0 ∧ a<k/a ∧ a+k/a≤B

theorem mem_shortFactors {k B a : ℕ} : a ∈ shortFactors k B ↔
    0<a ∧ ∃ b, a<b ∧ a*b=k ∧ a+b≤B := by
  simp only [shortFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_,ha,hd,hlt,hB⟩
    exact ⟨ha,k/a,hlt, by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)],hB⟩
  · rintro ⟨ha,b,hab,rfl,hB⟩
    simpa [Nat.mul_div_cancel_left _ ha, ha, hab, hB] using (show a<B+1 by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- A record with 96 divisors cannot match these 10 pairs to equally short pairs. -/
theorem short_pair_obstruction :
    (shortFactors 27720 393).card = 9 ∧ (shortFactors 30240 393).card = 10 := by
  decide

end ShiftMoments
