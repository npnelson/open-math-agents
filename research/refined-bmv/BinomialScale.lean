import GridMatch
import BetaNormalization

/-! Sharp support bound and cancellation of all three Gamma grids. -/
namespace RefinedBMVShift
open Real Set
noncomputable section

def logScale (r : ℝ) := (1+r)*log (1+r)-r*log r

theorem scale_bound {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    exp (logScale r) * bump r t ≤ 1 := by
  have h := ht.1
  have h' := sub_pos.mpr ht.2
  have hr' : 0 < 1+r := by positivity
  have ha := log_le_sub_one_of_pos (show 0 < (1+r)*t/r by positivity)
  have hb := log_le_sub_one_of_pos (show 0 < (1+r)*(1-t) by positivity)
  rw [log_div (by positivity) hr.ne', log_mul hr'.ne' h.ne'] at ha
  rw [log_mul hr'.ne' h'.ne'] at hb
  rw [bump, rpow_def_of_pos h, ← exp_log h', ← exp_add, ← exp_add, exp_le_one_iff]
  unfold logScale
  have he : r*((1+r)*t/r-1)+((1+r)*(1-t)-1)=0 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left ha hr.le]

private theorem ratio_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logScale (a/b) = (1+a/b)*log (a+b) - (a/b)*log a - log b := by
  have he : log (1+a/b) = log (a+b)-log b := by
    rw [show 1+a/b=(a+b)/b by field_simp; ring, log_div (by positivity) hb.ne']
  rw [logScale, he, log_div ha.ne' hb.ne']
  ring

def combined (N L : ℕ) (v : ℝ) :=
  ∑ i : Fin (N+L), (gammaDiff v (grid i) - gammaDiff v (paired N L i))

theorem cancel_grid {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (j : ℕ) :
    exp (j * logScale ((N:ℝ)/L) + combined N L (1/(L:ℝ)*j)) = binMoment ((N:ℝ)/L) j := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hv : 0 ≤ 1/(L:ℝ)*j := by positivity
  have he : ((N:ℝ)+L)*(1/L*j)=(1+(N:ℝ)/L)*j := by field_simp; ring
  have he' : (N:ℝ)*(1/L*j)=(N:ℝ)/L*j := by ring
  have he'' : (L:ℝ)*(1/L*j)=j := by field_simp
  rw [combined, Finset.sum_sub_distrib, paired_sum N L (gammaDiff _),
    gamma_grid (Nat.add_pos_left hN L) hv, gamma_grid hN hv, gamma_grid hL hv,
    Nat.cast_add, he, he', he'', ratio_scale hn hl]
  trans exp (log (Gamma ((1+(N:ℝ)/L)*j+1)) -
    (log (Gamma ((N:ℝ)/L*j+1))+log (Gamma ((j:ℝ)+1))))
  · congr 1
    ring
  · rw [exp_sub, exp_add, exp_log (Gamma_pos_of_pos (by positivity)),
      exp_log (Gamma_pos_of_pos (by positivity)), exp_log (Gamma_pos_of_pos (by positivity))]
    rfl

#print axioms scale_bound
#print axioms cancel_grid
end
end RefinedBMVShift
