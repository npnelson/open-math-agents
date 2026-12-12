import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Gauss multiplication in ratio form from the log-convex uniqueness
argument of Bohr and Mollerup. No evaluation of the Gauss constant. -/
namespace RefinedBMVShift
open Real Set Filter
noncomputable section

def grid {k : ℕ} (i : Fin k) : ℝ := ((i.val : ℝ)+1)/k
def gammaDiff (v x : ℝ) := log (Gamma (x+v)) - log (Gamma x)

theorem grid_pos {k : ℕ} (i : Fin k) : 0 < grid i := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  unfold grid
  positivity

private def gridsum (k : ℕ) (s : ℝ) :=
  (∑ i ∈ Finset.range k, log (Gamma ((s+i)/k))) + s*log k

private theorem gridsum_convex {k : ℕ} (hk : 0 < k) :
    ConvexOn ℝ (Ioi 0) (gridsum k) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul, gridsum, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    have hi := convexOn_log_Gamma.2
      (show (x+(i:ℝ))/k ∈ Ioi (0:ℝ) from div_pos (by positivity) h)
      (show (y+(i:ℝ))/k ∈ Ioi (0:ℝ) from div_pos (by positivity) h) ha hb hab
    simp only [Function.comp_apply, smul_eq_mul] at hi
    rw [show (a*x+b*y+i)/k = a*((x+i)/k)+b*((y+i)/k) by
      field_simp
      linear_combination -(i:ℝ)*hab]
    exact hi
  · exact le_of_eq (by ring)

private theorem gridsum_step {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    gridsum k (s+1) = gridsum k s + log s := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  let f := fun i : ℕ => log (Gamma ((s+i)/k))
  have he := (Finset.sum_range_succ' f k).symm.trans (Finset.sum_range_succ f k)
  have hend : f k = log s - log k + f 0 := by
    simp only [f, Nat.cast_zero, add_zero]
    rw [add_div, div_self h.ne', Gamma_add_one (div_pos hs h).ne',
        log_mul (div_pos hs h).ne' (Gamma_pos_of_pos (div_pos hs h)).ne', log_div hs.ne' h.ne']
  have hshift : (∑ i ∈ Finset.range k, log (Gamma ((s+1+i)/k))) =
      ∑ i ∈ Finset.range k, f (i+1) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, Nat.cast_succ, show s+1+i=s+(i+1) by ring]
  unfold gridsum
  rw [hshift]
  change _ = ((∑ i ∈ Finset.range k, f i) + s*log k) + log s
  rw [hend] at he
  linarith

theorem gamma_grid {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : 0 ≤ v) :
    (∑ i : Fin k, gammaDiff v (grid i)) =
      log (Gamma ((k:ℝ)*v+1)) - (k:ℝ)*v*log k := by
  have hx : 0 < (k:ℝ)*v+1 := by positivity
  have he := tendsto_nhds_unique
    (Real.BohrMollerup.tendsto_logGammaSeq (gridsum_convex hk) (gridsum_step hk) hx)
    (Real.BohrMollerup.tendsto_log_gamma hx)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  unfold gridsum at he
  simp only [gammaDiff, grid, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => log (Gamma (((i:ℝ)+1)/k+v))),
      Fin.sum_univ_eq_sum_range (fun i => log (Gamma (((i:ℝ)+1)/k)))]
  simp_rw [show ∀ i : ℕ, ((i:ℝ)+1)/k+v = (k*v+1+i)/k from fun i => by field_simp; ring,
    show ∀ i : ℕ, (i:ℝ)+1=1+i from fun i => add_comm _ _]
  linarith

#print axioms gamma_grid
end
end RefinedBMVShift
