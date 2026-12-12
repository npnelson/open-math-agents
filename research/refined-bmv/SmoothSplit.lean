import SmoothPlanar
import WeightedLayers
import ProjectionReduction

/-! The exact quadratic split at the original and clipped matrices. -/
namespace RefinedBMVShift.SmoothPlanar
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}
  (D : SmoothPlanar U p x V)

def atoms (u : ℝ) := ∑ i, upperTest p u (exp (x i),D.b i)
def upper (u : ℝ) := D.atoms u + bulk D.ζ p u

theorem atoms_cont : Continuous D.atoms := by
  unfold atoms upperTest
  fun_prop

theorem upper_int (T : ℝ) : IntervalIntegrable D.upper volume 0 T :=
  (D.atoms_cont.intervalIntegrable 0 T).add (bulk_anti D.lower D.box p).intervalIntegrable

theorem upper_pos (u : ℝ) : 0 ≤ D.upper u := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (exp_pos _).le
  · apply integral_nonneg
    intro z
    simp only [Pi.zero_apply]
    split
    · exact mul_nonneg (by norm_num) (exp_pos _).le
    · exact le_rfl

theorem square_eval (u : ℝ) : D.W (squareTest p u) =
    (∑ i, squareTest p u (exp (x i),D.b i)) + 2 * ∫ z, factor p z.1 ∂D.ζ := by
  let g : Tests := fun z => 2*(factor p z.1*z.2-u)
  let j : Tests := fun z => 2*factor p z.1
  have hd (a b : ℝ) : HasDerivAt (fun t => factor p a*t-u) (factor p a) b := by
    simpa using (((hasDerivAt_id' b).const_mul (factor p a)).sub_const u)
  have h₁ (a b : ℝ) : HasDerivAt (fun t => squareTest p u (a,t)) (g (a,b)) b := by
    have hf : 0 < factor p a := exp_pos _
    have he := ((hd a b).pow 2).div_const (factor p a)
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_div_cancel_right₀ _ hf.ne'] at he
    exact he
  have h₂ (a b : ℝ) : HasDerivAt (fun t => g (a,t)) (j (a,b)) b := (hd a b).const_mul _
  rw [D.evaluate _ g j h₁ h₂ ((factor_int p D.lower D.box).const_mul 2)]
  unfold j
  rw [integral_const_mul]

theorem split_exact {ν : Measure ℝ} [IsFiniteMeasure ν] (hp : -1 < p) (h : BinLaw (1+p) ν)
    (hv : ∀ i, 0 < V i) (hw : PositiveProjection D.W x (secondMatrix U p x V))
    {u : ℝ} (hu : 0 ≤ u) :
    D.upper u + lo (betaKernel ν (1+p)) (orderedPencil U p x V) u =
    entryForm (U : CMatrix d) (L p x) (fun i => V i-u) := by
  have hi : Integrable (lineSum (betaJ ν p u) (orderedPencil U p x V)) slopes :=
    (betaLower U x hp h).outerInt u V hu hv
  have he := smooth_trace hp h hu D.lower D.box (fun i => exp_pos (x i)) D.b_pos
    (fun s _ => D.lines s) hi
  rw [he, ← quadratic_test U p hp x V D.W (projected_quadratic hw), D.square_eval,
    upper, atoms, ← test_split, add_add_add_comm, bulk_split D.lower D.box]
  simp only [Pi.add_apply, Finset.sum_add_distrib]

#print axioms split_exact
end
end RefinedBMVShift.SmoothPlanar
