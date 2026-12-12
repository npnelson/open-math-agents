import TwoSpectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Passage to a singular second factor. The negative exponential in
the correction only involves the first generator, kept fixed here. -/
namespace SharpBMV
open Matrix NormedSpace RefinedBMVShift Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d n m : ℕ} {c : ℝ}

def Admissible (n m : ℕ) (c : ℝ) :=
  ∀ A B : CMatrix 2, A.IsHermitian → B.IsHermitian →
    testProduct A B n m + c * commutatorGap A B n m ≤
      averageTrace n m (exp A) (exp B)

def raw (G X : CMatrix d) (n m : ℕ) :=
  let E := exp (((n:ℝ)/(2*m:ℝ)) • G)
  ((E*X*E)^m).trace.re

def rawGap (G X : CMatrix d) (r : ℝ) (m : ℕ) :=
  let E := exp ((r/2) • G)
  let D := exp ((-r/2) • G)
  let Y := CFC.sqrt ((E*X*E)^m)
  hsSquare (D*Y-Y*D)

theorem average_continuous {α : Type} [TopologicalSpace α] {X Y : α → CMatrix d}
    (hX : Continuous X) (hY : Continuous Y) (n m : ℕ) :
    Continuous (fun t => averageTrace n m (X t) (Y t)) := by
  unfold averageTrace
  exact (continuous_finsetSum _ fun s _ =>
    Complex.continuous_re.comp (continuous_word hX hY s).matrix_trace).div_const _

theorem extend_psd (hc : Admissible n m c) {G X : CMatrix 2}
    (hG : G.IsHermitian) (hX : X.PosSemidef) :
    raw G X n m + c * rawGap G X ((n:ℝ)/(m-1:ℝ)) m ≤ averageTrace n m (exp G) X := by
  let Z (t : ℝ) := (t^2) • (1 : CMatrix 2) + X
  have hz : Continuous Z := by unfold Z; fun_prop
  let r := (n:ℝ)/(m-1:ℝ)
  let E := exp ((r/2) • G)
  let D := exp ((-r/2) • G)
  have he : Eᴴ = E := (hG.smul (show IsSelfAdjoint (r/2) from rfl)).exp
  have hy : Continuous (fun t => CFC.sqrt ((E*Z t*E)^m)) := by
    apply CFC.continuousOn_sqrt.comp_continuous (by fun_prop)
    intro t
    have hp : (Z t).PosSemidef := (PosSemidef.one.smul (sq_nonneg t)).add hX
    have hh := hp.conjTranspose_mul_mul_same E
    rw [he] at hh
    exact (hh.pow m).nonneg
  have hl : Continuous (fun t => raw G (Z t) n m + c * rawGap G (Z t) r m) := by
    unfold raw rawGap hsSquare
    dsimp only
    unfold E at hy
    simp only [Matrix.trace,diag_apply]
    fun_prop
  have hr := average_continuous (show Continuous (fun _ : ℝ => exp G) from continuous_const) hz n m
  have h₀ : Z 0 = X := by simp [Z]
  have hs : raw G (Z 0) n m + c * rawGap G (Z 0) r m ≤ averageTrace n m (exp G) (Z 0) := by
    apply le_of_tendsto_of_tendsto ((hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hp : (Z t).PosDef := (PosDef.one.smul (by positivity : 0 < t^2)).add_posSemidef hX
    have hx : IsSelfAdjoint (cfc Real.log (Z t)) := IsSelfAdjoint.log (a := Z t)
    have hh := hc G _ hG (Matrix.isHermitian_iff_isSelfAdjoint.mpr hx)
    have he' : exp (cfc Real.log (Z t)) = Z t := CFC.exp_log (Z t) hp.isStrictlyPositive
    unfold testProduct commutatorGap centeredProduct at hh
    rw [he'] at hh
    exact hh
  rw [h₀] at hs
  exact hs
end
end SharpBMV
#print axioms SharpBMV.extend_psd
