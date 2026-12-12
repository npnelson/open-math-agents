import BetaPencil
import ProjectionReduction

/-! Isolate the remaining bridge: a planar rule and its compatibility with
the integral of scalar slope tests. No quadratic evaluations, eigenvalue
ordering, or integrability of the matrix pencil are requested as data. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real MeasureTheory Set
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {p : ℝ}

def slopeTest (ν : Measure ℝ) (p u : ℝ) : Tests := fun z =>
  ∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*z.1+z.2), betaKernel ν (1+p) u s w

structure SlopeTransfer (F : Frame H K p) (ν : Measure ℝ) where
  R : ℝ
  radius : 0 ≤ R
  bound : ∀ i, exp (F.y i) ≤ R
  W : (Fin d → ℝ) → Functional
  σ : (Fin d → ℝ) → Measure (ℝ × ℝ)
  finite : ∀ V, IsFiniteMeasure (σ V)
  support : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), threshold p z ∈ Icc 0 R
  positive : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), 0 < z.1
  monomial : ∀ (j k : ℕ), 2 ≤ k →
    W (fun i => exp (F.y i)) (mon j k) = (k:ℝ)*((k:ℝ)-1)/2 *
      ∫ z, z.1^j * z.2^(k-2) / factor p z.1 ∂(σ (fun i => exp (F.y i)))
  ordinary : ∀ V, (∀ i, 0 < V i) → V ≤ (fun i => exp (F.y i)) →
    PositiveProjection (W V) F.x (secondMatrix F.U p F.x V)
  localizes : ∀ (V : Fin d → ℝ), (∀ i, 0 < V i) → V ≤ (fun i => exp (F.y i)) →
    ∀ f g : Tests, (∀ a b : ℝ, 0 < a → 0 < b → f (a,b) = g (a,b)) → W V f = W V g
  evaluations : ∀ (u : ℝ) (V : Fin d → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < V i) →
    V ≤ (fun i => exp (F.y i)) →
    W V (upperTest p u) = (σ V).real (threshold p ⁻¹' Ici u) ∧
    W V (slopeTest ν p u) =
      lo (betaKernel ν (1+p)) (orderedPencil F.U p F.x V) u

def SlopeTransfer.toProjection {F : Frame H K p} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (D : SlopeTransfer F ν) (hp : -1 < p) (h : BinLaw (1+p) ν) : ProjectionInputs F where
  R := D.R
  radius := D.radius
  bound := D.bound
  kernel := betaLower F.U F.x hp h
  W := D.W
  σ := D.σ
  finite := D.finite
  support := D.support
  positive := D.positive
  monomial := D.monomial
  ordinary := D.ordinary
  tests u V hu hR hv hV := by
    obtain ⟨up,low⟩ := D.evaluations u V hu hR hv hV
    refine ⟨up,Eq.trans ?_ low⟩
    apply D.localizes V hv hV
    intro a b ha hb
    rcases hu.eq_or_lt with he|he
    · subst u
      have hh : 0 ≤ threshold p (a,b) := mul_nonneg (exp_pos _).le hb.le
      simp [slopeTest, betaKernel, lowerTest, max_eq_right (neg_nonpos.mpr hh)]
    · exact (betaLower_scalar F.U F.x hp h ha hb he).symm

def BinomialLaws : Prop := ∀ r : ℝ, 0 < r → r ≤ 2 →
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ BinLaw r ν

def SlopeTransfers (d : ℕ) : Prop :=
  ∀ (H K : CMatrix d), H.IsHermitian → K.IsHermitian →
    ∀ (p : ℝ), -1 < p → p ≤ 1 → ∀ F : Frame H K p,
    ∀ ν : Measure ℝ, IsFiniteMeasure ν → BinLaw (1+p) ν → Nonempty (SlopeTransfer F ν)

theorem projection_of_transfer (laws : BinomialLaws) (transfer : SlopeTransfers d) :
    ProjectionExistence d := by
  intro H K hH hK p hp hp' F
  obtain ⟨ν,hν,h⟩ := laws (1+p) (by linarith) (by linarith)
  obtain ⟨D⟩ := transfer H K hH hK p hp hp' F ν hν h
  exact ⟨D.toProjection hp h⟩

theorem general_of_transfer (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (laws : BinomialLaws) (transfer : SlopeTransfers d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_projection d n m hd hn hm H K hH hK (projection_of_transfer laws transfer)

#check general_of_transfer
#print axioms general_of_transfer
end
end RefinedBMVShift
