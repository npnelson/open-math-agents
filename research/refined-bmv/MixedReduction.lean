import CountableReduction
import QuadraticSigns

/-! Only signs outside the two verified strips are needed. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open scoped ComplexOrder
def MixedSigns (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), (∀ i, 0 < a i) → ∀ hB : B.PosDef,
    ∃ l R : ℝ, 0 < l ∧ l < R ∧ (∀ i, a i ∈ Icc l R) ∧
      (∀ i, hB.1.eigenvalues i ∈ Icc l R) ∧ (∀ i, (B i i).re ∈ Icc l R) ∧
      ∀ α β γ δ : ℕ, 3 ≤ α+β → 1 ≤ γ+δ →
        0 ≤ differenceTest (mixedMoment a B) l R α β γ δ

theorem countable_of_mixed (h : MixedSigns d) : CountableSigns d := by
  intro a B ha hb
  obtain ⟨l,R,hl,hr,ha',hy,hb',hs⟩ := h a B ha hb
  refine ⟨l,R,hl,hr,ha',hb',?_⟩
  intro α β γ δ
  by_cases hx : α+β ≤ 2
  · exact quadratic_spectral hb.1 hr ha' hy hb' _ _ _ _ hx
  by_cases hz : 1 ≤ γ+δ
  · exact hs α β γ δ (by omega) hz
  rw [show γ = 0 by omega, show δ = 0 by omega]
  exact segment_sign ha' hb.1 α β

open NormedSpace in
theorem quantitative_of_mixed (rep : MixedSigns d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable (countable_of_mixed rep)) hn h hm F

theorem general_of_mixed (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : MixedSigns d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable (countable_of_mixed geom))

#check general_of_mixed
#print axioms quantitative_of_mixed
#print axioms general_of_mixed
end
end RefinedBMVShift
