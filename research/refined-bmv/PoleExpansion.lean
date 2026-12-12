import RayleighPencil
import CutOutside

/-! The remaining input consists of coefficient identities and a Laurent
expansion for simple first spectrum. No positivity of the sums is assumed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
open Matrix MeasureTheory Finset OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d} {l R : ℝ}
variable {c : ℕ → Fin d → ℕ → ℝ}

def inverseCut (a : Fin d → ℝ) (t : ℝ) :=
  diagR (fun i => (a i - t)⁻¹)

structure PoleExpansion (a : Fin d → ℝ) (B : CMatrix d)
    (c : ℕ → Fin d → ℕ → ℝ) : Prop where
  highest : ∀ k i, c k i (k+1) = (B i i).re^(k+2)
  below : ∀ k t, (∑ i, ∑ r ∈ range (k+1), c k i r *
    ((k.choose r:ℝ)*(a i-t)^(k-r))) = 0
  marked : ∀ j k : ℕ, (∑ i, poleSum (a i) (c k i) j k) =
    ((j+k+1).choose (k+1):ℝ)*averageTrace j (k+2) (diagR a) B
  expansion : ∀ t : ℝ, 0 < t → (∀ i, a i ≠ t) → ∃ r : ℂ → Fin d → ℂ,
    quotientRoots (inverseCut a t) B r ∧ tailMoments r 1 (cutTable a c t)

def CutExpansion (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), Function.Injective a → (∀ i, 0 < a i) →
    B.PosDef → ∃ c, PoleExpansion a B c

theorem PoleExpansion.integrated (h : PoleExpansion a B c) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, a i ≤ R) :
    cutMatches (volume.restrict (Ioc 0 R)) (mixedMoment a B) (cutTable a c) := by
  intro j k
  obtain ⟨hi,hm⟩ := integrate_table ha hb c j k
  refine ⟨hi,?_⟩
  rw [hm, reconstruct_cut ha B (c k) j k (h.marked j k)]
  simp [h.highest]

theorem PoleExpansion.signs (h : PoleExpansion a B c) (hl : 0 < l)
    (ha : ∀ i, a i ∈ Ioo l R) (hb : B.IsHermitian)
    (h₁ : (B - l • (1 : CMatrix d)).PosSemidef)
    (h₂ : (R • (1 : CMatrix d) - B).PosSemidef) :
    wordSigns (mixedMoment a B) l R := by
  have he := h.integrated (fun i => hl.trans (ha i).1) (fun i => (ha i).2.le)
  refine he.away (a := a) (zero_below (fun i => (ha i).1.le) h.below) ?_
  intro t ht hn γ δ
  obtain ⟨r,hr,hs⟩ := h.expansion t (hl.trans_le ht.1) hn
  let D := diagR (fun i => a i - t)
  have hd : D.IsHermitian := by
    unfold D diagR
    simp [IsHermitian]
  have hi : D * inverseCut a t = 1 := by
    unfold D inverseCut diagR
    rw [diagonal_mul_diagonal]
    have e : (fun i => (↑(a i-t) : ℂ) * ↑((a i-t)⁻¹)) = (fun _ => (1:ℂ)) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hn i)), Complex.ofReal_one]
    rw [e, diagonal_one]
  exact spectral_sign (hr.family hi hd hb h₁ h₂) hs γ δ

#print axioms PoleExpansion.signs
end
end RefinedBMVShift
