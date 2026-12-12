import MixedReduction

/-! A polynomial parametrization by unrestricted real numbers. The Gram
factor avoids any appeal to continuity of ordered eigenvalues. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open scoped ComplexOrder

abbrev Coord (d : ℕ) := Option (Fin d ⊕ Fin d × Fin d × Bool)
abbrev Params (d : ℕ) := Coord d → ℝ

def leftEnd (p : Params d) := (p none)^2
def firstDiag (p : Params d) (i : Fin d) := leftEnd p + (p (some (.inl i)))^2
def gramFactor (p : Params d) : CMatrix d := Matrix.of fun i j =>
  (p (some (.inr (i,j,false))) : ℂ) + (p (some (.inr (i,j,true))) : ℂ) * Complex.I
def secondGram (p : Params d) : CMatrix d :=
  leftEnd p • (1 : CMatrix d) + gramFactor p * (gramFactor p)ᴴ

def rightEnd (p : Params d) :=
  1 + leftEnd p + (∑ i, firstDiag p i) + (secondGram p).trace.re

def coords (r : ℝ) (x : Fin d → ℝ) (Z : CMatrix d) : Params d
  | none => r
  | some (.inl i) => x i
  | some (.inr (i,j,false)) => (Z i j).re
  | some (.inr (i,j,true)) => (Z i j).im

theorem gram_chart {a : Fin d → ℝ} {B : CMatrix d} (ha : ∀ i, 0 < a i) (hb : B.PosDef) :
    ∃ p : Params d, 0 < leftEnd p ∧ firstDiag p = a ∧ secondGram p = B ∧
      (∀ i, leftEnd p ≤ a i) ∧ (∀ i, leftEnd p ≤ hb.1.eigenvalues i) := by
  let y := hb.1.eigenvalues
  let U : Rotation d := hb.1.eigenvectorUnitary
  have he : synth U y = B := by
    have hh := hb.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have hy (i : Fin d) : 0 < y i := hb.eigenvalues_pos i
  obtain ⟨l,hl,hla,hly⟩ : ∃ l : ℝ, 0 < l ∧ (∀ i, l ≤ a i) ∧ (∀ i, l ≤ y i) := by
    by_cases hd : Nonempty (Fin d)
    · obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ (fun i => min (a i) (y i))
        (Finset.univ_nonempty_iff.mpr hd)
      exact ⟨_,lt_min (ha i) (hy i),fun j => (hi j (mem_univ _)).trans (min_le_left _ _),
        fun j => (hi j (mem_univ _)).trans (min_le_right _ _)⟩
    · exact ⟨1,one_pos,fun i => (hd ⟨i⟩).elim,fun i => (hd ⟨i⟩).elim⟩
  let x := fun i => Real.sqrt (a i-l)
  let z := fun i => Real.sqrt (y i-l)
  let Z := synth U z
  let p := coords (Real.sqrt l) x Z
  have hp : leftEnd p = l := Real.sq_sqrt hl.le
  have hZ : gramFactor p = Z := by
    ext i j
    exact Complex.re_add_im _
  refine ⟨p, hp.symm ▸ hl, ?_, ?_, by rw [hp]; exact hla, by rw [hp]; exact hly⟩
  · funext i
    change leftEnd p + (Real.sqrt (a i-l))^2 = a i
    rw [hp, Real.sq_sqrt (sub_nonneg.mpr (hla i))]
    ring
  · rw [secondGram, hp, hZ, (synth_herm U z).eq, synth_mul, ← synth_const U l, ← synth_add, ← he]
    congr 1
    funext i
    unfold z
    rw [← sq, Real.sq_sqrt (sub_nonneg.mpr (hly i))]
    ring

#print axioms gram_chart
end
end RefinedBMVShift
