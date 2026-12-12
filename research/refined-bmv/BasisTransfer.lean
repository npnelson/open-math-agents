import SharpKernel
import LoewnerGram
import Mathlib.Data.Complex.BigOperators

/-! Transport a real quadratic form on the entries of Hermitian matrices
to a second complex orthonormal basis. The only identities needed about
this basis are the off-diagonal row and column relations. -/

namespace RefinedBMVShift
open Real
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι]

def innerR (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im

def proj (U : ι → ι → ℂ) (i j k : ι) := U i k * conj (U j k)

structure BasisRelations (U : ι → ι → ℂ) : Prop where
  rows : ∀ i j, i ≠ j → ∑ k, proj U i j k = 0
  cols : ∀ k l, k ≠ l → ∑ i, U i k * conj (U i l) = 0

def component (U : ι → ι → ℂ) (v : ι → ℝ) (i j : ι) :=
  ∑ k, proj U i j k * (v k : ℂ)

def entryForm (U : ι → ι → ℂ) (L : ι → ι → ℝ) (v : ι → ℝ) :=
  ∑ i, ∑ j, L i j * Complex.normSq (component U v i j)

def weight (U : ι → ι → ℂ) (L : ι → ι → ℝ) (k l : ι) :=
  ∑ i, ∑ j, L i j * innerR (proj U i j k) (proj U i j l)

def spectralForm (U : ι → ι → ℂ) (L f : ι → ι → ℝ) :=
  ∑ k, ∑ l, weight U L k l * f k l

def avg (v : ι → ℝ) (i j : ι) := (v i ^ 2 + v j ^ 2)/2

private theorem inner_sum (z : ℂ) (w : ι → ℂ) :
    (∑ i, innerR z (w i)) = innerR z (∑ i, w i) := by
  simp [innerR, Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_add_distrib]

private theorem inner_flip (a b c d : ℂ) :
    innerR (a*conj b) (c*conj d) = innerR (a*conj c) (b*conj d) := by
  simp [innerR, Complex.mul_re, Complex.mul_im]
  ring

theorem weight_pos {G : ι → ι → ℝ} (hG : positiveForm G)
    (U : ι → ι → ℂ) (k l : ι) : 0 ≤ weight U G k l := by
  let z := fun i => U i k * conj (U i l)
  have h (i j) : innerR (proj U i j k) (proj U i j l) = innerR (z i) (z j) :=
    inner_flip _ _ _ _
  unfold weight
  simp_rw [h, innerR, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  exact add_nonneg (hG fun i => (z i).re) (hG fun i => (z i).im)

private theorem sum_zero {z : ι → ℂ} (hz : ∑ i, z i = 0) (a : ι → ℝ) :
    (∑ i, ∑ j, a i * innerR (z i) (z j)) = 0 := by
  simp_rw [← Finset.mul_sum, inner_sum, hz]
  simp [innerR]

theorem weight_avg {U : ι → ι → ℂ} (hu : BasisRelations U) (a : ι → ℝ)
    (k l : ι) (hne : k ≠ l) : weight U (avg a) k l = 0 := by
  let z := fun i => U i k * conj (U i l)
  have h (i j) : avg a i j * innerR (proj U i j k) (proj U i j l) =
      (a i ^ 2/2)*innerR (z i) (z j) + (a j ^ 2/2)*innerR (z j) (z i) := by
    rw [show innerR (proj U i j k) (proj U i j l) = innerR (z i) (z j) from inner_flip _ _ _ _]
    unfold avg innerR
    ring
  have hz : ∑ i, z i = 0 := hu.cols k l hne
  unfold weight
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (a j ^ 2/2)*innerR (z j) (z i)),
    sum_zero hz (fun i => a i ^ 2/2), add_zero]

theorem spectral_swap (U : ι → ι → ℂ) (L f : ι → ι → ℝ) :
    spectralForm U L f = ∑ i, ∑ j, L i j *
      ∑ k, ∑ l, innerR (proj U i j k) (proj U i j l) * f k l := by
  unfold spectralForm weight
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have swap (g : ι → ι → ι → ι → ℝ) :
      (∑ k, ∑ l, ∑ i, ∑ j, g k l i j) = ∑ i, ∑ j, ∑ k, ∑ l, g k l i j := by
    calc
      _ = ∑ k, ∑ i, ∑ l, ∑ j, g k l i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, g k l i j := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ l, g k l i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact swap (fun k l i j => L i j * (innerR (proj U i j k) (proj U i j l) * f k l))

theorem entry_eq (U : ι → ι → ℂ) (L : ι → ι → ℝ) (v : ι → ℝ) :
    spectralForm U L (fun k l => v k * v l) = entryForm U L v := by
  rw [spectral_swap]
  unfold entryForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [component, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  unfold innerR
  ring

private theorem mean_zero (w : ι → ℂ) (hw : ∑ i, w i = 0) (v : ι → ℝ) :
    (∑ k, ∑ l, innerR (w k) (w l) * avg v k l) = 0 := by
  have h (k l) : innerR (w k) (w l) * avg v k l =
      (v k ^ 2/2)*innerR (w k) (w l) + (v l ^ 2/2)*innerR (w l) (w k) := by
    unfold innerR avg
    ring
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => (v l ^ 2/2)*innerR (w l) (w k)),
    sum_zero hw (fun k => v k ^ 2/2), add_zero]

theorem diagonal_transfer {U : ι → ι → ℂ} (hu : BasisRelations U) (L : ι → ι → ℝ)
    (a v : ι → ℝ) (hd : ∀ i, L i i = a i ^ 2) :
    spectralForm U L (avg v) = entryForm U (avg a) v := by
  calc
    _ = spectralForm U (avg a) (avg v) := by
      rw [spectral_swap, spectral_swap]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        rw [hd, show avg a i i = a i ^ 2 by unfold avg; ring]
      · rw [mean_zero _ (hu.rows i j h), mul_zero, mul_zero]
    _ = spectralForm U (avg a) (fun k l => v k * v l) := by
      unfold spectralForm
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : k = l
      · subst l
        unfold avg
        ring
      · rw [weight_avg hu a k l h, zero_mul, zero_mul]
    _ = _ := entry_eq U (avg a) v

#print axioms weight_pos
#print axioms diagonal_transfer
end
end RefinedBMVShift
