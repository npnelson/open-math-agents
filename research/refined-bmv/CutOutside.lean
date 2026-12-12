import CutPiece

/-! The sign of the outer integral tolerates the finitely many values
where the quotient pencil is undefined. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

open MeasureTheory Finset
variable {d : ℕ} {l R : ℝ} {a : Fin d → ℝ} {Q : ℝ → ℕ → ℝ} {M : MomentArray}

theorem cutMatches.away (h : cutMatches (volume.restrict (Ioc 0 R)) M Q)
    (hz : ∀ t, 0 < t → t < l → ∀ k, Q t k = 0)
    (hs : ∀ t ∈ Icc l R, (∀ i, a i ≠ t) → ∀ γ δ, 0 ≤ signQ l R (Q t) γ δ) :
    wordSigns M l R := by
  intro α β γ δ
  have e := (((((h.y (-1) R δ).y 1 (-l) γ).x (-1) R β).x 1 (-l) α) 0 0).2
  rw [differenceTest, e]
  have he : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) R)), ∀ i, a i ≠ t := by
    apply ae_restrict_of_ae
    apply eventually_all.mpr
    intro i
    simp [ae_iff]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he] with t ht hn
  simp only [pow_zero, one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  rcases lt_or_ge t l with hl|hl
  · have he' : Q t = (fun _ => 0) := funext (hz t ht.1 hl)
    have h0 (u v : ℝ) (n : ℕ) : (stepQ u v)^[n] (fun _ => 0) = (fun _ => 0) :=
      Function.iterate_fixed (show stepQ u v (fun _ => 0) = (fun _ => 0) by funext j; simp [stepQ]) n
    simp only [he', h0, mul_zero]
    exact le_refl (0:ℝ)
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) _)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (hs t ⟨hl,ht.2⟩ hn γ δ))

theorem zero_below {c : ℕ → Fin d → ℕ → ℝ} (ha : ∀ i, l ≤ a i)
    (h : ∀ k t, (∑ i, ∑ r ∈ range (k+1), c k i r *
      ((k.choose r:ℝ)*(a i-t)^(k-r))) = 0) (t : ℝ) (ht : 0 < t) (hl : t < l) (k : ℕ) :
    cutTable a c t k = 0 := by
  unfold cutTable
  have he (i : Fin d) : t ∈ Ioc 0 (a i) := ⟨ht,hl.le.trans (ha i)⟩
  simp only [cutPiece, indicator_of_mem (he _), h, zero_div]

#print axioms cutMatches.away
end
end RefinedBMVShift
