import WeightedBoundary

/-! Extract a sign from the coefficient of -1/z at infinity. The proof
uses the algebraic minimum principle and just the positive imaginary ray. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

def upperTail (f : ℂ → ℂ) (q : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ‖z*f z + (q:ℂ)‖ < ε

theorem upperTail.linear {f g : ℂ → ℂ} {a b : ℝ} (hf : upperTail f a) (hg : upperTail g b)
    (u v : ℝ) : upperTail (fun z => (u:ℂ)*f z + (v:ℂ)*g z) (u*a+v*b) := by
  intro ε he
  let δ := ε / (|u|+|v|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R,hR⟩ := hf δ hδ
  obtain ⟨S,hS⟩ := hg δ hδ
  refine ⟨max R S,fun z hz hw => ?_⟩
  have h := hR z hz (lt_of_le_of_lt (le_max_left _ _) hw)
  have k := hS z hz (lt_of_le_of_lt (le_max_right _ _) hw)
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    show z*((u:ℂ)*f z+v*g z)+(u*a+v*b:ℂ) = u*(z*f z+a)+v*(z*g z+b) by ring]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  simp only [norm_mul (u:ℂ), norm_mul (v:ℂ), Complex.norm_real, Real.norm_eq_abs]
  have e : (|u|+|v|+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h.le (abs_nonneg u),
    mul_le_mul_of_nonneg_left k.le (abs_nonneg v)]

theorem upperTail.vanish {f : ℂ → ℂ} {q : ℝ} (hf : upperTail f q)
    (hb : ∀ z : ℂ, z.im = 0 → 0 ≤ (f z).im)
    (b : ℝ) (hn : b < 0) :
    ∃ R : ℝ, ∀ z ∈ closedUpper, R < ‖z‖ → b < (f z).im := by
  obtain ⟨R,hR⟩ := hf 1 one_pos
  refine ⟨max R ((1+|q|)/(-b)), fun z hz hw => ?_⟩
  rcases (show 0 ≤ z.im from hz).eq_or_lt with h|h
  · exact hn.trans_le (hb z h.symm)
  rw [max_lt_iff, div_lt_iff₀ (neg_pos.mpr hn)] at hw
  have hi : ‖z‖*‖f z‖ < 1+|q| := by
    rw [← norm_mul]
    have h1 := norm_sub_le (z*f z + q) (q:ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hR z h hw.1]
  have hs : ‖f z‖ < -b := lt_of_mul_lt_mul_left (hi.trans hw.2) (norm_nonneg _)
  linarith [Complex.abs_im_le_norm (f z), neg_le_abs (f z).im]

theorem upperTail.sign {f : ℂ → ℂ} {q : ℝ} (hf : upperTail f q)
    (hp : ∀ z ∈ closedUpper, 0 ≤ (f z).im) : 0 ≤ q := by
  by_contra! hn
  obtain ⟨R,hR⟩ := hf (-q) (neg_pos.mpr hn)
  let t := |R|+1
  have ht : 0 < t := by unfold t; positivity
  let z := (t:ℂ)*Complex.I
  have hz : 0 < z.im := by simp [z, ht]
  have h := hR z hz (by simp [z,abs_of_pos ht]; unfold t; linarith [le_abs_self R])
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  have h2 := (neg_le_abs _).trans_lt h1
  have he : (z*f z+(q:ℂ)).re = -t*(f z).im+q := by
    rw [Complex.add_re, Complex.mul_re]
    simp [z]
  rw [he] at h2
  nlinarith [mul_nonneg ht.le (hp z hz.le)]

#print axioms upperTail.sign
end
end RefinedBMVShift
