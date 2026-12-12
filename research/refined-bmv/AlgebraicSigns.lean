import SpectralTail

/-! Positivity of all interval Bernstein weights from an algebraic root
family with a real Laurent expansion at infinity. No measure is assumed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

variable {l R : ℝ} {q : ℕ → ℝ} {G : ℂ[X]}

structure SpectralFamily (r : ℂ → Fin d → ℂ) (l R : ℝ) : Prop where
  vieta : VietaFamily r
  bounded : tupleBound r
  offReal : ∀ z : ℂ, 0 < z.im → ∀ i, (r z i).im ≠ 0
  outside : ∀ z : ℂ, z.im = 0 → z.re ∉ Icc l R → ∀ i, (r z i).im = 0

def realAxis (H : ℂ[X]) := ∀ z : ℂ, z.im = 0 → (H.eval z).im = 0

def tailMoments (r : ℂ → Fin d → ℂ) (G : ℂ[X]) (q : ℕ → ℝ) :=
  ∀ k, ∃ H : ℂ[X], realAxis H ∧ upperTail (weighted r (X^k * G) H) (q k)

def stepQ (u v : ℝ) (q : ℕ → ℝ) (j : ℕ) := u*q (j+1)+v*q j

theorem tailMoments.mul (h : tailMoments r G q) (u v : ℝ) (n : ℕ) :
    tailMoments r ((C (u:ℂ)*X+C (v:ℂ))^n*G) ((stepQ u v)^[n] q) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro k
    obtain ⟨A,ha,ea⟩ := ih (k+1)
    obtain ⟨B,hb,eb⟩ := ih k
    refine ⟨C (u:ℂ)*A+C (v:ℂ)*B, ?_, ?_⟩
    · intro z hz
      simp [ha z hz,hb z hz]
    · rw [Function.iterate_succ_apply', stepQ]
      convert ea.linear eb u v using 1
      funext z
      simp only [weighted, eval_mul, eval_add, eval_C, eval_X, eval_pow]
      ring

theorem weighted_sign (hs : SpectralFamily r l R) (h : tailMoments r G q)
    (hg : realAxis G) (hn : ∀ z : ℂ, 0 < z.im → G.eval z ≠ 0)
    (hp : ∀ z : ℂ, z.im = 0 → z.re ∈ Icc l R → 0 ≤ (G.eval z).re) : 0 ≤ q 0 := by
  obtain ⟨H,hH,hq⟩ := h 0
  rw [pow_zero, one_mul] at hq
  have h0 (z : ℂ) (hz : z.im = 0) : 0 ≤ (weighted r G H z).im := by
    apply weighted_real (hg z hz) (hH z hz)
    by_cases he : z.re ∈ Icc l R
    · exact Or.inl (hp z hz he)
    · exact Or.inr (hs.outside z hz he)
  exact hq.sign (algebraic_minimum (fun z hz =>
    weighted_sheet hs.vieta hs.bounded (hs.offReal z hz) (hn z hz) H)
    (weighted_cont hs.vieta hs.bounded hs.offReal hg H) h0 (hq.vanish h0))

def signQ (l R : ℝ) (q : ℕ → ℝ) (γ δ : ℕ) :=
  (stepQ 1 (-l))^[γ] ((stepQ (-1) R)^[δ] q) 0

theorem spectral_sign (hs : SpectralFamily r l R) (h : tailMoments r 1 q) (γ δ : ℕ) :
    0 ≤ signQ l R q γ δ := by
  have he := (h.mul (-1) R δ).mul 1 (-l) γ
  have hh : (C (((1:ℝ):ℂ))*X+C ((-l:ℝ):ℂ))^γ *
      ((C (((-1:ℝ):ℂ))*X+C (R:ℂ))^δ * 1) = (X-C (l:ℂ))^γ*(C (R:ℂ)-X)^δ := by
    simp [sub_eq_add_neg, add_comm]
  rw [hh] at he
  apply weighted_sign hs he
  · intro z hz
    have e : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hz]
    rw [e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro z hz
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have he (x : ℝ) : z ≠ (x:ℂ) := by intro e; rw [e, Complex.ofReal_im] at hz; exact lt_irrefl _ hz
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (he l)))
      (pow_ne_zero _ (sub_ne_zero.mpr (he R).symm))
  · intro z hz hx
    have e : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hz]
    rw [e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1) _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

#print axioms spectral_sign
end
end RefinedBMVShift
