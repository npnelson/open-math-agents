import Mathlib

/-! Finite incidence amplification, the exponent calculation, and the affine
cuspidal model used in the three-point carrier argument in CubicTrisecants.md. -/

namespace CubicTrisecants

section Translations

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sumset (X Y : Finset G) : Finset G := Finset.image₂ (· + ·) X Y

def incidences (S shifts : Finset (G × G)) (R : G × G → Prop) [DecidablePred R] :=
  (S ×ˢ shifts).filter fun q => R (q.1.1 - q.2.1, q.1.2 - q.2.2)

/-- Keep the shift in each incidence so that addition need not be injective
on the coordinates of the sumset. -/
theorem translated_grid_lower (X Y : Finset G) (R : G × G → Prop) [DecidablePred R] :
    ((X ×ˢ Y).filter R).card * (Y.card * X.card) ≤
      (incidences (sumset X Y ×ˢ sumset X Y) (Y ×ˢ X) R).card := by
  let lift : (G × G) × (G × G) → (G × G) × (G × G) :=
    fun q => ((q.1.1 + q.2.1, q.1.2 + q.2.2), q.2)
  rw [← Finset.card_product, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn lift
  · rintro ⟨⟨a, b⟩, ⟨y, x⟩⟩ h
    obtain ⟨hab, hshift⟩ := Finset.mem_product.mp h
    obtain ⟨hab, hr⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hy, hx⟩ := Finset.mem_product.mp hshift
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hshift⟩, ?_⟩
    · exact Finset.mem_image₂_of_mem ha hy
    · change b + x ∈ Finset.image₂ (· + ·) X Y
      rw [add_comm b x]
      exact Finset.mem_image₂_of_mem hx hb
    · simpa [lift] using hr
  · rintro ⟨⟨a, b⟩, ⟨y, x⟩⟩ _ ⟨⟨a', b'⟩, ⟨y', x'⟩⟩ _ h
    change ((a + y, b + x), (y, x)) = ((a' + y', b' + x'), (y', x')) at h
    obtain ⟨⟨h₁, h₂⟩, rfl, rfl⟩ := (by simpa only [Prod.mk.injEq] using h :
      (a + y = a' + y' ∧ b + x = b' + x') ∧ y = y' ∧ x = x')
    simp_all

/-- Each retained edge has an exterior pin. The relations may overlap. -/
theorem pinned_grid_lower {P : Type*} (pins : Finset P) (X Y : Finset G)
    (edges : Finset (G × G)) (R : P → G × G → Prop) [∀ p, DecidablePred (R p)]
    (rect : edges ⊆ X ×ˢ Y) (cover : ∀ e ∈ edges, ∃ p ∈ pins, R p e) :
    edges.card * (Y.card * X.card) ≤ ∑ p ∈ pins,
      (incidences (sumset X Y ×ˢ sumset X Y) (Y ×ˢ X) (R p)).card := by
  let fiber (p : P) := (X ×ˢ Y).filter (R p)
  have hsub : edges ⊆ pins.biUnion fiber := by
    intro e he
    obtain ⟨p, hp, hr⟩ := cover e he
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨rect he, hr⟩⟩
  have hcard : edges.card ≤ ∑ p ∈ pins, (fiber p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ (∑ p ∈ pins, (fiber p).card) * (Y.card * X.card) :=
      Nat.mul_le_mul_right _ hcard
    _ = _ := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun p _ => translated_grid_lower X Y (R p)

end Translations

/-- Write a = α^(1/3), x = n^(1/3) and clear all denominators in the
combined incidence estimate. This yields α^28 n uniformly bounded. -/
theorem density_exponent {a x C : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hx : 0 < x) (hC : 1 ≤ C)
    (h : a ^ 42 * x ^ 6 ≤ C * (a ^ 14 * x ^ 5 + x ^ 3)) :
    (a ^ 3) ^ 28 * x ^ 3 ≤ (2 * C) ^ 3 := by
  have hC₀ : 0 ≤ C := by linarith
  by_cases hdom : x ^ 3 ≤ a ^ 14 * x ^ 5
  · have hd : a ^ 28 * x ≤ 2 * C := by
      apply le_of_mul_le_mul_right (a := a ^ 14 * x ^ 5) _ (by positivity)
      calc
        (a ^ 28 * x) * (a ^ 14 * x ^ 5) = a ^ 42 * x ^ 6 := by ring
        _ ≤ C * (a ^ 14 * x ^ 5 + x ^ 3) := h
        _ ≤ (2 * C) * (a ^ 14 * x ^ 5) := by nlinarith [mul_nonneg hC₀ (sub_nonneg.mpr hdom)]
    calc
      (a ^ 3) ^ 28 * x ^ 3 = (a ^ 28 * x) ^ 3 := by ring
      _ ≤ (2 * C) ^ 3 := pow_le_pow_left₀ (by positivity) hd 3
  · have hd : a ^ 42 * x ^ 3 ≤ 2 * C := by
      apply le_of_mul_le_mul_right (a := x ^ 3) _ (by positivity)
      calc
        (a ^ 42 * x ^ 3) * x ^ 3 = a ^ 42 * x ^ 6 := by ring
        _ ≤ C * (a ^ 14 * x ^ 5 + x ^ 3) := h
        _ ≤ (2 * C) * x ^ 3 := by nlinarith [mul_nonneg hC₀ (sub_nonneg.mpr (le_of_not_ge hdom))]
    calc
      (a ^ 3) ^ 28 * x ^ 3 = a ^ 42 * (a ^ 42 * x ^ 3) := by ring
      _ ≤ 1 * (a ^ 42 * x ^ 3) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha₁) (by positivity)
      _ ≤ 2 * C := by simpa using hd
      _ ≤ (2 * C) ^ 3 := le_self_pow₀ (by linarith) (by decide)

/-- Combine the small sumset, retained rectangle, and summed incidence
estimates. The nonnegative variables l and t are the cube roots of the
sumset size and the number of shifts. K absorbs the input constants. -/
theorem sumset_incidence_sieve {a x l t K : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hx : 0 < x) (hl : 0 ≤ l)
    (ht : 0 < t) (hK : 1 ≤ K)
    (hsum : l * a^5 ≤ K*x) (hshifts : a^2*x^2 ≤ K*t)
    (hinc : a^6*x^3*t^3 ≤ K*(l^4*t^2 + l^6 + t^3)) :
    (a^3)^28 * x^3 ≤ (4*K^10)^3 := by
  have hK₀ : 0 ≤ K := by linarith
  have hsum' : l ≤ K*x/a^5 := (le_div_iff₀ (by positivity)).2 hsum
  have hinv : 1/t ≤ K/(a^2*x^2) := (div_le_div_iff₀ ht (by positivity)).2 (by simpa)
  have havg : a^6*x^3 ≤ K*(l^4*(1/t) + l^6*(1/t)^3 + 1) := by
    apply le_of_mul_le_mul_right (a := t^3) _ (by positivity)
    calc
      _ ≤ K*(l^4*t^2 + l^6 + t^3) := hinc
      _ = _ := by field_simp
  have hmajor : a^6*x^3 ≤ K*((K*x/a^5)^4*(K/(a^2*x^2)) +
      (K*x/a^5)^6*(K/(a^2*x^2))^3 + 1) := by
    apply havg.trans
    gcongr
  have hKpow : K^6 ≤ K^10 := pow_le_pow_right₀ hK (by decide)
  have hKpow' : K ≤ K^10 := le_self_pow₀ hK (by decide)
  have ha₀ : a^36 ≤ 1 := pow_le_one₀ ha.le ha₁
  have hclear : a^42*x^6 ≤ (2*K^10)*(a^14*x^5 + x^3) := by
    calc
      a^42*x^6 = (a^6*x^3)*(a^36*x^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmajor (by positivity : 0 ≤ a^36*x^3)
      _ = K^6*(a^14*x^5) + K^10*x^3 + K*(a^36*x^3) := by field_simp
      _ ≤ K^10*(a^14*x^5) + K^10*x^3 + K^10*(1*x^3) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ K^10) (by positivity : 0 ≤ a^14*x^5)]
  have hC : 1 ≤ 2*K^10 := by linarith [one_le_pow₀ hK (n := 10)]
  simpa only [show 2 * (2*K^10) = 4*K^10 by ring] using
    density_exponent ha ha₁ hx hC hclear

/-- Finite form of the analytic step. Put a³ = edge density and x³ = n.
The first two size bounds are supplied by graph BSG. The last hypothesis
is the planar incidence estimate for each pin, written with a cube root r
to avoid fractional exponents. All counts refer to the actual finite sets. -/
theorem finite_pin_sieve {G P : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (pins : Finset P) (edges : Finset (G × G))
    (R : P → G × G → Prop) [∀ p, DecidablePred (R p)]
    (rect : edges ⊆ X ×ˢ Y) (cover : ∀ e ∈ edges, ∃ p ∈ pins, R p e)
    {a x K : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hx : 0 < x) (hK : 1 ≤ K)
    (hsmall : ((sumset X Y).card : ℝ) * a^15 ≤ K*x^3)
    (hretain : a^6*x^6 ≤ K*(edges.card : ℝ)) (hpins : (pins.card : ℝ) ≤ x^3)
    (hinc : ∀ p ∈ pins, ∀ r : ℝ, 0 ≤ r →
      r^3 = ((sumset X Y).card : ℝ)^2 * (Y.card * X.card : ℕ) →
      ((incidences (sumset X Y ×ˢ sumset X Y) (Y ×ˢ X) (R p)).card : ℝ) ≤
        K*(r^2 + ((sumset X Y).card : ℝ)^2 + (Y.card * X.card : ℕ))) :
    (a^3)^28 * x^3 ≤ (4*(K^2)^10)^3 := by
  let L : ℝ := (sumset X Y).card
  let T : ℝ := (Y.card * X.card : ℕ)
  let l := L ^ ((3 : ℝ)⁻¹)
  let t := T ^ ((3 : ℝ)⁻¹)
  have hK₀ : 0 ≤ K := by linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have heT : (edges.card : ℝ) ≤ T := by
    have h := Finset.card_le_card rect
    rw [Finset.card_product, Nat.mul_comm] at h
    dsimp only [T]
    exact_mod_cast h
  have hTpos : 0 < T := by nlinarith [mul_le_mul_of_nonneg_left heT hK₀,
    (by positivity : 0 < a^6*x^6)]
  have hl : 0 ≤ l := Real.rpow_nonneg hL _
  have ht : 0 < t := Real.rpow_pos_of_pos hTpos _
  have hl3 : l^3 = L := Real.rpow_inv_natCast_pow hL (by decide : 3 ≠ 0)
  have ht3 : t^3 = T := Real.rpow_inv_natCast_pow hT (by decide : 3 ≠ 0)
  have hK₂ : 1 ≤ K^2 := one_le_pow₀ hK
  have hK₆ : K ≤ (K^2)^3 := le_self_pow₀ hK₂ (by decide) |>.trans' (le_self_pow₀ hK (by decide))
  apply sumset_incidence_sieve ha ha₁ hx hl ht hK₂
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by decide)).mp
    calc
      (l*a^5)^3 = L*a^15 := by rw [← hl3]; ring
      _ ≤ K*x^3 := hsmall
      _ ≤ (K^2)^3*x^3 := by gcongr
      _ = _ := by ring
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by decide)).mp
    calc
      (a^2*x^2)^3 = a^6*x^6 := by ring
      _ ≤ K*(edges.card : ℝ) := hretain
      _ ≤ (K^2)^3*T := by gcongr
      _ = _ := by rw [← ht3]; ring
  · let I := fun p => (incidences (sumset X Y ×ˢ sumset X Y) (Y ×ˢ X) (R p)).card
    have hsum : (edges.card : ℝ)*T ≤ ∑ p ∈ pins, (I p : ℝ) := by
      dsimp only [T, I]
      exact_mod_cast pinned_grid_lower pins X Y edges R rect cover
    have hbound (p) (hp : p ∈ pins) : (I p : ℝ) ≤ K*(l^4*t^2+l^6+t^3) := by
      have hr : (l^2*t)^3 = L^2*T := by rw [← hl3, ← ht3]; ring
      have h := hinc p hp (l^2*t) (by positivity) hr
      change (I p : ℝ) ≤ K*((l^2*t)^2 + L^2 + T) at h
      rw [← hl3, ← ht3] at h
      convert h using 1
      ring
    have htotal : (edges.card : ℝ)*T ≤ x^3 * (K*(l^4*t^2+l^6+t^3)) := by
      calc
        _ ≤ ∑ p ∈ pins, (I p : ℝ) := hsum
        _ ≤ ∑ _p ∈ pins, K*(l^4*t^2+l^6+t^3) := Finset.sum_le_sum hbound
        _ = (pins.card : ℝ) * (K*(l^4*t^2+l^6+t^3)) := by simp
        _ ≤ _ := by gcongr
    apply le_of_mul_le_mul_right (a := x^3) _ (by positivity)
    calc
      a^6*x^3*t^3*x^3 = (a^6*x^6)*T := by rw [← ht3]; ring
      _ ≤ (K*(edges.card : ℝ))*T := by gcongr
      _ = K*((edges.card : ℝ)*T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htotal hK₀
      _ = _ := by ring

section Cusp

variable {K : Type*} [Field K]

def pinPolynomial (u v a b : K) := (a-u)*(b-u)*(a+b+u) - (u^3-v)

theorem chord_factor (u v a b : K) :
    (b-a)*(v-a^3) - (b^3-a^3)*(u-a) = (b-a)*pinPolynomial u v a b := by
  unfold pinPolynomial
  ring

theorem third_intersection (a b z : K) :
    z^3 - ((a^2+a*b+b^2)*z-a*b*(a+b)) = (z-a)*(z-b)*(z+a+b) := by ring

/-- Any nonconstant affine line crosses a = u or b = u. For an off-cubic
pin the polynomial is a nonzero constant on both. -/
theorem no_affine_line {u v a b s t : K} (off : v ≠ u^3)
    (h : ∀ w, pinPolynomial u v (a+w*s) (b+w*t) = 0) :
    s = 0 ∧ t = 0 := by
  constructor
  · by_contra hs
    have he : a + (u-a)/s*s = u := by field_simp; ring
    have hz := h ((u-a)/s)
    simp only [he, pinPolynomial, sub_self, zero_mul, zero_sub, neg_eq_zero,
      sub_eq_zero] at hz
    exact off hz.symm
  · by_contra ht
    have he : b + (u-b)/t*t = u := by field_simp; ring
    have hz := h ((u-b)/t)
    simp only [he, pinPolynomial, sub_self, mul_zero, zero_mul, zero_sub, neg_eq_zero,
      sub_eq_zero] at hz
    exact off hz.symm

theorem translation_rigidity [CharZero K] {u v s t : K}
    (h : ∀ a b, pinPolynomial u v (a+s) (b+t) = pinPolynomial u v a b) :
    s = 0 ∧ t = 0 := by
  unfold pinPolynomial at h
  constructor
  · linear_combination (h 0 1 + h 0 (-1) - 2 * h 0 0) / 2
  · linear_combination (h 1 0 + h (-1) 0 - 2 * h 0 0) / 2

end Cusp
end CubicTrisecants
