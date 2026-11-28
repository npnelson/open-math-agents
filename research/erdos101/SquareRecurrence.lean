import Mathlib

/-! Character sums and finite-product recurrence for the quadratic-fibre obstruction. -/

open scoped BigOperators

namespace SquareRecurrence

section Fourier
variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype W]

/-- Orthogonality extracts the total weight of the words at one frequency. -/
theorem extract_coeff (freq : W → G) (wt : W → ℂ) (k : G) :
    (∑ χ : AddChar G ℂ, (∑ w, wt w * χ (freq w)) * χ (-k)) =
      (Fintype.card G : ℂ) * (∑ w, if freq w = k then wt w else 0) := by
  simp_rw [Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  by_cases h : freq w = k
  · simp [h, mul_comm]
  · simp [h, ← sub_eq_add_neg, sub_ne_zero.mpr h]

/-- A pointwise nonnegative character polynomial has no coefficient
larger in modulus than its constant coefficient, including after collisions. -/
theorem coeff_norm_le (freq : W → G) (wt : W → ℂ) (P : AddChar G ℂ → ℝ)
    (nonneg : ∀ χ, 0 ≤ P χ) (expands : ∀ χ, (P χ : ℂ) = ∑ w, wt w * χ (freq w)) (k : G) :
    ‖∑ w, if freq w = k then wt w else 0‖ ≤ ‖∑ w, if freq w = 0 then wt w else 0‖ := by
  have extract (j : G) := extract_coeff freq wt j
  simp_rw [← expands] at extract
  have zero := extract 0
  simp only [neg_zero, AddChar.map_zero_eq_one, mul_one] at zero
  have mass : ‖∑ χ, (P χ : ℂ)‖ = ∑ χ, P χ := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun χ _ => nonneg χ)]
  have bound : ‖∑ χ, (P χ : ℂ) * χ (-k)‖ ≤ ‖∑ χ, (P χ : ℂ)‖ := by
    calc
      _ ≤ ∑ χ, ‖(P χ : ℂ) * χ (-k)‖ := norm_sum_le _ _
      _ = _ := by simp [mass, AddChar.norm_apply, abs_of_nonneg, nonneg]
  rw [extract k, zero, norm_mul, norm_mul] at bound
  exact le_of_mul_le_mul_left bound (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Finite return criterion. Expansion weights can be signed or complex. -/
theorem nontrivial_return (freq : W → G) (wt : W → ℂ) (base : W) (P : AddChar G ℂ → ℝ)
    (hf : freq base = 0) (normalized : ∑ w, wt w = 1)
    (nonneg : ∀ χ, 0 ≤ P χ) (expands : ∀ χ, (P χ : ℂ) = ∑ w, wt w * χ (freq w))
    (budget : ((Finset.univ.image freq).card : ℝ) * ‖wt base‖ < 1) :
    ∃ w, w ≠ base ∧ freq w = 0 := by
  classical
  by_contra! unique
  let c := fun k => ∑ w, if freq w = k then wt w else 0
  have c0 : c 0 = wt base := by
    unfold c
    rw [Finset.sum_eq_single base]
    · simp [hf]
    · intro w _ ne
      simp [unique w ne]
    · simp
  have total : ∑ k ∈ Finset.univ.image freq, c k = 1 := by
    unfold c
    rw [Finset.sum_comm]
    simpa using normalized
  have hle (k : G) : ‖c k‖ ≤ ‖wt base‖ := c0 ▸ coeff_norm_le freq wt P nonneg expands k
  have bound : ‖(1 : ℂ)‖ ≤ ((Finset.univ.image freq).card : ℝ) * ‖wt base‖ := calc
    _ = ‖∑ k ∈ Finset.univ.image freq, c k‖ := congrArg _ total.symm
    _ ≤ ∑ k ∈ Finset.univ.image freq, ‖c k‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.univ.image freq, ‖wt base‖ := Finset.sum_le_sum fun k _ => hle k
    _ = _ := by simp
  exact (not_lt_of_ge (by simpa using bound)) budget

end Fourier

/-- A normalized nonnegative polynomial in the characters of each direction
forces a nonzero word returning to frequency zero. For the square witness
the nonzero steps are the signed squares in its frequency support. -/
theorem product_return {G I S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Fintype S] (base : S) (v : I → G) (digit : S → ℤ)
    (coef : S → ℂ) (zeroDigit : digit base = 0) (unitMass : ∑ d, coef d = 1)
    (witness : ∀ (χ : AddChar G ℂ) i, ∃ x : ℝ, 0 ≤ x ∧
      (x : ℂ) = ∑ d, coef d * χ (digit d • v i))
    (budget : ((Finset.univ.image (fun a : I → S => ∑ i, digit (a i) • v i)).card : ℝ) *
      ‖coef base‖ ^ Fintype.card I < 1) :
    ∃ a : I → S, a ≠ (fun _ => base) ∧ ∑ i, digit (a i) • v i = 0 := by
  classical
  choose val pos eval using witness
  have char_sum (χ : AddChar G ℂ) (f : I → G) (s : Finset I) :
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]
  apply nontrivial_return (fun a : I → S => ∑ i, digit (a i) • v i)
    (fun a => ∏ i, coef (a i)) (fun _ => base) (fun χ => ∏ i, val χ i)
  · simp [zeroDigit]
  · rw [← Fintype.prod_sum]
    simp [unitMass]
  · exact fun χ => Finset.prod_nonneg fun i _ => pos χ i
  · intro χ
    rw [Complex.ofReal_prod]
    simp_rw [eval, Fintype.prod_sum, Finset.prod_mul_distrib, char_sum]
  · simpa [norm_pow] using budget

section Geometry
variable {E M I : Type*} [AddCommGroup E] [AddCommGroup M] [Fintype I]

/-- Simultaneous orthogonality turns the form on a weighted sum into a
diagonal form. The target can have torsion. -/
theorem diagonal_restriction (B : E →ₗ[ℤ] E →ₗ[ℤ] M) (e : I → E)
    (orth : ∀ i j, i ≠ j → B (e i) (e j) = 0) (a b : I → ℤ) :
    B (∑ i, a i • e i) (∑ j, b j • e j) = ∑ i, (a i*b i) • B (e i) (e i) := by
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a i) (b i)]
  apply Finset.sum_eq_single i
  · intro j _ hji
    simp [orth j i hji]
  · simp

/-- Split signed squares into disjoint positive and negative parts. -/
theorem equal_frame_pair (B : E →ₗ[ℤ] E →ₗ[ℤ] M) (e : I → E)
    (orth : ∀ i j, i ≠ j → B (e i) (e j) = 0) (a b : I → ℤ)
    (disjoint : ∀ i, a i * b i = 0)
    (relation : ∑ i, (a i*a i-b i*b i) • B (e i) (e i) = 0) :
    let u := ∑ i, a i • e i
    let v := ∑ i, b i • e i
    B u v = 0 ∧ B u u = B v v := by
  dsimp only
  simp only [diagonal_restriction B e orth, disjoint, zero_smul, Finset.sum_const_zero, true_and]
  simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using relation

/-- For a quadratic with values in any abelian group, equality of both
polar tags recovers the prescribed level throughout the parameter circle. -/
theorem torsion_rotation (B : E →ₗ[ℤ] E →ₗ[ℤ] M) (L : E →ₗ[ℤ] M)
    (sym : ∀ x y, B x y = B y x) (c u v : E) (p q r : ℤ)
    (radial : (2 : ℤ) • B c u + L u = 0)
    (transverse : (2 : ℤ) • B c v + L v = 0)
    (orth : B u v = 0) (same : B u u = B v v) (radius : p^2+q^2=r^2) :
    let x := c + p • u + q • v
    B x x + L x = B (c+r • u) (c+r • u) + L (c+r • u) := by
  have expand (a b : ℤ) :
      let y := c + a • u + b • v
      B y y + L y = B c c + L c + (a^2+b^2) • B u u := by
    dsimp only
    have lu := eq_neg_of_add_eq_zero_right radial
    have lv := eq_neg_of_add_eq_zero_right transverse
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    rw [sym u c, sym v c, sym v u, orth, ← same, lu, lv]
    module
  dsimp only
  rw [expand, radius]
  simpa using (expand r 0).symm

/-- The extra radial tag replaces division by the diameter in a target
with torsion. The midpoint is z + r(x+y) and the radial direction is x-y. -/
theorem radial_tag (B : E →ₗ[ℤ] E →ₗ[ℤ] M) (L : E →ₗ[ℤ] M)
    (sym : ∀ x y, B x y = B y x) (z x y : E) (r : ℤ)
    (sameTag : (2 : ℤ) • B z x + L x + (2*r) • B x x =
      (2 : ℤ) • B z y + L y + (2*r) • B y y) :
    (2 : ℤ) • B (z + r • (x+y)) (x-y) + L (x-y) = 0 := by
  have expand : (2 : ℤ) • B (z + r • (x+y)) (x-y) + L (x-y) =
      ((2 : ℤ) • B z x + L x + (2*r) • B x x) -
      ((2 : ℤ) • B z y + L y + (2*r) • B y y) := by
    simp only [map_sub, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [sym y x]
    module
  rw [expand, sameTag, sub_self]

/-- Polarization at an integer center controls the attainable pure
quadratic values of all *even* short arguments, also in a torsion target. -/
theorem centered_second_difference (B : E →ₗ[ℤ] E →ₗ[ℤ] M) (L : E →ₗ[ℤ] M)
    (c : M) (b w : E) :
    let F := fun x => B x x + L x + c
    B ((2:ℤ) • w) ((2:ℤ) • w) =
      (2:ℤ) • (F (b+w) + F (b-w) - (2:ℤ) • F b) := by
  dsimp only
  simp only [map_add, map_sub, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  module

end Geometry

/-- Four independent translates of a mask preserve whole designated edges.
For a fixed edge the four translations determine the four mask points. -/
theorem four_translates {E A T : Type*} [Fintype E] [Fintype A] [Fintype T]
    [DecidableEq T] (tag : E → (Fin 4 → A) → (Fin 4 → T))
    (recover : ∀ e, Function.Injective (tag e)) (k : ℕ)
    (budget : Fintype.card T^4 * k < Fintype.card E * Fintype.card A^4) :
    ∃ shifts : Fin 4 → T, ∃ kept : Finset E, k < kept.card ∧
      ∀ e ∈ kept, ∃ a, tag e a = shifts := by
  classical
  let assignment := fun p : E × (Fin 4 → A) => tag p.1 p.2
  obtain ⟨s, hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card assignment
    (n := k) (by simpa [Fintype.card_fun] using budget)
  let fiber := Finset.univ.filter fun p => assignment p = s
  have inj : Set.InjOn Prod.fst (↑fiber : Set (E × (Fin 4 → A))) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy heq
    change x = y at heq
    subst y
    have ha := (Finset.mem_filter.mp hx).2
    have hb := (Finset.mem_filter.mp hy).2
    exact Prod.ext rfl (recover x (ha.trans hb.symm))
  refine ⟨s, fiber.image Prod.fst, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn inj]
  · intro e he
    obtain ⟨⟨e',a⟩, hp, rfl⟩ := Finset.mem_image.mp he
    exact ⟨a, (Finset.mem_filter.mp hp).2⟩

end SquareRecurrence
