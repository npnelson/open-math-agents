import Mathlib

/-! The finite collision and prescribed-level circle argument in QuadraticFibres.md. -/

namespace QuadraticFibres

/-- Distinct encoded point/shift pairs with the same origin and auxiliary
measurements have different shifts if the origin and shift recover the point. -/
theorem shift_collision {P A Z C : Type*} [DecidableEq P] [DecidableEq A]
    [DecidableEq Z] [DecidableEq C] (points : Finset P) (shifts : Finset A)
    (origins : Finset Z) (colors : Finset C) (origin : P → A → Z) (color : Z → A → C)
    (recover : ∀ x y a, origin x a = origin y a → x = y)
    (fits : ∀ x ∈ points, ∀ a ∈ shifts, origin x a ∈ origins ∧ color (origin x a) a ∈ colors)
    (many : origins.card * colors.card < points.card * shifts.card) :
    ∃ x ∈ points, ∃ y ∈ points, ∃ a ∈ shifts, ∃ b ∈ shifts, a ≠ b ∧
      origin x a = origin y b ∧ color (origin x a) a = color (origin x a) b := by
  let tag := fun p : P × A => (origin p.1 p.2, color (origin p.1 p.2) p.2)
  have small : (origins ×ˢ colors).card < (points ×ˢ shifts).card := by
    simpa only [Finset.card_product] using many
  have maps : Set.MapsTo tag (↑(points ×ˢ shifts) : Set (P × A))
      (↑(origins ×ˢ colors) : Set (Z × C)) := by
    intro p hp
    obtain ⟨hx, ha⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr (fits _ hx _ ha)
  obtain ⟨⟨x,a⟩, hx, ⟨y,b⟩, hy, different, equal⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to small maps
  obtain ⟨hx, ha⟩ := Finset.mem_product.mp hx
  obtain ⟨hy, hb⟩ := Finset.mem_product.mp hy
  have oz : origin x a = origin y b := congrArg Prod.fst equal
  have col : color (origin x a) a = color (origin y b) b := congrArg Prod.snd equal
  refine ⟨x, hx, y, hy, a, ha, b, hb, ?_, oz, oz ▸ col⟩
  intro h
  subst b
  exact different (Prod.ext (recover x y a oz) rfl)

section Geometry
variable {E A : Type*} [AddCommGroup E] [AddCommGroup A]

/-- Restriction of an affine quadratic polynomial to its parameter plane. -/
theorem plane_expansion (B : E →ₗ[ℤ] E →ₗ[ℤ] ℤ) (L : E →ₗ[ℤ] ℤ)
    (sym : ∀ x y, B x y = B y x) (c u v : E) (a b : ℤ) :
    let x := c + a • u + b • v
    B x x + L x = B c c + L c + a*(2*B c u + L u) + b*(2*B c v + L v) +
      a^2*B u u + 2*a*b*B u v + b^2*B v v := by
  dsimp only
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
  rw [sym u c, sym v c, sym v u]
  norm_cast
  ring

/-- Two opposite endpoints at the prescribed level, plus one transverse
polar condition, put the entire integer parameter circle at that level. -/
theorem rotate_at_level (B : E →ₗ[ℤ] E →ₗ[ℤ] ℤ) (L : E →ₗ[ℤ] ℤ)
    (sym : ∀ x y, B x y = B y x) (c u v : E) (r a b level : ℤ)
    (hr : r ≠ 0) (orth : B u v = 0) (same : B u u = B v v)
    (transverse : 2*B c v + L v = 0)
    (plus : B (c + r • u) (c + r • u) + L (c + r • u) = level)
    (minus : B (c + (-r) • u) (c + (-r) • u) + L (c + (-r) • u) = level)
    (radius : a^2+b^2 = r^2) :
    let x := c + a • u + b • v
    B x x + L x = level := by
  have atPlus := plane_expansion B L sym c u v r 0
  have atMinus := plane_expansion B L sym c u v (-r) 0
  simp only [zero_smul, add_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at atPlus atMinus
  rw [plus] at atPlus
  rw [minus] at atMinus
  have hp₂ : 2*(r*(2*B c u + L u)) = 0 := by linear_combination atMinus-atPlus
  have hp := (mul_eq_zero.mp hp₂).resolve_left (by decide)
  have radial := (mul_eq_zero.mp hp).resolve_left hr
  dsimp only
  rw [plane_expansion B L sym c u v a b, orth, ← same, radial, transverse]
  rw [radial] at atPlus
  linear_combination -atPlus + (B u u)*radius

/-- The auxiliary collision imposes the transverse polar condition for each
form. The translation term survives, even with an orthogonal pair of frames. -/
theorem transverse_of_color (B : E →ₗ[ℤ] E →ₗ[ℤ] ℤ) (L : E →ₗ[ℤ] ℤ)
    (U V : A →ₗ[ℤ] E) (mixed : ∀ a b, B (U a) (V b) = 0) (z : E) (a b : A) (r : ℤ)
    (col : 2*B z (V a)+L (V a) = 2*B z (V b)+L (V b)) :
    2*B (z + r • U (a+b)) (V (a-b)) + L (V (a-b)) = 0 := by
  rw [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, mixed, smul_zero, add_zero]
  simp only [map_sub]
  linear_combination col

/-- The finite, prescribed-fibre conclusion from the box count and a pair
of integral frames. The affine constant is absorbed into the level. -/
theorem prescribed_fibre_circle {I : Type*} [DecidableEq E] [DecidableEq A]
    [DecidableEq (I → ℤ)] (points : Finset E) (shifts : Finset A)
    (origins : Finset E) (colors : Finset (I → ℤ))
    (B : I → E →ₗ[ℤ] E →ₗ[ℤ] ℤ) (L : I → E →ₗ[ℤ] ℤ)
    (sym : ∀ i x y, B i x y = B i y x) (levels : I → ℤ)
    (on_level : ∀ x ∈ points, ∀ i, B i x x + L i x = levels i)
    (U V : A →ₗ[ℤ] E) (mixed : ∀ i a b, B i (U a) (V b) = 0)
    (same : ∀ i a, B i (U a) (U a) = B i (V a) (V a))
    (r : ℤ) (hr : r ≠ 0)
    (fits : ∀ x ∈ points, ∀ a ∈ shifts, let z := x - (2*r) • U a
      z ∈ origins ∧ (fun i => 2*B i z (V a) + L i (V a)) ∈ colors)
    (many : origins.card * colors.card < points.card * shifts.card) :
    ∃ c : E, ∃ d : A, d ≠ 0 ∧ c + r • U d ∈ points ∧ c + (-r) • U d ∈ points ∧
      ∀ p q : ℤ, p^2+q^2 = r^2 → ∀ i, let x := c + p • U d + q • V d
        B i x x + L i x = levels i := by
  let origin := fun (x : E) (a : A) => x - (2*r) • U a
  let color := fun (z : E) (a : A) i => 2*B i z (V a) + L i (V a)
  obtain ⟨x, hx, y, hy, a, _, b, _, hab, hz, hc⟩ :=
    shift_collision points shifts origins colors origin color
      (fun _ _ _ h => sub_left_inj.mp h) fits many
  let z := origin x a
  let c := z + r • U (a+b)
  have ends (l k : A) : z + r • U (l+k) + r • U (l-k) = z + (2*r) • U l := by
    simp [map_add, map_sub, smul_add, smul_sub, two_mul, add_smul]
    abel
  have xp : c + r • U (a-b) = x := (ends a b).trans (sub_add_cancel _ _)
  have yp : c + (-r) • U (a-b) = y := by
    have flip : (-r) • U (a-b) = r • U (b-a) := by
      rw [← neg_sub a b, map_neg, smul_neg, neg_smul]
    change z + r • U (a+b) + (-r) • U (a-b) = y
    rw [flip, add_comm a b, ends]
    change origin x a + (2*r) • U b = y
    rw [hz]
    exact sub_add_cancel _ _
  refine ⟨c, a-b, sub_ne_zero.mpr hab, xp ▸ hx, yp ▸ hy, ?_⟩
  intro p q hpq i
  apply rotate_at_level (B i) (L i) (sym i) c (U (a-b)) (V (a-b)) r p q (levels i)
    hr (mixed i _ _) (same i _) _ _ _ hpq
  · exact transverse_of_color (B i) (L i) U V (mixed i) z a b r (congrFun hc i)
  · rw [xp]
    exact on_level x hx i
  · rw [yp]
    exact on_level y hy i

end Geometry

/-- Distinct integer parameters give distinct points for the Euclidean
form. No primitivity assumption on the two frame vectors is needed. -/
theorem injective_parameters {E : Type*} [AddCommGroup E]
    (B : E →ₗ[ℤ] E →ₗ[ℤ] ℤ) (c u v : E) (hu : B u u ≠ 0) (hv : B v v ≠ 0)
    (huv : B u v = 0) (hvu : B v u = 0) :
    Function.Injective (fun p : ℤ × ℤ => c + p.1 • u + p.2 • v) := by
  intro p q equal
  have h₁ := congrArg (fun x => B u x) equal
  have h₂ := congrArg (fun x => B v x) equal
  dsimp at h₁ h₂
  simp only [map_add, map_zsmul, zsmul_eq_mul, Int.cast_id, huv, hvu, mul_zero,
    add_zero, add_right_inj] at h₁ h₂
  apply Prod.ext
  · exact mul_right_cancel₀ hu h₁
  · exact mul_right_cancel₀ hv h₂

/-- A Gaussian null vector for a complexified real symmetric bilinear form
yields the equal norms and orthogonality used to construct the frame. -/
theorem complex_null_plane {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (u v : E) (a b d : ℝ)
    (hu : B u u = a) (hv : B v v = b) (huv : B u v = d) (hvu : B v u = d)
    (null : B (u + Complex.I • v) (u + Complex.I • v) = 0) :
    a = b ∧ d = 0 := by
  simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, hv, huv, hvu] at null
  have re := congrArg Complex.re null
  have im := congrArg Complex.im null
  simp [Complex.mul_re, Complex.mul_im] at re im
  constructor <;> linarith

/-- Scalar restriction of a random diagonal form to a fixed two-plane
imposes at least one nontrivial linear equation on the diagonal weights. -/
theorem nontrivial_weight_constraint {I : Type*} (p q : I → ℚ) (a b d : ℚ)
    (ha : a ≠ 0) (independent : ¬∃ k : ℚ, ∀ i, q i = k*p i) :
    ∃ i, a*p i*q i-b*(p i)^2 ≠ 0 ∨ a*(q i)^2-d*(p i)^2 ≠ 0 := by
  classical
  by_contra! h
  apply independent
  refine ⟨b/a, fun i => ?_⟩
  by_cases hp : p i = 0
  · have ht := (h i).2
    simp only [hp, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at ht
    have hq := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left ha)
    simp [hq, hp]
  · have hpq : p i * (a*q i - b*p i) = 0 := by linear_combination (h i).1
    have hrel := (mul_eq_zero.mp hpq).resolve_left hp
    field_simp
    linear_combination hrel

end QuadraticFibres
