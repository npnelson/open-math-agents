import Mathlib

/-! The additive counting identities for the four-layer construction. -/

open scoped Pointwise
open Finset

namespace SmallDoubling

/-- Every two-coordinate determinant of short differences has bounded height. -/
theorem minor_height (m x y u v : ℤ) (hx : |x| ≤ m) (hy : |y| ≤ m)
    (hu : |u| ≤ m) (hv : |v| ≤ m) : |x*v-y*u| ≤ 2*m^2 := by
  have hm := (abs_nonneg x).trans hx
  calc
    _ ≤ |x*v| + |y*u| := abs_sub _ _
    _ ≤ m*m + m*m := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hx hv (abs_nonneg _) hm)
        (mul_le_mul hy hu (abs_nonneg _) hm)
    _ = _ := by ring

/-- The same two cofactors recover both coordinates of the parameter point. -/
theorem plane_cofactors (u v w t dx dy : ℤ) :
    (u*t-v*w)*dx = (dx*t-dy*w)*u + (u*dy-v*dx)*w ∧
    (u*t-v*w)*dy = (dx*t-dy*w)*v + (u*dy-v*dx)*t := by
  constructor <;> ring

/-- A dependence of the rounded scalar labels forces a near return of the
unrounded labels. Four coefficients of height B lose at most 4B. -/
theorem rounding_return (scale B : ℝ) (c : Fin 4 → ℤ) (x : Fin 4 → ℝ)
    (height : ∀ i, |(c i : ℝ)| ≤ B)
    (relation : ∑ i, c i * ⌊scale * x i⌋ = 0) :
    |scale * ∑ i, (c i : ℝ) * x i| ≤ 4 * B := by
  have zero : ∑ i, (c i : ℝ) * (⌊scale * x i⌋ : ℤ) = 0 := by exact_mod_cast relation
  calc
    _ = |∑ i, (c i : ℝ) * (scale * x i - (⌊scale * x i⌋ : ℤ))| := by
      congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib, zero, sub_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, |(c i : ℝ) * (scale * x i - (⌊scale * x i⌋ : ℤ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [Int.lt_floor_add_one (scale * x i)])).trans (height i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Cofactors of a two-coordinate projection supply the same affine relation
in any real target once the small integer dependence has been preserved. -/
theorem affine_shadow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c x : V) (u v w t dx dy : ℤ)
    (disc : u*t - v*w ≠ 0)
    (relation : ((u*t-v*w : ℤ) : ℝ) • (x-a) =
      ((dx*t-dy*w : ℤ) : ℝ) • (b-a) + ((u*dy-v*dx : ℤ) : ℝ) • (c-a)) :
    x = a + (((dx*t-dy*w : ℤ) : ℝ) / ((u*t-v*w : ℤ) : ℝ)) • (b-a) +
      (((u*dy-v*dx : ℤ) : ℝ) / ((u*t-v*w : ℤ) : ℝ)) • (c-a) := by
  have dn : ((u*t-v*w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast disc
  have h := congrArg (fun y : V => (((u*t-v*w : ℤ) : ℝ)⁻¹) • y) relation
  simp only [smul_add, smul_smul, inv_mul_cancel₀ dn, one_smul] at h
  simp only [div_eq_inv_mul]
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

/-- On the difference lattice of a tag plane, an injective coordinate pair
and reflection of short relations force the original labels to be affine in
those same two coordinates. All differences are taken from a single base. -/
theorem labels_on_plane {I D V : Type*} [AddCommGroup D] [AddCommGroup V] [Module ℝ V]
    (coord : D →ₗ[ℤ] ℤ × ℤ) (faithful : Function.Injective coord)
    (tag : I → D) (label : I → V) (i j : I) (m : ℤ)
    (size : ∀ k, |(coord (tag k)).1| ≤ m ∧ |(coord (tag k)).2| ≤ m)
    (reflects : ∀ k (a b c : ℤ), |a| ≤ 2*m^2 → |b| ≤ 2*m^2 → |c| ≤ 2*m^2 →
      |b+c-a| ≤ 8*m^2 → a • tag k = b • tag i + c • tag j →
      (a : ℝ) • label k = (b : ℝ) • label i + (c : ℝ) • label j) :
    let p := fun k => coord (tag k)
    let det := fun (x y : ℤ × ℤ) => x.1*y.2-x.2*y.1
    det (p i) (p j) ≠ 0 →
    ∀ k, label k =
      ((det (p k) (p j) : ℝ) / (det (p i) (p j) : ℝ)) • label i +
      ((det (p i) (p k) : ℝ) / (det (p i) (p j) : ℝ)) • label j := by
  intro p det dn k
  let a := det (p i) (p j)
  let b := det (p k) (p j)
  let c := det (p i) (p k)
  have bound (u v : I) : |det (p u) (p v)| ≤ 2*m^2 :=
    minor_height m _ _ _ _ (size u).1 (size u).2 (size v).1 (size v).2
  have fourth : |b+c-a| ≤ 8*m^2 := calc
    _ ≤ (|b|+|c|)+|a| := (abs_sub _ _).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 8*m^2 := by linarith [bound k j, bound i k, bound i j, sq_nonneg m]
  have source : a • tag k = b • tag i + c • tag j := by
    apply faithful
    rw [map_add, map_smul, map_smul, map_smul]
    exact Prod.ext (plane_cofactors (p i).1 (p i).2 (p j).1 (p j).2 (p k).1 (p k).2).1
      (plane_cofactors (p i).1 (p i).2 (p j).1 (p j).2 (p k).1 (p k).2).2
  have h := reflects k a b c (bound i j) (bound k j) (bound i k) fourth source
  simpa only [sub_zero, zero_add] using affine_shadow (0 : V) (label i) (label j) (label k)
    (p i).1 (p i).2 (p j).1 (p j).2 (p k).1 (p k).2 dn (by simpa only [sub_zero] using h)

/-- Rounding a circle coordinate introduces two binary carries. -/
theorem digit_carries (m : ℤ) (x y z : ℝ) (hx : 0 ≤ x ∧ x < 1)
    (hy : 0 ≤ y ∧ y < 1) (hz : 0 ≤ z ∧ z < 1)
    (wrap : ∃ j : ℤ, x + y = z + j) :
    ∃ c ∈ ({0, 1} : Finset ℤ), ∃ e ∈ ({0, 1} : Finset ℤ),
      ⌊m*x⌋ + ⌊m*y⌋ = ⌊m*z⌋ + m*c - e := by
  obtain ⟨j, hj⟩ := wrap
  have lo : (-1 : ℝ) < j := by linarith [hx.1, hy.1, hz.2]
  have hi : (j : ℝ) < 2 := by linarith [hx.2, hy.2, hz.1]
  have lo' : (-1 : ℤ) < j := by exact_mod_cast lo
  have hi' : j < 2 := by exact_mod_cast hi
  have eq : (m : ℝ)*x + m*y = m*z + (m*j : ℤ) := by push_cast; linear_combination (m : ℝ) * hj
  have upper := Int.le_floor_add ((m : ℝ)*x) ((m : ℝ)*y)
  have lower := Int.le_floor_add_floor ((m : ℝ)*x) ((m : ℝ)*y)
  rw [eq, Int.floor_add_intCast] at upper lower
  refine ⟨j, by simp only [mem_insert, mem_singleton]; omega,
    ⌊m*z⌋ + m*j - (⌊m*x⌋ + ⌊m*y⌋), ?_, by omega⟩
  simp only [mem_insert, mem_singleton]
  omega

/-- The sumset of the graph lies over the base sumset with at most one copy
of the carry set per base sum. -/
theorem graph_sumset {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (s : Finset G) (tag reference : G → H)
    (carry : Finset H) (valid : ∀ x ∈ s, ∀ y ∈ s, tag x + tag y - reference (x+y) ∈ carry) :
    let b := s.image (fun x => (x, tag x))
    (b+b).card ≤ (s+s).card * carry.card := by
  classical
  dsimp only
  let decode := fun a : G × H => (a.1, reference a.1 + a.2)
  have incl : s.image (fun x => (x, tag x)) + s.image (fun x => (x, tag x)) ⊆
      ((s+s) ×ˢ carry).image decode := by
    intro p hp
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨(x+y, tag x + tag y - reference (x+y)),
      mem_product.mpr ⟨add_mem_add hx hy, valid x hx y hy⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change reference (x+y) + (tag x + tag y - reference (x+y)) = tag x + tag y
      abel
  exact (card_le_card incl).trans ((card_image_le).trans (card_product _ _).le)

/-- The two outer translates simultaneously capture many ordered pairs from
the inner layers. Different outer witnesses for the same pair have different shifts. -/
theorem four_layers {G : Type*} [AddCommGroup G] [DecidableEq G] (b : Finset G) (k : ℕ)
    (budget : ((b+b)-(b+b)).card^2 * k < b.card^4) :
    ∃ l r : G, k < ((b ×ˢ b).filter fun p =>
      p.1+p.1-p.2-l ∈ b ∧ p.2+p.2-p.1-r ∈ b).card := by
  classical
  let pairs := b ×ˢ b
  let reservoir := (b+b)-(b+b)
  let shifts := fun a : (G × G) × (G × G) =>
    (a.1.1+a.1.1-(a.1.2+a.2.1), a.1.2+a.1.2-(a.1.1+a.2.2))
  have inside : ∀ a ∈ pairs ×ˢ pairs, shifts a ∈ reservoir ×ˢ reservoir := by
    rintro ⟨⟨x,y⟩, u,v⟩ h
    obtain ⟨⟨hx,hy⟩,hu,hv⟩ : (x ∈ b ∧ y ∈ b) ∧ u ∈ b ∧ v ∈ b := by simpa [pairs] using h
    exact mem_product.mpr ⟨sub_mem_sub (add_mem_add hx hx) (add_mem_add hy hu),
      sub_mem_sub (add_mem_add hy hy) (add_mem_add hx hv)⟩
  obtain ⟨⟨l,r⟩, _, many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to inside
    (n := k) (by simpa [reservoir, pairs, sq, pow_succ, mul_assoc] using budget)
  let fiber := (pairs ×ˢ pairs).filter fun a => shifts a = (l,r)
  have recover {a} (ha : a ∈ fiber) :
      a.2 = (a.1.1+a.1.1-a.1.2-l, a.1.2+a.1.2-a.1.1-r) := by
    have h := (mem_filter.mp ha).2
    change (_, _) = (_, _) at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    apply Prod.ext <;> dsimp at * <;> abel_nf at * <;> grind
  have inj : Set.InjOn Prod.fst (↑fiber : Set ((G × G) × (G × G))) := by
    intro a ha a' ha' heq
    exact Prod.ext heq (by rw [recover ha, recover ha', heq])
  have incl : fiber.image Prod.fst ⊆ (b ×ˢ b).filter fun p =>
      p.1+p.1-p.2-l ∈ b ∧ p.2+p.2-p.1-r ∈ b := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp ha).1
    rw [recover ha] at h₂
    exact mem_filter.mpr ⟨h₁, mem_product.mp h₂⟩
  refine ⟨l,r, lt_of_lt_of_le ?_ (card_le_card incl)⟩
  rwa [card_image_of_injOn inj]

/-- Restricted pair sums at doubled midpoints give a lower bound on true additive energy. -/
theorem midpoint_energy {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G)
    (pairs : Finset (G × G)) (inside : pairs ⊆ s ×ˢ s)
    (midpoint : ∀ p ∈ pairs, ∃ y ∈ s, p.1+p.2 = y+y) :
    pairs.card^2 ≤ s.card * s.addEnergy s := by
  let mids := s.image (fun a => a+a)
  have sub : pairs ⊆ (s ×ˢ s).filter fun p => p.1+p.2 ∈ mids := by
    intro p hp
    obtain ⟨y,hy,he⟩ := midpoint p hp
    exact mem_filter.mpr ⟨inside hp, mem_image.mpr ⟨y,hy,he.symm⟩⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) 2).trans
    ((card_sq_le_card_mul_addEnergy s s mids).trans (Nat.mul_le_mul_right _ card_image_le))

end SmallDoubling
