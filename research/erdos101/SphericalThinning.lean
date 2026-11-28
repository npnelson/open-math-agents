import Mathlib

/-! Finite counting and spherical geometry used in SphericalThinning.md. -/

namespace SphericalThinning

/-- A set of marked vertices survives in exactly this many product samples.
Each vertex survives when its independently chosen label equals `keep`. -/
theorem survival_count {P K : Type*} [Fintype P] [Fintype K] [DecidableEq P]
    [DecidableEq K] (keep : K) (marked : Finset P) :
    Fintype.card {f : P → K // ∀ p ∈ marked, f p = keep} =
      Fintype.card K ^ (Fintype.card P - marked.card) := by
  classical
  let restrict : {f : P → K // ∀ p ∈ marked, f p = keep} ≃
      ({p : P // p ∉ marked} → K) := {
    toFun := fun f p => f.val p.val
    invFun := fun g => ⟨fun p => if h : p ∈ marked then keep else g ⟨p, h⟩, by
      intro p hp
      simp [hp]⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext p
      by_cases h : p ∈ marked <;> simp [h, f.property]
    right_inv := by
      intro g
      funext p
      simp [p.property] }
  rw [Fintype.card_congr restrict, Fintype.card_fun]
  simp

/-- If the bad samples are rare, some good sample keeps many complete edges.
No independence between different edges is assumed. -/
theorem good_sample {E Ω : Type*} [DecidableEq Ω] (edges : Finset E)
    (samples bad : Finset Ω) (kept : E → Ω → Prop) [DecidableRel kept]
    {survival target : ℕ}
    (hs : ∀ e ∈ edges, survival ≤ (samples.filter (kept e)).card)
    (h : samples.card * target < edges.card * (survival - bad.card)) :
    ∃ w ∈ samples \ bad, target < (edges.filter fun e => kept e w).card := by
  classical
  by_contra! hn
  have hdeg (e : E) (he : e ∈ edges) :
      survival - bad.card ≤ ((samples \ bad).bipartiteAbove kept e).card := by
    have hid : (samples \ bad).filter (kept e) = (samples.filter (kept e)) \ bad := by
      ext w
      simp [and_assoc, and_comm]
    rw [Finset.bipartiteAbove, hid]
    exact le_trans (Nat.sub_le_sub_right (hs e he) _) (Finset.le_card_sdiff _ _)
  have hc := Finset.card_nsmul_le_card_nsmul (R := ℕ) kept hdeg hn
  simp only [nsmul_eq_mul] at hc
  have hsub : (samples \ bad).card ≤ samples.card :=
    Finset.card_le_card Finset.sdiff_subset
  exact (not_lt_of_ge (hc.trans (Nat.mul_le_mul_right _ hsub))) h

/-- A whole-edge thinning theorem. Taking the forbidden sets to be all
t-subsets of the candidate flats enforces the cubic occupancy cap. -/
theorem thin_avoiding {P K : Type*} [Fintype P] [Fintype K] [DecidableEq P]
    [DecidableEq K] (keep : K) (edges forbidden : Finset (Finset P)) (t target : ℕ)
    (he : ∀ e ∈ edges, e.card = 4) (hb : ∀ b ∈ forbidden, b.card = t)
    (budget : Fintype.card K ^ Fintype.card P * target <
      edges.card * (Fintype.card K ^ (Fintype.card P - 4) -
        forbidden.card * Fintype.card K ^ (Fintype.card P - t))) :
    ∃ f : P → K, (∀ b ∈ forbidden, ∃ p ∈ b, f p ≠ keep) ∧
      target < (edges.filter fun e => ∀ p ∈ e, f p = keep).card := by
  classical
  let kept := fun (e : Finset P) (f : P → K) => ∀ p ∈ e, f p = keep
  let masks := fun e => Finset.univ.filter (kept e)
  have count (e : Finset P) :
      (masks e).card = Fintype.card K ^ (Fintype.card P - e.card) := by
    rw [← survival_count keep e, Fintype.card_subtype]
  let bad := forbidden.biUnion masks
  have hbad : bad.card ≤ forbidden.card * Fintype.card K ^ (Fintype.card P - t) := by
    calc
      _ ≤ ∑ b ∈ forbidden, (masks b).card := Finset.card_biUnion_le
      _ = _ := by simp [count, Finset.sum_congr rfl (fun b h => congrArg
        (fun n => Fintype.card K ^ (Fintype.card P - n)) (hb b h))]
  obtain ⟨f, hf, many⟩ := good_sample edges Finset.univ bad kept
    (survival := Fintype.card K ^ (Fintype.card P - 4)) (target := target)
    (fun e he' => (by simpa [he e he'] using (count e).ge)) (by
      rw [Finset.card_univ, Fintype.card_fun]
      exact budget.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hbad _)))
  refine ⟨f, ?_, many⟩
  intro b h
  by_contra! hall
  exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_biUnion.mpr
    ⟨b, h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩)

/-- On one inner sphere, extrapolation increases squared radius by twice
the squared distance. Swapping x and y gives the other endpoint. -/
theorem outer_radius {I : Type*} [Fintype I] (x y : I → ℝ)
    (h : ∑ i, x i ^ 2 = ∑ i, y i ^ 2) :
    ∑ i, (2*x i-y i)^2 = ∑ i, x i^2 + 2 * ∑ i, (x i-y i)^2 := by
  calc
    _ = ∑ i, (2*x i^2-y i^2 + 2*(x i-y i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, h]
      ring

/-- The two inner colors determine the extrapolated colors of an entire edge. -/
theorem checksum_outer {I : Type*} [Fintype I] (w x y : I → ℤ) :
    ∑ i, w i * (2*x i-y i) = 2*(∑ i, w i*x i) - ∑ i, w i*y i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Three distinct positions on a line cannot have equal squared radius.
The positive leading coefficient is the squared norm of the direction. -/
theorem no_three_on_shell {A B C r s t : ℝ} (ha : 0 < A) (hrs : r ≠ s) (hst : s ≠ t)
    (hrt : r ≠ t)
    (h₁ : A*r^2+B*r+C = A*s^2+B*s+C) (h₂ : A*s^2+B*s+C = A*t^2+B*t+C) :
    False := by
  have h₃ : (r-s)*(A*(r+s)+B) = 0 := by linear_combination h₁
  have h₄ : (s-t)*(A*(s+t)+B) = 0 := by linear_combination h₂
  have u := (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hrs)
  have v := (mul_eq_zero.mp h₄).resolve_left (sub_ne_zero.mpr hst)
  have h₅ : A*(r-t) = 0 := by linear_combination u-v
  exact (mul_ne_zero ha.ne' (sub_ne_zero.mpr hrt)) h₅

/-- A collision under the stacked measurements produces a nonzero difference
in their common kernel. The witnesses retain their original box bounds. -/
theorem additive_kernel_collision {V G : Type*} [AddGroup V] [AddGroup G]
    (box : Finset V) (colors : Finset G) (measure : V →+ G)
    (fits : Set.MapsTo measure box colors) (small : colors.card < box.card) :
    ∃ x ∈ box, ∃ y ∈ box, x - y ≠ 0 ∧ measure (x-y) = 0 := by
  obtain ⟨x, hx, y, hy, ne, eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to small fits
  exact ⟨x, hx, y, hy, sub_ne_zero.mpr ne, by rw [map_sub, eq, sub_self]⟩

/-- Integer matrix specialization with the dot products expanded. -/
theorem kernel_collision {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I]
    (box : Finset (I → ℤ)) (colors : Finset (R → ℤ)) (rows : R → I → ℤ)
    (fits : ∀ x ∈ box, (fun r => ∑ i, rows r i * x i) ∈ colors)
    (small : colors.card < box.card) :
    ∃ x ∈ box, ∃ y ∈ box, x - y ≠ 0 ∧ ∀ r, ∑ i, rows r i * (x i - y i) = 0 := by
  obtain ⟨x, hx, y, hy, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to small fits
  refine ⟨x, hx, y, hy, sub_ne_zero.mpr hne, fun r => ?_⟩
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun heq r)

/-- Copying a short direction into two disjoint blocks lifts a binary circle
to points of one squared norm, even when the two center blocks differ. -/
theorem copied_circle {I : Type*} [Fintype I] (x y v : I → ℤ) (a b : ℤ)
    (hx : ∑ i, x i * v i = 0) (hy : ∑ i, y i * v i = 0) :
    ∑ i, ((x i + a*v i)^2 + (y i + b*v i)^2) =
      (∑ i, (x i^2+y i^2)) + (a^2+b^2)*(∑ i, v i^2) := by
  calc
    _ = ∑ i, ((x i^2+y i^2) + (a^2+b^2)*v i^2 +
        (2*a)*(x i*v i) + (2*b)*(y i*v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy]

/-- A Euclidean sphere's homogeneous equation at infinity has no real
projective solution. -/
theorem no_real_infinity {I : Type*} [Fintype I] (v : I → ℝ)
    (h : ∑ i, v i^2 = 0) : ∀ i, v i = 0 := by
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h i
    (Finset.mem_univ _)
  exact (sq_eq_zero_iff.mp hi)

/-- A hyperplane section with equal multiplicities on conjugate pairs and
no real point has even total intersection multiplicity. -/
theorem conjugate_section_even {P : Type*} (points : Finset P) (conj : P → P)
    (mult : P → ℕ) (stable : ∀ p ∈ points, conj p ∈ points)
    (inv : ∀ p ∈ points, conj (conj p) = p) (free : ∀ p ∈ points, conj p ≠ p)
    (weights : ∀ p ∈ points, mult (conj p) = mult p) :
    Even (∑ p ∈ points, mult p) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  push_cast
  apply Finset.sum_involution (fun p _ => conj p)
  · intro p hp
    rw [weights p hp]
    exact CharTwo.add_self_eq_zero _
  · exact fun p hp _ => free p hp
  · exact stable
  · exact inv

/-- The ten triangular interpolation nodes impose independent conditions
on real cubics, including polynomials of smaller degree. -/
theorem cubic_interpolation (a b c d e f g h i j : ℝ)
    (vanish : ∀ x y : ℕ, x + y ≤ 3 →
      a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 +
        h*x^2*y + i*x*y^2 + j*y^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧
      h = 0 ∧ i = 0 ∧ j = 0 := by
  have h00 := vanish 0 0 (by decide)
  have h10 := vanish 1 0 (by decide)
  have h20 := vanish 2 0 (by decide)
  have h30 := vanish 3 0 (by decide)
  have h01 := vanish 0 1 (by decide)
  have h02 := vanish 0 2 (by decide)
  have h03 := vanish 0 3 (by decide)
  have h11 := vanish 1 1 (by decide)
  have h12 := vanish 1 2 (by decide)
  have h21 := vanish 2 1 (by decide)
  norm_num at h00 h10 h20 h30 h01 h02 h03 h11 h12 h21
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

end SphericalThinning
