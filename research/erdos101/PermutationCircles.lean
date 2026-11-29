import Mathlib

/-! Finite histograms, positivity of the polynomial selector, and the radius-five certificate. -/

open scoped BigOperators unitInterval
open Finset

namespace PermutationCircles

/-- A rational Bernstein combination gives a positive image in every row at
once. The quadratic envelope follows in the application from a uniform local
positivity margin and a bound on the finitely many witnesses. -/
theorem bernstein_selector {J K : Type*} [Fintype J]
    (p : I → K → J → ℝ) (choice : I → J → ℚ) (δ H : ℝ) (hH : 0 ≤ H)
    (lower : ∀ (x y : I) k, δ - H*((x : ℝ)-(y : ℝ))^2 ≤
      ∑ j, p x k j * (choice y j : ℝ))
    (n : ℕ) (hn : n ≠ 0) (budget : H < δ * n) (x : I) (k : K) :
    0 < ∑ j, p x k j * (∑ l : Fin (n+1), bernstein n l x * (choice (bernstein.z l) j : ℝ)) := by
  let b := fun l : Fin (n+1) => bernstein n l x
  let q := fun l : Fin (n+1) => ((x : ℝ)-(bernstein.z l : ℝ))^2
  have total : ∑ l, b l = 1 := bernstein.probability n x
  have var : ∑ l, q l * b l = (x : ℝ)*(1-x)/n := bernstein.variance hn x
  have expand : (∑ l, (δ-H*q l)*b l) = δ-H*((x : ℝ)*(1-x)/n) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, total, var, mul_one]
  have bound : (∑ l, (δ-H*q l)*b l) ≤ ∑ l, (∑ j, p x k j * (choice (bernstein.z l) j : ℝ))*b l :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (lower x (bernstein.z l) k) bernstein_nonneg
  rw [expand] at bound
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have small : (x : ℝ)*(1-x) ≤ 1 := by nlinarith [sq_nonneg ((x : ℝ)-1/2)]
  have cost : H*((x : ℝ)*(1-x)/n) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ hn']
    have h : H*((x : ℝ)*(1-x)) ≤ H := by simpa using mul_le_mul_of_nonneg_left small hH
    exact h.trans_lt budget
  have pos := lt_of_lt_of_le (sub_pos.mpr cost) bound
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply lt_of_lt_of_eq pos
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [b]
  ring

/-- The simultaneous selector can be chosen in the rational polynomial ring. -/
theorem rational_polynomial_selector {J K : Type*} [Fintype J]
    (p : I → K → J → ℝ) (choice : I → J → ℚ) (δ H : ℝ) (hH : 0 ≤ H)
    (lower : ∀ (x y : I) k, δ - H*((x : ℝ)-(y : ℝ))^2 ≤
      ∑ j, p x k j * (choice y j : ℝ))
    (n : ℕ) (hn : n ≠ 0) (budget : H < δ * n) :
    ∃ q : J → Polynomial ℚ, ∀ (x : I) (k : K),
      0 < ∑ j, p x k j * ((q j).map (algebraMap ℚ ℝ)).eval (x : ℝ) := by
  use fun j => ∑ l : Fin (n+1),
    bernsteinPolynomial ℚ n l * Polynomial.C (choice (bernstein.z l) j)
  intro x k
  have ev (l : Fin (n+1)) : (bernsteinPolynomial ℝ n l).eval (x : ℝ) = bernstein n l x := rfl
  simpa [Polynomial.map_sum, Polynomial.eval_finsetSum, ev] using
    bernstein_selector p choice δ H hH lower n hn budget x k

/-- Equality of integer power inventories gives an actual coordinate permutation. -/
theorem permutation_of_inventory {ι : Type*} [Fintype ι] (x y : ι → ℕ)
    (heq : (∑ i, (Polynomial.X : Polynomial ℕ)^(x i)) = ∑ i, Polynomial.X^(y i)) :
    ∃ perm : Equiv.Perm ι, ∀ i, y (perm i) = x i := by
  classical
  have coeff (f : ι → ℕ) (n : ℕ) : (∑ i, (Polynomial.X : Polynomial ℕ)^(f i)).coeff n =
      Fintype.card {i // f i = n} := by
    simp [Polynomial.coeff_X_pow, Fintype.card_subtype, eq_comm]
  let e := fun n => Fintype.equivOfCardEq (α := {i // x i = n}) (β := {i // y i = n})
    (by rw [← coeff, ← coeff, heq])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Nonnegative coefficient weights are literal multiplicities. A common
polynomial profile is therefore realized in one permutation orbit, including
when the individual slope polynomials have different coefficients. -/
theorem orbit_of_polynomial_weights {W V A : Type*} [Fintype V] [Fintype A]
    (offset : A → ℕ) (copies : V → A → ℕ) (slope : W → V → ℕ) (base : W)
    (same : ∀ w,
      (∑ v, (∑ a, (copies v a : Polynomial ℕ) * Polynomial.X^(offset a)) * Polynomial.X^(slope w v)) =
       ∑ v, (∑ a, (copies v a : Polynomial ℕ) * Polynomial.X^(offset a)) * Polynomial.X^(slope base v)) :
    let Row := (v : V) × (a : A) × Fin (copies v a)
    let word := fun (w : W) (i : Row) => offset i.2.1 + slope w i.1
    ∀ w, ∃ perm : Equiv.Perm Row, ∀ i, word w (perm i) = word base i := by
  classical
  intro Row word w
  have inventory (p : W) : (∑ i : Row, (Polynomial.X : Polynomial ℕ)^(word p i)) =
      ∑ v, (∑ a, (copies v a : Polynomial ℕ) * Polynomial.X^(offset a)) * Polynomial.X^(slope p v) := by
    dsimp [Row, word]
    simp [Fintype.sum_sigma, Finset.sum_mul, pow_add, nsmul_eq_mul, mul_assoc]
  apply permutation_of_inventory
  rw [inventory, inventory, same w]

/-- Appending the same filler coordinates preserves a permutation witness.
An integer affine change of letters can be included in the same step. -/
theorem pad_orbit {ι κ : Type*} (x y : ι → ℤ) (fill : κ → ℤ) (a r : ℤ)
    (perm : Equiv.Perm ι) (matched : ∀ i, y (perm i) = x i) :
    let extend := fun (f : ι → ℤ) => Sum.elim (fun i => a + r * f i) fill
    ∃ p : Equiv.Perm (ι ⊕ κ), ∀ i, extend y (p i) = extend x i := by
  intro extend
  refine ⟨Equiv.sumCongr perm (Equiv.refl κ), ?_⟩
  rintro (i | i) <;> simp [extend, matched]

/-- Adding a quarter turn to every slope makes the squared distortion a
positive scalar whenever at least one slope is nonzero. -/
theorem planar_rotation_metric {ι : Type*} [Fintype ι] (a b : ι → ℝ) (dx dy : ℝ) :
    (∑ i, ((a i*dx+b i*dy)^2 + (-b i*dx+a i*dy)^2)) =
      (∑ i : ι, (a i^2+b i^2))*(dx^2+dy^2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Certified polynomial balance for the two dihedral orbits of lattice
points of squared norm 25. Multiplying both inventories by X^2 shifts all
letters of the experiment by two. -/
theorem radius_five_balance (t : Polynomial ℤ) :
    let a := 1+4*t+8*t^2+12*t^3+15*t^4+16*t^5+15*t^6+12*t^7+8*t^8+4*t^9+t^10
    let b := t^2*(1+3*t+5*t^2+6*t^3+5*t^4+3*t^5+t^6)
    a*(t^12+t^2+2*t^7) + b*(2*t^12+2*t^2) =
    a*(t^10+t^4+t^11+t^3) + b*(t^14+1+t^8+t^6) := by
  dsimp only
  ring

/-- A three-point line cannot have equal squared norms under any nonconstant
affine word map. This detects the need for the sphere hypothesis. -/
theorem collinear_control {ι : Type*} [Fintype ι] (c v : ι → ℝ) :
    (∑ i, (c i-v i)^2) - 2*(∑ i, (c i)^2) + (∑ i, (c i+v i)^2) = 2*∑ i, (v i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The twelve integer points on the circle of radius five. -/
def circlePoint : Fin 12 → ℤ × ℤ :=
  ![(5,0), (-5,0), (0,5), (0,-5), (3,4), (3,-4), (-3,4), (-3,-4),
    (4,3), (4,-3), (-4,3), (-4,-3)]

private def copiesOfLetters (start : ℤ) (weights : List ℕ) (value : ℤ) : List ℤ :=
  weights.zipIdx.flatMap fun (count, j) => List.replicate count (start + j + value)

/-- The order of the eight slope blocks stays fixed as the input point varies. -/
def circleWord (p : ℤ × ℤ) : List ℤ :=
  let (x,y) := p
  let a := copiesOfLetters 5 [1,4,8,12,15,16,15,12,8,4,1]
  let b := copiesOfLetters 7 [1,3,5,6,5,3,1]
  [x,-x,y,-y].flatMap a ++ [x+y,x-y,-x+y,-x-y].flatMap b

private def squaredDistance (x y : List ℤ) : ℤ :=
  (List.zipWith (fun a b => (a-b)^2) x y).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- An end-to-end integer certificate. Every output is a permutation of one
length-480 word. The factor 288 holds for each pair of the twelve inputs. -/
theorem twelve_point_orbit :
    (circleWord (circlePoint 0)).length = 480 ∧
    (∀ i, (circleWord (circlePoint i)).Perm (circleWord (circlePoint 0))) ∧
    ∀ i j, squaredDistance (circleWord (circlePoint i)) (circleWord (circlePoint j)) =
      288 * (((circlePoint i).1-(circlePoint j).1)^2 +
        ((circlePoint i).2-(circlePoint j).2)^2) := by
  refine ⟨by decide, ?_, ?_⟩
  · decide
  · decide

end PermutationCircles
