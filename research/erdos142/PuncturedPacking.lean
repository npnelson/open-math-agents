import TernaryRigidity

/-! Density bounds for families of incomplete parallel grids by slicing at a
chosen rank. Missing words may be concentrated in arbitrary slices. -/

namespace Erdos142.TernaryRigidity
open Finset
variable {r : ℕ}

private def coreImage (h : Fin r → ℤ) (b : ℤ) : Finset ℤ :=
  univ.image (fun w : Fin r → Fin 3 => b+value h (ternary w))

/-- Occupied integer points are counted once, regardless of their number of words. -/
noncomputable def covered (A : Set ℤ) (C : Finset ℤ) (h : Fin r → ℤ) : Finset ℤ := by
  classical exact (C.biUnion (coreImage h)).filter (·∈A)

private lemma occupied_le (A : Set ℤ) (C : Finset ℤ) (h : Fin r → ℤ) :
    (covered A C h).card≤C.card*3^r := by
  classical
  apply (card_filter_le _ _).trans
  apply (card_biUnion_le).trans
  calc
    _ ≤ ∑ _b ∈ C, 3^r := sum_le_sum fun b _ => by
      simpa [coreImage] using (card_image_le (f:=fun w : Fin r → Fin 3 => b+value h (ternary w))
        (s:=univ))
    _ = _ := by simp

private lemma good_cost {A : Set ℤ} {h : Fin r → ℤ} {N : ℕ} (positive : 0<N)
    (free : FourFree A) (axes : ∀ i, 0<h i) (inside : ∀ a∈A, 1≤a ∧ a≤N)
    (G : Finset ℤ) (all : ∀ b∈G, Complete A h b) : G.card*5^r≤2*N-1 := by
  rcases G.eq_empty_or_nonempty with rfl|⟨b,hb⟩
  · simp
  have p := interval_packing free axes all inside
  have low := (inside _ (all b hb (fun _ => -1) (by intro i; norm_num))).1
  have high := (inside _ (all b hb (fun _ => 1) (by intro i; norm_num))).2
  simp [value] at low high
  have bound : (G.card:ℤ)*5^r≤2*N-1 := by omega
  exact_mod_cast (show ((G.card*5^r:ℕ):ℤ)≤((2*N-1:ℕ):ℤ) by
    rw [Nat.cast_sub (by omega : 1≤2*N)]; push_cast; exact bound)

private lemma slices {A : Set ℤ} {h : Fin r → ℤ} {N : ℕ} (positive : 0<N)
    (free : FourFree A) (axes : ∀ i, 0<h i) (inside : ∀ a∈A, 1≤a ∧ a≤N)
    (C : Finset ℤ) :
    ∃ g e : ℕ, C.card=g+e ∧ g*5^r≤2*N-1 ∧ e≤∑ b ∈ C,holes A h b := by
  classical
  let G := C.filter (fun b => holes A h b=0)
  let E := C \ G
  have sub : G⊆C := filter_subset _ _
  have le := card_le_card sub
  have parts : C.card=G.card+E.card := by
    have s := card_sdiff_of_subset sub; dsimp [E]; omega
  refine ⟨G.card,E.card,parts,good_cost positive free axes inside G
    (fun b hb => complete_of_zero_holes (mem_filter.mp hb).2),?_⟩
  calc
    E.card = ∑ _b ∈ E, 1 := by simp
    _ ≤ ∑ b ∈ E,holes A h b := sum_le_sum fun b hb => by
      obtain ⟨mem,no⟩ := mem_sdiff.mp hb
      by_contra! low
      exact no (mem_filter.mpr ⟨mem,by omega⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)

/-- Without a properness assumption, absolute missing-word counts pay for
the incomplete slices and all complete slices share the sharp packing estimate. -/
theorem punctured_packing {A : Set ℤ} {h : Fin r → ℤ} {N : ℕ} (positive : 0<N)
    (free : FourFree A) (axes : ∀ i, 0<h i) (inside : ∀ a∈A, 1≤a ∧ a≤N)
    (C : Finset ℤ) :
    (covered A C h).card*5^r ≤ ((2*N-1)+5^r*(∑ b ∈ C,holes A h b))*3^r := by
  obtain ⟨g,e,size,pack,cost⟩ := slices positive free axes inside C
  have cg : C.card*5^r≤(2*N-1)+5^r*(∑ b∈C,holes A h b) := by
    rw [size,add_mul]; exact Nat.add_le_add pack (by simpa [mul_comm] using Nat.mul_le_mul_right (5^r) cost)
  calc
    _ ≤ (C.card*3^r)*5^r := Nat.mul_le_mul_right _ (occupied_le A C h)
    _ = (C.card*5^r)*3^r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ cg

/-- At most one missing word per two candidate slices on average suffices. -/
theorem robust_slice_density {A : Set ℤ} {h : Fin r → ℤ} {N : ℕ} (positive : 0<N)
    (free : FourFree A) (axes : ∀ i, 0<h i) (inside : ∀ a∈A, 1≤a ∧ a≤N)
    (C : Finset ℤ) (missing : 2*(∑ b∈C,holes A h b)≤C.card) :
    (covered A C h).card*5^r ≤ 2*(2*N-1)*3^r := by
  obtain ⟨g,e,size,pack,cost⟩ := slices positive free axes inside C
  have ratio : C.card≤2*g := by omega
  calc
    _ ≤ (C.card*3^r)*5^r := Nat.mul_le_mul_right _ (occupied_le A C h)
    _ = (C.card*5^r)*3^r := by ring
    _ ≤ ((2*g)*5^r)*3^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ratio)
    _ = (2*(g*5^r))*3^r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pack)

/-- Taking T=r₃(N) yields the cubic comparison on the covered vertices. -/
theorem punctured_cubic {A : Set ℤ} {h : Fin r → ℤ} {N T : ℕ} (positive : 0<N)
    (free : FourFree A) (axes : ∀ i, 0<h i) (inside : ∀ a∈A, 1≤a ∧ a≤N)
    (C : Finset ℤ) (missing : 2*(∑ b∈C,holes A h b)≤C.card)
    (rank : N^2*(3^r)^3≤T^2*(5^r)^3) :
    (covered A C h).card^3≤64*N*T^2 := by
  have finiteBound := robust_slice_density positive free axes inside C missing
  have p : (covered A C h).card*5^r ≤ (4*N)*3^r :=
    finiteBound.trans (Nat.mul_le_mul_right _ (by omega))
  have cube := Nat.pow_le_pow_left p 3
  rw [mul_pow,mul_pow] at cube
  refine Nat.le_of_mul_le_mul_right (c:=(5^r)^3) ?_ (by positivity)
  calc
    _ ≤ (4*N)^3*(3^r)^3 := cube
    _ = (64*N)*(N^2*(3^r)^3) := by ring
    _ ≤ (64*N)*(T^2*(5^r)^3) := Nat.mul_le_mul_left _ rank
    _ = _ := by ring

/-- For a collection of distinct slice centres, a word-deficit fraction ε
with 2ε·3^r ≤ 1 guarantees the same packing estimate. -/
theorem density_of_missing_fraction {A : Set ℤ} {h : Fin r → ℤ} {N : ℕ}
    (positive : 0<N) (free : FourFree A) (axes : ∀ i, 0<h i)
    (inside : ∀ a∈A, 1≤a ∧ a≤N) (C : Finset ℤ) (ε : ℝ)
    (deficit : ((∑ b∈C,holes A h b : ℕ) : ℝ) ≤ ε*(3:ℝ)^r*C.card)
    (small : 2*ε*(3:ℝ)^r≤1) :
    (covered A C h).card*5^r ≤ 2*(2*N-1)*3^r := by
  apply robust_slice_density positive free axes inside C
  have upper := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg C.card : (0:ℝ)≤C.card)
  have twice := mul_le_mul_of_nonneg_left deficit (by norm_num : (0:ℝ)≤2)
  exact_mod_cast (show (2:ℝ)*((∑ b∈C,holes A h b : ℕ):ℝ)≤C.card by linarith)

end Erdos142.TernaryRigidity
