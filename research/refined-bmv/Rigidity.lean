import RefinedBMV

/-! Equality in the product bound (larger count at least two) forces
commutation. All eigenvalues within a repeated level are treated together. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

theorem diag_transfer {X : CMatrix d} {a b : Fin d → ℝ}
    (h : Commute (diagR a) X) (he : ∀ i j, a i = a j → b i = b j) :
    Commute (diagR b) X := by
  show diagR b * X = X * diagR b
  ext i j
  have hi := congrArg (fun A => A i j) h.eq
  simp only [diagR,diagonal_mul,mul_diagonal] at hi ⊢
  by_cases hx : X i j = 0
  · simp [hx]
  rw [mul_comm (X i j)] at hi ⊢
  rw [he i j (Complex.ofReal_injective (mul_right_cancel₀ hx hi))]

theorem rot_comm (U : Rotation d) {A B : CMatrix d} :
    Commute (star (U : CMatrix d)*A*U) (star (U : CMatrix d)*B*U) ↔ Commute A B := by
  let e := (Unitary.conjStarAlgAut ℂ (CMatrix d) U).symm
  change Commute (e A) (e B) ↔ Commute A B
  simp only [Commute,SemiconjBy,← map_mul]
  exact e.injective.eq_iff

theorem synth_transfer {X : CMatrix d} {a b : Fin d → ℝ} (U : Rotation d)
    (h : Commute (synth U a) X) (he : ∀ i j, a i = a j → b i = b j) :
    Commute (synth U b) X := by
  have hs (v) : star (U : CMatrix d) * synth U v * U = diagR v := by
    have hu : star (U : CMatrix d)*(U : CMatrix d) = 1 := U.property.1
    simp only [synth,Matrix.mul_assoc,hu,Matrix.mul_one]
    rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [← rot_comm U,hs] at h ⊢
  exact diag_transfer h he

theorem exp_transfer (hH : H.IsHermitian) {t : ℝ} (ht : t ≠ 0)
    (h : Commute (exp (t • H)) K) : Commute H K := by
  let U : Rotation d := hH.eigenvectorUnitary
  have he : star (U : CMatrix d) * H * U = diagR hH.eigenvalues := by
    have h₀ := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h₀
    exact h₀
  rw [← rot_comm U,he]
  rw [← rot_comm U] at h
  have hd : star (U : CMatrix d) * exp (t • H) * U =
      diagR (fun i => Real.exp (t * hH.eigenvalues i)) := scaled_spectral hH t
  rw [hd] at h
  exact diag_transfer h (fun i j e => mul_left_cancel₀ ht (Real.exp_injective e))

theorem energy_zero_commute (U : Rotation d) (a v : Fin d → ℝ)
    (h : energy (U : CMatrix d) a v = 0) : Commute (diagR a) (synth U v) := by
  let q (i j) := (a i-a j)^2*Complex.normSq (component (U : CMatrix d) v i j)
  have hq (i j) : 0 ≤ q i j := mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  change (∑ i, ∑ j, q i j) = 0 at h
  have hz (i j) : q i j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => hq i k)).mp
      ((sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg (fun l _ => hq k l))).mp h i
        (mem_univ _)) j (mem_univ _)
  show diagR a * synth U v = synth U v * diagR a
  ext i j
  rw [diagR, diagonal_mul,mul_diagonal,synth_apply]
  by_cases hij : a i = a j
  · rw [hij,mul_comm]
  have hh := (mul_eq_zero.mp (hz i j)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hij))
  rw [Complex.normSq_eq_zero.mp hh,mul_zero,zero_mul]

theorem frame_rigid {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (F : Frame H K (offset n m))
    (h : energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) = 0) :
    Commute H K := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 1 + offset n m := by
    unfold offset
    rw [add_sub_cancel]
    exact div_pos hn' (by linarith)
  have hu := (energy_zero_commute _ _ _ h).symm
  have hv := synth_transfer (b := fun i => Real.exp (F.y i)) F.U hu (by
    intro i j he
    have hc := Real.exp_injective he
    have hy : F.y i = F.y j := mul_left_cancel₀ (by linarith : (m:ℝ) ≠ 0) (by linarith)
    rw [hy])
  have h1 := diag_transfer (b := fun i => Real.exp (1 * F.x i)) hv.symm (by
    intro i j he
    have hc := Real.exp_injective he
    have hx : F.x i = F.x j :=
      mul_left_cancel₀ (by linarith : -(1+offset n m) ≠ 0) (by linarith)
    rw [hx])
  have hc : Commute (exp ((1:ℝ) • H)) (exp ((1:ℝ) • K)) := by
    rw [← rot_comm F.V,F.basis,one_smul ℝ K,F.product]
    have hd : Commute (diagR (fun i => Real.exp (1 * F.x i)))
        (diagR (roots (offset n m) F.x)) := by
      unfold Commute SemiconjBy diagR
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    exact (hd.mul_right h1).mul_right hd
  exact (exp_transfer hK one_ne_zero (exp_transfer hH one_ne_zero hc).symm).symm

#print axioms frame_rigid
end
end RefinedBMVShift
