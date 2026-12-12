import RefinedBMVStandalone

/- Equality cases for the refined BMV lower bound, with the separate Golden-Thompson case. -/

-- Rigidity.lean
section AssembledRigidity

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
end AssembledRigidity

-- GoldenCase.lean
section AssembledGoldenCase

/-! The remaining equality case, with one occurrence of each letter,
from a symmetric product at half scale. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

open scoped ComplexOrder

private theorem cyclic_four (A B C D : CMatrix d) :
    (A * (B * (C * D))).trace = (B * (C * (D * A))).trace := by
  rw [trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem pair_rigid {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : (A^2*B^2).trace.re ≤ ((A*B)^2).trace.re) : Commute A B := by
  let M := A*B-B*A
  have he : (Mᴴ*M).trace.re = 2*((A^2*B^2).trace.re - ((A*B)^2).trace.re) := by
    unfold M
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
    simp only [pow_two,Matrix.mul_assoc,Complex.sub_re,cyclic_four B A A B,
      cyclic_four B A B A,← cyclic_four A A B B]
    ring
  have hx := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have hz : (Mᴴ*M).trace = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re,he]
      linarith [hx.1]
    · exact hx.2.symm
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

theorem one_rigid (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : averageTrace 1 1 (exp H) (exp K) ≤ (exp (H+K)).trace.re) :
    Commute (exp ((1/2:ℝ) • H)) (exp ((1/2:ℝ) • K)) := by
  let A := (1/2:ℝ) • H
  let B := (1/2:ℝ) • K
  have ha : A.IsHermitian := hH.smul (by exact IsSelfAdjoint.all _)
  have hb : B.IsHermitian := hK.smul (by exact IsSelfAdjoint.all _)
  have half (X : CMatrix d) : (2:ℕ) • ((1/2:ℝ) • X) = X := by
    rw [two_smul,← add_smul]
    norm_num
  have mul (X : CMatrix d) : (exp ((1/2:ℝ) • X))^2 = exp X := by
    rw [pow_two,← Matrix.exp_add_of_commute _ _ (Commute.refl _),← two_smul ℕ,half]
  apply pair_rigid ha.exp hb.exp
  rw [single_pair] at h
  have hh := exponential_le_product ha hb 2 2 Nat.zero_lt_two
  rw [show (2:ℕ) • A = H from half _,show (2:ℕ) • B = K from half _] at hh
  have ht : testProduct A B 2 2 = ((exp A*exp B)^2).trace.re := by
    let E := exp ((1/2:ℝ) • A)
    have he : E*E = exp A := by rw [← pow_two]; exact mul A
    have hp : testProduct A B 2 2 = ((E * exp B * E)^2).trace.re := by
      norm_num [testProduct,E]
    have hc : ((E * exp B * E)^2).trace = (E*E*exp B*(E*E)*exp B).trace := by
      rw [pow_two,← Matrix.mul_assoc _ (E * exp B) E,trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [hp,hc,he,pow_two,Matrix.mul_assoc (exp A * exp B)]
  exact (show ((exp A)^2*(exp B)^2).trace.re ≤ (exp (H+K)).trace.re by
    unfold A B; rw [mul,mul]; exact h).trans (hh.trans_eq ht)

#print axioms one_rigid
end
end RefinedBMVShift
end AssembledGoldenCase

-- Equality.lean
section AssembledEquality

/-! Equality characterization for the refined BMV lower bound.
The product comparison is only asserted with the smaller count first. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

variable {n m : ℕ}

theorem ordered_product_bound (hn : 0 < n) (h : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    testProduct H K n m ≤ averageTrace n m (exp H) (exp K) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_bound hn h hm F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single,single_pair]

theorem ordered_product_eq_iff (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace n m (exp H) (exp K) = testProduct H K n m ↔ Commute H K := by
  constructor
  · intro he
    obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    apply frame_rigid hn hm hH hK F
    have hh := quantitative_bound hn h hm F
    rw [he,add_le_iff_nonpos_right] at hh
    have hp : 0 < gap n m := by
      have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      unfold gap
      split <;> positivity
    apply le_antisymm
    · exact nonpos_of_mul_nonpos_right hh hp
    · unfold energy entryForm
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · intro hc
    exact le_antisymm ((commuting H K hc n m).le.trans
      (exponential_le_product hH hK n m (hn.trans_le h))) (ordered_product_bound hn h hH hK)

theorem ordered_lower_rigid (hn : 0 < n) (h : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (he : averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re) :
    Commute H K := by
  by_cases hm : 2 ≤ m
  · apply (ordered_product_eq_iff hn h hm hH hK).mp
    exact le_antisymm (he.le.trans (exponential_le_product hH hK n m (hn.trans_le h)))
      (ordered_product_bound hn h hH hK)
  have hn' : n = 1 := by omega
  have hm' : m = 1 := by omega
  subst n m
  rw [one_smul,one_smul] at he
  have ht : (1/2:ℝ) ≠ 0 := by norm_num
  exact (exp_transfer hK ht (exp_transfer hH ht (one_rigid hH hK he.le)).symm).symm

theorem lower_eq_iff (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re ↔ Commute H K := by
  refine ⟨fun he => ?_,fun hc => commuting H K hc n m⟩
  rcases le_total n m with h|h
  · exact ordered_lower_rigid hn h hH hK he
  · rw [exchange,add_comm (n • H)] at he
    exact (ordered_lower_rigid hm h hK hH he).symm

theorem strict_lower (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hc : ¬ Commute H K) :
    (exp (n • H + m • K)).trace.re < averageTrace n m (exp H) (exp K) :=
  lt_of_le_of_ne (OMA.Physics.refined_bmv_general_lower_bound.main d n m hd hn hm H K hH hK)
    (fun e => hc ((lower_eq_iff hn hm hH hK).mp e.symm))

#print axioms ordered_product_bound
#print axioms ordered_product_eq_iff
#check lower_eq_iff
#print axioms lower_eq_iff
#print axioms strict_lower
end
end RefinedBMVShift
end AssembledEquality
