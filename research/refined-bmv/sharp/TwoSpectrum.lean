import TwoLabels

/-! Two spectral values, including arbitrarily large multiplicities
and an unrestricted second Hermitian generator. -/
namespace SharpBMV
open Finset Matrix NormedSpace RefinedBMVShift
open scoped ComplexOrder
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d m n : ℕ} {A B : CMatrix d}

private theorem move_middle (S : CMatrix d) (P Q : Bool → CMatrix d)
    (h : ∀ b, S * P b = Q b * S) (L : List Bool) :
    S * (L.map P).prod = (L.map Q).prod * S := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,← Matrix.mul_assoc S, h]
    rw [Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem compressed (R : Bool → CMatrix d) (hp : ∀ b, (R b).PosSemidef)
    (hb : B.IsHermitian) (m : ℕ) : PositiveCycles (fun b => R b * exp B) m := by
  let S := exp ((1/2:ℝ) • B)
  let P := fun b => R b * exp B
  let Q := fun b => S * R b * S
  have hs : Sᴴ = S := (hb.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : S*S = exp B := by
    unfold S
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have hq (b) : (Q b).PosSemidef := by
    simpa only [hs] using (hp b).conjTranspose_mul_mul_same S
  have hc (b) : S * P b = Q b * S := by
    unfold P Q
    rw [← he]
    simp only [Matrix.mul_assoc]
  have hu : IsUnit S := Matrix.isUnit_exp _
  have hf (f : Fin m → Bool) : cycle P f = cycle Q f := by
    have hm := move_middle S P Q hc (List.ofFn f)
    rw [List.map_ofFn,List.map_ofFn] at hm
    have ht := congrArg (fun X => (S⁻¹*X).trace.re) hm
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hu),Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hu),
      Matrix.one_mul] at ht
    exact ht
  intro w hw he'
  change 0 ≤ ∑ f, w f * cycle P f
  simp_rw [hf]
  exact boolean_positive Q hq m w hw he'

private theorem synth_scale (U : Rotation d) (a : Fin d → ℝ) (c : ℝ) :
    c • synth U a = synth U (fun i => c * a i) := by
  rw [← Matrix.one_mul (synth U a),← Matrix.smul_mul,← synth_const U,synth_mul]

theorem two_values (ha : A.IsHermitian) (hb : B.IsHermitian)
    (x : Bool → ℝ) (g : Fin d → Bool) (hg : ∀ i, ha.eigenvalues i = x (g i))
    (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m) :
    testProduct A B n m + sharpCoeff n m * commutatorGap A B n m ≤
      averageTrace n m (exp A) (exp B) := by
  let U := ha.eigenvectorUnitary
  let a := fun (b : Bool) (i : Fin d) => if g i = b then (1:ℝ) else 0
  let R := fun b => synth U (a b)
  have hp (b) : (R b).PosSemidef := by
    have h := synth_psd U (a b) (fun _ => 0) (by intro i; unfold a; split <;> simp)
    simpa only [synth_const,zero_smul,sub_zero] using h
  refine sharp_bound ha hb (x := x) ?_ hn hm hl (compressed R hp hb m)
  intro t
  have hs : exp (t • A) = synth U (fun i => Real.exp (t * ha.eigenvalues i)) := by
    have hu : (U : CMatrix d) * star (U : CMatrix d) = 1 := U.property.2
    unfold synth
    rw [← scaled_spectral ha t]
    change exp (t • A) = (U : CMatrix d) * (star (U : CMatrix d) * _ * U) * star (U : CMatrix d)
    rw [← Matrix.mul_assoc _ (star (U : CMatrix d) * _),← Matrix.mul_assoc (U : CMatrix d),hu,
      Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [Fintype.sum_bool,← Matrix.smul_mul,← Matrix.smul_mul,← Matrix.add_mul,hs]
  unfold R
  rw [synth_scale,synth_scale,← synth_add]
  congr 2
  funext i
  rw [hg]
  cases h : g i <;> simp [a,h]

theorem sharp_two_by_two {H K : CMatrix 2} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m) :
    testProduct H K n m + sharpCoeff n m * commutatorGap H K n m ≤
      averageTrace n m (exp H) (exp K) := by
  refine two_values hH hK (fun b => if b then hH.eigenvalues 1 else hH.eigenvalues 0)
    (fun i => decide (i = 1)) ?_ hn hm hl
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

#check two_values
#print axioms two_values
#print axioms sharp_two_by_two
end
end SharpBMV
