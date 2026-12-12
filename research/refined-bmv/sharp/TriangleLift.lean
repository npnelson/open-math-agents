import TriangleGroup
import TriangleSurplus

/-! Sharp (3,3) estimate with three spectral values of the first generator.
The second generator can have arbitrary spectrum. -/
namespace SharpBMV.Triangle
open Matrix NormedSpace RefinedBMVShift Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

private theorem credit {B : CMatrix d} (hb : B.IsHermitian)
    {R : Fin 3 → CMatrix d} (hp : ∀ i, (R i).PosSemidef) (x : Fin 3 → ℝ) :
    0 ≤ ∑ f : Fin 3 → Fin 3, surplus 3 (x ∘ f) *
        cycle (fun i => R i * exp B) f := by
  let a := fun i => Real.exp (x i / 2)
  let S := exp ((1/2:ℝ) • B)
  let P := fun i => S * R i * S
  have hs : Sᴴ = S := (hb.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : S*S = exp B := by
    unfold S
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have hq (i) : (P i).PosSemidef := by
    simpa only [hs] using (hp i).conjTranspose_mul_mul_same S
  have hc (f : Fin 3 → Fin 3) :
      cycle (fun i => R i * exp B) f = tri (P (f 0)) (P (f 1)) (P (f 2)) := by
    change (R (f 0)*exp B*(R (f 1)*exp B*(R (f 2)*exp B*1))).trace.re = _
    unfold P tri
    rw [← he]
    simp only [Matrix.mul_assoc,Matrix.mul_one]
    rw [trace_mul_comm S]
    simp only [Matrix.mul_assoc]
  have ht := summed hq (show ∀ i, 0 ≤ a i from fun _ => (Real.exp_pos _).le)
  apply le_trans (div_nonneg ht (show (0:ℝ) ≤ 10 by norm_num))
  rw [Finset.sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro f _
  rw [hc,surplus_three]
  simp only [a,Function.comp_apply]
  ring

private theorem scale (U : Rotation d) (a : Fin d → ℝ) (c : ℝ) :
    c • synth U a = synth U (fun i => c * a i) := by
  rw [← Matrix.one_mul (synth U a),← Matrix.smul_mul,← synth_const U,synth_mul]

theorem three_values {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (x : Fin 3 → ℝ) (g : Fin d → Fin 3) (hg : ∀ i, ha.eigenvalues i = x (g i)) :
    testProduct A B 3 3 + 3/5 * commutatorGap A B 3 3 ≤
      averageTrace 3 3 (exp A) (exp B) := by
  let U := ha.eigenvectorUnitary
  let a := fun (b : Fin 3) (i : Fin d) => if g i = b then (1:ℝ) else 0
  let R := fun b => synth U (a b)
  have hp (b) : (R b).PosSemidef := by
    have h := synth_psd U (a b) (fun _ => 0) (by intro i; unfold a; split <;> simp)
    simpa only [synth_const,zero_smul,sub_zero] using h
  have hr : Resolves A (exp B) x (fun i => R i * exp B) := by
    intro t
    have hs : exp (t • A) = synth U (fun i => Real.exp (t * ha.eigenvalues i)) := by
      have hu : (U : CMatrix d) * star (U : CMatrix d) = 1 := U.property.2
      unfold synth
      rw [← scaled_spectral ha t]
      change exp (t • A) = (U : CMatrix d) * (star (U : CMatrix d) * _ * U) * star (U : CMatrix d)
      rw [← Matrix.mul_assoc _ (star (U : CMatrix d) * _),← Matrix.mul_assoc (U : CMatrix d),hu,
        Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
    rw [Fin.sum_univ_three,← Matrix.smul_mul,← Matrix.smul_mul,← Matrix.smul_mul,
      ← Matrix.add_mul,← Matrix.add_mul,hs]
    unfold R
    rw [scale,scale,scale,← synth_add,← synth_add]
    congr 2
    funext i
    rw [hg]
    unfold a
    generalize g i = j
    fin_cases j <;> simp (config := {decide := true})
  have ht := credit hb hp x
  rw [← surplus_identity hr (by decide : 0 < 3)] at ht
  have ho := omitted_bound (m:=3) (by decide) ha hb 3
  norm_num [factor,probZero] at ht ho
  linarith only [ht,ho]

theorem sharp_three_by_three {A B : CMatrix 3} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    testProduct A B 3 3 + 3/5 * commutatorGap A B 3 3 ≤
      averageTrace 3 3 (exp A) (exp B) :=
  three_values ha hb ha.eigenvalues id (fun _ => rfl)

#check three_values
#print axioms three_values
#print axioms sharp_three_by_three
end
end SharpBMV.Triangle
