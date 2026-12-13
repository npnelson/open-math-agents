import EqualCollect

/-! Reconciliation of the common trace pairing with the actual word mean,
the balanced two-block trace and the ordered four-block trace. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

open NormedSpace

private theorem rescale (U : Rotation d) (a : Fin d → ℝ) (c : ℝ) :
    c • synth U a = synth U (fun i => c * a i) := by
  rw [← Matrix.one_mul (synth U a),← Matrix.smul_mul,← synth_const U,synth_mul]


private theorem gather (U : Rotation d) (v : Fin d → Fin d → ℝ) (s : Finset (Fin d)) :
    ∑ i ∈ s, synth U (v i) = synth U (fun j => ∑ i ∈ s, v i j) := by
  induction s using Finset.induction_on with
  | empty => simp [synth_const]
  | @insert i s hi ih => simp only [sum_insert hi,ih,← synth_add]

theorem spectral {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∃ (x : Fin d → ℝ) (M P : Fin d → CMatrix d),
      Resolves A (exp B) x M ∧ (∀ i, (P i).PosSemidef) ∧
      ∀ f : Fin 4 → Fin d, cycle M f =
        tau (P (f 0)) (P (f 1)) (P (f 2)) (P (f 3)) := by
  let x := ha.eigenvalues
  let U := ha.eigenvectorUnitary
  let a := fun (b : Fin d) (i : Fin d) => if i = b then (1:ℝ) else 0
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
    rw [hs]
    simp_rw [← Matrix.smul_mul]
    rw [← Matrix.sum_mul]
    unfold R
    simp_rw [rescale]
    rw [gather]
    congr 2
    funext i
    simp [a,x]
  let S := exp ((1/2:ℝ) • B)
  let P := fun i => S * R i * S
  have hs : Sᴴ = S := (hb.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : S*S = exp B := by
    unfold S
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have hq (i) : (P i).PosSemidef := by
    simpa only [hs] using (hp i).conjTranspose_mul_mul_same S
  refine ⟨x, _, P, hr, hq, ?_⟩
  intro f
  change (R (f 0)*exp B*(R (f 1)*exp B*(R (f 2)*exp B*(R (f 3)*exp B*1)))).trace.re = _
  unfold P tau
  rw [← he]
  simp only [Matrix.mul_assoc,Matrix.mul_one]
  rw [trace_mul_comm S]
  simp only [Matrix.mul_assoc]

variable {M P : I → CMatrix d} {A B : CMatrix d} {x : I → ℝ}

def Matches (M P : I → CMatrix d) := ∀ f : Fin 4 → I,
  cycle M f = tau (P (f 0)) (P (f 1)) (P (f 2)) (P (f 3))

theorem evaluate (h : Matches M P) (g : I → I → I → I → ℝ) :
    total P g = ∑ f : Fin 4 → I, g (f 0) (f 1) (f 2) (f 3) * cycle M f := by
  rw [total,← sum_four (fun i j k l => tau (P i) (P j) (P k) (P l) * g i j k l)]
  exact sum_congr rfl fun f _ => by rw [h f,mul_comm]

theorem mean_eq (hr : Resolves A (exp B) x M) (h : Matches M P) :
    meanSum P (fun i => Real.exp (x i)) = 35 * averageTrace 4 4 (exp A) (exp B) := by
  rw [meanSum,evaluate h,expanded_mean hr 4 3,mul_sum]
  apply sum_congr rfl
  intro f _
  change _ = 35 * (H 4 (x ∘ f) / mass 4 4 * _)
  rw [complete_eval,count]
  simp only [Function.comp_apply]
  ring

theorem ordered_eq (hr : Resolves A (exp B) x M) (h : Matches M P) :
    ordered P (fun i => Real.exp (x i)) = testProduct A B 4 4 := by
  rw [ordered,evaluate h,expanded_product hr]
  apply sum_congr rfl
  intro f _
  norm_num [geometric,Fin.sum_univ_succ,Real.exp_add]
  rw [show (2:Fin 3).succ = 3 by rfl]
  ring_nf
  simp

theorem balanced_eq (hr : Resolves A (exp B) x M) (h : Matches M P) :
    balanced P (fun i => Real.exp (x i)) = Four.middle A B 4 := by
  let t : Fin 4 → ℝ := ![2,0,2,0]
  have he : (List.ofFn (fun i => exp (t i • A)*exp B)).prod.trace.re =
      Four.middle A B 4 := by
    change (exp ((2:ℝ) • A)*exp B*(exp ((0:ℝ) • A)*exp B*
      (exp ((2:ℝ) • A)*exp B*(exp ((0:ℝ) • A)*exp B*1)))).trace.re = _
    norm_num [Four.middle,pow_two,Matrix.mul_assoc,exp_zero]
  rw [balanced,evaluate h,← he,cycle_expand hr]
  apply sum_congr rfl
  intro f _
  norm_num [t,Fin.sum_univ_succ,← Real.exp_nat_mul,← Real.exp_add]

end
end SharpBMV.EqualFour
