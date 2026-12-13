import EqualSpectral

/-! Both correction terms in the decomposition are word traces. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

open NormedSpace

def mixed (A B : CMatrix d) := ((exp A)^2 * exp B * (exp A)^2 * (exp B)^3).trace.re

variable {M P : I → CMatrix d} {A B : CMatrix d} {x : I → ℝ}

private theorem gap_two (hr : Resolves A (exp B) x M) (h : Matches M P) :
    total P (fun i j _ _ => (Real.exp (x i))^2*(Real.exp (x j))^2) = mixed A B := by
  let t : Fin 4 → ℝ := ![2,2,0,0]
  have he : (List.ofFn (fun i => exp (t i • A)*exp B)).prod.trace.re = mixed A B := by
    change (exp ((2:ℝ) • A)*exp B*(exp ((2:ℝ) • A)*exp B*
      (exp ((0:ℝ) • A)*exp B*(exp ((0:ℝ) • A)*exp B*1)))).trace.re = _
    have h₂ : exp ((2:ℝ) • A) = (exp A)^2 := by
      rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    simp only [mixed,h₂,zero_smul,exp_zero,Matrix.one_mul,Matrix.mul_one,pow_succ,pow_zero,
      Matrix.mul_assoc]
  rw [evaluate h,← he,cycle_expand hr]
  apply sum_congr rfl
  intro f _
  norm_num [t,Fin.sum_univ_succ,← Real.exp_nat_mul,← Real.exp_add]

private theorem gap_three (hr : Resolves A (exp B) x M) (h : Matches M P) :
    total P (fun i _ k _ => (Real.exp (x i))^3*Real.exp (x k)) = mixed B A := by
  let t : Fin 4 → ℝ := ![3,0,1,0]
  have he : (List.ofFn (fun i => exp (t i • A)*exp B)).prod.trace.re = mixed B A := by
    change (exp ((3:ℝ) • A)*exp B*(exp ((0:ℝ) • A)*exp B*
      (exp ((1:ℝ) • A)*exp B*(exp ((0:ℝ) • A)*exp B*1)))).trace.re = _
    have h₃ : exp ((3:ℝ) • A) = (exp A)^3 := by
      rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    rw [mixed,h₃,Matrix.mul_assoc ((exp A)^3),trace_mul_comm ((exp A)^3)]
    simp only [one_smul,zero_smul,exp_zero,Matrix.one_mul,Matrix.mul_one,pow_two,Matrix.mul_assoc]
  rw [evaluate h,← he,cycle_expand hr]
  apply sum_congr rfl
  intro f _
  norm_num [t,Fin.sum_univ_succ,← Real.exp_nat_mul,← Real.exp_add]

private theorem margin_total (P : I → CMatrix d) (v : I → ℝ) :
    margin P v = 10*(total P (fun i _ k _ => v i^3*v k) - balanced P v) := by
  have h := rotate P (fun i _ k _ => v i^3*v k)
  have h' := rotate P (fun _ j _ l => v j^3*v l)
  have hr : total P (fun i _ k _ => v k^3*v i) = total P (fun i _ k _ => v i^3*v k) :=
    h'.trans h
  have he : margin P v = 5*total P (fun i _ k _ => v i^3*v k) +
      5*total P (fun i _ k _ => v k^3*v i) - 10*balanced P v := by
    simp only [margin,balanced,total,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    ring
  rw [he,hr]
  ring

private theorem diff_total (P : I → CMatrix d) (v : I → ℝ) :
    diff P v = 2*(total P (fun i j _ _ => v i^2*v j^2) - balanced P v) := by
  have h := rotate P (fun i j _ _ => v i^2*v j^2)
  have h' := rotate P (fun _ j k _ => v j^2*v k^2)
  have h'' := rotate P (fun _ _ k l => v k^2*v l^2)
  have hr : total P (fun i _ _ l => v l^2*v i^2) = total P (fun i j _ _ => v i^2*v j^2) :=
    (h''.trans h').trans h
  have he : diff P v = total P (fun i _ _ l => v l^2*v i^2) +
      total P (fun _ j k _ => v j^2*v k^2) - balanced P v -
      total P (fun _ j _ l => v j^2*v l^2) := by
    simp only [diff,balanced,total,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    ring
  rw [he,hr,h,rotate P (fun i _ k _ => v i^2*v k^2)]
  unfold balanced
  ring

theorem stronger {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    6*Four.middle A B 4 + testProduct A B 4 4 +
      4*(mixed A B - Four.middle A B 4) + 4*(mixed B A - Four.middle A B 4) ≤
      7*averageTrace 4 4 (exp A) (exp B) := by
  obtain ⟨x,M,P,hr,hp,h⟩ := spectral ha hb
  have hm : Matches M P := h
  have hn := remainder_nonneg hp (show ∀ i, 0 < Real.exp (x i) from fun i => Real.exp_pos _)
  have ht := collect P (fun i => Real.exp (x i))
  rw [mean_eq hr hm,margin_total,diff_total,gap_three hr hm,gap_two hr hm,
    balanced_eq hr hm,ordered_eq hr hm] at ht
  linarith only [ht,hn]

end
end SharpBMV.EqualFour
