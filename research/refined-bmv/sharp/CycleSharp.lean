import Omitted

/-! The scalar surplus is symmetric. It suffices to know positivity after
grouping cycles with the same multiset of visited spectral labels. -/
namespace SharpBMV
open Finset Matrix NormedSpace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d m n : ℕ} {ι : Type} [Fintype ι]

def surplus (n : ℕ) (z : Fin m → ℝ) :=
  H n z / mass m n - geometric n z -
    factor n m * (Y ((n:ℝ)/(m-1:ℝ)) z / m - geometric n z)

def PositiveCycles (P : ι → CMatrix d) (m : ℕ) :=
  ∀ w : (Fin m → ι) → ℝ, (∀ f, 0 ≤ w f) →
    (∀ (f : Fin m → ι) (e : Equiv.Perm (Fin m)), w (f ∘ e) = w f) →
    0 ≤ ∑ f, w f * cycle P f

theorem of_individual {P : ι → CMatrix d} (h : ∀ f : Fin m → ι, 0 ≤ cycle P f) :
    PositiveCycles P m := by
  intro w hw _
  exact sum_nonneg fun f _ => mul_nonneg (hw f) (h f)

theorem surplus_perm (n : ℕ) (z : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    surplus n (z ∘ e) = surplus n z := by
  have hf : H n (z ∘ e) = H n z := by
    unfold H
    symm
    refine sum_bij' (fun k _ => k ∘ e) (fun k _ => k ∘ e.symm) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [mem]; exact (Equiv.sum_comp e k).trans (mem.mp hk)
    · intro k hk; rw [mem]; exact (e.symm.sum_comp k).trans (mem.mp hk)
    · intro k _; funext j; simp
    · intro k _; funext j; simp
    · intro k _
      exact congrArg Real.exp (Equiv.sum_comp e (fun l => K k l * z l)).symm
  have hg : geometric n (z ∘ e) = geometric n z := by
    simp only [geometric,Function.comp_apply,Equiv.sum_comp e z]
  have hy (r) : Y r (z ∘ e) = Y r z := by
    unfold Y omitExp
    simp only [Function.comp_apply,Equiv.sum_comp e z]
    exact Equiv.sum_comp e (fun j => Real.exp (r * ((∑ i, z i) - z j)))
  rw [surplus,surplus,hf,hg,hy]

theorem surplus_identity {A B : CMatrix d} {x : ι → ℝ} {P : ι → CMatrix d}
    (h : Resolves A (exp B) x P) (hm : 0 < m) (n : ℕ) :
    averageTrace n m (exp A) (exp B) - testProduct A B n m -
      factor n m * (omitted A (exp B) ((n:ℝ)/(m-1:ℝ)) (m-1) - testProduct A B n m) =
    ∑ f : Fin m → ι, surplus n (x ∘ f) * cycle P f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [expanded_mean h,expanded_product h, Nat.succ_sub_one,expanded_omit h,← sum_sub_distrib,
    ← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  unfold surplus
  rw [Nat.cast_succ]
  ring

def sharpCoeff (n m : ℕ) := (m:ℝ)*(m-1:ℝ)/(2*(n+m-1:ℝ))

theorem sharp_bound {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {x : ι → ℝ} {P : ι → CMatrix d} (h : Resolves A (exp B) x P)
    (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m) (hp : PositiveCycles P m) :
    testProduct A B n m + sharpCoeff n m * commutatorGap A B n m ≤
      averageTrace n m (exp A) (exp B) := by
  have hw := hp (fun f => surplus n (x ∘ f)) (fun _ => sub_nonneg.mpr (scalar_sharp hn hm hl _))
    (fun f e => surplus_perm n (x ∘ f) e)
  rw [← surplus_identity h (by omega : 0 < m)] at hw
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hf : 0 ≤ factor n m := by
    unfold factor probZero
    have : 0 < (m:ℝ)-1 := by linarith
    rw [add_sub_assoc]
    positivity
  have he : sharpCoeff n m = factor n m / 2 := by
    unfold sharpCoeff factor probZero
    rw [mul_div_assoc',div_div,mul_comm _ (2:ℝ)]
  rw [he]
  linarith only [hw,mul_le_mul_of_nonneg_left (omitted_bound hm ha hb n) hf]

#check sharp_bound
#print axioms sharp_bound
end
end SharpBMV
