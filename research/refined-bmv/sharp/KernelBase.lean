import TriangleGroup

/-! Positivity under evaluating a decreasing family of kernels at the larger
of its two arguments. Proof by finite differences on the set of inputs. -/
namespace SharpBMV.Kernel
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def Gram (G : I → I → ℝ) :=
  ∀ f : I → ℝ, 0 ≤ ∑ i, ∑ j, G i j * (f i * f j)

def Good (K : I → I → ℝ) :=
  ∀ G : I → I → ℝ, Gram G → 0 ≤ ∑ i, ∑ j, G i j * K i j

theorem rank (u : I → ℝ) : Good (fun i j => u i * u j) :=
  fun _ h => h u

theorem Good.add {K L : I → I → ℝ} (h : Good K) (g : Good L) :
    Good (fun i j => K i j + L i j) := by
  intro G hg
  simp only [mul_add,sum_add_distrib]
  exact add_nonneg (h G hg) (g G hg)

theorem Good.mul {K : I → I → ℝ} (h : Good K) {r : ℝ} (hr : 0 ≤ r) :
    Good (fun i j => r * K i j) := by
  intro G hg
  simp only [mul_left_comm (G _ _) r,← mul_sum]
  exact mul_nonneg hr (h G hg)

theorem Good.scale {K : I → I → ℝ} (h : Good K) (u : I → ℝ) :
    Good (fun i j => u i * u j * K i j) := by
  intro G hg
  simp only [← mul_assoc]
  have hh : Gram (fun i j => G i j * u i * u j) := by
    intro f
    refine (hg (fun i => u i * f i)).trans_eq ?_
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  exact h _ hh

theorem Good.cut [DecidableEq I] {K : I → I → ℝ} (h : Good K) (s : Finset I) :
    Good (fun i j => if i ∈ s ∧ j ∈ s then K i j else 0) := by
  convert h.scale (fun i => if i ∈ s then 1 else 0) using 1
  funext i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj]

theorem max_kernel (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Ioc (0:ℝ) 1)
    (K : ℝ → I → I → ℝ) (ht : Good (K 1))
    (hd : ∀ u ∈ Set.Ioc (0:ℝ) 1, ∀ v ∈ Set.Ioc (0:ℝ) 1, u ≤ v →
      Good (fun i j => K u i j - K v i j)) :
    Good (fun i j => K (max (x i) (x j)) i j) := by
  classical
  have aux (s : Finset I) : ∀ v ∈ Set.Ioc (0:ℝ) 1, (∀ i ∈ s, x i ≤ v) →
      Good (fun i j => if i ∈ s ∧ j ∈ s then K (max (x i) (x j)) i j - K v i j else 0) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro v hv hle
      rcases s.eq_empty_or_nonempty with he|he
      · subst s; intro G _; simp
      obtain ⟨k,hk,hmax⟩ := s.exists_max_image x he
      have h₁ := ih (s.erase k) (erase_ssubset hk) (x k) (hx k)
        (fun i hi => hmax i (mem_of_mem_erase hi))
      have h₂ := (hd (x k) (hx k) v hv (hle k hk)).cut s
      convert h₁.add h₂ using 1
      funext i j
      by_cases hi : i ∈ s
      · by_cases hj : j ∈ s
        · by_cases hik : i = k
          · subst i; simp [hk,hj,max_eq_left (hmax j hj)]
          by_cases hjk : j = k
          · subst j; simp [hi,hk,max_eq_right (hmax i hi)]
          simp [hi,hj,hik,hjk]
        · simp [hj]
      · simp [hi]
  have h := aux univ 1 (by simp) (fun i _ => (hx i).2)
  simpa using h.add ht

theorem flow (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Ioc (0:ℝ) 1)
    (K L : ℝ → I → I → ℝ) (ht : Good (K 1))
    (hd : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ i j, HasDerivAt (fun z => K z i j) (-(L t i j)) t)
    (hl : ∀ t ∈ Set.Ioc (0:ℝ) 1, Good (L t)) :
    Good (fun i j => K (max (x i) (x j)) i j) := by
  refine max_kernel x hx K ht ?_
  intro u hu v hv huv G hg
  let f := fun t => ∑ i, ∑ j, G i j * K t i j
  have hf (t : ℝ) (h : t ∈ Set.Ioc (0:ℝ) 1) :
      HasDerivAt f (∑ i, ∑ j, G i j * (-(L t i j))) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hd t h i j).const_mul _
  have ha : AntitoneOn f (Set.Ioc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun t h => (hf t h).continuousAt.continuousWithinAt
    · exact fun t h => (hf t (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro t h
      rw [(hf t (interior_subset h)).deriv]
      simp only [mul_neg,sum_neg_distrib,neg_nonpos]
      exact hl t (interior_subset h) G hg
  simp only [mul_sub,sum_sub_distrib,sub_nonneg]
  exact ha hu hv huv

#print axioms flow
end
end SharpBMV.Kernel
