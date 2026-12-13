import EqualFlow
import EqualPair

/-! Pair the derivative against all spectral cycles before taking its sign. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

variable {P : I → CMatrix d} {x : I → ℝ}

private theorem rate_nonneg (hp : ∀ i, (P i).PosSemidef) (hx : ∀ i, 0 < x i)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ total P (fun i j k l => rate (x i) (x j) (x k) (x l) t) := by
  let w := fun i => weight (x i) t
  let y := fun i => point (x i) t
  have hw (i) : 0 < w i := weight_pos (hx i) ht
  have hy (i) : 0 < y i := mul_pos (hx i) (hw i)
  have h := opposite hp (fun i k => 5 * w i * w k * (y i+y k))
    (fun i k => by have := hw i; have := hw k; have := hy i; have := hy k; positivity)
    (fun i k j => w j * feature (y i) (y k) (y j))
  convert h using 2
  funext i j k l
  unfold rate blockRate w y
  ring

theorem remainder_nonneg (hp : ∀ i, (P i).PosSemidef) (hx : ∀ i, 0 < x i) :
    0 ≤ total P (fun i j k l => rem (x i) (x j) (x k) (x l)) := by
  let f := fun t => total P (fun i j k l => value (x i) (x j) (x k) (x l) t)
  let g := fun t i j k l => rate (x i) (x j) (x k) (x l) t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (-(total P (g t) + total P (g t))) t := by
    have h := HasDerivAt.fun_sum (u := univ) (fun i (_ : i ∈ univ) =>
      HasDerivAt.fun_sum (u := univ) (fun j (_ : j ∈ univ) =>
      HasDerivAt.fun_sum (u := univ) (fun k (_ : k ∈ univ) =>
      HasDerivAt.fun_sum (u := univ) (fun l (_ : l ∈ univ) =>
        (value_diff (hx i) (hx j) (hx k) (hx l) ht).const_mul
          (tau (P i) (P j) (P k) (P l))))))
    rw (occs := .pos [2]) [← rotate P (g t)]
    exact h.congr_deriv (by simp only [total,g,mul_neg,mul_add,sum_neg_distrib,sum_add_distrib])
  have hm : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t h => (hd t h).continuousAt.continuousWithinAt
    · exact fun t h => (hd t (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro t h
      have ht : 0 ≤ t := interior_subset h
      rw [(hd t ht).deriv]
      have hg : 0 ≤ total P (g t) := rate_nonneg hp hx ht
      exact neg_nonpos.mpr (add_nonneg hg hg)
  have hl : Tendsto f atTop (𝓝 0) := by
    have h := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      tendsto_finsetSum univ fun k _ => tendsto_finsetSum univ fun l _ =>
      (value_limit (hx i) (hx j) (hx k) (hx l)).const_mul (tau (P i) (P j) (P k) (P l))
    simp only [mul_zero,sum_const_zero] at h
    exact h
  have he : 0 ≤ f 0 := le_of_tendsto hl (eventually_atTop.2 ⟨0, fun t ht => hm (by simp) ht ht⟩)
  simpa only [f,value,weight,point,zero_mul,add_zero,div_one,mul_one,one_mul] using he

/-- The correction left after the resolvent deformation is also nonnegative. -/
def margin (P : I → CMatrix d) (x : I → ℝ) :=
  total P (fun i _ k _ => 5*x i*x k*(x i-x k)^2)

theorem margin_nonneg (hp : ∀ i, (P i).PosSemidef) (hx : ∀ i, 0 < x i) :
    0 ≤ margin P x := by
  have h := opposite hp (fun i k => 5*x i*x k*(x i-x k)^2)
    (fun i k => by have := hx i; have := hx k; positivity) (fun _ _ _ => 1)
  simpa only [one_mul,mul_one,margin] using h

def diff (P : I → CMatrix d) (x : I → ℝ) :=
  total P (fun i j k l => (x i^2-x j^2)*(x l^2-x k^2))

theorem diff_nonneg (hp : ∀ i, (P i).PosSemidef) (x : I → ℝ) :
    0 ≤ diff P x := adjacent hp (fun i j => x i^2-x j^2)

end
end SharpBMV.EqualFour
