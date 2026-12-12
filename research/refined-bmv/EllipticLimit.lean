import FinitePinching

/-! Pass from elliptic tests to the degenerate vertical curvature.
The atoms can move with the aspect ratio. They do not have to be labeled
consistently, and no eigenvalue perturbation theorem is used. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Set Filter Topology
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

def horizontal (z : ℝ × ℝ) (i : PowerIndex) : ℝ :=
  i.1^2 * (i.2.2:ℝ) * ((i.2.2:ℝ)-1) * (i.1*z.1+i.2.1*z.2)^(i.2.2-2)

def elliptic (u : ℝ) (z : ℝ × ℝ) (i : PowerIndex) :=
  curvature z i + u^2 * horizontal z i

def EllipticPinching (d : ℕ) : Prop :=
  ∀ (x : Fin d → ℝ) (B : CMatrix d), B.PosDef →
    ∃ l R : ℝ, 0 < l ∧ 0 < R ∧ (∀ i, exp (x i) ∈ Icc l R) ∧
    ∀ u : ℝ, 0 < u → ∃ q : Fin d → ↥(box l R),
      ∀ c : PowerIndex →₀ ℝ,
        (∀ z ∈ box l R, 0 ≤ Finsupp.linearCombination ℝ (elliptic u z) c) →
          0 ≤ Finsupp.linearCombination ℝ
            (defect x B (fun i => (q i).val.1) (fun i => (q i).val.2)) c

private theorem compensate {l R : ℝ} (c : PowerIndex →₀ ℝ)
    (hc : ∀ z ∈ box l R, 0 ≤ Finsupp.linearCombination ℝ (curvature z) c) :
    ∃ C : ℝ, ∀ u : ℝ, ∀ z ∈ box l R, 0 ≤ Finsupp.linearCombination ℝ (elliptic u z)
      (c + (u^2*C) • Finsupp.single (0,1,2) (1:ℝ)) := by
  let f := fun z => Finsupp.linearCombination ℝ (horizontal z) c
  have hf : Continuous f := by
    simp only [f,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,horizontal]
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (box l R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C/2, fun u z hz => ?_⟩
  have hh : 0 ≤ f z+C := by
    have ht := hC z hz
    rw [norm_eq_abs] at ht
    linarith [neg_le_abs (f z)]
  have he : Finsupp.linearCombination ℝ (elliptic u z) c =
      Finsupp.linearCombination ℝ (curvature z) c + u^2 * f z := by
    simp only [f,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,elliptic,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb : elliptic u z (0,1,2) = 2 := by norm_num [elliptic,curvature,horizontal]
  rw [map_add, map_smul, Finsupp.linearCombination_single, hb, he, smul_eq_mul, smul_eq_mul]
  linarith [hc z hz, mul_nonneg (sq_nonneg u) hh]

theorem finite_of_elliptic (h : EllipticPinching d) : FinitePinching d := by
  intro x B hB
  obtain ⟨l,R,hl,hR,hs,H⟩ := h x B hB
  let X := Fin d → ↥(box l R)
  have : CompactSpace ↥(box l R) := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let u := fun n : ℕ => 1/((n:ℝ)+1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q hq using fun n => H (u n) (by unfold u; positivity)
  obtain ⟨Q,φ,hφ,hQ⟩ := CompactSpace.tendsto_subseq q
  let D := fun (p : X) => defect x B (fun i => (p i).val.1) (fun i => (p i).val.2)
  refine ⟨_,_,l,R,hl,hR,hs,fun i => (Q i).property,?_⟩
  intro c hc
  obtain ⟨C,hC⟩ := compensate c hc
  let g := fun (p : X) => Finsupp.linearCombination ℝ (D p) c
  have hg : Continuous g := by
    simp only [g,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,D,defect]
    fun_prop
  let b := fun p : X => D p (0,1,2)
  have hb : Continuous b := by unfold b D defect; fun_prop
  have ha := (hg.continuousAt.tendsto.comp hQ).add
    ((((hu.comp hφ.tendsto_atTop).pow 2).mul_const C).mul (hb.continuousAt.tendsto.comp hQ))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at ha
  change 0 ≤ g Q
  apply ge_of_tendsto ha
  refine Eventually.of_forall fun n => ?_
  have hh := hq (φ n) _ (hC (u (φ n)))
  rw [map_add,map_smul,Finsupp.linearCombination_single,one_smul,smul_eq_mul] at hh
  exact hh

theorem general_of_elliptic (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : Matrix.IsHermitian H) (hK : Matrix.IsHermitian K)
    (h : EllipticPinching d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_finite d n m hd hn hm H K hH hK (finite_of_elliptic h)

#print axioms finite_of_elliptic
#print axioms general_of_elliptic
end
end RefinedBMVShift
