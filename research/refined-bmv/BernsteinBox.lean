import BernsteinLimits
import WordProjection

/-! Two successive univariate approximations recover mixed monomials
under an arbitrary algebraic functional. -/
namespace RefinedBMVShift
open Filter Finset
open scoped Topology
noncomputable section

def gridNode (l R : ℝ) (n i : ℕ) := (R-l)*meshPt n i+l
def gridWeight (l R : ℝ) (n i : ℕ) (x : ℝ) := bern n i ((x-l)/(R-l))

theorem gridNode_mem {l R : ℝ} (hl : l < R) (n i : ℕ) (hi : i ∈ range (n+1)) :
    gridNode l R n i ∈ Set.Icc l R := by
  have he : meshPt n i ≤ 1 := by
    by_cases h : n = 0
    · simp [h,meshPt]
    exact (div_le_one (by positivity : (0:ℝ) < n)).mpr
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
  have hn : 0 ≤ meshPt n i := by unfold meshPt; positivity
  unfold gridNode
  exact ⟨le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hl.le) hn),
    by linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl.le)]⟩

theorem gridAffine (a b : ℝ) (k : ℕ) (L : UniDual) :
    Tendsto (gridValue L (fun x => (a*x+b)^k)) atTop (𝓝 (L (fun x => (a*x+b)^k))) := by
  let c := fun j : ℕ => a^j * b^(k-j) * k.choose j
  have he : (fun x => (a*x+b)^k) = ∑ j ∈ range (k+1), c j • (fun x : ℝ => x^j) := by
    funext x
    rw [Finset.sum_apply, add_pow]
    exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, c, mul_pow]; ring
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]
  have ht := tendsto_finsetSum (range (k+1)) (fun j _ => (gridPower j L).const_mul (c j))
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold gridValue
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_apply, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem gridInterval {l R : ℝ} (hl : l < R) (k : ℕ) (L : UniDual) :
    Tendsto (fun n => ∑ i ∈ range (n+1), gridNode l R n i^k * L (gridWeight l R n i))
      atTop (𝓝 (L (fun x => x^k))) := by
  let U : UniDual :=
    { toFun := fun f => L (fun x => f ((x-l)/(R-l)))
      map_add' := fun _ _ => map_add L _ _
      map_smul' := fun _ _ => map_smul L _ _ }
  have he : U (fun x => ((R-l)*x+l)^k) = L (fun x => x^k) := by
    change L (fun x => ((R-l)*((x-l)/(R-l))+l)^k) = _
    simp_rw [mul_div_cancel₀ _ (sub_pos.mpr hl).ne', sub_add_cancel]
  rw [← he]
  exact gridAffine (R-l) l k U

def xyWeight (l R : ℝ) (n i m j : ℕ) : Tests :=
  fun z => gridWeight l R n i z.1 * gridWeight l R m j z.2

def tensorValue (l R : ℝ) (L : Functional) (f : Tests) (n m : ℕ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
    f (gridNode l R n i,gridNode l R m j) * L (xyWeight l R n i m j)

def gridConverges (l R : ℝ) (L : Functional) (f : Tests) : Prop :=
  ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 (L f)) ∧
    ∀ n, Tendsto (tensorValue l R L f n) atTop (𝓝 (g n))

theorem mon_converges {l R : ℝ} (hl : l < R) (L : Functional) (j k : ℕ) :
    gridConverges l R L (mon j k) := by
  let X : UniDual :=
    { toFun := fun f => L (fun z => f z.1 * z.2^k)
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext z
        simp [add_mul]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext z
        simp [mul_assoc] }
  refine ⟨_,gridInterval hl j X,fun n => ?_⟩
  unfold tensorValue
  apply tendsto_finsetSum
  intro i _
  let Y : UniDual :=
    { toFun := fun f => L (fun z => gridWeight l R n i z.1 * f z.2)
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext z
        simp [mul_add]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext z
        simp [mul_left_comm] }
  refine ((gridInterval hl k Y).const_mul (gridNode l R n i^j)).congr' ?_
  filter_upwards with m
  rw [Finset.mul_sum]
  exact sum_congr rfl fun q _ => by simp only [mon,mul_assoc]; rfl

#print axioms mon_converges
end
end RefinedBMVShift
