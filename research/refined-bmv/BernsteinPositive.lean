import BernsteinBox
import AlgebraicReduction

/-! Countably many scalar signs suffice for the entire positive planar
projection. The two grid limits are taken successively. -/
namespace RefinedBMVShift
open Filter Finset Set
open scoped Topology
noncomputable section
variable {l R : ℝ} {L : Functional}

theorem grid_fin {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → Tests)
    (h : ∀ i, gridConverges l R L (f i)) :
    gridConverges l R L (∑ i ∈ s, c i • f i) := by
  choose g hg hk using h
  refine ⟨fun n => ∑ i ∈ s, c i * g i n, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact tendsto_finsetSum s (fun i _ => (hg i).const_mul (c i))
  · intro n
    refine (tendsto_finsetSum s (fun i _ => (hk i n).const_mul (c i))).congr' ?_
    filter_upwards with m
    unfold tensorValue
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm (s := s)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem ridge_expansion (s : ℝ) (n : ℕ) :
    lineMon (s,n) = ∑ j ∈ range (n+1), (s^j*(n.choose j:ℝ)) • mon j (n-j) := by
  funext z
  simp only [lineMon, add_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, mul_pow]
  exact Finset.sum_congr rfl fun j _ => by ring

def boxTerm (l R : ℝ) (α β γ δ : ℕ) : Tests :=
  fun z => (z.1-l)^α*(R-z.1)^β*(z.2-l)^γ*(R-z.2)^δ

def boxSigns (l R : ℝ) (L : Functional) : Prop :=
  ∀ α β γ δ : ℕ, 0 ≤ L (boxTerm l R α β γ δ)

theorem bernWeight_pos (hl : l < R) (hs : boxSigns l R L) (n i m j : ℕ) :
    0 ≤ L (xyWeight l R n i m j) := by
  have hd := sub_pos.mpr hl
  let c := ((n.choose i : ℝ)/(R-l)^i/(R-l)^(n-i)) *
    ((m.choose j : ℝ)/(R-l)^j/(R-l)^(m-j))
  have he : xyWeight l R n i m j = c • boxTerm l R i (n-i) j (m-j) := by
    funext z
    have ht (x : ℝ) : 1-(x-l)/(R-l) = (R-x)/(R-l) := by field_simp; ring
    simp only [xyWeight, gridWeight, bern, ht, div_pow, Pi.smul_apply, smul_eq_mul, boxTerm, c]
    ring
  rw [he, map_smul, smul_eq_mul]
  exact mul_nonneg (by unfold c; positivity) (hs _ _ _ _)

theorem grid_nonneg (hl : l < R) (hs : boxSigns l R L) {f : Tests}
    (hf : gridConverges l R L f) (hp : ∀ z ∈ Icc l R ×ˢ Icc l R, 0 ≤ f z) :
    0 ≤ L f := by
  obtain ⟨g,hg,hg'⟩ := hf
  apply ge_of_tendsto hg
  filter_upwards with n
  apply ge_of_tendsto (hg' n)
  filter_upwards with m
  exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    mul_nonneg (hp _ ⟨gridNode_mem hl n i hi,gridNode_mem hl m j hj⟩) (bernWeight_pos hl hs _ _ _ _)

theorem positive_of_signs {d : ℕ} {e a : ℝ → Fin d → ℝ} (hl : l < R)
    (hs : boxSigns l R L) (he : ∀ s n, L (lineMon (s,n)) = traceMoment e a (s,n)) :
    boxPositive l R e a := by
  intro c hc
  have ht (q : ℝ × ℕ) : gridConverges l R L (lineMon q) := by
    obtain ⟨s,n⟩ := q
    rw [ridge_expansion]
    exact grid_fin _ _ _ fun _ => mon_converges hl L _ _
  have hh := grid_nonneg hl hs (grid_fin c.support (fun q => c q) lineMon ht)
    (fun z hz => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc z hz)
  rw [map_sum] at hh
  have eq (q : ℝ × ℕ) : L (lineMon q) = traceMoment e a q := he _ _
  simpa only [map_smul, smul_eq_mul, eq] using hh

#print axioms positive_of_signs
end
end RefinedBMVShift
