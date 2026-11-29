import CrossingRotation

/-! A linear certificate can hit exponentially many crossing defects at once. -/

namespace Erdos142.CrossingRotation
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

def dot (g : Fin n → ℚ) (v : Fin n → ℤ) : ℚ := ∑ i,g i*(v i:ℚ)
def energy (g : Fin n → ℚ) : ℚ := ∑ i,(g i)^2
def outliers (g : Fin n → ℚ) (L : ℚ) :=
  univ.filter (fun w : Fin n → Fin 3 => L≤|4*dot g (ternary w)|)

theorem projected_variance (g : Fin n → ℚ) :
    3*(∑ w : Fin n → Fin 3,(dot g (ternary w))^2)=2*(3:ℚ)^n*energy g := by
  induction n with
  | zero => simp [dot,energy]
  | succ n ih =>
    let f (i : Fin n) := g i.succ
    have split (j : Fin 3) (w : Fin n → Fin 3) :
        dot g (ternary (Fin.cons j w))=g 0*((j.val:ℚ)-1)+dot f (ternary w) := by
      simp [dot,ternary,f,Fin.sum_univ_succ]
    have per (r u : ℚ) : (u*(-1)+r)^2+(u*0+r)^2+(u*1+r)^2=3*r^2+2*u^2 := by ring
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp, Fintype.sum_prod_type_right]
    change 3*(∑ w : Fin n → Fin 3,∑ j : Fin 3,(dot g (ternary (Fin.cons j w)))^2)=_
    have each (w : Fin n → Fin 3) : (∑ j : Fin 3,(dot g (ternary (Fin.cons j w)))^2)=
        3*(dot f (ternary w))^2+2*(g 0)^2 := by
      simp only [Fin.sum_univ_three,split]; norm_num; ring
    simp_rw [each]; rw [sum_add_distrib,←mul_sum,ih f]
    have es : energy g=(g 0)^2+energy f := by simp [energy,f,Fin.sum_univ_succ]
    rw [es]; simp [pow_succ]; ring

theorem outlier_bound (g : Fin n → ℚ) {L : ℚ} (pos : 0<L) :
    ((outliers g L).card:ℚ) ≤ (3:ℚ)^n*(32*energy g/(3*L^2)) := by
  have point (w) (hw : w∈outliers g L) : L^2≤16*(dot g (ternary w))^2 := by
    have e := (mem_filter.mp hw).2
    have h := sq_le_sq' (by have := abs_nonneg (4*dot g (ternary w)); linarith) e
    rw [sq_abs] at h; nlinarith only [h]
  have total : ((outliers g L).card:ℚ)*L^2≤16*(∑ w : Fin n → Fin 3,(dot g (ternary w))^2) := by
    calc
      _ = ∑ _w∈outliers g L,L^2 := by simp
      _ ≤ ∑ w∈outliers g L,16*(dot g (ternary w))^2 := sum_le_sum point
      _ ≤ ∑ w : Fin n → Fin 3,16*(dot g (ternary w))^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = _ := by rw [←mul_sum]
  rw [←mul_div_assoc]; apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [total,projected_variance g]

theorem projected_hit (g : Fin n → ℚ) (L : ℚ) (x y z : Fin n → Fin 3)
    (separate : L≤|dot g (carry x y z)|) : x∈outliers g L ∨ y∈outliers g L ∨ z∈outliers g L := by
  have eq : dot g (carry x y z)=dot g (ternary x)+dot g (ternary z)-2*dot g (ternary y) := by
    simp only [dot,carry,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,mul_sub,mul_add,
      sum_sub_distrib,sum_add_distrib]; ring
  by_contra! none
  have small (w) (no : w∉outliers g L) : -L<4*dot g (ternary w) ∧ 4*dot g (ternary w)<L := by
    apply abs_lt.mp; simpa [outliers] using no
  have X := small x none.1; have Y := small y none.2.1; have Z := small z none.2.2
  rw [eq,le_abs] at separate; rcases separate with h|h <;> linarith

/-- All carries separated by a single certificate can be removed from the
finite list, with a cost independent of their number. -/
theorem certificate_cover (B : Finset ℤ) (h : Fin n → ℤ) (g : Fin n → ℚ)
    {L : ℚ} (pos : 0<L) (s t m : ℕ) (ht : 0<t)
    (budget : (stepSet (centreSteps B) h (t+2*s)).card<4*m) :
    let V := (possibleCarries B h).filter (fun v => |dot g v|<L)
    ∃ (E : Finset (Fin n → Fin 3)) (α : UnitAddCircle),
      (E.card:ℚ) ≤ (3:ℚ)^n*(8*n/(9*(t:ℚ)^2)+2*V.card*(24/25:ℚ)^s+32*energy g/(3*L^2)) ∧
      ∀ a∈B,∀ b∈B,∀ c∈B,∀ (x y z : Fin n → Fin 3) (k : ℤ), k≠0 →
        b+value h (ternary y)=a+value h (ternary x)+k →
        c+value h (ternary z)=b+value h (ternary y)+k →
        dist (k • α) 0≤1/(8*(m:ℝ)) → x∈E ∨ y∈E ∨ z∈E := by
  classical
  intro V
  have hm : 0 < m := by omega
  have cut : ((stepSet (centreSteps B) h (t+2*s)).card:ℝ)*(2*(1/(8*(m:ℝ))))<1 := by
    have h' : ((stepSet (centreSteps B) h (t+2*s)).card:ℝ)<4*(m:ℝ) := by exact_mod_cast budget
    field_simp; linarith
  obtain ⟨α,avoid⟩ := rotate_crossings (centreSteps B) h V s t (by positivity) cut
  let E := deleted V s t ∪ outliers g L
  have bound : (E.card:ℚ)≤((deleted V s t).card:ℚ)+(outliers g L).card := by
    exact_mod_cast card_union_le (deleted V s t) (outliers g L)
  refine ⟨E,α,(bound.trans (add_le_add (deleted_bound V s t ht) (outlier_bound g pos))).trans_eq (by ring),?_⟩
  intro a ha b hb c hc x y z k kn first second close
  by_cases sep : L≤|dot g (carry x y z)|
  · rcases projected_hit g L x y z sep with hit|hit|hit
    · exact Or.inl (mem_union_right _ hit)
    · exact Or.inr (Or.inl (mem_union_right _ hit))
    · exact Or.inr (Or.inr (mem_union_right _ hit))
  · have member := carry_mem ha hb hc first second
    rcases avoid a b c k x y z (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
      (mem_filter.mpr ⟨member,lt_of_not_ge sep⟩) kn first second close with hit|hit|hit
    · exact Or.inl (mem_union_left _ hit)
    · exact Or.inr (Or.inl (mem_union_left _ hit))
    · exact Or.inr (Or.inr (mem_union_left _ hit))

end Erdos142.CrossingRotation
