import CrossingTails

/-! One rotation for all internal and crossing triples, with losses
controlled by the number of possible coordinate defects. -/

namespace Erdos142.CrossingRotation
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

private def middle (j : Fin 3) : ℤ := if j=1 then 2 else -1
private lemma single : ∀ x y z : Fin 3,
    3*(if y≠x then (1:ℤ) else 0) ≤ middle y-middle x+
      6*(if (x.val:ℤ)+z.val-2*y.val≠0 then 1 else 0) := by decide

private lemma digit_change (x y z : Fin n → Fin 3) :
    3*(support (ternary y-ternary x):ℤ)≤ score y-score x+6*(support (carry x y z):ℤ) := by
  have sumform (v : Fin n → ℤ) : (support v:ℤ)=∑ i, if v i≠0 then 1 else 0 := by
    simp [support,Finset.sum_ite]
  change _ ≤ (∑ i,middle (y i))-(∑ i,middle (x i))+_
  simp only [sumform,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_le_sum; intro i _
  have e : (ternary y-ternary x) i≠0 ↔ y i≠x i := by
    simp only [Pi.sub_apply,ternary,ne_eq,Fin.ext_iff]; omega
  have c : carry x y z i=((x i).val:ℤ)+(z i).val-2*((y i).val:ℤ) := by
    simp [carry,ternary]; ring
  simpa only [e,c] using single (x i) (y i) (z i)

def sparseWords (n j : ℕ) := univ.filter (fun w : Fin n → Fin 5 => support (digits w)≤j)
def stepSet (G : Finset ℤ) (h : Fin n → ℤ) (j : ℕ) : Finset ℤ :=
  ((G ×ˢ sparseWords n j).image (fun p => p.1+value h (digits p.2))).erase 0
noncomputable def deleted (V : Finset (Fin n → ℤ)) (s t : ℕ) := exceptional n t ∪ denseExceptions V s

theorem deleted_bound (V : Finset (Fin n → ℤ)) (s t : ℕ) (ht : 0<t) :
    ((deleted V s t).card:ℚ) ≤ (3:ℚ)^n*(8*n/(9*(t:ℚ)^2)+2*V.card*(24/25:ℚ)^s) := by
  have low : 9*(t:ℚ)^2*((exceptional n t).card:ℚ)≤8*n*(3:ℚ)^n := by
    exact_mod_cast exceptional_bound n t
  have cost : ((exceptional n t).card:ℚ)≤8*n*(3:ℚ)^n/(9*(t:ℚ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr; linarith only [low]
  have ub : ((deleted V s t).card:ℚ)≤((exceptional n t).card:ℚ)+(denseExceptions V s).card := by
    exact_mod_cast card_union_le (exceptional n t) (denseExceptions V s)
  calc
    _ ≤ 8*n*(3:ℚ)^n/(9*(t:ℚ)^2) + 2*V.card*3^n*(24/25:ℚ)^s := ub.trans (add_le_add cost (dense_bound V s))
    _ = _ := by ring

/-- Both sets may be computed from just centres and axes. -/
theorem rotate_crossings (G : Finset ℤ) (h : Fin n → ℤ) (V : Finset (Fin n → ℤ))
    (s t : ℕ) {r : ℝ} (hr : 0≤r) (budget : ((stepSet G h (t+2*s)).card:ℝ)*(2*r)<1) :
    ∃ α : UnitAddCircle, ∀ (a b c k : ℤ) (x y z : Fin n → Fin 3),
      b-a∈G → carry x y z∈V → k≠0 →
      b+value h (ternary y)=a+value h (ternary x)+k →
      c+value h (ternary z)=b+value h (ternary y)+k →
      dist (k • α) 0≤r → x∈deleted V s t ∨ y∈deleted V s t ∨ z∈deleted V s t := by
  classical
  obtain ⟨α,sep⟩ := avoid_spectrum _ (notMem_erase _ _) hr budget
  refine ⟨α,?_⟩
  intro a b c k x y z gap member kn first _ close
  by_contra! none
  have small : support (carry x y z)≤ s := by
    by_contra! big
    rcases dense_hit V s x y z member big with hit|hit|hit
    · exact none.1 (mem_union_right _ hit)
    · exact none.2.1 (mem_union_right _ hit)
    · exact none.2.2 (mem_union_right _ hit)
  have typical (w : Fin n → Fin 3) (no : w∉deleted V s t) : |2*score w|≤3*(t:ℤ) := by
    have miss : w∉exceptional n t := fun e => no (mem_union_left _ e)
    simpa [exceptional] using miss
  have X := (abs_le.mp (typical x none.1)).1
  have Y := (abs_le.mp (typical y none.2.1)).2
  have d := digit_change x y z
  let u := ternary y-ternary x
  have low : support u≤t+2*s := by dsimp [u]; omega
  have box : Box 2 u := by
    intro i; have := ternary_box x i; have := ternary_box y i
    change -2≤ternary y i-ternary x i ∧ ternary y i-ternary x i≤2; omega
  let w (i : Fin n) : Fin 5 := ⟨(u i+2).toNat,by have := box i; omega⟩
  have repr : digits w=u := by funext i; have := box i; dsimp [w,digits]; omega
  have step : b-a+value h u=k := by dsimp [u]; rw [map_sub]; omega
  have tracked : k∈stepSet G h (t+2*s) := mem_erase.mpr ⟨kn,mem_image.mpr
    ⟨(b-a,w),mem_product.mpr ⟨gap,mem_filter.mpr ⟨mem_univ _,repr.symm ▸ low⟩⟩,by simpa [repr] using step⟩⟩
  exact (not_lt_of_ge close) (sep k tracked)

def centreSteps (B : Finset ℤ) := (B ×ˢ B).image (fun p => p.2-p.1)
def centreDefects (B : Finset ℤ) := ((B ×ˢ B) ×ˢ B).image (fun p => 2*p.1.2-p.1.1-p.2)
private def nine (w : Fin n → Fin 9) (i : Fin n) : ℤ := (w i).val-4
def possibleCarries (B : Finset ℤ) (h : Fin n → ℤ) :=
  ((univ : Finset (Fin n → Fin 9)).image nine).filter (fun v => value h v∈centreDefects B)

theorem carry_card_of_injective (B : Finset ℤ) (h : Fin n → ℤ)
    (inj : ∀ x y,Box 4 x → Box 4 y → value h x=value h y → x=y) :
    (possibleCarries B h).card≤B.card^3 := by
  have boxed (v) (hv : v∈possibleCarries B h) : Box 4 v := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    intro i; have := (w i).isLt; dsimp [nine]; omega
  have cnt := card_le_card_of_injOn (s:=possibleCarries B h) (t:=centreDefects B) (value h)
    (fun v hv => (mem_filter.mp hv).2) (fun v hv w hw eq => inj _ _ (boxed _ hv) (boxed _ hw) eq)
  exact cnt.trans ((card_image_le).trans_eq (by simp [pow_succ] : ((B ×ˢ B) ×ˢ B).card=B.card^3))

lemma carry_mem {B : Finset ℤ} {h : Fin n → ℤ} {a b c k : ℤ} {x y z : Fin n → Fin 3}
    (ha : a∈B) (hb : b∈B) (hc : c∈B)
    (first : b+value h (ternary y)=a+value h (ternary x)+k)
    (second : c+value h (ternary z)=b+value h (ternary y)+k) : carry x y z∈possibleCarries B h := by
  have bd : Box 4 (carry x y z) := by
    intro i; have := ternary_box x i; have := ternary_box y i; have := ternary_box z i
    change -4≤ternary x i+ternary z i-ternary y i-ternary y i ∧
      ternary x i+ternary z i-ternary y i-ternary y i≤4; omega
  let w (i : Fin n) : Fin 9 := ⟨(carry x y z i+4).toNat,by have := bd i; omega⟩
  have repr : nine w=carry x y z := by funext i; have := bd i; dsimp [nine,w]; omega
  have defEq : 2*b-a-c=value h (carry x y z) := by simp only [carry,map_add,map_sub]; omega
  exact mem_filter.mpr ⟨mem_image.mpr ⟨w,mem_univ _,repr⟩,mem_image.mpr
    ⟨((a,b),c),mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,defEq⟩⟩

/-- A common rotation and a common word deletion set for the whole family.
The hypotheses on the spectrum and all terms of the loss estimate are
functions only of the axes, centres and two freely chosen cutoffs. -/
theorem family_cover (B : Finset ℤ) (h : Fin n → ℤ) (s t m : ℕ) (ht : 0<t)
    (budget : (stepSet (centreSteps B) h (t+2*s)).card<4*m) :
    ∃ (E : Finset (Fin n → Fin 3)) (α : UnitAddCircle),
      (E.card:ℚ) ≤ (3:ℚ)^n*(8*n/(9*(t:ℚ)^2)+2*(possibleCarries B h).card*(24/25:ℚ)^s) ∧
      ∀ a∈B,∀ b∈B,∀ c∈B,∀ (x y z : Fin n → Fin 3) (k : ℤ), k≠0 →
        b+value h (ternary y)=a+value h (ternary x)+k →
        c+value h (ternary z)=b+value h (ternary y)+k →
        dist (k • α) 0≤1/(8*(m:ℝ)) → x∈E ∨ y∈E ∨ z∈E := by
  classical
  have hm : 0 < m := by omega
  have cut : ((stepSet (centreSteps B) h (t+2*s)).card:ℝ)*(2*(1/(8*(m:ℝ))))<1 := by
    have bd : ((stepSet (centreSteps B) h (t+2*s)).card:ℝ)<4*m := by exact_mod_cast budget
    field_simp; linarith
  obtain ⟨α,ok⟩ := rotate_crossings (centreSteps B) h (possibleCarries B h) s t (by positivity) cut
  refine ⟨_,α,deleted_bound _ _ _ ht,?_⟩
  intro a ha b hb c hc x y z k kn first second short
  exact ok a b c k x y z (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    (carry_mem ha hb hc first second) kn first second short

end Erdos142.CrossingRotation
