import FourKernel

/-! Exact identity on all orderings, including repeated eigenvalues. -/
namespace SharpBMV.Four
open Finset Kernel
noncomputable section
variable {I : Type} [Fintype I]

def major (a b c : ℝ) :=
  if b < a ∧ c < a then a^4 * remK (b/a) (c/a) else 0

def part (a b c : ℝ) := minor a b c + major a b c

theorem major_good {a : ℝ} (ha : 0 < a) (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    Good (fun i j => major a (u i) (u j)) := by
  classical
  let v := fun i => min (u i / a) 1
  have hv (i) : v i ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨lt_min (div_pos (hu i) ha) zero_lt_one,min_le_right _ _⟩
  have h := ((rem_good v hv).mul (r:=a^4) (by positivity)).cut
    (univ.filter fun i => u i < a)
  convert h using 1
  funext i j
  simp only [major,mem_filter,mem_univ,true_and]
  split
  · next hi =>
      rw [show v i = u i/a from min_eq_left ((div_le_one ha).mpr hi.1.le),
          show v j = u j/a from min_eq_left ((div_le_one ha).mpr hi.2.le)]
  · rfl

theorem part_good {a : ℝ} (ha : 0 < a) (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    Good (fun i j => part a (u i) (u j)) :=
  (minor_good ha u hu).add (major_good ha u hu)


theorem part_swap (a b c : ℝ) : part a b c = part a c b := by
  have he (t x y : ℝ) : profile t x y = profile t y x := by unfold profile; ring
  have hm : rel (a/b) (a/c) = rel (a/c) (a/b) := by unfold rel; rw [min_comm,max_comm]
  have hr : remK (b/a) (c/a) = remK (c/a) (b/a) := by
    unfold remK
    rw [max_comm]
    ring
  unfold part major minor
  rw [max_comm,he _ (a/b),hm,hr]
  simp only [and_comm,mul_assoc,mul_left_comm,mul_comm]

set_option maxHeartbeats 1600000 in
private theorem identity_one {x y : ℝ} (h : 0 < x) (h' : x ≤ 1) (g : y ≤ x) :
    poly 1 x y = remK x y + y*(1-y)*(x-y)*(5*x-x^3+y*phi x) := by
  have hq : 0 < q x := by unfold q; nlinarith
  rw [remK,max_eq_left g,z,show q x*q y*((1-x)*(1-x)/q x*(1+3/x)) =
      q y*(1-x)^2*(1+3/x) by field_simp]
  unfold poly w q phi
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem ordered {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b ≤ a) (g : c ≤ b) :
    poly a b c = part a b c + part b c a + part c a b := by
  have hl : minor a b c = 0 := by
    unfold minor
    split
    · next h' => rw [le_antisymm h'.1 h]; simp
    · rfl
  have hm : minor b c a = 0 := by
    unfold minor
    split
    · next h' => rw [le_antisymm h'.1 g]; simp
    · rfl
  have hh : major b c a = 0 := by simp [major,not_lt.mpr h]
  have hi : major c a b = 0 := by simp [major,not_lt.mpr (g.trans h)]
  have he : minor c a b = c*(a-c)*(b-c)*(5*b-b^3/a^2+c*phi (b/a)) := by
    rw [minor,if_pos ⟨g.trans h,g⟩,rel_inv hc ha hb,rel,max_eq_left h,min_eq_right h,
      max_eq_right (div_le_div_of_nonneg_left hc.le hb h),profile]
    field_simp
    ring
  rw [part,part,part,hl,hm,hh,hi,he,zero_add,zero_add,add_zero,add_zero]
  rcases h.eq_or_lt with h|h
  · subst b
    simp only [major,lt_self_iff_false,false_and,if_false,zero_add,div_self ha.ne']
    unfold poly phi
    field_simp
    ring
  rw [major,if_pos ⟨h,g.trans_lt h⟩]
  have ht := identity_one (div_pos hb ha) ((div_le_one ha).mpr h.le)
    (div_le_div_of_nonneg_right g ha.le)
  have hf : poly a b c = a^4*poly 1 (b/a) (c/a) := by
    unfold poly
    field_simp
  rw [hf,ht,mul_add]
  congr 1
  field_simp

theorem split_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    poly a b c = part a b c + part b c a + part c a b := by
  have rot (x y z : ℝ) : poly x y z = poly y z x := by unfold poly; ring
  have sw (x y z : ℝ) : poly x y z = poly x z y := by unfold poly; ring
  rcases le_total b a with h|h
  · rcases le_total c b with g|g
    · exact ordered ha hb hc h g
    rcases le_total c a with k|k
    · rw [sw,ordered ha hc hb k g,part_swap a,part_swap b,part_swap c]
      ring
    rw [rot,rot b,ordered hc ha hb k h]
    ring
  rcases le_total c a with g|g
  · rw [rot,sw b,ordered hb ha hc h g,part_swap a,part_swap b,part_swap c]
    ring
  rcases le_total c b with k|k
  · rw [rot,ordered hb hc ha k g]
    ring
  rw [rot,rot b,sw c,ordered hc hb ha k h,part_swap a,part_swap b,part_swap c]
  ring


end
end SharpBMV.Four
