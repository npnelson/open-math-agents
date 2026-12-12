import KernelSmall

/-! A symmetric function of three positive numbers as a cyclic sum of
positive kernels with one number fixed. -/
namespace SharpBMV.Kernel
open Finset
noncomputable section
variable {I : Type} [Fintype I]

open Triangle

def remainder (x y : ℝ) :=
  F 1 x 0 * F 1 y 0 + (x^2*y^2)*curve (max x y) x y/4

def high (a b c : ℝ) :=
  if b < a ∧ c < a then a^6 * remainder (b/a) (c/a) else 0

def part (a b c : ℝ) := low a b c + high a b c

theorem remainder_good (u : I → ℝ) (hu : ∀ i, u i ∈ Set.Ioc (0:ℝ) 1) :
    Good (fun i j => remainder (u i) (u j)) := by
  have h := (rank (fun i => F 1 (u i) 0)).add
    (((top u hu).scale (fun i => (u i)^2)).mul (r:=1/4) (by norm_num))
  convert h using 1
  funext i j
  unfold remainder
  ring

theorem high_good {a : ℝ} (ha : 0 < a) (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    Good (fun i j => high a (u i) (u j)) := by
  classical
  let v := fun i => min (u i / a) 1
  have hv (i) : v i ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨lt_min (div_pos (hu i) ha) zero_lt_one,min_le_right _ _⟩
  have h := ((remainder_good v hv).mul (r:=a^6) (by positivity)).cut
    (univ.filter fun i => u i < a)
  convert h using 1
  funext i j
  simp only [high,mem_filter,mem_univ,true_and]
  split
  · next hi =>
      rw [show v i = u i/a from min_eq_left ((div_le_one ha).mpr hi.1.le),
          show v j = u j/a from min_eq_left ((div_le_one ha).mpr hi.2.le)]
  · rfl

theorem part_good {a : ℝ} (ha : 0 < a) (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    Good (fun i j => part a (u i) (u j)) :=
  (low_good ha u hu).add (high_good ha u hu)

theorem part_swap (a b c : ℝ) : part a b c = part a c b := by
  have he (t x y : ℝ) : curve t x y = curve t y x := by
    have h0 (u v : ℝ) : P0 u v = P0 v u := by unfold P0; ring
    have h1 (u v : ℝ) : P1 u v = P1 v u := by unfold P1; ring
    have h2 (u v : ℝ) : P2 u v = P2 v u := by unfold P2; ring
    have h3 (u v : ℝ) : P3 u v = P3 v u := by unfold P3; ring
    have h4 (u v : ℝ) : P4 u v = P4 v u := by unfold P4; ring
    have h5 (u v : ℝ) : P5 u v = P5 v u := by unfold P5; ring
    have h6 (u v : ℝ) : P6 u v = P6 v u := by unfold P6; ring
    unfold curve
    rw [h0 (x/t),h1 (x/t),h2 (x/t),h3 (x/t),h4 (x/t),h5 (x/t),h6 (x/t)]
  have hm : rel b c = rel c b := by unfold rel; rw [min_comm,max_comm]
  have hn : anchor a b c = anchor a c b := by unfold anchor; ring
  have hr : remainder (b/a) (c/a) = remainder (c/a) (b/a) := by
    unfold remainder
    rw [max_comm,he _ (b/a)]
    ring
  unfold part high low
  simp only [and_comm,hm,hn,hr]

private theorem ordered {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ a) (g : c ≤ b) :
    F a b c = part a b c + part b c a + part c a b := by
  have hl : low a b c = 0 := by
    unfold low
    split
    · next hc => rw [le_antisymm hc.1 h]; simp [anchor]
    · rfl
  have hm : low b c a = 0 := by
    unfold low
    split
    · next hc => rw [le_antisymm hc.1 g]; simp [anchor]
    · rfl
  have hh : high b c a = 0 := by simp [high,not_lt.mpr h]
  have hi : high c a b = 0 := by simp [high,not_lt.mpr (g.trans h)]
  have he : low c a b = anchor c a b * phi (b/a) := by
    rw [low,if_pos ⟨g.trans h,g⟩,rel,max_eq_left h,min_eq_right h]
  rw [part,part,part,hl,hm,hh,hi,he,zero_add,zero_add,add_zero,add_zero]
  rcases h.eq_or_lt with h|h
  · subst b
    simp only [high,lt_self_iff_false,false_and,if_false,zero_add,div_self ha.ne']
    unfold F anchor phi
    ring
  rw [high,if_pos ⟨h,g.trans_lt h⟩]
  have ho : F 1 (b/a) (c/a) = remainder (b/a) (c/a) + anchor (c/a) 1 (b/a)*phi (b/a) := by
    rw [remainder,max_eq_left (div_le_div_of_nonneg_right g ha.le)]
    exact decompose_one _ _ (div_pos hb ha)
  have hf : F a b c = a^6*F 1 (b/a) (c/a) := by
    unfold F
    field_simp
  have ht : anchor c a b = a^6*anchor (c/a) 1 (b/a) := by
    unfold anchor
    field_simp
  rw [hf,ho,ht]
  ring

theorem split_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    F a b c = part a b c + part b c a + part c a b := by
  have rot (x y z : ℝ) : F x y z = F y z x := by unfold F; ring
  have sw (x y z : ℝ) : F x y z = F x z y := by unfold F; ring
  rcases le_total b a with h|h
  · rcases le_total c b with g|g
    · exact ordered ha hb h g
    rcases le_total c a with k|k
    · rw [sw,ordered ha hc k g,part_swap a,part_swap b,part_swap c]
      ring
    rw [rot,rot b,ordered hc ha k h]
    ring
  rcases le_total c a with g|g
  · rw [rot,sw b,ordered hb ha h g,part_swap a,part_swap b,part_swap c]
    ring
  rcases le_total c b with k|k
  · rw [rot,ordered hb hc k g]
    ring
  rw [rot,rot b,sw c,ordered hc hb k h,part_swap a,part_swap b,part_swap c]
  ring

#print axioms part_good
#print axioms split_three
end
end SharpBMV.Kernel
