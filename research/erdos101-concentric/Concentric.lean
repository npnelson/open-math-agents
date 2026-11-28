import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace Concentric

open Real

noncomputable def point (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

def onLine (θ h : ℝ) (p : ℝ × ℝ) : Prop := cos θ * p.1 + sin θ * p.2 = h

theorem four_incident (θ a b r : ℝ) (h : r * cos a = cos b) :
    onLine θ (cos b) (point r (θ - a)) ∧ onLine θ (cos b) (point r (θ + a)) ∧
    onLine θ (cos b) (point 1 (θ - b)) ∧ onLine θ (cos b) (point 1 (θ + b)) := by
  have id := sin_sq_add_cos_sq θ
  simp only [onLine, point, cos_sub, cos_add, sin_sub, sin_add, one_mul]
  constructor
  · linear_combination r * cos a * id + h
  constructor
  · linear_combination r * cos a * id + h
  constructor <;> linear_combination cos b * id

noncomputable def gapAngle (n k : ℕ) : ℝ := k * π / n

def gapMatch (n phase : ℕ) (r : ℝ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 < p.2 ∧ 2 * p.2 < n ∧ (p.2 - p.1) % 2 = phase ∧
    r * cos (gapAngle n p.1) = cos (gapAngle n p.2)

/-- Integer indexing allows either sign and is periodic modulo the order. -/
noncomputable def vertex (n phase : ℕ) (r : ℝ) (k : ℤ) :=
  point r ((2 * (k : ℝ) + phase) * π / n)

private theorem norm_sq_point (r θ : ℝ) :
    (point r θ).1^2 + (point r θ).2^2 = r^2 := by
  unfold point
  linear_combination r^2 * sin_sq_add_cos_sq θ

private theorem ends_ne (θ a r : ℝ) (hr : 0 < r) (ha : a ∈ Set.Ioo 0 π) :
    point r (θ-a) ≠ point r (θ+a) := by
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [point, cos_sub, cos_add, sin_sub, sin_add] at hx hy
  have hzero : 2 * r * sin a = 0 := by
    linear_combination sin θ * hx - cos θ * hy - 2 * r * sin a * sin_sq_add_cos_sq θ
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  exact (ne_of_gt (show 0 < 2 * r * sin a by positivity)) hzero

def fourOnChord (n phase : ℕ) (r : ℝ) (k : ℤ) (j : ℕ) : Prop :=
    ∃ u v : ℤ, let θ := (2*(k:ℝ)+j)*π/n
      let P := ({vertex n phase r u, vertex n phase r v, vertex n 0 1 k,
        vertex n 0 1 (k+j)} : Finset (ℝ × ℝ))
      P.card = 4 ∧ ∀ p ∈ P, onLine θ (cos (gapAngle n j)) p

/-- The outer chord from index k to k+j contains two inner vertices. This
also covers diameters. The inner phase is measured in half-steps. -/
theorem regular_four_incident {n phase i j : ℕ} {r : ℝ} (hr : 0 < r) (hlt : r < 1)
    (hi : 0 < i) (hij : i ≤ j) (hj : j < n) (hpar : (j-i)%2 = phase)
    (heq : r * cos (gapAngle n i) = cos (gapAngle n j)) (k : ℤ) :
    fourOnChord n phase r k j := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let s : ℕ := (j-i)/2
  have hidx : 2*s+phase+i=j := by dsimp [s]; omega
  have hd : 2*(s:ℝ)+phase+i=j := by exact_mod_cast hidx
  let θ := (2*(k:ℝ)+j)*π/n
  let a := gapAngle n i
  let b := gapAngle n j
  have v1 : vertex n phase r (k+s) = point r (θ-a) := by
    unfold vertex θ a gapAngle
    congr 1
    push_cast
    rw [← hd]
    ring
  have v2 : vertex n phase r (k+s+i) = point r (θ+a) := by
    unfold vertex θ a gapAngle
    congr 1
    push_cast
    rw [← hd]
    ring
  have v3 : vertex n 0 1 k = point 1 (θ-b) := by
    unfold vertex θ b gapAngle
    congr 1
    push_cast
    ring
  have v4 : vertex n 0 1 (k+j) = point 1 (θ+b) := by
    unfold vertex θ b gapAngle
    congr 1
    push_cast
    ring
  have angle {d : ℕ} (hpos : 0 < d) (hsmall : d < n) : gapAngle n d ∈ Set.Ioo 0 π := by
    have hdn : (d : ℝ) < n := by exact_mod_cast hsmall
    constructor
    · unfold gapAngle; positivity
    · exact (div_lt_iff₀ hn).2 (by nlinarith [mul_lt_mul_of_pos_right hdn pi_pos])
  have cross (x y : ℝ) : point r x ≠ point 1 y := by
    intro e
    have eq := norm_sq_point r x
    rw [e,norm_sq_point] at eq
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 1+r)]
  have hn1 := ends_ne θ a r hr (angle hi (by omega))
  have hn2 := ends_ne θ b 1 one_pos (angle (by omega) (by omega))
  refine ⟨k+s,k+s+i,?_⟩
  dsimp only
  rw [v1,v2,v3,v4]
  constructor
  · simp [hn1,hn2,cross]
  · simpa [θ,b] using four_incident θ a b r heq

def degree (n : ℕ) : ℕ :=
  if n = 3 then 0 else if n = 4 then 1 else if n = 6 then 2 else if n = 12 then 4
  else if n % 2 = 1 then 2 else if n % 6 ≠ 0 then 3 else if n % 30 = 0 then 7 else 5

def realizes (n phase : ℕ) (r : ℝ) (pairs : Finset (ℕ × ℕ)) : Prop :=
  0 < r ∧ r < 1 ∧ (∀ p ∈ pairs, gapMatch n phase r p) ∧
    2 * pairs.card + (if n % 2 = 0 ∧ phase = 0 then 1 else 0) = degree n

private theorem radius {n i j : ℕ} (hi : i < j) (hj : 2*j < n) :
    0 < cos (gapAngle n j) / cos (gapAngle n i) ∧
    cos (gapAngle n j) / cos (gapAngle n i) < 1 ∧ 0 < cos (gapAngle n i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : (i : ℝ) < j := by exact_mod_cast hi
  have h2 : 2 * (j : ℝ) < n := by exact_mod_cast hj
  have h0 : 0 ≤ gapAngle n i := by unfold gapAngle; positivity
  have hlt : gapAngle n i < gapAngle n j := by
    unfold gapAngle
    gcongr
  have hh : gapAngle n j < π / 2 := by
    unfold gapAngle
    apply (div_lt_iff₀ hn).2
    nlinarith [mul_lt_mul_of_pos_right h2 pi_pos]
  have posj : 0 < cos (gapAngle n j) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh⟩
  have lt := strictAntiOn_cos (show gapAngle n i ∈ Set.Icc 0 π from ⟨h0, by linarith [pi_pos]⟩)
    (show gapAngle n j ∈ Set.Icc 0 π from ⟨by linarith, by linarith [pi_pos]⟩) hlt
  exact ⟨div_pos posj (posj.trans lt), (div_lt_one (posj.trans lt)).2 lt, posj.trans lt⟩

private theorem onePair {n i j : ℕ} (hp : 0 < i) (hi : i < j) (hj : 2*j < n)
    (hd : 2 + (if n % 2 = 0 ∧ (j-i)%2 = 0 then 1 else 0) = degree n) :
    ∃ phase r pairs, realizes n phase r pairs := by
  obtain ⟨h0, h1, hc⟩ := radius hi hj
  refine ⟨(j-i)%2, _, {(i,j)}, h0, h1, ?_, by simpa using hd⟩
  simpa [gapMatch, hp, hi, hj] using div_mul_cancel₀ (cos (gapAngle n j)) hc.ne'

-- The two-gap identity works for all 6m with m ≥ 3. At n=12 it works
-- with a half-step rotation and a different initial gap.
theorem double_gap (a : ℝ) (hc : cos a ≠ 0) :
    (cos (π / 3) / cos a) * cos (π / 2 - 2*a) = cos (π / 2 - a) := by
  rw [cos_pi_div_three, cos_pi_div_two_sub, cos_pi_div_two_sub, sin_two_mul]
  field_simp

private theorem sixFamily {m : ℕ} (hm : 3 ≤ m) (hd : degree (6*m) = 5) :
    ∃ phase r pairs, realizes (6*m) phase r pairs := by
  let n := 6*m
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hA : gapAngle n (2*m) = π/3 := by simp [gapAngle,n]; field_simp; ring
  have hB : gapAngle n (3*m-4) = π/2 - 2 * gapAngle n 2 := by
    simp [gapAngle,n,Nat.cast_sub (show 4 ≤ 3*m by omega)]
    field_simp
    ring
  have hC : gapAngle n (3*m-2) = π/2 - gapAngle n 2 := by
    simp [gapAngle,n,Nat.cast_sub (show 2 ≤ 3*m by omega)]
    field_simp
    ring
  obtain ⟨h0,h1,hc⟩ := radius (n:=n) (i:=2) (j:=2*m) (by omega) (by dsimp [n]; omega)
  let r := cos (gapAngle n (2*m)) / cos (gapAngle n 2)
  have first : gapMatch n 0 r (2,2*m) :=
    ⟨by norm_num, by omega, by dsimp [n]; omega, by dsimp; omega, div_mul_cancel₀ _ hc.ne'⟩
  have second : gapMatch n 0 r (3*m-4,3*m-2) := by
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp [n]; omega, by dsimp; omega, ?_⟩
    simpa only [r, hA, hB, hC] using double_gap (gapAngle n 2) hc.ne'
  have ne : (2,2*m) ≠ (3*m-4,3*m-2) := by intro eq; have := congrArg Prod.fst eq; dsimp at this; omega
  refine ⟨0, r, {(2,2*m),(3*m-4,3*m-2)}, h0, h1, ?_, ?_⟩
  · simpa using And.intro first second
  · simp [ne, hd, Nat.mul_mod]

noncomputable def goldenRadius : ℝ := 2*cos (π/5) - 1

theorem golden_gaps :
    goldenRadius * cos (π/10) = cos (3*π/10) ∧
    goldenRadius * cos (π/5) = cos (π/3) ∧
    goldenRadius * cos (π/3) = cos (2*π/5) := by
  have h := quadratic_root_cos_pi_div_five
  change 4 * cos (π/5)^2 - 2 * cos (π/5) - 1 = 0 at h
  unfold goldenRadius
  constructor
  · have add := Real.cos_add_cos (3*π/10) (π/10)
    rw [show (3*π/10 + π/10)/2 = π/5 by ring,
        show (3*π/10 - π/10)/2 = π/10 by ring] at add
    linarith
  · rw [cos_pi_div_three, show 2*π/5 = 2*(π/5) by ring, cos_two_mul]
    constructor <;> nlinarith

private theorem thirtyFamily {m : ℕ} (hm : 0 < m) (hd : degree (30*m) = 7) :
    ∃ phase r pairs, realizes (30*m) phase r pairs := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ang (k : ℕ) : gapAngle (30*m) (k*m) = (k:ℝ)*π/30 := by
    simp [gapAngle]; field_simp
  obtain ⟨a,b,c⟩ := golden_gaps
  have hA : gapMatch (30*m) 0 goldenRadius (3*m,9*m) := by
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    dsimp only
    rw [ang,ang]
    push_cast
    ring_nf at a ⊢
    exact a
  have hB : gapMatch (30*m) 0 goldenRadius (6*m,10*m) := by
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    dsimp only
    rw [ang,ang]
    push_cast
    ring_nf at b ⊢
    exact b
  have hC : gapMatch (30*m) 0 goldenRadius (10*m,12*m) := by
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    dsimp only
    rw [ang,ang]
    push_cast
    ring_nf at c ⊢
    exact c
  obtain ⟨h0,h1,hpos⟩ := radius (n:=30*m) (i:=3*m) (j:=9*m) (by omega) (by omega)
  have hr := (eq_div_iff hpos.ne').2 hA.2.2.2.2
  rw [← hr] at h0 h1
  refine ⟨0, goldenRadius, {(3*m,9*m),(6*m,10*m),(10*m,12*m)}, h0,h1, ?_, ?_⟩
  · simpa using And.intro hA (And.intro hB hC)
  · simp [Prod.ext_iff, show 3*m ≠ 6*m by omega, show 3*m ≠ 10*m by omega,
      show 6*m ≠ 10*m by omega, hd, Nat.mul_mod]

theorem all_orders_attainable (n : ℕ) (hn : 3 ≤ n) :
    ∃ phase r pairs, realizes n phase r pairs := by
  by_cases h3 : n = 3
  · subst n; exact ⟨0,1/2,∅, by norm_num [realizes,degree]⟩
  by_cases h4 : n = 4
  · subst n; exact ⟨0,1/2,∅, by norm_num [realizes,degree]⟩
  by_cases h6 : n = 6
  · subst n; exact onePair (i:=1) (j:=2) (by decide) (by decide) (by decide) (by decide)
  by_cases h12 : n = 12
  · subst n
    obtain ⟨h0,h1,hc⟩ := radius (n:=12) (i:=1) (j:=4) (by decide) (by decide)
    let r := cos (gapAngle 12 4) / cos (gapAngle 12 1)
    have a : gapMatch 12 1 r (1,4) :=
      ⟨by decide, by decide, by decide, by decide, div_mul_cancel₀ _ hc.ne'⟩
    have b : gapMatch 12 1 r (4,5) := by
      refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      have h := double_gap (gapAngle 12 1) hc.ne'
      dsimp [r, gapAngle] at h ⊢
      push_cast at h ⊢
      ring_nf at h ⊢
      exact h
    exact ⟨1,r,{(1,4),(4,5)},h0,h1,by simpa using And.intro a b,by decide⟩
  by_cases hodd : n%2 = 1
  · apply onePair (i:=1) (j:=2) (by decide) (by decide) (by omega)
    simp [degree,h3,h4,h6,h12,hodd]
  by_cases hs : n%6 ≠ 0
  · apply onePair (i:=1) (j:=3) (by decide) (by decide) (by omega)
    simp [degree,h3,h4,h6,h12,hs,show n%2=0 by omega]
  by_cases ht : n%30 = 0
  · have h := thirtyFamily (m:=n/30) (by omega)
    rw [show 30*(n/30) = n by omega] at h
    exact h (by simp [degree,h3,h4,h6,h12,hodd,hs,ht])
  · have h := sixFamily (m:=n/6) (by omega)
    rw [show 6*(n/6) = n by omega] at h
    exact h (by simp [degree,h3,h4,h6,h12,hodd,hs,ht])

/-- A short outer chord is indexed by its starting vertex and forward gap.
A diameter has only half as many starting indices. -/
def canonicalChord (n : ℕ) (c : ℕ × ℕ) : Prop :=
  0 < c.2 ∧ ((c.1 < n ∧ 2*c.2 < n) ∨ (c.1 < c.2 ∧ 2*c.2 = n))

theorem all_orders_chords (n : ℕ) (hn : 3 ≤ n) :
    ∃ (phase : ℕ) (r : ℝ) (chords : Finset (ℕ × ℕ)), 0 < r ∧ r < 1 ∧
      2*chords.card = n*degree n ∧
      ∀ c ∈ chords, canonicalChord n c ∧ fourOnChord n phase r c.1 c.2 := by
  classical
  obtain ⟨phase,r,pairs,hr,hlt,hpairs,hdeg⟩ := all_orders_attainable n hn
  let gaps := pairs.image Prod.snd
  have hg : gaps.card = pairs.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨i,j⟩ hp ⟨i',j'⟩ hq he
    change j = j' at he
    subst j'
    have h := hpairs (i,j) hp
    have h' := hpairs (i',j) hq
    obtain ⟨hi,hij,hj,_,e⟩ := h
    obtain ⟨hi',hij',_,_,e'⟩ := h'
    dsimp only at *
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have angles (k : ℕ) (hk : k < n) : gapAngle n k ∈ Set.Icc 0 π := by
      have hkn : (k : ℝ) < n := by exact_mod_cast hk
      refine ⟨by unfold gapAngle; positivity, ?_⟩
      exact ((div_le_iff₀ hn').2 (by nlinarith [mul_lt_mul_of_pos_right hkn pi_pos]))
    have eq := strictAntiOn_cos.injOn (angles i (by omega)) (angles i' (by omega))
        (mul_left_cancel₀ hr.ne' (e.trans e'.symm))
    unfold gapAngle at eq
    have eii := mul_right_cancel₀ pi_pos.ne' ((div_left_inj' hn'.ne').1 eq)
    congr 1
    exact_mod_cast eii
  let short := (Finset.range n) ×ˢ gaps
  have hs : short.card = n*pairs.card := by simp [short,hg]
  have good : ∀ c ∈ short, canonicalChord n c ∧ fourOnChord n phase r c.1 c.2 := by
    rintro ⟨k,j⟩ hc
    obtain ⟨hk,hj⟩ := Finset.mem_product.mp hc
    obtain ⟨⟨i,j'⟩,hp,he⟩ := Finset.mem_image.mp hj
    dsimp at he
    subst j'
    obtain ⟨hi,hij,hsmall,hpar,heq⟩ := hpairs _ hp
    dsimp only at *
    exact ⟨⟨by omega, Or.inl ⟨Finset.mem_range.mp hk,hsmall⟩⟩,
      regular_four_incident hr hlt hi hij.le (by omega) hpar heq _⟩
  by_cases hd : n%2=0 ∧ phase=0
  · let diam := (Finset.range (n/2)) ×ˢ ({n/2} : Finset ℕ)
    have ddim : diam.card = n/2 := by simp [diam]
    have dia : ∀ c ∈ diam, canonicalChord n c ∧ fourOnChord n phase r c.1 c.2 := by
      rintro ⟨k,j⟩ hc
      obtain ⟨hk,hj⟩ := Finset.mem_product.mp hc
      have eq : j=n/2 := Finset.mem_singleton.mp hj
      subst j
      have hn2 : 2*(n/2)=n := by omega
      have ang : gapAngle n (n/2) = π/2 := by
        have hn2' : 2*((n/2:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hn2
        unfold gapAngle
        field_simp [show (n:ℝ) ≠ 0 by positivity]
        linarith [congrArg (· * π) hn2']
      exact ⟨⟨by dsimp; omega, Or.inr ⟨Finset.mem_range.mp hk,hn2⟩⟩,
        regular_four_incident (i:=n/2) hr hlt (by omega) le_rfl (by omega)
          (by simp [hd.2]) (by simp [ang]) _⟩
    have dis : Disjoint short diam := by
      refine Finset.disjoint_left.mpr ?_
      rintro ⟨k,j⟩ h1 h2
      obtain ⟨⟨i,j'⟩,hp,he⟩ := Finset.mem_image.mp (Finset.mem_product.mp h1).2
      have e : j=n/2 := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2
      have hj := (hpairs _ hp).2.2.1
      dsimp only at he hj
      omega
    refine ⟨phase,r,short ∪ diam,hr,hlt,?_,?_⟩
    · rw [Finset.card_union_of_disjoint dis,hs,ddim]
      rw [if_pos hd] at hdeg
      rw [← hdeg]
      nlinarith [show 2*(n/2)=n by omega]
    · intro c hc
      exact (Finset.mem_union.mp hc).elim (good c) (dia c)
  · refine ⟨phase,r,short,hr,hlt,?_,good⟩
    rw [if_neg hd,add_zero] at hdeg
    rw [hs,← hdeg]
    ring

theorem incidence_bound {L V : Type*} (lines : Finset L) (inner : Finset V)
    (incident : L → V → Prop) [∀ l p, Decidable (incident l p)] (d : ℕ)
    (two : ∀ l ∈ lines, 2 ≤ (inner.filter (incident l)).card)
    (cap : ∀ p ∈ inner, (lines.filter (fun l => incident l p)).card ≤ d) :
    lines.card * 2 ≤ inner.card * d :=
  Finset.card_mul_le_card_mul incident two cap

/-- Inner and outer numerators in Berman, Even Astral Configurations, Prop. 6.1.
Each gap fraction has denominator 30 before reduction. -/
def bermanSpans : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  {((1,7,12),(8,10,13)), ((1,4,10),(6,7,11)), ((2,7,10),(11,12,13)),
    ((3,6,10),(9,10,12)), ((1,6,13),(10,11,14))}

def fitsOrder (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  30 ∣ n*t.1 ∧ 30 ∣ n*t.2.1 ∧ 30 ∣ n*t.2.2

theorem both_orders_divisible {n m : ℕ} {row} (h : row ∈ bermanSpans)
    (hi : fitsOrder n row.1) (ho : fitsOrder m row.2) : 30 ∣ n ∧ 30 ∣ m := by
  simp only [bermanSpans,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [fitsOrder,Nat.mul_one] at hi ho <;> constructor <;> omega

end Concentric
