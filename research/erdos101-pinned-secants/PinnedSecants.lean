import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace PinnedSecants

abbrev Point := ℝ × ℝ

def cross (a b : Point) : ℝ := a.1*b.2 - a.2*b.1

def secant (p x y : Point) : Prop := cross (x-p) (y-p) = 0

structure AffineMap where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  s : ℝ
  t : ℝ

def AffineMap.apply (f : AffineMap) (x : Point) : Point :=
  (f.a*x.1 + f.b*x.2 + f.s, f.c*x.1 + f.d*x.2 + f.t)

def onCircle (x : Point) : Prop := x.1^2 + x.2^2 = 1

theorem quadratic_on_circle (a b c d e f : ℝ)
    (h : ∀ x y : ℝ, x^2+y^2=1 → a*x^2+b*x*y+c*y^2+d*x+e*y+f=0) :
    c=a ∧ b=0 ∧ d=0 ∧ e=0 ∧ f= -a := by
  have h1 := h 1 0 (by norm_num)
  have h2 := h (-1) 0 (by norm_num)
  have h3 := h 0 1 (by norm_num)
  have h4 := h 0 (-1) (by norm_num)
  have h5 := h (3/5) (4/5) (by norm_num)
  norm_num at h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- One extra zero off the circle forces the quadratic pencil equation to
vanish identically. Either the pin or its affine preimage can supply it. -/
private theorem off_circle_zero (f : AffineMap) (p w : Point) (hw : ¬ onCircle w)
    (hz : secant p w (f.apply w))
    (h : ∀ x, onCircle x → secant p x (f.apply x)) :
    ∀ x : Point, f.apply x = p + f.a • (x-p) := by
  rcases f with ⟨a,b,c,d,s,t⟩
  rcases p with ⟨u,v⟩
  rcases w with ⟨wx,wy⟩
  let l := t-v-u*c+v*a
  let m := u-s-u*d+v*b
  let q := -u*(t-v)+v*(s-u)
  have expansion (x y : ℝ) :
      (x-u)*(c*x+d*y+t-v)-(y-v)*(a*x+b*y+s-u) =
      c*x^2+(d-a)*x*y+(-b)*y^2+l*x+m*y+q := by
    dsimp [l,m,q]; ring
  have zero : ∀ x y : ℝ, x^2+y^2=1 →
      c*x^2+(d-a)*x*y+(-b)*y^2+l*x+m*y+q=0 := by
    intro x y xy
    rw [← expansion]
    exact h (x,y) xy
  obtain ⟨hbc,hda,hl,hm,hq⟩ := quadratic_on_circle _ _ _ _ _ _ zero
  change (wx-u)*(c*wx+d*wy+t-v)-(wy-v)*(a*wx+b*wy+s-u)=0 at hz
  rw [expansion,hbc,hda,hl,hm,hq] at hz
  have hc0 : c*(wx^2+wy^2-1)=0 := by linarith [hz]
  have hc : c=0 := (mul_eq_zero.mp hc0).resolve_right (by
    intro eq; apply hw; change wx^2+wy^2=1; linarith)
  have hb : b=0 := by linarith
  have hd : d=a := by linarith
  subst b; subst c; subst d
  dsimp [l,m] at hl hm
  rintro ⟨x,y⟩
  apply Prod.ext <;> dsimp [AffineMap.apply] <;> linarith

/-- In unit-circle coordinates the pin is on both conics, or the entire
affine correspondence is a homothety (possibly the identity). -/
theorem affine_pencil_dichotomy (f : AffineMap) (p pre : Point) (hpre : f.apply pre=p)
    (h : ∀ x, onCircle x → secant p x (f.apply x)) :
    (onCircle p ∧ onCircle pre) ∨ ∀ x : Point, f.apply x = p + f.a • (x-p) := by
  by_cases hp : onCircle p
  · by_cases hq : onCircle pre
    · exact Or.inl ⟨hp,hq⟩
    · exact Or.inr (off_circle_zero f p pre hq (by rw [hpre]; simp [secant,cross]) h)
  · exact Or.inr (off_circle_zero f p p hp (by simp [secant,cross]) h)

/-- If opposite endpoints about c project onto the same point q from a pin p,
the chord direction u and c-p are parallel unless q is the pin itself. -/
theorem antipodal_axis (p c u q : Point) (hne : q ≠ p)
    (h1 : secant p (c+u) q) (h2 : secant p (c-u) q) : cross (c-p) u = 0 := by
  rcases p with ⟨px,py⟩
  rcases c with ⟨cx,cy⟩
  rcases u with ⟨ux,uy⟩
  rcases q with ⟨qx,qy⟩
  dsimp [secant,cross] at h1 h2
  dsimp [cross]
  have hC : (cx-px)*(qy-py)-(cy-py)*(qx-px)=0 := by linear_combination (h1+h2)/2
  have hU : ux*(qy-py)-uy*(qx-px)=0 := by linear_combination (h1-h2)/2
  by_cases hx : qx=px
  · have hy : qy-py ≠ 0 := by intro h; apply hne; congr 1; linarith
    apply (mul_eq_zero.mp (show ((cx-px)*uy-(cy-py)*ux)*(qy-py)=0 by
      linear_combination uy*hC-(cy-py)*hU)).resolve_right hy
  · apply (mul_eq_zero.mp (show ((cx-px)*uy-(cy-py)*ux)*(qx-px)=0 by
      linear_combination ux*hC-(cx-px)*hU)).resolve_right (sub_ne_zero.mpr hx)

theorem two_axes_force_center (p c u v : Point)
    (hu : cross (c-p) u=0) (hv : cross (c-p) v=0) (hind : cross u v ≠ 0) : c=p := by
  rcases p with ⟨px,py⟩
  rcases c with ⟨cx,cy⟩
  rcases u with ⟨ux,uy⟩
  rcases v with ⟨vx,vy⟩
  dsimp [cross] at *
  have hx : (cx-px)*(ux*vy-uy*vx)=0 := by linear_combination ux*hv-vx*hu
  have hy : (cy-py)*(ux*vy-uy*vx)=0 := by linear_combination uy*hv-vy*hu
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hind))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hind))

/-- Three nonparallel antipodal axes suffice for a doubled parameter.
Its three partner images are distinct, so at most one can equal the pin. -/
theorem doubled_parameter_pin (p c u v w q r s : Point)
    (huv : cross u v ≠ 0) (huw : cross u w ≠ 0) (hvw : cross v w ≠ 0)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (h1 : secant p (c+u) q ∧ secant p (c-u) q)
    (h2 : secant p (c+v) r ∧ secant p (c-v) r)
    (h3 : secant p (c+w) s ∧ secant p (c-w) s) : c=p := by
  have U (h : q ≠ p) := antipodal_axis p c u q h h1.1 h1.2
  have V (h : r ≠ p) := antipodal_axis p c v r h h2.1 h2.2
  have W (h : s ≠ p) := antipodal_axis p c w s h h3.1 h3.2
  by_cases hq : q=p
  · subst q; exact two_axes_force_center p c v w (V hqr.symm) (W hqs.symm) hvw
  by_cases hr : r=p
  · subst r; exact two_axes_force_center p c u w (U hq) (W hrs.symm) huw
  exact two_axes_force_center p c u v (U hq) (V hr) huv

theorem primitive_bidegrees {a b : ℕ} (ha : 0<a) (ha' : a≤2) (hb : 0<b) (hb' : b≤2)
    (h : Nat.Coprime a b) : (a=1 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by
  interval_cases a <;> interval_cases b <;> first | decide | exact False.elim ((by decide : ¬ Nat.Coprime 2 2) h)

/-- Two families detected in the exact search. The first uses the doubled
angle on the second circle. The second is a quarter-turn and translation. -/
theorem exceptional_families (x y : ℝ) (h : x^2+y^2=1) :
    secant (0,0) (x,y) (1+x^2-y^2,2*x*y) ∧
    secant (1,0) (x,y) (1-y,1+x) := by
  constructor <;> dsimp [secant,cross]
  · linear_combination y*h
  · linear_combination h

noncomputable def scalingPin (a b : Point) (r : ℝ) : Point :=
  ((b.1-r*a.1)/(1-r), (b.2-r*a.2)/(1-r))

/-- With the absolute scale prescribed by the ellipses, their centers allow
at most two finite pins for a nonidentity homothety. -/
theorem scaling_pin_choices (a b p : Point) (r k : ℝ) (hr : r ≠ 1) (hs : r^2=k^2)
    (h : b = p + r • (a-p)) :
    p = scalingPin a b k ∨ p = scalingPin a b (-k) := by
  have factor : (r-k)*(r+k)=0 := by nlinarith
  have key : p = scalingPin a b r := by
    have den : 1-r ≠ 0 := sub_ne_zero.mpr hr.symm
    subst b
    apply Prod.ext <;> dsimp [scalingPin] <;> apply (eq_div_iff den).2 <;> ring
  rcases mul_eq_zero.mp factor with e | e
  · left; rwa [sub_eq_zero.mp e] at key
  · right; rwa [show r = -k by linarith] at key

open Polynomial

/-- In circle coordinates choose the omitted point (-1,0) off the second
conic. Stereographic projection then injects the intersections into the roots
of an explicit nonzero quartic. -/
theorem four_conic_intersections (s : Finset Point) (a b c d e f : ℝ)
    (pole : a-d+f ≠ 0) (circle : ∀ p ∈ s, onCircle p)
    (quad : ∀ p ∈ s, a*p.1^2+b*p.1*p.2+c*p.2^2+d*p.1+e*p.2+f=0) :
    s.card ≤ 4 := by
  classical
  let param (p : Point) := p.2/(1+p.1)
  let P : ℝ[X] := C (a+d+f) + C (2*b+2*e)*X^1 + C (-2*a+4*c+2*f)*X^2 +
    C (-2*b+2*e)*X^3 + C (a-d+f)*X^4
  have lead : P.coeff 4 = a-d+f := by
    simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have pne : P ≠ 0 := by intro h; rw [h] at lead; exact pole (by simpa using lead.symm)
  have chart (p : Point) (hp : p ∈ s) :
      1-(param p)^2 = p.1*(1+(param p)^2) ∧ 2*param p = p.2*(1+(param p)^2) := by
    have h := circle p hp
    change p.1^2+p.2^2=1 at h
    have den : 1+p.1 ≠ 0 := by
      intro eq
      have px : p.1 = -1 := by linarith
      rw [px] at h
      have py : p.2 = 0 := by nlinarith [sq_nonneg p.2]
      have hq := quad p hp
      rw [px,py] at hq
      apply pole; linarith
    dsimp [param]
    constructor <;> field_simp
    · linear_combination -(p.1+1)*h
    · linear_combination -p.2*h
  have lands : Set.MapsTo param s P.roots.toFinset := by
    intro p hp
    obtain ⟨hx,hy⟩ := chart p hp
    let t := param p
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots pne).2
    change P.eval t = 0
    calc
      _ = a*(1-t^2)^2 + b*(1-t^2)*(2*t) + c*(2*t)^2 +
            d*(1-t^2)*(1+t^2) + e*(2*t)*(1+t^2) + f*(1+t^2)^2 := by simp [P]; ring
      _ = 0 := by
        change 1-t^2 = _ at hx
        change 2*t = _ at hy
        rw [hx,hy]
        linear_combination (1+t^2)^2 * quad p hp
  have inj : Set.InjOn param s := by
    intro p hp q hq he
    obtain ⟨px,py⟩ := chart p hp
    obtain ⟨qx,qy⟩ := chart q hq
    rw [he] at px py
    have pos : 1+(param q)^2 ≠ 0 := by positivity
    exact Prod.ext (mul_right_cancel₀ pos (px.symm.trans qx))
      (mul_right_cancel₀ pos (py.symm.trans qy))
  calc
    _ ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn param lands inj
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' _
    _ ≤ 4 := by dsimp [P]; compute_degree

/-- Sum genuine ordered triples over an arbitrary set of pins. At an
exceptional pin each fixed endpoint has at most two partners on the other ellipse. -/
theorem transversal_triples_bound {T V : Type*} [DecidableEq V]
    (triples : Finset T) (pins bad : Finset V) (pin : T → V) (endpointBudget : ℕ)
    (lands : ∀ t ∈ triples, pin t ∈ pins) (few : bad.card ≤ 8)
    (ordinary : ∀ p ∈ pins, p ∉ bad → (triples.filter (fun t => pin t=p)).card ≤ 88)
    (special : ∀ p ∈ pins, p ∈ bad →
      (triples.filter (fun t => pin t=p)).card ≤ 2*endpointBudget) :
    triples.card ≤ 88*pins.card + 16*endpointBudget := by
  classical
  let f (p : V) := (triples.filter (fun t => pin t=p)).card
  have total : triples.card = ∑ p ∈ pins, f p := Finset.card_eq_sum_card_fiberwise lands
  have splitSum := Finset.sum_filter_add_sum_filter_not pins (fun p => p ∈ bad) f
  have bound (U : Finset V) (K : ℕ) (h : ∀ p ∈ U, f p ≤ K) :
      ∑ p ∈ U, f p ≤ U.card*K := by
    simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum h
  have nr := bound (pins.filter (fun p => p ∉ bad)) 88 (by
    intro p hp; exact ordinary p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have nb := bound (pins.filter (fun p => p ∈ bad)) (2*endpointBudget) (by
    intro p hp; exact special p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have cn := Nat.mul_le_mul_right 88 (Finset.card_filter_le pins (fun p => p ∉ bad))
  have cb := Nat.mul_le_mul_right (2*endpointBudget) ((Finset.card_le_card
    (show pins.filter (fun p => p ∈ bad) ⊆ bad from fun _ hp => (Finset.mem_filter.mp hp).2)).trans few)
  omega

/-- For a repeated color, every line has two other points. The special pin
is the polygon center, and its lines use distinct partners among those points. -/
theorem one_repeated_color {L V : Type*} [DecidableEq V] (lines : Finset L) (outside : Finset V)
    (center : V) (inc : L → V → Prop) [∀ l p, Decidable (inc l p)]
    (two : ∀ l ∈ lines, 2 ≤ (outside.filter (inc l)).card)
    (regular : ∀ p ∈ outside, p ≠ center → (lines.filter (fun l => inc l p)).card ≤ 7)
    (special : center ∈ outside → (lines.filter (fun l => inc l center)).card ≤ outside.card) :
    lines.card ≤ 4*outside.card := by
  let f (p : V) := (lines.filter (fun l => inc l p)).card
  have lo : lines.card*2 ≤ ∑ p ∈ outside, f p := by
    calc
      _ ≤ ∑ l ∈ lines, (outside.bipartiteAbove inc l).card := by
        simpa only [Finset.bipartiteAbove,Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum two
      _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
  have base : ∑ p ∈ outside.erase center, f p ≤ outside.card*7 := by
    calc
      _ ≤ ∑ _p ∈ outside.erase center, 7 := Finset.sum_le_sum (by
        intro p hp; exact regular p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
      _ ≤ _ := by
        simp only [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset ..))
  by_cases hc : center ∈ outside
  · have hs := Finset.sum_erase_add outside f hc
    have hh : f center ≤ outside.card := special hc
    omega
  · rw [Finset.erase_eq_of_notMem hc] at base
    omega

/-- Sum the ordinary and exceptional fibers over the smallest of the four
color classes. At a bad pin each line needs one point from all three others. -/
theorem rainbow_bound {L V : Type*} [DecidableEq V]
    (lines : Finset L) (pins bad : Finset V) (pin : L → V) (N : ℕ)
    (lands : ∀ l ∈ lines, pin l ∈ pins) (small : 4*pins.card ≤ N)
    (few : bad.card ≤ 8)
    (regular : ∀ p ∈ pins, p ∉ bad → (lines.filter (fun l => pin l=p)).card ≤ 88)
    (exceptional : ∀ p ∈ pins, p ∈ bad →
      3*(lines.filter (fun l => pin l=p)).card + pins.card ≤ N) :
    lines.card ≤ 24*N := by
  classical
  let f (p : V) := (lines.filter (fun l => pin l=p)).card
  have total : lines.card = ∑ p ∈ pins, f p := Finset.card_eq_sum_card_fiberwise lands
  have splitSum := Finset.sum_filter_add_sum_filter_not pins (fun p => p ∈ bad) f
  have nr : ∑ p ∈ pins.filter (fun p => p ∉ bad), f p ≤ pins.card*88 := by
    calc
      _ ≤ ∑ _p ∈ pins.filter (fun p => p ∉ bad), 88 := Finset.sum_le_sum (by
        intro p hp; exact regular p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
      _ ≤ pins.card*88 := by
        simp only [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_filter_le pins (fun p => p ∉ bad))
  have nb : 3 * ∑ p ∈ pins.filter (fun p => p ∈ bad), f p ≤ 8*(N-pins.card) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ pins.filter (fun p => p ∈ bad), (N-pins.card) := Finset.sum_le_sum (by
        intro p hp
        have h := exceptional p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
        change 3*(lines.filter (fun l => pin l=p)).card ≤ N-pins.card
        omega)
      _ ≤ 8*(N-pins.card) := by
        simp only [Finset.sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        exact (Finset.card_le_card (show pins.filter (fun p => p ∈ bad) ⊆ bad from
          fun _ hp => (Finset.mem_filter.mp hp).2)).trans few
  omega

theorem four_polygon_bound {L : Type*} [DecidableEq L]
    (all repeated rainbow : Finset L) (N : ℕ) (cover : all ⊆ repeated ∪ rainbow)
    (hr : repeated.card ≤ 12*N) (hc : rainbow.card ≤ 24*N) : all.card ≤ 36*N := by
  have hu := Finset.card_le_card cover
  have hs := Finset.card_union_le repeated rainbow
  omega

/-- Sum the transversal estimate over the ordered color classes of the
first two endpoints. Each exactly-four-point line supplies 24 ordered triples. -/
theorem polygon_cover_bound {I : Type*} (classes : Finset I) (size : I → ℕ)
    (triples : I → I → ℕ) (N T : ℕ) (partition : ∑ i ∈ classes, size i = N)
    (pairCap : ∀ i ∈ classes, ∀ j ∈ classes, triples i j ≤ 88*N + 16*size i)
    (distinct : 24*T ≤ ∑ i ∈ classes, ∑ j ∈ classes, triples i j) :
    24*T ≤ (88*classes.card^2+16*classes.card)*N := by
  calc
    _ ≤ _ := distinct
    _ ≤ ∑ i ∈ classes, ∑ _j ∈ classes, (88*N+16*size i) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (pairCap i hi))
    _ = _ := by
      simp only [Finset.sum_const,smul_eq_mul,Nat.mul_add,Finset.sum_add_distrib]
      simp only [← Finset.mul_sum,partition]
      ring

end PinnedSecants
