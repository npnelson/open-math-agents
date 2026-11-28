import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace ProjectivePolygons

abbrev V := ℂ × ℂ × ℂ

def cross (p q : V) : V :=
  (p.2.1*q.2.2 - p.2.2*q.2.1, p.2.2*q.1 - p.1*q.2.2, p.1*q.2.1 - p.2.1*q.1)

def dot (p q : V) : ℂ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def det (p q r : V) : ℂ := dot p (cross q r)

def quad (a b c : V) (t : ℂ) : V :=
  (a.1+t*b.1+t^2*c.1, a.2.1+t*b.2.1+t^2*c.2.1, a.2.2+t*b.2.2+t^2*c.2.2)

/-- For two quadratic parametrizations, incidence on the punctured parameter line
forces both limiting endpoint joins to pass through the pin. The coefficients of
the second parametrization may already absorb the phase or reversal. -/
theorem endpoint_joins (p a b c d e f : V)
    (h : ∀ t : ℂ, t ≠ 0 → det p (quad a b c t) (quad d e f t) = 0) :
    det p a d = 0 ∧ det p c f = 0 := by
  let B := det p a e + det p b d
  let C := det p a f + det p b e + det p c d
  let D := det p b f + det p c e
  have value (t : ℂ) (ht : t ≠ 0) :
      det p a d + t*B + t^2*C + t^3*D + t^4*det p c f = 0 := by
    calc
      _ = det p (quad a b c t) (quad d e f t) := by dsimp [B,C,D,quad,det,dot,cross]; ring
      _ = _ := h t ht
  have v1 := value 1 (by norm_num)
  have v2 := value 2 (by norm_num)
  have v3 := value 3 (by norm_num)
  have v4 := value 4 (by norm_num)
  have v5 := value 5 (by norm_num)
  constructor
  · linear_combination 5*v1 - 10*v2 + 10*v3 - 5*v4 + v5
  · linear_combination (v1 - 4*v2 + 6*v3 - 4*v4 + v5)/24

private theorem triple_product (p l m : V) :
    cross p (cross l m) = (dot p m) • l - (dot p l) • m := by
  apply Prod.ext
  · dsimp [cross,dot]; ring
  · apply Prod.ext <;> dsimp [cross,dot] <;> ring

theorem pin_at_intersection (p l m : V) (hl : dot p l = 0) (hm : dot p m = 0) :
    cross p (cross l m) = 0 := by rw [triple_product,hl,hm]; simp

theorem linear_parameter_pin (p a b c d e f : V)
    (h : ∀ t : ℂ, t ≠ 0 → det p (quad a b c t) (quad d e f t) = 0) :
    cross p (cross (cross a d) (cross c f)) = 0 := by
  obtain ⟨hu,hv⟩ := endpoint_joins p a b c d e f h
  exact pin_at_intersection p _ _ hu hv

/-- For distinct horizons the first mark of the second frame is off the
first horizon, and the other two marks give a genuine join. The intersection
then gives a nonzero projective representative of the pin. -/
theorem distinct_horizons_pin (p a b c d e f : V)
    (outside : det c a d ≠ 0) (joined : cross c f ≠ 0)
    (h : ∀ t : ℂ, t ≠ 0 → det p (quad a b c t) (quad d e f t) = 0) :
    cross (cross a d) (cross c f) ≠ 0 ∧ cross p (cross (cross a d) (cross c f)) = 0 := by
  refine ⟨?_, linear_parameter_pin p a b c d e f h⟩
  intro eq
  have zero : dot c (cross c f) = 0 := by dsimp [dot,cross]; ring
  have t := triple_product c (cross a d) (cross c f)
  rw [eq,zero,zero_smul,zero_sub] at t
  have z : cross c 0 = 0 := by simp [cross]
  rw [z] at t
  exact (smul_ne_zero outside joined) (by simpa [det] using congrArg Neg.neg t.symm)

/-- If the two corner joins vanish, these seven monomials support the full
bivariate incidence polynomial. Their convex hull has area three. -/
theorem seven_monomials (p a b c d e f : V) (hu : det p a d=0) (hv : det p c f=0)
    (z w : ℂ) :
    det p (quad a b c z) (quad d e f w) =
      w*det p a e + w^2*det p a f + z*det p b d + z*w*det p b e +
      z*w^2*det p b f + z^2*det p c d + z^2*w*det p c e := by
  dsimp [det,dot,cross,quad] at *
  linear_combination hu + z^2*w^2*hv

/-- In isotropic coordinates a direction pin is (-s:1:0). -/
theorem horizon_chord_iff (s z w : ℂ) (hne : z ≠ w) :
    det (-s,1,0) (z^2,1,z) (w^2,1,w) = 0 ↔ z*w=s := by
  have eq : det (-s,1,0) (z^2,1,z) (w^2,1,w) = (w-z)*(z*w-s) := by
    dsimp [det,dot,cross]; ring
  rw [eq, mul_eq_zero]
  simp [sub_eq_zero,hne.symm]

/-- In odd order, exactly one starting vertex in a given direction is
paired with itself. Every other start supplies a genuine ordered chord. -/
theorem odd_direction_count (m : ℕ) (s : ZMod (2*m+1)) :
    (Finset.univ.filter (fun j : ZMod (2*m+1) => j ≠ s-j)).card = 2*m := by
  let c : ZMod (2*m+1) := (m:ZMod (2*m+1))+1
  have inv : 2*c=1 := by
    have h := ZMod.natCast_self (2*m+1)
    push_cast at h
    dsimp [c]
    linear_combination h
  have fixed (j : ZMod (2*m+1)) : j=s-j ↔ j=c*s := by
    constructor
    · intro hj
      have hs : s=j+j := by linear_combination -hj
      calc
        j = (2*c)*j := by rw [inv,one_mul]
        _ = c*s := by rw [hs]; ring
    · rintro rfl
      linear_combination s*inv
  have hset : Finset.univ.filter (fun j : ZMod (2*m+1) => j ≠ s-j) =
      Finset.univ.erase (c*s) := by
    ext j; simp [fixed j]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

/-- Convert isotropic coordinates to Cartesian coordinates and apply the
projectivity [X:Y:Z] ↦ [X:Y:Y+2Z]. The common scale is 2i. -/
def chart (p : V) : V :=
  (Complex.I*(p.1+p.2.1), p.1-p.2.1, p.1-p.2.1+4*Complex.I*p.2.2)

theorem chart_det (p a b : V) :
    det (chart p) (chart a) (chart b) = 8*det p a b := by
  calc
    _ = -(8*Complex.I^2)*det p a b := by dsimp [chart,det,dot,cross]; ring
    _ = _ := by rw [Complex.I_sq]; ring

noncomputable def phase {n : ℕ} (ζ : ℂ) (j : ZMod n) : ℂ := ζ^j.val

private theorem phase_add {n : ℕ} [NeZero n] {ζ : ℂ} (h : IsPrimitiveRoot ζ n)
    (j k : ZMod n) : phase ζ (j+k) = phase ζ j * phase ζ k := by
  dsimp [phase]
  rw [ZMod.val_add, ← pow_add]
  simpa only [← h.eq_orderOf] using pow_mod_orderOf ζ (j.val+k.val)

private theorem phase_inj {n : ℕ} [NeZero n] {ζ : ℂ} (h : IsPrimitiveRoot ζ n) :
    Function.Injective (phase (n:=n) ζ) := by
  intro j k eq
  exact ZMod.val_injective _ (h.pow_inj j.val_lt k.val_lt eq)

noncomputable def vertex {n : ℕ} (ζ : ℂ) (j : ZMod n) : V :=
  chart ((phase ζ j)^2,1,phase ζ j)

noncomputable def direction {n : ℕ} (ζ : ℂ) (s : ZMod n) : V := chart (-phase ζ s,1,0)

theorem finite_vertices {n : ℕ} [NeZero n] {ζ : ℂ} (h : IsPrimitiveRoot ζ n)
    (j : ZMod n) : (vertex ζ j).2.2 ≠ 0 := by
  have hu : ‖phase ζ j‖ = 1 := by simp [phase,norm_pow,h.norm'_eq_one (NeZero.ne n)]
  intro zero
  change (phase ζ j)^2-1+4*Complex.I*phase ζ j=0 at zero
  have bound : ‖4*Complex.I*phase ζ j‖ ≤ 2 := calc
    _ = ‖1-(phase ζ j)^2‖ := by congr 1; linear_combination zero
    _ ≤ ‖(1:ℂ)‖+‖(phase ζ j)^2‖ := norm_sub_le ..
    _ = 2 := by norm_num [norm_pow,hu]
  norm_num [norm_mul,hu] at bound

theorem distinct_direction_pins {n : ℕ} [NeZero n] {ζ : ℂ} (h : IsPrimitiveRoot ζ n)
    {s t : ZMod n} (hne : s ≠ t) : cross (direction ζ s) (direction ζ t) ≠ 0 := by
  intro eq
  have coord := congrArg (fun v : V => v.2.2) eq
  have zero : 2*Complex.I*(phase ζ s-phase ζ t)=0 := by
    dsimp [direction,chart,cross] at coord
    linear_combination coord
  exact (sub_ne_zero.mpr ((phase_inj h).ne hne)) ((mul_eq_zero.mp zero).resolve_left (by simp))

theorem three_vertices {n : ℕ} [NeZero n] {ζ : ℂ} (h : IsPrimitiveRoot ζ n)
    {j k l : ZMod n} (jk : j ≠ k) (lj : l ≠ j) (lk : l ≠ k) :
    det (vertex ζ l) (vertex ζ j) (vertex ζ k) ≠ 0 := by
  have factor : det (vertex ζ l) (vertex ζ j) (vertex ζ k) =
      8*(phase ζ k-phase ζ j)*(phase ζ l-phase ζ j)*(phase ζ l-phase ζ k) := by
    dsimp only [vertex]
    rw [chart_det]; dsimp [det,dot,cross]; ring
  rw [factor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ((phase_inj h).ne jk.symm)))
    (sub_ne_zero.mpr ((phase_inj h).ne lj))) (sub_ne_zero.mpr ((phase_inj h).ne lk))

noncomputable def chordsAt {n : ℕ} [NeZero n] (ζ : ℂ) (s : ZMod n) :
    Finset (ZMod n × ZMod n) := by
  classical
  exact Finset.univ.filter (fun jk => jk.1 ≠ jk.2 ∧ det (direction ζ s) (vertex ζ jk.1) (vertex ζ jk.2) = 0)

/-- An exact count for the determinant of the actual projected vertices
at every direction pin of an odd-order regular polygon. The last coordinate
certifies that the pin lies in the finite chart. -/
theorem projected_odd_chords (m : ℕ) {ζ : ℂ} (h : IsPrimitiveRoot ζ (2*m+1))
    (s : ZMod (2*m+1)) : (direction ζ s).2.2 ≠ 0 ∧ (chordsAt ζ s).card = 2*m := by
  classical
  have inj := phase_inj h
  constructor
  · change -phase ζ s-1+4*Complex.I*0 ≠ 0
    intro zero
    have minus : phase ζ s = -1 := by linear_combination -zero
    have one : (phase ζ s)^(2*m+1) = 1 := by
      dsimp [phase]; rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one,one_pow]
    rw [minus,pow_succ,pow_mul] at one
    norm_num at one
  · let starts := Finset.univ.filter (fun j : ZMod (2*m+1) => j ≠ s-j)
    have pairs : chordsAt ζ s = starts.image (fun j => (j,s-j)) := by
      ext ⟨j,k⟩
      simp only [chordsAt,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · rintro ⟨ne,inc⟩
        have h0 : det (-phase ζ s,1,0) ((phase ζ j)^2,1,phase ζ j) ((phase ζ k)^2,1,phase ζ k) = 0 := by
          simpa [direction,vertex,chart_det] using inc
        have add : j+k=s := inj ((phase_add h j k).trans ((horizon_chord_iff _ _ _ (inj.ne ne)).mp h0))
        have eq : s-j=k := by rw [← add]; abel
        exact ⟨j,by simpa [starts,eq] using ne,by rw [eq]⟩
      · rintro ⟨a,ha,eq⟩
        have hj := congrArg Prod.fst eq
        have hk := congrArg Prod.snd eq
        change a=j at hj
        change s-a=k at hk
        subst j; subst k
        have ne : a≠s-a := (Finset.mem_filter.mp ha).2
        refine ⟨ne,?_⟩
        have eq := (horizon_chord_iff (phase ζ s) _ _ (inj.ne ne)).mpr (by
          rw [← phase_add h]; congr 1; abel)
        simpa [direction,vertex,chart_det] using eq
    rw [pairs,Finset.card_image_of_injective _ (fun a b e => congrArg Prod.fst e)]
    exact odd_direction_count m s

/-- The collinearity identities for the two real homologies in the experiment. -/
theorem witness_pencils (x y : ℂ) :
    det (1,2,1) (x,y,1) (x+y,3*y,1+y) = 0 ∧
    det (1,4,1) (x,y,1) (x-y,-3*y,1-y) = 0 := by
  constructor <;> dsimp [det,dot,cross] <;> ring

/-- Weighted fiber count for ordinary pins and a bounded exceptional set. -/
theorem fiber_count {P : Type*} [DecidableEq P] (pins bad : Finset P)
    (deg : P → ℕ) (weight regular extra : ℕ)
    (ordinary : ∀ p ∈ pins, p ∉ bad → deg p ≤ regular)
    (exceptional : ∀ p ∈ pins, p ∈ bad → weight*deg p ≤ extra) :
    weight*(∑ p ∈ pins, deg p) ≤ weight*regular*pins.card + extra*bad.card := by
  classical
  let g := fun p => weight*deg p
  have split := Finset.sum_filter_add_sum_filter_not pins (fun p => p ∈ bad) g
  have reg : ∑ p ∈ pins.filter (fun p => p ∉ bad), g p ≤ pins.card*(weight*regular) := by
    calc
      _ ≤ ∑ _p ∈ pins.filter (fun p => p ∉ bad), weight*regular := Finset.sum_le_sum (by
        intro p hp; exact Nat.mul_le_mul_left _ (ordinary p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2))
      _ ≤ _ := by
        simp only [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
  have exc : ∑ p ∈ pins.filter (fun p => p ∈ bad), g p ≤ bad.card*extra := by
    calc
      _ ≤ ∑ _p ∈ pins.filter (fun p => p ∈ bad), extra := Finset.sum_le_sum (by
        intro p hp; exact exceptional p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
      _ ≤ _ := by
        simp only [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2))
  rw [Finset.mul_sum]
  change (∑ p ∈ pins, g p) ≤ _
  rw [← split, Nat.mul_comm extra, Nat.mul_comm (weight*regular)]
  omega

theorem rainbow_bound (N s R : ℕ) (small : 4*s ≤ N)
    (pencils : 3*R ≤ 3*88*s + 4*(N-s) ∨ 3*R ≤ 3*66*s + 10*(N-s)) :
    R ≤ 23*N := by omega

theorem four_patch_bound (N repeated rainbow allLines : ℕ)
    (hr : 4*repeated ≤ 49*N) (hc : rainbow ≤ 23*N) (cover : allLines ≤ repeated+rainbow) :
    4*allLines ≤ 141*N := by omega

/-- Uniform ordered-triple bound after summing over both endpoint colors. -/
theorem all_triples {I : Type*} (colors : Finset I) (size : I → ℕ) (count : I → I → ℕ)
    (N D : ℕ) (partition : ∑ i ∈ colors, size i = N)
    (pairBound : ∀ i ∈ colors, ∀ j ∈ colors, count i j ≤ 88*N+(2*D+4)*size i) :
    (∑ i ∈ colors, ∑ j ∈ colors, count i j) ≤ (88*colors.card^2+(2*D+4)*colors.card)*N := by
  calc
    _ ≤ ∑ i ∈ colors, ∑ _j ∈ colors, (88*N+(2*D+4)*size i) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (pairBound i hi))
    _ = _ := by
      simp only [Finset.sum_const,smul_eq_mul,Nat.mul_add,Finset.sum_add_distrib]
      simp only [← Finset.mul_sum,partition]
      ring

/-- On lines supporting at least three points, the ordered pairs are
bounded by the ordered triples even when some lines contain more than four. -/
theorem nonordinary_pairs {L : Type*} (rich : Finset L) (size : L → ℕ)
    (three : ∀ l ∈ rich, 3 ≤ size l) :
    (∑ l ∈ rich, size l*(size l-1)) ≤ ∑ l ∈ rich, size l*(size l-1)*(size l-2) := by
  apply Finset.sum_le_sum
  intro l hl
  exact Nat.le_mul_of_pos_right _ (by have := three l hl; omega)

end ProjectivePolygons
