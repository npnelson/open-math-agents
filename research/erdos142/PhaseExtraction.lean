import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1
import Mathlib

/-! Extracting three-free subsets by rotating and rounding, for the relative-density
branch of Erdős 142. The two imported reductions supply the interval extremizer
and the equivalence with positive-step progressions. -/

namespace Erdos142.PhaseExtraction

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1

private lemma midpoint {B : Finset ℕ} (hf : (B : Set ℕ).IsAPOfLengthFree 3)
    {i j k : ℕ} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (h : i+k = j+j) : i = j := by
  have no := no_positive_step (by decide : 1 < 3) hf
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply no ⟨i, j-i, by omega, ?_⟩
    intro t ht
    interval_cases t <;> try simp only [zero_mul, one_mul, add_zero]
    · exact hi
    · simpa [show i+(j-i) = j by omega] using hj
    · simpa [show i+2*(j-i) = k by omega] using hk
  · apply no ⟨k, j-k, by omega, ?_⟩
    intro t ht
    interval_cases t <;> try simp only [zero_mul, one_mul, add_zero]
    · exact hk
    · simpa [show k+(j-k) = j by omega] using hj
    · simpa [show k+2*(j-k) = i by omega] using hi

/-- The bins are half-open. Keeping the floor before reduction makes the
rounding error in a midpoint identity at most one. -/
noncomputable def bin (m : ℕ) (α : ℝ) (x : ℕ) : ZMod (4*m) :=
  (⌊(4*m : ℝ)*α*x⌋ : ℤ)

private lemma labels {m i j k : ℕ} {u v w : ℤ} {s : ZMod (4*m)}
    (hi : i ∈ Icc 1 m) (hj : j ∈ Icc 1 m) (hk : k ∈ Icc 1 m)
    (hu : (u : ZMod (4*m)) - 2*i = s) (hv : (v : ZMod (4*m)) - 2*j = s)
    (hw : (w : ZMod (4*m)) - 2*k = s)
    (herr : |u+w-2*v| ≤ 1) : i+k = j+j := by
  have hz : ((u+w-2*v - 2*((i:ℤ)+k-2*j) : ℤ) : ZMod (4*m)) = 0 := by
    push_cast
    linear_combination hu + hw - 2*hv
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  push_cast at hl
  have he : u+w-2*v = 2*((i:ℤ)+k-2*j + 2*m*l) := by linarith only [hl]
  have hzero : u+w-2*v = 0 := by
    obtain ⟨hlo,hup⟩ := abs_le.mp herr
    omega
  have hd : (2*(m:ℤ)) ∣ (i:ℤ)+k-2*j :=
    ⟨-l, by linarith only [hl,hzero]⟩
  obtain ⟨_,_⟩ := mem_Icc.mp hi
  obtain ⟨_,_⟩ := mem_Icc.mp hj
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  have heq := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega,by omega⟩)
  omega

private lemma rounding (a : ℝ) (x d : ℕ) :
    |⌊a*x⌋ + ⌊a*(x+2*d : ℕ)⌋ - 2*⌊a*(x+d : ℕ)⌋| ≤ 1 := by
  have eq : a*(x:ℝ) + a*((x+2*d : ℕ):ℝ) = 2*(a*((x+d : ℕ):ℝ)) := by
    push_cast
    ring
  have low : (-2:ℝ) < (⌊a*x⌋:ℝ) + (⌊a*(x+2*d : ℕ)⌋:ℝ) - 2*(⌊a*(x+d : ℕ)⌋:ℝ) := by
    linarith only [eq, Int.lt_floor_add_one (a*x), Int.lt_floor_add_one (a*(x+2*d : ℕ)),
      Int.floor_le (a*(x+d : ℕ))]
  have high : (⌊a*x⌋:ℝ) + (⌊a*(x+2*d : ℕ)⌋:ℝ) - 2*(⌊a*(x+d : ℕ)⌋:ℝ) < 2 := by
    linarith only [eq, Int.floor_le (a*x), Int.floor_le (a*(x+2*d : ℕ)),
      Int.lt_floor_add_one (a*(x+d : ℕ))]
  have low' : -2 < ⌊a*x⌋ + ⌊a*(x+2*d : ℕ)⌋ - 2*⌊a*(x+d : ℕ)⌋ := by exact_mod_cast low
  have high' : ⌊a*x⌋ + ⌊a*(x+2*d : ℕ)⌋ - 2*⌊a*(x+d : ℕ)⌋ < 2 := by exact_mod_cast high
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- If no bin contains a full nonconstant triple, a single translate of the
doubled palette extracts the stated proportion of the whole set. -/
theorem extract (A : Finset ℕ) (m : ℕ) (hm : 0 < m) (α : ℝ)
    (hbin : ∀ x d : ℕ, 0 < d → x ∈ A → x+d ∈ A → x+2*d ∈ A →
      bin m α x = bin m α (x+d) → bin m α x = bin m α (x+2*d) → False) :
    ∃ U ⊆ A, (U : Set ℕ).IsAPOfLengthFree 3 ∧ A.card * r 3 m ≤ 4*m*U.card := by
  classical
  let : NeZero (4*m) := ⟨by omega⟩
  obtain ⟨B,hB,hfree,hsize⟩ := extremizer (by decide : 1 < 3) m
  let shift (p : ℕ × ℕ) : ZMod (4*m) := bin m α p.1 - 2*p.2
  let pairs := A ×ˢ B
  let fiber (s : ZMod (4*m)) := pairs.filter fun p => shift p = s
  obtain ⟨s, -, hmax⟩ := univ.exists_max_image (fun t => (fiber t).card) univ_nonempty
  let U := (fiber s).image Prod.fst
  have member {x : ℕ} (h : x ∈ U) : x ∈ A ∧ ∃ i ∈ B, bin m α x - 2*i = s := by
    obtain ⟨⟨y,i⟩,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hs⟩ := mem_filter.mp hy
    exact ⟨(mem_product.mp hp).1,i,(mem_product.mp hp).2,hs⟩
  refine ⟨U, fun x hx => (member hx).1, free_of_no_step (by decide : 1 < 3) ?_, ?_⟩
  · rintro ⟨x,d,hd,ht⟩
    obtain ⟨hx,i,hi,hu⟩ := member (by simpa using ht 0 (by decide) : x ∈ U)
    obtain ⟨hy,j,hj,hv⟩ := member (by simpa using ht 1 (by decide) : x+d ∈ U)
    obtain ⟨hz,k,hk,hw⟩ := member (ht 2 (by decide))
    have hl := labels (hB hi) (hB hj) (hB hk) hu hv hw (rounding ((4*m:ℝ)*α) x d)
    have hij := midpoint hfree hi hj hk hl
    have hkj : k = j := by omega
    subst i
    subst k
    exact hbin x d hd hx hy hz (sub_left_inj.mp (hu.trans hv.symm))
      (sub_left_inj.mp (hu.trans hw.symm))
  · have inject : Set.InjOn Prod.fst (fiber s : Set (ℕ × ℕ)) := by
      rintro ⟨x,i⟩ ha ⟨y,j⟩ hb hxy
      change x = y at hxy
      subst y
      obtain ⟨hpair,hi⟩ := mem_filter.mp ha
      obtain ⟨hpair',hj⟩ := mem_filter.mp hb
      have hei : ((2*i : ℕ) : ZMod (4*m)) = ((2*j : ℕ) : ZMod (4*m)) := by
        push_cast
        exact sub_right_inj.mp (hi.trans hj.symm)
      have hil := (mem_Icc.mp (hB (mem_product.mp hpair).2)).2
      have hjl := (mem_Icc.mp (hB (mem_product.mp hpair').2)).2
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hei
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      congr 1
      omega
    have total : pairs.card = ∑ t : ZMod (4*m), (fiber t).card :=
      card_eq_sum_card_fiberwise (f := shift) (fun _ _ => mem_univ _)
    calc
      A.card * r 3 m = pairs.card := by simp [pairs,hsize]
      _ = _ := total
      _ ≤ ∑ _t : ZMod (4*m), (fiber s).card := sum_le_sum hmax
      _ = 4*m*U.card := by simp [U,card_image_of_injOn inject,ZMod.card]

/-- Over two steps the first and last points still lie in one bin. The
midpoint identity for the floors rules out a spurious half-integer step. -/
private lemma near_integer {m x d : ℕ} (hm : 0 < m) (α : ℝ)
    (h : bin m α x = bin m α (x+d)) (h' : bin m α x = bin m α (x+2*d)) :
    ∃ z : ℤ, |α*(d:ℝ) - z| < 1/(8*(m:ℝ)) := by
  let a : ℝ := (4*m:ℝ)*α
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ⌊a*x⌋ ⌊a*(x+d : ℕ)⌋ (4*m)).mp h
  have hdvd : ((4*m:ℕ):ℤ) ∣ ⌊a*x⌋ + ⌊a*(x+2*d:ℕ)⌋ - 2*⌊a*(x+d:ℕ)⌋ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    change bin m α x + bin m α (x+2*d) - 2*bin m α (x+d) = 0
    rw [← h, ← h']
    ring
  have mid := Int.eq_zero_of_abs_lt_dvd hdvd ((rounding a x d).trans_lt (by omega))
  have last : ⌊a*(x+2*d:ℕ)⌋ - ⌊a*x⌋ = 8*(m:ℤ)*z := by
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hz
    linarith only [mid,hz]
  have hz' : (⌊a*(x+2*d : ℕ)⌋:ℝ) - (⌊a*x⌋:ℝ) = 8*m*(z:ℝ) := by exact_mod_cast last
  have split : a*((x+2*d:ℕ):ℝ) = a*x + 2*(a*d) := by push_cast; ring
  have low := Int.floor_le (a*x)
  have high := Int.lt_floor_add_one (a*x)
  have low' := Int.floor_le (a*(x+2*d : ℕ))
  have high' := Int.lt_floor_add_one (a*(x+2*d : ℕ))
  have scale : 0 < (8*(m:ℝ)) := by positivity
  refine ⟨z, (lt_div_iff₀ scale).mpr ?_⟩
  rw [← abs_of_pos scale, ← abs_mul]
  apply abs_lt.mpr
  dsimp [a] at *
  constructor <;> linarith only [low,high,low',high',hz',split]

private lemma pack (edge : Finset ℕ → Prop) (size : ∀ e, edge e → e.card = 3)
    (A : Finset ℕ) : ∃ C ⊆ A, (∀ e ⊆ C, ¬edge e) ∧
      ∃ E : List (Finset ℕ), E.Pairwise Disjoint ∧
        (∀ e ∈ E, e ⊆ A ∧ edge e) ∧ C.card + 3*E.length = A.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases has : ∃ e ⊆ A, edge e
    · obtain ⟨e,he,hedge⟩ := has
      have hc := size e hedge
      have hsub := sdiff_ssubset he (card_pos.mp (by omega))
      obtain ⟨C,hC,hclean,E,hdis,hE,hcount⟩ := ih (A \ e) hsub
      have sub : A \ e ⊆ A := sdiff_subset
      refine ⟨C,hC.trans sub,hclean,e::E,List.pairwise_cons.mpr ⟨?_,hdis⟩,?_,?_⟩
      · intro f hf
        exact Finset.disjoint_left.mpr fun x hx hxf => (mem_sdiff.mp ((hE f hf).1 hxf)).2 hx
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨he,hedge⟩
        · exact ⟨(hE f hf).1.trans sub,(hE f hf).2⟩
      · rw [card_sdiff_of_subset he] at hcount
        have := card_le_card he
        simp only [List.length_cons]
        omega
    · exact ⟨A,Subset.rfl,fun e he h => has ⟨e,he,h⟩,[],by simp,by simp,by simp⟩

/-- At every frequency, disjoint near-integer-step triples account for all
but an explicitly extractable portion of an arbitrary interval subset. -/
theorem resonant_matching {A : Finset ℕ} {N m : ℕ} (hA : A ⊆ Icc 1 N)
    (hm : 0 < m) (α : ℝ) :
    ∃ E : List (Finset ℕ), E.Pairwise Disjoint ∧
      (∀ e ∈ E, e ⊆ A ∧ ∃ x d : ℕ, 0 < d ∧ e = {x,x+d,x+2*d} ∧
        ∃ z : ℤ, |α*(d:ℝ) - z| < 1/(8*(m:ℝ))) ∧
      (A.card - 3*E.length) * r 3 m ≤ 4*m*r 3 N := by
  classical
  let edge (e : Finset ℕ) := ∃ x d : ℕ, 0 < d ∧ e = {x,x+d,x+2*d} ∧
    bin m α x = bin m α (x+d) ∧ bin m α x = bin m α (x+2*d)
  have size : ∀ e, edge e → e.card = 3 := by
    rintro _ ⟨x,d,hd,rfl,-,-⟩
    rw [card_insert_of_notMem, card_pair (by omega : x+d ≠ x+2*d)]
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨C,hC,hclean,E,hdis,hE,hcount⟩ := pack edge size A
  have no x d (hd : 0 < d) (hx : x ∈ C) (hy : x+d ∈ C) (hz : x+2*d ∈ C)
      (hxy : bin m α x = bin m α (x+d)) (hxz : bin m α x = bin m α (x+2*d)) : False := by
    exact hclean {x,x+d,x+2*d} (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hx,hy,hz⟩)
      ⟨x,d,hd,rfl,hxy,hxz⟩
  obtain ⟨U,hU,hfree,hlarge⟩ := extract C m hm α no
  refine ⟨E,hdis,?_,?_⟩
  · intro e he
    obtain ⟨hsub,x,d,hd,hform,hxy,hxz⟩ := hE e he
    exact ⟨hsub,x,d,hd,hform,near_integer hm α hxy hxz⟩
  · rw [show A.card - 3*E.length = C.card by omega]
    exact hlarge.trans (Nat.mul_le_mul_left _ (card_le_r (hU.trans (hC.trans hA)) hfree))

/-- Violation of the exponent-two-thirds estimate at this scale forces a
linear-sized matching at *every* rotation with a sufficiently large palette. -/
theorem cubic_obstruction {A : Finset ℕ} {N m : ℕ} (hA : A ⊆ Icc 1 N)
    (hm : 0 < m) (budget : (8*m)^2*A.card ≤ N*(r 3 m)^2)
    (bad : N*(r 3 N)^2 < A.card^3) (α : ℝ) :
    ∃ E : List (Finset ℕ), E.Pairwise Disjoint ∧
      (∀ e ∈ E, e ⊆ A ∧ ∃ x d : ℕ, 0 < d ∧ e = {x,x+d,x+2*d} ∧
        ∃ z : ℤ, |α*(d:ℝ)-z| < 1/(8*(m:ℝ))) ∧ A.card < 6*E.length := by
  obtain ⟨E,dis,inside,bound⟩ := resonant_matching hA hm α
  refine ⟨E,dis,inside,?_⟩
  by_contra! small
  have half : A.card ≤ 2*(A.card-3*E.length) := by omega
  have ab : A.card * r 3 m ≤ (8*m)*r 3 N := calc
    _ ≤ 2*(A.card-3*E.length) * r 3 m := Nat.mul_le_mul_right _ half
    _ = 2*((A.card-3*E.length) * r 3 m) := by ring
    _ ≤ 2*(4*m*r 3 N) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring
  have incompatible : (8*m)^2 * A.card^3 ≤ (8*m)^2 * (N*(r 3 N)^2) := calc
    _ = ((8*m)^2*A.card)*A.card^2 := by ring
    _ ≤ (N*(r 3 m)^2)*A.card^2 := Nat.mul_le_mul_right _ budget
    _ = N*(A.card*r 3 m)^2 := by ring
    _ ≤ N*((8*m)*r 3 N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _)
    _ = _ := by ring
  exact (Nat.not_lt_of_ge incompatible) (Nat.mul_lt_mul_of_pos_left bad (by positivity))

/-- The palette budget can use the explicit Mathlib Behrend bound. Translating
by one identifies its zero-based witness with a subset of the project's interval. -/
theorem palette_lower (m : ℕ) :
    (m:ℝ)*Real.exp (-4*Real.sqrt (Real.log m)) ≤ (r 3 m : ℝ) := by
  obtain ⟨B,hB,hsize,hfree⟩ := rothNumberNat_spec m
  let U := B.image Nat.succ
  have hU : U ⊆ Icc 1 m := by
    rintro _ hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hB hb)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have no : (U : Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_no_step (by decide : 1 < 3)
    rintro ⟨x,d,hd,h⟩
    obtain ⟨i,hi,hx⟩ := mem_image.mp (by simpa using h 0 (by decide) : x ∈ U)
    obtain ⟨j,hj,hy⟩ := mem_image.mp (by simpa using h 1 (by decide) : x+d ∈ U)
    obtain ⟨k,hk,hz⟩ := mem_image.mp (h 2 (by decide))
    have := hfree hi hj hk (by omega)
    omega
  have bound := card_le_r hU no
  rw [show U.card = rothNumberNat m by simpa [U,card_image_of_injective _ Nat.succ_injective] using hsize] at bound
  exact (Behrend.roth_lower_bound (N := m)).trans (by exact_mod_cast bound)

/-- A frequency avoiding every realized step gives an internal three-free subset. -/
theorem separated_steps (A : Finset ℕ) {m : ℕ} (hm : 0 < m) (α : ℝ)
    (sep : ∀ x d : ℕ, 0 < d → x ∈ A → x+d ∈ A → x+2*d ∈ A →
      ∀ z : ℤ, 1/(8*(m:ℝ)) ≤ |α*(d:ℝ)-z|) :
    ∃ U ⊆ A, (U : Set ℕ).IsAPOfLengthFree 3 ∧ A.card*r 3 m ≤ 4*m*U.card := by
  apply extract A m hm α
  intro x d hd hx hy hz hxy hxz
  obtain ⟨z,near⟩ := near_integer hm α hxy hxz
  exact near.not_ge (sep x d hd hx hy hz z)

/-- Product lower bound for comparing the palette density at K and at K log K.
The low digits lie in a half-interval, so their midpoint equation has no carry. -/
theorem mixed_palette_product {k t m ℓ : ℕ} (length : 3 ≤ ℓ) (hk : 0 < k)
    (space : 2*k*t ≤ m) : r 3 k * r ℓ t ≤ r ℓ m := by
  classical
  obtain ⟨B,hB,hb,bs⟩ := extremizer (by decide : 1 < 3) k
  obtain ⟨T,hT,ht,ts⟩ := extremizer (show 1 < ℓ by omega) t
  let code (p : ℕ × ℕ) := p.1 + 2*k*(p.2-1)
  let U := (B ×ˢ T).image code
  have bounds {p : ℕ × ℕ} (hp : p ∈ B ×ˢ T) :
      p.1 ∈ Icc 1 k ∧ p.2 ∈ Icc 1 t := ⟨hB (mem_product.mp hp).1,hT (mem_product.mp hp).2⟩
  have remn {p : ℕ × ℕ} (hp : p ∈ B ×ˢ T) : code p % (2*k) = p.1 := by
    have := (mem_Icc.mp (bounds hp).1).2
    simp [code,Nat.mod_eq_of_lt (by omega : p.1 < 2*k)]
  have inj : Set.InjOn code (B ×ˢ T : Finset _) := by
    intro p hp q hq he
    have low := (remn hp).symm.trans ((congrArg (· % (2*k)) he).trans (remn hq))
    have hi := (mem_Icc.mp (bounds hp).2).1
    have hj := (mem_Icc.mp (bounds hq).2).1
    have same : 2*k*(p.2-1) = 2*k*(q.2-1) := by simp_all only [code,Nat.add_right_inj]
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*k) same
    exact Prod.ext low (by omega)
  have inRange : U ⊆ Icc 1 m := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨i₁,i₂⟩ := mem_Icc.mp (bounds hp).1
    obtain ⟨j₁,j₂⟩ := mem_Icc.mp (bounds hp).2
    have step : 2*k*(p.2-1) + 2*k = 2*k*p.2 := by
      rw [← Nat.mul_succ, show (p.2-1).succ = p.2 by omega]
    have := Nat.mul_le_mul_left (2*k) j₂
    exact mem_Icc.mpr ⟨by dsimp [code]; omega,by dsimp [code]; omega⟩
  have quo {p : ℕ × ℕ} (hp : p ∈ B ×ˢ T) : code p / (2*k) = p.2-1 := by
    have := (mem_Icc.mp (bounds hp).1).2
    simp [code,Nat.add_mul_div_left _ _ (by omega : 0<2*k),Nat.div_eq_of_lt (by omega : p.1<2*k)]
  have free : (U : Set ℕ).IsAPOfLengthFree ℓ := by
    apply free_of_no_step (by omega)
    rintro ⟨x,d,hd,h⟩
    obtain ⟨p,hp,hx⟩ := mem_image.mp (by simpa using h 0 (by omega) : x ∈ U)
    obtain ⟨q,hq,hy⟩ := mem_image.mp (by simpa using h 1 (by omega) : x+d ∈ U)
    obtain ⟨s,hs,hz⟩ := mem_image.mp (h 2 (by omega))
    have mid : code p + code s = code q + code q := by omega
    have castMid : (p.1:ℤ) + (2*k:ℤ)*(p.2-1:ℕ) + ((s.1:ℤ)+(2*k:ℤ)*(s.2-1:ℕ)) =
        (q.1:ℤ)+(2*k:ℤ)*(q.2-1:ℕ) + ((q.1:ℤ)+(2*k:ℤ)*(q.2-1:ℕ)) := by
      dsimp [code] at mid
      exact_mod_cast mid
    have dvd : (2*(k:ℤ)) ∣ (p.1:ℤ) + s.1 - 2*q.1 :=
      ⟨2*((q.2-1:ℕ):ℤ) - (p.2-1:ℕ) - (s.2-1:ℕ),by linarith only [castMid]⟩
    have ip := mem_Icc.mp (bounds hp).1
    have iq := mem_Icc.mp (bounds hq).1
    have ir := mem_Icc.mp (bounds hs).1
    have low := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.mpr ⟨by omega,by omega⟩)
    have low' := midpoint hb (mem_product.mp hp).1 (mem_product.mp hq).1
      (mem_product.mp hs).1 (by omega)
    have diff : (2*k)*(q.2-1) = (2*k)*(p.2-1)+d := by
      dsimp only [code] at hx hy
      omega
    have divs : (2*k:ℕ) ∣ d := by
      have both : (2*k) ∣ (2*k)*(p.2-1)+d := diff ▸ dvd_mul_right _ _
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp both
    obtain ⟨step,rfl⟩ := divs
    have pos : 0 < step := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hd
    apply no_positive_step (by omega : 1<ℓ) ht ⟨p.2,step,pos,?_⟩
    intro i hi
    obtain ⟨v,hv,eq⟩ := mem_image.mp (h i hi)
    rw [←hx,Nat.mul_left_comm i (2*k) step] at eq
    have high := congrArg (· / (2*k)) eq
    change code v / (2*k) = (code p + (2*k)*(i*step)) / (2*k) at high
    rw [quo hv,Nat.add_mul_div_left _ _ (by omega),quo hp] at high
    have := (mem_Icc.mp (bounds hp).2).1
    have := (mem_Icc.mp (bounds hv).2).1
    change p.2+i*step ∈ T
    rw [show p.2+i*step = v.2 by omega]
    exact (mem_product.mp hv).2
  simpa [U,card_image_of_injOn inj,bs,ts] using card_le_r inRange free

theorem palette_product {k t m : ℕ} (hk : 0 < k) (space : 2*k*t ≤ m) :
    r 3 k * r 3 t ≤ r 3 m :=
  mixed_palette_product (by decide) hk space

end Erdos142.PhaseExtraction
