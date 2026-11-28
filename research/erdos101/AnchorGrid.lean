import Mathlib

/-! Incidence certificate for the four-bundle pseudoline model of the anchor
condition in Erdős 101, R3.H2. The local topological construction realizing
these incidences is in README.md. No declaration assumes the Erdős conjecture. -/

namespace AnchorGrid

inductive Direction | vertical | horizontal | plus | minus
  deriving DecidableEq

open Direction

instance : Fintype Direction where
  elems := {vertical, horizontal, plus, minus}
  complete d := by cases d <;> decide

noncomputable section

abbrev Wire := Direction × ℤ

def offset : Direction → ℚ × ℚ → ℚ
  | vertical, p => p.1
  | horizontal, p => p.2
  | plus, p => p.1 + p.2
  | minus, p => p.1 - p.2

/-- A finite crossing of the original bundles, or a double crossing inserted
when resolving one bundle's pencil. Only ordered pairs name inserted crossings. -/
inductive Crossing
  | grid (p : ℚ × ℚ)
  | split (d : Direction) (a b : ℤ)
  deriving DecidableEq

def Hits (w : Wire) : Crossing → Prop
  | .grid p => offset w.1 p = w.2
  | .split d a b => a < b ∧ w.1 = d ∧ (w.2 = a ∨ w.2 = b)

noncomputable def block (S : Finset Wire) (c : Crossing) : Finset Wire := by
  classical exact S.filter (fun w => Hits w c)

lemma block_card_le_four (S : Finset Wire) (c : Crossing) : (block S c).card ≤ 4 := by
  classical
  cases c with
  | grid p =>
    have h : Set.InjOn Prod.fst (block S (.grid p) : Set Wire) := by
      rintro ⟨d,k⟩ hk ⟨e,l⟩ hl hde
      change d = e at hde
      subst e
      have hk' : offset d p = k := (Finset.mem_filter.mp hk).2
      have hl' : offset d p = l := (Finset.mem_filter.mp hl).2
      have he : k = l := by exact_mod_cast hk'.symm.trans hl'
      simp [he]
    exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) h).trans
      (by decide : (Finset.univ : Finset Direction).card ≤ 4)
  | split d a b =>
    have hs : block S (.split d a b) ⊆ {(d,a), (d,b)} := by
      rintro ⟨e,k⟩ hw
      obtain ⟨_, rfl, rfl | rfl⟩ := (Finset.mem_filter.mp hw).2
      all_goals simp
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by simp))

def interval (r : ℤ) := Finset.Icc (-r) r

def offsets (h : ℤ) : Finset ℤ :=
  interval h ∪ (interval (2*h)).image (fun q => h*q)

noncomputable def wires (h : ℤ) : Finset Wire :=
  Finset.univ ×ˢ interval (2*h^2)

noncomputable def anchors (h : ℤ) : Finset Wire :=
  Finset.univ ×ˢ offsets h

lemma offset_range {h k : ℤ} (hh : 1 ≤ h) (hk : k ∈ offsets h) :
    k ∈ interval (2*h^2) := by
  rcases Finset.mem_union.mp hk with small | multiple
  · obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp small
    apply Finset.mem_Icc.mpr
    constructor <;> nlinarith [sq_nonneg (h-1)]
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp multiple
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hq
    apply Finset.mem_Icc.mpr
    constructor <;> nlinarith [mul_nonneg (by omega : 0 ≤ h) (sub_nonneg.mpr lo),
      mul_nonneg (by omega : 0 ≤ h) (sub_nonneg.mpr hi)]

theorem anchors_subset {h : ℤ} (hh : 1 ≤ h) : anchors h ⊆ wires h := by
  intro w hw
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, offset_range hh (Finset.mem_product.mp hw).2⟩

lemma small_mem {h a : ℤ} (lo : -h ≤ a) (hi : a ≤ h) : a ∈ offsets h :=
  Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)

lemma multiple_mem {h q : ℤ} (lo : -(2*h) ≤ q) (hi : q ≤ 2*h) : h*q ∈ offsets h :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨lo,hi⟩, rfl⟩)

def AnchoredAt (B : Finset Wire) (w : Wire) (c : Crossing) : Prop :=
  Hits w c ∧ ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ Hits u c ∧ Hits v c

abbrev GeneratedAt (h : ℤ) (w : Wire) (p : ℚ × ℚ) :=
  AnchoredAt (anchors h) w (.grid p)

private lemma at_cross {h : ℤ} (w : Wire) (p : ℚ × ℚ) (d e : Direction) (a b : ℤ)
    (ha : a ∈ offsets h) (hb : b ∈ offsets h) (hne : d ≠ e)
    (hw : offset w.1 p = w.2) (hu : offset d p = a) (hv : offset e p = b) :
    GeneratedAt h w p :=
  ⟨hw, (d,a), Finset.mem_product.mpr ⟨Finset.mem_univ _,ha⟩,
    (e,b), Finset.mem_product.mpr ⟨Finset.mem_univ _,hb⟩,
    fun he => hne (congrArg Prod.fst he), hu, hv⟩

theorem one_step {h : ℤ} (hh : 1 ≤ h) (w : Wire) (hw : w ∈ wires h)
    (hn : w ∉ anchors h) :
    ∃ p q : ℚ × ℚ, p ≠ q ∧ GeneratedAt h w p ∧ GeneratedAt h w q := by
  obtain ⟨d,k⟩ := w
  have bound := Finset.mem_Icc.mp (Finset.mem_product.mp hw).2
  change -(2*h^2) ≤ k ∧ k ≤ 2*h^2 at bound
  have missing : k ∉ offsets h := fun hk => hn (Finset.mem_product.mpr ⟨Finset.mem_univ _,hk⟩)
  let a := k % h
  let z := k / h
  let b := h*z
  have ha : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have hal : a < h := Int.emod_lt_of_pos _ (by omega)
  have hz : -(2*h) ≤ z ∧ z ≤ 2*h := by
    constructor
    · apply (Int.le_ediv_iff_mul_le (by omega : 0 < h)).mpr
      nlinarith [bound.1]
    · apply Int.le_of_lt_add_one
      apply (Int.ediv_lt_iff_lt_mul (by omega : 0 < h)).mpr
      nlinarith [bound.2]
  have hk : a + b = k := Int.emod_add_mul_ediv k h
  have hA := small_mem (by omega : -h ≤ a) (by omega : a ≤ h)
  have hN := small_mem (by omega : -h ≤ -a) (by omega : -a ≤ h)
  have hB : b ∈ offsets h := multiple_mem hz.1 hz.2
  have hNB : -b ∈ offsets h := by simpa [b] using multiple_mem (h := h) (q := -z) (by omega) (by omega)
  have apos : 0 < a := by
    by_contra! hzero
    exact missing (by simpa [show k = b by omega] using hB)
  have hab : a ≠ b := by
    intro he
    have prod : h*z = a := he.symm
    rcases le_or_gt z 0 with hneg | hpos
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ h) hneg]
    · nlinarith [mul_nonneg (by omega : 0 ≤ h) (by omega : 0 ≤ z-1)]
  have hkr : (a : ℚ) + b = k := by exact_mod_cast hk
  have hap : (0 : ℚ) < a := by exact_mod_cast apos
  have habr : (a : ℚ) ≠ b := by exact_mod_cast hab
  cases d with
  | vertical =>
    refine ⟨(k,a), (k,-a), ?_, ?_, ?_⟩
    · intro he
      have := congrArg Prod.snd he
      dsimp at this
      linarith
    · apply at_cross _ _ horizontal minus a b hA hB (by decide)
      all_goals simp [offset]
      all_goals linarith
    · apply at_cross _ _ horizontal plus (-a) b hN hB (by decide)
      all_goals simp [offset]
      all_goals linarith
  | horizontal =>
    refine ⟨(a,k), (-a,k), ?_, ?_, ?_⟩
    · intro he
      have := congrArg Prod.fst he
      dsimp at this
      linarith
    · apply at_cross _ _ vertical minus a (-b) hA hNB (by decide)
      all_goals simp [offset]
      all_goals linarith
    · apply at_cross _ _ vertical plus (-a) b hN hB (by decide)
      all_goals simp [offset]
      all_goals linarith
  | plus =>
    refine ⟨(a,b), (b,a), fun he => habr (congrArg Prod.fst he), ?_, ?_⟩
    · apply at_cross _ _ vertical horizontal a b hA hB (by decide)
      all_goals simp [offset]
      all_goals linarith
    · apply at_cross _ _ vertical horizontal b a hB hA (by decide)
      all_goals simp [offset]
      all_goals linarith
  | minus =>
    refine ⟨(a,-b), (b,-a), fun he => habr (congrArg Prod.fst he), ?_, ?_⟩
    · apply at_cross _ _ vertical horizontal a (-b) hA hNB (by decide)
      all_goals simp [offset]
      all_goals linarith
    · apply at_cross _ _ vertical horizontal b (-a) hB hN (by decide)
      all_goals simp [offset]
      all_goals linarith

private def meetAt (k l : ℚ) : Direction → Direction → ℚ × ℚ
  | vertical, horizontal => (k,l)
  | vertical, plus => (k,l-k)
  | vertical, minus => (k,k-l)
  | horizontal, vertical => (l,k)
  | horizontal, plus => (l-k,k)
  | horizontal, minus => (l+k,k)
  | plus, vertical => (l,k-l)
  | plus, horizontal => (k-l,l)
  | plus, minus => ((k+l)/2,(k-l)/2)
  | minus, vertical => (l,l-k)
  | minus, horizontal => (k+l,l)
  | minus, plus => ((k+l)/2,(l-k)/2)
  | _, _ => (0,0)

private lemma meet_iff {d e : Direction} (hne : d ≠ e) (k l : ℚ) (p : ℚ × ℚ) :
    offset d p = k ∧ offset e p = l ↔ p = meetAt k l d e := by
  obtain ⟨x,y⟩ := p
  cases d <;> cases e <;> try contradiction
  all_goals simp only [meetAt, offset, Prod.mk.injEq]
  all_goals constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem unique_crossing (u v : Wire) (huv : u ≠ v) : ∃! c, Hits u c ∧ Hits v c := by
  obtain ⟨d,k⟩ := u
  obtain ⟨e,l⟩ := v
  by_cases h : d = e
  · subst e
    have hkl : k ≠ l := fun he => huv (by rw [he])
    refine ⟨.split d (min k l) (max k l), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hkl with hlt | hgt <;> simp [Hits, min_def, max_def, *] <;> omega
    · intro c hc
      cases c with
      | grid p =>
        change offset d p = k ∧ offset d p = l at hc
        exact (hkl (by exact_mod_cast hc.1.symm.trans hc.2)).elim
      | split f a b =>
        obtain ⟨⟨hab,hdf,hk⟩, _,_,hl⟩ := hc
        change d = f at hdf
        subst f
        change k = a ∨ k = b at hk
        change l = a ∨ l = b at hl
        congr 1 <;> omega
  · refine ⟨.grid (meetAt k l d e), (meet_iff h k l _).mpr rfl, ?_⟩
    intro c hc
    cases c with
    | grid p => exact congrArg Crossing.grid ((meet_iff h k l p).mp hc)
    | split f a b => exact (h (hc.1.2.1.trans hc.2.2.1.symm)).elim

private lemma interval_card {r : ℤ} (hr : 0 ≤ r) : ((interval r).card : ℤ) = 2*r+1 := by
  simp [interval, Int.card_Icc]
  omega

theorem size_bounds {h : ℤ} (hh : 1 ≤ h) :
    ((wires h).card : ℤ) = 4*(4*h^2+1) ∧ ((anchors h).card : ℤ) ≤ 4*(6*h+2) := by
  have dirs : (Finset.univ : Finset Direction).card = 4 := by decide
  constructor
  · simp [wires, Finset.card_product, dirs, interval_card (by positivity : 0 ≤ 2*h^2)]
    ring
  · have cap := (Finset.card_union_le (interval h) ((interval (2*h)).image (fun q => h*q))).trans
        (Nat.add_le_add_left (Finset.card_image_le) _)
    change (offsets h).card ≤ (interval h).card + (interval (2*h)).card at cap
    have hcap : ((offsets h).card : ℤ) ≤ ((interval h).card : ℤ) + ((interval (2*h)).card : ℤ) := by
      exact_mod_cast cap
    rw [interval_card (by omega : 0 ≤ h), interval_card (by omega : 0 ≤ 2*h)] at hcap
    simp [anchors, Finset.card_product, dirs]
    linarith

def square (h : ℤ) := interval (h^2) ×ˢ interval (h^2)

def gridVertex (p : ℤ × ℤ) : Crossing := .grid (p.1, p.2)

theorem grid_injective : Function.Injective gridVertex := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  simpa [gridVertex] using he

theorem four_at {h : ℤ} {p : ℤ × ℤ} (hp : p ∈ square h) :
    (block (wires h) (gridVertex p)).card = 4 := by
  classical
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨xl,xu⟩ := Finset.mem_Icc.mp hx
  obtain ⟨yl,yu⟩ := Finset.mem_Icc.mp hy
  let label : Direction → Wire := fun d => (d, match d with
    | vertical => x | horizontal => y | plus => x+y | minus => x-y)
  have hi : Function.Injective label := fun _ _ e => congrArg Prod.fst e
  have mem : ∀ d, label d ∈ block (wires h) (gridVertex (x,y)) := by
    intro d
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ?_⟩
      cases d <;> dsimp [label] <;> omega
    · cases d <;> simp [label, gridVertex, Hits, offset]
  have low := Finset.card_le_card_of_injOn (s := Finset.univ) label (fun d _ => mem d) hi.injOn
  exact le_antisymm (block_card_le_four ..) (low : 4 ≤ _)

theorem quadratic_grid (h : ℤ) (hh : 1 ≤ h) :
    ((wires h).card : ℤ)^2 ≤ 64 * (square h).card ∧
    ((anchors h).card : ℤ)^2 ≤ 64 * (wires h).card := by
  obtain ⟨hw,ha⟩ := size_bounds hh
  have hs : ((square h).card : ℤ) = (2*h^2+1)^2 := by
    simp only [square, Finset.card_product, Nat.cast_mul, interval_card (sq_nonneg h)]
    ring
  rw [hw, hs]
  constructor
  · nlinarith [sq_nonneg h]
  · have hle : ((anchors h).card : ℤ) ≤ 32*h := by linarith
    have hsquare := mul_self_le_mul_self (Int.natCast_nonneg (anchors h).card) hle
    nlinarith [hsquare]

/-- An unbounded collection of incidence countermodels, with both constants
in the one-step anchor sparsity statement fixed at 64. -/
theorem anchor_obstruction (N : ℕ) :
    ∃ (S B : Finset Wire) (Q : Finset Crossing),
      N ≤ S.card ∧ B ⊆ S ∧ B.card^2 ≤ 64*S.card ∧ S.card^2 ≤ 64*Q.card ∧
      (∀ c, (block S c).card ≤ 4) ∧ (∀ c ∈ Q, (block S c).card = 4) ∧
      (∀ w ∈ S, w ∉ B → ∃ p q, p ≠ q ∧ AnchoredAt B w p ∧ AnchoredAt B w q) := by
  classical
  let h : ℤ := N + 1
  have hh : 1 ≤ h := by dsimp [h]; omega
  have big : N ≤ (wires h).card := by
    have hs := (size_bounds hh).1
    have hN : (N : ℤ) < h := by dsimp [h]; omega
    exact_mod_cast (show (N : ℤ) ≤ ((wires h).card : ℤ) by nlinarith [sq_nonneg (h-1)])
  have hq : ((square h).image gridVertex).card = (square h).card :=
    Finset.card_image_of_injective _ grid_injective
  obtain ⟨density, budget⟩ := quadratic_grid h hh
  refine ⟨wires h, anchors h, (square h).image gridVertex, big, anchors_subset hh,
    by exact_mod_cast budget, ?_, block_card_le_four _, ?_, ?_⟩
  · rw [hq]
    exact_mod_cast density
  · intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact four_at hp
  · intro w hw hn
    obtain ⟨p,q,hpq,hp,hq'⟩ := one_step hh w hw hn
    exact ⟨.grid p, .grid q, fun he => hpq (Crossing.grid.inj he), hp,hq'⟩

end
end AnchorGrid
