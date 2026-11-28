import Mathlib

/-! Finite path counting and projective algebra for the two-point carrier
estimate in TwoPointSecants.md. -/

namespace TwoPointSecants

section Counting

variable {E B L : Type*} [DecidableEq E] [DecidableEq B]

/-- One edge is assigned to each line. The label records an endpoint and its
exterior pin. Distinct edges have distinct labels since two points fix a line.
The set of incidences can contain additional pairs of labels. -/
theorem path_count (edges : Finset E) (middles : Finset B)
    (mid : E → B) (label : E → L) (inc : Finset (L × L))
    (hm : Set.MapsTo mid edges middles) (hinj : Set.InjOn label edges)
    (hinc : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → mid e = mid f →
      (label e, label f) ∈ inc) :
    edges.card ^ 2 ≤ middles.card * (edges.card + inc.card) := by
  let fiber := fun b => edges.filter fun e => mid e = b
  let paths := middles.biUnion fun b => (fiber b).offDiag
  have hsum : edges.card = ∑ b ∈ middles, (fiber b).card :=
    Finset.card_eq_sum_card_fiberwise hm
  have hdis : (middles : Set B).PairwiseDisjoint (fun b => (fiber b).offDiag) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have h₁ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hi).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hj).1).2
    exact hij (h₁.symm.trans h₂)
  have unpack (z : E × E) (hz : z ∈ paths) :
      z.1 ∈ edges ∧ z.2 ∈ edges ∧ z.1 ≠ z.2 ∧ mid z.1 = mid z.2 := by
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h₁,h₂,hne⟩ := Finset.mem_offDiag.mp hb
    obtain ⟨he, heq⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hf, hfq⟩ := Finset.mem_filter.mp h₂
    exact ⟨he, hf, hne, heq.trans hfq.symm⟩
  have hle : paths.card ≤ inc.card := by
    apply Finset.card_le_card_of_injOn (fun z : E × E => (label z.1, label z.2))
    · intro z hz
      obtain ⟨he,hf,hne,heq⟩ := unpack z hz
      exact hinc _ he _ hf hne heq
    · intro z hz w hw h
      obtain ⟨he,hf,_⟩ := unpack z hz
      obtain ⟨hg,hh,_⟩ := unpack w hw
      exact Prod.ext (hinj he hg (congrArg Prod.fst h)) (hinj hf hh (congrArg Prod.snd h))
  have hsquares : ∑ b ∈ middles, (fiber b).card ^ 2 = edges.card + paths.card := by
    rw [hsum, show paths.card = _ from Finset.card_biUnion hdis, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.offDiag_card, ← sq]
    have hsq : (fiber b).card ≤ (fiber b).card ^ 2 := by
      cases (fiber b).card <;> simp [sq, Nat.succ_mul, Nat.mul_succ]
    omega
  calc
    edges.card ^ 2 = (∑ b ∈ middles, (fiber b).card) ^ 2 := by rw [hsum]
    _ ≤ middles.card * ∑ b ∈ middles, (fiber b).card ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [hsquares]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hle _)

/-- If both encoded curves are unions of boundedly many components, a
component occurs for few parameters, and curves with no common component
intersect in few points, a large complete bipartite graph is impossible. -/
theorem no_complete_rectangle {Z Q C : Type*} [DecidableEq Z] [DecidableEq Q]
    [DecidableEq C] (points : Finset Z) (params : Finset Q)
    (components : Q → Finset C) (hits : Z → Q → Prop)
    {a b j : ℕ} (hsize : ∀ q ∈ params, (components q).card ≤ a)
    (hmult : ∀ c, (params.filter (fun q => c ∈ components q)).card ≤ b)
    (hinter : ∀ p ∈ params, ∀ q ∈ params, Disjoint (components p) (components q) →
      (∀ z ∈ points, hits z p ∧ hits z q) → points.card ≤ j)
    (hp : a*b < params.card) (hz : j < points.card) :
    ¬ (∀ z ∈ points, ∀ q ∈ params, hits z q) := by
  intro hall
  obtain ⟨p, hpm⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hp)
  let bad := (components p).biUnion fun c => params.filter (fun q => c ∈ components q)
  have hbad : bad.card ≤ a*b := calc
    _ ≤ ∑ c ∈ components p, (params.filter (fun q => c ∈ components q)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ components p, b := Finset.sum_le_sum fun c _ => hmult c
    _ = (components p).card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hsize p hpm)
  have hsub : ¬ params ⊆ bad := by
    intro h
    exact (Nat.not_le_of_lt hp) ((Finset.card_le_card h).trans hbad)
  obtain ⟨q, hqm, hq⟩ := Finset.not_subset.mp hsub
  have hd : Disjoint (components p) (components q) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    exact hq (Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hqm,hc'⟩⟩)
  exact (Nat.not_le_of_lt hz) (hinter p hpm q hqm hd (fun z h => ⟨hall z h p hpm,hall z h q hqm⟩))

end Counting

section AffinePaths

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
open scoped Classical

/-- Actual pairs of affine secants with a proper common point on the
middle carrier. The carrier may have infinitely many real points. -/
noncomputable def secantPaths (ends pins : Finset V) (carrier : Set V) :
    Finset ((V × V) × (V × V)) :=
  ((ends ×ˢ pins) ×ˢ (ends ×ˢ pins)).filter fun z =>
    line[ℝ, z.1.1, z.1.2] ≠ line[ℝ, z.2.1, z.2.2] ∧
    ∃ b ∈ carrier, b ≠ z.1.1 ∧ b ≠ z.2.1 ∧ b ≠ z.1.2 ∧ b ≠ z.2.2 ∧
      b ∈ line[ℝ, z.1.1, z.1.2] ∧ b ∈ line[ℝ, z.2.1, z.2.2]

theorem affine_path_bound (lines : Finset (AffineSubspace ℝ V))
    (ends pins middles : Finset V) (carrier : Set V)
    (a p b : AffineSubspace ℝ V → V)
    (hpins : ∀ q ∈ pins, q ∉ carrier)
    (hdata : ∀ l ∈ lines, a l ∈ ends ∧ p l ∈ pins ∧ b l ∈ middles ∧
      b l ∈ carrier ∧ b l ≠ a l ∧ b l ∈ l ∧ line[ℝ,a l,p l] = l) :
    lines.card^2 ≤ middles.card * (lines.card + (secantPaths ends pins carrier).card) := by
  classical
  apply path_count lines middles b (fun l => (a l, p l))
  · exact fun l hl => (hdata l hl).2.2.1
  · intro l hl k hk heq
    obtain ⟨_,_,_,_,_,_,h₁⟩ := hdata l hl
    obtain ⟨_,_,_,_,_,_,h₂⟩ := hdata k hk
    rw [← h₁, ← h₂, show a l = a k from congrArg Prod.fst heq,
      show p l = p k from congrArg Prod.snd heq]
  · intro l hl k hk hne heq
    obtain ⟨hal,hpl,_,hcl,hnl,hbl,h₁⟩ := hdata l hl
    obtain ⟨hak,hpk,_,_,hnk,hbk,h₂⟩ := hdata k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hal,hpl⟩,
      Finset.mem_product.mpr ⟨hak,hpk⟩⟩, ?_⟩
    change line[ℝ,a l,p l] ≠ line[ℝ,a k,p k] ∧ _
    simp only [h₁,h₂]
    have hp₁ : b l ≠ p l := fun h => hpins _ hpl (h ▸ hcl)
    have hp₂ : b l ≠ p k := fun h => hpins _ hpk (h ▸ hcl)
    exact ⟨hne,b l,hcl,hnl,heq ▸ hnk,hp₁,hp₂,hbl,heq ▸ hbk⟩

end AffinePaths

/-- A line with at least three exterior points consumes at least three
of the available exterior pairs. Two different lines share at most one point. -/
theorem exterior_pair_budget {P L : Type*} [DecidableEq P] [DecidableEq L]
    (outside : Finset P) (lines : Finset L) (onLine : L → Finset P)
    (hthree : ∀ l ∈ lines, 3 ≤ (outside ∩ onLine l).card)
    (hunique : ∀ l ∈ lines, ∀ k ∈ lines, l ≠ k → (onLine l ∩ onLine k).card ≤ 1) :
    3*lines.card ≤ outside.card.choose 2 := by
  let pairs := fun l => (outside ∩ onLine l).powersetCard 2
  have hd : (lines : Set L).PairwiseDisjoint pairs := by
    intro l hl k hk hne
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨ht, _⟩ := Finset.mem_powersetCard.mp ht
    have sub : s ⊆ onLine l ∩ onLine k := by
      intro p hp
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hs hp)).2,
        (Finset.mem_inter.mp (ht hp)).2⟩
    have hle := (Finset.card_le_card sub).trans (hunique l hl k hk hne)
    omega
  have hsub : lines.biUnion pairs ⊆ outside.powersetCard 2 := by
    intro s hs
    obtain ⟨l,_,hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨h, hc⟩ := Finset.mem_powersetCard.mp hs
    exact Finset.mem_powersetCard.mpr ⟨h.trans Finset.inter_subset_left, hc⟩
  calc
    3*lines.card = ∑ _l ∈ lines, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ l ∈ lines, (pairs l).card := by
      apply Finset.sum_le_sum
      intro l hl
      simpa [pairs, Finset.card_powersetCard] using Nat.choose_le_choose 2 (hthree l hl)
    _ = (lines.biUnion pairs).card := (Finset.card_biUnion hd).symm
    _ ≤ (outside.powersetCard 2).card := Finset.card_le_card hsub
    _ = _ := Finset.card_powersetCard ..

/-- Transfer the Sharir–Zahl incidence exponent 11/4 + 2ε to
the line bound with exponent 15/8 + ε, including the diagonal cost. -/
theorem secant_exponent {m n I C ε : ℝ} (hm : 0 ≤ m) (hn : 1 ≤ n)
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hpath : m^2 ≤ n*(m+I))
    (hpairs : m ≤ n^2) (hinc : I ≤ C*n^((11:ℝ)/4 + 2*ε)) :
    m ≤ (C+1)*n^((15:ℝ)/8+ε) := by
  have hn₀ : 0 < n := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hbase : n^2 ≤ n^((11:ℝ)/4+2*ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
  have hpow : (n^((15:ℝ)/8+ε))^2 = n*n^((11:ℝ)/4+2*ε) := by
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num only [Nat.cast_ofNat]
    rw [show ((15:ℝ)/8+ε)*2 = 1 + ((11:ℝ)/4+2*ε) by ring,
      Real.rpow_add hn₀, Real.rpow_one]
  have hsq : m^2 ≤ (C+1)*(n^((15:ℝ)/8+ε))^2 := by
    rw [hpow]
    calc
      _ ≤ n*(m+I) := hpath
      _ ≤ n*(n^((11:ℝ)/4+2*ε) + C*n^((11:ℝ)/4+2*ε)) := by
        gcongr
        linarith
      _ = _ := by ring
  have hpos : 0 < n^((15:ℝ)/8+ε) := Real.rpow_pos_of_pos hn₀ _
  have hsq' : m^2 ≤ ((C+1)*n^((15:ℝ)/8+ε))^2 := by
    apply hsq.trans
    rw [mul_pow]
    gcongr
    nlinarith [sq_nonneg C]
  exact (pow_le_pow_iff_left₀ hm (by positivity) (show 2 ≠ 0 by decide)).mp hsq'

section Coordinates

variable {K : Type*} [Field K]

/-- Homogeneous cross product. -/
def cross (p q : K × K × K) : K × K × K :=
  (p.2.1*q.2.2-p.2.2*q.2.1, p.2.2*q.1-p.1*q.2.2, p.1*q.2.1-p.2.1*q.1)

def bracket (p q r : K × K × K) :=
  (cross p q).1*r.1 + (cross p q).2.1*r.2.1 + (cross p q).2.2*r.2.2

/-- If a and p determine one line through b and c and q determine another,
their meet recovers b up to scale. The displayed identity works for arbitrary
coordinates before imposing incidence. -/
theorem meet_of_joins (a b c : K × K × K) :
    cross (cross a b) (cross b c) =
      (bracket a b c * b.1, bracket a b c * b.2.1, bracket a b c * b.2.2) := by
  ext <;> simp [cross, bracket] <;> ring

/-- Even with arbitrary pins the raw cubic equation passes on the entire
diagonal. This explains the necessity of removing the repeated endpoint. -/
theorem raw_cusp_diagonal (p q : K × K × K) (x : K) :
    let a : K × K × K := (x,x^3,1)
    let b := cross (cross p a) (cross a q)
    b.2.1*b.2.2^2 = b.1^3 := by
  dsimp only
  rw [meet_of_joins]
  dsimp only
  ring

def conicPin (u v : K) : Matrix (Fin 2) (Fin 2) K := !![u, -v; 1, -u]

theorem conic_chord (a b u v : K) :
    (b-a)*(v-a^2) - (b^2-a^2)*(u-a) = (b-a)*(a*b-u*(a+b)+v) := by ring

theorem pin_square (u v : K) :
    conicPin u v * conicPin u v = (u^2-v) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conicPin, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A fixed nonscalar product restricts the first center to an affine line.
This is the explicit trace equation, with projective scaling retained. -/
theorem conic_first_pin_line {a b c d u v s t k : K}
    (h : !![a,b;c,d] * conicPin u v = k • conicPin s t) :
    (a-d)*u - c*v + b = 0 := by
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) h
  simp [conicPin, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
  linear_combination h₁ + h₂

/-- For the cusp (x,x³), the off-diagonal secant relation to a finite pin
is quadratic in the parameter of the other endpoint. -/
def cuspSecant (u v x y : K) := (x-u)*(y^2+x*y) - (u*x^2-v)

theorem cusp_chord (u v x y : K) :
    (y-x)*(v-x^3) - (y^3-x^3)*(u-x) = (y-x)*cuspSecant u v x y := by
  unfold cuspSecant
  ring

/-- Eliminating the middle of a two-step cubic path, without adding
extraneous roots on the chart. The chart denominators are nonzero. -/
theorem cusp_path_iff {u v s t x z : K} (hp : x ≠ u) (hq : z ≠ s) (hxz : z ≠ x) :
    let U := (u*x^2-v)/(x-u)
    let V := (s*z^2-t)/(z-s)
    (∃ y, cuspSecant u v x y = 0 ∧ cuspSecant s t z y = 0) ↔
      (V-U)^2+x*(z-x)*(V-U)-U*(z-x)^2 = 0 := by
  dsimp only
  let U := (u*x^2-v)/(x-u)
  let V := (s*z^2-t)/(z-s)
  have hu : U*(x-u) = u*x^2-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hp)
  have hv : V*(z-s) = s*z^2-t := div_mul_cancel₀ _ (sub_ne_zero.mpr hq)
  have left (y) : cuspSecant u v x y = 0 ↔ y^2+x*y = U := by
    unfold cuspSecant
    rw [sub_eq_zero, ← hu, mul_comm (x-u)]
    exact mul_left_inj' (sub_ne_zero.mpr hp)
  have right (y) : cuspSecant s t z y = 0 ↔ y^2+z*y = V := by
    unfold cuspSecant
    rw [sub_eq_zero, ← hv, mul_comm (z-s)]
    exact mul_left_inj' (sub_ne_zero.mpr hq)
  change _ ↔ (V-U)^2+x*(z-x)*(V-U)-U*(z-x)^2 = 0
  constructor
  · rintro ⟨y, h₁, h₂⟩
    rw [← (left y).mp h₁, ← (right y).mp h₂]
    ring
  · intro h
    let y := (V-U)/(z-x)
    have hy : y*(z-x) = V-U := div_mul_cancel₀ _ (sub_ne_zero.mpr hxz)
    have h₁ : y^2+x*y = U := by
      apply (mul_left_inj' (pow_ne_zero 2 (sub_ne_zero.mpr hxz))).mp
      linear_combination h + (y*(z-x) + (V-U) + x*(z-x))*hy
    exact ⟨y,(left y).mpr h₁,(right y).mpr (by linear_combination h₁ + hy)⟩

end Coordinates
end TwoPointSecants
