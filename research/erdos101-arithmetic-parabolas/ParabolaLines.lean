import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

namespace ParabolaLines

/-- The real line encoded by (s,q) is y = sx-q. -/
abbrev Line := ℝ × ℝ
noncomputable def hits (n : ℕ) (h : ℝ) (l : Line) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun x => (x:ℝ)^2+h=l.1*x-l.2

private theorem mem_hits {n x : ℕ} {h : ℝ} {l : Line} :
    x ∈ hits n h l ↔ x<n ∧ (x:ℝ)^2+h=l.1*x-l.2 := by classical simp [hits]

private theorem two_sorted {S : Finset ℕ} (h : 1 < S.card) :
    ∃ x ∈ S, ∃ z ∈ S, x<z := by
  obtain ⟨x,hx,z,hz,ne⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨x,hx,z,hz,lt⟩
  · exact ⟨z,hz,x,hx,gt⟩

private theorem chord {x z h s q : ℝ} (lt : x<z) (hx : x^2+h=s*x-q)
    (hz : z^2+h=s*z-q) : s=x+z ∧ q+h=x*z := by
  have fact : (z-x)*(z+x-s)=0 := by linear_combination hz-hx
  have ls := (mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr (ne_of_gt lt))
  have slope : s=x+z := by linarith
  exact ⟨slope,by rw [slope] at hx; linarith only [hx]⟩

private theorem two_hits {n x z : ℕ} {h : ℝ} {l : Line} (hx : x ∈ hits n h l)
    (hz : z ∈ hits n h l) (lt : x<z) : hits n h l = {x,z} := by
  obtain ⟨hs,hq⟩ := chord (by exact_mod_cast lt) (mem_hits.mp hx).2 (mem_hits.mp hz).2
  ext j
  constructor
  · intro hj
    have key : ((j:ℝ)-x)*(j-z)=0 := by
      have t := (mem_hits.mp hj).2
      rw [hs] at t
      linear_combination t - hq
    rcases mul_eq_zero.mp key with e | e
    · have : j=x := by exact_mod_cast sub_eq_zero.mp e
      simp [this]
    · have : j=z := by exact_mod_cast sub_eq_zero.mp e
      simp [this]
  · intro hj
    rcases (by simpa using hj : j=x ∨ j=z) with rfl | rfl <;> assumption

theorem at_most_two (n : ℕ) (h : ℝ) (l : Line) : (hits n h l).card ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx,z,hz,lt⟩ := two_sorted (show 1 < (hits n h l).card by omega)
  exact (Nat.not_le_of_lt big) ((two_hits hx hz lt) ▸ Finset.card_le_two)

def factors (k : ℕ) := k.divisorsAntidiagonal.filter fun ab => ab.1 < ab.2
abbrev Label := Sigma (fun _ : ℕ × ℕ => ℕ)
def labels (n k : ℕ) : Finset Label := (factors k).sigma fun ab => Finset.range (n-(ab.1+ab.2))

noncomputable def lineOf (t : Label) : Line :=
  let x : ℝ := t.2
  let a : ℝ := t.1.1
  let b : ℝ := t.1.2
  (2*x+a+b, x*(x+a+b))

noncomputable def fourLines (n k : ℕ) : Finset Line := by
  classical exact (labels n k).image lineOf

private theorem label_iff (n k a b x : ℕ) :
    (⟨(a,b),x⟩ : Label) ∈ labels n k ↔ a*b=k ∧ k≠0 ∧ a<b ∧ x+a+b<n := by
  simp only [labels,factors,Finset.mem_sigma,Finset.mem_filter,Nat.mem_divisorsAntidiagonal,Finset.mem_range]
  omega

private theorem endpoints {n k a b x : ℕ} (hl : (⟨(a,b),x⟩ : Label) ∈ labels n k) :
    hits n 0 (lineOf ⟨(a,b),x⟩) = {x,x+a+b} ∧
    hits n k (lineOf ⟨(a,b),x⟩) = {x+a,x+b} := by
  obtain ⟨rfl,hk,hab,hsize⟩ := (label_iff ..).mp hl
  constructor <;> apply two_hits
  all_goals first | omega | (rw [mem_hits]; constructor <;> first | omega | (dsimp [lineOf]; push_cast; ring))

private theorem sorted_unique {a b c d : ℕ} (ab : a<b) (cd : c<d)
    (eq : ({a,b} : Finset ℕ)={c,d}) : a=c ∧ b=d := by
  have ha' : a ∈ ({c,d}:Finset ℕ) := by rw [←eq]; simp
  have hb' : b ∈ ({c,d}:Finset ℕ) := by rw [←eq]; simp
  have ha : a=c ∨ a=d := by simpa using ha'
  have hb : b=c ∨ b=d := by simpa using hb'
  omega

private theorem label_inj (n k : ℕ) : Set.InjOn lineOf (labels n k) := by
  rintro ⟨⟨a,b⟩,x⟩ hx ⟨⟨c,d⟩,y⟩ hy eq
  obtain ⟨_,_,ab,_⟩ := (label_iff ..).mp hx
  obtain ⟨_,_,cd,_⟩ := (label_iff ..).mp hy
  obtain ⟨hA,hB⟩ := endpoints hx
  obtain ⟨hC,hD⟩ := endpoints hy
  rw [eq] at hA hB
  have ox := sorted_unique (by omega : x<x+a+b) (by omega : y<y+c+d) (hA.symm.trans hC)
  have inn := sorted_unique (by omega : x+a<x+b) (by omega : y+c<y+d) (hB.symm.trans hD)
  have : x=y := ox.1
  have : a=c := by omega
  have : b=d := by omega
  congr

/-- Soundness and completeness for every real slope and intercept. A positive
shift makes the two graphs disjoint, so their hit cardinalities add. -/
theorem four_iff (n k : ℕ) (hk : 0<k) (l : Line) :
    l ∈ fourLines n k ↔ (hits n 0 l).card + (hits n k l).card = 4 := by
  classical
  constructor
  · rintro hl
    obtain ⟨⟨⟨a,b⟩,x⟩,ht,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨_,_,hab,_⟩ := (label_iff ..).mp ht
    obtain ⟨h1,h2⟩ := endpoints ht
    rw [h1,h2]
    rw [Finset.card_pair (by omega : x≠x+a+b), Finset.card_pair (by omega : x+a≠x+b)]
  · intro count
    have h1 := at_most_two n 0 l
    have h2 := at_most_two n k l
    obtain ⟨x,hx,z,hz,xz⟩ := two_sorted (show 1 < (hits n 0 l).card by omega)
    obtain ⟨u,hu,v,hv,uv⟩ := two_sorted (show 1 < (hits n k l).card by omega)
    obtain ⟨s,q⟩ := chord (by exact_mod_cast xz) (mem_hits.mp hx).2 (mem_hits.mp hz).2
    obtain ⟨s',q'⟩ := chord (by exact_mod_cast uv) (mem_hits.mp hu).2 (mem_hits.mp hv).2
    have sum : x+z=u+v := by exact_mod_cast s.symm.trans s'
    have prod : ((u:ℝ)-x)*(v-x)=k := by
      have sr := s.symm.trans s'
      linear_combination q - q' + (x:ℝ)*sr
    have pos : (0:ℝ)<k := by exact_mod_cast hk
    have xu : x<u := by
      rcases mul_pos_iff.mp (prod.symm ▸ pos) with good | bad
      · exact_mod_cast sub_pos.mp good.1
      · have neg : v<x := by exact_mod_cast sub_neg.mp bad.2
        omega
    let a := u-x
    let b := v-x
    have ua : x+a=u := by dsimp [a]; omega
    have vb : x+b=v := by dsimp [b]; omega
    have zab : x+a+b=z := by omega
    have kab : a*b=k := by
      exact_mod_cast (show (a:ℝ)*b=k by
        have ea : (a:ℝ)=(u:ℝ)-x := by exact_mod_cast (Nat.cast_sub (R:=ℝ) xu.le : ((u-x:ℕ):ℝ)=_)
        have eb : (b:ℝ)=(v:ℝ)-x := Nat.cast_sub (by omega : x≤v)
        rwa [ea,eb])
    apply Finset.mem_image.mpr
    refine ⟨⟨(a,b),x⟩,(label_iff ..).mpr ⟨kab,by omega,by omega,by have := (mem_hits.mp hz).1; omega⟩,?_⟩
    have zz : (z:ℝ)=x+a+b := by exact_mod_cast zab.symm
    rw [zz] at s q
    apply Prod.ext <;> dsimp [lineOf] <;> linarith

theorem exact_count (n k : ℕ) :
    (fourLines n k).card = ∑ ab ∈ factors k, (n-(ab.1+ab.2)) := by
  classical
  rw [fourLines,Finset.card_image_of_injOn (label_inj n k)]
  simp [labels,Finset.card_sigma]

abbrev Point := ℝ × ℝ
def point (h : ℝ) (x : ℕ) : Point := (x,(x:ℝ)^2+h)
noncomputable def graph (n : ℕ) (h : ℝ) := (Finset.range n).image (point h)
noncomputable def points (n k : ℕ) := graph n 0 ∪ graph n k
def onLine (l : Line) (p : Point) := p.2=l.1*p.1-l.2

private theorem point_inj (h : ℝ) : Function.Injective (point h) := by
  intro x y eq
  have cast : (x:ℝ)=(y:ℝ) := congrArg Prod.fst eq
  exact_mod_cast cast

private theorem separated (n k : ℕ) (hk : 0<k) : Disjoint (graph n 0) (graph n k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,_,eq⟩ := Finset.mem_image.mp hq
  have ex : (y:ℝ)=x := congrArg Prod.fst eq
  have ey : (y:ℝ)^2+k=(x:ℝ)^2+0 := congrArg Prod.snd eq
  rw [ex] at ey
  linarith [show (0:ℝ)<k by exact_mod_cast hk]

theorem number_of_points (n k : ℕ) (hk : 0<k) : (points n k).card=2*n := by
  rw [points,Finset.card_union_of_disjoint (separated n k hk)]
  simp [graph,Finset.card_image_of_injective _ (point_inj _),two_mul]

noncomputable def linePoints (n k : ℕ) (l : Line) : Finset Point := by
  classical exact (points n k).filter (onLine l)

private theorem number_on_line (n k : ℕ) (hk : 0<k) (l : Line) :
    (linePoints n k l).card = (hits n 0 l).card+(hits n k l).card := by
  classical
  have count (h : ℝ) : ((graph n h).filter (onLine l)).card = (hits n h l).card := by
    have sets : (graph n h).filter (onLine l) = (hits n h l).image (point h) := by
      ext p
      constructor
      · intro hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_image.mpr ⟨x,mem_hits.mpr ⟨Finset.mem_range.mp hx,(Finset.mem_filter.mp hp).2⟩,rfl⟩
      · intro hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr (mem_hits.mp hx).1,rfl⟩,(mem_hits.mp hx).2⟩
    rw [sets,Finset.card_image_of_injective _ (point_inj h)]
  rw [linePoints,points,Finset.filter_union,Finset.card_union_of_disjoint
    ((separated n k hk).mono (Finset.filter_subset ..) (Finset.filter_subset ..)),count,count]

theorem geometric_four_iff (n k : ℕ) (hk : 0<k) (l : Line) :
    l ∈ fourLines n k ↔ (linePoints n k l).card=4 := by
  rw [number_on_line n k hk l, four_iff n k hk l]

theorem no_five (n k : ℕ) (hk : 0<k) (l : Line) : (linePoints n k l).card ≤ 4 := by
  rw [number_on_line n k hk l]
  have := at_most_two n 0 l
  have := at_most_two n k l
  omega

theorem vertical (n k : ℕ) (c : ℝ) :
    ((points n k).filter (fun p => p.1=c)).card ≤ 2 := by
  classical
  apply (Finset.card_le_card (t:=({(c,c^2),(c,c^2+k)}:Finset Point)) ?_).trans Finset.card_le_two
  intro p hp
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hp
  rcases Finset.mem_union.mp hs with h | h
  all_goals obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h; change (x:ℝ)=c at hc; simp [point,hc]

theorem factor_lower (k : ℕ) (hk : 0<k) :
    (factors k).card * (2*k) ≤ (fourLines (4*k) k).card := by
  rw [exact_count]
  calc
    _ = ∑ _p ∈ factors k, 2*k := by simp
    _ ≤ _ := Finset.sum_le_sum (by
      intro p hp
      have eq := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1
      have ha : p.1 ∣ k := ⟨p.2,eq.symm⟩
      have hb : p.2 ∣ k := ⟨p.1,by rw [Nat.mul_comm]; exact eq.symm⟩
      have := Nat.le_of_dvd hk ha
      have := Nat.le_of_dvd hk hb
      omega)

/-- No constant times the number of points bounds the number of four-point
lines, even for integer samples. An odd power of two suffices. -/
theorem no_linear_bound (C : ℕ) :
    ∃ n k : ℕ, 0<k ∧ C*(2*n) < (fourLines n k).card := by
  let r := 4*C
  let k := 2^(2*r+1)
  let pair := fun j : ℕ => (2^j, 2^(2*r+1-j))
  have hk : 0<k := by dsimp [k]; positivity
  have many : r+1 ≤ (factors k).card := by
    calc
      _ = (Finset.range (r+1)).card := by simp
      _ ≤ _ := Finset.card_le_card_of_injOn pair (by
        intro j hj
        have lt := Finset.mem_range.mp hj
        apply Finset.mem_filter.mpr
        constructor
        · apply Nat.mem_divisorsAntidiagonal.mpr
          exact ⟨by dsimp [pair,k]; rw [← pow_add]; congr 1; omega, hk.ne'⟩
        · exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega))
        (by intro i _ j _ eq; exact Nat.pow_right_injective (by decide : 1<2) (congrArg Prod.fst eq))
  refine ⟨4*k,k,hk, lt_of_lt_of_le ?_ (factor_lower k hk)⟩
  have more := Nat.mul_le_mul_right (2*k) many
  dsimp [r] at more
  nlinarith

end ParabolaLines
