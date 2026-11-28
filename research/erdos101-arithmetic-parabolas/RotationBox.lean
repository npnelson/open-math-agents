import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RotationBox

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- One coordinate of a finite rotation box, allowing all collisions. -/
def extend (H : Finset G) (g : G) (L : ℕ) : Finset G :=
  H.biUnion fun h => (Finset.range L).image fun i : ℕ => h+(i:ℤ) • g

private theorem mem_extend {H : Finset G} {g t : G} {L : ℕ} :
    t ∈ extend H g L ↔ ∃ h ∈ H, ∃ i<L, h+(i:ℤ) • g=t := by simp [extend]

private theorem predecessors {H : Finset G} {g t : G} {L : ℕ}
    (ht : t ∈ extend H g L) (last : t+g ∉ extend H g L) :
    ∀ j<L, t-(j:ℤ) • g ∈ extend H g L := by
  obtain ⟨h,hh,i,hi,rfl⟩ := mem_extend.mp ht
  have top : i+1=L := by
    by_contra neq
    apply last (mem_extend.mpr ⟨h,hh,i+1,by omega,by push_cast; rw [add_smul,one_smul]; abel⟩)
  intro j hj
  exact mem_extend.mpr ⟨h,hh,i-j,by omega,by
    rw [Nat.cast_sub (by omega : j ≤ i),sub_smul]; abel⟩

/-- Each bad end owns L distinct predecessors. This packing estimate holds
in a group with torsion and with dependent generating angles. -/
theorem exit_bound (H : Finset G) (g : G) (L : ℕ) :
    ((extend H g L).filter (fun t => t+g ∉ extend H g L)).card * L ≤ (extend H g L).card := by
  let F := extend H g L
  let bad := F.filter fun t => t+g ∉ F
  let src := bad ×ˢ (Finset.range L)
  let f : G × ℕ → G := fun p => p.1-(p.2:ℤ) • g
  have impossible {a b : G} {i j : ℕ} (ha : a ∈ bad) (hb : b ∈ bad)
      (hj : j<L) (ij : i<j) (eq : f (a,i)=f (b,j)) : False := by
    let d := j-(i+1)
    have inside := predecessors (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 d (by dsimp [d]; omega)
    apply (Finset.mem_filter.mp ha).2
    have step : b-(d:ℤ) • g = a+g := by
      change a-(i:ℤ) • g = b-(j:ℤ) • g at eq
      calc
        _ = (b-(j:ℤ) • g)+(i:ℤ) • g+g := by
          dsimp [d]; rw [Nat.cast_sub (by omega : i+1≤j)]; push_cast
          rw [sub_smul,add_smul,one_smul]; abel
        _ = _ := by rw [←eq]; abel
    rwa [←step]
  have bound : src.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    rintro ⟨a,i⟩ hp
    obtain ⟨ha,hi⟩ := Finset.mem_product.mp hp
    exact predecessors (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 i (Finset.mem_range.mp hi))
    (by
      rintro ⟨a,i⟩ hx ⟨b,j⟩ hy eq
      obtain ⟨ha,hi⟩ := Finset.mem_product.mp hx
      obtain ⟨hb,hj⟩ := Finset.mem_product.mp hy
      rcases lt_trichotomy i j with lt | same | gt
      · exact False.elim (impossible ha hb (Finset.mem_range.mp hj) lt eq)
      · subst j
        exact Prod.ext (sub_left_inj.mp eq) rfl
      · exact False.elim (impossible hb ha (Finset.mem_range.mp hi) gt eq.symm))
  simpa [src,bad,F] using bound

def box (L : ℕ) : List G → Finset G
  | [] => {0}
  | g :: rest => extend (box L rest) g L

private theorem commute (H : Finset G) (g h : G) (L : ℕ) :
    extend (extend H g L) h L = extend (extend H h L) g L := by
  ext p
  constructor <;> intro hp
  all_goals
    obtain ⟨u,hu,j,hj,rfl⟩ := mem_extend.mp hp
    obtain ⟨t,ht,i,hi,rfl⟩ := mem_extend.mp hu
    exact mem_extend.mpr ⟨_,mem_extend.mpr ⟨t,ht,j,hj,rfl⟩,i,hi,by abel⟩

private theorem expose (L : ℕ) {g : G} {gens : List G} (mem : g ∈ gens) :
    ∃ H, box L gens = extend H g L := by
  induction gens with
  | nil => simp at mem
  | cons h tail ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst h; exact ⟨_,rfl⟩
    · obtain ⟨H,eq⟩ := ih later
      exact ⟨extend H h L,by rw [box,eq,commute]⟩

private theorem reverse_step (H : Finset G) (g : G) (L : ℕ) :
    extend H g L = extend (H.image fun h => h+((L-1:ℕ):ℤ) • g) (-g) L := by
  ext p
  constructor <;> intro hp
  · obtain ⟨h,hh,i,hi,rfl⟩ := mem_extend.mp hp
    refine mem_extend.mpr ⟨_,Finset.mem_image.mpr ⟨h,hh,rfl⟩,L-1-i,by omega,?_⟩
    rw [Nat.cast_sub (by omega : i ≤ L-1),smul_neg,sub_smul]; abel
  · obtain ⟨u,hu,i,hi,rfl⟩ := mem_extend.mp hp
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hu
    refine mem_extend.mpr ⟨h,hh,L-1-i,by omega,?_⟩
    rw [Nat.cast_sub (by omega : i ≤ L-1),smul_neg,sub_smul]; abel

theorem box_size (L : ℕ) (gens : List G) : (box L gens).card ≤ L^gens.length := by
  induction gens with
  | nil => simp [box]
  | cons g tail ih =>
    calc
      _ ≤ ∑ _h ∈ box L tail, L := (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum (fun h _ => (Finset.card_image_le).trans_eq (Finset.card_range L)))
      _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right L ih

theorem both_exits (L : ℕ) (gens : List G) (g : G) (mem : g ∈ gens) :
    let F := box L gens
    (F.filter (fun t => t+g ∉ F)).card*L ≤ F.card ∧
    (F.filter (fun t => t-g ∉ F)).card*L ≤ F.card := by
  obtain ⟨H,eq⟩ := expose L mem
  dsimp only
  rw [eq]
  refine ⟨exit_bound H g L,?_⟩
  rw [reverse_step H g L]
  simpa only [sub_eq_add_neg] using exit_bound (H.image fun h => h+((L-1:ℕ):ℤ) • g) (-g) L

theorem half_normals (gens : List G) (a b : G) (ha : a ∈ gens) (hb : b ∈ gens) :
    let F := box 8 gens
    F.card ≤ 2*(F.filter (fun t => t+a ∈ F ∧ t-a ∈ F ∧ t+b ∈ F ∧ t-b ∈ F)).card := by
  let F := box 8 gens
  let bad (g : G) := F.filter (fun t => t+g ∉ F)
  let good := F.filter (fun t => t+a ∈ F ∧ t-a ∈ F ∧ t+b ∈ F ∧ t-b ∈ F)
  have caps (g : G) (hg : g ∈ gens) : (bad g).card*8 ≤ F.card ∧ (bad (-g)).card*8 ≤ F.card := by
    simpa only [F,bad,sub_eq_add_neg] using both_exits 8 gens g hg
  obtain ⟨a1,a2⟩ := caps a ha
  obtain ⟨b1,b2⟩ := caps b hb
  have cover : F ⊆ good ∪ bad a ∪ bad (-a) ∪ bad b ∪ bad (-b) := by
    intro t ht
    simp [good,bad,ht,sub_eq_add_neg]
    tauto
  have s := Finset.card_le_card cover
  have u1 := Finset.card_union_le good (bad a)
  have u2 := Finset.card_union_le (good ∪ bad a) (bad (-a))
  have u3 := Finset.card_union_le (good ∪ bad a ∪ bad (-a)) (bad b)
  have u4 := Finset.card_union_le (good ∪ bad a ∪ bad (-a) ∪ bad b) (bad (-b))
  change F.card ≤ 2*good.card
  omega

/-- Rotating either endpoint of the vertical chord x=d sends it to the
line with oriented unit normal (x,y) and positive offset d. -/
theorem rotated_chord (x y d v r : ℝ) (unit : x^2+y^2=1) (circle : d^2+v^2=r^2) :
    x*(x*d-y*v)+y*(y*d+x*v)=d ∧ (x*d-y*v)^2+(y*d+x*v)^2=r^2 := by
  constructor
  · linear_combination d*unit
  · linear_combination (d^2+v^2)*unit + circle

/-- Coefficients of the normalized equation A X+B Y=1 determine both the
positive offset and the oriented normal, so different labels count different lines. -/
theorem distinct_lines (x y u v d e : ℝ) (hp : x^2+y^2=1) (hq : u^2+v^2=1)
    (hd : 0<d) (he : 0<e) (h1 : x/d=u/e) (h2 : y/d=v/e) : d=e ∧ x=u ∧ y=v := by
  have s := (div_eq_div_iff hd.ne' he.ne').mp h1
  have t := (div_eq_div_iff hd.ne' he.ne').mp h2
  have eq : e^2=d^2 := by
    linear_combination (x*e+u*d)*s+(y*e+v*d)*t-e^2*hp+d^2*hq
  have de : d=e := by nlinarith
  subst e
  exact ⟨rfl,mul_right_cancel₀ hd.ne' s,mul_right_cancel₀ hd.ne' t⟩

end RotationBox
