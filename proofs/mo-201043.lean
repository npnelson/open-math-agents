import OMAStatements.S_mo_201043

/-! Three grid rectangles of heights m+h, m, h and arbitrary positive widths
tile by translations of their union. Coordinates x and y denote unit cells. -/
namespace RectanglePeriod

private def leftEnd (B D m h Y : ℤ) :=
  (Y/(m+h))*(B-D) - (if Y%(m+h) < m then B else 0)

private def rightEnd (A B D m h Y : ℤ) :=
  (Y/(m+h))*(B-D) + A + (if Y%(m+h) < h then D else 0)

private theorem adjacent (A B D m h Y : ℤ) (hm : 0 < m) (hh : 0 < h) :
    rightEnd A B D m h Y = A+B + leftEnd B D m h (Y-h) := by
  let H := m+h
  let q := Y/H
  let r := Y%H
  have hH : 0 < H := by dsimp [H]; omega
  have hr := Int.emod_nonneg Y hH.ne'
  have hr' := Int.emod_lt_of_pos Y hH
  change 0 ≤ r at hr
  change r < H at hr'
  have hy : Y = r+q*H := by dsimp [r,q]; rw [Int.emod_def]; ring
  change q*(B-D)+A+(if r < h then D else 0) =
    A+B+((Y-h)/H*(B-D)-(if (Y-h)%H < m then B else 0))
  by_cases low : r < h
  · have hq : (Y-h)/H = q-1 := (Int.ediv_eq_iff_of_pos hH).mpr (by
        constructor <;> dsimp [H] at * <;> nlinarith)
    have rem : (Y-h)%H = r+m := by rw [Int.emod_def,hq]; dsimp [H] at *; nlinarith
    rw [if_pos low, hq, rem, if_neg (by omega : ¬r+m < m)]
    ring
  · have hq : (Y-h)/H = q := (Int.ediv_eq_iff_of_pos hH).mpr (by
        constructor <;> dsimp [H] at * <;> nlinarith)
    have rem : (Y-h)%H = r-h := by rw [Int.emod_def,hq]; nlinarith
    have lt : r-h < m := by dsimp [H] at hr'; omega
    rw [if_neg low, hq, rem, if_pos lt]
    ring

private theorem integer_intervals (f : ℤ → ℤ) (step : ∀ p, f p < f (p+1)) (x : ℤ) :
    ∃! p, f p ≤ x ∧ x < f (p+1) := by
  have slope : Monotone (fun p => f p-p) := monotone_int_of_le_succ (by
    intro p; have := step p; omega)
  have bounded : ∃ b, ∀ p, f p ≤ x → p ≤ b := by
    refine ⟨max 0 (x-f 0), ?_⟩
    intro p hp
    by_cases hz : 0 ≤ p
    · have := slope hz; dsimp at this; omega
    · omega
  have inhabited : ∃ p, f p ≤ x := by
    let p := min 0 (x-f 0)
    have hp : p ≤ 0 := min_le_left _ _
    have hp' : p ≤ x-f 0 := min_le_right _ _
    have := slope hp; dsimp at this
    exact ⟨p, by omega⟩
  obtain ⟨p, le, greatest⟩ := Int.exists_greatest_of_bdd bounded inhabited
  have lt : x < f (p+1) := by by_contra! bad; have := greatest (p+1) bad; omega
  refine ⟨p, ⟨le,lt⟩, ?_⟩
  intro q hq
  have hqp := greatest q hq.1
  by_contra ne
  have := (strictMono_int_of_lt_succ step).monotone (show q+1 ≤ p by omega)
  omega

def inRectangles (A B D m h x y : ℤ) : Prop :=
  0 ≤ y ∧ y < m+h ∧
    ((0 ≤ x ∧ x < A) ∨ (-B ≤ x ∧ x < 0 ∧ y < m) ∨ (A ≤ x ∧ x < A+D ∧ y < h))

private theorem strip (A B D m h X Y q : ℤ) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hm : 0 < m) (hh : 0 < h) :
    inRectangles A B D m h (X-q*(B-D)) (Y-q*(m+h)) ↔
    q = Y/(m+h) ∧ leftEnd B D m h Y ≤ X ∧ X < rightEnd A B D m h Y := by
  let H := m+h
  have hH : 0 < H := by dsimp [H]; omega
  have rem : Y%H = Y-(Y/H)*H := by rw [Int.emod_def]; ring
  have hlo := Int.emod_nonneg Y hH.ne'
  have hhi := Int.emod_lt_of_pos Y hH
  change (0 ≤ Y-q*H ∧ Y-q*H < H ∧ _) ↔ q = Y/H ∧ _ ∧ _
  constructor
  · rintro ⟨hy,hy',hx⟩
    have hq : q = Y/H := ((Int.ediv_eq_iff_of_pos hH).mpr ⟨by omega,by omega⟩).symm
    refine ⟨hq, ?_⟩
    subst q
    change (Y/H)*(B-D)-(if Y%H < m then B else 0) ≤ X ∧
      X < (Y/H)*(B-D)+A+(if Y%H < h then D else 0)
    change (_ ∨ (_ ∧ _ ∧ Y-(Y/H)*H < m) ∨ (_ ∧ _ ∧ Y-(Y/H)*H < h)) at hx
    split_ifs <;> omega
  · rintro ⟨rfl,lo,hi⟩
    refine ⟨by omega, by omega, ?_⟩
    change (Y/H)*(B-D)-(if Y%H < m then B else 0) ≤ X at lo
    change X < (Y/H)*(B-D)+A+(if Y%H < h then D else 0) at hi
    change ((_ ∧ _) ∨ (_ ∧ _ ∧ Y-(Y/H)*H < m) ∨ (_ ∧ _ ∧ Y-(Y/H)*H < h))
    split_ifs at lo hi <;> omega

theorem cover (A B D m h : ℤ) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hm : 0 < m) (hh : 0 < h) (x y : ℤ) :
    ∃! z : ℤ × ℤ, inRectangles A B D m h
      (x-z.1*(A+B)-z.2*(B-D)) (y-z.1*h-z.2*(m+h)) := by
  let f (i : ℤ) := i*(A+B)+leftEnd B D m h (y-i*h)
  have next (i : ℤ) : f (i+1) = i*(A+B)+rightEnd A B D m h (y-i*h) := by
    unfold f
    rw [adjacent _ _ _ _ _ _ hm hh, show y-(i+1)*h = y-i*h-h by ring]
    ring
  have step (i : ℤ) : f i < f (i+1) := by
    rw [next]; dsimp [f,leftEnd,rightEnd]; split_ifs <;> omega
  obtain ⟨p, hp, unique⟩ := integer_intervals f step x
  refine ⟨(p,(y-p*h)/(m+h)), ?_, ?_⟩
  · apply (strip _ _ _ _ _ _ _ _ hA hB hD hm hh).mpr
    obtain ⟨lo,hi⟩ := hp
    dsimp [f] at lo
    rw [next] at hi
    exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨i,j⟩ hij
    obtain ⟨hq,lo,hi⟩ := (strip _ _ _ _ _ _ _ _ hA hB hD hm hh).mp hij
    dsimp only at hq lo hi
    have he : i = p := unique i ⟨by dsimp [f]; omega, by rw [next]; omega⟩
    subst i
    exact Prod.ext rfl hq

end RectanglePeriod

namespace ConnectedTwoCopy

open OMA.S_mo_201043

private def dx (n i j : ℤ) := i*(2*n+1)+j*(n-4)
private def dy (n i j : ℤ) := 2*i+j*(2*n+2)

def base (n x y : ℤ) : Prop :=
  (-n ≤ x ∧ x < 0 ∧ 0 ≤ y ∧ y < n) ∨
  (0 ≤ x ∧ x < n+1 ∧ 0 ≤ y ∧ y < n+1) ∨
  (n+1 ≤ x ∧ x < n+3 ∧ 0 ≤ y ∧ y < 2)

private def pose (n : ℤ) (turned : Bool) (x y : ℤ) :=
  if turned then base n (n-x) (2*n+1-y) else base n x y

private def rectangles (n x y : ℤ) :=
  RectanglePeriod.inRectangles (n+1) n 4 (2*n) 2 x y

abbrev Address := Bool × ℤ × ℤ

private def owner (n i j x y : ℤ) : Address :=
  if x < 0 then
    if y < n then (false,i,j) else (true,i-1,j)
  else if x < n+1 then
    if y < n+1 then (false,i,j) else (true,i,j)
  else if x < n+3 then (false,i,j) else (true,i+1,j-1)

private theorem realize (n i j x y : ℤ) (hn : 0 < n) (h : rectangles n x y) :
    let a := owner n i j x y
    pose n a.1 (x+dx n i j-dx n a.2.1 a.2.2) (y+dy n i j-dy n a.2.1 a.2.2) := by
  dsimp only
  unfold rectangles RectanglePeriod.inRectangles at h
  unfold owner
  split_ifs <;>
    simp [pose, base, dx, dy, add_mul, sub_mul, mul_add, mul_sub] <;> omega

private theorem locate (n i j x y : ℤ) (r : Bool) (hn : 0 < n) (h : pose n r x y) :
    ∃ a b : ℤ, rectangles n (x-dx n a b) (y-dy n a b) ∧
      owner n (i+a) (j+b) (x-dx n a b) (y-dy n a b) = (r,i,j) := by
  cases r with
  | false =>
    refine ⟨0,0, ?_⟩
    simp only [pose, Bool.false_eq_true, if_false, base] at h
    simp [dx, dy, rectangles, RectanglePeriod.inRectangles, owner]
    split_ifs <;> simp_all <;> omega
  | true =>
    simp only [pose, if_true, base] at h
    rcases h with h|h|h
    · refine ⟨1,0, ?_⟩
      simp [dx, dy, rectangles, RectanglePeriod.inRectangles, owner]
      split_ifs <;> simp_all <;> omega
    · refine ⟨0,0, ?_⟩
      simp [dx, dy, rectangles, RectanglePeriod.inRectangles, owner]
      split_ifs <;> simp_all <;> omega
    · refine ⟨-1,1, ?_⟩
      simp [dx, dy, rectangles, RectanglePeriod.inRectangles, owner]
      split_ifs <;> simp_all <;> omega

def tile (n : ℤ) (a : Address) : Set Cell :=
  {p | pose n a.1 (p.1-dx n a.2.1 a.2.2) (p.2-dy n a.2.1 a.2.2)}

theorem uniqueAddress (n x y : ℤ) (hn : 0 < n) : ∃! a, (x,y) ∈ tile n a := by
  obtain ⟨⟨i,j⟩,h,unique⟩ := RectanglePeriod.cover (n+1) n 4 (2*n) 2
    (by omega) hn (by decide) (by omega) (by decide) x y
  have px (a b : ℤ) : x-a*(n+1+n)-b*(n-4) = x-dx n a b := by unfold dx; ring
  have py (a b : ℤ) : y-a*2-b*(2*n+2) = y-dy n a b := by unfold dy; ring
  simp only [px, py] at h unique
  let X := x-dx n i j
  let Y := y-dy n i j
  refine ⟨owner n i j X Y, ?_, ?_⟩
  · have hr := realize n i j X Y hn h
    have hx : X+dx n i j = x := by dsimp [X]; omega
    have hy : Y+dy n i j = y := by dsimp [Y]; omega
    rw [hx,hy] at hr
    exact hr
  · rintro ⟨r,s,t⟩ ht
    obtain ⟨a,b,hh,ho⟩ := locate n s t (x-dx n s t) (y-dy n s t) r hn ht
    have hx : x-dx n s t-dx n a b = x-dx n (s+a) (t+b) := by unfold dx; ring
    have hy : y-dy n s t-dy n a b = y-dy n (s+a) (t+b) := by unfold dy; ring
    rw [hx,hy] at hh ho
    have he := unique (s+a,t+b) hh
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    dsimp only at hi hj
    rw [hi,hj] at ho
    exact ho.symm

def shape (n : ℤ) : Set Cell := {p | base n p.1 p.2}

theorem three (n : ℕ) : ThreeSquares 2 n (n+1) (shape n) := by
  refine ⟨((n : ℤ)+1,0), (-(n : ℤ),0), (0,0), ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try { apply Set.disjoint_left.mpr; rintro ⟨x,y⟩ h₁ h₂
                  simp [squareCells] at h₁ h₂; omega }
  ext ⟨x,y⟩
  simp [shape, base, squareCells]
  omega

theorem tile_copy (n : ℤ) (a : Address) : IsCopy (shape n) (tile n a) := by
  obtain ⟨r,i,j⟩ := a
  cases r with
  | false =>
    refine ⟨(dx n i j,dy n i j),false,false,false,?_⟩
    ext ⟨x,y⟩
    constructor
    · intro h
      refine ⟨(x-dx n i j,y-dy n i j),h,?_⟩
      simp [orientCell]
    · rintro ⟨⟨a,b⟩,h,he⟩
      simp [orientCell,Prod.ext_iff] at he
      change base n a b at h
      change base n (x-dx n i j) (y-dy n i j)
      rwa [show x-dx n i j = a by omega, show y-dy n i j = b by omega]
  | true =>
    refine ⟨(dx n i j+n,dy n i j+2*n+1),false,true,true,?_⟩
    ext ⟨x,y⟩
    constructor
    · intro h
      refine ⟨(n-(x-dx n i j),2*n+1-(y-dy n i j)),h,?_⟩
      simp [orientCell,Prod.ext_iff]; omega
    · rintro ⟨⟨a,b⟩,h,he⟩
      simp [orientCell,Prod.ext_iff] at he
      change base n a b at h
      change base n (n-(x-dx n i j)) (2*n+1-(y-dy n i j))
      rwa [show n-(x-dx n i j) = a by omega, show 2*n+1-(y-dy n i j) = b by omega]

theorem tilesPlane (n : ℤ) (hn : 0 < n) : TilesPlane (shape n) := by
  refine ⟨Set.range (tile n), ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact tile_copy n a
  · rintro ⟨x,y⟩
    obtain ⟨a,ha,unique⟩ := uniqueAddress n x y hn
    refine ⟨tile n a, ⟨⟨a,rfl⟩,ha⟩, ?_⟩
    rintro _ ⟨⟨b,rfl⟩,hb⟩
    exact congrArg (tile n) (unique b hb)

theorem family (n : ℕ) (hn : 6 ≤ n) :
    (∃ s, ThreeSquares 2 n (n+1) s ∧ TilesPlane s) ∧ ¬SideLengthCondition 2 n (n+1) := by
  refine ⟨⟨shape n, three n, tilesPlane n (by omega)⟩, ?_⟩
  rintro (h|⟨l,m,hl,hm⟩)
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
    rcases hl with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> push_cast at hm <;> omega

end ConnectedTwoCopy

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  obtain ⟨tile, outside⟩ := ConnectedTwoCopy.family 7 (by decide)
  exact outside (h 2 7 8 (by decide) (by decide) (by decide) tile)
