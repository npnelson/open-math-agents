import OMAStatements.S_mo_201043

/-! The smallest unknown triple in the source discussion. Three rotated copies
tile modulo (91,0) and (9,3). The fundamental strip is [-18,73) × [0,3). -/

namespace SmallestThreeSquare

open OMA.S_mo_201043

def shape : Set Cell :=
  squareCells 1 (34,-42) ∪ squareCells 3 (-3,6) ∪ squareCells 9 (0,0)

theorem three : ThreeSquares 1 3 9 shape := by
  refine ⟨(34,-42), (-3,6), (0,0), ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, rfl⟩ <;> rw [Set.disjoint_left] <;>
    rintro ⟨x,y⟩ ha hb <;> simp [squareCells] at ha hb <;> omega

-- Inverses of the three motions on unit-cell indices.
def unpose (r : Fin 3) (x y : ℤ) : Cell :=
  match r.val with
  | 0 => (x,y)
  | 1 => (y,35-x)
  | _ => (65-x,8-y)

abbrev Address := Fin 3 × ℤ × ℤ

def tile (j : Address) : Set Cell := {p |
  unpose j.1 (p.1-91*j.2.1-9*j.2.2) (p.2-3*j.2.2) ∈ shape}

theorem rigid (j : Address) : IsCopy shape (tile j) := by
  obtain ⟨r,m,n⟩ := j
  fin_cases r
  · refine ⟨(91*m+9*n,3*n),false,false,false,?_⟩
    ext ⟨x,y⟩
    constructor
    · intro h
      refine ⟨_,h,?_⟩
      apply Prod.ext <;> simp [unpose, orientCell]
    · rintro ⟨⟨u,v⟩,h,he⟩
      simp [orientCell,Prod.ext_iff] at he
      change (x-91*m-9*n, y-3*n) ∈ shape
      rwa [show (x-91*m-9*n, y-3*n) = (u,v) from Prod.ext (by dsimp; omega) (by dsimp; omega)]
  · refine ⟨(91*m+9*n+35,3*n),true,true,false,?_⟩
    ext ⟨x,y⟩
    constructor
    · intro h
      refine ⟨_,h,?_⟩
      apply Prod.ext <;> simp [unpose,orientCell]
    · rintro ⟨⟨u,v⟩,h,he⟩
      simp [orientCell,Prod.ext_iff] at he
      change (y-3*n, 35-(x-91*m-9*n)) ∈ shape
      rwa [show (y-3*n, 35-(x-91*m-9*n)) = (u,v) from Prod.ext (by dsimp; omega) (by dsimp; omega)]
  · refine ⟨(91*m+9*n+65,3*n+8),false,true,true,?_⟩
    ext ⟨x,y⟩
    constructor
    · intro h
      refine ⟨_,h,?_⟩
      apply Prod.ext <;> simp [unpose,orientCell]
    · rintro ⟨⟨u,v⟩,h,he⟩
      simp [orientCell,Prod.ext_iff] at he
      change (65-(x-91*m-9*n), 8-(y-3*n)) ∈ shape
      rwa [show (65-(x-91*m-9*n), 8-(y-3*n)) = (u,v) from Prod.ext (by dsimp; omega) (by dsimp; omega)]

private theorem strip (x y : ℤ) (hx : -18 ≤ x ∧ x < 73) (hy : 0 ≤ y ∧ y < 3) :
    ∃ j, (x,y) ∈ tile j := by
  by_cases hn9 : x < -9
  · exact ⟨(0,0,-2), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h0 : x < 0
  · exact ⟨(0,0,-1), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h9 : x < 9
  · exact ⟨(0,0,0), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h18 : x < 18
  · exact ⟨(1,0,-2), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h27 : x < 27
  · exact ⟨(1,0,-1), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h36 : x < 36
  · exact ⟨(1,0,0), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h39 : x < 39
  · exact ⟨(1,0,1), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h48 : x < 48
  · exact ⟨(2,0,-2), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h57 : x < 57
  · exact ⟨(2,0,-1), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases h69 : x < 69
  · exact ⟨(2,0,0), by simp [tile, unpose, shape, squareCells]; omega⟩
  by_cases hx69 : x = 69
  · obtain ⟨hy0,hy3⟩ := hy
    interval_cases y
    · exact ⟨(0,-1,14), by simp [tile,unpose,shape,squareCells]; omega⟩
    · exact ⟨(1,1,-11), by simp [tile,unpose,shape,squareCells]; omega⟩
    · exact ⟨(2,2,-16), by simp [tile,unpose,shape,squareCells]; omega⟩
  exact ⟨(0,1,-2), by simp [tile,unpose,shape,squareCells]; omega⟩

theorem covers (x y : ℤ) : ∃ j, (x,y) ∈ tile j := by
  let n := y / 3
  let m := (x-9*n+18) / 91
  obtain ⟨⟨r,u,v⟩,h⟩ := strip (x-91*m-9*n) (y-3*n)
    (by dsimp [m]; omega) (by dsimp [n]; omega)
  refine ⟨(r,u+m,v+n),?_⟩
  change unpose r (x-91*(u+m)-9*(v+n)) (y-3*(v+n)) ∈ shape
  rw [show x-91*(u+m)-9*(v+n) = x-91*m-9*n-91*u-9*v by ring,
      show y-3*(v+n) = y-3*n-3*v by ring]
  exact h

private theorem bounds (r : Fin 3) (x y : ℤ) (h : unpose r x y ∈ shape) :
    -3 ≤ x ∧ x ≤ 77 ∧ -42 ≤ y ∧ y ≤ 50 := by
  fin_cases r <;> simp [unpose,shape,squareCells] at h <;> omega

set_option maxHeartbeats 2000000 in
theorem unique (x y : ℤ) (j k : Address) (hj : (x,y) ∈ tile j) (hk : (x,y) ∈ tile k) :
    j = k := by
  obtain ⟨r,m,n⟩ := j
  obtain ⟨s,u,v⟩ := k
  have hb := bounds r _ _ hj
  have hc := bounds s _ _ hk
  dsimp only at hb hc
  have hd : m-u = -4 ∨ m-u = -3 ∨ m-u = -2 ∨ m-u = -1 ∨ m-u = 0 ∨
      m-u = 1 ∨ m-u = 2 ∨ m-u = 3 ∨ m-u = 4 := by omega
  fin_cases r <;> fin_cases s <;>
    simp [tile,unpose,shape,squareCells] at hj hk <;>
    simp [Prod.ext_iff] <;> omega

theorem tiles : TilesPlane shape := by
  refine ⟨Set.range tile, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact rigid j
  · rintro ⟨x,y⟩
    obtain ⟨j,hj⟩ := covers x y
    refine ⟨tile j, ⟨⟨j,rfl⟩, hj⟩, ?_⟩
    rintro _ ⟨⟨k,rfl⟩,hk⟩
    exact congrArg tile (unique x y k j hk hj)

end SmallestThreeSquare

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  have hc := h 1 3 9 (by decide) (by decide) (by decide)
    ⟨_, SmallestThreeSquare.three, SmallestThreeSquare.tiles⟩
  rcases hc with hbad | ⟨l,m,hl,hm⟩
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
    rcases hl with h|h|h|h|h|h|h <;> omega
