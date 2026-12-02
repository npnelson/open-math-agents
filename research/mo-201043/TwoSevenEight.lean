import OMAStatements.S_mo_201043

/-! Two connected (2,7,8) tiles per period. The residue records the parity
of the row and the column after reducing by the period vector (15,2). -/

namespace TwoSevenEight

def baseCell (k : ℕ) : ℤ × ℤ :=
  if k < 64 then (↑(k % 8), ↑(k / 8))
  else if k < 113 then (-7 + ↑((k-64) % 7), ↑((k-64) / 7))
  else (8 + ↑((k-113) % 2), ↑((k-113) / 2))

def turnCell (r : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if r = 0 then p else (7-p.1,15-p.2)

def cell (i : Fin 234) : ℤ × ℤ := turnCell (i.val/117) (baseCell (i.val%117))

def residue (x y : ℤ) : Fin 234 :=
  ⟨(((x-15*(y/2)) % 117) + 117*(y%2)).toNat, by omega⟩

def code (i : Fin 234) := residue (cell i).1 (cell i).2

def witnesses : List (Fin 234) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 113, 114, 233, 232, 132, 131, 130, 129, 128, 127,
   126, 125, 194, 193, 192, 191, 190, 189, 188, 148, 147, 146, 145, 144, 143, 142, 141, 208,
   207, 206, 205, 204, 203, 202, 164, 163, 162, 161, 160, 159, 158, 157, 222, 221, 220, 219,
   218, 217, 216, 180, 179, 178, 177, 176, 175, 174, 173, 106, 107, 108, 109, 110, 111, 112,
   48, 49, 50, 51, 52, 53, 54, 55, 92, 93, 94, 95, 96, 97, 98, 32, 33, 34,
   35, 36, 37, 38, 39, 78, 79, 80, 81, 82, 83, 84, 16, 17, 18, 19, 20, 21,
   22, 23, 64, 65, 66, 67, 68, 69, 70, 8, 9, 10, 11, 12, 13, 14, 15, 115,
   116, 231, 230, 124, 123, 122, 121, 120, 119, 118, 117, 187, 186, 185, 184, 183, 182, 181,
   140, 139, 138, 137, 136, 135, 134, 133, 201, 200, 199, 198, 197, 196, 195, 156, 155, 154,
   153, 152, 151, 150, 149, 215, 214, 213, 212, 211, 210, 209, 172, 171, 170, 169, 168, 167,
   166, 165, 229, 228, 227, 226, 225, 224, 223, 56, 57, 58, 59, 60, 61, 62, 63, 99,
   100, 101, 102, 103, 104, 105, 40, 41, 42, 43, 44, 45, 46, 47, 85, 86, 87, 88,
   89, 90, 91, 24, 25, 26, 27, 28, 29, 30, 31, 71, 72, 73, 74, 75, 76, 77]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem residueCertificate :
    witnesses.map (fun i => (code i).val) = List.range 234 := by decide +kernel

theorem code_bijective : Function.Bijective code := by
  have onto : Function.Surjective code := by
    intro r
    have h := List.mem_range.mpr r.isLt
    rw [← residueCertificate] at h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact ⟨i, Fin.ext hi⟩
  exact ⟨Finite.injective_iff_surjective.mpr onto, onto⟩

def position (p : Fin 234 × ℤ × ℤ) : ℤ × ℤ :=
  let (x,y) := cell p.1
  (x + 117*p.2.1 + 15*p.2.2, y + 2*p.2.2)

private theorem translate_residue (x y m n : ℤ) :
    residue (x + 117*m + 15*n) (y + 2*n) = residue x y := by
  apply Fin.ext
  simp only [residue]
  omega

theorem coversExactlyOnce (x y : ℤ) :
    ∃! p : Fin 234 × ℤ × ℤ, position p = (x,y) := by
  obtain ⟨i, hi⟩ := code_bijective.2 (residue x y)
  have hr := congrArg Fin.val hi
  simp only [code, residue] at hr
  let n := (y - (cell i).2)/2
  let m := (x - (cell i).1 - 15*n) / 117
  have hy : (cell i).2 + 2*n = y := by dsimp [n]; omega
  have hx : (cell i).1 + 117*m + 15*n = x := by dsimp [m,n]; omega
  refine ⟨(i,m,n), Prod.ext hx hy, ?_⟩
  rintro ⟨j,s,t⟩ hj
  have hx' := congrArg Prod.fst hj
  have hy' := congrArg Prod.snd hj
  change (cell j).1 + 117*s + 15*t = x at hx'
  change (cell j).2 + 2*t = y at hy'
  have hji : j = i := code_bijective.1 (by
    rw [hi, ← hx', ← hy']
    exact (translate_residue _ _ _ _).symm)
  subst j
  congr 1
  exact Prod.ext (by omega) (by omega)

open OMA.S_mo_201043

def shape : Set Cell := Set.range fun k : Fin 117 => baseCell k.val

theorem three : ThreeSquares 2 7 8 shape := by
  refine ⟨(8,0), (-7,0), (0,0), ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try { apply Set.disjoint_left.mpr; rintro ⟨x,y⟩ h₁ h₂; simp [squareCells] at h₁ h₂; omega }
  ext ⟨x,y⟩
  change (∃ k : Fin 117, baseCell k.val = (x,y)) ↔
    ((8 ≤ x ∧ x < 10 ∧ 0 ≤ y ∧ y < 2) ∨
     (-7 ≤ x ∧ x < 0 ∧ 0 ≤ y ∧ y < 7)) ∨ (0 ≤ x ∧ x < 8 ∧ 0 ≤ y ∧ y < 8)
  constructor
  · rintro ⟨⟨k,hk⟩,h⟩
    simp only [baseCell] at h
    split at h <;> (try split at h) <;> simp only [Prod.mk.injEq] at h <;> omega
  · rintro ((h|h)|h)
    · refine ⟨⟨(113+y*2+x-8).toNat, by omega⟩, ?_⟩
      simp only [baseCell, if_neg (by omega : ¬(113+y*2+x-8).toNat < 64),
        if_neg (by omega : ¬(113+y*2+x-8).toNat < 113)]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · refine ⟨⟨(64+y*7+x+7).toNat, by omega⟩, ?_⟩
      simp only [baseCell, if_neg (by omega : ¬(64+y*7+x+7).toNat < 64),
        if_pos (by omega : (64+y*7+x+7).toNat < 113)]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · refine ⟨⟨(y*8+x).toNat, by omega⟩, ?_⟩
      simp only [baseCell, if_pos (by omega : (y*8+x).toNat < 64)]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def pack (r : Fin 2) (k : Fin 117) : Fin 234 := ⟨r.val*117+k.val, by omega⟩

def tile (j : Fin 2 × ℤ × ℤ) : Set Cell :=
  Set.range fun k : Fin 117 => position (pack j.1 k, j.2)

theorem tile_copy (j : Fin 2 × ℤ × ℤ) : IsCopy shape (tile j) := by
  obtain ⟨r,m,n⟩ := j
  have hturn : ∃ (d : Cell) (s f g : Bool), ∀ p : Cell,
      turnCell r.val p = d + orientCell s f g p := by
    fin_cases r
    · exact ⟨(0,0),false,false,false,fun ⟨x,y⟩ => by simp [turnCell,orientCell]⟩
    · exact ⟨(7,15),false,true,true,fun ⟨x,y⟩ => by
        simp [turnCell,orientCell,Prod.ext_iff]; omega⟩
  obtain ⟨d,s,f,g,hd⟩ := hturn
  refine ⟨(117*m+15*n,2*n) + d, s, f, g, ?_⟩
  rw [shape, ← Set.range_comp]
  apply congrArg Set.range
  funext k
  have hq : (r.val*117+k.val)/117 = r.val := by omega
  have hr : (r.val*117+k.val)%117 = k.val := by omega
  simp only [position,cell,pack,hq,hr,hd,Function.comp_apply]
  apply Prod.ext <;> dsimp <;> omega

theorem tilesPlane : TilesPlane shape := by
  refine ⟨Set.range tile, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact tile_copy j
  · rintro ⟨x,y⟩
    obtain ⟨⟨i,m,n⟩,hi,hunique⟩ := coversExactlyOnce x y
    let r : Fin 2 := ⟨i.val/117, by omega⟩
    let k : Fin 117 := ⟨i.val%117, by omega⟩
    have hpack : pack r k = i := Fin.ext (by dsimp [pack,r,k]; omega)
    refine ⟨tile (r,m,n), ⟨⟨_,rfl⟩, k, by simpa only [hpack] using hi⟩, ?_⟩
    rintro _ ⟨⟨⟨s,u,v⟩,rfl⟩, l, hl⟩
    have heq := hunique (pack s l,u,v) hl
    obtain ⟨hsl, huv⟩ := Prod.mk.inj heq
    obtain ⟨hu,hv⟩ := Prod.mk.inj huv
    have hrs : s = r := Fin.ext (by
      have hh := congrArg Fin.val hsl
      dsimp [pack] at hh
      dsimp [r]; omega)
    subst s; subst u; subst v; rfl

end TwoSevenEight

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201043.main) := by
  intro h
  have hc := h 2 7 8 (by decide) (by decide) (by decide)
    ⟨_, TwoSevenEight.three, TwoSevenEight.tilesPlane⟩
  rcases hc with hbad | ⟨l,m,hl,hm⟩
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hl
    rcases hl with h|h|h|h|h|h|h <;> omega
