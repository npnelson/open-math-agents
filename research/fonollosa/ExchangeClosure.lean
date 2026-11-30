import Mathlib.Tactic

/-! Finite incidence and integer translate certificates for the exchange-closure argument. -/
namespace FonollosaResearch.ExchangeClosure

private abbrev Face := Nat × Nat
private def bits (m : Nat) := (List.range 6).countP m.testBit
private def heavy (f : Face) := bits f.1 == bits f.2
private def crosses (f g : Face) : Bool :=
  (f.1 &&& g.2) != 0 && (f.2 &&& g.1) != 0 &&
    (!heavy f || f.1 != g.2 || f.2 != g.1)
private def firstFace : Face := (3, 12)

private inductive Mode where | mixed | one | two

private def allowed (mode : Mode) (f : Face) : Bool :=
  let r := bits f.1
  let s := bits f.2
  match mode with
  | .mixed => ((r == 2 && s == 2 || r == s+1) && f.1.testBit 0) || s == r+1
  | .one => r == s+1 || s == r+1
  | .two => r == s && r >= 2

private def faces (n : Nat) (mode : Mode) (seeds : List Face) : List Face :=
  let masks := (List.range (2^n)).drop 1
  masks.flatMap fun u => masks.filterMap fun v =>
    if (u &&& v) == 0 && allowed mode (u,v) && seeds.all (crosses (u,v))
    then some (u,v) else none

private def charge (mode : Mode) (family : List Face) (m : Nat) : Nat :=
  match family.find? (fun f => (m &&& f.1) == f.1 && (m &&& f.2) == 0) with
  | some f => if heavy f then 8 else 4
  | none =>
    if !family.all (fun f => (m &&& f.1) != f.1 && (m &&& f.2) != 0) then 0 else
    match mode with
    | .two => 4
    | .one => if bits m == 2 then 4 else 3
    | .mixed =>
      if m.testBit 0 && family.all (fun f =>
        let u := f.1 - f.1 % 2
        (m &&& u) != u) then 4 else 2

private def allFamilies (check : List Face → Bool) (family : List Face) : List Face → Bool
  | [] => check family
  | f :: fs =>
    allFamilies check family fs && (!family.all (crosses f) || allFamilies check (f :: family) fs)

private def table (mode : Mode) (n bound : Nat) (seeds : List Face) : Bool :=
  let masks := List.range (2^n)
  allFamilies (fun family => (masks.map (charge mode family)).sum <= bound)
    seeds (faces n mode seeds)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mixed_table : table .mixed 4 32 [firstFace] = true := by decide +kernel
theorem one_table : table .one 4 40 [firstFace] = true := by decide +kernel

private def seeds : List (Nat × Face) :=
  [(4,5,10), (5,5,18), (5,12,17), (5,20,3), (5,20,9), (6,20,33)]

/-- Counts of the nine joint membership classes, using all six potential coordinates. -/
private def profile (f : Face) : List Nat :=
  let blocks := fun (p : Face) => [p.1, p.2, 63 - (p.1 ||| p.2)]
  (blocks firstFace).flatMap fun u => (blocks f).map fun v => bits (u &&& v)

theorem second_profiles :
    ((faces 6 .two [firstFace]).filter (fun f => bits f.1 == 2)).all
      (fun f => seeds.any (fun s => profile f == profile s.2)) = true := by decide +kernel

theorem two_table : seeds.all (fun s =>
    table .two s.1 (5 * 2^(s.1-1)) [firstFace, s.2]) = true := by decide +kernel

private abbrev Point := ℤ × ℤ × ℤ
private def band (y z lo : ℤ) (count : Nat) : List Point :=
  (List.range count).map fun i => (lo+i,y,z)
private def offsets : List Point :=
  band 0 (-1) (-1) 3 ++ band 0 0 (-1) 7 ++ band 0 1 2 5 ++
  band 1 (-1) (-1) 5 ++ band 1 0 (-1) 8 ++ band 1 1 2 5 ++
  band 2 (-1) (-1) 7 ++ band 2 0 0 7 ++ band 2 1 4 3

/-- Represent (x,y,z) by y middle coins, z upper coins, and the remaining units. -/
private def cost (x y z : ℤ) : Nat :=
  if y < 0 || z < 0 then 1000 else
  let trials := (List.range (y.toNat+1)).flatMap fun i =>
    (List.range (z.toNat+1)).filterMap fun j =>
      let units : ℤ := x - 2*i - 4*j
      if units < 0 then none else some (units+y+z).toNat
  trials.foldl min 1000

theorem fifty_offsets : offsets.length = 50 ∧ offsets.Nodup ∧
    offsets.all (fun p => offsets.all (fun q =>
      let dx := p.1 - q.1
      let dy := p.2.1 - q.2.1
      let dz := p.2.2 - q.2.2
      cost (7+dx) (2+dy) (2+dz) + cost (7-dx) (2-dy) (2-dz) <= 12)) = true := by
  decide +kernel

private def obstructionPairs : List (Point × Point) :=
  let row (y z lo : ℤ) (count : Nat) (d : Point) :=
    (band y z lo count).map fun p => (p, p+d)
  let d₁ : Point := (2,0,-2)
  let d₂ : Point := (2,-2,-1)
  let d₃ : Point := (4,2,-2)
  row 0 2 0 4 d₃ ++ row 0 2 4 2 d₁ ++ row 1 2 0 6 d₁ ++
    row 2 2 0 2 d₁ ++ row 2 2 2 4 d₂ ++ row 2 1 0 4 d₂

/-- A matching of 22 forbidden differences in the 8 by 3 by 3 bounding box. -/
theorem packing_ceiling_certificate :
    let ends := obstructionPairs.flatMap (fun e => [e.1, e.2])
    obstructionPairs.length = 22 ∧ ends.Nodup ∧
    ends.all (fun (x,y,z) => 0 ≤ x && x ≤ 7 && 0 ≤ y && y ≤ 2 && 0 ≤ z && z ≤ 2) = true ∧
    obstructionPairs.all (fun (p,q) =>
      let d := q-p
      cost (7+d.1) (2+d.2.1) (2+d.2.2) + cost (7-d.1) (2-d.2.1) (2-d.2.2) = 14) = true := by
  decide +kernel

theorem forced_sum {G : Type*} [AddCommGroup G] (g h : G) :
    h + (h+2 • g) + (5 • h+6 • g) + 5 • h = 4 • (3 • h+2 • g) := by abel

end FonollosaResearch.ExchangeClosure
