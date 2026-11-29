import Mathlib.Tactic

/-! The finite incidence bound in the uniform four-thirds proof. A natural
number encodes an eight-bit mask. The first two-for-two face is fixed to
({0,1},{2,3}); the other faces range over all labelled choices. -/
namespace FonollosaResearch.UniformIncidence

private abbrev Face := Nat × Nat

private def twoBits : List Nat :=
  (List.range 8).flatMap fun j => (List.range j).map fun i => 2^i + 2^j

private def firstFace : Face := (3, 12)

private def crosses (p q : Face) : Bool :=
  (p.1 &&& q.2) != 0 && (p.2 &&& q.1) != 0 && (p.1 != q.2 || p.2 != q.1)

private def options : List Face :=
  twoBits.flatMap fun u => twoBits.filterMap fun v =>
    if (u &&& v) == 0 && crosses firstFace (u,v) then some (u,v) else none

private def remains (m : Nat) (p : Face) : Bool :=
  (m &&& p.1) != p.1 && (m &&& p.2) != 0

private def coreBound (p q : Face) : Bool := Id.run do
  let core := 15 ||| p.1 ||| p.2 ||| q.1 ||| q.2
  let size := (List.range 8).countP fun i => core.testBit i
  let available := ((List.range 256).filter (fun m => remains m firstFace)).countP
    (fun m => remains m p && remains m q)
  return (size == 4 && available <= 64) || (size == 5 && available <= 40) ||
    (size >= 6 && available <= 32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_faces_table : options.all (fun p => options.all (fun q =>
    !(crosses p q) || coreBound p q)) = true := by decide +kernel

end FonollosaResearch.UniformIncidence
