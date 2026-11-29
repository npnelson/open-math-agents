import Mathlib.Tactic

/-! Integer evaluation of the complementary sumset estimate in ComplementaryLayers.md. -/
namespace FonollosaResearch.ComplementaryLayers

private def overlap (n t h : Nat) : Nat := Id.run do
  if t < 2 then return 0
  let a := 6 * (n-4).choose (t-2)
  let mut b := 0
  for r in (List.range (t+1)).drop 3 do
    b := max b ((2*r).choose r * (n-2*r).choose (t-r))
  return b + h*(a-b)/6

private def layer (n k : Nat) : Nat := Id.run do
  let t := k-2
  let singles := n * n.choose t
  let pairs := (n.choose 2 - 1) * overlap n t 2 + overlap n t 3
  let mut best := 0
  for i in List.range n do
    let q := i+1
    let den := (q+1).choose 2
    best := max best ((q*singles - pairs + den - 1)/den)
  return n.choose k + best

private def bound (n : Nat) := layer n (n/2) + layer n (n-n/2) - n.choose (n/2)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem through_forty :
    (List.range 32).all (fun i => 11 * 2^(i+5) <= bound (i+9)) = true := by decide +kernel

theorem endpoints : bound 40 = 762408102054 ∧ bound 41 = 1501284397616 := by decide +kernel

end FonollosaResearch.ComplementaryLayers
