import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/- Exact integer arithmetic for the separation test at n=m=12.
   Levels (1,50,100) scale every deficit by 100^12 relative to
   the normalized levels (1/100, 1/2, 1). -/
namespace BinaryObstruction

def advance (x : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, last =>
    let v := c + x * last
    v :: advance x cs v

def homogeneous (xs : List ℕ) : ℕ :=
  let result := xs.foldl (fun row x => advance x row 0) (1 :: List.replicate 12 0)
  result.getD 12 0

def gap (i j k : ℕ) : ℕ :=
  let xs := List.replicate i 1 ++ List.replicate j 50 ++ List.replicate k 100
  homogeneous xs - (Nat.choose 23 12) * 50 ^ j * 100 ^ k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bounds :
    100 * gap 9 2 1 > 430 * 100^12 ∧
    100^11 * (gap 11 0 1)^9 * (gap 0 11 1)^2 < (360 * 100^12)^11 ∧
    100^3 * (gap 9 3 0)^2 * gap 9 0 3 < (41 * 100^12)^3 ∧
    100^10 * (gap 10 2 0)^9 * gap 0 2 10 < (3 * 100^12)^10 := by
  decide +kernel

#print axioms bounds
end BinaryObstruction
