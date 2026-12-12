import MatrixGap
import Mathlib.Data.Set.Finite.List

/-! Reflection for two adjoint letters. Among length-m products of X and X*,
an alternating product maximizes the Hilbert-Schmidt norm. Reflecting
at a maximum extends the alternating prefix by one letter. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

theorem trace_swap_pow (X Y : CMatrix d) (m : ℕ) :
    ((X*Y)^m).trace = ((Y*X)^m).trace := by
  cases m with
  | zero => simp
  | succ k =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_pow_mul, Matrix.trace_mul_cycle,
        pow_succ']

theorem trace_pair_real (X Y : CMatrix d) :
    (Xᴴ * Y).trace.re = (Yᴴ * X).trace.re := by
  have h := congrArg Complex.re (trace_conjTranspose (Xᴴ * Y))
  simpa using h.symm

theorem hs_sub (X Y : CMatrix d) :
    hsSquare (X-Y) = hsSquare X + hsSquare Y - 2*(Xᴴ * Y).trace.re := by
  unfold hsSquare
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub]
  simp only [Complex.sub_re, trace_pair_real Y X]
  ring

namespace Reflection
def letter (X : CMatrix d) (b : Bool) := if b then X else Xᴴ

theorem flip (X : CMatrix d) (b : Bool) : letter X (!b) = (letter X b)ᴴ := by
  cases b <;> simp [letter]

def run (X : CMatrix d) (w : List Bool) := (w.map (letter X)).prod

def alternating (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: alternating (!b) n

theorem alternating_length (b : Bool) (n : ℕ) : (alternating b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alternating, ih]

theorem alternating_sq (X : CMatrix d) (b : Bool) (n : ℕ) :
    run X (alternating b n) * (run X (alternating b n))ᴴ =
      (letter X b * (letter X b)ᴴ)^n := by
  induction n generalizing b with
  | zero => simp [alternating,run]
  | succ n ih =>
    have hw : run X (alternating b (n+1)) = letter X b * run X (alternating (!b) n) := by
      simp [alternating, run]
    rw [hw, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (letter X b), ih, flip,
      conjTranspose_conjTranspose, ← mul_pow_mul, Matrix.mul_assoc, pow_succ]

theorem alternating_value (X : CMatrix d) (b : Bool) (m : ℕ) :
    hsSquare (run X (alternating b m)) = ((Xᴴ * X)^m).trace.re := by
  rw [hsSquare, trace_mul_comm, alternating_sq]
  cases b
  · simp [letter]
  · exact congrArg Complex.re (trace_swap_pow X Xᴴ m)

private theorem reflect (X : CMatrix d) (b c : Bool) (u : List Bool) :
    2 * hsSquare (run X (b :: (u ++ [c]))) ≤
    hsSquare (run X (u ++ [c,!c])) + hsSquare (run X ((!b) :: b :: u)) := by
  let A := letter X b
  let B := run X u
  let C := letter X c
  have ht : hsSquare (A * (B*C)) = ((B * (C*Cᴴ))ᴴ * (Aᴴ * (A*B))).trace.re := by
    unfold hsSquare
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    symm
    rw [trace_mul_comm C]
    simp only [Matrix.mul_assoc]
  have hh := hsSquare_nonneg (B * (C*Cᴴ) - Aᴴ * (A*B))
  rw [hs_sub] at hh
  simp only [run, List.map_cons, List.map_append, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, flip]
  change 2 * hsSquare (A * (B*C)) ≤ hsSquare (B * (C*Cᴴ)) + hsSquare (Aᴴ * (A*B))
  rw [ht]
  linarith

private theorem grow (X : CMatrix d) {m : ℕ} {M : ℝ}
    (bound : ∀ w : List Bool, w.length = m → hsSquare (run X w) ≤ M)
    (b : Bool) (k : ℕ) (u : List Bool)
    (hlen : k+1+u.length = m)
    (hmax : hsSquare (run X (alternating b (k+1) ++ u)) = M) :
    M = ((Xᴴ * X)^m).trace.re := by
  induction u using List.reverseRecOn generalizing b k with
  | nil =>
    simp only [List.length_nil, add_zero] at hlen
    rw [← hmax, List.append_nil, alternating_value, hlen]
  | append_singleton u c ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    have hh := reflect X b c (alternating (!b) k ++ u)
    have h₁ := bound ((alternating (!b) k ++ u) ++ [c,!c]) (by
      simp only [List.length_append,alternating_length,List.length_cons,List.length_nil]; omega)
    have h₂ := bound ((!b) :: b :: (alternating (!b) k ++ u)) (by
      simp only [List.length_cons,List.length_append,alternating_length]; omega)
    rw [alternating,List.cons_append,← List.append_assoc] at hmax
    rw [hmax] at hh
    refine ih (!b) (k+1) (by omega) ?_
    rw [alternating, Bool.not_not, alternating, List.cons_append, List.cons_append]
    linarith

theorem power_hs (X : CMatrix d) (m : ℕ) :
    hsSquare (X^m) ≤ ((Xᴴ * X)^m).trace.re := by
  have h : (List.replicate m true).length = m := List.length_replicate
  obtain ⟨w,hw,hmax⟩ := Set.exists_max_image _ (fun w => hsSquare (run X w))
    (List.finite_length_eq Bool m) ⟨_,h⟩
  change w.length = m at hw
  have hb := hmax (List.replicate m true) h
  have he : hsSquare (run X w) = ((Xᴴ * X)^m).trace.re := by
    cases w with
    | nil => simp [← hw,run,hsSquare]
    | cons b u => exact grow X hmax b 0 u (by simp at hw; omega) (by simp [alternating])
  rw [he] at hb
  simpa [run,letter] using hb

end Reflection
end
end RefinedBMVShift
#print axioms RefinedBMVShift.Reflection.power_hs
