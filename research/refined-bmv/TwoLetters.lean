import Reduction

/-! Decomposing arbitrary individual words. The site count refers to
positions, even if both matrices happen to agree. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d N : ℕ}

private def num (s : Finset (Fin N)) (l : List (Fin N)) :=
  (l.map (fun i => if i ∈ s then (1:ℕ) else 0)).sum

private def letters (A B : CMatrix d) (s : Finset (Fin N)) (l : List (Fin N)) :=
  (l.map (fun i => if i ∈ s then A else B)).prod

private theorem no_letters (A B : CMatrix d) (s : Finset (Fin N))
    (l : List (Fin N)) (h : num s l = 0) : letters A B s l = B^l.length := by
  induction l with
  | nil => simp [letters]
  | cons i l ih =>
    by_cases hi : i ∈ s
    · simp [num, hi] at h
    · have hl : num s l = 0 := by simpa [num, hi] using h
      simpa [letters, hi, pow_succ'] using congrArg (fun M => B*M) (ih hl)

private theorem first_letter (A B : CMatrix d) (s : Finset (Fin N))
    (l : List (Fin N)) (k : ℕ) (h : num s l = k+1) :
    ∃ (i : ℕ) (r : List (Fin N)), i + r.length + 1 = l.length ∧ num s r = k ∧
      letters A B s l = B^i * A * letters A B s r := by
  induction l with
  | nil => simp [num] at h
  | cons j l ih =>
    by_cases hj : j ∈ s
    · have he : 1 + num s l = k+1 := by simpa [num, hj] using h
      exact ⟨0, l, by simp, by omega, by simp [letters, hj]⟩
    · have hl : num s l = k+1 := by simpa [num, hj] using h
      obtain ⟨i,r,hr,hn,he⟩ := ih hl
      refine ⟨i+1,r,by simp only [List.length_cons]; omega,hn,?_⟩
      rw [show letters A B s (j :: l) = B * letters A B s l by simp [letters, hj],
          he, pow_succ']
      simp only [Matrix.mul_assoc]

private theorem sites (N : ℕ) (s : Finset (Fin N)) :
    num s (List.ofFn id) = s.card := by
  unfold num
  rw [List.map_ofFn, Fin.sum_ofFn]
  simp only [Function.comp_def, id_eq]
  rw [Finset.sum_ite_mem_eq s (fun _ => (1:ℕ))]
  simp

theorem one_letter (A B : CMatrix d) (m : ℕ) (s : Finset (Fin (1+m))) (hs : s.card = 1) :
    (word A B s).trace = (A * B^m).trace := by
  obtain ⟨i,r,hr,hn,he⟩ := first_letter A B s (List.ofFn id) 0 ((sites _ _).trans hs)
  rw [no_letters A B s r hn, letters, List.map_ofFn] at he
  simp only [List.length_ofFn] at hr
  change word A B s = _ at he
  rw [he, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← pow_add, show r.length+i=m by omega]

theorem two_letters (A B : CMatrix d) (m : ℕ) (s : Finset (Fin (2+m))) (hs : s.card = 2) :
    ∃ k l : ℕ, k+l=m ∧ (word A B s).trace = (A * B^k * A * B^l).trace := by
  obtain ⟨i,r,hr,hn,he⟩ := first_letter A B s (List.ofFn id) 1 ((sites _ _).trans hs)
  obtain ⟨j,t,ht,hn',he'⟩ := first_letter A B s r 0 hn
  rw [he', no_letters A B s t hn', letters, List.map_ofFn] at he
  simp only [List.length_ofFn] at hr
  change word A B s = _ at he
  refine ⟨j,t.length+i,by omega,?_⟩
  rw [he, Matrix.mul_assoc, trace_mul_comm, pow_add]
  simp only [Matrix.mul_assoc]

#print axioms two_letters
end
end RefinedBMVShift
