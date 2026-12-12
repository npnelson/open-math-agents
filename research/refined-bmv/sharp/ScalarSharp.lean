import GapPotential

/-! Sharp scalar comparison on every cycle, written in log coordinates. -/
namespace SharpBMV
open Finset Real
noncomputable section
variable {m : ℕ}

theorem mass_pos (hm : 0 < m) (n : ℕ) : 0 < mass m n := by
  let i : Fin m := ⟨0,hm⟩
  have hn : (gaps m n).Nonempty := ⟨fun j => if j = i then n else 0,by simp⟩
  exact Nat.cast_pos.mpr (card_pos.mpr hn)

theorem centered_flat (hm : 2 ≤ m) (q : ℕ) {r : ℝ} (hr : r*((m:ℝ)-1) = (q:ℝ)+1)
    (b : ℝ) : centered q r (fun _ : Fin m => b) =
      mass m (q+1) - mass m q / r * m := by
  have hx : (m:ℝ) ≠ 0 := by positivity
  have hh : H (q+1) (fun _ : Fin m => b) = mass m (q+1)*exp (((q:ℝ)+1)*b) := by
    unfold H
    have hf (k : Box m) (hk : k ∈ gaps m (q+1)) :
        exp (dot k (fun _ => b)) = exp (((q:ℝ)+1)*b) := by
      rw [dot,← sum_mul]
      unfold K
      rw [← Nat.cast_sum,mem.mp hk]
      simp
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul]
    rfl
  have hy : Y r (fun _ : Fin m => b) = m*exp (((q:ℝ)+1)*b) := by
    unfold Y omitExp
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show r*(m*b-b)=((q:ℝ)+1)*b by rw [← hr]; ring]
  rw [centered,hh,hy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show -(((q:ℝ)+1)/m)*(m*b) = -(((q:ℝ)+1)*b) by field_simp,exp_neg]
  field_simp

def geometric (n : ℕ) (x : Fin m → ℝ) := exp ((n:ℝ)/m * (∑ l, x l))
def probZero (n m : ℕ) : ℝ := ((m:ℝ)-1)/(n+m-1:ℝ)

theorem scalar_cycle {n : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m)
    (x : Fin m → ℝ) :
    probZero n m * (Y ((n:ℝ)/(m-1:ℝ)) x - m * geometric n x) ≤
      H n x / mass m n - geometric n x := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let r := ((q:ℝ)+1)/(m-1:ℝ)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ)-1 := by linarith
  have hm0 : 0 < m := by omega
  have hr : r*((m:ℝ)-1) = (q:ℝ)+1 := div_mul_cancel₀ _ hmp.ne'
  have hrp : 0 < r := by unfold r; positivity
  have hc : Continuous (centered (m:=m) q r) := by
    unfold centered H dot Y omitExp
    fun_prop
  let : Nonempty (Fin m) := ⟨⟨0,hm0⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ x univ_nonempty
  have ht := max_test hm0 _ hc (centered_max hm q hl hr) x (x i) (fun l => hi l (mem_univ _))
  rw [centered_flat hm q hr, centered, neg_mul, exp_neg, inv_mul_eq_div] at ht
  have hv := (le_div_iff₀ (exp_pos _)).mp ht
  have hmass : mass m (q+1) * probZero (q+1) m = mass m q / r := by
    have he : probZero (q+1) m = ((m:ℝ)-1)/(q+m:ℝ) := by
      unfold probZero
      push_cast
      ring_nf
    rw [he]
    have hp : 0 < (q+m:ℝ) := by positivity
    unfold r
    field_simp
    linarith only [recurrence hm0 q]
  rw [← hmass] at hv
  apply le_of_mul_le_mul_left _ (mass_pos hm0 (q+1))
  rw [mul_sub (mass m (q+1)), mul_div_cancel₀ _ (mass_pos hm0 (q+1)).ne']
  unfold geometric
  rw [Nat.cast_succ]
  change mass m (q+1) * (probZero (q+1) m * (Y r x - _)) ≤ _
  linarith only [hv]

/-- The coefficient for the difference between the trace average with
one omitted factor and the fully balanced trace. -/
def factor (n m : ℕ) : ℝ := m * probZero n m

theorem scalar_sharp {n : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hl : n ≤ m)
    (x : Fin m → ℝ) :
    factor n m * (Y ((n:ℝ)/(m-1:ℝ)) x / m - geometric n x) ≤
      H n x / mass m n - geometric n x := by
  have h := scalar_cycle hn hm hl x
  have hmp : (m:ℝ) ≠ 0 := by positivity
  convert h using 1
  unfold factor
  field_simp

#check scalar_sharp
#print axioms scalar_sharp
end
end SharpBMV
