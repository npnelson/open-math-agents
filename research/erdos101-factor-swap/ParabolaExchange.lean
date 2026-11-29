import Certificates
import ParabolaLines
import Mathlib.Data.Finset.NatDivisors

namespace FactorSwap

def divisorEval (k : ℕ) (f : Weight) (u v : ℕ) :=
  ∑ a ∈ k.divisors, f (u*a) (v*(k/a))

theorem divisorEval_mul {m k : ℕ} (cop : m.Coprime k) (f : Weight) (u v : ℕ) :
    divisorEval (m*k) f u v = divisorEval m (divisorEval k f) u v := by
  unfold divisorEval
  rw [cop.divisors_mul,Finset.sum_map]
  change (∑ z ∈ (m.divisors ×ˢ k.divisors).attach,
    (fun ab : Point => f (u*(ab.1*ab.2)) (v*(m*k/(ab.1*ab.2)))) z.val) = _
  rw [Finset.sum_attach _ (fun ab : Point => f (u*(ab.1*ab.2)) (v*(m*k/(ab.1*ab.2)))),
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hd : m*k/(a*b) = (m/a)*(k/b) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb))
    calc
      m*k = (m/a*a)*(k/b*b) := by
        rw [Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1,Nat.div_mul_cancel (Nat.mem_divisors.mp hb).1]
      _ = _ := by ring
  simp [Nat.mul_assoc,hd]

theorem divisorEval_pow {p : ℕ} (hp : p.Prime) (a : ℕ) (f : Weight) (u v : ℕ) :
    divisorEval (p^a) f u v = strip p (a+1) f u v := by
  rw [divisorEval,Nat.sum_divisors_prime_pow hp,strip_eq]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤a := by simpa using hi
  simp [Nat.pow_div hi' hp.pos]

private theorem standard (a b : ℕ) (f : Weight) :
    divisorEval (2^a*3^b) f = eval (grid (a+1) (b+1)) f := by
  funext u v
  have cop : (2^a).Coprime (3^b) := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
  rw [divisorEval_mul cop,grid,eval_cross,divisorEval_pow (by decide : Nat.Prime 2)]
  have h3 : divisorEval (3^b) f = strip 3 (b+1) f := by
    funext x y
    exact divisorEval_pow (by decide) b f x y
  rw [h3]

private theorem swapped (a b : ℕ) (f : Weight) :
    divisorEval (2^a*3^b*11) f = eval (replacement (a+3) (b+2)) f := by
  have cop : (2^a*3^b).Coprime 11 :=
    ((by decide : Nat.Coprime 2 11).pow_left a).mul_left ((by decide : Nat.Coprime 3 11).pow_left b)
  have h11 : divisorEval 11 f = eval [(1,11),(11,1)] f := by
    funext u v
    have ds : Nat.divisors 11 = {1,11} := by decide
    simp [divisorEval,ds,eval]
  funext u v
  rw [divisorEval_mul cop,h11,standard,replacement,eval_cross]
  simp

private def lineWeight (n : ℕ) : Weight := fun a b => n-(a+b)

private theorem ordered_exchange (i j m n : ℕ) (hm : m.Coprime 66) :
    divisorEval (m*(2^(i+5)*3^(j+3))) (lineWeight n) 1 1 ≤
      divisorEval (m*(2^(i+3)*3^(j+2)*11)) (lineWeight n) 1 1 := by
  have cm (a b : ℕ) : m.Coprime (2^a*3^b) :=
    ((hm.coprime_dvd_right (by decide : 2 ∣ 66)).pow_right a).mul_right
    ((hm.coprime_dvd_right (by decide : 3 ∣ 66)).pow_right b)
  rw [divisorEval_mul (cm _ _),divisorEval_mul ((cm _ _).mul_right
    (hm.coprime_dvd_right (by decide : 11 ∣ 66))),standard,swapped]
  apply Finset.sum_le_sum
  intro x hx
  exact uniform_grid (i+6) (j+4) (by omega) (by omega) _ _ n

def strictWeight (n : ℕ) : Weight := fun a b => if a<b then n-(a+b) else 0

private theorem forward (k n : ℕ) :
    (ParabolaLines.fourLines n k).card = divisorEval k (strictWeight n) 1 1 := by
  rw [ParabolaLines.exact_count,ParabolaLines.factors,Finset.sum_filter]
  simpa [divisorEval,strictWeight] using (Nat.sum_divisorsAntidiagonal (n:=k) (strictWeight n))

theorem backward (k n : ℕ) :
    (ParabolaLines.fourLines n k).card = divisorEval k (fun a b => strictWeight n b a) 1 1 := by
  rw [ParabolaLines.exact_count,ParabolaLines.factors,Finset.sum_filter]
  simpa [divisorEval,strictWeight] using (Nat.sum_divisorsAntidiagonal' (n:=k) (strictWeight n))

private theorem two_sides (k n : ℕ) :
    2*(ParabolaLines.fourLines n k).card =
      ∑ x ∈ k.divisors, (strictWeight n x (k/x) + strictWeight n (k/x) x) := by
  rw [two_mul,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (by simpa [divisorEval] using forward k n)
    (by simpa [divisorEval] using backward k n)

private theorem strict_le (k n : ℕ) :
    2*(ParabolaLines.fourLines n k).card ≤ divisorEval k (lineWeight n) 1 1 := by
  rw [two_sides,divisorEval]
  apply Finset.sum_le_sum
  intro x hx
  simp only [strictWeight,lineWeight,one_mul]
  split_ifs <;> omega

private theorem strict_eq (k n : ℕ) (ns : ∀ a : ℕ, a*a ≠ k) :
    2*(ParabolaLines.fourLines n k).card = divisorEval k (lineWeight n) 1 1 := by
  rw [two_sides,divisorEval]
  apply Finset.sum_congr rfl
  intro x hx
  have ne : x≠k/x := by
    intro he
    have prod := Nat.div_mul_cancel (Nat.mem_divisors.mp hx).1
    rw [←he] at prod
    exact ns x prod
  simp only [strictWeight,lineWeight,one_mul]
  split_ifs <;> omega

/-- The 11-for-12 exchange on the actual four-point lines on the two parabolas. -/
theorem geometric_exchange (i j m n : ℕ) (hm : m.Coprime 66) :
    (ParabolaLines.fourLines n (m*(2^(i+5)*3^(j+3)))).card ≤
    (ParabolaLines.fourLines n (m*(2^(i+3)*3^(j+2)*11))).card := by
  let c := m*(2^(i+3)*3^(j+2))
  have hc : Nat.Coprime 11 c := (hm.coprime_dvd_right (by decide : 11∣66)).symm.mul_right
    (((by decide : Nat.Coprime 11 2).pow_right _).mul_right ((by decide : Nat.Coprime 11 3).pow_right _))
  have ns (a : ℕ) : a*a ≠ m*(2^(i+3)*3^(j+2)*11) := by
    intro he
    have ee : a*a = 11*c := by simpa [c,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he
    have prime : Nat.Prime 11 := by decide
    have hd : 11 ∣ a*a := ⟨c,ee⟩
    have ha : 11∣a := (prime.dvd_mul.mp hd).elim id id
    obtain ⟨b,hb⟩ := ha
    have key : 11*(b*a) = 11*c := by rw [←ee,←Nat.mul_assoc,←hb]
    have eq := Nat.mul_left_cancel (by decide : 0<11) key
    exact (prime.coprime_iff_not_dvd.mp hc) (eq ▸ dvd_mul_of_dvd_right (show 11∣a from ⟨b,hb⟩) b)
  have chain := (strict_le _ n).trans (ordered_exchange i j m n hm)
  rw [←strict_eq _ n ns] at chain
  omega

/-- A directly testable exclusion for the least maximizer, including all ties. -/
theorem smaller_dominating_shift (k : ℕ) (div : 864∣k) (missing : ¬11∣k) :
    k/12*11 < k ∧ ∀ n, (ParabolaLines.fourLines n k).card ≤
      (ParabolaLines.fourLines n (k/12*11)).card := by
  obtain ⟨l,hl⟩ := div
  have ln : l≠0 := by intro z; simp [z] at hl; simp [hl] at missing
  obtain ⟨i,t,ht,elt⟩ := Nat.exists_eq_pow_mul_and_not_dvd ln 2 (by decide)
  have tn : t≠0 := by intro z; simp [z] at elt; exact ln elt
  obtain ⟨j,m,hm,et⟩ := Nat.exists_eq_pow_mul_and_not_dvd tn 3 (by decide)
  have mt : m∣t := ⟨3^j,by rw [et,Nat.mul_comm]⟩
  have mk : m∣k := mt.trans ((show t∣l from ⟨2^i,by rw [elt,Nat.mul_comm]⟩).trans
    (show l∣k from ⟨864,by rw [hl,Nat.mul_comm]⟩))
  have c2 := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (fun hd => ht (hd.trans mt))
  have c3 := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm
  have c11 := (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr (fun hd => missing (hd.trans mk))
  have cm : m.Coprime 66 := (c2.symm.mul_right c3.symm).mul_right c11.symm
  have quot : k/12=72*l := Nat.div_eq_of_eq_mul_right (by decide) (by rw [hl]; ring)
  constructor
  · rw [quot,hl]
    omega
  · intro n
    have eqk : k=m*(2^(i+5)*3^(j+3)) := by rw [hl,elt,et]; simp only [pow_add]; ring
    have eqr : k/12*11=m*(2^(i+3)*3^(j+2)*11) := by rw [quot,elt,et]; simp only [pow_add]; ring
    rw [eqr,eqk]
    exact geometric_exchange i j m n cm

end FactorSwap
