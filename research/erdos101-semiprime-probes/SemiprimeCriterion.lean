import PrimeBands
import ProbeGeometry

namespace SemiprimeProbes

open Filter FactorSwap

private def errorWeight (k : ℕ) := ∑ a ∈ k.divisors, (2*a+4*(k/a))

private theorem perturb {p q s u v l : ℕ} (lo₁ : s*u ≤ p) (lo₂ : s*v ≤ q)
    (hi₁ : p ≤ s*u+2*l) (hi₂ : q ≤ s*v+4*l) (k n : ℕ) :
    W k p q (s*n) ≤ s*W k u v n ∧
      s*W k u v n ≤ W k p q (s*n) + l*errorWeight k := by
  simp only [W,divisorEval,errorWeight,Finset.mul_sum,←Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro a ha <;> rw [Nat.mul_sub]
  · have h := Nat.add_le_add (Nat.mul_le_mul_right a lo₁) (Nat.mul_le_mul_right (k/a) lo₂)
    simp only [mul_add,←mul_assoc]
    exact Nat.sub_le_sub_left h _
  · have h := Nat.add_le_add (Nat.mul_le_mul_right a hi₁) (Nat.mul_le_mul_right (k/a) hi₂)
    simp only [mul_add,add_mul,←mul_assoc] at *
    rw [Nat.mul_comm l 2,Nat.mul_comm l 4]
    omega

def Uniform (h k : ℕ) := ∀ m n, m.Coprime h → m.Coprime k → T (m*k) n ≤ T (m*h) n
def Base (h k : ℕ) := ∀ n, T k n ≤ T h n
def Directional (h k : ℕ) := ∀ u v n, W k u v n ≤ W h u v n
def Probes (h k B : ℕ) := ∀ p q, p.Prime → q.Prime → p ≠ q → B<p → B<q →
  (p*q).Coprime h → (p*q).Coprime k → ∀ n, T (p*q*k) n ≤ T (p*q*h) n

/-- A deficit of one in an integer direction produces arbitrarily large semiprime reversals. -/
theorem amplifies {h k u v n : ℕ} (hh : 0<h) (hk : 0<k) (bad : W h u v n < W k u v n)
    (B : ℕ) : ∃ p q z, p.Prime ∧ q.Prime ∧ p ≠ q ∧ B<p ∧ B<q ∧
      (p*q).Coprime h ∧ (p*q).Coprime k ∧ T (p*q*h) z + B < T (p*q*k) z := by
  let R := errorWeight k + 5
  have hR : 5≤R := by dsimp [R]; omega
  have P := prime_band (a:=R*u+1) (b:=R*u+2) (by omega) (by omega)
  have Q := prime_band (a:=R*v+3) (b:=R*v+4) (by omega) (by omega)
  obtain ⟨l,⟨⟨p,hp,p₁,p₂⟩,⟨q,hq,q₁,q₂⟩⟩,hl⟩ :=
    ((P.and Q).and (eventually_gt_atTop (B+h+k+R*n))).exists
  have lpos : 0<l := by omega
  have lp : l<p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) p₁
  have lq : l<q := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) q₁
  have ne : p ≠ q := by
    rcases le_or_gt u v with huv|hvu
    · have gap : R*u+2 ≤ R*v+3 := by have := Nat.mul_le_mul_left R huv; omega
      exact (lt_of_le_of_lt (p₂.trans (Nat.mul_le_mul_right l gap)) q₁).ne
    · have gap : R*v+4 ≤ R*u+1 := by
        have g := Nat.mul_le_mul_left R (show v+1≤u by omega)
        rw [Nat.mul_add,Nat.mul_one] at g
        omega
      exact (lt_of_le_of_lt (q₂.trans (Nat.mul_le_mul_right l gap)) p₁).ne'
  have cop {x : ℕ} (hx : 0<x) (small : x<l) : (p*q).Coprime x := by
    exact (hp.coprime_iff_not_dvd.mpr (fun dv => (by omega : ¬p≤x) (Nat.le_of_dvd hx dv))).mul_left
      (hq.coprime_iff_not_dvd.mpr (fun dv => (by omega : ¬q≤x) (Nat.le_of_dvd hx dv)))
  have ch := cop hh (by omega)
  have ck := cop hk (by omega)
  have size : R*l*n ≤ p*q := by
    rw [Nat.mul_right_comm R l n]
    exact Nat.mul_le_mul (by omega) lq.le
  refine ⟨p,q,R*l*n,hp,hq,ne,by omega,by omega,ch,ck,?_⟩
  rw [semiprime_slice hp hq ne ch size,semiprime_slice hp hq ne ck size]
  simp only [add_mul,one_mul,Nat.mul_right_comm R _ l] at p₁ p₂ q₁ q₂
  have bounds := fun i => perturb (s:=R*l) (u:=u) (v:=v) (l:=l) (p:=p) (q:=q)
    (by omega) (by omega) p₂ q₂ i n
  have top := (bounds h).1
  have bottom := (bounds k).2
  have strict := Nat.mul_le_mul_left (R*l) (show W h u v n+1≤W k u v n by omega)
  have err : l*errorWeight k + B < R*l := by
    dsimp [R]
    rw [add_mul,Nat.mul_comm (errorWeight k) l]
    omega
  rw [mul_add,mul_one] at strict
  omega

private theorem detects {h k u v n : ℕ} (hh : 0<h) (hk : 0<k) (bad : W h u v n < W k u v n)
    (B : ℕ) : ∃ p q z, p.Prime ∧ q.Prime ∧ p ≠ q ∧ B<p ∧ B<q ∧
      (p*q).Coprime h ∧ (p*q).Coprime k ∧ T (p*q*h) z < T (p*q*k) z := by
  obtain ⟨p,q,z,hp,hq,ne,lp,lq,ch,ck,lt⟩ := amplifies hh hk bad B
  exact ⟨p,q,z,hp,hq,ne,lp,lq,ch,ck,by omega⟩

theorem uniform_iff_probes {h k : ℕ} (hh : 0<h) (hk : 0<k) (B : ℕ) :
    Uniform h k ↔ Base h k ∧ Probes h k B := by
  constructor
  · intro all
    refine ⟨fun n => ?_, fun p q _ _ _ _ _ ch ck n => all _ n ch ck⟩
    simpa using all 1 n (by simp) (by simp)
  · rintro ⟨base,probes⟩ m n cmh cmk
    apply lift cmh cmk base _ n
    intro a ha he z
    by_contra! bad
    obtain ⟨p,q,t,hp,hq,ne,lp,lq,ch,ck,rev⟩ := detects hh hk bad B
    exact (not_le_of_gt rev) (probes p q hp hq ne lp lq ch ck t)

theorem uniform_iff_directional {h k : ℕ} (hh : 0<h) (hk : 0<k) :
    Uniform h k ↔ Base h k ∧ Directional h k := by
  constructor
  · intro all
    refine ⟨((uniform_iff_probes hh hk 0).mp all).1, ?_⟩
    intro u v n
    by_contra! bad
    obtain ⟨p,q,t,_,_,_,_,_,ch,ck,rev⟩ := detects hh hk bad 0
    exact (not_le_of_gt rev) (all (p*q) t ch ck)
  · rintro ⟨base,dirs⟩ m n cmh cmk
    exact lift cmh cmk base (fun a _ _ z => dirs a (m/a) z) n

end SemiprimeProbes
