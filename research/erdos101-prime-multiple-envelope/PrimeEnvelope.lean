import Sharpness
import Mathlib.NumberTheory.Chebyshev

namespace PrimeEnvelope

open Finset
noncomputable abbrev T (p h n : ℕ) := (ParabolaLines.fourLines n (p*h)).card
abbrev L := Nat.lcmUpto

def term (p h n d : ℕ) := if d ∣ h then n-(p*d+h/d) else 0
def window (p h n b : ℕ) := ∑ d ∈ Icc 1 b, term p h n d
def cost (h b : ℕ) := ∑ d ∈ Icc 1 b, h/d
def ideal (p n b : ℕ) := ∑ d ∈ Icc 1 b, (n-p*d)

theorem lcm_dvd {b h : ℕ} : L b ∣ h ↔ ∀ d ∈ Icc 1 b, d ∣ h := by
  simp [Nat.lcmUpto,Finset.lcm_dvd_iff]

theorem member_dvd {b d : ℕ} (hd : d ∈ Icc 1 b) : d ∣ L b :=
  lcm_dvd.mp (dvd_refl _) d hd

theorem lcm_succ_dvd {b h : ℕ} : L (b+1) ∣ h ↔ L b ∣ h ∧ b+1 ∣ h := by
  rw [lcm_dvd,lcm_dvd]
  constructor
  · exact fun all => ⟨fun d hd => all d (by simp at hd ⊢; omega),all _ (by simp)⟩
  · rintro ⟨all,last⟩ d hd
    by_cases eq : d=b+1
    · simpa [eq] using last
    · exact all d (by simp at hd ⊢; omega)

private def ordered (p h d : ℕ) : ℕ × ℕ := (min (p*d) (h/d), max (p*d) (h/d))

/-- Choosing a factor divisible by p gives an upper bound even when both factors carry p. -/
theorem prime_upper {p h : ℕ} (hp : p.Prime) (hh : 0<h) (n : ℕ) :
    T p h n ≤ ∑ d ∈ h.divisors, (n-(p*d+h/d)) := by
  have subset : ParabolaLines.factors (p*h) ⊆ h.divisors.image (ordered p h) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨⟨eq,_⟩,lt⟩ : (a*b=p*h ∧ p*h≠0) ∧ a<b := by
      simpa [ParabolaLines.factors] using hab
    have factor (x y : ℕ) (prod : x*y=p*h) (dvd : p∣x) :
        ∃ d ∈ h.divisors, p*d=x ∧ h/d=y := by
      obtain ⟨d,rfl⟩ := dvd
      have hd : d*y=h := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [mul_assoc] using prod)
      have hdpos : 0<d := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hd; omega
      exact ⟨d,Nat.mem_divisors.mpr ⟨⟨y,hd.symm⟩,hh.ne'⟩,rfl,
        by rw [←hd,Nat.mul_div_cancel_left _ hdpos]⟩
    rcases hp.dvd_mul.mp (show p∣a*b by rw [eq]; exact dvd_mul_right _ _) with ha|hb
    · obtain ⟨d,hd,pa,db⟩ := factor a b eq ha
      exact mem_image.mpr ⟨d,hd,by simp [ordered,pa,db,min_eq_left lt.le,max_eq_right lt.le]⟩
    · obtain ⟨d,hd,pb,da⟩ := factor b a (by simpa [mul_comm a b] using eq) hb
      exact mem_image.mpr ⟨d,hd,by simp [ordered,pb,da,min_eq_right lt.le,max_eq_left lt.le]⟩
  let gain := fun z : ℕ × ℕ => n-(z.1+z.2)
  calc
    T p h n = ∑ z ∈ ParabolaLines.factors (p*h), gain z := ParabolaLines.exact_count _ _
    _ ≤ ∑ z ∈ h.divisors.image (ordered p h), gain z :=
      sum_le_sum_of_subset_of_nonneg subset (by intros; omega)
    _ ≤ ∑ d ∈ h.divisors, gain (ordered p h d) := sum_image_le_of_nonneg (by intros; omega)
    _ = _ := by simp [ordered,gain,min_add_max]

private theorem truncate {p h n b : ℕ} (hh : 0<h) (size : n≤p*(b+1)) :
    (∑ d ∈ h.divisors, (n-(p*d+h/d))) = window p h n b := by
  have cut : h.divisors.filter (·≤b) = (Icc 1 b).filter (·∣h) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun t => ⟨⟨Nat.pos_of_dvd_of_pos t.1.1 hh,t.2⟩,t.1.1⟩,fun t => ⟨⟨t.2,hh.ne'⟩,t.1.2⟩⟩
  unfold window term
  rw [←sum_filter,←cut,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs with hd
  · rfl
  · exact Nat.sub_eq_zero_of_le ((size.trans (Nat.mul_le_mul_left p (show b+1≤d by omega))).trans
      (Nat.le_add_right _ _))

theorem window_upper {p h n b : ℕ} (hp : p.Prime) (hh : 0<h) (size : n≤p*(b+1)) :
    T p h n ≤ window p h n b := (prime_upper hp hh n).trans_eq (truncate hh size)

theorem window_exact {p h n b : ℕ} (hp : p.Prime) (hh : 0<h) (small : h<p) (size : n≤p*(b+1)) :
    T p h n = window p h n b := (FactorSwap.prime_lift hh hp small n).trans (truncate hh size)

theorem window_succ (p h n b : ℕ) :
    window p h n (b+1) = window p h n b + term p h n (b+1) := by
  simp [window,Finset.sum_Icc_succ_top]

private theorem room {p h n b d : ℕ} (lower : p*(b+1)≤n) (hd : d≤b) (small : h≤p) :
    p*d+h/d ≤ n := by
  have left := Nat.mul_le_mul_left p hd
  have right := Nat.div_le_self h d
  rw [Nat.mul_add,Nat.mul_one] at lower
  omega

theorem old_value {p h n b : ℕ} (div : L b∣h) (lower : p*(b+1)≤n) (small : h≤p) :
    window p h n b + cost h b = ideal p n b := by
  rw [window,cost,ideal,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [term,if_pos (lcm_dvd.mp div d hd)]
  have fits : p*d+h/d≤n := room lower (mem_Icc.mp hd).2 small
  rw [←Nat.sub_sub]
  exact Nat.sub_add_cancel (by omega)

/-- Missing any old divisor costs at least one full prime spacing plus the band offset. -/
theorem missing {p h b s : ℕ} (miss : ¬ L b ∣ h) :
    window p h (p*(b+1)+s) b + (p+s) ≤ ideal p (p*(b+1)+s) b := by
  rw [lcm_dvd] at miss
  push Not at miss
  obtain ⟨e,he,absent⟩ := miss
  let n := p*(b+1)+s
  have bonus : (∑ d ∈ Icc 1 b, if d=e then p+s else 0) = p+s := by simp [he]
  change window p h n b + (p+s) ≤ ideal p n b
  rw [window,ideal,←bonus,←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  by_cases eq : d=e
  · subst d
    have := Nat.mul_le_mul_left p (mem_Icc.mp he).2
    simp [term,absent,n,Nat.mul_add]
    omega
  · simp only [if_neg eq,add_zero,term]
    split_ifs
    · exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _
    · exact Nat.zero_le _

/-- For a cofactor with all the old divisors, its least representative in the same class wins strictly. -/
theorem smaller_window {p r h n b : ℕ} (smaller : r<h) (one : 1≤b)
    (active : p+r<n) (support : ∀ d ∈ Icc 1 b, d∣h → d∣r) :
    window p h n b < window p r n b := by
  apply sum_lt_sum
  · intro d hd
    by_cases dv : d∣h
    · simp only [term,if_pos dv,if_pos (support d hd dv)]
      exact Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.div_le_div_right smaller.le) _) _
    · simp [term,dv]
  · exact ⟨1,by simp [one],by simp [term]; omega⟩

/-- When p does not divide h exactly one member of each unordered pair carries p. -/
theorem prime_coprime_exact {p h : ℕ} (hp : p.Prime) (hh : 0<h) (cop : p.Coprime h) (n : ℕ) :
    T p h n = ∑ d ∈ h.divisors, (n-(p*d+h/d)) := by
  apply le_antisymm (prime_upper hp hh n)
  have nd (d : ℕ) (hd : d ∈ h.divisors) : ¬p∣h/d :=
    fun bad => hp.coprime_iff_not_dvd.mp cop (bad.trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1))
  have pp (d : ℕ) : p∣p*d := dvd_mul_right _ _
  let read := fun z : ℕ × ℕ => if p∣z.1 then z.1/p else z.2/p
  have inverse (d : ℕ) (hd : d∈h.divisors) : read (ordered p h d) = d := by
    rcases le_total (p*d) (h/d) with lo|hi
    · simp [read,ordered,min_eq_left lo,max_eq_right lo,pp,Nat.mul_div_cancel_left _ hp.pos]
    · simp [read,ordered,min_eq_right hi,max_eq_left hi,nd d hd,Nat.mul_div_cancel_left _ hp.pos]
  have inject : Set.InjOn (ordered p h) (↑h.divisors) := fun d hd e he eq =>
    (inverse d hd).symm.trans ((congrArg read eq).trans (inverse e he))
  have maps : h.divisors.image (ordered p h) ⊆ ParabolaLines.factors (p*h) := by
    rintro _ hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    have ne : p*d ≠ h/d := fun eq => nd d hd (eq ▸ pp d)
    have prod : (p*d)*(h/d) = p*h := by rw [mul_assoc,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    rcases lt_or_gt_of_ne ne with lo|hi
    · simp [ParabolaLines.factors,ordered,min_eq_left lo.le,max_eq_right lo.le,
        lo,prod,hp.ne_zero,hh.ne']
    · simp [ParabolaLines.factors,ordered,min_eq_right hi.le,max_eq_left hi.le,
        hi,Nat.mul_comm (h/d) (p*d),prod,hp.ne_zero,hh.ne']
  let gain := fun z : ℕ × ℕ => n-(z.1+z.2)
  calc
    _ = ∑ d ∈ h.divisors, gain (ordered p h d) := by simp [gain,ordered,min_add_max]
    _ = ∑ z ∈ h.divisors.image (ordered p h), gain z := (sum_image inject).symm
    _ ≤ ∑ z ∈ ParabolaLines.factors (p*h), gain z := sum_le_sum_of_subset_of_nonneg maps (by intros; omega)
    _ = _ := (ParabolaLines.exact_count _ _).symm

/-- An exact reduction for small primes as well. Every positive-scoring cofactor outside
the divisors of the LCM is strictly beaten by its gcd with that LCM. -/
theorem gcd_improves {p b n h : ℕ} (hp : p.Prime) (short : b<p) (cap : n≤p*(b+1))
    (hh : 0<h) (outside : ¬h∣L b) (positive : 0<T p h n) :
    T p h n < T p (h.gcd (L b)) n := by
  let r := h.gcd (L b)
  have rpos : 0<r := Nat.gcd_pos_of_pos_left _ hh
  have rh : r∣h := Nat.gcd_dvd_left _ _
  have rl : r∣L b := Nat.gcd_dvd_right _ _
  have lt : r<h := lt_of_le_of_ne (Nat.le_of_dvd hh rh) (fun eq => outside (eq ▸ rl))
  have cop : p.Coprime r := hp.coprime_iff_not_dvd.mpr fun dv => by
    have mem := Nat.Prime.mem_primeFactors hp (dv.trans rl) (Nat.lcmUpto_ne_zero b)
    rw [Nat.primeFactors_lcmUpto] at mem
    exact short.not_ge (Nat.mem_primesLE.mp mem).1
  have exactR := (prime_coprime_exact hp rpos cop n).trans (truncate (b:=b) rpos cap)
  have upper := window_upper hp hh cap
  apply lt_of_le_of_lt upper
  rw [exactR,window,window]
  have support (d : ℕ) (hd : d∈Icc 1 b) (dv : d∣h) : d∣r := Nat.dvd_gcd dv (member_dvd hd)
  apply sum_lt_sum
  · intro d hd
    by_cases dv : d∣h
    · simp only [term,if_pos dv,if_pos (support d hd dv)]
      exact Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.div_le_div_right lt.le) _) _
    · simp [term,dv]
  · obtain ⟨d,hd,pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun d (_ : d∈Icc 1 b) =>
      Nat.zero_le (term p h n d))).mp (positive.trans_le upper)
    have dv : d∣h := by by_contra absent; simp [term,absent] at pos
    have dr := support d hd dv
    have less : r/d < h/d := by
      by_contra! ge
      have bad := Nat.mul_le_mul_right d ge
      rw [Nat.div_mul_cancel dv,Nat.div_mul_cancel dr] at bad
      omega
    refine ⟨d,hd,?_⟩
    simp only [term,if_pos dv,if_pos dr] at pos ⊢
    omega

end PrimeEnvelope
