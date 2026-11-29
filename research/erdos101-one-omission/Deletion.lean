import OneOmission

namespace PrimeEnvelope
open Finset

/-- A single missing integer is a prime power in the top half. The cofactor is
exactly the full LCM divided by its prime base. -/
theorem single_deletion {B h e : ℕ} (hh : 0<h) (div : h∣L B) (he : e∈Icc 1 B)
    (absent : ¬e∣h) (rest : ∀ d∈Icc 1 B, d≠e → d∣h) :
    B<2*e ∧ ∃ q k : ℕ, q.Prime ∧ 0<k ∧ e=q^k ∧ L B=h*q := by
  obtain ⟨one,top⟩ := mem_Icc.mp he
  have large : B<2*e := by
    by_contra! small
    have yes := rest (2*e) (mem_Icc.mpr ⟨by omega,small⟩) (by omega)
    exact absent ((dvd_mul_left e 2).trans yes)
  have en : 2≤e := by
    by_contra! fail
    have eq1 : e=1 := by omega
    exact absent (eq1 ▸ one_dvd _)
  obtain ⟨j,rfl⟩ : ∃ j,e=j+1 := ⟨e-1,by omega⟩
  have old : L j∣h := lcm_dvd.mpr fun d hd => rest d (by simp at hd ⊢; omega) (by simp at hd; omega)
  have changeL : L j≠L (j+1) := fun eq => absent ((member_dvd (b:=j+1) (by simp) : j+1∣L (j+1)).trans (eq ▸ old))
  obtain ⟨q,k,hq,hk,power⟩ := (isPrimePow_nat_iff _).mp ((change_iff_prime_power (by omega)).mp changeL)
  obtain ⟨a,rfl⟩ : ∃ a,k=a+1 := ⟨k-1,by omega⟩
  have qpos := pow_pos hq.pos a
  have less : q^a<j+1 := by
    rw [←power,pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt qpos
  have qold := rest (q^a) (mem_Icc.mpr ⟨qpos,by omega⟩) (by omega)
  have full : L B ∣ h*q := lcm_dvd.mpr fun d hd => by
    by_cases eq : d=j+1
    · rw [eq,←power,pow_succ]
      exact Nat.mul_dvd_mul_right qold q
    · exact (rest d hd eq).trans (dvd_mul_right h q)
  obtain ⟨r,hr⟩ := div
  have rd : r∣q := by
    rw [hr] at full
    exact Nat.dvd_of_mul_dvd_mul_left hh full
  have notone : r≠1 := by
    rintro rfl
    simp only [Nat.mul_one] at hr
    exact absent (hr ▸ member_dvd he)
  have rq := (Nat.dvd_prime hq).mp rd
  exact ⟨large,q,a+1,hq,by omega,power.symm,by simpa [rq.resolve_left notone] using hr⟩

/-- Exact finite list of possible winners at every offset following the first failure. -/
theorem deletion_candidates {p h s : ℕ} (hp : p.Prime) (hs : s≤p)
    (win : Wins p (p*(firstMiss p+1)+s) h) :
    h=L (firstMiss p-1) ∨ h=L (firstMiss p+1) ∨
      ∃ q k : ℕ, q.Prime ∧ 0<k ∧ q^k≤firstMiss p+1 ∧ firstMiss p+1<2*q^k ∧
        L (firstMiss p+1)=h*q ∧ ¬q^k∣h ∧
        ∀ d ∈ Icc 1 (firstMiss p+1), d≠q^k → 0<term p h (p*(firstMiss p+1)+s) d := by
  let B := firstMiss p+1
  let N := p*B+s
  rcases one_omission hp s hs h win with old|⟨div,few⟩
  · exact Or.inl old
  right
  by_cases eq : h=L B
  · exact Or.inl eq
  have missing : ¬L B∣h := fun dvd => eq (Nat.dvd_antisymm div dvd)
  rw [lcm_dvd] at missing
  push Not at missing
  obtain ⟨e,he,absent⟩ := missing
  have he0 : e∈inactive p h N B := mem_filter.mpr ⟨he,by simp [term,absent]⟩
  have pos (d : ℕ) (hd : d∈Icc 1 B) (ne : d≠e) : 0<term p h N d := by
    by_contra! bad
    have hd0 : d∈inactive p h N B := mem_filter.mpr ⟨hd,Nat.eq_zero_of_le_zero bad⟩
    exact ne (Finset.card_le_one.mp few d hd0 e he0)
  have rest (d : ℕ) (hd : d∈Icc 1 B) (ne : d≠e) : d∣h := by
    by_contra no
    simpa [term,no] using pos d hd ne
  obtain ⟨half,q,k,hq,hk,rfl,prod⟩ := single_deletion win.1 div he absent rest
  exact Or.inr ⟨q,k,hq,hk,(mem_Icc.mp he).2,half,prod,absent,pos⟩

end PrimeEnvelope
