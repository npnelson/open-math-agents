import CyclicLowerBound
import FormalConjectures.Arxiv.«2607.08366».MinModulus

/-! Six translates forced by the three labels a, a+d, a+3d.
The anchored squarefree uniqueness lemmas used here are due to Javi Soto. -/
namespace FonollosaResearch
open Finset
open private OMA.CyclicSurplus.bit OMA.CyclicSurplus.bit_size OMA.CyclicSurplus.bit_sum
  OMA.CyclicSurplus.squarefree OMA.CyclicSurplus.masks_injective from CyclicSurplus

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

private abbrev subsetValue (f : ι → G) (B : Finset ι) := ∑ x ∈ B, f x

private lemma too_many_copies (f : ι → G) (hv : OMA.WeightedModulus.Valid 1 (fun _ => 1) f)
    (B T : Finset ι) (x : ι) (hx : x ∉ T) (m : ℕ) (hm : 0 < m)
    (len : B.card + m ≤ T.card + 1)
    (mass : subsetValue f B + m • f x = subsetValue f T) : False := by
  classical
  let c j := OMA.CyclicSurplus.bit B j + m * OMA.CyclicSurplus.bit {x} j
  have same := OMA.CyclicSurplus.squarefree f hv T c
    (by simpa [c, sum_add_distrib, ← mul_sum, OMA.CyclicSurplus.bit_size] using len)
    (by simpa only [c, add_nsmul, sum_add_distrib, ← smul_smul, ← smul_sum,
      OMA.CyclicSurplus.bit_sum, sum_singleton] using mass)
  have atX := congrFun same x
  simp [c, OMA.CyclicSurplus.bit, hx] at atX
  omega

/-- At the end pivot of 0,d,3d, every return with combined length at most
five adds the 3d label and has lengths (3,2). -/
theorem triple_short_hit (f : ι → G) (hv : OMA.WeightedModulus.Valid 1 (fun _ => 1) f)
    {i j : ι} (ne : i ≠ j) (three : f j = 3 • f i) (B T : Finset ι)
    (bi : i ∉ B) (ti : i ∉ T) {l : ℕ} (lo : 2 ≤ l)
    (other : T.card+2 ≤ l+B.card) (short : 2*l+B.card ≤ T.card+5)
    (move : subsetValue f T = subsetValue f B + l • f i) :
    l=3 ∧ j ∉ B ∧ T=insert j B := by
  classical
  let c (x : ι) := OMA.CyclicSurplus.bit B x + OMA.CyclicSurplus.bit {j} x
  have len : (∑ x, c x) = B.card+1 := by simp [c,sum_add_distrib,OMA.CyclicSurplus.bit_size]
  have sum : (∑ x, c x • f x) = subsetValue f B + f j := by
    simp only [c,add_nsmul,sum_add_distrib,OMA.CyclicSurplus.bit_sum,sum_singleton,subsetValue]
  rcases (show l=2 ∨ l=3 by omega) with rfl|rfl
  · exfalso
    have same := OMA.CyclicSurplus.squarefree f hv (insert i T) c
      (by rw [len,card_insert_of_notMem ti]; omega) (by
        rw [sum,sum_insert ti,three]; change _ = f i + subsetValue f T
        rw [move]; abel)
    simpa [c, OMA.CyclicSurplus.bit, bi, ne] using congrFun same i
  · have same := OMA.CyclicSurplus.squarefree f hv T c (by omega) (by rw [sum,three]; exact move.symm)
    have absent : j ∉ B := by
      intro hj
      have atJ := congrFun same j
      by_cases jt : j ∈ T <;> simp [c,OMA.CyclicSurplus.bit,hj,jt] at atJ
    refine ⟨rfl,absent,OMA.CyclicSurplus.masks_injective f hv ?_⟩
    change subsetValue f T = ∑ x ∈ insert j B, f x
    rw [sum_insert absent,three,move]; exact add_comm ..

/-- Every outside mask omitting the third label really does first return at
three, independently of the other labels. -/
theorem triple_first_hit (f : ι → G) (hv : OMA.WeightedModulus.Valid 1 (fun _ => 1) f)
    {i j : ι} (ne : i ≠ j) (three : f j = 3 • f i) (B : Finset ι)
    (bi : i ∉ B) (bj : j ∉ B) :
    subsetValue f (insert j B) = subsetValue f B + 3 • f i ∧
    ∀ (T : Finset ι), i ∉ T → ∀ k : ℕ, 0<k → k<3 →
      subsetValue f T ≠ subsetValue f B + k • f i := by
  classical
  have third : subsetValue f (insert j B) = subsetValue f B + 3 • f i := by
    change (∑ x ∈ insert j B, f x) = _
    rw [sum_insert bj,three]; exact add_comm ..
  refine ⟨third,?_⟩
  intro T ti k kp small hit
  have inj := OMA.CyclicSurplus.masks_injective f hv
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · have eq : T=insert i B := inj (by
      change subsetValue f T = ∑ x ∈ insert i B, f x
      rw [sum_insert bi,hit,one_smul]; exact add_comm ..)
    exact ti (eq ▸ mem_insert_self i B)
  · have eq : insert i T=insert j B := inj (by
      change (∑ x ∈ insert i T, f x) = subsetValue f (insert j B)
      rw [sum_insert ti,third]; change f i + subsetValue f T = _
      rw [hit]; abel)
    exact (show i ∉ insert j B by simp [bi,ne]) (eq ▸ mem_insert_self i T)

/-- With the middle label as pivot the other two become -d and 2d.
No two sums of outside masks can differ by one through five steps. -/
theorem triple_separation (f : ι → G) (hv : OMA.WeightedModulus.Valid 1 (fun _ => 1) f)
    {i j : ι} (ne : i ≠ j) {d : G} (hi : f i = -d) (hj : f j = 2 • d)
    (B T : Finset ι) (bi : i ∉ B) (bj : j ∉ B) (ti : i ∉ T) (tj : j ∉ T)
    {k : ℕ} (lo : 0 < k) (up : k ≤ 5) :
    subsetValue f B + k • d ≠ subsetValue f T := by
  classical
  intro hit
  have inj := OMA.CyclicSurplus.masks_injective f hv
  interval_cases k
  · have eq : B = insert i T := inj (by
      change subsetValue f B = ∑ x ∈ insert i T, f x
      rw [sum_insert ti, hi]
      simp only [one_smul] at hit
      change _ = -d + subsetValue f T
      rw [← hit]; abel)
    exact bi (eq ▸ mem_insert_self i T)
  · have eq : insert j B = T := inj (by
      change (∑ x ∈ insert j B, f x) = subsetValue f T
      rw [sum_insert bj, hj]; change 2 • d + subsetValue f B = _
      simpa [add_comm] using hit)
    exact tj (eq ▸ mem_insert_self j B)
  · have eq : insert j B = insert i T := inj (by
      change (∑ x ∈ insert j B, f x) = ∑ x ∈ insert i T, f x
      rw [sum_insert bj, sum_insert ti, hi, hj]
      change 2 • d + subsetValue f B = -d + subsetValue f T
      rw [← hit]; abel)
    exact (show j ∉ insert i T by simp [ne.symm, tj]) (eq ▸ mem_insert_self j B)
  · by_cases h : B.card + 2 ≤ T.card + 1
    · exact too_many_copies f hv B T j tj 2 (by decide) h (by rw [hj, ← hit]; abel)
    · apply too_many_copies f hv T (insert j B) i (by simp [ne,bi]) 2 (by decide)
      · rw [card_insert_of_notMem bj]; omega
      · rw [hi]; change subsetValue f T + 2 • (-d) = ∑ x ∈ insert j B, f x
        rw [sum_insert bj, hj, ← hit]; change _ = 2 • d + subsetValue f B; abel
  · by_cases h : B.card ≤ T.card
    · apply too_many_copies f hv B (insert i T) j (by simp [ne.symm,tj]) 2 (by decide)
      · rw [card_insert_of_notMem ti]; omega
      · rw [hj]; change _ = ∑ x ∈ insert i T, f x
        rw [sum_insert ti, hi]; change _ = -d + subsetValue f T
        rw [← hit]; abel
    · apply too_many_copies f hv T (insert j B) i (by simp [ne,bi]) 3 (by decide)
      · rw [card_insert_of_notMem bj]; omega
      · rw [hi]; change _ = ∑ x ∈ insert j B, f x
        rw [sum_insert bj, hj, ← hit]; change _ = 2 • d + subsetValue f B; abel

/-- Six disjoint translates for every valid set containing three distinct
labels in the pattern a, a+d, a+3d. -/
theorem triple_modulus {N : ℕ} (hN : 0 < N) (A : Finset (ZMod N))
    (hv : Arxiv.«2607.08366».IsValidMod A) {a b c : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (cb : c ≠ b) (ac : a ≠ c)
    (rel : c-b = 2 • (b-a)) : 6 * 2^(A.card-3) ≤ N := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let R := A.erase b
  let f (x : R) := x.val-b
  let i : R := ⟨a,mem_erase.mpr ⟨ab,ha⟩⟩
  let j : R := ⟨c,mem_erase.mpr ⟨cb,hc⟩⟩
  have ne : i ≠ j := fun same => ac (congrArg Subtype.val same)
  have valid := OMA.CyclicSurplus.normalize_residues A b hb hv
  let E := ((univ : Finset R).erase i).erase j
  let Q := E.powerset
  have outside (B : Q) : i ∉ B.val ∧ j ∉ B.val := by
    have sub := mem_powerset.mp B.property
    exact ⟨fun h => (notMem_erase i univ) (mem_erase.mp (sub h)).2,
      fun h => (notMem_erase j _) (sub h)⟩
  let code (p : Fin 6 × Q) := subsetValue f p.2.val + p.1.val • (b-a)
  have ordered (u v : Fin 6) (B T : Q) (lt : u.val < v.val)
      (hit : code (u,B) = code (v,T)) : False := by
    apply triple_separation f valid ne (d:=b-a) (by dsimp [f,i]; abel) rel
      T.val B.val (outside T).1 (outside T).2 (outside B).1 (outside B).2
      (k:=v.val-u.val) (by omega) (by have := v.isLt; omega)
    apply add_right_cancel (b:=u.val • (b-a))
    rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel lt.le]
    exact hit.symm
  have injective : Function.Injective code := by
    rintro ⟨u,B⟩ ⟨v,T⟩ hit
    rcases lt_trichotomy u.val v.val with lt|eq|gt
    · exact (ordered u v B T lt hit).elim
    · obtain rfl : u=v := Fin.ext eq
      have same : B.val=T.val := OMA.CyclicSurplus.masks_injective f valid
        (add_right_cancel (show subsetValue f B.val + u.val • (b-a) =
          subsetValue f T.val + u.val • (b-a) from hit))
      exact Prod.ext rfl (Subtype.ext same)
    · exact (ordered v u T B gt hit.symm).elim
  have bound := Fintype.card_le_of_injective code injective
  have cardE : E.card = A.card-3 := by
    simp only [E,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_coe,R,card_erase_of_mem hb]
    omega
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Q,card_powerset,cardE,
    ZMod.card] using bound

/-- With the middle label as pivot, no exterior mask of the successor pair
can return after two steps, even when a mask contains the predecessor. -/
theorem successor_no_two (f : ι → G) (hv : OMA.WeightedModulus.Valid 1 (fun _ => 1) f)
    {i j : ι} (ne : i ≠ j) {d : G} (hi : f i = -d) (hj : f j = 2 • d)
    (B T : Finset ι) (bj : j ∉ B) (tj : j ∉ T) :
    subsetValue f B + 2 • f j ≠ subsetValue f T := by
  classical
  intro hit
  have split (S : Finset ι) : subsetValue f S =
      subsetValue f (S.erase i) + (if i ∈ S then -d else 0) := by
    by_cases mem : i ∈ S
    · rw [if_pos mem, ← hi]
      exact (sum_erase_add S f mem).symm
    · simp [mem]
  let k : ℕ := (if i ∈ B then 3 else 4) + (if i ∈ T then 1 else 0)
  have bounds : 0 < k ∧ k ≤ 5 := by
    by_cases b : i ∈ B <;> by_cases t : i ∈ T <;> simp [k,b,t]
  apply triple_separation f hv ne hi hj (B.erase i) (T.erase i) (notMem_erase i B)
    (fun mem => bj (mem_of_mem_erase mem)) (notMem_erase i T)
    (fun mem => tj (mem_of_mem_erase mem)) bounds.1 bounds.2
  calc
    _ = (subsetValue f B + 2 • f j) - (if i ∈ T then -d else 0) := by
      rw [split B, hj]
      by_cases b : i ∈ B <;> by_cases t : i ∈ T <;> simp [k,b,t] <;> abel
    _ = _ := by rw [hit, split T]; abel

/-- The no-two-step obstruction for the original cyclic validity predicate.
The masks are indexed by labels other than the middle pivot b. -/
theorem triple_successor_no_two {N : ℕ} (hN : 0 < N) (A : Finset (ZMod N))
    (hv : Arxiv.«2607.08366».IsValidMod A) {a b c : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (cb : c ≠ b) (ac : a ≠ c)
    (rel : c-b = 2 • (b-a)) (B T : Finset (A.erase b))
    (bj : ∀ x ∈ B, x.val ≠ c) (tj : ∀ x ∈ T, x.val ≠ c) :
    (∑ x ∈ B, (x.val-b)) + 2 • (c-b) ≠ ∑ x ∈ T, (x.val-b) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let i : A.erase b := ⟨a,mem_erase.mpr ⟨ab,ha⟩⟩
  let j : A.erase b := ⟨c,mem_erase.mpr ⟨cb,hc⟩⟩
  have ne : i ≠ j := fun same => ac (congrArg Subtype.val same)
  exact successor_no_two (fun x : A.erase b => x.val-b)
    (OMA.CyclicSurplus.normalize_residues A b hb hv) ne (d:=b-a) (by dsimp [i]; abel)
    rel B T (fun h => bj j h rfl) (fun h => tj j h rfl)

/-- A nonextending marked path has at most three eighths short-return loss
at its successor pair. S can be the full exterior or any subcube. -/
theorem nonextending_successor_charge {N : ℕ} (hN : 0 < N) (A : Finset (ZMod N))
    (hv : Arxiv.«2607.08366».IsValidMod A) {a b c : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (cb : c ≠ b) (ac : a ≠ c)
    (rel : c-b = 2 • (b-a)) (missing : b + 3 • (c-b) ∉ A)
    (S : Finset (A.erase b)) (outside : ∀ x ∈ S, x.val ≠ c) :
    8 * shortReturnCharge (fun x : A.erase b => x.val-b) S (c-b) ≤ 3 * 2^S.card := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  apply charge_of_no_two _ (OMA.CyclicSurplus.normalize_residues A b hb hv) (c-b) S
  · intro x _ hit
    apply missing
    have eq : b + 3 • (c-b) = x.val := by rw [←hit]; abel
    rw [eq]
    exact mem_of_mem_erase x.property
  · intro B bs T ts
    exact triple_successor_no_two hN A hv ha hb hc ab cb ac rel B T
      (fun x hx => outside x (bs hx)) (fun x hx => outside x (ts hx))

end FonollosaResearch
