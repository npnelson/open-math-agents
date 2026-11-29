import RadixMatchingGap
import RadixPathRecovery

/-! Finite certificates for the two alternatives of the crossing-density problem. -/

namespace Erdos142.RadixPaths.Uniform
open Finset Erdos142.RadixCrossing Erdos142.TernaryRigidity

private theorem translation_twice (n : ℕ) : 2*translation n = (5:ℤ)^n-1 := by
  induction n with
  | zero => simp [translation]
  | succ n ih =>
    simp only [translation,Fin.sum_univ_castSucc,radix,Fin.val_castSucc,Fin.val_last] at *
    rw [pow_succ]; linarith

/-- A prefix of a Cantor-series solution of X+Z-2Y=1/2-t is an allowed
free-boundary path. The scaled remainder of the three tails has absolute
value at most one since each centered tail lies in [-1/4,1/4]. -/
theorem cantor_prefix {n : ℕ} (t : Fin 2) (x y z : Word n 3) (tail : ℝ)
    (ht : |tail| ≤ 1)
    (eq : ((number x+number z-2*number y : ℤ):ℝ)+tail=(5:ℝ)^n*(1/2-(t.val:ℝ))) :
    ∃ e w, output 0 e w=x ∧ output 1 e w=y ∧ output 2 e w=z ∧ finish e w=t := by
  let a : ℤ := number x+number z-2*number y
  let q : ℤ := a+5^n*(t.val:ℤ)-translation n
  have tr : 2*(translation n : ℝ)=(5:ℝ)^n-1 := by exact_mod_cast translation_twice n
  have id : 2*(q:ℝ)=1-2*tail := by
    change (a:ℝ)+tail=_ at eq
    dsimp [q]; push_cast; linarith only [tr,eq]
  have hh := abs_le.mp ht
  have lo : (-1:ℤ) < q := by exact_mod_cast (show (-1:ℝ)<(q:ℝ) by linarith)
  have hi : q < (2:ℤ) := by exact_mod_cast (show (q:ℝ)<2 by linarith)
  obtain ⟨e,he⟩ : ∃ e : Fin 2,(e.val:ℤ)=q := by
    rcases (show q=0 ∨ q=1 by omega) with h|h
    · exact ⟨0,by simpa using h.symm⟩
    · exact ⟨1,by simpa using h.symm⟩
  have h : number x+number z-2*number y=translation n+e.val-5^n*(t.val:ℤ) := by
    rw [he]; dsimp [q,a]; ring
  obtain ⟨w,hx,hy,hz,hf⟩ := recover e x y z t.val h
  exact ⟨e,w,hx,hy,hz,Fin.ext (by exact_mod_cast hf)⟩

/-- A uniform fractional matching with two free boundaries gives a large
ordinary matching with the prescribed initial carry zero. -/
theorem pack (n : ℕ) (p : Fin 2 × Word n 6 → ℚ) (pos : ∀ a,0 ≤ p a)
    (uniform : ∀ (r : Fin 3) (x : Word n 3),
      (∑ a, if output r a.1 a.2=x then p a else 0)=1) :
    ∃ S : Finset (Word n 6), Good S ∧ 3^n ≤ 6*S.card := by
  classical
  obtain ⟨S,_,gs,touch⟩ := maximal_cover (univ : Finset (Word n 6))
  let C (r : Fin 3) := (S.image (output r 0)) ∪ (S.image (output r 1))
  have size (r) : (C r).card ≤ 2*S.card :=
    (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans_eq (by omega))
  have hit (a : Fin 2 × Word n 6) : ∃ r, output r a.1 a.2 ∈ C r := by
    obtain ⟨v,hv,r,h⟩ := touch a.2 (mem_univ _)
    obtain ⟨e,w⟩ := a; refine ⟨r,?_⟩; fin_cases e
    · exact mem_union_left _ (mem_image.mpr ⟨v,hv,h.symm⟩)
    · have eq := (mirror r 0 v).trans ((congrArg (fun f => Fin.rev ∘ f) h.symm).trans (mirror r 0 w).symm)
      exact mem_union_right _ (mem_image.mpr ⟨v,hv,eq⟩)
  have total : (∑ a,p a) = (3:ℚ)^n := by
    calc
      _ = ∑ a, ∑ x : Word n 3, if output 0 a.1 a.2=x then p a else 0 := by simp
      _ = _ := by rw [sum_comm]; simp [uniform,Word]
  have cost (r : Fin 3) : (∑ a, if output r a.1 a.2 ∈ C r then p a else 0) = ((C r).card:ℚ) := by
    calc
      _ = ∑ a, ∑ x ∈ C r, if output r a.1 a.2=x then p a else 0 := by simp
      _ = _ := by rw [sum_comm]; simp [uniform]
  have per (a) : p a ≤ ∑ r, if output r a.1 a.2 ∈ C r then p a else 0 := by
    obtain ⟨r,hr⟩ := hit a
    exact (if_pos hr : (if output r a.1 a.2 ∈ C r then p a else 0)=p a).ge.trans
      (single_le_sum (f := fun j => if output j a.1 a.2 ∈ C j then p a else 0)
        (fun j _ => by split <;> simp [pos]) (mem_univ r))
  refine ⟨S,gs,?_⟩
  have h := sum_le_sum (s := univ) (fun a _ => per a)
  rw [total,sum_comm] at h; simp only [cost,Fin.sum_univ_three] at h
  have bound : 3^n ≤ (C 0).card + (C 1).card + (C 2).card := by exact_mod_cast h
  have := size 0; have := size 1; have := size 2; omega

/-- Multiplicative vertex weights of mean below one, with product at least
one on every allowed block, yield exponentially small covers of concatenations. -/
theorem block_cover_on {r : ℕ} (allowed : Fin 2 → Word r 6 → Prop)
    (g : Fin 3 → Word r 3 → ℝ) (ρ : ℝ)
    (pos : ∀ j x, 0 ≤ g j x) (means : ∀ j, (∑ x,g j x) ≤ 3^r*ρ)
    (edge : ∀ e (w : Word r 6), allowed e w → 1 ≤ ∏ j, g j (output j e w)) (k : ℕ) :
    ∃ E : Fin 3 → Finset (Fin k → Word r 3),
      (∀ j, ((E j).card:ℝ) ≤ (3^r*ρ)^k) ∧
      ∀ W : Fin 3 → Fin k → Word r 3,
        (∀ i, ∃ e w, allowed e w ∧ ∀ j, W j i=output j e w) → ∃ j,W j ∈ E j := by
  classical
  let m (j : Fin 3) (w : Fin k → Word r 3) := ∏ i, g j (w i)
  let E (j : Fin 3) := univ.filter (fun w : Fin k → Word r 3 => 1 ≤ m j w)
  refine ⟨E,?_,?_⟩
  · intro j
    calc
      _ = ∑ _w ∈ E j,(1:ℝ) := by simp
      _ ≤ ∑ w ∈ E j,m j w := sum_le_sum fun _ hw => (mem_filter.mp hw).2
      _ ≤ ∑ w,m j w := sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => pos _ _
      _ = (∑ x,g j x)^k := by
        simpa [m] using (Fintype.prod_sum (fun (_ : Fin k) x => g j x)).symm
      _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => pos _ _) (means j) _
  · intro W hw
    have lower (i) : 1 ≤ ∏ j, g j (W j i) := by
      obtain ⟨e,w,ha,h⟩ := hw i; simpa only [h] using edge e w ha
    have h : 1 ≤ ∏ j,m j (W j) := by
      unfold m; rw [prod_comm]
      exact one_le_prod fun i _ => lower i
    by_contra! miss
    have lt (j : Fin 3) : m j (W j)<1 := by simpa [E] using miss j
    have nn (j : Fin 3) : 0 ≤ m j (W j) := prod_nonneg (fun _ _ => pos _ _)
    rw [Fin.prod_univ_three] at h
    have two : m 0 (W 0)*m 1 (W 1) ≤ 1 := (mul_le_mul (lt 0).le (lt 1).le (nn 1) zero_le_one).trans_eq (one_mul _)
    have three := mul_le_mul_of_nonneg_right two (nn 2)
    linarith [lt 2]

theorem block_cover {r : ℕ} (g : Fin 3 → Word r 3 → ℝ) (ρ : ℝ)
    (pos : ∀ j x, 0 ≤ g j x) (means : ∀ j, (∑ x,g j x) ≤ 3^r*ρ)
    (edge : ∀ e (w : Word r 6), 1 ≤ ∏ j, g j (output j e w)) (k : ℕ) :
    ∃ E : Fin 3 → Finset (Fin k → Word r 3),
      (∀ j, ((E j).card:ℝ) ≤ (3^r*ρ)^k) ∧
      ∀ W : Fin 3 → Fin k → Word r 3,
        (∀ i, ∃ e w, ∀ j, W j i=output j e w) → ∃ j,W j ∈ E j := by
  simpa using block_cover_on (fun _ _ => True) g ρ pos means (fun e w _ => edge e w) k

end Erdos142.RadixPaths.Uniform
