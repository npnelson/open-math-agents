import BernsteinPositive
import MomentFunctional

/-! Each test uses only a finite rectangle of the array of moments.
The four operations are forward differences in the two coordinates. -/
namespace RefinedBMVShift
noncomputable section
abbrev MomentArray := ℕ → ℕ → ℝ

def dx (u v : ℝ) (M : MomentArray) : MomentArray :=
  fun j k => u*M (j+1) k + v*M j k

def dy (u v : ℝ) (M : MomentArray) : MomentArray :=
  fun j k => u*M j (k+1) + v*M j k

def differenceTest (M : MomentArray) (l R : ℝ) (α β γ δ : ℕ) :=
  (dx 1 (-l))^[α] ((dx (-1) R)^[β] ((dy 1 (-l))^[γ] ((dy (-1) R)^[δ] M))) 0 0

def wordSigns (M : MomentArray) (l R : ℝ) : Prop :=
  ∀ α β γ δ : ℕ, 0 ≤ differenceTest M l R α β γ δ

def momentsOf (L : Functional) (f : Tests) : MomentArray :=
  fun j k => L (fun z => f z * mon j k z)

theorem moments_dx (L : Functional) (f : Tests) (u v : ℝ) (n : ℕ) :
    (dx u v)^[n] (momentsOf L f) =
      momentsOf L (fun z => (u*z.1+v)^n * f z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j k
    simp only [dx, momentsOf]
    rw [← smul_eq_mul, ← smul_eq_mul v, ← map_smul, ← map_smul, ← map_add]
    congr 1
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,pow_succ]
    ring

theorem moments_dy (L : Functional) (f : Tests) (u v : ℝ) (n : ℕ) :
    (dy u v)^[n] (momentsOf L f) =
      momentsOf L (fun z => (u*z.2+v)^n * f z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j k
    simp only [dy, momentsOf]
    rw [← smul_eq_mul, ← smul_eq_mul v, ← map_smul, ← map_smul, ← map_add]
    congr 1
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,pow_succ]
    ring

theorem difference_eq {L : Functional} {M : MomentArray} (hm : ∀ i j, L (mon i j) = M i j)
    (l R : ℝ) (α β γ δ : ℕ) :
    differenceTest M l R α β γ δ = L (boxTerm l R α β γ δ) := by
  have he : M = momentsOf L (fun _ => 1) := by
    funext j k
    simp only [momentsOf, one_mul]
    exact (hm j k).symm
  rw [differenceTest, he, moments_dy, moments_dy, moments_dx, moments_dx]
  unfold momentsOf
  congr 1
  funext z
  simp only [mon, pow_zero, boxTerm, mul_one, one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  ring

theorem wordSigns_iff (M : MomentArray) (l R : ℝ) :
    wordSigns M l R ↔ boxSigns l R (momentFunctional M) := by
  unfold wordSigns boxSigns
  simp_rw [difference_eq (momentFunctional_mon M)]

#print axioms wordSigns_iff
end
end RefinedBMVShift
