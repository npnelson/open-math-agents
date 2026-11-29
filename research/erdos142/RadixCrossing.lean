import CrossingProjection
import TernarySharpness

/-! A single base-five fibre with exponentially many distinct defects.
Their mean squared projection is bounded by ten times the certificate energy. -/

namespace Erdos142.RadixCrossing
open Finset Erdos142.TernaryRigidity Erdos142.CrossingRotation
variable {n : ℕ}

private def low (f : Fin n → Fin 2) : Fin (n+1) → ℤ :=
  Fin.lastCases 0 (fun i => 2-5*((f i).val:ℤ))
private def high (f : Fin n → Fin 2) : Fin (n+1) → ℤ := Fin.cons 0 (fun i => (f i).val)
def chain (f : Fin n → Fin 2) := low f + high f

theorem chain_value (f : Fin n → Fin 2) :
    value radix (chain f)=2*∑ i : Fin n,radix i := by
  rw [chain,map_add]
  change (∑ i,low f i*radix i)+(∑ i,high f i*radix i)=_
  rw [Fin.sum_univ_castSucc (fun i => low f i*radix i),Fin.sum_univ_succ (fun i => high f i*radix i)]
  simp [low,high,radix,pow_succ,mul_sum]
  rw [←sum_add_distrib]; apply sum_congr rfl; intros; ring

theorem chain_box (f : Fin n → Fin 2) : Box 4 (chain f) := by
  intro i
  have lo : low f i=0 ∨ low f i=2 ∨ low f i= -3 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [low]
    · have := (f j).isLt; simp [low]; omega
  have hi : 0≤high f i ∧ high f i≤1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [high]
    · have := (f j).isLt; simp [high]; omega
  change -4≤low f i+high f i ∧ low f i+high f i≤4; omega

theorem chain_injective : Function.Injective (@chain n) := by
  intro f h same; funext i; apply Fin.ext
  have bounded (a : Fin n → Fin 2) (j : Fin (n+1)) : 0≤high a j ∧ high a j≤1 := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [high]
    · have := (a k).isLt; simp [high]; omega
  have e := congrFun same i.castSucc
  simp only [chain,Pi.add_apply,low,Fin.lastCases_castSucc] at e
  have := bounded f i.castSucc; have := bounded h i.castSucc; omega

def translation (n : ℕ) : ℤ := 2*∑ i : Fin n,radix i
def origins (n : ℕ) (L : ℤ) : Finset ℤ := {0,L+translation n,2*L}

theorem chain_admissible (L : ℤ) (f : Fin n → Fin 2) :
    chain f ∈ possibleCarries (origins n L) (fun i => 2*radix i) := by
  let w (i : Fin (n+1)) : Fin 9 :=
    ⟨(chain f i+4).toNat,by have := chain_box f i; omega⟩
  have mid : L+translation n∈origins n L := by simp [origins]
  have lo : 0∈origins n L := by simp [origins]
  have hi : 2*L∈origins n L := by simp [origins]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨w,mem_univ _,?_⟩,
    mem_image.mpr ⟨((0,L+translation n),2*L),mem_product.mpr ⟨mem_product.mpr ⟨lo,mid⟩,hi⟩,?_⟩⟩
  · funext i; change ((w i).val:ℤ)-4=chain f i
    dsimp [w]; have := chain_box f i; omega
  · have e : value (fun i => 2*radix i) (chain f)=2*value radix (chain f) := by
      simp [value,mul_sum,mul_left_comm]
    change 2*(L+translation n)-0-2*L=_
    rw [e,chain_value]; dsimp [translation]; ring

private def delta (g : Fin (n+1) → ℚ) (i : Fin n) := g i.succ-5*g i.castSucc
private def signs (a : Fin n → ℚ) (f : Fin n → Fin 2) : ℚ :=
  ∑ i,a i*(2*((f i).val:ℚ)-1)

private lemma affine_dot (g : Fin (n+1) → ℚ) (f : Fin n → Fin 2) :
    2*dot g (chain f)=g (Fin.last n)-g 0+signs (delta g) f := by
  have endpoint : (∑ i : Fin n,g i.succ)-(∑ i : Fin n,g i.castSucc)=g (Fin.last n)-g 0 := by
    linarith only [Fin.sum_univ_succ g,Fin.sum_univ_castSucc g]
  rw [← endpoint]
  simp only [dot,chain,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i => g i*((low f i:ℤ):ℚ)),
      Fin.sum_univ_succ (fun i => g i*((high f i:ℤ):ℚ))]
  simp only [low,high,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.cons_zero,Fin.cons_succ,
    Int.cast_zero,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_zero,add_zero,zero_add]
  simp only [signs,delta,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl; intros; ring

private lemma binary_moment (a : Fin n → ℚ) (c : ℚ) :
    (∑ f : Fin n → Fin 2,(c+signs a f)^2)=(2:ℚ)^n*(c^2+∑ i,(a i)^2) := by
  induction n generalizing c with
  | zero => simp [signs]
  | succ n ih =>
    let b (i : Fin n) := a i.succ
    have step (j : Fin 2) (w : Fin n → Fin 2) :
        signs a (Fin.cons j w)=a 0*(2*(j.val:ℚ)-1)+signs b w := by
      simp [signs,b,Fin.sum_univ_succ]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp,
      Fintype.sum_prod_type]
    change (∑ j : Fin 2,∑ w : Fin n → Fin 2,(c+signs a (Fin.cons j w))^2)=_
    simp only [step,←add_assoc,ih,Fin.sum_univ_two]
    rw [Fin.sum_univ_succ (fun i => a i^2)]
    norm_num [b,pow_succ]; ring

theorem chain_second_moment (g : Fin (n+1) → ℚ) :
    4*(∑ f : Fin n → Fin 2,(dot g (chain f))^2)=(2:ℚ)^n*
      ((g (Fin.last n)-g 0)^2+∑ i,(delta g i)^2) := by
  rw [←binary_moment]; rw [mul_sum]; apply sum_congr rfl
  intro f _; rw [←affine_dot]; ring

/-- The root mean square is at most sqrt(10) times the Euclidean norm of g. -/
theorem projection_barrier (g : Fin (n+1) → ℚ) :
    (∑ f : Fin n → Fin 2,(dot g (chain f))^2)≤(2:ℚ)^n*(10*energy g) := by
  have lo : (∑ i : Fin n,(g i.castSucc)^2)≤energy g := by
    rw [energy,Fin.sum_univ_castSucc (fun i => (g i)^2)]; linarith only [sq_nonneg (g (Fin.last n))]
  have hi : (∑ i : Fin n,(g i.succ)^2)≤energy g := by
    rw [energy,Fin.sum_univ_succ (fun i => (g i)^2)]; linarith only [sq_nonneg (g 0)]
  have point (i : Fin (n+1)) : (g i)^2≤energy g :=
    single_le_sum (fun j _ => sq_nonneg (g j)) (mem_univ i)
  have diff : (∑ i,(delta g i)^2)≤36*energy g := by
    calc
      _ ≤ ∑ i : Fin n,(6*(g i.succ)^2+30*(g i.castSucc)^2) := by
        apply sum_le_sum; intro i _; dsimp [delta]
        nlinarith only [sq_nonneg (g i.succ+g i.castSucc)]
      _ ≤ _ := by rw [sum_add_distrib,←mul_sum,←mul_sum]; linarith only [lo,hi]
  have bd : (g (Fin.last n)-g 0)^2+∑ i,(delta g i)^2≤40*energy g := by
    nlinarith only [diff,point (Fin.last n),point 0,sq_nonneg (g (Fin.last n)+g 0)]
  nlinarith only [chain_second_moment g,mul_le_mul_of_nonneg_left bd (by positivity : (0:ℚ)≤2^n)]

/-- Arbitrarily many normalized certificates still leave exponentially many
bit words if the sum of their squared norms is small. -/
theorem residual_lower {ι : Type*} (J : Finset ι) (G : ι → Fin (n+1) → ℚ) :
    (2:ℚ)^n*(1-10*∑ j∈J,energy (G j)) ≤
      ((univ.filter (fun f : Fin n → Fin 2 => ∀ j∈J, |dot (G j) (chain f)|<1)).card:ℚ) := by
  classical
  let bad := univ.filter (fun f : Fin n → Fin 2 => ¬∀ j∈J, |dot (G j) (chain f)|<1)
  have bound : (bad.card:ℚ) ≤ (2:ℚ)^n*(10*∑ j∈J,energy (G j)) := by
    calc
      _ = ∑ _f∈bad,(1:ℚ) := by simp
      _ ≤ ∑ f∈bad,∑ j∈J,(dot (G j) (chain f))^2 := by
        apply sum_le_sum; intro f hf
        have h := (mem_filter.mp hf).2; push Not at h
        obtain ⟨j,hj,big⟩ := h
        have sq : (1:ℚ)≤(dot (G j) (chain f))^2 := by
          rw [←sq_abs]; nlinarith only [big,sq_nonneg (|dot (G j) (chain f)|-1)]
        exact sq.trans (single_le_sum (fun k _ => sq_nonneg (dot (G k) (chain f))) hj)
      _ ≤ ∑ f : Fin n → Fin 2,∑ j∈J,(dot (G j) (chain f))^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; apply sum_nonneg; intros; positivity)
      _ = ∑ j∈J,∑ f : Fin n → Fin 2,(dot (G j) (chain f))^2 := sum_comm
      _ ≤ ∑ j∈J,(2:ℚ)^n*(10*energy (G j)) := sum_le_sum (fun j _ => projection_barrier (G j))
      _ = _ := by rw [←mul_sum,←mul_sum]
  have parts := card_filter_add_card_filter_not (s:= (univ : Finset (Fin n → Fin 2)))
    (fun f => ∀ j∈J, |dot (G j) (chain f)|<1)
  change _ + bad.card = _ at parts
  have p : (((univ.filter (fun f : Fin n → Fin 2 => ∀ j∈J, |dot (G j) (chain f)|<1)).card:ℕ):ℚ)
      + (bad.card:ℚ)=2^n := by exact_mod_cast (by simpa using parts :
        _ + bad.card = 2^n)
  linarith

end Erdos142.RadixCrossing
