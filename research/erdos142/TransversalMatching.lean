import CubeMatching
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! Small intersections between random transversals give a packing on a
quadratic number of ternary axes. All estimates are finite counting identities. -/

namespace Erdos142.CubeMatching

open Finset

private lemma sum_functions {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (f : A → B → ℕ) :
    (∑ x : A → B, ∏ i, f i (x i)) = ∏ i, ∑ j, f i j := by
  simpa using (sum_prod_piFinset (univ : Finset B) f)

private lemma sum_functions₂ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (f : A → B → B → ℕ) :
    (∑ x : A → B, ∑ y : A → B, ∏ i, f i (x i) (y i)) = ∏ i, ∑ j, ∑ k, f i j k := by
  simp_rw [fun x : A → B => sum_functions (fun i z => f i (x i) z)]
  exact sum_functions (fun i z => ∑ k, f i z k)

private def agrees {V : Type} [DecidableEq V] (a b : V) : ℕ := if a=b then 1 else 0

private lemma agrees_fun {A B : Type} [Fintype A] [DecidableEq B] [DecidableEq (A → B)]
    (a b : A → B) : agrees a b = ∏ i, agrees (a i) (b i) := by
  classical
  by_cases eq : a = b
  · subst b; simp [agrees]
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by by_contra! same; exact eq (funext same)
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [agrees,hi])]
    simp [agrees,eq]

private abbrev Row (K : ℕ) := Fin K → Fin 3
private abbrev Grid (h K : ℕ) := Fin h → Row K
private abbrev Path (h K : ℕ) := Fin h → Fin K

private def face {h K : ℕ} (T : Path h K) (a : Fin h → Fin 3) (x : Grid h K) : Grid h K :=
  fun i j => if j = T i then a i else x i j

private lemma coordinate (i j k : Fin K) (a b : Fin 3) :
    (∑ u : Fin 3, ∑ v : Fin 3,
        agrees (if k=i then a else u) (if k=j then b else v)) ≤
      3 * (if k=i ∧ k=j then 3 else 1) := by
  classical
  by_cases hi : k=i <;> by_cases hj : k=j
  · simp only [if_pos hi,if_pos hj,if_pos (And.intro hi hj)]
    by_cases hab : a=b <;> simp [agrees,hab]
  · simp only [if_pos hi,if_neg hj,if_neg (fun h : k=i ∧ k=j => hj h.2)]
    simp [agrees]
  · simp only [if_neg hi,if_pos hj,if_neg (fun h : k=i ∧ k=j => hi h.1)]
    simp [agrees]
  · simp only [if_neg hi,if_neg hj,if_neg (fun h : k=i ∧ k=j => hi h.1)]
    simp [agrees]

private lemma face_collision {h K : ℕ} (T S : Path h K) (a b : Fin h → Fin 3) :
    (∑ x : Grid h K, ∑ y : Grid h K, agrees (face T a x) (face S b y)) ≤
      ∏ i, (3^K * (if T i = S i then 3 else 1)) := by
  classical
  simp_rw [agrees_fun (A := Fin h) (B := Row K)]
  unfold face
  rw [sum_functions₂ (fun i (x y : Row K) => agrees (fun j => if j=T i then a i else x j)
    (fun j => if j=S i then b i else y j))]
  apply prod_le_prod' (fun i _ => ?_)
  simp_rw [agrees_fun (A := Fin K)]
  rw [sum_functions₂ (fun j (x y : Fin 3) => agrees (if j=T i then a i else x)
    (if j=S i then b i else y))]
  calc
    _ ≤ ∏ j, 3 * (if j = T i ∧ j = S i then 3 else 1) :=
      prod_le_prod' (fun j _ => coordinate _ _ _ _ _)
    _ = _ := by
      rw [prod_mul_distrib]
      by_cases eq : T i = S i
      · simp [eq]
      · have no (j : Fin K) : ¬ (j = T i ∧ j = S i) := fun ⟨u,v⟩ => eq (u.symm.trans v)
        simp [eq,no]

private lemma path_total (h K : ℕ) :
    (∑ T : Path h K, ∑ S : Path h K, ∏ i, (3^K * (if T i = S i then 3 else 1))) =
      (3^K * (K*(K+2)))^h := by
  classical
  rw [sum_functions₂ (fun (_ : Fin h) (i j : Fin K) => 3^K * (if i=j then 3 else 1))]
  have add (i j : Fin K) : (if i=j then 3 else 1 : ℕ) = 1 + (if i=j then 2 else 0) := by
    split <;> simp_all
  simp_rw [add,Nat.mul_add,sum_add_distrib]
  simp [mul_ite,Nat.mul_comm,Nat.mul_assoc]

private lemma maximal_family {I V : Type} [Fintype I] [Fintype V]
    (e : I × Fin 3 → V) (inside : ∀ i, Function.Injective (fun c => e (i,c))) :
    ∃ (s : Finset I) (U : Finset V), U.card = 3*s.card ∧
      Function.Injective (fun p : s × Fin 3 => e (p.1.val,p.2)) ∧
      ∀ i, ∃ c, e (i,c) ∈ U := by
  classical
  let good (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s, ∀ c d : Fin 3, e (i,c)=e (j,d) → i=j
  let family := (univ : Finset I).powerset.filter good
  have empty : ∅ ∈ family := by simp [family,good]
  obtain ⟨s,sm,maxi⟩ := family.exists_max_image Finset.card ⟨_,empty⟩
  have gs := (mem_filter.mp sm).2
  let pts (p : s × Fin 3) := e (p.1.val,p.2)
  have inj : Function.Injective pts := by
    rintro ⟨⟨i,hi⟩,c⟩ ⟨⟨j,hj⟩,d⟩ eq
    obtain rfl := gs i hi j hj c d eq
    obtain rfl := inside _ eq
    rfl
  let U := univ.image pts
  refine ⟨s,U,?_,inj,?_⟩
  · simp [U,Finset.card_image_of_injective _ inj,Fintype.card_prod,Nat.mul_comm]
  · intro i
    by_contra! avoid
    have apart (j : I) (hj : j ∈ s) (c d : Fin 3) : e (i,c) ≠ e (j,d) := by
      intro eq
      exact avoid c (mem_image.mpr ⟨(⟨j,hj⟩,d),mem_univ _,eq.symm⟩)
    have fresh : i ∉ s := fun hi => apart i hi 0 0 rfl
    have grown : insert i s ∈ family := by
      apply mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      intro x hx y hy c d eq
      rcases mem_insert.mp hx with ex | hx'
      · subst x
        rcases mem_insert.mp hy with ey | hy'
        · exact ey.symm
        · exact (apart y hy' c d eq).elim
      · rcases mem_insert.mp hy with ey | hy'
        · subst y; exact (apart x hx' d c eq.symm).elim
        · exact gs x hx' y hy' c d eq
    have bound := maxi (insert i s) grown
    rw [card_insert_of_notMem fresh] at bound
    omega

private lemma cover_bound {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (e : I × Fin 3 → V) (U : Finset V) (hit : ∀ i, ∃ c, e (i,c) ∈ U) :
    (Fintype.card I)^2 ≤ U.card *
      ∑ p : I × Fin 3, ∑ r : I × Fin 3, agrees (e p) (e r) := by
  classical
  let deg (v : V) := ∑ p, agrees (e p) v
  have covered : Fintype.card I ≤ ∑ v ∈ U, deg v := by
    calc
      _ = ∑ _i : I, 1 := by simp
      _ ≤ ∑ i : I, ∑ c : Fin 3, ∑ v ∈ U, agrees (e (i,c)) v := by
        apply sum_le_sum
        intro i _
        obtain ⟨c,hc⟩ := hit i
        exact le_trans (by simp [agrees,hc] : 1 ≤ ∑ v ∈ U, agrees (e (i,c)) v)
          (single_le_sum (f := fun d => ∑ v ∈ U, agrees (e (i,d)) v) (fun _ _ => Nat.zero_le _) (mem_univ c))
      _ = _ := by
        unfold deg
        conv_rhs => rw [sum_comm]
        exact (Fintype.sum_prod_type fun p : I × Fin 3 => ∑ v ∈ U, agrees (e p) v).symm
  have energy : (∑ v, deg v ^ 2) = ∑ p, ∑ r, agrees (e p) (e r) := by
    simp only [deg,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp [agrees,eq_comm]
  calc
    _ ≤ (∑ v ∈ U, deg v)^2 := Nat.pow_le_pow_left covered 2
    _ ≤ U.card * ∑ v ∈ U, deg v ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ U.card * ∑ v, deg v ^ 2 := Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
    _ = _ := by rw [energy]

private lemma comm_sum {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℕ) :
    (∑ a, ∑ b, f a b) = ∑ b, ∑ a, f a b := sum_comm

private theorem rectangle {h K q : ℕ} (hK : 0 < K) (α : ℝ) (f : Grid h K → ℕ)
    (p : Path h K → Fin 3 → Fin h → Fin 3)
    (lines : ∀ T x, Line α q (f (face T (p T 0) x)) (f (face T (p T 1) x))
      (f (face T (p T 2) x))) :
    ∃ l, Packs f α q l ∧ (3^K)^h * K^h ≤ ((3^K)^h-l) * (9*(K+2)^h) := by
  classical
  let I := Path h K × Grid h K
  let e (a : I × Fin 3) := face a.1.1 (p a.1.1 a.2) a.1.2
  have distinct (i : I) : Function.Injective (fun c => e (i,c)) := by
    obtain ⟨eq,ne,_⟩ := lines i.1 i.2
    intro c d ec
    have val := congrArg f ec
    fin_cases c <;> fin_cases d <;> first | rfl | (dsimp [e] at val; omega)
  obtain ⟨s,U,usize,inj,hit⟩ := maximal_family e distinct
  have bd := cover_bound e U hit
  have energy : (∑ a : I × Fin 3, ∑ b : I × Fin 3, agrees (e a) (e b)) ≤
      9 * (3^K * (K*(K+2)))^h := by
    simp only [I,Fintype.sum_prod_type,e]
    -- Put both choices of the transversals and both labels outside the sum of collisions.
    simp_rw [comm_sum (A := Grid h K) (B := Fin 3)]
    simp_rw [comm_sum (A := Path h K) (B := Fin 3)]
    simp_rw [comm_sum (A := Grid h K) (B := Fin 3)]
    simp_rw [comm_sum (A := Path h K) (B := Fin 3)]
    simp_rw [comm_sum (A := Grid h K) (B := Path h K)]
    calc
      _ ≤ ∑ _c : Fin 3, ∑ _d : Fin 3, ∑ T : Path h K, ∑ S : Path h K,
          ∏ i, (3^K * (if T i = S i then 3 else 1)) := by
        gcongr with c _ d _ T _ S _
        exact face_collision T S (p T c) (p S d)
      _ = _ := by simp only [path_total]; simp; ring
  let V := (3^K)^h
  have vp : 0 < V*K^h := by dsimp [V]; positivity
  have raw : (V*K^h)*(V*K^h) ≤ (V*K^h)*(U.card*(9*(K+2)^h)) := by
    calc
      _ = (Fintype.card I)^2 := by simp [I,V,Fintype.card_prod]; ring
      _ ≤ _ := bd
      _ ≤ U.card * (9*(3^K * (K*(K+2)))^h) := Nat.mul_le_mul_left _ energy
      _ = _ := by dsimp [V]; simp only [mul_pow]; ring
  have cardV : Fintype.card (Grid h K) = V := by simp [V,Grid,Row]
  have subU : U.card ≤ V := cardV ▸ U.card_le_univ
  refine ⟨V-U.card,indexed (fun a : s × Fin 3 => e (a.1.val,a.2)) inj
    (fun i => lines i.val.1 i.val.2) ?_,?_⟩
  · simp only [Fintype.card_coe,cardV]
    omega
  · change V*K^h ≤ (V-(V-U.card))*(9*(K+2)^h)
    rw [show V-(V-U.card) = U.card by omega]
    exact Nat.le_of_mul_le_mul_left raw vp

private def flatten (h K : ℕ) : Grid h K ≃ (Fin (h*K) → Fin 3) where
  toFun x j := x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  invFun x i j := x (finProdFinEquiv (i,j))
  left_inv x := by funext i j; simp
  right_inv x := by funext j; exact congrArg x (finProdFinEquiv.apply_symm_apply j)

private def gridValue {h K : ℕ} (w : Fin h → Fin K → ℕ) (x : Grid h K) : ℕ :=
  ∑ i, ∑ j, w i j * (x i j).val

private lemma grid_base {h K : ℕ} (s : ℕ) (x : Grid h K) :
    gridValue (fun i j => s*5^(finProdFinEquiv (i,j)).val) x = s*digit (flatten h K x) := by
  rw [digit,value,← finProdFinEquiv.sum_comp (fun j : Fin (h*K) =>
    5^j.val * ((flatten h K x) j).val),Fintype.sum_prod_type]
  have flatAt (i : Fin h) (j : Fin K) : flatten h K x (finProdFinEquiv (i,j)) = x i j := by
    change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
    rw [Equiv.symm_apply_apply]
  simp only [gridValue,flatAt,mul_sum,Nat.mul_assoc]

private lemma face_value {h K : ℕ} (w : Fin h → Fin K → ℕ) (T : Path h K)
    (a : Fin h → Fin 3) (x : Grid h K) :
    gridValue w (face T a x) = value (fun i => w i (T i)) (fun i => a i) +
      gridValue w (face T (fun _ => 0) x) := by
  have entry (i j) : w i j * (face T a x i j).val =
      (if j=T i then w i (T i)*(a i).val else 0) + w i j * (face T (fun _ => 0) x i j).val := by
    by_cases eq : j = T i <;> simp [face,eq]
  simp only [gridValue,entry,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,value]

private lemma patterns {h K q : ℕ} (w : Fin h → Fin K → ℕ)
    (unique : Function.Injective (gridValue w)) (α : ℝ) (hq : 0 < q) (many : q < 2^h)
    (T : Path h K) : ∃ p : Fin 3 → Fin h → Fin 3, ∀ x,
      Line α q (gridValue w (face T (p 0) x)) (gridValue w (face T (p 1) x))
        (gridValue w (face T (p 2) x)) := by
  let weights (i : Fin h) := w i (T i)
  let mass (a : Fin h → Fin 2) := value weights (fun i => a i)
  obtain ⟨u,v,ne,z,near⟩ := same_bin mass α hq (by simpa using many)
  let lift (a : Fin h → Fin 2) (i : Fin h) : Fin 3 := ⟨a i,lt_trans (a i).isLt (by decide)⟩
  have distinct : mass u ≠ mass v := by
    intro eq
    let blank : Grid h K := fun _ _ => 0
    have same := unique (show gridValue w (face T (lift u) blank) =
        gridValue w (face T (lift v) blank) by
          rw [face_value w T (lift u),face_value w T (lift v)]; exact congrArg (· + _) eq)
    apply ne
    funext i
    apply Fin.ext
    simpa [face,lift] using congrArg Fin.val (congrFun (congrFun same i) (T i))
  let p (c : Fin 3) (i : Fin h) : Fin 3 :=
    ⟨(2-c.val)*(u i).val+c.val*(v i).val,by
      have := (u i).isLt
      have := (v i).isLt
      fin_cases c <;> simp <;> omega⟩
  have total (c : Fin 3) : value weights (fun i => (p c i).val) =
      (2-c.val)*mass u+c.val*mass v := by
    simp only [p,value,mass,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  refine ⟨p,fun x => ?_⟩
  rw [face_value w T (p 0),face_value w T (p 1),face_value w T (p 2)]
  change Line α q (value weights (fun i => (p 0 i).val) + _)
    (value weights (fun i => (p 1 i).val) + _) (value weights (fun i => (p 2 i).val) + _)
  rw [total,total,total]
  norm_num [Line]
  refine ⟨by omega,by omega,z,?_⟩
  convert near using 2 <;> ring

private lemma growth {h K : ℕ} (hh : 0 < h) (width : K = 4*h) :
    (K+2)^h ≤ 2*K^h := by
  have kp : (0:ℝ) < K := by exact_mod_cast (show 0<K by omega)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have single : ((K:ℝ)+2)/K ≤ Real.exp (2/(K:ℝ)) := by
    convert Real.add_one_le_exp (2/(K:ℝ)) using 1
    field_simp; ring
  have upper := pow_le_pow_left₀ (by positivity) single h
  rw [← Real.exp_nat_mul] at upper
  have arg : (h:ℝ)*(2/(K:ℝ)) = 1/2 := by rw [width]; push_cast; field_simp; ring
  rw [arg,Real.exp_half] at upper
  have small : Real.sqrt (Real.exp 1) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (le_trans Real.exp_one_lt_three.le (by norm_num))
  have bd := upper.trans small
  rw [div_pow] at bd
  exact_mod_cast (div_le_iff₀ (pow_pos kp h)).mp bd

private theorem one_rectangle {h q : ℕ} (hh : 0 < h) (α : ℝ) (hq : 0 < q)
    (many : q < 2^h) (s : ℕ) (hs : 0 < s) :
    ∃ l, Packs (fun a : Fin (h*(4*h)) → Fin 3 => s*digit a) α q l ∧
      18*l ≤ 17*3^(h*(4*h)) := by
  let K := 4*h
  let w (i : Fin h) (j : Fin K) := s*5^(finProdFinEquiv (i,j)).val
  have faithful : Function.Injective (gridValue w) := by
    intro x y eq
    rw [grid_base,grid_base] at eq
    have low := Nat.eq_of_mul_eq_mul_left hs eq
    have inj := encode_injective (h*K) 1 (fun _ : Unit => 0) (fun _ _ _ => Subsingleton.elim _ _)
    have heads := inj (a₁ := (flatten h K x,())) (a₂ := (flatten h K y,()))
      (by simpa [encode] using low)
    exact (flatten h K).injective (congrArg Prod.fst heads)
  choose p lines using patterns w faithful α hq many
  have kpos : 0 < K := by dsimp [K]; omega
  obtain ⟨l,pack,bound⟩ := rectangle kpos α (gridValue w) p lines
  have vol : (3^K)^h = 3^(h*(4*h)) := by rw [← pow_mul,Nat.mul_comm]
  have le : l ≤ (3^K)^h := by
    obtain ⟨k,_,_,_,eq⟩ := pack
    simp [Grid,Row] at eq
    omega
  have bd : (3^K)^h*K^h ≤ (18*((3^K)^h-l))*K^h := calc
    _ ≤ _ := bound
    _ ≤ ((3^K)^h-l)*(9*(2*K^h)) := by gcongr; exact growth hh rfl
    _ = _ := by ring
  have bound' := Nat.le_of_mul_le_mul_right bd (pow_pos kpos h)
  refine ⟨l,transfer (flatten h K) (fun x => (grid_base s x).symm) pack,?_⟩
  rw [← vol]
  omega

private theorem boxes {h q : ℕ} {Y : Type} [Fintype Y] (g : Y → ℕ)
    (hh : 0 < h) (α : ℝ) (hq : 0 < q) (many : q < 2^h) (b s : ℕ) (hs : 0 < s) :
    ∃ l, Packs (fun x => s*encode (h*(4*h)) g b x) α q l ∧
      l * 18^b ≤ Fintype.card (Words (h*(4*h)) Y b)*17^b := by
  induction b generalizing s with
  | zero => exact ⟨_,empty_pack _ _ _,by simp⟩
  | succ b ih =>
    let n := h*(4*h)
    obtain ⟨u,pu,bu⟩ := one_rectangle hh α hq many s hs
    obtain ⟨v,pv,bv⟩ := ih (s*5^n) (by positivity)
    have allPack := product pu pv
    refine ⟨u*v,?_,?_⟩
    · change Packs (fun x : (Fin n → Fin 3) × Words n Y b =>
        s*(digit x.1+5^n*encode n g b x.2)) α q (u*v)
      simpa only [Nat.mul_add,Nat.mul_assoc] using allPack
    · change (u*v)*18^(b+1) ≤ Fintype.card ((Fin n → Fin 3) × Words n Y b)*17^(b+1)
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ]
      calc
        _ = (18*u)*(v*18^b) := by ring
        _ ≤ (17*3^n)*(Fintype.card (Words n Y b)*17^b) := Nat.mul_le_mul bu bv
        _ = _ := by ring

/-- In dimension 216h², at every rotation of radius 1/q with q < 2^h,
there is a matching covering strictly more than nineteen twentieths of the cube.
The last coordinate can carry any injectively encoded finite high set. -/
theorem transversal_matching {h q : ℕ} {Y : Type} [Fintype Y] [Nonempty Y]
    (g : Y → ℕ) (hh : 0 < h) (α : ℝ) (hq : 0 < q) (many : q < 2^h) :
    ∃ l, Packs (encode (h*(4*h)) g 54) α q l ∧
      20*l < Fintype.card (Words (h*(4*h)) Y 54) := by
  obtain ⟨l,pack,bd⟩ := boxes g hh α hq many 54 1 (by decide)
  have pos : 0 < Fintype.card (Words (h*(4*h)) Y 54) := by rw [words_card]; positivity
  have lt : (20*l)*18^54 < Fintype.card (Words (h*(4*h)) Y 54)*18^54 := calc
    _ = 20*(l*18^54) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 20 bd
    _ = Fintype.card (Words (h*(4*h)) Y 54)*(20*17^54) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by decide) pos
  exact ⟨l,by simpa using pack,lt_of_mul_lt_mul_right' lt⟩

open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1

/-- Every tested rotation has a matching covering more than 95% of the set. -/
def Obstructs (A : Finset ℕ) (h : ℕ) : Prop :=
  ∀ (α : ℝ) (m : ℕ), 0 < m → 8*m < 2^h →
    ∃ (k : ℕ) (e : Fin k × Fin 3 → ℕ), Function.Injective e ∧ (∀ p, e p ∈ A) ∧
      (∀ i, Line α (8*m) (e (i,0)) (e (i,1)) (e (i,2))) ∧ 19*A.card < 60*k

/-- A single subset of the project's interval works for all rotations and scales.
The final indexing map takes its values in the integers of the actual interval.
It indexes k disjoint triples, with 3k > (19/20)|A|. -/
theorem interval_obstruction {h L : ℕ} (hh : 0 < h) (B : Finset ℕ)
    (nonempty : B.Nonempty) (inside : B ⊆ range L) (free : (B : Set ℕ).IsAPOfLengthFree 4) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (5^(216*h^2)*L) ∧ A.card = 3^(216*h^2)*B.card ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ Obstructs A h := by
  classical
  let n := h*(4*h)
  let V := Words n B 54
  let g : B → ℕ := Subtype.val
  let f := encode n g 54
  let a (x : V) := f x + 1
  let A := univ.image a
  have n54 : n*54 = 216*h^2 := by dsimp [n]; ring
  have cardV : Fintype.card V = 3^(216*h^2)*B.card := by
    dsimp [V]; rw [words_card,← pow_mul,n54,Fintype.card_coe]
  have injf : Function.Injective f := encode_injective n 54 g Subtype.val_injective
  have inja : Function.Injective a := fun _ _ eq => injf (Nat.add_right_cancel eq)
  have size : A.card = Fintype.card V := by simp [A,card_image_of_injective _ inja]
  refine ⟨A,?_,size.trans cardV,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have bd := encode_lt n 54 L g (fun y => mem_range.mp (inside y.property)) x
    rw [← pow_mul,n54] at bd
    exact mem_Icc.mpr ⟨by dsimp [a]; omega,bd⟩
  · have tail : Set.range g = (B : Set ℕ) := Subtype.range_coe
    have fr := four_free n 54 g (tail ▸ free)
    apply free_of_no_step (by decide)
    rintro ⟨s,d,hd,ap⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp (ap 0 (by decide))
    have hs : 1 ≤ s := by change f x+1 = _ at hx; omega
    apply no_positive_step (by decide : 1 < 4) fr ⟨s-1,d,hd,?_⟩
    intro i hi
    obtain ⟨y,_,hy⟩ := mem_image.mp (ap i hi)
    refine ⟨y,?_⟩
    change f y+1 = _ at hy
    change f y = _
    omega
  · intro α m hm many
    let _ : Nonempty B := nonempty.to_subtype
    obtain ⟨l,⟨k,e,ie,lines,eq⟩,small⟩ := transversal_matching g hh α (by omega : 0<8*m) many
    refine ⟨k,a ∘ e,inja.comp ie,fun p => mem_image.mpr ⟨e p,mem_univ _,rfl⟩,?_,?_⟩
    · intro i
      exact (lines i).translate 1
    · change l+3*k = Fintype.card V at eq
      change 20*l < Fintype.card V at small
      omega

/-- Choosing the high digits to attain the exact four-term extremal number
gives a quantitative loss relative to the maximum at the enlarged interval. -/
theorem near_maximum {h L : ℕ} (hh : 0 < h) (hL : 0 < L) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (5^(216*h^2)*L) ∧
      A.card = 3^(216*h^2) * Erdos142.r 4 L ∧
      3^(216*h^2) * Erdos142.r 4 (5^(216*h^2)*L) ≤ 5^(216*h^2)*A.card ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ Obstructs A h := by
  classical
  obtain ⟨S,subS,freeS,cardS⟩ := extremizer (by decide : 1 < 4) L
  have positive (x : ℕ) (hx : x ∈ S) := (mem_Icc.mp (subS hx)).1
  have non : S.Nonempty := by
    apply card_pos.mp
    rw [cardS]
    have sub : ({1} : Finset ℕ) ⊆ Icc 1 L := by simpa using (show 1 ≤ L by omega)
    have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
      apply free_of_no_step (by decide)
      rintro ⟨x,d,hd,step⟩
      have e0 := step 0 (by decide)
      have e1 := step 1 (by decide)
      simp at e0 e1
      omega
    exact le_trans (by simp) (OMA.R_Erdos142_erdos_142_variants_lower_R3.card_le_r sub free)
  let B := S.image (fun x => x-1)
  have cardB : B.card = S.card := card_image_of_injOn (fun x hx y hy eq => by
    have := positive x hx; have := positive y hy; omega)
  have subB : B ⊆ range L := by
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (subS hy)
    exact mem_range.mpr (by omega)
  have freeB : (B : Set ℕ).IsAPOfLengthFree 4 := by
    apply free_of_no_step (by decide)
    rintro ⟨s,d,hd,ap⟩
    apply no_positive_step (by decide : 1 < 4) freeS ⟨s+1,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,ey⟩ := mem_image.mp (ap i hi)
    have := positive y hy
    change y-1 = s+i*d at ey
    change s+1+i*d ∈ S
    rwa [show s+1+i*d = y by omega]
  obtain ⟨A,subA,cardA,freeA,matchA⟩ := interval_obstruction hh B (non.image _) subB freeB
  rw [cardB,cardS] at cardA
  refine ⟨A,subA,cardA,?_,freeA,matchA⟩
  rw [cardA]
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (OMA.R_Erdos142_erdos_142_variants_lower_R3.r_mul_le
      (by decide : 1 < 4) L (5^(216*h^2)))
    _ = _ := by ring

end Erdos142.CubeMatching
