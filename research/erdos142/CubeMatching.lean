import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1
import Mathlib

/-! Disjoint triples at every rotation on a ternary digit cube. -/

namespace Erdos142.CubeMatching

open Finset

/-- The sign of a step is immaterial. Interchanging endpoints makes it positive. -/
def Line (α : ℝ) (q : ℕ) (a b c : ℕ) : Prop :=
  a+c = b+b ∧ a ≠ b ∧ ∃ z : ℤ, |α*((b:ℝ)-a)-z| < 1/(q:ℝ)

lemma Line.translate {α q a b c} (h : Line α q a b c) (s : ℕ) :
    Line α q (a+s) (b+s) (c+s) := by
  obtain ⟨h1,h2,z,h3⟩ := h
  exact ⟨by omega,by omega,z,by simpa [Nat.cast_add] using h3⟩

/-- An injective indexing of all vertices in the matching. The final number counts
uncovered vertices. Values may be encoded by an injective map into an interval. -/
def Packs {V : Type} [Fintype V] (f : V → ℕ) (α : ℝ) (q left : ℕ) : Prop :=
  ∃ (k : ℕ) (e : Fin k × Fin 3 → V), Function.Injective e ∧
    (∀ i, Line α q (f (e (i,0))) (f (e (i,1))) (f (e (i,2)))) ∧
    left + 3*k = Fintype.card V

theorem indexed {I V : Type} [Fintype I] [Fintype V] {f : V → ℕ} {α q l}
    (e : I × Fin 3 → V) (inj : Function.Injective e)
    (line : ∀ i, Line α q (f (e (i,0))) (f (e (i,1))) (f (e (i,2))))
    (count : l + 3*Fintype.card I = Fintype.card V) : Packs f α q l := by
  classical
  let ids := (Fintype.equivFin I).symm.prodCongr (Equiv.refl (Fin 3))
  exact ⟨_, e ∘ ids,inj.comp ids.injective,fun i => line ((Fintype.equivFin I).symm i),count⟩

theorem empty_pack {V : Type} [Fintype V] (f : V → ℕ) (α : ℝ) (q : ℕ) :
    Packs f α q (Fintype.card V) := by
  exact ⟨0,fun x => x.1.elim0,fun x => x.1.elim0,fun i => i.elim0,by simp⟩

lemma transfer {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)
    {f : U → ℕ} {g : V → ℕ} (value : ∀ x, g (e x) = f x)
    {α q l} (h : Packs f α q l) : Packs g α q l := by
  obtain ⟨k,p,inj,line,count⟩ := h
  exact ⟨k,e ∘ p,e.injective.comp inj,fun i => by simpa [Function.comp_def,value] using line i,
    count.trans (Fintype.card_congr e)⟩

/-- Use the first matching throughout every second-coordinate fibre. At an
uncovered first coordinate, use the second matching. The deficits multiply. -/
theorem product {U V : Type} [Fintype U] [Fintype V] {f : U → ℕ} {g : V → ℕ}
    {α q u v} (h : Packs f α q u) (h' : Packs g α q v) :
    Packs (fun p : U × V => f p.1 + g p.2) α q (u*v) := by
  classical
  obtain ⟨k,a,ha,la,cu⟩ := h
  obtain ⟨j,b,hb,lb,cv⟩ := h'
  let R := {x : U // x ∉ Set.range a}
  have cr : Fintype.card R = u := by
    have full := Fintype.card_congr (Equiv.sumCompl (fun x : U => x ∈ Set.range a))
    have covered := Fintype.card_congr (Equiv.ofInjective a ha)
    change _ = Fintype.card U at full
    simp only [Fintype.card_sum] at full
    simp only [Fintype.card_prod,Fintype.card_fin] at covered
    change k * 3 = Fintype.card {x : U // x ∈ Set.range a} at covered
    change Fintype.card R = u
    dsimp [R]
    omega
  let I := (Fin k × V) ⊕ (R × Fin j)
  let pts : I × Fin 3 → U × V
    | (.inl (i,y),c) => (a (i,c),y)
    | (.inr (x,i),c) => (x.val,b (i,c))
  apply indexed pts
  · rintro ⟨⟨i,y⟩|⟨x,i⟩,c⟩ ⟨⟨j,z⟩|⟨w,j⟩,d⟩ eq
    · have h₁ := ha (congrArg Prod.fst eq)
      have h₂ : y = z := congrArg Prod.snd eq
      grind
    · exact (w.property ⟨(i,c),congrArg Prod.fst eq⟩).elim
    · exact (x.property ⟨(j,d),(congrArg Prod.fst eq).symm⟩).elim
    · have h₁ := hb (congrArg Prod.snd eq)
      have h₂ : x = w := Subtype.ext (congrArg Prod.fst eq)
      grind
  · rintro (⟨i,y⟩|⟨x,i⟩)
    · exact (la i).translate (g y)
    · simpa [pts,Nat.add_comm] using (lb i).translate (f x.val)
  · simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,cr]
    rw [← cu,← cv]
    ring

theorem same_bin {I : Type} [Fintype I] (w : I → ℕ) (α : ℝ) {q : ℕ}
    (hq : 0 < q) (many : q < Fintype.card I) :
    ∃ i j, i ≠ j ∧ ∃ z : ℤ, |α*((w j:ℝ)-w i)-z| < 1/(q:ℝ) := by
  let x (i : I) := α*(w i:ℝ)
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  let cell (i : I) : Fin q := ⟨⌊q*Int.fract (x i)⌋₊, Nat.floor_lt (by positivity) |>.mpr
    (by exact_mod_cast (mul_lt_of_lt_one_right qp (Int.fract_lt_one (x i))))⟩
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simpa using many)
  have floors := congrArg Fin.val eq
  change ⌊q*Int.fract (x i)⌋₊ = ⌊q*Int.fract (x j)⌋₊ at floors
  have li := Nat.floor_le (show 0 ≤ q*Int.fract (x i) by positivity)
  have lj := Nat.floor_le (show 0 ≤ q*Int.fract (x j) by positivity)
  have ui := Nat.lt_floor_add_one (q*Int.fract (x i))
  have uj := Nat.lt_floor_add_one (q*Int.fract (x j))
  rw [← floors] at lj uj
  refine ⟨i,j,hij,⌊x j⌋-⌊x i⌋,(lt_div_iff₀ qp).mpr ?_⟩
  rw [← abs_of_pos qp, ← abs_mul]
  simp only [Int.fract,x,Int.cast_sub] at *
  exact abs_lt.mpr ⟨by linarith only [lj,ui],by linarith only [li,uj]⟩

/-- Linear evaluation of digits and a general uniqueness lemma for base five. -/
def value {I : Type} [Fintype I] (w x : I → ℕ) := ∑ i, w i * x i

private lemma base_inj (n : ℕ) (x y : Fin n → ℕ)
    (hx : ∀ i, x i < 5) (hy : ∀ i, y i < 5)
    (h : value (fun i : Fin n => 5^i.val) x = value (fun i : Fin n => 5^i.val) y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have split (z : Fin (n+1) → ℕ) : value (fun i : Fin (n+1) => 5^i.val) z =
        z 0 + 5*value (fun i : Fin n => 5^i.val) (fun i => z i.succ) := by
      simp [value,Fin.sum_univ_succ,Fin.val_succ,pow_succ',Finset.mul_sum,Nat.mul_assoc]
    rw [split,split] at h
    have hz : x 0 = y 0 := by
      have := hx 0
      have := hy 0
      omega
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => hx _) (fun i => hy _)
      (by omega)
    exact funext (Fin.cases hz (fun i => congrFun ht i))

def Faithful {I : Type} [Fintype I] (w : I → ℕ) : Prop :=
  ∀ (x y : I → ℕ), (∀ i, x i < 5) → (∀ i, y i < 5) →
    value w x = value w y → x = y

private def bit {I : Type} [DecidableEq I] (S : Finset I) (i : I) : ℕ := if i ∈ S then 1 else 0

/-- A collision of two t-subset sums gives a direction on at most 2t axes.
All other coordinates can be chosen freely in disjoint copies of the line. -/
private theorem one_block {h t q : ℕ} (w : Fin h → ℕ) (unique : Faithful w)
    (α : ℝ) (hq : 0 < q) (many : q < h.choose t) :
    ∃ l, Packs (fun a : Fin h → Fin 3 => value w (fun i => a i)) α q l ∧
      l * 3^(2*t) + 3*3^h ≤ 3^h * 3^(2*t) := by
  classical
  let choices := (univ : Finset (Fin h)).powersetCard t
  let mass (S : choices) := value w (bit S.val)
  obtain ⟨S,T,ne,z,near⟩ := same_bin mass α hq (by simpa [choices] using many)
  have hS := (mem_powersetCard.mp S.property).2
  have hT := (mem_powersetCard.mp T.property).2
  let J := S.val ∪ T.val
  let R := {i : Fin h // i ∉ J}
  let B := R → Fin 3
  let back (b : B) (i : Fin h) : ℕ := if hi : i ∈ J then 0 else (b ⟨i,hi⟩).val
  let pts (p : B × Fin 3) (i : Fin h) : Fin 3 :=
    ⟨back p.1 i + (2-p.2.val)*bit S.val i + p.2.val*bit T.val i, by
      have := p.2.isLt
      by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;>
        simp [back,J,bit,hs,ht] <;> omega⟩
  have diff : ∃ i, bit S.val i ≠ bit T.val i := by
    by_contra! eq
    apply ne
    apply Subtype.ext
    ext i
    specialize eq i
    by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;> simp_all [bit]
  have distinct : mass S ≠ mass T := by
    intro eq
    have same := unique _ _ (fun i => by simp only [bit]; split <;> decide)
      (fun i => by simp only [bit]; split <;> decide) eq
    obtain ⟨i,hi⟩ := diff
    exact hi (congrFun same i)
  have inj : Function.Injective pts := by
    rintro ⟨a,c⟩ ⟨b,d⟩ eq
    obtain ⟨i,hi⟩ := diff
    have e := congrArg Fin.val (congrFun eq i)
    have cd : c = d := by
      apply Fin.ext
      have := c.isLt
      have := d.isLt
      by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;>
        simp_all [pts,back,J,bit]
      omega
    have ab : a = b := by
      funext i
      have hs : i.val ∉ S.val := fun v => i.property (mem_union_left _ v)
      have ht : i.val ∉ T.val := fun v => i.property (mem_union_right _ v)
      have ei := congrArg Fin.val (congrFun eq i.val)
      apply Fin.ext
      simpa [pts,back,i.property,bit,hs,ht] using ei
    exact Prod.ext ab cd
  have eval (b : B) (c : Fin 3) :
      value w (fun i => (pts (b,c) i).val) =
        value w (back b) + (2-c.val)*mass S + c.val*mass T := by
    simp only [value,mass,pts,mul_add,sum_add_distrib,mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl (fun i _ => by ring)
    · exact sum_congr rfl (fun i _ => by ring)
  let total := Fintype.card (Fin h → Fin 3)
  let used := 3*Fintype.card B
  have le : used ≤ total := by
    simpa [used,total,Fintype.card_prod,Nat.mul_comm] using Fintype.card_le_of_injective pts inj
  refine ⟨total-used,indexed pts inj ?_ (by omega),?_⟩
  · intro b
    simp only [eval]
    change Line α q (value w (back b) + (2-0)*mass S + 0*mass T)
      (value w (back b) + (2-1)*mass S + 1*mass T)
      (value w (back b) + (2-2)*mass S + 2*mass T)
    simp only [Line,Nat.sub_zero,Nat.reduceSub,zero_mul,add_zero,one_mul]
    refine ⟨by omega,by omega,z,?_⟩
    push_cast
    convert near using 2
    ring
  · have totalEq : total = 3^h := by simp [total]
    have jac : J.card ≤ 2*t := by
      calc
        J.card ≤ S.val.card + T.val.card := card_union_le ..
        _ = _ := by omega
    have len : Fintype.card R + J.card = h := by
      have bound : J.card ≤ h := by simpa using J.card_le_univ
      simp [R,Fintype.card_subtype_compl,Nat.sub_add_cancel bound]
    have volume : 3^h ≤ Fintype.card B * 3^(2*t) := by
      calc
        _ = 3^(Fintype.card R + J.card) := by rw [len]
        _ ≤ Fintype.card B * 3^(2*t) := by
          simp only [pow_add,B,Fintype.card_fun,Fintype.card_fin]
          gcongr
          norm_num
    have deficit : total-used + used = total := Nat.sub_add_cancel le
    have eq := congrArg (· * 3^(2*t)) deficit
    dsimp [used] at *
    rw [Nat.add_mul] at eq
    rw [← totalEq]
    nlinarith only [eq,volume,totalEq]

/-- The last coordinate can index any finite set of high digits. -/
def Words (h : ℕ) (Y : Type) : ℕ → Type
  | 0 => Y
  | b+1 => (Fin h → Fin 3) × Words h Y b

instance wordsFinite (h : ℕ) (Y : Type) [Fintype Y] (b : ℕ) : Fintype (Words h Y b) :=
  match b with
  | 0 => inferInstanceAs (Fintype Y)
  | b+1 => @instFintypeProd _ _ inferInstance (wordsFinite h Y b)

def digit {h : ℕ} (x : Fin h → Fin 3) : ℕ := value (fun i => 5^i.val) (fun i => x i)

def encode {Y : Type} (h : ℕ) (g : Y → ℕ) : (b : ℕ) → Words h Y b → ℕ
  | 0 => g
  | b+1 => fun x => digit x.1 + 5^h * encode h g b x.2

lemma words_card (h b : ℕ) (Y : Type) [Fintype Y] :
    Fintype.card (Words h Y b) = (3^h)^b * Fintype.card Y := by
  induction b with
  | zero => change Fintype.card Y = _; simp
  | succ b ih =>
    change Fintype.card ((Fin h → Fin 3) × Words h Y b) = _
    simp [Fintype.card_prod, ih, pow_succ, mul_left_comm, mul_comm]

private theorem packing_scaled {h t q : ℕ} {Y : Type} [Fintype Y] (g : Y → ℕ)
    (α : ℝ) (ht : 0 < t) (hq : 0 < q) (many : q < h.choose t)
    (b s : ℕ) (hs : 0 < s) :
    ∃ l, Packs (fun x => s * encode h g b x) α q l ∧
      l*(3^(2*t))^b ≤ Fintype.card (Words h Y b) * (3^(2*t)-3)^b := by
  induction b generalizing s with
  | zero => exact ⟨_,empty_pack _ _ _,by simp⟩
  | succ b ih =>
    let w (i : Fin h) := s * 5^i.val
    have scaled (a : Fin h → ℕ) : value w a = s * value (fun i => 5^i.val) a := by
      simp [value,w,Finset.mul_sum,Nat.mul_assoc]
    have unique : Faithful w := by
      intro x y hx hy eq
      rw [scaled,scaled] at eq
      exact base_inj h x y hx hy (Nat.eq_of_mul_eq_mul_left hs eq)
    obtain ⟨u,pu,bu⟩ := one_block w unique α hq many
    obtain ⟨v,pv,bv⟩ := ih (s*5^h) (by positivity)
    have allPack := product pu pv
    let D := 3^(2*t)
    have ge : 3 ≤ D := by
      change 3^1 ≤ 3^(2*t)
      gcongr <;> omega
    have single : u*D ≤ 3^h*(D-3) := by
      change u*D + 3*3^h ≤ 3^h*D at bu
      have eq := congrArg (3^h * ·) (Nat.sub_add_cancel ge)
      rw [Nat.mul_add] at eq
      omega
    refine ⟨u*v,?_,?_⟩
    · change Packs (fun x : (Fin h → Fin 3) × Words h Y b =>
        s*(digit x.1 + 5^h * encode h g b x.2)) α q (u*v)
      convert allPack using 1
      funext x
      simp [scaled,digit,Nat.mul_add,Nat.mul_assoc]
    · change (u*v)*D^(b+1) ≤ Fintype.card ((Fin h → Fin 3) × Words h Y b) * (D-3)^(b+1)
      rw [Fintype.card_prod]
      simp only [Fintype.card_fun,Fintype.card_fin,pow_succ]
      calc
        _ = (u*D)*(v*D^b) := by ring
        _ ≤ (3^h*(D-3))*(Fintype.card (Words h Y b)*(D-3)^b) := Nat.mul_le_mul single bv
        _ = _ := by ring

/-- At every rotation there is a matching with at most
`(1 - 3 / 3^(2t))^b` of the words left uncovered. -/
theorem cube_packing {h t q : ℕ} {Y : Type} [Fintype Y] (g : Y → ℕ)
    (α : ℝ) (ht : 0 < t) (hq : 0 < q) (many : q < h.choose t) (b : ℕ) :
    ∃ l, Packs (encode h g b) α q l ∧
      l*(3^(2*t))^b ≤ Fintype.card (Words h Y b) * (3^(2*t)-3)^b := by
  simpa using packing_scaled g α ht hq many b 1 (by decide)

private lemma amplify (n : ℕ) (hn : 3 ≤ n) : 20*(n-3)^n < n^n := by
  have bound : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have eq : 1-3/(n:ℝ) = (n-3)/n := by field_simp
  have p := Real.one_sub_div_pow_le_exp_neg (n := n) bound
  rw [eq,div_pow,Real.exp_neg] at p
  have ex : (20:ℝ) < Real.exp 3 := by
    have h : (2.718:ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h' := pow_lt_pow_left₀ h (by norm_num : 0 ≤ (2.718:ℝ)) (by decide : 3 ≠ 0)
    have e : Real.exp 3 = (Real.exp 1)^3 := by
      simp
    rw [e]
    exact lt_trans (by norm_num) h'
  have strict : ((n:ℝ)-3)^n/(n:ℝ)^n < 1/20 := p.trans_lt (by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) ex)
  have clear := (div_lt_iff₀ (pow_pos pos n)).mp strict
  have scaled : (20:ℝ)*((n:ℝ)-3)^n < (n:ℝ)^n := by linarith only [clear]
  exact_mod_cast (show (20:ℝ)*((n-3:ℕ):ℝ)^n < (n:ℝ)^n by simpa [Nat.cast_sub hn] using scaled)

/-- More than nineteen twentieths of the vertices can be covered at once. -/
theorem dense_matching {h t q : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] (g : Y → ℕ)
    (α : ℝ) (ht : 0 < t) (hq : 0 < q) (many : q < h.choose t) :
    ∃ l, Packs (encode h g (3^(2*t))) α q l ∧
      20*l < Fintype.card (Words h Y (3^(2*t))) := by
  let n := 3^(2*t)
  have hn : 3 ≤ n := by change 3^1 ≤ 3^(2*t); gcongr <;> omega
  let C := Fintype.card (Words h Y n)
  have pos : 0 < C := by
    dsimp [C]
    rw [words_card]
    positivity
  obtain ⟨l,pack,bound⟩ := cube_packing g α ht hq many n
  change l*n^n ≤ C*(n-3)^n at bound
  have lt : (20*l)*n^n < C*n^n := calc
    _ = 20*(l*n^n) := by ring
    _ ≤ 20*(C*(n-3)^n) := Nat.mul_le_mul_left _ bound
    _ = C*(20*(n-3)^n) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (amplify n hn) pos
  exact ⟨l,pack,lt_of_mul_lt_mul_right' lt⟩

private lemma value_lt (h : ℕ) (x : Fin h → ℕ) (hx : ∀ i, x i < 5) :
    value (fun i : Fin h => 5^i.val) x < 5^h := by
  induction h with
  | zero => simp [value]
  | succ h ih =>
    have bound := ih (fun i => x i.succ) (fun i => hx _)
    have split : value (fun i : Fin (h+1) => 5^i.val) x =
        x 0 + 5*value (fun i : Fin h => 5^i.val) (fun i => x i.succ) := by
      simp [value,Fin.sum_univ_succ,Fin.val_succ,pow_succ',Finset.mul_sum,Nat.mul_assoc]
    rw [split,pow_succ]
    have := hx 0
    omega

private lemma digit_sum {h : ℕ} (x y : Fin h → Fin 3) :
    digit x + digit y = value (fun i => 5^i.val) (fun i => (x i).val + (y i).val) := by
  simp [digit,value,Nat.mul_add,sum_add_distrib]

private lemma unpack {h : ℕ} (a b c : Fin h → Fin 3) {x y z : ℕ}
    (eq : (digit a + 5^h*x) + (digit c + 5^h*z) =
          (digit b + 5^h*y) + (digit b + 5^h*y)) :
    (∀ i, (a i).val + (c i).val = (b i).val + (b i).val) ∧ x+z = y+y := by
  have eq' : digit a + digit c + 5^h*(x+z) = digit b + digit b + 5^h*(y+y) := by
    linear_combination eq
  have small (u v : Fin h → Fin 3) : digit u + digit v < 5^h := by
    rw [digit_sum]
    exact value_lt _ _ (fun i => by have := (u i).isLt; have := (v i).isLt; omega)
  have low := congrArg (· % (5^h)) eq'
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small ..)] at low
  have high : x+z = y+y := by
    rw [low] at eq'
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5^h) (Nat.add_left_cancel eq')
  rw [digit_sum,digit_sum] at low
  have e := base_inj _ _ _ (fun i => by have := (a i).isLt; have := (c i).isLt; omega)
    (fun i => by have := (b i).isLt; omega) low
  exact ⟨congrFun e,high⟩

open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1

private lemma collapse {Y : Type} {g : Y → ℕ} (free : (Set.range g).IsAPOfLengthFree 4)
    {a b c d : Y} (e : g a + g c = g b + g b) (f : g b + g d = g c + g c) : g a = g b := by
  have no := no_positive_step (by decide : 1 < 4) free
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · apply no ⟨g a,g b-g a,by omega,?_⟩
    intro i hi
    interval_cases i
    · exact ⟨a,by omega⟩
    · exact ⟨b,by omega⟩
    · exact ⟨c,by omega⟩
    · exact ⟨d,by omega⟩
  · apply no ⟨g d,g c-g d,by omega,?_⟩
    intro i hi
    interval_cases i
    · exact ⟨d,by omega⟩
    · exact ⟨c,by omega⟩
    · exact ⟨b,by omega⟩
    · exact ⟨a,by omega⟩

theorem four_free {Y : Type} (h b : ℕ) (g : Y → ℕ)
    (free : (Set.range g).IsAPOfLengthFree 4) : (Set.range (encode h g b)).IsAPOfLengthFree 4 := by
  induction b with
  | zero => exact free
  | succ b ih =>
    apply free_of_no_step (by decide)
    rintro ⟨s,d,hd,inside⟩
    obtain ⟨a,ha⟩ := inside 0 (by decide)
    obtain ⟨v,hv⟩ := inside 1 (by decide)
    obtain ⟨c,hc⟩ := inside 2 (by decide)
    obtain ⟨u,hu⟩ := inside 3 (by decide)
    obtain ⟨low,high⟩ := unpack a.1 v.1 c.1
      (x := encode h g b a.2) (y := encode h g b v.2) (z := encode h g b c.2)
      (by change encode h g (b+1) a + encode h g (b+1) c = encode h g (b+1) v + encode h g (b+1) v; omega)
    obtain ⟨low',high'⟩ := unpack v.1 c.1 u.1
      (x := encode h g b v.2) (y := encode h g b c.2) (z := encode h g b u.2)
      (by change encode h g (b+1) v + encode h g (b+1) u = encode h g (b+1) c + encode h g (b+1) c; omega)
    have headEq : a.1 = v.1 := by
      funext i
      apply Fin.ext
      have := low i
      have := low' i
      have := (a.1 i).isLt
      have := (u.1 i).isLt
      omega
    have tailEq := collapse ih high high'
    simp only [encode] at ha hv
    rw [headEq,tailEq] at ha
    omega

theorem encode_injective {Y : Type} (h b : ℕ) (g : Y → ℕ) (inj : Function.Injective g) :
    Function.Injective (encode h g b) := by
  induction b with
  | zero => exact inj
  | succ b ih =>
    intro a v ev
    have small (x : Fin h → Fin 3) : digit x < 5^h :=
      value_lt _ _ (fun i => lt_trans (x i).isLt (by decide))
    change digit a.1 + 5^h * encode h g b a.2 = digit v.1 + 5^h * encode h g b v.2 at ev
    have low := congrArg (· % (5^h)) ev
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small _)] at low
    have e := base_inj _ _ _ (fun i => lt_trans (a.1 i).isLt (by decide : 3 < 5))
      (fun i => lt_trans (v.1 i).isLt (by decide : 3 < 5)) low
    rw [low] at ev
    exact Prod.ext (funext (fun i => Fin.ext (congrFun e i)))
      (ih (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5^h) (Nat.add_left_cancel ev)))

theorem encode_lt {Y : Type} (h b L : ℕ) (g : Y → ℕ) (bound : ∀ y, g y < L)
    (x : Words h Y b) : encode h g b x < (5^h)^b * L := by
  induction b with
  | zero => simpa [encode] using bound x
  | succ b ih =>
    have tail := ih x.2
    have head : digit x.1 < 5^h := value_lt _ _ (fun i => lt_trans (x.1 i).isLt (by decide))
    change digit x.1 + 5^h * encode h g b x.2 < _
    calc
      _ < 5^h + 5^h * encode h g b x.2 := by omega
      _ = 5^h * (encode h g b x.2 + 1) := by ring
      _ ≤ 5^h * ((5^h)^b * L) := Nat.mul_le_mul_left _ tail
      _ = _ := by rw [pow_succ]; ring

end Erdos142.CubeMatching
