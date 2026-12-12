import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Twenty-four genuinely unextendible product states for three ququarts

An explicit existence proof for the statement proposed in PR #218101.
Construction and proof developed using OpenAI Codex under npnelson.
See Left to Solve physics desk #2432339 for the rows and a shorter paper proof.

Arithmetic uses the basis 1,z for z = exp(pi*i/3). We check exact inner
products in this ring. The cut proof tracks residues in F_103 alongside
equations on arbitrary complex vectors. It never reduces an arbitrary
complex number modulo a prime. All finite checks use kernel reduction.
-/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis
open scoped BigOperators

abbrev Local := Fin 4 → ℂ
abbrev PairState := (Fin 4 × Fin 4) → ℂ
abbrev Factors := Fin 24 → Local

noncomputable def overlap {ι : Type} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ j, star (u j) * v j

def pairState (y z : Local) : PairState := fun ij => y ij.1 * z ij.2

/-- The vector on the two-party side ranges over the full joint space. -/
def blocksCut (x y z : Factors) : Prop :=
  ∀ (u : Local) (w : PairState), u ≠ 0 → w ≠ 0 →
    ∃ i, overlap u (x i) * overlap w (pairState (y i) (z i)) ≠ 0

namespace Certificate

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section

abbrev E := ℤ × ℤ
def z : ℂ := (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
def val (a : E) : ℂ := a.1 + (a.2 : ℂ) * z
def red (a : E) : ZMod 103 := a.1 + (a.2 : ZMod 103) * 47
def mul (a b : E) : E :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1 + a.2*b.2)
def minus (a b : E) : E := (a.1-b.1,a.2-b.2)
def plus (a b : E) : E := (a.1+b.1,a.2+b.2)
def bar (a : E) : E := (a.1+a.2,-a.2)

theorem zz : z*z = z-1 := by
  have hr : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold z
  linear_combination (Complex.I^2/4) * hr + (3/4 : ℂ) * Complex.I_sq

theorem val_mul (a b : E) : val (mul a b) = val a * val b := by
  simp only [val, mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
  linear_combination -(a.2:ℂ) * (b.2:ℂ) * zz
theorem val_sub (a b : E) : val (minus a b) = val a - val b := by
  simp only [val, minus, Int.cast_sub]; ring
theorem val_add (a b : E) : val (plus a b) = val a + val b := by
  simp only [val, plus, Int.cast_add]; ring
theorem val_bar (a : E) : val (bar a) = star (val a) := by
  simp [val, bar, z, Complex.star_def]; ring
theorem red_mul (a b : E) : red (mul a b) = red a * red b := by
  have h : (47:ZMod 103)*47 = 47-1 := by decide
  simp only [red, mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
  linear_combination -(a.2:ZMod 103) * (b.2:ZMod 103) * h
theorem red_sub (a b : E) : red (minus a b) = red a - red b := by
  simp only [red, minus, Int.cast_sub]; ring

theorem val_zero {a : E} (ha : val a = 0) : a = (0,0) := by
  have h := congrArg Complex.im ha
  simp [val, z, div_eq_mul_inv, Complex.mul_im] at h
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hb : a.2 = 0 := by simpa [hs] using h
  simp [val,hb] at ha
  exact Prod.ext ha hb

/- On a cut, each label gives a disjunction: its first equation (in 4
unknowns) or its partner equation (in 16 unknowns) vanishes. Scan tries
each possible first pivot killed on the first side. Earlier nonpivotable
rows stay available. Earlier rejected pivots must be killed on the partner
side. If no pivot is used, full tests the forced partner rows. -/

-- Low digit is the first remaining coefficient.  No carries across digits.
def radix : Nat := 2^144
def lo (v : Nat) := v % radix % 103
def clearRow (p w : Nat) : Nat :=
  lo p * (w / radix) + ((103 - lo w) % 103) * (p / radix)
def full : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, L =>
    match L.find? (fun v => lo v != 0) with
    | none => false
    | some p => full n ((L.filter (fun v => v != p)).map (clearRow p))

abbrev Job := Nat × Nat
def after (p : Nat) (q : Job) : Job := (clearRow p q.1, q.2)
def scan (go : List Job → List Nat → Bool) (skip : List Job) (forced : List Nat) :
    List Job → Bool
  | [] => full 16 forced
  | q :: qs =>
    if lo q.1 == 0 then scan go (q::skip) forced qs
    else go ((skip ++ qs).map (after q.1)) forced &&
        scan go skip (q.2::forced) qs
def check : Nat → List Job → List Nat → Bool
  | 0, _, _ => true
  | k+1, qs, forced => scan (check k) [] forced qs

/- Rep L xs r t gives a complex dot product equal to t with coefficients
whose residues are the digits of r. Each digit is below L. Scaling and
subtraction grow the bound by at most 206 per pivot. Since the process
has depth at most 16, the digits never carry. -/

def Rep (L : Nat) : List ℂ → Nat → ℂ → Prop
  | [], r, s => r = 0 ∧ s = 0
  | x::xs, r, s =>
    ∃ (a : E) (t : ℂ), r % radix < L ∧ red a = ((r % radix : Nat) : ZMod 103) ∧
        Rep L xs (r / radix) t ∧ s = x * val a + t

def live (xs : List ℂ) : Prop := ∃ x ∈ xs, x ≠ 0
def kills (L : Nat) (xs : List ℂ) (v : Nat) := Rep L xs v 0

theorem red_lo (r : Nat) : (lo r : ZMod 103) = ((r%radix:Nat) : ZMod 103) := by
  simp [lo]
theorem lo_lt (r : Nat) : lo r < 103 := Nat.mod_lt _ (by decide)
theorem red_neg (r : Nat) :
    (((103-lo r)%103 : Nat) : ZMod 103) = -((r%radix:Nat) : ZMod 103) := by
  have h : (103:ZMod 103)=0 := by decide
  rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (lo_lt _)), Nat.cast_ofNat, h,
      zero_sub, red_lo]
theorem red_nonzero {a : E} {r : Nat}
    (h : red a = ((r%radix:Nat): ZMod 103)) (hne : lo r ≠ 0) :
    val a ≠ 0 := by
  intro hz
  have he := val_zero hz
  rw [he] at h
  have h' : (lo r : ZMod 103) = 0 := by rw [red_lo, ← h]; rfl
  have hh := congrArg ZMod.val h'
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lo_lt r), ZMod.val_zero] at hh
  exact hne hh

theorem combine {L : Nat} (hb : 206*L ≤ radix)
    (p q : E) (a b : Nat) (ha : a < 103) (hb' : b < 103)
    (hp : red p = a) (hq : -red q = b)
    {xs : List ℂ} {u v : Nat} {s t : ℂ} (U : Rep L xs u s) (V : Rep L xs v t) :
    Rep (206*L) xs (a*u+b*v) (val p*s-val q*t) := by
  induction xs generalizing u v s t with
  | nil =>
    simp [Rep] at U V
    simp [Rep,U.1,U.2,V.1,V.2]
  | cons x xs ih =>
    obtain ⟨e,w,hu,he,Uw,rfl⟩ := U
    obtain ⟨f,y,hv,hf,Vy,rfl⟩ := V
    let d := a*(u%radix)+b*(v%radix)
    have hd : d < 206*L := by
      have mul1 := Nat.mul_lt_mul_of_lt_of_le ha (le_of_lt hu) (by omega : 0<L)
      have mul2 := Nat.mul_lt_mul_of_lt_of_le hb' (le_of_lt hv) (by omega : 0<L)
      unfold d
      omega
    have dec : a*u+b*v = d + radix*(a*(u/radix)+b*(v/radix)) := by
      calc
        _ = a*(u%radix+radix*(u/radix)) + b*(v%radix+radix*(v/radix)) := by
          rw [Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by unfold d; ring
    rw [dec, Rep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le hd hb),
        Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt (lt_of_lt_of_le hd hb), zero_add]
    refine ⟨minus (mul p e) (mul q f),_,hd,?_,ih Uw Vy,?_⟩
    · rw [red_sub, red_mul, red_mul, he, hf, hp, sub_eq_add_neg, ← neg_mul, hq]
      simp [d]
    · rw [val_sub,val_mul,val_mul]; ring

theorem zero_rep {L : Nat} {xs : List ℂ} {v : Nat} {t : ℂ}
    (h : Rep L xs v t) (hl : ¬live xs) : t = 0 := by
  induction xs generalizing v t with
  | nil => exact (show v = 0 ∧ t = 0 from h).2
  | cons x xs ih =>
    obtain ⟨a,y,_,_,U,rfl⟩ := h
    have h0 : x = 0 := by by_contra hh; exact hl ⟨x, by simp, hh⟩
    have hn : ¬live xs := fun ⟨u,hu,ne⟩ => hl ⟨u,List.mem_cons_of_mem _ hu,ne⟩
    simp [h0,ih U hn]

theorem tail_live {L p : Nat} {x : ℂ} {xs : List ℂ}
    (hl : live (x::xs)) (hk : kills L (x::xs) p) (h : lo p ≠ 0) : live xs := by
  by_contra hn
  obtain ⟨a,t,_,ha,U,he⟩ := hk
  rw [zero_rep U hn,add_zero] at he
  have he' := (mul_eq_zero.mp he.symm).resolve_right (red_nonzero ha h)
  obtain ⟨y,hy,hne⟩ := hl
  rcases List.mem_cons.mp hy with eq|hm
  · exact hne (eq.trans he')
  · exact hn ⟨y,hm,hne⟩

theorem clear_kill {L p q : Nat} {x : ℂ} {xs : List ℂ}
    (hb : 206*L ≤ radix) (P : kills L (x::xs) p) (Q : kills L (x::xs) q) :
    kills (206*L) xs (clearRow p q) := by
  obtain ⟨a,t,_,ha,U,he⟩ := P
  obtain ⟨b,s,_,hb',V,hf⟩ := Q
  have h := combine hb a b _ _ (lo_lt p)
      (Nat.mod_lt (103-lo q) (by decide : 0 < 103))
      (ha.trans (red_lo p).symm) (by rw [hb',red_neg]) V U
  have h0 : val a*s - val b*t = 0 := by
    linear_combination (val b)*he - (val a)*hf
  rw [h0] at h
  exact h

theorem bound_step {n L : Nat} (h : 206^(n+1)*L ≤ radix) :
    206*L ≤ radix ∧ 206^n*(206*L) ≤ radix := by
  rw [pow_succ,mul_assoc] at h
  exact ⟨le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h, h⟩

theorem full_sound {n : Nat} {L : Nat} {xs : List ℂ} {ws : List Nat}
    (hb : 206^n*L ≤ radix) (hlen : xs.length = n) (hl : live xs)
    (hk : ∀ w ∈ ws, kills L xs w) (ok : full n ws = true) : False := by
  induction n generalizing L xs ws with
  | zero => simp [List.eq_nil_of_length_eq_zero hlen, live] at hl
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      rw [full] at ok
      split at ok
      · contradiction
      next p h =>
        have hp := hk p (List.mem_of_find?_eq_some h)
        have hh : lo p ≠ 0 := by simpa using List.find?_some h
        have ⟨ht,hn⟩ := bound_step hb
        apply ih hn (by simpa using hlen : xs.length = n) (tail_live hl hp hh) _ ok
        intro v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        exact clear_kill ht hp (hk a (List.mem_filter.mp ha).1)

def bad (L : Nat) (xs ys : List ℂ) (q : Job) :=
  kills L xs q.1 ∨ kills 103 ys q.2

theorem check_sound {n L : Nat} {xs ys : List ℂ} {qs : List Job} {ws : List Nat}
    (hb : 206^n*L ≤ radix) (hx : xs.length = n) (hy : ys.length = 16)
    (xl : live xs) (yl : live ys) (hk : ∀ q ∈ qs, bad L xs ys q)
    (hw : ∀ w ∈ ws, kills 103 ys w) (ok : check n qs ws = true) : False := by
  induction n generalizing L xs qs ws with
  | zero => simp [List.eq_nil_of_length_eq_zero hx,live] at xl
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      rw [check] at ok
      suffices h : ∀ (l : List Job) (skip : List Job) (force : List Nat),
          (∀ q ∈ l, bad L (x::xs) ys q) → (∀ q ∈ skip, bad L (x::xs) ys q) →
          (∀ w ∈ force, kills 103 ys w) → scan (check n) skip force l = true → False by
        exact h qs [] ws hk (by simp) hw ok
      intro l
      induction l with
      | nil =>
        intro skip force _ _ hforce hscan
        exact full_sound (by decide : 206^16*103 ≤ radix) hy yl hforce hscan
      | cons q rest ir =>
        intro skip force hrest hskip hforce hscan
        have hq := hrest q (by simp)
        have hr := fun r (h : r ∈ rest) => hrest r (List.mem_cons_of_mem _ h)
        rw [scan] at hscan
        split at hscan
        · exact ir _ _ hr (by intro a h; rcases List.mem_cons.mp h with rfl | hm; exact hq; exact hskip _ hm) hforce hscan
        next hne =>
          simp only [Bool.and_eq_true] at hscan
          obtain ⟨take,leave⟩ := hscan
          rcases hq with ha|hb'
          · have ⟨ht,hb2⟩ := bound_step hb
            have ht' := tail_live xl ha (by simpa using hne)
            apply ih hb2 (by simpa using hx : xs.length = n) ht' _ hforce take
            intro v hv
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
            have hp' : bad L (x::xs) ys p := (List.mem_append.mp hp).elim (hskip p) (hr p)
            exact Or.imp (clear_kill ht ha) id hp'
          · exact ir _ _ hr hskip (by intro a h; rcases List.mem_cons.mp h with rfl | hm; exact hb'; exact hforce _ hm) leave

-- Convert the finite coordinate functions in the statement into the two equations.

abbrev Row := Fin 4 → E
abbrev Data := Fin 24 → Row
def vec (x : Row) : Local := fun j => val (x j)
def table (X : Data) : Factors := fun i => vec (X i)

def digit (e : E) : Nat := ((e.1 + e.2 * 47) % 103).toNat

theorem digit_lt (e : E) : digit e < 103 := by
  unfold digit
  have h := Int.emod_lt_of_pos (e.1 + e.2*47) (by decide : (0:ℤ) < 103)
  omega

theorem digit_red (e : E) : red e = (digit e : ZMod 103) := by
  have h : ((e.1 + e.2 * 47) % 103).toNat = (e.1 + e.2 * 47) % 103 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  unfold digit
  rw [← Int.cast_natCast, h]
  refine Eq.trans ?_ (ZMod.intCast_mod (e.1 + e.2*47) 103).symm
  simp [red]

def packE : List E → Nat
  | [] => 0
  | e::es => digit e + radix*packE es

def dot : List ℂ → List E → ℂ
  | x::xs, e::es => x*val e + dot xs es
  | _, _ => 0

theorem represent {xs : List ℂ} {es : List E} (h : xs.length = es.length) :
    Rep 103 xs (packE es) (dot xs es) := by
  induction xs generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at h
  | cons x xs ih =>
    cases es with
    | nil => simp at h
    | cons e es =>
      have he := digit_lt e
      have hm := lt_trans he (by decide : 103 < radix)
      rw [Rep,packE,dot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm,
        Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt hm,zero_add]
      exact ⟨e,_,he,digit_red e,ih (by simpa using h),rfl⟩

def single {α : Type} (x : Fin 4 → α) : List α := [x 0,x 1,x 2,x 3]
def joint {α : Type} (x : Fin 4 × Fin 4 → α) : List α :=
  (single fun j => x (0,j)) ++ (single fun j => x (1,j)) ++
  (single fun j => x (2,j)) ++ (single fun j => x (3,j))
def xy (y z : Row) : List E := joint fun ij => mul (y ij.1) (z ij.2)
def dual (u : Local) : List ℂ := single fun j => star (u j)
def dual2 (w : PairState) : List ℂ := joint fun ij => star (w ij)
theorem singleLive {u : Local} (hu : u ≠ 0) : live (dual u) := by
  by_contra hn
  apply hu
  funext i
  have h : star (u i) = 0 := by
    by_contra h
    exact hn ⟨_, by fin_cases i <;> simp [dual, single], h⟩
  simpa using h
theorem jointLive {w : PairState} (hw : w ≠ 0) : live (dual2 w) := by
  by_contra hn
  apply hw
  funext ij
  obtain ⟨i,j⟩ := ij
  have h : star (w (i,j)) = 0 := by
    by_contra h
    exact hn ⟨_, by fin_cases i <;> fin_cases j <;> simp [dual2,joint,single],h⟩
  simpa using h
theorem dot_single (u : Local) (x : Row) :
    dot (dual u) (single x) = overlap u (vec x) := by
  simp [dot,dual,single,overlap,vec,Fin.sum_univ_succ]
theorem dot_joint (w : PairState) (y z : Row) :
    dot (dual2 w) (xy y z) = overlap w (pairState (vec y) (vec z)) := by
  simp [dot,dual2,xy,joint,single,overlap,vec,pairState,Fintype.sum_prod_type,
        Fin.sum_univ_succ,val_mul,add_assoc]
def jobs (X Y Z : Data) : List Job := (List.finRange 24).map fun i =>
  (packE (single (X i)), packE (xy (Y i) (Z i)))

theorem blocked (X Y Z : Data) (hp : check 4 (jobs X Y Z) [] = true) :
    blocksCut (table X) (table Y) (table Z) := by
  intro u w hu hw
  by_contra h
  apply check_sound (by decide : 206^4*103 ≤ radix) rfl rfl
      (singleLive hu) (jointLive hw) _ (by simp) hp
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  have hh := not_not.mp (not_exists.mp h i)
  rcases mul_eq_zero.mp hh with h1 | h2
  · left
    have he := represent (xs:=dual u) (es:=single (X i)) rfl
    rw [dot_single, show overlap u (vec (X i)) = 0 from h1] at he
    exact he
  · right
    have he := represent (xs:=dual2 w) (es:=xy (Y i) (Z i)) rfl
    rw [dot_joint, show overlap w (pairState (vec (Y i)) (vec (Z i))) = 0 from h2] at he
    exact he

-- Entries (a,b) represent a + b*z. Only the middle table needs b nonzero.
def first : Data := ![
 ![(1, 0), (0, 0), (0, 0), (0, 0)],
 ![(0, 0), (1, 0), (0, 0), (0, 0)],
 ![(0, 0), (0, 0), (1, 0), (0, 0)],
 ![(0, 0), (0, 0), (0, 0), (1, 0)],
 ![(0, 0), (78, 0), (-30, 0), (-97, 0)],
 ![(78, 0), (0, 0), (-97, 0), (30, 0)],
 ![(30, 0), (-97, 0), (0, 0), (-78, 0)],
 ![(97, 0), (30, 0), (78, 0), (0, 0)],
 ![(8, 0), (27, 0), (12, 0), (18, 0)],
 ![(27, 0), (-8, 0), (18, 0), (-12, 0)],
 ![(12, 0), (-18, 0), (-8, 0), (27, 0)],
 ![(18, 0), (12, 0), (-27, 0), (-8, 0)],
 ![(0, 0), (0, 0), (3, 0), (-2, 0)],
 ![(0, 0), (0, 0), (2, 0), (3, 0)],
 ![(3, 0), (2, 0), (0, 0), (0, 0)],
 ![(2, 0), (-3, 0), (0, 0), (0, 0)],
 ![(6, 0), (-9, 0), (-4, 0), (-6, 0)],
 ![(9, 0), (6, 0), (6, 0), (-4, 0)],
 ![(4, 0), (-6, 0), (6, 0), (9, 0)],
 ![(6, 0), (4, 0), (-9, 0), (6, 0)],
 ![(0, 0), (4, 0), (-9, 0), (0, 0)],
 ![(4, 0), (0, 0), (0, 0), (9, 0)],
 ![(9, 0), (0, 0), (0, 0), (-4, 0)],
 ![(0, 0), (9, 0), (4, 0), (0, 0)]]
def second : Data := ![
 ![(1, 0), (0, 0), (0, 0), (0, 0)],
 ![(1, 0), (1, 0), (1, 0), (0, 0)],
 ![(0, 0), (1, 0), (0, 0), (0, 0)],
 ![(1, 0), (-1, 0), (0, 0), (1, 0)],
 ![(1, 0), (0, 0), (-1, 0), (-1, 0)],
 ![(0, 0), (0, 0), (1, 0), (0, 0)],
 ![(0, 0), (1, 0), (-1, 0), (1, 0)],
 ![(0, 0), (0, 0), (0, 0), (1, 0)],
 ![(0, 0), (1, 0), (-1, 0), (-1, 1)],
 ![(0, 0), (1, 0), (-1, 0), (0, -1)],
 ![(1, 0), (0, 0), (1, -1), (-1, 0)],
 ![(1, 0), (0, 0), (0, 1), (-1, 0)],
 ![(1, 0), (1, -1), (0, 0), (1, 0)],
 ![(1, 0), (0, 1), (0, 0), (1, 0)],
 ![(1, 0), (0, -1), (0, -1), (0, 0)],
 ![(1, 0), (-1, 1), (-1, 1), (0, 0)],
 ![(0, 0), (1, 0), (1, -1), (1, 0)],
 ![(1, 0), (0, 0), (-1, 0), (0, 1)],
 ![(1, 0), (0, 0), (-1, 0), (1, -1)],
 ![(0, 0), (1, 0), (0, 1), (1, 0)],
 ![(1, 0), (-1, 1), (1, 0), (0, 0)],
 ![(1, 0), (1, -1), (0, 0), (-1, 1)],
 ![(1, 0), (0, 1), (0, 0), (0, -1)],
 ![(1, 0), (0, -1), (1, 0), (0, 0)]]
def third : Data := ![
 ![(6, 0), (-3, 0), (-2, 0), (0, 0)],
 ![(8, 0), (-4, 0), (-2, 0), (0, 0)],
 ![(4, 0), (-4, 0), (-1, 0), (0, 0)],
 ![(3, 0), (-3, 0), (-1, 0), (0, 0)],
 ![(6, 0), (-3, 0), (-2, 0), (0, 0)],
 ![(8, 0), (-4, 0), (-2, 0), (0, 0)],
 ![(4, 0), (-4, 0), (-1, 0), (0, 0)],
 ![(3, 0), (-3, 0), (-1, 0), (0, 0)],
 ![(1, 0), (1, 0), (0, 0), (5, 0)],
 ![(1, 0), (1, 0), (0, 0), (6, 0)],
 ![(1, 0), (2, 0), (0, 0), (5, 0)],
 ![(1, 0), (2, 0), (0, 0), (6, 0)],
 ![(1, 0), (1, 0), (0, 0), (5, 0)],
 ![(1, 0), (1, 0), (0, 0), (6, 0)],
 ![(1, 0), (2, 0), (0, 0), (5, 0)],
 ![(1, 0), (2, 0), (0, 0), (6, 0)],
 ![(6, 0), (0, 0), (24, 0), (-1, 0)],
 ![(5, 0), (0, 0), (15, 0), (-1, 0)],
 ![(6, 0), (0, 0), (18, 0), (-1, 0)],
 ![(5, 0), (0, 0), (20, 0), (-1, 0)],
 ![(6, 0), (0, 0), (24, 0), (-1, 0)],
 ![(5, 0), (0, 0), (15, 0), (-1, 0)],
 ![(6, 0), (0, 0), (18, 0), (-1, 0)],
 ![(5, 0), (0, 0), (20, 0), (-1, 0)]]

def term (x y : Row) (i : Fin 4) := mul (bar (x i)) (y i)
def scalar (x y : Row) := plus (term x y 0) (plus (term x y 1) (plus (term x y 2) (term x y 3)))
theorem scalar_val (x y : Row) : val (scalar x y) = overlap (vec x) (vec y) := by
  simp [scalar,term,val_add,val_mul,val_bar,overlap,vec,Fin.sum_univ_succ]

def good (X : Data) : Bool :=
  (List.finRange 24).all fun i => scalar (X i) (X i) != (0,0)
def orth (X Y Z : Data) : Bool :=
  (List.finRange 24).all fun i => (List.finRange 24).all fun j =>
    i == j || scalar (X i) (X j) == (0,0) ||
      scalar (Y i) (Y j) == (0,0) || scalar (Z i) (Z j) == (0,0)
theorem good_rows {X : Data} (h : good X = true) (i : Fin 24) : table X i ≠ 0 := by
  intro hz
  have hn := List.all_eq_true.mp h i (by simp)
  have hv : val (scalar (X i) (X i)) = 0 := by
    rw [scalar_val, show vec (X i) = 0 from hz]
    simp [overlap]
  simp [val_zero hv] at hn
theorem orth_rows {X Y Z : Data} (h : orth X Y Z = true) (i j : Fin 24) (ne : i ≠ j) :
    overlap (table X i) (table X j) * overlap (table Y i) (table Y j) *
      overlap (table Z i) (table Z j) = 0 := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp)
  simp [ne] at hh
  unfold table
  rw [← scalar_val, ← scalar_val, ← scalar_val]
  have hz : val (0,0) = 0 := by simp [val]
  rcases hh with (hx|hy)|hz' <;> simp_all only [mul_zero,zero_mul]

set_option maxHeartbeats 0
set_option maxRecDepth 32000
theorem checks : good first = true ∧ good second = true ∧ good third = true ∧
    orth first second third = true := by decide +kernel

-- Run the exhaustive tests in the kernel using the rows above directly.
theorem checkA : check 4 (jobs first second third) [] = true := by decide +kernel
theorem checkB : check 4 (jobs second third first) [] = true := by decide +kernel
theorem checkC : check 4 (jobs third first second) [] = true := by decide +kernel

end
end Certificate

open Certificate

theorem main : ∃ a b c : Factors,
    (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
    (∀ i j, i ≠ j →
      overlap (a i) (a j) * overlap (b i) (b j) * overlap (c i) (c j) = 0) ∧
    blocksCut a b c ∧ blocksCut b c a ∧ blocksCut c a b := by
  obtain ⟨a,b,c,h⟩ := checks
  refine ⟨table first, table second, table third,
    fun i => ⟨good_rows a i, good_rows b i, good_rows c i⟩,
    orth_rows h, blocked first second third ?_, blocked second third first ?_,
    blocked third first second ?_⟩
  · exact checkA
  · exact checkB
  · exact checkC

#print axioms main

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
