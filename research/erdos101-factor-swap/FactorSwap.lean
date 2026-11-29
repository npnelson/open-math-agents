import Mathlib.Tactic

namespace FactorSwap

abbrev Point := ℕ × ℕ

def dot (u v : ℕ) (a : Point) := u*a.1 + v*a.2
def gain (u v n : ℕ) (a : Point) := n - dot u v a
def total (xs : List Point) (u v n : ℕ) := (xs.map (gain u v n)).sum
def Dominates (xs ys : List Point) := ∀ u v n, total xs u v n ≤ total ys u v n

def pt (k a : ℕ) : Point := (a,k/a)
abbrev below (a b : Point) := a.1 ≤ b.1 ∧ a.2 ≤ b.2
abbrev mixBelow (l r : ℕ) (x y a : Point) :=
  l*x.1+r*y.1 ≤ (l+r)*a.1 ∧ l*x.2+r*y.2 ≤ (l+r)*a.2

inductive Rule where
  | s (a x : ℕ)
  | m (a b x y l r : ℕ)
  deriving DecidableEq

def src (k : ℕ) : Rule → List Point
  | .s a _ => [pt k a]
  | .m a b _ _ _ _ => [pt k a,pt k b]

def dst (h : ℕ) : Rule → List Point
  | .s _ x => [pt h x]
  | .m _ _ x y _ _ => [pt h x,pt h y]

def valid (k h : ℕ) : Rule → Bool
  | .s a x => decide (below (pt h x) (pt k a))
  | .m a b x y l r => decide (0<l+r ∧
      mixBelow l r (pt h x) (pt h y) (pt k a) ∧
      mixBelow r l (pt h x) (pt h y) (pt k b))

private theorem hinge_mix {l r x y a n : ℕ} (bound : l*x+r*y ≤ (l+r)*a) :
    (l+r)*(n-a) ≤ l*(n-x)+r*(n-y) := by
  have left := Nat.mul_le_mul_left l (show n ≤ x+(n-x) by omega)
  have right := Nat.mul_le_mul_left r (show n ≤ y+(n-y) by omega)
  rw [Nat.mul_sub]
  simp only [Nat.mul_add, Nat.add_mul] at *
  omega

private theorem linear_mix {l r : ℕ} {x y a : Point} (h : mixBelow l r x y a) (u v : ℕ) :
    l*dot u v x+r*dot u v y ≤ (l+r)*dot u v a := by
  have h1 := Nat.mul_le_mul_left u h.1
  have h2 := Nat.mul_le_mul_left v h.2
  unfold dot
  nlinarith only [h1,h2]

theorem rule_sound (k h : ℕ) (rule : Rule) (hv : valid k h rule = true) :
    Dominates (src k rule) (dst h rule) := by
  intro u v n
  cases rule with
  | s a x =>
    have hh : below (pt h x) (pt k a) := of_decide_eq_true hv
    simp only [total,src,dst,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,gain]
    exact Nat.sub_le_sub_left (Nat.add_le_add (Nat.mul_le_mul_left u hh.1)
      (Nat.mul_le_mul_left v hh.2)) n
  | m a b x y l r =>
    obtain ⟨hp,h1,h2⟩ : 0<l+r ∧ mixBelow l r (pt h x) (pt h y) (pt k a) ∧
        mixBelow r l (pt h x) (pt h y) (pt k b) := of_decide_eq_true hv
    have ha := hinge_mix (n:=n) (linear_mix h1 u v)
    have hb := hinge_mix (n:=n) (linear_mix h2 u v)
    rw [Nat.add_comm r l] at hb
    simp only [total,src,dst,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,gain]
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [ha,hb]

@[simp] theorem total_append (xs ys : List Point) (u v n : ℕ) :
    total (xs++ys) u v n = total xs u v n+total ys u v n := by simp [total]

private theorem combine (k h : ℕ) (rules : List Rule) (ok : rules.all (valid k h) = true) :
    Dominates (rules.flatMap (src k)) (rules.flatMap (dst h)) := by
  intro u v n
  induction rules with
  | nil => exact le_rfl
  | cons z zs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [List.flatMap_cons,total_append]
    exact Nat.add_le_add (rule_sound k h z ok.1 u v n) (ih ok.2)

def leftovers (ys used : List Point) := ys.filter fun x => !(used.contains x)

def accepted (k h : ℕ) (xs ys : List Point) (rules : List Rule) : Bool :=
  let used := rules.flatMap (dst h)
  rules.all (valid k h) && decide ((rules.flatMap (src k)).Perm xs) &&
    decide ((used ++ leftovers ys used).Perm ys)

theorem accepted_sound {k h : ℕ} {xs ys : List Point} {rules : List Rule}
    (ok : accepted k h xs ys rules = true) : Dominates xs ys := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro u v n
  have hs := (ok.1.2.map (gain u v n)).sum_eq
  have ht := (ok.2.map (gain u v n)).sum_eq
  change total _ u v n = total xs u v n at hs
  change total _ u v n = total ys u v n at ht
  rw [←hs,←ht,total_append]
  exact Nat.le_trans (combine k h rules ok.1.1 u v n) (Nat.le_add_right _ _)

def axis (p w : ℕ) : List Point :=
  (List.range w).map fun i => (p^i,p^(w-1-i))

def scale (a b : Point) : Point := (a.1*b.1,a.2*b.2)
def cross (xs ys : List Point) := xs.flatMap fun a => ys.map (scale a)

def grid (w h : ℕ) := cross (axis 2 w) (axis 3 h)
def replacement (w h : ℕ) := cross (grid (w-2) (h-1)) [(1,11),(11,1)]

abbrev Weight := ℕ → ℕ → ℕ
def eval (xs : List Point) (f : Weight) (u v : ℕ) :=
  (xs.map fun a => f (u*a.1) (v*a.2)).sum
abbrev strip (p w : ℕ) := eval (axis p w)

theorem eval_cross (xs ys : List Point) (f : Weight) (u v : ℕ) :
    eval (cross xs ys) f u v = eval xs (eval ys f) u v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [eval,cross,List.map_append,List.sum_append,scale,List.map_map,Function.comp_def,
      Nat.mul_assoc] at ih ⊢
    exact ih

theorem strip_eq (p w : ℕ) (f : Weight) (u v : ℕ) :
    strip p w f u v = ∑ i ∈ Finset.range w, f (u*p^i) (v*p^(w-1-i)) := by
  have ranges (g : ℕ → ℕ) (s : ℕ) : ((List.range s).map g).sum = ∑ i ∈ Finset.range s, g i := by
    induction s with
    | zero => simp
    | succ s ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  simp [strip,axis,eval,List.map_map,Function.comp_def,ranges]

private theorem strip_comm (p w q h : ℕ) (f : Weight) (u v : ℕ) :
    strip p w (strip q h f) u v = strip q h (strip p w f) u v := by
  simp only [strip_eq]
  rw [Finset.sum_comm]
  simp only [Nat.mul_right_comm u, Nat.mul_right_comm v]

private theorem strip_add (p a b : ℕ) (f : Weight) (u v : ℕ) :
    strip p (a+b) f u v =
      strip p a f u (v*p^b) + strip p b f (u*p^a) v := by
  simp only [strip_eq,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show a+b-1-i=b+(a-1-i) by omega,pow_add,Nat.mul_assoc]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [show a+b-1-(a+i)=b-1-i by omega,pow_add,Nat.mul_assoc]

private theorem strip_gap (p a d b : ℕ) (f : Weight) (u v : ℕ) :
    strip p a f u (v*p^(d+b)) + strip p b f (u*p^(a+d)) v ≤
      strip p (a+(d+b)) f u v := by
  rw [strip_add p a (d+b),strip_add p d b]
  simp only [pow_add,Nat.mul_assoc]
  omega

private theorem extend_strip (p m d : ℕ) (hm : 0<m) (hd : d≤m) (f g : Weight)
    (small : ∀ w, m≤w → w<2*m → ∀ u v, strip p w f u v ≤ strip p (w-d) g u v) :
    ∀ w, m≤w → ∀ u v, strip p w f u v ≤ strip p (w-d) g u v := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw u v
    by_cases hs : w<2*m
    · exact small w hw hs u v
    let b := w-m
    have hb : m≤b := by dsimp [b]; omega
    have hwb : m+b=w := by dsimp [b]; omega
    have ha := small m le_rfl (by omega) u (v*p^b)
    have hrest := ih b (by omega) hb (u*p^m) v
    have bound := strip_gap p (m-d) d (b-d) g u v
    rw [show d+(b-d)=b by omega,show m-d+d=m by omega,show m-d+b=w-d by omega] at bound
    calc
      strip p w f u v = strip p m f u (v*p^b)+strip p b f (u*p^m) v := hwb ▸ strip_add p m b f u v
      _ ≤ _ := le_trans (Nat.add_le_add ha hrest) bound

private def hinge (n : ℕ) : Weight := fun x y => n-(x+y)
private def lifted (n : ℕ) := eval [(1,11),(11,1)] (hinge n)

private theorem as_strips (w h u v n : ℕ) :
    total (grid w h) u v n = strip 2 w (strip 3 h (hinge n)) u v ∧
    total (replacement w h) u v n = strip 2 (w-2) (strip 3 (h-1) (lifted n)) u v := by
  change eval _ (hinge n) u v = _ ∧ eval _ (hinge n) u v = _
  simp [grid,replacement,eval_cross,strip,lifted]

/-- Tiling the exponent rectangle reduces all positive sizes to 24 fixed comparisons. -/
theorem extend_grid
    (base : ∀ w h, 6≤w → w<12 → 4≤h → h<8 → Dominates (grid w h) (replacement w h))
    (w h : ℕ) (hw : 6≤w) (hh : 4≤h) : Dominates (grid w h) (replacement w h) := by
  intro u v n
  have widths (b : ℕ) (hb : 4≤b) (hb' : b<8) :=
    extend_strip 2 6 2 (by decide) (by decide)
      (strip 3 b (hinge n)) (strip 3 (b-1) (lifted n))
      (fun a ha ha' s t => by
        rw [←(as_strips a b s t n).1,←(as_strips a b s t n).2]
        exact base a b ha ha' hb hb' s t n) w hw
  rw [(as_strips w h u v n).1,(as_strips w h u v n).2,strip_comm 2 w,strip_comm 2 (w-2)]
  apply extend_strip 3 4 1 (by decide) (by decide) _ _ _ h hh u v
  intro b hb hb' s t
  rw [strip_comm 3 b,strip_comm 3 (b-1)]
  exact widths b hb hb' s t

end FactorSwap
