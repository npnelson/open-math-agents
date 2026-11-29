import Mathlib

namespace FreeOrbitPlanes

abbrev Vec := Fin 8 → ℤ

def dot (x y : Vec) : ℤ := ∑ i, x i * y i

def base : Vec := ![9,8,-17,1,4,5,12,0]
def target : Vec := ![13,3,-16,1,4,5,12,0]
def normal : Vec := ![1,-1,-1,1,1,1,-1,-1]

def signedShuffle (x : Vec) : Vec := ![-x 2,-x 3,-x 6,x 5,x 7,x 0,x 1,-x 4]

def bridge (x : Vec) : Vec := signedShuffle (fun i => x i - (dot normal x / 4)*normal i)

private def pairs : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter (i < ·)).map (i, ·)

def rootAt (n : Fin 240) : Vec :=
  if n.val < 112 then
    let p := pairs[n.val/4]!
    fun j => if j = p.1 then (if n.val.testBit 1 then 2 else -2)
      else if j = p.2 then (if n.val.testBit 0 then 2 else -2) else 0
  else
    let hi := n.val-112
    let mask := 2*hi + (List.range 7).countP hi.testBit % 2
    fun j => if mask.testBit j.val then -1 else 1

def roots : List Vec := List.ofFn rootAt

def markers : List Vec :=
  [![1,1,-1,1,-1,1,1,1], ![2,0,0,0,0,0,2,0],
   ![2,0,0,0,2,0,0,0], ![2,0,-2,0,0,0,0,0]]

def signature (tests : List Vec) (r : Vec) := tests.map (dot r)

def forced (tests : List Vec) : List Vec → Prop
  | [] => True
  | m :: ms =>
    roots.filter (fun r => signature tests r == signature tests m) = [m] ∧
      forced (m :: tests) ms

instance (tests ms : List Vec) : Decidable (forced tests ms) := by
  induction ms generalizing tests with
  | nil => unfold forced; infer_instance
  | cons m ms ih => unfold forced; haveI := ih (m :: tests); infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem root_certificate :
    roots.length = 240 ∧ bridge base = target ∧
    forced [base] markers ∧ (roots.map (signature (markers.reverse ++ [base]))).Nodup := by
  decide

private theorem fix_forced (f : Vec → Vec) (maps : ∀ r ∈ roots, f r ∈ roots)
    (iso : ∀ x ∈ roots, ∀ y ∈ roots, dot (f x) (f y) = dot x y)
    (tests ms : List Vec) (force : forced tests ms)
    (fixed : ∀ r ∈ roots, ∀ x ∈ tests, dot (f r) x = dot r x) :
    ∀ r ∈ roots, ∀ x ∈ ms.reverse ++ tests, dot (f r) x = dot r x := by
  induction ms generalizing tests with
  | nil => simpa using fixed
  | cons m ms ih =>
    obtain ⟨single, tail⟩ := force
    have m_mem : m ∈ roots := by
      have hm : m ∈ roots.filter (fun r => signature tests r == signature tests m) := by simp [single]
      exact (List.mem_filter.mp hm).1
    have sig : signature tests (f m) = signature tests m := by
      apply List.map_congr_left
      intro y hy
      exact fixed m m_mem y hy
    have fm : f m = m := by
      have h : f m ∈ roots.filter (fun r => signature tests r == signature tests m) :=
        List.mem_filter.mpr ⟨maps m m_mem, by simp [sig]⟩
      simpa [single] using h
    have next : ∀ r ∈ roots, ∀ x ∈ m :: tests, dot (f r) x = dot r x := by
      intro r hr y hy
      rcases List.mem_cons.mp hy with heq | hy
      · subst y
        simpa only [fm] using iso r hr m m_mem
      · exact fixed r hr y hy
    simpa using ih (m :: tests) tail next

/-- An orthogonal root symmetry that fixes the base fixes every root. -/
theorem root_rigidity (f : Vec → Vec) (maps : ∀ r ∈ roots, f r ∈ roots)
    (iso : ∀ x ∈ roots, ∀ y ∈ roots, dot (f x) (f y) = dot x y)
    (hv : ∀ r ∈ roots, dot (f r) base = dot r base) :
    ∀ r ∈ roots, f r = r := by
  have fixed := fix_forced f maps iso [base] markers root_certificate.2.2.1 (by simpa)
  have inj := List.inj_on_of_nodup_map root_certificate.2.2.2
  intro r hr
  apply inj (maps r hr) hr
  apply List.map_congr_left
  intro y hy
  exact fixed r hr y hy

/-- Right multiplication on the finite group permutes the coordinate words.
Freeness and a scalar function separating the orbit make the letters distinct. -/
theorem free_orbit_letters {G X A : Type*} [Group G] [MulAction G X]
    (v : X) (tag : X → A) (free : Function.Injective (fun g : G => g • v))
    (sep : Set.InjOn tag (MulAction.orbit G v)) (h : G) :
    Function.Injective (fun g : G => tag (g • (h • v))) ∧
      ∃ p : Equiv.Perm G, ∀ g : G, tag (g • (h • v)) = tag ((p g) • v) := by
  constructor
  · intro g k eq
    simp only [← mul_smul] at eq
    exact mul_right_cancel (free (sep ⟨g*h,rfl⟩ ⟨k*h,rfl⟩ eq))
  · exact ⟨Equiv.mulRight h, fun g => (congrArg tag (mul_smul g h v)).symm⟩

def params : Fin 24 → ℤ × ℤ :=
  ![(9,8),(9,-17),(8,9),(8,-17),(-17,9),(-17,8),
    (-9,-8),(-9,17),(-8,-9),(-8,17),(17,-9),(17,-8),
    (13,3),(13,-16),(3,13),(3,-16),(-16,13),(-16,3),
    (-13,-3),(-13,16),(-3,-13),(-3,16),(16,-13),(16,-3)]

def point (x y : ℤ) : Vec := ![x,y,-x-y,1,4,5,12,0]

theorem plane_points : Function.Injective params ∧
    ∀ i, dot (point (params i).1 (params i).2) (point (params i).1 (params i).2) = 620 := by
  constructor
  · intro i j; exact (by decide : ∀ i j, params i = params j → i = j) i j
  · decide

def tripleOrder : Fin 6 → Fin 3 → Fin 8 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

def twist (k : Fin 6) (s : ℤ) (x : Vec) : Vec :=
  let t := tripleOrder k
  ![s*x (t 0),s*x (t 1),s*x (t 2),x 3,x 4,x 5,x 6,s*x 7]

def move (i : Fin 24) (x : Vec) : Vec :=
  twist ⟨i.val % 6, by omega⟩ (if i.val / 6 % 2 = 0 then 1 else -1)
    (if i.val < 12 then x else bridge x)

private theorem twist_iso (k : Fin 6) (s : ℤ) (hs : s = 1 ∨ s = -1) (x y : Vec) :
    dot (twist k s x) (twist k s y) = dot x y := by
  rcases hs with rfl | rfl <;> fin_cases k <;>
    simp [dot, twist, tripleOrder, Fin.sum_univ_succ] <;> ring

private theorem shuffled_iso (x y : Vec) : dot (signedShuffle x) (signedShuffle y) = dot x y := by
  simp [dot, signedShuffle, Fin.sum_univ_succ]
  ring

private theorem subtract_normal (x y : Vec) (q s : ℤ)
    (hx : dot normal x = 4*q) (hy : dot normal y = 4*s) :
    dot (fun i => x i-q*normal i) (fun i => y i-s*normal i) = dot x y := by
  simp [dot, normal, Fin.sum_univ_succ] at *
  linear_combination -s*hx - q*hy

private theorem bridge_iso (x y : Vec) (hx : 4 ∣ dot normal x) (hy : 4 ∣ dot normal y) :
    dot (bridge x) (bridge y) = dot x y := by
  rw [bridge, bridge, shuffled_iso]
  apply subtract_normal <;> omega

/-- Position in the displayed root list. In the sign-vector part exactly one
mask in each consecutive pair has even parity. -/
private def locate (x : Vec) : ℕ :=
  if x 0 = 1 ∨ x 0 = -1 then
    112 + ∑ j : Fin 7, if x j.succ < 0 then 2^j.val else 0
  else
    let nz := (List.finRange 8).filter (fun j => x j ≠ 0)
    let i := nz[0]!
    let j := nz[1]!
    4*(i.val*(15-i.val)/2 + (j.val-i.val-1)) +
      (if x i > 0 then 2 else 0) + (if x j > 0 then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem moves_certificate :
    (∀ i, move i base = point (params i).1 (params i).2) ∧
    (∀ r ∈ roots, 4 ∣ dot normal r) ∧
    (∀ i : Fin 24, ∀ r ∈ roots, move i r ∈ roots) := by
  refine ⟨by decide, by decide, ?_⟩
  let index := fun r => (⟨locate r % 240, by omega⟩ : Fin 240)
  have hit : ∀ (i : Fin 24) (j : Fin 240),
      rootAt (index (move i (rootAt j))) = move i (rootAt j) := by decide
  intro i r hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  exact List.mem_ofFn.mpr ⟨_,hit i j⟩

theorem moves_preserve (i : Fin 24) (x y : Vec)
    (hx : 4 ∣ dot normal x) (hy : 4 ∣ dot normal y) :
    dot (move i x) (move i y) = dot x y := by
  unfold move
  rw [twist_iso _ _ (by split <;> simp)]
  split <;> simp_all [bridge_iso]

/-- With positive slopes, a common maximal letter is attained only on a
supporting level. Counting those levels bounds the size of the configuration. -/
theorem direction_cap {X I D : Type*} [Fintype D] (P : Finset X) (hp : P.Nonempty)
    (proj : D → X → ℝ) (dir : I → D) (a c : I → ℝ) (pos : ∀ i, 0 < a i) (M : ℝ)
    (upper : ∀ x ∈ P, ∀ i, c i + a i * proj (dir i) x ≤ M)
    (attain : ∀ x ∈ P, ∃ i, c i + a i * proj (dir i) x = M)
    (cap : ∀ (d : D) (t : ℝ), (P.filter (fun x => proj d x = t)).card ≤ 2) :
    P.card ≤ 2 * Fintype.card D := by
  classical
  let faces := fun d => P.filter (fun x => proj d x = P.sup' hp (proj d))
  have cover : P ⊆ Finset.univ.biUnion faces := by
    intro x hx
    obtain ⟨i, hi⟩ := attain x hx
    refine Finset.mem_biUnion.mpr ⟨dir i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    apply le_antisymm (P.le_sup' _ hx)
    apply Finset.sup'_le
    intro y hy
    have h := upper y hy i
    rw [← hi] at h
    exact (mul_le_mul_iff_right₀ (pos i)).mp (le_of_add_le_add_left h)
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ : D, 2 := Finset.sum_le_sum fun d _ => cap d _
    _ = _ := by simp [Nat.mul_comm]

abbrev Root := {r : Vec // r ∈ roots}

instance : Fintype Root := Fintype.ofFinset roots.toFinset (fun _ => List.mem_toFinset)

def symmetries : Subgroup (Equiv.Perm Root) where
  carrier := {g | ∀ r s : Root, dot (g r).1 (g s).1 = dot r.1 s.1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := fun r s => (hg (h r) (h s)).trans (hh r s)
  inv_mem' {g} hg := by
    intro r s
    simpa using (hg (g.symm r) (g.symm s)).symm

abbrev G := ↥symmetries

private def reindex (g : G) (r : Root) : Root := g.val r

private theorem free_profile :
    Function.Injective (fun g : G => fun r : Root => dot (reindex g r).1 base) := by
  intro g h eq
  let k := h * g⁻¹
  let f := fun r : Vec => if hr : r ∈ roots then (reindex k ⟨r,hr⟩).1 else r
  have fixed := root_rigidity f (by intro r hr; simpa [f,hr] using (reindex k ⟨r,hr⟩).2)
    (by intro x hx y hy; simpa [f,hx,hy,reindex] using k.property ⟨x,hx⟩ ⟨y,hy⟩)
    (by
      intro r hr
      have e := congrFun eq (g.val.symm ⟨r,hr⟩)
      simpa [f,hr,k,reindex] using e.symm)
  apply Subtype.ext
  apply Equiv.ext
  intro r
  apply Subtype.ext
  have e := fixed (g.val r).1 (g.val r).2
  simpa [f, (g.val r).2, k,reindex] using e.symm

private def coordinateMap (i : Fin 24) (r : Root) : Root :=
  ⟨move i r.1, moves_certificate.2.2 i r.1 r.2⟩

private theorem dot_ext (x y : Vec) (xx : dot x x = dot x y) (yy : dot y y = dot x y) :
    x = y := by
  have zero : ∑ i, (x i-y i)^2 = 0 := by
    simp only [dot] at xx yy
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [sq, mul_assoc, ← Finset.mul_sum, xx, yy]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i-y i))).mp zero
  funext i
  have := hz i (Finset.mem_univ i)
  nlinarith

private noncomputable def transport (i : Fin 24) : G := by
  let t := coordinateMap i
  have iso (r s : Root) : dot (t r).1 (t s).1 = dot r.1 s.1 :=
    moves_preserve i _ _ (moves_certificate.2.1 _ r.2) (moves_certificate.2.1 _ s.2)
  have inj : Function.Injective t := by
    intro r s e
    apply Subtype.ext
    apply dot_ext
    · rw [← iso r r, ← iso r s, e]
    · rw [← iso s s, ← iso r s, e]
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj), iso⟩

private theorem transport_color (i : Fin 24) (r : Root) :
    dot (reindex (transport i) r).1 (point (params i).1 (params i).2) = dot r.1 base := by
  change dot (move i r.1) _ = _
  rw [← moves_certificate.1 i]
  exact moves_preserve i _ _ (moves_certificate.2.1 _ r.2) (by decide)

private def encode : List Root → (Root → ℤ) → ℤ
  | [], _ => 0
  | r :: rs, f => 64 + f r + 128 * encode rs f

private theorem read_digits (rs : List Root) (f g : Root → ℤ)
    (hf : ∀ r, -64 ≤ f r ∧ f r < 64) (hg : ∀ r, -64 ≤ g r ∧ g r < 64)
    (eq : encode rs f = encode rs g) : ∀ r ∈ rs, f r = g r := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [encode] at eq
    have tail : encode rs f = encode rs g := by
      have := hf r
      have := hg r
      omega
    have head : f r = g r := by omega
    simpa using And.intro head (ih tail)

private theorem digit_bound (rs : List Root) (f : Root → ℤ)
    (hf : ∀ r, -64 ≤ f r ∧ f r < 64) :
    0 ≤ encode rs f ∧ encode rs f < 128^rs.length := by
  induction rs with
  | nil => simp [encode]
  | cons r rs ih =>
    have := hf r
    simp only [encode, List.length_cons, pow_succ]
    omega

def readWord (z : Vec) (g : G) : ℤ := encode roots.attach (fun r => dot (reindex g r).1 z)

set_option maxRecDepth 10000 in
private theorem bounds : ∀ i : Fin 24, ∀ r ∈ roots,
    -64 ≤ dot r (point (params i).1 (params i).2) ∧ dot r (point (params i).1 (params i).2) < 64 :=
  by decide

private theorem base_bounds (r : Root) : -64 ≤ dot r.1 base ∧ dot r.1 base < 64 :=
  bounds 0 r.1 r.2

theorem distinct_letters : Function.Injective (readWord base) := by
  intro g h eq
  apply free_profile
  funext r
  exact read_digits roots.attach _ _ (fun t => base_bounds (reindex g t))
    (fun t => base_bounds (reindex h t)) eq r (List.mem_attach _ _)

private theorem same_letters (i : Fin 24) (g : G) :
    readWord (point (params i).1 (params i).2) g = readWord base ((transport i)⁻¹*g) := by
  apply congrArg (encode roots.attach)
  funext r
  simpa [reindex] using transport_color i ((transport i).val.symm (g.val r))

private theorem distinct_words :
    Function.Injective (fun i => readWord (point (params i).1 (params i).2)) := by
  intro i j eq
  have h := read_digits roots.attach _ _
    (fun t : Root => bounds i t.1 t.2) (fun t : Root => bounds j t.1 t.2) (congrFun eq 1)
  let a : Root := ⟨![2,0,0,0,0,0,0,2],by decide⟩
  let b : Root := ⟨![0,2,0,0,0,0,0,2],by decide⟩
  have ha := h a (List.mem_attach _ _)
  have hb := h b (List.mem_attach _ _)
  simp [a,b,dot,point,Fin.sum_univ_succ] at ha hb
  exact plane_points.1 (Prod.ext (by omega) (by omega))

private theorem digits_affine (rs : List Root) (g : G) (x y : ℤ) :
    let f := fun a b => encode rs (fun r => dot (reindex g r).1 (point a b))
    f x y = f 0 0 + x * (f 1 0 - f 0 0) + y * (f 0 1 - f 0 0) := by
  induction rs with
  | nil => simp [encode]
  | cons r rs ih =>
    dsimp only at ih ⊢
    simp only [encode]
    rw [ih]
    simp [dot, point, Fin.sum_univ_succ]
    ring

/-- Twenty-four distinct permutations of a consecutive alphabet, all in the
affine image of the same two integer parameters. The large explicit threshold
here uses the 240 root scores as digits. -/
theorem twenty_four_coplanar (d : ℕ) (hd : 128^240 ≤ d) :
    ∃ w : Fin 24 → Equiv.Perm (Fin d), Function.Injective w ∧
      ∀ j : Fin d, ∃ c u v : ℤ, ∀ i : Fin 24,
        ((w i j).val : ℤ) = c + (params i).1*u + (params i).2*v := by
  classical
  have limits (g : G) : 0 ≤ readWord base g ∧ readWord base g < (128 : ℤ)^240 := by
    simpa only [readWord, List.length_attach, root_certificate.1] using
      digit_bound roots.attach _ (fun r => base_bounds (reindex g r))
  let e : G ↪ Fin d :=
    { toFun := fun g => ⟨(readWord base g).toNat, by
        have h : readWord base g < (d : ℤ) :=
          (limits g).2.trans_le (by exact_mod_cast hd)
        have := (limits g).1
        omega⟩
      inj' := by
        intro g h he
        apply distinct_letters
        have k := congrArg Fin.val he
        change (readWord base g).toNat = (readWord base h).toNat at k
        have := (limits g).1
        have := (limits h).1
        omega }
  let w := fun i => (Equiv.mulLeft ((transport i)⁻¹)).viaEmbedding e
  have active (i) (g) :
      ((w i (e g)).val : ℤ) = readWord (point (params i).1 (params i).2) g := by
    rw [same_letters]
    dsimp only [w]
    rw [Equiv.Perm.viaEmbedding_apply]
    exact Int.toNat_of_nonneg (limits _).1
  refine ⟨w, ?_, ?_⟩
  · intro i j eq
    apply distinct_words
    funext g
    exact (active i g).symm.trans ((congrArg (fun p : Equiv.Perm (Fin d) => ((p (e g)).val : ℤ)) eq).trans (active j g))
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨g,rfl⟩ := hj
      refine ⟨readWord (point 0 0) g, readWord (point 1 0) g - readWord (point 0 0) g,
        readWord (point 0 1) g - readWord (point 0 0) g, ?_⟩
      intro i
      rw [active]
      exact digits_affine roots.attach g _ _
    · refine ⟨j.val, 0, 0, fun i => ?_⟩
      simp [w, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hj]

end FreeOrbitPlanes
