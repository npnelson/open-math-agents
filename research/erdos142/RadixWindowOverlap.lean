import RadixFiveWindow

/-! A dual certificate for two overlapping five-digit windows inside six
digits. Coefficients are integers. Each table entry packs 27 three-bit prices
in increasing word-index order. The independent checker reconstructs the
middle prices from the positive endpoint prices and all admissible paths. -/

namespace Erdos142.RadixPaths.FiveWindow.Overlap
open Finset

private def packed (a : List ℕ) (i : ℕ) : ℕ := ((a[i/27]?.getD 0) >>> (3*(i%27)))%8
private def endpointPrice (index : ℕ) := packed
  [1035378855872769390804992, 340600687080572838739968, 345407410488062743937024, 1035378855872769390804992, 33554432, 54043195528445952, 50331648, 54043195528445952, 54043195796882651, 1035378855872769390804992, 50331648, 54043195528445952, 50331648, 0] (min index (728-index))
private def middlePrice (e : Fin 2) (index : ℕ) := packed
  [844424930131968, 77577783046410459938816, 3221225472, 77577783046410457841664, 78905948619717547655168, 2573487635955712, 844424930131968, 720575943600626192, 3221225472, 77577783046410453647360, 78905948619717547655168, 2573488707600384, 77577783046410457841664, 78905948619717547655168, 76959821387303787429888, 77577783046410453647360, 720575943600616976, 3225419776, 844424930131968, 77577783046410459938816, 3221225472, 435481999663178768, 720575943600626192, 576460755524761104, 844424930131968, 720575943600616976, 3221225472] (if e=0 then index else 728-index)

private def ep (v : Word 6 3) := endpointPrice (code v)
private def mp (e : Fin 2) (v : Word 6 3) := middlePrice e (code v)

/-- Number of five-digit windows with an interval of discrepancy at least three. -/
def exceptions (e : Fin 2) (w : Word 6 6) : ℕ :=
  excursion e (fun i : Fin 5 => w i.castSucc) +
  excursion (next e (w 0)) (fun i : Fin 5 => w i.succ)

private def valid (e : Fin 2) (w : Word 6 6) : Prop :=
  ep (output 0 e w)+ep (output 2 e w) ≤ mp e (output 1 e w)+3*exceptions e w
private structure Half where
  carry : Fin 2
  x : ℕ
  y : ℕ
  z : ℕ
  d₀ : ℤ
  d₁ : ℤ
  d₂ : ℤ
  deriving DecidableEq

private def semantic (e : Fin 2) (a b c : Fin 6) : Half :=
  let w : Word 3 6 := ![a,b,c]
  let x := output 0 e w
  let z := output 2 e w
  let d (i : Fin 3) := (x i).val-((z i).val : ℤ)
  ⟨finish e w,code x,code (output 1 e w),code z,d 0,d 1,d 2⟩

/-- Each 25-bit record stores the outgoing carry, three ternary word indices,
and the three signed digit differences translated by two. -/
private def half (e : Fin 2) (a b c : Fin 6) : Half :=
  let rows : List ℕ := [2390807740796175847881068767406410884755867855810721551119717192148557156921001383290498540133893103036531603740746126946468437238667124957675501546835401494712360642242761522673906339190877734813021009863179745310630100157898884936398505294827592349269977849718447853568,
   2419187470573709801747757501535921197290006933684080156277953037689208180215891055164198391799405384725391463943960593186211511415121950156651134288864936894960557979659550340709786467365134470084092233347659994640793145901171267861860269134158998348253949146956313036818,
   2447567200351243755614446235665431509824146011557438761436188883229859203510780727037898243464917666414251324147175059425954585591576775355626767030894472295208755317076339158745666595539391205355163456832140243970956191644443650787322032973490404347237920444194178220068,
   2398832789735558350889791486804776003387076581883925965291945217653375936396033155736484099155605845151258610062716551689656837767034663080470336892371706671596660897282360939583264791231369116220407650193330824559796162725871319960544128558298196154626567684351913447057,
   2427212519513092304756480220934286315921215659757284570450181063194026959690922827610183950821118126840118470265931017929399911943489488279445969634401242071844858234699149757619144919405625851491478873677811073889959208469143702886005892397629602153610538981589778630307,
   2423980319184082442894126333359209940266755412226380932270253586227762267535110026715877042030973819025771798232039188888934369350477002653905749039258641208237220112323824729141594730592276871380648191184792921053082393964437972024368351283736652225800763735367678612068,
   2443726258491562194260793392454514963934343472348579906800400245307785744518216029602128775654516483937097994807122243762275672959691796247754022580228472837772447294126977112778335442247636414646867776235122745183515887095202019120056918216688443859103227067825385637557,
   2415346528714028240394104658325004651400204394475221301642164399767134721223326357728428923989004202248238134603907777522532598783236971048778389838198937437524249956710188294742455314073379679375796552750642495853352841351929636194595154377357037860119255770587520454307,
   2386966798936494286527415924195494338866065316601862696483928554226483697928436685854729072323491920559378274400693311282789524606782145849802757096169402037276052619293399476706575185899122944104725329266162246523189795608657253269133390538025631861135284473349655271057,
   2435701209552179691252070673056149845303134746275375492628172219802966965043184257156143216632803741822370988485151819019087272431324258124959187234692167660888147039087377695868976990207145033239481135904971665934349824527229584095911294953217840053746637233191920044068,
   2407321479774645737385381938926639532768995668402016887469936374262315941748294585282443364967291460133511128281937352779344198254869432925983554492662632260639949701670588877833096862032888297968409912420491416604186778783957201170449531113886434054762665935954054860818,
   2410553680103655599247735826501715908423455915932920525649863851228580633904107386176750273757435767947857800315829181819809740847881918551523775087805233124247587824045913906310647050846237278079240594913509569441063593288662932032087072227779383982572441182176154879057]
  let t := (rows[e.val*6+a.val]?.getD 0) >>> (25*(6*b.val+c.val))
  let d (i : ℕ) := (((t >>> i)%8 : ℕ) : ℤ)-2
  ⟨Fin.ofNat 2 t,(t >>> 1)%32,(t >>> 6)%32,(t >>> 11)%32,d 16,d 19,d 22⟩

set_option maxRecDepth 100000 in
private theorem half_eq : ∀ e a b c, half e a b c=semantic e a b c := by decide +kernel

private def prepend (d : ℤ) (r : ℤ × ℤ) : ℤ × ℤ := (min 0 (d+r.1),max 0 (d+r.2))
private def bad (a b c d j : ℤ) : ℕ :=
  let t := prepend a (prepend b (prepend c (prepend d (prepend j (0,0)))))
  if t.2-t.1 ≥ 3 then 1 else 0

private def pairValid (e : Fin 2) (s t : Half) : Prop :=
  endpointPrice (27*s.x+t.x)+endpointPrice (27*s.z+t.z) ≤ middlePrice e (27*s.y+t.y)+
    3*(bad s.d₀ s.d₁ s.d₂ t.d₀ t.d₁+bad s.d₁ s.d₂ t.d₀ t.d₁ t.d₂)
private instance (e : Fin 2) (s t : Half) : Decidable (pairValid e s t) := by
  unfold pairValid; infer_instance

private def paid (v m a b : ℕ) : Bool :=
  if v = 0 then true else if v ≤ m then true else if v ≤ m+3*a then true else decide (v ≤ m+3*(a+b))
private lemma paid_sound {v m a b : ℕ} (h : paid v m a b=true) : v ≤ m+3*(a+b) := by
  unfold paid at h
  split_ifs at h <;> simp_all <;> omega

private def certified (e : Fin 2) (s t : Half) : Bool :=
  paid (endpointPrice (27*s.x+t.x)+endpointPrice (27*s.z+t.z)) (middlePrice e (27*s.y+t.y))
    (bad s.d₀ s.d₁ s.d₂ t.d₀ t.d₁) (bad s.d₁ s.d₂ t.d₀ t.d₁ t.d₂)

private lemma join_code (v : Word 6 3) :
    code v=27*code ![v 0,v 1,v 2]+code ![v 3,v 4,v 5] := by
  change (v 0).val*243+((v 1).val*81+((v 2).val*27+((v 3).val*9+((v 4).val*3+((v 5).val*1+0)))))=_
  change _=27*((v 0).val*9+((v 1).val*3+((v 2).val*1+0)))+((v 3).val*9+((v 4).val*3+((v 5).val*1+0)))
  omega

private lemma combine (e : Fin 2) (a b c d j k : Fin 6)
    (h : pairValid e (half e a b c) (half (half e a b c).carry d j k)) :
    valid e ![a,b,c,d,j,k] := by
  simp only [half_eq] at h
  unfold valid ep mp
  rw [join_code (output 0 _ _),join_code (output 2 _ _),join_code (output 1 _ _)]
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem prices (e : Fin 2) (w : Word 6 6) : valid e w := by
  have all : ∀ (e : Fin 2) (a b c d j k : Fin 6),
      certified e (half e a b c) (half (half e a b c).carry d j k)=true := by
    intro e a b
    fin_cases e <;> fin_cases a <;> fin_cases b <;> (as_aux_lemma => decide +kernel)
  have rep : w=![w 0,w 1,w 2,w 3,w 4,w 5] := by funext i; fin_cases i <;> rfl
  exact rep.symm ▸ combine e _ _ _ _ _ _ (paid_sound (all e (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)))

set_option maxRecDepth 100000 in
private theorem totals : (∑ v : Word 6 3,ep v)=210 ∧ ∀ e,(∑ v : Word 6 3,mp e v)=381 := by decide +kernel

private lemma integrate {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (p : I → ℝ) (F : I → V) (c g : V → ℝ) (h : ∀ v,(∑ i,if F i=v then p i else 0)=c v) :
    (∑ i,p i*g (F i))=∑ v,c v*g v := by
  simp_rw [←h,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
  simp [ite_mul]

/-- The two windows together have expected exception count at least 13/729.
A single window in isolation can attain 1/243. -/
theorem mass {I : Type*} [Fintype I] (w : I → Word 6 6) (e : I → Fin 2)
    (p : I → ℝ) (hp : ∀ i,0≤p i) (c : Fin 2 → ℝ)
    (middle : ∀ v : Fin 2 × Word 6 3,
      (∑ i, if (e i,output 1 (e i) (w i))=v then p i else 0)=c v.1)
    (ends : ∀ r : Fin 3, r=0 ∨ r=2 → ∀ v : Word 6 3,
      (∑ i, if output r (e i) (w i)=v then p i else 0)=c 0+c 1) :
    13*(c 0+c 1) ≤ ∑ i,p i*(exceptions (e i) (w i) : ℝ) := by
  have endCount (r : Fin 3) (hr : r=0 ∨ r=2) := integrate p (fun i => output r (e i) (w i))
    (fun _ => c 0+c 1) (fun v => (ep v : ℝ)) (ends r hr)
  have x := endCount 0 (Or.inl rfl); have z := endCount 2 (Or.inr rfl)
  have m := integrate p (fun i => (e i,output 1 (e i) (w i))) (fun v => c v.1)
    (fun v => (mp v.1 v.2 : ℝ)) middle
  rw [Fintype.sum_prod_type,Fin.sum_univ_two] at m
  simp only [←mul_sum,←Nat.cast_sum,totals.1,totals.2] at x z m
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (show (ep (output 0 (e i) (w i)) : ℝ)+ep (output 2 (e i) (w i)) ≤
      mp (e i) (output 1 (e i) (w i))+3*(exceptions (e i) (w i) : ℝ) by
        exact_mod_cast prices (e i) (w i)) (hp i))
  simp only [mul_add,sum_add_distrib,show ∀ a b : ℝ,a*(3*b)=3*(a*b) by intros; ring,←mul_sum] at h
  norm_num at x z m
  linarith

end Erdos142.RadixPaths.FiveWindow.Overlap
