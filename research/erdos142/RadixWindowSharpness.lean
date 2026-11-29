import RadixFiveWindow

/-! Exact integer witnesses for the first incompatible window length and the
sharp exception probability. Each pair of entries gives equiprobable paths for
one middle word at incoming carry zero. The low-order base-six digit selects
the first row of the crossing. Reflection and endpoint swap give four copies. -/

namespace Erdos142.RadixPaths.FiveWindow

private def fourRows : List ℕ :=
  [294,43,1153,1153,906,876,613,613,1272,1272,840,1045,984,984,1200,1200,
   331,331,282,318,1146,1146,750,750,427,427,1291,1291,1074,1074,1003,1003,
   1254,1254,390,139,595,595,1243,1243,1027,1027,1068,852,1284,1284,420,420,
   919,883,1135,1135,235,235,227,227,1121,1121,875,875,191,407,1265,1271,
   1049,839,1013,983,1229,1229,119,119,287,287,1115,1151,899,719,431,431,
   1295,1295,863,863,1007,1007,1223,1223,143,143,131,131,1247,1211,1031,995,
   1067,1067,1283,1283,203,203,923,923,1103,1103,455,455,279,279,1143,1143,
   927,705,639,639,1281,1281,849,849,1035,1035,1251,1251,381,381,393,393,
   1221,1221,789,789,861,861,1293,1293,429,429,717,897,1113,1113,69,69,
   585,585,1227,1227,765,981,1047,1047,1269,1269,189,189,909,909,1155,1155,
   441,75]

private def fiveRows : List ℕ :=
  [3024,3024,6924,6924,5262,4332,1153,1153,7572,7572,5016,6271,5905,5905,7356,7351,
   2197,2167,2784,2784,7098,7093,4506,4501,3853,2563,7752,7752,5160,5160,4938,4933,
   7320,7320,2136,2136,3606,3606,7459,7459,6163,6163,6409,6409,7705,7705,2521,2521,
   5515,5515,6841,6841,1627,1627,1543,1543,6582,6582,4386,5251,3738,1182,7662,7662,
   6330,5070,4638,4638,7230,7230,2191,715,3018,3018,6906,6907,4530,4315,2587,2587,
   7771,7771,6474,6474,4962,4962,7339,7339,859,859,3630,2299,7483,7483,4710,4710,
   6438,6438,7734,7734,2550,2550,5539,5539,6619,6619,1435,1435,1423,1423,6859,6859,
   5563,5563,1207,1207,7692,7723,6432,6427,6216,6211,7507,7507,2323,2323,852,852,
   7548,7332,4740,4740,5172,5172,7764,7764,2580,2580,5604,4308,6900,6900,1716,1716,
   2215,2215,7363,7363,4591,4591,6324,5028,7620,7579,3691,3691,5460,5460,6715,6715,
   2647,2647,1523,1523,6707,6707,5261,5261,3713,2453,7571,7571,5045,5045,6059,5879,
   7355,7355,1991,695,407,407,6881,7097,5375,5375,2567,2567,7745,7751,6449,5159,
   6023,6023,7319,7319,2135,2135,2309,797,7463,7463,6167,6167,6413,6413,7709,7709,
   2525,2525,5519,5519,6845,6845,1415,1415,1367,287,6551,6767,4175,4175,2447,2447,
   7631,7631,5039,5039,5903,5903,7379,7379,2015,719,1727,1727,6911,6911,5399,5399,
   1295,2591,7775,7775,5183,5183,4751,4751,7343,7343,2159,2159,2303,3599,7487,7271,
   4679,5975,6407,6407,7703,7703,1223,1223,4247,4247,6623,6623,359,359,1427,1427,
   7079,6611,5567,5567,2507,2507,7691,7691,6395,6395,5963,5963,7511,7511,3587,3587,
   2363,3659,7331,7331,6251,6251,5171,5171,7763,7763,2579,2579,4307,5387,6899,6683,
   2795,1499,2219,3515,7367,7367,6107,5891,5027,6287,7619,7619,3695,3695,5459,5459,
   6539,6539,455,455,1533,1353,6717,6717,4383,5241,3735,3735,7623,7581,5067,5067,
   4815,4815,7227,7227,705,705,1497,1497,6903,7119,5385,5385,2583,2583,7767,7767,
   6471,5169,4959,4959,7551,7329,3657,3657,2289,2289,7473,7509,6219,6177,6435,5139,
   7731,7731,2547,1209,4275,4485,7077,6861,597,2973,609,609,7089,7089,5577,5577,
   1221,1221,7701,7701,6405,6405,5973,5973,7521,7521,789,789,861,2157,7557,7557,
   4749,4749,6477,6477,7773,7773,2589,2589,4317,4317,6909,6909,2805,2805,3525,2193,
   7377,7377,6081,6081,5037,5037,7629,7629,3705,3705,5253,5253,6549,6729,2661,1365,
   585,585,7065,6843,5301,5301,2523,2523,7707,7707,5115,5115,4905,4683,7497,7461,
   2313,3603,2349,837,7317,7527,6231,6231,5157,5157,7749,7749,2565,1269,4503,4503,
   6879,6879,2991,2991,2205,693,7353,7383,5877,5877,6273,6273,7569,7569,3711,3711,
   5445,5439,6525,6555,2847,2847]

private def rowWord (n k : ℕ) : Word n 6 :=
  fun i => ⟨k / 6^i.val % 6, Nat.mod_lt _ (by decide)⟩

private def swap : Fin 6 → Fin 6 := ![2,1,0,4,3,5]

private def records (n : ℕ) (rows : List ℕ) : List (Fin 2 × Word n 6) :=
  rows.flatMap fun k =>
    let w := rowWord n k
    [(0,w),(0,swap ∘ w),(1,w),(1,swap ∘ w)]

private def ordered : ℕ → List ℕ → List ℕ
  | 0,l => l
  | n+1,l =>
    let part (d : ℕ) := ordered n (l.filter (fun a => a/3^n%3==d))
    part 0 ++ part 1 ++ part 2

private lemma ordered_count (n : ℕ) (l : List ℕ) (a : ℕ) :
    (ordered n l).count a=l.count a := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have parts (d : ℕ) : (l.filter (fun x => x/3^n%3==d)).count a =
        if a/3^n%3=d then l.count a else 0 := by
      split_ifs with h
      · exact List.count_filter (by simpa using h)
      · apply List.count_eq_zero.mpr; simp [h]
    simp only [ordered,List.count_append,ih,parts]
    have lt := Nat.mod_lt (a/3^n) (by decide : 0<3)
    have h : a/3^n%3=0 ∨ a/3^n%3=1 ∨ a/3^n%3=2 := by omega
    rcases h with h|h|h <;> simp [h]

/-- Compare multisets of word indices. Each of the two carries receives
four copies of every middle word and each endpoint receives eight copies. -/
def balanced {n : ℕ} (L : List (Fin 2 × Word n 6)) : Prop :=
  let uniform (m : ℕ) := (List.range (3^n)).flatMap (List.replicate m)
  let role (r : Fin 3) (a : Fin 2 × Word n 6) := code (output r a.1 a.2)
  (∀ e : Fin 2, ((L.filter (fun a => a.1==e)).map (role 1)).Perm (uniform 4)) ∧
    (L.map (role 0)).Perm (uniform 8) ∧ (L.map (role 2)).Perm (uniform 8)

private lemma perm_of_ordered {n : ℕ} {l u : List ℕ} (h : ordered n l=u) : l.Perm u :=
  List.perm_iff_count.mpr fun a => by rw [←h,ordered_count]

private lemma code_lt {n : ℕ} (w : Word n 3) : code w<3^n := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    change (w 0).val*3^n+code (fun i => w i.succ)<3^(n+1)
    calc
      _ < ((w 0).val+1)*3^n := by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left (ih _) _
      _ ≤ 3*3^n := Nat.mul_le_mul_right _ (w 0).isLt
      _ = _ := by ring

/-- Equality of the indices in the finite witnesses is equality of words. -/
theorem code_injective (n : ℕ) : Function.Injective (@code n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro u v h
    let U : Word n 3 := fun i => u i.succ
    let V : Word n 3 := fun i => v i.succ
    change (u 0).val*3^n+code U=(v 0).val*3^n+code V at h
    have t : code U=code V := by
      calc
        code U = code U % 3^n := (Nat.mod_eq_of_lt (code_lt U)).symm
        _ = ((u 0).val*3^n+code U) % 3^n :=
          (Nat.mul_add_mod_self_right (u 0).val (3^n) (code U)).symm
        _ = ((v 0).val*3^n+code V) % 3^n := congrArg (· % (3^n)) h
        _ = code V % 3^n := Nat.mul_add_mod_self_right (v 0).val (3^n) (code V)
        _ = code V := Nat.mod_eq_of_lt (code_lt V)
    rw [t] at h
    have a : u 0=v 0 := Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity : 0<3^n) (Nat.add_right_cancel h))
    exact funext (Fin.cases a (fun i => congrFun (ih t) i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank_four : ∃ L : List (Fin 2 × Word 4 6), balanced L ∧ L.length=648 ∧
    (L.map fun a => excursion a.1 a.2).sum=0 := by
  refine ⟨records 4 fourRows,⟨?_,?_,?_⟩,by decide +kernel⟩
  · intro e; apply perm_of_ordered (n:=4); fin_cases e <;> decide +kernel
  · apply perm_of_ordered (n:=4); decide +kernel
  · apply perm_of_ordered (n:=4); decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank_five_sharp : ∃ L : List (Fin 2 × Word 5 6), balanced L ∧ L.length=1944 ∧
    (L.map fun a => excursion a.1 a.2).sum=8 := by
  refine ⟨records 5 fiveRows,⟨?_,?_,?_⟩,by decide +kernel⟩
  · intro e; apply perm_of_ordered (n:=5); fin_cases e <;> decide +kernel
  · apply perm_of_ordered (n:=5); decide +kernel
  · apply perm_of_ordered (n:=5); decide +kernel

end Erdos142.RadixPaths.FiveWindow
