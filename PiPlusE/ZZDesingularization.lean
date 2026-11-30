/-
Copyright (c) 2026. All rights reserved.
Module 4: `PiPlusE.ZZDesingularization`

Formalizes Theorem 1 — Zeilberger–Zudilin (ZZ) Apparent Singularity Desingularization:
1. Exact `Int` polynomial list arithmetic (`polyAdd`, `polyNeg`, `polySub`, `polyScale`,
   `polyMul`, `polyTrim`, `polyShift1`, `polyEval`) with proved evaluation homomorphism
   theorems valid for ALL `x : Int`.
2. Exact encoding of the ZZ 3rd-order recurrence polynomials `P0, P1, P2, P3`, the apparent
   singularity quartic `F(n)` (`F1(n) = F(n + 1)`), the three cross-compatibility quotients
   `Q32, Q21, Q31`, and the primitive Pair 0 and Pair 3 left multipliers `(C1, C0)` and
   desingularized 4th-order coefficient polynomials `(Q4, Q3, Q2, Q1, Q0)`.
3. Pure kernel-verified (`rfl`) polynomial identities establishing for ALL `x : Int`:
   - `F(n + 1) > 0` for all `n : Nat`
   - Exact cross-compatibility divisibility by `F(n + 1)` (`Q32, Q21, Q31`)
   - Exact Pair 0 leading degree-5 factorization:
     `pair0Q4(x) = 278288763010163290119857472 * (x + 4) * (3x + 10) * (3x + 11) * (4x + 13) * (4x + 15)`
   - Exact Pair 3 trailing degree-5 factorization:
     `pair3Q0(x) = 53539216294715132244948893621551104 * (x + 1) * (x + 2) * (2x + 1) * (2x + 3) * (2x + 5)`
   - **Theorem 1**: Any sequence `u : Nat → Int` satisfying the 3rd-order ZZ recurrence
     satisfies BOTH the desingularized 4th-order Pair 0 and Pair 3 recurrences for ALL `n : Nat`!
-/

namespace PiPlusE.ZZDesingularization

/-! ### 1. Exact `Int` Polynomial List Arithmetic & Evaluation Homomorphism -/

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg : List Int → List Int
  | [] => []
  | a :: p => (-a) :: polyNeg p

def polySub (p q : List Int) : List Int :=
  polyAdd p (polyNeg q)

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyTrim : List Int → List Int
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => if a == 0 then [] else [a]
    | t => a :: t

/-- Substitutes `x ↦ x + 1` in a polynomial `p(x)`. -/
def polyShift1 : List Int → List Int
  | [] => []
  | a :: p => polyAdd [a] (polyMul [1, 1] (polyShift1 p))

/-- Horner evaluation of a low-degree-first integer polynomial at `x : Int`. -/
def polyEval : List Int → Int → Int
  | [], _ => 0
  | a :: p, x => a + x * polyEval p x

theorem polyEval_add (p q : List Int) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih q, Int.mul_add]
      omega

theorem polyEval_neg (p : List Int) (x : Int) :
    polyEval (polyNeg p) x = -polyEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyNeg, polyEval, ih, Int.mul_neg]
    omega

theorem polyEval_sub (p q : List Int) (x : Int) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  unfold polySub
  rw [polyEval_add, polyEval_neg]
  omega

theorem polyEval_scale (c : Int) (p : List Int) (x : Int) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    simp only [polyScale, polyEval, ih, Int.mul_add]
    have hc : x * (c * polyEval p x) = c * (x * polyEval p x) := by
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
    rw [hc]

theorem polyEval_mul (p q : List Int) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul]
    rw [polyEval_add, polyEval_scale]
    simp only [polyEval, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

theorem polyEval_trim (p : List Int) (x : Int) :
    polyEval (polyTrim p) x = polyEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      rw [h] at ih
      simp only [polyEval] at ih
      by_cases ha : a = 0
      · subst ha; simp [polyEval, ← ih]
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp [hbeq, polyEval, ← ih]
    | cons b bs =>
      rw [h] at ih
      show a + x * polyEval (b :: bs) x = a + x * polyEval p x
      rw [ih]

theorem polyEval_eq_of_trim_eq {p q : List Int} (h : polyTrim p = polyTrim q) (x : Int) :
    polyEval p x = polyEval q x := by
  rw [← polyEval_trim p x, ← polyEval_trim q x, h]

theorem polyEval_shift1 (p : List Int) (x : Int) :
    polyEval (polyShift1 p) x = polyEval p (x + 1) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyShift1]
    rw [polyEval_add, polyEval_mul, ih]
    simp only [polyEval, Int.mul_zero, Int.add_zero, Int.mul_one]
    rw [Int.add_comm 1 x]

/-! ### 2. Exact ZZ Recurrence & Desingularization Polynomials -/

/-- Apparent singularity quartic `F(n) = 559455 n^4 + 3399916 n^3 + 7651391 n^2 + 7554302 n + 2760952`. -/
def polyF : List Int :=
  [2760952, 7554302, 7651391, 3399916, 559455]

/-- Shifted apparent singularity quartic `F(n + 1)`. -/
def polyF1 : List Int :=
  polyShift1 polyF

/-- Product of linear factors `∏ (a_i * n + b_i)`. -/
def prodLin (factors : List (Int × Int)) : List Int :=
  factors.foldl (fun acc ⟨a, b⟩ => polyMul acc [b, a]) [1]

/-- Exact ZZ coefficient `P0(n)` (degree 9, divisible by `F(n + 1)`). -/
def polyP0 : List Int :=
  polyScale (-1024) (polyMul (prodLin [(2, 5), (2, 3), (2, 1), (1, 2), (1, 1)]) polyF1)

/-- Exact ZZ coefficient `P1(n)` (degree 9). -/
def polyP1 : List Int :=
  polyScale 64 (polyMul (prodLin [(2, 5), (2, 3), (1, 2)])
    [50159702880, 176898555884, 250049018747, 181444545414, 71554462078, 14601112006, 1208982255])

/-- Exact ZZ coefficient `P2(n)` (degree 9). -/
def polyP2 : List Int :=
  polyScale (-6) (polyMul (prodLin [(2, 5)])
    [82191375084672, 358497976451216, 674376299494052, 714892923466956,
     467319046780891, 192978557313766, 49182254436312, 7075613606958, 440102548665])

/-- Exact ZZ coefficient `P3(n)` (degree 9, divisible by `F(n)`). -/
def polyP3 : List Int :=
  polyScale 3 (polyMul (prodLin [(4, 11), (3, 8), (3, 7), (4, 9), (1, 3)]) polyF)

def polyP0s : List Int := polyShift1 polyP0
def polyP1s : List Int := polyShift1 polyP1
def polyP2s : List Int := polyShift1 polyP2
def polyP3s : List Int := polyShift1 polyP3

/-- Exact cross-compatibility quotients modulo `F(n + 1)`. -/
def polyQ32 : List Int :=
  [12029762536633735229952000, 74579361910440493334054400, 211986066466859582706485760,
   366350270234089602331002528, 430244137420819892371242480, 363394995364548530877378552,
   227736595435971267738330804, 107618115394710930814462368, 38548801278367338258542412,
   10419404903290464779036664, 2092579750271908330477116, 302897602263468058301424,
   29880216774907828160868, 1798608636588175817184, 49854450634859959920]

def polyQ21 : List Int :=
  [15877417597302236774400, 106204095253145437470720, 323693738363626602430464,
   596442522761359795740672, 743029988258993053392896, 662646873537873449052160,
   436654988024594449094656, 216152621495820981678080, 80831135375580087914496,
   22738607215718862391296, 4739552514887755724800, 710187706155335057408,
   72354353269018247168, 4488344700049260544, 127956210814648320]

def polyQ31 : List Int :=
  [-469857926102951615201280, -3068734721796493782884352, -9143060008634293860642816,
   -16485339329684521978179072, -20113472420214240452158464, -17581538679432204091245696,
   -11363839765050568245972480, -5521548601433473640687232, -2028075352638239445583104,
   -560736386222969302359936, -114948002049726340964352, -16950501150673047684480,
   -1700560849985659194624, -103944435993240740352, -2921659278867164160]

/-- Pair 0 left multiplier `M^{(0)} = C_1^{(0)} S + C_0^{(0)}(n)` (`deg C_1 = 0, deg C_0 = 3`). -/
def pair0C1 : List Int := [92762921003387763373285824]
def pair0C0 : List Int :=
  [-12540828034255256695198906066656, -15472155835541401171108387956945,
   -6315577188961247166969352481372, -852090117175962423331947479235]

/-- Desingularized 4th-order Pair 0 coefficients `(Q0..Q4)` with degree-5 leading `Q4`. -/
def pair0Q0 : List Int :=
  [385254237212321485676510394367672320, 2234632310537433295232513812316387328,
   5253979108193732743035579995689190400, 6660067949796534923528152100832418816,
   5038548364970742850933700023955358720, 2349080957843998399961674373745728512,
   663108810692525722985942347784017920, 104089625131261668081327788651597824,
   6980322239905484171935313749893120]

def pair0Q1 : List Int :=
  [-55083875874446531534507459048041712640, -259852003295714723362451132317659616896,
   -525323343124145177259107062143139291456, -594752385085594987618958281003001307008,
   -412800504938302382243913303541830395008, -180040242072659277276096012763785082880,
   -48235458870147378361871507559904133440, -7264997440277323136610170555714450432,
   -471389886263617227986006656672469760]

def pair0Q2 : List Int :=
  [1410329263857303426876293970821075311680, 6185325002413470611907977896323326148312,
   11706883928912222398394519595968870368416, 12495026357793966462214306950918694237794,
   8229455566946805472810157940210824831784, 3426411575474794642274042219193317279640,
   881100542315677956084152669905401977820, 127990163098893259999524480358101665742,
   8043693214175929533906957598289313660]

def pair0Q3 : List Int :=
  [-531362940075327049954103985701211216, -989932070550751227463915743172687638,
   -1002688373601556726461593510581491837, -763679967001779788524270347416617218,
   -437431072128683355310040391052555872, -172114457665137331909462409624325960,
   -42829361194661253139151236228758675, -6041255721211400678045372071218384,
   -368102930620015766879401311029520]

def pair0Q4 : List Int :=
  [23877175866272010292283771097600, 33358474022028273586667315168640,
   18614457068986812312827146444608, 5185911098694392911383543990720,
   721324473722343247990670567424, 40073581873463513777259475968]

/-- Pair 3 left multiplier `M^{(3)} = C_1^{(3)}(n) S + C_0^{(3)}` (`deg C_1 = 3, deg C_0 = 0`). -/
def pair3C1 : List Int :=
  [3478188683465539099090570695771360, 4032718280191688368237173844921196,
   1548116723933406055660878321342967, 196894622452008041991129214238685]
def pair3C0 : List Int := [-52284390912807746332957903927296]

/-- Desingularized 4th-order Pair 3 coefficients `(Q0..Q4)` with degree-5 trailing `Q0`. -/
def pair3Q0 : List Int :=
  [1606176488841453967348466808646533120, 7334872632375973117557998426152501248,
   12046323666310904755113501064848998400, 9101666770101572481641311915663687680,
   3212352977682907934696933617293066240, 428313730357721057959591148972408832]

def pair3Q1 : List Int :=
  [-8890018856011911979610222203753161523200, -25742015676196632206282332624605424619520,
   -31918735930206755053590410910034610487296, -22141779930608320580734133204106836864000,
   -9402798549885297320983738056003393886208, -2510767781652608859841098462566563939328,
   -415157400370660184517590274089040410624, -39296024530055485427830868838656159744,
   -1612960747126849879991330523043307520]

def pair3Q2 : List Int :=
  [801036655685380590667762884096155983349760, 2163412799514877373162659480413888733465344,
   2534072759223672076607956727949621485245056, 1681357671836344680663406245670652263196032,
   691287783291291871475904492721521695900352, 180510374621653221872870499949252873779328,
   29294681672890892462062950644079383877312, 2708172284272514540777285630952632968192,
   108925255454410080958164539384268360960]

def pair3Q3 : List Int :=
  [-16969296444941814659928288104757202729792512, -44073578102993734817869318780493263206300288,
   -49851483592787717477167368754247803567581120, -32079442465504314365691193650179843870415732,
   -12847359075433474781234350234442681220880266, -3279467677594426850603648811808910106144858,
   -521138777470636287143943052078225118966802, -47140993777007940586314455297567267602002,
   -1858676572583568028042412172727759897860]

def pair3Q4 : List Int :=
  [895285767124029764105912897091548064000, 2288813117782383101408208675589054620000,
   2546648754025171107226087716094142496480, 1611080548393205514808432431569081400402,
   633956724478255775212558928371940229579, 158918713513101844946174718946993220646,
   24787683810528484451411527649782552989, 2199839008926045950568520204740176304,
   85058476899267474140167820551111920]

/-! ### 3. Positivity of `F(n + 1)` and Kernel-Verified Polynomial Identities -/

theorem polyF1_explicit :
    polyTrim polyF1 = [21926016, 35294652, 21207869, 5637736, 559455] := rfl

/-- `F(n + 1) > 0` for all `n : Nat`. -/
theorem polyF1_pos (n : Nat) : 0 < polyEval polyF1 (n : Int) := by
  rw [← polyEval_trim polyF1 (n : Int), polyF1_explicit]
  simp only [polyEval, Int.mul_zero, Int.add_zero]
  have hn : (0 : Int) ≤ (n : Int) := Int.ofNat_nonneg n
  have h1 : 0 ≤ (n : Int) * 559455 := Int.mul_nonneg hn (by decide)
  have h2 : 0 ≤ (n : Int) * (5637736 + (n : Int) * 559455) := Int.mul_nonneg hn (by omega)
  have h3 : 0 ≤ (n : Int) * (21207869 + (n : Int) * (5637736 + (n : Int) * 559455)) :=
    Int.mul_nonneg hn (by omega)
  have h4 : 0 ≤ (n : Int) * (35294652 + (n : Int) * (21207869 + (n : Int) * (5637736 + (n : Int) * 559455))) :=
    Int.mul_nonneg hn (by omega)
  omega

/-- Pure kernel-checked cross-compatibility polynomial identities modulo `F(n + 1)`. -/
theorem zz_cross_32_poly :
    polyTrim (polySub (polyMul polyP2s polyP2) (polyMul polyP3 polyP1s))
    = polyTrim (polyMul polyF1 polyQ32) := rfl

theorem zz_cross_21_poly :
    polyTrim (polySub (polyMul polyP1s polyP1) (polyMul polyP2 polyP0s))
    = polyTrim (polyMul polyF1 polyQ21) := rfl

theorem zz_cross_31_poly :
    polyTrim (polySub (polyMul polyP2s polyP1) (polyMul polyP3 polyP0s))
    = polyTrim (polyMul polyF1 polyQ31) := rfl

/-- Exact cross-compatibility divisibility for ALL `x : Int`. -/
theorem zz_cross_32 (x : Int) :
    polyEval polyP2 (x + 1) * polyEval polyP2 x - polyEval polyP3 x * polyEval polyP1 (x + 1)
    = polyEval polyF (x + 1) * polyEval polyQ32 x := by
  have h := polyEval_eq_of_trim_eq zz_cross_32_poly x
  simpa [polyP2s, polyP1s, polyF1, polyEval_sub, polyEval_mul, polyEval_shift1] using h

theorem zz_cross_21 (x : Int) :
    polyEval polyP1 (x + 1) * polyEval polyP1 x - polyEval polyP2 x * polyEval polyP0 (x + 1)
    = polyEval polyF (x + 1) * polyEval polyQ21 x := by
  have h := polyEval_eq_of_trim_eq zz_cross_21_poly x
  simpa [polyP1s, polyP0s, polyF1, polyEval_sub, polyEval_mul, polyEval_shift1] using h

theorem zz_cross_31 (x : Int) :
    polyEval polyP2 (x + 1) * polyEval polyP1 x - polyEval polyP3 x * polyEval polyP0 (x + 1)
    = polyEval polyF (x + 1) * polyEval polyQ31 x := by
  have h := polyEval_eq_of_trim_eq zz_cross_31_poly x
  simpa [polyP2s, polyP0s, polyF1, polyEval_sub, polyEval_mul, polyEval_shift1] using h

/-- Pure kernel-checked Pair 0 exact desingularization identities. -/
theorem pair0_id4 : polyTrim (polyMul pair0C1 polyP3s) = polyTrim (polyMul polyF1 pair0Q4) := rfl
theorem pair0_id3 : polyTrim (polyAdd (polyMul pair0C1 polyP2s) (polyMul pair0C0 polyP3))
    = polyTrim (polyMul polyF1 pair0Q3) := rfl
theorem pair0_id2 : polyTrim (polyAdd (polyMul pair0C1 polyP1s) (polyMul pair0C0 polyP2))
    = polyTrim (polyMul polyF1 pair0Q2) := rfl
theorem pair0_id1 : polyTrim (polyAdd (polyMul pair0C1 polyP0s) (polyMul pair0C0 polyP1))
    = polyTrim (polyMul polyF1 pair0Q1) := rfl
theorem pair0_id0 : polyTrim (polyMul pair0C0 polyP0) = polyTrim (polyMul polyF1 pair0Q0) := rfl

/-- Exact degree-5 factorization of the Pair 0 leading coefficient `pair0Q4`. -/
theorem pair0Q4_factored_poly :
    polyTrim pair0Q4
    = polyTrim (polyScale 278288763010163290119857472
        (prodLin [(1, 4), (3, 10), (3, 11), (4, 13), (4, 15)])) := rfl

theorem pair0Q4_deg_eq_five : (polyTrim pair0Q4).length = 6 := rfl

theorem pair0Q4_factored (x : Int) :
    polyEval pair0Q4 x
    = 278288763010163290119857472 * (x + 4) * (3 * x + 10) * (3 * x + 11) * (4 * x + 13) * (4 * x + 15) := by
  have h := polyEval_eq_of_trim_eq pair0Q4_factored_poly x
  rw [h, polyEval_scale]
  unfold prodLin
  simp only [List.foldl, polyEval_mul, polyEval, Int.mul_zero, Int.add_zero, Int.mul_one]
  -- Normalize associativity and commutativity of linear factors
  have f1 : 4 + x = x + 4 := by omega
  have f2 : 10 + x * 3 = 3 * x + 10 := by rw [Int.mul_comm x 3]; omega
  have f3 : 11 + x * 3 = 3 * x + 11 := by rw [Int.mul_comm x 3]; omega
  have f4 : 13 + x * 4 = 4 * x + 13 := by rw [Int.mul_comm x 4]; omega
  have f5 : 15 + x * 4 = 4 * x + 15 := by rw [Int.mul_comm x 4]; omega
  rw [f1, f2, f3, f4, f5]
  simp only [Int.one_mul, Int.mul_assoc]

/-- Pure kernel-checked Pair 3 exact desingularization identities. -/
theorem pair3_id4 : polyTrim (polyMul pair3C1 polyP3s) = polyTrim (polyMul polyF1 pair3Q4) := rfl
theorem pair3_id3 : polyTrim (polyAdd (polyMul pair3C1 polyP2s) (polyMul pair3C0 polyP3))
    = polyTrim (polyMul polyF1 pair3Q3) := rfl
theorem pair3_id2 : polyTrim (polyAdd (polyMul pair3C1 polyP1s) (polyMul pair3C0 polyP2))
    = polyTrim (polyMul polyF1 pair3Q2) := rfl
theorem pair3_id1 : polyTrim (polyAdd (polyMul pair3C1 polyP0s) (polyMul pair3C0 polyP1))
    = polyTrim (polyMul polyF1 pair3Q1) := rfl
theorem pair3_id0 : polyTrim (polyMul pair3C0 polyP0) = polyTrim (polyMul polyF1 pair3Q0) := rfl

/-- Exact degree-5 factorization of the Pair 3 trailing coefficient `pair3Q0`. -/
theorem pair3Q0_factored_poly :
    polyTrim pair3Q0
    = polyTrim (polyScale 53539216294715132244948893621551104
        (prodLin [(1, 1), (1, 2), (2, 1), (2, 3), (2, 5)])) := rfl

theorem pair3Q0_deg_eq_five : (polyTrim pair3Q0).length = 6 := rfl

theorem pair3Q0_factored (x : Int) :
    polyEval pair3Q0 x
    = 53539216294715132244948893621551104 * (x + 1) * (x + 2) * (2 * x + 1) * (2 * x + 3) * (2 * x + 5) := by
  have h := polyEval_eq_of_trim_eq pair3Q0_factored_poly x
  rw [h, polyEval_scale]
  unfold prodLin
  simp only [List.foldl, polyEval_mul, polyEval, Int.mul_zero, Int.add_zero, Int.mul_one]
  have f1 : 1 + x = x + 1 := by omega
  have f2 : 2 + x = x + 2 := by omega
  have f3 : 1 + x * 2 = 2 * x + 1 := by rw [Int.mul_comm x 2]; omega
  have f4 : 3 + x * 2 = 2 * x + 3 := by rw [Int.mul_comm x 2]; omega
  have f5 : 5 + x * 2 = 2 * x + 5 := by rw [Int.mul_comm x 2]; omega
  rw [f1, f2, f3, f4, f5]
  simp only [Int.one_mul, Int.mul_assoc]

/-! ### 4. Theorem 1: Universal Desingularization of the ZZ 3rd-Order Recurrence -/

/-- A sequence `u : Nat → Int` satisfies the Zeilberger–Zudilin 3rd-order recurrence. -/
def SatisfiesZZ (u : Nat → Int) : Prop :=
  ∀ n : Nat,
    polyEval polyP3 (n : Int) * u (n + 3)
    + polyEval polyP2 (n : Int) * u (n + 2)
    + polyEval polyP1 (n : Int) * u (n + 1)
    + polyEval polyP0 (n : Int) * u n = 0

/-- Generic left-multiplier cancellation lemma for desingularization by `F(n + 1)`. -/
private theorem desingularize_of_ids
    (C1 C0 Q0 Q1 Q2 Q3 Q4 : List Int)
    (h4 : polyTrim (polyMul C1 polyP3s) = polyTrim (polyMul polyF1 Q4))
    (h3 : polyTrim (polyAdd (polyMul C1 polyP2s) (polyMul C0 polyP3)) = polyTrim (polyMul polyF1 Q3))
    (h2 : polyTrim (polyAdd (polyMul C1 polyP1s) (polyMul C0 polyP2)) = polyTrim (polyMul polyF1 Q2))
    (h1 : polyTrim (polyAdd (polyMul C1 polyP0s) (polyMul C0 polyP1)) = polyTrim (polyMul polyF1 Q1))
    (h0 : polyTrim (polyMul C0 polyP0) = polyTrim (polyMul polyF1 Q0))
    (u : Nat → Int) (hu : SatisfiesZZ u) (n : Nat) :
    polyEval Q4 (n : Int) * u (n + 4)
    + polyEval Q3 (n : Int) * u (n + 3)
    + polyEval Q2 (n : Int) * u (n + 2)
    + polyEval Q1 (n : Int) * u (n + 1)
    + polyEval Q0 (n : Int) * u n = 0 := by
  let x : Int := (n : Int)
  have e4 : polyEval C1 x * polyEval polyP3 (x + 1) = polyEval polyF1 x * polyEval Q4 x := by
    simpa [polyP3s, polyEval_mul, polyEval_shift1] using polyEval_eq_of_trim_eq h4 x
  have e3 : polyEval C1 x * polyEval polyP2 (x + 1) + polyEval C0 x * polyEval polyP3 x
      = polyEval polyF1 x * polyEval Q3 x := by
    simpa [polyP2s, polyEval_add, polyEval_mul, polyEval_shift1] using polyEval_eq_of_trim_eq h3 x
  have e2 : polyEval C1 x * polyEval polyP1 (x + 1) + polyEval C0 x * polyEval polyP2 x
      = polyEval polyF1 x * polyEval Q2 x := by
    simpa [polyP1s, polyEval_add, polyEval_mul, polyEval_shift1] using polyEval_eq_of_trim_eq h2 x
  have e1 : polyEval C1 x * polyEval polyP0 (x + 1) + polyEval C0 x * polyEval polyP1 x
      = polyEval polyF1 x * polyEval Q1 x := by
    simpa [polyP0s, polyEval_add, polyEval_mul, polyEval_shift1] using polyEval_eq_of_trim_eq h1 x
  have e0 : polyEval C0 x * polyEval polyP0 x = polyEval polyF1 x * polyEval Q0 x := by
    simpa [polyEval_mul] using polyEval_eq_of_trim_eq h0 x
  have hrec0 :
      polyEval polyP3 x * u (n + 3) + polyEval polyP2 x * u (n + 2)
      + polyEval polyP1 x * u (n + 1) + polyEval polyP0 x * u n = 0 := hu n
  have hrec1 :
      polyEval polyP3 (x + 1) * u (n + 4) + polyEval polyP2 (x + 1) * u (n + 3)
      + polyEval polyP1 (x + 1) * u (n + 2) + polyEval polyP0 (x + 1) * u (n + 1) = 0 := by
    have h1' := hu (n + 1)
    have hcast : ((n + 1 : Nat) : Int) = x + 1 := by omega
    rw [hcast] at h1'
    exact h1'
  have hprod_zero :
      polyEval polyF1 x *
        (polyEval Q4 x * u (n + 4) + polyEval Q3 x * u (n + 3)
        + polyEval Q2 x * u (n + 2) + polyEval Q1 x * u (n + 1)
        + polyEval Q0 x * u n) = 0 := by
    simp only [Int.mul_add, ← Int.mul_assoc]
    rw [← e4, ← e3, ← e2, ← e1, ← e0]
    have hcomb :
        polyEval C1 x *
          (polyEval polyP3 (x + 1) * u (n + 4) + polyEval polyP2 (x + 1) * u (n + 3)
          + polyEval polyP1 (x + 1) * u (n + 2) + polyEval polyP0 (x + 1) * u (n + 1))
        + polyEval C0 x *
          (polyEval polyP3 x * u (n + 3) + polyEval polyP2 x * u (n + 2)
          + polyEval polyP1 x * u (n + 1) + polyEval polyP0 x * u n) = 0 := by
      rw [hrec1, hrec0, Int.mul_zero, Int.mul_zero, Int.add_zero]
    simp only [Int.mul_add, Int.add_mul, ← Int.mul_assoc] at hcomb ⊢
    omega
  have hF1_pos : 0 < polyEval polyF1 x := polyF1_pos n
  rcases Int.mul_eq_zero.mp hprod_zero with hF0 | hS0
  · omega
  · exact hS0

/-- **Theorem 1 (Pair 0 Desingularization)**:
    Every solution `u : Nat → Int` of the 3rd-order ZZ recurrence satisfies the
    desingularized 4th-order Pair 0 recurrence (with exact degree-5 factored leading
    coefficient `pair0Q4`) for ALL `n : Nat`. -/
theorem zz_desingularize_pair0 (u : Nat → Int) (hu : SatisfiesZZ u) (n : Nat) :
    polyEval pair0Q4 (n : Int) * u (n + 4)
    + polyEval pair0Q3 (n : Int) * u (n + 3)
    + polyEval pair0Q2 (n : Int) * u (n + 2)
    + polyEval pair0Q1 (n : Int) * u (n + 1)
    + polyEval pair0Q0 (n : Int) * u n = 0 :=
  desingularize_of_ids pair0C1 pair0C0 pair0Q0 pair0Q1 pair0Q2 pair0Q3 pair0Q4
    pair0_id4 pair0_id3 pair0_id2 pair0_id1 pair0_id0 u hu n

/-- **Theorem 1 (Pair 3 Desingularization)**:
    Every solution `u : Nat → Int` of the 3rd-order ZZ recurrence satisfies the
    desingularized 4th-order Pair 3 recurrence (with exact degree-5 factored trailing
    coefficient `pair3Q0`) for ALL `n : Nat`. -/
theorem zz_desingularize_pair3 (u : Nat → Int) (hu : SatisfiesZZ u) (n : Nat) :
    polyEval pair3Q4 (n : Int) * u (n + 4)
    + polyEval pair3Q3 (n : Int) * u (n + 3)
    + polyEval pair3Q2 (n : Int) * u (n + 2)
    + polyEval pair3Q1 (n : Int) * u (n + 1)
    + polyEval pair3Q0 (n : Int) * u n = 0 :=
  desingularize_of_ids pair3C1 pair3C0 pair3Q0 pair3Q1 pair3Q2 pair3Q3 pair3Q4
    pair3_id4 pair3_id3 pair3_id2 pair3_id1 pair3_id0 u hu n

end PiPlusE.ZZDesingularization
