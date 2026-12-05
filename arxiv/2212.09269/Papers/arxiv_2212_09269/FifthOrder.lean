module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.BareissSOS
public import Papers.arxiv_2212_09269.PolyOpSimp

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Fifth-Order Time Derivative of Tsallis Entropy and Explicit Radical Sum of Squares

Section 7 of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for Tsallis
entropy"* (`arXiv:2212.09269v1`): combinatorial parameter counts `ℓ = 42` and `r = 30` for order
`n = 5`, vanishing of all `30` spatial integration-by-parts integrals, a pure-integer bordered
Schur-complement and six-step Bareiss–Bernstein positivity certificate on `α ∈ [17 / 11, 2]`
(`17 / 11 ∈ (1.54, 1.55)`), nonnegativity of the fifth-order time derivative of Tsallis entropy
along the heat flow, and the explicit seven-term radical sum-of-squares decomposition at
`α = 9 / 5`.

## Main declarations

* `weightedTupleSet`, `mem_weightedTupleSet`, `card_faaDiBrunoPartitions_eq`,
  `card_weightedTupleSet_ten`, `card_weightedTupleSet_nine`,
  `card_faaDiBrunoPartitions_ten`, `card_faaDiBrunoPartitions_nine`
* `integral_rpow_mul_ibpOp_ibpMonomial_nine_eq_zero`,
  `integral_rpow_mul_sum_weightedTupleSet_nine_eq_zero`
* `fifthOrderThreshold`, `fifthOrderThreshold_mem_Ioo`, `fifthOrderMatZ`,
  `posSemidef_fifthOrderMatrix`
* `fifthOrderBasisPoly`, `fifthOrderCertPoly`, `fifthOrderCertPoly_eval_nonneg`,
  `fifthOrderIBPPoly`, `fifthOrderCertPoly_ibp_eq`
* `iteratedDeriv_five_tsallisDiffEntropy_eq`,
  `iteratedDeriv_five_tsallisDiffEntropy_nonneg_of_mem_Icc`,
  `iteratedDeriv_five_tsallisDiffEntropy_nonneg`,
  `exists_threshold_iteratedDeriv_five_tsallisDiffEntropy_nonneg`
* `fifthOrderSOSNineFifths`, `fifthOrderSOSNineFifths_nonneg`,
  `fifthOrderRationalPolyNineFifths`, `fifthOrderSOSNineFifths_eq_eval`,
  `fifthOrderIBPPolyNineFifths`, `fifthOrderRationalPolyNineFifths_ibp_eq`,
  `iteratedDeriv_five_tsallisDiffEntropy_nine_fifths_eq_sos`

## Source correspondence (`arXiv:2212.09269v1`)

* Section 7 parameter counts (`main.tex:1727-1741`): `2 * 5 = 10`, `ℓ = 42`
  (`card_weightedTupleSet_ten`, `card_faaDiBrunoPartitions_ten`), `r = 30`
  (`card_weightedTupleSet_nine`, `card_faaDiBrunoPartitions_nine`), and vanishing of the `30`
  integration-by-parts integrals (`integral_rpow_mul_ibpOp_ibpMonomial_nine_eq_zero`,
  `integral_rpow_mul_sum_weightedTupleSet_nine_eq_zero`).
* Theorem 7.1 (`\thlabel{def: 5th Time Derivative}`, `main.tex:1748-1754`):
  `iteratedDeriv_five_tsallisDiffEntropy_nonneg` (with explicit threshold
  `fifthOrderThreshold = 17 / 11 ∈ (1.54, 1.55)`) and existential threshold statement
  `exists_threshold_iteratedDeriv_five_tsallisDiffEntropy_nonneg`.
* Example 7.2 (`\thlabel{thm: SOS for the fifth order derivative ...}`, `main.tex:1782-1966`):
  `fifthOrderSOSNineFifths`, `fifthOrderSOSNineFifths_eq_eval`, and
  `iteratedDeriv_five_tsallisDiffEntropy_nine_fifths_eq_sos`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open MeasureTheory MvPolynomial Real Set

section CombinatorialCounts

/-- Computable finite set of exponent tuples `p : Fin m → ℕ` of exact weighted degree
`∑ i : Fin m, (i.1 + 1) * p i = w`, built recursively over valid quotients `k ≤ w / (m + 1)`. -/
def weightedTupleSet : (m w : ℕ) → Finset (Fin m → ℕ)
  | 0, w => if w = 0 then {Fin.elim0} else ∅
  | m + 1, w =>
    (Finset.range (w / (m + 1) + 1)).biUnion fun k ↦
      (weightedTupleSet m (w - (m + 1) * k)).image fun q ↦ Fin.snoc (α := fun _ ↦ ℕ) q k

/-- Membership in `weightedTupleSet m w` holds iff the weighted coordinate sum equals `w`. -/
@[simp] theorem mem_weightedTupleSet {m w : ℕ} {p : Fin m → ℕ} :
    p ∈ weightedTupleSet m w ↔ ∑ i : Fin m, (i.1 + 1) * p i = w := by
  induction m generalizing w with
  | zero =>
    by_cases hw : w = 0
    · subst hw; simp [weightedTupleSet, Subsingleton.elim p Fin.elim0]
    · simp [weightedTupleSet, hw, eq_comm]
  | succ m ih =>
    rw [weightedTupleSet]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, q, hq, rfl⟩
      rw [ih] at hq
      have hkw : (m + 1) * k ≤ w := by
        calc (m + 1) * k ≤ (m + 1) * (w / (m + 1)) :=
              Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp hk)
          _ = w / (m + 1) * (m + 1) := mul_comm _ _
          _ ≤ w := Nat.div_mul_le_self w (m + 1)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last, hq]
      omega
    · intro hsum
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_castSucc, Fin.val_last] at hsum
      refine ⟨p (Fin.last m), ?_, Fin.init p, ?_, Fin.snoc_init_self p⟩
      · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos m)]
        calc p (Fin.last m) * (m + 1) = (m + 1) * p (Fin.last m) := mul_comm _ _
          _ ≤ w := by omega
      · rw [ih]; dsimp only [Fin.init]; omega

private lemma sum_finsupp_single_apply {m : ℕ} (p : Fin m → ℕ) (j : ℕ) :
    (∑ i : Fin m, Finsupp.single (i.1 + 1) (p i)) j =
      if h : 1 ≤ j ∧ j ≤ m then p ⟨j - 1, by omega⟩ else 0 := by
  rw [Finsupp.finsetSum_apply]; split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hj.1]
    · exact fun i _ hne ↦ Finsupp.single_eq_of_ne fun h ↦ hne (Fin.ext (by dsimp; omega))
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by omega)

private lemma sum_Icc_eq_sum_fin_nat {m : ℕ} (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i : Fin m, f (i.1 + 1) :=
  Finset.sum_bij (fun j hj ↦ ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ h ↦ by
      have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂
      have := congrArg Fin.val h; dsimp at this; omega)
    (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun j hj ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1])

/-- Cardinality of `faaDiBrunoPartitions m` equals the cardinality of `weightedTupleSet m m`. -/
theorem card_faaDiBrunoPartitions_eq (m : ℕ) :
    (faaDiBrunoPartitions m).card = (weightedTupleSet m m).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ ∑ i : Fin m, Finsupp.single (i.1 + 1) (p i)) ?_ ?_ ?_
  · intro p hp; rw [mem_weightedTupleSet] at hp
    have hsupp : (∑ i : Fin m, Finsupp.single (i.1 + 1) (p i)).support ⊆ Finset.Icc 1 m := by
      intro j hj; rw [Finsupp.mem_support_iff, sum_finsupp_single_apply] at hj
      split_ifs at hj with h; exacts [Finset.mem_Icc.mpr h, absurd rfl hj]
    refine mem_faaDiBrunoPartitions.mpr ⟨hsupp, ?_⟩
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), sum_Icc_eq_sum_fin_nat]
    simpa [sum_finsupp_single_apply] using hp
  · intro p₁ _ p₂ _ heq; ext i
    have hbd : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨by omega, by omega⟩
    simpa [sum_finsupp_single_apply, hbd] using congrArg (fun b : ℕ →₀ ℕ ↦ b (i.1 + 1)) heq
  · intro b hb; rw [mem_faaDiBrunoPartitions] at hb
    refine ⟨fun i ↦ b (i.1 + 1), ?_, ?_⟩
    · rw [mem_weightedTupleSet, ← sum_Icc_eq_sum_fin_nat (fun j ↦ j * b j),
        ← Finsupp.sum_of_support_subset b hb.1 (· * ·) (fun _ _ ↦ by simp)]
      exact hb.2
    · ext j; rw [sum_finsupp_single_apply]; split_ifs with hj
      · simp [Nat.sub_add_cancel hj.1]
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hj (Finset.mem_Icc.mp (hb.1 h))).symm

/-- There are exactly `42` weighted exponent tuples of weight `10` in `10` variables (`ℓ = 42`). -/
theorem card_weightedTupleSet_ten : (weightedTupleSet 10 10).card = 42 := by decide

/-- There are exactly `30` weighted exponent tuples of weight `9` in `9` variables (`r = 30`). -/
theorem card_weightedTupleSet_nine : (weightedTupleSet 9 9).card = 30 := by decide

/-- Cardinality of `faaDiBrunoPartitions 10` is `42`. -/
theorem card_faaDiBrunoPartitions_ten : (faaDiBrunoPartitions 10).card = 42 := by
  rw [card_faaDiBrunoPartitions_eq, card_weightedTupleSet_ten]

/-- Cardinality of `faaDiBrunoPartitions 9` is `30`. -/
theorem card_faaDiBrunoPartitions_nine : (faaDiBrunoPartitions 9).card = 30 := by
  rw [card_faaDiBrunoPartitions_eq, card_weightedTupleSet_nine]

end CombinatorialCounts

section BareissCertificateData

/-- Exact `7 × 7` symmetric integer polynomial matrix (in `e = 2 - α`, constant term first, divided
by `120`) certifying positivity of the fifth-order entropy production polynomial on
`α ∈ [17 / 11, 2]`. -/
def fifthOrderMatZ : Fin 7 → Fin 7 → List ℤ := ![
  ![[1920], [0, -2850, -840], [0, -3900, 1680], [0, 2796, 2451], [0, 1488, 2892],
    [0, -1728, -3948, -900], [0, 333, 882, 360, 60]],
  ![[0, -2850, -840], [0, 1124, 3754, 560], [0, 518, 4036, 1400], [0, -456, -5310, -789],
    [0, -1007, -2951, -790, -280], [0, 126, 5052], [0, 162, -1020]],
  ![[0, -3900, 1680], [0, 518, 4036, 1400], [0, 2076, 3204, -1680], [0, -360, -5886, -51],
    [0, -930, -3522, -1392], [0, -114, 5352, 1248], [0, 288, -1110, -222]],
  ![[0, 2796, 2451], [0, -456, -5310, -789], [0, -360, -5886, -51], [0, 1098, 5820, 720, 120],
    [0, 363, 4194, 1644], [0, -2067, -4158, -750], [0, 966, 396]],
  ![[0, 1488, 2892], [0, -1007, -2951, -790, -280], [0, -930, -3522, -1392],
    [0, 363, 4194, 1644], [0, 3552, 672, -498], [0, -756, -3429, -570], [0, -600, 942, 249]],
  ![[0, -1728, -3948, -900], [0, 126, 5052], [0, -114, 5352, 1248], [0, -2067, -4158, -750],
    [0, -756, -3429, -570], [0, 5898, 402, 438], [0, -3042, 1248, 123]],
  ![[0, 333, 882, 360, 60], [0, 162, -1020], [0, 288, -1110, -222], [0, 966, 396],
    [0, -600, 942, 249], [0, -3042, 1248, 123], [0, 1932, -984, -180]]]

private def symmMatZ {m : ℕ} (U : Fin m → Fin m → List ℤ) : Fin m → Fin m → List ℤ :=
  fun i j ↦ if i.1 ≤ j.1 then U i j else U j i

private def fifthOrderA6 : Fin 6 → Fin 6 → List ℤ := symmMatZ ![
  ![[719360, -304940, -1237600, -235200], [331520, -1121960, 1400000, 470400],
    [-291840, -742200, 2606370, 686280], [-644480, -475040, 2658440, 630560],
    [80640, 1591680, -4234440, -1960440, -252000],
    [103680, -336450, 931140, 588960, 157800, 16800]],
  ![[], [1328640, -3019440, 3292800, -940800], [-230400, -132240, 1587900, -1372560],
    [-595200, -319680, 2035440, -1619520], [-72960, 1178880, -3366000, 1040880, 504000],
    [184320, -277500, 818040, -25920, -123600, -33600]],
  ![[], [], [702720, 1118928, -4107864, -1925667], [232320, 1297344, -2858880, -2362764],
    [-1322880, -1050624, 4611312, 4064316, 735300],
    [618240, -56916, -1094085, -1056114, -350040, -49020]],
  ![[], [], [], [2273280, -307968, -3187584, -2787888],
    [-483840, -1337472, 3259200, 4252272, 867600],
    [-384000, 437712, -599124, -1028808, -376800, -57840]],
  ![[], [], [], [], [3774720, -738048, -4267776, -6232368, -2368800, -270000],
    [-1946880, 990528, 1024980, 1467972, 772920, 186960, 18000]],
  ![[], [], [], [], [], [1236480, -666723, -311004, -339228, -225000, -78480, -14400, -1200]]]

private def fifthOrderA5 : Fin 5 → Fin 5 → List ℤ := symmMatZ ![
  ![[845864960000, -1833315481600, -541918464000, 4573076480000, -3982569472000, -927252480000],
    [-68989747200, -106248652800, 179533555200, 2619360192000, -4045342156800, -861622272000],
    [-214505062400, -614060236800, 1786286950400, 2491761510400, -4740909465600, -607731712000,
      84295680000],
    [-79218278400, 433088640000, 386148710400, -6033858508800, 6997138022400, 3803563008000,
      406425600000],
    [98220441600, -27964224000, -386355302400, 1303691750400, -1565001369600, -1237880832000,
      -309808128000, -27095040000]],
  ![[],
    [420338073600, 157417313280, -3195500021760, 2586802736640, -366517029120, -228024115200,
      -18063360000],
    [-20963328000, 245444989440, -636677448960, 1349414895360, -2181350346240, 128658432000,
      122981376000],
    [-928092979200, 171989045760, 5010155220480, -4789858283520, 2245316904960, 1489808640000,
      136281600000],
    [474995097600, -250707471360, -1783016578560, 1167667176960, -275145123840, -416194713600,
      -106452019200, -9085440000]],
  ![[], [],
    [1219952230400, -1527061422080, -1811560171520, 2151489786880, -1600694190080, 847398092800,
      258105344000],
    [-296084275200, 249531463680, 1163910382080, -3723118433280, 4768074961920, 1468328908800,
      -167774208000, -45158400000],
    [-209414553600, 264386315520, 75423502080, 642175342080, -1200553543680, -579605529600,
      -56954726400, 16041984000, 3010560000]],
  ![[], [], [],
    [2708879769600, -1938691476480, -9367115197440, 10639620111360, -5997186478080,
      -6555450163200, -1497669120000, -96768000000],
    [-1408868352000, 1168333754880, 3744197038080, -2775517908480, 966109854720, 1823012505600,
      684826521600, 110252544000, 6451200000]],
  ![[], [], [], [],
    [878724710400, -786899796480, -1856960766720, 889564154880, -20131937280, -488975616000,
      -257617612800, -63587328000, -8044032000, -430080000]]]

private def fifthOrderA4 : Fin 4 → Fin 4 → List ℤ := symmMatZ ![
  ![[487641323667456000, -699812748263424000, -3914255564852428800, 11590770331862630400,
      -8039204071263436800, -10424725276188672000, 12535710779375616000, 2326324932771840000,
      -71212990464000000],
    [-45221856411648000, 232291234775040000, -1203554883610214400, 4202927281766400000,
      -3563791230359961600, -6953525433925632000, 6880381205741568000, 2439831811522560000,
      176036354457600000],
    [-1098902607495168000, 2131518591172608000, 5285832440522342400, -19223121527370547200,
      16607525824718438400, 11267438251769856000, -13158651617083392000, -7735871847137280000,
      -951606706176000000],
    [567946386604032000, -1252758584524800000, -1435108023174758400, 6264950963527680000,
      -5609436514998681600, -2603777580122112000, 3279094423388160000, 2562898480988160000,
      693627119861760000, 63440447078400000]],
  ![[],
    [1370527166889984000, -4689939062587392000, 1753524038978764800, 13710901747344998400,
      -18175839331693363200, -5553800257339392000, 9809778765201408000, 3618475396300800000,
      422962003968000000, 30211571712000000],
    [-371774960173056000, 951917901643776000, 1401167351690035200, -9574886217646080000,
      10061502711123148800, 10569324390187008000, -9491833343311872000, -6684123731066880000,
      -942724349952000000, -32369541120000000],
    [-216953473990656000, 828118148136960000, -832534287758131200, -178539574090137600,
      847534985399500800, -2745397509488640000, 1514484977958912000, 2003015189790720000,
      563367200686080000, 61841237606400000, 2157969408000000]],
  ![[], [],
    [3176533227208704000, -7741371903344640000, -6106588512072499200, 38402030775277977600,
      -42591401141482291200, -7839491959160832000, 14803417048547328000, 15357947605155840000,
      3914113351680000000, 320805273600000000],
    [-1645812274692096000, 4204466909331456000, 1358822074889011200, -14155986974834688000,
      16387889808624844800, 577580466044928000, -4300569948192768000, -4679923268321280000,
      -1817717192785920000, -317086629888000000, -21387018240000000]],
  ![[], [], [],
    [1019844287791104000, -2724791406993408000, -136126880445235200, 7159426843518566400,
      -8528090420556595200, 499391012831232000, 1733706856267776000, 1422785711308800000,
      699277966049280000, 181982822400000000, 24882157977600000, 1425801216000000]]]

private def fifthOrderA3 : Fin 3 → Fin 3 → List ℤ := symmMatZ ![
  ![[787691531148334202880000, -2105565544554505961472000, -5702492011793706123264000,
      30079911335168673054720000, -34996003146995145375744000, -21525025639108615077888000,
      56358744700969534095360000, -2001544975734804578304000, -18816910060868245389312000,
      -4046317838805447475200000, -168555761396770406400000, -19857910712500224000000,
      2320248707481600000000],
    [-273078163223284285440000, 680233413536529776640000, 1173631599042430500864000,
      -5708887812628741619712000, 5697774195322999799808000, 4434024088125135912960000,
      -8061779199356052701184000, -6244107022563312402432000, 7825938957959889420288000,
      2022257345309316218880000, -1003152065267603865600000, -161173938225807360000000,
      -2485980758016000000000],
    [-94710022373470371840000, 228685498748132917248000, 1349263097303386816512000,
      -6511706642060641566720000, 7522411483962357055488000, 4584790917908643446784000,
      -11353121899552729202688000, 2888591694679133650944000, 595108289451160240128000,
      -428703990530357329920000, 280150474854865305600000, 112553677846845849600000,
      10667587591471104000000, 165732050534400000000]],
  ![[],
    [403636446685330145280000, -677809927790128005120000, -4662824444008190705664000,
      17232156627582603755520000, -17407994644939967299584000, -14641094169450145382400000,
      44702595032138939105280000, -28562878166599446036480000, 2928803080266766614528000,
      419034425847667752960000, 1447925834044145664000000, 366536419599974400000000,
      24637845012480000000000],
    [-210965484351510282240000, 269567821539075686400000, 3113321665843921158144000,
      -10741554629908318126080000, 10661651747425933590528000, 7677159514062289108992000,
      -23444204416908197363712000, 13304248892337045897216000, 238672222584022499328000,
      -588354835501012746240000, -434782217435715993600000, -180690713050506854400000,
      -28747754121461760000000, -1642523000832000000000]],
  ![[], [],
    [206599313886428528640000, -284513238250004938752000, -2956011191581060104192000,
      10453829076877087604736000, -10310118180389501534208000, -6965288698493820469248000,
      18143140028734637604864000, -6617548017181453713408000, -1721812289435260157952000,
      414397477769875292160000, 220250006869141094400000, 78712451987668992000000,
      18261905299734528000000, 2203983129083904000000, 109501533388800000000]]]

private def fifthOrderA2 : Fin 2 → Fin 2 → List ℤ := symmMatZ ![
  ![[499074454267133007023308800000, -1359638026238438152926658560000,
      -6904964332564264822222356480000, 38439355808085680703185879040000,
      -59008092892089356111660974080000, -13999862034071239624344207360000,
      134352139340659314178255749120000, -123371712126326487975796408320000,
      8532683224236119937106575360000, 31137967425111725861712691200000,
      -3488743293702213730723430400000, -3955818364035708773361254400000,
      -1205620772251284780613632000000, -440164388839362574417920000000,
      -139990290826762439884800000000, -17207678246301204480000000000,
      -715962458308608000000000000],
    [-393811916702601504935116800000, 1041374589135855643577548800000,
      5329961651569442869645148160000, -28778736446483880629344665600000,
      43033956649621332914381783040000, 8533515903218217527751475200000,
      -82522056145609161500755230720000, 58746618353802790976964526080000,
      13146029501458956721481318400000, -17632934591376203928148377600000,
      -2733795921312866447633940480000, 1508095492809702782061772800000,
      689074072412862506493542400000, 232837618360634409222144000000,
      74091110930920872345600000000, 14130634325688424857600000000, 1290371041415135232000000000,
      47730830553907200000000000]],
  ![[],
    [315327135106115577682329600000, -810287150643426536246476800000,
      -4177235221630029414625443840000, 21932087202992994196169687040000,
      -31902542927936284913943183360000, -6326583197484126670034042880000,
      55316185725596192137543680000000, -31238688014462467489545584640000,
      -15465267728223626307714416640000, 9772583682310485233809489920000,
      3250810600152197313205370880000, -591828007083914060365824000000,
      -443944219907929446914457600000, -142313607051521946550272000000,
      -40790092375256947752960000000, -9230732815625311223808000000,
      -1281534686735986851840000000, -95570902205123788800000000, -3182055370260480000000000]]]

private def fifthOrderA1 : Fin 1 → Fin 1 → List ℤ := ![
  ![[2899475291294343310551810048000000, -8642850222886499310869938176000000,
      -61568323903436383657542234931200000, 390150524743356059714541374668800000,
      -501139690815697448149670952960000000, -2209143759095736809895175284326400000,
      10507363643809067153197667608166400000, -19501178193540449171623220399308800000,
      16640349860848852041610744037376000000, -1978763903064673753119639522508800000,
      -5604347805485630250789860120985600000, 1472539704583246630702443764121600000,
      787915667655610865756211983155200000, -29880380037249936115435044864000000,
      -72910284878944951394371633152000000, -22528750579543293873189027840000000,
      -11250202254850837423922872320000000, -3664204547197778998906060800000000,
      -670894284564786444867993600000000, -66746282161719723687936000000000,
      -2780018129925581045760000000000]]]

private def fifthOrderBareissChain : BareissChain 5 11 6 [1] fifthOrderA6 :=
  .cons [1] fifthOrderA6 fifthOrderA5 3 3
    [2872404480, 2687915780, 2163087080, 1209718380] (by decide) (by decide) (by decide) <|
  .cons (fifthOrderA6 0 0) fifthOrderA5 fifthOrderA4 1 5
    [136227397672960000, 109385825706854400, 80741020051788800, 57209758883763200,
      40232787354777600, 22877153592832000] (by decide) (by decide) (by decide) <|
  .cons (fifthOrderA5 0 0) fifthOrderA4 fifthOrderA3 7 8
    [731711739295002789937152000, 672048242511424617603072000, 569045105085811860160512000,
      451869595029364650243072000, 342332606177822621847552000, 249468615479509003133952000,
      170040722331438965225472000, 96720057266455427008512000, 35494124273555515932672000]
    (by decide) (by decide) (by decide) <|
  .cons (fifthOrderA4 0 0) fifthOrderA3 fifthOrderA2 7 12
    [17304794174211218649855173182095360000, 15552628773509284338477112413388800000,
      13408283184869498365216633430999040000, 11153852864171247035797813839790080000,
      9005130327245385715128774604881920000, 7100019634612792894981715277250560000,
      5498769407724012600781792739328000000, 4195801793865861729391978190602240000,
      3141392946631459556983351573217280000, 2269604048032917673008057117573120000,
      1526649542632323473633348167925760000, 891293737380565811637793927987200000,
      375858640600174610802805246525440000] (by decide) (by decide) (by decide) <|
  .cons (fifthOrderA3 0 0) fifthOrderA2 fifthOrderA1 91 16
    [2086842608339985882844627095550456358554828800000,
      1925330534430082557230603340514432338886656000000,
      1714106695079920068271387828465802608744857600000,
      1480126403730574812704007290685996921362841600000,
      1244557702785975625511625888103289403211776000000,
      1022521316475842296982203457004570546064588800000,
      823449344571630374713021453391738299219968000000,
      651881914968070947498359738841888867326361600000,
      508526064987510239306249435520222424045977600000,
      391415600346686554568850977022070996598784000000,
      297033901174742306732708451407593261026508800000,
      221292272336128312710010336873991912816640000000,
      160292273089313386183535150919161642326425600000,
      110838116060505129286797637446477549246873600000,
      70699583350932202624778061393833075146752000000,
      38649300337461332102592347390121217936588800000,
      14299121579948647769394228042850916892672000000] (by decide) (by decide) (by decide) <|
  .cons (fifthOrderA2 0 0) fifthOrderA1 (fun i ↦ i.elim0) 4199 20
    [8190661725618954806269085062048703072659603772669952000000,
      7635775571394287215957300992556601736205156227219456000000,
      6891760495676158635430997994319800428371035115487232000000,
      6049410860071177943199840731966736299097424385802240000000,
      5187047941418469024363590362345419536922601523773440000000,
      4362709655591261734514000269301491231749469259169792000000,
      3613094474623581323296319711182056652841990284640256000000,
      2956410567013546631284766791807148129005346375073792000000,
      2396961198166790673057374987449569829745210016399360000000,
      1929949868432721293736500115816821679914863212625920000000,
      1545581277457608923685103735075248205084248539922432000000,
      1232038961527405718100840118229548247285783756537856000000,
      977314944071099276149828330424825426152713357361152000000,
      770135506372952875144727425496758140807356381921280000000,
      600362924665576740958133590341202809545175544627200000000,
      459257563822628101855635418888287936994602356047872000000,
      339869599637156800844851862764051437204838344032256000000,
      237615999496269412268176580199276764709853763469312000000,
      150815815835221725722878123137829061728810303488000000000,
      80640541942336373288852714443910230200519260897280000000,
      29621549785751377440616430658670805425015448666112000000] (by decide) (by decide)
    (by decide) (.nil (fifthOrderA1 0 0) (fun i ↦ i.elim0))

private theorem fifthOrder_schurBorderMatch :
    schurBorderMatchZ 16 120 76800 fifthOrderMatZ fifthOrderA6 = true := by decide

end BareissCertificateData

noncomputable section

section FifthOrderIBPAndDerivative

/-- Vanishing of each of the fifth-order spatial integration-by-parts integrals
`∫ u(t, x)^α (ibpOp α (ibpMonomial 9 p))(ξ(t, x)) dx = 0` for `α > 1` and `t > 0`. -/
theorem integral_rpow_mul_ibpOp_ibpMonomial_nine_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 1 < α) {t : ℝ} (ht : 0 < t) (p : Fin 9 → ℕ) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
        (ibpOp α (ibpMonomial 9 p)) = 0 :=
  integral_rpow_mul_ibpOp_ibpMonomial_eq_zero hgc hM hg (by linarith)
    (hasAlphaHeatDecay_of_one_lt hα g) ht 5 p

/-- Vanishing of the integral of any linear combination over the `30`-element fifth-order
integration-by-parts family `weightedTupleSet 9 9` for `α > 1` and `t > 0`. -/
theorem integral_rpow_mul_sum_weightedTupleSet_nine_eq_zero {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 1 < α) {t : ℝ} (ht : 0 < t) (c : (Fin 9 → ℕ) → ℝ) :
    ∫ x : ℝ, (heatSolution g t x) ^ α *
      MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
        (∑ p ∈ weightedTupleSet 9 9, C (c p) * ibpOp α (ibpMonomial 9 p)) = 0 := by
  have hQ : (∑ p ∈ weightedTupleSet 9 9, C (c p) * ibpOp α (ibpMonomial 9 p)) =
      ibpOp α (∑ p ∈ weightedTupleSet 9 9, C (c p) * ibpMonomial 9 p) := by
    rw [ibpOp_sum]; exact Finset.sum_congr rfl fun p _ ↦ (ibpOp_C_mul α (c p) _).symm
  rw [hQ]
  exact integral_rpow_mul_ibpOp_eq_zero hgc hM hg (by linarith)
    (hasAlphaHeatDecay_of_one_lt hα g) ht _

/-- Explicit rational lower threshold `α₀ = 17 / 11` for nonnegativity of the fifth-order time
derivative of Tsallis differential entropy along the heat flow. -/
def fifthOrderThreshold : ℝ := 17 / 11

/-- Unfolding lemma for `fifthOrderThreshold`. -/
theorem fifthOrderThreshold_def : fifthOrderThreshold = 17 / 11 := rfl

/-- The explicit threshold `fifthOrderThreshold = 17 / 11` lies strictly inside `(1.54, 1.55)`. -/
theorem fifthOrderThreshold_mem_Ioo :
    fifthOrderThreshold ∈ Set.Ioo (154 / 100 : ℝ) (155 / 100 : ℝ) := by
  norm_num [fifthOrderThreshold_def, Set.mem_Ioo]

private lemma sub_two_mem_Icc_of_mem_fifthOrder {α : ℝ} (hα : α ∈ Set.Icc fifthOrderThreshold 2) :
    2 - α ∈ Set.Icc (0 : ℝ) (((5 : ℤ) : ℝ) / ((11 : ℤ) : ℝ)) := by
  rw [fifthOrderThreshold_def, Set.mem_Icc] at hα
  rw [Set.mem_Icc]; norm_num; constructor <;> linarith

/-- Positive semidefiniteness of the `7 × 7` evaluated certificate matrix on
`α ∈ [fifthOrderThreshold, 2]`. -/
theorem posSemidef_fifthOrderMatrix {α : ℝ} (hα : α ∈ Set.Icc fifthOrderThreshold 2) :
    (Matrix.of fun i j : Fin 7 ↦ evalPolyZ (fifthOrderMatZ i j) (2 - α) / 120).PosSemidef := by
  simpa using posSemidef_border_of_schurBorderMatchZ (D0 := 16) (Mden := 120) (S0 := 76800)
    (by decide) (by decide) (by decide) fifthOrder_schurBorderMatch fifthOrderBareissChain
    (sub_two_mem_Icc_of_mem_fifthOrder hα)

/-- Seven-element monomial basis `[X_5, X_2 X_3, X_1 X_4, X_1 X_2^2, X_1^2 X_3, X_1^3 X_2, X_1^5]`
of weighted degree `5` in log-derivative coordinates. -/
def fifthOrderBasisPoly : Fin 7 → MvPolynomial ℕ ℝ :=
  ![X 5, X 2 * X 3, X 1 * X 4, X 1 * X 2 ^ 2, X 1 ^ 2 * X 3, X 1 ^ 3 * X 2, X 1 ^ 5]

/-- Quadratic-form entropy production polynomial associated with `fifthOrderMatZ` and
`fifthOrderBasisPoly`. -/
def fifthOrderCertPoly (α : ℝ) : MvPolynomial ℕ ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    C (evalPolyZ (fifthOrderMatZ i j) (2 - α) / 120) *
      fifthOrderBasisPoly i * fifthOrderBasisPoly j

/-- Nonnegativity of `fifthOrderCertPoly α` evaluated at any `ξ : ℕ → ℝ` when
`α ∈ [fifthOrderThreshold, 2]`. -/
theorem fifthOrderCertPoly_eval_nonneg {α : ℝ} (hα : α ∈ Set.Icc fifthOrderThreshold 2)
    (ξ : ℕ → ℝ) : 0 ≤ MvPolynomial.eval ξ (fifthOrderCertPoly α) := by
  have hq := quadForm_border_nonnegZ (D0 := 16) (Mden := 120) (S0 := 76800)
    (by decide) (by decide) (by decide) fifthOrder_schurBorderMatch fifthOrderBareissChain
    (sub_two_mem_Icc_of_mem_fifthOrder hα) (fun i ↦ MvPolynomial.eval ξ (fifthOrderBasisPoly i))
  simp only [fifthOrderCertPoly, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  refine hq.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  push_cast; ring

/-- Explicit `30`-monomial integration-by-parts polynomial in `X_1, ..., X_9` reducing the fifth
iterated rescaled heat derivative `(dtHatOp α)^[5] 1` to `fifthOrderCertPoly α`. -/
def fifthOrderIBPPoly (α : ℝ) : MvPolynomial ℕ ℝ :=
  let c : ℝ → MvPolynomial ℕ ℝ := C
  let x : ℕ → MvPolynomial ℕ ℝ := X
  [c (3 * α ^ 4 / 2 - 26 * α ^ 3 / 5 + 51 * α ^ 2 / 10 - 7 * α / 5) * x 1 ^ 9,
    c (-41 * α ^ 4 / 20 + 21 * α ^ 3 / 4 - 7 * α ^ 2 / 5 - 9 * α / 5) * (x 1 ^ 7 * x 2),
    c (-73 * α ^ 4 / 20 + 243 * α ^ 3 / 10 - 947 * α ^ 2 / 20 + 267 * α / 10) * (x 1 ^ 5 * x 2 ^ 2),
    c (25 * α ^ 4 / 2 - 1271 * α ^ 3 / 20 + 2063 * α ^ 2 / 20 - 521 * α / 10) * (x 1 ^ 3 * x 2 ^ 3),
    c (α ^ 5 - 10 * α ^ 4 + 35 * α ^ 3 - 50 * α ^ 2 + 24 * α) * (x 1 * x 2 ^ 4),
    c (-83 * α ^ 4 / 20 + 71 * α ^ 3 / 4 - 121 * α ^ 2 / 5 + 53 * α / 5) * (x 1 ^ 6 * x 3),
    c (19 * α ^ 4 / 2 - 1029 * α ^ 3 / 20 + 1757 * α ^ 2 / 20 - 459 * α / 10) *
      (x 1 ^ 4 * x 2 * x 3),
    c (-137 * α ^ 4 / 5 + 667 * α ^ 3 / 5 - 1042 * α ^ 2 / 5 + 512 * α / 5) *
      (x 1 ^ 2 * x 2 ^ 2 * x 3),
    c (183 * α ^ 4 / 20 - 983 * α ^ 3 / 20 + 417 * α ^ 2 / 5 - 217 * α / 5) * (x 2 ^ 3 * x 3),
    c (83 * α ^ 4 / 20 - 61 * α ^ 3 / 5 + 151 * α ^ 2 / 20 + α / 2) * (x 1 ^ 3 * x 3 ^ 2),
    c (-14 * α ^ 5 / 3 + 73 * α ^ 4 / 2 - 307 * α ^ 3 / 3 + 243 * α ^ 2 / 2 - 51 * α) *
      (x 1 * x 2 * x 3 ^ 2),
    c (14 * α ^ 4 / 3 - 45 * α ^ 3 / 2 + 209 * α ^ 2 / 6 - 17 * α) * x 3 ^ 3,
    c (37 * α ^ 4 / 10 - 361 * α ^ 3 / 20 + 113 * α ^ 2 / 4 - 139 * α / 10) * (x 1 ^ 5 * x 4),
    c (-104 * α ^ 4 / 5 + 514 * α ^ 3 / 5 - 814 * α ^ 2 / 5 + 404 * α / 5) * (x 1 ^ 3 * x 2 * x 4),
    c (17 * α ^ 4 / 20 - 217 * α ^ 3 / 20 + 133 * α ^ 2 / 5 - 83 * α / 5) * (x 1 * x 2 ^ 2 * x 4),
    c (116 * α ^ 4 / 5 - 579 * α ^ 3 / 5 + 185 * α ^ 2 - 462 * α / 5) * (x 1 ^ 2 * x 3 * x 4),
    c (-14 * α ^ 4 + 135 * α ^ 3 / 2 - 209 * α ^ 2 / 2 + 51 * α) * (x 2 * x 3 * x 4),
    c (14 * α ^ 4 - 105 * α ^ 3 / 2 + 119 * α ^ 2 / 2 - 21 * α) * (x 1 * x 4 ^ 2),
    c (α ^ 5 - 10 * α ^ 4 + 35 * α ^ 3 - 50 * α ^ 2 + 24 * α) * (x 1 ^ 4 * x 5),
    c (11 * α ^ 4 - 66 * α ^ 3 + 121 * α ^ 2 - 66 * α) * (x 1 ^ 2 * x 2 * x 5),
    c (18 * α ^ 3 - 54 * α ^ 2 + 36 * α) * (x 2 ^ 2 * x 5),
    c (14 * α ^ 3 - 42 * α ^ 2 + 28 * α) * (x 1 * x 3 * x 5),
    c (16 * α ^ 2 - 16 * α) * (x 4 * x 5),
    c (-α ^ 4 + 6 * α ^ 3 - 11 * α ^ 2 + 6 * α) * (x 1 ^ 3 * x 6),
    c (-8 * α ^ 3 + 24 * α ^ 2 - 16 * α) * (x 1 * x 2 * x 6),
    c (-6 * α ^ 2 + 6 * α) * (x 3 * x 6), c (α ^ 3 - 3 * α ^ 2 + 2 * α) * (x 1 ^ 2 * x 7),
    c (6 * α ^ 2 - 6 * α) * (x 2 * x 7), c (-α ^ 2 + α) * (x 1 * x 8), c α * x 9].sum

/-- Exact algebraic integration-by-parts decomposition of `(dtHatOp α)^[5] 1` into
`fifthOrderCertPoly α` and `ibpOp α (fifthOrderIBPPoly α)`. -/
theorem fifthOrderCertPoly_ibp_eq (α : ℝ) :
    C ((-1 : ℝ) ^ 5 * α * (α - 1)) * fifthOrderCertPoly α +
      ibpOp α (fifthOrderIBPPoly α) = (dtHatOp α)^[5] 1 := by
  rw [dtHatOp_iter_five_one, fifthOrderCertPoly, fifthOrderIBPPoly, ibpOp_eq_add_stepDeriv]
  simp only [List.sum_cons, List.sum_nil, add_zero, stepDeriv_add, stepDeriv_mul, stepDeriv_pow,
    stepDeriv_C, stepDeriv_X]
  refine MvPolynomial.funext fun ξ ↦ ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fifthOrderMatZ, fifthOrderBasisPoly,
    Matrix.cons_val_zero, Matrix.cons_val_succ, evalPolyZ_cons, evalPolyZ_nil,
    map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_ofNat, eval_C, eval_X,
    Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Nat.cast_ofNat]
  ring

/-- Exact integral representation for the fifth time derivative of Tsallis differential entropy
along the heat flow for all `α > 1` and `t > 0`. -/
theorem iteratedDeriv_five_tsallisDiffEntropy_eq {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 1 < α) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 5 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t =
      (α / 32) * ∫ x : ℝ, (heatSolution g t x) ^ α *
        MvPolynomial.eval (fun i ↦ logDerivCoord (heatSolution g t) i x)
          (fifthOrderCertPoly α) := by
  rw [iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp hgc hM hg (by linarith) (by linarith)
    (hasAlphaHeatDecay_of_one_lt hα g) (by decide : 1 ≤ 5) ht (fifthOrderCertPoly_ibp_eq α)]
  ring

/-- Nonnegativity of the fifth time derivative of Tsallis differential entropy along the heat flow
on the closed interval `α ∈ [fifthOrderThreshold, 2]` for `t > 0`. -/
theorem iteratedDeriv_five_tsallisDiffEntropy_nonneg_of_mem_Icc {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Set.Icc fifthOrderThreshold 2) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 5 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t := by
  have hα1 : 1 < α := by rw [fifthOrderThreshold_def] at hα; linarith [hα.1]
  rw [iteratedDeriv_five_tsallisDiffEntropy_eq hgc hM hg hα1 ht]
  refine mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg ?_ ?_)
  · exact Real.rpow_nonneg (pos_heatSolution hgc hg ht x).le α
  · exact fifthOrderCertPoly_eval_nonneg hα _

/-- Nonnegativity of the fifth time derivative of Tsallis differential entropy along the heat flow
for every `α ∈ (fifthOrderThreshold, 2)` and `t > 0`. -/
theorem iteratedDeriv_five_tsallisDiffEntropy_nonneg {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Set.Ioo fifthOrderThreshold 2) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 5 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t :=
  iteratedDeriv_five_tsallisDiffEntropy_nonneg_of_mem_Icc hgc hM hg
    (Set.Ioo_subset_Icc_self hα) ht

/-- Existential threshold formulation: there exists `α₀ ∈ (1.54, 1.55)` such that for every bounded
continuous probability density `g`, every `α ∈ (α₀, 2)`, and every `t > 0`, the fifth time
derivative of Tsallis differential entropy along the heat flow is nonnegative. -/
theorem exists_threshold_iteratedDeriv_five_tsallisDiffEntropy_nonneg :
    ∃ α₀ ∈ Set.Ioo (154 / 100 : ℝ) (155 / 100 : ℝ),
      ∀ {g : ℝ → ℝ} {M α t : ℝ},
        Continuous g → (∀ y, |g y| ≤ M) → InformationTheory.IsProbabilityDensity g →
        α ∈ Set.Ioo α₀ 2 → 0 < t →
        0 ≤ iteratedDeriv 5 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t :=
  ⟨fifthOrderThreshold, fifthOrderThreshold_mem_Ioo, fun hgc hM hg hα ht ↦
    iteratedDeriv_five_tsallisDiffEntropy_nonneg hgc hM hg hα ht⟩

end FifthOrderIBPAndDerivative

section ExampleNineFifthsSOS

/-- Explicit seven-term radical sum-of-squares expression in `ξ_1, ..., ξ_5` governing the fifth
time derivative of Tsallis differential entropy at `α = 9 / 5`. -/
def fifthOrderSOSNineFifths (ξ : ℕ → ℝ) : ℝ :=
  (2 * Real.sqrt (3 / 5) * ξ 1 ^ 5 - 239 / 92 * Real.sqrt (3 / 5) * ξ 2 * ξ 1 ^ 3 -
      5939 * Real.sqrt (5 / 3) * ξ 3 * ξ 1 ^ 2 / 11776 + 2 * ξ 2 ^ 2 * ξ 1 / Real.sqrt 15 -
      46199 * ξ 4 * ξ 1 / (25600 * Real.sqrt 15) + 9 / 20 * Real.sqrt (3 / 5) * ξ 2 * ξ 3 +
      2687 * ξ 5 / (1000 * Real.sqrt 15)) ^ 2 +
    (1 / 92 * Real.sqrt (25517 / 5) * ξ 2 * ξ 1 ^ 3 -
      18290909 * ξ 3 * ξ 1 ^ 2 / (58880 * Real.sqrt 127585) -
      13534 * ξ 2 ^ 2 * ξ 1 / (25 * Real.sqrt 127585) +
      12840167 * ξ 4 * ξ 1 / (25600 * Real.sqrt 127585) +
      661 / 20 * Real.sqrt (17 / 7505) * ξ 2 * ξ 3 -
      1312807 * ξ 5 / (1000 * Real.sqrt 127585)) ^ 2 +
    (1 / 320 * Real.sqrt (576677843801 / 8803365) * ξ 3 * ξ 1 ^ 2 -
      2277524879 / 50 * Real.sqrt (23 / 220726328104051755) * ξ 2 ^ 2 * ξ 1 +
      742659980941 * Real.sqrt (23 / 220726328104051755) * ξ 4 * ξ 1 / 25600 -
      14756469 / 100 * Real.sqrt (1173 / 4327967217726505) * ξ 2 * ξ 3 +
      4907107601 / 250 * Real.sqrt (23 / 220726328104051755) * ξ 5) ^ 2 +
    (1 / 50 * Real.sqrt (417614607411981 / 576677843801) * ξ 1 * ξ 2 ^ 2 -
      5272521222948383 * ξ 3 * ξ 2 / (500 * Real.sqrt 240829091342142315973979781) -
      92609500742614817 * ξ 1 * ξ 4 / (25600 * Real.sqrt 240829091342142315973979781) -
      1173233705842694 * ξ 5 / (125 * Real.sqrt 240829091342142315973979781)) ^ 2 +
    (-94886586035603628733 / 25 *
        Real.sqrt (2 / 152946227793184782680970968262398165595) * ξ 2 * ξ 3 +
      Real.sqrt (73247546938558973587099 / 4176146074119810) * ξ 1 * ξ 4 / 12800 +
      1255220144119365709729 * ξ 5 /
        (250 * Real.sqrt 305892455586369565361941936524796331190)) ^ 2 +
    (1 / 250 *
        Real.sqrt (112238553261609866098264097 / 146495093877117947174198) * ξ 2 * ξ 3 -
      62519425547411619227833381 / 25 *
        Real.sqrt (2 / 8221198698345720047203938598348120739517134084603) * ξ 5) ^ 2 +
    7904729769252907453736008579 * ξ 5 ^ 2 / 14029819157701233262283012125000

/-- Pointwise nonnegativity of the seven-term sum of squares `fifthOrderSOSNineFifths ξ`. -/
theorem fifthOrderSOSNineFifths_nonneg (ξ : ℕ → ℝ) : 0 ≤ fifthOrderSOSNineFifths ξ := by
  unfold fifthOrderSOSNineFifths; positivity

/-- Rational-coefficient `25`-monomial multivariate polynomial equal to `fifthOrderSOSNineFifths`
upon evaluation. -/
def fifthOrderRationalPolyNineFifths : MvPolynomial ℕ ℝ :=
  C (12 / 5) * X 1 ^ 10 - C (717 / 115) * X 1 ^ 8 * X 2 - C (5939 / 2944) * X 1 ^ 7 * X 3 +
    C (719 / 115) * X 1 ^ 6 * X 2 ^ 2 - C (46199 / 32000) * X 1 ^ 6 * X 4 +
    C (7519 / 3200) * X 1 ^ 5 * X 2 * X 3 + C (2687 / 1250) * X 1 ^ 5 * X 5 -
    C (554 / 125) * X 1 ^ 4 * X 2 ^ 3 + C (507 / 125) * X 1 ^ 4 * X 2 * X 4 +
    C (91 / 50) * X 1 ^ 4 * X 3 ^ 2 + C (113 / 50) * X 1 ^ 3 * X 2 ^ 2 * X 3 -
    C (17 / 2) * X 1 ^ 3 * X 2 * X 5 - C (681 / 500) * X 1 ^ 3 * X 3 * X 4 +
    C (3837 / 1250) * X 1 ^ 2 * X 2 ^ 4 - C (658 / 125) * X 1 ^ 2 * X 2 ^ 2 * X 4 -
    C (4141 / 1250) * X 1 ^ 2 * X 2 * X 3 ^ 2 + C (581 / 100) * X 1 ^ 2 * X 3 * X 5 +
    C (1219 / 500) * X 1 ^ 2 * X 4 ^ 2 - C (1267 / 250) * X 1 * X 2 ^ 3 * X 3 +
    C (551 / 50) * X 1 * X 2 ^ 2 * X 5 + C (102 / 25) * X 1 * X 2 * X 3 * X 4 -
    C (519 / 50) * X 1 * X 4 * X 5 + C (408 / 125) * X 2 ^ 2 * X 3 ^ 2 -
    C (1081 / 100) * X 2 * X 3 * X 5 + 16 * X 5 ^ 2

private lemma sqrt_eq_div_sqrt {a c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : c ^ 2 / d = a) :
    Real.sqrt a = c / Real.sqrt d := by
  rw [← Real.sqrt_sq (div_nonneg hc (Real.sqrt_nonneg d)), div_pow, Real.sq_sqrt hd, h]

private lemma sqrt_eq_mul_sqrt {a c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (h : c ^ 2 * u = a) :
    Real.sqrt a = c * Real.sqrt u := by
  rw [← Real.sqrt_sq (mul_nonneg hc (Real.sqrt_nonneg u)), mul_pow, Real.sq_sqrt hu, h]

private lemma div_sqrt_sq {d : ℝ} (hd : 0 ≤ d) (b : ℝ) : (b / Real.sqrt d) ^ 2 = b ^ 2 / d := by
  rw [div_pow, Real.sq_sqrt hd]

private lemma mul_sqrt_sq {u : ℝ} (hu : 0 ≤ u) (b : ℝ) : (b * Real.sqrt u) ^ 2 = b ^ 2 * u := by
  rw [mul_pow, Real.sq_sqrt hu]

/-- Expanding the seven-term radical sum of squares `fifthOrderSOSNineFifths ξ` yields the exact
rational polynomial `fifthOrderRationalPolyNineFifths` evaluated at `ξ`. -/
theorem fifthOrderSOSNineFifths_eq_eval (ξ : ℕ → ℝ) :
    fifthOrderSOSNineFifths ξ = MvPolynomial.eval ξ fifthOrderRationalPolyNineFifths := by
  have h1a : Real.sqrt (3 / 5) = 3 / Real.sqrt 15 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h1b : Real.sqrt (5 / 3) = 5 / Real.sqrt 15 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h2a : Real.sqrt (25517 / 5) = 25517 / Real.sqrt 127585 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h2b : Real.sqrt (17 / 7505) = 17 / Real.sqrt 127585 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h3a : Real.sqrt (576677843801 / 8803365) =
      (576677843801 / 23) * Real.sqrt (23 / 220726328104051755) :=
    sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h3b : Real.sqrt (1173 / 4327967217726505) = 51 * Real.sqrt (23 / 220726328104051755) :=
    sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h4a : Real.sqrt (417614607411981 / 576677843801) =
      417614607411981 / Real.sqrt 240829091342142315973979781 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h5a : Real.sqrt (2 / 152946227793184782680970968262398165595) =
      2 / Real.sqrt 305892455586369565361941936524796331190 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h5b : Real.sqrt (73247546938558973587099 / 4176146074119810) =
      73247546938558973587099 / Real.sqrt 305892455586369565361941936524796331190 :=
    sqrt_eq_div_sqrt (by norm_num) (by norm_num) (by norm_num)
  have h6a : Real.sqrt (112238553261609866098264097 / 146495093877117947174198) =
      (112238553261609866098264097 / 2) *
        Real.sqrt (2 / 8221198698345720047203938598348120739517134084603) :=
    sqrt_eq_mul_sqrt (by norm_num) (by norm_num) (by norm_num)
  have hlin : fifthOrderSOSNineFifths ξ =
      ((6 * ξ 1 ^ 5 - 717 / 92 * ξ 2 * ξ 1 ^ 3 - 29695 / 11776 * ξ 3 * ξ 1 ^ 2 +
          2 * ξ 2 ^ 2 * ξ 1 - 46199 / 25600 * ξ 4 * ξ 1 + 27 / 20 * ξ 2 * ξ 3 +
          2687 / 1000 * ξ 5) / Real.sqrt 15) ^ 2 +
      ((25517 / 92 * ξ 2 * ξ 1 ^ 3 - 18290909 / 58880 * ξ 3 * ξ 1 ^ 2 -
          13534 / 25 * ξ 2 ^ 2 * ξ 1 + 12840167 / 25600 * ξ 4 * ξ 1 +
          11237 / 20 * ξ 2 * ξ 3 - 1312807 / 1000 * ξ 5) / Real.sqrt 127585) ^ 2 +
      ((576677843801 / 7360 * ξ 3 * ξ 1 ^ 2 - 2277524879 / 50 * ξ 2 ^ 2 * ξ 1 +
          742659980941 / 25600 * ξ 4 * ξ 1 - 752579919 / 100 * ξ 2 * ξ 3 +
          4907107601 / 250 * ξ 5) * Real.sqrt (23 / 220726328104051755)) ^ 2 +
      ((417614607411981 / 50 * ξ 1 * ξ 2 ^ 2 - 5272521222948383 / 500 * ξ 3 * ξ 2 -
          92609500742614817 / 25600 * ξ 1 * ξ 4 - 1173233705842694 / 125 * ξ 5) /
          Real.sqrt 240829091342142315973979781) ^ 2 +
      ((-189773172071207257466 / 25 * ξ 2 * ξ 3 +
          73247546938558973587099 / 12800 * ξ 1 * ξ 4 +
          1255220144119365709729 / 250 * ξ 5) /
          Real.sqrt 305892455586369565361941936524796331190) ^ 2 +
      ((112238553261609866098264097 / 500 * ξ 2 * ξ 3 -
          62519425547411619227833381 / 25 * ξ 5) *
          Real.sqrt (2 / 8221198698345720047203938598348120739517134084603)) ^ 2 +
      7904729769252907453736008579 * ξ 5 ^ 2 / 14029819157701233262283012125000 := by
    unfold fifthOrderSOSNineFifths; rw [h1a, h1b, h2a, h2b, h3a, h3b, h4a, h5a, h5b, h6a]; ring
  rw [hlin, div_sqrt_sq (by norm_num), div_sqrt_sq (by norm_num), mul_sqrt_sq (by norm_num),
    div_sqrt_sq (by norm_num), div_sqrt_sq (by norm_num), mul_sqrt_sq (by norm_num),
    fifthOrderRationalPolyNineFifths]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X]; ring

/-- Explicit `30`-monomial rational integration-by-parts polynomial in `X_1, ..., X_9` reducing
`(dtHatOp (9 / 5))^[5] 1` to `fifthOrderRationalPolyNineFifths`. -/
def fifthOrderIBPPolyNineFifths : MvPolynomial ℕ ℝ :=
  C (-12 / 25) * X 1 ^ 9 + C (432 / 575) * (X 1 ^ 7 * X 2) +
    C (-18 / 25) * (X 1 ^ 5 * X 2 ^ 2) + C (414 / 625) * (X 1 ^ 3 * X 2 ^ 3) +
    C (-2376 / 3125) * (X 1 * X 2 ^ 4) + C (45 / 64) * (X 1 ^ 6 * X 3) +
    C (-18 / 125) * (X 1 ^ 4 * X 2 * X 3) + C (-72 / 125) * (X 1 ^ 2 * X 2 ^ 2 * X 3) +
    C (882 / 625) * (X 2 ^ 3 * X 3) + C (-108 / 125) * (X 1 ^ 3 * X 3 ^ 2) +
    C (1458 / 3125) * (X 1 * X 2 * X 3 ^ 2) + C (243 / 625) * X 3 ^ 3 +
    C (414 / 625) * (X 1 ^ 5 * X 4) + C (-522 / 625) * (X 1 ^ 3 * X 2 * X 4) +
    C (1278 / 625) * (X 1 * X 2 ^ 2 * X 4) + C (-171 / 625) * (X 1 ^ 2 * X 3 * X 4) +
    C (-729 / 625) * (X 2 * X 3 * X 4) + C (-1971 / 625) * (X 1 * X 4 ^ 2) +
    C (-2376 / 3125) * (X 1 ^ 4 * X 5) + C (2376 / 625) * (X 1 ^ 2 * X 2 * X 5) +
    C (-648 / 125) * (X 2 ^ 2 * X 5) + C (-504 / 125) * (X 1 * X 3 * X 5) +
    C (576 / 25) * (X 4 * X 5) + C (-216 / 625) * (X 1 ^ 3 * X 6) +
    C (288 / 125) * (X 1 * X 2 * X 6) + C (-216 / 25) * (X 3 * X 6) +
    C (-36 / 125) * (X 1 ^ 2 * X 7) + C (216 / 25) * (X 2 * X 7) + C (-36 / 25) * (X 1 * X 8) +
    C (9 / 5) * X 9

/-- Exact algebraic integration-by-parts decomposition of `(dtHatOp (9 / 5))^[5] 1` into
`fifthOrderRationalPolyNineFifths` and `ibpOp (9 / 5) fifthOrderIBPPolyNineFifths`. -/
theorem fifthOrderRationalPolyNineFifths_ibp_eq :
    C ((-1 : ℝ) ^ 5 * (9 / 5) * (9 / 5 - 1)) * fifthOrderRationalPolyNineFifths +
      ibpOp (9 / 5) fifthOrderIBPPolyNineFifths = (dtHatOp (9 / 5))^[5] 1 := by
  rw [dtHatOp_iter_five_one, fifthOrderRationalPolyNineFifths, fifthOrderIBPPolyNineFifths,
    ibpOp_eq_add_stepDeriv]
  simp only [stepDeriv_add, stepDeriv_mul, stepDeriv_pow, stepDeriv_C, stepDeriv_X]
  refine MvPolynomial.funext fun ξ ↦ ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_ofNat, eval_C, eval_X,
    Nat.cast_ofNat]; ring

/-- Explicit sum-of-squares integral identity for the fifth time derivative of Tsallis differential
entropy at `α = 9 / 5` along the heat flow (`t > 0`). -/
theorem iteratedDeriv_five_tsallisDiffEntropy_nine_fifths_eq_sos {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 5 (fun s : ℝ ↦ tsallisDiffEntropy (9 / 5) (heatSolution g s)) t =
      ((9 / 5 : ℝ) / 32) * ∫ x : ℝ, (heatSolution g t x) ^ (9 / 5 : ℝ) *
        fifthOrderSOSNineFifths (fun i ↦ logDerivCoord (heatSolution g t) i x) := by
  rw [iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp hgc hM hg (by norm_num) (by norm_num)
    (hasAlphaHeatDecay_of_one_lt (by norm_num : (1 : ℝ) < 9 / 5) g) (by decide : 1 ≤ 5) ht
    fifthOrderRationalPolyNineFifths_ibp_eq]
  simp only [fifthOrderSOSNineFifths_eq_eval]
  ring

end ExampleNineFifthsSOS

end

end Papers.arxiv_2212_09269
