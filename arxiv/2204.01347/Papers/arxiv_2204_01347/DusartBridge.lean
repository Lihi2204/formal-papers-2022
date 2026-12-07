module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Integrality and
   some evaluations of odd multiple harmonic sums", arXiv:2204.01347v1,
   https://arxiv.org/abs/2204.01347v1. Original paper copyright (c) 2022 Zhonghua Li, Zhenlu Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_01347.Defs

import PaperLib.NumberTheory.Prime.ShortIntervalGaps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Explicit Dusart Prime-Gap Bridge and Analytic Inequalities for `arXiv:2204.01347v1`

This module derives Dusart's short-interval prime bound for $x \ge 3275$ (Section 2,
Lemma 2.5 of Li–Wang, `arXiv:2204.01347v1`) from the canonical `PaperLib` pillar
`PaperLib.Nat.dusart_exists_prime_Ioc` ($x \ge 396738$) together with a verified finite prime ladder
covering $[3275, 396738]$, and establishes the analytic inequalities and prime-existence
consequences used in Section 2 (Lemma 2.6, Remark 2.7, and the large-$n$ odd-multiple prime
existence lemma).

## Main declarations

- `Papers.arxiv_2204_01347.lemma_dusart`: for every $x \ge 3275$, there exists a prime $p$
  with $x < p \le x (1 + 1 / (2 (\log x)^2))$.
- `Papers.arxiv_2204_01347.lemma_2_6_x_ge_3275`: for $n \ge 30000$ and
  $r < e (\frac{1}{2} \log(2n - 1) + 1)$, we have $3275 \le 2n / (r + 1/2)$.
- `Papers.arxiv_2204_01347.lemma_2_6_sqrt_gt_r_add_one`: under the same hypotheses,
  $r + 1 < \sqrt{2n}$.
- `Papers.arxiv_2204_01347.lemma_2_6_log_sq_gt_r`: under the same hypotheses,
  $r < (\log (2n / (r + 1/2)))^2$.
- `Papers.arxiv_2204_01347.exists_odd_mult_prime_of_large_n`: for $r \ge 1$, $n \ge 65000$,
  and $r < e (\frac{1}{2} \log(2n - 1) + 1)$, there exists an odd prime $p > 2r - 1$ with
  $(2r - 1) p \le 2n - 1 < (2r + 1) p$.
- `Papers.arxiv_2204_01347.exists_prime_setB_of_ge_dusart`: for $1 \le r \le 20$ and
  $(r + 1) \cdot 3275 \le 2n$, we have $2n \in B_r$.
-/

public section

namespace Papers.arxiv_2204_01347

/-! ### 1. Verified Prime Ladders Covering `[3275, 396738]` -/

private def smallDivisors23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def smallPrimesLo : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271
]

private def smallPrimesHi : List ℕ := [
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631
]

private def ladder0 : List (List ℕ) := [
  [3299, 3323, 3347, 3371, 3391, 3413, 3433, 3457, 3469, 3491, 3511, 3533, 3559, 3583, 3607]
]

private def ladder1 : List (List ℕ) := [
  [3623, 3643, 3659, 3677, 3701, 3727, 3739, 3761, 3779, 3803, 3823, 3847, 3863, 3889, 3911,
   3931, 3947, 3967, 3989, 4013, 4027, 4051, 4079, 4099, 4127, 4153, 4177, 4201, 4229, 4253,
   4273, 4297, 4327, 4357, 4373, 4397, 4423]
]

private def ladder2 : List (List ℕ) := [
  [4423, 4451, 4481, 4507, 4523, 4549, 4567, 4597, 4621, 4651, 4679, 4703, 4733, 4759, 4789,
   4817, 4831, 4861, 4889, 4919, 4951, 4973, 5003]
]

private def ladder3 : List (List ℕ) := [
  [5023, 5051, 5081, 5107, 5119, 5147, 5171, 5197, 5227, 5237, 5261, 5281, 5309, 5333, 5351,
   5381, 5413, 5443, 5471, 5503, 5531, 5563, 5591, 5623, 5657, 5689, 5717, 5749, 5783, 5813,
   5843, 5879, 5903, 5939, 5953, 5987, 6011, 6047, 6079, 6113, 6143, 6173, 6211, 6247, 6277,
   6311, 6343, 6379, 6397, 6427, 6451, 6481, 6521, 6553, 6581, 6619, 6659, 6691, 6719, 6737],
  [6763, 6803, 6841, 6883, 6917, 6959, 7001, 7043, 7079, 7121, 7159, 7193, 7237, 7253, 7297,
   7333, 7369, 7411, 7451, 7489, 7529, 7573, 7607, 7649, 7691, 7727, 7759, 7793, 7841, 7883,
   7927, 7963, 8011]
]

private def ladder4 : List (List ℕ) := [
  [8039, 8081, 8123, 8167, 8209, 8243, 8287, 8329, 8369, 8389, 8431, 8467, 8513, 8543, 8581,
   8627, 8669, 8713, 8761, 8807, 8849, 8893, 8941, 8971, 9013, 9059, 9109, 9157, 9203, 9241,
   9283, 9323, 9371, 9421, 9473, 9521, 9551, 9601, 9649, 9697, 9749, 9791, 9839, 9887, 9941,
   9973, 10009, 10061, 10111, 10163, 10211, 10267, 10321, 10369, 10399, 10453, 10501, 10559,
   10613, 10667],
  [10723, 10781, 10837, 10891, 10949, 11003, 11059, 11119, 11177, 11213, 11273, 11329, 11383,
   11443, 11503, 11551, 11597, 11657, 11719, 11783, 11839, 11903, 11959, 12011, 12073, 12119,
   12163, 12227, 12289, 12347, 12413, 12479, 12547, 12613, 12671, 12739, 12809, 12853, 12923,
   12983, 13049]
]

private def ladder5 : List (List ℕ) := [
  [13063, 13127, 13187, 13249, 13313, 13367, 13421, 13487, 13553, 13619, 13687, 13751, 13807,
   13873, 13933, 13999, 14057, 14107, 14177, 14243, 14303, 14369, 14437, 14503, 14563, 14633,
   14699, 14771, 14843, 14897, 14969, 15031, 15101, 15173, 15241, 15313, 15383, 15451, 15527,
   15601, 15679, 15749, 15823, 15901, 15973, 16033, 16111, 16189, 16267, 16339, 16417, 16493,
   16573, 16651, 16729, 16811, 16889, 16963, 17047, 17123],
  [17207, 17293, 17377, 17449, 17519, 17599, 17683, 17761, 17839, 17923, 17989, 18077, 18149,
   18233, 18313, 18401, 18493, 18583, 18671, 18757, 18839, 18919, 19013, 19087, 19181, 19273,
   19333, 19429, 19507, 19603, 19699, 19793, 19891, 19979, 20071, 20161, 20261, 20359, 20443,
   20543, 20641, 20743, 20809, 20903, 21001]
]

private def ladder6 : List (List ℕ) := [
  [21089, 21179, 21269, 21347, 21433, 21529, 21617, 21713, 21803, 21893, 21991, 22079, 22171,
   22271, 22369, 22469, 22567, 22669, 22769, 22871, 22973, 23071, 23173, 23269, 23371, 23473,
   23567, 23671, 23773, 23879, 23981, 24083, 24181, 24281, 24379, 24481, 24571, 24677, 24781,
   24889, 24989, 25097, 25189, 25301, 25411, 25523, 25633, 25747, 25849, 25951, 26053, 26161,
   26267, 26371, 26489, 26597, 26717, 26833, 26953, 27073],
  [27191, 27299, 27409, 27529, 27653, 27773, 27893, 28019, 28123, 28229, 28351, 28477, 28603,
   28729, 28843, 28961, 29077, 29207, 29339, 29453, 29581, 29683, 29803, 29927, 30059, 30187,
   30323, 30449, 30577, 30713, 30851, 30983, 31123, 31259, 31397, 31531, 31667, 31799, 31907,
   32051, 32191, 32327, 32467, 32611, 32749, 32887, 33029, 33161, 33311, 33461, 33601, 33751,
   33893, 34039]
]

private def ladder7 : List (List ℕ) := [
  [34129, 34267, 34403, 34543, 34679, 34819, 34961, 35099, 35227, 35363, 35509, 35617, 35759,
   35899, 36037, 36161, 36307, 36457, 36607, 36749, 36899, 37049, 37201, 37339, 37493, 37643,
   37783, 37907, 38053, 38201, 38351, 38501, 38653, 38803, 38959, 39119, 39251, 39409, 39569,
   39727, 39887, 40039, 40193, 40357, 40519, 40639, 40801, 40961, 41117, 41281, 41443, 41611,
   41777, 41947, 42101, 42257, 42409, 42577, 42751, 42923],
  [43093, 43271, 43441, 43613, 43793, 43973, 44131, 44293, 44453, 44633, 44809, 44987, 45161,
   45343, 45523, 45707, 45893, 46073, 46261, 46451, 46639, 46831, 47017, 47207, 47389, 47581,
   47777, 47969, 48163, 48353, 48541, 48733, 48907, 49109, 49307, 49499, 49697, 49891, 50093,
   50291, 50497, 50683, 50891, 51071, 51263, 51473, 51683, 51893, 52103, 52313, 52529, 52733,
   52937, 53149, 53359, 53569, 53783, 54001, 54217, 54437],
  [54647, 54869, 55079]
]

private def ladder8 : List (List ℕ) := [
  [55207, 55411, 55619, 55823, 56009, 56209, 56417, 56629, 56827, 57041, 57251, 57467, 57679,
   57881, 58099, 58313, 58511, 58727, 58943, 59159, 59377, 59581, 59797, 60017, 60223, 60449,
   60661, 60889, 61099, 61297, 61519, 61751, 61981, 62213, 62423, 62653, 62873, 63103, 63337,
   63559, 63793, 64033, 64271, 64513, 64747, 64969, 65213, 65449, 65687, 65929, 66173, 66413,
   66653, 66889, 67141, 67391, 67631, 67883, 68113, 68351],
  [68597, 68821, 69073, 69317, 69557, 69809, 70067, 70327, 70589, 70853, 71119, 71387, 71647,
   71917, 72173, 72431, 72701, 72973, 73243, 73517, 73783, 74051, 74323, 74597, 74873, 75149,
   75431, 75709, 75991, 76261, 76543, 76831, 77101, 77383, 77659, 77951, 78241, 78517, 78809,
   79103, 79399, 79697, 79997, 80287, 80567, 80863, 81163, 81463, 81769, 82073, 82373, 82657,
   82963, 83273, 83579, 83891, 84199, 84509, 84827, 85147],
  [85453, 85751, 86069, 86389, 86711, 87037, 87359, 87683, 88007, 88339, 88667, 88997, 89329]
]

private def ladder9 : List (List ℕ) := [
  [89303, 89611, 89917, 90227, 90533, 90847, 91159, 91463, 91771, 92083, 92401, 92717, 93001,
   93323, 93637, 93949, 94273, 94597, 94907, 95233, 95561, 95891, 96223, 96557, 96857, 97187,
   97523, 97861, 98179, 98519, 98849, 99191, 99529, 99871, 100213, 100559, 100907, 101221,
   101561, 101891, 102241, 102593, 102931, 103237, 103591, 103919, 104243, 104597, 104959,
   105323, 105683, 106033, 106397, 106759, 107123, 107473, 107843, 108217, 108587, 108961],
  [109331, 109673, 110051, 110431, 110813, 111191, 111577, 111959, 112339, 112691, 113081,
   113467, 113843, 114229, 114617, 115013, 115399, 115793, 116191, 116593, 116993, 117389,
   117787, 118189, 118589, 118973, 119363, 119773, 120181, 120587, 121001, 121421, 121789,
   122209, 122611, 123031, 123457, 123863, 124291, 124721, 125149, 125551, 125963, 126397,
   126827, 127261, 127691, 128119, 128563, 129001, 129443, 129887, 130337, 130787, 131231,
   131671, 132113, 132547, 132989, 133447],
  [133877, 134341, 134807, 135271, 135731, 136193, 136657, 137131, 137597, 138071, 138547,
   139021, 139501, 139981, 140453, 140939, 141413, 141871, 142357, 142841, 143333, 143827,
   144323]
]

private def ladder10 : List (List ℕ) := [
  [144451, 144899, 145361, 145823, 146273, 146719, 147179, 147647, 148091, 148549, 149021,
   149497, 149971, 150439, 150919, 151397, 151871, 152311, 152791, 153277, 153763, 154247,
   154733, 155219, 155707, 156157, 156641, 157141, 157639, 158141, 158633, 159119, 159623,
   160117, 160627, 161137, 161641, 162143, 162649, 163151, 163661, 164183, 164707, 165233,
   165749, 166273, 166799, 167329, 167863, 168391, 168913, 169427, 169957, 170497, 171029,
   171571, 172097, 172643, 173191, 173743],
  [174289, 174829, 175361, 175919, 176467, 177019, 177553, 178117, 178681, 179243, 179813,
   180379, 180949, 181523, 182101, 182681, 183263, 183829, 184409, 184997, 185569, 186161,
   186743, 187339, 187931, 188527, 189127, 189713, 190313, 190921, 191519, 192121, 192697,
   193301, 193891, 194507, 195127, 195743, 196337, 196961, 197573, 198197, 198829, 199457,
   200087, 200723, 201359, 202001, 202639, 203279, 203921, 204563, 205213, 205847, 206501,
   207139, 207799, 208459, 209123, 209789],
  [210437, 211097, 211747, 212423, 213097, 213751, 214433, 215087, 215771, 216451, 217121,
   217793, 218479, 219169, 219851, 220553, 221251, 221957, 222659, 223367, 224071, 224771,
   225479, 226199, 226913, 227629, 228353, 229081, 229799, 230507, 231241, 231967, 232699,
   233437]
]

private def ladder11 : List (List ℕ) := [
  [233689, 234361, 235051, 235723, 236407, 237091, 237791, 238481, 239179, 239879, 240587,
   241291, 241993, 242689, 243403, 244121, 244843, 245563, 246289, 247007, 247729, 248461,
   249187, 249923, 250643, 251359, 252101, 252829, 253573, 254299, 255049, 255803, 256541,
   257297, 258031, 258787, 259547, 260269, 261031, 261799, 262567, 263323, 264101, 264881,
   265621, 266401, 267187, 267961, 268747, 269539, 270329, 271127, 271927, 272719, 273521,
   274301, 275087, 275897, 276707, 277513],
  [278329, 279143, 279967, 280771, 281581, 282413, 283211, 284041, 284881, 285721, 286553,
   287393, 288241, 289067, 289897, 290737, 291569, 292427, 293269, 294131, 294997, 295861,
   296731, 297607, 298483, 299363, 300247, 301127, 302009, 302891, 303781, 304663, 305563,
   306463, 307367, 308263, 309173, 310087, 310997, 311897, 312799, 313721, 314641, 315569,
   316501, 317437, 318349, 319289, 320219, 321163, 322111, 323053, 323987, 324941, 325901,
   326863, 327829, 328789, 329761, 330731],
  [331697, 332641, 333623, 334603, 335591, 336577, 337543, 338531, 339527, 340519, 341521,
   342527, 343531, 344543, 345551, 346561, 347579, 348587, 349603, 350629, 351661, 352691,
   353711, 354751, 355799, 356831, 357883, 358931, 359987, 361033, 362099, 363161, 364223,
   365297, 366347, 367427, 368513, 369581, 370673, 371737, 372833, 373909, 374993, 376099,
   377197, 378289, 379399, 380503, 381607, 382729, 383839, 384973, 386093, 387227, 388369,
   389513, 390653, 391801, 392957, 394099],
  [395261, 396427, 397597]
]

private def checkRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | k + 1, n => checkRange P k n && checkRange P k (n + 2 ^ k)

private lemma checkRange_spec {P : ℕ → Bool} {k n : ℕ} (h : checkRange P k n = true) :
    ∀ m : ℕ, n ≤ m → m < n + 2 ^ k → P m = true := by
  induction k generalizing n with
  | zero =>
      intro m h1 h2
      have hm : m = n := by omega
      subst hm
      exact h
  | succ k ih =>
      simp only [checkRange, Bool.and_eq_true] at h
      intro m h1 h2
      by_cases hlt : m < n + 2 ^ k
      · exact ih h.1 m h1 hlt
      · exact ih h.2 m (by omega) (by rw [pow_succ] at h2; omega)

private def checkSmallPrime (m : ℕ) : Bool :=
  if m < 2 || 632 ≤ m then true
  else if smallDivisors23.any (fun d ↦ decide (d < m) && decide (m % d == 0)) then true
  else if m < 277 then smallPrimesLo.contains m
  else smallPrimesHi.contains m

private lemma smallDivisors23_ge_two : ∀ d ∈ smallDivisors23, 2 ≤ d := by
  decide

private lemma checkRange_smallPrime : checkRange checkSmallPrime 10 0 = true := by
  decide

private lemma mem_smallPrimes_of_prime {m : ℕ} (hm : m.Prime) (hlt : m < 632) :
    (m < 277 ∧ m ∈ smallPrimesLo) ∨ (277 ≤ m ∧ m ∈ smallPrimesHi) := by
  have hchk : checkSmallPrime m = true :=
    checkRange_spec checkRange_smallPrime m (Nat.zero_le m) (by omega)
  have hge2 : 2 ≤ m := hm.two_le
  have hnot_out : (decide (m < 2) || decide (632 ≤ m)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hnot_div :
      smallDivisors23.any (fun d ↦ decide (d < m) && decide (m % d == 0)) = false := by
    rw [List.any_eq_false]
    intro d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
    intro hdm hmod
    have hd2 : 2 ≤ d := smallDivisors23_ge_two d hd
    have hdvd : d ∣ m := Nat.dvd_iff_mod_eq_zero.mpr hmod
    rcases hm.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  simp only [checkSmallPrime, hnot_out, hnot_div, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h277 : m < 277
  · left
    simp only [h277, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hchk
    exact ⟨h277, hchk⟩
  · right
    simp only [h277, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hchk
    exact ⟨by omega, hchk⟩

private def isPrime631 (p : ℕ) : Bool :=
  decide (632 ≤ p) && decide (p < 399424) &&
    smallPrimesLo.all (fun q ↦ p % q != 0) &&
    (decide (p < 76729) || smallPrimesHi.all (fun q ↦ p % q != 0))

private lemma prime_of_isPrime631 {p : ℕ} (hp : isPrime631 p = true) : p.Prime := by
  simp only [isPrime631, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, bne_iff_ne] at hp
  obtain ⟨⟨⟨h1, h2⟩, hlo⟩, hhi⟩ := hp
  by_contra hnp
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_sq : q * q ≤ p := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [sq] using h
  have hq_lt : q < 632 := by nlinarith
  have hmod : p % q = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p)
  rcases mem_smallPrimes_of_prime hq_prime hq_lt with ⟨_, hmem⟩ | ⟨hq277, hmem⟩
  · exact hlo q hmem hmod
  · rcases hhi with hp_lt | hall_hi
    · nlinarith
    · exact hall_hi q hmem hmod

private def checkChunk (D cur : ℕ) : List ℕ → Option ℕ
  | [] => some cur
  | p :: ps =>
      if decide (cur < p) && decide (D * (p - cur) ≤ cur) && isPrime631 p then
        checkChunk D p ps
      else none

private lemma exists_prime_of_checkChunk {D cur endCur : ℕ} {L : List ℕ}
    (hD : 0 < D) (hchk : checkChunk D cur L = some endCur)
    {x : ℝ} (hcur_le : (cur : ℝ) ≤ x) (hx_lt : x < (endCur : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + 1 / (D : ℝ)) := by
  induction L generalizing cur with
  | nil =>
      simp only [checkChunk, Option.some.injEq] at hchk
      subst hchk
      linarith
  | cons p ps ih =>
      simp only [checkChunk] at hchk
      split_ifs at hchk with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨hcur_lt_p, hgap⟩, hp_bool⟩ := hcond
        by_cases hxp : x < (p : ℝ)
        · refine ⟨p, prime_of_isPrime631 hp_bool, hxp, ?_⟩
          have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          have hgap_r : (D : ℝ) * ((p : ℝ) - (cur : ℝ)) ≤ (cur : ℝ) := by
            have hsub : ((p - cur : ℕ) : ℝ) = (p : ℝ) - (cur : ℝ) :=
              Nat.cast_sub (le_of_lt hcur_lt_p)
            rw [← hsub]
            exact_mod_cast hgap
          have hp_le_cur : (p : ℝ) ≤ (cur : ℝ) * (1 + 1 / (D : ℝ)) := by
            have hdiv : (p : ℝ) - (cur : ℝ) ≤ (cur : ℝ) / (D : ℝ) :=
              (le_div_iff₀' hD_pos).mpr hgap_r
            linarith [show (cur : ℝ) * (1 + 1 / (D : ℝ)) =
              (cur : ℝ) + (cur : ℝ) / (D : ℝ) by ring]
          have hfac_nn : (0 : ℝ) ≤ 1 + 1 / (D : ℝ) := by positivity
          exact hp_le_cur.trans (mul_le_mul_of_nonneg_right hcur_le hfac_nn)
        · push Not at hxp
          exact ih hchk hxp

private def checkChunks (D cur b : ℕ) : List (List ℕ) → Bool
  | [] => decide (b ≤ cur)
  | c :: cs =>
      match checkChunk D cur c with
      | some next => checkChunks D next b cs
      | none => false

private lemma exists_prime_of_checkChunks {D cur b : ℕ} {Ls : List (List ℕ)}
    (hD : 0 < D) (hchk : checkChunks D cur b Ls = true)
    {x : ℝ} (hcur_le : (cur : ℝ) ≤ x) (hx_lt : x < (b : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + 1 / (D : ℝ)) := by
  induction Ls generalizing cur with
  | nil =>
      simp only [checkChunks, decide_eq_true_eq] at hchk
      have hb_le : (b : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hchk
      linarith
  | cons c cs ih =>
      simp only [checkChunks] at hchk
      cases hc : checkChunk D cur c with
      | none =>
          rw [hc] at hchk
          exact Bool.noConfusion hchk
      | some next =>
          rw [hc] at hchk
          by_cases hx_next : x < (next : ℝ)
          · exact exists_prime_of_checkChunk hD hc hcur_le hx_next
          · push Not at hx_next
            exact ih hchk hx_next

private lemma log_le_div_of_pow_le {b k q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hpow : (b : ℝ) ^ q ≤ (27182 / 10000 : ℝ) ^ k) :
    Real.log (b : ℝ) ≤ (k : ℝ) / (q : ℝ) := by
  have he : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp : (b : ℝ) ^ q ≤ Real.exp (k : ℝ) := by
    calc (b : ℝ) ^ q
        ≤ (27182 / 10000 : ℝ) ^ k := hpow
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have hlog := Real.log_le_log (pow_pos hb_pos q) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  exact (le_div_iff₀ hq_pos).mpr (by linarith)

private lemma exists_dusart_of_ladder {D a b k q : ℕ} {Ls : List (List ℕ)}
    (ha : 2 ≤ a) (hD : 0 < D) (hq : 0 < q)
    (hpow : (b : ℝ) ^ q ≤ (27182 / 10000 : ℝ) ^ k)
    (hD_ge : 2 * ((k : ℝ) / (q : ℝ)) ^ 2 ≤ (D : ℝ))
    (hchk : checkChunks D a b Ls = true)
    {x : ℝ} (ha_le : (a : ℝ) ≤ x) (hx_lt : x < (b : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x * (1 + 1 / (2 * (Real.log x) ^ 2)) := by
  obtain ⟨p, hp, hxp, hp_le⟩ := exists_prime_of_checkChunks hD hchk ha_le hx_lt
  refine ⟨p, hp, hxp, ?_⟩
  have ha_gt_one : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hx_gt_one : (1 : ℝ) < x := ha_gt_one.trans_le ha_le
  have hx_pos : 0 < x := by linarith
  have hb_pos : 0 < b := by
    have : (0 : ℝ) < (b : ℝ) := hx_pos.trans hx_lt
    exact_mod_cast this
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt_one
  have hlog_le_b : Real.log x ≤ Real.log (b : ℝ) := Real.log_le_log hx_pos hx_lt.le
  have hlog_le : Real.log x ≤ (k : ℝ) / (q : ℝ) :=
    hlog_le_b.trans (log_le_div_of_pow_le hb_pos hq hpow)
  have hsq : 2 * (Real.log x) ^ 2 ≤ (D : ℝ) := by
    have h1 : (Real.log x) ^ 2 ≤ ((k : ℝ) / (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    linarith
  have hinv : 1 / (D : ℝ) ≤ 1 / (2 * (Real.log x) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
  have hmul : x * (1 + 1 / (D : ℝ)) ≤ x * (1 + 1 / (2 * (Real.log x) ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
  exact hp_le.trans hmul

private lemma chk_ladder0 : checkChunks 135 3275 3600 ladder0 = true := by decide
private lemma chk_ladder1 : checkChunks 142 3600 4400 ladder1 = true := by decide
private lemma chk_ladder2 : checkChunks 148 4400 5000 ladder2 = true := by decide
private lemma chk_ladder3 : checkChunks 162 5000 8000 ladder3 = true := by decide
private lemma chk_ladder4 : checkChunks 181 8000 13000 ladder4 = true := by decide
private lemma chk_ladder5 : checkChunks 200 13000 21000 ladder5 = true := by decide
private lemma chk_ladder6 : checkChunks 221 21000 34000 ladder6 = true := by decide
private lemma chk_ladder7 : checkChunks 242 34000 55000 ladder7 = true := by decide
private lemma chk_ladder8 : checkChunks 265 55000 89000 ladder8 = true := by decide
private lemma chk_ladder9 : checkChunks 288 89000 144000 ladder9 = true := by decide
private lemma chk_ladder10 : checkChunks 313 144000 233000 ladder10 = true := by decide
private lemma chk_ladder11 : checkChunks 338 233000 396738 ladder11 = true := by decide

/-- Dusart's short-interval prime bound: for every real number $x \ge 3275$, there exists a
prime $p$ satisfying $x < p \le x (1 + 1 / (2 (\log x)^2))$. -/
theorem lemma_dusart {x : ℝ} (hx : 3275 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x * (1 + 1 / (2 * (Real.log x) ^ 2)) := by
  by_cases hbig : 396738 ≤ x
  · obtain ⟨p, hp, hxp, hp_le⟩ := PaperLib.Nat.dusart_exists_prime_Ioc hbig
    refine ⟨p, hp, hxp, ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hinv : 1 / (25 * (Real.log x) ^ 2) ≤ 1 / (2 * (Real.log x) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hmul : x * (1 + 1 / (25 * (Real.log x) ^ 2)) ≤ x * (1 + 1 / (2 * (Real.log x) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
    exact hp_le.trans hmul
  · push Not at hbig
    by_cases h0 : x < 3600
    · exact exists_dusart_of_ladder (a := 3275) (b := 3600) (k := 41) (q := 5) (D := 135)
        (by omega) (by omega) (by omega) (by norm_num) (by norm_num) chk_ladder0
        (by exact_mod_cast hx) (by exact_mod_cast h0)
    · push Not at h0
      by_cases h1 : x < 4400
      · exact exists_dusart_of_ladder (a := 3600) (b := 4400) (k := 42) (q := 5) (D := 142)
          (by omega) (by omega) (by omega) (by norm_num) (by norm_num) chk_ladder1
          (by exact_mod_cast h0) (by exact_mod_cast h1)
      · push Not at h1
        by_cases h2 : x < 5000
        · exact exists_dusart_of_ladder (a := 4400) (b := 5000) (k := 43) (q := 5) (D := 148)
            (by omega) (by omega) (by omega) (by norm_num) (by norm_num) chk_ladder2
            (by exact_mod_cast h1) (by exact_mod_cast h2)
        · push Not at h2
          by_cases h3 : x < 8000
          · exact exists_dusart_of_ladder (a := 5000) (b := 8000) (k := 9) (q := 1) (D := 162)
              (by omega) (by omega) (by omega) (by norm_num) (by norm_num) chk_ladder3
              (by exact_mod_cast h2) (by exact_mod_cast h3)
          · push Not at h3
            by_cases h4 : x < 13000
            · exact exists_dusart_of_ladder (a := 8000) (b := 13000) (k := 19) (q := 2) (D := 181)
                (by omega) (by omega) (by omega) (by norm_num) (by norm_num) chk_ladder4
                (by exact_mod_cast h3) (by exact_mod_cast h4)
            · push Not at h4
              by_cases h5 : x < 21000
              · exact exists_dusart_of_ladder (a := 13000) (b := 21000) (k := 10) (q := 1)
                  (D := 200) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
                  chk_ladder5 (by exact_mod_cast h4) (by exact_mod_cast h5)
              · push Not at h5
                by_cases h6 : x < 34000
                · exact exists_dusart_of_ladder (a := 21000) (b := 34000) (k := 21) (q := 2)
                    (D := 221) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
                    chk_ladder6 (by exact_mod_cast h5) (by exact_mod_cast h6)
                · push Not at h6
                  by_cases h7 : x < 55000
                  · exact exists_dusart_of_ladder (a := 34000) (b := 55000) (k := 11) (q := 1)
                      (D := 242) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
                      chk_ladder7 (by exact_mod_cast h6) (by exact_mod_cast h7)
                  · push Not at h7
                    by_cases h8 : x < 89000
                    · exact exists_dusart_of_ladder (a := 55000) (b := 89000) (k := 23) (q := 2)
                        (D := 265) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
                        chk_ladder8 (by exact_mod_cast h7) (by exact_mod_cast h8)
                    · push Not at h8
                      by_cases h9 : x < 144000
                      · exact exists_dusart_of_ladder (a := 89000) (b := 144000) (k := 12)
                          (q := 1) (D := 288) (by omega) (by omega) (by omega) (by norm_num)
                          (by norm_num) chk_ladder9 (by exact_mod_cast h8)
                          (by exact_mod_cast h9)
                      · push Not at h9
                        by_cases h10 : x < 233000
                        · exact exists_dusart_of_ladder (a := 144000) (b := 233000) (k := 25)
                            (q := 2) (D := 313) (by omega) (by omega) (by omega) (by norm_num)
                            (by norm_num) chk_ladder10 (by exact_mod_cast h9)
                            (by exact_mod_cast h10)
                        · push Not at h10
                          exact exists_dusart_of_ladder (a := 233000) (b := 396738) (k := 13)
                            (q := 1) (D := 338) (by omega) (by omega) (by omega) (by norm_num)
                            (by norm_num) chk_ladder11 (by exact_mod_cast h10)
                            (by exact_mod_cast hbig)

/-! ### 2. Analytic Inequalities for Section 2 (Lemma 2.6) -/

private lemma exp_one_le_27183 : Real.exp 1 ≤ 27183 / 10000 := by
  linarith [Real.exp_one_lt_d9]

private lemma log_60000_le : Real.log 60000 ≤ 111 / 10 := by
  have he : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (60000 : ℝ) ≤ Real.exp (111 / 10) := by
    have hsplit : Real.exp (111 / 10 : ℝ) = Real.exp 11 * Real.exp (1 / 10) := by
      rw [← Real.exp_add]
      norm_num
    have hexp11 : (27182 / 10000 : ℝ) ^ 11 ≤ Real.exp 11 := by
      calc (27182 / 10000 : ℝ) ^ 11
          ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) he 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_frac : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    have hnum : (60000 : ℝ) ≤ (27182 / 10000 : ℝ) ^ 11 * (11 / 10) := by norm_num
    rw [hsplit]
    exact hnum.trans (mul_le_mul hexp11 hexp_frac (by norm_num) (Real.exp_pos 11).le)
  have hlog := Real.log_le_log (by norm_num) h1
  rwa [Real.log_exp] at hlog

private lemma le_log_60000 : (11 : ℝ) ≤ Real.log 60000 := by
  have hexp : Real.exp 11 ≤ 60000 := by
    calc Real.exp 11
        = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (27183 / 10000 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_27183 11
      _ ≤ 60000 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos 11) hexp
  rwa [Real.log_exp] at hlog

private lemma log_129999_le : Real.log 129999 ≤ 12 := by
  have h := log_le_div_of_pow_le (b := 129999) (k := 12) (q := 1)
    (by omega) (by omega) (by norm_num)
  norm_num at h
  exact h

private lemma log_244_le : Real.log 244 ≤ 6 := by
  have h := log_le_div_of_pow_le (b := 244) (k := 6) (q := 1)
    (by omega) (by omega) (by norm_num)
  norm_num at h
  exact h

private lemma log_3275_gt_eight : (8 : ℝ) < Real.log 3275 := by
  have hexp : Real.exp 8 < 3275 := by
    calc Real.exp 8
        = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (27183 / 10000 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_27183 8
      _ < 3275 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 8) hexp
  rwa [Real.log_exp] at hlog

private lemma log_le_linear {y a u : ℝ} (ha : 0 < a) (hy : 0 < y) (hu : Real.log a ≤ u) :
    Real.log y ≤ y / a - 1 + u := by
  have hsplit : Real.log y = Real.log (y / a) + Real.log a := by
    rw [← Real.log_mul (by positivity) ha.ne']
    congr 1
    field_simp
  have hsub : Real.log (y / a) ≤ y / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  linarith

private lemma r_lt_linear_of_log_le {r : ℕ} {z u : ℝ} (hz : 1 ≤ z)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log z + 1))
    (hu : Real.log z ≤ u) :
    (r : ℝ) < (27183 / 10000 : ℝ) * ((1 / 2 : ℝ) * u + 1) := by
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log z + 1 := by
    have : 0 ≤ Real.log z := Real.log_nonneg hz
    linarith
  calc (r : ℝ)
      < Real.exp 1 * ((1 / 2 : ℝ) * Real.log z + 1) := hr_lt
    _ ≤ (27183 / 10000 : ℝ) * ((1 / 2 : ℝ) * Real.log z + 1) :=
        mul_le_mul_of_nonneg_right exp_one_le_27183 hlog_nn
    _ ≤ (27183 / 10000 : ℝ) * ((1 / 2 : ℝ) * u + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

/-- For $n \ge 30000$ and $r < e (\frac{1}{2} \log(2n - 1) + 1)$, we have
$3275 \le 2n / (r + 1/2)$. -/
theorem lemma_2_6_x_ge_3275 {r n : ℕ} (hn : 30000 ≤ n)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1)) :
    (3275 : ℝ) ≤ (2 * (n : ℝ)) / ((r : ℝ) + 1 / 2) := by
  set y : ℝ := 2 * (n : ℝ)
  have hy_ge : 60000 ≤ y := by
    have hn_r : (30000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hlog_le : Real.log (y - 1) ≤ y / 60000 - 1 + 111 / 10 :=
    (Real.log_le_log (by linarith) (by linarith)).trans
      (log_le_linear (by norm_num) (by linarith) log_60000_le)
  have hr_bd := r_lt_linear_of_log_le (by linarith) hr_lt hlog_le
  nlinarith

/-- For $n \ge 30000$ and $r < e (\frac{1}{2} \log(2n - 1) + 1)$, we have
$r + 1 < \sqrt{2n}$. -/
theorem lemma_2_6_sqrt_gt_r_add_one {r n : ℕ} (hn : 30000 ≤ n)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1)) :
    (r : ℝ) + 1 < Real.sqrt (2 * (n : ℝ)) := by
  set y : ℝ := 2 * (n : ℝ)
  set s : ℝ := Real.sqrt y
  have hy_ge : 60000 ≤ y := by
    have hn_r : (30000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs_ge : 244 ≤ s := by
    have := Real.sqrt_le_sqrt (show (244 : ℝ) ^ 2 ≤ y by linarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 244)] at this
  have hlog_y : Real.log y = 2 * Real.log s := by
    have hs_sq : y = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
    conv_lhs => rw [hs_sq]
    rw [Real.log_pow]
    norm_num
  have hlog_le : Real.log (y - 1) ≤ 2 * (s / 244 - 1 + 6) := by
    have h1 : Real.log (y - 1) ≤ Real.log y := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log s ≤ s / 244 - 1 + 6 :=
      log_le_linear (by norm_num) (by linarith) log_244_le
    linarith
  have hr_bd := r_lt_linear_of_log_le (by linarith) hr_lt hlog_le
  linarith

/-- For $n \ge 30000$ and $r < e (\frac{1}{2} \log(2n - 1) + 1)$, we have
$r < (\log (2n / (r + 1/2)))^2$. -/
theorem lemma_2_6_log_sq_gt_r {r n : ℕ} (hn : 30000 ≤ n)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1)) :
    (r : ℝ) < (Real.log ((2 * (n : ℝ)) / ((r : ℝ) + 1 / 2))) ^ 2 := by
  set y : ℝ := 2 * (n : ℝ)
  have hy_ge : 60000 ≤ y := by
    have hn_r : (30000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hy_pos : 0 < y := by linarith
  have hsqrt_gt : (r : ℝ) + 1 < Real.sqrt y := lemma_2_6_sqrt_gt_r_add_one hn hr_lt
  have hden_pos : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
  have hx_ge_sqrt : Real.sqrt y ≤ y / ((r : ℝ) + 1 / 2) := by
    rw [le_div_iff₀ hden_pos]
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    have hmul : Real.sqrt y * ((r : ℝ) + 1 / 2) ≤ Real.sqrt y * Real.sqrt y :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg y)
    linarith
  have hlog_x : (1 / 2 : ℝ) * Real.log y ≤ Real.log (y / ((r : ℝ) + 1 / 2)) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hy_pos) hx_ge_sqrt
    rw [Real.log_sqrt hy_pos.le] at h1
    linarith
  have hL_ge : (11 : ℝ) ≤ Real.log y :=
    le_log_60000.trans (Real.log_le_log (by norm_num) hy_ge)
  have hlog_sq : ((1 / 2 : ℝ) * Real.log y) ^ 2 ≤ (Real.log (y / ((r : ℝ) + 1 / 2))) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog_x 2
  have hr_bd := r_lt_linear_of_log_le (by linarith) hr_lt
    (Real.log_le_log (by linarith) (by linarith : y - 1 ≤ y))
  nlinarith

/-! ### 3. Odd-Multiple Prime Existence and `setB` Asymptotic Threshold -/

/-- For $r \ge 1$, $n \ge 65000$, and $r < e (\frac{1}{2} \log(2n - 1) + 1)$, there exists an
odd prime $p > 2r - 1$ satisfying $(2r - 1) p \le 2n - 1 < (2r + 1) p$. -/
theorem exists_odd_mult_prime_of_large_n {r n : ℕ} (hr : 1 ≤ r) (hn : 65000 ≤ n)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * r - 1 < p ∧
      (2 * r - 1) * p ≤ 2 * n - 1 ∧ 2 * n - 1 < (2 * r + 1) * p := by
  set y : ℝ := 2 * (n : ℝ) - 1
  set x : ℝ := y / (2 * (r : ℝ) + 1)
  have hy_ge : 129999 ≤ y := by
    have hn_r : (65000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hy_pos : 0 < y := by linarith
  have h2r1_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have h2rm1_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hx_ge : (3275 : ℝ) ≤ x := by
    rw [le_div_iff₀ h2r1_pos]
    have hlog_lin : Real.log y ≤ y / 129999 - 1 + 12 :=
      log_le_linear (by norm_num) hy_pos log_129999_le
    have hr_bd := r_lt_linear_of_log_le (by linarith) hr_lt hlog_lin
    nlinarith
  have h2r1_lt_sqrt : 2 * (r : ℝ) + 1 < Real.sqrt y := by
    set s : ℝ := Real.sqrt y
    have hs_ge : 360 ≤ s := by
      have := Real.sqrt_le_sqrt (show (360 : ℝ) ^ 2 ≤ y by linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 360)] at this
    have hlog_y : Real.log y = 2 * Real.log s := by
      have hs_sq : y = s ^ 2 := (Real.sq_sqrt hy_pos.le).symm
      conv_lhs => rw [hs_sq]
      rw [Real.log_pow]
      norm_num
    have hlog_le : Real.log y ≤ 2 * (s / 244 - 1 + 6) := by
      have h2 : Real.log s ≤ s / 244 - 1 + 6 :=
        log_le_linear (by norm_num) (by linarith) log_244_le
      linarith
    have hr_bd := r_lt_linear_of_log_le (by linarith) hr_lt hlog_le
    linarith
  have hx_ge_sqrt : Real.sqrt y ≤ x := by
    rw [le_div_iff₀ h2r1_pos]
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    have hmul : Real.sqrt y * (2 * (r : ℝ) + 1) ≤ Real.sqrt y * Real.sqrt y :=
      mul_le_mul_of_nonneg_left h2r1_lt_sqrt.le (Real.sqrt_nonneg y)
    linarith
  have hlog_x : (1 / 2 : ℝ) * Real.log y ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hy_pos) hx_ge_sqrt
    rw [Real.log_sqrt hy_pos.le] at h1
    linarith
  have hL_ge : (11 : ℝ) ≤ Real.log y :=
    le_log_60000.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog_sq : (2 * (r : ℝ) - 1) / 2 ≤ 2 * (Real.log x) ^ 2 := by
    have hsq : ((1 / 2 : ℝ) * Real.log y) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog_x 2
    have hr_bd := r_lt_linear_of_log_le (by linarith) hr_lt le_rfl
    nlinarith
  obtain ⟨p, hp, hxp, hp_le⟩ := lemma_dusart hx_ge
  have hx_pos : 0 < x := by linarith
  have hinv : 1 / (2 * (Real.log x) ^ 2) ≤ 2 / (2 * (r : ℝ) - 1) := by
    have h1 : 1 / (2 * (Real.log x) ^ 2) ≤ 1 / ((2 * (r : ℝ) - 1) / 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hlog_sq
    linarith [show (1 : ℝ) / ((2 * (r : ℝ) - 1) / 2) = 2 / (2 * (r : ℝ) - 1) by field_simp]
  have hp_le_ub : (p : ℝ) ≤ y / (2 * (r : ℝ) - 1) := by
    have hmul : x * (1 + 1 / (2 * (Real.log x) ^ 2)) ≤ x * (1 + 2 / (2 * (r : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
    have hident : x * (1 + 2 / (2 * (r : ℝ) - 1)) = y / (2 * (r : ℝ) - 1) := by
      dsimp only [x]
      field_simp
      ring
    linarith
  have hlt_2r1 : y < (2 * (r : ℝ) + 1) * (p : ℝ) := by
    have h := (div_lt_iff₀ h2r1_pos).mp hxp
    linarith
  have hle_2rm1 : (2 * (r : ℝ) - 1) * (p : ℝ) ≤ y := by
    have h := (le_div_iff₀ h2rm1_pos).mp hp_le_ub
    linarith
  have h2rm1_lt_p_r : 2 * (r : ℝ) - 1 < (p : ℝ) := by
    have : 2 * (r : ℝ) - 1 < x := by linarith [h2r1_lt_sqrt, hx_ge_sqrt]
    linarith
  have hcast_2rm1 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  have hcast_y : ((2 * n - 1 : ℕ) : ℝ) = y := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    rfl
  have h2rm1_lt_p : 2 * r - 1 < p := by
    rw [← hcast_2rm1] at h2rm1_lt_p_r
    exact_mod_cast h2rm1_lt_p_r
  have hp_ne_two : p ≠ 2 := by
    have hp_gt : 3275 < p := by exact_mod_cast lt_of_le_of_lt hx_ge hxp
    omega
  have hnat_le : (2 * r - 1) * p ≤ 2 * n - 1 := by
    have hcast_lhs : (((2 * r - 1) * p : ℕ) : ℝ) = (2 * (r : ℝ) - 1) * (p : ℝ) := by
      rw [Nat.cast_mul, hcast_2rm1]
    rw [← hcast_lhs, ← hcast_y] at hle_2rm1
    exact_mod_cast hle_2rm1
  have hnat_lt : 2 * n - 1 < (2 * r + 1) * p := by
    have hcast_rhs : (((2 * r + 1) * p : ℕ) : ℝ) = (2 * (r : ℝ) + 1) * (p : ℝ) := by
      push_cast
      ring
    rw [← hcast_y, ← hcast_rhs] at hlt_2r1
    exact_mod_cast hlt_2r1
  exact ⟨p, hp, hp_ne_two, h2rm1_lt_p, hnat_le, hnat_lt⟩

/-- Asymptotic membership in $B_r$ via Dusart's bound: for $1 \le r \le 20$ and
$(r + 1) \cdot 3275 \le 2n$, we have $2n \in B_r$. -/
theorem exists_prime_setB_of_ge_dusart {r n : ℕ} (hr1 : 1 ≤ r) (hr20 : r ≤ 20)
    (hn : (r + 1) * 3275 ≤ 2 * n) :
    2 * n ∈ setB r := by
  rw [mem_setB_iff]
  set x : ℝ := (2 * (n : ℝ)) / ((r : ℝ) + 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hx_ge : (3275 : ℝ) ≤ x := by
    rw [le_div_iff₀ hr1_pos]
    have hn_r : (((r + 1) * 3275 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at hn_r
    linarith
  obtain ⟨p, hp, hxp, hp_le⟩ := lemma_dusart hx_ge
  have hx_pos : 0 < x := by linarith
  have hlog_gt : (8 : ℝ) < Real.log x :=
    log_3275_gt_eight.trans_le (Real.log_le_log (by norm_num) hx_ge)
  have hr_lt_2logsq : (r : ℝ) < 2 * (Real.log x) ^ 2 := by
    have hr_le : (r : ℝ) ≤ 20 := by exact_mod_cast hr20
    nlinarith
  have hinv_lt : 1 / (2 * (Real.log x) ^ 2) < 1 / (r : ℝ) :=
    div_lt_div_of_pos_left zero_lt_one hr_pos hr_lt_2logsq
  have hp_lt_ub : (p : ℝ) < (2 * (n : ℝ)) / (r : ℝ) := by
    have hmul : x * (1 + 1 / (2 * (Real.log x) ^ 2)) < x * (1 + 1 / (r : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) hx_pos
    have hident : x * (1 + 1 / (r : ℝ)) = (2 * (n : ℝ)) / (r : ℝ) := by
      dsimp only [x]
      field_simp
    linarith
  have h1_r : (r : ℝ) * (p : ℝ) < 2 * (n : ℝ) := by
    have h := (lt_div_iff₀ hr_pos).mp hp_lt_ub
    linarith
  have h2_r : 2 * (n : ℝ) < ((r : ℝ) + 1) * (p : ℝ) := by
    have h := (div_lt_iff₀ hr1_pos).mp hxp
    linarith
  have h1 : r * p < 2 * n := by exact_mod_cast h1_r
  have h2 : 2 * n ≤ (r + 1) * p := by
    have hlt : 2 * n < (r + 1) * p := by exact_mod_cast h2_r
    omega
  exact ⟨p, hp, h1, h2⟩

end Papers.arxiv_2204_01347
