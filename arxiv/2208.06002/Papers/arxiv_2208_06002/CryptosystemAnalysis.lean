module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Emon Hossain, Mahmudul
   Hasan, "A review of cryptosystems based on multi layer chaotic mappings", arXiv:2208.06002,
   https://arxiv.org/abs/2208.06002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2208_06002.FibonacciAndCatMap

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Logistic Maps, Key Space, Two-Layer Cipher, and Shannon Entropy (`arXiv:2208.06002`)

Formalizes the analytical and cryptographic properties from Sections 3, 6.1.1, and 7
(`main.tex:90-96, 227-235, 256-344`) of Awnon Bhowmik, Emon Hossain, and Mahmudul Hasan,
*"A review of cryptosystems based on multi layer chaotic mappings"* (`arXiv:2208.06002`).

## Main results

- `Papers.arxiv_2208_06002.logisticMap_mem_Ioo`,
  `Papers.arxiv_2208_06002.logisticMap_iterate_mem_Ioo`,
  `Papers.arxiv_2208_06002.logisticMap_le_div_four`: invariance of `(0, 1)` under the
  logistic map `x_{n+1} = r x_n (1 - x_n)` for `r ∈ (0, 4)` (Section 3, eq. `eq:logistic_map`).
- `Papers.arxiv_2208_06002.generalizedLogisticMap_zero`,
  `Papers.arxiv_2208_06002.generalizedLogisticMap_peak`,
  `Papers.arxiv_2208_06002.generalizedLogisticMap_one`,
  `Papers.arxiv_2208_06002.generalizedLogisticMap_mem_Icc`,
  `Papers.arxiv_2208_06002.generalizedLogisticMap_continuous`,
  `Papers.arxiv_2208_06002.generalizedLogisticMap_half`: boundary values, invariance of
  `[0, 1]`, continuity, and recovery of the classical logistic map at `p = 1/2` for the
  generalized logistic map (Section 6.1.1, `main.tex:230-232`).
- `Papers.arxiv_2208_06002.card_hexSecretKey`,
  `Papers.arxiv_2208_06002.card_hexKeyPrefix30`,
  `Papers.arxiv_2208_06002.card_hexKeyPrefix30_gt_two_pow_100`: key space sizes `2^160`
  and `2^120 > 2^100` (Section 7.1–7.3, `main.tex:257, 272`).
- `Papers.arxiv_2208_06002.decryptMatrix_encryptMatrix`,
  `Papers.arxiv_2208_06002.encryptMatrix_decryptMatrix`: exact round-trip invertibility
  of the two-layer Arnold's cat map + XOR encryption/decryption algorithm
  (Section 7.5, `main.tex:292-311`).
- `Papers.arxiv_2208_06002.shannonEntropyBase_two_eq_cslib`,
  `Papers.arxiv_2208_06002.shannonEntropy_nonneg`,
  `Papers.arxiv_2208_06002.shannonEntropy_le_log_card`,
  `Papers.arxiv_2208_06002.shannonEntropy_fin256_le_eight`,
  `Papers.arxiv_2208_06002.shannonEntropy_uniform_fin256`: Shannon entropy bounds and
  8-bit optimality for 256 gray levels, reusing `Cslib.Probability.PMF.entropy`
  (Section 7.6.2, `main.tex:338-344`).
-/

public section

namespace Papers.arxiv_2208_06002

/-! ### Classical Logistic Map (Section 3, `main.tex:90-96`) -/

/-- Upper bound `r * x * (1 - x) ≤ r / 4` for `r ≥ 0`. -/
theorem logisticMap_le_div_four {r x : ℝ} (hr : 0 ≤ r) :
    logisticMap r x ≤ r / 4 := by
  rw [logisticMap_apply]
  have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
  have hquarter : x * (1 - x) ≤ 1 / 4 := by nlinarith
  nlinarith

/-- Peak value of the logistic map at `x = 1 / 2`. -/
theorem logisticMap_half (r : ℝ) : logisticMap r (1 / 2) = r / 4 := by
  rw [logisticMap_apply]
  ring

/-- The logistic map preserves `(0, 1)` for every `r ∈ (0, 4)`
(in particular for `r ∈ (3.56995, 4)`, Section 3, eq. `eq:logistic_map`, `main.tex:93-96`). -/
theorem logisticMap_mem_Ioo {r x : ℝ} (hr0 : 0 < r) (hr4 : r < 4)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    logisticMap r x ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases hx with ⟨hx0, hx1⟩
  constructor
  · rw [logisticMap_apply]
    have h1x : 0 < 1 - x := by linarith
    positivity
  · have hle := logisticMap_le_div_four (x := x) hr0.le
    linarith

/-- All iterates of the logistic map remain in `(0, 1)` for `r ∈ (0, 4)` and `x ∈ (0, 1)`. -/
theorem logisticMap_iterate_mem_Ioo {r x : ℝ} (hr0 : 0 < r) (hr4 : r < 4)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (logisticMap r)^[n] x ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact logisticMap_mem_Ioo hr0 hr4 ih

/-! ### Generalized Logistic Map (Section 6.1.1, `main.tex:227-235`) -/

/-- `generalizedLogisticMap p q 0 = 0` for `p > 0`. -/
theorem generalizedLogisticMap_zero {p q : ℝ} (hp : 0 < p) :
    generalizedLogisticMap p q 0 = 0 := by
  rw [generalizedLogisticMap_of_le hp.le]
  have hp0 : p ≠ 0 := hp.ne'
  field_simp
  ring

/-- `generalizedLogisticMap p q p = q`. -/
theorem generalizedLogisticMap_peak (p q : ℝ) :
    generalizedLogisticMap p q p = q := by
  rw [generalizedLogisticMap_of_le le_rfl]
  ring

/-- `generalizedLogisticMap p q 1 = 0` for `p < 1`. -/
theorem generalizedLogisticMap_one {p q : ℝ} (hp : p < 1) :
    generalizedLogisticMap p q 1 = 0 := by
  rw [generalizedLogisticMap_of_gt hp]
  have hp1 : 1 - p ≠ 0 := by linarith
  field_simp
  ring

/-- The generalized logistic map maps `[0, 1]` into `[0, q]` for `p ∈ (0, 1)` and `q ≥ 0`
(hence into `[0, 1]` for `q ∈ [0, 1]`, Section 6.1.1, `main.tex:230-232`). -/
theorem generalizedLogisticMap_mem_Icc {p q x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    generalizedLogisticMap p q x ∈ Set.Icc 0 q := by
  rcases hx with ⟨hx0, hx1⟩
  by_cases hxp : x ≤ p
  · rw [generalizedLogisticMap_of_le hxp]
    have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
    have hsq_le : (p - x) ^ 2 ≤ p ^ 2 := by nlinarith
    have hdiv_le : (p - x) ^ 2 / p ^ 2 ≤ 1 := (div_le_one hp2).mpr hsq_le
    constructor
    · have h1 : q * ((p - x) ^ 2 / p ^ 2) ≤ q * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le hq0
      have hEq : -(q / p ^ 2) * (p - x) ^ 2 + q = q - q * ((p - x) ^ 2 / p ^ 2) := by ring
      linarith
    · have hnn : 0 ≤ q / p ^ 2 * (p - x) ^ 2 := by positivity
      linarith
  · have hpx : p < x := not_le.mp hxp
    rw [generalizedLogisticMap_of_gt hpx]
    have h1p : 0 < 1 - p := by linarith
    have h1p2 : 0 < (1 - p) ^ 2 := sq_pos_of_pos h1p
    have hsq_le : (p - x) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith
    have hdiv_le : (p - x) ^ 2 / (1 - p) ^ 2 ≤ 1 := (div_le_one h1p2).mpr hsq_le
    constructor
    · have h1 : q * ((p - x) ^ 2 / (1 - p) ^ 2) ≤ q * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le hq0
      have hEq : -(q / (1 - p) ^ 2) * (p - x) ^ 2 + q =
          q - q * ((p - x) ^ 2 / (1 - p) ^ 2) := by ring
      linarith
    · have hnn : 0 ≤ q / (1 - p) ^ 2 * (p - x) ^ 2 := by positivity
      linarith

/-- Continuity of the piecewise generalized logistic map `generalizedLogisticMap p q` on `ℝ`. -/
@[fun_prop]
theorem generalizedLogisticMap_continuous (p q : ℝ) :
    Continuous (generalizedLogisticMap p q) := by
  have hfun : generalizedLogisticMap p q =
      fun x ↦ if x ≤ p then -(q / p ^ 2) * (p - x) ^ 2 + q
              else -(q / (1 - p) ^ 2) * (p - x) ^ 2 + q := by
    ext x
    by_cases h : x ≤ p
    · simp [generalizedLogisticMap_of_le h, h]
    · simp [generalizedLogisticMap_of_gt (not_le.mp h), h]
  rw [hfun]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  simp [hx]

/-- At `p = 1 / 2`, the generalized logistic map reduces identically to the classical logistic
map with parameter `r = 4 * q`. -/
theorem generalizedLogisticMap_half (q x : ℝ) :
    generalizedLogisticMap (1 / 2) q x = logisticMap (4 * q) x := by
  rw [logisticMap_apply]
  by_cases h : x ≤ 1 / 2
  · rw [generalizedLogisticMap_of_le h]; ring
  · rw [generalizedLogisticMap_of_gt (not_le.mp h)]; ring

/-! ### Secret Key Space Cardinality (Section 7.1–7.3, `main.tex:256-275`) -/

/-- The 40-character hexadecimal secret key space has cardinality `16^40 = 2^160`
(Section 7.3, `main.tex:272`). -/
theorem card_hexSecretKey : Fintype.card HexSecretKey = 2 ^ 160 := by
  change Fintype.card (Fin 40 → Fin 16) = 2 ^ 160
  simp only [Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- The 30-character hexadecimal prefix space has cardinality `16^30 = 2^120`
(Section 7.3, `main.tex:272`). -/
theorem card_hexKeyPrefix30 : Fintype.card HexKeyPrefix30 = 2 ^ 120 := by
  change Fintype.card (Fin 30 → Fin 16) = 2 ^ 120
  simp only [Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- The 30-character key space strictly exceeds `2^100` (Section 7.3, `main.tex:272`). -/
theorem card_hexKeyPrefix30_gt_two_pow_100 :
    2 ^ 100 < Fintype.card HexKeyPrefix30 := by
  rw [card_hexKeyPrefix30]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

/-! ### Two-Layer Chaotic Encryption and Decryption (Section 7.5, `main.tex:290-311`) -/

/-- `k` iterations of `arnoldCatMapInvZMod M` invert `k` iterations of `arnoldCatMapZMod M`. -/
theorem arnoldCatMapZMod_iterate_leftInverse (M k : ℕ) :
    Function.LeftInverse ((arnoldCatMapInvZMod M)^[k]) ((arnoldCatMapZMod M)^[k]) :=
  (arnoldCatMapZMod_leftInverse M).iterate k

/-- `k` iterations of `arnoldCatMapZMod M` invert `k` iterations of `arnoldCatMapInvZMod M`. -/
theorem arnoldCatMapZMod_iterate_rightInverse (M k : ℕ) :
    Function.RightInverse ((arnoldCatMapInvZMod M)^[k]) ((arnoldCatMapZMod M)^[k]) :=
  (arnoldCatMapZMod_rightInverse M).iterate k

/-- Exact round-trip decryption of the two-layer Arnold's cat map + XOR cipher
(Section 7.5,  and , `main.tex:292-311`). -/
theorem decryptMatrix_encryptMatrix {M w : ℕ}
    (noise : (Fin 2 → ZMod M) → BitVec w) (k : ℕ)
    (plain : (Fin 2 → ZMod M) → BitVec w) :
    decryptMatrix noise k (encryptMatrix noise k plain) = plain := by
  funext pos
  rw [decryptMatrix_apply, encryptMatrix_apply, arnoldCatMapZMod_iterate_rightInverse M k pos,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Exact round-trip encryption after decryption for the two-layer cipher. -/
theorem encryptMatrix_decryptMatrix {M w : ℕ}
    (noise : (Fin 2 → ZMod M) → BitVec w) (k : ℕ)
    (cipher : (Fin 2 → ZMod M) → BitVec w) :
    encryptMatrix noise k (decryptMatrix noise k cipher) = cipher := by
  funext pos
  rw [encryptMatrix_apply, decryptMatrix_apply, arnoldCatMapZMod_iterate_leftInverse M k pos,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### Shannon Entropy Analysis (Section 7.6.2, `main.tex:338-344`) -/

/-- Base-2 `shannonEntropyBase` agrees identically with `Cslib.Probability.PMF.entropy`
from `CslibFrontier.Probability.Entropy` (Section 7.6.2, `main.tex:341-343`). -/
theorem shannonEntropyBase_two_eq_cslib {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBase 2 p = shannonEntropy p := by
  change shannonEntropyBase 2 p = Cslib.Probability.PMF.entropy p
  rw [shannonEntropyBase_apply, Cslib.Probability.PMF.entropy_eq_sum,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, Real.negMulLog]
  ring

/-- Non-negativity of Shannon entropy, directly recalling `Cslib.Probability.PMF.entropy_nonneg`. -/
theorem shannonEntropy_nonneg {α : Type*} [Finite α] (p : PMF α) :
    0 ≤ shannonEntropy p :=
  Cslib.Probability.PMF.entropy_nonneg p

/-- Upper bound `H(p) ≤ log₂ |α|`, recalling `Cslib.Probability.PMF.entropy_le_log_card`. -/
theorem shannonEntropy_le_log_card {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α) :=
  Cslib.Probability.PMF.entropy_le_log_card p

/-- For an 8-bit grayscale image (`256` intensity levels), Shannon entropy is bounded above
by `8` bits (Section 7.6.2, `main.tex:339-343`). -/
theorem shannonEntropy_fin256_le_eight (p : PMF (Fin 256)) :
    shannonEntropy p ≤ 8 := by
  have h := shannonEntropy_le_log_card p
  have hlog : Real.logb 2 (Fintype.card (Fin 256) : ℝ) = 8 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  linarith

/-- Uniform distribution over `256` gray levels achieves the optimal entropy of `8` bits
(Section 7.6.2, `main.tex:339-343`). -/
theorem shannonEntropy_uniform_fin256 :
    shannonEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin 256)) = 8 := by
  change Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype (Fin 256)) = 8
  rw [Cslib.Probability.PMF.entropy_uniform, Fintype.card_fin, Nat.cast_ofNat]
  have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

end Papers.arxiv_2208_06002
