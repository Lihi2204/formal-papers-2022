module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleixo Sanchez, Alistair Stewart, Fatemeh
   Shirazi, "Bridging Sapling: Private Cross-Chain Transfers", arXiv:2204.10611,
   https://arxiv.org/abs/2204.10611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Range

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Random Split Bounds (Lemma 5.1)

Formalizes Lemma 5.1 (`lem:binary-random-split`, `main.tex:903-910`) of Aleixo Sanchez, Alistair
Stewart, and Fatemeh Shirazi, *Bridging Sapling: Private Cross-Chain Transfers*
(`arXiv:2204.10611`), together with exact binary-expansion and popcount identities used to analyze
the splitting protocol in Sections 5.2–5.4.

## Main definitions

- `Papers.arxiv_2204_10611.uniformUpTo`: uniform `PMF ℕ` on `{0, 1, …, M}` via
  `Cslib.Probability.PMF.uniformOfFinset`.
- `Papers.arxiv_2204_10611.bitOneProb`: probability that bit `j` (0-indexed, weight `2^j`) of
  `i ~ uniformUpTo M` equals `1`.
- `Papers.arxiv_2204_10611.bitCount`: number of `1`-bits in the binary expansion of `n : ℕ`.
- `Papers.arxiv_2204_10611.expectedBitCount`: expected number of `1`-bits of `i ~ uniformUpTo M`.

## Main results

- `Papers.arxiv_2204_10611.binary_random_split_lower_bit`: for `a < 2^c` and `j < c`,
  `1 / 4 ≤ bitOneProb (2^c + a) j ≤ 3 / 4`.
- `Papers.arxiv_2204_10611.binary_random_split_top_bit`: for `a < 2^c`,
  `bitOneProb (2^c + a) c ≤ 1 / 2`.
- `Papers.arxiv_2204_10611.binary_random_split_expected_ones`: for `a < 2^c`,
  `c / 4 ≤ expectedBitCount (2^c + a) ≤ (3 * c + 2) / 4`.
- `Papers.arxiv_2204_10611.binary_random_split`: combined statement of Lemma 5.1.
- `Papers.arxiv_2204_10611.binary_random_split_top_bit_counterexample`: refutation of the
  literal 0-indexed `0 ≤ j ≤ c` lower bound at `j = c` (`c = 2, a = 0`, where `Pr[Y_2 = 1] = 1/5`).
-/

public section

namespace Papers.arxiv_2204_10611

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Uniform Distribution on `{0, …, M}` -/

/-- Uniform probability mass function on `{0, 1, …, M}` (`Finset.range (M + 1)`), built on
`Cslib.Probability.PMF.uniformOfFinset`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformUpTo (M : ℕ) : PMF ℕ :=
  uniformOfFinset (Finset.range (M + 1))
    (show (Finset.range (M + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩)

/-- Pointwise mass formula for `uniformUpTo M`. -/
theorem uniformUpTo_apply (M i : ℕ) :
    uniformUpTo M i = if i ≤ M then ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformUpTo
  rw [uniformOfFinset_apply, Finset.card_range]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- On `{0, …, M}`, `uniformUpTo M` assigns uniform mass `(M + 1)⁻¹`. -/
theorem uniformUpTo_apply_of_le {M i : ℕ} (hi : i ≤ M) :
    uniformUpTo M i = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformUpTo_apply]
  simp [hi]

/-- Outside `{0, …, M}`, `uniformUpTo M` assigns mass `0`. -/
theorem uniformUpTo_apply_of_gt {M i : ℕ} (hi : M < i) :
    uniformUpTo M i = 0 := by
  rw [uniformUpTo_apply]
  simp [not_le.mpr hi]

/-- Support characterization for `uniformUpTo M`. -/
theorem mem_support_uniformUpTo_iff (M i : ℕ) :
    i ∈ (uniformUpTo M).support ↔ i ≤ M := by
  unfold uniformUpTo
  rw [mem_support_uniformOfFinset_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Real-valued probability mass of `uniformUpTo M` on `{0, …, M}`. -/
theorem uniformUpTo_toReal_of_le {M i : ℕ} (hi : i ≤ M) :
    (uniformUpTo M i).toReal = ((M + 1 : ℝ))⁻¹ := by
  rw [uniformUpTo_apply_of_le hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- Total real probability mass of `uniformUpTo M` on `{0, …, M}` equals `1`. -/
theorem sum_uniformUpTo_toReal (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal = 1 := by
  have hterm : ∀ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal = ((M + 1 : ℝ))⁻¹ :=
    fun i hi ↦ uniformUpTo_toReal_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : (M + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Reflection symmetry: if `i ~ uniformUpTo M`, then `M - i ~ uniformUpTo M`. -/
theorem uniformUpTo_map_sub (M : ℕ) :
    (uniformUpTo M).map (fun i ↦ M - i) = uniformUpTo M := by
  ext y
  rw [PMF.map_apply]
  by_cases hy : y ≤ M
  · rw [tsum_eq_single (M - y)]
    · have hsub : M - (M - y) = y := Nat.sub_sub_self hy
      simp only [hsub, ↓reduceIte, uniformUpTo_apply_of_le (Nat.sub_le M y),
        uniformUpTo_apply_of_le hy]
    · intro x hx
      by_cases hxle : x ≤ M
      · have hne : y ≠ M - x := by
          intro heq
          apply hx
          omega
        simp [hne]
      · rw [uniformUpTo_apply_of_gt (not_le.mp hxle), ite_self]
  · rw [uniformUpTo_apply_of_gt (not_le.mp hy)]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    have hne : y ≠ M - x := by omega
    simp [hne]

/-! ### Binary Expansion and Bit Count -/

/-- Number of `1`-bits in the binary expansion of `n : ℕ`. Since `n < 2 ^ n`, all nonzero bits
lie strictly below `n`. -/
@[nolint defsWithUnderscore]
def bitCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j ↦ n.testBit j)).card

/-- If `n.testBit j = true`, then `2 ^ j ≤ n`. -/
theorem two_pow_le_of_testBit {n j : ℕ} (h : n.testBit j = true) : 2 ^ j ≤ n := by
  by_contra hlt
  have hlt' : n < 2 ^ j := not_le.mp hlt
  have hfalse : n.testBit j = false := Nat.testBit_lt_two_pow hlt'
  rw [hfalse] at h
  cases h

/-- If `n < 2 ^ B`, then `bitCount n` equals the count of `1`-bits of `n` in `Finset.range B`. -/
theorem bitCount_eq_filter_of_lt {n B : ℕ} (h : n < 2 ^ B) :
    bitCount n = ((Finset.range B).filter (fun j ↦ n.testBit j)).card := by
  unfold bitCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hj⟩
    refine ⟨?_, hj⟩
    by_contra hge
    have hpow : 2 ^ B ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have hle : 2 ^ j ≤ n := two_pow_le_of_testBit hj
    omega
  · rintro ⟨_, hj⟩
    refine ⟨?_, hj⟩
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 ^ j ≤ n := two_pow_le_of_testBit hj
    omega

/-- Any integer `n < 2 ^ B` has at most `B` ones in its binary expansion. -/
theorem bitCount_le_of_lt_two_pow {n B : ℕ} (h : n < 2 ^ B) : bitCount n ≤ B := by
  rw [bitCount_eq_filter_of_lt h]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- If `n < 2 ^ B` and `bitCount n = B`, then `n = 2 ^ B - 1`. -/
private theorem eq_two_pow_sub_one_of_bitCount_eq {n B : ℕ} (h : n < 2 ^ B)
    (hc : bitCount n = B) : n = 2 ^ B - 1 := by
  induction B generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn]
  | succ B ih =>
    have hfilter : ((Finset.range (B + 1)).filter (fun j ↦ n.testBit j)).card = B + 1 := by
      rwa [← bitCount_eq_filter_of_lt h]
    have hall : ∀ j ∈ Finset.range (B + 1), n.testBit j = true := by
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [Finset.card_range, hfilter])
      intro j hj
      have hj' : j ∈ (Finset.range (B + 1)).filter (fun j ↦ n.testBit j) := heq.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2
    have hbit0 : n.testBit 0 = true := hall 0 (Finset.mem_range.mpr (Nat.succ_pos B))
    have hdiv_lt : n / 2 < 2 ^ B := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
      omega
    have hdiv_all : ∀ j ∈ Finset.range B, (n / 2).testBit j = true := by
      intro j hj
      have hj' : j + 1 ∈ Finset.range (B + 1) :=
        Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hj) 1)
      have := hall (j + 1) hj'
      rwa [Nat.testBit_succ] at this
    have hdiv_card : bitCount (n / 2) = B := by
      rw [bitCount_eq_filter_of_lt hdiv_lt]
      have hsub : (Finset.range B).filter (fun j ↦ (n / 2).testBit j) = Finset.range B :=
        Finset.filter_true_of_mem hdiv_all
      rw [hsub, Finset.card_range]
    have hdiv_eq : n / 2 = 2 ^ B - 1 := ih hdiv_lt hdiv_card
    have hmod : n % 2 = 1 := by
      simpa [Nat.testBit_zero] using hbit0
    have hpow : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have hpow2 : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
    omega

/-- Adding `2 ^ c` to `x < 2 ^ c` increments `bitCount` by `1`. -/
private theorem bitCount_two_pow_add {c x : ℕ} (hx : x < 2 ^ c) :
    bitCount (2 ^ c + x) = bitCount x + 1 := by
  have hlt : 2 ^ c + x < 2 ^ (c + 1) := by
    have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    omega
  rw [bitCount_eq_filter_of_lt hlt, bitCount_eq_filter_of_lt hx, Finset.range_add_one,
    Finset.filter_insert]
  have htop : (2 ^ c + x).testBit c = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    rfl
  have hnotmem : c ∉ (Finset.range c).filter (fun j ↦ (2 ^ c + x).testBit j) := by simp
  simp only [htop, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
  congr 1
  congr 1
  refine Finset.filter_congr fun j hj ↦ ?_
  have hjc : j < c := Finset.mem_range.mp hj
  rw [Nat.testBit_two_pow_add_gt hjc]

/-- Key piece-count bound for Case 2 of the splitting protocol (`main.tex:897`): if `c ≥ 1` and
`x + y < 2 ^ (c + 1)`, then `bitCount x + bitCount y ≤ 2 * c`. -/
theorem bitCount_add_le_two_mul {c x y : ℕ} (hc : 1 ≤ c) (hxy : x + y < 2 ^ (c + 1)) :
    bitCount x + bitCount y ≤ 2 * c := by
  have hpow2 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
  by_cases hx : x < 2 ^ c
  · by_cases hy : y < 2 ^ c
    · have hbx := bitCount_le_of_lt_two_pow hx
      have hby := bitCount_le_of_lt_two_pow hy
      omega
    · have hyge : 2 ^ c ≤ y := not_lt.mp hy
      set y' := y - 2 ^ c
      have hy_eq : y = 2 ^ c + y' := (Nat.add_sub_of_le hyge).symm
      have hxy' : x + y' < 2 ^ c := by omega
      have hy'lt : y' < 2 ^ c := by omega
      have hbx : bitCount x ≤ c := bitCount_le_of_lt_two_pow hx
      have hby' : bitCount y' ≤ c := bitCount_le_of_lt_two_pow hy'lt
      have hnotboth : ¬(bitCount x = c ∧ bitCount y' = c) := by
        rintro ⟨h1, h2⟩
        have hx_eq := eq_two_pow_sub_one_of_bitCount_eq hx h1
        have hy'_eq := eq_two_pow_sub_one_of_bitCount_eq hy'lt h2
        have h2c : 2 ≤ 2 ^ c := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
        omega
      rw [hy_eq, bitCount_two_pow_add hy'lt]
      omega
  · have hxge : 2 ^ c ≤ x := not_lt.mp hx
    set x' := x - 2 ^ c
    have hx_eq : x = 2 ^ c + x' := (Nat.add_sub_of_le hxge).symm
    have hxy' : x' + y < 2 ^ c := by omega
    have hx'lt : x' < 2 ^ c := by omega
    have hylt : y < 2 ^ c := by omega
    have hbx' : bitCount x' ≤ c := bitCount_le_of_lt_two_pow hx'lt
    have hby : bitCount y ≤ c := bitCount_le_of_lt_two_pow hylt
    have hnotboth : ¬(bitCount x' = c ∧ bitCount y = c) := by
      rintro ⟨h1, h2⟩
      have hx'_eq := eq_two_pow_sub_one_of_bitCount_eq hx'lt h1
      have hy_eq := eq_two_pow_sub_one_of_bitCount_eq hylt h2
      have h2c : 2 ≤ 2 ^ c := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
      omega
    rw [hx_eq, bitCount_two_pow_add hx'lt]
    omega

/-- Binary reconstruction: for `n < 2 ^ B`, summing `2 ^ j` over the set bits `j < B` of `n`
recovers `n`. -/
theorem sum_two_pow_filter_testBit {n B : ℕ} (h : n < 2 ^ B) :
    ∑ j ∈ (Finset.range B).filter (fun j ↦ n.testBit j), 2 ^ j = n := by
  induction B generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn]
  | succ B ih =>
    have hdiv_lt : n / 2 < 2 ^ B := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
      omega
    have hsplit : ∑ j ∈ (Finset.range (B + 1)).filter (fun j ↦ n.testBit j), 2 ^ j =
        (if n.testBit 0 then 1 else 0) +
          ∑ j ∈ (Finset.range B).filter (fun j ↦ (n / 2).testBit j), 2 ^ (j + 1) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']
      simp only [pow_zero, Nat.testBit_succ]
      ring
    rw [hsplit]
    have h2 : ∑ j ∈ (Finset.range B).filter (fun j ↦ (n / 2).testBit j), 2 ^ (j + 1) =
        2 * ∑ j ∈ (Finset.range B).filter (fun j ↦ (n / 2).testBit j), 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h2, ih hdiv_lt]
    have hbit0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      by_cases hmod : n % 2 = 1
      · simp [hmod]
      · simp [hmod]
        omega
    rw [hbit0]
    omega

/-! ### Bit Probabilities and Lemma 5.1 (`lem:binary-random-split`) -/

/-- Probability that the `j`-th bit (0-indexed, weight `2^j`) of `i ~ uniformUpTo M` equals `1`. -/
@[nolint defsWithUnderscore]
noncomputable def bitOneProb (M j : ℕ) : ℝ :=
  (((uniformUpTo M).map (fun i ↦ i.testBit j)) true).toReal

/-- Exact counting expression for `bitOneProb M j`. -/
theorem bitOneProb_eq_card_div (M j : ℕ) :
    bitOneProb M j =
      (((Finset.range (M + 1)).filter (fun i ↦ i.testBit j)).card : ℝ) / (M + 1 : ℝ) := by
  unfold bitOneProb
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.range (M + 1))]
  · have hsum : (∑ b ∈ Finset.range (M + 1),
        @ite ℝ≥0∞ (true = b.testBit j) (Classical.propDecidable _) (uniformUpTo M b) 0) =
        ∑ i ∈ Finset.range (M + 1),
          if i.testBit j = true then ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [uniformUpTo_apply_of_le hle]
      by_cases hb : i.testBit j = true
      · simp [hb]
      · simp [hb, eq_comm]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
    push_cast
    rfl
  · intro i hi
    have hgt : M < i := not_le.mp (Nat.lt_succ_iff.not.mp (Finset.mem_range.not.mp hi))
    rw [uniformUpTo_apply_of_gt hgt, ite_self]

/-- `bitOneProb M j` is nonnegative. -/
theorem bitOneProb_nonneg (M j : ℕ) : 0 ≤ bitOneProb M j := by
  rw [bitOneProb_eq_card_div]
  positivity

/-- `bitOneProb M j` is at most `1`. -/
theorem bitOneProb_le_one (M j : ℕ) : bitOneProb M j ≤ 1 := by
  rw [bitOneProb_eq_card_div, div_le_one (by positivity)]
  have hle : ((Finset.range (M + 1)).filter (fun i ↦ i.testBit j)).card ≤ M + 1 := by
    simpa using Finset.card_filter_le (Finset.range (M + 1)) (fun i ↦ i.testBit j)
  exact_mod_cast hle

/-- Bits above `M` (i.e. with `M < 2 ^ j`) have probability `0`. -/
theorem bitOneProb_eq_zero_of_lt_two_pow {M j : ℕ} (h : M < 2 ^ j) :
    bitOneProb M j = 0 := by
  rw [bitOneProb_eq_card_div]
  have hempty : (Finset.range (M + 1)).filter (fun i ↦ i.testBit j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    have hilt : i < 2 ^ j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h
    simp [Nat.testBit_lt_two_pow hilt]
  rw [hempty, Finset.card_empty]
  simp

/-- Among `{0, …, 2^c - 1}`, for every `j < c`, exactly `2^(c - 1)` integers have bit `j` equal
to `1`. -/
private theorem card_filter_testBit_range_two_pow {c j : ℕ} (hj : j < c) :
    ((Finset.range (2 ^ c)).filter (fun i ↦ i.testBit j)).card = 2 ^ (c - 1) := by
  set S₁ := (Finset.range (2 ^ c)).filter (fun i ↦ i.testBit j = true)
  set S₀ := (Finset.range (2 ^ c)).filter (fun i ↦ i.testBit j = false)
  have hbij : S₁.card = S₀.card := by
    refine Finset.card_bij (fun i _ ↦ i ^^^ 2 ^ j) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hib⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.xor_lt_two_pow (Finset.mem_range.mp hir)
          (Nat.pow_lt_pow_right (by norm_num) hj)
      · rw [Nat.testBit_xor, Nat.testBit_two_pow_self, hib]
        rfl
    · intro a _ b _ hab
      have := congrArg (· ^^^ 2 ^ j) hab
      simpa [Nat.xor_assoc, Nat.xor_self] using this
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hib⟩
      refine ⟨i ^^^ 2 ^ j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · exact Nat.xor_lt_two_pow (Finset.mem_range.mp hir)
          (Nat.pow_lt_pow_right (by norm_num) hj)
      · rw [Nat.testBit_xor, Nat.testBit_two_pow_self, hib]
        rfl
      · simp [Nat.xor_assoc, Nat.xor_self]
  have hunion : S₁ ∪ S₀ = Finset.range (2 ^ c) := by
    ext i
    simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter]
    cases h : i.testBit j <;> simp
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₀
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h0 := (Finset.mem_filter.mp hi₀).2
    rw [h1] at h0
    cases h0
  have hsum : S₁.card + S₀.card = 2 ^ c := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    simp [pow_succ, mul_comm]
  change S₁.card = 2 ^ (c - 1)
  omega

/-- Lemma 5.1(i) (`lem:binary-random-split`, `main.tex:906`): for `i` uniform on `[0, 2^c + a]`
with `0 ≤ a < 2^c` and any lower bit `0 ≤ j < c`, `1/4 ≤ Pr[Y_j = 1] ≤ 3/4`. -/
theorem binary_random_split_lower_bit {c a j : ℕ} (ha : a < 2 ^ c) (hj : j < c) :
    (1 : ℝ) / 4 ≤ bitOneProb (2 ^ c + a) j ∧ bitOneProb (2 ^ c + a) j ≤ 3 / 4 := by
  rw [bitOneProb_eq_card_div]
  set S := (Finset.range (2 ^ c + a + 1)).filter (fun i ↦ i.testBit j)
  set A := (Finset.range (2 ^ c)).filter (fun i ↦ i.testBit j)
  set B := (Finset.Ico (2 ^ c) (2 ^ c + a + 1)).filter (fun i ↦ i.testBit j)
  have hS_eq : S = A ∪ B := by
    ext i
    simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hb⟩
      by_cases hlt : i < 2 ^ c
      · exact Or.inl ⟨hlt, hb⟩
      · exact Or.inr ⟨⟨not_lt.mp hlt, hi⟩, hb⟩
    · rintro (⟨hlt, hb⟩ | ⟨⟨_, hi⟩, hb⟩)
      · exact ⟨by omega, hb⟩
      · exact ⟨hi, hb⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hiB).1).1
    omega
  have hcardA : A.card = 2 ^ (c - 1) := card_filter_testBit_range_two_pow hj
  have hcardB_le : B.card ≤ a + 1 := by
    calc B.card ≤ (Finset.Ico (2 ^ c) (2 ^ c + a + 1)).card := Finset.card_filter_le _ _
      _ = a + 1 := by rw [Nat.card_Ico]; omega
  have hcardS : S.card = 2 ^ (c - 1) + B.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, hcardA]
  have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    simp [pow_succ, mul_comm]
  have hN_pos : (0 : ℝ) < (2 ^ c + a + 1 : ℕ) := by positivity
  have hcast : ((2 ^ c + a : ℕ) + 1 : ℝ) = ((2 ^ c + a + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hN_pos]
    have hnat : 2 ^ c + a + 1 ≤ 4 * S.card := by omega
    have hreal : ((2 ^ c + a + 1 : ℕ) : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  · rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have hnat : 4 * S.card ≤ 3 * (2 ^ c + a + 1) := by omega
    have hreal : 4 * (S.card : ℝ) ≤ 3 * ((2 ^ c + a + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith

/-- Exact top-bit probability: for `a < 2^c`, `Pr[Y_c = 1] = (a + 1) / (2^c + a + 1)`. -/
theorem binary_random_split_top_bit_eq {c a : ℕ} (ha : a < 2 ^ c) :
    bitOneProb (2 ^ c + a) c = (a + 1 : ℝ) / ((2 ^ c : ℝ) + a + 1) := by
  rw [bitOneProb_eq_card_div]
  have hfilt : (Finset.range (2 ^ c + a + 1)).filter (fun i ↦ i.testBit c) =
      Finset.Ico (2 ^ c) (2 ^ c + a + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hb⟩
      exact ⟨two_pow_le_of_testBit hb, hi⟩
    · rintro ⟨hge, hi⟩
      refine ⟨hi, ?_⟩
      have hlt : i - 2 ^ c < 2 ^ c := by omega
      have heq : i = 2 ^ c + (i - 2 ^ c) := (Nat.add_sub_of_le hge).symm
      rw [heq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      rfl
  rw [hfilt, Nat.card_Ico]
  have hsub : 2 ^ c + a + 1 - 2 ^ c = a + 1 := by omega
  rw [hsub]
  push_cast
  ring

/-- Lemma 5.1(ii) (`lem:binary-random-split`, `main.tex:907`): for `i` uniform on `[0, 2^c + a]`
with `0 ≤ a < 2^c`, the top bit `c` satisfies `Pr[Y_c = 1] ≤ 1/2`. -/
theorem binary_random_split_top_bit {c a : ℕ} (ha : a < 2 ^ c) :
    bitOneProb (2 ^ c + a) c ≤ 1 / 2 := by
  rw [binary_random_split_top_bit_eq ha]
  have hpos : (0 : ℝ) < (2 ^ c : ℝ) + a + 1 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have ha' : (a : ℝ) + 1 ≤ (2 ^ c : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  linarith

/-- All bits strictly above `c` have probability `0` for `i ~ uniformUpTo (2^c + a)`. -/
theorem binary_random_split_above_top {c a j : ℕ} (ha : a < 2 ^ c) (hj : c < j) :
    bitOneProb (2 ^ c + a) j = 0 := by
  refine bitOneProb_eq_zero_of_lt_two_pow ?_
  have h1 : 2 ^ c + a < 2 ^ (c + 1) := by
    have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    omega
  have h2 : 2 ^ (c + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  omega

/-- Every bit of `i ~ uniformUpTo (2^c + a)` (`a < 2^c`) has probability at most `3/4`. -/
theorem binary_random_split_any_bit_le {c a j : ℕ} (ha : a < 2 ^ c) :
    bitOneProb (2 ^ c + a) j ≤ 3 / 4 := by
  rcases lt_trichotomy j c with hlt | rfl | hgt
  · exact (binary_random_split_lower_bit ha hlt).2
  · exact (binary_random_split_top_bit ha).trans (by norm_num)
  · rw [binary_random_split_above_top ha hgt]
    norm_num

/-- Expected number of `1`-bits in the binary expansion of `i ~ uniformUpTo M`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedBitCount (M : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal * (bitCount i : ℝ)

/-- Reflection symmetry for `expectedBitCount`:
`E[bitCount i + bitCount (M - i)] = 2 * E[bitCount i]`. -/
theorem expectedBitCount_add_reflect (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1),
        (uniformUpTo M i).toReal * ((bitCount i : ℝ) + (bitCount (M - i) : ℝ)) =
      2 * expectedBitCount M := by
  have h1 : ∀ i ∈ Finset.range (M + 1),
      (uniformUpTo M i).toReal * ((bitCount i : ℝ) + (bitCount (M - i) : ℝ)) =
      (uniformUpTo M i).toReal * (bitCount i : ℝ) +
        (uniformUpTo M (M - i)).toReal * (bitCount (M - i) : ℝ) := by
    intro i hi
    have hle : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [uniformUpTo_toReal_of_le hle, uniformUpTo_toReal_of_le (Nat.sub_le M i)]
    ring
  have hrefl : ∑ x ∈ Finset.range (M + 1), (uniformUpTo M (M - x)).toReal * (bitCount (M - x) : ℝ) =
      ∑ x ∈ Finset.range (M + 1), (uniformUpTo M x).toReal * (bitCount x : ℝ) := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k ↦ (uniformUpTo M k).toReal * (bitCount k : ℝ)) (M + 1)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hrefl]
  unfold expectedBitCount
  ring

/-- Linearity of expectation: for `M < 2^B`, `expectedBitCount M = ∑ j < B, bitOneProb M j`. -/
theorem expectedBitCount_eq_sum_bitOneProb {M B : ℕ} (hM : M < 2 ^ B) :
    expectedBitCount M = ∑ j ∈ Finset.range B, bitOneProb M j := by
  unfold expectedBitCount
  have h1 : ∑ i ∈ Finset.range (M + 1), (uniformUpTo M i).toReal * (bitCount i : ℝ) =
      ∑ i ∈ Finset.range (M + 1),
        ∑ j ∈ Finset.range B, if i.testBit j then ((M + 1 : ℝ))⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [uniformUpTo_toReal_of_le hle, bitCount_eq_filter_of_lt (lt_of_le_of_lt hle hM),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bitOneProb_eq_card_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Lemma 5.1(iii) (`lem:binary-random-split`, `main.tex:908`): for `i` uniform on `[0, 2^c + a]`
with `0 ≤ a < 2^c`, the expected number of `1`-bits lies in `[c/4, (3c + 2)/4]`. -/
theorem binary_random_split_expected_ones {c a : ℕ} (ha : a < 2 ^ c) :
    (c : ℝ) / 4 ≤ expectedBitCount (2 ^ c + a) ∧
      expectedBitCount (2 ^ c + a) ≤ (3 * (c : ℝ) + 2) / 4 := by
  have hM : 2 ^ c + a < 2 ^ (c + 1) := by
    have : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
    omega
  rw [expectedBitCount_eq_sum_bitOneProb hM, Finset.sum_range_succ]
  have hlo : ∑ j ∈ Finset.range c, ((1 : ℝ) / 4) ≤
      ∑ j ∈ Finset.range c, bitOneProb (2 ^ c + a) j :=
    Finset.sum_le_sum fun j hj ↦
      (binary_random_split_lower_bit ha (Finset.mem_range.mp hj)).1
  have hhi : ∑ j ∈ Finset.range c, bitOneProb (2 ^ c + a) j ≤
      ∑ j ∈ Finset.range c, ((3 : ℝ) / 4) :=
    Finset.sum_le_sum fun j hj ↦
      (binary_random_split_lower_bit ha (Finset.mem_range.mp hj)).2
  have htop_nonneg : 0 ≤ bitOneProb (2 ^ c + a) c := bitOneProb_nonneg _ _
  have htop_le : bitOneProb (2 ^ c + a) c ≤ 1 / 2 := binary_random_split_top_bit ha
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlo hhi
  constructor <;> linarith

/-- **Lemma 5.1** (`lem:binary-random-split`, `main.tex:903-910`): for `i` chosen uniformly at
random from `[0, 2^c + a]` with `0 ≤ a < 2^c`:
(i) every lower bit `0 ≤ j < c` has probability in `[1/4, 3/4]`;
(ii) the top bit `c` has probability at most `1/2` (and bits `j > c` have probability `0`);
(iii) the expected number of `1`-bits lies in `[c/4, (3c + 2)/4]`. -/
theorem binary_random_split {c a : ℕ} (ha : a < 2 ^ c) :
    (∀ j < c, (1 : ℝ) / 4 ≤ bitOneProb (2 ^ c + a) j ∧
        bitOneProb (2 ^ c + a) j ≤ 3 / 4) ∧
      bitOneProb (2 ^ c + a) c ≤ 1 / 2 ∧
      ((c : ℝ) / 4 ≤ expectedBitCount (2 ^ c + a) ∧
        expectedBitCount (2 ^ c + a) ≤ (3 * (c : ℝ) + 2) / 4) :=
  ⟨fun _ hj ↦ binary_random_split_lower_bit ha hj, binary_random_split_top_bit ha,
    binary_random_split_expected_ones ha⟩

/-- Averaging the top-bit probability over `a ∈ {0, …, 2^c - 1}` yields at least `1/4`. -/
theorem avg_top_bit_prob_ge_quarter (c : ℕ) :
    (1 : ℝ) / 4 ≤ ((2 ^ c : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ c), bitOneProb (2 ^ c + a) c := by
  have hterm : ∀ a ∈ Finset.range (2 ^ c),
      ((a + 1 : ℝ) / (2 * (2 ^ c : ℝ))) ≤ bitOneProb (2 ^ c + a) c := by
    intro a ha
    have halt : a < 2 ^ c := Finset.mem_range.mp ha
    rw [binary_random_split_top_bit_eq halt]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have ha' : (a : ℝ) + 1 ≤ (2 ^ c : ℝ) := by exact_mod_cast Nat.succ_le_of_lt halt
    linarith
  have hsum : ∑ a ∈ Finset.range (2 ^ c), ((a + 1 : ℝ) / (2 * (2 ^ c : ℝ))) ≤
      ∑ a ∈ Finset.range (2 ^ c), bitOneProb (2 ^ c + a) c := Finset.sum_le_sum hterm
  have hgauss_nat : 2 * ∑ a ∈ Finset.range (2 ^ c), (a + 1) = 2 ^ c * (2 ^ c + 1) := by
    have h0 := Finset.sum_range_id_mul_two (2 ^ c + 1)
    have hsplit : ∑ i ∈ Finset.range (2 ^ c + 1), i = ∑ a ∈ Finset.range (2 ^ c), (a + 1) := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsplit, Nat.add_sub_cancel] at h0
    linarith
  have hgauss : ∑ a ∈ Finset.range (2 ^ c), ((a + 1 : ℝ)) =
      (2 ^ c : ℝ) * ((2 ^ c : ℝ) + 1) / 2 := by
    have hreal : (2 : ℝ) * ∑ a ∈ Finset.range (2 ^ c), ((a + 1 : ℝ)) =
        (2 ^ c : ℝ) * ((2 ^ c : ℝ) + 1) := by exact_mod_cast hgauss_nat
    linarith
  have heval : ∑ a ∈ Finset.range (2 ^ c), ((a + 1 : ℝ) / (2 * (2 ^ c : ℝ))) =
      ((2 ^ c : ℝ) + 1) / 4 := by
    rw [← Finset.sum_div, hgauss]
    have hpos : (2 ^ c : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hpos : (0 : ℝ) < (2 ^ c : ℝ) := by positivity
  calc (1 : ℝ) / 4
      ≤ ((2 ^ c : ℝ))⁻¹ * (((2 ^ c : ℝ) + 1) / 4) := by
        rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num) hpos]
        linarith
    _ = ((2 ^ c : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ c), ((a + 1 : ℝ) / (2 * (2 ^ c : ℝ))) := by
        rw [heval]
    _ ≤ ((2 ^ c : ℝ))⁻¹ * ∑ a ∈ Finset.range (2 ^ c), bitOneProb (2 ^ c + a) c :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

/-! ### Compiled-Source Note Counterexample (`main.tex:906`) -/

/-- Counterexample showing that under 0-indexed bits (`Y_j` = coefficient of `2^j`), the literal
inclusive upper bound `0 ≤ j ≤ c` in Lemma 5.1(i) (`main.tex:906`) fails at `j = c`: for
`c = 2, a = 0` (`i ~ Unif({0, 1, 2, 3, 4})`), `Pr[Y_2 = 1] = 1/5 < 1/4`. -/
theorem binary_random_split_top_bit_counterexample :
    bitOneProb (2 ^ 2 + 0) 2 = 1 / 5 ∧ bitOneProb (2 ^ 2 + 0) 2 < 1 / 4 := by
  have h : bitOneProb (2 ^ 2 + 0) 2 = 1 / 5 := by
    rw [binary_random_split_top_bit_eq (by norm_num)]
    norm_num
  exact ⟨h, by linarith⟩

end Papers.arxiv_2204_10611

end
