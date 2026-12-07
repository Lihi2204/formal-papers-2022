module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.DualNetDecay

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dyadic Block Decomposition and Coupled Dual-Net Discrepancy Bound

This module develops the binary sum-of-digits function $S(N)$, the dyadic decomposition of the
first $N$ points of an upper-triangular digital sequence into $S(N)$ digitally shifted digital
nets, and the resulting coupled dual-net upper bound on the squared periodic $L_2$-discrepancy.

## Main declarations

- `Papers.arxiv_2212_05747.binaryDigitSum`, `binaryDigitSum_two_pow`,
  `binaryDigitSum_two_pow_sub_one`, `binaryDigitSum_le_const_mul_log`,
  `binaryDigitSum_two_pow_sub_one_eq_log`: base-2 sum-of-digits function $S(N)$ and its
  asymptotic and exact properties from Remark 3 in Section 1.
- `dyadicPrefix`, `sum_range_eq_dyadic_blocks`: partition of $\{0, \dots, N - 1\}$ into $S(N)$
  dyadic blocks of size $2^m$.
- `digitalSeqPoint_dyadicPrefix_add`, `sum_walsh2Multi_dyadicBlock`: block digital-shift identity
  and Walsh character sum evaluation on each $2^m$-block.
- `seqPeriodicL2Discrepancy_sq_le_dualPairSum`: repaired coupled dual-net discrepancy bound
  carrying the sharp factor $2^d / 3^d$.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`):
  - Section 1, Remark 3 (lines 161--163): `binaryDigitSum_two_pow`,
    `binaryDigitSum_two_pow_sub_one`, `binaryDigitSum_le_const_mul_log`,
    `binaryDigitSum_two_pow_sub_one_eq_log`.
  - Section 3, proof of Theorem 9 (paper Theorem 2, lines 423--495, Eq. (12)): `dyadicPrefix`,
    `digitalSeqPoint_dyadicPrefix_add`, `sum_walsh2Multi_dyadicBlock`,
    `seqPeriodicL2Discrepancy_sq_le_dualPairSum`.

## Formalization notes

In line 484 of `main.tex` (`arXiv:2212.05747v1`), the printed bound
$|\rho(\mathbf{k}, \mathbf{l})| \le 2^{-(\mu(\mathbf{k}) + \mu(\mathbf{l}))}$ omits a factor
$2^d$ (disproved by `rhoMulti_line484_counterexample` in `WalshCoefficients`). Here
`seqPeriodicL2Discrepancy_sq_le_dualPairSum` uses the sharp factor $2^d / 3^d$, which depends
only on $d$ and leaves Theorems 1 and 2 unchanged.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-! ### 1. Base-2 Sum-of-Digits Function $S(N)$ and Dyadic Decomposition -/

/-- Base-2 sum-of-digits function $S(N)$, defined as the number of nonzero binary digits of $N$. -/
def binaryDigitSum (N : ℕ) : ℕ :=
  (QMC.nonzeroDigitPositions 2 N).card

theorem binaryDigitSum_def (N : ℕ) :
    binaryDigitSum N = (QMC.nonzeroDigitPositions 2 N).card := by
  simp [binaryDigitSum]

@[simp] theorem binaryDigitSum_zero : binaryDigitSum 0 = 0 := by
  simp [binaryDigitSum_def, QMC.nonzeroDigitPositions_zero]

/-- Reconstruction of $N$ as the sum of $2^m$ over its nonzero binary digit positions. -/
theorem sum_two_pow_nonzeroDigitPositions (N : ℕ) :
    ∑ m ∈ QMC.nonzeroDigitPositions 2 N, 2 ^ m = N := by
  have hlt : N < 2 ^ QMC.digitLen 2 N := QMC.lt_pow_digitLen (by norm_num : 1 < 2)
  have hsum := QMC.sum_digit_mul_pow (b := 2) (by norm_num) hlt
  calc ∑ m ∈ QMC.nonzeroDigitPositions 2 N, 2 ^ m
      = ∑ m ∈ (Finset.range (QMC.digitLen 2 N)).filter (fun j ↦ QMC.digit 2 N j ≠ 0), 2 ^ m := by
        rw [QMC.nonzeroDigitPositions_def]
    _ = ∑ m ∈ (Finset.range (QMC.digitLen 2 N)).filter (fun j ↦ QMC.digit 2 N j ≠ 0),
          QMC.digit 2 N m * 2 ^ m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : QMC.digit 2 N m ≠ 0 := (Finset.mem_filter.mp hm).2
        have hlt2 := QMC.digit_lt (by norm_num : 0 < 2) N m
        have h1 : QMC.digit 2 N m = 1 := by omega
        simp [h1]
    _ = ∑ m ∈ Finset.range (QMC.digitLen 2 N), QMC.digit 2 N m * 2 ^ m := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
        simp only [Finset.mem_filter, hm, true_and, not_not] at hnot
        simp [hnot]
    _ = N := hsum

/-- For every power of two, $S(2^m) = 1$. -/
theorem binaryDigitSum_two_pow (m : ℕ) : binaryDigitSum (2 ^ m) = 1 := by
  rw [binaryDigitSum_def]
  have hset : QMC.nonzeroDigitPositions 2 (2 ^ m) = {m} := by
    ext j
    rw [QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2), Finset.mem_singleton]
    have hdig : QMC.digit 2 (2 ^ m) j = if j < m then 0 else QMC.digit 2 1 (j - m) := by
      simpa using QMC.digit_mul_pow (b := 2) (q := 1) (m := m) (j := j) (by norm_num)
    rw [hdig]
    by_cases hjm : j = m
    · subst hjm; simp [QMC.digit_def]
    · constructor
      · intro hne
        exfalso
        by_cases hlt : j < m
        · simp [hlt] at hne
        · simp only [hlt, ↓reduceIte] at hne
          have h1lt : 1 < 2 ^ (j - m) := one_lt_pow₀ (by norm_num : 1 < 2) (by omega)
          exact hne (QMC.digit_eq_zero_of_lt h1lt)
      · intro h; exact absurd h hjm
  rw [hset, Finset.card_singleton]

/-- For $N = 2^m - 1$, every binary digit below $m$ is $1$, so $S(2^m - 1) = m$. -/
theorem binaryDigitSum_two_pow_sub_one (m : ℕ) : binaryDigitSum (2 ^ m - 1) = m := by
  rw [binaryDigitSum_def]
  have hset : QMC.nonzeroDigitPositions 2 (2 ^ m - 1) = Finset.range m := by
    ext j
    rw [QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2), Finset.mem_range]
    have hsum : ∑ i ∈ Finset.range m, 1 * 2 ^ i = 2 ^ m - 1 := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, one_mul, pow_succ]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
    by_cases hj : j < m
    · have hdig := QMC.digit_sum_mul_pow (b := 2) (by norm_num) (m := m)
        (g := fun _ ↦ 1) (fun _ _ ↦ by norm_num) hj
      rw [hsum] at hdig
      simp [hj, hdig]
    · have hlt : 2 ^ m - 1 < 2 ^ j := by
        have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
      simp [hj, QMC.digit_eq_zero_of_lt hlt]
  rw [hset, Finset.card_range]

/-- Every positive integer has at least one nonzero binary digit: $1 \le S(N)$. -/
theorem binaryDigitSum_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ binaryDigitSum N := by
  rw [binaryDigitSum_def]
  have hne : N ≠ 0 := by omega
  have hmem : Nat.log 2 N ∈ QMC.nonzeroDigitPositions 2 N :=
    (QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2)).mpr
      (QMC.digit_log_ne_zero (by norm_num : 1 < 2) hne)
  exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- Upper bound $S(N) \le \lfloor \log_2 N \rfloor + 1$ for all $N \ge 1$. -/
theorem binaryDigitSum_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    binaryDigitSum N ≤ Nat.log 2 N + 1 := by
  rw [binaryDigitSum_def, QMC.nonzeroDigitPositions_def]
  calc ((Finset.range (QMC.digitLen 2 N)).filter _).card
      ≤ (Finset.range (QMC.digitLen 2 N)).card := Finset.card_filter_le _ _
    _ = QMC.digitLen 2 N := Finset.card_range _
    _ = Nat.log 2 N + 1 := by
        rw [QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Elementary bound $\lfloor \log_2 N \rfloor + 1 \le (2 / \log 2) \log N$ for all $N \ge 2$. -/
theorem natLog_add_one_le_const_mul_log {N : ℕ} (hN : 2 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hone_le : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hmul : ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
    push_cast; linarith
  calc ((Nat.log 2 N + 1 : ℕ) : ℝ)
      = (((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2) / Real.log 2 := by field_simp [hlog2.ne']
    _ ≤ (2 * Real.log N) / Real.log 2 := by gcongr
    _ = (2 / Real.log 2) * Real.log N := by ring

/-- Upper bound $S(N) \le (2 / \log 2) \log N$ for all $N \ge 2$. -/
theorem binaryDigitSum_le_const_mul_log {N : ℕ} (hN : 2 ≤ N) :
    (binaryDigitSum N : ℝ) ≤ (2 / Real.log 2) * Real.log N :=
  (Nat.cast_le.mpr (binaryDigitSum_le_log_add_one (by omega))).trans
    (natLog_add_one_le_const_mul_log hN)

/-- Exact identity $S(2^m - 1) = \log((2^m - 1) + 1) / \log 2$ for every $m \in \mathbb{N}$. -/
theorem binaryDigitSum_two_pow_sub_one_eq_log (m : ℕ) :
    (binaryDigitSum (2 ^ m - 1) : ℝ) =
      Real.log (((2 ^ m - 1 : ℕ) : ℝ) + 1) / Real.log 2 := by
  rw [binaryDigitSum_two_pow_sub_one]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hcast : (((2 ^ m - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ m := by
    have hnat : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel hpos
    exact_mod_cast hnat
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hcast, Real.log_pow]
  field_simp [hlog2]

/-- Dyadic prefix sum $\sum_{m' \in \mathrm{bits}(N),\, m' > m} 2^{m'}$ giving the starting index
of the $2^m$-block in the binary decomposition of $\{0, \dots, N - 1\}$. -/
def dyadicPrefix (N m : ℕ) : ℕ :=
  ∑ m' ∈ (QMC.nonzeroDigitPositions 2 N).filter (fun m' ↦ m < m'), 2 ^ m'

theorem dyadicPrefix_def (N m : ℕ) :
    dyadicPrefix N m =
      ∑ m' ∈ (QMC.nonzeroDigitPositions 2 N).filter (fun m' ↦ m < m'), 2 ^ m' := by
  simp [dyadicPrefix]

private lemma two_pow_dvd_dyadicPrefix (N m : ℕ) : 2 ^ m ∣ dyadicPrefix N m := by
  rw [dyadicPrefix_def]
  refine Finset.dvd_sum fun m' hm' ↦ ?_
  have hlt : m < m' := (Finset.mem_filter.mp hm').2
  exact Nat.pow_dvd_pow 2 hlt.le

private lemma digit_dyadicPrefix_add {N m a : ℕ} (ha : a < 2 ^ m) (c : ℕ) :
    QMC.digit 2 (dyadicPrefix N m + a) c =
      if c < m then QMC.digit 2 a c else QMC.digit 2 (dyadicPrefix N m) c := by
  obtain ⟨q, hq⟩ := two_pow_dvd_dyadicPrefix N m
  have hcomm : dyadicPrefix N m = q * 2 ^ m := by rw [hq, mul_comm]
  rw [hcomm, QMC.digit_mul_pow_add ha, QMC.digit_mul_pow (by norm_num : 0 < 2)]
  split_ifs <;> rfl

/-- Partition of any sum over `Finset.range N` into the `S(N)` dyadic blocks of size `2^m`. -/
theorem sum_range_eq_dyadic_blocks (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range N, f n =
      ∑ m ∈ QMC.nonzeroDigitPositions 2 N,
        ∑ a ∈ Finset.range (2 ^ m), f (dyadicPrefix N m + a) := by
  induction N using Nat.strongRecOn generalizing f with
  | ind N ih =>
    by_cases hN : N = 0
    · subst hN; simp [QMC.nonzeroDigitPositions_zero]
    · set m₀ := Nat.log 2 N
      have hpow_le : 2 ^ m₀ ≤ N := Nat.pow_log_le_self 2 hN
      set r := N - 2 ^ m₀
      have hN_eq : N = 2 ^ m₀ + r := by omega
      have hr_lt_pow : r < 2 ^ m₀ := by
        have hlt : N < 2 ^ (m₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
        rw [pow_succ] at hlt; omega
      have hr_lt_N : r < N := by
        have hpos : 1 ≤ 2 ^ m₀ := Nat.one_le_pow m₀ 2 (by norm_num)
        omega
      have hbits : QMC.nonzeroDigitPositions 2 N =
          insert m₀ (QMC.nonzeroDigitPositions 2 r) := by
        ext j
        rw [QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2), Finset.mem_insert,
          QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2)]
        have hdig : QMC.digit 2 N j =
            if j < m₀ then QMC.digit 2 r j else QMC.digit 2 1 (j - m₀) := by
          have := QMC.digit_mul_pow_add (b := 2) (q := 1) (r := r) (m := m₀) (j := j) hr_lt_pow
          simpa [one_mul, ← hN_eq] using this
        rw [hdig]
        by_cases hlt : j < m₀
        · have hne : j ≠ m₀ := by omega
          simp [hlt, hne]
        · simp only [hlt, ↓reduceIte]
          have hr_zero : QMC.digit 2 r j = 0 := by
            refine QMC.digit_eq_zero_of_lt ?_
            exact hr_lt_pow.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
          by_cases hjm : j = m₀
          · subst hjm; simp [QMC.digit_def]
          · have h1lt : 1 < 2 ^ (j - m₀) := one_lt_pow₀ (by norm_num : 1 < 2) (by omega)
            simp [hjm, hr_zero, QMC.digit_eq_zero_of_lt h1lt]
      have hm₀_notMem : m₀ ∉ QMC.nonzeroDigitPositions 2 r := by
        rw [QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2), not_not]
        exact QMC.digit_eq_zero_of_lt hr_lt_pow
      have hpref_m₀ : dyadicPrefix N m₀ = 0 := by
        rw [dyadicPrefix_def]
        refine Finset.sum_eq_zero fun m' hm' ↦ ?_
        obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hm'
        exfalso
        have hdig := (QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2)).mp hmem
        have hge : QMC.digitLen 2 N ≤ m' := by
          rw [QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN]; omega
        exact hdig (QMC.digit_eq_zero_of_ge_digitLen (by norm_num) hge)
      have hpref_r (m : ℕ) (hm : m ∈ QMC.nonzeroDigitPositions 2 r) :
          dyadicPrefix N m = 2 ^ m₀ + dyadicPrefix r m := by
        have hm_lt : m < m₀ := by
          by_contra hge; push Not at hge
          have hdig := (QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2)).mp hm
          exact hdig (QMC.digit_eq_zero_of_lt
            (hr_lt_pow.trans_le (Nat.pow_le_pow_right (by norm_num) hge)))
        rw [dyadicPrefix_def, dyadicPrefix_def, hbits, Finset.filter_insert,
          ite_eq_left_iff.mpr fun h ↦ absurd hm_lt h, Finset.sum_insert]
        intro hmem; exact hm₀_notMem (Finset.mem_filter.mp hmem).1
      conv_lhs => rw [hN_eq]
      rw [Finset.sum_range_add, hbits, Finset.sum_insert hm₀_notMem, hpref_m₀]
      simp only [zero_add]
      congr 1
      rw [ih r hr_lt_N (fun n ↦ f (2 ^ m₀ + n))]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hpref_r m hm, add_assoc]

/-! ### 2. Block Digital-Shift Identity and Coupled Dual-Net Discrepancy Bound -/

private lemma eq_of_isDyadicRational_realDigit_eq {x y : ℝ}
    (hx : IsDyadicRational x) (hy : IsDyadicRational y)
    (hdig : ∀ a, QMC.realDigit 2 x a = QMC.realDigit 2 y a) : x = y := by
  obtain ⟨hxIco, Mx, hMx⟩ := (isDyadicRational_def x).mp hx
  obtain ⟨hyIco, My, hMy⟩ := (isDyadicRational_def y).mp hy
  let M := max Mx My
  have hrep : ∀ z : ℝ, z ∈ Set.Ico (0 : ℝ) 1 → (∀ a ≥ M, QMC.realDigit 2 z a = 0) →
      z = ∑ r ∈ Finset.range M, (QMC.realDigit 2 z r : ℝ) / (2 : ℝ) ^ (r + 1) := by
    intro z hzIco hz0
    have hfl : ∀ k : ℕ, (Nat.floor (z * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k =
        ∑ r ∈ Finset.range k, (QMC.realDigit 2 z r : ℝ) / (2 : ℝ) ^ (r + 1) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, mul_one, div_one, Finset.range_zero, Finset.sum_empty]
        have : Nat.floor z = 0 := Nat.floor_eq_zero.mpr hzIco.2
        simp [this]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, QMC.realDigit_def]
        have h2nn : (0 : ℝ) ≤ z * (2 : ℝ) ^ k := mul_nonneg hzIco.1 (by positivity)
        have hdiv : Nat.floor (z * (2 : ℝ) ^ (k + 1)) / 2 = Nat.floor (z * (2 : ℝ) ^ k) := by
          have heq : z * (2 : ℝ) ^ (k + 1) = (z * (2 : ℝ) ^ k) * 2 := by rw [pow_succ]; ring
          rw [heq]
          symm
          rw [Nat.floor_eq_iff h2nn]
          constructor
          · have h2 : (Nat.floor ((z * (2 : ℝ) ^ k) * 2) / 2 : ℕ) * 2 ≤
                Nat.floor ((z * (2 : ℝ) ^ k) * 2) := Nat.div_mul_le_self _ 2
            have h3 : ((Nat.floor ((z * (2 : ℝ) ^ k) * 2) : ℕ) : ℝ) ≤
                (z * (2 : ℝ) ^ k) * 2 := Nat.floor_le (by positivity)
            have h2r : ((Nat.floor ((z * (2 : ℝ) ^ k) * 2) / 2 : ℕ) : ℝ) * 2 ≤
                ((Nat.floor ((z * (2 : ℝ) ^ k) * 2) : ℕ) : ℝ) := by exact_mod_cast h2
            linarith
          · have h1 : (z * (2 : ℝ) ^ k) * 2 <
                (Nat.floor ((z * (2 : ℝ) ^ k) * 2) : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2r : (Nat.floor ((z * (2 : ℝ) ^ k) * 2) : ℝ) + 1 ≤
                ((Nat.floor ((z * (2 : ℝ) ^ k) * 2) / 2 : ℕ) : ℝ) * 2 + 2 := by
              have hle : Nat.floor ((z * (2 : ℝ) ^ k) * 2) + 1 ≤
                  Nat.floor ((z * (2 : ℝ) ^ k) * 2) / 2 * 2 + 2 := by omega
              exact_mod_cast hle
            linarith
        have hdm : 2 * Nat.floor (z * (2 : ℝ) ^ k) +
            Nat.floor (z * (2 : ℝ) ^ (k + 1)) % 2 =
            Nat.floor (z * (2 : ℝ) ^ (k + 1)) := by
          rw [← hdiv]; exact Nat.div_add_mod _ 2
        have hdmr : 2 * (Nat.floor (z * (2 : ℝ) ^ k) : ℝ) +
            ((Nat.floor (z * (2 : ℝ) ^ (k + 1)) % 2 : ℕ) : ℝ) =
            (Nat.floor (z * (2 : ℝ) ^ (k + 1)) : ℝ) := by exact_mod_cast hdm
        have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [← hdmr, pow_succ]
        simp only [Nat.cast_ofNat]
        field_simp [hpos]
        have hz2 : 2 * z * (2 : ℝ) ^ k = z * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        rw [hz2]
    have hconst : ∀ n : ℕ, (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) / (2 : ℝ) ^ (M + n) =
        ∑ r ∈ Finset.range M, (QMC.realDigit 2 z r : ℝ) / (2 : ℝ) ^ (r + 1) := fun n ↦ by
      rw [hfl (M + n)]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.le_add_right M n)) fun r _ hr ↦ ?_
      rw [Finset.mem_range, not_lt] at hr
      simp [hz0 r hr]
    have htend : Filter.Tendsto (fun n : ℕ ↦
        (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) / (2 : ℝ) ^ (M + n)) Filter.atTop (nhds z) := by
      have hdist : ∀ n : ℕ, ‖(Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) / (2 : ℝ) ^ (M + n) - z‖ ≤
          (1 : ℝ) / (2 : ℝ) ^ (M + n) := fun n ↦ by
        rw [Real.norm_eq_abs]
        have h1 : (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) ≤ z * (2 : ℝ) ^ (M + n) :=
          Nat.floor_le (mul_nonneg hzIco.1 (by positivity))
        have h2 : z * (2 : ℝ) ^ (M + n) < (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (M + n) := by positivity
        have hinv_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (M + n) := by positivity
        rw [abs_le]
        constructor
        · have : z - 1 / (2 : ℝ) ^ (M + n) ≤
              (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) / (2 : ℝ) ^ (M + n) := by
            rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
            linarith
          linarith
        · have : (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) / (2 : ℝ) ^ (M + n) ≤ z :=
            (div_le_iff₀ hpos).mpr h1
          linarith
      have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (M + n))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := h1.const_mul ((1 : ℝ) / (2 : ℝ) ^ M)
        rw [mul_zero] at h2
        refine h2.congr fun n ↦ ?_
        rw [one_div_pow, pow_add]; ring
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hdist hzero
    have htend2 : Filter.Tendsto (fun n : ℕ ↦
        (Nat.floor (z * (2 : ℝ) ^ (M + n)) : ℝ) / (2 : ℝ) ^ (M + n)) Filter.atTop
        (nhds (∑ r ∈ Finset.range M, (QMC.realDigit 2 z r : ℝ) / (2 : ℝ) ^ (r + 1))) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend2
  rw [hrep x hxIco (fun a ha ↦ hMx a ((le_max_left Mx My).trans ha)),
    hrep y hyIco (fun a ha ↦ hMy a ((le_max_right Mx My).trans ha))]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hdig r]

/-- Block digital-shift identity: for any digital sequence `C` whose generating matrices vanish
below the $\alpha$-block diagonal (`k ≥ α * (l + 1)`), each $2^m$-block starting at
`dyadicPrefix N m` is the truncation net `C.truncNet (α * m) m` digitally shifted by
`digitalSeqPoint C (dyadicPrefix N m)`. -/
theorem digitalSeqPoint_dyadicPrefix_add {d α : ℕ} {C : DigitalSeqMatrix d}
    (hzero : ∀ (j : Fin d) (k l : ℕ), α * (l + 1) ≤ k → C.entry j k l = 0)
    {N m a : ℕ} (ha : a < 2 ^ m) :
    digitalSeqPoint C (dyadicPrefix N m + a) =
      dyadicAddVec (digitalNetPoint (C.truncNet (α * m) m) a)
        (digitalSeqPoint C (dyadicPrefix N m)) := by
  ext j
  have hL : IsDyadicRational (digitalSeqPoint C (dyadicPrefix N m + a) j) :=
    digitalSeqPoint_isDyadicRational C _ j
  have hN : IsDyadicRational (digitalNetPoint (C.truncNet (α * m) m) a j) :=
    digitalNetPoint_isDyadicRational _ _ j
  have hS : IsDyadicRational (digitalSeqPoint C (dyadicPrefix N m) j) :=
    digitalSeqPoint_isDyadicRational C _ j
  refine eq_of_isDyadicRational_realDigit_eq hL
    (by rw [dyadicAddVec_apply]; exact dyadicAdd_isDyadicRational hN hS) fun r ↦ ?_
  rw [realDigit_digitalSeqPoint, dyadicAddVec_apply, realDigit_dyadicAdd hN hS,
    realDigit_digitalNetPoint, realDigit_digitalSeqPoint]
  set P := dyadicPrefix N m
  set M := max (max (QMC.digitLen 2 (P + a)) (QMC.digitLen 2 P)) m
  have hsum_eq (n : ℕ) (hM : QMC.digitLen 2 n ≤ M) :
      ∑ c ∈ Finset.range (QMC.digitLen 2 n), C.entry j r c * (QMC.digit 2 n c : ZMod 2) =
      ∑ c ∈ Finset.range M, C.entry j r c * (QMC.digit 2 n c : ZMod 2) := by
    refine Finset.sum_subset (Finset.range_mono hM) fun c _ hc ↦ ?_
    rw [Finset.mem_range, not_lt] at hc
    rw [QMC.digit_eq_zero_of_ge_digitLen (by norm_num) hc]; simp
  rw [hsum_eq (P + a) ((le_max_left _ _).trans (le_max_left _ _)),
    hsum_eq P ((le_max_right _ _).trans (le_max_left _ _))]
  have hsplit : ∑ c ∈ Finset.range M, C.entry j r c * (QMC.digit 2 (P + a) c : ZMod 2) =
      (∑ c ∈ Finset.range m, C.entry j r c * (QMC.digit 2 a c : ZMod 2)) +
      (∑ c ∈ Finset.range M, C.entry j r c * (QMC.digit 2 P c : ZMod 2)) := by
    have hmM : m ≤ M := le_max_right _ _
    have h1 : ∑ c ∈ Finset.range M, C.entry j r c * (QMC.digit 2 (P + a) c : ZMod 2) =
        (∑ c ∈ (Finset.range M).filter (fun c ↦ c < m),
          C.entry j r c * (QMC.digit 2 (P + a) c : ZMod 2)) +
        (∑ c ∈ (Finset.range M).filter (fun c ↦ ¬ c < m),
          C.entry j r c * (QMC.digit 2 (P + a) c : ZMod 2)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [h1]
    congr 1
    · have hf : (Finset.range M).filter (fun c ↦ c < m) = Finset.range m := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [digit_dyadicPrefix_add ha, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hc) h]
    · have hPzero (c : ℕ) (hc : c < m) : QMC.digit 2 P c = 0 := by
        obtain ⟨q, hq⟩ := two_pow_dvd_dyadicPrefix N m
        have hcomm : P = q * 2 ^ m := by simpa [P, mul_comm] using hq
        rw [hcomm, QMC.digit_mul_pow (by norm_num : 0 < 2),
          ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      have hPsplit : ∑ c ∈ Finset.range M, C.entry j r c * (QMC.digit 2 P c : ZMod 2) =
          ∑ c ∈ (Finset.range M).filter (fun c ↦ ¬ c < m),
            C.entry j r c * (QMC.digit 2 P c : ZMod 2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_
        simp only [Finset.mem_filter, hc, true_and, not_not] at hnot
        simp [hPzero c hnot]
      rw [hPsplit]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hnot : ¬ c < m := (Finset.mem_filter.mp hc).2
      rw [digit_dyadicPrefix_add ha, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  rw [hsplit]
  set u : ZMod 2 := ∑ c ∈ Finset.range m, C.entry j r c * (QMC.digit 2 a c : ZMod 2)
  set v : ZMod 2 := ∑ c ∈ Finset.range M, C.entry j r c * (QMC.digit 2 P c : ZMod 2)
  have hu_eq : (if hr : r < α * m then
      ((C.truncNet (α * m) m j *ᵥ fun c : Fin m ↦ (QMC.digit 2 a c.1 : ZMod 2)) ⟨r, hr⟩).val
      else 0) = u.val := by
    by_cases hr : r < α * m
    · simp only [hr, ↓reduceDIte]
      congr 1
      rw [Matrix.mulVec, dotProduct]
      dsimp only [u]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun c _ ↦ by simp
    · simp only [hr, ↓reduceDIte]
      have hu0 : u = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hcm : c < m := Finset.mem_range.mp hc
        have hle : α * (c + 1) ≤ r := by
          have : α * (c + 1) ≤ α * m := Nat.mul_le_mul_left α (by omega)
          omega
        simp [hzero j r c hle]
      rw [hu0, ZMod.val_zero]
  rw [hu_eq, ZMod.val_add]

/-- Block Walsh character sum for a $2^m$-block of an upper-triangular digital sequence. -/
theorem sum_walsh2Multi_dyadicBlock {d α : ℕ} {C : DigitalSeqMatrix d}
    (hzero : ∀ (j : Fin d) (k l : ℕ), α * (l + 1) ≤ k → C.entry j k l = 0)
    (N m : ℕ) (k : Fin d → ℕ) :
    ∑ a ∈ Finset.range (2 ^ m), walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m + a)) =
      if inDualNet (C.truncNet (α * m) m) k then
        (2 : ℝ) ^ m * walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m))
      else 0 := by
  have hshift (a : ℕ) (ha : a < 2 ^ m) :
      walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m + a)) =
        walsh2Multi k (digitalNetPoint (C.truncNet (α * m) m) a) *
          walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m)) := by
    rw [digitalSeqPoint_dyadicPrefix_add hzero ha]
    exact walsh2Multi_dyadicAdd k (digitalNetPoint_isDyadicRational _ a)
      (digitalSeqPoint_isDyadicRational C _)
  have hcongr : ∑ a ∈ Finset.range (2 ^ m),
      walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m + a)) =
      (∑ a ∈ Finset.range (2 ^ m), walsh2Multi k (digitalNetPoint (C.truncNet (α * m) m) a)) *
        walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ hshift a (Finset.mem_range.mp ha)
  rw [hcongr, ← Fin.sum_univ_eq_sum_range, sum_walsh2Multi_digitalNetPoint]
  by_cases hk : inDualNet (C.truncNet (α * m) m) k <;> simp [hk]

/-- Coupled dual-net upper bound on the squared periodic $L_2$-discrepancy of an order-$\alpha$
($\alpha \ge 5$) upper-triangular digital sequence, carrying the sharp factor $2^d / 3^d$. -/
theorem seqPeriodicL2Discrepancy_sq_le_dualPairSum {d α t : ℕ} {C : DigitalSeqMatrix d}
    (hd : 1 ≤ d) (hα : 5 ≤ α) (hC : IsOrderAlphaDigitalSeq α t C)
    (hzero : ∀ (j : Fin d) (k l : ℕ), α * (l + 1) ≤ k → C.entry j k l = 0) (N : ℕ) :
    (seqPeriodicL2Discrepancy (digitalSeqPoint C) N) ^ 2 ≤
      ((2 : ℝ) ^ d / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) *
        ∑ m₁ ∈ QMC.nonzeroDigitPositions 2 N, ∑ m₂ ∈ QMC.nonzeroDigitPositions 2 N,
          (2 : ℝ) ^ (m₁ + m₂) *
            ∑' p : dualPairSet C α m₁ m₂,
              (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) := by
  classical
  let P : Fin N → Fin d → ℝ := fun n ↦ digitalSeqPoint C n.1
  have hP : ∀ n, P n ∈ unitCube d :=
    fun n ↦ digitalSeqPoint_mem_unitCube C n.1
  rw [seqPeriodicL2Discrepancy_def]
  change (periodicL2Discrepancy P) ^ 2 ≤ _
  rw [periodicL2Discrepancy_sq_eq_tsum_walsh2 hP]
  let B := QMC.nonzeroDigitPositions 2 N
  have hsum_k (k : Fin d → ℕ) :
      ∑ n : Fin N, walsh2Multi k (P n) =
        ∑ m ∈ B, if inDualNet (C.truncNet (α * m) m) k then
          (2 : ℝ) ^ m * walsh2Multi k (digitalSeqPoint C (dyadicPrefix N m)) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ walsh2Multi k (digitalSeqPoint C n)),
      sum_range_eq_dyadic_blocks]
    exact Finset.sum_congr rfl fun m _ ↦ sum_walsh2Multi_dyadicBlock hzero N m k
  have hterm_le (q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0}) :
      rhoMulti q.1.1 q.1.2 * (∑ n : Fin N, walsh2Multi q.1.1 (P n)) *
          (∑ n : Fin N, walsh2Multi q.1.2 (P n)) ≤
        (2 : ℝ) ^ d * ∑ m₁ ∈ B, ∑ m₂ ∈ B,
          (2 : ℝ) ^ (m₁ + m₂) *
            if q.1 ∈ dualPairSet C α m₁ m₂ then
              (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2)
            else 0 := by
    by_cases hrho : rhoMulti q.1.1 q.1.2 = 0
    · rw [hrho, zero_mul, zero_mul]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m₁ _ ↦
        Finset.sum_nonneg fun m₂ _ ↦ mul_nonneg (by positivity) (by split_ifs <;> positivity))
    · have hbd_k (k : Fin d → ℕ) (hk : k ≠ 0) :
          |∑ n : Fin N, walsh2Multi k (P n)| ≤
            ∑ m ∈ B, if k ∈ dualNetNz C α m then (2 : ℝ) ^ m else 0 := by
        rw [hsum_k k]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        by_cases hD : inDualNet (C.truncNet (α * m) m) k
        · have hmem : k ∈ dualNetNz C α m := mem_dualNetNz.mpr ⟨hk, hD⟩
          simp [hD, hmem, abs_mul, walsh2Multi_abs_eq_one]
        · have hnot : k ∉ dualNetNz C α m := fun h ↦ hD (mem_dualNetNz.mp h).2
          simp [hD, hnot]
      have hrho_bd : |rhoMulti q.1.1 q.1.2| ≤
          (2 : ℝ) ^ d / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2) := by
        have h := abs_rhoMulti_le q.1.1 q.1.2
        rwa [Finset.sum_add_distrib, ← muWeight_def, ← muWeight_def] at h
      calc rhoMulti q.1.1 q.1.2 * (∑ n : Fin N, walsh2Multi q.1.1 (P n)) *
              (∑ n : Fin N, walsh2Multi q.1.2 (P n))
          ≤ |rhoMulti q.1.1 q.1.2 * (∑ n : Fin N, walsh2Multi q.1.1 (P n)) *
              (∑ n : Fin N, walsh2Multi q.1.2 (P n))| := le_abs_self _
        _ = |rhoMulti q.1.1 q.1.2| * |∑ n : Fin N, walsh2Multi q.1.1 (P n)| *
              |∑ n : Fin N, walsh2Multi q.1.2 (P n)| := by rw [abs_mul, abs_mul]
        _ ≤ ((2 : ℝ) ^ d / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2)) *
              (∑ m₁ ∈ B, if q.1.1 ∈ dualNetNz C α m₁ then (2 : ℝ) ^ m₁ else 0) *
              (∑ m₂ ∈ B, if q.1.2 ∈ dualNetNz C α m₂ then (2 : ℝ) ^ m₂ else 0) := by
            gcongr
            · exact hbd_k q.1.1 q.2.1
            · exact hbd_k q.1.2 q.2.2
        _ = (2 : ℝ) ^ d * ∑ m₁ ∈ B, ∑ m₂ ∈ B,
              (2 : ℝ) ^ (m₁ + m₂) *
                if q.1 ∈ dualPairSet C α m₁ m₂ then
                  (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2)
                else 0 := by
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            by_cases h1 : q.1.1 ∈ dualNetNz C α m₁ <;> by_cases h2 : q.1.2 ∈ dualNetNz C α m₂
            · have hp : q.1 ∈ dualPairSet C α m₁ m₂ := mem_dualPairSet.mpr ⟨h1, h2, hrho⟩
              simp only [h1, h2, hp, ↓reduceIte, pow_add]; ring
            · have hp : q.1 ∉ dualPairSet C α m₁ m₂ := fun h ↦ h2 (mem_dualPairSet.mp h).2.1
              simp [h1, h2, hp]
            · have hp : q.1 ∉ dualPairSet C α m₁ m₂ := fun h ↦ h1 (mem_dualPairSet.mp h).1
              simp [h1, h2, hp]
            · have hp : q.1 ∉ dualPairSet C α m₁ m₂ := fun h ↦ h1 (mem_dualPairSet.mp h).1
              simp [h1, h2, hp]
  obtain ⟨_, _, hpair_all⟩ := exists_dualPairSum_const hd t
  have hpair_summ (m₁ m₂ : ℕ) :
      Summable (fun p : dualPairSet C α m₁ m₂ ↦
        (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2)) := by
    rcases le_total m₂ m₁ with hle | hle
    · exact (hpair_all hα hC hle).1
    · let sw : dualPairSet C α m₁ m₂ ≃ dualPairSet C α m₂ m₁ :=
        ⟨fun p ↦ ⟨p.1.swap, by
            obtain ⟨h1, h2, hr⟩ := mem_dualPairSet.mp p.2
            exact mem_dualPairSet.mpr ⟨h2, h1, by rw [rhoMulti_symm]; exact hr⟩⟩,
         fun p ↦ ⟨p.1.swap, by
            obtain ⟨h1, h2, hr⟩ := mem_dualPairSet.mp p.2
            exact mem_dualPairSet.mpr ⟨h2, h1, by rw [rhoMulti_symm]; exact hr⟩⟩,
         fun p ↦ Subtype.ext (Prod.swap_swap p.1),
         fun p ↦ Subtype.ext (Prod.swap_swap p.1)⟩
      exact (sw.summable_iff.mpr (hpair_all hα hC hle).1).congr fun p ↦ by
        simp [sw, add_comm]
  have hsub_summ (m₁ m₂ : ℕ) :
      Summable (fun q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0} ↦
        (2 : ℝ) ^ (m₁ + m₂) *
          if q.1 ∈ dualPairSet C α m₁ m₂ then
            (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2)
          else 0) := by
    refine Summable.mul_left _ ?_
    have hind := (summable_subtype_iff_indicator (s := dualPairSet C α m₁ m₂)
      (f := fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
        (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1 + muWeight p.2))).mp (hpair_summ m₁ m₂)
    exact (hind.subtype _).congr fun q ↦ by
      by_cases hq : q.1 ∈ dualPairSet C α m₁ m₂ <;> simp [Set.indicator, hq]
  have hrhs_summ :
      Summable (fun q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0} ↦
        (2 : ℝ) ^ d * ∑ m₁ ∈ B, ∑ m₂ ∈ B, (2 : ℝ) ^ (m₁ + m₂) *
          if q.1 ∈ dualPairSet C α m₁ m₂ then
            (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2)
          else 0) :=
    (summable_sum fun m₁ _ ↦ summable_sum fun m₂ _ ↦ hsub_summ m₁ m₂).mul_left _
  have htsum_le := (summable_rhoMulti_mul_walsh2_sums P).tsum_le_tsum hterm_le hrhs_summ
  have htsum_eq (m₁ m₂ : ℕ) :
      ∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0},
        (if q.1 ∈ dualPairSet C α m₁ m₂ then
          (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2) else 0) =
      ∑' p : dualPairSet C α m₁ m₂,
        (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) := by
    let S₁ : Set ((Fin d → ℕ) × (Fin d → ℕ)) := {q | q.1 ≠ 0 ∧ q.2 ≠ 0}
    let S₂ : Set ((Fin d → ℕ) × (Fin d → ℕ)) := dualPairSet C α m₁ m₂
    let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun q ↦
      (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1 + muWeight q.2)
    have hsub : S₂ ⊆ S₁ := fun q hq ↦ by
      obtain ⟨h1, h2, _⟩ := mem_dualPairSet.mp hq
      exact ⟨(mem_dualNetNz.mp h1).1, (mem_dualNetNz.mp h2).1⟩
    have hcongr : ∑' q : S₁, (if q.1 ∈ S₂ then g q.1 else 0) =
        ∑' q : (Fin d → ℕ) × (Fin d → ℕ), S₂.indicator g q := by
      rw [tsum_subtype S₁ (fun q ↦ if q ∈ S₂ then g q else 0)]
      refine tsum_congr fun q ↦ ?_
      by_cases h2 : q ∈ S₂
      · simp [Set.indicator_of_mem (hsub h2), h2]
      · simp [Set.indicator, h2]
    change ∑' q : S₁, (if q.1 ∈ S₂ then g q.1 else 0) = ∑' p : S₂, g p.1
    rw [hcongr, ← tsum_subtype S₂ g]
  have hrhs_eval :
      ∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0},
        ((2 : ℝ) ^ d * ∑ m₁ ∈ B, ∑ m₂ ∈ B, (2 : ℝ) ^ (m₁ + m₂) *
          if q.1 ∈ dualPairSet C α m₁ m₂ then
            (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2)
          else 0) =
      (2 : ℝ) ^ d * ∑ m₁ ∈ B, ∑ m₂ ∈ B, (2 : ℝ) ^ (m₁ + m₂) *
        ∑' p : dualPairSet C α m₁ m₂,
          (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun m₁ _ ↦ summable_sum fun m₂ _ ↦ hsub_summ m₁ m₂)]
    congr 1
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun m₂ _ ↦ hsub_summ m₁ m₂)]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [tsum_mul_left, htsum_eq m₁ m₂]
  rw [hrhs_eval] at htsum_le
  calc (1 / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) *
        ∑' p : {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ 0 ∧ p.2 ≠ 0},
          rhoMulti p.1.1 p.1.2 * (∑ n : Fin N, walsh2Multi p.1.1 (P n)) *
            (∑ q : Fin N, walsh2Multi p.1.2 (P q))
      ≤ (1 / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) *
        ((2 : ℝ) ^ d * ∑ m₁ ∈ B, ∑ m₂ ∈ B, (2 : ℝ) ^ (m₁ + m₂) *
          ∑' p : dualPairSet C α m₁ m₂,
            (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2)) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = ((2 : ℝ) ^ d / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) *
        ∑ m₁ ∈ B, ∑ m₂ ∈ B, (2 : ℝ) ^ (m₁ + m₂) *
          ∑' p : dualPairSet C α m₁ m₂,
            (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) := by ring

end Papers.arxiv_2212_05747
