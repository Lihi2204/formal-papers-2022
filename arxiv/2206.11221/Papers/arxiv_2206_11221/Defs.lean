module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhen Xu, Shihao Zhang, Lvzhou Li,
   "Quantum algorithm for learning secret strings and its experimental demonstration",
   arXiv:2206.11221, https://arxiv.org/abs/2206.11221, DOI:
   https://doi.org/10.1016/j.physa.2022.128372. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise

/-!
# Core Definitions for Learning Secret Strings with an LCP Oracle

This module defines the longest common prefix (LCP) length, the LCP comparison oracle `f_s`,
classical decision-tree learning predicates and external path length, and big-endian binary
register encodings for the secret-string learning problem of Xu, Zhang, and Li
(`arXiv:2206.11221`, Section 2.1, Equations `\eqref{fsqx}` and `\eqref{Ksx}`).

## Main definitions

* `Papers.arxiv_2206_11221.lcp`: length of the longest common prefix of two `n`-bit strings
  (Eq. `\eqref{Ksx}`).
* `Papers.arxiv_2206_11221.lcpOracle`: the Boolean query oracle `f_s(x, q)` indicating whether
  `lcp s x > q` (Eq. `\eqref{fsqx}`).
* `Papers.arxiv_2206_11221.lcpOracleNat`: natural-number extension of `lcpOracle` to `q : ℕ`.
* `Papers.arxiv_2206_11221.LearnsSecret`: predicate that a classical decision tree identifies
  every `n`-bit secret string `s`.
* `Papers.arxiv_2206_11221.avgQueries`: average-case query count over all `2^n` secrets.
* `Papers.arxiv_2206_11221.externalPathLength`: external path length (sum of leaf depths) of a
  binary decision tree.
* `Papers.arxiv_2206_11221.bitEncode` / `Papers.arxiv_2206_11221.bitDecode`: big-endian
  `t`-bit register encoding and decoding of query thresholds `q < 2^t`.
-/

public section

namespace Papers.arxiv_2206_11221

open Cslib

/-! ### Longest common prefix and query oracle (Section 2.1) -/

/-- The length of the longest common prefix of two `n`-bit strings `s` and `x`, defined directly
by Eq. `\eqref{Ksx}` as `max { i ∈ {0, ..., n} | ∀ j < i, x j = s j }`. -/
def lcp {n : ℕ} (s x : BitString n) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i ↦ ∀ j : Fin n, j.val < i → x j = s j)).sup id

/-- The longest common prefix length never exceeds the string length `n`. -/
theorem lcp_le {n : ℕ} (s x : BitString n) : lcp s x ≤ n := by
  unfold lcp
  refine Finset.sup_le fun i hi ↦ ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

/-- Every index strictly below `lcp s x` agrees between `x` and `s`. -/
theorem eq_of_lt_lcp {n : ℕ} {s x : BitString n} {j : Fin n} (hj : j.val < lcp s x) :
    x j = s j := by
  unfold lcp at hj
  have hne : ((Finset.range (n + 1)).filter
      (fun i ↦ ∀ k : Fin n, k.val < i → x k = s k)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun _ hk ↦ by omega⟩⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hsup] at hj
  exact (Finset.mem_filter.mp hm).2 j hj

/-- Characterization of `k ≤ lcp s x`: `k ≤ n` and the first `k` bits of `x` and `s` coincide. -/
theorem le_lcp_iff {n : ℕ} (s x : BitString n) (k : ℕ) :
    k ≤ lcp s x ↔ k ≤ n ∧ ∀ j : Fin n, j.val < k → x j = s j := by
  constructor
  · intro hk
    exact ⟨hk.trans (lcp_le s x), fun j hj ↦ eq_of_lt_lcp (hj.trans_le hk)⟩
  · rintro ⟨hkn, hagree⟩
    unfold lcp
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hagree⟩)

/-- Characterization of `k < lcp s x`: `k < n` and all indices `j ≤ k` agree. -/
theorem lt_lcp_iff {n : ℕ} (s x : BitString n) (k : ℕ) :
    k < lcp s x ↔ k < n ∧ ∀ j : Fin n, j.val ≤ k → x j = s j := by
  rw [Nat.lt_iff_add_one_le, le_lcp_iff]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨by omega, fun j hj ↦ h j (by omega)⟩
  · rintro ⟨hk, h⟩
    exact ⟨by omega, fun j hj ↦ h j (by omega)⟩

/-- The longest common prefix of a string with itself has length `n`. -/
@[simp] theorem lcp_self {n : ℕ} (s : BitString n) : lcp s s = n :=
  le_antisymm (lcp_le s s) ((le_lcp_iff s s n).mpr ⟨le_rfl, fun _ _ ↦ rfl⟩)

/-- Symmetry of the longest common prefix length. -/
theorem lcp_symm {n : ℕ} (s x : BitString n) : lcp s x = lcp x s := by
  apply le_antisymm
  · rw [le_lcp_iff]
    exact ⟨lcp_le s x, fun j hj ↦ (eq_of_lt_lcp hj).symm⟩
  · rw [le_lcp_iff]
    exact ⟨lcp_le x s, fun j hj ↦ (eq_of_lt_lcp hj).symm⟩

/-- Two `n`-bit strings have `lcp s x = n` if and only if they are equal. -/
theorem lcp_eq_length_iff {n : ℕ} (s x : BitString n) : lcp s x = n ↔ s = x := by
  constructor
  · intro h
    funext j
    have hj : j.val < lcp s x := by rw [h]; exact j.isLt
    exact (eq_of_lt_lcp hj).symm
  · rintro rfl
    exact lcp_self s

/-- If `x` and `s` agree on all indices `< k` and differ at index `k < n`, then `lcp s x = k`. -/
theorem lcp_eq_of_first_diff {n : ℕ} {s x : BitString n} {k : ℕ} (hk : k < n)
    (hpre : ∀ j : Fin n, j.val < k → x j = s j) (hdiff : x ⟨k, hk⟩ ≠ s ⟨k, hk⟩) :
    lcp s x = k := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact hdiff (eq_of_lt_lcp hlt)
  · exact (le_lcp_iff s x k).mpr ⟨hk.le, hpre⟩

/-- The LCP comparison oracle `f_s(x, q)` of Eq. `\eqref{fsqx}` on `{0, 1}^n × {0, ..., n - 1}`,
returning `true` (bit `1`) if `lcp s x > q` and `false` (bit `0`) if `lcp s x ≤ q`. -/
def lcpOracle {n : ℕ} (s : BitString n) (query : BitString n × Fin n) : Bool :=
  decide (query.2.val < lcp s query.1)

/-- The oracle `lcpOracle s (x, q)` returns `true` iff `q < lcp s x`. -/
theorem lcpOracle_eq_true_iff {n : ℕ} (s x : BitString n) (q : Fin n) :
    lcpOracle s (x, q) = true ↔ q.val < lcp s x := by
  unfold lcpOracle
  simp only [decide_eq_true_eq]

/-- The oracle `lcpOracle s (x, q)` returns `false` iff `lcp s x ≤ q`. -/
theorem lcpOracle_eq_false_iff {n : ℕ} (s x : BitString n) (q : Fin n) :
    lcpOracle s (x, q) = false ↔ lcp s x ≤ q.val := by
  unfold lcpOracle
  simp only [decide_eq_false_iff_not, not_lt]

/-- Explicit prefix characterization of `lcpOracle s (x, q) = true`. -/
theorem lcpOracle_eq_true_iff_forall {n : ℕ} (s x : BitString n) (q : Fin n) :
    lcpOracle s (x, q) = true ↔ ∀ j : Fin n, j.val ≤ q.val → x j = s j := by
  rw [lcpOracle_eq_true_iff, lt_lcp_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨q.isLt, h⟩⟩

/-- Querying the secret string itself always returns `true`. -/
@[simp] theorem lcpOracle_self {n : ℕ} (s : BitString n) (q : Fin n) :
    lcpOracle s (s, q) = true := by
  rw [lcpOracle_eq_true_iff, lcp_self]
  exact q.isLt

/-- Extension of `lcpOracle` to arbitrary natural thresholds `q : ℕ`, matching `lcpOracle` on
`q < n` and returning `false` whenever `n ≤ q`. -/
def lcpOracleNat {n : ℕ} (s x : BitString n) (q : ℕ) : Bool :=
  decide (q < lcp s x)

/-- On in-range thresholds `q : Fin n`, `lcpOracleNat` coincides with `lcpOracle`. -/
@[simp] theorem lcpOracleNat_fin {n : ℕ} (s x : BitString n) (q : Fin n) :
    lcpOracleNat s x q.val = lcpOracle s (x, q) := by
  rfl

/-- `lcpOracleNat s x q` returns `true` iff `q < lcp s x`. -/
theorem lcpOracleNat_eq_true_iff {n : ℕ} (s x : BitString n) (q : ℕ) :
    lcpOracleNat s x q = true ↔ q < lcp s x := by
  unfold lcpOracleNat
  simp only [decide_eq_true_eq]

/-- `lcpOracleNat s x q` returns `false` iff `lcp s x ≤ q`. -/
theorem lcpOracleNat_eq_false_iff {n : ℕ} (s x : BitString n) (q : ℕ) :
    lcpOracleNat s x q = false ↔ lcp s x ≤ q := by
  unfold lcpOracleNat
  simp only [decide_eq_false_iff_not, not_lt]

/-- For out-of-range thresholds `n ≤ q`, `lcpOracleNat` always returns `false`. -/
theorem lcpOracleNat_of_ge {n : ℕ} (s x : BitString n) {q : ℕ} (hq : n ≤ q) :
    lcpOracleNat s x q = false := by
  rw [lcpOracleNat_eq_false_iff]
  exact (lcp_le s x).trans hq

/-! ### Classical decision-tree learning and external path length (Section 2.2) -/

/-- A classical deterministic query algorithm (binary decision tree over queries
`(x, q) ∈ {0, 1}^n × {0, ..., n - 1}`) learns every `n`-bit secret string `s` when its
evaluation under `lcpOracle s` equals `s` for all `s`. -/
def LearnsSecret {n : ℕ} (t : DecisionTree (BitString n × Fin n) (BitString n)) : Prop :=
  ∀ s : BitString n, t.eval (lcpOracle s) = s

/-- Characterization of `LearnsSecret`. -/
theorem learnsSecret_iff {n : ℕ} {t : DecisionTree (BitString n × Fin n) (BitString n)} :
    LearnsSecret t ↔ ∀ s : BitString n, t.eval (lcpOracle s) = s :=
  Iff.rfl

/-- Extracting the exact evaluation identity from `LearnsSecret`. -/
theorem LearnsSecret.eval_eq {n : ℕ} {t : DecisionTree (BitString n × Fin n) (BitString n)}
    (ht : LearnsSecret t) (s : BitString n) : t.eval (lcpOracle s) = s :=
  ht s

/-- The average-case query complexity of a classical deterministic algorithm over the uniform
distribution on all `2^n` secret strings `s ∈ {0, 1}^n`. -/
noncomputable def avgQueries {n : ℕ}
    (t : DecisionTree (BitString n × Fin n) (BitString n)) : ℝ :=
  (∑ s : BitString n, (t.cost (lcpOracle s) : ℝ)) / (2 ^ n : ℝ)

/-- Multiplying `avgQueries t` by `2^n` recovers the total query count summed over all secrets. -/
theorem avgQueries_mul_two_pow {n : ℕ}
    (t : DecisionTree (BitString n × Fin n) (BitString n)) :
    avgQueries t * (2 : ℝ) ^ n = ∑ s : BitString n, (t.cost (lcpOracle s) : ℝ) := by
  unfold avgQueries
  have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact div_mul_cancel₀ _ hne

/-- A constant per-secret query count `c` yields average query complexity `c`. -/
theorem avgQueries_eq_of_const {n : ℕ}
    {t : DecisionTree (BitString n × Fin n) (BitString n)} {c : ℕ}
    (hc : ∀ s : BitString n, t.cost (lcpOracle s) = c) :
    avgQueries t = (c : ℝ) := by
  have hmul := avgQueries_mul_two_pow t
  have hcard : Fintype.card (BitString n) = 2 ^ n := BitString.card
  have hsum : ∑ s : BitString n, (t.cost (lcpOracle s) : ℝ) = (c : ℝ) * (2 : ℝ) ^ n := by
    simp only [hc, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_comm]
  have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_right_cancel₀ hne (hmul.trans hsum)

/-- Lower bound characterization for `avgQueries`: `r ≤ avgQueries t` iff
`r * 2^n ≤ ∑ s, t.cost (lcpOracle s)`. -/
theorem le_avgQueries_iff {n : ℕ}
    {t : DecisionTree (BitString n × Fin n) (BitString n)} {r : ℝ} :
    r ≤ avgQueries t ↔ r * (2 : ℝ) ^ n ≤ ∑ s : BitString n, (t.cost (lcpOracle s) : ℝ) := by
  unfold avgQueries
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  exact le_div_iff₀ hpos

/-- The external path length (EPL) of a binary decision tree, i.e. the sum of the root-to-leaf
path lengths over all its leaves (Knuth, *TAOCP* Vol. 3, pp. 192–193). -/
def externalPathLength {ι β : Type*} : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => externalPathLength t₀ + externalPathLength t₁ + t₀.leafCount + t₁.leafCount

/-- A single leaf has external path length `0`. -/
@[simp] theorem externalPathLength_leaf {ι β : Type*} (b : β) :
    externalPathLength (DecisionTree.leaf b : DecisionTree ι β) = 0 := by
  rfl

/-- Recurrence for the external path length of an internal node. -/
@[simp] theorem externalPathLength_node {ι β : Type*} (i : ι) (t₀ t₁ : DecisionTree ι β) :
    externalPathLength (DecisionTree.node i t₀ t₁) =
      externalPathLength t₀ + externalPathLength t₁ + t₀.leafCount + t₁.leafCount := by
  rfl

/-- The average root-to-leaf path length over all leaves of a binary decision tree. -/
noncomputable def avgLeafDepth {ι β : Type*} (t : DecisionTree ι β) : ℝ :=
  (externalPathLength t : ℝ) / (t.leafCount : ℝ)

/-- Lower bound characterization for `avgLeafDepth`. -/
theorem le_avgLeafDepth_iff {ι β : Type*} (t : DecisionTree ι β) {r : ℝ} :
    r ≤ avgLeafDepth t ↔ r * (t.leafCount : ℝ) ≤ (externalPathLength t : ℝ) := by
  unfold avgLeafDepth
  have hpos : (0 : ℝ) < (t.leafCount : ℝ) := Nat.cast_pos.mpr t.leafCount_pos
  exact le_div_iff₀ hpos

/-! ### Big-endian binary register encoding for the `q` register -/

/-- Big-endian `t`-bit binary encoding of a natural number `q`: bit `j` (with `0` most
significant) is `q.testBit (t - 1 - j)`. -/
def bitEncode (t q : ℕ) : BitString t :=
  fun j ↦ q.testBit (t - 1 - j.val)

/-- Bit extraction from `bitEncode`. -/
theorem bitEncode_apply (t q : ℕ) (j : Fin t) :
    bitEncode t q j = q.testBit (t - 1 - j.val) := by
  rfl

/-- Big-endian integer value of a `t`-bit string `u`, reusing `Cslib.BitString.binaryValue`. -/
def bitDecode {t : ℕ} (u : BitString t) : ℕ :=
  Cslib.BitString.binaryValue (List.ofFn u)

/-- Encoding `0` yields the all-zero `t`-bit string `0^t`. -/
@[simp] theorem bitEncode_zero (t : ℕ) : bitEncode t 0 = fun _ ↦ false := by
  funext j
  simp [bitEncode]

/-- Decoding a `t`-bit string always yields a value strictly below `2^t`. -/
theorem bitDecode_lt {t : ℕ} (u : BitString t) : bitDecode u < 2 ^ t := by
  unfold bitDecode
  simpa only [List.length_ofFn] using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn u)

/-- Decoding the all-zero `t`-bit string yields `0`. -/
@[simp] theorem bitDecode_false (t : ℕ) : bitDecode (fun _ : Fin t ↦ false) = 0 := by
  unfold bitDecode
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, Cslib.BitString.binaryValue_snoc]
    simpa only [Bool.toNat_false, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using ih

/-- Decoding the big-endian `t`-bit encoding of `q < 2^t` recovers `q`. -/
theorem bitDecode_bitEncode {t q : ℕ} (hq : q < 2 ^ t) : bitDecode (bitEncode t q) = q := by
  induction t generalizing q with
  | zero =>
    have hq0 : q = 0 := by simpa using hq
    subst hq0
    rfl
  | succ k ih =>
    unfold bitDecode
    have hlist : List.ofFn (bitEncode (k + 1) q) =
        List.ofFn (bitEncode k (q / 2)) ++ [q.testBit 0] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      congr 1
      · apply List.ofFn_inj.mpr
        funext j
        change q.testBit (k + 1 - 1 - j.val) = (q / 2).testBit (k - 1 - j.val)
        have hsub : k + 1 - 1 - j.val = (k - 1 - j.val) + 1 := by omega
        rw [hsub, Nat.testBit_div_two]
      · simp [bitEncode]
    rw [hlist, Cslib.BitString.binaryValue_snoc]
    have hq2 : q / 2 < 2 ^ k := by
      rw [Nat.pow_succ'] at hq
      omega
    have hrec : Cslib.BitString.binaryValue (List.ofFn (bitEncode k (q / 2))) = q / 2 := ih hq2
    rw [hrec, Nat.testBit_zero]
    have hmod : (decide (q % 2 = 1)).toNat = q % 2 := by
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
    rw [hmod]
    omega

/-- Re-encoding a decoded `t`-bit string recovers the original bit string. -/
@[simp] theorem bitEncode_bitDecode {t : ℕ} (u : BitString t) :
    bitEncode t (bitDecode u) = u := by
  have hlen : (List.ofFn (bitEncode t (bitDecode u))).length = (List.ofFn u).length := by
    simp
  have hval : Cslib.BitString.binaryValue (List.ofFn (bitEncode t (bitDecode u))) =
      Cslib.BitString.binaryValue (List.ofFn u) :=
    bitDecode_bitEncode (bitDecode_lt u)
  exact List.ofFn_inj.mp (Cslib.BitString.binaryValue_injective_of_length_eq hlen hval)

/-- `bitEncode t` is injective on `{0, ..., 2^t - 1}`. -/
theorem bitEncode_inj {t q₁ q₂ : ℕ} (hq₁ : q₁ < 2 ^ t) (hq₂ : q₂ < 2 ^ t)
    (h : bitEncode t q₁ = bitEncode t q₂) : q₁ = q₂ := by
  have := congrArg bitDecode h
  rwa [bitDecode_bitEncode hq₁, bitDecode_bitEncode hq₂] at this

end Papers.arxiv_2206_11221
