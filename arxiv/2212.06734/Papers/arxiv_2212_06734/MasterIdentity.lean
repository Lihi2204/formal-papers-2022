module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić and Luka Podrug, "Identities for full-history Horadam sequences", arXiv:2212.06734
(2022-12-13 preprint), https://arxiv.org/abs/2212.06734. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.ColoredTiling.Basic
public import PaperLib.Combinatorics.Enumerative.ColoredTiling.Breakable
public import Papers.arxiv_2212_06734.MNacci

/-!
# Full-History Horadam Sequences and the Breakable-Tiling Master Identity

Formalization of Section 1 (the full-history colored tiling sequence `S_n` under tile-length
indexing) and Section 3 (breakability at position `n` and `Theorem \ref{generalizedtheorem}`,
identity `\label{generalizedformula}`) of Tomislav Došlić and Luka Podrug, *Identities for
full-history Horadam sequences* (`main.tex`), bridging directly to
`PaperLib.Combinatorics.ColoredTiling`.

## Main declarations

- **Full-history sequence and active tile lengths (Section 1)**:
  - `Papers.arxiv_2212_06734.fullHistorySeq`, `Papers.arxiv_2212_06734.fullHistorySeq_def`,
    `Papers.arxiv_2212_06734.fullHistorySeq_zero`,
    `Papers.arxiv_2212_06734.fullHistorySeq_of_neg`,
    `Papers.arxiv_2212_06734.fullHistorySeq_ofNat`,
    `Papers.arxiv_2212_06734.fullHistorySeq_eq_sum_Icc`,
    `Papers.arxiv_2212_06734.fullHistorySeq_eq_sum_range`,
    `Papers.arxiv_2212_06734.fullHistorySeq_eq_sum_Icc_of_le`,
    `Papers.arxiv_2212_06734.eq_fullHistorySeq_of_recurrence`,
    `Papers.arxiv_2212_06734.eq_fullHistorySeq_of_recurrence_bounded`,
    `Papers.arxiv_2212_06734.fullHistorySeq_const`,
    `Papers.arxiv_2212_06734.fullHistorySeq_mNacci`,
    `Papers.arxiv_2212_06734.fullHistorySeq_eq_boundedColorWeights`: integer-indexed colored
    tiling sequence `S_n`, boundary conditions, full-history tile-length recurrence
    `S_n = ∑ k ∈ Finset.Icc 1 n, a k * S_{n - k}`, bounded-order restriction, uniqueness, and
    specializations.
  - `Papers.arxiv_2212_06734.activeTileLengths`,
    `Papers.arxiv_2212_06734.activeTileLengths_def`,
    `Papers.arxiv_2212_06734.mem_activeTileLengths`,
    `Papers.arxiv_2212_06734.instDecidablePredMemActiveTileLengths`,
    `Papers.arxiv_2212_06734.filter_Icc_mem_activeTileLengths_ne_one`: active tile-length set
    `{i : ℕ | 1 ≤ i ∧ 0 < a i}`, computable decidability, and finite filter characterization.
- **Breakability counts and master identity (Section 3)**:
  - `Papers.arxiv_2212_06734.card_filter_isBreakableAt_coloredBoardTilings`,
    `Papers.arxiv_2212_06734.card_filter_not_isBreakableAt_coloredBoardTilings`: breakable and
    straddling cardinality formulas for `Finpartition.coloredBoardTilings a (n + k)` at `n`.
  - `Papers.arxiv_2212_06734.support_master_convolution_subset`,
    `Papers.arxiv_2212_06734.hasSum_master_convolution`: finite support and unconditional `HasSum`
    identification for the straddling convolution over `activeTileLengths a \ {1}`.
  - `Papers.arxiv_2212_06734.master_identity_tsum`,
    `Papers.arxiv_2212_06734.master_identity_finite`,
    `Papers.arxiv_2212_06734.master_identity_activeTileLengths`,
    `Papers.arxiv_2212_06734.master_identity_finite_of_le`: `tsum`, finite-sum,
    active-tile-length, and bounded-range forms of `\label{generalizedformula}`.
  - `Papers.arxiv_2212_06734.master_identity_tsum_of_recurrence`,
    `Papers.arxiv_2212_06734.master_identity_finite_of_recurrence`,
    `Papers.arxiv_2212_06734.master_identity_of_recurrence`,
    `Papers.arxiv_2212_06734.master_identity_of_bounded_recurrence`: master identities for
    arbitrary solutions `S : ℤ → ℕ` to full-history and bounded-order recurrences.
  - `Papers.arxiv_2212_06734.master_identity_nontrivial_weights_check`,
    `Papers.arxiv_2212_06734.figure3_breakable_example`: concrete non-vacuous Pell check and
    Figure 3 breakability example on `[7]` tiled by `[2, 3, 2]`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 181–216`, Eqs. `\label{recursion S_n}`):
  `fullHistorySeq`, `fullHistorySeq_zero`, `fullHistorySeq_of_neg`, `fullHistorySeq_eq_sum_Icc`,
  `fullHistorySeq_eq_sum_range`, `fullHistorySeq_eq_sum_Icc_of_le`,
  `eq_fullHistorySeq_of_recurrence`, `eq_fullHistorySeq_of_recurrence_bounded`,
  `fullHistorySeq_const`, `fullHistorySeq_mNacci`, `fullHistorySeq_eq_boundedColorWeights`,
  `activeTileLengths`, `filter_Icc_mem_activeTileLengths_ne_one`.
- Section 3 (`lines 365–455`, `Theorem \ref{generalizedtheorem}`, Eq. `\label{generalizedformula}`):
  `card_filter_isBreakableAt_coloredBoardTilings`,
  `card_filter_not_isBreakableAt_coloredBoardTilings`, `support_master_convolution_subset`,
  `hasSum_master_convolution`, `master_identity_tsum`, `master_identity_finite`,
  `master_identity_finite_of_le`, `master_identity_tsum_of_recurrence`,
  `master_identity_finite_of_recurrence`, `master_identity_of_recurrence`,
  `master_identity_of_bounded_recurrence`, `figure3_breakable_example`.

## Formalization Notes

Statement and indexing discrepancies noted in `main.tex`:
- Line 170 (`\ref{benq}`): writes `A_n = 0` for `n ≤ 0` alongside `A_0 = 1`; the intended
  boundary condition is `n < 0`.
- Lines 183–191: writes `S_n = a_{n-1} S_{n-1} + ⋯ + a_1 S_1 + a_0 S_0`
  (reversing the weight index from tile length `k` to sequence index `n - k` and mentioning
  `a_0 ≠ 0`), whereas lines 194–198, lines 208–216 ("tile of length `k` admits `a_k` colors"),
  and Section 3 (`a_i` for tile length `i`) all require tile-length indexing
  `S_n = ∑_{k=1}^n a_k S_{n-k}` (`fullHistorySeq_eq_sum_Icc`), in which `a 0` is unused.
- Line 195: states `S_n = 2^n` when `a_k = 1` for `1 ≤ k ≤ n`; with `S_0 = 1`, the sequence is
  `S_0 = 1` and `S_n = 2^{n-1}` for `n ≥ 1`.
- Line 372: defines `\mathcal{T} = {i ∈ [n] : a_{n-i} > 0}`, again reversing `a_i` to `a_{n-i}`
  and restricting `i ≤ n` rather than allowing all active tile lengths `{i ≥ 1 | 0 < a i}`
  (bounded by `n + k` when tiling a board of length `n + k`).
- Line 380 and Line 427 (`Theorem \ref{generalizedtheorem}`): breakability is stated only for
  `m ≠ 0, m ≠ n`, and `Theorem \ref{generalizedtheorem}` quantifies `m, n ≥ 1` (a typographical
  slip for `n, k ≥ 1`). In fact `Finpartition.IsBreakableAt` holds vacuously at `0` and `n`, and
  `\label{generalizedformula}` holds for all `n, k : ℕ` (`n, k ≥ 0`) since terms with `n = 0` or
  `k = 0` vanish in the straddling sum.
-/

@[expose] public section

namespace Papers.arxiv_2212_06734

open Finset PaperLib

/-! ### Section 1: Full-History Sequence and Active Tile Lengths -/

section FullHistorySequence

/-- The full-history colored tiling sequence `S_n` associated with tile-color multiplicities
`a : ℕ → ℕ`: `S_0 = 1`, `S_m = 0` for `m < 0`, and `S_n` counts `a`-colored board tilings of
`[n]` for `n ≥ 0`. -/
noncomputable def fullHistorySeq (a : ℕ → ℕ) (n : ℤ) : ℕ :=
  Finpartition.coloredTilingCount a n

/-- Definitional unfolding of `Papers.arxiv_2212_06734.fullHistorySeq`. -/
theorem fullHistorySeq_def (a : ℕ → ℕ) (n : ℤ) :
    fullHistorySeq a n = Finpartition.coloredTilingCount a n := rfl

/-- Initial value `S_0 = 1`. -/
@[simp]
theorem fullHistorySeq_zero (a : ℕ → ℕ) : fullHistorySeq a 0 = 1 :=
  Finpartition.coloredTilingCount_zero a

/-- Boundary values `S_n = 0` for every negative integer `n < 0`. -/
theorem fullHistorySeq_of_neg (a : ℕ → ℕ) {n : ℤ} (hn : n < 0) : fullHistorySeq a n = 0 :=
  Finpartition.coloredTilingCount_of_neg a hn

/-- For natural numbers `n : ℕ`, `fullHistorySeq a n` equals
`#(Finpartition.coloredBoardTilings a n)`. -/
@[simp]
theorem fullHistorySeq_ofNat (a : ℕ → ℕ) (n : ℕ) :
    fullHistorySeq a n = #(Finpartition.coloredBoardTilings a n) :=
  Finpartition.coloredTilingCount_ofNat a n

/-- Tile-length full-history recurrence: for every `n : ℕ` with `1 ≤ n`,
`fullHistorySeq a n = ∑ k ∈ Finset.Icc 1 n, a k * fullHistorySeq a ((n : ℤ) - k)`. -/
theorem fullHistorySeq_eq_sum_Icc (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    fullHistorySeq a n = ∑ k ∈ Finset.Icc 1 n, a k * fullHistorySeq a ((n : ℤ) - k) :=
  Finpartition.coloredTilingCount_eq_sum_Icc a hn

/-- Reindexed full-history recurrence over `Finset.range n`: for `1 ≤ n`,
`fullHistorySeq a n = ∑ i ∈ Finset.range n, a (n - i) * fullHistorySeq a i`. -/
theorem fullHistorySeq_eq_sum_range (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    fullHistorySeq a n = ∑ i ∈ Finset.range n, a (n - i) * fullHistorySeq a i :=
  Finpartition.coloredTilingCount_eq_sum_range a hn

/-- Bounded-order recurrence: if `a k = 0` for all `k > m`, then for every integer `n ≥ 1`,
`fullHistorySeq a n = ∑ k ∈ Finset.Icc 1 m, a k * fullHistorySeq a (n - k)`. -/
theorem fullHistorySeq_eq_sum_Icc_of_le {a : ℕ → ℕ} {m : ℕ} (ha : ∀ k > m, a k = 0)
    {n : ℤ} (hn : 1 ≤ n) :
    fullHistorySeq a n = ∑ k ∈ Finset.Icc 1 m, a k * fullHistorySeq a (n - k) :=
  Finpartition.coloredTilingCount_eq_sum_Icc_of_le ha hn

/-- Uniqueness of solutions to the full-history tile-length recurrence on `ℤ`. -/
theorem eq_fullHistorySeq_of_recurrence {a : ℕ → ℕ} {S : ℤ → ℕ}
    (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → S n = ∑ k ∈ Finset.Icc 1 n, a k * S ((n : ℤ) - k)) :
    ∀ m : ℤ, S m = fullHistorySeq a m :=
  Finpartition.eq_coloredTilingCount_of_recurrence h0 hneg hrec

/-- Uniqueness of solutions to a bounded-order linear recurrence on `ℤ`. -/
theorem eq_fullHistorySeq_of_recurrence_bounded {a : ℕ → ℕ} {m : ℕ} (ha : ∀ k > m, a k = 0)
    {S : ℤ → ℕ} (h0 : S 0 = 1) (hneg : ∀ n < 0, S n = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n → S n = ∑ k ∈ Finset.Icc 1 m, a k * S (n - k)) :
    ∀ n : ℤ, S n = fullHistorySeq a n :=
  Finpartition.eq_coloredTilingCount_of_recurrence_bounded ha h0 hneg hrec

/-- Constant sequence specialization (`main.tex` line 194): setting `a 1 = 1` and `a k = 0` for
`k ≠ 1` yields `S_n = 1` for all `n : ℕ`. -/
theorem fullHistorySeq_const (n : ℕ) :
    fullHistorySeq (fun k ↦ if k = 1 then 1 else 0) n = 1 :=
  constant_tiling_count n

/-- `m`-nacci specialization (`main.tex` lines 197–198): setting `a k = 1` for `1 ≤ k ≤ m` and `0`
otherwise recovers `mNacci m n` on `ℤ`. -/
theorem fullHistorySeq_mNacci (m : ℕ) (n : ℤ) :
    fullHistorySeq (fun k ↦ if 1 ≤ k ∧ k ≤ m then 1 else 0) n = mNacci m n :=
  (mNacci_eq_coloredTilingCount m n).symm

/-- Agreement with the bounded-order Benjamin–Quinn tiling count at board length `n` (`main.tex`
lines 215–216): truncating tile-color multiplicities above `n` leaves `S_n` unchanged. -/
theorem fullHistorySeq_eq_boundedColorWeights (a : ℕ → ℕ) (n : ℕ) :
    fullHistorySeq a n = Finpartition.coloredTilingCount (boundedColorWeights n a) n := by
  rw [← fullHistorySeq_def]
  have h_agree : ∀ m ≤ n, fullHistorySeq a m = fullHistorySeq (boundedColorWeights n a) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [fullHistorySeq_eq_sum_Icc a hm, fullHistorySeq_eq_sum_Icc (boundedColorWeights n a) hm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
        have hkn : k ≤ n := le_trans hkm hmn
        have hwt : boundedColorWeights n a k = a k := by
          rw [boundedColorWeights_def]
          split_ifs
          rfl
        have hsub : (m : ℤ) - k = ((m - k : ℕ) : ℤ) := by omega
        rw [hwt, hsub, ih (m - k) (by omega) (by omega)]
  exact h_agree n le_rfl

/-- The set `𝒯` of active tile lengths with positive color multiplicity:
`{i : ℕ | 1 ≤ i ∧ 0 < a i}`. -/
def activeTileLengths (a : ℕ → ℕ) : Set ℕ :=
  {i : ℕ | 1 ≤ i ∧ 0 < a i}

/-- Definitional unfolding of `Papers.arxiv_2212_06734.activeTileLengths`. -/
theorem activeTileLengths_def (a : ℕ → ℕ) :
    activeTileLengths a = {i : ℕ | 1 ≤ i ∧ 0 < a i} := rfl

/-- Membership characterization for `Papers.arxiv_2212_06734.activeTileLengths`. -/
@[simp, grind =]
theorem mem_activeTileLengths {a : ℕ → ℕ} {i : ℕ} :
    i ∈ activeTileLengths a ↔ 1 ≤ i ∧ 0 < a i := Iff.rfl

/-- Computable decidability of membership in `activeTileLengths a`. -/
instance instDecidablePredMemActiveTileLengths (a : ℕ → ℕ) :
    DecidablePred (· ∈ activeTileLengths a) :=
  fun i ↦ inferInstanceAs (Decidable (1 ≤ i ∧ 0 < a i))

/-- Filtering `Finset.Icc 1 N` by `i ∈ activeTileLengths a ∧ i ≠ 1` coincides with filtering
`Finset.Icc 2 N` by `0 < a i` (matching `{i ∈ 𝒯 | i ≠ 1}` in `Theorem \ref{generalizedtheorem}`). -/
theorem filter_Icc_mem_activeTileLengths_ne_one (a : ℕ → ℕ) (N : ℕ) :
    (Finset.Icc 1 N).filter (fun i ↦ i ∈ activeTileLengths a ∧ i ≠ 1) =
      (Finset.Icc 2 N).filter (fun i ↦ 0 < a i) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_activeTileLengths]
  omega

end FullHistorySequence

/-! ### Section 3: Breakability and the Master Identity (`Theorem \ref{generalizedtheorem}`) -/

section MasterIdentity

/-- Breakable `a`-colored board tilings of `[n + k]` at position `n` correspond bijectively to
pairs of `a`-colored tilings of `[n]` and `[k]`, giving cardinality
`fullHistorySeq a n * fullHistorySeq a k`. -/
theorem card_filter_isBreakableAt_coloredBoardTilings (a : ℕ → ℕ) (n k : ℕ) :
    #((Finpartition.coloredBoardTilings a (n + k)).filter fun p ↦ p.1.IsBreakableAt n) =
      fullHistorySeq a n * fullHistorySeq a k :=
  Finpartition.card_filter_isBreakableAt_coloredBoardTilings a n k

/-- Non-breakable `a`-colored board tilings of `[n + k]` at position `n` contain a unique
straddling tile of length `i ∈ [2, n + k]` with `0 < a i`, yielding the double sum over `i` and
left-overlap `j ∈ [1, i - 1]`. -/
theorem card_filter_not_isBreakableAt_coloredBoardTilings (a : ℕ → ℕ) (n k : ℕ) :
    #((Finpartition.coloredBoardTilings a (n + k)).filter fun p ↦ ¬ p.1.IsBreakableAt n) =
      ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) :=
  Finpartition.card_filter_not_isBreakableAt_coloredBoardTilings a n k

/-- Finite support containment for the straddling convolution sum over
`activeTileLengths a \ {1}`. -/
theorem support_master_convolution_subset (a : ℕ → ℕ) (n k : ℕ) :
    Function.support
        (fun i : ↥(activeTileLengths a \ {1}) ↦
          a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i.1 + j)) ⊆
      {i | i.1 ∈ Finset.Icc 2 (n + k)} :=
  Finpartition.support_coloredTilingCount_convolution_subset a n k

/-- Unconditional `HasSum` identification between the straddling convolution over
`activeTileLengths a \ {1}` and the finite sum over `(Finset.Icc 2 (n + k)).filter (0 < a ·)`. -/
theorem hasSum_master_convolution (a : ℕ → ℕ) (n k : ℕ) :
    HasSum
      (fun i : ↥(activeTileLengths a \ {1}) ↦
        a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1),
          fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i.1 + j))
      (∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j)) :=
  Finpartition.hasSum_coloredTilingCount_convolution a n k

/-- **Master convolution identity (`tsum` form)**: for any `a : ℕ → ℕ` and all `n, k : ℕ`,
`S_{n+k}` splits into breakable tilings `S_n S_k` and the straddling sum over
`activeTileLengths a \ {1}`. -/
theorem master_identity_tsum (a : ℕ → ℕ) (n k : ℕ) :
    fullHistorySeq a (n + k) =
      fullHistorySeq a n * fullHistorySeq a k +
        ∑' i : ↥(activeTileLengths a \ {1}),
          a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i.1 + j) :=
  Finpartition.coloredTilingCount_add_eq_tsum a n k

/-- **Master identity (finite-sum form)**: for any `a : ℕ → ℕ` and all `n, k : ℕ`, the straddling
sum is restricted to `(Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i)`. -/
theorem master_identity_finite (a : ℕ → ℕ) (n k : ℕ) :
    fullHistorySeq a (n + k) =
      fullHistorySeq a n * fullHistorySeq a k +
        ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) :=
  Finpartition.coloredTilingCount_add_eq_finite a n k

/-- **Master identity (active-tile-length finite-sum form)**: for any `a : ℕ → ℕ` and all
`n, k : ℕ`, the straddling sum runs over
`(Finset.Icc 1 (n + k)).filter (fun i ↦ i ∈ activeTileLengths a ∧ i ≠ 1)`. -/
theorem master_identity_activeTileLengths (a : ℕ → ℕ) (n k : ℕ) :
    fullHistorySeq a (n + k) =
      fullHistorySeq a n * fullHistorySeq a k +
        ∑ i ∈ (Finset.Icc 1 (n + k)).filter (fun i ↦ i ∈ activeTileLengths a ∧ i ≠ 1),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) := by
  rw [master_identity_finite a n k, filter_Icc_mem_activeTileLengths_ne_one]

/-- **Master identity (bounded-order finite-sum form)**: if `a k = 0` for all `k > M`, then the
straddling sum runs over `(Finset.Icc 2 M).filter (fun i ↦ 0 < a i)`. Terms with `i > n + k`
vanish since for every `1 ≤ j ≤ i - 1`, either `j > n` or `k - i + j < 0`. -/
theorem master_identity_finite_of_le {a : ℕ → ℕ} {M : ℕ} (ha : ∀ k > M, a k = 0) (n k : ℕ) :
    fullHistorySeq a (n + k) =
      fullHistorySeq a n * fullHistorySeq a k +
        ∑ i ∈ (Finset.Icc 2 M).filter (fun i ↦ 0 < a i),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) := by
  rw [master_identity_finite a n k]
  congr 1
  set s₁ := (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i)
  set s₂ := (Finset.Icc 2 M).filter (fun i ↦ 0 < a i)
  have h1 :
      ∑ i ∈ s₁ ∩ s₂,
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) =
        ∑ i ∈ s₁,
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) := by
    refine Finset.sum_subset Finset.inter_subset_left fun i hi his₂ ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨hiIcc, hai⟩
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hiIcc).1
    have hgt : i > M := by
      by_contra hle
      exact his₂ (Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi2, not_lt.mp hle⟩, hai⟩⟩)
    rw [ha i hgt, zero_mul]
  have h2 :
      ∑ i ∈ s₁ ∩ s₂,
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) =
        ∑ i ∈ s₂,
          a i * ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) := by
    refine Finset.sum_subset Finset.inter_subset_right fun i hi his₁ ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨hiIcc, hai⟩
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hiIcc).1
    have hgt : i > n + k := by
      by_contra hle
      exact his₁ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi2, not_lt.mp hle⟩, hai⟩, hi⟩)
    have hinner :
        ∑ j ∈ Finset.Icc 1 (i - 1),
            fullHistorySeq a ((n : ℤ) - j) * fullHistorySeq a ((k : ℤ) - i + j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ i - 1 := (Finset.mem_Icc.mp hj).2
      rcases le_or_gt j n with hjn | hnj
      · have hlt : (k : ℤ) - (i : ℤ) + (j : ℤ) < 0 := by omega
        rw [fullHistorySeq_of_neg a hlt, mul_zero]
      · have hlt : (n : ℤ) - (j : ℤ) < 0 := by omega
        rw [fullHistorySeq_of_neg a hlt, zero_mul]
    rw [hinner, mul_zero]
  rw [← h1, h2]

/-- **Master identity (`tsum` form) for an arbitrary full-history recurrence solution**
`S : ℤ → ℕ`. -/
theorem master_identity_tsum_of_recurrence (a : ℕ → ℕ) (S : ℤ → ℕ)
    (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → S n = ∑ k ∈ Finset.Icc 1 n, a k * S ((n : ℤ) - k))
    (n k : ℕ) :
    S ((n : ℤ) + k) =
      S n * S k +
        ∑' i : ↥(activeTileLengths a \ {1}),
          a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1), S ((n : ℤ) - j) * S ((k : ℤ) - i.1 + j) := by
  have hS : ∀ m : ℤ, S m = fullHistorySeq a m := eq_fullHistorySeq_of_recurrence h0 hneg hrec
  simp_rw [hS]
  rw [show (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) by omega]
  exact master_identity_tsum a n k

/-- **Master identity (finite-sum form) for an arbitrary full-history recurrence solution**
`S : ℤ → ℕ`. -/
theorem master_identity_finite_of_recurrence (a : ℕ → ℕ) (S : ℤ → ℕ)
    (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → S n = ∑ k ∈ Finset.Icc 1 n, a k * S ((n : ℤ) - k))
    (n k : ℕ) :
    S ((n : ℤ) + k) =
      S n * S k +
        ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1), S ((n : ℤ) - j) * S ((k : ℤ) - i + j) := by
  have hS : ∀ m : ℤ, S m = fullHistorySeq a m := eq_fullHistorySeq_of_recurrence h0 hneg hrec
  simp_rw [hS]
  rw [show (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) by omega]
  exact master_identity_finite a n k

/-- **Full-history master identity for any solution `S : ℤ → ℕ`**: bundles both the `tsum` form
over `activeTileLengths a \ {1}` and the finite-sum form over
`(Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i)`. -/
theorem master_identity_of_recurrence (a : ℕ → ℕ) (S : ℤ → ℕ)
    (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → S n = ∑ k ∈ Finset.Icc 1 n, a k * S ((n : ℤ) - k)) :
    (∀ n k : ℕ,
      S ((n : ℤ) + k) =
        S n * S k +
          ∑' i : ↥(activeTileLengths a \ {1}),
            a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1), S ((n : ℤ) - j) * S ((k : ℤ) - i.1 + j)) ∧
    (∀ n k : ℕ,
      S ((n : ℤ) + k) =
        S n * S k +
          ∑ i ∈ (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < a i),
            a i * ∑ j ∈ Finset.Icc 1 (i - 1), S ((n : ℤ) - j) * S ((k : ℤ) - i + j)) :=
  ⟨master_identity_tsum_of_recurrence a S h0 hneg hrec,
    master_identity_finite_of_recurrence a S h0 hneg hrec⟩

/-- **Master identity for any solution `S : ℤ → ℕ` to a bounded-order linear recurrence** of order
`M` (`a k = 0` for `k > M`). -/
theorem master_identity_of_bounded_recurrence (a : ℕ → ℕ) {M : ℕ} (ha : ∀ k > M, a k = 0)
    {S : ℤ → ℕ} (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n → S n = ∑ k ∈ Finset.Icc 1 M, a k * S (n - k))
    (n k : ℕ) :
    S ((n : ℤ) + k) =
      S n * S k +
        ∑ i ∈ (Finset.Icc 2 M).filter (fun i ↦ 0 < a i),
          a i * ∑ j ∈ Finset.Icc 1 (i - 1), S ((n : ℤ) - j) * S ((k : ℤ) - i + j) := by
  have hS : ∀ m : ℤ, S m = fullHistorySeq a m :=
    eq_fullHistorySeq_of_recurrence_bounded ha h0 hneg hrec
  simp_rw [hS]
  rw [show (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) by omega]
  exact master_identity_finite_of_le ha n k

private lemma fullHistorySeq_pell_step
    {a : ℕ → ℕ} (ha1 : a 1 = 2) (ha2 : a 2 = 1) (ha_gt : ∀ k > 2, a k = 0) (m : ℕ) :
    fullHistorySeq a ((m + 1 : ℕ) : ℤ) =
      2 * fullHistorySeq a m + fullHistorySeq a ((m : ℤ) - 1) := by
  rw [fullHistorySeq_eq_sum_Icc_of_le ha_gt (n := ((m + 1 : ℕ) : ℤ)) (by omega)]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide), ha1, ha2, one_mul]
  rw [show ((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) by omega,
    show ((m + 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]

/-- Concrete non-vacuous positive check on nontrivial Pell weights (`a 1 = 2`, `a 2 = 1`, `a k = 0`
for `k ≥ 3`): at `(n, k) = (2, 3)`, `S_5 = 70` splits into `S_2 * S_3 = 60` breakable tilings and
`a 2 * S_1 * S_2 = 10` non-breakable straddling tilings in both the finite-sum and `tsum` master
identities. -/
theorem master_identity_nontrivial_weights_check :
    let a : ℕ → ℕ := fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0
    fullHistorySeq a 0 = 1 ∧
      fullHistorySeq a 1 = 2 ∧
      fullHistorySeq a 2 = 5 ∧
      fullHistorySeq a 3 = 12 ∧
      fullHistorySeq a (2 + 3) = 70 ∧
      fullHistorySeq a 2 * fullHistorySeq a 3 = 60 ∧
      (∑ i ∈ (Finset.Icc 2 2).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          fullHistorySeq a ((2 : ℤ) - j) * fullHistorySeq a ((3 : ℤ) - i + j)) = 10 ∧
      (∑' i : ↥(activeTileLengths a \ {1}),
        a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1),
          fullHistorySeq a ((2 : ℤ) - j) * fullHistorySeq a ((3 : ℤ) - i.1 + j)) = 10 := by
  intro a
  have ha1 : a 1 = 2 := by simp [a]
  have ha2 : a 2 = 1 := by simp [a]
  have ha_gt : ∀ k > 2, a k = 0 := fun k hk ↦ by
    simp only [a]
    split_ifs <;> omega
  have h0 : fullHistorySeq a 0 = 1 := fullHistorySeq_zero a
  have hm1 : fullHistorySeq a (-1) = 0 := fullHistorySeq_of_neg a (by omega)
  have h1 : fullHistorySeq a 1 = 2 := by
    have hs := fullHistorySeq_pell_step ha1 ha2 ha_gt 0
    simpa [h0, hm1] using hs
  have h2 : fullHistorySeq a 2 = 5 := by
    have hs := fullHistorySeq_pell_step ha1 ha2 ha_gt 1
    simpa [h1, h0] using hs
  have h3 : fullHistorySeq a 3 = 12 := by
    have hs := fullHistorySeq_pell_step ha1 ha2 ha_gt 2
    simpa [h2, h1] using hs
  have h4 : fullHistorySeq a 4 = 29 := by
    have hs := fullHistorySeq_pell_step ha1 ha2 ha_gt 3
    simpa [h3, h2] using hs
  have h5 : fullHistorySeq a (2 + 3) = 70 := by
    have hs := fullHistorySeq_pell_step ha1 ha2 ha_gt 4
    simpa [h4, h3] using hs
  have hprod : fullHistorySeq a 2 * fullHistorySeq a 3 = 60 := by
    rw [h2, h3]
  have hfilt : (Finset.Icc 2 2).filter (fun i ↦ 0 < a i) = {2} := by
    simp only [a]
    decide
  have hIcc11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hstraddle :
      (∑ i ∈ (Finset.Icc 2 2).filter (fun i ↦ 0 < a i),
        a i * ∑ j ∈ Finset.Icc 1 (i - 1),
          fullHistorySeq a ((2 : ℤ) - j) * fullHistorySeq a ((3 : ℤ) - i + j)) = 10 := by
    rw [hfilt, Finset.sum_singleton, hIcc11, Finset.sum_singleton, ha2, one_mul]
    rw [show (2 : ℤ) - ((1 : ℕ) : ℤ) = 1 by omega,
      show (3 : ℤ) - ((2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = 2 by omega]
    rw [h1, h2]
  have htsum :
      (∑' i : ↥(activeTileLengths a \ {1}),
        a i.1 * ∑ j ∈ Finset.Icc 1 (i.1 - 1),
          fullHistorySeq a ((2 : ℤ) - j) * fullHistorySeq a ((3 : ℤ) - i.1 + j)) = 10 := by
    have hm := master_identity_tsum a 2 3
    simp only [Nat.cast_ofNat] at hm
    rw [h5, hprod] at hm
    omega
  exact ⟨h0, h1, h2, h3, h5, hprod, hstraddle, htsum⟩

/-- Concrete breakability example from Figure 3 (`main.tex` lines 384–423): tiling `[7]` by the
word `[2, 3, 2]` uses tile lengths in `{2, 3}`, is breakable at positions `2` and `5`, and is
non-breakable at positions `1`, `3`, `4`, and `6`. -/
theorem figure3_breakable_example :
    let T := Finpartition.boardTilingOfWord 7 [2, 3, 2]
    T.IsBoardTiling {2, 3} ∧
      T.IsBreakableAt 2 ∧
      T.IsBreakableAt 5 ∧
      ¬ T.IsBreakableAt 1 ∧
      ¬ T.IsBreakableAt 3 ∧
      ¬ T.IsBreakableAt 4 ∧
      ¬ T.IsBreakableAt 6 := by
  intro T
  have hw : [2, 3, 2] ∈ Finpartition.boardWords ({2, 3} : Set ℕ) 7 := by
    rw [Finpartition.mem_boardWords]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  have hBT : T.IsBoardTiling {2, 3} :=
    Finpartition.mem_boardTilings.mp (Finpartition.boardTilingOfWord_mem_boardTilings hw)
  have hw_univ : [2, 3, 2] ∈ Finpartition.boardWords Set.univ 7 :=
    Finpartition.boardWords_mono (Set.subset_univ _) 7 hw
  have hp1 : Finset.Icc 1 2 ∈ T.parts :=
    (Finpartition.mem_parts_boardTilingOfWord_iff hw_univ).mpr ⟨[], 2, [3, 2], rfl, by decide⟩
  have hp2 : Finset.Icc 3 5 ∈ T.parts :=
    (Finpartition.mem_parts_boardTilingOfWord_iff hw_univ).mpr ⟨[2], 3, [2], rfl, by decide⟩
  have hp3 : Finset.Icc 6 7 ∈ T.parts :=
    (Finpartition.mem_parts_boardTilingOfWord_iff hw_univ).mpr ⟨[2, 3], 2, [], rfl, by decide⟩
  have hpart1 : T.part 1 = Finset.Icc 1 2 := Finpartition.part_eq_of_mem T hp1 (by decide)
  have hpart2 : T.part 2 = Finset.Icc 1 2 := Finpartition.part_eq_of_mem T hp1 (by decide)
  have hpart3 : T.part 3 = Finset.Icc 3 5 := Finpartition.part_eq_of_mem T hp2 (by decide)
  have hpart4 : T.part 4 = Finset.Icc 3 5 := Finpartition.part_eq_of_mem T hp2 (by decide)
  have hpart5 : T.part 5 = Finset.Icc 3 5 := Finpartition.part_eq_of_mem T hp2 (by decide)
  have hpart6 : T.part 6 = Finset.Icc 6 7 := Finpartition.part_eq_of_mem T hp3 (by decide)
  have hpart7 : T.part 7 = Finset.Icc 6 7 := Finpartition.part_eq_of_mem T hp3 (by decide)
  have hb2 : T.IsBreakableAt 2 :=
    (Finpartition.isBreakableAt_iff_part_ne (by decide) (by decide)).mpr
      (by rw [hpart2, hpart3]; decide)
  have hb5 : T.IsBreakableAt 5 :=
    (Finpartition.isBreakableAt_iff_part_ne (by decide) (by decide)).mpr
      (by rw [hpart5, hpart6]; decide)
  have hnb1 : ¬ T.IsBreakableAt 1 := fun h ↦
    ((Finpartition.isBreakableAt_iff_part_ne (by decide) (by decide)).mp h)
      (hpart1.trans hpart2.symm)
  have hnb3 : ¬ T.IsBreakableAt 3 := fun h ↦
    ((Finpartition.isBreakableAt_iff_part_ne (by decide) (by decide)).mp h)
      (hpart3.trans hpart4.symm)
  have hnb4 : ¬ T.IsBreakableAt 4 := fun h ↦
    ((Finpartition.isBreakableAt_iff_part_ne (by decide) (by decide)).mp h)
      (hpart4.trans hpart5.symm)
  have hnb6 : ¬ T.IsBreakableAt 6 := fun h ↦
    ((Finpartition.isBreakableAt_iff_part_ne (by decide) (by decide)).mp h)
      (hpart6.trans hpart7.symm)
  exact ⟨hBT, hb2, hb5, hnb1, hnb3, hnb4, hnb6⟩

end MasterIdentity

end Papers.arxiv_2212_06734
