module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić and Luka Podrug, "Identities for full-history Horadam sequences", arXiv:2212.06734
(2022-12-13 preprint), https://arxiv.org/abs/2212.06734. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06734.MNacci
public import Papers.arxiv_2212_06734.HoradamApplications
public import Papers.arxiv_2212_06734.HigherOrderApplications

/-!
# Source Statement Discrepancies, Counterexamples, and Sharp Repairs

Formalization of explicit counterexamples (on genuine carriers satisfying all standing assumptions
of the paper) and sharp repaired statements for the five compiled statement and indexing
discrepancies in `main.tex` (Tomislav Došlić and Luka Podrug,
*Identities for full-history Horadam sequences*, `arXiv:2212.06734`, 2022-12-13 preprint).

## Main declarations

- **Item 1 — Tribonacci odd-index identity (`Section 4`, Remark, line 648; on canonical
  `Nat.tribonacci`)**:
  - `Papers.arxiv_2212_06734.tribonacci_odd_erratum_one`,
    `Papers.arxiv_2212_06734.tribonacci_odd_erratum_of_pos`,
    `Papers.arxiv_2212_06734.tribonacci_odd_repaired`.
- **Item 2 — Reversed coefficient indexing in Eq. (1.2) (line 184) and `\mathcal{T}` (line 372)**:
  - `Papers.arxiv_2212_06734.reversedWeightSeq`,
    `Papers.arxiv_2212_06734.reversedWeightSeq_zero`,
    `Papers.arxiv_2212_06734.reversedWeightSeq_succ`,
    `Papers.arxiv_2212_06734.reversedWeightSeq_def`,
    `Papers.arxiv_2212_06734.reversedTileLengths`,
    `Papers.arxiv_2212_06734.reversedTileLengths_def`,
    `Papers.arxiv_2212_06734.pellWeights`, `Papers.arxiv_2212_06734.pellWeights_def`,
    `Papers.arxiv_2212_06734.fullHistorySeq_pellWeights_eq_pell`,
    `Papers.arxiv_2212_06734.eq_recursion_S_n_pell_counterexample`,
    `Papers.arxiv_2212_06734.eq_recursion_S_n_pell_counterexample_two`,
    `Papers.arxiv_2212_06734.tileSet_reversed_pell_counterexample`,
    `Papers.arxiv_2212_06734.tile_length_recurrence_repaired`,
    `Papers.arxiv_2212_06734.activeTileLengths_pellWeights_repaired`.
- **Item 3 — All-ones geometric sequence claim (`Section 1`, line 195)**:
  - `Papers.arxiv_2212_06734.all_ones_two_pow_erratum_one`,
    `Papers.arxiv_2212_06734.all_ones_two_pow_erratum_of_pos`,
    `Papers.arxiv_2212_06734.all_ones_repaired`.
- **Item 4 — Boundary condition in Theorem 1 (`Section 1`, line 170)**:
  - `Papers.arxiv_2212_06734.benjamin_quinn_boundary_contradiction`,
    `Papers.arxiv_2212_06734.benjamin_quinn_repaired`.
- **Item 5 — Dropped factor `2` in proof of Corollary 3 (`Section 4`, line 519; on
  canonical `Nat.jacobsthal`)**:
  - `Papers.arxiv_2212_06734.jacobsthal_proof_step_counterexample`,
    `Papers.arxiv_2212_06734.jacobsthal_proof_step_repaired`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Theorem 1, line 170): `benjamin_quinn_boundary_contradiction`,
  `benjamin_quinn_repaired`.
- Section 1 (Eq. (1.2), line 184) and Section 3 (`\mathcal{T}`, line 372):
  `reversedWeightSeq`, `reversedTileLengths`, `pellWeights`, `fullHistorySeq_pellWeights_eq_pell`,
  `eq_recursion_S_n_pell_counterexample`, `eq_recursion_S_n_pell_counterexample_two`,
  `tileSet_reversed_pell_counterexample`, `tile_length_recurrence_repaired`,
  `activeTileLengths_pellWeights_repaired`.
- Section 1 (line 195): `all_ones_two_pow_erratum_one`, `all_ones_two_pow_erratum_of_pos`,
  `all_ones_repaired`.
- Section 4 (Corollary 3, line 519): `jacobsthal_proof_step_counterexample`,
  `jacobsthal_proof_step_repaired`.
- Section 4 (Remark, line 648): `tribonacci_odd_erratum_one`, `tribonacci_odd_erratum_of_pos`,
  `tribonacci_odd_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2212_06734

open Finset PaperLib

/-! ### Item 1: Tribonacci Odd-Index Identity (Section 4, Remark, line 648) -/

section TribonacciOddErratum

/-- Concrete counterexample at `n = 1` showing that $T_{2n+1}$ differs from
$T_n^2 - 2 T_{n+1}^2 + 2 T_{n+1} T_{n+2}$: $T_3 = 1 \neq 0 = T_1^2 - 2 T_2^2 + 2 T_2 T_3$. -/
theorem tribonacci_odd_erratum_one :
    (Nat.tribonacci (2 * 1 + 1) : ℤ) ≠
      (Nat.tribonacci 1 : ℤ) ^ 2 - 2 * (Nat.tribonacci (1 + 1) : ℤ) ^ 2 +
        2 * (Nat.tribonacci (1 + 1) : ℤ) * (Nat.tribonacci (1 + 2) : ℤ) := by
  have h1 : Nat.tribonacci 1 = 0 := Nat.tribonacci_one
  have h2 : Nat.tribonacci (1 + 1) = 1 := Nat.tribonacci_two
  have h3 : Nat.tribonacci (1 + 2) = 1 := by
    rw [show 1 + 2 = 0 + 3 by rfl, Nat.tribonacci_add_three, Nat.tribonacci_two,
      Nat.tribonacci_one, Nat.tribonacci_zero]
  rw [show 2 * 1 + 1 = 1 + 2 by rfl, h1, h2, h3]
  norm_num

/-- Universal failure of $T_{2n+1} = T_n^2 - 2 T_{n+1}^2 + 2 T_{n+1} T_{n+2}$ for every `1 ≤ n`:
subtracting from `tribonacci_two_mul_add_one_int` yields
`(Nat.tribonacci (n + 1) : ℤ) ^ 2 ≠ 0`. -/
theorem tribonacci_odd_erratum_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (Nat.tribonacci (2 * n + 1) : ℤ) ≠
      (Nat.tribonacci n : ℤ) ^ 2 - 2 * (Nat.tribonacci (n + 1) : ℤ) ^ 2 +
        2 * (Nat.tribonacci (n + 1) : ℤ) * (Nat.tribonacci (n + 2) : ℤ) := by
  intro heq
  have hrep := tribonacci_two_mul_add_one_int n
  have hsq : (Nat.tribonacci (n + 1) : ℤ) ^ 2 = 0 := by linarith
  have hzero : Nat.tribonacci (n + 1) = 0 := by
    have hz : (Nat.tribonacci (n + 1) : ℤ) = 0 := sq_eq_zero_iff.mp hsq
    exact Int.ofNat.inj hz
  have h2 : Nat.tribonacci 2 = 1 := Nat.tribonacci_two
  have hmono : 1 ≤ Nat.tribonacci (n + 1) := h2 ▸ Nat.tribonacci_mono (by omega : 2 ≤ n + 1)
  omega

/-- Sharp odd-index Tribonacci identity:
$T_{2n+1} = T_n^2 - T_{n+1}^2 + 2 T_{n+1} T_{n+2}$ for all `n : ℕ`. -/
theorem tribonacci_odd_repaired (n : ℕ) :
    (Nat.tribonacci (2 * n + 1) : ℤ) =
      (Nat.tribonacci n : ℤ) ^ 2 - (Nat.tribonacci (n + 1) : ℤ) ^ 2 +
        2 * (Nat.tribonacci (n + 1) : ℤ) * (Nat.tribonacci (n + 2) : ℤ) :=
  tribonacci_two_mul_add_one_int n

end TribonacciOddErratum

/-! ### Item 2: Reversed Coefficient Indexing in Eq. (1.2) and `\mathcal{T}` -/

section ReversedWeightIndexing

/-- Sequence defined by the reversed-index recurrence `S_0 = 1` and
`S_{n+1} = ∑ i : Fin (n + 1), a i.1 * S i.1`. -/
def reversedWeightSeq (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), a i.1 * reversedWeightSeq a i.1
termination_by n => n
decreasing_by exact i.isLt

/-- Base value of `reversedWeightSeq` at `0`: `S_0 = 1`. -/
@[simp]
theorem reversedWeightSeq_zero (a : ℕ → ℕ) : reversedWeightSeq a 0 = 1 := by
  rw [reversedWeightSeq]

/-- Recurrence step of `reversedWeightSeq` at `n + 1`. -/
theorem reversedWeightSeq_succ (a : ℕ → ℕ) (n : ℕ) :
    reversedWeightSeq a (n + 1) = ∑ i : Fin (n + 1), a i.1 * reversedWeightSeq a i.1 := by
  rw [reversedWeightSeq]

/-- Definitional unfolding of `Papers.arxiv_2212_06734.reversedWeightSeq`. -/
theorem reversedWeightSeq_def (a : ℕ → ℕ) (n : ℕ) :
    reversedWeightSeq a n = match n with
      | 0 => 1
      | m + 1 => ∑ i : Fin (m + 1), a i.1 * reversedWeightSeq a i.1 := by
  cases n with
  | zero => exact reversedWeightSeq_zero a
  | succ m => exact reversedWeightSeq_succ a m

/-- Reversed-index active tile-length set `{i ∈ Finset.Icc 1 n | 0 < a (n - i)}`. -/
def reversedTileLengths (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i ↦ 0 < a (n - i)

/-- Definitional unfolding of `Papers.arxiv_2212_06734.reversedTileLengths`. -/
theorem reversedTileLengths_def (a : ℕ → ℕ) (n : ℕ) :
    reversedTileLengths a n = (Finset.Icc 1 n).filter fun i ↦ 0 < a (n - i) := rfl

/-- Pell tile-color multiplicity weights (`a 1 = 2`, `a 2 = 1`, and `a k = 0` otherwise). -/
def pellWeights : ℕ → ℕ :=
  fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2212_06734.pellWeights`. -/
theorem pellWeights_def :
    pellWeights = fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0 := rfl

/-- Identification of `fullHistorySeq pellWeights n` with the shifted canonical Pell number
`Nat.pell (n + 1)` for all `n : ℕ`. -/
theorem fullHistorySeq_pellWeights_eq_pell (n : ℕ) :
    fullHistorySeq pellWeights n = Nat.pell (n + 1) := by
  let S : ℤ → ℕ := fun z ↦ if 0 ≤ z then Nat.pell (z.toNat + 1) else 0
  have ha : ∀ k > 2, pellWeights k = 0 := fun k hk ↦ by
    rw [pellWeights_def]
    dsimp only
    split_ifs <;> omega
  have h0 : S 0 = 1 := by simp [S]
  have hneg : ∀ z < 0, S z = 0 := fun z hz ↦ by simp [S, not_le.mpr hz]
  have hrec : ∀ z : ℤ, 1 ≤ z →
      S z = ∑ k ∈ Finset.Icc 1 2, pellWeights k * S (z - k) := by
    intro z hz
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z - 1)
    have hz_eq : z = (r : ℤ) + 1 := by omega
    rw [hz_eq, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    have hp1 : pellWeights 1 = 2 := by decide
    have hp2 : pellWeights 2 = 1 := by decide
    rw [hp1, hp2, one_mul, Nat.cast_one, Nat.cast_ofNat,
      show (r : ℤ) + 1 - 1 = (r : ℤ) by omega]
    have hz0 : (0 : ℤ) ≤ (r : ℤ) + 1 := by omega
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by omega
    have hto1 : ((r : ℤ) + 1).toNat = r + 1 := by omega
    simp only [S, hz0, ↓reduceIte, hto1, hr0, Int.toNat_natCast]
    rcases r with _ | q
    · simp
    · have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
      rw [show ((q + 1 : ℕ) : ℤ) + 1 - 2 = (q : ℤ) by omega]
      simp only [hq0, ↓reduceIte, Int.toNat_natCast]
      exact Nat.pell_add_two (q + 1)
  have hEq := eq_fullHistorySeq_of_recurrence_bounded ha h0 hneg hrec n
  simpa [S] using hEq.symm

private lemma fullHistorySeq_pellWeights_one : fullHistorySeq pellWeights 1 = 2 := by
  simpa using fullHistorySeq_pellWeights_eq_pell 1

private lemma fullHistorySeq_pellWeights_two : fullHistorySeq pellWeights 2 = 5 := by
  simpa using fullHistorySeq_pellWeights_eq_pell 2

/-- Concrete discrepancy between `reversedWeightSeq` and `fullHistorySeq` on `pellWeights`:
`reversedWeightSeq pellWeights 1 = 0 ≠ 2 = fullHistorySeq pellWeights 1`. -/
theorem eq_recursion_S_n_pell_counterexample :
    reversedWeightSeq pellWeights 1 ≠ fullHistorySeq pellWeights 1 := by
  have hrev : reversedWeightSeq pellWeights 1 = 0 := by
    rw [reversedWeightSeq_succ, Fin.sum_univ_one]
    simp [pellWeights]
  rw [hrev, fullHistorySeq_pellWeights_one]
  omega

/-- Companion evaluation of `reversedWeightSeq` vs. `fullHistorySeq` on `pellWeights` at
`n = 1` and `n = 2`: `reversedWeightSeq` vanishes at `1` and `2` (`0 ≠ 2` and `0 ≠ 5`). -/
theorem eq_recursion_S_n_pell_counterexample_two :
    reversedWeightSeq pellWeights 1 = 0 ∧
      fullHistorySeq pellWeights 1 = 2 ∧
      reversedWeightSeq pellWeights 2 = 0 ∧
      fullHistorySeq pellWeights 2 = 5 ∧
      reversedWeightSeq pellWeights 2 ≠ fullHistorySeq pellWeights 2 := by
  have hr1 : reversedWeightSeq pellWeights 1 = 0 := by
    rw [reversedWeightSeq_succ, Fin.sum_univ_one]
    simp [pellWeights]
  have hr2 : reversedWeightSeq pellWeights 2 = 0 := by
    rw [reversedWeightSeq_succ, Fin.sum_univ_two]
    simp [pellWeights, hr1]
  refine ⟨hr1, fullHistorySeq_pellWeights_one, hr2, fullHistorySeq_pellWeights_two, ?_⟩
  rw [hr2, fullHistorySeq_pellWeights_two]
  omega

/-- Concrete discrepancy for `reversedTileLengths` on `pellWeights` at `n = 4`:
`reversedTileLengths pellWeights 4 = {2, 3}` rather than `{1, 2}`. -/
theorem tileSet_reversed_pell_counterexample :
    reversedTileLengths pellWeights 4 = {2, 3} ∧ reversedTileLengths pellWeights 4 ≠ {1, 2} := by
  constructor <;> decide

/-- Sharp tile-length recurrence for `1 ≤ n`: $S_n = \sum_{i=0}^{n-1} a_{n-i} S_i$. -/
theorem tile_length_recurrence_repaired (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    fullHistorySeq a n = ∑ i ∈ Finset.range n, a (n - i) * fullHistorySeq a i :=
  fullHistorySeq_eq_sum_range a hn

/-- Sharp active tile-length set on `[1, 4]` for `pellWeights`:
`activeTileLengths pellWeights ∩ Set.Icc 1 4 = {i | i ∈ ({1, 2} : Finset ℕ)}`. -/
theorem activeTileLengths_pellWeights_repaired :
    (activeTileLengths pellWeights ∩ Set.Icc 1 4) = {i | i ∈ ({1, 2} : Finset ℕ)} := by
  ext i
  simp only [Set.mem_inter_iff, mem_activeTileLengths, Set.mem_Icc, Set.mem_ofPred_eq,
    Finset.mem_insert, Finset.mem_singleton]
  rw [pellWeights_def]
  dsimp only
  split_ifs <;> omega

end ReversedWeightIndexing

/-! ### Item 3: All-Ones Geometric Sequence Claim (Section 1, line 195) -/

section AllOnesGeometricErratum

/-- All-ones full-history count:
with `S_0 = 1` and `a_k = 1` for `k ≥ 1`, $S_n = 2^{n-1}$ for every `1 ≤ n`. -/
theorem all_ones_repaired {n : ℕ} (hn : 1 ≤ n) :
    fullHistorySeq (fun k ↦ if 1 ≤ k then 1 else 0) n = 2 ^ (n - 1) := by
  rw [fullHistorySeq_def]
  exact all_ones_tiling_count n hn

/-- Universal failure of $S_n = 2^n$ under unit weights ($a_k = 1$ for $k \ge 1$) for every
`1 ≤ n`: $S_n = 2^{n-1} \neq 2^n$. -/
theorem all_ones_two_pow_erratum_of_pos {n : ℕ} (hn : 1 ≤ n) :
    fullHistorySeq (fun k ↦ if 1 ≤ k then 1 else 0) n ≠ 2 ^ n := by
  rw [all_ones_repaired hn]
  exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

/-- Concrete counterexample at `n = 1` showing $S_1 \neq 2^1$ under unit weights:
$S_1 = 1 \neq 2^1$. -/
theorem all_ones_two_pow_erratum_one :
    fullHistorySeq (fun k ↦ if 1 ≤ k then 1 else 0) 1 ≠ 2 ^ 1 :=
  all_ones_two_pow_erratum_of_pos le_rfl

end AllOnesGeometricErratum

/-! ### Item 4: Boundary Condition in Theorem 1 (Section 1, line 170) -/

section BenjaminQuinnBoundaryErratum

/-- No sequence `A : ℤ → ℕ` can simultaneously satisfy `A 0 = 1` and `A n = 0` for all `n ≤ 0`. -/
theorem benjamin_quinn_boundary_contradiction :
    ¬ ∃ A : ℤ → ℕ, A 0 = 1 ∧ ∀ n : ℤ, n ≤ 0 → A n = 0 := by
  rintro ⟨A, h0, hle⟩
  have hz : A 0 = 0 := hle 0 le_rfl
  omega

/-- Benjamin–Quinn colored tiling formula with consistent negative boundary `A n = 0` for
`n < 0`. -/
theorem benjamin_quinn_repaired (a : ℕ → ℕ) (m : ℕ) {A : ℤ → ℕ}
    (h0 : A 0 = 1) (hneg : ∀ n < 0, A n = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n → A n = ∑ k ∈ Finset.Icc 1 m, a k * A (n - k)) (n : ℕ) :
    A n = #(Finpartition.coloredBoardTilings (boundedColorWeights m a) n) :=
  (benjamin_quinn_colored_tiling a m h0 hneg hrec).2 n

end BenjaminQuinnBoundaryErratum

/-! ### Item 5: Dropped Factor `2` in Proof of Corollary 3 (Section 4, line 519) -/

section JacobsthalProofErratum

/-- Concrete counterexample at `(n, k) = (2, 1)` showing $J_{n+k+1} \neq J_{n+1} J_{k+1} + J_n J_k$:
$J_4 = 5 \neq 4 = J_3 J_2 + J_2 J_1$. -/
theorem jacobsthal_proof_step_counterexample :
    Nat.jacobsthal (2 + 1 + 1) ≠
      Nat.jacobsthal (2 + 1) * Nat.jacobsthal (1 + 1) +
        Nat.jacobsthal 2 * Nat.jacobsthal 1 := by
  have h1 : Nat.jacobsthal 1 = 1 := Nat.jacobsthal_one
  have h2 : Nat.jacobsthal 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, Nat.jacobsthal_add_two, Nat.zero_add, h1,
      Nat.jacobsthal_zero]
  have h3 : Nat.jacobsthal (2 + 1) = 3 := by
    rw [show 2 + 1 = 1 + 2 by rfl, Nat.jacobsthal_add_two, show 1 + 1 = 2 by rfl, h2, h1]
  have h4 : Nat.jacobsthal (2 + 1 + 1) = 5 := by
    rw [show 2 + 1 + 1 = 2 + 2 by rfl, Nat.jacobsthal_add_two, h3, h2]
  rw [show 1 + 1 = 2 by rfl, h4, h3, h2, h1]
  norm_num

/-- Sharp shifted Jacobsthal addition identity:
$J_{n+k+1} = J_{n+1} J_{k+1} + 2 J_n J_k$ for all `n, k : ℕ`. -/
theorem jacobsthal_proof_step_repaired (n k : ℕ) :
    Nat.jacobsthal (n + k + 1) =
      Nat.jacobsthal (n + 1) * Nat.jacobsthal (k + 1) +
        2 * Nat.jacobsthal n * Nat.jacobsthal k := by
  rw [show n + k + 1 = n + (k + 1) by omega, jacobsthal_add_eq n (by omega), Nat.add_sub_cancel]

end JacobsthalProofErratum

end Papers.arxiv_2212_06734
