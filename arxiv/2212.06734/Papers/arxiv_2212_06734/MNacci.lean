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
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Multistep

/-!
# $m$-Nacci Numbers, Benjamin–Quinn Colored Tilings, and Terminal-Tile Bijection

Formalization of Sections 1 and 2 of Tomislav Došlić and Luka Podrug,
*Identities for full-history Horadam sequences* (`arXiv:2212.06734`), establishing the
combinatorial model of the $m$-nacci numbers $F_n^{(m)}$ via $\{1, \dots, m\}$-board tilings,
the bounded-order Benjamin–Quinn colored tiling theorem, specializations to Fibonacci, tribonacci,
tetranacci, `Nat.kBonacci`, `Nat.fibStep`, constant, and all-ones sequences, and both the
algebraic recurrence proof and explicit terminal-tile bijection proving
$F_n^{(m)} + F_{n-m-1}^{(m)} = 2 F_{n-1}^{(m)}$ for $n \ge m + 1$.

## Main declarations

- **Section 1 ($m$-nacci numbers, Benjamin–Quinn theorem, and special sequences)**:
  - `Papers.arxiv_2212_06734.mNacci`, `Papers.arxiv_2212_06734.mNacci_def`,
    `Papers.arxiv_2212_06734.mNacci_zero`, `Papers.arxiv_2212_06734.mNacci_of_neg`,
    `Papers.arxiv_2212_06734.mNacci_ofNat`, `Papers.arxiv_2212_06734.mNacci_eq_sum_Icc`,
    `Papers.arxiv_2212_06734.eq_mNacci_of_recurrence`.
  - `Papers.arxiv_2212_06734.boundedColorWeights`,
    `Papers.arxiv_2212_06734.boundedColorWeights_def`,
    `Papers.arxiv_2212_06734.benjamin_quinn_colored_tiling`.
  - `Papers.arxiv_2212_06734.mNacci_eq_coloredTilingCount`,
    `Papers.arxiv_2212_06734.mNacci_two_eq_fib`,
    `Papers.arxiv_2212_06734.constant_tiling_count`,
    `Papers.arxiv_2212_06734.all_ones_tiling_count`,
    `Papers.arxiv_2212_06734.mNacci_eq_kBonacci`,
    `Papers.arxiv_2212_06734.mNacci_eq_fibStep`,
    `Papers.arxiv_2212_06734.mNacci_three_eq_tribonacci`,
    `Papers.arxiv_2212_06734.mNacci_four_eq_tetranacci`.
- **Section 2 (Terminal-tile partition and combinatorial bijection)**:
  - `Papers.arxiv_2212_06734.terminalTileClass`,
    `Papers.arxiv_2212_06734.terminalTileClass_def`,
    `Papers.arxiv_2212_06734.mem_terminalTileClass`,
    `Papers.arxiv_2212_06734.disjoint_terminalTileClass`,
    `Papers.arxiv_2212_06734.boardTilings_eq_biUnion_terminalTileClass`,
    `Papers.arxiv_2212_06734.mNacci_eq_sum_card_terminalTileClass`,
    `Papers.arxiv_2212_06734.card_terminalTileClass_eq_mNacci`,
    `Papers.arxiv_2212_06734.card_terminalTileClass_one`,
    `Papers.arxiv_2212_06734.card_terminalTileClass_succ`,
    `Papers.arxiv_2212_06734.card_terminalTileClass_max`.
  - `Papers.arxiv_2212_06734.mem_boardWords_congr`,
    `Papers.arxiv_2212_06734.mem_boardWords_append_singleton`,
    `Papers.arxiv_2212_06734.card_part_last_boardTilingOfWord_append_singleton`,
    `Papers.arxiv_2212_06734.wordOfBoardTiling_eq_dropLast_append`,
    `Papers.arxiv_2212_06734.dropLast_wordOfBoardTiling_mem_boardWords`,
    `Papers.arxiv_2212_06734.mNacciBijection`,
    `Papers.arxiv_2212_06734.mNacci_add_sub_eq_two_mul_nat`,
    `Papers.arxiv_2212_06734.mNacci_add_sub_eq_two_mul`,
    `Papers.arxiv_2212_06734.mNacci_add_sub_eq_two_mul_algebraic`,
    `Papers.arxiv_2212_06734.mnacci_bijection_and_tiling_check`.

## Source correspondence

Corresponds to `main.tex` (lines 148–216 and 281–359):
- Section 1 (`\eqref{m-nacci recurence}`, lines 148–157): `mNacci`, `mNacci_zero`, `mNacci_of_neg`,
  `mNacci_eq_sum_Icc`, `eq_mNacci_of_recurrence`, `mNacci_eq_kBonacci`, `mNacci_eq_fibStep`.
- Theorem 1 (`\label{benq}`, lines 166–174): `boundedColorWeights`,
  `benjamin_quinn_colored_tiling`.
- Section 1 specializations (lines 176–216): `mNacci_eq_coloredTilingCount`, `mNacci_two_eq_fib`,
  `mNacci_three_eq_tribonacci`, `mNacci_four_eq_tetranacci`, `constant_tiling_count`,
  `all_ones_tiling_count` (together with `Finpartition.eq_coloredTilingCount_of_recurrence`).
- Section 2, Theorem 2 (`\label{BenjaminQiunnTheorem}`, lines 281–359):
  `mNacci_add_sub_eq_two_mul_algebraic`, `terminalTileClass`, `disjoint_terminalTileClass`,
  `boardTilings_eq_biUnion_terminalTileClass`, `mNacciBijection`,
  `mNacci_add_sub_eq_two_mul_nat`, `mNacci_add_sub_eq_two_mul`.

## Formalization Notes

- Theorem 1 (`\label{benq}`, line 170): the initial condition "$A_n = 0$ for $n \leq 0$" is a typo
  for "$n < 0$" (cf. $A_0 = 1$ in the same sentence and $S_k = 0$ for $k < 0$ in line 188).
- Section 1 (lines 184 and 195): eq. (1.2) indexes the weights as $a_{n-k}$ while Theorem 1 and
  the colored tiling model (lines 211–215) index the tile-length color counts as $a_k$; with
  $S_0 = 1$ and $a_k = 1$ for $k \ge 1$, the count for $n \ge 1$ is $2^{n-1}$ rather than $2^n$.
- Section 2 (lines 300 and 307): "$1 \geq i \geq m$" is a typo for "$1 \leq i \leq m$", and
  Theorem 2 inherits the standing assumption $m \ge 1$ from
  Section 1 (since at $m = 0, n = 1$ one has $F_1^{(0)} + F_0^{(0)} = 1 \neq 2 = 2 F_0^{(0)}$).
-/

@[expose] public section

namespace Papers.arxiv_2212_06734

open Finset PaperLib

/-! ### Section 1: $m$-Nacci Numbers, Benjamin–Quinn Theorem, and Specializations -/

section SectionOne

/-- The `n`-th `m`-nacci number $F_n^{(m)}$, defined combinatorially as the number of
`{1, ..., m}`-board tilings of `[n]` (`0` for `n < 0`). -/
noncomputable def mNacci (m : ℕ) (n : ℤ) : ℕ :=
  Finpartition.boardTilingCount (Set.Icc 1 m) n

/-- Definitional unfolding of `Papers.arxiv_2212_06734.mNacci`. -/
theorem mNacci_def (m : ℕ) (n : ℤ) :
    mNacci m n = Finpartition.boardTilingCount (Set.Icc 1 m) n := rfl

/-- Initial condition $F_0^{(m)} = 1$. -/
@[simp]
theorem mNacci_zero (m : ℕ) : mNacci m 0 = 1 :=
  Finpartition.boardTilingCount_zero (Set.Icc 1 m)

/-- Vanishing on negative indices: $F_n^{(m)} = 0$ for every `n < 0`. -/
theorem mNacci_of_neg (m : ℕ) {n : ℤ} (hn : n < 0) : mNacci m n = 0 :=
  Finpartition.boardTilingCount_of_neg hn

/-- On natural numbers `n : ℕ`, `mNacci m n` counts `{1, ..., m}`-board tilings of `[n]`. -/
@[simp]
theorem mNacci_ofNat (m n : ℕ) :
    mNacci m n = #(Finpartition.boardTilings (Set.Icc 1 m) n) :=
  Finpartition.boardTilingCount_ofNat (Set.Icc 1 m) n

/-- Defining `m`-nacci linear recurrence: for every `n : ℤ` with `1 ≤ n`,
$F_n^{(m)} = \sum_{k=1}^m F_{n-k}^{(m)}$. -/
theorem mNacci_eq_sum_Icc (m : ℕ) {n : ℤ} (hn : 1 ≤ n) :
    mNacci m n = ∑ k ∈ Finset.Icc 1 m, mNacci m (n - k) := by
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  have hS : ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) = Set.Icc 1 m := by
    ext x
    simp
  rw [mNacci_def, ← hS, Finpartition.boardTilingCount_finset_eq_sum h0 hn]
  simp only [mNacci_def, hS]

/-- Uniqueness of the `m`-nacci sequence from its initial conditions and recurrence. -/
theorem eq_mNacci_of_recurrence {m : ℕ} {F : ℤ → ℕ}
    (h0 : F 0 = 1) (hneg : ∀ n < 0, F n = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n → F n = ∑ k ∈ Finset.Icc 1 m, F (n - k)) :
    ∀ n : ℤ, F n = mNacci m n := by
  intro n
  rcases lt_or_ge n 0 with hn | hn
  · rw [hneg n hn, mNacci_of_neg m hn]
  · set k : ℕ := n.toNat
    have hkn : (k : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hkn]
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using h0
      · rw [hrec k (by omega), mNacci_eq_sum_Icc m (by omega)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases lt_or_ge ((k : ℤ) - j) 0 with hsub | hsub
        · rw [hneg _ hsub, mNacci_of_neg m hsub]
        · have hj1 := (Finset.mem_Icc.mp hj).1
          have hjk : j ≤ k := by omega
          rw [show (k : ℤ) - j = ((k - j : ℕ) : ℤ) by omega]
          exact ih (k - j) (by omega)

/-- Color multiplicity function truncated above `m`: tile length `k` admits `a k` colors for
`k ≤ m` and `0` colors for `k > m`. -/
def boundedColorWeights (m : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≤ m then a k else 0

/-- Definitional unfolding of `Papers.arxiv_2212_06734.boundedColorWeights`. -/
theorem boundedColorWeights_def (m : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    boundedColorWeights m a k = if k ≤ m then a k else 0 := rfl

/-- **Benjamin–Quinn colored tiling theorem**: any sequence `A : ℤ → ℕ` satisfying `A 0 = 1`,
`A n = 0` for `n < 0`, and $A_n = \sum_{k=1}^m a_k A_{n-k}$ for `1 ≤ n` equals the
`boundedColorWeights m a`-colored tiling count on `ℤ` and the cardinality of
`Finpartition.coloredBoardTilings (boundedColorWeights m a) n` for `n : ℕ`. -/
theorem benjamin_quinn_colored_tiling (a : ℕ → ℕ) (m : ℕ) {A : ℤ → ℕ}
    (h0 : A 0 = 1) (hneg : ∀ n < 0, A n = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n → A n = ∑ k ∈ Finset.Icc 1 m, a k * A (n - k)) :
    (∀ n : ℤ, A n = Finpartition.coloredTilingCount (boundedColorWeights m a) n) ∧
      (∀ n : ℕ, A n = #(Finpartition.coloredBoardTilings (boundedColorWeights m a) n)) := by
  have ha : ∀ k > m, boundedColorWeights m a k = 0 := fun k hk ↦ by
    rw [boundedColorWeights_def]
    split_ifs <;> omega
  have hrec' :
      ∀ n : ℤ, 1 ≤ n →
        A n = ∑ k ∈ Finset.Icc 1 m, boundedColorWeights m a k * A (n - k) := by
    intro n hn
    rw [hrec n hn]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [boundedColorWeights_def]
    split_ifs
    rfl
  have hZ : ∀ n : ℤ, A n = Finpartition.coloredTilingCount (boundedColorWeights m a) n :=
    Finpartition.eq_coloredTilingCount_of_recurrence_bounded ha h0 hneg hrec'
  refine ⟨hZ, fun n ↦ ?_⟩
  rw [hZ n, Finpartition.coloredTilingCount_ofNat]

/-- Specializing `benjamin_quinn_colored_tiling` to unit weights `1` on `1 ≤ k ≤ m` recovers
$F_n^{(m)}$ as a colored tiling count. -/
theorem mNacci_eq_coloredTilingCount (m : ℕ) (n : ℤ) :
    mNacci m n =
      Finpartition.coloredTilingCount (fun k ↦ if 1 ≤ k ∧ k ≤ m then 1 else 0) n := by
  let a : ℕ → ℕ := fun k ↦ if 1 ≤ k ∧ k ≤ m then 1 else 0
  have hrec : ∀ k : ℤ, 1 ≤ k → mNacci m k = ∑ j ∈ Finset.Icc 1 m, a j * mNacci m (k - j) := by
    intro k hk
    rw [mNacci_eq_sum_Icc m hk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    simp [a, hj1, hjm]
  have hbq :=
    (benjamin_quinn_colored_tiling a m (mNacci_zero m) (fun k hk ↦ mNacci_of_neg m hk) hrec).1 n
  have hweights : boundedColorWeights m a = a := by
    funext k
    rw [boundedColorWeights_def]
    dsimp [a]
    split_ifs <;> omega
  rwa [hweights] at hbq

/-- For `m = 2`, `mNacci 2 n` equals the shifted Fibonacci number `Nat.fib (n + 1)`. -/
theorem mNacci_two_eq_fib (n : ℕ) : mNacci 2 n = Nat.fib (n + 1) := by
  have hset : Set.Icc 1 2 = ({1, 2} : Set ℕ) := by
    ext k
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [mNacci_def, hset, Finpartition.boardTilingCount_one_two]

/-- Setting `a 1 = 1` and `a k = 0` for `k ≠ 1` produces the constant sequence `1` on `ℕ`. -/
theorem constant_tiling_count (n : ℕ) :
    Finpartition.coloredTilingCount (fun k ↦ if k = 1 then 1 else 0) n = 1 :=
  Finpartition.coloredTilingCount_singleton_one n

/-- Setting `a k = 1` for all `k ≥ 1` (and `0` at `k = 0`) produces `2 ^ (n - 1)` for `1 ≤ n`. -/
theorem all_ones_tiling_count :
    ∀ n : ℕ, 1 ≤ n →
      Finpartition.coloredTilingCount (fun k ↦ if 1 ≤ k then 1 else 0) n = 2 ^ (n - 1) := by
  intro n hn
  let a₁ : ℕ → ℕ := fun k ↦ if 1 ≤ k then 1 else 0
  have ha₁ : ∀ k, a₁ k = 0 ∨ a₁ k = 1 := fun k ↦ by
    dsimp [a₁]
    split_ifs <;> simp
  have ha₂ : ∀ k : ℕ, (1 : ℕ) = 0 ∨ (1 : ℕ) = 1 := fun _ ↦ Or.inr rfl
  have hset : {k | a₁ k = 1} = (Set.univ : Set ℕ) \ {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, a₁]
    by_cases hk : 1 ≤ k <;> simp [hk] <;> omega
  have huniv : {k : ℕ | (1 : ℕ) = 1} = Set.univ := by
    ext k
    simp
  rw [Finpartition.coloredTilingCount_eq_boardTilingCount ha₁, hset,
    Finpartition.boardTilingCount_diff_zero, ← huniv,
    ← Finpartition.coloredTilingCount_eq_boardTilingCount ha₂]
  exact Finpartition.coloredTilingCount_all_one hn

/-- Shifting indices by `m - 1` identifies `mNacci m n` (`1 ≤ m`, `n : ℕ`) with the canonical
`Nat.kBonacci m (n + m - 1)` sequence (`main.tex` lines 154–157). -/
theorem mNacci_eq_kBonacci {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    mNacci m n = Nat.kBonacci m (n + m - 1) := by
  let F : ℤ → ℕ := fun z ↦ if z < 0 then 0 else Nat.kBonacci m (z.toNat + m - 1)
  have h0 : F 0 = 1 := by
    simp [F, Nat.kBonacci_sub_one (by omega : 1 ≤ m)]
  have hneg : ∀ z < 0, F z = 0 := fun z hz ↦ by
    simp only [F]
    split_ifs
    rfl
  have hrec : ∀ z : ℤ, 1 ≤ z → F z = ∑ k ∈ Finset.Icc 1 m, F (z - k) := by
    intro z hz
    set q : ℕ := z.toNat
    have hqz : (q : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have hq1 : 1 ≤ q := by omega
    have hFz : F z = Nat.kBonacci m (q + m - 1) := by
      simp only [F]
      split_ifs <;> [omega; rfl]
    rw [hFz, Nat.kBonacci_eq_sum (by omega : 1 ≤ m) (by omega : m ≤ q + m - 1)]
    refine Finset.sum_bij (fun j _ ↦ q + m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨q + m - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [F]
      split_ifs with hsub
      · exact Nat.kBonacci_eq_zero_of_lt (by omega : j < m - 1)
      · rw [show (z - ↑(q + m - 1 - j)).toNat + m - 1 = j by omega]
  have hEq := eq_mNacci_of_recurrence h0 hneg hrec n
  simp only [F] at hEq
  split_ifs at hEq with hn0
  · omega
  · rw [← hEq, show ((n : ℤ).toNat + m - 1) = n + m - 1 by omega]

/-- Equivalence between `mNacci m n` (`1 ≤ m`, `n : ℕ`) and `Nat.fibStep m (n + 1)` from
`PaperLib.NumberTheory.FibonacciPolynomial.Multistep`. -/
theorem mNacci_eq_fibStep {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    mNacci m n = Nat.fibStep m (n + 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Nat.fibStep_one_left]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    induction n with
    | zero => exact mNacci_zero 1
    | succ k ih =>
      rw [Nat.cast_succ, mNacci_eq_sum_Icc 1 (by omega), Finset.Icc_self, Finset.sum_singleton]
      simpa using ih
  · rw [mNacci_eq_kBonacci (by omega : 1 ≤ m) n, Nat.fibStep_succ_eq_kBonacci hm2 n]

/-- For `m = 3`, `mNacci 3 n` equals the shifted tribonacci number `Nat.tribonacci (n + 2)`
(`main.tex` line 178). -/
theorem mNacci_three_eq_tribonacci (n : ℕ) : mNacci 3 n = Nat.tribonacci (n + 2) := by
  rw [mNacci_eq_kBonacci (by omega) n, show n + 3 - 1 = n + 2 by omega, Nat.tribonacci_def]

/-- For `m = 4`, `mNacci 4 n` equals the shifted tetranacci number `Nat.kBonacci 4 (n + 3)`. -/
theorem mNacci_four_eq_tetranacci (n : ℕ) : mNacci 4 n = Nat.kBonacci 4 (n + 3) := by
  rw [mNacci_eq_kBonacci (by omega) n, show n + 4 - 1 = n + 3 by omega]

end SectionOne

/-! ### Section 2: Terminal-Tile Partition and Combinatorial Bijection -/

section SectionTwo

/-- The class $\mathcal{T}_n^i$ of `{1, ..., m}`-board tilings of `[n]` whose terminal tile
(containing square `n`) has length `i`. -/
noncomputable def terminalTileClass (m n i : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  (Finpartition.boardTilings (Set.Icc 1 m) n).filter fun T ↦ #(T.part n) = i

/-- Definitional unfolding of `Papers.arxiv_2212_06734.terminalTileClass`. -/
theorem terminalTileClass_def (m n i : ℕ) :
    terminalTileClass m n i =
      (Finpartition.boardTilings (Set.Icc 1 m) n).filter fun T ↦ #(T.part n) = i := rfl

/-- Membership characterization for `Papers.arxiv_2212_06734.terminalTileClass`. -/
@[simp]
theorem mem_terminalTileClass {m n i : ℕ} {T : Finpartition (Finset.Icc 1 n)} :
    T ∈ terminalTileClass m n i ↔
      T ∈ Finpartition.boardTilings (Set.Icc 1 m) n ∧ #(T.part n) = i := by
  rw [terminalTileClass_def, Finset.mem_filter]

/-- Distinct terminal tile lengths yield disjoint classes `terminalTileClass m n i`. -/
theorem disjoint_terminalTileClass (m n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (terminalTileClass m n i) (terminalTileClass m n j) := by
  rw [Finset.disjoint_left]
  intro T hi hj
  rw [mem_terminalTileClass] at hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- For `1 ≤ n`, `boardTilings (Set.Icc 1 m) n` decomposes as the union of
`terminalTileClass m n i` over `i ∈ Finset.Icc 1 m`. -/
theorem boardTilings_eq_biUnion_terminalTileClass (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Finpartition.boardTilings (Set.Icc 1 m) n =
      (Finset.Icc 1 m).biUnion (terminalTileClass m n) := by
  ext T
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_terminalTileClass]
  refine ⟨fun hT ↦ ?_, fun ⟨i, _, hT, _⟩ ↦ hT⟩
  have hBT := Finpartition.mem_boardTilings.mp hT
  have hlast := (Finpartition.card_part_last_mem_and_bounds hBT hn).1
  rw [Set.mem_Icc] at hlast
  exact ⟨#(T.part n), hlast, hT, rfl⟩

/-- Partitioning `{1, ..., m}`-board tilings of `[n]` by terminal tile length yields
$F_n^{(m)} = \sum_{i=1}^m |\mathcal{T}_n^i|$ for `1 ≤ n`. -/
theorem mNacci_eq_sum_card_terminalTileClass (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    mNacci m n = ∑ i ∈ Finset.Icc 1 m, #(terminalTileClass m n i) := by
  rw [mNacci_ofNat, boardTilings_eq_biUnion_terminalTileClass m hn, Finset.card_biUnion]
  intro i _ j _ hij
  exact disjoint_terminalTileClass m n hij

/-- Transporting `Finpartition.boardWords Λ a` membership across an equality `a = b` without
rewriting dependent partition types in context. -/
theorem mem_boardWords_congr {Λ : Set ℕ} {a b : ℕ} (h : a = b) {w : List ℕ}
    (hw : w ∈ Finpartition.boardWords Λ a) : w ∈ Finpartition.boardWords Λ b :=
  h ▸ hw

/-- Appending a terminal tile `[i]` (`1 ≤ i ≤ N`, `i ∈ Λ`) to a board word of `[N - i]` yields a
board word of `[N]`. -/
theorem mem_boardWords_append_singleton {Λ : Set ℕ} {N i : ℕ} {u : List ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ N) (hiΛ : i ∈ Λ) (hu : u ∈ Finpartition.boardWords Λ (N - i)) :
    u ++ [i] ∈ Finpartition.boardWords Λ N := by
  rw [Finpartition.mem_boardWords]
  rcases Finpartition.mem_boardWords.mp hu with ⟨hsum, hmem⟩
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [List.sum_append, List.sum_singleton, hsum, Nat.sub_add_cancel hiN]
  · simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hmem l hl
    · exact ⟨hi1, hiΛ⟩

/-- The terminal block of `Finpartition.boardTilingOfWord N (u ++ [i])` has length `i`. -/
theorem card_part_last_boardTilingOfWord_append_singleton {Λ : Set ℕ} {N i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ N) {u : List ℕ} (hu : u ∈ Finpartition.boardWords Λ (N - i)) :
    #((Finpartition.boardTilingOfWord N (u ++ [i])).part N) = i := by
  have hu_univ : u ++ [i] ∈ Finpartition.boardWords Set.univ N :=
    mem_boardWords_append_singleton hi1 hiN trivial
      (Finpartition.boardWords_mono (Set.subset_univ _) _ hu)
  have hpart :
      Finset.Icc (u.sum + 1) (u.sum + i) ∈
        (Finpartition.boardTilingOfWord N (u ++ [i])).parts :=
    (Finpartition.mem_parts_boardTilingOfWord_iff hu_univ).mpr ⟨u, i, [], rfl, rfl⟩
  have husum : u.sum = N - i := (Finpartition.mem_boardWords.mp hu).1
  have hNmem : N ∈ Finset.Icc (u.sum + 1) (u.sum + i) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finpartition.part_eq_of_mem _ hpart hNmem, Nat.card_Icc]
  omega

/-- Every `Λ`-board tiling `T` of `[N]` (`1 ≤ N`) splits its length word at the terminal tile:
`wordOfBoardTiling T = (wordOfBoardTiling T).dropLast ++ [#(T.part N)]`. -/
theorem wordOfBoardTiling_eq_dropLast_append {Λ : Set ℕ} {N : ℕ}
    {T : Finpartition (Finset.Icc 1 N)} (hT : T.IsBoardTiling Λ) (hN : 1 ≤ N) :
    Finpartition.wordOfBoardTiling T =
      (Finpartition.wordOfBoardTiling T).dropLast ++ [#(T.part N)] := by
  have hBT_rev := Finpartition.isBoardTiling_reverseBoard_iff.mpr hT
  have hcons := Finpartition.wordOfBoardTiling_eq_cons_tail hBT_rev hN
  have hrev := Finpartition.wordOfBoardTiling_reverseBoard (hT.mono (Set.subset_univ _))
  have hcard := Finpartition.card_part_reverseBoard T (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
  rw [show N + 1 - N = 1 by omega] at hcard
  rw [hrev, hcard] at hcons
  simpa using congrArg List.reverse hcons

/-- Dropping the terminal tile length from `wordOfBoardTiling T` yields a board word of
`[N - #(T.part N)]`. -/
theorem dropLast_wordOfBoardTiling_mem_boardWords {Λ : Set ℕ} {N : ℕ}
    {T : Finpartition (Finset.Icc 1 N)} (hT : T.IsBoardTiling Λ) (hN : 1 ≤ N) :
    (Finpartition.wordOfBoardTiling T).dropLast ∈ Finpartition.boardWords Λ (N - #(T.part N)) := by
  have hw := Finpartition.wordOfBoardTiling_mem_boardWords hT
  have hsplit := wordOfBoardTiling_eq_dropLast_append hT hN
  have hle : #(T.part N) ≤ N := (Finpartition.card_part_last_mem_and_bounds hT hN).2.2
  rw [hsplit, Finpartition.mem_boardWords] at hw
  rw [Finpartition.mem_boardWords]
  refine ⟨?_, fun l hl ↦ hw.2 l (List.mem_append_left _ hl)⟩
  have hsum := hw.1
  rw [List.sum_append, List.sum_singleton] at hsum
  omega

/-- Each terminal-tile class `terminalTileClass m n i` (`1 ≤ i ≤ m`, `i ≤ n`) has cardinality
$F_{n-i}^{(m)}$. -/
theorem card_terminalTileClass_eq_mNacci {m n i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hin : i ≤ n) :
    #(terminalTileClass m n i) = mNacci m (n - i) := by
  have hn1 : 1 ≤ n := le_trans hi1 hin
  rw [show (n : ℤ) - i = ((n - i : ℕ) : ℤ) by omega, mNacci_ofNat,
    Finpartition.card_boardTilings_eq_card_boardWords]
  refine Finset.card_bij (fun T _ ↦ (Finpartition.wordOfBoardTiling T).dropLast) ?_ ?_ ?_
  · intro T hT
    rcases mem_terminalTileClass.mp hT with ⟨hBT, hcard⟩
    exact mem_boardWords_congr (by rw [hcard])
      (dropLast_wordOfBoardTiling_mem_boardWords (Finpartition.mem_boardTilings.mp hBT) hn1)
  · intro T₁ hT₁ T₂ hT₂ hdrop
    rcases mem_terminalTileClass.mp hT₁ with ⟨hBT₁, hcard₁⟩
    rcases mem_terminalTileClass.mp hT₂ with ⟨hBT₂, hcard₂⟩
    have hIso₁ := Finpartition.mem_boardTilings.mp hBT₁
    have hIso₂ := Finpartition.mem_boardTilings.mp hBT₂
    have hwEq : Finpartition.wordOfBoardTiling T₁ = Finpartition.wordOfBoardTiling T₂ := by
      rw [wordOfBoardTiling_eq_dropLast_append hIso₁ hn1,
        wordOfBoardTiling_eq_dropLast_append hIso₂ hn1, hcard₁, hcard₂, hdrop]
    rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hIso₁,
      ← Finpartition.boardTilingOfWord_wordOfBoardTiling hIso₂, hwEq]
  · intro u hu
    have hw : u ++ [i] ∈ Finpartition.boardWords (Set.Icc 1 m) n :=
      mem_boardWords_append_singleton hi1 hin (Set.mem_Icc.mpr ⟨hi1, him⟩) hu
    refine ⟨Finpartition.boardTilingOfWord n (u ++ [i]), mem_terminalTileClass.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finpartition.boardTilingOfWord_mem_boardTilings hw
    · exact card_part_last_boardTilingOfWord_append_singleton hi1 hin hu
    · rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw]
      simp

/-- Bijection cardinality $|\mathcal{T}_n^1| = F_{n-1}^{(m)}$ for `1 ≤ m` and `1 ≤ n`. -/
theorem card_terminalTileClass_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    #(terminalTileClass m n 1) = mNacci m (n - 1) := by
  simpa using card_terminalTileClass_eq_mNacci le_rfl hm hn

/-- Bijection cardinality $|\mathcal{T}_n^{i+1}| = |\mathcal{T}_{n-1}^i|$ for
`1 ≤ i`, `i + 1 ≤ m`, and `i + 1 ≤ n`. -/
theorem card_terminalTileClass_succ {m n i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m)
    (hin : i + 1 ≤ n) :
    #(terminalTileClass m n (i + 1)) = #(terminalTileClass m (n - 1) i) := by
  rw [card_terminalTileClass_eq_mNacci (by omega) him hin,
    card_terminalTileClass_eq_mNacci hi (by omega) (by omega)]
  have hsub : (n : ℤ) - ((i + 1 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
  rw [hsub]

/-- Bijection cardinality $|\mathcal{T}_{n-1}^m| = F_{n-m-1}^{(m)}$ for `1 ≤ m` and
`m + 1 ≤ n`. -/
theorem card_terminalTileClass_max {m n : ℕ} (hm : 1 ≤ m) (hn : m + 1 ≤ n) :
    #(terminalTileClass m (n - 1) m) = mNacci m (n - m - 1) := by
  rw [card_terminalTileClass_eq_mNacci hm le_rfl (by omega)]
  have hsub : ((n - 1 : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) - (m : ℤ) - 1 := by omega
  rw [hsub]

/-- Explicit terminal-tile bijection between $\mathcal{G}_n \sqcup \mathcal{G}_{n-m-1}$ and
$\mathcal{G}_{n-1} \times \{0, 1\}$:
- tilings of `[n]` ending with a monomer (`1`) map to `(T_{n-1}, false)`;
- tilings of `[n]` ending with an `i`-mer (`2 ≤ i ≤ m`) replace the terminal `i`-mer by an
  `(i - 1)`-mer and map to `(T_{n-1}, true)`;
- tilings of `[n - m - 1]` append a terminal `m`-mer and map to `(T_{n-1}, true)`. -/
noncomputable def mNacciBijection (m n : ℕ) (hm : 1 ≤ m) (hn : m + 1 ≤ n) :
    {T : Finpartition (Finset.Icc 1 n) // T ∈ Finpartition.boardTilings (Set.Icc 1 m) n} ⊕
      {T' : Finpartition (Finset.Icc 1 (n - m - 1)) //
        T' ∈ Finpartition.boardTilings (Set.Icc 1 m) (n - m - 1)} ≃
      {T : Finpartition (Finset.Icc 1 (n - 1)) //
        T ∈ Finpartition.boardTilings (Set.Icc 1 m) (n - 1)} × Bool where
  toFun
    | Sum.inl T =>
      let i := #(T.1.part n)
      let u := (Finpartition.wordOfBoardTiling T.1).dropLast
      if hi1 : i = 1 then
        (⟨Finpartition.boardTilingOfWord (n - 1) u, by
          have hBT := Finpartition.mem_boardTilings.mp T.2
          have hu := dropLast_wordOfBoardTiling_mem_boardWords hBT (by omega)
          exact Finpartition.boardTilingOfWord_mem_boardTilings
            (mem_boardWords_congr (by rw [show #(T.1.part n) = 1 from hi1]) hu)⟩, false)
      else
        (⟨Finpartition.boardTilingOfWord (n - 1) (u ++ [i - 1]), by
          have hBT := Finpartition.mem_boardTilings.mp T.2
          have hbounds := Finpartition.card_part_last_mem_and_bounds hBT (by omega)
          have him : i ≤ m := (Set.mem_Icc.mp hbounds.1).2
          have hi2 : 2 ≤ i := by omega
          have hu := mem_boardWords_congr (show n - i = (n - 1) - (i - 1) by omega)
            (dropLast_wordOfBoardTiling_mem_boardWords hBT (by omega))
          exact Finpartition.boardTilingOfWord_mem_boardTilings
            (mem_boardWords_append_singleton (by omega) (by omega)
              (Set.mem_Icc.mpr ⟨by omega, by omega⟩) hu)⟩, true)
    | Sum.inr T' =>
      let w' := Finpartition.wordOfBoardTiling T'.1
      (⟨Finpartition.boardTilingOfWord (n - 1) (w' ++ [m]), by
        have hw' := mem_boardWords_congr (show n - m - 1 = (n - 1) - m by omega)
          (Finpartition.wordOfBoardTiling_mem_boardWords (Finpartition.mem_boardTilings.mp T'.2))
        exact Finpartition.boardTilingOfWord_mem_boardTilings
          (mem_boardWords_append_singleton hm (by omega) (Set.mem_Icc.mpr ⟨hm, le_rfl⟩) hw')⟩,
        true)
  invFun
    | (S, false) =>
      Sum.inl ⟨Finpartition.boardTilingOfWord n (Finpartition.wordOfBoardTiling S.1 ++ [1]), by
        have hw := Finpartition.wordOfBoardTiling_mem_boardWords
          (Finpartition.mem_boardTilings.mp S.2)
        exact Finpartition.boardTilingOfWord_mem_boardTilings
          (mem_boardWords_append_singleton le_rfl (by omega)
            (Set.mem_Icc.mpr ⟨le_rfl, hm⟩) hw)⟩
    | (S, true) =>
      let j := #(S.1.part (n - 1))
      let u := (Finpartition.wordOfBoardTiling S.1).dropLast
      if hjm : j = m then
        Sum.inr ⟨Finpartition.boardTilingOfWord (n - m - 1) u, by
          have hBT := Finpartition.mem_boardTilings.mp S.2
          have hu := mem_boardWords_congr
            (show (n - 1) - #(S.1.part (n - 1)) = n - m - 1 by
              change #(S.1.part (n - 1)) = m at hjm
              omega)
            (dropLast_wordOfBoardTiling_mem_boardWords hBT (by omega))
          exact Finpartition.boardTilingOfWord_mem_boardTilings hu⟩
      else
        Sum.inl ⟨Finpartition.boardTilingOfWord n (u ++ [j + 1]), by
          have hBT := Finpartition.mem_boardTilings.mp S.2
          have hbounds := Finpartition.card_part_last_mem_and_bounds hBT (by omega)
          have hjm_le : j ≤ m := (Set.mem_Icc.mp hbounds.1).2
          have hjm_lt : j < m := lt_of_le_of_ne hjm_le hjm
          have hu := mem_boardWords_congr (show (n - 1) - j = n - (j + 1) by omega)
            (dropLast_wordOfBoardTiling_mem_boardWords hBT (by omega))
          exact Finpartition.boardTilingOfWord_mem_boardTilings
            (mem_boardWords_append_singleton (by omega) (by omega)
              (Set.mem_Icc.mpr ⟨by omega, by omega⟩) hu)⟩
  left_inv x := by
    rcases x with T | T'
    · have hBT := Finpartition.mem_boardTilings.mp T.2
      have hbounds := Finpartition.card_part_last_mem_and_bounds hBT (by omega)
      have him : #(T.1.part n) ≤ m := (Set.mem_Icc.mp hbounds.1).2
      have hu := dropLast_wordOfBoardTiling_mem_boardWords hBT (by omega)
      dsimp only
      split_ifs with hi1
      · dsimp only
        congr 1
        apply Subtype.ext
        dsimp only
        have hu1 := mem_boardWords_congr (show n - #(T.1.part n) = n - 1 by rw [hi1]) hu
        rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hu1,
          show [1] = [#(T.1.part n)] by rw [hi1],
          ← wordOfBoardTiling_eq_dropLast_append hBT (by omega),
          Finpartition.boardTilingOfWord_wordOfBoardTiling hBT]
      · dsimp only
        have hu' := mem_boardWords_congr
          (show n - #(T.1.part n) = (n - 1) - (#(T.1.part n) - 1) by omega) hu
        have hcard :
            #((Finpartition.boardTilingOfWord (n - 1)
                ((Finpartition.wordOfBoardTiling T.1).dropLast ++ [#(T.1.part n) - 1])).part
                (n - 1)) = #(T.1.part n) - 1 :=
          card_part_last_boardTilingOfWord_append_singleton (by omega) (by omega) hu'
        split_ifs with hjm
        · exfalso
          rw [hcard] at hjm
          omega
        · congr 1
          apply Subtype.ext
          dsimp only
          have hw :
              (Finpartition.wordOfBoardTiling T.1).dropLast ++ [#(T.1.part n) - 1] ∈
                Finpartition.boardWords (Set.Icc 1 m) (n - 1) :=
            mem_boardWords_append_singleton (by omega) (by omega)
              (Set.mem_Icc.mpr ⟨by omega, by omega⟩) hu'
          rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw, hcard,
            show #(T.1.part n) - 1 + 1 = #(T.1.part n) by omega]
          simp only [List.dropLast_concat]
          rw [← wordOfBoardTiling_eq_dropLast_append hBT (by omega),
            Finpartition.boardTilingOfWord_wordOfBoardTiling hBT]
    · have hBT' := Finpartition.mem_boardTilings.mp T'.2
      have hw' := Finpartition.wordOfBoardTiling_mem_boardWords hBT'
      have hw'_sub := mem_boardWords_congr (show n - m - 1 = (n - 1) - m by omega) hw'
      have hcard :
          #((Finpartition.boardTilingOfWord (n - 1)
              (Finpartition.wordOfBoardTiling T'.1 ++ [m])).part (n - 1)) = m :=
        card_part_last_boardTilingOfWord_append_singleton hm (by omega) hw'_sub
      dsimp only
      split_ifs
      congr 1
      apply Subtype.ext
      dsimp only
      have hw_append :
          Finpartition.wordOfBoardTiling T'.1 ++ [m] ∈
            Finpartition.boardWords (Set.Icc 1 m) (n - 1) :=
        mem_boardWords_append_singleton hm (by omega) (Set.mem_Icc.mpr ⟨hm, le_rfl⟩) hw'_sub
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw_append]
      simp only [List.dropLast_concat]
      exact Finpartition.boardTilingOfWord_wordOfBoardTiling hBT'
  right_inv y := by
    rcases y with ⟨S, b⟩
    have hBT := Finpartition.mem_boardTilings.mp S.2
    have hw := Finpartition.wordOfBoardTiling_mem_boardWords hBT
    cases b with
    | false =>
      have hcard :
          #((Finpartition.boardTilingOfWord n
              (Finpartition.wordOfBoardTiling S.1 ++ [1])).part n) = 1 :=
        card_part_last_boardTilingOfWord_append_singleton le_rfl (by omega) hw
      dsimp only
      split_ifs
      refine Prod.ext (Subtype.ext ?_) rfl
      dsimp only
      have hw1 :
          Finpartition.wordOfBoardTiling S.1 ++ [1] ∈
            Finpartition.boardWords (Set.Icc 1 m) n :=
        mem_boardWords_append_singleton le_rfl (by omega) (Set.mem_Icc.mpr ⟨le_rfl, hm⟩) hw
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw1]
      simp only [List.dropLast_concat]
      exact Finpartition.boardTilingOfWord_wordOfBoardTiling hBT
    | true =>
      have hbounds := Finpartition.card_part_last_mem_and_bounds hBT (by omega)
      have hjm1 : 1 ≤ #(S.1.part (n - 1)) := hbounds.2.1
      have hjm_le : #(S.1.part (n - 1)) ≤ m := (Set.mem_Icc.mp hbounds.1).2
      have hu := dropLast_wordOfBoardTiling_mem_boardWords hBT (by omega)
      dsimp only
      split_ifs with hjm
      · dsimp only
        refine Prod.ext (Subtype.ext ?_) rfl
        dsimp only
        have hu' := mem_boardWords_congr
          (show (n - 1) - #(S.1.part (n - 1)) = n - m - 1 by omega) hu
        rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hu',
          show [m] = [#(S.1.part (n - 1))] by rw [hjm],
          ← wordOfBoardTiling_eq_dropLast_append hBT (by omega),
          Finpartition.boardTilingOfWord_wordOfBoardTiling hBT]
      · have hu' := mem_boardWords_congr
          (show (n - 1) - #(S.1.part (n - 1)) = n - (#(S.1.part (n - 1)) + 1) by omega) hu
        have hcard :
            #((Finpartition.boardTilingOfWord n
                ((Finpartition.wordOfBoardTiling S.1).dropLast ++
                  [#(S.1.part (n - 1)) + 1])).part n) = #(S.1.part (n - 1)) + 1 :=
          card_part_last_boardTilingOfWord_append_singleton (by omega) (by omega) hu'
        dsimp only
        split_ifs with hi1
        · exfalso
          rw [hcard] at hi1
          omega
        · refine Prod.ext (Subtype.ext ?_) rfl
          dsimp only
          have hw' :
              (Finpartition.wordOfBoardTiling S.1).dropLast ++ [#(S.1.part (n - 1)) + 1] ∈
                Finpartition.boardWords (Set.Icc 1 m) n :=
            mem_boardWords_append_singleton (by omega) (by omega)
              (Set.mem_Icc.mpr ⟨by omega, by omega⟩) hu'
          rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw', hcard,
            show #(S.1.part (n - 1)) + 1 - 1 = #(S.1.part (n - 1)) by omega]
          simp only [List.dropLast_concat]
          rw [← wordOfBoardTiling_eq_dropLast_append hBT (by omega),
            Finpartition.boardTilingOfWord_wordOfBoardTiling hBT]

/-- Combinatorial `m`-nacci doubling identity on `ℕ`, proved from `mNacciBijection` via
`Fintype.card_congr`: $F_n^{(m)} + F_{n-m-1}^{(m)} = 2 F_{n-1}^{(m)}$ for `1 ≤ m` and
`m + 1 ≤ n`. -/
theorem mNacci_add_sub_eq_two_mul_nat {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : m + 1 ≤ n) :
    mNacci m n + mNacci m (n - m - 1) = 2 * mNacci m (n - 1) := by
  have hcard := Fintype.card_congr (mNacciBijection m n hm hn)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hcard
  rw [show (n : ℤ) - m - 1 = ((n - m - 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    mNacci_ofNat, mNacci_ofNat, mNacci_ofNat, hcard, mul_comm _ 2]

/-- Integer-indexed combinatorial `m`-nacci doubling identity: for `1 ≤ m` and `(m : ℤ) + 1 ≤ n`,
$F_n^{(m)} + F_{n-m-1}^{(m)} = 2 F_{n-1}^{(m)}$. -/
theorem mNacci_add_sub_eq_two_mul {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : (m : ℤ) + 1 ≤ n) :
    mNacci m n + mNacci m (n - m - 1) = 2 * mNacci m (n - 1) := by
  set k : ℕ := n.toNat
  have hkn : (k : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hk : m + 1 ≤ k := by omega
  rw [← hkn]
  exact mNacci_add_sub_eq_two_mul_nat hm hk

/-- Direct algebraic derivation of the `m`-nacci doubling identity from the defining recurrence
`mNacci_eq_sum_Icc` (`main.tex` lines 290–296): for `1 ≤ m` and `(m : ℤ) + 1 ≤ n`,
$F_n^{(m)} + F_{n-m-1}^{(m)} = 2 F_{n-1}^{(m)}$. -/
theorem mNacci_add_sub_eq_two_mul_algebraic {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : (m : ℤ) + 1 ≤ n) :
    mNacci m n + mNacci m (n - m - 1) = 2 * mNacci m (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hIcc1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem1 : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
  have hIccm : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmemm : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  have hshift :
      ∑ k ∈ Finset.Icc 2 m, mNacci m (n - k) =
        ∑ j ∈ Finset.Icc 1 (m - 1), mNacci m (n - 1 - j) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show n - (k : ℤ) = n - 1 - ((k - 1 : ℕ) : ℤ) by omega]
  have hrec_n :
      mNacci m n = mNacci m (n - 1) + ∑ j ∈ Finset.Icc 1 (m - 1), mNacci m (n - 1 - j) := by
    rw [mNacci_eq_sum_Icc m hn1, hIcc1, Finset.sum_insert hnotmem1, Nat.cast_one, hshift]
  have hrec_nm1 :
      mNacci m (n - 1) =
        (∑ j ∈ Finset.Icc 1 (m - 1), mNacci m (n - 1 - j)) + mNacci m (n - m - 1) := by
    rw [mNacci_eq_sum_Icc m hnm1, hIccm, Finset.sum_insert hnotmemm,
      show n - 1 - (m : ℤ) = n - m - 1 by omega, add_comm]
  omega

/-- Non-vacuous concrete check of the `m`-nacci doubling identity at `(m, n) = (3, 5)` and the
bounded-order Benjamin–Quinn colored tiling count with Pell weights `a 1 = 2`, `a 2 = 1` at
board lengths `2` and `3`. -/
theorem mnacci_bijection_and_tiling_check :
    mNacci 3 5 + mNacci 3 (5 - 3 - 1) = 2 * mNacci 3 (5 - 1) ∧
      Finpartition.coloredTilingCount
        (boundedColorWeights 2 (fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0)) 2 = 5 ∧
      Finpartition.coloredTilingCount
        (boundedColorWeights 2 (fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0)) 3 = 12 := by
  refine ⟨mNacci_add_sub_eq_two_mul (by decide : 1 ≤ 3) (by decide : (3 : ℤ) + 1 ≤ 5), ?_⟩
  let a : ℕ → ℕ := fun k ↦ if k = 1 then 2 else if k = 2 then 1 else 0
  let P : ℕ → ℕ :=
    fun n ↦ (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, 0) (fun _ p ↦ (2 * p.1 + p.2, p.1)) n).1
  let A : ℤ → ℕ := fun z ↦ if z < 0 then 0 else P z.toNat
  have hP0 : P 0 = 1 := rfl
  have hP1 : P 1 = 2 := rfl
  have hP2 : ∀ k : ℕ, P (k + 2) = 2 * P (k + 1) + P k := fun _ ↦ rfl
  have h0 : A 0 = 1 := rfl
  have hneg : ∀ z < 0, A z = 0 := fun z hz ↦ by
    simp only [A, hz, ↓reduceIte]
  have hrec : ∀ z : ℤ, 1 ≤ z → A z = ∑ k ∈ Finset.Icc 1 2, a k * A (z - k) := by
    intro z hz
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have ha1 : a 1 = 2 := by simp [a]
    have ha2 : a 2 = 1 := by simp [a]
    rw [ha1, ha2, one_mul, Nat.cast_one, Nat.cast_two]
    set q : ℕ := z.toNat
    have hqz : (q : ℤ) = z := Int.toNat_of_nonneg (by omega)
    rcases q with _ | _ | r
    · omega
    · have hA1 : A z = P 1 := by
        simp only [A, show ¬ z < 0 by omega, ↓reduceIte, show z.toNat = 1 by omega]
      have hAz1 : A (z - 1) = P 0 := by
        simp only [A, show ¬ z - 1 < 0 by omega, ↓reduceIte, show (z - 1).toNat = 0 by omega]
      have hAz2 : A (z - 2) = 0 := hneg (z - 2) (by omega)
      rw [hA1, hAz1, hAz2, hP1, hP0]
    · have hAr2 : A z = P (r + 2) := by
        simp only [A, show ¬ z < 0 by omega, ↓reduceIte, show z.toNat = r + 2 by omega]
      have hAr1 : A (z - 1) = P (r + 1) := by
        simp only [A, show ¬ z - 1 < 0 by omega, ↓reduceIte, show (z - 1).toNat = r + 1 by omega]
      have hAr0 : A (z - 2) = P r := by
        simp only [A, show ¬ z - 2 < 0 by omega, ↓reduceIte, show (z - 2).toNat = r by omega]
      rw [hAr2, hAr1, hAr0, hP2 r]
  have hbq := (benjamin_quinn_colored_tiling a 2 h0 hneg hrec).1
  have h2 : Finpartition.coloredTilingCount (boundedColorWeights 2 a) 2 = 5 := by
    rw [← hbq 2]
    rfl
  have h3 : Finpartition.coloredTilingCount (boundedColorWeights 2 a) 3 = 12 := by
    rw [← hbq 3]
    rfl
  exact ⟨h2, h3⟩

end SectionTwo

end Papers.arxiv_2212_06734
