module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.ArbitraryEquilibria

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Classification of Equilibrium Intervals and First-Stage Block Isolation

This module formalizes the interval-block decomposition and first-stage deterministic block
isolation from Appendix 6.3.1 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple
equilibria and cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms.

Note on upper default in transition indices: in `\eqref{def:li-+}` and `\eqref{def:li+-}` (lines
1260--1277), when $\{j > i : j \in I^\mp\}$ is empty, setting the fallback value to
$\lfloor j_0 / 2 \rfloor = i_0 + 1$ (`j₀ / 2`, matching the fourth iterate of Ricker's map on line
1321 where $j_0 = 8, i_0 = 3, m_4 = 4 = j_0 / 2$) ensures that a terminal $I^-$ block
$[2 m_{2s+1}, 2 m_{2s+2})$ has positive length whenever the odd-indexed equilibria end in $I^-$.

## Main declarations

* `Papers.«arxiv-2208.08980».nextMinusIdx`, `Papers.«arxiv-2208.08980».nextPlusIdx`,
  `Papers.«arxiv-2208.08980».blockBound`, `Papers.«arxiv-2208.08980».numCircBlocks`: alternating
  $I^+ / I^-$ transition indices $l_{+-}, l_{-+}$, block boundary sequence $(m_k)_{k \in
  \mathbb{N}}$, and circulation-block count $s_0$.
* `Papers.«arxiv-2208.08980».circBlockM`, `Papers.«arxiv-2208.08980».circBlockR`,
  `Papers.«arxiv-2208.08980».circBlockK`, `Papers.«arxiv-2208.08980».circBlockKtop`,
  `Papers.«arxiv-2208.08980».isAdmissibleArbEquilibria_circBlock`: index-shifted admissibility
  transfer for each circulation block $\mathcal{V}_{2s+1}$.
* `Papers.«arxiv-2208.08980».firstStageAlpha`,
  `Papers.«arxiv-2208.08980».mapsTo_circBlock_of_gt_firstStageAlpha`,
  `Papers.«arxiv-2208.08980».mem_block_partition`: first-stage control threshold
  $\alpha^{(1)} \in (\bar{L}/(\bar{L} + 1), 1)$ isolating all blocks and partitioning
  $(K_0, K_{j_0})$.
* `Papers.«arxiv-2208.08980».tendsto_prefix_block`,
  `Papers.«arxiv-2208.08980».tendsto_tail_block`: unconditional no-circulation convergence to
  equilibria on the initial prefix $\mathcal{V}_0$ and terminal tail $\tilde{\mathcal{V}}$.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:li-+}`, `\eqref{def:li+-}` (lines 1258--1277): `nextMinusIdx`, `nextPlusIdx`.
  * `\eqref{def:mathcalV}`, `\eqref{def:mathcalVs}` (lines 1280--1333): `blockBound`,
    `numCircBlocks`, `mem_block_partition`, `firstStageAlpha`,
    `mapsTo_circBlock_of_gt_firstStageAlpha`, `tendsto_prefix_block`, `tendsto_tail_block`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Transition Indices and Block Boundary Sequence -/

/-- Next index $l_{+-}(i)$ strictly above $i$ belonging to $I^-$, defaulting to $j_0 / 2$ when no
such index exists. -/
noncomputable def nextMinusIdx (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) : ℕ :=
  let S := (iMinusSet j₀ Lminus Lplus).filter (i < ·)
  if h : S.Nonempty then S.min' h else j₀ / 2

/-- Unapplied definitional unfolding of `nextMinusIdx`. -/
lemma nextMinusIdx_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    nextMinusIdx j₀ Lminus Lplus = fun i ↦
      let S := (iMinusSet j₀ Lminus Lplus).filter (i < ·)
      if h : S.Nonempty then S.min' h else j₀ / 2 := by rfl

@[simp, grind =]
lemma nextMinusIdx_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) :
    nextMinusIdx j₀ Lminus Lplus i =
      let S := (iMinusSet j₀ Lminus Lplus).filter (i < ·)
      if h : S.Nonempty then S.min' h else j₀ / 2 := by rfl

/-- Next index $l_{-+}(i)$ strictly above $i$ belonging to $I^+$, defaulting to $j_0 / 2$ when no
such index exists. -/
noncomputable def nextPlusIdx (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) : ℕ :=
  let S := (iPlusSet j₀ Lminus Lplus).filter (i < ·)
  if h : S.Nonempty then S.min' h else j₀ / 2

/-- Unapplied definitional unfolding of `nextPlusIdx`. -/
lemma nextPlusIdx_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    nextPlusIdx j₀ Lminus Lplus = fun i ↦
      let S := (iPlusSet j₀ Lminus Lplus).filter (i < ·)
      if h : S.Nonempty then S.min' h else j₀ / 2 := by rfl

@[simp, grind =]
lemma nextPlusIdx_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) :
    nextPlusIdx j₀ Lminus Lplus i =
      let S := (iPlusSet j₀ Lminus Lplus).filter (i < ·)
      if h : S.Nonempty then S.min' h else j₀ / 2 := by rfl

/-- Upper bound `nextMinusIdx j₀ Lminus Lplus i ≤ j₀ / 2`. -/
lemma nextMinusIdx_le (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) :
    nextMinusIdx j₀ Lminus Lplus i ≤ j₀ / 2 := by
  rw [nextMinusIdx_apply]; dsimp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    exact ((mem_iMinusSet.mp (Finset.mem_filter.mp hm).1).1).le
  · exact le_rfl

/-- Monotonicity `i ≤ nextMinusIdx j₀ Lminus Lplus i` when $i \le j_0 / 2$. -/
lemma le_nextMinusIdx {j₀ i : ℕ} (Lminus Lplus : ℕ → WithTop ℝ) (hi : i ≤ j₀ / 2) :
    i ≤ nextMinusIdx j₀ Lminus Lplus i := by
  rw [nextMinusIdx_apply]; dsimp only
  split_ifs with hS
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.le
  · exact hi

/-- When `nextMinusIdx` is strictly below $j_0 / 2$, it lies strictly above $i$ and belongs to
$I^-$. -/
lemma lt_nextMinusIdx_of_lt {j₀ i : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hlt : nextMinusIdx j₀ Lminus Lplus i < j₀ / 2) :
    i < nextMinusIdx j₀ Lminus Lplus i ∧
      nextMinusIdx j₀ Lminus Lplus i ∈ iMinusSet j₀ Lminus Lplus := by
  rw [nextMinusIdx_apply] at hlt ⊢; dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hS
  · have hm := Finset.mem_filter.mp (Finset.min'_mem _ hS)
    exact ⟨hm.2, hm.1⟩
  · exact absurd hlt (lt_irrefl _)

/-- No index strictly between $i$ and `nextMinusIdx` belongs to $I^-$. -/
lemma notMem_iMinusSet_of_lt_nextMinusIdx {j₀ i j : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hij : i < j) (hj : j < nextMinusIdx j₀ Lminus Lplus i) :
    j ∉ iMinusSet j₀ Lminus Lplus := by
  intro hj_mem
  rw [nextMinusIdx_apply] at hj; dsimp only at hj
  have hmemS : j ∈ (iMinusSet j₀ Lminus Lplus).filter (i < ·) :=
    Finset.mem_filter.mpr ⟨hj_mem, hij⟩
  split_ifs at hj with hS
  · exact not_le_of_gt hj (Finset.min'_le _ j hmemS)
  · exact hS ⟨j, hmemS⟩

/-- Upper bound `nextPlusIdx j₀ Lminus Lplus i ≤ j₀ / 2`. -/
lemma nextPlusIdx_le (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (i : ℕ) :
    nextPlusIdx j₀ Lminus Lplus i ≤ j₀ / 2 := by
  rw [nextPlusIdx_apply]; dsimp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    exact ((mem_iPlusSet.mp (Finset.mem_filter.mp hm).1).1).le
  · exact le_rfl

/-- Monotonicity `i ≤ nextPlusIdx j₀ Lminus Lplus i` when $i \le j_0 / 2$. -/
lemma le_nextPlusIdx {j₀ i : ℕ} (Lminus Lplus : ℕ → WithTop ℝ) (hi : i ≤ j₀ / 2) :
    i ≤ nextPlusIdx j₀ Lminus Lplus i := by
  rw [nextPlusIdx_apply]; dsimp only
  split_ifs with hS
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.le
  · exact hi

/-- When `nextPlusIdx` is strictly below $j_0 / 2$, it lies strictly above $i$ and belongs to
$I^+$. -/
lemma lt_nextPlusIdx_of_lt {j₀ i : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hlt : nextPlusIdx j₀ Lminus Lplus i < j₀ / 2) :
    i < nextPlusIdx j₀ Lminus Lplus i ∧
      nextPlusIdx j₀ Lminus Lplus i ∈ iPlusSet j₀ Lminus Lplus := by
  rw [nextPlusIdx_apply] at hlt ⊢; dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hS
  · have hm := Finset.mem_filter.mp (Finset.min'_mem _ hS)
    exact ⟨hm.2, hm.1⟩
  · exact absurd hlt (lt_irrefl _)

/-- No index strictly between $i$ and `nextPlusIdx` belongs to $I^+$. -/
lemma notMem_iPlusSet_of_lt_nextPlusIdx {j₀ i j : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hij : i < j) (hj : j < nextPlusIdx j₀ Lminus Lplus i) :
    j ∉ iPlusSet j₀ Lminus Lplus := by
  intro hj_mem
  rw [nextPlusIdx_apply] at hj; dsimp only at hj
  have hmemS : j ∈ (iPlusSet j₀ Lminus Lplus).filter (i < ·) :=
    Finset.mem_filter.mpr ⟨hj_mem, hij⟩
  split_ifs at hj with hS
  · exact not_le_of_gt hj (Finset.min'_le _ j hmemS)
  · exact hS ⟨j, hmemS⟩

/-- Alternating boundary sequence $(m_k)_{k \in \mathbb{N}}$ partitioning $I = \{0, \dots,
\lfloor j_0 / 2 - 1 \rfloor\}$ into maximal runs of $I^-$ and $I^+$ indices. -/
noncomputable def blockBound (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) : ℕ → ℕ
  | 0 => if 0 ∈ iMinusSet j₀ Lminus Lplus then nextPlusIdx j₀ Lminus Lplus 0 else 0
  | k + 1 =>
    let cur := blockBound j₀ Lminus Lplus k
    if Even k then nextMinusIdx j₀ Lminus Lplus cur else nextPlusIdx j₀ Lminus Lplus cur

@[simp, grind =]
lemma blockBound_zero (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    blockBound j₀ Lminus Lplus 0 =
      if 0 ∈ iMinusSet j₀ Lminus Lplus then nextPlusIdx j₀ Lminus Lplus 0 else 0 := by rfl

@[simp, grind =]
lemma blockBound_succ (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (k : ℕ) :
    blockBound j₀ Lminus Lplus (k + 1) =
      let cur := blockBound j₀ Lminus Lplus k
      if Even k then nextMinusIdx j₀ Lminus Lplus cur else nextPlusIdx j₀ Lminus Lplus cur := by
  rfl

/-- Every `blockBound` entry is at most $j_0 / 2$. -/
lemma blockBound_le (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (k : ℕ) :
    blockBound j₀ Lminus Lplus k ≤ j₀ / 2 := by
  induction k with
  | zero =>
    rw [blockBound_zero]; split_ifs
    · exact nextPlusIdx_le j₀ Lminus Lplus 0
    · exact Nat.zero_le _
  | succ k _ =>
    rw [blockBound_succ]; dsimp only; split_ifs
    · exact nextMinusIdx_le j₀ Lminus Lplus _
    · exact nextPlusIdx_le j₀ Lminus Lplus _

/-- Monotonicity of `blockBound j₀ Lminus Lplus`. -/
lemma monotone_blockBound (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    Monotone (blockBound j₀ Lminus Lplus) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [blockBound_succ]; dsimp only; split_ifs
  · exact le_nextMinusIdx Lminus Lplus (blockBound_le j₀ Lminus Lplus k)
  · exact le_nextPlusIdx Lminus Lplus (blockBound_le j₀ Lminus Lplus k)

/-- Every index below $m_0$ belongs to $I^-$. -/
lemma mem_iMinusSet_of_lt_blockBound_zero {j₀ i : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hi : i < blockBound j₀ Lminus Lplus 0) :
    i ∈ iMinusSet j₀ Lminus Lplus := by
  rw [blockBound_zero] at hi
  split_ifs at hi with h0
  · rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact h0
    · have hi_lt : i < j₀ / 2 := lt_of_lt_of_le hi (nextPlusIdx_le j₀ Lminus Lplus 0)
      exact (mem_iPlusSet_or_mem_iMinusSet Lminus Lplus hi_lt).resolve_left
        (notMem_iPlusSet_of_lt_nextPlusIdx hipos hi)
  · omega

/-- Whenever $m_{2s} < j_0 / 2$, the even boundary index $m_{2s}$ lies in $I^+$. -/
lemma blockBound_even_mem_iPlusSet {j₀ s : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hs : blockBound j₀ Lminus Lplus (2 * s) < j₀ / 2) :
    blockBound j₀ Lminus Lplus (2 * s) ∈ iPlusSet j₀ Lminus Lplus := by
  cases s with
  | zero =>
    rw [Nat.mul_zero, blockBound_zero] at hs ⊢
    split_ifs at hs ⊢ with h0
    · exact (lt_nextPlusIdx_of_lt hs).2
    · exact (mem_iPlusSet_or_mem_iMinusSet Lminus Lplus hs).resolve_right h0
  | succ s =>
    have heq : blockBound j₀ Lminus Lplus (2 * (s + 1)) =
        nextPlusIdx j₀ Lminus Lplus (blockBound j₀ Lminus Lplus (2 * s + 1)) := by
      have h2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [h2, blockBound_succ]; dsimp only
      have hne : ¬ Even (2 * s + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨s, rfl⟩
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [heq] at hs ⊢
    exact (lt_nextPlusIdx_of_lt hs).2

/-- Structure of an active block ($m_{2s+1} < j_0 / 2$): strict ordering $m_{2s} < m_{2s+1} <
m_{2s+2}$, $[m_{2s}, m_{2s+1}) \subseteq I^+$, and $[m_{2s+1}, m_{2s+2}) \subseteq I^-$. -/
lemma active_block_spec {j₀ s : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hs : blockBound j₀ Lminus Lplus (2 * s + 1) < j₀ / 2) :
    blockBound j₀ Lminus Lplus (2 * s) < blockBound j₀ Lminus Lplus (2 * s + 1) ∧
    blockBound j₀ Lminus Lplus (2 * s + 1) < blockBound j₀ Lminus Lplus (2 * s + 2) ∧
    (∀ i : ℕ, blockBound j₀ Lminus Lplus (2 * s) ≤ i →
      i < blockBound j₀ Lminus Lplus (2 * s + 1) → i ∈ iPlusSet j₀ Lminus Lplus) ∧
    (∀ i : ℕ, blockBound j₀ Lminus Lplus (2 * s + 1) ≤ i →
      i < blockBound j₀ Lminus Lplus (2 * s + 2) → i ∈ iMinusSet j₀ Lminus Lplus) := by
  have hodd_eq : blockBound j₀ Lminus Lplus (2 * s + 1) =
      nextMinusIdx j₀ Lminus Lplus (blockBound j₀ Lminus Lplus (2 * s)) := by
    rw [blockBound_succ]; dsimp only
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨s, by ring⟩ h
  have heven_eq : blockBound j₀ Lminus Lplus (2 * s + 2) =
      nextPlusIdx j₀ Lminus Lplus (blockBound j₀ Lminus Lplus (2 * s + 1)) := by
    have h2 : 2 * s + 2 = (2 * s + 1) + 1 := by omega
    rw [h2, blockBound_succ]; dsimp only
    have hne : ¬ Even (2 * s + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨s, rfl⟩
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hm1 := lt_nextMinusIdx_of_lt (hodd_eq ▸ hs)
  rw [← hodd_eq] at hm1
  have hlt12 : blockBound j₀ Lminus Lplus (2 * s + 1) < blockBound j₀ Lminus Lplus (2 * s + 2) := by
    rcases lt_or_eq_of_le (blockBound_le j₀ Lminus Lplus (2 * s + 2)) with hlt2 | heq2
    · have hm2 := (lt_nextPlusIdx_of_lt (heven_eq ▸ hlt2)).1
      rwa [← heven_eq] at hm2
    · omega
  refine ⟨hm1.1, hlt12, fun i hle hlt ↦ ?_, fun i hle hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hgt
    · exact blockBound_even_mem_iPlusSet (lt_trans hm1.1 hs)
    · have hi_lt : i < j₀ / 2 := lt_trans hlt hs
      exact (mem_iPlusSet_or_mem_iMinusSet Lminus Lplus hi_lt).resolve_right
        (notMem_iMinusSet_of_lt_nextMinusIdx hgt (hodd_eq ▸ hlt))
  · rcases eq_or_lt_of_le hle with rfl | hgt
    · exact hm1.2
    · have hi_lt : i < j₀ / 2 := lt_of_lt_of_le hlt (blockBound_le j₀ Lminus Lplus (2 * s + 2))
      exact (mem_iPlusSet_or_mem_iMinusSet Lminus Lplus hi_lt).resolve_left
        (notMem_iPlusSet_of_lt_nextPlusIdx hgt (heven_eq ▸ hlt))

/-- Existence of a finite index $s$ at which $m_{2s+1} = j_0 / 2$. -/
lemma exists_blockBound_odd_eq (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    ∃ s : ℕ, blockBound j₀ Lminus Lplus (2 * s + 1) = j₀ / 2 := by
  by_contra hnone
  push Not at hnone
  have hlt : ∀ s : ℕ, blockBound j₀ Lminus Lplus (2 * s + 1) < j₀ / 2 := fun s ↦
    lt_of_le_of_ne (blockBound_le j₀ Lminus Lplus (2 * s + 1)) (hnone s)
  have h2s : ∀ s : ℕ, 2 * s ≤ blockBound j₀ Lminus Lplus (2 * s) := by
    intro s; induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      obtain ⟨h01, h12, _, _⟩ := active_block_spec (hlt s)
      have h2 : 2 * (s + 1) = 2 * s + 2 := by ring
      rw [h2]; omega
  have hbad := le_trans (h2s (j₀ / 2 + 1)) (blockBound_le j₀ Lminus Lplus (2 * (j₀ / 2 + 1)))
  omega

/-- Number $s_0$ of active circulation blocks $\mathcal{V}_{2s+1}$ ($0 \le s < s_0$). -/
noncomputable def numCircBlocks (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) : ℕ :=
  Nat.find (exists_blockBound_odd_eq j₀ Lminus Lplus)

/-- Unapplied definitional unfolding of `numCircBlocks`. -/
lemma numCircBlocks_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    numCircBlocks j₀ Lminus Lplus = Nat.find (exists_blockBound_odd_eq j₀ Lminus Lplus) := by rfl

/-- Every block $s < s_0$ satisfies $m_{2s+1} < j_0 / 2$. -/
lemma blockBound_odd_lt_of_lt_numCircBlocks {j₀ s : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hs : s < numCircBlocks j₀ Lminus Lplus) :
    blockBound j₀ Lminus Lplus (2 * s + 1) < j₀ / 2 := by
  rw [numCircBlocks_def] at hs
  exact lt_of_le_of_ne (blockBound_le j₀ Lminus Lplus (2 * s + 1))
    (Nat.find_min (exists_blockBound_odd_eq j₀ Lminus Lplus) hs)

/-- At $s = s_0$, the odd boundary index reaches $m_{2s_0 + 1} = j_0 / 2$. -/
lemma blockBound_odd_numCircBlocks (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus + 1) = j₀ / 2 := by
  rw [numCircBlocks_def]; exact Nat.find_spec (exists_blockBound_odd_eq j₀ Lminus Lplus)

/-- Every index $i$ in the terminal tail $[m_{2s_0}, j_0 / 2)$ belongs to $I^+$. -/
lemma mem_iPlusSet_of_tail {j₀ i : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hge : blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) ≤ i)
    (hlt : i < j₀ / 2) :
    i ∈ iPlusSet j₀ Lminus Lplus := by
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact blockBound_even_mem_iPlusSet hlt
  · have hodd_eq : blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus + 1) =
        nextMinusIdx j₀ Lminus Lplus
          (blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus)) := by
      rw [blockBound_succ]; dsimp only
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨_, by ring⟩ h
    have hn : j₀ / 2 = nextMinusIdx j₀ Lminus Lplus
        (blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus)) := by
      rw [← hodd_eq, blockBound_odd_numCircBlocks]
    exact (mem_iPlusSet_or_mem_iMinusSet Lminus Lplus hlt).resolve_right
      (notMem_iMinusSet_of_lt_nextMinusIdx hgt (hn ▸ hlt))

/-! ### 2. Shifted Circulation Blocks and First-Stage Isolation Threshold -/

/-- Parameter $m = m_{2s+1} - m_{2s} - 1 \ge 0$ of the $s$-th circulation block. -/
noncomputable def circBlockM (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) : ℕ :=
  blockBound j₀ Lminus Lplus (2 * s + 1) - blockBound j₀ Lminus Lplus (2 * s) - 1

/-- Definitional unfolding of `circBlockM`. -/
lemma circBlockM_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockM j₀ Lminus Lplus = fun s ↦
      blockBound j₀ Lminus Lplus (2 * s + 1) - blockBound j₀ Lminus Lplus (2 * s) - 1 := by rfl

@[simp, grind =]
lemma circBlockM_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) :
    circBlockM j₀ Lminus Lplus s =
      blockBound j₀ Lminus Lplus (2 * s + 1) - blockBound j₀ Lminus Lplus (2 * s) - 1 := by rfl

/-- Parameter $r = m_{2s+2} - m_{2s+1} + 1 \ge 2$ of the $s$-th circulation block. -/
noncomputable def circBlockR (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) : ℕ :=
  blockBound j₀ Lminus Lplus (2 * s + 2) - blockBound j₀ Lminus Lplus (2 * s + 1) + 1

/-- Definitional unfolding of `circBlockR`. -/
lemma circBlockR_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockR j₀ Lminus Lplus = fun s ↦
      blockBound j₀ Lminus Lplus (2 * s + 2) - blockBound j₀ Lminus Lplus (2 * s + 1) + 1 := by rfl

@[simp, grind =]
lemma circBlockR_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) :
    circBlockR j₀ Lminus Lplus s =
      blockBound j₀ Lminus Lplus (2 * s + 2) - blockBound j₀ Lminus Lplus (2 * s + 1) + 1 := by rfl

/-- Segment count $2(m + r)$ of the $s$-th circulation block. -/
noncomputable def circBlockLen (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) : ℕ :=
  2 * (circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s)

/-- Definitional unfolding of `circBlockLen`. -/
lemma circBlockLen_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockLen j₀ Lminus Lplus = fun s ↦
      2 * (circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s) := by rfl

@[simp, grind =]
lemma circBlockLen_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) :
    circBlockLen j₀ Lminus Lplus s =
      2 * (circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s) := by rfl

/-- Shifted equilibrium sequence $K'_j = K_{2 m_{2s} + j}$ of the $s$-th circulation block. -/
noncomputable def circBlockK (j₀ : ℕ) (K : ℕ → ℝ) (Lminus Lplus : ℕ → WithTop ℝ)
    (s j : ℕ) : ℝ :=
  K (2 * blockBound j₀ Lminus Lplus (2 * s) + j)

/-- Definitional unfolding of `circBlockK`. -/
lemma circBlockK_def (j₀ : ℕ) (K : ℕ → ℝ) (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockK j₀ K Lminus Lplus = fun s j ↦
      K (2 * blockBound j₀ Lminus Lplus (2 * s) + j) := by rfl

@[simp, grind =]
lemma circBlockK_apply (j₀ : ℕ) (K : ℕ → ℝ) (Lminus Lplus : ℕ → WithTop ℝ) (s j : ℕ) :
    circBlockK j₀ K Lminus Lplus s j = K (2 * blockBound j₀ Lminus Lplus (2 * s) + j) := by rfl

/-- Upper endpoint $K_{2 m_{2s+2}} \in \mathbb{R} \cup \{\infty\}$ of the $s$-th circulation
block. -/
noncomputable def circBlockKtop (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) : WithTop ℝ :=
  equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s + 2))

/-- Definitional unfolding of `circBlockKtop`. -/
lemma circBlockKtop_def (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockKtop j₀ K Ktop Lminus Lplus = fun s ↦
      equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s + 2)) := by rfl

@[simp, grind =]
lemma circBlockKtop_apply (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) :
    circBlockKtop j₀ K Ktop Lminus Lplus s =
      equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s + 2)) := by rfl

/-- Shifted left Lipschitz constants $L'^-_i = L^-_{m_{2s} + i}$ of the $s$-th circulation
block. -/
noncomputable def circBlockLminus (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ)
    (s i : ℕ) : WithTop ℝ :=
  Lminus (blockBound j₀ Lminus Lplus (2 * s) + i)

/-- Definitional unfolding of `circBlockLminus`. -/
lemma circBlockLminus_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockLminus j₀ Lminus Lplus = fun s i ↦
      Lminus (blockBound j₀ Lminus Lplus (2 * s) + i) := by rfl

@[simp, grind =]
lemma circBlockLminus_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s i : ℕ) :
    circBlockLminus j₀ Lminus Lplus s i =
      Lminus (blockBound j₀ Lminus Lplus (2 * s) + i) := by rfl

/-- Shifted right Lipschitz constants $L'^+_i = L^+_{m_{2s} + i}$ of the $s$-th circulation
block. -/
noncomputable def circBlockLplus (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ)
    (s i : ℕ) : WithTop ℝ :=
  Lplus (blockBound j₀ Lminus Lplus (2 * s) + i)

/-- Definitional unfolding of `circBlockLplus`. -/
lemma circBlockLplus_def (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockLplus j₀ Lminus Lplus = fun s i ↦
      Lplus (blockBound j₀ Lminus Lplus (2 * s) + i) := by rfl

@[simp, grind =]
lemma circBlockLplus_apply (j₀ : ℕ) (Lminus Lplus : ℕ → WithTop ℝ) (s i : ℕ) :
    circBlockLplus j₀ Lminus Lplus s i =
      Lplus (blockBound j₀ Lminus Lplus (2 * s) + i) := by rfl

/-- Combined Lipschitz constant of the shifted $s$-th circulation block. -/
noncomputable def circBlockBarL (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) : ℝ :=
  barL g (circBlockLen j₀ Lminus Lplus s) (circBlockK j₀ K Lminus Lplus s)
    (circBlockKtop j₀ K Ktop Lminus Lplus s) (circBlockLminus j₀ Lminus Lplus s)
    (circBlockLplus j₀ Lminus Lplus s)

/-- Definitional unfolding of `circBlockBarL`. -/
lemma circBlockBarL_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockBarL g j₀ K Ktop Lminus Lplus = fun s ↦
      barL g (circBlockLen j₀ Lminus Lplus s) (circBlockK j₀ K Lminus Lplus s)
        (circBlockKtop j₀ K Ktop Lminus Lplus s) (circBlockLminus j₀ Lminus Lplus s)
        (circBlockLplus j₀ Lminus Lplus s) := by rfl

/-- Pointwise evaluation of `circBlockBarL`. -/
lemma circBlockBarL_apply (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) :
    circBlockBarL g j₀ K Ktop Lminus Lplus s =
      barL g (circBlockLen j₀ Lminus Lplus s) (circBlockK j₀ K Lminus Lplus s)
        (circBlockKtop j₀ K Ktop Lminus Lplus s) (circBlockLminus j₀ Lminus Lplus s)
        (circBlockLplus j₀ Lminus Lplus s) := by rfl

/-- For every active circulation block $s < s_0$, $r \ge 2$ and $m + r = m_{2s+2} - m_{2s}$. -/
lemma circBlock_params_spec {j₀ s : ℕ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hs : s < numCircBlocks j₀ Lminus Lplus) :
    2 ≤ circBlockR j₀ Lminus Lplus s ∧
    circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s =
      blockBound j₀ Lminus Lplus (2 * s + 2) - blockBound j₀ Lminus Lplus (2 * s) ∧
    2 * blockBound j₀ Lminus Lplus (2 * s) + circBlockLen j₀ Lminus Lplus s =
      2 * blockBound j₀ Lminus Lplus (2 * s + 2) := by
  obtain ⟨h01, h12, _, _⟩ := active_block_spec (blockBound_odd_lt_of_lt_numCircBlocks hs)
  rw [circBlockLen_apply, circBlockM_apply, circBlockR_apply]
  omega

/-- Agreement of `equilAt` on the shifted $s$-th circulation block with the parent grid. -/
lemma circBlock_equilAt_eq {j₀ s j : ℕ} (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (hs : s < numCircBlocks j₀ Lminus Lplus)
    (hj : j ≤ circBlockLen j₀ Lminus Lplus s) :
    equilAt (circBlockK j₀ K Lminus Lplus s) (circBlockLen j₀ Lminus Lplus s)
      (circBlockKtop j₀ K Ktop Lminus Lplus s) j =
      equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s) + j) := by
  have hsum := (circBlock_params_spec hs).2.2
  have hb2 : 2 * blockBound j₀ Lminus Lplus (2 * s + 2) ≤ j₀ := by
    have := blockBound_le j₀ Lminus Lplus (2 * s + 2); omega
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [equilAt_of_ge le_rfl, circBlockKtop_apply, hsum]
  · rw [equilAt_of_lt hlt, circBlockK_apply, equilAt_of_lt (by omega)]

/-- Agreement of `segIoo` on the shifted $s$-th circulation block with the parent grid. -/
lemma circBlock_segIoo_eq {j₀ s p : ℕ} (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (hs : s < numCircBlocks j₀ Lminus Lplus)
    (hp : p < circBlockLen j₀ Lminus Lplus s) :
    segIoo (circBlockK j₀ K Lminus Lplus s) (circBlockLen j₀ Lminus Lplus s)
      (circBlockKtop j₀ K Ktop Lminus Lplus s) p =
      segIoo K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s) + p) := by
  rw [segIoo_eq_upperIoo, circBlockK_apply, circBlock_equilAt_eq K Ktop Lminus Lplus hs (by omega),
    ← Nat.add_assoc, ← segIoo_eq_upperIoo]

/-- Every active circulation block $s < s_0$ inherits `IsAdmissibleArbEquilibria`, with indices
$0, \dots, m \in I'^+$ and $m + 1, \dots, m + r - 1 \in I'^-$. -/
theorem isAdmissibleArbEquilibria_circBlock {g : ℝ → ℝ} {j₀ s : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hs : s < numCircBlocks j₀ Lminus Lplus) :
    IsAdmissibleArbEquilibria g (circBlockLen j₀ Lminus Lplus s)
      (circBlockK j₀ K Lminus Lplus s) (circBlockKtop j₀ K Ktop Lminus Lplus s)
      (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s) ∧
    (∀ i ≤ circBlockM j₀ Lminus Lplus s,
      i ∈ iPlusSet (circBlockLen j₀ Lminus Lplus s)
        (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s)) ∧
    (∀ i : ℕ, circBlockM j₀ Lminus Lplus s + 1 ≤ i →
      i < circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s →
      i ∈ iMinusSet (circBlockLen j₀ Lminus Lplus s)
        (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s)) := by
  obtain ⟨h01, h12, hplus, hminus⟩ := active_block_spec (blockBound_odd_lt_of_lt_numCircBlocks hs)
  obtain ⟨hr2, hmr_eq, hlen_eq⟩ := circBlock_params_spec hs
  have hb2_le : blockBound j₀ Lminus Lplus (2 * s + 2) ≤ j₀ / 2 :=
    blockBound_le j₀ Lminus Lplus (2 * s + 2)
  have h2b2_le : 2 * blockBound j₀ Lminus Lplus (2 * s + 2) ≤ j₀ := by omega
  have hmap := h.toArbEquilibriaMap
  have hlen_pos : 4 ≤ circBlockLen j₀ Lminus Lplus s := by
    rw [circBlockLen_apply]; omega
  have hlen_even : Even (circBlockLen j₀ Lminus Lplus s) :=
    ⟨circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s, by
      rw [circBlockLen_apply]; ring⟩
  refine ⟨isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
    isArbOneSidedLip_iff.mpr ?_, ?_, Or.inl hlen_even⟩,
    fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
  · refine ⟨by omega, hmap.continuous, ⟨fun j hj ↦ ?_, ?_⟩, ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩,
      fun p hp ↦ ?_, fun htop ↦ ?_⟩
    · simp only [circBlockK_apply]
      exact hmap.lt_succ (by omega)
    · rw [circBlockK_apply, circBlockKtop_apply]
      have hlt := hmap.equilAt_lt_equilAt (p := 2 * blockBound j₀ Lminus Lplus (2 * s) +
        (circBlockLen j₀ Lminus Lplus s - 1)) (q := 2 * blockBound j₀ Lminus Lplus (2 * s + 2))
        (by omega) h2b2_le
      rwa [equilAt_of_lt (by omega)] at hlt
    · rw [circBlockK_apply]; exact hmap.map_K (by omega)
    · rw [circBlockKtop_apply] at hk
      rcases lt_or_eq_of_le h2b2_le with hlt | heq
      · rw [equilAt_of_lt hlt] at hk
        cases WithTop.coe_inj.mp hk.symm
        exact hmap.map_K hlt
      · rw [equilAt_of_ge heq.ge] at hk
        exact hmap.map_of_Ktop_eq hk
    · rw [circBlock_segIoo_eq K Ktop Lminus Lplus hs hp]
      have hp_orig : 2 * blockBound j₀ Lminus Lplus (2 * s) + p < j₀ := by omega
      refine ⟨fun he x hx ↦ ?_, fun ho x hx ↦ ?_⟩
      · rcases he with ⟨u, rfl⟩
        exact hmap.even_sub_nonneg hp_orig ⟨blockBound j₀ Lminus Lplus (2 * s) + u, by ring⟩ hx
      · rcases ho with ⟨u, rfl⟩
        exact hmap.odd_sub_nonpos hp_orig ⟨blockBound j₀ Lminus Lplus (2 * s) + u, by ring⟩ hx
    · rw [circBlockKtop_apply] at htop
      have heq_j0 : 2 * blockBound j₀ Lminus Lplus (2 * s + 2) = j₀ := by
        by_contra hne
        have hlt : 2 * blockBound j₀ Lminus Lplus (2 * s + 2) < j₀ := by omega
        rw [equilAt_of_lt hlt] at htop
        exact WithTop.top_ne_coe htop.symm
      rw [equilAt_of_ge heq_j0.ge] at htop
      obtain ⟨_, b, hb⟩ := hmap.even_and_bdd_of_top htop
      refine ⟨hlen_even, b, fun x hx ↦ ?_⟩
      rw [circBlockK_apply] at hx
      have hidx : 2 * blockBound j₀ Lminus Lplus (2 * s) +
          (circBlockLen j₀ Lminus Lplus s - 1) = j₀ - 1 := by omega
      exact hb x (hidx ▸ hx)
  · have hhalf : circBlockLen j₀ Lminus Lplus s / 2 =
        circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s := by
      rw [circBlockLen_apply]; omega
    have hlip := isArbOneSidedLip_iff.mp (isAdmissibleArbEquilibria_iff.mp h).2.1
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi_orig : blockBound j₀ Lminus Lplus (2 * s) + i < j₀ / 2 := by omega
      refine ⟨by rw [circBlockLplus_apply]; exact (hlip.1 _ hi_orig).1, fun L hL x hx ↦ ?_⟩
      rw [circBlockLplus_apply] at hL
      rw [circBlock_segIoo_eq K Ktop Lminus Lplus hs (by omega)] at hx
      rw [circBlockK_apply]
      have hidx : 2 * blockBound j₀ Lminus Lplus (2 * s) + (2 * i + 1) =
          2 * (blockBound j₀ Lminus Lplus (2 * s) + i) + 1 := by ring
      rw [hidx] at hx ⊢
      exact (hlip.1 _ hi_orig).2 L hL x hx
    · have hi_lt : i < circBlockM j₀ Lminus Lplus s + circBlockR j₀ Lminus Lplus s := by
        rw [circBlockLen_apply] at hi; omega
      have hi_orig : 2 * (blockBound j₀ Lminus Lplus (2 * s) + i) + 1 ≤ j₀ := by omega
      refine ⟨by rw [circBlockLminus_apply]; exact (hlip.2 _ hi_orig).1, fun L k hL hk x hx ↦ ?_⟩
      rw [circBlockLminus_apply] at hL
      rw [circBlock_equilAt_eq K Ktop Lminus Lplus hs (by omega)] at hk
      rw [circBlockK_apply] at hx
      have hidx0 : 2 * blockBound j₀ Lminus Lplus (2 * s) + 2 * i =
          2 * (blockBound j₀ Lminus Lplus (2 * s) + i) := by ring
      have hidx1 : 2 * blockBound j₀ Lminus Lplus (2 * s) + (2 * i + 1) =
          2 * (blockBound j₀ Lminus Lplus (2 * s) + i) + 1 := by ring
      rw [hidx1] at hk; rw [hidx0] at hx
      exact (hlip.2 _ hi_orig).2 L k hL hk x hx
  · intro i hi
    rw [circBlockLminus_apply, circBlockLplus_apply]
    exact h.min_lt_top (by rw [circBlockLen_apply] at hi; omega)
  · rw [mem_iPlusSet, circBlockLplus_apply, circBlockLminus_apply]
    have hmem := hplus (blockBound j₀ Lminus Lplus (2 * s) + i) (by omega)
      (by rw [circBlockM_apply] at hi; omega)
    exact ⟨by rw [circBlockLen_apply]; omega, (mem_iPlusSet.mp hmem).2⟩
  · rw [mem_iMinusSet, circBlockLminus_apply, circBlockLplus_apply]
    have hmem := hminus (blockBound j₀ Lminus Lplus (2 * s) + i)
      (by rw [circBlockM_apply] at hi1; omega)
      (by omega)
    exact ⟨by rw [circBlockLen_apply]; omega, (mem_iMinusSet.mp hmem).2⟩

/-- First-stage combined Lipschitz constant dominating $\bar{L} + 1$ and every shifted block
constant `circBlockBarL`. -/
noncomputable def firstStageBarL (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  (insert (barL g j₀ K Ktop Lminus Lplus + 1)
    ((Finset.range (numCircBlocks j₀ Lminus Lplus)).image
      (circBlockBarL g j₀ K Ktop Lminus Lplus))).max' (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `firstStageBarL`. -/
lemma firstStageBarL_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    firstStageBarL g j₀ K Ktop Lminus Lplus =
      (insert (barL g j₀ K Ktop Lminus Lplus + 1)
        ((Finset.range (numCircBlocks j₀ Lminus Lplus)).image
          (circBlockBarL g j₀ K Ktop Lminus Lplus))).max' (Finset.insert_nonempty _ _) := by rfl

/-- First-stage deterministic control threshold $\alpha^{(1)} \in (\bar{L}/(\bar{L} + 1), 1)$
preventing communication between distinct blocks. -/
noncomputable def firstStageAlpha (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  firstStageBarL g j₀ K Ktop Lminus Lplus / (firstStageBarL g j₀ K Ktop Lminus Lplus + 1)

/-- Definitional unfolding of `firstStageAlpha`. -/
lemma firstStageAlpha_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    firstStageAlpha g j₀ K Ktop Lminus Lplus =
      firstStageBarL g j₀ K Ktop Lminus Lplus /
        (firstStageBarL g j₀ K Ktop Lminus Lplus + 1) := by rfl

/-- The first-stage threshold $\alpha^{(1)}$ lies strictly inside $(\bar{L}/(\bar{L} + 1), 1)$. -/
theorem firstStageAlpha_mem_Ioo (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    firstStageAlpha g j₀ K Ktop Lminus Lplus ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 := by
  have h1 : 1 ≤ barL g j₀ K Ktop Lminus Lplus := one_le_barL g j₀ K Ktop Lminus Lplus
  have hlt : barL g j₀ K Ktop Lminus Lplus < firstStageBarL g j₀ K Ktop Lminus Lplus := by
    rw [firstStageBarL_def]
    exact lt_of_lt_of_le (by linarith) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  rw [firstStageAlpha_def]
  refine ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

/-- Bound `circBlockBarL s / (circBlockBarL s + 1) ≤ firstStageAlpha` for every $s < s_0$. -/
lemma circBlockBarL_div_le_firstStageAlpha (g : ℝ → ℝ) {j₀ s : ℕ} (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (hs : s < numCircBlocks j₀ Lminus Lplus) :
    circBlockBarL g j₀ K Ktop Lminus Lplus s / (circBlockBarL g j₀ K Ktop Lminus Lplus s + 1) ≤
      firstStageAlpha g j₀ K Ktop Lminus Lplus := by
  have h1 : 1 ≤ circBlockBarL g j₀ K Ktop Lminus Lplus s := by
    rw [circBlockBarL_def]; exact one_le_barL _ _ _ _ _ _
  have hle : circBlockBarL g j₀ K Ktop Lminus Lplus s ≤
      firstStageBarL g j₀ K Ktop Lminus Lplus := by
    rw [firstStageBarL_def]
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩))
  rw [firstStageAlpha_def, div_le_div_iff₀ (by linarith) (by linarith)]; linarith

/-- Forward invariance of every circulation block $(K_{2 m_{2s}}, K_{2 m_{2s+2}})$ for controls
$\alpha \in (\alpha^{(1)}, 1]$. -/
theorem mapsTo_circBlock_of_gt_firstStageAlpha {g : ℝ → ℝ} {j₀ s : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hs : s < numCircBlocks j₀ Lminus Lplus)
    (hα : α ∈ Set.Ioc (firstStageAlpha g j₀ K Ktop Lminus Lplus) 1) :
    Set.MapsTo (pbcMap g α)
      (upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * s)))
        (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s + 2))))
      (upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * s)))
        (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s + 2)))) := by
  have hadm := (isAdmissibleArbEquilibria_circBlock h hs).1
  have hle := circBlockBarL_div_le_firstStageAlpha g K Ktop Lminus Lplus hs
  have hmaps := hadm.mapsTo_pbcMap_upperIoo ⟨lt_of_le_of_lt hle hα.1, hα.2⟩
  simpa only [circBlockK_apply, Nat.add_zero, circBlockKtop_apply] using hmaps

/-! ### 3. Block Partition and No-Circulation Convergence on Prefix and Tail -/

/-- Subrange localization: every $x \in (K_{q_1}, K_{q_2})$ with $q_1 < q_2 \le j_0$ is either an
interior grid equilibrium $K_p$ ($q_1 < p < q_2$) or belongs to `segIoo K j₀ Ktop p` ($q_1 \le p <
q_2$). -/
lemma eq_K_or_mem_segIoo_of_subrange {g : ℝ → ℝ} {j₀ q₁ q₂ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    (h : IsArbEquilibriaMap g j₀ K Ktop) (hq₁ : q₁ < q₂) (hq₂ : q₂ ≤ j₀) {x : ℝ}
    (hx : x ∈ upperIoo (K q₁) (equilAt K j₀ Ktop q₂)) :
    (∃ p : ℕ, q₁ < p ∧ p < q₂ ∧ x = K p) ∨
      ∃ p : ℕ, q₁ ≤ p ∧ p < q₂ ∧ x ∈ segIoo K j₀ Ktop p := by
  have hx_sub := mem_upperIoo.mp hx
  have hK0q : K 0 ≤ K q₁ := h.le_of_le (Nat.zero_le _) (lt_of_lt_of_le hq₁ hq₂)
  have hqKtop : equilAt K j₀ Ktop q₂ ≤ Ktop := by
    have := h.monotone_equilAt hq₂; rwa [equilAt_of_ge le_rfl] at this
  have hx_all : x ∈ upperIoo (K 0) Ktop :=
    mem_upperIoo.mpr ⟨lt_of_le_of_lt hK0q hx_sub.1, lt_of_lt_of_le hx_sub.2 hqKtop⟩
  rcases h.eq_K_or_mem_segIoo hx_all with ⟨p, _, hp_j0, rfl⟩ | ⟨p, hp_j0, hp_seg⟩
  · refine Or.inl ⟨p, ?_, ?_, rfl⟩
    · by_contra hle; exact not_le_of_gt hx_sub.1 (h.le_of_le (not_lt.mp hle) (by omega))
    · by_contra hge
      have hle_eq := h.monotone_equilAt (not_lt.mp hge)
      rw [equilAt_of_lt hp_j0] at hle_eq
      exact not_le_of_gt hx_sub.2 hle_eq
  · have hp_iff := mem_segIoo_iff.mp hp_seg
    refine Or.inr ⟨p, ?_, ?_, hp_seg⟩
    · by_contra hlt
      have hle_eq := h.monotone_equilAt (show p + 1 ≤ q₁ by omega)
      rw [equilAt_of_lt (lt_of_lt_of_le hq₁ hq₂)] at hle_eq
      exact not_lt_of_ge (le_trans hp_iff.2.le hle_eq) (WithTop.coe_lt_coe.mpr hx_sub.1)
    · by_contra hge
      have hle_eq := h.monotone_equilAt (not_lt.mp hge)
      rw [equilAt_of_lt hp_j0] at hle_eq
      exact not_lt_of_ge (le_trans hle_eq (WithTop.coe_lt_coe.mpr hp_iff.1).le) hx_sub.2

/-- Decomposition of $(K_0, K_{j_0})$ into the prefix $\mathcal{V}_0$, active circulation blocks
$\mathcal{V}_{2s+1}$ ($s < s_0$), terminal tail $\tilde{\mathcal{V}}$, and even block-boundary
equilibria. -/
theorem mem_block_partition {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    (Lminus Lplus : ℕ → WithTop ℝ) (h : IsArbEquilibriaMap g j₀ K Ktop) {x : ℝ}
    (hx : x ∈ upperIoo (K 0) Ktop) :
    (0 < blockBound j₀ Lminus Lplus 0 ∧
      x ∈ upperIoo (K 0) (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus 0))) ∨
    (∃ s < numCircBlocks j₀ Lminus Lplus,
      x ∈ upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * s)))
        (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus (2 * s + 2)))) ∨
    (2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) < j₀ ∧
      x ∈ upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus))) Ktop) ∨
    ∃ j : ℕ, 0 < 2 * j ∧ 2 * j < j₀ ∧ x = K (2 * j) := by
  have hx' := mem_upperIoo.mp hx
  set b : ℕ → ℕ := blockBound j₀ Lminus Lplus
  set s₀ : ℕ := numCircBlocks j₀ Lminus Lplus
  rcases lt_or_ge (x : WithTop ℝ) (equilAt K j₀ Ktop (2 * b 0)) with hpre | hpost
  · have hb0 : 0 < b 0 := by
      by_contra h0
      have hz : 2 * b 0 = 0 := by omega
      rw [hz, equilAt_of_lt h.one_le_j₀, WithTop.coe_lt_coe] at hpre
      exact lt_irrefl _ (lt_trans hx'.1 hpre)
    exact Or.inl ⟨hb0, mem_upperIoo.mpr ⟨hx'.1, hpre⟩⟩
  · rcases le_or_gt (equilAt K j₀ Ktop (2 * b (2 * s₀))) (x : WithTop ℝ) with htail | hmid
    · have hlt_j0 : 2 * b (2 * s₀) < j₀ := by
        by_contra hge
        rw [equilAt_of_ge (not_lt.mp hge)] at htail
        exact not_lt_of_ge htail hx'.2
      rw [equilAt_of_lt hlt_j0, WithTop.coe_le_coe] at htail
      rcases eq_or_lt_of_le htail with heq | hgt
      · refine Or.inr (Or.inr (Or.inr ⟨b (2 * s₀), ?_, hlt_j0, heq.symm⟩))
        by_contra hz
        have h0 : 2 * b (2 * s₀) = 0 := by omega
        exact hx'.1.ne (h0 ▸ heq)
      · exact Or.inr (Or.inr (Or.inl ⟨hlt_j0, mem_upperIoo.mpr ⟨hgt, hx'.2⟩⟩))
    · have hs0_pos : 0 < s₀ := by
        by_contra hz
        have h0 : s₀ = 0 := by omega
        rw [h0] at hmid
        exact not_lt_of_ge hpost hmid
      let S : Finset ℕ := (Finset.range s₀).filter fun s ↦
        equilAt K j₀ Ktop (2 * b (2 * s)) ≤ (x : WithTop ℝ)
      have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs0_pos, hpost⟩⟩
      let s : ℕ := S.max' hS
      have hs_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hs_lt : s < s₀ := Finset.mem_range.mp hs_mem.1
      have hs_upper : (x : WithTop ℝ) < equilAt K j₀ Ktop (2 * b (2 * s + 2)) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs_lt) with heq_s0 | hlt_s0
        · have hidx : 2 * s + 2 = 2 * s₀ := by omega
          rwa [hidx]
        · by_contra hge
          have hidx : 2 * s + 2 = 2 * (s + 1) := by ring
          have hm1 : s + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hlt_s0, hidx ▸ not_lt.mp hge⟩
          exact absurd (Finset.le_max' S (s + 1) hm1) (by omega)
      obtain ⟨h01, h12, _, _⟩ := active_block_spec (blockBound_odd_lt_of_lt_numCircBlocks hs_lt)
      have hb2_le : blockBound j₀ Lminus Lplus (2 * s + 2) ≤ j₀ / 2 :=
        blockBound_le j₀ Lminus Lplus (2 * s + 2)
      have h2bs_lt : 2 * b (2 * s) < j₀ := by dsimp only [b]; omega
      have hs_le : K (2 * b (2 * s)) ≤ x := by
        have hle := hs_mem.2; rwa [equilAt_of_lt h2bs_lt, WithTop.coe_le_coe] at hle
      rcases eq_or_lt_of_le hs_le with heq | hgt
      · refine Or.inr (Or.inr (Or.inr ⟨b (2 * s), ?_, h2bs_lt, heq.symm⟩))
        by_contra hz
        have h0 : 2 * b (2 * s) = 0 := by omega
        exact hx'.1.ne (h0 ▸ heq)
      · exact Or.inr (Or.inl ⟨s, hs_lt, mem_upperIoo.mpr ⟨hgt, hs_upper⟩⟩)

/-- Forward invariance of the prefix block $\mathcal{V}_0 = (K_0, K_{2 m_0})$ for all
$\alpha \in (\bar{L}/(\bar{L} + 1), 1)$. -/
theorem mapsTo_prefix_block {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hm₀ : 0 < blockBound j₀ Lminus Lplus 0)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1) :
    Set.MapsTo (pbcMap g α)
      (upperIoo (K 0) (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus 0)))
      (upperIoo (K 0) (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus 0))) := by
  have hm0_le : 2 * blockBound j₀ Lminus Lplus 0 ≤ j₀ := by
    have := blockBound_le j₀ Lminus Lplus 0; omega
  have hmap := h.toArbEquilibriaMap
  intro x hx
  have hx_all : x ∈ upperIoo (K 0) Ktop := by
    have hx' := mem_upperIoo.mp hx
    have hle := hmap.monotone_equilAt hm0_le
    rw [equilAt_of_ge le_rfl] at hle
    exact mem_upperIoo.mpr ⟨hx'.1, lt_of_lt_of_le hx'.2 hle⟩
  have hlow : K 0 < pbcMap g α x :=
    (mem_upperIoo.mp (h.mapsTo_pbcMap_upperIoo ⟨hα.1, hα.2.le⟩ hx_all)).1
  refine mem_upperIoo.mpr ⟨hlow, ?_⟩
  rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) hm0_le hx with
    ⟨p, hp0, hp2, rfl⟩ | ⟨p, _, hp2, hp_seg⟩
  · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
    exact (mem_upperIoo.mp hx).2
  · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul] at hp2 hp_seg
      have hi_mem : i ∈ iMinusSet j₀ Lminus Lplus :=
        mem_iMinusSet_of_lt_blockBound_zero (by omega)
      rw [segIoo_of_add_one_lt (by omega)] at hp_seg
      have hm := (step_Ioo_of_mem_iMinusSet h hi_mem hα hp_seg).2
      have hle_eq : ((K (2 * i + 1) : ℝ) : WithTop ℝ) <
          equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus 0) := by
        rw [← equilAt_of_lt (K := K) (j₀ := j₀) (Ktop := Ktop) (j := 2 * i + 1) (by omega)]
        exact hmap.equilAt_lt_equilAt (by omega) hm0_le
      exact lt_trans (WithTop.coe_lt_coe.mpr hm.2) hle_eq
    · have hgx : g x - x ≤ 0 := hmap.odd_sub_nonpos (by omega) ⟨i, rfl⟩ hp_seg
      have hstep_le : pbcMap g α x ≤ x := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα.2).le hgx, pbcMap_sub_self g α x]
      have hle_eq := hmap.monotone_equilAt (show 2 * i + 2 ≤ 2 * blockBound j₀ Lminus Lplus 0 by
        omega)
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hstep_le)
        (lt_of_lt_of_le (mem_segIoo_iff.mp hp_seg).2 hle_eq)

/-- No-circulation convergence on the prefix block $\mathcal{V}_0 = (K_0, K_{2 m_0})$ for controls
in $[\alpha_*, \alpha^*] \subset (\bar{L}/(\bar{L} + 1), 1)$. -/
theorem tendsto_prefix_block {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hm₀ : 0 < blockBound j₀ Lminus Lplus 0)
    (hαStar : barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) < αStar)
    (hαTop : αTop < 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x)
    (hx₀ : x 0 ∈ upperIoo (K 0) (equilAt K j₀ Ktop (2 * blockBound j₀ Lminus Lplus 0))) :
    ∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ Function.IsFixedPt g xLim ∧
      ((∃ i < blockBound j₀ Lminus Lplus 0, xLim = K (2 * i + 1)) ∨
        (∃ p < 2 * blockBound j₀ Lminus Lplus 0, xLim ∈ segIoo K j₀ Ktop p) ∨
        ∃ j : ℕ, 0 < j ∧ j < blockBound j₀ Lminus Lplus 0 ∧
          ∃ N : ℕ, x N = K (2 * j) ∧ xLim = K (2 * j)) := by
  set m₀ := blockBound j₀ Lminus Lplus 0
  have hm0_le : 2 * m₀ ≤ j₀ := by have := blockBound_le j₀ Lminus Lplus 0; omega
  have hmap := h.toArbEquilibriaMap
  have hbar := barL_div_add_one_mem_Ioo g j₀ K Ktop Lminus Lplus
  have hαIoo : ∀ n : ℕ, αSeq n ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 :=
    fun n ↦ ⟨lt_of_lt_of_le hαStar (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop⟩
  have hx_mem : ∀ n : ℕ, x n ∈ upperIoo (K 0) (equilAt K j₀ Ktop (2 * m₀)) := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih => rw [hx.step_eq_pbcMap n]; exact mapsTo_prefix_block h hm₀ (hαIoo n) ih
  by_cases hhit : ∃ N : ℕ, ∃ p : ℕ, 0 < p ∧ p < 2 * m₀ ∧ x N = K p
  · obtain ⟨N, p, hp0, hp2, hxN⟩ := hhit
    have hfix := hmap.isFixedPt_K (j := p) (by omega)
    have hshift : (fun k ↦ x (k + N)) = fun _ ↦ K p := by
      rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, hxN]
      exact (isPBCSolution_const_of_isFixedPt hfix (fun k ↦ αSeq (k + N))).eq_pbcTraj.symm
    have hlim : Filter.Tendsto x Filter.atTop (nhds (K p)) :=
      (Filter.tendsto_add_atTop_iff_nat N).mp (hshift ▸ tendsto_const_nhds)
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨K (j + j), hlim, hfix, Or.inr (Or.inr ⟨j, by omega, by omega, N,
        by simpa [two_mul] using hxN, by simp [two_mul]⟩)⟩
    · exact ⟨K (2 * i + 1), hlim, hfix, Or.inl ⟨i, by omega, rfl⟩⟩
  · by_cases heven_enter : ∃ N : ℕ, ∃ i < m₀, x N ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))
    · obtain ⟨N, i, hi_lt, hxN⟩ := heven_enter
      have hi_mem : i ∈ iMinusSet j₀ Lminus Lplus := mem_iMinusSet_of_lt_blockBound_zero hi_lt
      obtain ⟨_, xLim, hlim_s, hfix, hloc⟩ :=
        tendsto_Ioo_of_mem_iMinusSet h hi_mem hαStar hαTop (fun k ↦ hαSeq (k + N))
          (hx.shift N) (by simpa only [Nat.zero_add] using hxN)
      refine ⟨xLim, (Filter.tendsto_add_atTop_iff_nat N).mp hlim_s, hfix, ?_⟩
      rcases hloc with rfl | hm
      · exact Or.inl ⟨i, hi_lt, rfl⟩
      · refine Or.inr (Or.inl ⟨2 * i, by omega, ?_⟩)
        rw [segIoo_of_add_one_lt (by omega)]; exact hm
    · push Not at hhit heven_enter
      have hodd_all : ∀ n : ℕ, ∃ i < m₀, x n ∈ segIoo K j₀ Ktop (2 * i + 1) := by
        intro n
        rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) hm0_le (hx_mem n) with
          ⟨p, hp0, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
        · exact absurd heq (hhit n p hp0 hp2)
        · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hp2 hp_seg
            rw [segIoo_of_add_one_lt (by omega)] at hp_seg
            exact absurd hp_seg (heven_enter n i (by omega))
          · exact ⟨i, by omega, hp_seg⟩
      have hanti : Antitone x := antitone_nat_of_succ_le fun n ↦ by
        obtain ⟨i, hi_lt, hseg⟩ := hodd_all n
        have hgx := hmap.odd_sub_nonpos (by omega) ⟨i, rfl⟩ hseg
        have h1α : 0 < 1 - αSeq n := sub_pos.mpr (hαIoo n).2
        linarith [mul_nonpos_of_nonneg_of_nonpos h1α.le hgx,
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
      have hK1_le : ∀ n : ℕ, K 1 ≤ x n := fun n ↦ by
        obtain ⟨i, hi_lt, hseg⟩ := hodd_all n
        exact le_trans (hmap.le_of_le (by omega) (by omega)) (mem_segIoo_iff.mp hseg).1.le
      have hbdd : BddBelow (Set.range x) := ⟨K 1, by rintro _ ⟨n, rfl⟩; exact hK1_le n⟩
      have hlim := tendsto_atTop_ciInf hanti hbdd
      have hαTop_pos : 0 < αTop :=
        lt_of_lt_of_le (lt_trans hbar.1 hαStar) (le_trans (hαSeq 0).1 (hαSeq 0).2)
      have hfix := isFixedPt_of_tendsto_isPBCSolution hmap.continuous hx ⟨hαTop_pos, hαTop⟩
        (fun n ↦ ⟨le_trans (lt_trans hbar.1 hαStar).le (hαSeq n).1, (hαSeq n).2⟩) hlim
      set xLim := ⨅ n, x n
      have hxLim_mem : xLim ∈ upperIoo (K 0) (equilAt K j₀ Ktop (2 * m₀)) := by
        have h1 : K 1 ≤ xLim := le_ciInf hK1_le
        have h2 : xLim ≤ x 0 := ciInf_le hbdd 0
        exact mem_upperIoo.mpr ⟨lt_of_lt_of_le (hmap.lt_succ (by omega)) h1,
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr h2) (mem_upperIoo.mp hx₀).2⟩
      refine ⟨xLim, hlim, hfix, ?_⟩
      rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) hm0_le hxLim_mem with
        ⟨p, hp0, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
      · rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
        · exfalso
          have hj_lt : j < m₀ := by omega
          have h2j : j + j = 2 * j := by ring
          rw [h2j] at heq
          have hlt_succ : K (2 * j) < K (2 * j + 1) := hmap.lt_succ (by omega)
          have hev := hlim.eventually (Iio_mem_nhds (heq ▸ hlt_succ))
          obtain ⟨N, hN⟩ := hev.exists
          have hge_lim : K (2 * j) ≤ x N := heq ▸ ciInf_le hbdd N
          rcases eq_or_lt_of_le hge_lim with heqN | hgtN
          · exact hhit N (2 * j) (by omega) (by omega) heqN.symm
          · exact heven_enter N j hj_lt ⟨hgtN, hN⟩
        · exact Or.inl ⟨i, by omega, heq⟩
      · exact Or.inr (Or.inl ⟨p, hp2, hp_seg⟩)

/-- Forward invariance of the terminal tail $\tilde{\mathcal{V}} = (K_{2 m_{2s_0}}, K_{j_0})$ when
nonempty ($2 m_{2s_0} < j_0$) for all $\alpha \in (\bar{L}/(\bar{L} + 1), 1)$. -/
theorem mapsTo_tail_block {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {α : ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (htail : 2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) < j₀)
    (hα : α ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1) :
    Set.MapsTo (pbcMap g α)
      (upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus))) Ktop)
      (upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus))) Ktop) := by
  set m_tail := blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus)
  have hmap := h.toArbEquilibriaMap
  intro x hx
  have hx' := mem_upperIoo.mp hx
  have hK0 : K 0 ≤ K (2 * m_tail) := hmap.le_of_le (Nat.zero_le _) htail
  have hupp : (pbcMap g α x : WithTop ℝ) < Ktop :=
    (mem_upperIoo.mp (h.mapsTo_pbcMap_upperIoo ⟨hα.1, hα.2.le⟩
      (mem_upperIoo.mpr ⟨lt_of_le_of_lt hK0 hx'.1, hx'.2⟩))).2
  refine mem_upperIoo.mpr ⟨?_, hupp⟩
  have hx_eq : x ∈ upperIoo (K (2 * m_tail)) (equilAt K j₀ Ktop j₀) := by
    rwa [equilAt_of_ge le_rfl]
  rcases eq_K_or_mem_segIoo_of_subrange hmap htail le_rfl hx_eq with
    ⟨p, hp1, hp2, rfl⟩ | ⟨p, hp1, hp2, hp_seg⟩
  · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K hp2)]; exact hx'.1
  · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hgx : 0 ≤ g x - x := hmap.even_sub_nonneg hp2 ⟨i, rfl⟩ hp_seg
      have hstep_ge : x ≤ pbcMap g α x := by
        linarith [mul_nonneg (sub_pos.mpr hα.2).le hgx, pbcMap_sub_self g α x]
      exact lt_of_lt_of_le hx'.1 hstep_ge
    · have hi_mem : i ∈ iPlusSet j₀ Lminus Lplus :=
        mem_iPlusSet_of_tail (by omega) (by omega)
      have hm := (step_segIoo_of_mem_iPlusSet h hi_mem hα hp_seg).2
      exact lt_of_le_of_lt (hmap.le_of_le (by omega) (by omega)) (mem_segIoo_iff.mp hm).1

/-- No-circulation convergence on the terminal tail $\tilde{\mathcal{V}} = (K_{2 m_{2s_0}},
K_{j_0})$ for controls in $[\alpha_*, \alpha^*] \subset (\bar{L}/(\bar{L} + 1), 1)$. -/
theorem tendsto_tail_block {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (htail : 2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) < j₀)
    (hαStar : barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1) < αStar)
    (hαTop : αTop < 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x)
    (hx₀ : x 0 ∈
      upperIoo (K (2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus))) Ktop) :
    ∃ xLim : ℝ, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ Function.IsFixedPt g xLim ∧
      ((∃ i : ℕ, blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) ≤ i ∧
          i < j₀ / 2 ∧ xLim = K (2 * i + 1)) ∨
        (Odd j₀ ∧ (xLim : WithTop ℝ) = Ktop) ∨
        (∃ p : ℕ, 2 * blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) ≤ p ∧
          p < j₀ ∧ xLim ∈ segIoo K j₀ Ktop p) ∨
        ∃ j : ℕ, blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus) < j ∧
          2 * j < j₀ ∧ ∃ N : ℕ, x N = K (2 * j) ∧ xLim = K (2 * j)) := by
  set m_tail := blockBound j₀ Lminus Lplus (2 * numCircBlocks j₀ Lminus Lplus)
  have hmap := h.toArbEquilibriaMap
  have hbar := barL_div_add_one_mem_Ioo g j₀ K Ktop Lminus Lplus
  have hαIoo : ∀ n : ℕ, αSeq n ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 :=
    fun n ↦ ⟨lt_of_lt_of_le hαStar (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop⟩
  have hx_mem : ∀ n : ℕ, x n ∈ upperIoo (K (2 * m_tail)) Ktop := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih => rw [hx.step_eq_pbcMap n]; exact mapsTo_tail_block h htail (hαIoo n) ih
  by_cases hhit : ∃ N : ℕ, ∃ p : ℕ, 2 * m_tail < p ∧ p < j₀ ∧ x N = K p
  · obtain ⟨N, p, hp1, hp2, hxN⟩ := hhit
    have hfix := hmap.isFixedPt_K hp2
    have hshift : (fun k ↦ x (k + N)) = fun _ ↦ K p := by
      rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, hxN]
      exact (isPBCSolution_const_of_isFixedPt hfix (fun k ↦ αSeq (k + N))).eq_pbcTraj.symm
    have hlim : Filter.Tendsto x Filter.atTop (nhds (K p)) :=
      (Filter.tendsto_add_atTop_iff_nat N).mp (hshift ▸ tendsto_const_nhds)
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨K (j + j), hlim, hfix, Or.inr (Or.inr (Or.inr ⟨j, by omega, by omega, N,
        by simpa [two_mul] using hxN, by simp [two_mul]⟩))⟩
    · exact ⟨K (2 * i + 1), hlim, hfix, Or.inl ⟨i, by omega, by omega, rfl⟩⟩
  · by_cases hodd_enter : ∃ N : ℕ, ∃ i : ℕ, m_tail ≤ i ∧ i < j₀ / 2 ∧
        x N ∈ segIoo K j₀ Ktop (2 * i + 1)
    · obtain ⟨N, i, hi1, hi2, hxN⟩ := hodd_enter
      have hi_mem : i ∈ iPlusSet j₀ Lminus Lplus := mem_iPlusSet_of_tail hi1 hi2
      obtain ⟨_, xLim, hlim_s, hfix, hloc⟩ :=
        tendsto_segIoo_of_mem_iPlusSet h hi_mem hαStar hαTop (fun k ↦ hαSeq (k + N))
          (hx.shift N) (by simpa only [Nat.zero_add] using hxN)
      refine ⟨xLim, (Filter.tendsto_add_atTop_iff_nat N).mp hlim_s, hfix, ?_⟩
      rcases hloc with rfl | hm
      · exact Or.inl ⟨i, hi1, hi2, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨2 * i + 1, by omega, by omega, hm⟩))
    · push Not at hhit hodd_enter
      have heven_all : ∀ n : ℕ, ∃ i : ℕ, m_tail ≤ i ∧ 2 * i < j₀ ∧
          x n ∈ segIoo K j₀ Ktop (2 * i) := by
        intro n
        have hxn_eq : x n ∈ upperIoo (K (2 * m_tail)) (equilAt K j₀ Ktop j₀) := by
          rw [equilAt_of_ge le_rfl]; exact hx_mem n
        rcases eq_K_or_mem_segIoo_of_subrange hmap htail le_rfl hxn_eq with
          ⟨p, hp1, hp2, heq⟩ | ⟨p, hp1, hp2, hp_seg⟩
        · exact absurd heq (hhit n p hp1 hp2)
        · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hp1 hp2 hp_seg
            exact ⟨i, by omega, hp2, hp_seg⟩
          · exact absurd hp_seg (hodd_enter n i (by omega) (by omega))
      have hmono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
        obtain ⟨i, _, hi_lt, hseg⟩ := heven_all n
        have hgx := hmap.even_sub_nonneg hi_lt ⟨i, by ring⟩ hseg
        have h1α : 0 < 1 - αSeq n := sub_pos.mpr (hαIoo n).2
        linarith [mul_nonneg h1α.le hgx, hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
      have hbdd : BddAbove (Set.range x) := by
        cases Ktop with
        | coe k =>
          refine ⟨k, ?_⟩
          rintro _ ⟨n, rfl⟩
          exact (WithTop.coe_lt_coe.mp (mem_upperIoo.mp (hx_mem n)).2).le
        | top =>
          obtain ⟨heven_j0, _⟩ := hmap.even_and_bdd_of_top rfl
          refine ⟨K (j₀ - 1), ?_⟩
          rintro _ ⟨n, rfl⟩
          obtain ⟨i, _, hi_lt, hseg⟩ := heven_all n
          have hi1_lt : 2 * i + 1 < j₀ := by
            rcases heven_j0 with ⟨u, rfl⟩; omega
          rw [segIoo_of_add_one_lt hi1_lt] at hseg
          exact le_trans hseg.2.le (hmap.le_of_le (by omega) (by omega))
      have hlim := tendsto_atTop_ciSup hmono hbdd
      have hαTop_pos : 0 < αTop :=
        lt_of_lt_of_le (lt_trans hbar.1 hαStar) (le_trans (hαSeq 0).1 (hαSeq 0).2)
      have hfix := isFixedPt_of_tendsto_isPBCSolution hmap.continuous hx ⟨hαTop_pos, hαTop⟩
        (fun n ↦ ⟨le_trans (lt_trans hbar.1 hαStar).le (hαSeq n).1, (hαSeq n).2⟩) hlim
      set xLim := ⨆ n, x n
      have hx0_le : K (2 * m_tail) < xLim :=
        lt_of_lt_of_le (mem_upperIoo.mp hx₀).1 (le_ciSup hbdd 0)
      have hxLim_le_top : (xLim : WithTop ℝ) ≤ Ktop := by
        cases Ktop with
        | top => exact le_top
        | coe k =>
          exact WithTop.coe_le_coe.mpr (ciSup_le fun n ↦
            (WithTop.coe_lt_coe.mp (mem_upperIoo.mp (hx_mem n)).2).le)
      refine ⟨xLim, hlim, hfix, ?_⟩
      rcases lt_or_eq_of_le hxLim_le_top with hlt_top | heq_top
      · have hxLim_eq : xLim ∈ upperIoo (K (2 * m_tail)) (equilAt K j₀ Ktop j₀) := by
          rw [equilAt_of_ge le_rfl]; exact mem_upperIoo.mpr ⟨hx0_le, hlt_top⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap htail le_rfl hxLim_eq with
          ⟨p, hp1, hp2, heq⟩ | ⟨p, hp1, hp2, hp_seg⟩
        · rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
          · exfalso
            have h2j : j + j = 2 * j := by ring
            rw [h2j] at heq hp1 hp2
            have hgt_pred : K (2 * j - 1) < K (2 * j) := by
              have hsub : 2 * j - 1 + 1 = 2 * j := by omega
              simpa [hsub] using hmap.lt_succ (j := 2 * j - 1) (by omega)
            have hev := hlim.eventually (Ioi_mem_nhds (heq ▸ hgt_pred))
            obtain ⟨N, hN⟩ := hev.exists
            have hle_lim : x N ≤ K (2 * j) := heq ▸ le_ciSup hbdd N
            rcases eq_or_lt_of_le hle_lim with heqN | hltN
            · exact hhit N (2 * j) hp1 hp2 heqN
            · have hj1 : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
              have hsegN : x N ∈ segIoo K j₀ Ktop (2 * (j - 1) + 1) := by
                rw [segIoo_of_add_one_lt (by omega)]
                refine ⟨by simpa [hj1] using hN, ?_⟩
                convert hltN using 2; omega
              exact hodd_enter N (j - 1) (by omega) (by omega) hsegN
          · exact Or.inl ⟨i, by omega, by omega, heq⟩
        · exact Or.inr (Or.inr (Or.inl ⟨p, hp1, hp2, hp_seg⟩))
      · rcases Nat.even_or_odd j₀ with heven_j0 | hodd_j0
        · exfalso
          cases Ktop with
          | top => exact WithTop.coe_ne_top heq_top
          | coe k =>
            cases WithTop.coe_inj.mp heq_top
            have hle_pred : ∀ n : ℕ, x n ≤ K (j₀ - 1) := fun n ↦ by
              obtain ⟨i, _, hi_lt, hseg⟩ := heven_all n
              have hi1_lt : 2 * i + 1 < j₀ := by rcases heven_j0 with ⟨u, rfl⟩; omega
              rw [segIoo_of_add_one_lt hi1_lt] at hseg
              exact le_trans hseg.2.le (hmap.le_of_le (by omega) (by omega))
            have hK_lt : K (j₀ - 1) < xLim := WithTop.coe_lt_coe.mp hmap.coe_pred_lt_Ktop
            exact not_lt_of_ge (ciSup_le hle_pred) hK_lt
        · exact Or.inr (Or.inl ⟨hodd_j0, heq_top⟩)

end Papers.arxiv_2208_08980
