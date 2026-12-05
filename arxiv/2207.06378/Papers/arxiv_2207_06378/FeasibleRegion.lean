module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "A fast
   algorithm for the linear programming problem constrained with the Weighted power mean-Fuzzy
   Relational Equalities (WPM-FRE)", arXiv:2207.06378 (v1), https://arxiv.org/abs/2207.06378.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06378.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Feasible Region Characterization for WPM-FRE Systems

This module formalizes the index-set decomposition, single-equation solution characterization,
and full system feasible-region representation in terms of closed convex cells from Sections 2–3
of Amin Ghodousian and Sara Zal, *A fast algorithm for the linear programming problem constrained
with the Weighted power mean-Fuzzy Relational Equalities (WPM-FRE)* (`arXiv:2207.06378v1`).

## Main declarations

- `Papers.arxiv_2207_06378.rowUpperIdxSet`, `Papers.arxiv_2207_06378.rowInftyIdxSet`,
  `Papers.arxiv_2207_06378.rowActiveIdxSet`: index partition $J^-(i)$, $J^\infty(i)$, and
  $J(i)$ (Definition 1).
- `Papers.arxiv_2207_06378.theorem1_rowFeasibleSet_nonempty_iff`: necessary and sufficient
  condition for $S(a_i, b_i) \ne \emptyset$ (Theorem 1).
- `Papers.arxiv_2207_06378.corollary1_mem_rowFeasibleSet_iff`: coordinate characterization of
  $x' \in S(a_i, b_i)$ (Corollary 1).
- `Papers.arxiv_2207_06378.rowMaxSol`,
  `Papers.arxiv_2207_06378.theorem2_isGreatest_rowMaxSol`: unique maximum solution
  $\overline{X}(i)$ of $S(a_i, b_i)$ (Definition 2, Theorem 2).
- `Papers.arxiv_2207_06378.rowMinSol`,
  `Papers.arxiv_2207_06378.remark1_rowMaxSol_eq_rowMinSol`,
  `Papers.arxiv_2207_06378.theorem3_isMinimal_rowMinSol`,
  `Papers.arxiv_2207_06378.theorem3_nondegenerate_witness`: minimal candidate solutions
  $\underline{X}(i, j)$ (Definition 3, Remark 1, Theorem 3).
- `Papers.arxiv_2207_06378.theorem4_rowFeasibleSet_eq_iUnion`: decomposition
  $S(a_i, b_i) = \bigcup_{j \in J(i)} [\underline{X}(i, j), \overline{X}(i)]$ (Theorem 4).
- `Papers.arxiv_2207_06378.matMaxSol`, `Papers.arxiv_2207_06378.activeChoiceSet`,
  `Papers.arxiv_2207_06378.activeChoiceFinset`, `Papers.arxiv_2207_06378.choiceMinSol`:
  global upper bound $\overline{X}$, active index selections $E$, and cell lower bounds
  $\underline{X}(e)$ (Definitions 4–6).
- `Papers.arxiv_2207_06378.theorem5_feasibleSet_eq_iUnion`,
  `Papers.arxiv_2207_06378.cell_isClosed_and_convex`,
  `Papers.arxiv_2207_06378.corollary2_feasibleSet_nonempty_iff`: cell decomposition
  $S(A, b) = \bigcup_{e \in E} [\underline{X}(e), \overline{X}]$, closedness and convexity of
  each cell, and feasibility criterion $\overline{X} \in S(A, b)$ (Theorem 5, Corollary 2).

## Source correspondence

- Section 2, Theorem 1 (`main.tex:116`): `theorem1_rowFeasibleSet_nonempty_iff`.
- Section 2, Definition 1 (`main.tex:122`): `rowUpperIdxSet`, `rowInftyIdxSet`,
  `rowActiveIdxSet`.
- Section 2, Corollary 1 (`main.tex:130`): `corollary1_mem_rowFeasibleSet_iff`.
- Section 2, Definition 2 (`main.tex:140`) & Theorem 2 (`main.tex:144`): `rowMaxSol`,
  `theorem2_isGreatest_rowMaxSol`.
- Section 2, Definition 3 (`main.tex:150`), Remark 1 (`main.tex:154`), Theorem 3 (`main.tex:158`):
  `rowMinSol`, `remark1_rowMaxSol_eq_rowMinSol`, `theorem3_isMinimal_rowMinSol`.
- Section 2, Theorem 4 (`main.tex:168`): `theorem4_rowFeasibleSet_eq_iUnion`.
- Section 3, Definitions 4–6 (`main.tex:182-190`): `matMaxSol`, `activeChoiceSet`,
  `activeChoiceFinset`, `choiceMinSol`.
- Section 3, Theorem 5 (`main.tex:198`) & cell properties (`main.tex:194`):
  `theorem5_feasibleSet_eq_iUnion`, `cell_isClosed_and_convex`.
- Section 3, Corollary 2 (`main.tex:208`): `corollary2_feasibleSet_nonempty_iff`.

## Formalization Notes

In `arXiv:2207.06378v1` (Section 2, Theorem 3, `main.tex:158`), the statement that
$\underline{X}(i, j_0)$ is minimal in $S(a_i, b_i)$ for every $j_0 \in J(i)$ requires excluding
boundary ties $a_{ij} = b_i / w^{1/p}$ at indices $j \ne j_0$ when
$\underline{X}(i, j_0)_{j_0} > 0$: if $a_{ij} = b_i / w^{1/p}$ for some $j \ne j_0$, then
$\underline{X}(i, j) = \mathbf{0} \lneq \underline{X}(i, j_0)$ also lies in $S(a_i, b_i)$.
`theorem3_isMinimal_rowMinSol` includes the necessary and sufficient condition
`solveCoord w p (a j₀) b = 0 ∨ ∀ j ≠ j₀, (a j : ℝ) < (b : ℝ) / w ^ (1 / p)` (verified in
`theorem3_isMinimal_rowMinSol_iff`), and `theorem3_boundary_counterexample` exhibits the
boundary counterexample for $n = 2$, $w = 1/2$, $p = 1$, $a = (1/2, 1)$, $b = 1/2$, $j_0 = 0$.
-/

public section

namespace Papers.arxiv_2207_06378

open unitInterval

section IndexSetsAndRowSolutions

/-- **Definition 1 (`main.tex:122`)**: upper infeasible index set
$J^-(i) = \{j \in J : a_{ij} > b_i / w^{1/p}\}$. -/
noncomputable def rowUpperIdxSet {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ (b : ℝ) / w ^ (1 / p) < (a j : ℝ)

/-- Unapplied definitional equation for `rowUpperIdxSet`. -/
lemma rowUpperIdxSet_def {n : ℕ} (w p : ℝ) :
    rowUpperIdxSet (n := n) w p = fun a b ↦ by
      classical
      exact Finset.univ.filter fun j ↦ (b : ℝ) / w ^ (1 / p) < (a j : ℝ) := by
  unfold rowUpperIdxSet; rfl

/-- Membership characterization for `rowUpperIdxSet`. -/
@[simp, grind =]
lemma mem_rowUpperIdxSet_iff {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) (j : Fin n) :
    j ∈ rowUpperIdxSet w p a b ↔ (b : ℝ) / w ^ (1 / p) < (a j : ℝ) := by
  classical
  simp [rowUpperIdxSet]

/-- **Definition 1 (`main.tex:122`)**: unconstrained index set
$J^\infty(i) = \{j \in J : b_i^p \ge 1 - w \land a_{ij} < ((b_i^p + w - 1)/w)^{1/p}\}$. -/
noncomputable def rowInftyIdxSet {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦
    1 - w ≤ (b : ℝ) ^ p ∧ (a j : ℝ) < (((b : ℝ) ^ p + w - 1) / w) ^ (1 / p)

/-- Unapplied definitional equation for `rowInftyIdxSet`. -/
lemma rowInftyIdxSet_def {n : ℕ} (w p : ℝ) :
    rowInftyIdxSet (n := n) w p = fun a b ↦ by
      classical
      exact Finset.univ.filter fun j ↦
        1 - w ≤ (b : ℝ) ^ p ∧ (a j : ℝ) < (((b : ℝ) ^ p + w - 1) / w) ^ (1 / p) := by
  unfold rowInftyIdxSet; rfl

/-- Membership characterization for `rowInftyIdxSet`. -/
@[simp, grind =]
lemma mem_rowInftyIdxSet_iff {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) (j : Fin n) :
    j ∈ rowInftyIdxSet w p a b ↔
      1 - w ≤ (b : ℝ) ^ p ∧ (a j : ℝ) < (((b : ℝ) ^ p + w - 1) / w) ^ (1 / p) := by
  classical
  simp [rowInftyIdxSet]

/-- **Definition 1 (`main.tex:122`)**: active index set
$J(i) = J \setminus (J^-(i) \cup J^\infty(i))$. -/
noncomputable def rowActiveIdxSet {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) : Finset (Fin n) :=
  Finset.univ \ (rowUpperIdxSet w p a b ∪ rowInftyIdxSet w p a b)

/-- Unapplied definitional equation for `rowActiveIdxSet`. -/
lemma rowActiveIdxSet_def {n : ℕ} (w p : ℝ) :
    rowActiveIdxSet (n := n) w p = fun a b ↦
      Finset.univ \ (rowUpperIdxSet w p a b ∪ rowInftyIdxSet w p a b) := by
  unfold rowActiveIdxSet; rfl

/-- Membership characterization for `rowActiveIdxSet`. -/
@[simp, grind =]
lemma mem_rowActiveIdxSet_iff {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) (j : Fin n) :
    j ∈ rowActiveIdxSet w p a b ↔
      j ∉ rowUpperIdxSet w p a b ∧ j ∉ rowInftyIdxSet w p a b := by
  simp [rowActiveIdxSet, not_or]

/-- For $w \in (0, 1)$ and $p > 0$, $J^-(i)$ and $J^\infty(i)$ are disjoint. -/
lemma rowUpperIdxSet_disjoint_rowInftyIdxSet {n : ℕ} {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (a : Fin n → unitInterval) (b : unitInterval) :
    Disjoint (rowUpperIdxSet w p a b) (rowInftyIdxSet w p a b) := by
  rw [Finset.disjoint_left]
  intro j hjU hjI
  rw [mem_rowUpperIdxSet_iff] at hjU
  rw [mem_rowInftyIdxSet_iff] at hjI
  rcases hjI with ⟨hbp, hlt⟩
  have hchain : (b : ℝ) / w ^ (1 / p) < (((b : ℝ) ^ p + w - 1) / w) ^ (1 / p) :=
    hjU.trans hlt
  have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
  have hleft_nonneg : 0 ≤ (b : ℝ) / w ^ (1 / p) := div_nonneg b.2.1 hw_rpow_pos.le
  have hnum_nonneg : 0 ≤ ((b : ℝ) ^ p + w - 1) / w := div_nonneg (by linarith) hw0.le
  have hrpow := Real.rpow_lt_rpow hleft_nonneg hchain hp
  rw [Real.div_rpow b.2.1 hw_rpow_pos.le, ← Real.rpow_mul hw0.le,
    one_div_mul_cancel hp.ne', Real.rpow_one, ← Real.rpow_mul hnum_nonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one] at hrpow
  have hmul : (b : ℝ) ^ p < (b : ℝ) ^ p + w - 1 := (div_lt_div_iff_of_pos_right hw0).mp hrpow
  linarith

/-- Explicit inequality characterization of membership in `rowActiveIdxSet`. -/
lemma mem_rowActiveIdxSet_iff_le_and_branch {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) (j : Fin n) :
    j ∈ rowActiveIdxSet w p a b ↔
      (a j : ℝ) ≤ (b : ℝ) / w ^ (1 / p) ∧
        ((b : ℝ) ^ p < 1 - w ∨ (((b : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a j : ℝ)) := by
  rw [mem_rowActiveIdxSet_iff, mem_rowUpperIdxSet_iff, mem_rowInftyIdxSet_iff,
    not_lt, not_and_or, not_le, not_lt]

/-- **Theorem 1 (`main.tex:116`)**: necessary and sufficient condition for
$S(a_i, b_i) \ne \emptyset$. -/
theorem theorem1_rowFeasibleSet_nonempty_iff {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (a : Fin n → unitInterval) (b : unitInterval) :
    (rowFeasibleSet w p a b).Nonempty ↔
      (∀ j : Fin n, (a j : ℝ) ≤ (b : ℝ) / w ^ (1 / p)) ∧
        ∃ j₀ : Fin n, (b : ℝ) ^ p < 1 - w ∨
          (((b : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a j₀ : ℝ) := by
  constructor
  · rintro ⟨x, hx⟩
    have hle : ∀ j : Fin n, (a j : ℝ) ≤ (b : ℝ) / w ^ (1 / p) := by
      intro j
      by_contra! hgt
      have hemp := lemma1_empty_of_gt_div_rpow (a := a) (b := b) hw0 hw1 hp hgt
      rw [hemp] at hx
      exact Set.notMem_empty x hx
    refine ⟨hle, ?_⟩
    rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff] at hx
    rcases hx with ⟨_, j₀, hj₀⟩
    refine ⟨j₀, ?_⟩
    by_contra! hneg
    rcases hneg with ⟨hbp, hlt⟩
    have hstrict := lemma2_lt_of_lt_threshold hw0 hw1 hp hbp hlt (x j₀)
    exact hstrict.ne hj₀
  · rintro ⟨hle, j₀, hbranch⟩
    refine ⟨Pi.single j₀ (solveCoord w p (a j₀) b), ?_⟩
    rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff]
    refine ⟨?_, j₀, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · subst hj
        rw [Pi.single_eq_same]
        exact (wpm_solveCoord_eq hw0 hw1 hp (hle j) hbranch).le
      · rw [Pi.single_eq_of_ne hj, ← Subtype.coe_le_coe, wpm_zero_right hw0 hw1 hp]
        have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
        have := (le_div_iff₀ hw_rpow_pos).mp (hle j)
        linarith
    · rw [Pi.single_eq_same]
      exact wpm_solveCoord_eq hw0 hw1 hp (hle j₀) hbranch

/-- Index-set form of Theorem 1: $S(a_i, b_i) \ne \emptyset$ iff $J^-(i) = \emptyset$ and
$J(i) \ne \emptyset$. -/
lemma rowFeasibleSet_nonempty_iff_idxSet {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (a : Fin n → unitInterval) (b : unitInterval) :
    (rowFeasibleSet w p a b).Nonempty ↔
      rowUpperIdxSet w p a b = ∅ ∧ (rowActiveIdxSet w p a b).Nonempty := by
  rw [theorem1_rowFeasibleSet_nonempty_iff hw0 hw1 hp]
  constructor
  · rintro ⟨hle, j₀, hbranch⟩
    have hU : rowUpperIdxSet w p a b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_rowUpperIdxSet_iff] at hj
      exact not_lt_of_ge (hle j) hj
    refine ⟨hU, j₀, ?_⟩
    rw [mem_rowActiveIdxSet_iff_le_and_branch]
    exact ⟨hle j₀, hbranch⟩
  · rintro ⟨hU, j₀, hj₀⟩
    have hle : ∀ j : Fin n, (a j : ℝ) ≤ (b : ℝ) / w ^ (1 / p) := by
      intro j
      by_contra! hgt
      have hmem : j ∈ rowUpperIdxSet w p a b := (mem_rowUpperIdxSet_iff w p a b j).mpr hgt
      rw [hU] at hmem
      exact Finset.notMem_empty j hmem
    rw [mem_rowActiveIdxSet_iff_le_and_branch] at hj₀
    exact ⟨hle, j₀, hj₀.2⟩

/-- Coordinate characterization of membership in `rowFeasibleSet` in terms of `solveCoord`. -/
lemma mem_rowFeasibleSet_iff_solveCoord {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (a : Fin n → unitInterval) (b : unitInterval) (x' : Fin n → unitInterval) :
    x' ∈ rowFeasibleSet w p a b ↔
      rowUpperIdxSet w p a b = ∅ ∧
      (rowActiveIdxSet w p a b).Nonempty ∧
      (∀ j ∈ rowActiveIdxSet w p a b, x' j ≤ solveCoord w p (a j) b) ∧
      ∃ j₀ ∈ rowActiveIdxSet w p a b, x' j₀ = solveCoord w p (a j₀) b := by
  constructor
  · intro hx
    rcases (rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp a b).mp ⟨x', hx⟩ with ⟨hU, hAct⟩
    rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff] at hx
    rcases hx with ⟨hle_all, j₀, hj₀_eq⟩
    have hj₀_act : j₀ ∈ rowActiveIdxSet w p a b := by
      rw [mem_rowActiveIdxSet_iff]
      refine ⟨hU ▸ Finset.notMem_empty j₀, fun hj₀I ↦ ?_⟩
      rw [mem_rowInftyIdxSet_iff] at hj₀I
      exact (lemma2_lt_of_lt_threshold hw0 hw1 hp hj₀I.1 hj₀I.2 (x' j₀)).ne hj₀_eq
    refine ⟨hU, hAct, ?_, j₀, hj₀_act, ?_⟩
    · intro j hj
      rw [mem_rowActiveIdxSet_iff_le_and_branch] at hj
      exact (wpm_le_iff_le_solveCoord hw0 hw1 hp hj.1 hj.2 (x' j)).mp (hle_all j)
    · rw [mem_rowActiveIdxSet_iff_le_and_branch] at hj₀_act
      rcases (lemma3_unique_sol hw0 hw1 hp hj₀_act.1 hj₀_act.2).1 with ⟨_, _, huniq⟩
      exact (huniq (x' j₀) hj₀_eq).trans
        (huniq _ (wpm_solveCoord_eq hw0 hw1 hp hj₀_act.1 hj₀_act.2)).symm
  · rintro ⟨hU, _, hle_act, j₀, hj₀_act, hj₀_eq⟩
    rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff]
    refine ⟨?_, j₀, ?_⟩
    · intro j
      have hjU : j ∉ rowUpperIdxSet w p a b := hU ▸ Finset.notMem_empty j
      by_cases hjI : j ∈ rowInftyIdxSet w p a b
      · rw [mem_rowInftyIdxSet_iff] at hjI
        exact (lemma2_lt_of_lt_threshold hw0 hw1 hp hjI.1 hjI.2 (x' j)).le
      · have hj_act : j ∈ rowActiveIdxSet w p a b :=
          (mem_rowActiveIdxSet_iff w p a b j).mpr ⟨hjU, hjI⟩
        have hbranch := (mem_rowActiveIdxSet_iff_le_and_branch w p a b j).mp hj_act
        exact (wpm_le_iff_le_solveCoord hw0 hw1 hp hbranch.1 hbranch.2 (x' j)).mpr
          (hle_act j hj_act)
    · have hbranch := (mem_rowActiveIdxSet_iff_le_and_branch w p a b j₀).mp hj₀_act
      rw [hj₀_eq]
      exact wpm_solveCoord_eq hw0 hw1 hp hbranch.1 hbranch.2

/-- **Corollary 1 (`main.tex:130`)**: coordinate characterization of all feasible solutions of
$S(a_i, b_i)$. -/
theorem corollary1_mem_rowFeasibleSet_iff {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (a : Fin n → unitInterval) (b : unitInterval) (x' : Fin n → unitInterval) :
    x' ∈ rowFeasibleSet w p a b ↔
      rowUpperIdxSet w p a b = ∅ ∧
      (rowActiveIdxSet w p a b).Nonempty ∧
      (∀ j ∈ rowActiveIdxSet w p a b,
        (x' j : ℝ) ≤ (((b : ℝ) ^ p - w * (a j : ℝ) ^ p) / (1 - w)) ^ (1 / p)) ∧
      ∃ j₀ ∈ rowActiveIdxSet w p a b,
        (x' j₀ : ℝ) = (((b : ℝ) ^ p - w * (a j₀ : ℝ) ^ p) / (1 - w)) ^ (1 / p) := by
  rw [mem_rowFeasibleSet_iff_solveCoord hw0 hw1 hp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hval : ∀ j ∈ rowActiveIdxSet w p a b,
      (solveCoord w p (a j) b : ℝ) =
        (((b : ℝ) ^ p - w * (a j : ℝ) ^ p) / (1 - w)) ^ (1 / p) := by
    intro j hj
    have hbr := (mem_rowActiveIdxSet_iff_le_and_branch w p a b j).mp hj
    exact solveCoord_val hw0 hw1 hp hbr.1 hbr.2
  refine ⟨?_, ?_⟩
  · rintro ⟨hle, j₀, hj₀, heq⟩
    exact ⟨fun j hj ↦ hval j hj ▸ Subtype.coe_le_coe.mpr (hle j hj),
      j₀, hj₀, hval j₀ hj₀ ▸ congrArg Subtype.val heq⟩
  · rintro ⟨hle, j₀, hj₀, heq⟩
    exact ⟨fun j hj ↦ Subtype.coe_le_coe.mp ((hval j hj).symm ▸ hle j hj),
      j₀, hj₀, Subtype.ext (heq.trans (hval j₀ hj₀).symm)⟩

/-- **Definition 2 (`main.tex:140`)**: candidate maximum solution $\overline{X}(i)$ of
$S(a_i, b_i)$, taking $((b_i^p - w a_{ij}^p)/(1 - w))^{1/p}$ on $J(i)$ and $1$ outside $J(i)$. -/
noncomputable def rowMaxSol {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) : Fin n → unitInterval := by
  classical
  exact fun j ↦ if j ∈ rowActiveIdxSet w p a b then solveCoord w p (a j) b else 1

/-- Unapplied definitional equation for `rowMaxSol`. -/
lemma rowMaxSol_def {n : ℕ} (w p : ℝ) :
    rowMaxSol (n := n) w p = fun a b ↦ by
      classical
      exact fun j ↦ if j ∈ rowActiveIdxSet w p a b then solveCoord w p (a j) b else 1 := by
  unfold rowMaxSol; rfl

/-- Coordinate evaluation of `rowMaxSol` on `rowActiveIdxSet`. -/
@[simp, grind =]
lemma rowMaxSol_apply_of_mem {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) {j : Fin n} (hj : j ∈ rowActiveIdxSet w p a b) :
    rowMaxSol w p a b j = solveCoord w p (a j) b := by
  classical
  simp [rowMaxSol, hj]

/-- Coordinate evaluation of `rowMaxSol` outside `rowActiveIdxSet`. -/
@[simp, grind =]
lemma rowMaxSol_apply_of_not_mem {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) {j : Fin n} (hj : j ∉ rowActiveIdxSet w p a b) :
    rowMaxSol w p a b j = 1 := by
  classical
  simp [rowMaxSol, hj]

/-- **Theorem 2 (`main.tex:144`)**: when $S(a_i, b_i) \ne \emptyset$, $\overline{X}(i)$ is the
greatest element of $S(a_i, b_i)$. -/
theorem theorem2_isGreatest_rowMaxSol {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a : Fin n → unitInterval} {b : unitInterval}
    (hne : (rowFeasibleSet w p a b).Nonempty) :
    IsGreatest (rowFeasibleSet w p a b) (rowMaxSol w p a b) := by
  rcases (rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp a b).mp hne with ⟨hU, hAct⟩
  refine ⟨?_, ?_⟩
  · rw [mem_rowFeasibleSet_iff_solveCoord hw0 hw1 hp]
    rcases hAct with ⟨j₀, hj₀⟩
    refine ⟨hU, ⟨j₀, hj₀⟩, ?_, j₀, hj₀, rowMaxSol_apply_of_mem w p a b hj₀⟩
    intro j hj
    rw [rowMaxSol_apply_of_mem w p a b hj]
  · intro x' hx' j
    rw [mem_rowFeasibleSet_iff_solveCoord hw0 hw1 hp] at hx'
    by_cases hj : j ∈ rowActiveIdxSet w p a b
    · rw [rowMaxSol_apply_of_mem w p a b hj]
      exact hx'.2.2.1 j hj
    · rw [rowMaxSol_apply_of_not_mem w p a b hj]
      exact (x' j).2.2

/-- **Definition 3 (`main.tex:150`)**: minimal candidate solution $\underline{X}(i, j)$ supported
at coordinate $j \in J(i)$. -/
noncomputable def rowMinSol {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) (j : Fin n) : Fin n → unitInterval :=
  Pi.single j (solveCoord w p (a j) b)

/-- Unapplied definitional equation for `rowMinSol`. -/
lemma rowMinSol_def {n : ℕ} (w p : ℝ) :
    rowMinSol (n := n) w p = fun a b j ↦ Pi.single j (solveCoord w p (a j) b) := by
  unfold rowMinSol; rfl

/-- Diagonal evaluation of `rowMinSol`. -/
@[simp, grind =]
lemma rowMinSol_apply_self {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) (j : Fin n) :
    rowMinSol w p a b j j = solveCoord w p (a j) b := by
  simp [rowMinSol]

/-- Off-diagonal evaluation of `rowMinSol`. -/
@[simp, grind =]
lemma rowMinSol_apply_ne {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) {j k : Fin n} (hk : k ≠ j) :
    rowMinSol w p a b j k = 0 := by
  simp [rowMinSol, hk]

/-- **Remark 1 (`main.tex:154`)**: for $j \in J(i)$,
$\overline{X}(i)_j = \underline{X}(i, j)_j$. -/
lemma remark1_rowMaxSol_eq_rowMinSol {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval)
    (b : unitInterval) {j : Fin n} (hj : j ∈ rowActiveIdxSet w p a b) :
    rowMaxSol w p a b j = rowMinSol w p a b j j := by
  simp [hj]

/-- When $S(a_i, b_i) \ne \emptyset$ and $j_0 \in J(i)$,
$\underline{X}(i, j_0) \in S(a_i, b_i)$. -/
lemma rowMinSol_mem_rowFeasibleSet {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a : Fin n → unitInterval} {b : unitInterval}
    (hne : (rowFeasibleSet w p a b).Nonempty)
    {j₀ : Fin n} (hj₀ : j₀ ∈ rowActiveIdxSet w p a b) :
    rowMinSol w p a b j₀ ∈ rowFeasibleSet w p a b := by
  rcases (rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp a b).mp hne with ⟨hU, hAct⟩
  rw [mem_rowFeasibleSet_iff_solveCoord hw0 hw1 hp]
  refine ⟨hU, hAct, ?_, j₀, hj₀, rowMinSol_apply_self w p a b j₀⟩
  intro j _
  by_cases hj : j = j₀
  · subst hj
    rw [rowMinSol_apply_self]
  · rw [rowMinSol_apply_ne w p a b hj]
    exact (solveCoord w p (a j) b).2.1

/-- **Theorem 3 (`main.tex:158`, repaired boundary condition)**: when $S(a_i, b_i) \ne \emptyset$
and $j_0 \in J(i)$, $\underline{X}(i, j_0)$ is a minimal element of $S(a_i, b_i)$ provided either
$\underline{X}(i, j_0)_{j_0} = 0$ or $a_{ij} < b_i / w^{1/p}$ for every $j \ne j_0$. -/
theorem theorem3_isMinimal_rowMinSol {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a : Fin n → unitInterval} {b : unitInterval}
    (hne : (rowFeasibleSet w p a b).Nonempty)
    {j₀ : Fin n} (hj₀ : j₀ ∈ rowActiveIdxSet w p a b)
    (hstrict : solveCoord w p (a j₀) b = 0 ∨
      ∀ j : Fin n, j ≠ j₀ → (a j : ℝ) < (b : ℝ) / w ^ (1 / p)) :
    Minimal (· ∈ rowFeasibleSet w p a b) (rowMinSol w p a b j₀) := by
  refine ⟨rowMinSol_mem_rowFeasibleSet hw0 hw1 hp hne hj₀, ?_⟩
  intro y hy hy_le
  rcases hstrict with hzero | hlt_all
  · intro k
    by_cases hk : k = j₀
    · subst hk; rw [rowMinSol_apply_self, hzero]; exact (y k).2.1
    · rw [rowMinSol_apply_ne w p a b hk]; exact (y k).2.1
  · have hbranch := (mem_rowActiveIdxSet_iff_le_and_branch w p a b j₀).mp hj₀
    rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff] at hy
    rcases hy with ⟨_, k, hk_eq⟩
    have hk_eq_j₀ : k = j₀ := by
      by_contra hne_k
      have hyk0 : y k = 0 :=
        le_antisymm ((hy_le k).trans_eq (rowMinSol_apply_ne w p a b hne_k)) (y k).2.1
      have hlt_b : wpm w p (a k) (y k) < b := by
        rw [hyk0, ← Subtype.coe_lt_coe, wpm_zero_right hw0 hw1 hp]
        have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
        have := (lt_div_iff₀ hw_rpow_pos).mp (hlt_all k hne_k)
        linarith
      exact hlt_b.ne hk_eq
    subst hk_eq_j₀
    rcases (lemma3_unique_sol hw0 hw1 hp hbranch.1 hbranch.2).1 with ⟨_, _, huniq⟩
    have hyj₀ : y k = solveCoord w p (a k) b :=
      (huniq (y k) hk_eq).trans (huniq _ (wpm_solveCoord_eq hw0 hw1 hp hbranch.1 hbranch.2)).symm
    intro j
    by_cases hj : j = k
    · subst hj; rw [rowMinSol_apply_self, hyj₀]
    · rw [rowMinSol_apply_ne w p a b hj]; exact (y j).2.1

/-- Necessary and sufficient criterion for minimality of `rowMinSol w p a b j₀` in
`rowFeasibleSet w p a b`. -/
theorem theorem3_isMinimal_rowMinSol_iff {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a : Fin n → unitInterval} {b : unitInterval}
    (hne : (rowFeasibleSet w p a b).Nonempty)
    {j₀ : Fin n} (hj₀ : j₀ ∈ rowActiveIdxSet w p a b) :
    Minimal (· ∈ rowFeasibleSet w p a b) (rowMinSol w p a b j₀) ↔
      solveCoord w p (a j₀) b = 0 ∨
        ∀ j : Fin n, j ≠ j₀ → (a j : ℝ) < (b : ℝ) / w ^ (1 / p) := by
  refine ⟨?_, theorem3_isMinimal_rowMinSol hw0 hw1 hp hne hj₀⟩
  intro hmin
  by_cases hzero : solveCoord w p (a j₀) b = 0
  · exact Or.inl hzero
  · right
    intro j hj_ne
    by_contra! hge
    rcases (rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp a b).mp hne with ⟨hU, _⟩
    have hle_j : (a j : ℝ) ≤ (b : ℝ) / w ^ (1 / p) := by
      by_contra! hgt
      exact Finset.notMem_empty j (hU ▸ (mem_rowUpperIdxSet_iff w p a b j).mpr hgt)
    have heq_j : (a j : ℝ) = (b : ℝ) / w ^ (1 / p) := le_antisymm hle_j hge
    have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
    have hb_eq : (b : ℝ) = w ^ (1 / p) * (a j : ℝ) := by
      have := (div_eq_iff hw_rpow_pos.ne').mp heq_j.symm
      linarith
    have h0_mem : (0 : Fin n → unitInterval) ∈ rowFeasibleSet w p a b := by
      rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff]
      refine ⟨?_, j, ?_⟩
      · intro k
        rw [Pi.zero_apply, ← Subtype.coe_le_coe, wpm_zero_right hw0 hw1 hp]
        by_contra! hgt
        have hgt_div : (b : ℝ) / w ^ (1 / p) < (a k : ℝ) :=
          (div_lt_iff₀ hw_rpow_pos).mpr (by linarith)
        exact Finset.notMem_empty k (hU ▸ (mem_rowUpperIdxSet_iff w p a b k).mpr hgt_div)
      · rw [Pi.zero_apply, ← Subtype.coe_inj, wpm_zero_right hw0 hw1 hp]
        exact hb_eq.symm
    have hle_zero : rowMinSol w p a b j₀ ≤ (0 : Fin n → unitInterval) :=
      hmin.2 h0_mem fun k ↦ (rowMinSol w p a b j₀ k).2.1
    have hle_j₀ := hle_zero j₀
    rw [rowMinSol_apply_self, Pi.zero_apply] at hle_j₀
    exact hzero (le_antisymm hle_j₀ (solveCoord w p (a j₀) b).2.1)

/-- Boundary counterexample to the unqualified Theorem 3 of `arXiv:2207.06378v1`
(`main.tex:158`): for $n = 2$, $w = 1/2$, $p = 1$, $a = (1/2, 1)$, $b = 1/2$, and
$j_0 = 0 \in J(i)$, $\underline{X}(i, 0) = (1/2, 0)$ strictly dominates the feasible solution
$(0, 0) = \underline{X}(i, 1)$. -/
theorem theorem3_boundary_counterexample :
    let w : ℝ := 1 / 2
    let p : ℝ := 1
    let a : Fin 2 → unitInterval := ![⟨1 / 2, by norm_num⟩, ⟨1, by norm_num⟩]
    let b : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < w ∧ w < 1 ∧ 0 < p ∧
      (rowFeasibleSet w p a b).Nonempty ∧
      (0 : Fin 2) ∈ rowActiveIdxSet w p a b ∧
      ¬ Minimal (· ∈ rowFeasibleSet w p a b) (rowMinSol w p a b 0) := by
  intro w p a b
  have hw0 : 0 < w := by norm_num [w]
  have hw1 : w < 1 := by norm_num [w]
  have hp : 0 < p := by norm_num [p]
  have h0_act : (0 : Fin 2) ∈ rowActiveIdxSet w p a b := by
    rw [mem_rowActiveIdxSet_iff_le_and_branch]
    norm_num [w, p, a, b]
  have hne : (rowFeasibleSet w p a b).Nonempty := by
    rw [rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp]
    refine ⟨?_, 0, h0_act⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_rowUpperIdxSet_iff] at hj
    fin_cases j <;> norm_num [w, p, a, b] at hj
  refine ⟨hw0, hw1, hp, hne, h0_act, ?_⟩
  rw [theorem3_isMinimal_rowMinSol_iff hw0 hw1 hp hne h0_act]
  push Not
  refine ⟨?_, 1, by decide, ?_⟩
  · intro hzero
    have hval := congrArg Subtype.val hzero
    have hbr := (mem_rowActiveIdxSet_iff_le_and_branch w p a b 0).mp h0_act
    rw [solveCoord_val hw0 hw1 hp hbr.1 hbr.2] at hval
    norm_num [w, p, a, b] at hval
  · norm_num [w, p, a, b]

/-- Non-degenerate positive witness for Theorem 3 (`theorem3_isMinimal_rowMinSol`): for
$n = 2$, $w = 1/2$, $p = 1$, $a = (1/2, 1/2)$, $b = 1/2$, and $j_0 = 0 \in J(i)$, all
hypotheses of `theorem3_isMinimal_rowMinSol` hold with $\underline{X}(i, 0)_0 = 1/2 \ne 0$ and
$a_{i 1} = 1/2 < 1 = b_i / w^{1/p}$, so $\underline{X}(i, 0) = (1/2, 0)$ is minimal in
$S(a_i, b_i)$. -/
theorem theorem3_nondegenerate_witness :
    let w : ℝ := 1 / 2
    let p : ℝ := 1
    let a : Fin 2 → unitInterval := ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let b : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < w ∧ w < 1 ∧ 0 < p ∧
      (rowFeasibleSet w p a b).Nonempty ∧
      (0 : Fin 2) ∈ rowActiveIdxSet w p a b ∧
      solveCoord w p (a 0) b ≠ 0 ∧
      (∀ j : Fin 2, j ≠ 0 → (a j : ℝ) < (b : ℝ) / w ^ (1 / p)) ∧
      Minimal (· ∈ rowFeasibleSet w p a b) (rowMinSol w p a b 0) := by
  intro w p a b
  have hw0 : 0 < w := by norm_num [w]
  have hw1 : w < 1 := by norm_num [w]
  have hp : 0 < p := by norm_num [p]
  have h0_act : (0 : Fin 2) ∈ rowActiveIdxSet w p a b := by
    rw [mem_rowActiveIdxSet_iff_le_and_branch]
    norm_num [w, p, a, b]
  have hne : (rowFeasibleSet w p a b).Nonempty := by
    rw [rowFeasibleSet_nonempty_iff_idxSet hw0 hw1 hp]
    refine ⟨?_, 0, h0_act⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_rowUpperIdxSet_iff] at hj
    fin_cases j <;> norm_num [w, p, a, b] at hj
  have hnz : solveCoord w p (a 0) b ≠ 0 := by
    intro hzero
    have hval := congrArg Subtype.val hzero
    have hbr := (mem_rowActiveIdxSet_iff_le_and_branch w p a b 0).mp h0_act
    rw [solveCoord_val hw0 hw1 hp hbr.1 hbr.2] at hval
    norm_num [w, p, a, b] at hval
  have hlt_all : ∀ j : Fin 2, j ≠ 0 → (a j : ℝ) < (b : ℝ) / w ^ (1 / p) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num [w, p, a, b]
  exact ⟨hw0, hw1, hp, hne, h0_act, hnz, hlt_all,
    theorem3_isMinimal_rowMinSol hw0 hw1 hp hne h0_act (Or.inr hlt_all)⟩

/-- **Theorem 4 (`main.tex:168`)**: for $S(a_i, b_i) \ne \emptyset$,
$S(a_i, b_i) = \bigcup_{j \in J(i)} [\underline{X}(i, j), \overline{X}(i)]$. -/
theorem theorem4_rowFeasibleSet_eq_iUnion {n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a : Fin n → unitInterval} {b : unitInterval}
    (hne : (rowFeasibleSet w p a b).Nonempty) :
    rowFeasibleSet w p a b =
      ⋃ j ∈ rowActiveIdxSet w p a b, Set.Icc (rowMinSol w p a b j) (rowMaxSol w p a b) := by
  have hmax := theorem2_isGreatest_rowMaxSol hw0 hw1 hp hne
  ext x'
  simp only [Set.mem_iUnion, exists_prop, Set.mem_Icc]
  constructor
  · intro hx'
    have hle_max : x' ≤ rowMaxSol w p a b := hmax.2 hx'
    rw [mem_rowFeasibleSet_iff_solveCoord hw0 hw1 hp] at hx'
    rcases hx' with ⟨_, _, _, j₀, hj₀, hj₀_eq⟩
    refine ⟨j₀, hj₀, ?_, hle_max⟩
    intro k
    by_cases hk : k = j₀
    · subst hk
      rw [rowMinSol_apply_self, hj₀_eq]
    · rw [rowMinSol_apply_ne w p a b hk]
      exact (x' k).2.1
  · rintro ⟨j₀, hj₀, hmin_le, hle_max⟩
    rw [mem_rowFeasibleSet_iff, rowWpmComp_eq_iff]
    refine ⟨?_, j₀, ?_⟩
    · intro j
      calc wpm w p (a j) (x' j) ≤ wpm w p (a j) (rowMaxSol w p a b j) :=
            wpm_mono_right hw0 hw1 hp (a j) (hle_max j)
        _ ≤ rowWpmComp w p a (rowMaxSol w p a b) :=
            le_rowWpmComp w p a (rowMaxSol w p a b) j
        _ = b := (mem_rowFeasibleSet_iff w p a b _).mp hmax.1
    · have hj₀_eq : x' j₀ = solveCoord w p (a j₀) b :=
        le_antisymm ((hle_max j₀).trans_eq (rowMaxSol_apply_of_mem w p a b hj₀))
          ((rowMinSol_apply_self w p a b j₀).symm.trans_le (hmin_le j₀))
      have hbr := (mem_rowActiveIdxSet_iff_le_and_branch w p a b j₀).mp hj₀
      rw [hj₀_eq]
      exact wpm_solveCoord_eq hw0 hw1 hp hbr.1 hbr.2

end IndexSetsAndRowSolutions

section SystemFeasibleRegion

/-- **Definition 4 (`main.tex:182`)**: global upper candidate solution
$\overline{X} = \min_{i \in I} \overline{X}(i)$. -/
noncomputable def matMaxSol {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) :
    Fin n → unitInterval :=
  Finset.univ.inf fun i ↦ rowMaxSol w p (A i) (b i)

/-- Unapplied definitional equation for `matMaxSol`. -/
lemma matMaxSol_def {m n : ℕ} (w p : ℝ) :
    matMaxSol (m := m) (n := n) w p =
      fun A b ↦ Finset.univ.inf fun i ↦ rowMaxSol w p (A i) (b i) := by
  unfold matMaxSol; rfl

/-- `matMaxSol` is bounded above by every row maximum solution `rowMaxSol w p (A i) (b i)`. -/
lemma matMaxSol_le_rowMaxSol {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) (i : Fin m) :
    matMaxSol w p A b ≤ rowMaxSol w p (A i) (b i) :=
  Finset.inf_le (f := fun k ↦ rowMaxSol w p (A k) (b k)) (Finset.mem_univ i)

/-- Characterization of `x ≤ matMaxSol w p A b`. -/
lemma le_matMaxSol_iff {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (x : Fin n → unitInterval) :
    x ≤ matMaxSol w p A b ↔ ∀ i : Fin m, x ≤ rowMaxSol w p (A i) (b i) := by
  simp [matMaxSol]

/-- **Definition 5 (`main.tex:186`)**: set $E$ of all row-wise active index selections
$e : I \to J$ with $e(i) \in J(i)$ for every $i \in I$. -/
def activeChoiceSet {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) :
    Set (Fin m → Fin n) :=
  {e | ∀ i : Fin m, e i ∈ rowActiveIdxSet w p (A i) (b i)}

/-- Unapplied definitional equation for `activeChoiceSet`. -/
lemma activeChoiceSet_def {m n : ℕ} (w p : ℝ) :
    activeChoiceSet (m := m) (n := n) w p =
      fun A b ↦ {e | ∀ i : Fin m, e i ∈ rowActiveIdxSet w p (A i) (b i)} := by
  unfold activeChoiceSet; rfl

/-- Membership characterization for `activeChoiceSet`. -/
@[simp, grind =]
lemma mem_activeChoiceSet_iff {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (e : Fin m → Fin n) :
    e ∈ activeChoiceSet w p A b ↔ ∀ i : Fin m, e i ∈ rowActiveIdxSet w p (A i) (b i) := by
  unfold activeChoiceSet; rfl

/-- Finite set representation of $E$ (`activeChoiceSet`). -/
noncomputable def activeChoiceFinset {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) :
    Finset (Fin m → Fin n) := by
  classical
  exact Finset.univ.filter fun e ↦ ∀ i : Fin m, e i ∈ rowActiveIdxSet w p (A i) (b i)

/-- Unapplied definitional equation for `activeChoiceFinset`. -/
lemma activeChoiceFinset_def {m n : ℕ} (w p : ℝ) :
    activeChoiceFinset (m := m) (n := n) w p = fun A b ↦ by
      classical
      exact Finset.univ.filter fun e ↦ ∀ i : Fin m, e i ∈ rowActiveIdxSet w p (A i) (b i) := by
  unfold activeChoiceFinset; rfl

/-- Membership characterization for `activeChoiceFinset`. -/
@[simp, grind =]
lemma mem_activeChoiceFinset_iff {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (e : Fin m → Fin n) :
    e ∈ activeChoiceFinset w p A b ↔ ∀ i : Fin m, e i ∈ rowActiveIdxSet w p (A i) (b i) := by
  classical
  simp [activeChoiceFinset]

/-- **Definition 6 (`main.tex:190`)**: lower bound vector $\underline{X}(e) = \max_{i \in I}
\underline{X}(i, e(i))$ associated with an active selection $e \in E$. -/
noncomputable def choiceMinSol {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (e : Fin m → Fin n) : Fin n → unitInterval :=
  Finset.univ.sup fun i ↦ rowMinSol w p (A i) (b i) (e i)

/-- Unapplied definitional equation for `choiceMinSol`. -/
lemma choiceMinSol_def {m n : ℕ} (w p : ℝ) :
    choiceMinSol (m := m) (n := n) w p =
      fun A b e ↦ Finset.univ.sup fun i ↦ rowMinSol w p (A i) (b i) (e i) := by
  unfold choiceMinSol; rfl

/-- Each row minimal candidate `rowMinSol w p (A i) (b i) (e i)` is bounded above by
`choiceMinSol w p A b e`. -/
lemma rowMinSol_le_choiceMinSol {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (e : Fin m → Fin n) (i : Fin m) :
    rowMinSol w p (A i) (b i) (e i) ≤ choiceMinSol w p A b e :=
  Finset.le_sup (f := fun k ↦ rowMinSol w p (A k) (b k) (e k)) (Finset.mem_univ i)

/-- Characterization of `choiceMinSol w p A b e ≤ x`. -/
lemma choiceMinSol_le_iff {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (e : Fin m → Fin n) (x : Fin n → unitInterval) :
    choiceMinSol w p A b e ≤ x ↔ ∀ i : Fin m, rowMinSol w p (A i) (b i) (e i) ≤ x := by
  simp [choiceMinSol]

/-- **Theorem 5 (`main.tex:198`)**: when every equation $S(a_i, b_i)$ is nonempty,
$S(A, b) = \bigcup_{e \in E} [\underline{X}(e), \overline{X}]$. -/
theorem theorem5_feasibleSet_eq_iUnion {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) unitInterval} {b : Fin m → unitInterval}
    (hrows : ∀ i : Fin m, (rowFeasibleSet w p (A i) (b i)).Nonempty) :
    feasibleSet w p A b =
      ⋃ e ∈ activeChoiceSet w p A b, Set.Icc (choiceMinSol w p A b e) (matMaxSol w p A b) := by
  ext x
  rw [feasibleSet_eq_iInter, Set.mem_iInter]
  simp only [Set.mem_iUnion, exists_prop, Set.mem_Icc]
  constructor
  · intro hx
    have hrow_ex : ∀ i : Fin m, ∃ j ∈ rowActiveIdxSet w p (A i) (b i),
        rowMinSol w p (A i) (b i) j ≤ x ∧ x ≤ rowMaxSol w p (A i) (b i) := fun i ↦ by
      simpa only [theorem4_rowFeasibleSet_eq_iUnion hw0 hw1 hp (hrows i), Set.mem_iUnion,
        exists_prop, Set.mem_Icc] using hx i
    let e : Fin m → Fin n := fun i ↦ Classical.choose (hrow_ex i)
    exact ⟨e, fun i ↦ (Classical.choose_spec (hrow_ex i)).1,
      (choiceMinSol_le_iff w p A b e x).mpr fun i ↦ (Classical.choose_spec (hrow_ex i)).2.1,
      (le_matMaxSol_iff w p A b x).mpr fun i ↦ (Classical.choose_spec (hrow_ex i)).2.2⟩
  · rintro ⟨e, he, hmin_le, hle_max⟩ i
    rw [theorem4_rowFeasibleSet_eq_iUnion hw0 hw1 hp (hrows i)]
    simp only [Set.mem_iUnion, exists_prop, Set.mem_Icc]
    exact ⟨e i, he i, (rowMinSol_le_choiceMinSol w p A b e i).trans hmin_le,
      hle_max.trans (matMaxSol_le_rowMaxSol w p A b i)⟩

/-- **Cell closedness and convexity (`main.tex:194`)**: the image in $\mathbb{R}^n$ of each
order interval $[\underline{X}(e), \overline{X}] \subseteq [0, 1]^n$ is closed and convex. -/
lemma cell_isClosed_and_convex {n : ℕ} (lo hi : Fin n → unitInterval) :
    IsClosed ((fun x : Fin n → unitInterval ↦ (fun j ↦ (x j : ℝ))) '' Set.Icc lo hi) ∧
      Convex ℝ ((fun x : Fin n → unitInterval ↦ (fun j ↦ (x j : ℝ))) '' Set.Icc lo hi) := by
  have himg : ((fun x : Fin n → unitInterval ↦ (fun j ↦ (x j : ℝ))) '' Set.Icc lo hi) =
      Set.pi Set.univ fun j ↦ Set.Icc (lo j : ℝ) (hi j : ℝ) := by
    ext f
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun ⟨x, ⟨hlo, hhi⟩, hx⟩ j ↦ hx ▸
        ⟨Subtype.coe_le_coe.mpr (hlo j), Subtype.coe_le_coe.mpr (hhi j)⟩,
      fun hf ↦ ⟨fun j ↦ ⟨f j, ⟨(lo j).2.1.trans (hf j).1, (hf j).2.trans (hi j).2.2⟩⟩,
        ⟨fun j ↦ Subtype.coe_le_coe.mp (hf j).1, fun j ↦ Subtype.coe_le_coe.mp (hf j).2⟩, rfl⟩⟩
  rw [himg]
  exact ⟨isClosed_set_pi fun _ _ ↦ isClosed_Icc, convex_pi fun _ _ ↦ convex_Icc _ _⟩

/-- **Corollary 2 (`main.tex:208`)**: $S(A, b) \ne \emptyset$ iff $\overline{X} \in S(A, b)$. -/
theorem corollary2_feasibleSet_nonempty_iff {m n : ℕ} [NeZero n] {w p : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) :
    (feasibleSet w p A b).Nonempty ↔ matMaxSol w p A b ∈ feasibleSet w p A b := by
  refine ⟨?_, fun h ↦ ⟨matMaxSol w p A b, h⟩⟩
  rintro ⟨x, hx⟩
  have hrows : ∀ i : Fin m, (rowFeasibleSet w p (A i) (b i)).Nonempty := fun i ↦
    ⟨x, Set.mem_iInter.mp (feasibleSet_eq_iInter w p A b ▸ hx) i⟩
  rw [theorem5_feasibleSet_eq_iUnion hw0 hw1 hp hrows] at hx ⊢
  simp only [Set.mem_iUnion, exists_prop, Set.mem_Icc] at hx ⊢
  rcases hx with ⟨e, he, hmin_le, hle_max⟩
  exact ⟨e, he, hmin_le.trans hle_max, le_rfl⟩

end SystemFeasibleRegion

end Papers.arxiv_2207_06378
