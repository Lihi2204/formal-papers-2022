module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Piecewise Constant Method for Subgradient UQ

This module formalizes the piecewise-constant approximation theory for one-dimensional
uncertain parameters in `arXiv:2207.02078v1` (Section 5.3).

## Main declarations

* `Papers.arxiv_2207_02078.IntervalPartition` — sorted `n`-breakpoint partition of `[a, b]`
  inducing `n + 1` pairwise-disjoint measurable cells (`boundaryPt`, `cell`, `cellLength`,
  `maxCellLength`, `maxCellMeasure`).
* `Papers.arxiv_2207_02078.IsFiner`, `Papers.arxiv_2207_02078.isFiner_of_range_subset`,
  and `Papers.arxiv_2207_02078.insertBreakpoint` — partition refinement and breakpoint
  insertion, with preservation of piecewise-constant functions (`IsPiecewiseConst`,
  `piecewiseConstSubspace`).
* `Papers.arxiv_2207_02078.integral_sq_sub_eq_add_sq` and
  `Papers.arxiv_2207_02078.isMinOn_integral_sq_sub_iff` — exact `L^2`-projection
  characterization of the optimal constant on each cell as the cell average, together with the
  counterexample `Papers.arxiv_2207_02078.not_optVal_under_partition_eq_avg_of_optVal`.
* `Papers.arxiv_2207_02078.piecewiseAvg`,
  `Papers.arxiv_2207_02078.abs_piecewiseAvg_sub_le_of_lipschitz`,
  `Papers.arxiv_2207_02078.l2Error_piecewiseAvg_le_of_lipschitz`, and
  `Papers.arxiv_2207_02078.expectedObj_piecewiseConst_sub_le_of_lipschitz` — explicit `O(μ)`
  convergence bounds for piecewise-constant approximations and piecewise-constant optima, with
  `Papers.arxiv_2207_02078.maxCellLength_eq_maxCellMeasure_unit` linking lengths and uniform
  measures on `[0, 1]`.
* `Papers.arxiv_2207_02078.integral_max_pi_gammaMeasure_one`,
  `Papers.arxiv_2207_02078.integral_max_dirichletMeasure_one`,
  `Papers.arxiv_2207_02078.integral_max_uniform_spacings`,
  `Papers.arxiv_2207_02078.integral_max_uniform_spacings_iid`,
  `Papers.arxiv_2207_02078.expected_max_uniform_spacings_le_log`,
  `Papers.arxiv_2207_02078.expected_max_uniform_spacings_isBigO`, and
  `Papers.arxiv_2207_02078.not_expected_max_uniform_spacings_eq_harmonic_pred` — exact
  evaluation `H_{n+1} / (n + 1)` and `O(log n / n)` asymptotics for the expected maximum spacing
  of `n` i.i.d. uniform breakpoints on `[0, 1]`.

## Source correspondence

* Section 5.3, `alg::piececonst` and Definition 5.2 (`UQSubTex.tex`, lines 505–530):
  `IntervalPartition`, `boundaryPt`, `cell`, `IsFiner`, `isFiner_of_range_subset`,
  `insertBreakpoint`, `IsPiecewiseConst`, `piecewiseConstSubspace`.
* Section 5.3, Lemma 5.4 (`UQSubTex.tex`, lines 531–542):
  `integral_sq_sub_eq_add_sq`, `isMinOn_integral_sq_sub_iff`,
  `not_optVal_under_partition_eq_avg_of_optVal`.
* Section 5.3, Lemma 5.5 (`lem::PC_OptimumConvergence`, `UQSubTex.tex`, lines 544–552):
  `piecewiseAvg`, `abs_piecewiseAvg_sub_le_of_lipschitz`,
  `l2Error_piecewiseAvg_le_of_lipschitz`, `expectedObj_piecewiseConst_sub_le_of_lipschitz`,
  `maxCellLength_eq_maxCellMeasure_unit`.
* Section 5.3, Lemma 5.6 (`UQSubTex.tex`, lines 554–564):
  `integral_max_pi_gammaMeasure_one`, `integral_max_dirichletMeasure_one`,
  `integral_max_uniform_spacings`, `integral_max_uniform_spacings_iid`,
  `expected_max_uniform_spacings_le_log`, `expected_max_uniform_spacings_isBigO`,
  `not_expected_max_uniform_spacings_eq_harmonic_pred`.

## Formalization Notes

* In `arXiv:2207.02078v1`, Section 5.3 (lines 531–542), the statement identifies the optimal
  objective value evaluated at a piecewise-constant decision with the interval average of `f*`.
  While the `L^2`-best piecewise-constant approximation to `f*` is indeed the cellwise average
  (`isMinOn_integral_sq_sub_iff`), evaluating a convex objective at the piecewise-constant
  minimizer need not equal the average of `f*` (`not_optVal_under_partition_eq_avg_of_optVal`).
* In `arXiv:2207.02078v1`, Section 5.3 (line 557), the expected maximum uniform spacing of `n`
  breakpoints is printed as `H_{n-1} / (n + 1)` rather than `H_{n+1} / (n + 1)`
  (`integral_max_uniform_spacings`, `not_expected_max_uniform_spacings_eq_harmonic_pred`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2207_02078

/-! ### Interval partitions and breakpoint refinement -/

/-- A partition of `[a, b]` determined by `n` nondecreasing breakpoints in `[a, b]`, inducing
`n + 1` consecutive cells. -/
@[ext]
structure IntervalPartition (a b : ℝ) (n : ℕ) where
  /-- The `n` interior breakpoints in nondecreasing order. -/
  pts : Fin n → ℝ
  /-- The breakpoints are nondecreasing. -/
  mono : Monotone pts
  /-- Every breakpoint lies in `[a, b]`. -/
  mem_Icc : ∀ i, pts i ∈ Set.Icc a b

section IntervalPartitionAPI

variable {a b : ℝ} {n : ℕ}

/-- The `n + 2` boundary points `a ≤ c₀ ≤ ⋯ ≤ c_{n-1} ≤ b` of an interval partition. -/
def boundaryPt (P : IntervalPartition a b n) : Fin (n + 2) → ℝ :=
  Fin.cons a (Fin.snoc P.pts b)

/-- Unfolding lemma for `boundaryPt`. -/
theorem boundaryPt_def (P : IntervalPartition a b n) :
    boundaryPt P = Fin.cons a (Fin.snoc P.pts b) := rfl

@[simp]
theorem boundaryPt_zero (P : IntervalPartition a b n) :
    boundaryPt P 0 = a := by
  simp [boundaryPt]

@[simp]
theorem boundaryPt_last (P : IntervalPartition a b n) :
    boundaryPt P (Fin.last (n + 1)) = b := by
  rw [boundaryPt_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

@[simp]
theorem boundaryPt_castSucc_succ (P : IntervalPartition a b n) (i : Fin n) :
    boundaryPt P i.castSucc.succ = P.pts i := by
  simp [boundaryPt]

/-- The boundary points of a partition of `[a, b]` are nondecreasing whenever `a ≤ b`. -/
theorem monotone_boundaryPt (P : IntervalPartition a b n) (hab : a ≤ b) :
    Monotone (boundaryPt P) := by
  rw [boundaryPt_def, Fin.monotone_iff_le_succ]
  intro i
  induction i using Fin.cases with
  | zero =>
    cases n with
    | zero => simpa [Fin.snoc] using hab
    | succ m =>
      have h0 : (Fin.cons a (Fin.snoc P.pts b) : Fin (m + 3) → ℝ) 0 = a := rfl
      have h1 : (Fin.cons a (Fin.snoc P.pts b) : Fin (m + 3) → ℝ) (0 : Fin (m + 2)).succ =
          P.pts 0 := by
        simp [Fin.snoc_apply_zero]
      change (Fin.cons a (Fin.snoc P.pts b) : Fin (m + 3) → ℝ) 0 ≤
        (Fin.cons a (Fin.snoc P.pts b) : Fin (m + 3) → ℝ) (0 : Fin (m + 2)).succ
      rw [h0, h1]
      exact (P.mem_Icc 0).1
  | succ i =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      induction i using Fin.lastCases with
      | last =>
        change (Fin.snoc P.pts b : Fin (m + 2) → ℝ) (Fin.last m).castSucc ≤
          (Fin.snoc P.pts b : Fin (m + 2) → ℝ) (Fin.last m).succ
        rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
        exact (P.mem_Icc (Fin.last m)).2
      | cast j =>
        change (Fin.snoc P.pts b : Fin (m + 2) → ℝ) j.castSucc.castSucc ≤
          (Fin.snoc P.pts b : Fin (m + 2) → ℝ) j.castSucc.succ
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact P.mono j.castSucc_le_succ

/-- The boundary points all lie in `[a, b]` whenever `a ≤ b`. -/
theorem boundaryPt_mem_Icc (P : IntervalPartition a b n) (hab : a ≤ b) (i : Fin (n + 2)) :
    boundaryPt P i ∈ Set.Icc a b := by
  constructor
  · simpa [boundaryPt_zero] using monotone_boundaryPt P hab (Fin.zero_le i)
  · simpa [boundaryPt_last] using monotone_boundaryPt P hab (Fin.le_last i)

/-- The `i`-th half-open (or rightmost closed) cell induced by `P` on `[a, b]`. -/
def cell (P : IntervalPartition a b n) (i : Fin (n + 1)) : Set ℝ :=
  if i = Fin.last n then
    Set.Icc (boundaryPt P i.castSucc) (boundaryPt P i.succ)
  else
    Set.Ico (boundaryPt P i.castSucc) (boundaryPt P i.succ)

/-- Unfolding lemma for `cell`. -/
theorem cell_def (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    cell P i = if i = Fin.last n then
      Set.Icc (boundaryPt P i.castSucc) (boundaryPt P i.succ)
    else
      Set.Ico (boundaryPt P i.castSucc) (boundaryPt P i.succ) := rfl

@[simp]
theorem cell_last (P : IntervalPartition a b n) :
    cell P (Fin.last n) =
      Set.Icc (boundaryPt P (Fin.last n).castSucc) b := by
  simp [cell]

theorem cell_of_ne_last (P : IntervalPartition a b n) {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    cell P i = Set.Ico (boundaryPt P i.castSucc) (boundaryPt P i.succ) := by
  simp [cell, hi]

/-- Every cell is Borel measurable. -/
theorem measurableSet_cell (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    MeasurableSet (cell P i) := by
  rw [cell_def]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- Every cell is contained in the closed interval `[boundaryPt i.castSucc, boundaryPt i.succ]`. -/
theorem cell_subset_Icc_boundary (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    cell P i ⊆ Set.Icc (boundaryPt P i.castSucc) (boundaryPt P i.succ) := by
  rw [cell_def]
  split_ifs
  · exact Subset.rfl
  · exact Ico_subset_Icc_self

/-- Every cell is contained in `[a, b]` when `a ≤ b`. -/
theorem cell_subset_Icc (P : IntervalPartition a b n) (hab : a ≤ b) (i : Fin (n + 1)) :
    cell P i ⊆ Set.Icc a b := by
  intro θ hθ
  have hmem := cell_subset_Icc_boundary P i hθ
  exact ⟨(boundaryPt_mem_Icc P hab i.castSucc).1.trans hmem.1,
    hmem.2.trans (boundaryPt_mem_Icc P hab i.succ).2⟩

/-- Every open cell `(boundaryPt i.castSucc, boundaryPt i.succ)` is contained in `cell P i`. -/
theorem Ioo_subset_cell (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ) ⊆ cell P i := by
  rw [cell_def]
  split_ifs
  · exact Ioo_subset_Icc_self
  · exact Ioo_subset_Ico_self

/-- Distinct cells of an interval partition are disjoint whenever `a ≤ b`. -/
theorem pairwise_disjoint_cell (P : IntervalPartition a b n) (hab : a ≤ b) :
    Pairwise (fun i j ↦ Disjoint (cell P i) (cell P j)) := by
  have hsymm : ∀ {i j : Fin (n + 1)}, i < j → Disjoint (cell P i) (cell P j) := by
    intro i j hlt
    have hi_ne : i ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j))
    rw [Set.disjoint_left]
    intro θ hθi hθj
    rw [cell_of_ne_last P hi_ne] at hθi
    have hθj' := cell_subset_Icc_boundary P j hθj
    have hle : boundaryPt P i.succ ≤ boundaryPt P j.castSucc :=
      monotone_boundaryPt P hab (Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hlt))
    linarith [hθi.2, hθj'.1, hle]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hsymm hlt
  · exact (hsymm hgt).symm

/-- The cells of a partition cover `[a, b]` whenever `a ≤ b`. -/
theorem iUnion_cell_eq_Icc (P : IntervalPartition a b n) (hab : a ≤ b) :
    ⋃ i : Fin (n + 1), cell P i = Set.Icc a b := by
  apply Subset.antisymm
  · exact iUnion_subset fun i ↦ cell_subset_Icc P hab i
  · intro θ hθ
    classical
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i ↦ boundaryPt P i.castSucc ≤ θ
    have h0 : (0 : Fin (n + 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [boundaryPt_zero] using hθ.1
    let i := S.max' ⟨0, h0⟩
    have hi_mem : i ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hi_le : boundaryPt P i.castSucc ≤ θ := (Finset.mem_filter.mp hi_mem).2
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [cell_def]
    split_ifs with hlast
    · rw [hlast]
      refine ⟨?_, ?_⟩
      · simpa [hlast] using hi_le
      · simpa [hlast, boundaryPt_last] using hθ.2
    · refine ⟨hi_le, ?_⟩
      by_contra hnot
      push Not at hnot
      have hsucc_lt : i.val + 1 < n + 1 := by
        have hlt_last : i.val < n := lt_of_le_of_ne (Fin.is_le i) (fun h ↦ hlast (Fin.ext h))
        omega
      let j : Fin (n + 1) := ⟨i.val + 1, hsucc_lt⟩
      have hj_cast : j.castSucc = i.succ := Fin.ext rfl
      have hj_mem : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj_cast]
        exact hnot
      have hj_le : j ≤ i := Finset.le_max' S j hj_mem
      have : i.val + 1 ≤ i.val := Fin.le_def.mp hj_le
      omega

/-- The length of the `i`-th cell of `P`, equal to `tupleSpacings a b P.pts i`. -/
def cellLength (P : IntervalPartition a b n) (i : Fin (n + 1)) : ℝ :=
  boundaryPt P i.succ - boundaryPt P i.castSucc

/-- Unfolding lemma for `cellLength`. -/
theorem cellLength_def (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    cellLength P i = boundaryPt P i.succ - boundaryPt P i.castSucc := rfl

/-- `cellLength` agrees with `TauCeti.tupleSpacings`. -/
theorem cellLength_eq_tupleSpacings (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    cellLength P i = TauCeti.tupleSpacings a b P.pts i := by
  simp only [cellLength_def, boundaryPt_def, TauCeti.tupleSpacings_apply]

/-- Every cell has nonnegative length when `a ≤ b`. -/
theorem cellLength_nonneg (P : IntervalPartition a b n) (hab : a ≤ b) (i : Fin (n + 1)) :
    0 ≤ cellLength P i :=
  sub_nonneg.mpr (monotone_boundaryPt P hab (Fin.castSucc_le_succ i))

/-- The sum of all cell lengths equals `b - a`. -/
@[simp]
theorem sum_cellLength (P : IntervalPartition a b n) :
    ∑ i : Fin (n + 1), cellLength P i = b - a := by
  simp_rw [cellLength_eq_tupleSpacings]
  exact TauCeti.sum_tupleSpacings a b P.pts

/-- The maximum cell length of an interval partition. -/
def maxCellLength (P : IntervalPartition a b n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cellLength P)

/-- Unfolding lemma for `maxCellLength`. -/
theorem maxCellLength_def (P : IntervalPartition a b n) :
    maxCellLength P = Finset.univ.sup' Finset.univ_nonempty (cellLength P) := rfl

/-- Every cell length is bounded above by `maxCellLength P`. -/
theorem cellLength_le_maxCellLength (P : IntervalPartition a b n) (i : Fin (n + 1)) :
    cellLength P i ≤ maxCellLength P :=
  Finset.le_sup' (cellLength P) (Finset.mem_univ i)

/-- The maximum `μ`-measure among the cells of an interval partition. -/
def maxCellMeasure (μ : Measure ℝ) (P : IntervalPartition a b n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ μ.real (cell P i))

/-- Unfolding lemma for `maxCellMeasure`. -/
theorem maxCellMeasure_def (μ : Measure ℝ) (P : IntervalPartition a b n) :
    maxCellMeasure μ P = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ μ.real (cell P i)) := rfl

/-- Every cell's `μ`-measure is bounded above by `maxCellMeasure μ P`. -/
theorem measureReal_cell_le_maxCellMeasure (μ : Measure ℝ) (P : IntervalPartition a b n)
    (i : Fin (n + 1)) : μ.real (cell P i) ≤ maxCellMeasure μ P :=
  Finset.le_sup' (fun j ↦ μ.real (cell P j)) (Finset.mem_univ i)

/-- On `[0, 1]` with the uniform measure `volume.restrict (Set.Icc 0 1)`, the measure of every cell
equals its length. -/
theorem uniform_measureReal_cell_eq_cellLength (P : IntervalPartition 0 1 n) (i : Fin (n + 1)) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (cell P i) = cellLength P i := by
  have hsub : cell P i ⊆ Set.Icc (0 : ℝ) 1 := cell_subset_Icc P zero_le_one i
  have hlen : 0 ≤ cellLength P i := cellLength_nonneg P zero_le_one i
  rw [Measure.real, Measure.restrict_apply (measurableSet_cell P i),
    inter_eq_left.mpr hsub, cell_def]
  split_ifs
  · rw [Real.volume_Icc, ← cellLength_def, ENNReal.toReal_ofReal hlen]
  · rw [Real.volume_Ico, ← cellLength_def, ENNReal.toReal_ofReal hlen]

/-- On `[0, 1]` with the uniform measure `volume.restrict (Set.Icc 0 1)`, the maximum cell length
equals the maximum cell measure. -/
theorem maxCellLength_eq_maxCellMeasure_unit (P : IntervalPartition 0 1 n) :
    maxCellLength P = maxCellMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  simp only [maxCellLength_def, maxCellMeasure_def]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  funext i
  exact (uniform_measureReal_cell_eq_cellLength P i).symm

/-! ### Partition refinement and breakpoint insertion -/

/-- Partition `P₁` is finer than `P₂` if every open cell of `P₁` is contained in an open cell
of `P₂`. -/
def IsFiner {n₁ n₂ : ℕ} (P₁ : IntervalPartition a b n₁) (P₂ : IntervalPartition a b n₂) : Prop :=
  ∀ i : Fin (n₁ + 1), ∃ j : Fin (n₂ + 1),
    Set.Ioo (boundaryPt P₁ i.castSucc) (boundaryPt P₁ i.succ) ⊆
      Set.Ioo (boundaryPt P₂ j.castSucc) (boundaryPt P₂ j.succ)

/-- Unfolding lemma for `IsFiner`. -/
theorem isFiner_def {n₁ n₂ : ℕ} (P₁ : IntervalPartition a b n₁) (P₂ : IntervalPartition a b n₂) :
    IsFiner P₁ P₂ ↔
      ∀ i : Fin (n₁ + 1), ∃ j : Fin (n₂ + 1),
        Set.Ioo (boundaryPt P₁ i.castSucc) (boundaryPt P₁ i.succ) ⊆
          Set.Ioo (boundaryPt P₂ j.castSucc) (boundaryPt P₂ j.succ) := Iff.rfl

/-- `IsFiner` is reflexive. -/
theorem isFiner_refl (P : IntervalPartition a b n) : IsFiner P P :=
  fun i ↦ ⟨i, Subset.rfl⟩

/-- `IsFiner` is transitive. -/
theorem isFiner_trans {n₁ n₂ n₃ : ℕ} {P₁ : IntervalPartition a b n₁}
    {P₂ : IntervalPartition a b n₂} {P₃ : IntervalPartition a b n₃}
    (h₁₂ : IsFiner P₁ P₂) (h₂₃ : IsFiner P₂ P₃) : IsFiner P₁ P₃ := by
  intro i
  obtain ⟨j, hij⟩ := h₁₂ i
  obtain ⟨k, hjk⟩ := h₂₃ j
  exact ⟨k, hij.trans hjk⟩

/-- If every breakpoint of `P₂` is also a breakpoint of `P₁` (with `a ≤ b`), then `P₁` is finer
than `P₂`. -/
theorem isFiner_of_range_subset {n₁ n₂ : ℕ} {P₁ : IntervalPartition a b n₁}
    {P₂ : IntervalPartition a b n₂} (hab : a ≤ b)
    (hsub : Set.range P₂.pts ⊆ Set.range P₁.pts) : IsFiner P₁ P₂ := by
  classical
  have hbd_sub : Set.range (boundaryPt P₂) ⊆ Set.range (boundaryPt P₁) := by
    rintro y ⟨k, rfl⟩
    induction k using Fin.cases with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      induction k using Fin.lastCases with
      | last => exact ⟨Fin.last (n₁ + 1), by simp⟩
      | cast m =>
        obtain ⟨l, hl⟩ := hsub ⟨m, rfl⟩
        exact ⟨l.castSucc.succ, by simp [hl]⟩
  intro i
  by_cases hlt : boundaryPt P₁ i.castSucc < boundaryPt P₁ i.succ
  · let mid : ℝ := (boundaryPt P₁ i.castSucc + boundaryPt P₁ i.succ) / 2
    have hmid_lo : boundaryPt P₁ i.castSucc < mid := by dsimp [mid]; linarith
    have hmid_hi : mid < boundaryPt P₁ i.succ := by dsimp [mid]; linarith
    let S : Finset (Fin (n₂ + 1)) :=
      Finset.univ.filter fun j ↦ boundaryPt P₂ j.castSucc < mid
    have h0 : (0 : Fin (n₂ + 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_le : a ≤ boundaryPt P₁ i.castSucc := (boundaryPt_mem_Icc P₁ hab i.castSucc).1
      simpa [boundaryPt_zero] using lt_of_le_of_lt ha_le hmid_lo
    let j := S.max' ⟨0, h0⟩
    have hj_lo : boundaryPt P₂ j.castSucc < mid := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hj_hi : mid ≤ boundaryPt P₂ j.succ := by
      by_cases hlast : j = Fin.last n₂
      · rw [hlast, Fin.succ_last, boundaryPt_last]
        have hb_ge : boundaryPt P₁ i.succ ≤ b := (boundaryPt_mem_Icc P₁ hab i.succ).2
        exact (lt_of_lt_of_le hmid_hi hb_ge).le
      · by_contra hnot
        push Not at hnot
        have hsucc_lt : j.val + 1 < n₂ + 1 := by
          have : j.val < n₂ := lt_of_le_of_ne (Fin.is_le j) (fun h ↦ hlast (Fin.ext h))
          omega
        let j' : Fin (n₂ + 1) := ⟨j.val + 1, hsucc_lt⟩
        have hj'_cast : j'.castSucc = j.succ := Fin.ext rfl
        have hj'_mem : j' ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj'_cast]
          exact hnot
        have : j.val + 1 ≤ j.val := Fin.le_def.mp (Finset.le_max' S j' hj'_mem)
        omega
    have hlow : boundaryPt P₂ j.castSucc ≤ boundaryPt P₁ i.castSucc := by
      by_contra hbad
      push Not at hbad
      obtain ⟨k, hk⟩ := hbd_sub ⟨j.castSucc, rfl⟩
      have hki : i.castSucc < k := by
        by_contra hle
        push Not at hle
        exact not_le.mpr hbad (hk ▸ monotone_boundaryPt P₁ hab hle)
      have hisucc_le : i.succ ≤ k := Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hki)
      have h1 : boundaryPt P₁ i.succ ≤ boundaryPt P₂ j.castSucc :=
        hk ▸ monotone_boundaryPt P₁ hab hisucc_le
      linarith
    have hhigh : boundaryPt P₁ i.succ ≤ boundaryPt P₂ j.succ := by
      by_contra hbad
      push Not at hbad
      obtain ⟨k, hk⟩ := hbd_sub ⟨j.succ, rfl⟩
      have hki : k < i.succ := by
        by_contra hle
        push Not at hle
        exact not_le.mpr hbad (hk ▸ monotone_boundaryPt P₁ hab hle)
      have hk_le : k ≤ i.castSucc := Fin.le_def.mpr (by
        have hlt' : k.val < i.val + 1 := hki
        have hcast : i.castSucc.val = i.val := rfl
        omega)
      have h2 : boundaryPt P₂ j.succ ≤ boundaryPt P₁ i.castSucc :=
        hk ▸ monotone_boundaryPt P₁ hab hk_le
      linarith
    exact ⟨j, Set.Ioo_subset_Ioo hlow hhigh⟩
  · refine ⟨0, ?_⟩
    rw [Set.Ioo_eq_empty hlt]
    exact empty_subset _

/-- Insert a new breakpoint `θ' ∈ [a, b]` into a partition `P` of `n` breakpoints, producing a
sorted partition of `n + 1` breakpoints. -/
def insertBreakpoint (P : IntervalPartition a b n) (θ' : ℝ) (hθ' : θ' ∈ Set.Icc a b) :
    IntervalPartition a b (n + 1) where
  pts := (Fin.snoc P.pts θ') ∘ Tuple.sort (Fin.snoc P.pts θ')
  mono := Tuple.monotone_sort (Fin.snoc P.pts θ')
  mem_Icc i := by
    induction h : Tuple.sort (Fin.snoc P.pts θ') i using Fin.lastCases with
    | last => simpa [h] using hθ'
    | cast k => simpa [h] using P.mem_Icc k

/-- Unfolding lemma for `(insertBreakpoint P θ' hθ').pts`. -/
theorem insertBreakpoint_pts_def (P : IntervalPartition a b n) (θ' : ℝ) (hθ' : θ' ∈ Set.Icc a b) :
    (insertBreakpoint P θ' hθ').pts = (Fin.snoc P.pts θ') ∘ Tuple.sort (Fin.snoc P.pts θ') := rfl

/-- The breakpoint set of `insertBreakpoint P θ' hθ'` equals `insert θ' (Set.range P.pts)`. -/
theorem range_insertBreakpoint_pts (P : IntervalPartition a b n) (θ' : ℝ) (hθ' : θ' ∈ Set.Icc a b) :
    Set.range (insertBreakpoint P θ' hθ').pts = insert θ' (Set.range P.pts) := by
  rw [insertBreakpoint_pts_def, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast k => exact Or.inr ⟨k, by simp⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨Fin.last n, by simp⟩
    · exact ⟨k.castSucc, by simp⟩

/-- Inserting a breakpoint produces a finer partition whenever `a ≤ b`. -/
theorem isFiner_insertBreakpoint (P : IntervalPartition a b n) (hab : a ≤ b)
    (θ' : ℝ) (hθ' : θ' ∈ Set.Icc a b) :
    IsFiner (insertBreakpoint P θ' hθ') P := by
  refine isFiner_of_range_subset hab ?_
  rw [range_insertBreakpoint_pts]
  exact Set.subset_insert θ' (Set.range P.pts)

/-- A function `x : ℝ → E` is piecewise constant with respect to a partition `P` if it is constant
on every open cell `(boundaryPt P i.castSucc, boundaryPt P i.succ)`. -/
def IsPiecewiseConst {E : Type*} (P : IntervalPartition a b n) (x : ℝ → E) : Prop :=
  ∀ i : Fin (n + 1), ∃ c : E, ∀ θ ∈ Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ),
    x θ = c

/-- Unfolding lemma for `IsPiecewiseConst`. -/
theorem isPiecewiseConst_def {E : Type*} (P : IntervalPartition a b n) (x : ℝ → E) :
    IsPiecewiseConst P x ↔
      ∀ i : Fin (n + 1), ∃ c : E,
        ∀ θ ∈ Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ), x θ = c := Iff.rfl

/-- Every function that is piecewise constant on a coarser partition `P₂` remains piecewise
constant on any finer partition `P₁`. -/
theorem IsPiecewiseConst.of_isFiner {E : Type*} {n₁ n₂ : ℕ}
    {P₁ : IntervalPartition a b n₁} {P₂ : IntervalPartition a b n₂}
    (hfiner : IsFiner P₁ P₂) {x : ℝ → E} (hx : IsPiecewiseConst P₂ x) :
    IsPiecewiseConst P₁ x := by
  intro i
  obtain ⟨j, hij⟩ := hfiner i
  obtain ⟨c, hc⟩ := hx j
  exact ⟨c, fun θ hθ ↦ hc θ (hij hθ)⟩

/-- Inserting a breakpoint preserves every piecewise-constant function on `P`. -/
theorem IsPiecewiseConst.insertBreakpoint {E : Type*} {P : IntervalPartition a b n}
    (hab : a ≤ b) (θ' : ℝ) (hθ' : θ' ∈ Set.Icc a b) {x : ℝ → E} (hx : IsPiecewiseConst P x) :
    IsPiecewiseConst (insertBreakpoint P θ' hθ') x :=
  hx.of_isFiner (isFiner_insertBreakpoint P hab θ' hθ')

/-- The set of `L²(μ)` functions that are `μ`-almost everywhere constant on each open cell of `P`,
bundled as an `ℝ`-submodule of `Lp E 2 μ`. -/
def piecewiseConstSubspace (μ : Measure ℝ) (P : IntervalPartition a b n)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (Lp E 2 μ) where
  carrier := {x | ∀ i : Fin (n + 1), ∃ c : E,
    ∀ᵐ θ ∂(μ.restrict (Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ))), x θ = c}
  add_mem' {x y} hx hy i := by
    obtain ⟨cx, hcx⟩ := hx i
    obtain ⟨cy, hcy⟩ := hy i
    refine ⟨cx + cy, ?_⟩
    have hadd := ae_restrict_of_ae
      (s := Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ)) (Lp.coeFn_add x y)
    filter_upwards [hadd, hcx, hcy] with θ hθ hθx hθy
    rw [hθ, Pi.add_apply, hθx, hθy]
  zero_mem' i := by
    refine ⟨0, ?_⟩
    have hzero := ae_restrict_of_ae
      (s := Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ)) (Lp.coeFn_zero E 2 μ)
    filter_upwards [hzero] with θ hθ
    rw [hθ, Pi.zero_apply]
  smul_mem' r {x} hx i := by
    obtain ⟨cx, hcx⟩ := hx i
    refine ⟨r • cx, ?_⟩
    have hsmul := ae_restrict_of_ae
      (s := Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ)) (Lp.coeFn_smul r x)
    filter_upwards [hsmul, hcx] with θ hθ hθx
    rw [hθ, Pi.smul_apply, hθx]

/-- Membership characterization for `piecewiseConstSubspace`. -/
theorem mem_piecewiseConstSubspace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (P : IntervalPartition a b n) (x : Lp E 2 μ) :
    x ∈ piecewiseConstSubspace μ P E ↔
      ∀ i : Fin (n + 1), ∃ c : E,
        ∀ᵐ θ ∂(μ.restrict (Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ))), x θ = c :=
  Iff.rfl

/-- Partition refinement induces inclusion of piecewise-constant `L²` subspaces. -/
theorem piecewiseConstSubspace_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) {n₁ n₂ : ℕ} {P₁ : IntervalPartition a b n₁} {P₂ : IntervalPartition a b n₂}
    (hfiner : IsFiner P₁ P₂) :
    piecewiseConstSubspace μ P₂ E ≤ piecewiseConstSubspace μ P₁ E := by
  intro x hx i
  obtain ⟨j, hij⟩ := hfiner i
  obtain ⟨c, hc⟩ := hx j
  exact ⟨c, ae_mono (Measure.restrict_mono hij le_rfl) hc⟩

end IntervalPartitionAPI

/-! ### Optimal constant on a partition interval -/

section OptimalConstant

/-- Orthogonal decomposition of the squared `L²` error of a constant `c` against `g` on a
measurable set `I` of positive finite measure around the cell average
`avg = (μ.real I)⁻¹ * ∫ θ in I, g θ ∂μ`. -/
theorem integral_sq_sub_eq_add_sq {μ : Measure ℝ} [IsFiniteMeasure μ] {I : Set ℝ}
    (hI_pos : 0 < μ.real I) {g : ℝ → ℝ}
    (hg : IntegrableOn g I μ) (hg2 : IntegrableOn (fun θ ↦ (g θ) ^ 2) I μ) (c : ℝ) :
    let avg : ℝ := (μ.real I)⁻¹ * ∫ θ in I, g θ ∂μ
    ∫ θ in I, (c - g θ) ^ 2 ∂μ =
      (∫ θ in I, (avg - g θ) ^ 2 ∂μ) + μ.real I * (c - avg) ^ 2 := by
  intro avg
  have hμ_ne : μ.real I ≠ 0 := hI_pos.ne'
  have hmul : μ.real I * avg = ∫ θ in I, g θ ∂μ := by
    dsimp [avg]
    rw [mul_inv_cancel_left₀ hμ_ne]
  have hint_const : ∀ d : ℝ, IntegrableOn (fun _ : ℝ ↦ d) I μ :=
    fun d ↦ integrableOn_const (measure_ne_top μ I)
  have hexpand : ∀ d : ℝ,
      ∫ θ in I, (d - g θ) ^ 2 ∂μ =
        d ^ 2 * μ.real I - 2 * d * (∫ θ in I, g θ ∂μ) + ∫ θ in I, (g θ) ^ 2 ∂μ := by
    intro d
    have hfun : (fun θ ↦ (d - g θ) ^ 2) =
        ((fun θ : ℝ ↦ d ^ 2) - fun θ : ℝ ↦ 2 * d * g θ) + fun θ : ℝ ↦ (g θ) ^ 2 := by
      ext θ
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hadd_eq :
        ∫ θ in I, ((fun θ : ℝ ↦ d ^ 2) - fun θ : ℝ ↦ 2 * d * g θ) θ + (g θ) ^ 2 ∂μ =
          (∫ θ in I, ((fun θ : ℝ ↦ d ^ 2) - fun θ : ℝ ↦ 2 * d * g θ) θ ∂μ) +
            ∫ θ in I, (g θ) ^ 2 ∂μ :=
      integral_add ((hint_const (d ^ 2)).sub (hg.const_mul (2 * d))) hg2
    have hsub_eq :
        ∫ θ in I, ((fun θ : ℝ ↦ d ^ 2) - fun θ : ℝ ↦ 2 * d * g θ) θ ∂μ =
          (∫ _ in I, d ^ 2 ∂μ) - ∫ θ in I, 2 * d * g θ ∂μ :=
      integral_sub (hint_const (d ^ 2)) (hg.const_mul (2 * d))
    rw [hfun]
    change (∫ θ in I, ((fun θ : ℝ ↦ d ^ 2) - fun θ : ℝ ↦ 2 * d * g θ) θ + (g θ) ^ 2 ∂μ) = _
    rw [hadd_eq, hsub_eq, setIntegral_const, smul_eq_mul, integral_const_mul]
    ring
  rw [hexpand c, hexpand avg, ← hmul]
  ring

/-- A constant `c` minimizes `∫ θ in I, (c - g θ)^2 ∂μ` over `ℝ` if and only if `c` equals the
average `(μ.real I)⁻¹ * ∫ θ in I, g θ ∂μ`. -/
theorem isMinOn_integral_sq_sub_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {I : Set ℝ}
    (hI_pos : 0 < μ.real I) {g : ℝ → ℝ}
    (hg : IntegrableOn g I μ) (hg2 : IntegrableOn (fun θ ↦ (g θ) ^ 2) I μ) (c : ℝ) :
    IsMinOn (fun d : ℝ ↦ ∫ θ in I, (d - g θ) ^ 2 ∂μ) Set.univ c ↔
      c = (μ.real I)⁻¹ * ∫ θ in I, g θ ∂μ := by
  let avg : ℝ := (μ.real I)⁻¹ * ∫ θ in I, g θ ∂μ
  constructor
  · intro hmin
    have hle : ∫ θ in I, (c - g θ) ^ 2 ∂μ ≤ ∫ θ in I, (avg - g θ) ^ 2 ∂μ :=
      hmin (Set.mem_univ avg)
    rw [integral_sq_sub_eq_add_sq hI_pos hg hg2 c] at hle
    have hsq_nonpos : μ.real I * (c - avg) ^ 2 ≤ 0 := by linarith
    have hsq_zero : (c - avg) ^ 2 = 0 := by
      nlinarith [sq_nonneg (c - avg)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl d _
    change ∫ θ in I, (avg - g θ) ^ 2 ∂μ ≤ ∫ θ in I, (d - g θ) ^ 2 ∂μ
    rw [integral_sq_sub_eq_add_sq hI_pos hg hg2 d]
    have : 0 ≤ μ.real I * (d - avg) ^ 2 := mul_nonneg hI_pos.le (sq_nonneg _)
    linarith

/-- Counterexample showing that for a convex `1`-Lipschitz parameterized objective `f(x, θ)` on the
bounded domain `[0, 1]`, the value of `f` evaluated at the piecewise-constant minimizer `x*_C` on an
interval `I` need not equal the interval average of `f*(θ) = inf_x f(x, θ)`. Here `f(x, θ) = |x-θ|`
on `[0, 1]` with the trivial 1-piece partition has `f*(θ) = 0` everywhere, whereas the unique
constant minimizer `x*_C = 1/2 ∈ [0, 1]` achieves `∫_{[0,1]} f(x*_C, θ) dθ = 1/4 ≠ 0`. -/
theorem not_optVal_under_partition_eq_avg_of_optVal :
    ∃ (f : ℝ → ℝ → ℝ) (fStar : ℝ → ℝ) (xConstStar : ℝ),
      (∀ θ : ℝ, ConvexOn ℝ Set.univ (fun u ↦ f u θ)) ∧
      (∀ θ u v : ℝ, |f u θ - f v θ| ≤ 1 * |u - v|) ∧
      (∀ x : ℝ, IntegrableOn (fun θ ↦ f x θ) (Set.Icc (0 : ℝ) 1) volume) ∧
      xConstStar ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (∀ u ∈ Set.Icc (0 : ℝ) 1, fStar θ ≤ f u θ) ∧
        (∃ u ∈ Set.Icc (0 : ℝ) 1, f u θ = fStar θ)) ∧
      IsMinOn (fun x : ℝ ↦ ∫ θ in Set.Icc (0 : ℝ) 1, f x θ) Set.univ xConstStar ∧
      (∫ θ in Set.Icc (0 : ℝ) 1, f xConstStar θ) ≠
        (∫ θ in Set.Icc (0 : ℝ) 1, fStar θ) := by
  let f : ℝ → ℝ → ℝ := fun x θ ↦ |x - θ|
  have hhalf_val : ∫ θ in Set.Icc (0 : ℝ) 1, |(1 / 2 : ℝ) - θ| = 1 / 4 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun θ : ℝ ↦ |(1 / 2 : ℝ) - θ|) :=
      (continuous_const.sub continuous_id).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
    have hleft : ∫ θ in (0 : ℝ)..(1 / 2), |(1 / 2 : ℝ) - θ| = 1 / 8 := by
      have hcongr : ∫ θ in (0 : ℝ)..(1 / 2), |(1 / 2 : ℝ) - θ| =
          ∫ θ in (0 : ℝ)..(1 / 2), ((1 / 2 : ℝ) - θ) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hθ
        exact abs_of_nonneg (sub_nonneg.mpr hθ.2)
      have hsub1 : ∫ θ in (0 : ℝ)..(1 / 2), ((1 / 2 : ℝ) - θ) =
          (∫ _ in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ)) - ∫ θ in (0 : ℝ)..(1 / 2), θ :=
        intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id.intervalIntegrable _ _)
      rw [hcongr, hsub1]; simp; norm_num
    have hright : ∫ θ in (1 / 2 : ℝ)..1, |(1 / 2 : ℝ) - θ| = 1 / 8 := by
      have hcongr : ∫ θ in (1 / 2 : ℝ)..1, |(1 / 2 : ℝ) - θ| =
          ∫ θ in (1 / 2 : ℝ)..1, (θ - (1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hθ
        rw [abs_of_nonpos (sub_nonpos.mpr hθ.1)]; ring
      have hsub2 : ∫ θ in (1 / 2 : ℝ)..1, (θ - (1 / 2 : ℝ)) =
          (∫ θ in (1 / 2 : ℝ)..1, θ) - ∫ _ in (1 / 2 : ℝ)..1, (1 / 2 : ℝ) :=
        intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
          intervalIntegrable_const
      rw [hcongr, hsub2]; simp; norm_num
    rw [hleft, hright]; norm_num
  refine ⟨f, fun _ ↦ 0, 1 / 2, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro θ
    simp only [ConvexOn, convex_univ, true_and]
    intro x _ y _ a b ha hb hab
    simp only [f, smul_eq_mul]
    have hlin : a * x + b * y - θ = a * (x - θ) + b * (y - θ) := by
      linear_combination θ * hab
    rw [hlin]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · intro θ u v
    simpa [f, one_mul, sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - θ) (v - θ)
  · intro x
    exact (continuous_const.sub continuous_id).abs.continuousOn.integrableOn_Icc
  · intro θ hθ
    exact ⟨fun u _ ↦ abs_nonneg (u - θ), θ, hθ, by simp [f]⟩
  · intro x _
    change ∫ θ in Set.Icc (0 : ℝ) 1, |(1 / 2 : ℝ) - θ| ≤ ∫ θ in Set.Icc (0 : ℝ) 1, |x - θ|
    rw [hhalf_val]
    have hx_eq : ∫ θ in Set.Icc (0 : ℝ) 1, |x - θ| = ∫ θ in (0 : ℝ)..1, |x - θ| := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hhalf_eq : ∫ θ in (0 : ℝ)..1, |(1 / 2 : ℝ) - θ| = 1 / 4 := by
      rw [← hhalf_val, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hcomp : ∫ θ in (0 : ℝ)..1, |x - (1 - θ)| = ∫ θ in (0 : ℝ)..1, |x - θ| := by
      have h := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ |x - t|) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1)
      simpa only [sub_self, sub_zero] using h
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ |x - θ|) volume 0 1 :=
      (continuous_const.sub continuous_id).abs.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ |x - (1 - θ)|) volume 0 1 :=
      (continuous_const.sub (continuous_const.sub continuous_id)).abs.intervalIntegrable 0 1
    have hi_mid : IntervalIntegrable (fun θ : ℝ ↦ 2 * |(1 / 2 : ℝ) - θ|) volume 0 1 :=
      ((continuous_const.sub continuous_id).abs.const_mul 2).intervalIntegrable 0 1
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        2 * |(1 / 2 : ℝ) - θ| ≤ |x - θ| + |x - (1 - θ)| := fun θ _ ↦ by
      have h1 : 2 * |(1 / 2 : ℝ) - θ| = |(x - θ) - (x - (1 - θ))| := by
        rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul]
        congr 1; ring
      rw [h1]
      exact abs_sub _ _
    have hle := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      hi_mid (hi1.add hi2) hpt
    rw [intervalIntegral.integral_add hi1 hi2, hcomp, intervalIntegral.integral_const_mul,
      hhalf_eq] at hle
    linarith
  · rw [show (fun θ ↦ f (1 / 2) θ) = fun θ ↦ |(1 / 2 : ℝ) - θ| from rfl, hhalf_val, integral_zero]
    norm_num

end OptimalConstant

/-! ### `O(μ)` convergence of piecewise-constant approximations -/

section ConvergenceBounds

variable {a b : ℝ} {n : ℕ}

/-- The piecewise-constant cellwise-average approximation of `g : ℝ → ℝ` on a partition `P` with
respect to a measure `ν`. On cells of positive `ν`-measure it takes the cell average; on null cells
it evaluates `g` at the left endpoint. -/
def piecewiseAvg (ν : Measure ℝ) (P : IntervalPartition a b n) (g : ℝ → ℝ) (θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : Fin (n + 1), θ ∈ cell P i then
    let i := Classical.choose h
    if 0 < ν.real (cell P i) then
      (ν.real (cell P i))⁻¹ * ∫ t in cell P i, g t ∂ν
    else
      g (boundaryPt P i.castSucc)
  else
    0

/-- Unfolding lemma for `piecewiseAvg` at a point `θ ∈ cell P i`. -/
theorem piecewiseAvg_eq_of_mem_cell {ν : Measure ℝ} {P : IntervalPartition a b n}
    (hab : a ≤ b) {g : ℝ → ℝ} {i : Fin (n + 1)} {θ : ℝ} (hθ : θ ∈ cell P i) :
    piecewiseAvg ν P g θ =
      if 0 < ν.real (cell P i) then
        (ν.real (cell P i))⁻¹ * ∫ t in cell P i, g t ∂ν
      else
        g (boundaryPt P i.castSucc) := by
  classical
  have hex : ∃ j : Fin (n + 1), θ ∈ cell P j := ⟨i, hθ⟩
  rw [piecewiseAvg, dite_eq_left hex]
  have huniq : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_cell P hab hne) (Classical.choose_spec hex) hθ
  convert congrArg (fun k : Fin (n + 1) ↦
    if 0 < ν.real (cell P k) then
      (ν.real (cell P k))⁻¹ * ∫ t in cell P k, g t ∂ν
    else
      g (boundaryPt P k.castSucc)) huniq

/-- On every cell, `piecewiseAvg ν P g` is measurable on `ℝ` whenever `a ≤ b`. -/
theorem measurable_piecewiseAvg (ν : Measure ℝ) (P : IntervalPartition a b n)
    (hab : a ≤ b) (g : ℝ → ℝ) :
    Measurable (piecewiseAvg ν P g) := by
  classical
  let c : Fin (n + 1) → ℝ := fun i ↦
    if 0 < ν.real (cell P i) then
      (ν.real (cell P i))⁻¹ * ∫ t in cell P i, g t ∂ν
    else
      g (boundaryPt P i.castSucc)
  have heq : piecewiseAvg ν P g =
      fun θ ↦ ∑ i : Fin (n + 1), (cell P i).indicator (fun _ ↦ c i) θ := by
    ext θ
    by_cases hex : ∃ i : Fin (n + 1), θ ∈ cell P i
    · obtain ⟨i, hθ⟩ := hex
      rw [piecewiseAvg_eq_of_mem_cell hab hθ]
      symm
      rw [Finset.sum_eq_single i]
      · simp [Set.indicator_of_mem hθ, c]
      · intro j _ hji
        have hnot : θ ∉ cell P j :=
          fun hmem ↦ Set.disjoint_left.mp (pairwise_disjoint_cell P hab hji) hmem hθ
        simp [Set.indicator_of_notMem hnot]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [piecewiseAvg, dite_eq_right hex]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : θ ∉ cell P i := fun hmem ↦ hex ⟨i, hmem⟩
      simp [Set.indicator_of_notMem hnot]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_cell P i)

/-- If `g : ℝ → ℝ` is `M`-Lipschitz on `[a, b]` and `maxCellLength P ≤ μ`, then the piecewise
average approximation satisfies `|piecewiseAvg ν P g θ - g θ| ≤ M * μ` everywhere on `[a, b]`. -/
theorem abs_piecewiseAvg_sub_le_of_lipschitz {ν : Measure ℝ} [IsFiniteMeasure ν]
    {P : IntervalPartition a b n} (hab : a ≤ b) {g : ℝ → ℝ} {M μ : ℝ}
    (hM : 0 ≤ M) (hμ : maxCellLength P ≤ μ)
    (hg_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ M * |x - y|)
    (hg_int : ∀ i : Fin (n + 1), IntegrableOn g (cell P i) ν)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    |piecewiseAvg ν P g θ - g θ| ≤ M * μ := by
  have hmemU : θ ∈ ⋃ i : Fin (n + 1), cell P i := by
    rw [iUnion_cell_eq_Icc P hab]
    exact hθ
  obtain ⟨i, hθi⟩ := mem_iUnion.mp hmemU
  rw [piecewiseAvg_eq_of_mem_cell hab hθi]
  have hcell_len : cellLength P i ≤ μ := (cellLength_le_maxCellLength P i).trans hμ
  have hθ_bd := cell_subset_Icc_boundary P i hθi
  have hdist : ∀ t ∈ cell P i, |g t - g θ| ≤ M * μ := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc a b := cell_subset_Icc P hab i ht
    have ht_bd := cell_subset_Icc_boundary P i ht
    have habs : |t - θ| ≤ cellLength P i := by
      rw [cellLength_def, abs_le]
      constructor <;> linarith [ht_bd.1, ht_bd.2, hθ_bd.1, hθ_bd.2]
    exact (hg_lip t ht_Icc θ hθ).trans (mul_le_mul_of_nonneg_left (habs.trans hcell_len) hM)
  split_ifs with hpos
  · have hconst : IntegrableOn (fun _ : ℝ ↦ g θ) (cell P i) ν :=
      integrableOn_const (measure_ne_top ν _)
    have hdiff_eq :
        (ν.real (cell P i))⁻¹ * (∫ t in cell P i, g t ∂ν) - g θ =
          (ν.real (cell P i))⁻¹ * ∫ t in cell P i, (g t - g θ) ∂ν := by
      rw [integral_sub (hg_int i) hconst, setIntegral_const, smul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have hnorm_le : |∫ t in cell P i, (g t - g θ) ∂ν| ≤ (M * μ) * ν.real (cell P i) := by
      have h1 : ‖∫ t in cell P i, (g t - g θ) ∂ν‖ ≤ ∫ t in cell P i, ‖g t - g θ‖ ∂ν :=
        norm_integral_le_integral_norm _
      have h2 : ∫ t in cell P i, ‖g t - g θ‖ ∂ν ≤ ∫ _ in cell P i, (M * μ) ∂ν := by
        refine setIntegral_mono_on ((hg_int i).sub hconst).norm
          (integrableOn_const (measure_ne_top ν _)) (measurableSet_cell P i) ?_
        intro t ht
        simpa [Real.norm_eq_abs] using hdist t ht
      rw [setIntegral_const, smul_eq_mul] at h2
      simpa [Real.norm_eq_abs, mul_comm] using h1.trans h2
    calc
      (ν.real (cell P i))⁻¹ * |∫ t in cell P i, (g t - g θ) ∂ν|
          ≤ (ν.real (cell P i))⁻¹ * ((M * μ) * ν.real (cell P i)) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hpos.le)
      _ = M * μ := by
        rw [mul_comm (M * μ), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · have hleft_Icc : boundaryPt P i.castSucc ∈ Set.Icc a b :=
      boundaryPt_mem_Icc P hab i.castSucc
    have habs : |boundaryPt P i.castSucc - θ| ≤ cellLength P i := by
      rw [cellLength_def, abs_le]
      constructor <;> linarith [hθ_bd.1, hθ_bd.2]
    exact (hg_lip _ hleft_Icc θ hθ).trans (mul_le_mul_of_nonneg_left (habs.trans hcell_len) hM)

/-- Under a probability measure `ν` on `ℝ`, the `L²` approximation error of `piecewiseAvg ν P g`
for an `M`-Lipschitz function `g` on `[a, b]` is at most `M * μ` when `maxCellLength P ≤ μ`. -/
theorem l2Error_piecewiseAvg_le_of_lipschitz {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {P : IntervalPartition a b n} (hab : a ≤ b) {g : ℝ → ℝ} {M μ : ℝ}
    (hM : 0 ≤ M) (hμ : maxCellLength P ≤ μ)
    (hg_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ M * |x - y|)
    (hg_int : ∀ i : Fin (n + 1), IntegrableOn g (cell P i) ν)
    (hsq_int : IntegrableOn (fun θ ↦ (piecewiseAvg ν P g θ - g θ) ^ 2) (Set.Icc a b) ν) :
    Real.sqrt (∫ θ in Set.Icc a b, (piecewiseAvg ν P g θ - g θ) ^ 2 ∂ν) ≤ M * μ := by
  have hμ_nonneg : 0 ≤ μ :=
    (cellLength_nonneg P hab 0).trans ((cellLength_le_maxCellLength P 0).trans hμ)
  have hbound : ∫ θ in Set.Icc a b, (piecewiseAvg ν P g θ - g θ) ^ 2 ∂ν ≤ (M * μ) ^ 2 := by
    have h1 : ∫ θ in Set.Icc a b, (piecewiseAvg ν P g θ - g θ) ^ 2 ∂ν ≤
        ∫ _ in Set.Icc a b, (M * μ) ^ 2 ∂ν := by
      refine setIntegral_mono_on hsq_int (integrableOn_const (measure_ne_top ν _))
        measurableSet_Icc ?_
      intro θ hθ
      have habs := abs_piecewiseAvg_sub_le_of_lipschitz hab hM hμ hg_lip hg_int hθ
      nlinarith [sq_abs (piecewiseAvg ν P g θ - g θ), abs_nonneg (piecewiseAvg ν P g θ - g θ)]
    rw [setIntegral_const, smul_eq_mul] at h1
    have hprob : ν.real (Set.Icc a b) ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := ν) (Set.subset_univ (Set.Icc a b))
    have h2 : ν.real (Set.Icc a b) * (M * μ) ^ 2 ≤ 1 * (M * μ) ^ 2 :=
      mul_le_mul_of_nonneg_right hprob (sq_nonneg _)
    linarith
  calc
    Real.sqrt (∫ θ in Set.Icc a b, (piecewiseAvg ν P g θ - g θ) ^ 2 ∂ν)
        ≤ Real.sqrt ((M * μ) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = M * μ := Real.sqrt_sq (mul_nonneg hM hμ_nonneg)

/-- For a parameterized objective `f : E → ℝ → ℝ` that is `L`-Lipschitz in `x`, an optimal
response curve `xStar : ℝ → E` that is `M`-Lipschitz on `[a, b]`, and any partition `P` with
`maxCellLength P ≤ μ`, there exists a piecewise-constant decision `xPC : ℝ → E` on `P` such that
`|f (xPC θ) θ - f (xStar θ) θ| ≤ L * M * μ` for every `θ ∈ [a, b]`, yielding `L¹(ν)` and `L²(ν)`
objective-gap bounds of `L * M * μ` as well as the corresponding optimality bound for any
piecewise-constant minimizer `xStarP`. -/
theorem expectedObj_piecewiseConst_sub_le_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {P : IntervalPartition a b n} (hab : a ≤ b)
    {f : E → ℝ → ℝ} {xStar : ℝ → E} {L M μ : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hμ : maxCellLength P ≤ μ)
    (hf_lip : ∀ θ ∈ Set.Icc a b, ∀ x y : E, |f x θ - f y θ| ≤ L * ‖x - y‖)
    (hx_lip : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, ‖xStar θ₁ - xStar θ₂‖ ≤ M * |θ₁ - θ₂|) :
    ∃ xPC : ℝ → E, IsPiecewiseConst P xPC ∧
      (∀ θ ∈ Set.Icc a b, |f (xPC θ) θ - f (xStar θ) θ| ≤ L * M * μ) ∧
      (IntegrableOn (fun θ ↦ |f (xPC θ) θ - f (xStar θ) θ|) (Set.Icc a b) ν →
        ∫ θ in Set.Icc a b, |f (xPC θ) θ - f (xStar θ) θ| ∂ν ≤ L * M * μ) ∧
      (IntegrableOn (fun θ ↦ (f (xPC θ) θ - f (xStar θ) θ) ^ 2) (Set.Icc a b) ν →
        Real.sqrt (∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ^ 2 ∂ν) ≤ L * M * μ) ∧
      (∀ (xStarP : ℝ → E),
        (∀ θ ∈ Set.Icc a b, f (xStar θ) θ ≤ f (xStarP θ) θ) →
        (∫ θ in Set.Icc a b, f (xStarP θ) θ ∂ν ≤ ∫ θ in Set.Icc a b, f (xPC θ) θ ∂ν) →
        IntegrableOn (fun θ ↦ f (xStarP θ) θ) (Set.Icc a b) ν →
        IntegrableOn (fun θ ↦ f (xPC θ) θ) (Set.Icc a b) ν →
        IntegrableOn (fun θ ↦ f (xStar θ) θ) (Set.Icc a b) ν →
        0 ≤ ∫ θ in Set.Icc a b, (f (xStarP θ) θ - f (xStar θ) θ) ∂ν ∧
        ∫ θ in Set.Icc a b, (f (xStarP θ) θ - f (xStar θ) θ) ∂ν ≤ L * M * μ) := by
  classical
  let xPC : ℝ → E := fun θ ↦
    if h : ∃ i : Fin (n + 1), θ ∈ cell P i then
      xStar (boundaryPt P (Classical.choose h).castSucc)
    else
      xStar a
  have hxPC_eq : ∀ {i : Fin (n + 1)} {θ : ℝ}, θ ∈ cell P i →
      xPC θ = xStar (boundaryPt P i.castSucc) := by
    intro i θ hθ
    have hex : ∃ j : Fin (n + 1), θ ∈ cell P j := ⟨i, hθ⟩
    dsimp [xPC]
    rw [dite_eq_left hex]
    have huniq : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_cell P hab hne) (Classical.choose_spec hex) hθ
    rw [huniq]
  have hμ_nonneg : 0 ≤ μ :=
    (cellLength_nonneg P hab 0).trans ((cellLength_le_maxCellLength P 0).trans hμ)
  have hpc : IsPiecewiseConst P xPC := by
    intro i
    refine ⟨xStar (boundaryPt P i.castSucc), fun θ hθ ↦ ?_⟩
    exact hxPC_eq (Ioo_subset_cell P i hθ)
  have hpt : ∀ θ ∈ Set.Icc a b, |f (xPC θ) θ - f (xStar θ) θ| ≤ L * M * μ := by
    intro θ hθ
    have hmemU : θ ∈ ⋃ i : Fin (n + 1), cell P i := by
      rw [iUnion_cell_eq_Icc P hab]
      exact hθ
    obtain ⟨i, hθi⟩ := mem_iUnion.mp hmemU
    rw [hxPC_eq hθi]
    have hleft_Icc : boundaryPt P i.castSucc ∈ Set.Icc a b :=
      boundaryPt_mem_Icc P hab i.castSucc
    have hθ_bd := cell_subset_Icc_boundary P i hθi
    have habs : |boundaryPt P i.castSucc - θ| ≤ μ := by
      have h1 : |boundaryPt P i.castSucc - θ| ≤ cellLength P i := by
        rw [cellLength_def, abs_le]
        constructor <;> linarith [hθ_bd.1, hθ_bd.2]
      exact h1.trans ((cellLength_le_maxCellLength P i).trans hμ)
    have hnorm : ‖xStar (boundaryPt P i.castSucc) - xStar θ‖ ≤ M * μ :=
      (hx_lip _ hleft_Icc θ hθ).trans (mul_le_mul_of_nonneg_left habs hM)
    calc
      |f (xStar (boundaryPt P i.castSucc)) θ - f (xStar θ) θ|
          ≤ L * ‖xStar (boundaryPt P i.castSucc) - xStar θ‖ := hf_lip θ hθ _ _
      _ ≤ L * (M * μ) := mul_le_mul_of_nonneg_left hnorm hL
      _ = L * M * μ := by ring
  have hprob : ν.real (Set.Icc a b) ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := ν) (Set.subset_univ (Set.Icc a b))
  refine ⟨xPC, hpc, hpt, ?_, ?_, ?_⟩
  · intro hgap_int
    have h1 : ∫ θ in Set.Icc a b, |f (xPC θ) θ - f (xStar θ) θ| ∂ν ≤
        ∫ _ in Set.Icc a b, (L * M * μ) ∂ν :=
      setIntegral_mono_on hgap_int (integrableOn_const (measure_ne_top ν _)) measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : ν.real (Set.Icc a b) * (L * M * μ) ≤ 1 * (L * M * μ) :=
      mul_le_mul_of_nonneg_right hprob (by positivity)
    linarith
  · intro hsq_int
    have hbound : ∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ^ 2 ∂ν ≤ (L * M * μ) ^ 2 := by
      have h1 : ∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ^ 2 ∂ν ≤
          ∫ _ in Set.Icc a b, (L * M * μ) ^ 2 ∂ν := by
        refine setIntegral_mono_on hsq_int (integrableOn_const (measure_ne_top ν _))
          measurableSet_Icc ?_
        intro θ hθ
        have habs := hpt θ hθ
        nlinarith [sq_abs (f (xPC θ) θ - f (xStar θ) θ),
          abs_nonneg (f (xPC θ) θ - f (xStar θ) θ)]
      rw [setIntegral_const, smul_eq_mul] at h1
      have h2 : ν.real (Set.Icc a b) * (L * M * μ) ^ 2 ≤ 1 * (L * M * μ) ^ 2 :=
        mul_le_mul_of_nonneg_right hprob (sq_nonneg _)
      linarith
    calc
      Real.sqrt (∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ^ 2 ∂ν)
          ≤ Real.sqrt ((L * M * μ) ^ 2) := Real.sqrt_le_sqrt hbound
      _ = L * M * μ := Real.sqrt_sq (by positivity)
  · intro xStarP hopt hmin hP_int hPC_int hS_int
    constructor
    · refine setIntegral_nonneg measurableSet_Icc fun θ hθ ↦ ?_
      linarith [hopt θ hθ]
    · have hgap_le :
          ∫ θ in Set.Icc a b, (f (xStarP θ) θ - f (xStar θ) θ) ∂ν ≤
            ∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ∂ν := by
        rw [integral_sub hP_int hS_int, integral_sub hPC_int hS_int]
        linarith
      have hpc_le :
          ∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ∂ν ≤ L * M * μ := by
        have h1 : ∫ θ in Set.Icc a b, (f (xPC θ) θ - f (xStar θ) θ) ∂ν ≤
            ∫ _ in Set.Icc a b, (L * M * μ) ∂ν := by
          refine setIntegral_mono_on (hPC_int.sub hS_int)
            (integrableOn_const (measure_ne_top ν _)) measurableSet_Icc ?_
          intro θ hθ
          exact (le_abs_self _).trans (hpt θ hθ)
        rw [setIntegral_const, smul_eq_mul] at h1
        have h2 : ν.real (Set.Icc a b) * (L * M * μ) ≤ 1 * (L * M * μ) :=
          mul_le_mul_of_nonneg_right hprob (by positivity)
        linarith
      exact hgap_le.trans hpc_le

end ConvergenceBounds

/-! ### Expected maximum uniform spacing -/

section UniformSpacings

private lemma hasDerivAt_one_sub_exp_neg_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (k + 1) / (k + 1 : ℝ))
      (Real.exp (-t) * (1 - Real.exp (-t)) ^ k) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t := h1.exp
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t := by
    simpa using h2.const_sub 1
  have h4 : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ k * Real.exp (-t)) t := by
    simpa [Nat.add_sub_cancel] using h3.fun_pow (k + 1)
  have h5 := h4.div_const (k + 1 : ℝ)
  have hne : (k + 1 : ℝ) ≠ 0 := by positivity
  convert h5 using 1
  push_cast
  field_simp [hne]

private lemma integrableOn_exp_neg_mul_one_sub_exp_neg_pow (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (1 - Real.exp (-t)) ^ k) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi (0 : ℝ)).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).mul
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.out])
    have hbase_nn : 0 ≤ 1 - Real.exp (-t) := by linarith
    have hbase_le : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    have hpow_le : (1 - Real.exp (-t)) ^ k ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos (-t)).le (pow_nonneg hbase_nn k))]
    calc
      Real.exp (-t) * (1 - Real.exp (-t)) ^ k ≤ Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos (-t)).le
      _ = Real.exp (-t) := mul_one _

private lemma integral_Ioi_exp_neg_mul_one_sub_exp_neg_pow (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (1 - Real.exp (-t)) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  have htend :
      Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (k + 1) / (k + 1 : ℝ)) atTop
        (𝓝 ((1 : ℝ) / (k + 1 : ℝ))) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h1 : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (k + 1)) atTop (𝓝 ((1 - 0) ^ (k + 1))) :=
      h1.pow (k + 1)
    simpa using h2.div_const (k + 1 : ℝ)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_one_sub_exp_neg_pow k t)
    (integrableOn_exp_neg_mul_one_sub_exp_neg_pow k) htend
  rw [hftc]
  simp [one_div]

private lemma one_sub_pow_eq_sum_geom (u : ℝ) (m : ℕ) :
    1 - (1 - u) ^ m = ∑ k ∈ Finset.range m, u * (1 - u) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma measurable_sup_fin (n : ℕ) :
    Measurable (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  have hrepr :
      (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) =
        TauCeti.orderStatistic (Fin.last n) := by
    funext x
    exact (TauCeti.orderStatistic_last x).symm
  rw [hrepr]
  exact TauCeti.measurable_orderStatistic (Fin.last n)

private lemma integrable_sup_pi_gammaMeasure_one (n : ℕ) :
    Integrable (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x)
      (Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure 1 1) := by
  let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure 1 1
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hcoord : ∀ i : Fin (n + 1), Integrable (fun x : Fin (n + 1) → ℝ ↦ x i) μ := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ gammaMeasure 1 1) i
    have hid : Integrable (fun y : ℝ ↦ y) (gammaMeasure 1 1) := by
      simpa using TauCeti.Probability.integrable_pow_gammaMeasure one_pos one_pos 1
    exact MeasurePreserving.integrable_comp_of_integrable hmp hid
  have hsum : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), x i) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  refine hsum.mono' (measurable_sup_fin n).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure
    (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ ↦ 1)] with x hx
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty x :=
    (hx 0).le.trans (Finset.le_sup' x (Finset.mem_univ 0))
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn]
  refine Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ ?_
  exact Finset.single_le_sum (fun j _ ↦ (hx j).le) (Finset.mem_univ i)

/-- The expected maximum of `n + 1` independent standard exponential (`gammaMeasure 1 1`)
variables equals the `(n + 1)`-st harmonic number `H_{n+1}`. -/
theorem integral_max_pi_gammaMeasure_one (n : ℕ) :
    ∫ x : Fin (n + 1) → ℝ, Finset.univ.sup' Finset.univ_nonempty x
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure 1 1) = (harmonic (n + 1) : ℝ) := by
  let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure 1 1
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hnn : 0 ≤ᵐ[μ] (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
    filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure
      (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ ↦ 1)] with x hx
    exact (hx 0).le.trans (Finset.le_sup' x (Finset.mem_univ 0))
  rw [(integrable_sup_pi_gammaMeasure_one n).integral_eq_integral_meas_lt hnn]
  have htail : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ.real {x : Fin (n + 1) → ℝ | t < Finset.univ.sup' Finset.univ_nonempty x} =
        1 - (1 - Real.exp (-t)) ^ (n + 1) := by
    intro t ht
    have hset : {x : Fin (n + 1) → ℝ | t < Finset.univ.sup' Finset.univ_nonempty x} =
        (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Iic t)ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic,
        Finset.lt_sup'_iff, Finset.mem_univ, true_and, not_forall, not_le]
    have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Iic t) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    rw [hset, measureReal_compl hmeas, probReal_univ]
    have hpi :
        μ.real (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Iic t) =
          ((gammaMeasure 1 1).real (Set.Iic t)) ^ (n + 1) := by
      rw [Measure.real, Measure.pi_pi]
      simp [Measure.real, ENNReal.toReal_pow]
    have hcdf : (gammaMeasure 1 1).real (Set.Iic t) = 1 - Real.exp (-t) := by
      have hexp : gammaMeasure 1 1 = expMeasure 1 := rfl
      rw [hexp, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
        TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t, ite_eq_left ht.out.le, one_mul]
    rw [hpi, hcdf]
  rw [setIntegral_congr_fun measurableSet_Ioi htail]
  have hsum_fn : (fun t : ℝ ↦ 1 - (1 - Real.exp (-t)) ^ (n + 1)) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1), Real.exp (-t) * (1 - Real.exp (-t)) ^ k := by
    ext t
    exact one_sub_pow_eq_sum_geom (Real.exp (-t)) (n + 1)
  rw [hsum_fn, MeasureTheory.integral_finsetSum (Finset.range (n + 1))
    (fun k _ ↦ integrableOn_exp_neg_mul_one_sub_exp_neg_pow k)]
  simp_rw [integral_Ioi_exp_neg_mul_one_sub_exp_neg_pow]
  simp [harmonic]

/-- The expected maximum coordinate of the uniform Dirichlet law `Dir(1, …, 1)` on the
`n`-simplex equals `H_{n+1} / (n + 1)`. -/
theorem integral_max_dirichletMeasure_one (n : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i)
      ∂(TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)) =
        (harmonic (n + 1) : ℝ) / (n + 1 : ℝ) := by
  let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gammaMeasure 1 1
  let νD : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)
  let νG : Measure ℝ := gammaMeasure (n + 1 : ℝ) 1
  have hpos_n : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let _ : IsProbabilityMeasure νD :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)
  let _ : IsProbabilityMeasure νG := isProbabilityMeasure_gammaMeasure hpos_n one_pos
  have hmap : μ.map (fun x ↦ (TauCeti.Probability.dirichletNormalize x, ∑ i, x i)) =
      νD.prod νG := by
    have h := TauCeti.Probability.map_dirichletNormalize_sum_pi_gammaMeasure
      (a := fun _ : Fin (n + 1) ↦ (1 : ℝ)) (r := 1) (fun _ ↦ one_pos) one_pos
    simpa [μ, νD, νG] using h
  let g : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → ℝ :=
    fun z ↦ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z.1 i)) * z.2
  have hg_meas : Measurable g :=
    ((measurable_sup_fin n).comp
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable.comp measurable_fst)).mul
      measurable_snd
  have hf_meas : Measurable (fun x : Fin (n + 1) → ℝ ↦
      (TauCeti.Probability.dirichletNormalize x, ∑ i, x i)) :=
    TauCeti.Probability.measurable_dirichletNormalize.prodMk
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hcomp_ae :
      (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) =ᵐ[μ]
        (fun x ↦ g (TauCeti.Probability.dirichletNormalize x, ∑ i, x i)) := by
    filter_upwards [TauCeti.Probability.ae_pos_sum_pi_gammaMeasure
      (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ ↦ 1)] with x hsum
    dsimp [g]
    have hsup : ∀ (f : Fin (n + 1) → ℝ) (c : ℝ), 0 ≤ c →
        (Finset.univ.sup' Finset.univ_nonempty f) * c =
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i * c) := by
      intro f c hc
      exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (· * c)
        fun a b ↦ max_mul_of_nonneg a b hc
    rw [hsup _ _ hsum.le]
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
    funext i
    rw [TauCeti.Probability.dirichletNormalize_apply, div_mul_cancel₀ _ hsum.ne']
  have hprod_eq :
      (harmonic (n + 1) : ℝ) =
        (∫ y, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ∂νD) * (n + 1 : ℝ) := by
    calc
      (harmonic (n + 1) : ℝ) =
          ∫ x, Finset.univ.sup' Finset.univ_nonempty x ∂μ :=
        (integral_max_pi_gammaMeasure_one n).symm
      _ = ∫ x, g (TauCeti.Probability.dirichletNormalize x, ∑ i, x i) ∂μ :=
        integral_congr_ae hcomp_ae
      _ = ∫ z, g z ∂(μ.map (fun x ↦ (TauCeti.Probability.dirichletNormalize x, ∑ i, x i))) :=
        (integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ z, g z ∂(νD.prod νG) := by rw [hmap]
      _ = (∫ y, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ∂νD) * (∫ s, s ∂νG) :=
        integral_prod_mul
          (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i))
          (fun s : ℝ ↦ s)
      _ = (∫ y, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ∂νD) * (n + 1 : ℝ) := by
        rw [TauCeti.Probability.integral_id_gammaMeasure hpos_n one_pos, div_one]
  exact eq_div_of_mul_eq hpos_n.ne' hprod_eq.symm

/-- The expected maximum spacing induced by `n` independent `Uniform(0, 1)` breakpoints on `[0, 1]`
equals `H_{n+1} / (n + 1)`. -/
theorem integral_max_uniform_spacings (n : ℕ) :
    ∫ x : Fin n → ℝ,
      Finset.univ.sup' Finset.univ_nonempty
        (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x))
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
        (harmonic (n + 1) : ℝ) / (n + 1 : ℝ) := by
  let f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x))
  have hf_meas : Measurable f :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable.comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp
        (Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i))
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i)
  have hg_meas : Measurable g :=
    (measurable_sup_fin n).comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable
  have hcomp :
      (fun x : Fin n → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x))) = fun x ↦ g (f x) := by
    funext x
    simp [f, g]
  rw [hcomp, ← integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable,
    TauCeti.Probability.map_tupleSpacings_orderStatistics_pi_uniformMeasure n]
  exact integral_max_dirichletMeasure_one n

/-- Random-variable form of `integral_max_uniform_spacings`: for `n` independent `Uniform(0, 1)`
random variables `X : Fin n → Ω → ℝ`, the expected maximum spacing equals `H_{n+1} / (n + 1)`. -/
theorem integral_max_uniform_spacings_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty
      (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i (fun j ↦ X j ω))) ∂P =
        (harmonic (n + 1) : ℝ) / (n + 1 : ℝ) := by
  have hspacings := TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure
    hindep hlaw
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i)
  have hg_meas : Measurable g :=
    (measurable_sup_fin n).comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous.measurable
  have hcomp :
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i (fun j ↦ X j ω)))) =
        fun ω ↦ g ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i (fun j ↦ X j ω)))) := by
    funext ω
    simp [g]
  rw [hcomp, ← integral_map hspacings.aemeasurable hg_meas.aestronglyMeasurable, hspacings.map_eq]
  exact integral_max_dirichletMeasure_one n

/-- Explicit logarithmic upper bound on the expected maximum uniform spacing:
`H_{n+1} / (n + 1) ≤ (1 + log (n + 1)) / (n + 1)`. -/
theorem expected_max_uniform_spacings_le_log (n : ℕ) :
    (harmonic (n + 1) : ℝ) / (n + 1 : ℝ) ≤ (1 + Real.log (n + 1 : ℝ)) / (n + 1 : ℝ) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hle : (harmonic (n + 1) : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) :=
    harmonic_le_one_add_log (n + 1)
  push_cast at hle
  exact div_le_div_of_nonneg_right hle hpos.le

/-- Asymptotic decay rate of the expected maximum uniform spacing:
`H_{n+1} / (n + 1) = O(log n / n)` as `n → ∞`. -/
theorem expected_max_uniform_spacings_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / (n + 1 : ℝ))
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog_step : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1_pos hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hharm_nn : 0 ≤ (harmonic (n + 1) : ℝ) := by
    have : (0 : ℚ) ≤ harmonic (n + 1) := by
      rw [harmonic]
      exact Finset.sum_nonneg fun k _ ↦ by positivity
    exact_mod_cast this
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hharm_nn hn1_pos.le),
    abs_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
  have h1 := expected_max_uniform_spacings_le_log n
  have h2 : (1 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1) ≤
      (3 * Real.log (n : ℝ)) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) hn1_pos.le
  have h3 : (3 * Real.log (n : ℝ)) / ((n : ℝ) + 1) ≤ (3 * Real.log (n : ℝ)) / (n : ℝ) :=
    div_le_div_of_nonneg_left (by linarith) hn_pos (by linarith)
  calc
    (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)
        ≤ (3 * Real.log (n : ℝ)) / (n : ℝ) := (h1.trans h2).trans h3
    _ = 3 * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- Counterexample for every `n ≥ 1` showing that the expected maximum uniform spacing equals
`H_{n+1} / (n + 1)`, not `H_{n-1} / (n + 1)` (e.g., at `n = 1`, `3 / 4 ≠ 0`). -/
theorem not_expected_max_uniform_spacings_eq_harmonic_pred {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : Fin n → ℝ,
      Finset.univ.sup' Finset.univ_nonempty
        (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i x))
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) ≠
        (harmonic (n - 1) : ℝ) / (n + 1 : ℝ) := by
  rw [integral_max_uniform_spacings n, ne_eq, div_left_inj₀ (by positivity)]
  have hlt : harmonic (n - 1) < harmonic (n + 1) := by
    have h1 : harmonic (n - 1) < harmonic n := by
      have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [hsucc, harmonic_succ]
      exact lt_add_of_pos_right _ (by positivity)
    have h2 : harmonic n < harmonic (n + 1) := by
      rw [harmonic_succ]
      exact lt_add_of_pos_right _ (by positivity)
    exact h1.trans h2
  exact_mod_cast hlt.ne'

end UniformSpacings

end Papers.arxiv_2207_02078
