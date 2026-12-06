module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Galizia,
   Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè,
   "Evaluating Accuracy and Efficiency of HPC Solvers for Sparse Linear Systems
   with Applications to PDEs", arXiv:2201.05413 (v1),
   https://arxiv.org/abs/2201.05413v1. Original paper copyright (c) 2022
   Antonella Galizia, Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_05413.DirectPreconditioning

import Mathlib.Tactic.FinCases

/-!
# Parallel Performance Metrics, Residual-Conditioning Error Bounds, and Multi-RHS Crossover

Formalization under standard Lean axioms of the parallel performance metrics, SuperLU sequential
bottleneck scaling, Euclidean approximation error and relative residual stopping criteria,
block-Jacobi preconditioned conditioning bounds, multiple right-hand side (RHS) linear systems, and
execution-time and operation-count break-even thresholds from Sections 2.3, 3.1, 3.2, 4.2, 4.3, and
5 of Galizia, Cammarasana, Clematis, and Patanè, *Evaluating Accuracy and Efficiency of HPC Solvers
for Sparse Linear Systems with Applications to PDEs* (`arXiv:2201.05413v1`,
`HPC-PDE-PAPER.tex`).

## Main declarations

- **Parallel Performance Metrics, Iteration-Inflation Coupling, and SuperLU Bottleneck**:
  `parallelSpeedup`, `relativeParallelEfficiency`, `parallelEfficiency`, `flopsRate`,
  `flopsEfficiency`, `relativeFlopsEfficiency`, `flopsRate_ratio_eq_parallelSpeedup`,
  `flopsEfficiency_eq_parallelEfficiency`, `relativeFlopsEfficiency_eq_relativeParallelEfficiency`,
  `relativeFlopsEfficiency_two_eq_relativeParallelEfficiency`,
  `parallelEfficiency_eq_iter_ratio_mul_flopsEfficiency`,
  `parallelEfficiency_le_flopsEfficiency_of_iter_le`,
  `parallelEfficiency_lt_flopsEfficiency_of_iter_lt`, `superluModelTime`, `superluSeqFraction`,
  `superluSeqFraction_strictMono_pos`, `tendsto_superluSeqFraction_atTop_one`,
  `parallelSpeedup_superluModelTime_lt`, `tendsto_parallelSpeedup_superluModelTime_atTop`.
- **Approximation Error, Relative Residual Stopping Criterion, and Preconditioned Conditioning**:
  `relSolutionError`, `relResidual`, `relResidual_eq_norm_linearResidual_div`,
  `relResidual_eq_zero_iff`, `relResidual_rightPrecond`, `relResidual_rightPrecond_blockJacobi`,
  `relSolutionError_sandwich_l2CondNumber`,
  `relSolutionError_le_l2CondNumber_mul_of_relResidual_le`,
  `relSolutionError_le_l2CondNumber_mul_of_le`, `rightPrecond_transformed_relSolutionError_le`,
  `l2CondNumber_coupledMultiscaleMatrix`, `coupledMultiscale_rightPrecond_error_bound_lt`,
  `exists_coupledMultiscaleMatrix_relSolutionError_eq_cond_mul`.
- **Multiple Right-Hand Side Systems and Execution-Time Break-Even Analysis**:
  `mul_eq_iff_forall_col_mulVec`, `luBlockSolve`, `colPermBlockSolve`,
  `IsLUFactorization.mul_luBlockSolve`, `IsLUFactorization.mul_eq_iff_eq_luBlockSolve`,
  `IsLUFactorization.colPermBlockSolve_eq_iff`, `directMultiRhsTime`, `iterMultiRhsTime`,
  `multiRhsBreakEvenTime`, `directMultiRhsTime_eq_iterMultiRhsTime_iff`,
  `directMultiRhsTime_lt_iterMultiRhsTime_iff`, `iterMultiRhsTime_lt_directMultiRhsTime_iff`,
  `multiRhsBreakEvenTime_pos`, `affineMultiRhsTime_lt_of_dom`,
  `iterMultiRhsTime_lt_directMultiRhsTime_of_dom`, `multiRhsBreakEvenTime_strictAnti_isSolve`.
- **Operation-Count Crossover and Preconditioning Shift**:
  `directOpCost`, `iterExactOpCost`, `iterMaxOpCost`, `opCostBreakEven`, `precondIterOpCost`,
  `precondOpCostBreakEven`, `iterExactOpCost_le_iterMaxOpCost`, `directOpCost_lt_iterMaxOpCost_iff`,
  `iterMaxOpCost_le_directOpCost_iff`, `iterMaxOpCost_lt_directOpCost_of_kMax_le_one`,
  `opCostBreakEven_strictAnti_kMax`, `directOpCost_lt_precondIterOpCost_iff`,
  `directOpCost_eq_precondIterOpCost_iff`, `precondOpCostBreakEven_eq_sub`,
  `precondOpCostBreakEven_linear_phi`, `precondOpCostBreakEven_ne_literal_shift`,
  `precondOpCostBreakEven_literal_shift_counterexample`,
  `precondOpCostBreakEven_eq_multiRhsBreakEvenTime`.

## Source correspondence

- Section 2.3 (`HPC-PDE-PAPER.tex:154-163`), Section 3.1 (`HPC-PDE-PAPER.tex:214-218` and
  Table 3, `HPC-PDE-PAPER.tex:220-240`), and Section 3.2 (`HPC-PDE-PAPER.tex:251` and Table 4,
  `HPC-PDE-PAPER.tex:253-274`): `parallelSpeedup`, `relativeParallelEfficiency`,
  `parallelEfficiency`, `flopsRate`, `flopsEfficiency`, `relativeFlopsEfficiency`,
  `flopsEfficiency_eq_parallelEfficiency`,
  `relativeFlopsEfficiency_two_eq_relativeParallelEfficiency`,
  `parallelEfficiency_eq_iter_ratio_mul_flopsEfficiency`,
  `parallelEfficiency_lt_flopsEfficiency_of_iter_lt`, `superluModelTime`, `superluSeqFraction`,
  `superluSeqFraction_strictMono_pos`, `tendsto_superluSeqFraction_atTop_one`,
  `parallelSpeedup_superluModelTime_lt`.
- Section 2.3 (Eqs. (1)–(2), `HPC-PDE-PAPER.tex:164-178`) and Section 4.2
  (`HPC-PDE-PAPER.tex:344-362`): `relSolutionError`, `relResidual`, `relResidual_rightPrecond`,
  `relResidual_rightPrecond_blockJacobi`, `relSolutionError_sandwich_l2CondNumber`,
  `relSolutionError_le_l2CondNumber_mul_of_relResidual_le`,
  `coupledMultiscale_rightPrecond_error_bound_lt`,
  `exists_coupledMultiscaleMatrix_relSolutionError_eq_cond_mul`.
- Section 4.3 (`HPC-PDE-PAPER.tex:384-446`, Eq. (3), and Table 8, `HPC-PDE-PAPER.tex:421-444`):
  `mul_eq_iff_forall_col_mulVec`, `luBlockSolve`, `colPermBlockSolve`,
  `IsLUFactorization.mul_eq_iff_eq_luBlockSolve`, `IsLUFactorization.colPermBlockSolve_eq_iff`,
  `directMultiRhsTime`, `iterMultiRhsTime`, `multiRhsBreakEvenTime`,
  `directMultiRhsTime_eq_iterMultiRhsTime_iff`, `directMultiRhsTime_lt_iterMultiRhsTime_iff`,
  `iterMultiRhsTime_lt_directMultiRhsTime_iff`, `affineMultiRhsTime_lt_of_dom`,
  `multiRhsBreakEvenTime_strictAnti_isSolve`.
- Section 5 (`HPC-PDE-PAPER.tex:500-506`): `directOpCost`, `iterExactOpCost`, `iterMaxOpCost`,
  `opCostBreakEven`, `precondIterOpCost`, `precondOpCostBreakEven`,
  `iterExactOpCost_le_iterMaxOpCost`, `directOpCost_lt_iterMaxOpCost_iff`,
  `iterMaxOpCost_le_directOpCost_iff`, `iterMaxOpCost_lt_directOpCost_of_kMax_le_one`,
  `opCostBreakEven_strictAnti_kMax`, `directOpCost_lt_precondIterOpCost_iff`,
  `directOpCost_eq_precondIterOpCost_iff`, `precondOpCostBreakEven_eq_sub`,
  `precondOpCostBreakEven_linear_phi`, `precondOpCostBreakEven_ne_literal_shift`,
  `precondOpCostBreakEven_literal_shift_counterexample`.

## Formalization Notes

Section 5 (`HPC-PDE-PAPER.tex:505`) states that preconditioning of cost $\varphi(n)$ affects
$t_0 = m / (n (k_{\max} - 1))$ by $\varphi(n) / (k_{\max} - 1)$ (omitting $n$ in the denominator).
Equating `directOpCost m n t = m + t * n` with `precondIterOpCost phi n kMax t = phi + kMax * t * n`
yields `precondOpCostBreakEven m phi n kMax = opCostBreakEven m n kMax - phi / (n * (kMax - 1))`
(`precondOpCostBreakEven_eq_sub`), which specializes to `-c / (kMax - 1)` when `phi = c * n`
(`precondOpCostBreakEven_linear_phi`). The discrepancy with the unnormalized expression
`opCostBreakEven m n kMax - phi / (kMax - 1)` is recorded in
`precondOpCostBreakEven_ne_literal_shift` and `precondOpCostBreakEven_literal_shift_counterexample`.
-/

public section

namespace Papers.arxiv_2201_05413

open Matrix

/-! ### 1. Parallel Performance Metrics, Iteration Inflation, and SuperLU Bottleneck -/

section ParallelMetrics

/-- Parallel speedup $S(t_{\mathrm{base}}, t_{\mathrm{par}}) = t_{\mathrm{base}} / t_{\mathrm{par}}$
comparing baseline execution time `tBase` against parallel execution time `tPar`. -/
noncomputable def parallelSpeedup (tBase tPar : ℝ) : ℝ := tBase / tPar

theorem parallelSpeedup_def (tBase tPar : ℝ) : parallelSpeedup tBase tPar = tBase / tPar := by rfl

@[simp, grind =] theorem parallelSpeedup_zero_left (tPar : ℝ) : parallelSpeedup 0 tPar = 0 := by
  simp [parallelSpeedup_def]

@[simp, grind =] theorem parallelSpeedup_zero_right (tBase : ℝ) : parallelSpeedup tBase 0 = 0 := by
  simp [parallelSpeedup_def]

@[simp, grind =] theorem parallelSpeedup_one_right (tBase : ℝ) :
    parallelSpeedup tBase 1 = tBase := by simp [parallelSpeedup_def]

/-- Speedup against an identical nonzero execution time equals `1`. -/
theorem parallelSpeedup_self {t : ℝ} (ht : t ≠ 0) : parallelSpeedup t t = 1 := div_self ht

/-- Parallel speedup is strictly positive for positive baseline and parallel execution times. -/
theorem parallelSpeedup_pos {tBase tPar : ℝ} (htBase : 0 < tBase) (htPar : 0 < tPar) :
    0 < parallelSpeedup tBase tPar := div_pos htBase htPar

/-- Relative parallel efficiency normalized against `pBase` baseline processes:
$\mathrm{eff}_{p_{\mathrm{base}}}(p) =
S(t_{\mathrm{base}}, t_{\mathrm{par}}) / (p / p_{\mathrm{base}})$. -/
noncomputable def relativeParallelEfficiency (pBase p : ℕ) (tBase tPar : ℝ) : ℝ :=
  parallelSpeedup tBase tPar / ((p : ℝ) / (pBase : ℝ))

theorem relativeParallelEfficiency_def (pBase p : ℕ) (tBase tPar : ℝ) :
    relativeParallelEfficiency pBase p tBase tPar =
      parallelSpeedup tBase tPar / ((p : ℝ) / (pBase : ℝ)) := by rfl

@[simp, grind =] theorem relativeParallelEfficiency_zero_procs (pBase : ℕ) (tBase tPar : ℝ) :
    relativeParallelEfficiency pBase 0 tBase tPar = 0 := by
  simp [relativeParallelEfficiency_def]

@[simp, grind =] theorem relativeParallelEfficiency_zero_base (p : ℕ) (tBase tPar : ℝ) :
    relativeParallelEfficiency 0 p tBase tPar = 0 := by
  simp [relativeParallelEfficiency_def]

/-- Parallel efficiency on `p` processes relative to single-process execution time `tOne`:
$\mathrm{efficiency}(p) = \mathrm{speedup}(p) / p$. -/
noncomputable def parallelEfficiency (p : ℕ) (tOne tPar : ℝ) : ℝ :=
  parallelSpeedup tOne tPar / (p : ℝ)

theorem parallelEfficiency_def (p : ℕ) (tOne tPar : ℝ) :
    parallelEfficiency p tOne tPar = parallelSpeedup tOne tPar / (p : ℝ) := by rfl

@[simp, grind =] theorem parallelEfficiency_zero_procs (tOne tPar : ℝ) :
    parallelEfficiency 0 tOne tPar = 0 := by simp [parallelEfficiency_def]

@[simp, grind =] theorem parallelEfficiency_one_proc (tOne tPar : ℝ) :
    parallelEfficiency 1 tOne tPar = parallelSpeedup tOne tPar := by
  simp [parallelEfficiency_def]

@[simp, grind =] theorem relativeParallelEfficiency_one_base (p : ℕ) (tOne tPar : ℝ) :
    relativeParallelEfficiency 1 p tOne tPar = parallelEfficiency p tOne tPar := by
  simp [relativeParallelEfficiency_def, parallelEfficiency_def]

/-- Parallel efficiency is strictly positive for positive process count and execution times. -/
theorem parallelEfficiency_pos {p : ℕ} (hp : 0 < p) {tOne tPar : ℝ} (htOne : 0 < tOne)
    (htPar : 0 < tPar) : 0 < parallelEfficiency p tOne tPar :=
  div_pos (parallelSpeedup_pos htOne htPar) (Nat.cast_pos.mpr hp)

/-- Relative parallel efficiency is strictly positive for positive process counts and times. -/
theorem relativeParallelEfficiency_pos {pBase p : ℕ} (hpBase : 0 < pBase) (hp : 0 < p)
    {tBase tPar : ℝ} (htBase : 0 < tBase) (htPar : 0 < tPar) :
    0 < relativeParallelEfficiency pBase p tBase tPar :=
  div_pos (parallelSpeedup_pos htBase htPar)
    (div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hpBase))

/-- Floating-point operation rate $F = W / T$ (total floating-point work divided by time). -/
noncomputable def flopsRate (work time : ℝ) : ℝ := work / time

theorem flopsRate_def (work time : ℝ) : flopsRate work time = work / time := by rfl

@[simp, grind =] theorem flopsRate_zero_work (time : ℝ) : flopsRate 0 time = 0 := by
  simp [flopsRate_def]

@[simp, grind =] theorem flopsRate_zero_time (work : ℝ) : flopsRate work 0 = 0 := by
  simp [flopsRate_def]

@[simp, grind =] theorem flopsRate_one_time (work : ℝ) : flopsRate work 1 = work := by
  simp [flopsRate_def]

/-- FLOPS efficiency $\mathrm{FLOPS\_eff}(p) = (F(p) / F(1)) / p$. -/
noncomputable def flopsEfficiency (p : ℕ) (fOne fPar : ℝ) : ℝ := (fPar / fOne) / (p : ℝ)

theorem flopsEfficiency_def (p : ℕ) (fOne fPar : ℝ) :
    flopsEfficiency p fOne fPar = (fPar / fOne) / (p : ℝ) := by rfl

@[simp, grind =] theorem flopsEfficiency_zero_procs (fOne fPar : ℝ) :
    flopsEfficiency 0 fOne fPar = 0 := by simp [flopsEfficiency_def]

@[simp, grind =] theorem flopsEfficiency_zero_right (p : ℕ) (fOne : ℝ) :
    flopsEfficiency p fOne 0 = 0 := by simp [flopsEfficiency_def]

@[simp, grind =] theorem flopsEfficiency_one_proc (fOne fPar : ℝ) :
    flopsEfficiency 1 fOne fPar = fPar / fOne := by simp [flopsEfficiency_def]

/-- Relative FLOPS efficiency normalized against `pBase` baseline processes:
$(F(p) / F(p_{\mathrm{base}})) / (p / p_{\mathrm{base}})$. -/
noncomputable def relativeFlopsEfficiency (pBase p : ℕ) (fBase fPar : ℝ) : ℝ :=
  (fPar / fBase) / ((p : ℝ) / (pBase : ℝ))

theorem relativeFlopsEfficiency_def (pBase p : ℕ) (fBase fPar : ℝ) :
    relativeFlopsEfficiency pBase p fBase fPar =
      (fPar / fBase) / ((p : ℝ) / (pBase : ℝ)) := by rfl

@[simp, grind =] theorem relativeFlopsEfficiency_one_base (p : ℕ) (fOne fPar : ℝ) :
    relativeFlopsEfficiency 1 p fOne fPar = flopsEfficiency p fOne fPar := by
  simp [relativeFlopsEfficiency_def, flopsEfficiency_def]

/-- For fixed nonzero floating-point work `work`, the FLOPS ratio equals `parallelSpeedup`. -/
theorem flopsRate_ratio_eq_parallelSpeedup (tBase tPar : ℝ) {work : ℝ} (hwork : work ≠ 0) :
    flopsRate work tPar / flopsRate work tBase = parallelSpeedup tBase tPar := by
  rw [flopsRate_def, flopsRate_def, parallelSpeedup_def, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv, inv_inv]
  calc work * tPar⁻¹ * (work⁻¹ * tBase)
      = (work * work⁻¹) * (tBase * tPar⁻¹) := by ring
    _ = tBase * tPar⁻¹ := by rw [mul_inv_cancel₀ hwork, one_mul]

/-- Fixed-work law: when total floating-point work `work ≠ 0` is independent of the process count
`p`, `flopsEfficiency` coincides with `parallelEfficiency`. -/
theorem flopsEfficiency_eq_parallelEfficiency (p : ℕ) (tOne tPar : ℝ) {work : ℝ}
    (hwork : work ≠ 0) :
    flopsEfficiency p (flopsRate work tOne) (flopsRate work tPar) =
      parallelEfficiency p tOne tPar := by
  rw [flopsEfficiency_def, parallelEfficiency_def,
    flopsRate_ratio_eq_parallelSpeedup tOne tPar hwork]

/-- Base-`pBase` fixed-work law: when total floating-point work `work ≠ 0` is invariant across
process counts, `relativeFlopsEfficiency` coincides with `relativeParallelEfficiency`. -/
theorem relativeFlopsEfficiency_eq_relativeParallelEfficiency (pBase p : ℕ) (tBase tPar : ℝ)
    {work : ℝ} (hwork : work ≠ 0) :
    relativeFlopsEfficiency pBase p (flopsRate work tBase) (flopsRate work tPar) =
      relativeParallelEfficiency pBase p tBase tPar := by
  rw [relativeFlopsEfficiency_def, relativeParallelEfficiency_def,
    flopsRate_ratio_eq_parallelSpeedup tBase tPar hwork]

/-- Two-process baseline specialization (`pBase = 2`) for direct-solver factorization efficiency
when single-process factorization exceeds per-node memory limits. -/
theorem relativeFlopsEfficiency_two_eq_relativeParallelEfficiency (p : ℕ) (tTwo tPar : ℝ)
    {work : ℝ} (hwork : work ≠ 0) :
    relativeFlopsEfficiency 2 p (flopsRate work tTwo) (flopsRate work tPar) =
      relativeParallelEfficiency 2 p tTwo tPar :=
  relativeFlopsEfficiency_eq_relativeParallelEfficiency 2 p tTwo tPar hwork

/-- Variable-iteration coupling law for iterative Krylov solvers: when total work is
`iterCount * workPerIter` with nonzero iteration counts and nonzero per-iteration work, time-based
`parallelEfficiency` equals `(iterOne / iterPar)` times `flopsEfficiency`. -/
theorem parallelEfficiency_eq_iter_ratio_mul_flopsEfficiency (p : ℕ) (tOne tPar : ℝ)
    {iterOne iterPar workPerIter : ℝ} (hIterOne : iterOne ≠ 0) (hIterPar : iterPar ≠ 0)
    (hWork : workPerIter ≠ 0) :
    parallelEfficiency p tOne tPar =
      (iterOne / iterPar) *
        flopsEfficiency p (flopsRate (iterOne * workPerIter) tOne)
          (flopsRate (iterPar * workPerIter) tPar) := by
  rw [parallelEfficiency_def, parallelSpeedup_def, flopsEfficiency_def, flopsRate_def,
    flopsRate_def]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  calc tOne * tPar⁻¹ * (p : ℝ)⁻¹
      = (iterOne * iterOne⁻¹) * (iterPar * iterPar⁻¹) * (workPerIter * workPerIter⁻¹) *
          (tOne * tPar⁻¹ * (p : ℝ)⁻¹) := by
        rw [mul_inv_cancel₀ hIterOne, mul_inv_cancel₀ hIterPar, mul_inv_cancel₀ hWork]
        ring
    _ = iterOne * iterPar⁻¹ *
          (iterPar * workPerIter * tPar⁻¹ * ((iterOne⁻¹ * workPerIter⁻¹) * tOne) *
            (p : ℝ)⁻¹) := by ring

/-- When parallel execution requires at least as many Krylov iterations as single-process execution
(`iterOne ≤ iterPar`), time-based `parallelEfficiency` never exceeds `flopsEfficiency`. -/
theorem parallelEfficiency_le_flopsEfficiency_of_iter_le (p : ℕ) {tOne tPar : ℝ}
    (htOne : 0 ≤ tOne) (htPar : 0 ≤ tPar) {iterOne iterPar workPerIter : ℝ}
    (hIterOne : 0 < iterOne) (hWork : 0 < workPerIter) (hle : iterOne ≤ iterPar) :
    parallelEfficiency p tOne tPar ≤
      flopsEfficiency p (flopsRate (iterOne * workPerIter) tOne)
        (flopsRate (iterPar * workPerIter) tPar) := by
  have hIterPar : 0 < iterPar := hIterOne.trans_le hle
  rw [parallelEfficiency_eq_iter_ratio_mul_flopsEfficiency p tOne tPar hIterOne.ne' hIterPar.ne'
    hWork.ne']
  have hfe_nonneg : 0 ≤ flopsEfficiency p (flopsRate (iterOne * workPerIter) tOne)
      (flopsRate (iterPar * workPerIter) tPar) := by
    rw [flopsEfficiency_def, flopsRate_def, flopsRate_def]
    positivity
  have hratio_le : iterOne / iterPar ≤ 1 := (div_le_one hIterPar).mpr hle
  exact (mul_le_mul_of_nonneg_right hratio_le hfe_nonneg).trans_eq (one_mul _)

/-- Strict efficiency degradation under parallel iteration growth: whenever `iterOne < iterPar`
with positive process count, execution times, and per-iteration work, time-based
`parallelEfficiency` is strictly smaller than `flopsEfficiency`. -/
theorem parallelEfficiency_lt_flopsEfficiency_of_iter_lt {p : ℕ} (hp : 0 < p) {tOne tPar : ℝ}
    (htOne : 0 < tOne) (htPar : 0 < tPar) {iterOne iterPar workPerIter : ℝ}
    (hIterOne : 0 < iterOne) (hWork : 0 < workPerIter) (hlt : iterOne < iterPar) :
    parallelEfficiency p tOne tPar <
      flopsEfficiency p (flopsRate (iterOne * workPerIter) tOne)
        (flopsRate (iterPar * workPerIter) tPar) := by
  have hIterPar : 0 < iterPar := hIterOne.trans hlt
  rw [parallelEfficiency_eq_iter_ratio_mul_flopsEfficiency p tOne tPar hIterOne.ne' hIterPar.ne'
    hWork.ne']
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hfe_pos : 0 < flopsEfficiency p (flopsRate (iterOne * workPerIter) tOne)
      (flopsRate (iterPar * workPerIter) tPar) := by
    rw [flopsEfficiency_def, flopsRate_def, flopsRate_def]
    positivity
  have hratio_lt : iterOne / iterPar < 1 := (div_lt_one hIterPar).mpr hlt
  exact (mul_lt_mul_of_pos_right hratio_lt hfe_pos).trans_eq (one_mul _)

/-- Amdahl execution-time model $T(p) = t_{\mathrm{seq}} + t_{\mathrm{par}} / p$ decomposing the
5-step distributed SuperLU pipeline into unscalable sequential column permutation and symbolic
factorization (`tSeq`) plus scalable numerical factorization and triangular solve (`tPar / p`). -/
noncomputable def superluModelTime (tSeq tPar : ℝ) (p : ℕ) : ℝ := tSeq + tPar / (p : ℝ)

theorem superluModelTime_def (tSeq tPar : ℝ) (p : ℕ) :
    superluModelTime tSeq tPar p = tSeq + tPar / (p : ℝ) := by rfl

@[simp, grind =] theorem superluModelTime_zero_procs (tSeq tPar : ℝ) :
    superluModelTime tSeq tPar 0 = tSeq := by simp [superluModelTime_def]

@[simp, grind =] theorem superluModelTime_one_proc (tSeq tPar : ℝ) :
    superluModelTime tSeq tPar 1 = tSeq + tPar := by simp [superluModelTime_def]

/-- Fraction $t_{\mathrm{seq}} / T(p)$ of global SuperLU execution time consumed by the sequential
column-permutation and symbolic-factorization stages on `p` processes. -/
noncomputable def superluSeqFraction (tSeq tPar : ℝ) (p : ℕ) : ℝ :=
  tSeq / superluModelTime tSeq tPar p

theorem superluSeqFraction_def (tSeq tPar : ℝ) (p : ℕ) :
    superluSeqFraction tSeq tPar p = tSeq / superluModelTime tSeq tPar p := by rfl

@[simp, grind =] theorem superluSeqFraction_zero_seq (tPar : ℝ) (p : ℕ) :
    superluSeqFraction 0 tPar p = 0 := by simp [superluSeqFraction_def]

@[simp, grind =] theorem superluSeqFraction_one_proc (tSeq tPar : ℝ) :
    superluSeqFraction tSeq tPar 1 = tSeq / (tSeq + tPar) := by
  simp [superluSeqFraction_def]

/-- Strict monotonicity of the sequential bottleneck share: for `0 < tSeq`, `0 < tPar`, and
`0 < p₁ < p₂`, increasing the process count strictly increases `superluSeqFraction`. -/
theorem superluSeqFraction_strictMono_pos {tSeq tPar : ℝ} (htSeq : 0 < tSeq) (htPar : 0 < tPar)
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hlt : p₁ < p₂) :
    superluSeqFraction tSeq tPar p₁ < superluSeqFraction tSeq tPar p₂ := by
  have hp₂ : 0 < p₂ := hp₁.trans hlt
  have hdiv_lt : tPar / (p₂ : ℝ) < tPar / (p₁ : ℝ) :=
    div_lt_div_of_pos_left htPar (Nat.cast_pos.mpr hp₁) (Nat.cast_lt.mpr hlt)
  have htime2_pos : 0 < superluModelTime tSeq tPar p₂ :=
    add_pos htSeq (div_pos htPar (Nat.cast_pos.mpr hp₂))
  have htime_lt : superluModelTime tSeq tPar p₂ < superluModelTime tSeq tPar p₁ := by
    rw [superluModelTime_def, superluModelTime_def]; linarith
  exact div_lt_div_of_pos_left htSeq htime2_pos htime_lt

/-- Asymptotic dominance of the sequential SuperLU stages: for any nonzero sequential overhead
`tSeq ≠ 0`, `superluSeqFraction tSeq tPar p` converges to `1` as `p → ∞`. -/
theorem tendsto_superluSeqFraction_atTop_one {tSeq : ℝ} (htSeq : tSeq ≠ 0) (tPar : ℝ) :
    Filter.Tendsto (fun p : ℕ ↦ superluSeqFraction tSeq tPar p) Filter.atTop (nhds 1) := by
  have hdiv0 : Filter.Tendsto (fun p : ℕ ↦ tPar / (p : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun p : ℕ ↦ superluModelTime tSeq tPar p) Filter.atTop
      (nhds tSeq) := by
    simpa [superluModelTime_def] using tendsto_const_nhds.add hdiv0
  have hq := (tendsto_const_nhds (x := tSeq)).div hden htSeq
  rwa [div_self htSeq] at hq

/-- Amdahl speedup ceiling for the 5-step SuperLU model: for `0 < tSeq`, `0 < tPar`, and every
positive process count `0 < p`, the speedup over `1` process is strictly bounded above by
`1 + tPar / tSeq`. -/
theorem parallelSpeedup_superluModelTime_lt {tSeq tPar : ℝ} (htSeq : 0 < tSeq) (htPar : 0 < tPar)
    {p : ℕ} (hp : 0 < p) :
    parallelSpeedup (superluModelTime tSeq tPar 1) (superluModelTime tSeq tPar p) <
      1 + tPar / tSeq := by
  have hpar_pos : 0 < tPar / (p : ℝ) := div_pos htPar (Nat.cast_pos.mpr hp)
  have hlt_time : tSeq < superluModelTime tSeq tPar p := by
    rw [superluModelTime_def]; linarith
  calc parallelSpeedup (superluModelTime tSeq tPar 1) (superluModelTime tSeq tPar p)
      = (tSeq + tPar) / superluModelTime tSeq tPar p := by
        rw [parallelSpeedup_def, superluModelTime_one_proc]
    _ < (tSeq + tPar) / tSeq := div_lt_div_of_pos_left (by linarith) htSeq hlt_time
    _ = 1 + tPar / tSeq := by rw [add_div, div_self htSeq.ne']

/-- Asymptotic tightness of the SuperLU Amdahl speedup ceiling: for `tSeq ≠ 0`, the speedup on `p`
processes converges to `1 + tPar / tSeq` as `p → ∞`. -/
theorem tendsto_parallelSpeedup_superluModelTime_atTop {tSeq : ℝ} (htSeq : tSeq ≠ 0) (tPar : ℝ) :
    Filter.Tendsto
      (fun p : ℕ ↦ parallelSpeedup (superluModelTime tSeq tPar 1) (superluModelTime tSeq tPar p))
      Filter.atTop (nhds (1 + tPar / tSeq)) := by
  have hdiv0 : Filter.Tendsto (fun p : ℕ ↦ tPar / (p : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun p : ℕ ↦ superluModelTime tSeq tPar p) Filter.atTop
      (nhds tSeq) := by
    simpa [superluModelTime_def] using tendsto_const_nhds.add hdiv0
  have hq := (tendsto_const_nhds (x := tSeq + tPar)).div hden htSeq
  rw [add_div, div_self htSeq] at hq
  refine hq.congr fun p ↦ ?_
  rw [Pi.div_apply, parallelSpeedup_def, superluModelTime_one_proc]

end ParallelMetrics

/-! ### 2. Approximation Error, Relative Residual Stopping Criterion, and Conditioning -/

section ErrorAndResidual

/-- Relative Euclidean approximation error
$x_{\mathrm{err}} = \|\mathbf{x}_{\mathrm{truth}} - \mathbf{x}_{\mathrm{comp}}\|_2 /
\|\mathbf{x}_{\mathrm{truth}}\|_2$ between exact and computed discrete PDE solutions. -/
noncomputable def relSolutionError {I : Type*} [Fintype I]
    (xTruth xComp : EuclideanSpace ℝ I) : ℝ :=
  ‖xTruth - xComp‖ / ‖xTruth‖

theorem relSolutionError_def {I : Type*} [Fintype I] (xTruth xComp : EuclideanSpace ℝ I) :
    relSolutionError xTruth xComp = ‖xTruth - xComp‖ / ‖xTruth‖ := by rfl

@[simp, grind =] theorem relSolutionError_self {I : Type*} [Fintype I]
    (x : EuclideanSpace ℝ I) : relSolutionError x x = 0 := by simp [relSolutionError_def]

@[simp, grind =] theorem relSolutionError_zero_left {I : Type*} [Fintype I]
    (xComp : EuclideanSpace ℝ I) : relSolutionError 0 xComp = 0 := by simp [relSolutionError_def]

/-- `relSolutionError` is unconditionally nonnegative. -/
theorem relSolutionError_nonneg {I : Type*} [Fintype I] (xTruth xComp : EuclideanSpace ℝ I) :
    0 ≤ relSolutionError xTruth xComp := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero ground-truth solution `xTruth ≠ 0`, `relSolutionError xTruth xComp = 0` holds
if and only if `xComp = xTruth`. -/
theorem relSolutionError_eq_zero_iff {I : Type*} [Fintype I] {xTruth xComp : EuclideanSpace ℝ I}
    (hx : xTruth ≠ 0) : relSolutionError xTruth xComp = 0 ↔ xComp = xTruth := by
  rw [relSolutionError_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ h.resolve_right (norm_ne_zero_iff.mpr hx), Or.inl⟩

/-- Relative Euclidean residual $\|\mathbf{A}\mathbf{x} - \mathbf{b}\|_2 / \|\mathbf{b}\|_2$ used
in the iterative solver stopping criterion $\mathrm{relResidual}(A, b, x) \le \epsilon$. -/
noncomputable def relResidual {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (b x : EuclideanSpace ℝ I) : ℝ :=
  ‖A.toEuclideanLin x - b‖ / ‖b‖

theorem relResidual_def {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (b x : EuclideanSpace ℝ I) : relResidual A b x = ‖A.toEuclideanLin x - b‖ / ‖b‖ := by rfl

/-- Bridge expressing `relResidual` via `Matrix.linearResidual`. -/
theorem relResidual_eq_norm_linearResidual_div {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b x : EuclideanSpace ℝ I) :
    relResidual A b x = ‖A.linearResidual b x‖ / ‖b‖ := by
  rw [relResidual_def, Matrix.linearResidual_def, norm_sub_rev]

@[simp, grind =] theorem relResidual_self {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    relResidual A (A.toEuclideanLin x) x = 0 := by simp [relResidual_def]

@[simp, grind =] theorem relResidual_zero_rhs {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    relResidual A 0 x = 0 := by simp [relResidual_def]

/-- `relResidual` is unconditionally nonnegative. -/
theorem relResidual_nonneg {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (b x : EuclideanSpace ℝ I) : 0 ≤ relResidual A b x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero right-hand side `b ≠ 0`, `relResidual A b x = 0` holds if and only if
`A.toEuclideanLin x = b`. -/
@[simp, grind =] theorem relResidual_eq_zero_iff {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {b x : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    relResidual A b x = 0 ↔ A.toEuclideanLin x = b := by
  rw [relResidual_eq_norm_linearResidual_div, div_eq_zero_iff, norm_eq_zero,
    Matrix.linearResidual_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (norm_ne_zero_iff.mpr hb), Or.inl⟩

/-- Exact invariance of the relative residual stopping metric under right preconditioning
$(A M^{-1}) y = b$ with recovered iterate $x = M^{-1} y$. -/
theorem relResidual_rightPrecond {I : Type*} [Fintype I] [DecidableEq I]
    (A M : Matrix I I ℝ) (b y : EuclideanSpace ℝ I) :
    relResidual (A * M⁻¹) b y = relResidual A b (M⁻¹.toEuclideanLin y) := by
  rw [relResidual_eq_norm_linearResidual_div, relResidual_eq_norm_linearResidual_div,
    Matrix.norm_linearResidual_rightPrecond]

/-- Specialization of right-preconditioned relative residual invariance to the Block-Jacobi
preconditioner `blockJacobiPrecond p A`. -/
theorem relResidual_rightPrecond_blockJacobi {I β : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq β] (p : I → β) (A : Matrix I I ℝ) (b y : EuclideanSpace ℝ I) :
    relResidual (A * (blockJacobiPrecond p A)⁻¹) b y =
      relResidual A b ((blockJacobiPrecond p A)⁻¹.toEuclideanLin y) :=
  relResidual_rightPrecond A (blockJacobiPrecond p A) b y

section ConditioningSandwich
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Two-sided conditioning sandwich linking `relSolutionError` and `relResidual` via the spectral
condition number `Matrix.l2CondNumber A` whenever `A` is invertible and `A xTruth = b ≠ 0`. -/
theorem relSolutionError_sandwich_l2CondNumber {A : Matrix I I ℝ} (hA : IsUnit A)
    {b xTruth : EuclideanSpace ℝ I} (hxTruth : A.toEuclideanLin xTruth = b) (hb : b ≠ 0)
    (xComp : EuclideanSpace ℝ I) :
    (Matrix.l2CondNumber A)⁻¹ * relResidual A b xComp ≤ relSolutionError xTruth xComp ∧
      relSolutionError xTruth xComp ≤ Matrix.l2CondNumber A * relResidual A b xComp := by
  rw [relSolutionError_def, relResidual_def, norm_sub_rev (A.toEuclideanLin xComp) b]
  exact A.div_norm_sub_sandwich_l2CondNumber hA hxTruth hb xComp

/-- Iterative stopping-criterion accuracy bound: if `relResidual A b xComp ≤ ε` for nonsingular
`A` and `A xTruth = b ≠ 0`, then `relSolutionError xTruth xComp ≤ Matrix.l2CondNumber A * ε`. -/
theorem relSolutionError_le_l2CondNumber_mul_of_relResidual_le {A : Matrix I I ℝ} (hA : IsUnit A)
    {b xTruth xComp : EuclideanSpace ℝ I} (hxTruth : A.toEuclideanLin xTruth = b) (hb : b ≠ 0)
    {ε : ℝ} (hStop : relResidual A b xComp ≤ ε) :
    relSolutionError xTruth xComp ≤ Matrix.l2CondNumber A * ε :=
  (relSolutionError_sandwich_l2CondNumber hA hxTruth hb xComp).2.trans
    (mul_le_mul_of_nonneg_left hStop A.l2CondNumber_nonneg)

/-- Threshold monotonicity across stopping tolerances `ε₁ ≤ ε₂`: any iterate satisfying the
tighter stopping threshold `relResidual A b xComp ≤ ε₁` also satisfies `relResidual A b xComp ≤ ε₂`,
with tighter error bound `Matrix.l2CondNumber A * ε₁ ≤ Matrix.l2CondNumber A * ε₂`. -/
theorem relSolutionError_le_l2CondNumber_mul_of_le {A : Matrix I I ℝ} (hA : IsUnit A)
    {b xTruth xComp : EuclideanSpace ℝ I} (hxTruth : A.toEuclideanLin xTruth = b) (hb : b ≠ 0)
    {ε₁ ε₂ : ℝ} (hStop : relResidual A b xComp ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    relResidual A b xComp ≤ ε₂ ∧
      relSolutionError xTruth xComp ≤ Matrix.l2CondNumber A * ε₁ ∧
      Matrix.l2CondNumber A * ε₁ ≤ Matrix.l2CondNumber A * ε₂ :=
  ⟨hStop.trans hε, relSolutionError_le_l2CondNumber_mul_of_relResidual_le hA hxTruth hb hStop,
    mul_le_mul_of_nonneg_left hε A.l2CondNumber_nonneg⟩

/-- Right-preconditioned transformed-iterate error bound: for nonsingular `A` and `M`, if
`A xTruth = b ≠ 0` and the recovered iterate `M⁻¹ y` satisfies `relResidual A b (M⁻¹ y) ≤ ε`,
then the transformed error `relSolutionError (M xTruth) y` is bounded by
`Matrix.l2CondNumber (A * M⁻¹) * ε`. -/
theorem rightPrecond_transformed_relSolutionError_le {A M : Matrix I I ℝ} (hA : IsUnit A)
    (hM : IsUnit M) {b xTruth y : EuclideanSpace ℝ I} (hxTruth : A.toEuclideanLin xTruth = b)
    (hb : b ≠ 0) {ε : ℝ} (hStop : relResidual A b (M⁻¹.toEuclideanLin y) ≤ ε) :
    relSolutionError (M.toEuclideanLin xTruth) y ≤ Matrix.l2CondNumber (A * M⁻¹) * ε := by
  have hAM_unit : IsUnit (A * M⁻¹) := hA.mul (Matrix.isUnit_nonsing_inv_iff.mpr hM)
  have hyTruth : (A * M⁻¹).toEuclideanLin (M.toEuclideanLin xTruth) = b :=
    (Matrix.rightPrecond_toEuclideanLin_mul_eq_iff hM b xTruth).mpr hxTruth
  have hStop_pc : relResidual (A * M⁻¹) b y ≤ ε := by
    rwa [relResidual_rightPrecond]
  exact relSolutionError_le_l2CondNumber_mul_of_relResidual_le hAM_unit hyTruth hb hStop_pc

end ConditioningSandwich

section CoupledMultiscaleSharpness
open scoped Matrix.Norms.L2Operator

/-- Exact spectral condition number of `coupledMultiscaleMatrix`: `κ₂(A) = 19`. -/
theorem l2CondNumber_coupledMultiscaleMatrix :
    Matrix.l2CondNumber coupledMultiscaleMatrix = 19 := by
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if ((i.val / 2) * (j.val / 2) + (i.val % 2) * (j.val % 2)) % 2 = 0 then (1 / 2 : ℝ)
    else -(1 / 2 : ℝ)
  have hH_symm : H.IsSymm := by
    ext i j; simp only [transpose_apply, H, Matrix.of_apply]
    rw [show (j.val / 2) * (i.val / 2) + (j.val % 2) * (i.val % 2) =
        (i.val / 2) * (j.val / 2) + (i.val % 2) * (j.val % 2) by ring]
  have hH_orth : H * H = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [H] <;> norm_num
  have hH_unit : H ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change H * Hᴴ = 1; rw [(Matrix.isHermitian_iff_isSymm.mpr hH_symm).eq, hH_orth]
  let d : Fin 4 → ℝ := ![1, 17, 3, 19]
  have hA_diag : coupledMultiscaleMatrix = H * Matrix.diagonal d * H := by
    have hmul : H * Matrix.diagonal d = coupledMultiscaleMatrix * H := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [H, d, coupledMultiscaleMatrix_apply] <;> norm_num
    calc coupledMultiscaleMatrix
        = (coupledMultiscaleMatrix * H) * H := by rw [Matrix.mul_assoc, hH_orth, Matrix.mul_one]
      _ = H * Matrix.diagonal d * H := by rw [hmul]
  have hd_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal ![1, 17⁻¹, 3⁻¹, 19⁻¹] :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 4 ↦ d i * (![1, 17⁻¹, 3⁻¹, 19⁻¹] i)) = 1 := by
        funext i; fin_cases i <;> norm_num [d]
      rw [h1]; rfl
  have hnorm_d : ‖Matrix.diagonal d‖ = 19 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [d]
    · simpa [d] using norm_le_pi_norm d 3
  have hnorm_dinv : ‖(Matrix.diagonal d)⁻¹‖ = 1 := by
    rw [hd_inv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![1, (17 : ℝ)⁻¹, 3⁻¹, 19⁻¹]) 0
  rw [hA_diag, Matrix.l2CondNumber_unitary_mul_mul _ hH_unit hH_unit, Matrix.l2CondNumber_def,
    hnorm_d, hnorm_dinv, mul_one]

/-- Block-Jacobi right preconditioning strictly tightens the worst-case relative error bound
`κ₂(A_pc) * ε < κ₂(A) * ε` on `coupledMultiscaleMatrix` for every positive tolerance `0 < ε`. -/
theorem coupledMultiscale_rightPrecond_error_bound_lt {ε : ℝ} (hε : 0 < ε) :
    Matrix.l2CondNumber
        (coupledMultiscaleMatrix *
          (blockJacobiPrecond finFourTwoBlocks coupledMultiscaleMatrix)⁻¹) * ε <
      Matrix.l2CondNumber coupledMultiscaleMatrix * ε :=
  mul_lt_mul_of_pos_right l2CondNumber_coupledMultiscaleMatrix_blockJacobi_lt hε

/-- Sharpness of the stopping-criterion error bound `κ₂(A) * ε` on `coupledMultiscaleMatrix`:
for every `0 ≤ ε`, there exist nonzero `b`, `xTruth`, and `xComp` satisfying
`coupledMultiscaleMatrix.toEuclideanLin xTruth = b`, `relResidual = ε`, and exact worst-case
amplification `relSolutionError xTruth xComp = Matrix.l2CondNumber coupledMultiscaleMatrix * ε`. -/
theorem exists_coupledMultiscaleMatrix_relSolutionError_eq_cond_mul {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ b xTruth xComp : EuclideanSpace ℝ (Fin 4),
      b ≠ 0 ∧ coupledMultiscaleMatrix.toEuclideanLin xTruth = b ∧
        relResidual coupledMultiscaleMatrix b xComp = ε ∧
        relSolutionError xTruth xComp =
          Matrix.l2CondNumber coupledMultiscaleMatrix * ε := by
  let vMax : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, -1, 1]
  let vMin : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  let b : EuclideanSpace ℝ (Fin 4) := (19 : ℝ) • vMax
  let xComp : EuclideanSpace ℝ (Fin 4) := vMax - (19 * ε) • vMin
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hvMax_norm : ‖vMax‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have hsum : ‖vMax.ofLp 0‖ ^ 2 + ‖vMax.ofLp 1‖ ^ 2 + ‖vMax.ofLp 2‖ ^ 2 +
        ‖vMax.ofLp 3‖ ^ 2 = 4 := by norm_num [vMax]
    rw [hsum, hsqrt4]
  have hvMin_norm : ‖vMin‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have hsum : ‖vMin.ofLp 0‖ ^ 2 + ‖vMin.ofLp 1‖ ^ 2 + ‖vMin.ofLp 2‖ ^ 2 +
        ‖vMin.ofLp 3‖ ^ 2 = 4 := by norm_num [vMin]
    rw [hsum, hsqrt4]
  have hb_norm : ‖b‖ = 38 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 19), hvMax_norm]; norm_num
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb_norm]; norm_num)
  have hAvMax : coupledMultiscaleMatrix.toEuclideanLin vMax = b := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;>
      simp [vMax, b, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four,
        coupledMultiscaleMatrix_apply] <;> norm_num
  have hAvMin : coupledMultiscaleMatrix.toEuclideanLin vMin = vMin := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;>
      simp [vMin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four,
        coupledMultiscaleMatrix_apply] <;> norm_num
  refine ⟨b, vMax, xComp, hb_ne, hAvMax, ?_, ?_⟩
  · have hres : coupledMultiscaleMatrix.toEuclideanLin xComp - b = -((19 * ε) • vMin) := by
      simp only [xComp, map_sub, map_smul, hAvMax, hAvMin, sub_sub_cancel_left]
    rw [relResidual_def, hres, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      hvMin_norm, hb_norm]
    ring
  · have herr : vMax - xComp = (19 * ε) • vMin := sub_sub_cancel vMax ((19 * ε) • vMin)
    rw [relSolutionError_def, herr, norm_smul, Real.norm_of_nonneg (by positivity), hvMin_norm,
      hvMax_norm, l2CondNumber_coupledMultiscaleMatrix]
    ring

end CoupledMultiscaleSharpness

end ErrorAndResidual

/-! ### 3. Multiple Right-Hand Side Systems and Execution-Time Break-Even Analysis -/

section MultipleRhs

/-- Columnwise equivalence between solving the block matrix equation $A X = B$ and solving the
individual single-RHS linear systems $A x_k = b_k$ for every column index $k \in J$. -/
theorem mul_eq_iff_forall_col_mulVec {I J R : Type*} [Fintype I] [Semiring R]
    (A : Matrix I I R) (X B : Matrix I J R) :
    A * X = B ↔ ∀ k : J, A *ᵥ X.col k = B.col k := by
  refine ⟨fun h k ↦ funext fun i ↦ ?_, fun h ↦ Matrix.ext fun i k ↦ ?_⟩
  · rw [← h, Matrix.col_apply, Matrix.mul_apply, mulVec, dotProduct]; rfl
  · simpa [Matrix.mul_apply, mulVec, dotProduct] using congr_fun (h k) i

/-- Constructive single-factorization multi-RHS LU block solver reusing `(L, U)` across every
column `B.col k` via forward and backward substitution. -/
def luBlockSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) : Matrix (Fin n) J 𝕜 :=
  Matrix.of fun i k ↦ luDirectSolve L U (B.col k) i

theorem luBlockSolve_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) :
    luBlockSolve L U B = Matrix.of fun i k ↦ luDirectSolve L U (B.col k) i := by rfl

@[simp, grind =] theorem luBlockSolve_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) (i : Fin n) (k : J) :
    luBlockSolve L U B i k = luDirectSolve L U (B.col k) i := by rfl

@[simp, grind =] theorem col_luBlockSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) (k : J) :
    (luBlockSolve L U B).col k = luDirectSolve L U (B.col k) := by rfl

@[simp, grind =] theorem luBlockSolve_zero_right {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (L U : Matrix (Fin n) (Fin n) 𝕜) :
    luBlockSolve L U (0 : Matrix (Fin n) J 𝕜) = 0 := by
  ext i k
  have hcol : (0 : Matrix (Fin n) J 𝕜).col k = 0 := by rfl
  simp [luBlockSolve_apply, hcol]

/-- Constructive column-permuted 5-step SuperLU multi-RHS block solver reusing the column
permutation `σ` and factors `(L, U)` across every right-hand side column `B.col k`. -/
def colPermBlockSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*} (σ : Equiv.Perm (Fin n))
    (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) : Matrix (Fin n) J 𝕜 :=
  Matrix.of fun i k ↦ colPermSolve σ L U (B.col k) i

theorem colPermBlockSolve_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*} (σ : Equiv.Perm (Fin n))
    (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) :
    colPermBlockSolve σ L U B = Matrix.of fun i k ↦ colPermSolve σ L U (B.col k) i := by rfl

@[simp, grind =] theorem colPermBlockSolve_apply {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜)
    (i : Fin n) (k : J) :
    colPermBlockSolve σ L U B i k = colPermSolve σ L U (B.col k) i := by rfl

@[simp, grind =] theorem col_colPermBlockSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) J 𝕜) (k : J) :
    (colPermBlockSolve σ L U B).col k = colPermSolve σ L U (B.col k) := by rfl

@[simp, grind =] theorem colPermBlockSolve_zero_right {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) 𝕜) :
    colPermBlockSolve σ L U (0 : Matrix (Fin n) J 𝕜) = 0 := by
  ext i k
  have hcol : (0 : Matrix (Fin n) J 𝕜).col k = 0 := by rfl
  simp [colPermBlockSolve_apply, hcol]

/-- Block LU direct solver correctness: `A * luBlockSolve L U B = B` for any `IsLUFactorization`
with nonzero diagonal pivots. -/
theorem IsLUFactorization.mul_luBlockSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    {L U A : Matrix (Fin n) (Fin n) 𝕜} (hLU : IsLUFactorization L U A)
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) (B : Matrix (Fin n) J 𝕜) :
    A * luBlockSolve L U B = B := by
  rw [mul_eq_iff_forall_col_mulVec]
  intro k; rw [col_luBlockSolve, hLU.mulVec_luDirectSolve hLdiag hUdiag]

/-- Exact characterization of the multi-RHS block system `A * X = B` via `luBlockSolve`. -/
theorem IsLUFactorization.mul_eq_iff_eq_luBlockSolve {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    {L U A : Matrix (Fin n) (Fin n) 𝕜} (hLU : IsLUFactorization L U A)
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) (B X : Matrix (Fin n) J 𝕜) :
    A * X = B ↔ X = luBlockSolve L U B := by
  rw [mul_eq_iff_forall_col_mulVec]
  simp_rw [hLU.mulVec_eq_iff_eq_luDirectSolve hLdiag hUdiag]
  exact ⟨fun h ↦ Matrix.ext fun i k ↦ by simpa [luBlockSolve_apply] using congr_fun (h k) i,
    fun h k ↦ by rw [h, col_luBlockSolve]⟩

/-- Exact characterization of the column-permuted 5-step SuperLU multi-RHS block system: for
`IsLUFactorization L U (A.submatrix id σ)` with nonzero diagonal pivots,
`A * X = B ↔ X = colPermBlockSolve σ L U B`. -/
theorem IsLUFactorization.colPermBlockSolve_eq_iff {𝕜 : Type*} [Field 𝕜] {n : ℕ} {J : Type*}
    {σ : Equiv.Perm (Fin n)} {L U A : Matrix (Fin n) (Fin n) 𝕜}
    (hLU : IsLUFactorization L U (A.submatrix id σ))
    (hLdiag : ∀ i, L i i ≠ 0) (hUdiag : ∀ i, U i i ≠ 0) (B X : Matrix (Fin n) J 𝕜) :
    A * X = B ↔ X = colPermBlockSolve σ L U B := by
  rw [mul_eq_iff_forall_col_mulVec]
  simp_rw [hLU.colPermSolve_eq_iff hLdiag hUdiag]
  exact ⟨fun h ↦ Matrix.ext fun i k ↦ by simpa [colPermBlockSolve_apply] using congr_fun (h k) i,
    fun h k ↦ by rw [h, col_colPermBlockSolve]⟩

/-- Affine execution-time model
$T_{\mathrm{SLU}}(t) = T_{\mathrm{fact}} + t \cdot T_{\mathrm{solve}}$ for solving `t` right-hand
side systems with a single LU factorization. -/
def directMultiRhsTime (tFact tSluSolve t : ℝ) : ℝ := tFact + t * tSluSolve

theorem directMultiRhsTime_def (tFact tSluSolve t : ℝ) :
    directMultiRhsTime tFact tSluSolve t = tFact + t * tSluSolve := by rfl

@[simp, grind =] theorem directMultiRhsTime_zero_rhs (tFact tSluSolve : ℝ) :
    directMultiRhsTime tFact tSluSolve 0 = tFact := by simp [directMultiRhsTime_def]

@[simp, grind =] theorem directMultiRhsTime_one_rhs (tFact tSluSolve : ℝ) :
    directMultiRhsTime tFact tSluSolve 1 = tFact + tSluSolve := by simp [directMultiRhsTime_def]

/-- Affine execution-time model
$T_{\mathrm{IS}}(t) = T_{\mathrm{pc}} + t \cdot T_{\mathrm{IS\_solve}}$ for solving `t` right-hand
side systems iteratively while reusing one preconditioner setup. -/
def iterMultiRhsTime (tPc tIsSolve t : ℝ) : ℝ := tPc + t * tIsSolve

theorem iterMultiRhsTime_def (tPc tIsSolve t : ℝ) :
    iterMultiRhsTime tPc tIsSolve t = tPc + t * tIsSolve := by rfl

@[simp, grind =] theorem iterMultiRhsTime_zero_rhs (tPc tIsSolve : ℝ) :
    iterMultiRhsTime tPc tIsSolve 0 = tPc := by simp [iterMultiRhsTime_def]

@[simp, grind =] theorem iterMultiRhsTime_one_rhs (tPc tIsSolve : ℝ) :
    iterMultiRhsTime tPc tIsSolve 1 = tPc + tIsSolve := by simp [iterMultiRhsTime_def]

/-- Multi-RHS break-even threshold
$t_0 = (T_{\mathrm{SLU\_FACT}} - T_{\mathrm{IS\_PC}}) /
(T_{\mathrm{IS\_SOLVE}} - T_{\mathrm{SLU\_SOLVE}})$ at which direct and iterative execution times
coincide. -/
noncomputable def multiRhsBreakEvenTime (tFact tPc tIsSolve tSluSolve : ℝ) : ℝ :=
  (tFact - tPc) / (tIsSolve - tSluSolve)

theorem multiRhsBreakEvenTime_def (tFact tPc tIsSolve tSluSolve : ℝ) :
    multiRhsBreakEvenTime tFact tPc tIsSolve tSluSolve =
      (tFact - tPc) / (tIsSolve - tSluSolve) := by rfl

@[simp, grind =] theorem multiRhsBreakEvenTime_self_setup (tSetup tIsSolve tSluSolve : ℝ) :
    multiRhsBreakEvenTime tSetup tSetup tIsSolve tSluSolve = 0 := by
  simp [multiRhsBreakEvenTime_def]

@[simp, grind =] theorem multiRhsBreakEvenTime_self_solve (tFact tPc tSolve : ℝ) :
    multiRhsBreakEvenTime tFact tPc tSolve tSolve = 0 := by
  simp [multiRhsBreakEvenTime_def]

/-- Exact break-even equality in the crossing regime `tSluSolve < tIsSolve`: direct and iterative
execution times match if and only if `t = multiRhsBreakEvenTime tFact tPc tIsSolve tSluSolve`. -/
theorem directMultiRhsTime_eq_iterMultiRhsTime_iff {tFact tPc tIsSolve tSluSolve : ℝ}
    (hSlope : tSluSolve < tIsSolve) (t : ℝ) :
    directMultiRhsTime tFact tSluSolve t = iterMultiRhsTime tPc tIsSolve t ↔
      t = multiRhsBreakEvenTime tFact tPc tIsSolve tSluSolve := by
  have hden : tIsSolve - tSluSolve ≠ 0 := (sub_pos.mpr hSlope).ne'
  rw [directMultiRhsTime_def, iterMultiRhsTime_def, multiRhsBreakEvenTime_def, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Direct-solver advantage above `t_0` in the crossing regime `tSluSolve < tIsSolve`:
`directMultiRhsTime < iterMultiRhsTime` iff `multiRhsBreakEvenTime < t`. -/
theorem directMultiRhsTime_lt_iterMultiRhsTime_iff {tFact tPc tIsSolve tSluSolve : ℝ}
    (hSlope : tSluSolve < tIsSolve) (t : ℝ) :
    directMultiRhsTime tFact tSluSolve t < iterMultiRhsTime tPc tIsSolve t ↔
      multiRhsBreakEvenTime tFact tPc tIsSolve tSluSolve < t := by
  rw [directMultiRhsTime_def, iterMultiRhsTime_def, multiRhsBreakEvenTime_def,
    div_lt_iff₀ (sub_pos.mpr hSlope)]
  constructor <;> intro h <;> linarith

/-- Iterative-solver advantage below `t_0` in the crossing regime `tSluSolve < tIsSolve`:
`iterMultiRhsTime < directMultiRhsTime` iff `t < multiRhsBreakEvenTime`. -/
theorem iterMultiRhsTime_lt_directMultiRhsTime_iff {tFact tPc tIsSolve tSluSolve : ℝ}
    (hSlope : tSluSolve < tIsSolve) (t : ℝ) :
    iterMultiRhsTime tPc tIsSolve t < directMultiRhsTime tFact tSluSolve t ↔
      t < multiRhsBreakEvenTime tFact tPc tIsSolve tSluSolve := by
  rw [directMultiRhsTime_def, iterMultiRhsTime_def, multiRhsBreakEvenTime_def,
    lt_div_iff₀ (sub_pos.mpr hSlope)]
  constructor <;> intro h <;> linarith

/-- Strict positivity of the break-even RHS count `t_0 > 0` when LU factorization has higher setup
cost than preconditioning (`tPc < tFact`) and triangular solves are faster per RHS than iterative
solves (`tSluSolve < tIsSolve`). -/
theorem multiRhsBreakEvenTime_pos {tFact tPc tIsSolve tSluSolve : ℝ} (hSetup : tPc < tFact)
    (hSlope : tSluSolve < tIsSolve) :
    0 < multiRhsBreakEvenTime tFact tPc tIsSolve tSluSolve :=
  div_pos (sub_pos.mpr hSetup) (sub_pos.mpr hSlope)

/-- Uniform dominance regime (`inf` / `sup` cells): when method 1 has neither larger setup time nor
larger per-RHS solve time than method 2, with at least one strict improvement, method 1 is strictly
faster for every `0 < t`. -/
theorem affineMultiRhsTime_lt_of_dom {tSetup1 tSetup2 tSolve1 tSolve2 t : ℝ}
    (hSetup : tSetup1 ≤ tSetup2) (hSolve : tSolve1 ≤ tSolve2)
    (hStrict : tSetup1 < tSetup2 ∨ tSolve1 < tSolve2) (ht : 0 < t) :
    tSetup1 + t * tSolve1 < tSetup2 + t * tSolve2 := by
  rcases hStrict with hSetup_lt | hSolve_lt
  · have hmul : t * tSolve1 ≤ t * tSolve2 := mul_le_mul_of_nonneg_left hSolve ht.le
    linarith
  · have hmul : t * tSolve1 < t * tSolve2 := mul_lt_mul_of_pos_left hSolve_lt ht
    linarith

/-- Uniform iterative dominance (`inf` entry): when `tPc ≤ tFact` and `tIsSolve ≤ tSluSolve` with
at least one strict inequality, `iterMultiRhsTime` strictly beats `directMultiRhsTime` for all
`0 < t`. -/
theorem iterMultiRhsTime_lt_directMultiRhsTime_of_dom {tPc tFact tIsSolve tSluSolve t : ℝ}
    (hSetup : tPc ≤ tFact) (hSolve : tIsSolve ≤ tSluSolve)
    (hStrict : tPc < tFact ∨ tIsSolve < tSluSolve) (ht : 0 < t) :
    iterMultiRhsTime tPc tIsSolve t < directMultiRhsTime tFact tSluSolve t :=
  affineMultiRhsTime_lt_of_dom hSetup hSolve hStrict ht

/-- Sensitivity of `t_0` to tighter stopping tolerance `ε`: increasing the per-RHS iterative solve
time from `tIs1` to `tIs2` (`tSluSolve < tIs1 < tIs2`) when `tPc < tFact` strictly lowers the
break-even RHS threshold `multiRhsBreakEvenTime`. -/
theorem multiRhsBreakEvenTime_strictAnti_isSolve {tFact tPc tSluSolve tIs1 tIs2 : ℝ}
    (hSetup : tPc < tFact) (hSlope1 : tSluSolve < tIs1) (hIs : tIs1 < tIs2) :
    multiRhsBreakEvenTime tFact tPc tIs2 tSluSolve <
      multiRhsBreakEvenTime tFact tPc tIs1 tSluSolve := by
  rw [multiRhsBreakEvenTime_def, multiRhsBreakEvenTime_def]
  exact div_lt_div_of_pos_left (sub_pos.mpr hSetup) (sub_pos.mpr hSlope1) (by linarith)

end MultipleRhs

/-! ### 4. Computational Operation-Count Crossover and Preconditioning Shift -/

section OperationCountCrossover

/-- Direct-solver multi-RHS operation-count model $\mathcal{C}_{\mathrm{ds}}(t) = m + t n$,
combining factorization cost `m` with `t` triangular solves of cost `n`. -/
def directOpCost (m n t : ℝ) : ℝ := m + t * n

theorem directOpCost_def (m n t : ℝ) : directOpCost m n t = m + t * n := by rfl

@[simp, grind =] theorem directOpCost_zero_rhs (m n : ℝ) : directOpCost m n 0 = m := by
  simp [directOpCost_def]

@[simp, grind =] theorem directOpCost_one_rhs (m n : ℝ) : directOpCost m n 1 = m + n := by
  simp [directOpCost_def]

/-- Exact unpreconditioned iterative multi-RHS operation count $\sum_{i=0}^{t-1} k(i) n$ across `t`
right-hand side solves requiring `k i` iterations on the `i`-th system. -/
def iterExactOpCost {t : ℕ} (n : ℝ) (k : Fin t → ℝ) : ℝ := ∑ i : Fin t, k i * n

theorem iterExactOpCost_def {t : ℕ} (n : ℝ) (k : Fin t → ℝ) :
    iterExactOpCost n k = ∑ i : Fin t, k i * n := by rfl

@[simp, grind =] theorem iterExactOpCost_zero_rhs (n : ℝ) (k : Fin 0 → ℝ) :
    iterExactOpCost n k = 0 := by simp [iterExactOpCost_def]

/-- Worst-case unpreconditioned iterative operation-count envelope
$\mathcal{C}_{\mathrm{is}}(t) = k_{\max} t n$. -/
def iterMaxOpCost (n kMax t : ℝ) : ℝ := kMax * t * n

theorem iterMaxOpCost_def (n kMax t : ℝ) : iterMaxOpCost n kMax t = kMax * t * n := by rfl

@[simp, grind =] theorem iterMaxOpCost_zero_rhs (n kMax : ℝ) : iterMaxOpCost n kMax 0 = 0 := by
  simp [iterMaxOpCost_def]

@[simp, grind =] theorem iterMaxOpCost_one_rhs (n kMax : ℝ) :
    iterMaxOpCost n kMax 1 = kMax * n := by simp [iterMaxOpCost_def]

@[simp] theorem iterExactOpCost_const (t : ℕ) (n c : ℝ) :
    iterExactOpCost n (fun _ : Fin t ↦ c) = iterMaxOpCost n c (t : ℝ) := by
  rw [iterExactOpCost_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    iterMaxOpCost_def]
  ring

/-- Operation-count break-even threshold $t_0 = m / (n (k_{\max} - 1))$. -/
noncomputable def opCostBreakEven (m n kMax : ℝ) : ℝ := m / (n * (kMax - 1))

theorem opCostBreakEven_def (m n kMax : ℝ) :
    opCostBreakEven m n kMax = m / (n * (kMax - 1)) := by rfl

@[simp, grind =] theorem opCostBreakEven_zero_nnz (n kMax : ℝ) : opCostBreakEven 0 n kMax = 0 := by
  simp [opCostBreakEven_def]

@[simp, grind =] theorem opCostBreakEven_one_iter (m n : ℝ) : opCostBreakEven m n 1 = 0 := by
  simp [opCostBreakEven_def]

/-- Preconditioned iterative multi-RHS operation-count model
$\mathcal{C}_{\mathrm{is,pc}}(t) = \varphi + k_{\max} t n$ including setup cost `phi = φ(n)`. -/
def precondIterOpCost (phi n kMax t : ℝ) : ℝ := phi + kMax * t * n

theorem precondIterOpCost_def (phi n kMax t : ℝ) :
    precondIterOpCost phi n kMax t = phi + kMax * t * n := by rfl

@[simp, grind =] theorem precondIterOpCost_zero_phi (n kMax t : ℝ) :
    precondIterOpCost 0 n kMax t = iterMaxOpCost n kMax t := by
  simp [precondIterOpCost_def, iterMaxOpCost_def]

@[simp, grind =] theorem precondIterOpCost_zero_rhs (phi n kMax : ℝ) :
    precondIterOpCost phi n kMax 0 = phi := by simp [precondIterOpCost_def]

/-- Preconditioned operation-count break-even threshold
$t_{0,\mathrm{pc}} = (m - \varphi) / (n (k_{\max} - 1))$ (normalizing the Section 5 shift
$\varphi(n) / (k_{\max} - 1)$ at `HPC-PDE-PAPER.tex:505` by $1 / n$). -/
noncomputable def precondOpCostBreakEven (m phi n kMax : ℝ) : ℝ :=
  (m - phi) / (n * (kMax - 1))

theorem precondOpCostBreakEven_def (m phi n kMax : ℝ) :
    precondOpCostBreakEven m phi n kMax = (m - phi) / (n * (kMax - 1)) := by rfl

@[simp, grind =] theorem precondOpCostBreakEven_zero_phi (m n kMax : ℝ) :
    precondOpCostBreakEven m 0 n kMax = opCostBreakEven m n kMax := by
  simp [precondOpCostBreakEven_def, opCostBreakEven_def]

@[simp, grind =] theorem precondOpCostBreakEven_self_setup (m n kMax : ℝ) :
    precondOpCostBreakEven m m n kMax = 0 := by simp [precondOpCostBreakEven_def]

/-- Bridge identifying the preconditioned operation-count threshold `precondOpCostBreakEven` as an
instance of the affine multi-RHS break-even formula `multiRhsBreakEvenTime`. -/
theorem precondOpCostBreakEven_eq_multiRhsBreakEvenTime (m phi n kMax : ℝ) :
    precondOpCostBreakEven m phi n kMax = multiRhsBreakEvenTime m phi (kMax * n) n := by
  rw [precondOpCostBreakEven_def, multiRhsBreakEvenTime_def]
  congr 1; ring

/-- Upper bound `∑ i, k(i) * n ≤ kMax * t * n` when `0 ≤ n` and `k i ≤ kMax` for every RHS `i`. -/
theorem iterExactOpCost_le_iterMaxOpCost {t : ℕ} {n kMax : ℝ} (hn : 0 ≤ n)
    {k : Fin t → ℝ} (hk : ∀ i : Fin t, k i ≤ kMax) :
    iterExactOpCost n k ≤ iterMaxOpCost n kMax (t : ℝ) := by
  rw [← iterExactOpCost_const t n kMax, iterExactOpCost_def, iterExactOpCost_def]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hk i) hn

/-- Exact operation-count crossover: for `0 < n` and `1 < kMax`, direct solving has strictly lower
operation count than worst-case iterative solving iff `opCostBreakEven m n kMax < t`. -/
theorem directOpCost_lt_iterMaxOpCost_iff {n kMax : ℝ} (hn : 0 < n) (hkMax : 1 < kMax)
    (m t : ℝ) :
    directOpCost m n t < iterMaxOpCost n kMax t ↔ opCostBreakEven m n kMax < t := by
  have hden : 0 < n * (kMax - 1) := mul_pos hn (sub_pos.mpr hkMax)
  rw [directOpCost_def, iterMaxOpCost_def, opCostBreakEven_def, div_lt_iff₀ hden]
  have hmul : t * (n * (kMax - 1)) = kMax * t * n - t * n := by ring
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- Complementary iterative-advantage criterion: for `0 < n` and `1 < kMax`,
`iterMaxOpCost n kMax t ≤ directOpCost m n t` iff `t ≤ opCostBreakEven m n kMax`. -/
theorem iterMaxOpCost_le_directOpCost_iff {n kMax : ℝ} (hn : 0 < n) (hkMax : 1 < kMax)
    (m t : ℝ) :
    iterMaxOpCost n kMax t ≤ directOpCost m n t ↔ t ≤ opCostBreakEven m n kMax := by
  rw [← not_lt, directOpCost_lt_iterMaxOpCost_iff hn hkMax m t, not_lt]

/-- Boundary sharpness of `1 < kMax`: when `kMax ≤ 1` with `0 < m`, `0 ≤ n`, and `0 ≤ t`,
`iterMaxOpCost n kMax t < directOpCost m n t` holds for every nonnegative `t` (no crossover). -/
theorem iterMaxOpCost_lt_directOpCost_of_kMax_le_one {m n kMax t : ℝ} (hm : 0 < m) (hn : 0 ≤ n)
    (ht : 0 ≤ t) (hkMax : kMax ≤ 1) :
    iterMaxOpCost n kMax t < directOpCost m n t := by
  have hle : kMax * (t * n) ≤ 1 * (t * n) := mul_le_mul_of_nonneg_right hkMax (mul_nonneg ht hn)
  rw [iterMaxOpCost_def, directOpCost_def, mul_assoc]
  linarith

/-- Slow iterative convergence lowers the direct-solver crossover point: for `0 < m`, `0 < n`, and
`1 < k₁ < k₂`, `opCostBreakEven m n k₂ < opCostBreakEven m n k₁`. -/
theorem opCostBreakEven_strictAnti_kMax {m n k₁ k₂ : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hk₁ : 1 < k₁) (hlt : k₁ < k₂) :
    opCostBreakEven m n k₂ < opCostBreakEven m n k₁ := by
  rw [opCostBreakEven_def, opCostBreakEven_def]
  exact div_lt_div_of_pos_left hm (mul_pos hn (sub_pos.mpr hk₁))
    (mul_lt_mul_of_pos_left (by linarith) hn)

/-- Preconditioned operation-count crossover: for `0 < n` and `1 < kMax`,
`directOpCost m n t < precondIterOpCost phi n kMax t` iff
`precondOpCostBreakEven m phi n kMax < t`. -/
theorem directOpCost_lt_precondIterOpCost_iff {n kMax : ℝ} (hn : 0 < n) (hkMax : 1 < kMax)
    (m phi t : ℝ) :
    directOpCost m n t < precondIterOpCost phi n kMax t ↔
      precondOpCostBreakEven m phi n kMax < t := by
  have hSlope : n < kMax * n := by
    simpa [one_mul] using mul_lt_mul_of_pos_right hkMax hn
  rw [precondOpCostBreakEven_eq_multiRhsBreakEvenTime,
    ← directMultiRhsTime_lt_iterMultiRhsTime_iff hSlope]
  simp only [directOpCost_def, precondIterOpCost_def, directMultiRhsTime_def, iterMultiRhsTime_def]
  ring_nf

/-- Exact preconditioned break-even equality: for `0 < n` and `1 < kMax`,
`directOpCost m n t = precondIterOpCost phi n kMax t` iff `t = precondOpCostBreakEven m phi n kMax`.
-/
theorem directOpCost_eq_precondIterOpCost_iff {n kMax : ℝ} (hn : 0 < n) (hkMax : 1 < kMax)
    (m phi t : ℝ) :
    directOpCost m n t = precondIterOpCost phi n kMax t ↔
      t = precondOpCostBreakEven m phi n kMax := by
  have hSlope : n < kMax * n := by
    simpa [one_mul] using mul_lt_mul_of_pos_right hkMax hn
  rw [precondOpCostBreakEven_eq_multiRhsBreakEvenTime,
    ← directMultiRhsTime_eq_iterMultiRhsTime_iff hSlope]
  simp only [directOpCost_def, precondIterOpCost_def, directMultiRhsTime_def, iterMultiRhsTime_def]
  ring_nf

/-- Exact additive shift of the break-even RHS threshold induced by preconditioning cost `phi`. -/
theorem precondOpCostBreakEven_eq_sub (m phi n kMax : ℝ) :
    precondOpCostBreakEven m phi n kMax = opCostBreakEven m n kMax - phi / (n * (kMax - 1)) := by
  rw [precondOpCostBreakEven_def, opCostBreakEven_def, sub_div]

/-- Linear-cost preconditioning shift: when the preconditioning step costs `phi = c * n` (`n ≠ 0`),
the break-even RHS threshold shifts by `-c / (kMax - 1)`. -/
theorem precondOpCostBreakEven_linear_phi (m c : ℝ) {n : ℝ} (hn : n ≠ 0) (kMax : ℝ) :
    precondOpCostBreakEven m (c * n) n kMax = opCostBreakEven m n kMax - c / (kMax - 1) := by
  rw [precondOpCostBreakEven_eq_sub, mul_comm c n, mul_div_mul_left c (kMax - 1) hn]

/-- Discrepancy witness for Section 5 (`HPC-PDE-PAPER.tex:505`): subtracting the unnormalized
preconditioning cost ratio `phi / (kMax - 1)` from `opCostBreakEven m n kMax` differs from the
true preconditioned break-even threshold `precondOpCostBreakEven m phi n kMax` whenever `phi ≠ 0`,
`n ≠ 0`, `n ≠ 1`, and `kMax ≠ 1`. -/
theorem precondOpCostBreakEven_ne_literal_shift {m phi n kMax : ℝ} (hphi : phi ≠ 0)
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hkMax : kMax ≠ 1) :
    precondOpCostBreakEven m phi n kMax ≠ opCostBreakEven m n kMax - phi / (kMax - 1) := by
  rw [precondOpCostBreakEven_eq_sub]
  intro heq
  have hdiv : phi / (n * (kMax - 1)) = phi / (kMax - 1) := by linarith
  have hksub : kMax - 1 ≠ 0 := sub_ne_zero.mpr hkMax
  have hmul : phi = phi * n := by
    calc phi = (phi / (n * (kMax - 1))) * (n * (kMax - 1)) := by
          field_simp [hn0, hksub]
      _ = (phi / (kMax - 1)) * (n * (kMax - 1)) := by rw [hdiv]
      _ = phi * n := by field_simp [hksub]
  have hprod : phi * (n - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact hphi h0
  · exact hn1 (sub_eq_zero.mp h1)

/-- Concrete counterexample to the unnormalized Section 5 (`HPC-PDE-PAPER.tex:505`) shift
`t₀ - φ(n) / (kMax - 1)` on a valid `10 × 10` matrix (`m = 64 ≤ 10^2 = 100` nonzeros): with
`m = 64`, `n = 10`, `phi = 4`, and `kMax = 3`, the literal shifted value `tLit = 6 / 5` strictly
favors iterative solving (`40 < 76`), whereas the true break-even threshold is
`precondOpCostBreakEven 64 4 10 3 = 3` (with exact cost equality `94 = 94`). -/
theorem precondOpCostBreakEven_literal_shift_counterexample :
    let tLit := opCostBreakEven 64 10 3 - 4 / (3 - 1)
    tLit = 6 / 5 ∧ precondOpCostBreakEven 64 4 10 3 = 3 ∧
      precondIterOpCost 4 10 3 tLit < directOpCost 64 10 tLit ∧
      directOpCost 64 10 (precondOpCostBreakEven 64 4 10 3) =
        precondIterOpCost 4 10 3 (precondOpCostBreakEven 64 4 10 3) := by
  simp only [opCostBreakEven_def, precondOpCostBreakEven_def, precondIterOpCost_def,
    directOpCost_def]
  norm_num

end OperationCountCrossover

end Papers.arxiv_2201_05413
