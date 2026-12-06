module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Thomas
   B. Schön, "Surprises in adversarially-trained linear regression", arXiv:2205.12695 (v1),
   https://arxiv.org/abs/2205.12695. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Robust.LinearRegression
public import PaperLib.Statistics.HighDimensional.SparseRegression

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial Training Formulation, Regularization, and Robust Regression Equivalence

Formalization under standard Lean axioms of the setup, closed-form Hölder dual representation,
penalized regression objectives, sparsity example, and worst-case robust regression equivalences
from Sections 1–2 of Antônio H. Ribeiro, Dave Zachariah, and Thomas B. Schön, *Surprises in
adversarially-trained linear regression* (`arXiv:2205.12695v1`):

1. **Empirical adversarial risk and Hölder dual formulation**:
   Closed-form Hölder dual identities `Papers.arxiv_2205_12695.dualFormulationAdversarialRisk`,
   `Papers.arxiv_2205_12695.linfDualFormulation`, and
   `Papers.arxiv_2205_12695.l1DualFormulation` for `ProbabilityTheory.empiricalAdvRisk`,
   global convexity `Papers.arxiv_2205_12695.convexOn_empiricalAdvRisk_fin`, and expanded
   mean-squared-error / cross-term / quadratic-penalty decompositions
   (`Papers.arxiv_2205_12695.dualAdvRisk_eq_mse_add_cross_add_pen`,
   `Papers.arxiv_2205_12695.empiricalAdvRisk_eq_mse_add_cross_add_pen`).
2. **Penalized linear regression objectives and sparsity**:
   Lasso (`Papers.arxiv_2205_12695.lassoRisk`, bridged to `PaperLib.Matrix.lassoObjective` via
   `Papers.arxiv_2205_12695.lassoRisk_eq_two_mul_lassoObjective`), Ridge
   (`Papers.arxiv_2205_12695.ridgeRisk`), regularization-path solution sets
   (`Papers.arxiv_2205_12695.lassoSolutionSet`, `Papers.arxiv_2205_12695.ridgeSolutionSet`,
   `Papers.arxiv_2205_12695.advSolutionSet`), with cross-term comparison identities
   (`Papers.arxiv_2205_12695.linfAdvRisk_eq_lassoRisk_add`,
   `Papers.arxiv_2205_12695.l2AdvRisk_eq_ridgeRisk_add`) and an explicit multi-feature example
   `Papers.arxiv_2205_12695.exists_sparse_linfAdv_minimizer` where $\ell_\infty$-adversarial
   training uniquely selects a sparse predictor with a nonzero active coordinate and an exact zero
   coordinate.
3. **Worst-case robust linear regression equivalences**:
   Full proof of the sample-wise $\ell_p$ row-uncertainty supremum
   (`Papers.arxiv_2205_12695.isGreatest_robustLinearRisk_rowLp`,
   `Papers.arxiv_2205_12695.robustLinearRisk_rowLp_eq`), quadratic risk relation
   `Papers.arxiv_2205_12695.empiricalAdvRisk_eq_sq_robustLinearRisk`, monotonicity transfer of
   global minimizers `Papers.arxiv_2205_12695.robustTraining_rowLp_eq_advRisk`, column-wise
   Square-Root Lasso minimizer identity
   `Papers.arxiv_2205_12695.robustTraining_colL2_eq_sqrtLasso`, and the combined robust-training
   equivalence `Papers.arxiv_2205_12695.robustTraining_advtrain`.

## Main declarations

* `Papers.arxiv_2205_12695.dualFormulationAdversarialRisk`,
  `Papers.arxiv_2205_12695.linfDualFormulation`,
  `Papers.arxiv_2205_12695.l1DualFormulation`,
  `Papers.arxiv_2205_12695.convexOn_empiricalAdvRisk_fin`.
* `Papers.arxiv_2205_12695.dualAdvRisk_eq_mse_add_cross_add_pen`,
  `Papers.arxiv_2205_12695.empiricalAdvRisk_eq_mse_add_cross_add_pen`.
* `Papers.arxiv_2205_12695.lassoRisk`, `Papers.arxiv_2205_12695.lassoSolutionSet`,
  `Papers.arxiv_2205_12695.mem_lassoSolutionSet_iff`,
  `Papers.arxiv_2205_12695.ridgeRisk`, `Papers.arxiv_2205_12695.ridgeSolutionSet`,
  `Papers.arxiv_2205_12695.mem_ridgeSolutionSet_iff`,
  `Papers.arxiv_2205_12695.advSolutionSet`,
  `Papers.arxiv_2205_12695.mem_advSolutionSet_iff`,
  `Papers.arxiv_2205_12695.lassoRisk_eq_two_mul_lassoObjective`,
  `Papers.arxiv_2205_12695.linfAdvRisk_eq_lassoRisk_add`,
  `Papers.arxiv_2205_12695.l2AdvRisk_eq_ridgeRisk_add`,
  `Papers.arxiv_2205_12695.exists_sparse_linfAdv_minimizer`.
* `Papers.arxiv_2205_12695.isGreatest_robustLinearRisk_rowLp`,
  `Papers.arxiv_2205_12695.robustLinearRisk_rowLp_eq`,
  `Papers.arxiv_2205_12695.empiricalAdvRisk_eq_sq_robustLinearRisk`,
  `Papers.arxiv_2205_12695.robustTraining_colL2_eq_sqrtLasso`,
  `Papers.arxiv_2205_12695.robustTraining_rowLp_eq_advRisk`,
  `Papers.arxiv_2205_12695.robustTraining_advtrain`,
  `Papers.arxiv_2205_12695.exists_formulation_witness`.

## Source correspondence

From `main.tex` (`arXiv:2205.12695v1`):

* Section 1 (`eq:AdvTrainOrig`) and Section 1.1 (`eq:empirical_advrisk`,
  `eq:advtraining-closeform`): `dualFormulationAdversarialRisk`, `linfDualFormulation`,
  `l1DualFormulation`, `convexOn_empiricalAdvRisk_fin`, `dualAdvRisk_eq_mse_add_cross_add_pen`,
  `empiricalAdvRisk_eq_mse_add_cross_add_pen`.
* Section 1.2 (C-1) and Section 2 (`sec:adversarial-training`, `eq:ridge_solution`):
  `lassoRisk`, `lassoSolutionSet`, `mem_lassoSolutionSet_iff`, `ridgeRisk`, `ridgeSolutionSet`,
  `mem_ridgeSolutionSet_iff`, `advSolutionSet`, `mem_advSolutionSet_iff`,
  `lassoRisk_eq_two_mul_lassoObjective`, `linfAdvRisk_eq_lassoRisk_add`,
  `l2AdvRisk_eq_ridgeRisk_add`, `exists_sparse_linfAdv_minimizer`.
* Section 2.1 (`eq:robust-regression`, `thm:robust_training_advtrain`):
  `isGreatest_robustLinearRisk_rowLp`, `robustLinearRisk_rowLp_eq`,
  `empiricalAdvRisk_eq_sq_robustLinearRisk`, `robustTraining_colL2_eq_sqrtLasso`,
  `robustTraining_rowLp_eq_advRisk`, `robustTraining_advtrain`,
  `convexOn_robustLinearRisk_rowLp`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2205_12695

/-! ### 1. Closed-Form Hölder Dual Formulation and Expanded Risk Decomposition -/

section DualFormulation

/-- Closed-form Hölder dual representation of the empirical $\ell_p$-adversarial squared risk on
$X \in \mathbb{R}^{n \times m}$ and $y \in \mathbb{R}^n$: for any conjugate pair
$p, q \in [1, \infty]$ with $p^{-1} + q^{-1} = 1$ and disturbance bound $\delta \ge 0$,
$R_p^{\mathrm{adv}}(\beta; \delta) = \frac{1}{n} \sum_{i=1}^n (|y_i - x_i^\top \beta| +
\delta \|\beta\|_q)^2$. -/
theorem dualFormulationAdversarialRisk {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk p X y δ β =
      (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) / (n : ℝ) := by
  rw [ProbabilityTheory.empiricalAdvRisk_eq_dual hpq X y hδ β,
    ProbabilityTheory.dualAdvRisk_def, Fintype.card_fin]

/-- Closed-form dual representation of the empirical $\ell_\infty$-adversarial squared risk for
nonnegative disturbance bound $\delta \ge 0$:
$R_\infty^{\mathrm{adv}}(\beta; \delta) = \frac{1}{n} \sum_{i=1}^n (|y_i - x_i^\top \beta| +
\delta \|\beta\|_1)^2$. -/
theorem linfDualFormulation {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk ⊤ X y δ β =
      (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp 1 β‖) ^ 2) / (n : ℝ) :=
  @dualFormulationAdversarialRisk ⊤ 1 ⟨le_top⟩ ⟨le_rfl⟩ ENNReal.HolderConjugate.top_one
    n m X y δ hδ β

/-- Closed-form dual representation of the empirical $\ell_1$-adversarial squared risk for
nonnegative disturbance bound $\delta \ge 0$:
$R_1^{\mathrm{adv}}(\beta; \delta) = \frac{1}{n} \sum_{i=1}^n (|y_i - x_i^\top \beta| +
\delta \|\beta\|_\infty)^2$. -/
theorem l1DualFormulation {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk 1 X y δ β =
      (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp ⊤ β‖) ^ 2) / (n : ℝ) :=
  @dualFormulationAdversarialRisk 1 ⊤ ⟨le_rfl⟩ ⟨le_top⟩ ENNReal.HolderConjugate.one_top
    n m X y δ hδ β

/-- Global convexity of the empirical $\ell_p$-adversarial risk in $\beta \in \mathbb{R}^m$ for
every $p \in [1, \infty]$ and disturbance bound $\delta \ge 0$. -/
theorem convexOn_empiricalAdvRisk_fin (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (ProbabilityTheory.empiricalAdvRisk p X y δ) :=
  ProbabilityTheory.convexOn_empiricalAdvRisk p X y hδ

/-- Expanded decomposition of `ProbabilityTheory.dualAdvRisk` into empirical mean squared error,
residual-parameter cross term, and quadratic $\ell_q$-norm penalty when $n \ge 1$. -/
theorem dualAdvRisk_eq_mse_add_cross_add_pen (q : ℝ≥0∞) {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ) (β : Fin m → ℝ) :
    ProbabilityTheory.dualAdvRisk q X y δ β =
      ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 / (n : ℝ) +
        (2 * δ / (n : ℝ)) * ‖WithLp.toLp q β‖ * ‖WithLp.toLp 1 (y - X *ᵥ β)‖ +
        δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hl2 : ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 = ∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
    simp [Real.norm_eq_abs, sq_abs]
  have hl1 : ‖WithLp.toLp 1 (y - X *ᵥ β)‖ = ∑ i : Fin n, |y i - (X *ᵥ β) i| := by
    rw [PiLp.norm_eq_of_L1 (β := fun _ : Fin n ↦ ℝ)]
    simp [Real.norm_eq_abs]
  rw [ProbabilityTheory.dualAdvRisk_def, Fintype.card_fin, hl2, hl1]
  have hsum :
      (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) =
        (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) +
          2 * δ * ‖WithLp.toLp q β‖ * (∑ i : Fin n, |y i - (X *ᵥ β) i|) +
          (n : ℝ) * (δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2) := by
    calc
      (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2)
          = ∑ i : Fin n, ((y i - (X *ᵥ β) i) ^ 2 +
              2 * δ * ‖WithLp.toLp q β‖ * |y i - (X *ᵥ β) i| +
              δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_sq, sq_abs]
        ring
      _ = (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) +
            (∑ i : Fin n, 2 * δ * ‖WithLp.toLp q β‖ * |y i - (X *ᵥ β) i|) +
            (∑ _i : Fin n, δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2) +
            2 * δ * ‖WithLp.toLp q β‖ * (∑ i : Fin n, |y i - (X *ᵥ β) i|) +
            (n : ℝ) * (δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- Expanded decomposition of `ProbabilityTheory.empiricalAdvRisk` into empirical mean squared
error, residual-parameter cross term, and quadratic $\ell_q$-norm penalty for $\delta \ge 0$ and
$n \ge 1$. -/
theorem empiricalAdvRisk_eq_mse_add_cross_add_pen {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk p X y δ β =
      ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 / (n : ℝ) +
        (2 * δ / (n : ℝ)) * ‖WithLp.toLp q β‖ * ‖WithLp.toLp 1 (y - X *ᵥ β)‖ +
        δ ^ 2 * ‖WithLp.toLp q β‖ ^ 2 := by
  rw [ProbabilityTheory.empiricalAdvRisk_eq_dual hpq X y hδ β,
    dualAdvRisk_eq_mse_add_cross_add_pen]

end DualFormulation

/-! ### 2. Penalized Regression Objectives, Comparisons, and Sparsity -/

section PenalizedObjectives

/-- Lasso penalized empirical mean squared error objective
$R^{\mathrm{lasso}}(\beta; \delta) = \frac{1}{n} \sum_{i=1}^n |y_i - x_i^\top \beta|^2 +
\delta \|\beta\|_1$. -/
@[nolint defsWithUnderscore]
def lassoRisk {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ)
    (β : Fin m → ℝ) : ℝ :=
  (∑ i : Fin n, |y i - (X *ᵥ β) i| ^ 2) / (n : ℝ) + δ * ‖WithLp.toLp 1 β‖

/-- Definitional unfolding of `Papers.arxiv_2205_12695.lassoRisk`. -/
lemma lassoRisk_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ)
    (β : Fin m → ℝ) :
    lassoRisk X y δ β =
      (∑ i : Fin n, |y i - (X *ᵥ β) i| ^ 2) / (n : ℝ) + δ * ‖WithLp.toLp 1 β‖ := by
  rfl

/-- Algebraic scaling bridge between `Papers.arxiv_2205_12695.lassoRisk` (normalized by $1/n$)
and `PaperLib.Matrix.lassoObjective` (normalized by $1/(2n)$):
$R^{\mathrm{lasso}}(\beta; \delta) = 2 \, \mathcal{L}_{X, y, \delta / 2}(\beta)$. -/
theorem lassoRisk_eq_two_mul_lassoObjective {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (δ : ℝ) (β : Fin m → ℝ) :
    lassoRisk X y δ β = 2 * PaperLib.Matrix.lassoObjective X y (δ / 2) β := by
  rw [lassoRisk_def, PaperLib.Matrix.lassoObjective_def, Fintype.card_fin,
    PaperLib.Matrix.vecL1Norm_def, PiLp.norm_eq_of_L1 (β := fun _ : Fin m ↦ ℝ)]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Global minimizer set $\hat{\beta}^{\mathrm{lasso}}(\delta) = \arg\min_\beta
R^{\mathrm{lasso}}(\beta; \delta)$ defining the Lasso regularization path at parameter $\delta$. -/
@[nolint defsWithUnderscore]
def lassoSolutionSet {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ) :
    Set (Fin m → ℝ) :=
  { β : Fin m → ℝ | IsMinOn (lassoRisk X y δ) Set.univ β }

/-- Membership characterization for `Papers.arxiv_2205_12695.lassoSolutionSet`. -/
@[simp, grind =]
theorem mem_lassoSolutionSet_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (δ : ℝ) (β : Fin m → ℝ) :
    β ∈ lassoSolutionSet X y δ ↔ IsMinOn (lassoRisk X y δ) Set.univ β := by
  rfl

/-- Ridge penalized empirical mean squared error objective
$R^{\mathrm{ridge}}(\beta; \delta) = \frac{1}{n} \sum_{i=1}^n |y_i - x_i^\top \beta|^2 +
\delta \|\beta\|_2^2$. -/
@[nolint defsWithUnderscore]
def ridgeRisk {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ)
    (β : Fin m → ℝ) : ℝ :=
  (∑ i : Fin n, |y i - (X *ᵥ β) i| ^ 2) / (n : ℝ) + δ * ‖WithLp.toLp 2 β‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2205_12695.ridgeRisk`. -/
lemma ridgeRisk_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ)
    (β : Fin m → ℝ) :
    ridgeRisk X y δ β =
      (∑ i : Fin n, |y i - (X *ᵥ β) i| ^ 2) / (n : ℝ) + δ * ‖WithLp.toLp 2 β‖ ^ 2 := by
  rfl

/-- Global minimizer set $\hat{\beta}^{\mathrm{ridge}}(\delta) = \arg\min_\beta
R^{\mathrm{ridge}}(\beta; \delta)$ defining the Ridge regularization path at parameter
$\delta$. -/
@[nolint defsWithUnderscore]
def ridgeSolutionSet {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ) :
    Set (Fin m → ℝ) :=
  { β : Fin m → ℝ | IsMinOn (ridgeRisk X y δ) Set.univ β }

/-- Membership characterization for `Papers.arxiv_2205_12695.ridgeSolutionSet`. -/
@[simp, grind =]
theorem mem_ridgeSolutionSet_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (δ : ℝ) (β : Fin m → ℝ) :
    β ∈ ridgeSolutionSet X y δ ↔ IsMinOn (ridgeRisk X y δ) Set.univ β := by
  rfl

/-- Global minimizer set $\hat{\beta}_p^{\mathrm{adv}}(\delta) = \arg\min_\beta
R_p^{\mathrm{adv}}(\beta; \delta)$ defining the $\ell_p$-adversarial training regularization
path at parameter $\delta$. -/
@[nolint defsWithUnderscore]
def advSolutionSet (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (δ : ℝ) : Set (Fin m → ℝ) :=
  { β : Fin m → ℝ | IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β }

/-- Membership characterization for `Papers.arxiv_2205_12695.advSolutionSet`. -/
@[simp, grind =]
theorem mem_advSolutionSet_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (δ : ℝ) (β : Fin m → ℝ) :
    β ∈ advSolutionSet p X y δ ↔
      IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β := by
  rfl

/-- Exact algebraic relation between $\ell_\infty$-adversarial risk and Lasso risk for
$\delta \ge 0$ and $n \ge 1$:
$R_\infty^{\mathrm{adv}}(\beta; \delta) - R^{\mathrm{lasso}}(\beta; \delta) =
\frac{2\delta}{n} \|\beta\|_1 \|y - X\beta\|_1 + \delta^2 \|\beta\|_1^2 - \delta \|\beta\|_1$. -/
theorem linfAdvRisk_eq_lassoRisk_add {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk ⊤ X y δ β =
      lassoRisk X y δ β +
        ((2 * δ / (n : ℝ)) * ‖WithLp.toLp 1 β‖ * ‖WithLp.toLp 1 (y - X *ᵥ β)‖ +
          δ ^ 2 * ‖WithLp.toLp 1 β‖ ^ 2 - δ * ‖WithLp.toLp 1 β‖) := by
  rw [empiricalAdvRisk_eq_mse_add_cross_add_pen ENNReal.HolderConjugate.top_one X y hδ β,
    lassoRisk_def, PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  ring

/-- Exact algebraic relation between $\ell_2$-adversarial risk and Ridge risk at penalty $\delta^2$
for $\delta \ge 0$ and $n \ge 1$:
$R_2^{\mathrm{adv}}(\beta; \delta) = R^{\mathrm{ridge}}(\beta; \delta^2) +
\frac{2\delta}{n} \|\beta\|_2 \|y - X\beta\|_1$. -/
theorem l2AdvRisk_eq_ridgeRisk_add {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk 2 X y δ β =
      ridgeRisk X y (δ ^ 2) β +
        (2 * δ / (n : ℝ)) * ‖WithLp.toLp 2 β‖ * ‖WithLp.toLp 1 (y - X *ᵥ β)‖ := by
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
  rw [empiricalAdvRisk_eq_mse_add_cross_add_pen hpq X y hδ β, ridgeRisk_def,
    PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  ring

/-- Explicit multi-feature example demonstrating that $\ell_\infty$-adversarial training produces
sparse solutions with a genuinely active coordinate and an exact zero coordinate: on the
$1 \times 2$ design matrix $X = \begin{bmatrix} 3 & 1 \end{bmatrix}$ with response $y = (3)$ and
disturbance radius $\delta = 1$, the sparse vector $\hat{\beta} = (1, 0)$ is the unique global
minimizer of `ProbabilityTheory.empiricalAdvRisk ⊤ X y δ`. -/
theorem exists_sparse_linfAdv_minimizer :
    ∃ (X : Matrix (Fin 1) (Fin 2) ℝ) (y : Fin 1 → ℝ) (δ : ℝ) (βHat : Fin 2 → ℝ),
      0 < δ ∧ X 0 0 ≠ 0 ∧ X 0 1 ≠ 0 ∧ βHat 0 ≠ 0 ∧ βHat 1 = 0 ∧
        IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ βHat ∧
        ∀ β : Fin 2 → ℝ,
          IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ β → β = βHat := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 3 else 1
  let y : Fin 1 → ℝ := fun _ ↦ 3
  let βHat : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have heval : ∀ β : Fin 2 → ℝ,
      ProbabilityTheory.empiricalAdvRisk ⊤ X y 1 β =
        (|3 - (3 * β 0 + β 1)| + (|β 0| + |β 1|)) ^ 2 := by
    intro β
    rw [linfDualFormulation X y (by norm_num) β, Fin.sum_univ_one,
      PiLp.norm_eq_of_L1 (β := fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
    have hmul : (X *ᵥ β) 0 = 3 * β 0 + β 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [X]
    rw [hmul]
    simp [y, Real.norm_eq_abs]
  have hval_hat : ProbabilityTheory.empiricalAdvRisk ⊤ X y 1 βHat = 1 := by
    rw [heval βHat]
    simp [βHat]
  have hstrict : ∀ β : Fin 2 → ℝ, β ≠ βHat →
      1 < ProbabilityTheory.empiricalAdvRisk ⊤ X y 1 β := by
    intro β hne
    rw [heval β]
    let r : ℝ := 3 - (3 * β 0 + β 1)
    have htri : 3 ≤ |r| + 3 * |β 0| + |β 1| := by
      have hr : r ≤ |r| := le_abs_self r
      have hb0 : β 0 ≤ |β 0| := le_abs_self (β 0)
      have hb1 : β 1 ≤ |β 1| := le_abs_self (β 1)
      dsimp [r] at hr
      linarith
    have hpos : 0 < |r| + |β 1| := by
      by_cases hβ1 : β 1 = 0
      · have hβ0 : β 0 ≠ 1 := by
          intro h0
          apply hne
          ext j
          fin_cases j <;> simp [βHat, h0, hβ1]
        have hr_ne : r ≠ 0 := by
          dsimp [r]
          intro hr0
          apply hβ0
          linarith
        linarith [abs_pos.mpr hr_ne, abs_nonneg (β 1)]
      · linarith [abs_nonneg r, abs_pos.mpr hβ1]
    have hgt1 : 1 < |r| + (|β 0| + |β 1|) := by linarith
    have hsq := pow_lt_pow_left₀ hgt1 (by norm_num) (by norm_num : 2 ≠ 0)
    simpa only [one_pow] using hsq
  have hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y 1) Set.univ βHat := by
    rw [isMinOn_iff]
    intro β _
    rw [hval_hat]
    by_cases h : β = βHat
    · rw [h, hval_hat]
    · exact (hstrict β h).le
  refine ⟨X, y, 1, βHat, by norm_num, by simp [X], by simp [X], by simp [βHat], by simp [βHat],
    hmin, fun β hβ ↦ ?_⟩
  by_contra hne
  have hle : ProbabilityTheory.empiricalAdvRisk ⊤ X y 1 β ≤ 1 :=
    (hβ (Set.mem_univ βHat)).trans_eq hval_hat
  exact (hstrict β hne).not_ge hle

end PenalizedObjectives

/-! ### 3. Worst-Case Robust Linear Regression Equivalence (Proposition 3) -/

section RobustEquivalence

/-- Closed-form attainment of the worst-case Euclidean residual norm over the sample-wise
$\ell_p$-ball `ProbabilityTheory.rowLpUncertaintySet` for every Hölder conjugate pair
$p, q \in [1, \infty]$ and radius $\delta \ge 0$. -/
theorem isGreatest_robustLinearRisk_rowLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    IsGreatest
      ((fun Δ : Matrix (Fin n) (Fin m) ℝ ↦ ‖WithLp.toLp 2 (y - (X + Δ) *ᵥ β)‖) ''
        ProbabilityTheory.rowLpUncertaintySet p δ)
      (√(∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2)) := by
  classical
  have hnorm2 : ∀ Δ : Matrix (Fin n) (Fin m) ℝ,
      ‖WithLp.toLp 2 (y - (X + Δ) *ᵥ β)‖ =
        √(∑ i : Fin n, (y i - dotProduct (X i + Δ i) β) ^ 2) := by
    intro Δ
    rw [PiLp.norm_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  refine ⟨?_, ?_⟩
  · have hrow : ∀ i : Fin n, ∃ dx : WithLp p (Fin m → ℝ),
        ‖dx‖ ≤ δ ∧
          (y i - dotProduct (X i + dx.ofLp) β) ^ 2 =
            (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2 := by
      intro i
      obtain ⟨dx, hdx_mem, hdx_eq⟩ :=
        (ProbabilityTheory.isGreatest_advPerturbation hpq (X i) β (y i) hδ).1
      rw [mem_closedBall_zero_iff] at hdx_mem
      exact ⟨dx, hdx_mem, hdx_eq⟩
    choose dx hdx_norm hdx_eq using hrow
    let Δ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (dx i).ofLp j
    refine ⟨Δ, ?_, ?_⟩
    · rw [ProbabilityTheory.mem_rowLpUncertaintySet_iff]
      intro i
      have hrow_eq : WithLp.toLp p (Δ i) = dx i := by
        apply PiLp.ext
        intro j
        rw [PiLp.toLp_apply]
        dsimp [Δ]
      rw [hrow_eq]
      exact hdx_norm i
    · dsimp only
      rw [hnorm2]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hrow_ofLp : Δ i = (dx i).ofLp := by
        ext j
        dsimp [Δ]
      rw [hrow_ofLp]
      exact hdx_eq i
  · rintro _ ⟨Δ, hΔ, rfl⟩
    rw [ProbabilityTheory.mem_rowLpUncertaintySet_iff] at hΔ
    dsimp only
    rw [hnorm2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hmem : WithLp.toLp p (Δ i) ∈ Metric.closedBall (0 : WithLp p (Fin m → ℝ)) δ := by
      rw [mem_closedBall_zero_iff]
      exact hΔ i
    exact (ProbabilityTheory.isGreatest_advPerturbation hpq (X i) β (y i) hδ).2 ⟨_, hmem, rfl⟩

/-- Closed-form evaluation of `ProbabilityTheory.robustLinearRisk` over the sample-wise
$\ell_p$ row uncertainty set `ProbabilityTheory.rowLpUncertaintySet`. -/
theorem robustLinearRisk_rowLp_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.rowLpUncertaintySet p δ) β =
      √(∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) := by
  rw [ProbabilityTheory.robustLinearRisk_def]
  exact (isGreatest_robustLinearRisk_rowLp hpq X y hδ β).csSup_eq

/-- Exact quadratic identity connecting empirical $\ell_p$-adversarial risk and sample-wise
worst-case robust linear risk:
$R_p^{\mathrm{adv}}(\beta; \delta) = \frac{1}{n} R^{\mathrm{robust}}(\beta;
\mathcal{R}_p(\delta))^2$. -/
theorem empiricalAdvRisk_eq_sq_robustLinearRisk (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : Fin m → ℝ) :
    ProbabilityTheory.empiricalAdvRisk p X y δ β =
      (ProbabilityTheory.robustLinearRisk X y
        (ProbabilityTheory.rowLpUncertaintySet p δ) β) ^ 2 / (n : ℝ) := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  rw [ProbabilityTheory.empiricalAdvRisk_eq_dual hpq X y hδ β,
    ProbabilityTheory.dualAdvRisk_def, Fintype.card_fin, robustLinearRisk_rowLp_eq hpq X y hδ β,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- Equality of global minimizer sets between worst-case robust linear regression over the
feature-wise Euclidean column uncertainty set $\mathcal{C}_2(\delta)$ and Square-Root Lasso
for every $\delta \ge 0$ and $n \ge 1$. -/
theorem robustTraining_colL2_eq_sqrtLasso {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    { β : Fin m → ℝ |
        IsMinOn (ProbabilityTheory.robustLinearRisk X y
          (ProbabilityTheory.colL2UncertaintySet δ)) Set.univ β } =
      { β : Fin m → ℝ | IsMinOn (ProbabilityTheory.sqrtLassoObj X y δ) Set.univ β } := by
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  exact ProbabilityTheory.setOf_isMinOn_robustLinearRisk_colL2_eq X y hδ

/-- Equality of global minimizer sets between worst-case robust linear regression over the
sample-wise $\ell_p$ row uncertainty set $\mathcal{R}_p(\delta)$ and sample-wise empirical
$\ell_p$-adversarial training via strict monotonicity of $z \mapsto z^2 / n$ on $[0, \infty)$. -/
theorem robustTraining_rowLp_eq_advRisk (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    { β : Fin m → ℝ |
        IsMinOn (ProbabilityTheory.robustLinearRisk X y
          (ProbabilityTheory.rowLpUncertaintySet p δ)) Set.univ β } =
      { β : Fin m → ℝ |
        IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β } := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  ext β
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isMinOn_iff, isMinOn_iff]
  simp only [Set.mem_univ, forall_true_left,
    empiricalAdvRisk_eq_sq_robustLinearRisk p X y hδ]
  refine forall_congr' fun β' ↦ ?_
  have hβ : 0 ≤ ProbabilityTheory.robustLinearRisk X y
      (ProbabilityTheory.rowLpUncertaintySet p δ) β :=
    ProbabilityTheory.robustLinearRisk_nonneg _ _ _ _
  have hβ' : 0 ≤ ProbabilityTheory.robustLinearRisk X y
      (ProbabilityTheory.rowLpUncertaintySet p δ) β' :=
    ProbabilityTheory.robustLinearRisk_nonneg _ _ _ _
  constructor
  · intro h
    exact div_le_div_of_nonneg_right (by gcongr) hn.le
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h hn.le
    rw [div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at hmul
    by_contra! hlt
    nlinarith

/-- Combined equivalence between robust linear regression over column-wise and sample-wise
uncertainty sets, Square-Root Lasso, and $\ell_p$-adversarial training. -/
theorem robustTraining_advtrain (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ({ β : Fin m → ℝ |
        IsMinOn (ProbabilityTheory.robustLinearRisk X y
          (ProbabilityTheory.colL2UncertaintySet δ)) Set.univ β } =
      { β : Fin m → ℝ | IsMinOn (ProbabilityTheory.sqrtLassoObj X y δ) Set.univ β }) ∧
    ({ β : Fin m → ℝ |
        IsMinOn (ProbabilityTheory.robustLinearRisk X y
          (ProbabilityTheory.rowLpUncertaintySet p δ)) Set.univ β } =
      { β : Fin m → ℝ |
        IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β }) :=
  ⟨robustTraining_colL2_eq_sqrtLasso X y hδ, robustTraining_rowLp_eq_advRisk p X y hδ⟩

/-- Global convexity of `ProbabilityTheory.robustLinearRisk` over the sample-wise $\ell_p$ row
uncertainty set $\mathcal{R}_p(\delta)$ for every $p \in [1, \infty]$ and $\delta \ge 0$. -/
theorem convexOn_robustLinearRisk_rowLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ
      (ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.rowLpUncertaintySet p δ)) := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  let f : Fin n → (Fin m → ℝ) → ℝ := fun i β ↦ |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖
  have hf_nonneg : ∀ i β, 0 ≤ f i β := fun i β ↦
    add_nonneg (abs_nonneg _) (mul_nonneg hδ (norm_nonneg _))
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := by
    intro i
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Matrix.mulVecLin X)
    let A : (Fin m → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin m → ℝ) (y i) - L.toAffineMap
    have hres : ConvexOn ℝ Set.univ (fun β : Fin m → ℝ ↦ |y i - (X *ᵥ β) i|) := by
      have hcomp := (convexOn_univ_norm (E := ℝ)).comp_affineMap A
      rw [Set.preimage_univ] at hcomp
      refine hcomp.congr fun β _ ↦ ?_
      simp [A, L, Real.norm_eq_abs]
    have hpen : ConvexOn ℝ Set.univ (fun β : Fin m → ℝ ↦ δ * ‖WithLp.toLp q β‖) :=
      ((convexOn_univ_norm (E := WithLp q (Fin m → ℝ))).comp_linearMap
        (WithLp.linearEquiv q ℝ (Fin m → ℝ)).symm.toLinearMap).smul hδ
    exact hres.add hpen
  have hnorm_eq : ∀ β : Fin m → ℝ,
      ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.rowLpUncertaintySet p δ) β =
        ‖WithLp.toLp 2 (fun i ↦ f i β)‖ := by
    intro β
    rw [robustLinearRisk_rowLp_eq hpq X y hδ β, PiLp.norm_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  rw [hnorm_eq, hnorm_eq, hnorm_eq]
  have hle_vec :
      ‖WithLp.toLp 2 (fun i ↦ f i (a • β₁ + b • β₂))‖ ≤
        ‖a • WithLp.toLp 2 (fun i ↦ f i β₁) + b • WithLp.toLp 2 (fun i ↦ f i β₂)‖ := by
    rw [PiLp.norm_eq_of_L2 (β := fun _ : Fin n ↦ ℝ), PiLp.norm_eq_of_L2 (β := fun _ : Fin n ↦ ℝ)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hi := (hf_conv i).2 (Set.mem_univ β₁) (Set.mem_univ β₂) ha hb hab
    exact pow_le_pow_left₀ (hf_nonneg i _) hi 2
  refine hle_vec.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [smul_eq_mul, le_rfl]

/-- Concrete non-diagonal `Fin 2 × Fin 3` witness evaluating Square-Root Lasso, column-wise and
row-wise robust linear risks, empirical and dual adversarial risks, Lasso, and Ridge objectives on a
full-support design matrix with nonzero parameter vector, nonzero response vector, and positive
perturbation radius. -/
theorem exists_formulation_witness :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (β : Fin 3 → ℝ) (δ : ℝ),
      X 0 1 ≠ 0 ∧ X 1 0 ≠ 0 ∧ y ≠ 0 ∧ β ≠ 0 ∧ 0 < δ ∧
        ProbabilityTheory.sqrtLassoObj X y δ β = 18 ∧
        ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.colL2UncertaintySet δ) β = 18 ∧
        ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.rowLpUncertaintySet 2 δ) β = 17 ∧
        ProbabilityTheory.empiricalAdvRisk 2 X y δ β = 289 / 2 ∧
        ProbabilityTheory.dualAdvRisk 2 X y δ β = 289 / 2 ∧
        ProbabilityTheory.empiricalAdvRisk ⊤ X y δ β = 389 / 2 ∧
        ProbabilityTheory.dualAdvRisk 1 X y δ β = 389 / 2 ∧
        lassoRisk X y δ β = 179 / 2 ∧
        ridgeRisk X y δ β = 187 / 2 := by
  let X : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then 2 else 1) else (if j = 1 then 1 else 2)
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 12 else 20
  let β : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else 2
  refine ⟨X, y, β, 1, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · simp [X]
  · simp [X]
  · intro h
    have h0 := congrFun h 0
    simp [y] at h0
  · intro h
    have h0 := congrFun h 0
    simp [β] at h0
  · have hmul0 : (X *ᵥ β) 0 = 7 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [X, β]
      norm_num
    have hmul1 : (X *ᵥ β) 1 = 8 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [X, β]
      norm_num
    have hres2 : ‖WithLp.toLp 2 (y - X *ᵥ β)‖ = 13 := by
      rw [PiLp.norm_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
      simp only [Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp [y]
      rw [hmul0, hmul1]
      norm_num
      rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbeta1 : ‖WithLp.toLp 1 β‖ = 5 := by
      rw [PiLp.norm_eq_of_L1 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three]
      dsimp [β]
      norm_num
    have hbeta2 : ‖WithLp.toLp 2 β‖ = 3 := by
      rw [PiLp.norm_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three]
      dsimp [β]
      norm_num
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt : ProbabilityTheory.sqrtLassoObj X y 1 β = 18 := by
      rw [ProbabilityTheory.sqrtLassoObj_def, hres2, hbeta1]
      norm_num
    have hfeat :
        ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.colL2UncertaintySet 1) β =
          18 := by
      rw [ProbabilityTheory.robustLinearRisk_colL2_eq_sqrtLassoObj X y (by norm_num) β, hsqrt]
    have hpq2 : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
    have hsamp2 :
        ProbabilityTheory.robustLinearRisk X y (ProbabilityTheory.rowLpUncertaintySet 2 1) β =
          17 := by
      rw [robustLinearRisk_rowLp_eq hpq2 X y (by norm_num) β, Fin.sum_univ_two, hbeta2, hmul0,
        hmul1]
      dsimp [y]
      norm_num
      rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdual2 : ProbabilityTheory.dualAdvRisk 2 X y 1 β = 289 / 2 := by
      rw [ProbabilityTheory.dualAdvRisk_def, Fintype.card_fin, Fin.sum_univ_two, hbeta2, hmul0,
        hmul1]
      dsimp [y]
      norm_num
    have hadv2 : ProbabilityTheory.empiricalAdvRisk 2 X y 1 β = 289 / 2 := by
      rw [ProbabilityTheory.empiricalAdvRisk_eq_dual hpq2 X y (by norm_num) β, hdual2]
    have hdual1 : ProbabilityTheory.dualAdvRisk 1 X y 1 β = 389 / 2 := by
      rw [ProbabilityTheory.dualAdvRisk_def, Fintype.card_fin, Fin.sum_univ_two, hbeta1, hmul0,
        hmul1]
      dsimp [y]
      norm_num
    have hlinf : ProbabilityTheory.empiricalAdvRisk ⊤ X y 1 β = 389 / 2 := by
      rw [ProbabilityTheory.empiricalAdvRisk_eq_dual ENNReal.HolderConjugate.top_one X y
        (by norm_num) β, hdual1]
    have hlasso : lassoRisk X y 1 β = 179 / 2 := by
      rw [lassoRisk_def, Fin.sum_univ_two, hbeta1, hmul0, hmul1]
      dsimp [y]
      norm_num
    have hridge : ridgeRisk X y 1 β = 187 / 2 := by
      rw [ridgeRisk_def, Fin.sum_univ_two, hbeta2, hmul0, hmul1]
      dsimp [y]
      norm_num
    exact ⟨hsqrt, hfeat, hsamp2, hadv2, hdual2, hlinf, hdual1, hlasso, hridge⟩

end RobustEquivalence

end Papers.arxiv_2205_12695

end
