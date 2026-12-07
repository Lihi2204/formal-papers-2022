module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "On a High-Precision Method for Studying Attractors of
Dynamical Systems and Systems of Explosive Type", arXiv:2206.08195 (v3),
https://arxiv.org/abs/2206.08195, https://doi.org/10.3390/math10081207.
Original paper copyright (c) 2022 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2206_08195.Defs

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The FGBFI Power-Series Method and Convergence Theory

Formalization of the FGBFI power-series expansion, radius estimate, convergence, ODE
satisfaction, uniqueness, and geometric remainder bound in Section 2 of Alexander N. Pchelintsev,
"On a High-Precision Method for Studying Attractors of Dynamical Systems and Systems of Explosive
Type" (`arXiv:2206.08195v3`):

1. **Recursive Taylor coefficients**: `fgbfiPsi`, structural recursion
   `fgbfiCoeff`, and growth bound `‖ϒ_i‖ ≤ h₂(ϒ₀) ^ i` (`norm_fgbfiCoeff_le_pow`).
2. **Guaranteed convergence region**: step
   bound `fgbfiH2` and `fgbfiTau`, power series `fgbfiSeries` with `HasFPowerSeriesOnBall` and
   `AnalyticAt` on `(-r, r)`, exact termwise ODE solution (`hasDerivAt_fgbfiSeries`), local
   uniqueness (`eq_fgbfiSeries_of_isQuadraticODESolOn`), geometric tail truncation bound
   (`norm_fgbfiSeries_sub_partialSum_le`), and stopping-criterion existence
   (`exists_fgbfi_stopping_index`).

## Main declarations

- `Papers.arxiv_2206_08195.fgbfiPsi`, `Papers.arxiv_2206_08195.fgbfiCoeff`: recursive FGBFI
  series terms.
- `Papers.arxiv_2206_08195.fgbfiH1`, `Papers.arxiv_2206_08195.fgbfiH2`,
  `Papers.arxiv_2206_08195.fgbfiTau`: step-size bound formulas.
- `Papers.arxiv_2206_08195.norm_fgbfiCoeff_le_pow`: induction coefficient bound
  `‖ϒ_i‖ ≤ h₂(ϒ₀) ^ i`.
- `Papers.arxiv_2206_08195.fgbfiSeries`, `Papers.arxiv_2206_08195.fgbfiPartialSum`,
  `Papers.arxiv_2206_08195.hasFPowerSeriesOnBall_fgbfiSeries`,
  `Papers.arxiv_2206_08195.hasDerivAt_fgbfiSeries`,
  `Papers.arxiv_2206_08195.eq_fgbfiSeries_of_isQuadraticODESolOn`,
  `Papers.arxiv_2206_08195.norm_fgbfiSeries_sub_partialSum_le`,
  `Papers.arxiv_2206_08195.exists_fgbfi_stopping_index`: convergence, ODE satisfaction,
  uniqueness, truncation error, and stopping index existence.

## Source correspondence

- Section 2:
  `fgbfiPsi`, `fgbfiCoeff`, `fgbfiH1`, `fgbfiH2`, `fgbfiTau`, `norm_fgbfiCoeff_le_pow`,
  `fgbfiSeries`, `hasDerivAt_fgbfiSeries`, `eq_fgbfiSeries_of_isQuadraticODESolOn`,
  `norm_fgbfiSeries_sub_partialSum_le`, `exists_fgbfi_stopping_index`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_08195

/-! ### 1. Recursive Taylor Coefficients and Majorant Bounds -/

section Coefficients

variable {n : ℕ}

/-- Quadratic Cauchy-product coefficient vector `Ψ_i` with `p`-th component
`∑ j ∈ Finset.range (i + 1), ⟪(S.q p).toEuclideanLin (a j), a (i - j)⟫_ℝ`. -/
def fgbfiPsi (S : QuadraticODE n) (a : ℕ → EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun p : Fin n ↦
    ∑ j ∈ Finset.range (i + 1), ⟪(S.q p).toEuclideanLin (a j), a (i - j)⟫_ℝ

/-- Defining formula for `fgbfiPsi`. -/
theorem fgbfiPsi_def (S : QuadraticODE n) (a : ℕ → EuclideanSpace ℝ (Fin n)) :
    fgbfiPsi S a = fun i ↦ WithLp.toLp 2 fun p : Fin n ↦
      ∑ j ∈ Finset.range (i + 1), ⟪(S.q p).toEuclideanLin (a j), a (i - j)⟫_ℝ :=
  rfl

/-- Coordinate evaluation of `fgbfiPsi`. -/
@[simp]
theorem fgbfiPsi_apply_coord (S : QuadraticODE n) (a : ℕ → EuclideanSpace ℝ (Fin n))
    (i : ℕ) (p : Fin n) :
    fgbfiPsi S a i p = ∑ j ∈ Finset.range (i + 1), ⟪(S.q p).toEuclideanLin (a j), a (i - j)⟫_ℝ :=
  rfl

/-- At `i = 0`, `fgbfiPsi S a 0` equals the quadratic nonlinearity `S.phi (a 0)`. -/
@[simp]
theorem fgbfiPsi_zero (S : QuadraticODE n) (a : ℕ → EuclideanSpace ℝ (Fin n)) :
    fgbfiPsi S a 0 = S.phi (a 0) := by
  ext p
  simp

/-- Norm bound `‖Ψ_i‖ ≤ μ ∑_{j=0}^i ‖a_j‖ ‖a_{i - j}‖`. -/
theorem norm_fgbfiPsi_le (S : QuadraticODE n) (a : ℕ → EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    ‖fgbfiPsi S a i‖ ≤ S.mu * ∑ j ∈ Finset.range (i + 1), ‖a j‖ * ‖a (i - j)‖ := by
  set C : ℝ := ∑ j ∈ Finset.range (i + 1), ‖a j‖ * ‖a (i - j)‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcoord : ∀ p : Fin n,
      ‖fgbfiPsi S a i p‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖ * C := by
    intro p
    rw [Real.norm_eq_abs, fgbfiPsi_apply_coord]
    calc
      |∑ j ∈ Finset.range (i + 1), ⟪(S.q p).toEuclideanLin (a j), a (i - j)⟫_ℝ|
          ≤ ∑ j ∈ Finset.range (i + 1), |⟪(S.q p).toEuclideanLin (a j), a (i - j)⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (i + 1),
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖ * ‖a j‖ * ‖a (i - j)‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_inner_toEuclideanLin_le (S.q p) (a j) (a (i - j))
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖ * C := by
        simp only [C, Finset.mul_sum, mul_assoc]
  have hsum : ‖fgbfiPsi S a i‖ ≤ ∑ p : Fin n, ‖fgbfiPsi S a i p‖ := by
    have hsq : ‖fgbfiPsi S a i‖ ^ 2 ≤ (∑ p : Fin n, ‖fgbfiPsi S a i p‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsq
  refine hsum.trans ?_
  calc
    ∑ p : Fin n, ‖fgbfiPsi S a i p‖
        ≤ ∑ p : Fin n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q p)‖ * C :=
      Finset.sum_le_sum fun p _ ↦ hcoord p
    _ ≤ ∑ _p : Fin n,
          ((Finset.univ.sup fun q : Fin n ↦
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q q)‖₊ : ℝ≥0) : ℝ) * C := by
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ hC_nn
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun q : Fin n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S.q q)‖₊)
          (Finset.mem_univ p))
    _ = S.mu * C := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, QuadraticODE.mu_def, mul_assoc]

/-- Recursive FGBFI power-series coefficient `ϒ_i` starting at `ϒ_0 = x₀`. -/
def fgbfiCoeff (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => S.eval x₀
  | i + 2 =>
    ((i + 2 : ℝ)⁻¹) •
      (S.b1.toEuclideanLin (fgbfiCoeff S x₀ (i + 1)) +
        WithLp.toLp 2 fun p : Fin n ↦
          ∑ j : Fin (i + 2), ⟪(S.q p).toEuclideanLin (fgbfiCoeff S x₀ j.1),
            fgbfiCoeff S x₀ (i + 1 - j.1)⟫_ℝ)
termination_by i => i
decreasing_by
  · omega
  · exact j.isLt
  · omega

/-- Zeroth FGBFI coefficient `ϒ_0 = x₀`. -/
@[simp]
theorem fgbfiCoeff_zero (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiCoeff S x₀ 0 = x₀ := by
  simp [fgbfiCoeff]

/-- First FGBFI coefficient `ϒ_1 = B₀ + B₁ x₀ + φ(x₀)`. -/
theorem fgbfiCoeff_one (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiCoeff S x₀ 1 = S.eval x₀ := by
  simp [fgbfiCoeff]

/-- Expanded formula `ϒ_1 = B₀ + B₁ ϒ_0 + Ψ_0`. -/
theorem fgbfiCoeff_one_eq (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiCoeff S x₀ 1 =
      S.b0 + S.b1.toEuclideanLin (fgbfiCoeff S x₀ 0) + fgbfiPsi S (fgbfiCoeff S x₀) 0 := by
  rw [fgbfiCoeff_one, fgbfiPsi_zero, fgbfiCoeff_zero, QuadraticODE.eval_eq]

/-- Higher FGBFI coefficient recursion `ϒ_{i+1} = (B₁ ϒ_i + Ψ_i) / (i + 1)` for `i ≥ 1`. -/
theorem fgbfiCoeff_succ_of_pos (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {i : ℕ} (hi : 0 < i) :
    fgbfiCoeff S x₀ (i + 1) =
      ((i + 1 : ℝ)⁻¹) •
        (S.b1.toEuclideanLin (fgbfiCoeff S x₀ i) + fgbfiPsi S (fgbfiCoeff S x₀) i) := by
  rcases i with _ | m
  · exact absurd hi (Nat.not_lt_zero 0)
  · simp only [fgbfiCoeff]
    have hpsi :
        (WithLp.toLp 2 fun p : Fin n ↦
          ∑ j : Fin (m + 2), ⟪(S.q p).toEuclideanLin (fgbfiCoeff S x₀ j.1),
            fgbfiCoeff S x₀ (m + 1 - j.1)⟫_ℝ) =
          fgbfiPsi S (fgbfiCoeff S x₀) (m + 1) := by
      ext p
      rw [fgbfiPsi_apply_coord, Finset.sum_range]
    rw [hpsi, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]

/-- Unified termwise ODE coefficient relation `(i + 1) • ϒ_{i+1} = (if i = 0 then B₀ else 0) +
B₁ ϒ_i + Ψ_i` for every `i : ℕ`. -/
theorem nsmul_fgbfiCoeff_succ (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    (i + 1) • fgbfiCoeff S x₀ (i + 1) =
      (if i = 0 then S.b0 else 0) + S.b1.toEuclideanLin (fgbfiCoeff S x₀ i) +
        fgbfiPsi S (fgbfiCoeff S x₀) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa [one_smul] using fgbfiCoeff_one_eq S x₀
  · rw [fgbfiCoeff_succ_of_pos S x₀ hi, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add,
      Nat.cast_one]
    have hne : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hne, one_smul]
    simp [hi.ne']

end Coefficients

/-! ### 2. Convergence Radius Estimates and Induction Growth Bound -/

section RadiusEstimate

variable {n : ℕ}

/-- Initial-norm helper `‖x₀‖`. -/
def fgbfiH1 (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x₀‖

/-- Defining formula for `fgbfiH1`. -/
theorem fgbfiH1_def : fgbfiH1 (n := n) = fun x₀ ↦ ‖x₀‖ := rfl

/-- Pointwise evaluation of `fgbfiH1`. -/
@[simp]
theorem fgbfiH1_apply (x₀ : EuclideanSpace ℝ (Fin n)) : fgbfiH1 x₀ = ‖x₀‖ := rfl

/-- Majorant base constant controlling `‖fgbfiCoeff S x₀ i‖ ≤ fgbfiH2 S x₀ ^ i`. -/
def fgbfiH2 (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 1 < fgbfiH1 x₀ then
    ‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * fgbfiH1 x₀ +
      S.mu * fgbfiH1 x₀ ^ 2
  else
    ‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu

/-- Defining formula for `fgbfiH2`. -/
theorem fgbfiH2_def (S : QuadraticODE n) :
    fgbfiH2 S = fun x₀ ↦
      if 1 < fgbfiH1 x₀ then
        ‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * fgbfiH1 x₀ +
          S.mu * fgbfiH1 x₀ ^ 2
      else
        ‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu :=
  rfl

/-- Evaluation of `fgbfiH2` when `1 < ‖x₀‖`. -/
theorem fgbfiH2_of_one_lt (S : QuadraticODE n) {x₀ : EuclideanSpace ℝ (Fin n)} (hx : 1 < ‖x₀‖) :
    fgbfiH2 S x₀ =
      ‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * ‖x₀‖ +
        S.mu * ‖x₀‖ ^ 2 := by
  simp [fgbfiH2, hx]

/-- Evaluation of `fgbfiH2` when `‖x₀‖ ≤ 1`. -/
theorem fgbfiH2_of_le_one (S : QuadraticODE n) {x₀ : EuclideanSpace ℝ (Fin n)} (hx : ‖x₀‖ ≤ 1) :
    fgbfiH2 S x₀ = ‖S.b0‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu := by
  simp [fgbfiH2, not_lt.mpr hx]

/-- Nonnegativity of `fgbfiH2 S x₀`. -/
theorem fgbfiH2_nonneg (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fgbfiH2 S x₀ := by
  have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
  have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
  have hmu : 0 ≤ S.mu := S.mu_nonneg
  have hx : 0 ≤ ‖x₀‖ := norm_nonneg _
  by_cases h : 1 < ‖x₀‖
  · rw [fgbfiH2_of_one_lt S h]
    positivity
  · rw [fgbfiH2_of_le_one S (not_lt.mp h)]
    positivity

/-- Monotonicity of `fgbfiH2 S` along norm upper bounds `‖x‖ ≤ max R 1`. -/
theorem fgbfiH2_le_of_norm_le (S : QuadraticODE n) {x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : ‖x‖ ≤ R) :
    fgbfiH2 S x ≤
      ‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * max R 1 +
        S.mu * (max R 1) ^ 2 := by
  have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
  have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
  have hmu : 0 ≤ S.mu := S.mu_nonneg
  have hR1 : 1 ≤ max R 1 := le_max_right R 1
  have hx1 : ‖x‖ ≤ max R 1 := hx.trans (le_max_left R 1)
  by_cases h : 1 < ‖x‖
  · rw [fgbfiH2_of_one_lt S h]
    gcongr
  · rw [fgbfiH2_of_le_one S (not_lt.mp h)]
    have hsq : 1 ≤ (max R 1) ^ 2 := by nlinarith
    nlinarith

/-- Guaranteed step-size estimate `1 / (fgbfiH2 S x₀ + δ)`. -/
def fgbfiTau (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  1 / (fgbfiH2 S x₀ + δ)

/-- Defining formula for `fgbfiTau`. -/
theorem fgbfiTau_def (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiTau S x₀ = fun δ ↦ 1 / (fgbfiH2 S x₀ + δ) :=
  rfl

/-- Evaluation formula for `fgbfiTau`. -/
@[simp]
theorem fgbfiTau_apply (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    fgbfiTau S x₀ δ = 1 / (fgbfiH2 S x₀ + δ) :=
  rfl

/-- Strict positivity of `fgbfiTau S x₀ δ` whenever `0 < δ`. -/
theorem fgbfiTau_pos (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    0 < fgbfiTau S x₀ δ := by
  rw [fgbfiTau_apply]
  exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos (fgbfiH2_nonneg S x₀) hδ)

/-- On the guaranteed convergence interval, `fgbfiTau S x₀ δ * fgbfiH2 S x₀ < 1`. -/
theorem fgbfiTau_mul_fgbfiH2_lt_one (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ) :
    fgbfiTau S x₀ δ * fgbfiH2 S x₀ < 1 := by
  rw [fgbfiTau_apply, one_div, inv_mul_eq_div, div_lt_one (by linarith [fgbfiH2_nonneg S x₀])]
  linarith

/-- Uniform positive lower bound on `fgbfiTau S x δ` for `x ∈ closedBall 0 R`. -/
theorem fgbfiTau_ge_of_mem_closedBall (S : QuadraticODE n) {R δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    1 / (‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * max R 1 +
      S.mu * (max R 1) ^ 2 + δ) ≤ fgbfiTau S x δ := by
  rw [mem_closedBall_zero_iff] at hx
  have hle := fgbfiH2_le_of_norm_le S hx
  rw [fgbfiTau_apply]
  exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (fgbfiH2_nonneg S x) hδ) (by linarith)

private lemma linear_plus_mu_max_le_fgbfiH2 (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu * max ‖x₀‖ 1 ≤ fgbfiH2 S x₀ := by
  have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
  have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
  have hmu : 0 ≤ S.mu := S.mu_nonneg
  have hx : 0 ≤ ‖x₀‖ := norm_nonneg _
  by_cases h : 1 < ‖x₀‖
  · rw [fgbfiH2_of_one_lt S h, max_eq_left h.le]
    nlinarith
  · have hle : ‖x₀‖ ≤ 1 := not_lt.mp h
    rw [fgbfiH2_of_le_one S hle, max_eq_right hle, mul_one]
    linarith

/-- Inductive norm bound on FGBFI power-series coefficients: for every `i ≥ 1`,
`‖fgbfiCoeff S x₀ i‖ ≤ fgbfiH2 S x₀ ^ i`. -/
theorem norm_fgbfiCoeff_le_pow (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ {i : ℕ}, 1 ≤ i → ‖fgbfiCoeff S x₀ i‖ ≤ fgbfiH2 S x₀ ^ i
  | 0, hi => absurd hi (by decide)
  | 1, _ => by
    rw [fgbfiCoeff_one, pow_one]
    have hnorm := S.norm_eval_le x₀
    have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
    have hmu : 0 ≤ S.mu := S.mu_nonneg
    have hx : 0 ≤ ‖x₀‖ := norm_nonneg _
    by_cases h : 1 < ‖x₀‖
    · rw [fgbfiH2_of_one_lt S h]
      nlinarith
    · have hle : ‖x₀‖ ≤ 1 := not_lt.mp h
      rw [fgbfiH2_of_le_one S hle]
      have hxsq : ‖x₀‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith
  | i + 2, _ => by
    have hIH : ∀ j : ℕ, 1 ≤ j → j ≤ i + 1 → ‖fgbfiCoeff S x₀ j‖ ≤ fgbfiH2 S x₀ ^ j :=
      fun j hj1 _ ↦ norm_fgbfiCoeff_le_pow S x₀ hj1
    have hsucc := fgbfiCoeff_succ_of_pos S x₀ (Nat.succ_pos i)
    have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
    have hmu : 0 ≤ S.mu := S.mu_nonneg
    have h2_nn : 0 ≤ fgbfiH2 S x₀ := fgbfiH2_nonneg S x₀
    have hx_le : ‖x₀‖ ≤ max ‖x₀‖ 1 := le_max_left _ _
    have hone_le : (1 : ℝ) ≤ max ‖x₀‖ 1 := le_max_right _ _
    have hmax_nn : 0 ≤ max ‖x₀‖ 1 := zero_le_one.trans hone_le
    have hsum_range :
        ∑ j ∈ Finset.range (i + 2), ‖fgbfiCoeff S x₀ j‖ * ‖fgbfiCoeff S x₀ (i + 1 - j)‖ ≤
          (2 * max ‖x₀‖ 1 + (i : ℝ)) * fgbfiH2 S x₀ ^ (i + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : ‖fgbfiCoeff S x₀ 0‖ * ‖fgbfiCoeff S x₀ (i + 1 - 0)‖ ≤
          max ‖x₀‖ 1 * fgbfiH2 S x₀ ^ (i + 1) := by
        rw [Nat.sub_zero, fgbfiCoeff_zero]
        exact mul_le_mul hx_le (hIH (i + 1) (Nat.succ_pos i) le_rfl) (norm_nonneg _) hmax_nn
      have hlast : ‖fgbfiCoeff S x₀ (i + 1)‖ * ‖fgbfiCoeff S x₀ (i + 1 - (i + 1))‖ ≤
          max ‖x₀‖ 1 * fgbfiH2 S x₀ ^ (i + 1) := by
        rw [Nat.sub_self, fgbfiCoeff_zero, mul_comm]
        exact mul_le_mul hx_le (hIH (i + 1) (Nat.succ_pos i) le_rfl) (norm_nonneg _) hmax_nn
      have hmid :
          ∑ j ∈ Finset.range i,
            ‖fgbfiCoeff S x₀ (j + 1)‖ * ‖fgbfiCoeff S x₀ (i + 1 - (j + 1))‖ ≤
              (i : ℝ) * fgbfiH2 S x₀ ^ (i + 1) := by
        calc
          ∑ j ∈ Finset.range i,
              ‖fgbfiCoeff S x₀ (j + 1)‖ * ‖fgbfiCoeff S x₀ (i + 1 - (j + 1))‖
              ≤ ∑ _j ∈ Finset.range i, fgbfiH2 S x₀ ^ (i + 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hji : j < i := Finset.mem_range.mp hj
            have h1 := hIH (j + 1) (Nat.succ_pos j) (by omega)
            have h2 := hIH (i + 1 - (j + 1)) (by omega) (by omega)
            have hexp : fgbfiH2 S x₀ ^ (j + 1) * fgbfiH2 S x₀ ^ (i + 1 - (j + 1)) =
                fgbfiH2 S x₀ ^ (i + 1) := by
              rw [← pow_add]
              congr 1
              omega
            rw [← hexp]
            exact mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg h2_nn _)
          _ = (i : ℝ) * fgbfiH2 S x₀ ^ (i + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have hb1_norm :
        ‖S.b1.toEuclideanLin (fgbfiCoeff S x₀ (i + 1))‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ * fgbfiH2 S x₀ ^ (i + 1) := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hIH (i + 1) (Nat.succ_pos i) le_rfl) hb1)
    have hpsi_norm :
        ‖fgbfiPsi S (fgbfiCoeff S x₀) (i + 1)‖ ≤
          S.mu * ((2 * max ‖x₀‖ 1 + (i : ℝ)) * fgbfiH2 S x₀ ^ (i + 1)) :=
      (norm_fgbfiPsi_le S (fgbfiCoeff S x₀) (i + 1)).trans
        (mul_le_mul_of_nonneg_left hsum_range hmu)
    have htot :
        ‖S.b1.toEuclideanLin (fgbfiCoeff S x₀ (i + 1)) +
            fgbfiPsi S (fgbfiCoeff S x₀) (i + 1)‖ ≤
          ((i : ℝ) + 2) * fgbfiH2 S x₀ ^ (i + 2) := by
      have hstep1 :
          ‖S.b1.toEuclideanLin (fgbfiCoeff S x₀ (i + 1)) +
              fgbfiPsi S (fgbfiCoeff S x₀) (i + 1)‖ ≤
            (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ +
              S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ))) * fgbfiH2 S x₀ ^ (i + 1) := by
        refine (norm_add_le _ _).trans ?_
        linarith
      have hfac :
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ)) ≤
            ((i : ℝ) + 2) * fgbfiH2 S x₀ := by
        have hmu_term :
            S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ)) ≤ ((i : ℝ) + 2) * (S.mu * max ‖x₀‖ 1) := by
          have : S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ)) ≤
              S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ) * max ‖x₀‖ 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hmu
            nlinarith [hone_le]
          linarith
        have hb1_term :
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ ≤
              ((i : ℝ) + 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := by
          have : (1 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
          nlinarith
        have hcomb := linear_plus_mu_max_le_fgbfiH2 S x₀
        have hi2 : (0 : ℝ) ≤ (i : ℝ) + 2 := by positivity
        calc
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ))
              ≤ ((i : ℝ) + 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ +
                  ((i : ℝ) + 2) * (S.mu * max ‖x₀‖ 1) := add_le_add hb1_term hmu_term
          _ = ((i : ℝ) + 2) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + S.mu * max ‖x₀‖ 1) := by
              ring
          _ ≤ ((i : ℝ) + 2) * fgbfiH2 S x₀ := mul_le_mul_of_nonneg_left hcomb hi2
      calc
        ‖S.b1.toEuclideanLin (fgbfiCoeff S x₀ (i + 1)) +
            fgbfiPsi S (fgbfiCoeff S x₀) (i + 1)‖
            ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ +
                S.mu * (2 * max ‖x₀‖ 1 + (i : ℝ))) * fgbfiH2 S x₀ ^ (i + 1) := hstep1
        _ ≤ (((i : ℝ) + 2) * fgbfiH2 S x₀) * fgbfiH2 S x₀ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right hfac (pow_nonneg h2_nn _)
        _ = ((i : ℝ) + 2) * fgbfiH2 S x₀ ^ (i + 2) := by ring
    have hinv_nn : 0 ≤ (((i + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
    rw [hsucc, norm_smul, Real.norm_of_nonneg hinv_nn]
    have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    calc
      (((i + 1 : ℕ) : ℝ) + 1)⁻¹ *
          ‖S.b1.toEuclideanLin (fgbfiCoeff S x₀ (i + 1)) +
            fgbfiPsi S (fgbfiCoeff S x₀) (i + 1)‖
          ≤ ((i : ℝ) + 2)⁻¹ * (((i : ℝ) + 2) * fgbfiH2 S x₀ ^ (i + 2)) := by
        rw [show (((i + 1 : ℕ) : ℝ) + 1) = (i : ℝ) + 2 by push_cast; ring]
        exact mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hpos.le)
      _ = fgbfiH2 S x₀ ^ (i + 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
termination_by i => i

end RadiusEstimate

/-! ### 3. Power-Series Solution, Analyticity, ODE Verification, and Truncation Bound -/

section PowerSeries

variable {n : ℕ}

/-- Power-series local solution `∑' i, t ^ i • fgbfiCoeff S x₀ i`. -/
def fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑' i : ℕ, t ^ i • fgbfiCoeff S x₀ i

/-- Defining formula for `fgbfiSeries`. -/
theorem fgbfiSeries_def (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiSeries S x₀ = fun t ↦ ∑' i : ℕ, t ^ i • fgbfiCoeff S x₀ i :=
  rfl

/-- At `t = 0`, `fgbfiSeries S x₀ 0 = x₀`. -/
@[simp]
theorem fgbfiSeries_zero (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiSeries S x₀ 0 = x₀ := by
  rw [fgbfiSeries, tsum_eq_single 0]
  · simp
  · intro i hi
    rw [zero_pow hi, zero_smul]

/-- Finite partial sum `∑_{i=0}^N t ^ i • fgbfiCoeff S x₀ i` of the FGBFI series. -/
def fgbfiPartialSum (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (N : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.range (N + 1), t ^ i • fgbfiCoeff S x₀ i

/-- Defining formula for `fgbfiPartialSum`. -/
theorem fgbfiPartialSum_def (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    fgbfiPartialSum S x₀ N = fun t ↦ ∑ i ∈ Finset.range (N + 1), t ^ i • fgbfiCoeff S x₀ i :=
  rfl

/-- At `t = 0`, every partial sum evaluates to `x₀`. -/
@[simp]
theorem fgbfiPartialSum_zero (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    fgbfiPartialSum S x₀ N 0 = x₀ := by
  rw [fgbfiPartialSum, Finset.sum_range_succ']
  simp

/-- Norm summability of the FGBFI series whenever `|t| * h₂(x₀) < 1`. -/
theorem summable_norm_fgbfiCoeff_mul_pow (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : |t| * fgbfiH2 S x₀ < 1) :
    Summable (fun i : ℕ ↦ ‖t ^ i • fgbfiCoeff S x₀ i‖) := by
  have hq_nn : 0 ≤ |t| * fgbfiH2 S x₀ := mul_nonneg (abs_nonneg t) (fgbfiH2_nonneg S x₀)
  have hgeom : Summable (fun i : ℕ ↦ max ‖x₀‖ 1 * (|t| * fgbfiH2 S x₀) ^ i) :=
    (summable_geometric_of_lt_one hq_nn ht).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · calc
      |t| ^ i * ‖fgbfiCoeff S x₀ i‖
          ≤ |t| ^ i * fgbfiH2 S x₀ ^ i :=
        mul_le_mul_of_nonneg_left (norm_fgbfiCoeff_le_pow S x₀ (Nat.pos_of_ne_zero hi))
          (pow_nonneg (abs_nonneg t) i)
      _ = 1 * (|t| * fgbfiH2 S x₀) ^ i := by rw [one_mul, mul_pow]
      _ ≤ max ‖x₀‖ 1 * (|t| * fgbfiH2 S x₀) ^ i :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq_nn i)

/-- Summability of `fgbfiSeries S x₀ t` whenever `|t| * h₂(x₀) < 1`. -/
theorem summable_fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : |t| * fgbfiH2 S x₀ < 1) :
    Summable (fun i : ℕ ↦ t ^ i • fgbfiCoeff S x₀ i) :=
  (summable_norm_fgbfiCoeff_mul_pow S x₀ ht).of_norm

/-- Formal multilinear series `∑ i, ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (ϒ_i)` associated
with `fgbfiCoeff S x₀`. -/
def fgbfiFormalSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    FormalMultilinearSeries ℝ ℝ (EuclideanSpace ℝ (Fin n)) :=
  fun i ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (fgbfiCoeff S x₀ i)

/-- Defining formula for `fgbfiFormalSeries`. -/
theorem fgbfiFormalSeries_def (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgbfiFormalSeries S x₀ =
      fun i ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (fgbfiCoeff S x₀ i) :=
  rfl

/-- Sum of `fgbfiFormalSeries S x₀` at `t` equals `fgbfiSeries S x₀ t`. -/
theorem fgbfiFormalSeries_sum_eq (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    (fgbfiFormalSeries S x₀).sum t = fgbfiSeries S x₀ t := by
  simp only [FormalMultilinearSeries.sum, fgbfiFormalSeries_def,
    ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin, fgbfiSeries]

private lemma lt_inv_enorm_fgbfiH2_of_mul_lt_one (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : |t| * fgbfiH2 S x₀ < 1) :
    ‖t‖ₑ < (‖fgbfiH2 S x₀‖ₑ)⁻¹ := by
  rcases eq_or_lt_of_le (fgbfiH2_nonneg S x₀) with h0 | hpos
  · rw [← h0, eNorm_zero, ENNReal.inv_zero]
    exact eNorm_lt_top
  · have hlt_real : |t| < (fgbfiH2 S x₀)⁻¹ := by
      rw [← one_div, lt_div_iff₀ hpos]
      exact ht
    have hcoe_h2 : ‖fgbfiH2 S x₀‖ₑ = (‖fgbfiH2 S x₀‖₊ : ℝ≥0∞) := rfl
    have hcoe_t : ‖t‖ₑ = (‖t‖₊ : ℝ≥0∞) := rfl
    have hne : ‖fgbfiH2 S x₀‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hpos.ne'
    rw [hcoe_t, hcoe_h2, ← ENNReal.coe_inv hne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      NNReal.coe_inv, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_of_nonneg hpos.le]
    exact hlt_real

private lemma fgbfiFormalSeries_radius_ge (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (‖fgbfiH2 S x₀‖ₑ)⁻¹ ≤ (fgbfiFormalSeries S x₀).radius := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨r, hcr, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hr_nn : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hmul : (r : ℝ) * fgbfiH2 S x₀ < 1 := by
    rcases eq_or_lt_of_le (fgbfiH2_nonneg S x₀) with h0 | hpos
    · simp [← h0]
    · have hcoe : ‖fgbfiH2 S x₀‖ₑ = (‖fgbfiH2 S x₀‖₊ : ℝ≥0∞) := rfl
      have hne : ‖fgbfiH2 S x₀‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hpos.ne'
      rw [hcoe, ← ENNReal.coe_inv hne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
        NNReal.coe_inv, coe_nnNorm, Real.norm_of_nonneg hpos.le] at hr_lt
      rw [← one_div, lt_div_iff₀ hpos] at hr_lt
      exact hr_lt
  have hsum_norm : Summable (fun i : ℕ ↦ ‖fgbfiFormalSeries S x₀ i‖ * (r : ℝ) ^ i) := by
    have hsum := summable_norm_fgbfiCoeff_mul_pow S x₀ (t := (r : ℝ))
      (by simpa [abs_of_nonneg hr_nn] using hmul)
    refine hsum.congr fun i ↦ ?_
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hr_nn, fgbfiFormalSeries_def]
    simp [mul_comm]
  exact hcr.trans_le ((fgbfiFormalSeries S x₀).le_radius_of_summable_norm hsum_norm)

/-- `fgbfiSeries S x₀` has a convergent formal power series on the open ball of radius
`(‖fgbfiH2 S x₀‖ₑ)⁻¹` centered at `0`. -/
theorem hasFPowerSeriesOnBall_fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFPowerSeriesOnBall (fgbfiSeries S x₀) (fgbfiFormalSeries S x₀) 0 (‖fgbfiH2 S x₀‖ₑ)⁻¹ := by
  have hr_pos : 0 < (‖fgbfiH2 S x₀‖ₑ)⁻¹ := ENNReal.inv_pos.mpr eNorm_ne_top
  refine ((fgbfiFormalSeries S x₀).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hr_pos (fgbfiFormalSeries_radius_ge S x₀))).mono hr_pos
    (fgbfiFormalSeries_radius_ge S x₀) |>.congr fun t _ ↦ fgbfiFormalSeries_sum_eq S x₀ t

/-- Real-analyticity of `fgbfiSeries S x₀` whenever `|t| * fgbfiH2 S x₀ < 1`. -/
theorem analyticAt_fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : |t| * fgbfiH2 S x₀ < 1) :
    AnalyticAt ℝ (fgbfiSeries S x₀) t := by
  refine (hasFPowerSeriesOnBall_fgbfiSeries S x₀).analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right]
  exact lt_inv_enorm_fgbfiH2_of_mul_lt_one S x₀ ht

/-- Real-analyticity of `fgbfiSeries S x₀` at any `t` satisfying `|t| ≤ fgbfiTau S x₀ δ` (with
`0 < δ`). -/
theorem analyticAt_fgbfiSeries_of_abs_le (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ fgbfiTau S x₀ δ) :
    AnalyticAt ℝ (fgbfiSeries S x₀) t :=
  analyticAt_fgbfiSeries S x₀
    ((mul_le_mul_of_nonneg_right ht (fgbfiH2_nonneg S x₀)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one S x₀ hδ))

private lemma hasDerivAt_fgbfiSeries_derivSum (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : |t| * fgbfiH2 S x₀ < 1) :
    ∃ d : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fgbfiSeries S x₀) d t ∧
        HasSum (fun i : ℕ ↦ t ^ i • ((if i = 0 then S.b0 else 0) +
          S.b1.toEuclideanLin (fgbfiCoeff S x₀ i) + fgbfiPsi S (fgbfiCoeff S x₀) i)) d := by
  set h₂ : ℝ := fgbfiH2 S x₀
  have hh2_nn : 0 ≤ h₂ := fgbfiH2_nonneg S x₀
  set r : ℝ := if h₂ = 0 then |t| + 1 else (|t| + h₂⁻¹) / 2
  have hr_pos : 0 < r := by
    by_cases h0 : h₂ = 0
    · simp only [r, h0, ↓reduceIte]; positivity
    · have hh2_pos : 0 < h₂ := lt_of_le_of_ne hh2_nn (Ne.symm h0)
      simp only [r, h0, ↓reduceIte]; linarith [abs_nonneg t, inv_pos.mpr hh2_pos]
  have ht_lt_r : |t| < r := by
    by_cases h0 : h₂ = 0
    · simp only [r, h0, ↓reduceIte]; linarith
    · have hh2_pos : 0 < h₂ := lt_of_le_of_ne hh2_nn (Ne.symm h0)
      have ht_inv : |t| < h₂⁻¹ := by rw [← one_div, lt_div_iff₀ hh2_pos]; exact ht
      simp only [r, h0, ↓reduceIte]; linarith
  have hr_mul : r * h₂ < 1 := by
    by_cases h0 : h₂ = 0
    · simp [h0]
    · have hh2_pos : 0 < h₂ := lt_of_le_of_ne hh2_nn (Ne.symm h0)
      have hinv : h₂⁻¹ * h₂ = 1 := inv_mul_cancel₀ hh2_pos.ne'
      simp only [r, h0, ↓reduceIte]; nlinarith
  let g : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun i y ↦ y ^ i • fgbfiCoeff S x₀ i
  let g' : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun i y ↦
    match i with
    | 0 => 0
    | m + 1 => (((m + 1 : ℕ) : ℝ) * y ^ m) • fgbfiCoeff S x₀ (m + 1)
  let u : ℕ → ℝ := fun i ↦
    match i with
    | 0 => 0
    | m + 1 => h₂ * (((m + 1 : ℕ) : ℝ) * (r * h₂) ^ m)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hq_nn : 0 ≤ r * h₂ := mul_nonneg hr_pos.le hh2_nn
    have hq_norm : ‖r * h₂‖ < 1 := by simpa [Real.norm_of_nonneg hq_nn] using hr_mul
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable
    have h2 := summable_geometric_of_lt_one hq_nn hr_mul
    refine ((h1.add h2).mul_left h₂).congr fun m ↦ ?_
    dsimp only [u]; push_cast; ring
  have hg : ∀ i y, y ∈ Ioo (-r) r → HasDerivAt (g i) (g' i y) y := by
    intro i y _
    rcases i with _ | m
    · simpa [g, g'] using hasDerivAt_const y (fgbfiCoeff S x₀ 0)
    · simpa [g, g'] using (hasDerivAt_pow (m + 1) y).smul_const (fgbfiCoeff S x₀ (m + 1))
  have hg' : ∀ i y, y ∈ Ioo (-r) r → ‖g' i y‖ ≤ u i := by
    intro i y hy
    rcases i with _ | m
    · simp [g', u]
    · have hy_abs : |y| ≤ r := (abs_lt.mpr hy).le
      have hcoeff : ‖fgbfiCoeff S x₀ (m + 1)‖ ≤ h₂ ^ (m + 1) :=
        norm_fgbfiCoeff_le_pow S x₀ (Nat.succ_pos m)
      have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      dsimp only [g', u]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm_nn, abs_pow]
      calc ((m + 1 : ℕ) : ℝ) * |y| ^ m * ‖fgbfiCoeff S x₀ (m + 1)‖
          ≤ ((m + 1 : ℕ) : ℝ) * r ^ m * h₂ ^ (m + 1) := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_abs m) hm_nn)
            hcoeff (norm_nonneg _) (by positivity)
        _ = h₂ * (((m + 1 : ℕ) : ℝ) * (r * h₂) ^ m) := by rw [pow_succ, mul_pow]; ring
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have ht_mem : t ∈ Ioo (-r) r := abs_lt.mp ht_lt_r
  have hg0 : Summable (fun i : ℕ ↦ g i 0) :=
    summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by simp [g, zero_pow (by simpa using hi)]
  have hderiv : HasDerivAt (fgbfiSeries S x₀) (∑' i : ℕ, g' i t) t := by
    simpa only [fgbfiSeries_def] using
      hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0_mem hg0 ht_mem
  have hsummable_g' : Summable (fun i : ℕ ↦ g' i t) :=
    .of_norm_bounded hu fun i ↦ hg' i t ht_mem
  have htsum_shift : (∑' i : ℕ, g' i t) =
      ∑' m : ℕ, t ^ m • ((m + 1) • fgbfiCoeff S x₀ (m + 1)) := by
    rw [hsummable_g'.tsum_eq_zero_add]
    simp only [g', zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (t ^ m)]
  have hsummable_shift : Summable (fun m : ℕ ↦ t ^ m • ((m + 1) • fgbfiCoeff S x₀ (m + 1))) := by
    refine ((summable_nat_add_iff 1).mpr hsummable_g').congr fun m ↦ ?_
    dsimp only [g']; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (t ^ m)]
  refine ⟨∑' i : ℕ, g' i t, hderiv, ?_⟩
  rw [htsum_shift]
  exact hsummable_shift.hasSum.congr_fun fun m ↦ by rw [nsmul_fgbfiCoeff_succ S x₀ m]

private lemma fgbfiSeries_coord_hasSum (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : |t| * fgbfiH2 S x₀ < 1) (j : Fin n) :
    Summable (fun i : ℕ ↦ ‖t ^ i * fgbfiCoeff S x₀ i j‖) ∧
      (∑' i : ℕ, t ^ i * fgbfiCoeff S x₀ i j) = fgbfiSeries S x₀ t j := by
  have hsum_x := summable_norm_fgbfiCoeff_mul_pow S x₀ ht
  have hsum_coord : Summable (fun i : ℕ ↦ ‖t ^ i * fgbfiCoeff S x₀ i j‖) := by
    refine hsum_x.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (fgbfiCoeff S x₀ i) j) (abs_nonneg _)
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  have hproj : ∀ v : EuclideanSpace ℝ (Fin n), proj v = v j := fun _ ↦ rfl
  have htsum := (proj.hasSum hsum_x.of_norm.hasSum).tsum_eq
  refine ⟨hsum_coord, ?_⟩
  rw [fgbfiSeries, ← hproj (∑' i : ℕ, t ^ i • fgbfiCoeff S x₀ i), ← htsum]
  refine tsum_congr fun i ↦ ?_
  rw [hproj, PiLp.smul_apply, smul_eq_mul]

private lemma fgbfiPsi_hasSum_phi_coord (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : |t| * fgbfiH2 S x₀ < 1) (q : Fin n) :
    HasSum (fun m : ℕ ↦ t ^ m * fgbfiPsi S (fgbfiCoeff S x₀) m q)
      (S.phi (fgbfiSeries S x₀ t) q) := by
  have hterm_eq : ∀ m : ℕ,
      t ^ m * fgbfiPsi S (fgbfiCoeff S x₀) m q =
        ∑ k : Fin n, ∑ l : Fin n,
          S.q q k l * ∑ j ∈ Finset.range (m + 1),
            (t ^ j * fgbfiCoeff S x₀ j l) * (t ^ (m - j) * fgbfiCoeff S x₀ (m - j) k) := by
    intro m
    rw [fgbfiPsi_apply_coord, Finset.mul_sum]
    have hswap :
        ∑ j ∈ Finset.range (m + 1),
            t ^ m * ⟪(S.q q).toEuclideanLin (fgbfiCoeff S x₀ j),
              fgbfiCoeff S x₀ (m - j)⟫_ℝ =
          ∑ j ∈ Finset.range (m + 1), ∑ k : Fin n, ∑ l : Fin n,
            S.q q k l *
              ((t ^ j * fgbfiCoeff S x₀ j l) * (t ^ (m - j) * fgbfiCoeff S x₀ (m - j) k)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : t ^ m = t ^ j * t ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply', conj_trivial, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
        Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hpow]
      ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum]
  have hs :
      HasSum (fun m : ℕ ↦ ∑ k : Fin n, ∑ l : Fin n,
          S.q q k l * ∑ j ∈ Finset.range (m + 1),
            (t ^ j * fgbfiCoeff S x₀ j l) * (t ^ (m - j) * fgbfiCoeff S x₀ (m - j) k))
        (S.phi (fgbfiSeries S x₀ t) q) := by
    rw [S.phi_coord]
    refine hasSum_sum fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine hasSum_sum fun l _ ↦ ?_
    have hl := fgbfiSeries_coord_hasSum S x₀ ht l
    have hk := fgbfiSeries_coord_hasSum S x₀ ht k
    have hprod := (hasSum_sum_range_mul_of_summable_norm hl.1 hk.1).mul_left (S.q q k l)
    rw [hl.2, hk.2] at hprod
    rwa [← mul_assoc] at hprod
  exact hs.congr_fun fun m ↦ hterm_eq m

/-- Termwise derivative and Cauchy-product verification that `fgbfiSeries S x₀` solves the
quadratic ODE `X' = S.eval X` whenever `|t| * fgbfiH2 S x₀ < 1`. -/
theorem hasDerivAt_fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : |t| * fgbfiH2 S x₀ < 1) :
    HasDerivAt (fgbfiSeries S x₀) (S.eval (fgbfiSeries S x₀ t)) t := by
  obtain ⟨d, hderiv_p, hhasSum_d⟩ := hasDerivAt_fgbfiSeries_derivSum S x₀ ht
  have hsum_x : Summable (fun i : ℕ ↦ t ^ i • fgbfiCoeff S x₀ i) :=
    summable_fgbfiSeries S x₀ ht
  have hsum_lin : HasSum (fun i : ℕ ↦ t ^ i • S.b1.toEuclideanLin (fgbfiCoeff S x₀ i))
      (S.b1.toEuclideanLin (fgbfiSeries S x₀ t)) := by
    have hclm := (Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1).hasSum hsum_x.hasSum
    have heq : (Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1) (∑' i : ℕ, t ^ i • fgbfiCoeff S x₀ i) =
        S.b1.toEuclideanLin (fgbfiSeries S x₀ t) := by
      rw [Matrix.toEuclideanCLM_apply]
      rfl
    rw [heq] at hclm
    refine hclm.congr_fun fun i ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, LinearMap.map_smul]
  have hsum_b0 : HasSum (fun i : ℕ ↦ t ^ i • (if i = 0 then S.b0 else 0)) S.b0 := by
    simpa using hasSum_single (f := fun i : ℕ ↦ t ^ i • (if i = 0 then S.b0 else 0)) 0
      fun i hi ↦ by simp [hi]
  have hsum_phi : HasSum (fun m : ℕ ↦ t ^ m • fgbfiPsi S (fgbfiCoeff S x₀) m)
      (S.phi (fgbfiSeries S x₀ t)) := by
    let toLpCLM : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
    have htoLp : ∀ f : Fin n → ℝ, toLpCLM f = WithLp.toLp 2 f := fun _ ↦ rfl
    have hp : HasSum (fun m : ℕ ↦ fun q : Fin n ↦ t ^ m * fgbfiPsi S (fgbfiCoeff S x₀) m q)
        (fun q : Fin n ↦ S.phi (fgbfiSeries S x₀ t) q) :=
      Pi.hasSum.mpr fun q ↦ fgbfiPsi_hasSum_phi_coord S x₀ ht q
    have hphi_eq : toLpCLM (fun q : Fin n ↦ S.phi (fgbfiSeries S x₀ t) q) =
        S.phi (fgbfiSeries S x₀ t) := by
      ext q; rfl
    rw [← hphi_eq]
    refine (toLpCLM.hasSum hp).congr_fun fun m ↦ ?_
    ext q
    rw [htoLp, PiLp.smul_apply, smul_eq_mul]
  have hsum_rhs :
      HasSum (fun i : ℕ ↦ t ^ i • ((if i = 0 then S.b0 else 0) +
          S.b1.toEuclideanLin (fgbfiCoeff S x₀ i) + fgbfiPsi S (fgbfiCoeff S x₀) i))
        (S.eval (fgbfiSeries S x₀ t)) := by
    have hsum_add := (hsum_b0.add hsum_lin).add hsum_phi
    have hlim : S.b0 + S.b1.toEuclideanLin (fgbfiSeries S x₀ t) + S.phi (fgbfiSeries S x₀ t) =
        S.eval (fgbfiSeries S x₀ t) := (QuadraticODE.eval_eq S _).symm
    rw [hlim] at hsum_add
    refine hsum_add.congr_fun fun i ↦ ?_
    rw [smul_add, smul_add]
  exact hderiv_p.congr_deriv (hhasSum_d.unique hsum_rhs)

/-- On `[t₀ - fgbfiTau S x₀ δ, t₀ + fgbfiTau S x₀ δ]` (with `0 < δ`), the shifted FGBFI series
`t ↦ fgbfiSeries S x₀ (t - t₀)` is a two-sided solution to `S`. -/
theorem isQuadraticODESolAt_fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {t₀ δ : ℝ} (hδ : 0 < δ) :
    IsQuadraticODESolAt S (fun t ↦ fgbfiSeries S x₀ (t - t₀))
      (Icc (t₀ - fgbfiTau S x₀ δ) (t₀ + fgbfiTau S x₀ δ)) := by
  intro t ht
  have habs : |t - t₀| ≤ fgbfiTau S x₀ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmul : |t - t₀| * fgbfiH2 S x₀ < 1 :=
    (mul_le_mul_of_nonneg_right habs (fgbfiH2_nonneg S x₀)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one S x₀ hδ)
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_fgbfiSeries S x₀ hmul).scomp t hsub

/-- On `[t₀ - τ(x₀), t₀ + τ(x₀)]`, the shifted FGBFI series solves `S` within the interval. -/
theorem isQuadraticODESolOn_fgbfiSeries (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {t₀ δ : ℝ} (hδ : 0 < δ) :
    IsQuadraticODESolOn S (fun t ↦ fgbfiSeries S x₀ (t - t₀))
      (Icc (t₀ - fgbfiTau S x₀ δ) (t₀ + fgbfiTau S x₀ δ)) :=
  fun t ht ↦ (isQuadraticODESolAt_fgbfiSeries S x₀ hδ t ht).hasDerivWithinAt

/-- Local uniqueness: any `IsQuadraticODESolOn` solution `X` on `[a, b]` contained in
`[t₀ - τ(x₀), t₀ + τ(x₀)]` with `X t₀ = x₀` equals `t ↦ fgbfiSeries S x₀ (t - t₀)` on `[a, b]`. -/
theorem eq_fgbfiSeries_of_isQuadraticODESolOn (S : QuadraticODE n)
    {X : ℝ → EuclideanSpace ℝ (Fin n)} {a b t₀ δ : ℝ}
    (hδ : 0 < δ) (ht₀ : t₀ ∈ Icc a b)
    (hsub : Icc a b ⊆ Icc (t₀ - fgbfiTau S (X t₀) δ) (t₀ + fgbfiTau S (X t₀) δ))
    (hX : IsQuadraticODESolOn S X (Icc a b)) :
    EqOn X (fun t ↦ fgbfiSeries S (X t₀) (t - t₀)) (Icc a b) := by
  refine ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode ht₀ (by simp)
    (fun t ht ↦ (hX t ht).continuousWithinAt)
    (fun t ht ↦ ((isQuadraticODESolOn_fgbfiSeries S (X t₀) hδ t (hsub ht)).mono
      hsub).continuousWithinAt)
    hX
    (fun t ht ↦ (isQuadraticODESolOn_fgbfiSeries S (X t₀) hδ t (hsub ht)).mono hsub)
    (fun t _ ↦ S.analyticAt_eval (X t))

/-- Truncation error bound for the `N`-th FGBFI partial sum:
`‖fgbfiSeries S x₀ t - fgbfiPartialSum S x₀ N t‖ ≤`
`(|t| * fgbfiH2 S x₀) ^ (N + 1) / (1 - |t| * fgbfiH2 S x₀)`. -/
theorem norm_fgbfiSeries_sub_partialSum_le (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    (N : ℕ) {t : ℝ} (ht : |t| * fgbfiH2 S x₀ < 1) :
    ‖fgbfiSeries S x₀ t - fgbfiPartialSum S x₀ N t‖ ≤
      (|t| * fgbfiH2 S x₀) ^ (N + 1) / (1 - |t| * fgbfiH2 S x₀) := by
  set q : ℝ := |t| * fgbfiH2 S x₀
  have hq_nn : 0 ≤ q := mul_nonneg (abs_nonneg t) (fgbfiH2_nonneg S x₀)
  have hsum : Summable (fun i : ℕ ↦ t ^ i • fgbfiCoeff S x₀ i) :=
    summable_fgbfiSeries S x₀ ht
  have hshift_sum : Summable (fun k : ℕ ↦ t ^ (k + (N + 1)) • fgbfiCoeff S x₀ (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hsum
  have hshift_norm_sum :
      Summable (fun k : ℕ ↦ ‖t ^ (k + (N + 1)) • fgbfiCoeff S x₀ (k + (N + 1))‖) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_norm_fgbfiCoeff_mul_pow S x₀ ht)
  have hdiff : fgbfiSeries S x₀ t - fgbfiPartialSum S x₀ N t =
      ∑' k : ℕ, t ^ (k + (N + 1)) • fgbfiCoeff S x₀ (k + (N + 1)) := by
    rw [fgbfiSeries, fgbfiPartialSum, ← hsum.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  rw [hdiff]
  have hgeom_sum : Summable (fun k : ℕ ↦ q ^ (N + 1) * q ^ k) :=
    (summable_geometric_of_lt_one hq_nn ht).mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖t ^ (k + (N + 1)) • fgbfiCoeff S x₀ (k + (N + 1))‖ ≤ q ^ (N + 1) * q ^ k := by
    intro k
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have hcoeff := norm_fgbfiCoeff_le_pow S x₀ (by omega : 1 ≤ k + (N + 1))
    calc
      |t| ^ (k + (N + 1)) * ‖fgbfiCoeff S x₀ (k + (N + 1))‖
          ≤ |t| ^ (k + (N + 1)) * fgbfiH2 S x₀ ^ (k + (N + 1)) :=
        mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (abs_nonneg t) _)
      _ = q ^ (k + (N + 1)) := by rw [← mul_pow]
      _ = q ^ (N + 1) * q ^ k := by rw [pow_add, mul_comm]
  calc
    ‖∑' k : ℕ, t ^ (k + (N + 1)) • fgbfiCoeff S x₀ (k + (N + 1))‖
        ≤ ∑' k : ℕ, ‖t ^ (k + (N + 1)) • fgbfiCoeff S x₀ (k + (N + 1))‖ :=
      norm_tsum_le_tsum_norm hshift_norm_sum
    _ ≤ ∑' k : ℕ, q ^ (N + 1) * q ^ k := hshift_norm_sum.tsum_le_tsum hterm_le hgeom_sum
    _ = q ^ (N + 1) * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q ^ (N + 1) / (1 - q) := by
      rw [tsum_geometric_of_lt_one hq_nn ht, div_eq_mul_inv]

/-- Stopping criterion: for any `0 < δ`, `0 < epsPw`, and `|Δt| ≤ fgbfiTau S x₀ δ`, there
exists `N ≥ 1` such that every `i ≥ N` satisfies `‖fgbfiCoeff S x₀ i‖ * |Δt| ^ i < epsPw` and
the geometric remainder bound is `< epsPw`. -/
theorem exists_fgbfi_stopping_index (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ epsPw Δt : ℝ} (hδ : 0 < δ) (heps : 0 < epsPw) (hΔt : |Δt| ≤ fgbfiTau S x₀ δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i ≥ N,
      ‖fgbfiCoeff S x₀ i‖ * |Δt| ^ i < epsPw ∧
        (|Δt| * fgbfiH2 S x₀) ^ (i + 1) / (1 - |Δt| * fgbfiH2 S x₀) < epsPw := by
  set q : ℝ := |Δt| * fgbfiH2 S x₀
  have hq_nn : 0 ≤ q := mul_nonneg (abs_nonneg Δt) (fgbfiH2_nonneg S x₀)
  have hq_lt : q < 1 :=
    (mul_le_mul_of_nonneg_right hΔt (fgbfiH2_nonneg S x₀)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one S x₀ hδ)
  have htend1 : Tendsto (fun i : ℕ ↦ q ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  have htend2 : Tendsto (fun i : ℕ ↦ q ^ (i + 1) / (1 - q)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun i : ℕ ↦ q ^ (i + 1)) atTop (𝓝 0) :=
      htend1.comp (tendsto_add_atTop_nat 1)
    simpa [zero_div] using hshift.div_const (1 - q)
  obtain ⟨N₁, hN₁⟩ := (htend1.eventually (gt_mem_nhds heps)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (htend2.eventually (gt_mem_nhds heps)).exists_forall_of_atTop
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun i hi ↦ ⟨?_, ?_⟩⟩
  · have hi1 : 1 ≤ i := le_trans (le_max_left _ _) hi
    have hiN₁ : N₁ ≤ i := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hi
    calc
      ‖fgbfiCoeff S x₀ i‖ * |Δt| ^ i
          ≤ fgbfiH2 S x₀ ^ i * |Δt| ^ i :=
        mul_le_mul_of_nonneg_right (norm_fgbfiCoeff_le_pow S x₀ hi1) (pow_nonneg (abs_nonneg Δt) i)
      _ = q ^ i := by rw [← mul_pow, mul_comm]
      _ < epsPw := hN₁ i hiN₁
  · have hiN₂ : N₂ ≤ i := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hi
    exact hN₂ i hiN₂

end PowerSeries

end Papers.arxiv_2206_08195

end
