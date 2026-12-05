module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, Jorge Arroyo-Esquivel, and
   Juan Gabriel Calvo, "A mathematical model with nonlinear relapse: conditions for a
   forward-backward bifurcation", arXiv:2210.15481 (2022-10-17),
   https://arxiv.org/abs/2210.15481. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import TauCeti.Dynamics.Flow.OfLipschitz

import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Susceptible–Addicted–Reformed Model with Nonlinear Relapse

This module formalizes the deterministic compartmental model of Section 2 and the threshold setup of
Section 3 from *A mathematical model with nonlinear relapse: conditions for a forward-backward
bifurcation* (`arXiv:2210.15481`):

- **Parameters and threshold ratios**: `Papers.arxiv_2210_15481.RelapseParams`,
  next-generation operators `Papers.arxiv_2210_15481.nextGenF`,
  `Papers.arxiv_2210_15481.nextGenV`, basic reproductive number `Papers.arxiv_2210_15481.R0`,
  relapse reproduction number `Papers.arxiv_2210_15481.Rphi`, and exit fraction
  `Papers.arxiv_2210_15481.Rmu`.
- **Reducing factor**: `Papers.arxiv_2210_15481.reducingFactor` and
  `Papers.arxiv_2210_15481.rescaledReducingFactor`, with positivity, `[0, 1]` containment, strict
  antitonicity on `[0, ∞)`, and `C^∞` smoothness.
- **Unscaled and rescaled ODE vector fields**: `Papers.arxiv_2210_15481.unscaledRHS` and
  `Papers.arxiv_2210_15481.rescaledRHS` on `EuclideanSpace ℝ (Fin 3)`, exact scaling equivalence,
  conservation on `ODE.massSimplex (Fin 3) 1`, exponential relaxation of total fraction to `1`,
  boundary inwardness, and Lipschitz bounds on `ODE.boxCube (Fin 3) 0 1`.
- **Global forward simplex flow**: `Papers.arxiv_2210_15481.clampedRescaledRHS` and
  `Papers.arxiv_2210_15481.relapseFlow`, yielding global existence, uniqueness, and forward
  invariance of `ODE.massSimplex (Fin 3) 1` on `[0, ∞)`.
- **Benchmark parameter sets**: `Papers.arxiv_2210_15481.paperFig1Params`,
  `Papers.arxiv_2210_15481.paperFig2Params`, `Papers.arxiv_2210_15481.paperFig3bParams`, and
  nontrivial simplex trajectory witnesses.

## Main declarations

- `Papers.arxiv_2210_15481.RelapseParams`, `Papers.arxiv_2210_15481.RelapseParams.IsNonneg`,
  `Papers.arxiv_2210_15481.nextGenF`, `Papers.arxiv_2210_15481.nextGenV`,
  `Papers.arxiv_2210_15481.R0`, `Papers.arxiv_2210_15481.Rphi`, `Papers.arxiv_2210_15481.Rmu`.
- `Papers.arxiv_2210_15481.reducingFactor`, `Papers.arxiv_2210_15481.rescaledReducingFactor`,
  `Papers.arxiv_2210_15481.strictAntiOn_rescaledReducingFactor`,
  `Papers.arxiv_2210_15481.contDiffOn_rescaledReducingFactor`.
- `Papers.arxiv_2210_15481.unscaledRHS`, `Papers.arxiv_2210_15481.rescaledRHS`,
  `Papers.arxiv_2210_15481.unscaledRHS_eq_smul_rescaledRHS`,
  `Papers.arxiv_2210_15481.hasDerivAt_unscaled_iff_rescaled`,
  `Papers.arxiv_2210_15481.sum_rescaledRHS`, `Papers.arxiv_2210_15481.sum_sub_one_eq_mul_exp`,
  `Papers.arxiv_2210_15481.rescaledRHS_inward`,
  `Papers.arxiv_2210_15481.lipschitzOnWith_rescaledRHS_boxCube`.
- `Papers.arxiv_2210_15481.clampedRescaledRHS`, `Papers.arxiv_2210_15481.relapseFlow`,
  `Papers.arxiv_2210_15481.relapseFlow_mem_massSimplex`,
  `Papers.arxiv_2210_15481.hasDerivWithinAt_relapseFlow`,
  `Papers.arxiv_2210_15481.eqOn_relapseFlow`.
- `Papers.arxiv_2210_15481.paperFig1Params`, `Papers.arxiv_2210_15481.paperFig2Params`,
  `Papers.arxiv_2210_15481.paperFig3bParams`,
  `Papers.arxiv_2210_15481.paperFig2_witness_mem_massSimplex`.

## Source correspondence

- `JBD.tex`, Section :
  - Eq.  (lines 107–109): `Papers.arxiv_2210_15481.reducingFactor`.
  - Eq.  (lines 115–119): `Papers.arxiv_2210_15481.unscaledRHS`.
  - Eq.  &  (lines 121–127): `Papers.arxiv_2210_15481.rescaledRHS`,
    `Papers.arxiv_2210_15481.unscaledRHS_eq_smul_rescaledRHS`,
    `Papers.arxiv_2210_15481.hasDerivAt_unscaled_iff_rescaled`,
    `Papers.arxiv_2210_15481.sum_rescaledRHS`.
  - Eq.  (lines 129–131): `Papers.arxiv_2210_15481.rescaledReducingFactor`,
    `Papers.arxiv_2210_15481.rescaledReducingFactor_mem_Icc`,
    `Papers.arxiv_2210_15481.strictAntiOn_rescaledReducingFactor`.
- `JBD.tex`, Section  setup (lines 157–165,
  209, 239): `Papers.arxiv_2210_15481.nextGenF`, `Papers.arxiv_2210_15481.nextGenV`,
  `Papers.arxiv_2210_15481.R0`, `Papers.arxiv_2210_15481.Rphi`,
  `Papers.arxiv_2210_15481.Rmu`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. Parameters and Reproductive Threshold Ratios -/

/-- Parameter tuple `(β, μ, γ, φ, κ, ν)` of the Susceptible–Addicted–Reformed nonlinear-relapse
model. -/
@[ext]
structure RelapseParams where
  /-- Recruitment (social influence) rate `β`. -/
  β : ℝ
  /-- Natural exit rate `μ`. -/
  μ : ℝ
  /-- Temporary recovery rate `γ`. -/
  γ : ℝ
  /-- Relapse rate `φ` of temporarily reformed individuals. -/
  φ : ℝ
  /-- Cost-of-addiction factor `κ ∈ [0, 1]`. -/
  κ : ℝ
  /-- Mentor willingness factor `ν ∈ [0, 1]` of temporarily reformed individuals. -/
  ν : ℝ

/-- Standing nonnegativity and `[0, 1]` box conditions on `RelapseParams` (`0 ≤ β, γ, φ`, `0 < μ`,
`κ ∈ [0, 1]`, `ν ∈ [0, 1]`). -/
def RelapseParams.IsNonneg (p : RelapseParams) : Prop :=
  0 ≤ p.β ∧ 0 < p.μ ∧ 0 ≤ p.γ ∧ 0 ≤ p.φ ∧ p.κ ∈ Icc 0 1 ∧ p.ν ∈ Icc 0 1

/-- Definitional unfolding of `RelapseParams.IsNonneg`. -/
theorem RelapseParams.isNonneg_def (p : RelapseParams) :
    p.IsNonneg = (0 ≤ p.β ∧ 0 < p.μ ∧ 0 ≤ p.γ ∧ 0 ≤ p.φ ∧ p.κ ∈ Icc 0 1 ∧ p.ν ∈ Icc 0 1) :=
  rfl

/-- Characterization of `RelapseParams.IsNonneg`. -/
@[simp, grind =]
theorem RelapseParams.isNonneg_iff {p : RelapseParams} :
    p.IsNonneg ↔ 0 ≤ p.β ∧ 0 < p.μ ∧ 0 ≤ p.γ ∧ 0 ≤ p.φ ∧ p.κ ∈ Icc 0 1 ∧ p.ν ∈ Icc 0 1 :=
  Iff.rfl

/-- Unscaled reducing factor `g_{κ,ν}(S̃) = κ / (1 + ν * (S̃ / N))` measuring the mentoring
effect of temporarily reformed individuals. -/
def reducingFactor (κ ν N sTilde : ℝ) : ℝ :=
  κ / (1 + ν * (sTilde / N))

/-- Definitional unfolding of `Papers.arxiv_2210_15481.reducingFactor`. -/
theorem reducingFactor_def (κ ν N sTilde : ℝ) :
    reducingFactor κ ν N sTilde = κ / (1 + ν * (sTilde / N)) := rfl

/-- Rescaled reducing factor `g(s̃) = κ / (1 + ν * s̃)` in proportion coordinates. -/
def rescaledReducingFactor (p : RelapseParams) (sTilde : ℝ) : ℝ :=
  p.κ / (1 + p.ν * sTilde)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.rescaledReducingFactor`. -/
theorem rescaledReducingFactor_def (p : RelapseParams) (sTilde : ℝ) :
    rescaledReducingFactor p sTilde = p.κ / (1 + p.ν * sTilde) := rfl

/-- At `s̃ = 0`, `rescaledReducingFactor p 0 = p.κ`. -/
@[simp, grind =]
theorem rescaledReducingFactor_zero (p : RelapseParams) :
    rescaledReducingFactor p 0 = p.κ := by
  simp [rescaledReducingFactor_def]

/-- Rescaling identity: for `N ≠ 0`,
`reducingFactor p.κ p.ν N (N * s̃) = rescaledReducingFactor p s̃`. -/
theorem reducingFactor_mul_eq_rescaled (p : RelapseParams) {N : ℝ} (hN : N ≠ 0) (sTilde : ℝ) :
    reducingFactor p.κ p.ν N (N * sTilde) = rescaledReducingFactor p sTilde := by
  simp only [reducingFactor_def, rescaledReducingFactor_def]
  rw [mul_div_cancel_left₀ sTilde hN]

/-- Equivalence between `reducingFactor` and `rescaledReducingFactor` at `s̃ = S̃ / N`. -/
theorem reducingFactor_eq_rescaled_div (p : RelapseParams) (N sTilde : ℝ) :
    reducingFactor p.κ p.ν N sTilde = rescaledReducingFactor p (sTilde / N) := rfl

/-- Next-generation operator transmission scalar `F = β g(0) = β κ`. -/
def nextGenF (p : RelapseParams) : ℝ :=
  p.β * rescaledReducingFactor p 0

/-- Definitional unfolding of `Papers.arxiv_2210_15481.nextGenF`. -/
theorem nextGenF_def (p : RelapseParams) :
    nextGenF p = p.β * rescaledReducingFactor p 0 := rfl

/-- Simplification `nextGenF p = p.β * p.κ`. -/
@[simp, grind =]
theorem nextGenF_eq (p : RelapseParams) : nextGenF p = p.β * p.κ := by
  rw [nextGenF_def, rescaledReducingFactor_zero]

/-- Next-generation operator removal scalar `V = μ + γ`. -/
def nextGenV (p : RelapseParams) : ℝ :=
  p.μ + p.γ

/-- Definitional unfolding of `Papers.arxiv_2210_15481.nextGenV`. -/
theorem nextGenV_def (p : RelapseParams) : nextGenV p = p.μ + p.γ := rfl

/-- Basic reproductive number `R₀ = (β * κ) / (μ + γ)`. -/
def R0 (p : RelapseParams) : ℝ :=
  (p.β * p.κ) / (p.μ + p.γ)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.R0`. -/
theorem R0_def (p : RelapseParams) : R0 p = (p.β * p.κ) / (p.μ + p.γ) := rfl

/-- Next-generation operator representation `R₀ = F * V⁻¹`. -/
theorem R0_eq_nextGen (p : RelapseParams) : R0 p = nextGenF p * (nextGenV p)⁻¹ := by
  rw [R0_def, nextGenF_eq, nextGenV_def, div_eq_mul_inv]

/-- Relapse reproduction number `R_φ = φ / (μ + γ)`. -/
def Rphi (p : RelapseParams) : ℝ :=
  p.φ / (p.μ + p.γ)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.Rphi`. -/
theorem Rphi_def (p : RelapseParams) : Rphi p = p.φ / (p.μ + p.γ) := rfl

/-- Exit fraction `R_μ = μ / (μ + γ)`. -/
def Rmu (p : RelapseParams) : ℝ :=
  p.μ / (p.μ + p.γ)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.Rmu`. -/
theorem Rmu_def (p : RelapseParams) : Rmu p = p.μ / (p.μ + p.γ) := rfl

section ThresholdLemmas

variable {p : RelapseParams}

/-- When `0 ≤ β, κ, γ` and `0 < μ`, `0 ≤ R₀`. -/
theorem R0_nonneg (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) :
    0 ≤ R0 p := by
  rw [R0_def]
  exact div_nonneg (mul_nonneg hβ hκ) (by linarith)

/-- When `0 < β, κ, μ` and `0 ≤ γ`, `0 < R₀`. -/
theorem R0_pos (hβ : 0 < p.β) (hκ : 0 < p.κ) (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) :
    0 < R0 p := by
  rw [R0_def]
  exact div_pos (mul_pos hβ hκ) (by linarith)

/-- When `0 ≤ φ, γ` and `0 < μ`, `0 ≤ R_φ`. -/
theorem Rphi_nonneg (hφ : 0 ≤ p.φ) (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) : 0 ≤ Rphi p := by
  rw [Rphi_def]
  exact div_nonneg hφ (by linarith)

/-- When `0 < φ, μ` and `0 ≤ γ`, `0 < R_φ`. -/
theorem Rphi_pos (hφ : 0 < p.φ) (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) : 0 < Rphi p := by
  rw [Rphi_def]
  exact div_pos hφ (by linarith)

/-- When `0 < μ` and `0 ≤ γ`, `0 < R_μ` and `R_μ ≤ 1`. -/
theorem Rmu_pos_and_le_one (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) : 0 < Rmu p ∧ Rmu p ≤ 1 := by
  rw [Rmu_def]
  exact ⟨div_pos hμ (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- When `0 < μ` and `0 < γ`, `R_μ ∈ (0, 1)`. -/
theorem Rmu_mem_Ioo (hμ : 0 < p.μ) (hγ : 0 < p.γ) : Rmu p ∈ Ioo 0 1 := by
  rw [Rmu_def]
  exact ⟨div_pos hμ (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Complementary exit ratio `1 - R_μ = γ / (μ + γ)` when `μ + γ ≠ 0`. -/
theorem one_sub_Rmu (hμγ : p.μ + p.γ ≠ 0) : 1 - Rmu p = p.γ / (p.μ + p.γ) := by
  rw [Rmu_def]
  field_simp [hμγ]
  ring

end ThresholdLemmas

/-! ### 2. Analytic Properties of `rescaledReducingFactor` -/

section ReducingFactor

variable {p : RelapseParams}

/-- When `0 ≤ ν` and `0 ≤ s̃`, the denominator `1 + ν * s̃` is at least `1`. -/
theorem one_le_one_add_nu_mul (hν : 0 ≤ p.ν) {sTilde : ℝ} (hs : 0 ≤ sTilde) :
    1 ≤ 1 + p.ν * sTilde := by
  nlinarith

/-- Positivity of `rescaledReducingFactor p s̃` for `0 < κ`, `0 ≤ ν`, `0 ≤ s̃`. -/
theorem rescaledReducingFactor_pos (hκ : 0 < p.κ) (hν : 0 ≤ p.ν) {sTilde : ℝ}
    (hs : 0 ≤ sTilde) : 0 < rescaledReducingFactor p sTilde := by
  rw [rescaledReducingFactor_def]
  exact div_pos hκ (by linarith [one_le_one_add_nu_mul hν hs])

/-- When `κ ∈ [0, 1]`, `0 ≤ ν`, and `0 ≤ s̃`, `rescaledReducingFactor p s̃ ∈ [0, 1]`. -/
theorem rescaledReducingFactor_mem_Icc (hκ : p.κ ∈ Icc 0 1) (hν : 0 ≤ p.ν) {sTilde : ℝ}
    (hs : 0 ≤ sTilde) : rescaledReducingFactor p sTilde ∈ Icc 0 1 := by
  rw [rescaledReducingFactor_def]
  have hden : 1 ≤ 1 + p.ν * sTilde := one_le_one_add_nu_mul hν hs
  refine ⟨div_nonneg hκ.1 (by linarith), ?_⟩
  exact (div_le_one (by linarith)).2 (hκ.2.trans hden)

/-- For `0 < κ` and `0 < ν`, `rescaledReducingFactor p` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_rescaledReducingFactor (hκ : 0 < p.κ) (hν : 0 < p.ν) :
    StrictAntiOn (rescaledReducingFactor p) (Ici 0) := by
  intro x hx y hy hxy
  simp only [rescaledReducingFactor_def]
  have hxden : 0 < 1 + p.ν * x := by linarith [one_le_one_add_nu_mul hν.le hx]
  have hyden : 0 < 1 + p.ν * y := by linarith [one_le_one_add_nu_mul hν.le hy]
  refine (div_lt_div_iff₀ hyden hxden).mpr (mul_lt_mul_of_pos_left (by nlinarith) hκ)

/-- Smoothness (`C^∞`) of `rescaledReducingFactor p` on `{s̃ | 1 + ν * s̃ ≠ 0}`. -/
theorem contDiffOn_rescaledReducingFactor (p : RelapseParams) :
    ContDiffOn ℝ ⊤ (rescaledReducingFactor p) {sTilde | 1 + p.ν * sTilde ≠ 0} := by
  change ContDiffOn ℝ ⊤ (fun sTilde ↦ p.κ / (1 + p.ν * sTilde)) {sTilde | 1 + p.ν * sTilde ≠ 0}
  exact contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
    fun _ hx ↦ hx

/-- Smoothness (`C^∞`) of `rescaledReducingFactor p` on `[0, ∞)` when `0 ≤ ν`. -/
theorem contDiffOn_rescaledReducingFactor_Ici (hν : 0 ≤ p.ν) :
    ContDiffOn ℝ ⊤ (rescaledReducingFactor p) (Ici 0) :=
  (contDiffOn_rescaledReducingFactor p).mono fun _ hs ↦ by
    change 1 + p.ν * _ ≠ 0
    linarith [one_le_one_add_nu_mul hν hs]

end ReducingFactor

/-! ### 3. Unscaled and Rescaled ODE Vector Fields -/

/-- Unscaled compartmental vector field on `EuclideanSpace ℝ (Fin 3)`, representing `(S, A, S̃)`
with total population parameter `N`. -/
def unscaledRHS (p : RelapseParams) (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![p.μ * N - p.β * reducingFactor p.κ p.ν N (x 2) * x 0 * (x 1 / N) - p.μ * x 0,
      p.β * reducingFactor p.κ p.ν N (x 2) * x 0 * (x 1 / N) +
        p.φ * x 2 * (x 1 / N) - (p.μ + p.γ) * x 1,
      p.γ * x 1 - p.φ * x 2 * (x 1 / N) - p.μ * x 2]

/-- Definitional unfolding of `Papers.arxiv_2210_15481.unscaledRHS`. -/
theorem unscaledRHS_def (p : RelapseParams) (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unscaledRHS p N x =
      WithLp.toLp 2
        ![p.μ * N - p.β * reducingFactor p.κ p.ν N (x 2) * x 0 * (x 1 / N) - p.μ * x 0,
          p.β * reducingFactor p.κ p.ν N (x 2) * x 0 * (x 1 / N) +
            p.φ * x 2 * (x 1 / N) - (p.μ + p.γ) * x 1,
          p.γ * x 1 - p.φ * x 2 * (x 1 / N) - p.μ * x 2] := rfl

/-- Zeroth (`S`) coordinate of `unscaledRHS`. -/
@[simp, grind =]
theorem unscaledRHS_apply_zero (p : RelapseParams) (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unscaledRHS p N x 0 =
      p.μ * N - p.β * reducingFactor p.κ p.ν N (x 2) * x 0 * (x 1 / N) - p.μ * x 0 := rfl

/-- First (`A`) coordinate of `unscaledRHS`. -/
@[simp, grind =]
theorem unscaledRHS_apply_one (p : RelapseParams) (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unscaledRHS p N x 1 =
      p.β * reducingFactor p.κ p.ν N (x 2) * x 0 * (x 1 / N) +
        p.φ * x 2 * (x 1 / N) - (p.μ + p.γ) * x 1 := rfl

/-- Second (`S̃`) coordinate of `unscaledRHS`. -/
@[simp, grind =]
theorem unscaledRHS_apply_two (p : RelapseParams) (N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    unscaledRHS p N x 2 = p.γ * x 1 - p.φ * x 2 * (x 1 / N) - p.μ * x 2 := rfl

/-- Rescaled compartmental vector field on `EuclideanSpace ℝ (Fin 3)`, representing proportions
`(s, a, s̃)`. -/
def rescaledRHS (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![p.μ - p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 - p.μ * x 0,
      p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 +
        p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1,
      p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2]

/-- Definitional unfolding of `Papers.arxiv_2210_15481.rescaledRHS`. -/
theorem rescaledRHS_def (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    rescaledRHS p x =
      WithLp.toLp 2
        ![p.μ - p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 - p.μ * x 0,
          p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 +
            p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1,
          p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2] := rfl

/-- Zeroth (`s`) coordinate of `rescaledRHS`. -/
@[simp, grind =]
theorem rescaledRHS_apply_zero (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    rescaledRHS p x 0 =
      p.μ - p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 - p.μ * x 0 := rfl

/-- First (`a`) coordinate of `rescaledRHS`. -/
@[simp, grind =]
theorem rescaledRHS_apply_one (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    rescaledRHS p x 1 =
      p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 +
        p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1 := rfl

/-- Second (`s̃`) coordinate of `rescaledRHS`. -/
@[simp, grind =]
theorem rescaledRHS_apply_two (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    rescaledRHS p x 2 = p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2 := rfl

/-- Exact equivariance relating `unscaledRHS` and `rescaledRHS` under scaling by `N ≠ 0`. -/
theorem unscaledRHS_eq_smul_rescaledRHS (p : RelapseParams) {N : ℝ} (hN : N ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    unscaledRHS p N (N • x) = N • rescaledRHS p x := by
  ext i
  fin_cases i
  · change unscaledRHS p N (N • x) 0 = (N • rescaledRHS p x) 0
    simp only [unscaledRHS_apply_zero, PiLp.smul_apply, smul_eq_mul, rescaledRHS_apply_zero]
    rw [reducingFactor_mul_eq_rescaled p hN (x 2), mul_div_cancel_left₀ (x 1) hN]
    ring
  · change unscaledRHS p N (N • x) 1 = (N • rescaledRHS p x) 1
    simp only [unscaledRHS_apply_one, PiLp.smul_apply, smul_eq_mul, rescaledRHS_apply_one]
    rw [reducingFactor_mul_eq_rescaled p hN (x 2), mul_div_cancel_left₀ (x 1) hN]
    ring
  · change unscaledRHS p N (N • x) 2 = (N • rescaledRHS p x) 2
    simp only [unscaledRHS_apply_two, PiLp.smul_apply, smul_eq_mul, rescaledRHS_apply_two]
    rw [mul_div_cancel_left₀ (x 1) hN]
    ring

/-- A curve `x : ℝ → EuclideanSpace ℝ (Fin 3)` solves `x' = rescaledRHS p x` at `t` if and only
if `N • x` solves `y' = unscaledRHS p N y` at `t` (for `N ≠ 0`). -/
theorem hasDerivAt_unscaled_iff_rescaled (p : RelapseParams) {N : ℝ} (hN : N ≠ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt (fun s ↦ N • x s) (unscaledRHS p N (N • x t)) t ↔
      HasDerivAt x (rescaledRHS p (x t)) t := by
  rw [unscaledRHS_eq_smul_rescaledRHS p hN]
  constructor
  · intro h
    have hinv := (h.const_smul N⁻¹).congr_deriv (by
      rw [smul_smul, inv_mul_cancel₀ hN, one_smul])
    refine hinv.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    rw [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · intro h
    exact h.const_smul N

/-- Total coordinate sum of `rescaledRHS`: `∑ i, rescaledRHS p x i = μ * (1 - ∑ i, x i)`. -/
theorem sum_rescaledRHS (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, rescaledRHS p x i = p.μ * (1 - ∑ i, x i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [rescaledRHS_apply_zero, rescaledRHS_apply_one, rescaledRHS_apply_two]
  ring

/-- On `ODE.massSimplex (Fin 3) 1` (or whenever `∑ i, x i = 1`), `rescaledRHS p x` has zero
coordinate sum. -/
theorem sum_rescaledRHS_eq_zero {p : RelapseParams} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∑ i, x i = 1) : ∑ i, rescaledRHS p x i = 0 := by
  rw [sum_rescaledRHS, hx, sub_self, mul_zero]

/-- Along any differentiable solution of `x' = rescaledRHS p x` on an order-connected interval `J`,
the excess mass `∑ i, x t i - 1` decays exponentially as `exp (-μ * (t - t₀))`. -/
theorem sum_sub_one_eq_mul_exp {p : RelapseParams} {J : Set ℝ} (hJc : J.OrdConnected)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ u ∈ J, HasDerivWithinAt x (rescaledRHS p (x u)) J u)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (∑ i, x t i) - 1 = Real.exp (-p.μ * (t - t₀)) * ((∑ i, x t₀ i) - 1) := by
  let P : ℝ → ℝ := fun s ↦ (∑ i, x s i) - 1
  have hP : ∀ u ∈ J, HasDerivWithinAt P ((-p.μ) • P u) J u := fun u hu ↦ by
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i, x s i) (∑ i, rescaledRHS p (x u) i) J u :=
      HasDerivWithinAt.fun_sum fun i _ ↦ by
        change HasDerivWithinAt ((EuclideanSpace.proj i) ∘ x)
          ((EuclideanSpace.proj i) (rescaledRHS p (x u))) J u
        exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt u (hx u hu)
    refine (hsum.sub_const 1).congr_deriv ?_
    rw [sum_rescaledRHS]
    change p.μ * (1 - ∑ i, x u i) = (-p.μ) * ((∑ i, x u i) - 1)
    ring
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc continuousOn_const hP
    ht₀ ht
  dsimp [P] at hsol
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsol
  simpa only [mul_comm (t - t₀) (-p.μ)] using hsol

/-- Conservation of unit total proportion: if `∑ i, x t₀ i = 1`, then `∑ i, x t i = 1` for all
`t ∈ J`. -/
theorem sum_eq_one_of_sum_eq_one {p : RelapseParams} {J : Set ℝ} (hJc : J.OrdConnected)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ u ∈ J, HasDerivWithinAt x (rescaledRHS p (x u)) J u)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hsum₀ : ∑ i, x t₀ i = 1) :
    ∑ i, x t i = 1 := by
  have h := sum_sub_one_eq_mul_exp hJc hx ht₀ ht
  rw [hsum₀, sub_self, mul_zero] at h
  linarith

/-- Inward-pointing boundary condition for `rescaledRHS p` on `ODE.nonnegOrthant (Fin 3)`. -/
theorem rescaledRHS_inward {p : RelapseParams} (hμ : 0 ≤ p.μ) (hγ : 0 ≤ p.γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ODE.nonnegOrthant (Fin 3))
    (i : Fin 3) (hxi : x i = 0) :
    0 ≤ rescaledRHS p x i := by
  fin_cases i
  · change 0 ≤ p.μ - p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 - p.μ * x 0
    rw [show x 0 = 0 from hxi]
    simpa using hμ
  · change 0 ≤ p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 + p.φ * x 2 * x 1 -
        (p.μ + p.γ) * x 1
    rw [show x 1 = 0 from hxi]
    simp
  · change 0 ≤ p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2
    rw [show x 2 = 0 from hxi]
    simpa using mul_nonneg hγ (hx 1)

/-! ### 4. Lipschitz Bound on the Hypercube and Global Simplex Flow -/

/-- Explicit Lipschitz constant for `rescaledRHS p` on `ODE.boxCube (Fin 3) 0 1`. -/
def rescaledBoxLipConst (p : RelapseParams) : ℝ≥0 :=
  Real.toNNReal (2 * (|p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) + 2 * |p.φ| + |p.μ| + |p.γ|))

/-- Definitional unfolding of `Papers.arxiv_2210_15481.rescaledBoxLipConst`. -/
theorem rescaledBoxLipConst_def (p : RelapseParams) :
    rescaledBoxLipConst p =
      Real.toNNReal (2 * (|p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) + 2 * |p.φ| + |p.μ| + |p.γ|)) :=
  rfl

private lemma abs_rescaledReducingFactor_sub_le {p : RelapseParams} (hν : 0 ≤ p.ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |rescaledReducingFactor p a - rescaledReducingFactor p b| ≤ |p.κ| * |p.ν| * |a - b| := by
  have ha1 : 1 ≤ 1 + p.ν * a := one_le_one_add_nu_mul hν ha
  have hb1 : 1 ≤ 1 + p.ν * b := one_le_one_add_nu_mul hν hb
  have ha0 : 1 + p.ν * a ≠ 0 := by linarith
  have hb0 : 1 + p.ν * b ≠ 0 := by linarith
  have hdiff : rescaledReducingFactor p a - rescaledReducingFactor p b =
      p.κ * p.ν * (b - a) / ((1 + p.ν * a) * (1 + p.ν * b)) := by
    simp only [rescaledReducingFactor_def]
    field_simp [ha0, hb0]
    ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_sub_comm b a]
  have hden1 : 1 ≤ |(1 + p.ν * a) * (1 + p.ν * b)| := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  exact (div_le_self (by positivity) hden1).trans_eq (by ring)

private lemma abs_rescaledReducingFactor_le {p : RelapseParams} (hν : 0 ≤ p.ν)
    {a : ℝ} (ha : 0 ≤ a) :
    |rescaledReducingFactor p a| ≤ |p.κ| := by
  have ha1 : 1 ≤ 1 + p.ν * a := one_le_one_add_nu_mul hν ha
  rw [rescaledReducingFactor_def, abs_div, abs_of_pos (by linarith : 0 < 1 + p.ν * a)]
  exact div_le_self (abs_nonneg p.κ) ha1

private lemma abs_interaction_sub_le {p : RelapseParams} (hν : 0 ≤ p.ν)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.boxCube (Fin 3) 0 1) (hy : y ∈ ODE.boxCube (Fin 3) 0 1) :
    |p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
        p.β * rescaledReducingFactor p (y 2) * y 0 * y 1| ≤
      |p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) * ‖x - y‖ := by
  have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [(hx 0).1], (hx 0).2⟩
  have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hx 1).1], (hx 1).2⟩
  have hy0 : |y 0| ≤ 1 := abs_le.mpr ⟨by linarith [(hy 0).1], (hy 0).2⟩
  have hg : |rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)| ≤
      |p.κ| * |p.ν| * ‖x - y‖ :=
    (abs_rescaledReducingFactor_sub_le hν (hx 2).1 (hy 2).1).trans <|
      mul_le_mul_of_nonneg_left
        (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2)
        (by positivity)
  have hg_y : |rescaledReducingFactor p (y 2)| ≤ |p.κ| :=
    abs_rescaledReducingFactor_le hν (hy 2).1
  have hdx0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hdx1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hsplit : p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
      p.β * rescaledReducingFactor p (y 2) * y 0 * y 1 =
      p.β * ((rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)) * x 0 * x 1 +
        rescaledReducingFactor p (y 2) * (x 0 - y 0) * x 1 +
        rescaledReducingFactor p (y 2) * y 0 * (x 1 - y 1)) := by ring
  rw [hsplit, abs_mul]
  have h1 : |(rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)) * x 0 * x 1| ≤
      |p.κ| * |p.ν| * ‖x - y‖ := by
    rw [abs_mul, abs_mul]
    calc |rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)| * |x 0| * |x 1|
        ≤ (|p.κ| * |p.ν| * ‖x - y‖) * 1 * 1 :=
          mul_le_mul (mul_le_mul hg hx0 (abs_nonneg _) (by positivity)) hx1
            (abs_nonneg _) (by positivity)
      _ = |p.κ| * |p.ν| * ‖x - y‖ := by ring
  have h2 : |rescaledReducingFactor p (y 2) * (x 0 - y 0) * x 1| ≤ |p.κ| * ‖x - y‖ := by
    rw [abs_mul, abs_mul]
    calc |rescaledReducingFactor p (y 2)| * |x 0 - y 0| * |x 1|
        ≤ |p.κ| * ‖x - y‖ * 1 :=
          mul_le_mul (mul_le_mul hg_y hdx0 (abs_nonneg _) (abs_nonneg _)) hx1
            (abs_nonneg _) (by positivity)
      _ = |p.κ| * ‖x - y‖ := mul_one _
  have h3 : |rescaledReducingFactor p (y 2) * y 0 * (x 1 - y 1)| ≤ |p.κ| * ‖x - y‖ := by
    rw [abs_mul, abs_mul]
    calc |rescaledReducingFactor p (y 2)| * |y 0| * |x 1 - y 1|
        ≤ (|p.κ| * 1) * ‖x - y‖ :=
          mul_le_mul
            ((mul_le_mul_of_nonneg_left hy0 (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hg_y zero_le_one))
            hdx1 (abs_nonneg _) (by positivity)
      _ = |p.κ| * ‖x - y‖ := by ring
  have hsum : |(rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)) * x 0 * x 1 +
      rescaledReducingFactor p (y 2) * (x 0 - y 0) * x 1 +
      rescaledReducingFactor p (y 2) * y 0 * (x 1 - y 1)| ≤
      (|p.κ| * |p.ν| + 2 * |p.κ|) * ‖x - y‖ := by
    have htri1 := abs_add_le
      ((rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)) * x 0 * x 1 +
        rescaledReducingFactor p (y 2) * (x 0 - y 0) * x 1)
      (rescaledReducingFactor p (y 2) * y 0 * (x 1 - y 1))
    have htri2 := abs_add_le
      ((rescaledReducingFactor p (x 2) - rescaledReducingFactor p (y 2)) * x 0 * x 1)
      (rescaledReducingFactor p (y 2) * (x 0 - y 0) * x 1)
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg p.β)).trans_eq (by ring)

private lemma abs_relapse_sub_le (p : RelapseParams)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.boxCube (Fin 3) 0 1) (hy : y ∈ ODE.boxCube (Fin 3) 0 1) :
    |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| ≤ 2 * |p.φ| * ‖x - y‖ := by
  have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hx 1).1], (hx 1).2⟩
  have hy2 : |y 2| ≤ 1 := abs_le.mpr ⟨by linarith [(hy 2).1], (hy 2).2⟩
  have hdx2 : |x 2 - y 2| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
  have hdx1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hsplit : p.φ * x 2 * x 1 - p.φ * y 2 * y 1 =
      p.φ * ((x 2 - y 2) * x 1 + y 2 * (x 1 - y 1)) := by ring
  rw [hsplit, abs_mul]
  have h1 : |(x 2 - y 2) * x 1| ≤ ‖x - y‖ := by
    rw [abs_mul]
    exact (mul_le_mul hdx2 hx1 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have h2 : |y 2 * (x 1 - y 1)| ≤ ‖x - y‖ := by
    rw [abs_mul]
    exact (mul_le_mul hy2 hdx1 (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
  have hsum : |(x 2 - y 2) * x 1 + y 2 * (x 1 - y 1)| ≤ 2 * ‖x - y‖ := by
    linarith [abs_add_le ((x 2 - y 2) * x 1) (y 2 * (x 1 - y 1))]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg p.φ)).trans_eq (by ring)

/-- `rescaledRHS p` is `rescaledBoxLipConst p`-Lipschitz on `ODE.boxCube (Fin 3) 0 1` whenever
`0 ≤ p.ν`. -/
theorem lipschitzOnWith_rescaledRHS_boxCube {p : RelapseParams} (hν : 0 ≤ p.ν) :
    LipschitzOnWith (rescaledBoxLipConst p) (rescaledRHS p) (ODE.boxCube (Fin 3) 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  let M : ℝ := |p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) + 2 * |p.φ| + |p.μ| + |p.γ|
  have hM : 0 ≤ M := by positivity
  have hlip : ((rescaledBoxLipConst p : ℝ≥0) : ℝ) = 2 * M := by
    rw [rescaledBoxLipConst_def, Real.coe_toNNReal _ (by positivity)]
  rw [hlip, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hint := abs_interaction_sub_le hν hx hy
  have hrel := abs_relapse_sub_le p hx hy
  have hdx (i : Fin 3) : |x i - y i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have h0 : |rescaledRHS p x 0 - rescaledRHS p y 0| ≤ M * ‖x - y‖ := by
    have hrew : rescaledRHS p x 0 - rescaledRHS p y 0 =
        -(p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
          p.β * rescaledReducingFactor p (y 2) * y 0 * y 1) - p.μ * (x 0 - y 0) := by
      simp only [rescaledRHS_apply_zero]; ring
    rw [hrew]
    have hμ0 : |p.μ * (x 0 - y 0)| ≤ |p.μ| * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdx 0) (abs_nonneg _)
    have htri := abs_sub_le
      (-(p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
          p.β * rescaledReducingFactor p (y 2) * y 0 * y 1))
      (0 : ℝ) (p.μ * (x 0 - y 0))
    rw [sub_zero, zero_sub, abs_neg, abs_neg] at htri
    calc |-(p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
            p.β * rescaledReducingFactor p (y 2) * y 0 * y 1) - p.μ * (x 0 - y 0)|
        ≤ |p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
            p.β * rescaledReducingFactor p (y 2) * y 0 * y 1| + |p.μ * (x 0 - y 0)| := htri
      _ ≤ (|p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) + |p.μ|) * ‖x - y‖ := by linarith
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right
          (by dsimp [M]; linarith [abs_nonneg p.φ, abs_nonneg p.γ]) (norm_nonneg _)
  have h1 : |rescaledRHS p x 1 - rescaledRHS p y 1| ≤ M * ‖x - y‖ := by
    have hrew : rescaledRHS p x 1 - rescaledRHS p y 1 =
        (p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
          p.β * rescaledReducingFactor p (y 2) * y 0 * y 1) +
        (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - (p.μ + p.γ) * (x 1 - y 1) := by
      simp only [rescaledRHS_apply_one]; ring
    rw [hrew]
    have hμγ : |(p.μ + p.γ) * (x 1 - y 1)| ≤ (|p.μ| + |p.γ|) * ‖x - y‖ := by
      rw [abs_mul]
      exact mul_le_mul (abs_add_le p.μ p.γ) (hdx 1) (abs_nonneg _) (by positivity)
    have ht1 := abs_sub_le
      ((p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
          p.β * rescaledReducingFactor p (y 2) * y 0 * y 1) +
        (p.φ * x 2 * x 1 - p.φ * y 2 * y 1)) (0 : ℝ) ((p.μ + p.γ) * (x 1 - y 1))
    have ht2 := abs_add_le
      (p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
        p.β * rescaledReducingFactor p (y 2) * y 0 * y 1)
      (p.φ * x 2 * x 1 - p.φ * y 2 * y 1)
    simp only [sub_zero, zero_sub, abs_neg] at ht1
    calc |(p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
            p.β * rescaledReducingFactor p (y 2) * y 0 * y 1) +
            (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - (p.μ + p.γ) * (x 1 - y 1)|
        ≤ |p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 -
            p.β * rescaledReducingFactor p (y 2) * y 0 * y 1| +
          |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| + |(p.μ + p.γ) * (x 1 - y 1)| := by linarith
      _ ≤ M * ‖x - y‖ := by
          have hsum_le : |p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) * ‖x - y‖ +
              2 * |p.φ| * ‖x - y‖ + (|p.μ| + |p.γ|) * ‖x - y‖ = M * ‖x - y‖ := by
            dsimp [M]; ring
          linarith
  have h2 : |rescaledRHS p x 2 - rescaledRHS p y 2| ≤ M * ‖x - y‖ := by
    have hrew : rescaledRHS p x 2 - rescaledRHS p y 2 =
        p.γ * (x 1 - y 1) - (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - p.μ * (x 2 - y 2) := by
      simp only [rescaledRHS_apply_two]; ring
    rw [hrew]
    have hγ1 : |p.γ * (x 1 - y 1)| ≤ |p.γ| * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdx 1) (abs_nonneg _)
    have hμ2 : |p.μ * (x 2 - y 2)| ≤ |p.μ| * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdx 2) (abs_nonneg _)
    have ht1 := abs_sub_le (p.γ * (x 1 - y 1) - (p.φ * x 2 * x 1 - p.φ * y 2 * y 1))
      (0 : ℝ) (p.μ * (x 2 - y 2))
    have ht2 := abs_sub_le (p.γ * (x 1 - y 1)) (0 : ℝ) (p.φ * x 2 * x 1 - p.φ * y 2 * y 1)
    simp only [sub_zero, zero_sub, abs_neg] at ht1 ht2
    calc |p.γ * (x 1 - y 1) - (p.φ * x 2 * x 1 - p.φ * y 2 * y 1) - p.μ * (x 2 - y 2)|
        ≤ |p.γ * (x 1 - y 1)| + |p.φ * x 2 * x 1 - p.φ * y 2 * y 1| + |p.μ * (x 2 - y 2)| := by
          linarith
      _ ≤ (|p.γ| + 2 * |p.φ| + |p.μ|) * ‖x - y‖ := by linarith
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right
          (by dsimp [M]; linarith [show 0 ≤ |p.β| * (|p.κ| * |p.ν| + 2 * |p.κ|) by positivity])
          (norm_nonneg _)
  have hs0 : (rescaledRHS p x 0 - rescaledRHS p y 0) ^ 2 ≤ (M * ‖x - y‖) ^ 2 := by
    simpa only [sq_abs] using
      sq_le_sq' (by linarith [abs_nonneg (rescaledRHS p x 0 - rescaledRHS p y 0)]) h0
  have hs1 : (rescaledRHS p x 1 - rescaledRHS p y 1) ^ 2 ≤ (M * ‖x - y‖) ^ 2 := by
    simpa only [sq_abs] using
      sq_le_sq' (by linarith [abs_nonneg (rescaledRHS p x 1 - rescaledRHS p y 1)]) h1
  have hs2 : (rescaledRHS p x 2 - rescaledRHS p y 2) ^ 2 ≤ (M * ‖x - y‖) ^ 2 := by
    simpa only [sq_abs] using
      sq_le_sq' (by linarith [abs_nonneg (rescaledRHS p x 2 - rescaledRHS p y 2)]) h2
  simp only [PiLp.sub_apply]
  linarith [show (2 * M * ‖x - y‖) ^ 2 = 4 * (M * ‖x - y‖) ^ 2 by ring,
    sq_nonneg (M * ‖x - y‖)]

/-- Clamped extension `x ↦ rescaledRHS p (ODE.clampCube _ x)` matching `rescaledRHS p` on
`ODE.boxCube (Fin 3) 0 1` and globally Lipschitz on `EuclideanSpace ℝ (Fin 3)`. -/
def clampedRescaledRHS (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  rescaledRHS p (ODE.clampCube (zero_le_one' ℝ) x)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.clampedRescaledRHS`. -/
theorem clampedRescaledRHS_def (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    clampedRescaledRHS p x = rescaledRHS p (ODE.clampCube (zero_le_one' ℝ) x) := rfl

/-- On `ODE.boxCube (Fin 3) 0 1`, `clampedRescaledRHS p` agrees with `rescaledRHS p`. -/
theorem clampedRescaledRHS_eq_of_mem_boxCube {p : RelapseParams} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.boxCube (Fin 3) 0 1) : clampedRescaledRHS p x = rescaledRHS p x := by
  rw [clampedRescaledRHS_def, ODE.clampCube_eq_self (zero_le_one' ℝ) hx]

/-- Global `rescaledBoxLipConst p`-Lipschitz bound for `clampedRescaledRHS p` when `0 ≤ p.ν`. -/
theorem lipschitzWith_clampedRescaledRHS {p : RelapseParams} (hν : 0 ≤ p.ν) :
    LipschitzWith (rescaledBoxLipConst p) (clampedRescaledRHS p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : dist (clampedRescaledRHS p x) (clampedRescaledRHS p y) ≤
      rescaledBoxLipConst p *
        dist (ODE.clampCube (zero_le_one' ℝ) x) (ODE.clampCube (zero_le_one' ℝ) y) :=
    (lipschitzOnWith_rescaledRHS_boxCube hν).dist_le_mul _
      (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) x) _
      (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) y)
  have h2 : dist (ODE.clampCube (zero_le_one' ℝ) x) (ODE.clampCube (zero_le_one' ℝ) y) ≤
      dist x y := by
    simpa only [NNReal.coe_one, one_mul] using
      (ODE.lipschitzWith_one_clampCube (ι := Fin 3) (zero_le_one' ℝ)).dist_le_mul x y
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (rescaledBoxLipConst p).2)

/-- Canonical global flow of the clamped nonlinear-relapse ODE via `TauCeti.flowOfLipschitz`. -/
def relapseFlow {p : RelapseParams} (hν : 0 ≤ p.ν) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (clampedRescaledRHS p) (lipschitzWith_clampedRescaledRHS hν)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.relapseFlow`. -/
theorem relapseFlow_def {p : RelapseParams} (hν : 0 ≤ p.ν) :
    relapseFlow hν =
      TauCeti.flowOfLipschitz (clampedRescaledRHS p) (lipschitzWith_clampedRescaledRHS hν) := rfl

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev

private lemma one_le_sum_clampCube_of_one_le_sum {y : EuclideanSpace ℝ (Fin 3)}
    (hy_nn : y ∈ ODE.nonnegOrthant (Fin 3)) (hy_sum : 1 ≤ ∑ i, y i) :
    1 ≤ ∑ i, ODE.clampCube (zero_le_one' ℝ) y i := by
  by_cases hle : ∀ i, y i ≤ 1
  · have hbox : y ∈ ODE.boxCube (Fin 3) 0 1 := fun i ↦ ⟨hy_nn i, hle i⟩
    simpa only [ODE.clampCube_eq_self (zero_le_one' ℝ) hbox] using hy_sum
  · push Not at hle
    obtain ⟨j, hj⟩ := hle
    have hj1 : ODE.clampCube (zero_le_one' ℝ) y j = 1 := by
      rw [ODE.clampCube_apply, Set.projIcc_of_right_le (zero_le_one' ℝ) hj.le]
    have hnn : ∀ i, 0 ≤ ODE.clampCube (zero_le_one' ℝ) y i :=
      fun i ↦ (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) y i).1
    have hle_sum : ODE.clampCube (zero_le_one' ℝ) y j ≤
        ∑ i, ODE.clampCube (zero_le_one' ℝ) y i :=
      Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
    linarith

/-- Forward invariance of `ODE.massSimplex (Fin 3) 1` along `relapseFlow` for all `t ≥ 0`. -/
theorem relapseFlow_mem_massSimplex {p : RelapseParams} (hμ : 0 ≤ p.μ) (hγ : 0 ≤ p.γ)
    (hν : 0 ≤ p.ν) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    relapseFlow hν t x₀ ∈ ODE.massSimplex (Fin 3) 1 := by
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ relapseFlow hν s x₀
  have hu_deriv : ∀ s, HasDerivAt u (clampedRescaledRHS p (u s)) s := fun s ↦
    TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_clampedRescaledRHS hν) x₀ s
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (HasDerivAt.continuousOn fun s _ ↦ hu_deriv s)
  have hu0 : u 0 = x₀ := by simp only [u, Flow.map_zero_apply]
  have hu_nn : ∀ s ∈ Icc 0 t, u s ∈ ODE.nonnegOrthant (Fin 3) :=
    ODE.mem_nonnegOrthant_of_inward hu_cont (fun s _ ↦ hu_deriv s) (hu0 ▸ hx₀.1)
      (fun _ _ y z ↦ (lipschitzWith_clampedRescaledRHS hν).norm_sub_le y z)
      (fun _ _ y _ i hyi ↦ by
        rw [clampedRescaledRHS_def]
        exact rescaledRHS_inward hμ hγ (fun j ↦ (ODE.clampCube_mem_boxCube (zero_le_one' ℝ) y j).1)
          i (by rw [ODE.clampCube_apply, hyi, Set.projIcc_left]))
  let S : ℝ → ℝ := fun s ↦ ∑ i, u s i
  let E : ℝ → ℝ := fun s ↦ (max (S s - 1) 0) ^ 2
  have hS_deriv (s : ℝ) : HasDerivAt S (∑ i, clampedRescaledRHS p (u s) i) s :=
    HasDerivAt.fun_sum fun i _ ↦ by
      change HasDerivAt ((EuclideanSpace.proj i) ∘ u)
        ((EuclideanSpace.proj i) (clampedRescaledRHS p (u s))) s
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s (hu_deriv s)
  have hE_cont : ContinuousOn E (Icc 0 t) := by
    have hSc : ContinuousOn S (Icc 0 t) := by
      change ContinuousOn (fun s ↦ ∑ i : Fin 3, u s i) (Icc 0 t)
      have hcoord (i : Fin 3) : ContinuousOn (fun s ↦ u s i) (Icc 0 t) :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn hu_cont
      fun_prop
    fun_prop
  have hE_deriv (s : ℝ) :
      HasDerivAt E (2 * max (S s - 1) 0 * ∑ i, clampedRescaledRHS p (u s) i) s := by
    change HasDerivAt ((fun r : ℝ ↦ (max r 0) ^ 2) ∘ fun s ↦ S s - 1) _ s
    exact (hasDerivAt_sq_max_zero (S s - 1)).comp s ((hS_deriv s).sub_const 1)
  have hE0 : E 0 = 0 := by simp [E, S, hu0, hx₀.2]
  have hE_ineq : ∀ s ∈ Ioo 0 t, deriv E s ≤ 0 * E s := fun s hs ↦ by
    rw [(hE_deriv s).deriv, zero_mul]
    rcases le_or_gt (S s) 1 with hle | hgt
    · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, zero_mul]
    · have hsum_c : 1 ≤ ∑ i, ODE.clampCube (zero_le_one' ℝ) (u s) i :=
        one_le_sum_clampCube_of_one_le_sum (hu_nn s (Ioo_subset_Icc_self hs)) hgt.le
      have hrhs : ∑ i, clampedRescaledRHS p (u s) i ≤ 0 := by
        rw [clampedRescaledRHS_def, sum_rescaledRHS]
        exact mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hsum_c)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (le_max_right _ _)) hrhs
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun s _ ↦ (hE_deriv s).differentiableAt) hE0 (fun _ _ ↦ sq_nonneg _) hE_ineq
  have hu_box : ∀ s ∈ Icc 0 t, u s ∈ ODE.boxCube (Fin 3) 0 1 := fun s hs i ↦ by
    have hmax0 : max (S s - 1) 0 = 0 := sq_eq_zero_iff.mp (hE_zero hs)
    have hS1 : S s ≤ 1 := sub_nonpos.mp ((le_max_left _ _).trans_eq hmax0)
    have hnn := hu_nn s hs
    exact ⟨hnn i, (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hS1⟩
  have hu_unclamped : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (rescaledRHS p (u s)) (Icc 0 t) s :=
    fun s hs ↦ by
      rw [← clampedRescaledRHS_eq_of_mem_boxCube (hu_box s hs)]
      exact (hu_deriv s).hasDerivWithinAt
  have hsum_t : ∑ i, u t i = 1 :=
    sum_eq_one_of_sum_eq_one (convex_Icc 0 t).ordConnected hu_unclamped
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ (by simpa [hu0] using hx₀.2)
  exact ⟨hu_nn t ⟨ht, le_rfl⟩, hsum_t⟩

/-- Every trajectory of `relapseFlow` starting in `ODE.massSimplex (Fin 3) 1` solves the
unclamped ODE `x' = rescaledRHS p x` within `[0, ∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_relapseFlow {p : RelapseParams} (hμ : 0 ≤ p.μ) (hγ : 0 ≤ p.γ)
    (hν : 0 ≤ p.ν) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ relapseFlow hν s x₀)
      (rescaledRHS p (relapseFlow hν t x₀)) (Ici 0) t := by
  have hbox : relapseFlow hν t x₀ ∈ ODE.boxCube (Fin 3) 0 1 :=
    ODE.massSimplex_subset_boxCube (Fin 3) 1 (relapseFlow_mem_massSimplex hμ hγ hν hx₀ ht)
  rw [← clampedRescaledRHS_eq_of_mem_boxCube hbox]
  exact (TauCeti.hasDerivAt_flowOfLipschitz
    (lipschitzWith_clampedRescaledRHS hν) x₀ t).hasDerivWithinAt

/-- Every trajectory of `relapseFlow` starting in `ODE.massSimplex (Fin 3) 1` satisfies
`HasDerivAt` for the unclamped ODE `x' = rescaledRHS p x` at every `t > 0`. -/
theorem hasDerivAt_relapseFlow {p : RelapseParams} (hμ : 0 ≤ p.μ) (hγ : 0 ≤ p.γ)
    (hν : 0 ≤ p.ν) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ relapseFlow hν s x₀) (rescaledRHS p (relapseFlow hν t x₀)) t := by
  have hbox : relapseFlow hν t x₀ ∈ ODE.boxCube (Fin 3) 0 1 :=
    ODE.massSimplex_subset_boxCube (Fin 3) 1 (relapseFlow_mem_massSimplex hμ hγ hν hx₀ ht.le)
  rw [← clampedRescaledRHS_eq_of_mem_boxCube hbox]
  exact TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_clampedRescaledRHS hν) x₀ t

/-- Global uniqueness on `[0, ∞)` for solutions staying in `ODE.boxCube (Fin 3) 0 1`. -/
theorem eqOn_relapseFlow {p : RelapseParams} (hν : 0 ≤ p.ν) {x₀ : EuclideanSpace ℝ (Fin 3)}
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy0 : y 0 = x₀)
    (hy_box : ∀ t ∈ Ici (0 : ℝ), y t ∈ ODE.boxCube (Fin 3) 0 1)
    (hy_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (rescaledRHS p (y t)) (Ici 0) t) :
    EqOn y (fun t ↦ relapseFlow hν t x₀) (Ici 0) := fun t ht ↦ by
  have hcurve : IsIntegralCurveOn y (fun _ z ↦ clampedRescaledRHS p z) (Ici 0) :=
    fun s hs ↦ (hy_deriv s hs).congr_deriv (clampedRescaledRHS_eq_of_mem_boxCube (hy_box s hs)).symm
  have hsub : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (lipschitzWith_clampedRescaledRHS hν) hcurve hsub
  rwa [hy0, ← relapseFlow_def hν] at heq

/-! ### 5. Paper Benchmark Parameter Sets and Simplex Trajectory Witnesses -/

/-- Benchmark parameters for the `ν = 0` backward-bifurcation regime (`β = 0.009`,
`μ = 0.00015`, `γ = 0.0027`, `φ = 0.005`, `ν = 0`). -/
def paperFig1Params (κ : ℝ) : RelapseParams :=
  ⟨9 / 1000, 15 / 100000, 27 / 10000, 5 / 1000, κ, 0⟩

/-- Definitional unfolding of `Papers.arxiv_2210_15481.paperFig1Params`. -/
theorem paperFig1Params_def (κ : ℝ) :
    paperFig1Params κ = ⟨9 / 1000, 15 / 100000, 27 / 10000, 5 / 1000, κ, 0⟩ := rfl

/-- Benchmark parameters for the `ν > 0` forward-backward bifurcation regime (`β = 0.009`,
`μ = 0.00015`, `γ = 0.0027`, `φ = 0.0044`, `ν = 0.8`). -/
def paperFig2Params (κ : ℝ) : RelapseParams :=
  ⟨9 / 1000, 15 / 100000, 27 / 10000, 44 / 10000, κ, 4 / 5⟩

/-- Definitional unfolding of `Papers.arxiv_2210_15481.paperFig2Params`. -/
theorem paperFig2Params_def (κ : ℝ) :
    paperFig2Params κ = ⟨9 / 1000, 15 / 100000, 27 / 10000, 44 / 10000, κ, 4 / 5⟩ := rfl

/-- Benchmark parameters for the reduced-relapse regime (`β = 0.009`, `μ = 0.00015`,
`γ = 0.0027`, `φ = 0.004`, `ν = 0.8`). -/
def paperFig3bParams (κ : ℝ) : RelapseParams :=
  ⟨9 / 1000, 15 / 100000, 27 / 10000, 4 / 1000, κ, 4 / 5⟩

/-- Definitional unfolding of `Papers.arxiv_2210_15481.paperFig3bParams`. -/
theorem paperFig3bParams_def (κ : ℝ) :
    paperFig3bParams κ = ⟨9 / 1000, 15 / 100000, 27 / 10000, 4 / 1000, κ, 4 / 5⟩ := rfl

/-- `paperFig2Params κ` satisfies `RelapseParams.IsNonneg` for every `κ ∈ [0, 1]`, with exact
ratios `R_μ = 1 / 19` and `R_φ = 88 / 57`. -/
theorem paperFig2Params_spec {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    (paperFig2Params κ).IsNonneg ∧
      Rmu (paperFig2Params κ) = 1 / 19 ∧ Rphi (paperFig2Params κ) = 88 / 57 := by
  refine ⟨⟨by norm_num [paperFig2Params], by norm_num [paperFig2Params],
      by norm_num [paperFig2Params], by norm_num [paperFig2Params], hκ,
      ⟨by norm_num [paperFig2Params], by norm_num [paperFig2Params]⟩⟩, ?_, ?_⟩ <;>
    · simp only [Rmu_def, Rphi_def, paperFig2Params]; norm_num

/-- Non-vacuity witness: the flow for `paperFig2Params (1 / 3)` starting from the interior point
`(17/20, 1/10, 1/20)` stays in `ODE.massSimplex (Fin 3) 1` and solves the unclamped ODE for all
`t ≥ 0`. -/
theorem paperFig2_witness_mem_massSimplex {t : ℝ} (ht : 0 ≤ t) :
    let p := paperFig2Params (1 / 3)
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![17 / 20, 1 / 10, 1 / 20]
    relapseFlow (by norm_num [p, paperFig2Params] : 0 ≤ p.ν) t x₀ ∈ ODE.massSimplex (Fin 3) 1 ∧
      HasDerivWithinAt (fun s ↦ relapseFlow (by norm_num [p, paperFig2Params] : 0 ≤ p.ν) s x₀)
        (rescaledRHS p (relapseFlow (by norm_num [p, paperFig2Params] : 0 ≤ p.ν) t x₀))
        (Ici 0) t := by
  dsimp only
  set p := paperFig2Params (1 / 3)
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![17 / 20, 1 / 10, 1 / 20]
  have hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [x₀]
    · rw [Fin.sum_univ_three]; norm_num [x₀]
  have hμ : 0 ≤ p.μ := by norm_num [p, paperFig2Params]
  have hγ : 0 ≤ p.γ := by norm_num [p, paperFig2Params]
  have hν : 0 ≤ p.ν := by norm_num [p, paperFig2Params]
  exact ⟨relapseFlow_mem_massSimplex hμ hγ hν hx₀ ht,
    hasDerivWithinAt_relapseFlow hμ hγ hν hx₀ ht⟩

end Papers.arxiv_2210_15481

end
