module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon-Christian Klein, "Using the Dafermos
   Entropy Rate Criterion in Numerical Schemes", arXiv:2202.13999,
   https://arxiv.org/abs/2202.13999, DOI: https://doi.org/10.1007/s10543-022-00927-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13999.SupMollification
public import PaperLib.NumericalAnalysis.FiniteVolume.TadmorEntropyFlux

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Entropy Inequality Predictors, Slope-Limiting, and Discrete Flux Predictors

This module formalizes Section 3 (`gtscheme.tex`, lines 210–225 and 419–584) of Simon-Christian
Klein, *Using the Dafermos Entropy Rate Criterion in Numerical Schemes* (`arXiv:2202.13999v1`),
under standard Lean axioms:

1. **Asymptotic entropy-inequality predictors and slope-limiting (`gtscheme.tex:210–225`)**:
   - `IsEntropyInequalityPredictor` (convention-aligned: $\alpha \to 1$ when entropy is dissipated
     on the stencil and $\alpha \to 0$ when entropy equality holds across the stencil) alongside
     `IsPaperLiteralEntropyInequalityPredictor` (recording the literal $0 / 1$ branch swap in
     `gtscheme.tex:213–214`).
   - `IsSlopeLimited`, `IsStrictlySlopeLimited`, and `switchCellsLowerBound` /
     `switchCellsFloorLowerBound` proving that any $M$-slope-limited transition from $0$ to $1$
     requires at least $1 / M$ (and hence $\lfloor 1 / M \rfloor$) mesh cells.
2. **Godunov flux entropy inequality predictor and Lemma 9 (`gtscheme.tex:419–485`)**:
   - `godunovEntropyProduction`, `godunovStep`, `godunovCellDissipation`,
     `godunov_halfCell_discrete_right`, `godunov_halfCell_discrete_left`, and
     `godunovEntropyProduction_nonpos` proved unconditionally under standard half-CFL
     $(\Delta t / \Delta x) |f'(w)| \le 1 / 2$ via half-cell discrete entropy inequalities and
     Jensen convexity of $U$.
   - `godunovPaperSwappedProduction_pos_counterexample`: Burgers counterexample
     $(u_{k-1}, u_k, u_{k+1}) = (0, 0, 2)$ showing that the reversed flux-argument order
     $F^G(u_{k+1}, u_k) - F^G(u_k, u_{k-1})$ in `gtscheme.tex:422` gives $+8 / (3 \Delta x) > 0$.
   - `godunovRefDissipation`, `rawEntropyIndicator`, `godunovEntropyPredictor`, `[0, 1]` bounds,
     Lemma 9 (`godunovEntropyPredictor_slopeLimited`, Lipschitz bound $2 / R < 1$ for $R > 2$),
     shock plateau persistence (`le_godunovEntropyPredictor_of_shock`), and quantitative
     Lipschitz continuity (`godunovEntropyPredictor_locallyLipschitz`).
3. **Lax–Friedrichs entropy inequality predictor (`gtscheme.tex:487–501`)**:
   - `laxFriedrichsNumericalEntropyFlux`, `laxFriedrichsEntropyProduction`,
     `laxFriedrichsEntropyProduction_nonpos` (proved via `staggeredLaxFriedrichs_entropy_ineq`),
     `laxFriedrichsEntropyPredictor`, and `laxFriedrichsEntropyPredictor_slopeLimited`.
4. **ENO2 Lax–Friedrichs entropy inequality predictor (`gtscheme.tex:504–578`)**:
   - `eno2Slope`, `eno2Recon`, sub-cell averages `eno2SubcellAvgLeft`, `eno2SubcellAvgMid`,
     `eno2SubcellAvgRight` via interval integrals, exact affine evaluations, and the
     $\varepsilon \to 0^+$ limit `tendsto_eno2LaxFriedrichsDissipation`.
   - `eno2PaperDissipation_pos_counterexample` ($+19 / 24 > 0$ for Burgers $v_L = 2, v_R = 0,
     \lambda = 1 / 2$ under the paper's $+\lambda (F(v_L) - F(v_R)) / 2$ sign in
     `gtscheme.tex:532, 539`), `repairedEno2LaxFriedrichsDissipation_nonpos` under
     $+\lambda (F(v_R) - F(v_L)) / 2$, and `eno2EntropyPredictor_slopeLimited`.

## Main declarations

- `Papers.arxiv_2202_13999.stencilValues`, `stencilInterval`,
  `IsEntropyInequalityPredictor`, `IsPaperLiteralEntropyInequalityPredictor`,
  `not_isPaperLiteral_of_isEntropyInequalityPredictor`, `isEntropyInequalityPredictor_witness`,
  `IsSlopeLimited`, `IsStrictlySlopeLimited`, `switchCellsLowerBound`,
  `switchCellsFloorLowerBound`.
- `Papers.arxiv_2202_13999.godunovEntropyProduction`, `godunovStep`, `godunovCellDissipation`,
  `godunov_halfCell_discrete_right`, `godunov_halfCell_discrete_left`,
  `godunovEntropyProduction_nonpos`, `godunovCellDissipation_nonpos`,
  `godunovEntropyProduction_nonpos_linear`, `godunovPaperSwappedProduction`,
  `godunovPaperSwappedProduction_pos_counterexample`, `godunovRefDissipation`,
  `godunovRefDissipation_le_cellDissipation`, `rawEntropyIndicator`,
  `godunovEntropyPredictor`, `godunovEntropyPredictor_mem_Icc`,
  `godunovEntropyPredictor_slopeLimited`, `le_godunovEntropyPredictor_of_shock`,
  `godunovEntropyPredictor_locallyLipschitz`.
- `Papers.arxiv_2202_13999.laxFriedrichsNumericalEntropyFlux`, `laxFriedrichsUpdate`,
  `laxFriedrichsEntropyProduction`, `laxFriedrichsEntropyProduction_nonpos`,
  `laxFriedrichsEntropyPredictor`, `laxFriedrichsEntropyPredictor_slopeLimited`.
- `Papers.arxiv_2202_13999.eno2Slope`, `eno2Recon`, `eno2CompositeRecon`,
  `eno2SubcellAvgLeft`, `eno2SubcellAvgMid`, `eno2SubcellAvgRight`,
  `eno2SubcellAvgLeft_eq`, `eno2SubcellAvgMid_eq`, `eno2SubcellAvgRight_eq`,
  `eno2LaxFriedrichsDissipation`, `eno2LaxFriedrichsDissipationLimit`,
  `tendsto_eno2LaxFriedrichsDissipation`, `eno2PaperDissipation_pos_counterexample`,
  `repairedEno2LaxFriedrichsDissipation`, `repairedEno2LaxFriedrichsDissipationLimit`,
  `repairedEno2LaxFriedrichsDissipation_nonpos`,
  `repairedEno2LaxFriedrichsDissipationLimit_nonpos`, `eno2EntropyPredictor`,
  `eno2EntropyPredictor_slopeLimited`.

## Source correspondence

- `gtscheme.tex` (`arXiv:2202.13999v1`), Section 3:
  - Definition 3 & slope-limiting remark (lines 210–225): `stencilValues`, `stencilInterval`,
    `IsEntropyInequalityPredictor`, `IsPaperLiteralEntropyInequalityPredictor`,
    `IsSlopeLimited`, `IsStrictlySlopeLimited`, `switchCellsLowerBound`,
    `switchCellsFloorLowerBound`.
  - Example 1 & Lemma 9 (lines 419–485): `godunovEntropyProduction`,
    `godunovEntropyProduction_nonpos`, `godunovPaperSwappedProduction_pos_counterexample`,
    `godunovRefDissipation`, `rawEntropyIndicator`, `godunovEntropyPredictor`,
    `godunovEntropyPredictor_mem_Icc`, `godunovEntropyPredictor_slopeLimited`,
    `le_godunovEntropyPredictor_of_shock`, `godunovEntropyPredictor_locallyLipschitz`.
  - Example 2 (lines 487–501): `laxFriedrichsNumericalEntropyFlux`,
    `laxFriedrichsEntropyProduction`, `laxFriedrichsEntropyProduction_nonpos`,
    `laxFriedrichsEntropyPredictor`, `laxFriedrichsEntropyPredictor_slopeLimited`.
  - Example 3 & subcell-averaging figure (lines 504–578): `eno2Slope`, `eno2Recon`,
    `eno2SubcellAvgLeft`, `eno2SubcellAvgMid`, `eno2SubcellAvgRight`,
    `eno2SubcellAvgLeft_eq`, `eno2SubcellAvgRight_eq`, `eno2LaxFriedrichsDissipation`,
    `eno2LaxFriedrichsDissipationLimit`, `tendsto_eno2LaxFriedrichsDissipation`,
    `eno2PaperDissipation_pos_counterexample`, `repairedEno2LaxFriedrichsDissipation_nonpos`,
    `eno2EntropyPredictor_slopeLimited`.

## Formalization Notes

1. **Definition 3 (`gtscheme.tex:213–214`)**: swaps the target values `0` and `1` in the
   piecewise limit (`0` when entropy is dissipated, `1` under entropy equality), opposite to
   Examples 1–3 (`gtscheme.tex:444–481`) where shocks map to `1` and smooth regions to `0`
   (`not_isPaperLiteral_of_isEntropyInequalityPredictor`).
2. **Example 1 (`gtscheme.tex:422`)**: writes the Godunov entropy flux difference with reversed
   arguments $F(u^n_{k+1}, u^n_k) - F(u^n_k, u^n_{k-1})$, which is positive on a right-moving
   Burgers shock (`godunovPaperSwappedProduction_pos_counterexample`); standard interface
   orientation $F^G(u^n_k, u^n_{k+1}) - F^G(u^n_{k-1}, u^n_k)$ restores $\le 0$ under CFL
   (`godunovEntropyProduction_nonpos`).
3. **Example 3 (`gtscheme.tex:507–510, 532, 539`)**: writes $+\lambda (F(v_l) - F(v_r)) / 2$
   instead of $+\lambda (F(v_r) - F(v_l)) / 2$ (yielding $+19 / 24 > 0$ on a Burgers shock) and
   selects slope $a_l$ when $a_l < a_r$ rather than comparing $|a_l|$ and $|a_r|$ (giving zero jump
   on a downward step in `eno2PaperDissipation_pos_counterexample`); the corrected flux sign gives
   $\le 0$ under CFL (`repairedEno2LaxFriedrichsDissipation_nonpos`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology
open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2202_13999

/-! ### 1. Asymptotic Entropy-Inequality Predictors and Slope-Limiting -/

/-- The `2 * p`-point stencil values `(u (i - p + 1), ..., u (i + p))` centered at interface
`i + 1 / 2`. -/
def stencilValues {m : ℕ} (p : ℕ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    Fin (2 * p) → Fin m → ℝ :=
  fun k ↦ u (i - (p : ℤ) + 1 + (k.1 : ℤ))

theorem stencilValues_def {m : ℕ} (p : ℕ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    stencilValues p u i = fun k ↦ u (i - (p : ℤ) + 1 + (k.1 : ℤ)) := by rfl

@[simp, grind =]
theorem stencilValues_apply {m : ℕ} (p : ℕ) (u : ℤ → Fin m → ℝ) (i : ℤ) (k : Fin (2 * p)) :
    stencilValues p u i k = u (i - (p : ℤ) + 1 + (k.1 : ℤ)) := by rfl

/-- Physical stencil interval `[xᵢ - (p - 1) * dx, xᵢ + p * dx]` spanned by a `2 * p`-point
stencil (`gtscheme.tex:213–214`). -/
def stencilInterval (p : ℕ) (xᵢ dx : ℝ) : Set ℝ :=
  Set.Icc (xᵢ - ((p : ℝ) - 1) * dx) (xᵢ + (p : ℝ) * dx)

theorem stencilInterval_def (p : ℕ) (xᵢ dx : ℝ) :
    stencilInterval p xᵢ dx = Set.Icc (xᵢ - ((p : ℝ) - 1) * dx) (xᵢ + (p : ℝ) * dx) := by rfl

/-- Convention-aligned asymptotic entropy-inequality predictor on a `2 * p`-point stencil:
takes values in `[0, 1]`, converges to `1` as `h → 0⁺` when entropy dissipation
`entropyProd x < 0` occurs in the stencil, and converges to `0` when `entropyProd x = 0`
throughout the stencil (consistent with Examples 1–3, `gtscheme.tex:444–481`). -/
def IsEntropyInequalityPredictor {m : ℕ} (p : ℕ) (α : (Fin (2 * p) → Fin m → ℝ) → ℝ)
    (uGrid : ℝ → ℤ → Fin m → ℝ) (dx : ℝ → ℝ) (xᵢ : ℝ) (i : ℤ) (entropyProd : ℝ → ℝ) : Prop :=
  (∀ v, α v ∈ Set.Icc (0 : ℝ) 1) ∧
    ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) →
      Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 1)) ∧
    ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval p xᵢ (dx h), entropyProd x = 0) →
      Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 0))

theorem isEntropyInequalityPredictor_def {m : ℕ} (p : ℕ) (α : (Fin (2 * p) → Fin m → ℝ) → ℝ)
    (uGrid : ℝ → ℤ → Fin m → ℝ) (dx : ℝ → ℝ) (xᵢ : ℝ) (i : ℤ) (entropyProd : ℝ → ℝ) :
    IsEntropyInequalityPredictor p α uGrid dx xᵢ i entropyProd =
      ((∀ v, α v ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 1)) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval p xᵢ (dx h), entropyProd x = 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 0))) := by rfl

@[grind =]
theorem isEntropyInequalityPredictor_iff {m : ℕ} (p : ℕ) (α : (Fin (2 * p) → Fin m → ℝ) → ℝ)
    (uGrid : ℝ → ℤ → Fin m → ℝ) (dx : ℝ → ℝ) (xᵢ : ℝ) (i : ℤ) (entropyProd : ℝ → ℝ) :
    IsEntropyInequalityPredictor p α uGrid dx xᵢ i entropyProd ↔
      (∀ v, α v ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 1)) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval p xᵢ (dx h), entropyProd x = 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 0)) := by rfl

/-- Literal transcription of `gtscheme.tex:213–214`, where the asymptotic targets `0` and `1`
are swapped relative to Examples 1–3 (`gtscheme.tex:444–481`). -/
def IsPaperLiteralEntropyInequalityPredictor {m : ℕ} (p : ℕ)
    (α : (Fin (2 * p) → Fin m → ℝ) → ℝ) (uGrid : ℝ → ℤ → Fin m → ℝ) (dx : ℝ → ℝ)
    (xᵢ : ℝ) (i : ℤ) (entropyProd : ℝ → ℝ) : Prop :=
  (∀ v, α v ∈ Set.Icc (0 : ℝ) 1) ∧
    ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) →
      Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 0)) ∧
    ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval p xᵢ (dx h), entropyProd x = 0) →
      Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 1))

theorem isPaperLiteralEntropyInequalityPredictor_def {m : ℕ} (p : ℕ)
    (α : (Fin (2 * p) → Fin m → ℝ) → ℝ) (uGrid : ℝ → ℤ → Fin m → ℝ) (dx : ℝ → ℝ)
    (xᵢ : ℝ) (i : ℤ) (entropyProd : ℝ → ℝ) :
    IsPaperLiteralEntropyInequalityPredictor p α uGrid dx xᵢ i entropyProd =
      ((∀ v, α v ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 0)) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval p xᵢ (dx h), entropyProd x = 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 1))) := by rfl

@[grind =]
theorem isPaperLiteralEntropyInequalityPredictor_iff {m : ℕ} (p : ℕ)
    (α : (Fin (2 * p) → Fin m → ℝ) → ℝ) (uGrid : ℝ → ℤ → Fin m → ℝ) (dx : ℝ → ℝ)
    (xᵢ : ℝ) (i : ℤ) (entropyProd : ℝ → ℝ) :
    IsPaperLiteralEntropyInequalityPredictor p α uGrid dx xᵢ i entropyProd ↔
      (∀ v, α v ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 0)) ∧
        ((∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval p xᵢ (dx h), entropyProd x = 0) →
          Tendsto (fun h ↦ α (stencilValues p (uGrid h) i)) (𝓝[>] 0) (nhds 1)) := by rfl

/-- On any grid family exhibiting asymptotic entropy dissipation, `IsEntropyInequalityPredictor`
and `IsPaperLiteralEntropyInequalityPredictor` are mutually exclusive (`gtscheme.tex:213–214`). -/
theorem not_isPaperLiteral_of_isEntropyInequalityPredictor {m : ℕ} {p : ℕ}
    {α : (Fin (2 * p) → Fin m → ℝ) → ℝ} {uGrid : ℝ → ℤ → Fin m → ℝ} {dx : ℝ → ℝ}
    {xᵢ : ℝ} {i : ℤ} {entropyProd : ℝ → ℝ}
    (hpred : IsEntropyInequalityPredictor p α uGrid dx xᵢ i entropyProd)
    (hdiss : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval p xᵢ (dx h), entropyProd x < 0) :
    ¬ IsPaperLiteralEntropyInequalityPredictor p α uGrid dx xᵢ i entropyProd := by
  intro hlit
  have h1 := hpred.2.1 hdiss
  have h0 := hlit.2.1 hdiss
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Non-vacuity witness for `IsEntropyInequalityPredictor` and
`not_isPaperLiteral_of_isEntropyInequalityPredictor` on a concrete dissipative jump stencil. -/
theorem isEntropyInequalityPredictor_witness :
    let α : (Fin 2 → Fin 2 → ℝ) → ℝ := fun v ↦ smoothStep5 (v 0 0 - v 1 0)
    let uGrid : ℝ → ℤ → Fin 2 → ℝ := fun _ k ↦ if k ≤ 0 then ![1, 0] else ![0, 0]
    let entropyProd : ℝ → ℝ := fun x ↦ if x = 0 then -1 else 0
    IsEntropyInequalityPredictor 1 α uGrid id 0 0 entropyProd ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval 1 0 h, entropyProd x < 0) ∧
      ¬ IsPaperLiteralEntropyInequalityPredictor 1 α uGrid id 0 0 entropyProd := by
  intro α uGrid entropyProd
  have h0_mem : ∀ h ∈ Set.Ioi (0 : ℝ), (0 : ℝ) ∈ stencilInterval 1 0 h := fun h hh ↦ by
    rw [stencilInterval_def, Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul, zero_add]
    exact ⟨le_rfl, hh.le⟩
  have hdiss : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ x ∈ stencilInterval 1 0 h, entropyProd x < 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ⟨0, h0_mem h hh, by simp [entropyProd]⟩
  have hcons_false :
      ¬ (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ stencilInterval 1 0 h, entropyProd x = 0) := by
    intro hcons
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (0 ∈ stencilInterval 1 0 h ∧ entropyProd 0 < 0) ∧
        (∀ x ∈ stencilInterval 1 0 h, entropyProd x = 0) := by
      filter_upwards [self_mem_nhdsWithin, hcons] with h hh hc
      exact ⟨⟨h0_mem h hh, by simp [entropyProd]⟩, hc⟩
    obtain ⟨h, ⟨hm, hlt⟩, hc⟩ := hev.exists
    linarith [hc 0 hm]
  have hval : ∀ h : ℝ, α (stencilValues 1 (uGrid h) 0) = 1 := fun h ↦ by
    simp [α, stencilValues_apply, uGrid, smoothStep5_one]
  have hpred : IsEntropyInequalityPredictor 1 α uGrid id 0 0 entropyProd := by
    refine ⟨fun v ↦ ⟨smoothStep5_nonneg _, smoothStep5_le_one _⟩, fun _ ↦ ?_, fun hc ↦ ?_⟩
    · simp only [hval]
      exact tendsto_const_nhds
    · exact absurd hc hcons_false
  exact ⟨hpred, hdiss, not_isPaperLiteral_of_isEntropyInequalityPredictor hpred hdiss⟩

/-- Grid-index slope limiting with bound `M`: `∀ i : ℤ, |α (i + 1) - α i| ≤ M`. -/
def IsSlopeLimited (M : ℝ) (α : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, |α (i + 1) - α i| ≤ M

theorem isSlopeLimited_def (M : ℝ) (α : ℤ → ℝ) :
    IsSlopeLimited M α = (∀ i : ℤ, |α (i + 1) - α i| ≤ M) := by rfl

@[simp, grind =]
theorem isSlopeLimited_iff (M : ℝ) (α : ℤ → ℝ) :
    IsSlopeLimited M α ↔ ∀ i : ℤ, |α (i + 1) - α i| ≤ M := by rfl

/-- Strict grid-index slope limiting with bound `M`: `∀ i : ℤ, |α (i + 1) - α i| < M`
(`gtscheme.tex:217`). -/
def IsStrictlySlopeLimited (M : ℝ) (α : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, |α (i + 1) - α i| < M

theorem isStrictlySlopeLimited_def (M : ℝ) (α : ℤ → ℝ) :
    IsStrictlySlopeLimited M α = (∀ i : ℤ, |α (i + 1) - α i| < M) := by rfl

@[simp, grind =]
theorem isStrictlySlopeLimited_iff (M : ℝ) (α : ℤ → ℝ) :
    IsStrictlySlopeLimited M α ↔ ∀ i : ℤ, |α (i + 1) - α i| < M := by rfl

theorem IsStrictlySlopeLimited.isSlopeLimited {M : ℝ} {α : ℤ → ℝ}
    (h : IsStrictlySlopeLimited M α) : IsSlopeLimited M α :=
  fun i ↦ (h i).le

/-- Multi-cell telescoping bound for `IsSlopeLimited M α`: if `i₀ ≤ i₁`, then
`|α i₁ - α i₀| ≤ M * ((i₁ - i₀ : ℤ) : ℝ)`. -/
theorem abs_sub_le_mul_of_isSlopeLimited {M : ℝ} {α : ℤ → ℝ}
    (hlim : IsSlopeLimited M α) {i₀ i₁ : ℤ} (hi : i₀ ≤ i₁) :
    |α i₁ - α i₀| ≤ M * ((i₁ - i₀ : ℤ) : ℝ) := by
  have hnat : ∀ n : ℕ, |α (i₀ + (n : ℤ)) - α i₀| ≤ M * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep : i₀ + ((k + 1 : ℕ) : ℤ) = (i₀ + (k : ℤ)) + 1 := by push_cast; ring
      rw [hstep, Nat.cast_succ]
      calc
        |α ((i₀ + (k : ℤ)) + 1) - α i₀|
            ≤ |α ((i₀ + (k : ℤ)) + 1) - α (i₀ + (k : ℤ))| + |α (i₀ + (k : ℤ)) - α i₀| :=
              abs_sub_le _ _ _
        _ ≤ M + M * (k : ℝ) := add_le_add (hlim (i₀ + (k : ℤ))) ih
        _ = M * ((k : ℝ) + 1) := by ring
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi)
  have hi₁ : i₁ = i₀ + (n : ℤ) := by omega
  have hcast : ((i₁ - i₀ : ℤ) : ℝ) = (n : ℝ) := by rw [hn]; simp
  rw [hcast, hi₁]
  exact hnat n

/-- Transition-width lower bound (`gtscheme.tex:222`): an `M`-slope-limited grid indicator with
`0 < M`, `α i₀ = 0`, and `α i₁ = 1` (`i₀ ≤ i₁`) satisfies `1 ≤ M * (i₁ - i₀)`. -/
theorem switchCellsLowerBound {M : ℝ} {α : ℤ → ℝ}
    (hlim : IsSlopeLimited M α) (_hM : 0 < M) {i₀ i₁ : ℤ} (hi : i₀ ≤ i₁)
    (h0 : α i₀ = 0) (h1 : α i₁ = 1) :
    1 ≤ M * ((i₁ - i₀ : ℤ) : ℝ) := by
  have h := abs_sub_le_mul_of_isSlopeLimited hlim hi
  rw [h0, h1, sub_zero, abs_one] at h
  exact h

/-- Integer transition-cell lower bound (`gtscheme.tex:222`): any `M`-slope-limited switch from
`0` to `1` spans at least `⌈1 / M⌉` and therefore at least `⌊1 / M⌋` mesh steps. -/
theorem switchCellsFloorLowerBound {M : ℝ} {α : ℤ → ℝ}
    (hlim : IsSlopeLimited M α) (hM : 0 < M) {i₀ i₁ : ℤ} (hi : i₀ ≤ i₁)
    (h0 : α i₀ = 0) (h1 : α i₁ = 1) :
    ⌊1 / M⌋ ≤ i₁ - i₀ := by
  have hbound := switchCellsLowerBound hlim hM hi h0 h1
  have hdiv : 1 / M ≤ ((i₁ - i₀ : ℤ) : ℝ) := by
    rw [div_le_iff₀ hM]; linarith
  exact (Int.floor_le_ceil (1 / M)).trans (Int.ceil_le.mpr hdiv)

/-! ### 2. Godunov Flux Entropy Inequality Predictor and Lemma 9 -/

/-- Conservative cell entropy production for the Godunov scheme (`gtscheme.tex:422`, with
standard interface argument order `(uCurr k, uCurr (k + 1))` and `(uCurr (k - 1), uCurr k)`). -/
def godunovEntropyProduction (f U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) : ℝ :=
  (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
    godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) / dx +
    (U (uNext k) - U (uCurr k)) / dt

theorem godunovEntropyProduction_def (f U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) :
    godunovEntropyProduction f U F dx dt uCurr uNext k =
      (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
        godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) / dx +
        (U (uNext k) - U (uCurr k)) / dt := by rfl

@[simp, grind =]
theorem godunovEntropyProduction_apply (f U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) :
    godunovEntropyProduction f U F dx dt uCurr uNext k =
      (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
        godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) / dx +
        (U (uNext k) - U (uCurr k)) / dt := by rfl

/-- One forward-Euler conservative step of Osher's scalar Godunov scheme. -/
def godunovStep (f : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  u k - (dt / dx) *
    (godunovFlux f (u k) (u (k + 1)) - godunovFlux f (u (k - 1)) (u k))

theorem godunovStep_def (f : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    godunovStep f dx dt u k =
      u k - (dt / dx) *
        (godunovFlux f (u k) (u (k + 1)) - godunovFlux f (u (k - 1)) (u k)) := by rfl

@[simp, grind =]
theorem godunovStep_apply (f : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    godunovStep f dx dt u k =
      u k - (dt / dx) *
        (godunovFlux f (u k) (u (k + 1)) - godunovFlux f (u (k - 1)) (u k)) := by rfl

/-- Single-step Godunov cell entropy dissipation `s^n_k` (`gtscheme.tex:422`). -/
def godunovCellDissipation (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  godunovEntropyProduction f U F dx dt u (godunovStep f dx dt u) k

theorem godunovCellDissipation_def (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    godunovCellDissipation f U F dx dt u k =
      godunovEntropyProduction f U F dx dt u (godunovStep f dx dt u) k := by rfl

private lemma midpoint_le_avg_of_monotone_deriv {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U)) (a b : ℝ) :
    U ((a + b) / 2) ≤ (U a + U b) / 2 := by
  have hord : ∀ x y : ℝ, x ≤ y → U ((x + y) / 2) ≤ (U x + U y) / 2 := fun x y hxy ↦ by
    rcases hxy.eq_or_lt with rfl | hlt
    · ring_nf; rfl
    · set m : ℝ := (x + y) / 2
      have hxm : x < m := by dsimp [m]; linarith
      have hmy : m < y := by dsimp [m]; linarith
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope U (deriv U) hxm
        (fun t _ ↦ (hU t).continuousAt.continuousWithinAt) (fun t _ ↦ (hU t).hasDerivAt)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope U (deriv U) hmy
        (fun t _ ↦ (hU t).continuousAt.continuousWithinAt) (fun t _ ↦ (hU t).hasDerivAt)
      rw [eq_div_iff (sub_pos.mpr hxm).ne'] at hs₁
      rw [eq_div_iff (sub_pos.mpr hmy).ne'] at hs₂
      have hdiff : U m - U x ≤ U y - U m := by
        rw [← hs₁, ← hs₂, show m - x = y - m by dsimp [m]; ring]
        exact mul_le_mul_of_nonneg_right (hU_mono (hc₁.2.trans hc₂.1).le) (sub_pos.mpr hmy).le
      linarith
  rcases le_total a b with hab | hba
  · exact hord a b hab
  · rw [add_comm a b, add_comm (U a) (U b)]; exact hord b a hba

/-- Right half-cell discrete Godunov entropy inequality for any differentiable flux `f` and
convex differentiable entropy `U` under half-cell CFL `μ * |deriv f w| ≤ 1` on
`Set.uIcc uL uR`. -/
theorem godunov_halfCell_discrete_right {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ u, HasDerivAt F (deriv U u * deriv f u) u)
    {μ uL uR : ℝ} (hμ : 0 ≤ μ)
    (hcfl : ∀ w ∈ Set.uIcc uL uR, μ * |deriv f w| ≤ 1) :
    U (uR + μ * (godunovFlux f uL uR - f uR)) - U uR +
      μ * (F uR - godunovEntropyFlux f F uL uR) ≤ 0 := by
  set uStar := godunovInterfaceState f uL uR
  have huStar_mem : uStar ∈ Set.uIcc uL uR := godunovInterfaceState_mem_uIcc f uL uR
  have huStar_flux : f uStar = godunovFlux f uL uR :=
    apply_godunovInterfaceState_eq_godunovFlux hf.continuous.continuousOn
  let m : ℝ → ℝ := fun w ↦ w + μ * (f uStar - f w)
  let Φ : ℝ → ℝ := fun w ↦ U (m w) - U w + μ * (F w - F uStar)
  have hΦ_star : Φ uStar = 0 := by simp [Φ, m]
  have hm_deriv : ∀ w : ℝ, HasDerivAt m (1 - μ * deriv f w) w := fun w ↦ by
    convert (hasDerivAt_id' w).add (((hf w).hasDerivAt.const_sub (f uStar)).const_mul μ) using 1
    ring
  have hΦ_deriv : ∀ w : ℝ,
      HasDerivAt Φ ((1 - μ * deriv f w) * (deriv U (m w) - deriv U w)) w := fun w ↦ by
    rw [show (1 - μ * deriv f w) * (deriv U (m w) - deriv U w) =
      deriv U (m w) * (1 - μ * deriv f w) - deriv U w + μ * (deriv U w * deriv f w) by ring]
    exact (((hU (m w)).hasDerivAt.comp w (hm_deriv w)).fun_sub (hU w).hasDerivAt).fun_add
      (((hF w).sub_const (F uStar)).const_mul μ)
  have hcfl_nn : ∀ w ∈ Set.uIcc uL uR, 0 ≤ 1 - μ * deriv f w := fun w hw ↦ by
    have habs : |μ * deriv f w| ≤ 1 := by rw [abs_mul, abs_of_nonneg hμ]; exact hcfl w hw
    linarith [(abs_le.mp habs).2]
  have hΦ_uR : Φ uR ≤ 0 := by
    by_cases hle : uL ≤ uR
    · rw [Set.uIcc_of_le hle] at huStar_mem
      have hanti : AntitoneOn Φ (Set.Icc uStar uR) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc uStar uR)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt) fun w hw ↦ by
            have hw_int := interior_subset hw
            have hw_uIcc : w ∈ Set.uIcc uL uR :=
              (Set.uIcc_of_le hle).symm ▸ ⟨huStar_mem.1.trans hw_int.1, hw_int.2⟩
            have hflux : f uStar ≤ f w := huStar_flux.trans_le
              (godunovFlux_le_of_le hf.continuous.continuousOn (Set.uIcc_of_le hle ▸ hw_uIcc))
            have hm_le : m w ≤ w := by
              dsimp only [m]; linarith [mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hflux)]
            exact mul_nonpos_of_nonneg_of_nonpos (hcfl_nn w hw_uIcc)
              (sub_nonpos.mpr (hU_mono hm_le))
      linarith [hanti ⟨le_rfl, huStar_mem.2⟩ ⟨huStar_mem.2, le_rfl⟩ huStar_mem.2, hΦ_star]
    · have hlt : uR < uL := lt_of_not_ge hle
      rw [Set.uIcc_of_ge hlt.le] at huStar_mem
      have hmono : MonotoneOn Φ (Set.Icc uR uStar) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uR uStar)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt) fun w hw ↦ by
            have hw_int := interior_subset hw
            have hw_uIcc : w ∈ Set.uIcc uL uR :=
              (Set.uIcc_of_ge hlt.le).symm ▸ ⟨hw_int.1, hw_int.2.trans huStar_mem.2⟩
            have hflux : f w ≤ f uStar := (le_godunovFlux_of_le hf.continuous.continuousOn
              (Set.uIcc_of_ge hlt.le ▸ hw_uIcc)).trans_eq huStar_flux.symm
            have hw_le : w ≤ m w := by
              dsimp only [m]; linarith [mul_nonneg hμ (sub_nonneg.mpr hflux)]
            exact mul_nonneg (hcfl_nn w hw_uIcc) (sub_nonneg.mpr (hU_mono hw_le))
      linarith [hmono ⟨le_rfl, huStar_mem.1⟩ ⟨huStar_mem.1, le_rfl⟩ huStar_mem.1, hΦ_star]
  rw [godunovEntropyFlux_def, ← huStar_flux]
  exact hΦ_uR

/-- Left half-cell discrete Godunov entropy inequality for any differentiable flux `f` and
convex differentiable entropy `U` under half-cell CFL `μ * |deriv f w| ≤ 1` on
`Set.uIcc uL uR`. -/
theorem godunov_halfCell_discrete_left {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ u, HasDerivAt F (deriv U u * deriv f u) u)
    {μ uL uR : ℝ} (hμ : 0 ≤ μ)
    (hcfl : ∀ w ∈ Set.uIcc uL uR, μ * |deriv f w| ≤ 1) :
    U (uL - μ * (godunovFlux f uL uR - f uL)) - U uL +
      μ * (godunovEntropyFlux f F uL uR - F uL) ≤ 0 := by
  set uStar := godunovInterfaceState f uL uR
  have huStar_mem : uStar ∈ Set.uIcc uL uR := godunovInterfaceState_mem_uIcc f uL uR
  have huStar_flux : f uStar = godunovFlux f uL uR :=
    apply_godunovInterfaceState_eq_godunovFlux hf.continuous.continuousOn
  let n : ℝ → ℝ := fun w ↦ w - μ * (f uStar - f w)
  let Ψ : ℝ → ℝ := fun w ↦ U (n w) - U w + μ * (F uStar - F w)
  have hΨ_star : Ψ uStar = 0 := by simp [Ψ, n]
  have hn_deriv : ∀ w : ℝ, HasDerivAt n (1 + μ * deriv f w) w := fun w ↦ by
    convert (hasDerivAt_id' w).sub (((hf w).hasDerivAt.const_sub (f uStar)).const_mul μ) using 1
    ring
  have hΨ_deriv : ∀ w : ℝ,
      HasDerivAt Ψ ((1 + μ * deriv f w) * (deriv U (n w) - deriv U w)) w := fun w ↦ by
    rw [show (1 + μ * deriv f w) * (deriv U (n w) - deriv U w) =
      deriv U (n w) * (1 + μ * deriv f w) - deriv U w + μ * -(deriv U w * deriv f w) by ring]
    exact (((hU (n w)).hasDerivAt.comp w (hn_deriv w)).fun_sub (hU w).hasDerivAt).fun_add
      (((hF w).const_sub (F uStar)).const_mul μ)
  have hcfl_nn : ∀ w ∈ Set.uIcc uL uR, 0 ≤ 1 + μ * deriv f w := fun w hw ↦ by
    have habs : |μ * deriv f w| ≤ 1 := by rw [abs_mul, abs_of_nonneg hμ]; exact hcfl w hw
    linarith [(abs_le.mp habs).1]
  have hΨ_uL : Ψ uL ≤ 0 := by
    by_cases hle : uL ≤ uR
    · rw [Set.uIcc_of_le hle] at huStar_mem
      have hmono : MonotoneOn Ψ (Set.Icc uL uStar) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uL uStar)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt) fun w hw ↦ by
            have hw_int := interior_subset hw
            have hw_uIcc : w ∈ Set.uIcc uL uR :=
              (Set.uIcc_of_le hle).symm ▸ ⟨hw_int.1, hw_int.2.trans huStar_mem.2⟩
            have hflux : f uStar ≤ f w := huStar_flux.trans_le
              (godunovFlux_le_of_le hf.continuous.continuousOn (Set.uIcc_of_le hle ▸ hw_uIcc))
            have hw_le : w ≤ n w := by
              dsimp only [n]; linarith [mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hflux)]
            exact mul_nonneg (hcfl_nn w hw_uIcc) (sub_nonneg.mpr (hU_mono hw_le))
      linarith [hmono ⟨le_rfl, huStar_mem.1⟩ ⟨huStar_mem.1, le_rfl⟩ huStar_mem.1, hΨ_star]
    · have hlt : uR < uL := lt_of_not_ge hle
      rw [Set.uIcc_of_ge hlt.le] at huStar_mem
      have hanti : AntitoneOn Ψ (Set.Icc uStar uL) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc uStar uL)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt) fun w hw ↦ by
            have hw_int := interior_subset hw
            have hw_uIcc : w ∈ Set.uIcc uL uR :=
              (Set.uIcc_of_ge hlt.le).symm ▸ ⟨huStar_mem.1.trans hw_int.1, hw_int.2⟩
            have hflux : f w ≤ f uStar := (le_godunovFlux_of_le hf.continuous.continuousOn
              (Set.uIcc_of_ge hlt.le ▸ hw_uIcc)).trans_eq huStar_flux.symm
            have hn_le : n w ≤ w := by
              dsimp only [n]; linarith [mul_nonneg hμ (sub_nonneg.mpr hflux)]
            exact mul_nonpos_of_nonneg_of_nonpos (hcfl_nn w hw_uIcc)
              (sub_nonpos.mpr (hU_mono hn_le))
      linarith [hanti ⟨le_rfl, huStar_mem.2⟩ ⟨huStar_mem.2, le_rfl⟩ huStar_mem.2, hΨ_star]
  rw [godunovEntropyFlux_def, ← huStar_flux]
  exact hΨ_uL

/-- Nonpositivity of discrete Godunov cell entropy production (`gtscheme.tex:422`) for any
differentiable scalar flux `f` and convex differentiable entropy `U` under the standard CFL
condition `(dt / dx) * |deriv f w| ≤ 1 / 2` across both cell-interface Riemann intervals. -/
theorem godunovEntropyProduction_nonpos {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ u, HasDerivAt F (deriv U u * deriv f u) u)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    {uCurr uNext : ℤ → ℝ} (k : ℤ)
    (huNext : uNext k = uCurr k - (dt / dx) *
      (godunovFlux f (uCurr k) (uCurr (k + 1)) - godunovFlux f (uCurr (k - 1)) (uCurr k)))
    (hcfl : ∀ w ∈ Set.uIcc (uCurr (k - 1)) (uCurr k) ∪ Set.uIcc (uCurr k) (uCurr (k + 1)),
      (dt / dx) * |deriv f w| ≤ 1 / 2) :
    godunovEntropyProduction f U F dx dt uCurr uNext k ≤ 0 := by
  let μ : ℝ := 2 * (dt / dx)
  have hμ : 0 ≤ μ := by positivity
  have hright := godunov_halfCell_discrete_right hf hU hU_mono hF hμ
    (fun w hw ↦ by dsimp [μ]; linarith [hcfl w (Set.mem_union_left _ hw)])
  have hleft := godunov_halfCell_discrete_left hf hU hU_mono hF hμ
    (fun w hw ↦ by dsimp [μ]; linarith [hcfl w (Set.mem_union_right _ hw)])
  let vL : ℝ := uCurr k + μ * (godunovFlux f (uCurr (k - 1)) (uCurr k) - f (uCurr k))
  let vR : ℝ := uCurr k - μ * (godunovFlux f (uCurr k) (uCurr (k + 1)) - f (uCurr k))
  have hjensen : U (uNext k) ≤ (U vL + U vR) / 2 :=
    (show (vL + vR) / 2 = uNext k by rw [huNext]; dsimp [vL, vR, μ]; ring) ▸
      midpoint_le_avg_of_monotone_deriv hU hU_mono vL vR
  have hdt_bound : U (uNext k) - U (uCurr k) +
      (dt / dx) * (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
        godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) ≤ 0 := by
    have havg : (U vL - U (uCurr k) +
          μ * (F (uCurr k) - godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) +
        (U vR - U (uCurr k) +
          μ * (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) - F (uCurr k)))) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (add_nonpos hright hleft) (by norm_num)
    have hid : (U vL - U (uCurr k) +
          μ * (F (uCurr k) - godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) +
        (U vR - U (uCurr k) +
          μ * (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) - F (uCurr k)))) / 2 =
        (U vL + U vR) / 2 - U (uCurr k) +
          (dt / dx) * (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
            godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) := by dsimp [μ]; ring
    linarith
  rw [godunovEntropyProduction_apply, show (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
      godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k)) / dx + (U (uNext k) - U (uCurr k)) / dt =
    (U (uNext k) - U (uCurr k) + (dt / dx) * (godunovEntropyFlux f F (uCurr k) (uCurr (k + 1)) -
      godunovEntropyFlux f F (uCurr (k - 1)) (uCurr k))) / dt by
        field_simp [hdx.ne', hdt.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg hdt_bound hdt.le

/-- Discrete Godunov cell dissipation `godunovCellDissipation` is nonpositive under standard
CFL (`gtscheme.tex:422`). -/
theorem godunovCellDissipation_nonpos {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ u, HasDerivAt F (deriv U u * deriv f u) u)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (u : ℤ → ℝ) (k : ℤ)
    (hcfl : ∀ w ∈ Set.uIcc (u (k - 1)) (u k) ∪ Set.uIcc (u k) (u (k + 1)),
      (dt / dx) * |deriv f w| ≤ 1 / 2) :
    godunovCellDissipation f U F dx dt u k ≤ 0 :=
  godunovEntropyProduction_nonpos hf hU hU_mono hF hdx hdt k (godunovStep_apply f dx dt u k) hcfl

/-- Sharper CFL = 1 verification for linear advection `f u = c * u` with quadratic entropy
`U u = u ^ 2 / 2` and flux `F u = c * u ^ 2 / 2` under `(dt / dx) * |c| ≤ 1`. -/
theorem godunovEntropyProduction_nonpos_linear (c : ℝ) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcfl : (dt / dx) * |c| ≤ 1)
    (uCurr : ℤ → ℝ) (k : ℤ) :
    godunovEntropyProduction (fun u ↦ c * u) (fun u ↦ u ^ 2 / 2) (fun u ↦ c * u ^ 2 / 2)
      dx dt uCurr (godunovStep (fun u ↦ c * u) dx dt uCurr) k ≤ 0 := by
  let f : ℝ → ℝ := fun u ↦ c * u
  let U : ℝ → ℝ := fun u ↦ u ^ 2 / 2
  let F : ℝ → ℝ := fun u ↦ c * u ^ 2 / 2
  have hf_cont : Continuous f := by fun_prop
  set uL := uCurr (k - 1)
  set uM := uCurr k
  set uR := uCurr (k + 1)
  rw [godunovEntropyProduction_apply, godunovStep_apply]
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc] at hcfl
    have hflx : ∀ a b : ℝ, godunovFlux f a b = c * a := fun a b ↦ by
      dsimp [f]
      rw [godunovFlux_mul_left, max_eq_left hc, min_eq_right hc, zero_mul, add_zero]
    have hist : ∀ a b : ℝ, godunovEntropyFlux f F a b = c * a ^ 2 / 2 := fun a b ↦ by
      rw [godunovEntropyFlux_def]
      have hat := apply_godunovInterfaceState_eq_godunovFlux (f := f) (uL := a) (uR := b)
        hf_cont.continuousOn
      rw [hflx a b] at hat
      rcases hc.eq_or_lt with rfl | hc_pos
      · simp [F]
      · rw [mul_left_cancel₀ hc_pos.ne' hat]
    rw [hflx, hflx, hist, hist]
    have hid : (c * uM ^ 2 / 2 - c * uL ^ 2 / 2) / dx +
        ((uM - (dt / dx) * (c * uM - c * uL)) ^ 2 / 2 - uM ^ 2 / 2) / dt =
        (c * ((dt / dx) * c - 1) * (uM - uL) ^ 2) / (2 * dx) := by
      field_simp [hdx.ne', hdt.ne']
      ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hcfl)) (sq_nonneg _))
      (by positivity)
  · rw [abs_of_neg hc] at hcfl
    have hflx : ∀ a b : ℝ, godunovFlux f a b = c * b := fun a b ↦ by
      dsimp [f]
      rw [godunovFlux_mul_left, max_eq_right hc.le, min_eq_left hc.le, zero_mul, zero_add]
    have hist : ∀ a b : ℝ, godunovEntropyFlux f F a b = c * b ^ 2 / 2 := fun a b ↦ by
      rw [godunovEntropyFlux_def]
      have hat := apply_godunovInterfaceState_eq_godunovFlux (f := f) (uL := a) (uR := b)
        hf_cont.continuousOn
      rw [hflx a b] at hat
      rw [mul_left_cancel₀ hc.ne hat]
    rw [hflx, hflx, hist, hist]
    have hid : (c * uR ^ 2 / 2 - c * uM ^ 2 / 2) / dx +
        ((uM - (dt / dx) * (c * uR - c * uM)) ^ 2 / 2 - uM ^ 2 / 2) / dt =
        ((-c) * ((dt / dx) * (-c) - 1) * (uR - uM) ^ 2) / (2 * dx) := by
      field_simp [hdx.ne', hdt.ne']
      ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hc.le) (sub_nonpos.mpr hcfl))
        (sq_nonneg _))
      (by positivity)

/-- Literal formula from `gtscheme.tex:422` with swapped interface arguments
`F^G(u_{k+1}, u_k) - F^G(u_k, u_{k-1})`. -/
def godunovPaperSwappedProduction (f U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) : ℝ :=
  (godunovEntropyFlux f F (uCurr (k + 1)) (uCurr k) -
    godunovEntropyFlux f F (uCurr k) (uCurr (k - 1))) / dx +
    (U (uNext k) - U (uCurr k)) / dt

theorem godunovPaperSwappedProduction_def (f U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) :
    godunovPaperSwappedProduction f U F dx dt uCurr uNext k =
      (godunovEntropyFlux f F (uCurr (k + 1)) (uCurr k) -
        godunovEntropyFlux f F (uCurr k) (uCurr (k - 1))) / dx +
        (U (uNext k) - U (uCurr k)) / dt := by rfl

/-- Burgers counterexample (`f u = u ^ 2 / 2`, `U u = u ^ 2 / 2`, `F u = u ^ 3 / 3`,
`u_{k-1} = 0, u_k = 0, u_{k+1} = 2`) showing that the swapped interface order in
`gtscheme.tex:422` produces `+8 / (3 * dx) > 0` for all `0 < dx` and `dt ≠ 0`. -/
theorem godunovPaperSwappedProduction_pos_counterexample {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : dt ≠ 0) :
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let U : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let F : ℝ → ℝ := fun u ↦ u ^ 3 / 3
    let uCurr : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 2
    let uNext : ℤ → ℝ := godunovStep f dx dt uCurr
    godunovPaperSwappedProduction f U F dx dt uCurr uNext 0 = 8 / (3 * dx) ∧
      0 < godunovPaperSwappedProduction f U F dx dt uCurr uNext 0 := by
  intro f U F uCurr uNext
  have hum1 : uCurr (-1) = 0 := by simp [uCurr]
  have hu0 : uCurr 0 = 0 := by simp [uCurr]
  have hu1 : uCurr 1 = 2 := by simp [uCurr]
  have hflx02 : godunovFlux f 0 2 = 0 := by
    rw [godunovFlux_half_sq]; norm_num
  have huNext0 : uNext 0 = 0 := by
    change godunovStep f dx dt uCurr 0 = 0
    rw [godunovStep_apply, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
      hum1, hu0, hu1, godunovFlux_self, hflx02]
    ring
  have hist20 : godunovInterfaceState f 2 0 = 2 := by
    have hmem : godunovInterfaceState f 2 0 ∈ Set.Icc (0 : ℝ) 2 := by
      simpa only [Set.uIcc_of_ge (by norm_num : (0 : ℝ) ≤ 2)] using
        godunovInterfaceState_mem_uIcc f 2 0
    have hat : f (godunovInterfaceState f 2 0) = godunovFlux f 2 0 :=
      apply_godunovInterfaceState_eq_godunovFlux
        ((continuous_pow 2).div_const 2).continuousOn
    rw [godunovFlux_half_sq_two_zero] at hat
    dsimp only [f] at hat
    nlinarith [hmem.1, hmem.2]
  have hF20 : godunovEntropyFlux f F 2 0 = 8 / 3 := by
    rw [godunovEntropyFlux_def, hist20]; dsimp only [F]; norm_num
  have hval : godunovPaperSwappedProduction f U F dx dt uCurr uNext 0 = 8 / (3 * dx) := by
    rw [godunovPaperSwappedProduction, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
      hum1, hu0, hu1, huNext0, godunovEntropyFlux_self, hF20]
    dsimp only [U]
    field_simp [hdx.ne', hdt]
    norm_num
  exact ⟨hval, by rw [hval]; positivity⟩

/-- Upward Riemann step initial grid `u_1(x, 0)` (`uMinus` for `k < 0`, `uPlus` for `0 ≤ k`),
`gtscheme.tex:436`. -/
def riemannStepUp (uMinus uPlus : ℝ) (k : ℤ) : ℝ :=
  if k < 0 then uMinus else uPlus

theorem riemannStepUp_def (uMinus uPlus : ℝ) (k : ℤ) :
    riemannStepUp uMinus uPlus k = if k < 0 then uMinus else uPlus := by rfl

/-- Downward Riemann step initial grid `u_2(x, 0)` (`uPlus` for `k < 0`, `uMinus` for `0 ≤ k`),
`gtscheme.tex:436`. -/
def riemannStepDown (uMinus uPlus : ℝ) (k : ℤ) : ℝ :=
  if k < 0 then uPlus else uMinus

theorem riemannStepDown_def (uMinus uPlus : ℝ) (k : ℤ) :
    riemannStepDown uMinus uPlus k = if k < 0 then uPlus else uMinus := by rfl

theorem godunovCellDissipation_riemannStepUp_eq_zero (f U F : ℝ → ℝ) {dx dt : ℝ}
    (_hdx : dx ≠ 0) (_hdt : dt ≠ 0) (uMinus uPlus : ℝ) {k : ℤ} (hk1 : k ≠ -1) (hk0 : k ≠ 0) :
    godunovCellDissipation f U F dx dt (riemannStepUp uMinus uPlus) k = 0 := by
  rw [godunovCellDissipation_def, godunovEntropyProduction_apply, godunovStep_apply]
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · have hstep : ∀ j : ℤ, j < 0 → riemannStepUp uMinus uPlus j = uMinus :=
      fun j hj ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hj h)
    rw [hstep (k - 1) (by omega), hstep (k + 1) (by omega), hstep k hlt,
      godunovFlux_self, godunovEntropyFlux_self]
    simp only [sub_self, mul_zero, sub_zero, zero_div, add_zero]
  · have hstep : ∀ j : ℤ, 0 ≤ j → riemannStepUp uMinus uPlus j = uPlus :=
      fun j hj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hj))
    rw [hstep (k - 1) (by omega), hstep (k + 1) (by omega), hstep k hgt.le,
      godunovFlux_self, godunovEntropyFlux_self]
    simp only [sub_self, mul_zero, sub_zero, zero_div, add_zero]

theorem godunovCellDissipation_riemannStepDown_eq_zero (f U F : ℝ → ℝ) {dx dt : ℝ}
    (_hdx : dx ≠ 0) (_hdt : dt ≠ 0) (uMinus uPlus : ℝ) {k : ℤ} (hk1 : k ≠ -1) (hk0 : k ≠ 0) :
    godunovCellDissipation f U F dx dt (riemannStepDown uMinus uPlus) k = 0 := by
  rw [godunovCellDissipation_def, godunovEntropyProduction_apply, godunovStep_apply]
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · have hstep : ∀ j : ℤ, j < 0 → riemannStepDown uMinus uPlus j = uPlus :=
      fun j hj ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hj h)
    rw [hstep (k - 1) (by omega), hstep (k + 1) (by omega), hstep k hlt,
      godunovFlux_self, godunovEntropyFlux_self]
    simp only [sub_self, mul_zero, sub_zero, zero_div, add_zero]
  · have hstep : ∀ j : ℤ, 0 ≤ j → riemannStepDown uMinus uPlus j = uMinus :=
      fun j hj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hj))
    rw [hstep (k - 1) (by omega), hstep (k + 1) (by omega), hstep k hgt.le,
      godunovFlux_self, godunovEntropyFlux_self]
    simp only [sub_self, mul_zero, sub_zero, zero_div, add_zero]

/-- Reference strong-shock dissipation `s^ref` obtained from the two extreme Riemann problems
`riemannStepUp uMinus uPlus` and `riemannStepDown uMinus uPlus` (`gtscheme.tex:440`). -/
def godunovRefDissipation (f U F : ℝ → ℝ) (dx dt uMinus uPlus : ℝ) : ℝ :=
  min
    (min (godunovCellDissipation f U F dx dt (riemannStepUp uMinus uPlus) (-1))
      (godunovCellDissipation f U F dx dt (riemannStepUp uMinus uPlus) 0))
    (min (godunovCellDissipation f U F dx dt (riemannStepDown uMinus uPlus) (-1))
      (godunovCellDissipation f U F dx dt (riemannStepDown uMinus uPlus) 0))

theorem godunovRefDissipation_def (f U F : ℝ → ℝ) (dx dt uMinus uPlus : ℝ) :
    godunovRefDissipation f U F dx dt uMinus uPlus =
      min
        (min (godunovCellDissipation f U F dx dt (riemannStepUp uMinus uPlus) (-1))
          (godunovCellDissipation f U F dx dt (riemannStepUp uMinus uPlus) 0))
        (min (godunovCellDissipation f U F dx dt (riemannStepDown uMinus uPlus) (-1))
          (godunovCellDissipation f U F dx dt (riemannStepDown uMinus uPlus) 0)) := by rfl

private lemma riemannStepUp_mem_uIcc (uMinus uPlus : ℝ) (j : ℤ) :
    riemannStepUp uMinus uPlus j ∈ Set.uIcc uMinus uPlus := by
  dsimp [riemannStepUp]; split_ifs <;> [exact Set.left_mem_uIcc; exact Set.right_mem_uIcc]

private lemma riemannStepDown_mem_uIcc (uMinus uPlus : ℝ) (j : ℤ) :
    riemannStepDown uMinus uPlus j ∈ Set.uIcc uMinus uPlus := by
  dsimp [riemannStepDown]; split_ifs <;> [exact Set.right_mem_uIcc; exact Set.left_mem_uIcc]

/-- Under standard half-CFL on `Set.uIcc uMinus uPlus`, `godunovRefDissipation` is a global
lower bound for `godunovCellDissipation` over all cells `k : ℤ` of both Riemann problems. -/
theorem godunovRefDissipation_le_cellDissipation {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ u, HasDerivAt F (deriv U u * deriv f u) u)
    {dx dt uMinus uPlus : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (hcfl : ∀ w ∈ Set.uIcc uMinus uPlus, (dt / dx) * |deriv f w| ≤ 1 / 2) (k : ℤ) :
    godunovRefDissipation f U F dx dt uMinus uPlus ≤
        godunovCellDissipation f U F dx dt (riemannStepUp uMinus uPlus) k ∧
      godunovRefDissipation f U F dx dt uMinus uPlus ≤
        godunovCellDissipation f U F dx dt (riemannStepDown uMinus uPlus) k := by
  have href_nonpos : godunovRefDissipation f U F dx dt uMinus uPlus ≤ 0 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans
      (godunovCellDissipation_nonpos hf hU hU_mono hF hdx hdt _ (-1) fun w hw ↦ hcfl w <| by
        rcases hw with hw | hw <;>
          exact Set.uIcc_subset_uIcc (riemannStepUp_mem_uIcc _ _ _)
            (riemannStepUp_mem_uIcc _ _ _) hw))
  refine ⟨?_, ?_⟩
  · by_cases hk1 : k = -1
    · subst hk1; exact (min_le_left _ _).trans (min_le_left _ _)
    · by_cases hk0 : k = 0
      · subst hk0; exact (min_le_left _ _).trans (min_le_right _ _)
      · rwa [godunovCellDissipation_riemannStepUp_eq_zero f U F hdx.ne' hdt.ne' _ _ hk1 hk0]
  · by_cases hk1 : k = -1
    · subst hk1; exact (min_le_right _ _).trans (min_le_left _ _)
    · by_cases hk0 : k = 0
      · subst hk0; exact (min_le_right _ _).trans (min_le_right _ _)
      · rwa [godunovCellDissipation_riemannStepDown_eq_zero f U F hdx.ne' hdt.ne' _ _ hk1 hk0]

/-- Raw smoothstep entropy-dissipation indicator `r^n_k = H_sm((s^n_k / s^ref - a) / b)`
(`gtscheme.tex:444`). -/
def rawEntropyIndicator (s : ℤ → ℝ) (sRef a b : ℝ) (k : ℤ) : ℝ :=
  smoothStep5 ((s k / sRef - a) / b)

theorem rawEntropyIndicator_def (s : ℤ → ℝ) (sRef a b : ℝ) (k : ℤ) :
    rawEntropyIndicator s sRef a b k = smoothStep5 ((s k / sRef - a) / b) := by rfl

@[simp, grind =]
theorem rawEntropyIndicator_apply (s : ℤ → ℝ) (sRef a b : ℝ) (k : ℤ) :
    rawEntropyIndicator s sRef a b k = smoothStep5 ((s k / sRef - a) / b) := by rfl

theorem rawEntropyIndicator_mem_Icc (s : ℤ → ℝ) (sRef a b : ℝ) (k : ℤ) :
    rawEntropyIndicator s sRef a b k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothStep5_nonneg _, smoothStep5_le_one _⟩

theorem rawEntropyIndicator_eq_one_of_le {s : ℤ → ℝ} {sRef a b : ℝ} (hb : 0 < b) {k : ℤ}
    (hk : a + b ≤ s k / sRef) : rawEntropyIndicator s sRef a b k = 1 := by
  rw [rawEntropyIndicator_apply]; apply smoothStep5_of_one_le; rw [le_div_iff₀ hb]; linarith

theorem rawEntropyIndicator_eq_zero_of_le {s : ℤ → ℝ} {sRef a b : ℝ} (hb : 0 < b) {k : ℤ}
    (hk : s k / sRef ≤ a) : rawEntropyIndicator s sRef a b k = 0 := by
  rw [rawEntropyIndicator_apply]; apply smoothStep5_of_le_zero; rw [div_le_iff₀ hb]; linarith

/-- Discrete sup-mollified entropy inequality predictor `α^n = r^n ⊛ h_R`
(`gtscheme.tex:466`). -/
def godunovEntropyPredictor (s : ℤ → ℝ) (sRef a b R : ℝ) (i : ℤ) : ℝ :=
  gridSupMollify (rawEntropyIndicator s sRef a b) (fun k : ℤ ↦ rescaledCutHat R (k : ℝ)) i

theorem godunovEntropyPredictor_def (s : ℤ → ℝ) (sRef a b R : ℝ) (i : ℤ) :
    godunovEntropyPredictor s sRef a b R i =
      gridSupMollify (rawEntropyIndicator s sRef a b)
        (fun k : ℤ ↦ rescaledCutHat R (k : ℝ)) i := by rfl

@[simp, grind =]
theorem godunovEntropyPredictor_apply (s : ℤ → ℝ) (sRef a b R : ℝ) (i : ℤ) :
    godunovEntropyPredictor s sRef a b R i =
      gridSupMollify (rawEntropyIndicator s sRef a b)
        (fun k : ℤ ↦ rescaledCutHat R (k : ℝ)) i := by rfl

private lemma isBounded_range_rawEntropyIndicator (s : ℤ → ℝ) (sRef a b : ℝ) :
    Bornology.IsBounded (Set.range (rawEntropyIndicator s sRef a b)) :=
  (Metric.isBounded_Icc (0 : ℝ) 1).subset <| by
    rintro _ ⟨k, rfl⟩; exact rawEntropyIndicator_mem_Icc s sRef a b k

private lemma isBounded_range_rescaledCutHat_int (R : ℝ) :
    Bornology.IsBounded (Set.range (fun k : ℤ ↦ rescaledCutHat R (k : ℝ))) :=
  (Metric.isBounded_Icc (0 : ℝ) 1).subset <| by
    rintro _ ⟨k, rfl⟩
    dsimp only; rw [rescaledCutHat_def]; exact ⟨cutHat_nonneg _, cutHat_le_one _⟩

private lemma sSup_abs_rawEntropyIndicator_le_one (s : ℤ → ℝ) (sRef a b : ℝ) :
    sSup (Set.range (fun j : ℤ ↦ |rawEntropyIndicator s sRef a b j|)) ≤ 1 :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hm := rawEntropyIndicator_mem_Icc s sRef a b j
    exact (abs_of_nonneg hm.1).symm ▸ hm.2

private lemma sSup_abs_rescaledCutHat_int_le_one (R : ℝ) :
    sSup (Set.range (fun k : ℤ ↦ |rescaledCutHat R (k : ℝ)|)) ≤ 1 :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [rescaledCutHat_def, abs_of_nonneg (cutHat_nonneg _)]
    exact cutHat_le_one _

/-- `godunovEntropyPredictor` always takes values in `[0, 1]`. -/
theorem godunovEntropyPredictor_mem_Icc (s : ℤ → ℝ) (sRef a b R : ℝ) (i : ℤ) :
    godunovEntropyPredictor s sRef a b R i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [godunovEntropyPredictor_def]
  exact gridSupMollify_mem_Icc (fun j ↦ rawEntropyIndicator_mem_Icc s sRef a b j)
    (fun k ↦ by rw [rescaledCutHat_def]; exact ⟨cutHat_nonneg _, cutHat_le_one _⟩) i

/-- **Lemma 9 (`gtscheme.tex:473–485`)**: for `0 < R`, `godunovEntropyPredictor` is
`(2 / R)`-slope-limited on `ℤ`; in particular, for `2 < R` it is strictly `1`-slope-limited
(and strictly `M`-slope-limited for `M = (2 / R + 1) / 2 < 1`). -/
theorem godunovEntropyPredictor_slopeLimited (s : ℤ → ℝ) (sRef a b : ℝ)
    {R : ℝ} (hR : 0 < R) :
    IsSlopeLimited (2 / R) (godunovEntropyPredictor s sRef a b R) ∧
      (2 < R → IsStrictlySlopeLimited 1 (godunovEntropyPredictor s sRef a b R)) := by
  have hlim : IsSlopeLimited (2 / R) (godunovEntropyPredictor s sRef a b R) := fun i ↦ by
    have hstep := abs_gridSupMollify_add_one_sub_le
      (isBounded_range_rawEntropyIndicator s sRef a b)
      (isBounded_range_rescaledCutHat_int R)
      (fun k : ℤ ↦ by
        rw [show ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
        exact abs_rescaledCutHat_add_one_sub_le hR (k : ℝ)) i
    exact hstep.trans (mul_le_of_le_one_right (by positivity)
      (sSup_abs_rawEntropyIndicator_le_one s sRef a b))
  exact ⟨hlim, fun hR2 i ↦ (hlim i).trans_lt (by rw [div_lt_one hR]; exact hR2)⟩

/-- Shock plateau persistence (`gtscheme.tex:448–466`): if `0 < R` and `|(i - j₀ : ℝ)| ≤ R / 2`,
then `rawEntropyIndicator s sRef a b j₀ ≤ godunovEntropyPredictor s sRef a b R i`; if in addition
`a + b ≤ s j₀ / sRef` with `0 < b`, then `godunovEntropyPredictor s sRef a b R i = 1`. -/
theorem le_godunovEntropyPredictor_of_shock (s : ℤ → ℝ) (sRef a b : ℝ) {R : ℝ} (hR : 0 < R)
    {j₀ i : ℤ} (hdist : |((i - j₀ : ℤ) : ℝ)| ≤ R / 2) :
    rawEntropyIndicator s sRef a b j₀ ≤ godunovEntropyPredictor s sRef a b R i := by
  have hmul := le_gridSupMollify_of_plateau
    (isBounded_range_rawEntropyIndicator s sRef a b)
    (isBounded_range_rescaledCutHat_int R)
    (rawEntropyIndicator_mem_Icc s sRef a b j₀).1
    (by rw [rescaledCutHat_eq_one_of_abs_le hR hdist])
  rwa [one_mul] at hmul

/-- Quantitative `ℓ^∞`-Lipschitz continuity of `godunovEntropyPredictor` with respect to the
dissipation profile `s : ℤ → ℝ` (`gtscheme.tex:426`), combining the `15 / 8` Lipschitz constant
of `smoothStep5` with the `ℓ^∞`-Lipschitz bound of `gridSupMollify`. -/
theorem godunovEntropyPredictor_locallyLipschitz {s₁ s₂ : ℤ → ℝ}
    (hs12 : Bornology.IsBounded (Set.range (fun j : ℤ ↦ s₁ j - s₂ j)))
    {sRef b : ℝ} (hsRef : sRef ≠ 0) (hb : b ≠ 0) (a R : ℝ) (i : ℤ) :
    |godunovEntropyPredictor s₁ sRef a b R i - godunovEntropyPredictor s₂ sRef a b R i| ≤
      (15 / (8 * |sRef| * |b|)) * sSup (Set.range (fun j : ℤ ↦ |s₁ j - s₂ j|)) := by
  have hbdd_s : BddAbove (Set.range (fun j : ℤ ↦ |s₁ j - s₂ j|)) := by
    obtain ⟨C, hC⟩ := hs12.subset_closedBall (0 : ℝ)
    exact ⟨C, by rintro _ ⟨j, rfl⟩; simpa [Real.dist_eq] using hC ⟨j, rfl⟩⟩
  let S := sSup (Set.range (fun j : ℤ ↦ |s₁ j - s₂ j|))
  have hsub : sSup (Set.range (fun j : ℤ ↦
      |rawEntropyIndicator s₁ sRef a b j - rawEntropyIndicator s₂ sRef a b j|)) ≤
      (15 / (8 * |sRef| * |b|)) * S := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hlip : |smoothStep5 ((s₁ j / sRef - a) / b) - smoothStep5 ((s₂ j / sRef - a) / b)| ≤
        ((15 / 8 : NNReal) : ℝ) * |(s₁ j / sRef - a) / b - (s₂ j / sRef - a) / b| := by
      simpa [Real.dist_eq] using
        lipschitzWith_smoothStep5.dist_le_mul ((s₁ j / sRef - a) / b) ((s₂ j / sRef - a) / b)
    have harg : |(s₁ j / sRef - a) / b - (s₂ j / sRef - a) / b| =
        |s₁ j - s₂ j| / (|sRef| * |b|) := by
      rw [show (s₁ j / sRef - a) / b - (s₂ j / sRef - a) / b =
        (s₁ j - s₂ j) / (sRef * b) by field_simp [hsRef, hb]; ring, abs_div, abs_mul]
    rw [rawEntropyIndicator_apply, rawEntropyIndicator_apply]
    refine hlip.trans ?_
    rw [harg]
    push_cast
    rw [show (15 / 8 : ℝ) * (|s₁ j - s₂ j| / (|sRef| * |b|)) =
      (15 / (8 * |sRef| * |b|)) * |s₁ j - s₂ j| by ring]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd_s ⟨j, rfl⟩) (by positivity)
  have hgrid := sSup_abs_gridSupMollify_sub_le
    (isBounded_range_rawEntropyIndicator s₁ sRef a b)
    (isBounded_range_rawEntropyIndicator s₂ sRef a b)
    (isBounded_range_rescaledCutHat_int R)
  have hbdd_diff : BddAbove (Set.range (fun k : ℤ ↦
      |godunovEntropyPredictor s₁ sRef a b R k - godunovEntropyPredictor s₂ sRef a b R k|)) :=
    ⟨2, by rintro _ ⟨k, rfl⟩
           have h1 := godunovEntropyPredictor_mem_Icc s₁ sRef a b R k
           have h2 := godunovEntropyPredictor_mem_Icc s₂ sRef a b R k
           rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hbdd_raw : BddAbove (Set.range (fun j : ℤ ↦
      |rawEntropyIndicator s₁ sRef a b j - rawEntropyIndicator s₂ sRef a b j|)) :=
    ⟨2, by rintro _ ⟨j, rfl⟩
           have h1 := rawEntropyIndicator_mem_Icc s₁ sRef a b j
           have h2 := rawEntropyIndicator_mem_Icc s₂ sRef a b j
           rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hdiff_nn : 0 ≤ sSup (Set.range (fun j : ℤ ↦
      |rawEntropyIndicator s₁ sRef a b j - rawEntropyIndicator s₂ sRef a b j|)) :=
    (abs_nonneg _).trans (le_csSup hbdd_raw ⟨0, rfl⟩)
  exact (le_csSup hbdd_diff ⟨i, rfl⟩).trans
    (hgrid.trans ((mul_le_of_le_one_left hdiff_nn
      (sSup_abs_rescaledCutHat_int_le_one R)).trans hsub))

/-! ### 3. Lax–Friedrichs Entropy Inequality Predictor -/

/-- Lax–Friedrichs numerical entropy flux `F^LxF(uL, uR) = (F uL + F uR) / 2 +
(U uL - U uR) / (2 * lam)` (`gtscheme.tex:491`). -/
def laxFriedrichsNumericalEntropyFlux (U F : ℝ → ℝ) (lam uL uR : ℝ) : ℝ :=
  (F uL + F uR) / 2 + (U uL - U uR) / (2 * lam)

theorem laxFriedrichsNumericalEntropyFlux_def (U F : ℝ → ℝ) (lam uL uR : ℝ) :
    laxFriedrichsNumericalEntropyFlux U F lam uL uR =
      (F uL + F uR) / 2 + (U uL - U uR) / (2 * lam) := by rfl

@[simp, grind =]
theorem laxFriedrichsNumericalEntropyFlux_apply (U F : ℝ → ℝ) (lam uL uR : ℝ) :
    laxFriedrichsNumericalEntropyFlux U F lam uL uR =
      (F uL + F uR) / 2 + (U uL - U uR) / (2 * lam) := by rfl

/-- Three-point Lax–Friedrichs cell update
`uNext k = (u (k - 1) + u (k + 1)) / 2 + lam * (f (u (k - 1)) - f (u (k + 1))) / 2`. -/
def laxFriedrichsUpdate (f : ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  (u (k - 1) + u (k + 1)) / 2 + lam * (f (u (k - 1)) - f (u (k + 1))) / 2

theorem laxFriedrichsUpdate_def (f : ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    laxFriedrichsUpdate f lam u k =
      (u (k - 1) + u (k + 1)) / 2 + lam * (f (u (k - 1)) - f (u (k + 1))) / 2 := by rfl

@[simp, grind =]
theorem laxFriedrichsUpdate_apply (f : ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    laxFriedrichsUpdate f lam u k =
      (u (k - 1) + u (k + 1)) / 2 + lam * (f (u (k - 1)) - f (u (k + 1))) / 2 := by rfl

/-- Conservative flux-difference form of `laxFriedrichsUpdate` for `lam ≠ 0`. -/
theorem laxFriedrichsUpdate_eq_conservative (f : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (u : ℤ → ℝ) (k : ℤ) :
    laxFriedrichsUpdate f lam u k =
      u k - lam * (laxFriedrichsNumericalEntropyFlux id f lam (u k) (u (k + 1)) -
        laxFriedrichsNumericalEntropyFlux id f lam (u (k - 1)) (u k)) := by
  rw [laxFriedrichsUpdate_apply, laxFriedrichsNumericalEntropyFlux_apply,
    laxFriedrichsNumericalEntropyFlux_apply]
  simp only [id_eq]
  field_simp [hlam]
  ring

/-- Conservative cell entropy production for the Lax–Friedrichs scheme (`gtscheme.tex:495`,
with standard interface orientation). -/
def laxFriedrichsEntropyProduction (U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) : ℝ :=
  (laxFriedrichsNumericalEntropyFlux U F (dt / dx) (uCurr k) (uCurr (k + 1)) -
    laxFriedrichsNumericalEntropyFlux U F (dt / dx) (uCurr (k - 1)) (uCurr k)) / dx +
    (U (uNext k) - U (uCurr k)) / dt

theorem laxFriedrichsEntropyProduction_def (U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) :
    laxFriedrichsEntropyProduction U F dx dt uCurr uNext k =
      (laxFriedrichsNumericalEntropyFlux U F (dt / dx) (uCurr k) (uCurr (k + 1)) -
        laxFriedrichsNumericalEntropyFlux U F (dt / dx) (uCurr (k - 1)) (uCurr k)) / dx +
        (U (uNext k) - U (uCurr k)) / dt := by rfl

@[simp, grind =]
theorem laxFriedrichsEntropyProduction_apply (U F : ℝ → ℝ) (dx dt : ℝ)
    (uCurr uNext : ℤ → ℝ) (k : ℤ) :
    laxFriedrichsEntropyProduction U F dx dt uCurr uNext k =
      (laxFriedrichsNumericalEntropyFlux U F (dt / dx) (uCurr k) (uCurr (k + 1)) -
        laxFriedrichsNumericalEntropyFlux U F (dt / dx) (uCurr (k - 1)) (uCurr k)) / dx +
        (U (uNext k) - U (uCurr k)) / dt := by rfl

/-- Nonpositivity of discrete Lax–Friedrichs cell entropy production (`gtscheme.tex:495`)
under the CFL condition `(dt / dx) * |deriv f w| ≤ 1` on `Set.uIcc (uCurr (k - 1)) (uCurr (k + 1))`,
proved directly from `staggeredLaxFriedrichs_entropy_ineq`. -/
theorem laxFriedrichsEntropyProduction_nonpos {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ w, HasDerivAt F (deriv U w * deriv f w) w)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    {uCurr uNext : ℤ → ℝ} (k : ℤ)
    (huNext : uNext k = laxFriedrichsUpdate f (dt / dx) uCurr k)
    (hcfl : ∀ w ∈ Set.uIcc (uCurr (k - 1)) (uCurr (k + 1)), (dt / dx) * |deriv f w| ≤ 1) :
    laxFriedrichsEntropyProduction U F dx dt uCurr uNext k ≤ 0 := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt.le hdx.le
  have hst := staggeredLaxFriedrichs_entropy_ineq hf hU hU_mono hF hlam hcfl
  have hid : laxFriedrichsEntropyProduction U F dx dt uCurr uNext k =
      (U ((uCurr (k - 1) + uCurr (k + 1)) / 2 +
        (dt / dx) * (f (uCurr (k - 1)) - f (uCurr (k + 1))) / 2) -
        (U (uCurr (k - 1)) + U (uCurr (k + 1))) / 2 +
        (dt / dx) * (F (uCurr (k + 1)) - F (uCurr (k - 1))) / 2) / dt := by
    rw [laxFriedrichsEntropyProduction_apply, laxFriedrichsNumericalEntropyFlux_apply,
      laxFriedrichsNumericalEntropyFlux_apply, huNext, laxFriedrichsUpdate_apply]
    field_simp [hdx.ne', hdt.ne']
    ring
  rw [hid]
  exact div_nonpos_of_nonpos_of_nonneg hst hdt.le

/-- Single-step Lax–Friedrichs cell entropy dissipation (`gtscheme.tex:495`). -/
def laxFriedrichsCellDissipation (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  laxFriedrichsEntropyProduction U F dx dt u (laxFriedrichsUpdate f (dt / dx) u) k

theorem laxFriedrichsCellDissipation_def (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    laxFriedrichsCellDissipation f U F dx dt u k =
      laxFriedrichsEntropyProduction U F dx dt u (laxFriedrichsUpdate f (dt / dx) u) k := by rfl

/-- Lax–Friedrichs entropy inequality predictor (`gtscheme.tex:499`). -/
def laxFriedrichsEntropyPredictor (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ)
    (sRef a b R : ℝ) (i : ℤ) : ℝ :=
  godunovEntropyPredictor (laxFriedrichsCellDissipation f U F dx dt u) sRef a b R i

theorem laxFriedrichsEntropyPredictor_def (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ)
    (sRef a b R : ℝ) (i : ℤ) :
    laxFriedrichsEntropyPredictor f U F dx dt u sRef a b R i =
      godunovEntropyPredictor (laxFriedrichsCellDissipation f U F dx dt u) sRef a b R i := by
  rfl

theorem laxFriedrichsEntropyPredictor_mem_Icc (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ)
    (sRef a b R : ℝ) (i : ℤ) :
    laxFriedrichsEntropyPredictor f U F dx dt u sRef a b R i ∈ Set.Icc (0 : ℝ) 1 :=
  godunovEntropyPredictor_mem_Icc _ sRef a b R i

/-- Slope limiting for the Lax–Friedrichs entropy inequality predictor (`gtscheme.tex:499`). -/
theorem laxFriedrichsEntropyPredictor_slopeLimited (f U F : ℝ → ℝ) (dx dt : ℝ) (u : ℤ → ℝ)
    (sRef a b : ℝ) {R : ℝ} (hR : 0 < R) :
    IsSlopeLimited (2 / R) (laxFriedrichsEntropyPredictor f U F dx dt u sRef a b R) ∧
      (2 < R →
        IsStrictlySlopeLimited 1 (laxFriedrichsEntropyPredictor f U F dx dt u sRef a b R)) :=
  godunovEntropyPredictor_slopeLimited _ sRef a b hR

/-! ### 4. ENO2 Lax–Friedrichs Entropy Inequality Predictor -/

/-- ENO2 piecewise-linear slope selector on cell `k` (`gtscheme.tex:508–510`). -/
def eno2Slope (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) : ℝ :=
  let aL := (u k - u (k - 1)) / dx
  let aR := (u (k + 1) - u k) / dx
  if aL < aR then aL else aR

theorem eno2Slope_def (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) :
    eno2Slope u dx k =
      let aL := (u k - u (k - 1)) / dx
      let aR := (u (k + 1) - u k) / dx
      if aL < aR then aL else aR := by rfl

@[simp, grind =]
theorem eno2Slope_apply (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) :
    eno2Slope u dx k =
      let aL := (u k - u (k - 1)) / dx
      let aR := (u (k + 1) - u k) / dx
      if aL < aR then aL else aR := by rfl

/-- ENO2 piecewise-linear cell reconstruction `ũ^n_k(x) = u_k + σ_k (x - x_k)` with cell center
`x_k = k * dx` (`gtscheme.tex:507`). -/
def eno2Recon (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  u k + eno2Slope u dx k * (x - (k : ℝ) * dx)

theorem eno2Recon_def (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (x : ℝ) :
    eno2Recon u dx k x = u k + eno2Slope u dx k * (x - (k : ℝ) * dx) := by rfl

@[simp, grind =]
theorem eno2Recon_apply (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (x : ℝ) :
    eno2Recon u dx k x = u k + eno2Slope u dx k * (x - (k : ℝ) * dx) := by rfl

theorem eno2Recon_at_rightHalf (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) :
    eno2Recon u dx k (((k : ℝ) + 1 / 2) * dx) = u k + eno2Slope u dx k * (dx / 2) := by
  rw [eno2Recon_apply]; congr 1; ring

theorem eno2Recon_at_leftHalf (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) :
    eno2Recon u dx (k + 1) (((k : ℝ) + 1 / 2) * dx) =
      u (k + 1) + eno2Slope u dx (k + 1) * (-dx / 2) := by
  rw [eno2Recon_apply]; push_cast; congr 1; ring

/-- Two-cell ENO2 piecewise-linear reconstruction across interface `x_{k+1/2} = (k + 1/2) * dx`
(`gtscheme.tex:541–577`). -/
def eno2CompositeRecon (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  if x < ((k : ℝ) + 1 / 2) * dx then eno2Recon u dx k x else eno2Recon u dx (k + 1) x

theorem eno2CompositeRecon_def (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (x : ℝ) :
    eno2CompositeRecon u dx k x =
      if x < ((k : ℝ) + 1 / 2) * dx then eno2Recon u dx k x else eno2Recon u dx (k + 1) x := by
  rfl

/-- Left sub-cell average `v_l` on `[x_{k+1/2} - 3 * ε, x_{k+1/2} - ε]` (`gtscheme.tex:528`). -/
def eno2SubcellAvgLeft (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (ε : ℝ) : ℝ :=
  (1 / (2 * ε)) *
    ∫ x in (((k : ℝ) + 1 / 2) * dx - 3 * ε)..(((k : ℝ) + 1 / 2) * dx - ε),
      eno2CompositeRecon u dx k x

/-- Middle sub-cell average `v_m` on `[x_{k+1/2} - ε, x_{k+1/2} + ε]` (`gtscheme.tex:528`). -/
def eno2SubcellAvgMid (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (ε : ℝ) : ℝ :=
  (1 / (2 * ε)) *
    ∫ x in (((k : ℝ) + 1 / 2) * dx - ε)..(((k : ℝ) + 1 / 2) * dx + ε),
      eno2CompositeRecon u dx k x

/-- Right sub-cell average `v_r` on `[x_{k+1/2} + ε, x_{k+1/2} + 3 * ε]` (`gtscheme.tex:528`). -/
def eno2SubcellAvgRight (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) (ε : ℝ) : ℝ :=
  (1 / (2 * ε)) *
    ∫ x in (((k : ℝ) + 1 / 2) * dx + ε)..(((k : ℝ) + 1 / 2) * dx + 3 * ε),
      eno2CompositeRecon u dx k x

private lemma integral_affine_eq (c m x₀ a b : ℝ) :
    (∫ x in a..b, (c + m * (x - x₀))) = (b - a) * (c + m * ((a + b) / 2 - x₀)) := by
  let P : ℝ → ℝ := fun x ↦ c * x + m * (x - x₀) ^ 2 / 2
  have hP : ∀ x ∈ Set.uIcc a b, HasDerivAt P (c + m * (x - x₀)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using HasDerivAt.const_mul c (hasDerivAt_id' x)
    have h2 : HasDerivAt (fun t : ℝ ↦ m * (t - x₀) ^ 2 / 2) (m * (x - x₀)) x := by
      convert (HasDerivAt.const_mul m
        ((hasDerivAt_pow 2 (x - x₀)).comp x ((hasDerivAt_id' x).sub_const x₀))).div_const 2 using 1
      · ext s; dsimp
      · ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun x ↦ c + m * (x - x₀)) MeasureTheory.volume a b :=
    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      ).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
  dsimp only [P]
  ring

/-- Exact midpoint evaluation of `eno2SubcellAvgLeft` for `0 < ε` (`gtscheme.tex:528`). -/
theorem eno2SubcellAvgLeft_eq (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    eno2SubcellAvgLeft u dx k ε = u k + eno2Slope u dx k * (dx / 2 - 2 * ε) := by
  set xHalf : ℝ := ((k : ℝ) + 1 / 2) * dx
  have hcongr : Set.EqOn (eno2CompositeRecon u dx k) (eno2Recon u dx k)
      (Set.uIcc (xHalf - 3 * ε) (xHalf - ε)) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hlt : x < ((k : ℝ) + 1 / 2) * dx := by dsimp only [xHalf] at hx; linarith [hx.2]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)
  rw [eno2SubcellAvgLeft, intervalIntegral.integral_congr hcongr]
  simp only [eno2Recon_apply]
  rw [integral_affine_eq]
  have hdiff : (xHalf - ε) - (xHalf - 3 * ε) = 2 * ε := by ring
  have hmid : ((xHalf - 3 * ε) + (xHalf - ε)) / 2 - (k : ℝ) * dx = dx / 2 - 2 * ε := by
    dsimp only [xHalf]; ring
  rw [hdiff, hmid]
  field_simp [hε.ne']

/-- Exact midpoint evaluation of `eno2SubcellAvgRight` for `0 < ε` (`gtscheme.tex:528`). -/
theorem eno2SubcellAvgRight_eq (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    eno2SubcellAvgRight u dx k ε = u (k + 1) + eno2Slope u dx (k + 1) * (-dx / 2 + 2 * ε) := by
  set xHalf : ℝ := ((k : ℝ) + 1 / 2) * dx
  have hcongr : Set.EqOn (eno2CompositeRecon u dx k) (eno2Recon u dx (k + 1))
      (Set.uIcc (xHalf + ε) (xHalf + 3 * ε)) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hge : ((k : ℝ) + 1 / 2) * dx ≤ x := by dsimp only [xHalf] at hx; linarith [hx.1]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge))
  rw [eno2SubcellAvgRight, intervalIntegral.integral_congr hcongr]
  simp only [eno2Recon_apply]
  rw [integral_affine_eq]
  have hdiff : (xHalf + 3 * ε) - (xHalf + ε) = 2 * ε := by ring
  have hmid : ((xHalf + ε) + (xHalf + 3 * ε)) / 2 - ((k + 1 : ℤ) : ℝ) * dx = -dx / 2 + 2 * ε := by
    dsimp only [xHalf]; push_cast; ring
  rw [hdiff, hmid]
  field_simp [hε.ne']

/-- Exact evaluation of the middle sub-cell average `eno2SubcellAvgMid` for `0 < ε`. -/
theorem eno2SubcellAvgMid_eq (u : ℤ → ℝ) (dx : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    eno2SubcellAvgMid u dx k ε =
      ((u k + eno2Slope u dx k * (dx / 2 - ε / 2)) +
        (u (k + 1) + eno2Slope u dx (k + 1) * (-dx / 2 + ε / 2))) / 2 := by
  set xHalf : ℝ := ((k : ℝ) + 1 / 2) * dx
  have hleft_ae : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc (xHalf - ε) xHalf →
        eno2CompositeRecon u dx k x = eno2Recon u dx k x := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton xHalf)]
      with x hne hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hlt : x < ((k : ℝ) + 1 / 2) * dx :=
      lt_of_le_of_ne hx.2 (Set.mem_compl_singleton_iff.mp hne)
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)
  have hright_ae : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc xHalf (xHalf + ε) →
        eno2CompositeRecon u dx k x = eno2Recon u dx (k + 1) x := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hge : ((k : ℝ) + 1 / 2) * dx ≤ x := hx.1.le
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge))
  have hint1 : IntervalIntegrable (eno2CompositeRecon u dx k) MeasureTheory.volume
      (xHalf - ε) xHalf := by
    have hrestrict :
        eno2CompositeRecon u dx k =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (xHalf - ε) xHalf)]
          eno2Recon u dx k :=
      (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hleft_ae
    refine IntervalIntegrable.congr_ae ?_ hrestrict.symm
    exact ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      ).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (eno2CompositeRecon u dx k) MeasureTheory.volume
      xHalf (xHalf + ε) := by
    have hrestrict :
        eno2CompositeRecon u dx k =ᵐ[MeasureTheory.volume.restrict (Set.uIoc xHalf (xHalf + ε))]
          eno2Recon u dx (k + 1) :=
      (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hright_ae
    refine IntervalIntegrable.congr_ae ?_ hrestrict.symm
    exact ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      ).intervalIntegrable _ _
  rw [eno2SubcellAvgMid, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_congr_ae hright_ae]
  simp only [eno2Recon_apply]
  rw [integral_affine_eq, integral_affine_eq]
  have hd1 : xHalf - (xHalf - ε) = ε := by ring
  have hd2 : (xHalf + ε) - xHalf = ε := by ring
  have hm1 : ((xHalf - ε) + xHalf) / 2 - (k : ℝ) * dx = dx / 2 - ε / 2 := by
    dsimp only [xHalf]; ring
  have hm2 : (xHalf + (xHalf + ε)) / 2 - ((k + 1 : ℤ) : ℝ) * dx = -dx / 2 + ε / 2 := by
    dsimp only [xHalf]; push_cast; ring
  rw [hd1, hd2, hm1, hm2]
  field_simp [hε.ne']

/-- Sub-cell Lax–Friedrichs dissipation `s_{k+1/2}(ε)` literally as written in
`gtscheme.tex:532` (with `F(v_l) - F(v_r)`). -/
def eno2LaxFriedrichsDissipation (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) (ε : ℝ) : ℝ :=
  let vL := eno2SubcellAvgLeft u dx k ε
  let vR := eno2SubcellAvgRight u dx k ε
  U ((vL + vR) / 2 + lam * (f vL - f vR) / 2) - (U vL + U vR) / 2 + lam * (F vL - F vR) / 2

theorem eno2LaxFriedrichsDissipation_def (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) (ε : ℝ) :
    eno2LaxFriedrichsDissipation f U F lam dx u k ε =
      let vL := eno2SubcellAvgLeft u dx k ε
      let vR := eno2SubcellAvgRight u dx k ε
      U ((vL + vR) / 2 + lam * (f vL - f vR) / 2) - (U vL + U vR) / 2 +
        lam * (F vL - F vR) / 2 := by rfl

/-- Zero-subcell-width limit `s_{k+1/2}` literally as written in `gtscheme.tex:537–539`. -/
def eno2LaxFriedrichsDissipationLimit (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  let xHalf := ((k : ℝ) + 1 / 2) * dx
  let uL := eno2Recon u dx k xHalf
  let uR := eno2Recon u dx (k + 1) xHalf
  U ((uL + uR) / 2 + lam * (f uL - f uR) / 2) - (U uL + U uR) / 2 + lam * (F uL - F uR) / 2

theorem eno2LaxFriedrichsDissipationLimit_def (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) :
    eno2LaxFriedrichsDissipationLimit f U F lam dx u k =
      let xHalf := ((k : ℝ) + 1 / 2) * dx
      let uL := eno2Recon u dx k xHalf
      let uR := eno2Recon u dx (k + 1) xHalf
      U ((uL + uR) / 2 + lam * (f uL - f uR) / 2) - (U uL + U uR) / 2 +
        lam * (F uL - F uR) / 2 := by rfl

/-- Sub-cell limit theorem (`gtscheme.tex:535–540`): as `ε → 0⁺`,
`eno2LaxFriedrichsDissipation` converges to `eno2LaxFriedrichsDissipationLimit` whenever `f`, `U`,
and `F` are continuous. -/
theorem tendsto_eno2LaxFriedrichsDissipation {f U F : ℝ → ℝ}
    (hf : Continuous f) (hU : Continuous U) (hF : Continuous F)
    (lam dx : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    Tendsto (eno2LaxFriedrichsDissipation f U F lam dx u k) (𝓝[>] 0)
      (nhds (eno2LaxFriedrichsDissipationLimit f U F lam dx u k)) := by
  let vL : ℝ → ℝ := fun ε ↦ u k + eno2Slope u dx k * (dx / 2 - 2 * ε)
  let vR : ℝ → ℝ := fun ε ↦ u (k + 1) + eno2Slope u dx (k + 1) * (-dx / 2 + 2 * ε)
  let g : ℝ → ℝ := fun ε ↦
    U ((vL ε + vR ε) / 2 + lam * (f (vL ε) - f (vR ε)) / 2) -
      (U (vL ε) + U (vR ε)) / 2 + lam * (F (vL ε) - F (vR ε)) / 2
  have hg : Continuous g := by dsimp only [g, vL, vR]; fun_prop
  have hev : eno2LaxFriedrichsDissipation f U F lam dx u k =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [eno2LaxFriedrichsDissipation, eno2SubcellAvgLeft_eq u dx k hε,
      eno2SubcellAvgRight_eq u dx k hε, g, vL, vR]
  have hlim_eq : eno2LaxFriedrichsDissipationLimit f U F lam dx u k = g 0 := by
    simp only [eno2LaxFriedrichsDissipationLimit, eno2Recon_at_rightHalf,
      eno2Recon_at_leftHalf, g, vL, vR, mul_zero, sub_zero, add_zero]
  rw [hlim_eq]
  exact ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Sign counterexample for `gtscheme.tex:532, 539`: on Burgers' equation
`f u = u ^ 2 / 2`, `U u = u ^ 2 / 2`, `F u = u ^ 3 / 3` with `vL = 2`, `vR = 0`, and
`lam = 1 / 2` (CFL `lam * max |u| = 1 ≤ 1`), the paper's `+ lam * (F vL - F vR) / 2` sign
evaluates to `+19 / 24 > 0` (while on a downward step grid `uShock`, the literal `aL < aR`
selector gives slope `-2` on both cells and zero jump at `x_{1/2}`). -/
theorem eno2PaperDissipation_pos_counterexample :
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let U : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let F : ℝ → ℝ := fun u ↦ u ^ 3 / 3
    let uShock : ℤ → ℝ := fun j ↦ if j ≤ 0 then 2 else 0
    (U ((2 + 0) / 2 + (1 / 2) * (f 2 - f 0) / 2) - (U 2 + U 0) / 2 +
        (1 / 2) * (F 2 - F 0) / 2 = 19 / 24) ∧
      (0 : ℝ) < U ((2 + 0) / 2 + (1 / 2) * (f 2 - f 0) / 2) - (U 2 + U 0) / 2 +
        (1 / 2) * (F 2 - F 0) / 2 ∧
      eno2LaxFriedrichsDissipationLimit f U F (1 / 2) 1 uShock 0 = 0 := by
  intro f U F uShock
  have hstate : U ((2 + 0) / 2 + (1 / 2) * (f 2 - f 0) / 2) - (U 2 + U 0) / 2 +
      (1 / 2) * (F 2 - F 0) / 2 = 19 / 24 := by
    dsimp only [f, U, F]; norm_num
  have hs0 : eno2Slope uShock 1 0 = -2 := by
    rw [eno2Slope_apply]; simp only [uShock]; norm_num
  have hs1 : eno2Slope uShock 1 1 = -2 := by
    rw [eno2Slope_apply]; simp only [uShock]; norm_num
  have huL : eno2Recon uShock 1 0 (((0 : ℤ) + 1 / 2) * 1) = 1 := by
    rw [eno2Recon_at_rightHalf, hs0]; simp only [uShock]; norm_num
  have huR : eno2Recon uShock 1 (0 + 1) (((0 : ℤ) + 1 / 2) * 1) = 1 := by
    rw [eno2Recon_at_leftHalf, show (0 : ℤ) + 1 = 1 by rfl, hs1]; simp only [uShock]; norm_num
  have hgrid : eno2LaxFriedrichsDissipationLimit f U F (1 / 2) 1 uShock 0 = 0 := by
    rw [eno2LaxFriedrichsDissipationLimit, huL, huR]
    dsimp only [f, U, F]; norm_num
  exact ⟨hstate, by rw [hstate]; norm_num, hgrid⟩

/-- Sign-repaired sub-cell Lax–Friedrichs dissipation with `+ lam * (F vR - F vL) / 2`
(`gtscheme.tex:532`). -/
def repairedEno2LaxFriedrichsDissipation (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) (ε : ℝ) : ℝ :=
  let vL := eno2SubcellAvgLeft u dx k ε
  let vR := eno2SubcellAvgRight u dx k ε
  U ((vL + vR) / 2 + lam * (f vL - f vR) / 2) - (U vL + U vR) / 2 + lam * (F vR - F vL) / 2

theorem repairedEno2LaxFriedrichsDissipation_def (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) (ε : ℝ) :
    repairedEno2LaxFriedrichsDissipation f U F lam dx u k ε =
      let vL := eno2SubcellAvgLeft u dx k ε
      let vR := eno2SubcellAvgRight u dx k ε
      U ((vL + vR) / 2 + lam * (f vL - f vR) / 2) - (U vL + U vR) / 2 +
        lam * (F vR - F vL) / 2 := by rfl

/-- Sign-repaired zero-subcell-width limit with `+ lam * (F uR - F uL) / 2`
(`gtscheme.tex:537–539`). -/
def repairedEno2LaxFriedrichsDissipationLimit (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  let xHalf := ((k : ℝ) + 1 / 2) * dx
  let uL := eno2Recon u dx k xHalf
  let uR := eno2Recon u dx (k + 1) xHalf
  U ((uL + uR) / 2 + lam * (f uL - f uR) / 2) - (U uL + U uR) / 2 + lam * (F uR - F uL) / 2

theorem repairedEno2LaxFriedrichsDissipationLimit_def (f U F : ℝ → ℝ) (lam dx : ℝ)
    (u : ℤ → ℝ) (k : ℤ) :
    repairedEno2LaxFriedrichsDissipationLimit f U F lam dx u k =
      let xHalf := ((k : ℝ) + 1 / 2) * dx
      let uL := eno2Recon u dx k xHalf
      let uR := eno2Recon u dx (k + 1) xHalf
      U ((uL + uR) / 2 + lam * (f uL - f uR) / 2) - (U uL + U uR) / 2 +
        lam * (F uR - F uL) / 2 := by rfl

/-- Nonpositivity of `repairedEno2LaxFriedrichsDissipation` under CFL via
`staggeredLaxFriedrichs_entropy_ineq`. -/
theorem repairedEno2LaxFriedrichsDissipation_nonpos {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ w, HasDerivAt F (deriv U w * deriv f w) w)
    {lam dx : ℝ} (hlam : 0 ≤ lam) (u : ℤ → ℝ) (k : ℤ) (ε : ℝ)
    (hcfl : ∀ w ∈ Set.uIcc (eno2SubcellAvgLeft u dx k ε) (eno2SubcellAvgRight u dx k ε),
      lam * |deriv f w| ≤ 1) :
    repairedEno2LaxFriedrichsDissipation f U F lam dx u k ε ≤ 0 :=
  staggeredLaxFriedrichs_entropy_ineq hf hU hU_mono hF hlam hcfl

/-- Nonpositivity of the limiting dissipation `repairedEno2LaxFriedrichsDissipationLimit` under
CFL via `staggeredLaxFriedrichs_entropy_ineq`. -/
theorem repairedEno2LaxFriedrichsDissipationLimit_nonpos {f U F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ w, HasDerivAt F (deriv U w * deriv f w) w)
    {lam dx : ℝ} (hlam : 0 ≤ lam) (u : ℤ → ℝ) (k : ℤ)
    (hcfl : ∀ w ∈ Set.uIcc
      (eno2Recon u dx k (((k : ℝ) + 1 / 2) * dx))
      (eno2Recon u dx (k + 1) (((k : ℝ) + 1 / 2) * dx)),
      lam * |deriv f w| ≤ 1) :
    repairedEno2LaxFriedrichsDissipationLimit f U F lam dx u k ≤ 0 :=
  staggeredLaxFriedrichs_entropy_ineq hf hU hU_mono hF hlam hcfl

/-- ENO2 Lax–Friedrichs entropy inequality predictor (`gtscheme.tex:540`). -/
def eno2EntropyPredictor (f U F : ℝ → ℝ) (lam dx : ℝ) (u : ℤ → ℝ)
    (sRef a b R : ℝ) (i : ℤ) : ℝ :=
  godunovEntropyPredictor (repairedEno2LaxFriedrichsDissipationLimit f U F lam dx u)
    sRef a b R i

theorem eno2EntropyPredictor_def (f U F : ℝ → ℝ) (lam dx : ℝ) (u : ℤ → ℝ)
    (sRef a b R : ℝ) (i : ℤ) :
    eno2EntropyPredictor f U F lam dx u sRef a b R i =
      godunovEntropyPredictor (repairedEno2LaxFriedrichsDissipationLimit f U F lam dx u)
        sRef a b R i := by rfl

theorem eno2EntropyPredictor_mem_Icc (f U F : ℝ → ℝ) (lam dx : ℝ) (u : ℤ → ℝ)
    (sRef a b R : ℝ) (i : ℤ) :
    eno2EntropyPredictor f U F lam dx u sRef a b R i ∈ Set.Icc (0 : ℝ) 1 :=
  godunovEntropyPredictor_mem_Icc _ sRef a b R i

/-- Slope limiting for the ENO2 Lax–Friedrichs entropy inequality predictor (`gtscheme.tex:540`). -/
theorem eno2EntropyPredictor_slopeLimited (f U F : ℝ → ℝ) (lam dx : ℝ) (u : ℤ → ℝ)
    (sRef a b : ℝ) {R : ℝ} (hR : 0 < R) :
    IsSlopeLimited (2 / R) (eno2EntropyPredictor f U F lam dx u sRef a b R) ∧
      (2 < R →
        IsStrictlySlopeLimited 1 (eno2EntropyPredictor f U F lam dx u sRef a b R)) :=
  godunovEntropyPredictor_slopeLimited _ sRef a b hR

end Papers.arxiv_2202_13999

end
