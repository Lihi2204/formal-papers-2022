module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06157.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Outage Probability Expressions for Uplink CR-NOMA

This module defines the auxiliary function `μ(ν)` (both the repaired branch condition `ν = -1`
and the literal printed condition `ν = 0`) and the closed-form outage probability expressions
from Sections III and IV of Liu et al., `arXiv:2204.06157v1`.

## Main declarations

* `Papers.arxiv_2204_06157.muRepaired`, `Papers.arxiv_2204_06157.muLiteral`.
* `Papers.arxiv_2204_06157.pOutIExpr`, `Papers.arxiv_2204_06157.pOutIIExpr`,
  `Papers.arxiv_2204_06157.pOutIILiteralExpr`, `Papers.arxiv_2204_06157.pOutIIIExpr`,
  `Papers.arxiv_2204_06157.pOutExpr`, `Papers.arxiv_2204_06157.pOutLiteralExpr`.
* `Papers.arxiv_2204_06157.pOutIINHSICExpr`, `Papers.arxiv_2204_06157.deltaPOutIIExpr`,
  `Papers.arxiv_2204_06157.pOutIIQoSSICLiteralExpr`,
  `Papers.arxiv_2204_06157.pOutIIQoSSICBelowExpr`,
  `Papers.arxiv_2204_06157.pOutIIQoSSICAsympExpr`,
  `Papers.arxiv_2204_06157.pOutIIQoSSICAboveExpr`,
  `Papers.arxiv_2204_06157.caseIIProbExpr`.

## Source correspondence

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`:
  * Section III (`RS_CR_NOMA-arxiv.tex:246-288`): Theorems 1–2, Corollary 1, `μ(ν)` (Eqs. (7)–(11)).
  * Section IV (`RS_CR_NOMA-arxiv.tex:301-322`): benchmark outages (Eqs. (12)–(14)) and
    conditional probability.

## Formalization Notes

* `muLiteral` records the literal branch `ν = 0` from `RS_CR_NOMA-arxiv.tex:254` (Eq. (8));
  `muRepaired` places the removable singularity branch at `ν = -1`.
* `pOutIIQoSSICLiteralExpr` and `pOutIIQoSSICAsympExpr` record the printed QoS-SIC benchmark
  expressions from `RS_CR_NOMA-arxiv.tex:305,312` (Eq. (12) and line 312);
  `pOutIIQoSSICBelowExpr` and `pOutIIQoSSICAboveExpr` provide the exact finite-SNR closed forms.
-/

public section

noncomputable section

open Real

namespace Papers.arxiv_2204_06157

/-! ### Closed-Form Helper `μ(ν)` and Outage Probability Expressions -/

/-- Repaired auxiliary integral function `μ(ν) = ∫_{η₀}^{η₀(1+ε₁)} e^{-(ν+1)y} dy`:
the singular branch occurs at `ν = -1` (equivalently `ν + 1 = 0`). -/
def muRepaired (η₀ ε₁ ν : ℝ) : ℝ :=
  if ν = -1 then η₀ * ε₁
  else (Real.exp (-η₀ * (ν + 1)) - Real.exp (-η₀ * (ν + 1) * (1 + ε₁))) / (ν + 1)

/-- Literal auxiliary function `μ(ν)` as printed in Theorem 1 (`RS_CR_NOMA-arxiv.tex:254`),
with the singular branch placed at `ν = 0` rather than `ν = -1`. -/
def muLiteral (η₀ ε₁ ν : ℝ) : ℝ :=
  if ν = 0 then η₀ * ε₁
  else (Real.exp (-η₀ * (ν + 1)) - Real.exp (-η₀ * (ν + 1) * (1 + ε₁))) / (ν + 1)

theorem muRepaired_def (η₀ ε₁ ν : ℝ) :
    muRepaired η₀ ε₁ ν =
      if ν = -1 then η₀ * ε₁
      else (Real.exp (-η₀ * (ν + 1)) - Real.exp (-η₀ * (ν + 1) * (1 + ε₁))) / (ν + 1) := by
  rfl

theorem muLiteral_def (η₀ ε₁ ν : ℝ) :
    muLiteral η₀ ε₁ ν =
      if ν = 0 then η₀ * ε₁
      else (Real.exp (-η₀ * (ν + 1)) - Real.exp (-η₀ * (ν + 1) * (1 + ε₁))) / (ν + 1) := by
  rfl

/-- When `ν > 0`, `muRepaired` and `muLiteral` coincide. -/
theorem muRepaired_eq_muLiteral_of_pos {η₀ ε₁ ν : ℝ} (hν : 0 < ν) :
    muRepaired η₀ ε₁ ν = muLiteral η₀ ε₁ ν := by
  rw [muRepaired_def, muLiteral_def, ite_eq_right (by linarith), ite_eq_right hν.ne']

/-- At `ν = -1`, `muRepaired η₀ ε₁ (-1) = η₀ * ε₁`. -/
@[simp]
theorem muRepaired_neg_one (η₀ ε₁ : ℝ) : muRepaired η₀ ε₁ (-1) = η₀ * ε₁ := by
  rw [muRepaired_def, ite_eq_left rfl]

/-- At `ν = 0`, `muLiteral η₀ ε₁ 0 = η₀ * ε₁`. -/
@[simp]
theorem muLiteral_zero (η₀ ε₁ : ℝ) : muLiteral η₀ ε₁ 0 = η₀ * ε₁ := by
  rw [muLiteral_def, ite_eq_left rfl]

/-- At `ν = -1`, `muLiteral η₀ ε₁ (-1) = 0` (due to division by `-1 + 1 = 0`). -/
@[simp]
theorem muLiteral_neg_one (η₀ ε₁ : ℝ) : muLiteral η₀ ε₁ (-1) = 0 := by
  rw [muLiteral_def, ite_eq_right (by norm_num)]
  norm_num

/-- Closed-form Case II outage expression `P_out^(II)` (Theorem 1, Eq. (7)) using `muRepaired`. -/
def pOutIIExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  Real.exp (1 / P₁) * muRepaired η₀ ε₁ (1 / (P₁ * η₀)) -
    Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P₁) * muRepaired η₀ ε₁ (-P₀ / P₁)

/-- Literal Case II outage expression using `muLiteral` from Theorem 1
(`RS_CR_NOMA-arxiv.tex:249`). -/
def pOutIILiteralExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  Real.exp (1 / P₁) * muLiteral η₀ ε₁ (1 / (P₁ * η₀)) -
    Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P₁) * muLiteral η₀ ε₁ (-P₀ / P₁)

/-- Closed-form Case I outage expression `P_out^(I)` (Theorem 2, Eq. (9)). -/
def pOutIExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  Real.exp (-η₀) - Real.exp (1 / P₁) * muRepaired η₀ ε₁ (1 / (P₁ * η₀)) -
    Real.exp (-η₀ * (1 + ε₁) - η₁)

/-- Closed-form Case III outage expression `P_out^(III)` (Theorem 2, Eq. (10)). -/
def pOutIIIExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  1 - Real.exp (-η₀) -
    Real.exp (-η₁) * (1 - Real.exp (-η₀ * (P₀ * η₁ + 1))) / (P₀ * η₁ + 1)

/-- Closed-form total outage expression `P_out` (Corollary 1, Eq. (11) / )
using `muRepaired`. -/
def pOutExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  1 - Real.exp (-η₀ * (1 + ε₁) - η₁) -
    Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P₁) * muRepaired η₀ ε₁ (-P₀ / P₁) -
    Real.exp (-η₁) * (1 - Real.exp (-η₀ * (P₀ * η₁ + 1))) / (P₀ * η₁ + 1)

/-- Literal total outage expression using `muLiteral`. -/
def pOutLiteralExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  1 - Real.exp (-η₀ * (1 + ε₁) - η₁) -
    Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P₁) * muLiteral η₀ ε₁ (-P₀ / P₁) -
    Real.exp (-η₁) * (1 - Real.exp (-η₀ * (P₀ * η₁ + 1))) / (P₀ * η₁ + 1)

/-- Closed-form NH-SIC Case II outage expression `P̃_out^(II)` (Section IV, Eq. (13)). -/
def pOutIINHSICExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  Real.exp (1 / P₁) * muRepaired η₀ ε₁ (1 / (P₁ * η₀)) -
    Real.exp (-η₁) * muRepaired η₀ ε₁ (P₀ * η₁)

/-- Closed-form outage difference `ΔP_out^(II)` (Section IV, Eq. (14)) using `muRepaired`. -/
def deltaPOutIIExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P₁) * muRepaired η₀ ε₁ (-P₀ / P₁) -
    Real.exp (-η₁) * muRepaired η₀ ε₁ (P₀ * η₁)

/-- Literal QoS-SIC Case II expression printed in Eq. (12) (`RS_CR_NOMA-arxiv.tex:305`). -/
def pOutIIQoSSICLiteralExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  let B := η₀ * (1 + ε₁) / (1 - ε₀ * ε₁)
  Real.exp (1 / P₁ - (1 / (P₁ * η₀) + 1) * B) / (1 / (P₁ * η₀) + 1) -
    Real.exp (-η₁ - (P₀ * η₁ + 1) * B) / (P₀ * η₁ + 1)

/-- Repaired QoS-SIC Case II expression for `ε₀ * ε₁ < 1`. -/
def pOutIIQoSSICBelowExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  let B := η₀ * (1 + ε₁) / (1 - ε₀ * ε₁)
  (Real.exp (-η₀) - Real.exp (1 / P₁ - (1 / (P₁ * η₀) + 1) * B)) / (1 / (P₁ * η₀) + 1) -
    (Real.exp (-η₁ - (P₀ * η₁ + 1) * η₀) - Real.exp (-η₁ - (P₀ * η₁ + 1) * B)) /
      (P₀ * η₁ + 1)

/-- High-SNR asymptotic QoS-SIC Case II formula printed in line 312 for `ε₀ * ε₁ ≥ 1`. -/
def pOutIIQoSSICAsympExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  P₀ * P₁ * (ε₀ * ε₁ - 1) / ((P₀ * ε₁ + P₁) * (P₀ + ε₀ * P₁))

/-- Exact finite-SNR QoS-SIC Case II expression for `ε₀ * ε₁ ≥ 1`. -/
def pOutIIQoSSICAboveExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) : ℝ :=
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  let η₀ := etaParam ε₀ P₀
  let η₁ := etaParam ε₁ P₁
  P₁ * ε₀ * Real.exp (-η₀) / (P₀ + ε₀ * P₁) -
    P₁ * Real.exp (-η₁ * (1 + ε₀) - η₀) / (P₀ * ε₁ + P₁)

/-- Closed-form probability of Case II (`Pr{τ > 0, P₁ g₁ > τ}`, Section IV, line 321). -/
def caseIIProbExpr (P₀ P₁ Rhat₀ : ℝ) : ℝ :=
  let η₀ := etaParam (targetSnr Rhat₀) P₀
  P₁ * η₀ * Real.exp (-η₀) / (1 + P₁ * η₀)

theorem pOutIIExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ =
      Real.exp (1 / P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁)
            (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀)) -
        Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁) / P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁) (-P₀ / P₁) := by rfl

theorem pOutIILiteralExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIILiteralExpr P₀ P₁ Rhat₀ Rhat₁ =
      Real.exp (1 / P₁) *
          muLiteral (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁)
            (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀)) -
        Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁) / P₁) *
          muLiteral (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁) (-P₀ / P₁) := by rfl

theorem pOutIExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIExpr P₀ P₁ Rhat₀ Rhat₁ =
      Real.exp (-etaParam (targetSnr Rhat₀) P₀) -
        Real.exp (1 / P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁)
            (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀)) -
        Real.exp (-etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) -
          etaParam (targetSnr Rhat₁) P₁) := by rfl

theorem pOutIIIExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ =
      1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀) -
        Real.exp (-etaParam (targetSnr Rhat₁) P₁) *
          (1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀ *
            (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1))) /
          (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) := by rfl

theorem pOutExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutExpr P₀ P₁ Rhat₀ Rhat₁ =
      1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) -
          etaParam (targetSnr Rhat₁) P₁) -
        Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁) / P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁) (-P₀ / P₁) -
        Real.exp (-etaParam (targetSnr Rhat₁) P₁) *
          (1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀ *
            (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1))) /
          (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) := by rfl

theorem pOutLiteralExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutLiteralExpr P₀ P₁ Rhat₀ Rhat₁ =
      1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) -
          etaParam (targetSnr Rhat₁) P₁) -
        Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁) / P₁) *
          muLiteral (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁) (-P₀ / P₁) -
        Real.exp (-etaParam (targetSnr Rhat₁) P₁) *
          (1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀ *
            (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1))) /
          (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) := by rfl

theorem pOutIINHSICExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIINHSICExpr P₀ P₁ Rhat₀ Rhat₁ =
      Real.exp (1 / P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁)
            (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀)) -
        Real.exp (-etaParam (targetSnr Rhat₁) P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁)
            (P₀ * etaParam (targetSnr Rhat₁) P₁) := by rfl

theorem deltaPOutIIExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ =
      Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ + targetSnr Rhat₀ * targetSnr Rhat₁) / P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁) (-P₀ / P₁) -
        Real.exp (-etaParam (targetSnr Rhat₁) P₁) *
          muRepaired (etaParam (targetSnr Rhat₀) P₀) (targetSnr Rhat₁)
            (P₀ * etaParam (targetSnr Rhat₁) P₁) := by rfl

theorem pOutIIQoSSICLiteralExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIIQoSSICLiteralExpr P₀ P₁ Rhat₀ Rhat₁ =
      Real.exp (1 / P₁ - (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀) + 1) *
          (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) /
            (1 - targetSnr Rhat₀ * targetSnr Rhat₁))) /
          (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀) + 1) -
        Real.exp (-etaParam (targetSnr Rhat₁) P₁ - (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) *
          (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) /
            (1 - targetSnr Rhat₀ * targetSnr Rhat₁))) /
          (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) := by rfl

theorem pOutIIQoSSICBelowExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIIQoSSICBelowExpr P₀ P₁ Rhat₀ Rhat₁ =
      (Real.exp (-etaParam (targetSnr Rhat₀) P₀) -
          Real.exp (1 / P₁ - (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀) + 1) *
            (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) /
              (1 - targetSnr Rhat₀ * targetSnr Rhat₁)))) /
          (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀) + 1) -
        (Real.exp (-etaParam (targetSnr Rhat₁) P₁ -
            (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) * etaParam (targetSnr Rhat₀) P₀) -
          Real.exp (-etaParam (targetSnr Rhat₁) P₁ - (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) *
            (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) /
              (1 - targetSnr Rhat₀ * targetSnr Rhat₁)))) /
          (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) := by rfl

theorem pOutIIQoSSICAsympExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIIQoSSICAsympExpr P₀ P₁ Rhat₀ Rhat₁ =
      P₀ * P₁ * (targetSnr Rhat₀ * targetSnr Rhat₁ - 1) /
        ((P₀ * targetSnr Rhat₁ + P₁) * (P₀ + targetSnr Rhat₀ * P₁)) := by rfl

theorem pOutIIQoSSICAboveExpr_def (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIIQoSSICAboveExpr P₀ P₁ Rhat₀ Rhat₁ =
      P₁ * targetSnr Rhat₀ * Real.exp (-etaParam (targetSnr Rhat₀) P₀) /
          (P₀ + targetSnr Rhat₀ * P₁) -
        P₁ * Real.exp (-etaParam (targetSnr Rhat₁) P₁ * (1 + targetSnr Rhat₀) -
          etaParam (targetSnr Rhat₀) P₀) /
          (P₀ * targetSnr Rhat₁ + P₁) := by rfl

theorem caseIIProbExpr_def (P₀ P₁ Rhat₀ : ℝ) :
    caseIIProbExpr P₀ P₁ Rhat₀ =
      P₁ * etaParam (targetSnr Rhat₀) P₀ * Real.exp (-etaParam (targetSnr Rhat₀) P₀) /
        (1 + P₁ * etaParam (targetSnr Rhat₀) P₀) := by rfl

/-- Algebraic cancellation: `pOutIExpr + pOutIIExpr + pOutIIIExpr = pOutExpr`. -/
theorem pOutIExpr_add_pOutIIExpr_add_pOutIIIExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIExpr P₀ P₁ Rhat₀ Rhat₁ + pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ +
      pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ = pOutExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [pOutIExpr_def, pOutIIExpr_def, pOutIIIExpr_def, pOutExpr_def]
  ring

/-- Algebraic identity: `pOutIINHSICExpr - pOutIIExpr = deltaPOutIIExpr`. -/
theorem pOutIINHSICExpr_sub_pOutIIExpr (P₀ P₁ Rhat₀ Rhat₁ : ℝ) :
    pOutIINHSICExpr P₀ P₁ Rhat₀ Rhat₁ - pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ =
      deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [pOutIINHSICExpr_def, pOutIIExpr_def, deltaPOutIIExpr_def]
  ring

end Papers.arxiv_2204_06157

end

end
