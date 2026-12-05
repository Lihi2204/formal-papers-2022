module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoliang Li, "Cournot duopoly games with isoelastic demands and diseconomies of scale",
arXiv:2203.09972 (v1), https://arxiv.org/abs/2203.09972. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_09972.LocalStabilityFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Asymptotic Stability Analysis for Cournot Models GR and GB

This module formalizes Subsections 2.1 and 2.2 of Xiaoliang Li, *Cournot duopoly games with
isoelastic demands and diseconomies of scale* (`arXiv:2203.09972v1`), proving exact polynomial
stability criteria and strict stability region inclusions (diseconomies of scale vs. linear costs)
for Model `GR` and Model `GB` under standard Lean axioms.

## Main declarations

- `R_GR1`, `R_GR2`: stability boundary polynomials for quadratic-cost and linear-cost Model `GR`.
- `isLocallyStable1DAt_stepGR1D_iff`, `isLocallyStable1DAt_linStepGR1D_iff`: exact equivalence of
  local asymptotic stability at equilibrium with `R_GR1 c₁ c₂ K < 0` and `R_GR2 c₁ c₂ K < 0`.
- `linGR_stable_ssubset_quadGR_stable`: strict inclusion of the linear-cost stability region inside
  the quadratic-cost stability region for Model `GR` whenever $c_1 > 4$ or $c_2 > 3$.
- `R_GB1`, `R_GB2`, `R_GB3`: stability boundary polynomials for quadratic-cost and linear-cost
  Model `GB`.
- `isLocallyStableAt_stepGB_iff`, `isLocallyStableAt_linStepGB_iff`: exact equivalence of local
  asymptotic stability at equilibrium with `R_GB1 c₁ c₂ K < 0` and
  `R_GB2 c₁ c₂ K > 0 ∧ R_GB3 c₁ c₂ K < 0`.
- `linGB_stable_ssubset_quadGB_stable`: strict inclusion of the linear-cost stability region inside
  the quadratic-cost stability region for Model `GB` whenever $c_1 > 13$ or $c_2 > 7$.

## Source correspondence

- `duopoly_G.tex` Subsection 2.1 (lines 179–256,
  `\label{eq:gr-map-dim1}`, `\label{eq:gr-system}`): Theorems 1–2 and Proposition 1 on Model `GR`.
- `duopoly_G.tex` Subsection 2.2 (lines 258–354,
  `\label{eq:semi-lb}`): Theorem 3 and Propositions 2–3 on Model `GB`.

## Formalization notes

- In `duopoly_G.tex:320-321` (Proposition 2), the second linear-cost stability polynomial is
  misprinted with the label $R_{GB}^2$ a second time, whereas line 318 states the stability
  condition as $R_{GB}^2 > 0$ and $R_{GB}^3 < 0$. We define `R_GB2` and `R_GB3` accordingly.
-/

public section

namespace Papers.arxiv_2203_09972

open scoped Matrix

noncomputable section

/-! ### Stability Boundary Polynomials for Models GR and GB -/

/-- Stability discriminant polynomial $R_{GR}^1(c_1, c_2, K)$ for quadratic-cost Model `GR`
(`duopoly_G.tex:212`). -/
def R_GR1 (c₁ c₂ K : ℝ) : ℝ :=
  64 * c₁ ^ 3 * c₂ * K ^ 4 - 96 * c₁ ^ 2 * c₂ * K ^ 2 - 81 * c₁ ^ 2 + 18 * c₁ * c₂ - c₂ ^ 2

theorem R_GR1_def (c₁ c₂ K : ℝ) :
    R_GR1 c₁ c₂ K =
      64 * c₁ ^ 3 * c₂ * K ^ 4 - 96 * c₁ ^ 2 * c₂ * K ^ 2 -
        81 * c₁ ^ 2 + 18 * c₁ * c₂ - c₂ ^ 2 := by
  unfold R_GR1; rfl

/-- Stability boundary polynomial $R_{GR}^2(c_1, c_2, K) = c_1 K + c_2 K - 4$ for linear-cost
Model `GR` (`duopoly_G.tex:228`). -/
def R_GR2 (c₁ c₂ K : ℝ) : ℝ :=
  c₁ * K + c₂ * K - 4

theorem R_GR2_def (c₁ c₂ K : ℝ) :
    R_GR2 c₁ c₂ K = c₁ * K + c₂ * K - 4 := by
  unfold R_GR2; rfl

/-- Stability discriminant polynomial $R_{GB}^1(c_1, c_2, K)$ for quadratic-cost Model `GB`
(`duopoly_G.tex:299-301`). -/
def R_GB1 (c₁ c₂ K : ℝ) : ℝ :=
  4 * c₁ ^ 7 * c₂ * K ^ 4 - 272 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 + 4632 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 -
    272 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 + 4 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 + 264 * c₁ ^ 6 * c₂ * K ^ 2 -
    2464 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 - 6096 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 +
    96 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 + 8 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 - 81 * c₁ ^ 6 +
    342 * c₁ ^ 5 * c₂ - 559 * c₁ ^ 4 * c₂ ^ 2 + 436 * c₁ ^ 3 * c₂ ^ 3 -
    159 * c₁ ^ 2 * c₂ ^ 4 + 22 * c₁ * c₂ ^ 5 - c₂ ^ 6

theorem R_GB1_def (c₁ c₂ K : ℝ) :
    R_GB1 c₁ c₂ K =
      4 * c₁ ^ 7 * c₂ * K ^ 4 - 272 * c₁ ^ 6 * c₂ ^ 2 * K ^ 4 + 4632 * c₁ ^ 5 * c₂ ^ 3 * K ^ 4 -
        272 * c₁ ^ 4 * c₂ ^ 4 * K ^ 4 + 4 * c₁ ^ 3 * c₂ ^ 5 * K ^ 4 + 264 * c₁ ^ 6 * c₂ * K ^ 2 -
        2464 * c₁ ^ 5 * c₂ ^ 2 * K ^ 2 - 6096 * c₁ ^ 4 * c₂ ^ 3 * K ^ 2 +
        96 * c₁ ^ 3 * c₂ ^ 4 * K ^ 2 + 8 * c₁ ^ 2 * c₂ ^ 5 * K ^ 2 - 81 * c₁ ^ 6 +
        342 * c₁ ^ 5 * c₂ - 559 * c₁ ^ 4 * c₂ ^ 2 + 436 * c₁ ^ 3 * c₂ ^ 3 -
        159 * c₁ ^ 2 * c₂ ^ 4 + 22 * c₁ * c₂ ^ 5 - c₂ ^ 6 := by
  unfold R_GB1; rfl

/-- First linear-cost stability boundary polynomial $R_{GB}^2(c_1, c_2, K)$ for Model `GB`
(`duopoly_G.tex:320`). -/
def R_GB2 (c₁ c₂ K : ℝ) : ℝ :=
  c₁ ^ 2 * K - 6 * c₁ * c₂ * K + c₂ ^ 2 * K + 4 * c₁ + 4 * c₂

theorem R_GB2_def (c₁ c₂ K : ℝ) :
    R_GB2 c₁ c₂ K = c₁ ^ 2 * K - 6 * c₁ * c₂ * K + c₂ ^ 2 * K + 4 * c₁ + 4 * c₂ := by
  unfold R_GB2; rfl

/-- Second linear-cost stability boundary polynomial $R_{GB}^3(c_1, c_2, K)$ for Model `GB`
(`duopoly_G.tex:321`). -/
def R_GB3 (c₁ c₂ K : ℝ) : ℝ :=
  c₁ ^ 2 * K - 2 * c₁ * c₂ * K + c₂ ^ 2 * K - 2 * c₁ - 2 * c₂

theorem R_GB3_def (c₁ c₂ K : ℝ) :
    R_GB3 c₁ c₂ K = c₁ ^ 2 * K - 2 * c₁ * c₂ * K + c₂ ^ 2 * K - 2 * c₁ - 2 * c₂ := by
  unfold R_GB3; rfl

/-! ### Private Helpers for Equilibrium Derivatives and Polynomial Factorizations -/

private lemma quad_uvQ {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < Real.sqrt c₁ ∧ 0 < Real.sqrt c₂ ∧
      0 < 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) ∧
      (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))) ^ 2 =
        1 / (2 * Real.sqrt c₁ * Real.sqrt c₂) := by
  refine ⟨Real.sqrt_pos.mpr hc₁, Real.sqrt_pos.mpr hc₂,
    one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  rw [one_div_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul hc₁.le]
  ring

private lemma quadEq_sum_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 = 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
  rw [quadEq_def]
  have h1 : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have h2 : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hsum : Real.sqrt c₁ + Real.sqrt c₂ ≠ 0 := (add_pos h1 h2).ne'
  field_simp [hsum]
  ring

private lemma rationalResp_at_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    rationalResp c₂ (quadEq c₁ c₂).1 = (quadEq c₁ c₂).2 := by
  have hpos := quadEq_pos hc₁ hc₂
  have hsum := quadEq_sum_eq hc₁ hc₂
  obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ hc₁ hc₂
  have hfoc : rationalFOC c₂ (quadEq c₁ c₂).2 (quadEq c₁ c₂).1 = 0 := by
    rw [rationalFOC_def, add_comm (quadEq c₁ c₂).2 (quadEq c₁ c₂).1, hsum, quadEq_def]
    have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
    set u := Real.sqrt c₁
    set v := Real.sqrt c₂
    set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
    clear_value u v Q
    rw [hc2]
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    have hQ2 : Q * Q = 1 / (2 * u * v) := by linarith [show Q ^ 2 = Q * Q by ring]
    calc
      v / (u + v) * Q - 2 * v ^ 2 * (u / (u + v) * Q) * Q ^ 2
          = v / (u + v) * Q - 2 * v ^ 2 * (u / (u + v)) * Q * (Q * Q) := by ring
      _ = v / (u + v) * Q - 2 * v ^ 2 * (u / (u + v)) * Q * (1 / (2 * u * v)) := by rw [hQ2]
      _ = 0 := by field_simp [hu.ne', hv.ne', huv]; ring
  exact (rationalResp_unique hc₂ hpos.1 hpos.2 hfoc).symm

private lemma linRationalResp_at_linEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    linRationalResp c₂ (linEq c₁ c₂).1 = (linEq c₁ c₂).2 := by
  rw [linRationalResp_def, linEq_def]
  have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
  have h1 : c₂ / (c₁ + c₂) ^ 2 / c₂ = (1 / (c₁ + c₂)) ^ 2 := by
    field_simp [hc₂.ne', hne]
  rw [h1, Real.sqrt_sq (one_div_nonneg.mpr (add_pos hc₁ hc₂).le)]
  field_simp [hne]
  ring

private lemma hasDerivAt_stepGR1D_explicit {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasDerivAt (stepGR1D c₁ c₂ K)
      (1 - 4 * Real.sqrt c₁ * K /
        ((1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))) * (3 * Real.sqrt c₁ + Real.sqrt c₂)))
      (quadEq c₁ c₂).1 := by
  have hpos := quadEq_pos hc₁ hc₂
  have hR := hasDerivAt_rationalResp_at_quadEq hc₁ hc₂
  have hR_val := rationalResp_at_quadEq hc₁ hc₂
  have hsum_fn : HasDerivAt (fun z => z + rationalResp c₂ z)
      (1 + Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
        (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂))) (quadEq c₁ c₂).1 :=
    (hasDerivAt_id (quadEq c₁ c₂).1).add hR
  have hQ_pos : 0 < (quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1 := by
    rw [hR_val]; exact add_pos hpos.1 hpos.2
  have hnum : HasDerivAt (fun z => z * rationalResp c₂ z)
      (1 * rationalResp c₂ (quadEq c₁ c₂).1 +
        (quadEq c₁ c₂).1 * (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
          (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)))) (quadEq c₁ c₂).1 :=
    (hasDerivAt_id (quadEq c₁ c₂).1).mul hR
  have hden : HasDerivAt (fun z => (z + rationalResp c₂ z) ^ 2)
      (2 * ((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) *
        (1 + Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
          (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)))) (quadEq c₁ c₂).1 := by
    convert hsum_fn.pow 2 using 1; ring
  have hinv : HasDerivAt (fun z => ((z + rationalResp c₂ z) ^ 2)⁻¹)
      (-((((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
        (2 * ((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) *
          (1 + Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
            (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂))))) (quadEq c₁ c₂).1 :=
    (hasDerivAt_inv (pow_ne_zero 2 hQ_pos.ne')).comp (quadEq c₁ c₂).1 hden
  have hquad : HasDerivAt (fun z => 2 * c₁ * z ^ 2)
      (4 * c₁ * (quadEq c₁ c₂).1) (quadEq c₁ c₂).1 := by
    convert ((hasDerivAt_pow 2 (quadEq c₁ c₂).1).const_mul (2 * c₁)) using 1; ring
  have hg : HasDerivAt (fun z => gradTerm c₁ z (rationalResp c₂ z))
      ((1 * rationalResp c₂ (quadEq c₁ c₂).1 +
          (quadEq c₁ c₂).1 * (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
            (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)))) *
          (((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) ^ 2)⁻¹ +
        (quadEq c₁ c₂).1 * rationalResp c₂ (quadEq c₁ c₂).1 *
          (-((((quadEq c₁ c₂).1 +
              rationalResp c₂ (quadEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
            (2 * ((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) *
              (1 + Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
                (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂))))) -
        4 * c₁ * (quadEq c₁ c₂).1) (quadEq c₁ c₂).1 := by
    have hfn : (fun z => gradTerm c₁ z (rationalResp c₂ z)) =
        (fun z => z * rationalResp c₂ z * ((z + rationalResp c₂ z) ^ 2)⁻¹ - 2 * c₁ * z ^ 2) := by
      ext z; rw [gradTerm_def, div_eq_mul_inv]
    rw [hfn]
    exact (hnum.mul hinv).sub hquad
  have hstep : HasDerivAt (stepGR1D c₁ c₂ K)
      (1 + K * ((1 * rationalResp c₂ (quadEq c₁ c₂).1 +
          (quadEq c₁ c₂).1 * (Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
            (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂)))) *
          (((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) ^ 2)⁻¹ +
        (quadEq c₁ c₂).1 * rationalResp c₂ (quadEq c₁ c₂).1 *
          (-((((quadEq c₁ c₂).1 +
              rationalResp c₂ (quadEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
            (2 * ((quadEq c₁ c₂).1 + rationalResp c₂ (quadEq c₁ c₂).1) *
              (1 + Real.sqrt c₁ * (Real.sqrt c₁ - Real.sqrt c₂) /
                (Real.sqrt c₂ * (3 * Real.sqrt c₁ + Real.sqrt c₂))))) -
        4 * c₁ * (quadEq c₁ c₂).1)) (quadEq c₁ c₂).1 := by
    have hfn : stepGR1D c₁ c₂ K = fun z => z + K * gradTerm c₁ z (rationalResp c₂ z) := by
      ext z; exact stepGR1D_def c₁ c₂ K z
    rw [hfn]
    exact (hasDerivAt_id (quadEq c₁ c₂).1).add (hg.const_mul K)
  refine hstep.congr_deriv ?_
  have hsum := quadEq_sum_eq hc₁ hc₂
  rw [hR_val, hsum, quadEq_def]
  obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ hc₁ hc₂
  have hc1 : c₁ = (Real.sqrt c₁) ^ 2 := (Real.sq_sqrt hc₁.le).symm
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
  clear_value u v Q
  rw [hc1]
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have h3uv : 3 * u + v ≠ 0 := by positivity
  field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]
  rw [hQsq]
  field_simp [hu.ne', hv.ne']
  ring

private lemma hasDerivAt_linStepGR1D_explicit {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasDerivAt (linStepGR1D c₁ c₂ K) (1 - K * (c₁ + c₂) / 2) (linEq c₁ c₂).1 := by
  have hpos := linEq_pos hc₁ hc₂
  have hR := hasDerivAt_linRationalResp_at_linEq hc₁ hc₂
  have hR_val := linRationalResp_at_linEq hc₁ hc₂
  have hsum_fn : HasDerivAt (fun z => z + linRationalResp c₂ z)
      (1 + (c₁ - c₂) / (2 * c₂)) (linEq c₁ c₂).1 :=
    (hasDerivAt_id (linEq c₁ c₂).1).add hR
  have hQ_pos : 0 < (linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1 := by
    rw [hR_val]; exact add_pos hpos.1 hpos.2
  have hden : HasDerivAt (fun z => (z + linRationalResp c₂ z) ^ 2)
      (2 * ((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) *
        (1 + (c₁ - c₂) / (2 * c₂))) (linEq c₁ c₂).1 := by
    convert hsum_fn.pow 2 using 1; ring
  have hinv : HasDerivAt (fun z => ((z + linRationalResp c₂ z) ^ 2)⁻¹)
      (-((((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
        (2 * ((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) *
          (1 + (c₁ - c₂) / (2 * c₂)))) (linEq c₁ c₂).1 :=
    (hasDerivAt_inv (pow_ne_zero 2 hQ_pos.ne')).comp (linEq c₁ c₂).1 hden
  have hquot : HasDerivAt (fun z => linRationalResp c₂ z * ((z + linRationalResp c₂ z) ^ 2)⁻¹)
      ((c₁ - c₂) / (2 * c₂) * (((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2)⁻¹ +
        linRationalResp c₂ (linEq c₁ c₂).1 *
          (-((((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
            (2 * ((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) *
              (1 + (c₁ - c₂) / (2 * c₂))))) (linEq c₁ c₂).1 :=
    hR.mul hinv
  have hg : HasDerivAt (fun z => linGradTerm c₁ z (linRationalResp c₂ z))
      (1 * (linRationalResp c₂ (linEq c₁ c₂).1 *
          (((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2)⁻¹ - c₁) +
        (linEq c₁ c₂).1 *
          ((c₁ - c₂) / (2 * c₂) *
            (((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2)⁻¹ +
            linRationalResp c₂ (linEq c₁ c₂).1 *
              (-((((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
                (2 * ((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) *
                  (1 + (c₁ - c₂) / (2 * c₂)))))) (linEq c₁ c₂).1 := by
    have hfn : (fun z => linGradTerm c₁ z (linRationalResp c₂ z)) =
        (fun z => z * (linRationalResp c₂ z * ((z + linRationalResp c₂ z) ^ 2)⁻¹ - c₁)) := by
      ext z; rw [linGradTerm_def, div_eq_mul_inv]
    rw [hfn]
    exact (hasDerivAt_id (linEq c₁ c₂).1).mul (hquot.sub_const c₁)
  have hstep : HasDerivAt (linStepGR1D c₁ c₂ K)
      (1 + K * (1 * (linRationalResp c₂ (linEq c₁ c₂).1 *
          (((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2)⁻¹ - c₁) +
        (linEq c₁ c₂).1 *
          ((c₁ - c₂) / (2 * c₂) *
            (((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2)⁻¹ +
            linRationalResp c₂ (linEq c₁ c₂).1 *
              (-((((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) ^ 2) ^ 2)⁻¹ *
                (2 * ((linEq c₁ c₂).1 + linRationalResp c₂ (linEq c₁ c₂).1) *
                  (1 + (c₁ - c₂) / (2 * c₂))))))) (linEq c₁ c₂).1 := by
    have hfn : linStepGR1D c₁ c₂ K = fun z => z + K * linGradTerm c₁ z (linRationalResp c₂ z) := by
      ext z; exact linStepGR1D_def c₁ c₂ K z
    rw [hfn]
    exact (hasDerivAt_id (linEq c₁ c₂).1).add (hg.const_mul K)
  refine hstep.congr_deriv ?_
  set r := linRationalResp c₂ (linEq c₁ c₂).1
  have hr_eq : r = (linEq c₁ c₂).2 := hR_val
  rw [hr_eq, linEq_def]
  have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
  field_simp [hc₂.ne', hne]
  ring

/-! ### Subsection 2.1: Local Stability of Model GR -/

private lemma schur1D_stepGR1D_uvQ {u v Q K : ℝ} (hu : 0 < u) (hv : 0 < v) (hQ : 0 < Q) (hK : 0 < K)
    (hQsq : Q ^ 2 = 1 / (2 * u * v)) :
    (0 < 1 + (1 - 4 * u * K / (Q * (3 * u + v))) ∧
      0 < 1 - (1 - 4 * u * K / (Q * (3 * u + v)))) ↔
      R_GR1 (u ^ 2) (v ^ 2) K < 0 := by
  rw [R_GR1_def]
  have h3uv : 0 < 3 * u + v := by positivity
  have hden : 0 < Q * (3 * u + v) := mul_pos hQ h3uv
  have h1m : 0 < 1 - (1 - 4 * u * K / (Q * (3 * u + v))) := by
    have : 1 - (1 - 4 * u * K / (Q * (3 * u + v))) = 4 * u * K / (Q * (3 * u + v)) := by ring
    rw [this]; positivity
  have h1p_iff : 0 < 1 + (1 - 4 * u * K / (Q * (3 * u + v))) ↔
      8 * u ^ 3 * v * K ^ 2 < (3 * u + v) ^ 2 := by
    have hrew : 1 + (1 - 4 * u * K / (Q * (3 * u + v))) =
        2 * (Q * (3 * u + v) - 2 * u * K) / (Q * (3 * u + v)) := by
      field_simp [hden.ne']; ring
    rw [hrew, div_pos_iff_of_pos_right hden]
    have hlt_iff : 0 < 2 * (Q * (3 * u + v) - 2 * u * K) ↔ 2 * u * K < Q * (3 * u + v) := by
      constructor <;> intro h <;> linarith
    rw [hlt_iff]
    constructor
    · intro hlt
      have hsq : (2 * u * K) ^ 2 < (Q * (3 * u + v)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hden]; exact hlt)
      have hsq2 : 4 * u ^ 2 * K ^ 2 < (1 / (2 * u * v)) * (3 * u + v) ^ 2 := by
        calc
          4 * u ^ 2 * K ^ 2 = (2 * u * K) ^ 2 := by ring
          _ < (Q * (3 * u + v)) ^ 2 := hsq
          _ = Q ^ 2 * (3 * u + v) ^ 2 := by ring
          _ = (1 / (2 * u * v)) * (3 * u + v) ^ 2 := by rw [hQsq]
      have hmul := mul_lt_mul_of_pos_left hsq2 (show 0 < 2 * u * v by positivity)
      have hl : 2 * u * v * (4 * u ^ 2 * K ^ 2) = 8 * u ^ 3 * v * K ^ 2 := by ring
      have hr : 2 * u * v * (1 / (2 * u * v) * (3 * u + v) ^ 2) = (3 * u + v) ^ 2 := by
        field_simp [hu.ne', hv.ne']
      linarith
    · intro hpoly
      have hsq2 : 4 * u ^ 2 * K ^ 2 < (1 / (2 * u * v)) * (3 * u + v) ^ 2 := by
        have hdiv := div_lt_div_of_pos_right hpoly (show 0 < 2 * u * v by positivity)
        have hl : 8 * u ^ 3 * v * K ^ 2 / (2 * u * v) = 4 * u ^ 2 * K ^ 2 := by
          field_simp [hu.ne', hv.ne']; ring
        have hr : (3 * u + v) ^ 2 / (2 * u * v) = 1 / (2 * u * v) * (3 * u + v) ^ 2 := by ring
        linarith
      have hsq : (2 * u * K) ^ 2 < (Q * (3 * u + v)) ^ 2 := by
        calc
          (2 * u * K) ^ 2 = 4 * u ^ 2 * K ^ 2 := by ring
          _ < 1 / (2 * u * v) * (3 * u + v) ^ 2 := hsq2
          _ = Q ^ 2 * (3 * u + v) ^ 2 := by rw [← hQsq]
          _ = (Q * (3 * u + v)) ^ 2 := by ring
      by_contra hle
      push Not at hle
      nlinarith [mul_pos (show 0 < 2 * u * K by positivity) hden]
  have hfac :
      64 * (u ^ 2) ^ 3 * v ^ 2 * K ^ 4 - 96 * (u ^ 2) ^ 2 * v ^ 2 * K ^ 2 -
        81 * (u ^ 2) ^ 2 + 18 * u ^ 2 * v ^ 2 - (v ^ 2) ^ 2 =
      (8 * u ^ 3 * v * K ^ 2 - (3 * u + v) ^ 2) * (8 * u ^ 3 * v * K ^ 2 + (3 * u - v) ^ 2) := by
    ring
  have hpos_fac : 0 < 8 * u ^ 3 * v * K ^ 2 + (3 * u - v) ^ 2 := by
    have h1 : 0 < 8 * u ^ 3 * v * K ^ 2 := by positivity
    have h2 : 0 ≤ (3 * u - v) ^ 2 := sq_nonneg _
    linarith
  rw [hfac]
  constructor
  · rintro ⟨h1p, _⟩
    have hneg : 8 * u ^ 3 * v * K ^ 2 - (3 * u + v) ^ 2 < 0 := by
      linarith [h1p_iff.mp h1p]
    exact mul_neg_of_neg_of_pos hneg hpos_fac
  · intro hprod
    refine ⟨h1p_iff.mpr ?_, h1m⟩
    by_contra hge
    push Not at hge
    have hnonneg : 0 ≤ (8 * u ^ 3 * v * K ^ 2 - (3 * u + v) ^ 2) *
        (8 * u ^ 3 * v * K ^ 2 + (3 * u - v) ^ 2) :=
      mul_nonneg (by linarith) hpos_fac.le
    linarith

/-- Exact local stability criterion for quadratic-cost Model `GR` (`duopoly_G.tex:209-215`). -/
theorem isLocallyStable1DAt_stepGR1D_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsLocallyStable1DAt (stepGR1D c₁ c₂ K) (quadEq c₁ c₂).1 ↔ R_GR1 c₁ c₂ K < 0 := by
  rw [isLocallyStable1DAt_iff_of_hasDerivAt (hasDerivAt_stepGR1D_explicit hc₁ hc₂),
    isSchurStable1D_iff]
  obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ hc₁ hc₂
  have h := schur1D_stepGR1D_uvQ hu hv hQ hK hQsq
  rwa [Real.sq_sqrt hc₁.le, Real.sq_sqrt hc₂.le] at h

/-- Exact local stability criterion for linear-cost Model `GR` (`duopoly_G.tex:226-230`). -/
theorem isLocallyStable1DAt_linStepGR1D_iff {c₁ c₂ K : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsLocallyStable1DAt (linStepGR1D c₁ c₂ K) (linEq c₁ c₂).1 ↔ R_GR2 c₁ c₂ K < 0 := by
  rw [isLocallyStable1DAt_iff_of_hasDerivAt (hasDerivAt_linStepGR1D_explicit hc₁ hc₂),
    isSchurStable1D_iff, R_GR2_def]
  have h1m : 0 < 1 - (1 - K * (c₁ + c₂) / 2) := by
    have : 1 - (1 - K * (c₁ + c₂) / 2) = K * (c₁ + c₂) / 2 := by ring
    rw [this]; positivity
  constructor
  · rintro ⟨h1p, _⟩
    linarith
  · intro hR2
    exact ⟨by linarith, h1m⟩

private lemma poly_GR_strict {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hcost : 4 < u ^ 2 ∨ 3 < v ^ 2) :
    128 * u ^ 3 * v < (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
  rcases hcost with hu4 | hv3
  · have hsos : (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - 32 * u ^ 5 * v =
        (1 / 9 : ℝ) * (9 * u ^ 3 - 13 * u ^ 2 * v) ^ 2 +
          (2 / 9 : ℝ) * u ^ 4 * v ^ 2 + 12 * u ^ 3 * v ^ 3 +
          11 * u ^ 2 * v ^ 4 + 6 * u * v ^ 5 + v ^ 6 := by ring
    have hnonneg : 0 ≤ (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - 32 * u ^ 5 * v := by
      rw [hsos]; positivity
    have hgap : 0 < 32 * u ^ 3 * v * (u ^ 2 - 4) := by
      have : 0 < u ^ 2 - 4 := by linarith
      positivity
    linarith [show 32 * u ^ 5 * v - 128 * u ^ 3 * v = 32 * u ^ 3 * v * (u ^ 2 - 4) by ring]
  · have hsos : (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - (128 / 3 : ℝ) * u ^ 3 * v ^ 3 =
        (3 * u ^ 3 + u ^ 2 * v - 2 * u * v ^ 2 - v ^ 3) ^ 2 +
          2 * u * v ^ 2 * (v - 2 * u) ^ 2 * (v + 3 * u) +
          6 * u ^ 2 * v ^ 2 * (u - (7 / 18 : ℝ) * v) ^ 2 +
          (59 / 54 : ℝ) * u ^ 2 * v ^ 4 + 9 * u ^ 2 * v ^ 4 := by ring
    have hnonneg : 0 ≤ (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - (128 / 3 : ℝ) * u ^ 3 * v ^ 3 := by
      rw [hsos]; positivity
    have hgap : 0 < (128 / 3 : ℝ) * u ^ 3 * v * (v ^ 2 - 3) := by
      have : 0 < v ^ 2 - 3 := by linarith
      positivity
    linarith [show (128 / 3 : ℝ) * u ^ 3 * v ^ 3 - 128 * u ^ 3 * v =
      (128 / 3 : ℝ) * u ^ 3 * v * (v ^ 2 - 3) by ring]

/-- Strict stability inclusion for Model `GR` (`duopoly_G.tex:249-254`): whenever $c_1 > 4$ or
$c_2 > 3$, the linear-cost stability region is strictly contained in the quadratic-cost stability
region. -/
theorem linGR_stable_ssubset_quadGR_stable {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcost : 4 < c₁ ∨ 3 < c₂) :
    (∀ K : ℝ, 0 < K →
      IsLocallyStable1DAt (linStepGR1D c₁ c₂ K) (linEq c₁ c₂).1 →
      IsLocallyStable1DAt (stepGR1D c₁ c₂ K) (quadEq c₁ c₂).1) ∧
    (∃ K : ℝ, 0 < K ∧
      IsLocallyStable1DAt (stepGR1D c₁ c₂ K) (quadEq c₁ c₂).1 ∧
      ¬ IsLocallyStable1DAt (linStepGR1D c₁ c₂ K) (linEq c₁ c₂).1) := by
  have hu : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have hv : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hc1 : c₁ = (Real.sqrt c₁) ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  clear_value u v
  rw [hc1, hc2] at hcost ⊢
  have hpoly := poly_GR_strict hu hv hcost
  have hsum_pos : 0 < u ^ 2 + v ^ 2 := by positivity
  constructor
  · intro K hK hlin
    rw [isLocallyStable1DAt_linStepGR1D_iff (sq_pos_of_pos hu) (sq_pos_of_pos hv) hK, R_GR2_def]
      at hlin
    rw [isLocallyStable1DAt_stepGR1D_iff (sq_pos_of_pos hu) (sq_pos_of_pos hv) hK, R_GR1_def]
    have hK_lt : (u ^ 2 + v ^ 2) * K < 4 := by linarith
    have hK_sq : ((u ^ 2 + v ^ 2) * K) ^ 2 < 16 := by nlinarith [mul_pos hsum_pos hK]
    have hbound : 8 * u ^ 3 * v * K ^ 2 < (3 * u + v) ^ 2 := by
      have h1 : 8 * u ^ 3 * v * ((u ^ 2 + v ^ 2) * K) ^ 2 <
          (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
        nlinarith [show 0 < 8 * u ^ 3 * v by positivity]
      have h2 : (8 * u ^ 3 * v * K ^ 2) * (u ^ 2 + v ^ 2) ^ 2 <
          (3 * u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
        linarith [show (8 * u ^ 3 * v * K ^ 2) * (u ^ 2 + v ^ 2) ^ 2 =
          8 * u ^ 3 * v * ((u ^ 2 + v ^ 2) * K) ^ 2 by ring]
      exact lt_of_mul_lt_mul_right h2 (sq_nonneg _)
    have hfac :
        64 * (u ^ 2) ^ 3 * v ^ 2 * K ^ 4 - 96 * (u ^ 2) ^ 2 * v ^ 2 * K ^ 2 -
          81 * (u ^ 2) ^ 2 + 18 * u ^ 2 * v ^ 2 - (v ^ 2) ^ 2 =
        (8 * u ^ 3 * v * K ^ 2 - (3 * u + v) ^ 2) * (8 * u ^ 3 * v * K ^ 2 + (3 * u - v) ^ 2) := by
      ring
    have hpos_fac : 0 < 8 * u ^ 3 * v * K ^ 2 + (3 * u - v) ^ 2 := by
      have : 0 < 8 * u ^ 3 * v * K ^ 2 := by positivity
      have : 0 ≤ (3 * u - v) ^ 2 := sq_nonneg _
      linarith
    rw [hfac]
    exact mul_neg_of_neg_of_pos (by linarith) hpos_fac
  · refine ⟨4 / (u ^ 2 + v ^ 2), by positivity, ?_, ?_⟩
    · rw [isLocallyStable1DAt_stepGR1D_iff (sq_pos_of_pos hu) (sq_pos_of_pos hv) (by positivity),
        R_GR1_def]
      have hbound : 8 * u ^ 3 * v * (4 / (u ^ 2 + v ^ 2)) ^ 2 < (3 * u + v) ^ 2 := by
        rw [div_pow, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hsum_pos)]
        linarith [show 8 * u ^ 3 * v * 4 ^ 2 = 128 * u ^ 3 * v by ring]
      have hfac :
          64 * (u ^ 2) ^ 3 * v ^ 2 * (4 / (u ^ 2 + v ^ 2)) ^ 4 -
            96 * (u ^ 2) ^ 2 * v ^ 2 * (4 / (u ^ 2 + v ^ 2)) ^ 2 -
            81 * (u ^ 2) ^ 2 + 18 * u ^ 2 * v ^ 2 - (v ^ 2) ^ 2 =
          (8 * u ^ 3 * v * (4 / (u ^ 2 + v ^ 2)) ^ 2 - (3 * u + v) ^ 2) *
            (8 * u ^ 3 * v * (4 / (u ^ 2 + v ^ 2)) ^ 2 + (3 * u - v) ^ 2) := by
        ring
      have hpos_fac : 0 < 8 * u ^ 3 * v * (4 / (u ^ 2 + v ^ 2)) ^ 2 + (3 * u - v) ^ 2 := by
        have : 0 < 8 * u ^ 3 * v * (4 / (u ^ 2 + v ^ 2)) ^ 2 := by positivity
        have : 0 ≤ (3 * u - v) ^ 2 := sq_nonneg _
        linarith
      rw [hfac]
      exact mul_neg_of_neg_of_pos (by linarith) hpos_fac
    · rw [isLocallyStable1DAt_linStepGR1D_iff (sq_pos_of_pos hu) (sq_pos_of_pos hv) (by positivity),
        R_GR2_def]
      have hzero : u ^ 2 * (4 / (u ^ 2 + v ^ 2)) + v ^ 2 * (4 / (u ^ 2 + v ^ 2)) - 4 = 0 := by
        field_simp [hsum_pos.ne']; ring
      linarith

/-! ### Subsection 2.2: Local Stability of Model GB -/

private lemma R_GB1_fac (u v K : ℝ) :
    R_GB1 (u ^ 2) (v ^ 2) K =
      (2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 -
        (u + v) ^ 4 * (3 * u + v) ^ 2) *
      (2 * u ^ 3 * v * (u ^ 2 - 6 * u * v + v ^ 2) ^ 2 * K ^ 2 +
        (u - v) ^ 4 * (3 * u - v) ^ 2) := by
  rw [R_GB1_def]; ring

private lemma R_GB1_second_fac_pos {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K) :
    0 < 2 * u ^ 3 * v * (u ^ 2 - 6 * u * v + v ^ 2) ^ 2 * K ^ 2 +
      (u - v) ^ 4 * (3 * u - v) ^ 2 := by
  have h1 : 0 ≤ 2 * u ^ 3 * v * (u ^ 2 - 6 * u * v + v ^ 2) ^ 2 * K ^ 2 := by positivity
  have h2 : 0 ≤ (u - v) ^ 4 * (3 * u - v) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hz1 : 2 * u ^ 3 * v * (u ^ 2 - 6 * u * v + v ^ 2) ^ 2 * K ^ 2 = 0 := by linarith
  have hz2 : (u - v) ^ 4 * (3 * u - v) ^ 2 = 0 := by linarith
  have hq0 : u ^ 2 - 6 * u * v + v ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < 2 * u ^ 3 * v * (u ^ 2 - 6 * u * v + v ^ 2) ^ 2 * K ^ 2 := by positivity
    linarith
  have hlin0 : (u - v) * (3 * u - v) = 0 := by
    by_contra hne
    have h1ne : u - v ≠ 0 := left_ne_zero_of_mul hne
    have h2ne : 3 * u - v ≠ 0 := right_ne_zero_of_mul hne
    have hpos : 0 < (u - v) ^ 4 * (3 * u - v) ^ 2 := by positivity
    linarith
  rcases mul_eq_zero.mp hlin0 with h | h <;> nlinarith [sq_pos_of_pos hu, sq_pos_of_pos hv]

/-- Exact local stability criterion for quadratic-cost Model `GB` (`duopoly_G.tex:294-306`). -/
theorem isLocallyStableAt_stepGB_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsLocallyStableAt (stepGB c₁ c₂ K) (quadEq c₁ c₂) ↔ R_GB1 c₁ c₂ K < 0 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_stepGB_at_quadEq hc₁ hc₂),
    isJuryStable2D_iff]
  have htr :
      (!![1 + K * quadGrad11 c₁ c₂, K * quadGrad12 c₁ c₂;
        quadRat21 c₁ c₂, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace =
      1 + K * quadGrad11 c₁ c₂ := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet :
      (!![1 + K * quadGrad11 c₁ c₂, K * quadGrad12 c₁ c₂;
        quadRat21 c₁ c₂, 0] : Matrix (Fin 2) (Fin 2) ℝ).det =
      -(K * quadGrad12 c₁ c₂ * quadRat21 c₁ c₂) := by
    simp [Matrix.det_fin_two]
  rw [htr, hdet, quadGrad11_def, quadGrad12_def, quadRat21_def]
  obtain ⟨hu, hv, hQ, hQsq⟩ := quad_uvQ hc₁ hc₂
  have hc1 : c₁ = (Real.sqrt c₁) ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  set Q := 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))
  clear_value u v Q
  rw [hc1, hc2]
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have h3uv : 3 * u + v ≠ 0 := by positivity
  have hden : 0 < (u + v) ^ 2 * Q * (3 * u + v) := by positivity
  have h1_eq :
      1 + (1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) +
        -(K * (v * (v - u) / ((u + v) ^ 2 * Q)) * (u * (u - v) / (v * (3 * u + v)))) =
      2 * ((u + v) ^ 2 * Q * (3 * u + v) - K * u * (u ^ 2 + 6 * u * v + v ^ 2)) /
        ((u + v) ^ 2 * Q * (3 * u + v)) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]; ring
  have h2_eq :
      1 - (1 + K * (-u * (u + 3 * v) / ((u + v) ^ 2 * Q))) +
        -(K * (v * (v - u) / ((u + v) ^ 2 * Q)) * (u * (u - v) / (v * (3 * u + v)))) =
      4 * u * K / (Q * (3 * u + v)) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]; ring
  have h3_eq :
      1 - -(K * (v * (v - u) / ((u + v) ^ 2 * Q)) * (u * (u - v) / (v * (3 * u + v)))) =
      ((u + v) ^ 2 * Q * (3 * u + v) - K * u * (u - v) ^ 2) /
        ((u + v) ^ 2 * Q * (3 * u + v)) := by
    field_simp [hu.ne', hv.ne', hQ.ne', huv, h3uv]; ring
  rw [h1_eq, h2_eq, h3_eq]
  have h2_pos : 0 < 4 * u * K / (Q * (3 * u + v)) := by positivity
  have h1p_iff :
      0 < 2 * ((u + v) ^ 2 * Q * (3 * u + v) - K * u * (u ^ 2 + 6 * u * v + v ^ 2)) /
        ((u + v) ^ 2 * Q * (3 * u + v)) ↔
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 <
        (u + v) ^ 4 * (3 * u + v) ^ 2 := by
    rw [div_pos_iff_of_pos_right hden]
    have hlt_iff :
        0 < 2 * ((u + v) ^ 2 * Q * (3 * u + v) - K * u * (u ^ 2 + 6 * u * v + v ^ 2)) ↔
        K * u * (u ^ 2 + 6 * u * v + v ^ 2) < (u + v) ^ 2 * Q * (3 * u + v) := by
      constructor <;> intro h <;> linarith
    rw [hlt_iff]
    have hL_pos : 0 < K * u * (u ^ 2 + 6 * u * v + v ^ 2) := by positivity
    constructor
    · intro hlt
      have hsq : (K * u * (u ^ 2 + 6 * u * v + v ^ 2)) ^ 2 <
          ((u + v) ^ 2 * Q * (3 * u + v)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hL_pos, abs_of_pos hden]; exact hlt)
      have hsq2 : K ^ 2 * u ^ 2 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 <
          (1 / (2 * u * v)) * (u + v) ^ 4 * (3 * u + v) ^ 2 := by
        calc
          K ^ 2 * u ^ 2 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2
              = (K * u * (u ^ 2 + 6 * u * v + v ^ 2)) ^ 2 := by ring
          _ < ((u + v) ^ 2 * Q * (3 * u + v)) ^ 2 := hsq
          _ = Q ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 := by ring
          _ = (1 / (2 * u * v)) * (u + v) ^ 4 * (3 * u + v) ^ 2 := by rw [hQsq]
      have hmul := mul_lt_mul_of_pos_left hsq2 (show 0 < 2 * u * v by positivity)
      have hl : 2 * u * v * (K ^ 2 * u ^ 2 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2) =
          2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 := by ring
      have hr : 2 * u * v * ((1 / (2 * u * v)) * (u + v) ^ 4 * (3 * u + v) ^ 2) =
          (u + v) ^ 4 * (3 * u + v) ^ 2 := by
        field_simp [hu.ne', hv.ne']
      linarith
    · intro hpoly
      have hsq2 : K ^ 2 * u ^ 2 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 <
          (1 / (2 * u * v)) * (u + v) ^ 4 * (3 * u + v) ^ 2 := by
        have hdiv := div_lt_div_of_pos_right hpoly (show 0 < 2 * u * v by positivity)
        have hl : 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 / (2 * u * v) =
            K ^ 2 * u ^ 2 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 := by
          field_simp [hu.ne', hv.ne']
        have hr : (u + v) ^ 4 * (3 * u + v) ^ 2 / (2 * u * v) =
            (1 / (2 * u * v)) * (u + v) ^ 4 * (3 * u + v) ^ 2 := by ring
        linarith
      have hsq : (K * u * (u ^ 2 + 6 * u * v + v ^ 2)) ^ 2 <
          ((u + v) ^ 2 * Q * (3 * u + v)) ^ 2 := by
        calc
          (K * u * (u ^ 2 + 6 * u * v + v ^ 2)) ^ 2
              = K ^ 2 * u ^ 2 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 := by ring
          _ < (1 / (2 * u * v)) * (u + v) ^ 4 * (3 * u + v) ^ 2 := hsq2
          _ = Q ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 := by rw [← hQsq]
          _ = ((u + v) ^ 2 * Q * (3 * u + v)) ^ 2 := by ring
      by_contra hle
      push Not at hle
      nlinarith [mul_pos hL_pos hden]
  have hpos_fac := R_GB1_second_fac_pos hu hv hK
  rw [R_GB1_fac]
  constructor
  · rintro ⟨h1p, _, _⟩
    have hneg := h1p_iff.mp h1p
    exact mul_neg_of_neg_of_pos (by linarith) hpos_fac
  · intro hprod
    have hneg : 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 <
        (u + v) ^ 4 * (3 * u + v) ^ 2 := by
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ (2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 -
            (u + v) ^ 4 * (3 * u + v) ^ 2) *
          (2 * u ^ 3 * v * (u ^ 2 - 6 * u * v + v ^ 2) ^ 2 * K ^ 2 +
            (u - v) ^ 4 * (3 * u - v) ^ 2) :=
        mul_nonneg (by linarith) hpos_fac.le
      linarith
    have h1p := h1p_iff.mpr hneg
    have h1_num : 0 < (u + v) ^ 2 * Q * (3 * u + v) - K * u * (u ^ 2 + 6 * u * v + v ^ 2) := by
      rw [div_pos_iff_of_pos_right hden] at h1p
      linarith
    have h3_num : 0 < (u + v) ^ 2 * Q * (3 * u + v) - K * u * (u - v) ^ 2 := by
      have hdiff : K * u * (u ^ 2 + 6 * u * v + v ^ 2) - K * u * (u - v) ^ 2 =
          8 * K * u ^ 2 * v := by ring
      have : 0 < 8 * K * u ^ 2 * v := by positivity
      linarith
    exact ⟨h1p, h2_pos, div_pos h3_num hden⟩

/-- Exact local stability criterion for linear-cost Model `GB` (`duopoly_G.tex:317-327`). -/
theorem isLocallyStableAt_linStepGB_iff {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K) :
    IsLocallyStableAt (linStepGB c₁ c₂ K) (linEq c₁ c₂) ↔
      R_GB2 c₁ c₂ K > 0 ∧ R_GB3 c₁ c₂ K < 0 := by
  rw [isLocallyStableAt_iff_of_hasFDerivAt (hasFDerivAt_linStepGB_at_linEq hc₁ hc₂),
    isJuryStable2D_iff, R_GB2_def, R_GB3_def]
  have htr :
      (!![1 + K * linGrad11 c₁ c₂, K * linGrad12 c₁ c₂;
        linRat21 c₁ c₂, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace =
      1 + K * linGrad11 c₁ c₂ := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet :
      (!![1 + K * linGrad11 c₁ c₂, K * linGrad12 c₁ c₂;
        linRat21 c₁ c₂, 0] : Matrix (Fin 2) (Fin 2) ℝ).det =
      -(K * linGrad12 c₁ c₂ * linRat21 c₁ c₂) := by
    simp [Matrix.det_fin_two]
  rw [htr, hdet, linGrad11_def, linGrad12_def, linRat21_def]
  have hden : 0 < 2 * (c₁ + c₂) := by positivity
  have h1_eq :
      1 + (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) +
        -(K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * ((c₁ - c₂) / (2 * c₂))) =
      (c₁ ^ 2 * K - 6 * c₁ * c₂ * K + c₂ ^ 2 * K + 4 * c₁ + 4 * c₂) / (2 * (c₁ + c₂)) := by
    field_simp [hc₂.ne', hden.ne']; ring
  have h2_eq :
      1 - (1 + K * (-2 * c₁ * c₂ / (c₁ + c₂))) +
        -(K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * ((c₁ - c₂) / (2 * c₂))) =
      K * (c₁ + c₂) / 2 := by
    field_simp [hc₂.ne', hden.ne']; ring
  have h3_eq :
      1 - -(K * (c₂ * (c₂ - c₁) / (c₁ + c₂)) * ((c₁ - c₂) / (2 * c₂))) =
      -(c₁ ^ 2 * K - 2 * c₁ * c₂ * K + c₂ ^ 2 * K - 2 * c₁ - 2 * c₂) / (2 * (c₁ + c₂)) := by
    field_simp [hc₂.ne', hden.ne']; ring
  rw [h1_eq, h2_eq, h3_eq, div_pos_iff_of_pos_right hden, div_pos_iff_of_pos_right hden]
  have h2_pos : 0 < K * (c₁ + c₂) / 2 := by positivity
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨hR2, hR3⟩
    exact ⟨hR2, h2_pos, by linarith⟩

private lemma poly_GB_cone1 {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    let v := (33 / 19 : ℝ) * u + w
    8 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 ≤
      7 * (v - u) ^ 4 * (u + v) ^ 8 * (3 * u + v) ^ 2 := by
  intro v
  have hid :
      799006685782884121 *
        (7 * (v - u) ^ 4 * (u + v) ^ 8 * (3 * u + v) ^ 2 -
          8 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
      5593046800480188847 * w ^ 14 +
        191929816521741217276 * u * w ^ 13 +
        2993968797540148513988 * u ^ 2 * w ^ 12 +
        28101894782607907651288 * u ^ 3 * w ^ 11 +
        176983009230727680965032 * u ^ 4 * w ^ 10 +
        789261028443259188979464 * u ^ 5 * w ^ 9 +
        2562461068048975074654280 * u ^ 6 * w ^ 8 +
        6129126288934433414432576 * u ^ 7 * w ^ 7 +
        10796963988527810167894816 * u ^ 8 * w ^ 6 +
        13836205219246530864591328 * u ^ 9 * w ^ 5 +
        12549091639662244124491808 * u ^ 10 * w ^ 4 +
        7646945816116746257090048 * u ^ 11 * w ^ 3 +
        2821859877463132901691136 * u ^ 12 * w ^ 2 +
        484532103497800726448640 * u ^ 13 * w +
        3819615909816791923200 * u ^ 14 := by
    dsimp [v]; ring
  have hnonneg : 0 ≤ 799006685782884121 *
      (7 * (v - u) ^ 4 * (u + v) ^ 8 * (3 * u + v) ^ 2 -
        8 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) := by
    rw [hid]; positivity
  linarith

private lemma poly_GB_cone2 {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let u := (7 / 4 : ℝ) * v + w
    8 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 ≤
      13 * (u ^ 2 - v ^ 2) ^ 4 * (u + v) ^ 4 * (3 * u + v) ^ 2 := by
  intro u
  have hid :
      268435456 *
        (13 * (u ^ 2 - v ^ 2) ^ 4 * (u + v) ^ 4 * (3 * u + v) ^ 2 -
          8 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
      31406948352 * w ^ 14 +
        913888509952 * v * w ^ 13 +
        12162525298688 * v ^ 2 * w ^ 12 +
        97970032738304 * v ^ 3 * w ^ 11 +
        532650986045440 * v ^ 4 * w ^ 10 +
        2063167756173312 * v ^ 5 * w ^ 9 +
        5854846961778688 * v ^ 6 * w ^ 8 +
        12320954117390336 * v ^ 7 * w ^ 7 +
        19226754153279488 * v ^ 8 * w ^ 6 +
        21986103182931968 * v ^ 9 * w ^ 5 +
        17940071797228800 * v ^ 10 * w ^ 4 +
        9938551660711168 * v ^ 11 * w ^ 3 +
        3395653875249776 * v ^ 12 * w ^ 2 +
        572257826254920 * v ^ 13 * w +
        17713696408525 * v ^ 14 := by
    dsimp [u]; ring
  have hnonneg : 0 ≤ 268435456 *
      (13 * (u ^ 2 - v ^ 2) ^ 4 * (u + v) ^ 4 * (3 * u + v) ^ 2 -
        8 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) := by
    rw [hid]; positivity
  linarith

private lemma poly_GB_cone3_u {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let u := (19 / 33 : ℝ) * s + (7 / 4 : ℝ) * t
    let v := s + t
    32 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 ≤
      13 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 := by
  intro u v
  have hid :
      162522607748960471173885329408 *
        (13 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 -
          32 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
      3035960505147365781087385004468175 * t ^ 14 +
        1290119257557566657427325317287403600 * s * t ^ 13 +
        9530449168271189330721719984519851200 * s ^ 2 * t ^ 12 +
        31534551371595757506050768410139212800 * s ^ 3 * t ^ 11 +
        61875678063355084173926874972926822400 * s ^ 4 * t ^ 10 +
        80449159398261716325486401365281177600 * s ^ 5 * t ^ 9 +
        73233009113725340903895515744875315200 * s ^ 6 * t ^ 8 +
        47993869531108236260944679320446566400 * s ^ 7 * t ^ 7 +
        22889422987208944841056745474202009600 * s ^ 8 * t ^ 6 +
        7920947659475180252615852312808652800 * s ^ 9 * t ^ 5 +
        1955461475948925993149031397510348800 * s ^ 10 * t ^ 4 +
        332537348039547757371503423363481600 * s ^ 11 * t ^ 3 +
        36543267164650933102613317759795200 * s ^ 12 * t ^ 2 +
        2296802060154254587256485235916800 * s ^ 13 * t +
        61512665174368458673205175910400 * s ^ 14 := by
    dsimp [u, v]; ring
  have hnonneg : 0 ≤ 162522607748960471173885329408 *
      (13 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 -
        32 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) := by
    rw [hid]; positivity
  linarith

private lemma poly_GB_cone3_v {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let u := (19 / 33 : ℝ) * s + (7 / 4 : ℝ) * t
    let v := s + t
    32 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 ≤
      7 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 := by
  intro u v
  have hid :
      54174202582986823724628443136 *
        (7 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 -
          32 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
      21649933170570089816633316589865775 * t ^ 14 +
        337549096346272618173514840971694800 * s * t ^ 13 +
        1890025410381520388359081159810641600 * s ^ 2 * t ^ 12 +
        5629776617390744762526927821953766400 * s ^ 3 * t ^ 11 +
        10446608204696941044275106563875891200 * s ^ 4 * t ^ 10 +
        13077741429523834183159630605810892800 * s ^ 5 * t ^ 9 +
        11530278785815255793510985702939033600 * s ^ 6 * t ^ 8 +
        7314563744414576702311260732338995200 * s ^ 7 * t ^ 7 +
        3357493436296975859740486390697164800 * s ^ 8 * t ^ 6 +
        1105059077970838666488650249168486400 * s ^ 9 * t ^ 5 +
        253912258419537251221600307930726400 * s ^ 10 * t ^ 4 +
        38574526520481332930023720275148800 * s ^ 11 * t ^ 3 +
        3467601999848247742453538986393600 * s ^ 12 * t ^ 2 +
        138800887325223400268657747558400 * s ^ 13 * t +
        2407375898151091799536435200 * s ^ 14 := by
    dsimp [u, v]; ring
  have hnonneg : 0 ≤ 54174202582986823724628443136 *
      (7 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * (u + v) ^ 4 * (3 * u + v) ^ 2 -
        32 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) := by
    rw [hid]; positivity
  linarith

private lemma R_GB1_bound_cone1 {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K)
    (hcost : 13 < u ^ 2 ∨ 7 < v ^ 2)
    (hB : (v ^ 2 - u ^ 2) ^ 2 * K ≤ 2 * (u ^ 2 + v ^ 2))
    (hcone1 : 33 * u ≤ 19 * v) :
    2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 <
      (u + v) ^ 4 * (3 * u + v) ^ 2 := by
  have hv7 : 7 < v ^ 2 := by
    rcases hcost with hu13 | hv7
    · have hsq : (33 * u) ^ 2 ≤ (19 * v) ^ 2 := by nlinarith
      linarith [show (33 * u) ^ 2 = 1089 * u ^ 2 by ring,
        show (19 * v) ^ 2 = 361 * v ^ 2 by ring]
    · exact hv7
  have huv_lt : u < v := by linarith
  have hvu_pos : 0 < v ^ 2 - u ^ 2 := by nlinarith
  have hB_sq : (v ^ 2 - u ^ 2) ^ 4 * K ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) ^ 2 := by
    have h1 : ((v ^ 2 - u ^ 2) ^ 2 * K) ^ 2 ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hvu_pos) hK]
    linarith [show ((v ^ 2 - u ^ 2) ^ 2 * K) ^ 2 = (v ^ 2 - u ^ 2) ^ 4 * K ^ 2 by ring,
      show (2 * (u ^ 2 + v ^ 2)) ^ 2 = 4 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hw : 0 ≤ v - (33 / 19 : ℝ) * u := by linarith
  have hcone := poly_GB_cone1 hu.le hw
  dsimp at hcone
  have hv_eq : (33 / 19 : ℝ) * u + (v - (33 / 19 : ℝ) * u) = v := by ring
  rw [hv_eq] at hcone
  have hfac_vu : 7 * (v - u) ^ 4 * (u + v) ^ 8 * (3 * u + v) ^ 2 =
      7 * (v ^ 2 - u ^ 2) ^ 4 * (u + v) ^ 4 * (3 * u + v) ^ 2 := by ring
  have hstep1 :
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 * (v ^ 2 - u ^ 2) ^ 4 ≤
        8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hB_sq
      (show 0 ≤ 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 by positivity)
    linarith [show 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 *
        ((v ^ 2 - u ^ 2) ^ 4 * K ^ 2) =
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 * (v ^ 2 - u ^ 2) ^ 4 by ring,
      show 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (4 * (u ^ 2 + v ^ 2) ^ 2) =
      8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hstep2 :
      7 * (2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 * (v ^ 2 - u ^ 2) ^ 4) <
        8 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hpos_rhs :
        0 < 8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
      positivity
    have hmul7 :
        7 * (8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) <
          v ^ 2 * (8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) :=
      mul_lt_mul_of_pos_right hv7 hpos_rhs
    linarith [show v ^ 2 *
        (8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
      8 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hden_pos : 0 < 7 * (v ^ 2 - u ^ 2) ^ 4 := by positivity
  exact lt_of_mul_lt_mul_right (by linarith) hden_pos.le

private lemma R_GB1_bound_cone2 {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K)
    (hcost : 13 < u ^ 2 ∨ 7 < v ^ 2)
    (hB : (v ^ 2 - u ^ 2) ^ 2 * K ≤ 2 * (u ^ 2 + v ^ 2))
    (hcone2 : 7 * v ≤ 4 * u) :
    2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 <
      (u + v) ^ 4 * (3 * u + v) ^ 2 := by
  have hu13 : 13 < u ^ 2 := by
    rcases hcost with hu13 | hv7
    · exact hu13
    · have hsq : (7 * v) ^ 2 ≤ (4 * u) ^ 2 := by nlinarith
      linarith [show (7 * v) ^ 2 = 49 * v ^ 2 by ring,
        show (4 * u) ^ 2 = 16 * u ^ 2 by ring]
  have huv_gt : v < u := by linarith
  have huv_pos : 0 < u ^ 2 - v ^ 2 := by nlinarith
  have hB_eq : (u ^ 2 - v ^ 2) ^ 2 * K ≤ 2 * (u ^ 2 + v ^ 2) := by
    linarith [show (u ^ 2 - v ^ 2) ^ 2 * K = (v ^ 2 - u ^ 2) ^ 2 * K by ring]
  have hB_sq : (u ^ 2 - v ^ 2) ^ 4 * K ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) ^ 2 := by
    have h1 : ((u ^ 2 - v ^ 2) ^ 2 * K) ^ 2 ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos huv_pos) hK]
    linarith [show ((u ^ 2 - v ^ 2) ^ 2 * K) ^ 2 = (u ^ 2 - v ^ 2) ^ 4 * K ^ 2 by ring,
      show (2 * (u ^ 2 + v ^ 2)) ^ 2 = 4 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hw : 0 ≤ u - (7 / 4 : ℝ) * v := by linarith
  have hcone := poly_GB_cone2 hv.le hw
  dsimp at hcone
  have hu_eq : (7 / 4 : ℝ) * v + (u - (7 / 4 : ℝ) * v) = u := by ring
  rw [hu_eq] at hcone
  have hstep1 :
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 * (u ^ 2 - v ^ 2) ^ 4 ≤
        8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hB_sq
      (show 0 ≤ 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 by positivity)
    linarith [show 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 *
        ((u ^ 2 - v ^ 2) ^ 4 * K ^ 2) =
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 * (u ^ 2 - v ^ 2) ^ 4 by ring,
      show 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (4 * (u ^ 2 + v ^ 2) ^ 2) =
      8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hstep2 :
      13 * (2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 * (u ^ 2 - v ^ 2) ^ 4) <
        8 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hpos_rhs :
        0 < 8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
      positivity
    have hmul13 :
        13 * (8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) <
          u ^ 2 * (8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) :=
      mul_lt_mul_of_pos_right hu13 hpos_rhs
    linarith [show u ^ 2 *
        (8 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
      8 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hden_pos : 0 < 13 * (u ^ 2 - v ^ 2) ^ 4 := by positivity
  exact lt_of_mul_lt_mul_right (by linarith) hden_pos.le

private lemma R_GB1_bound_cone3 {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K)
    (hcost : 13 < u ^ 2 ∨ 7 < v ^ 2)
    (hD : (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) * K ≤ 4 * (u ^ 2 + v ^ 2))
    (hlo : 19 * v < 33 * u) (hhi : 4 * u < 7 * v) :
    2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 <
      (u + v) ^ 4 * (3 * u + v) ^ 2 := by
  set s : ℝ := 33 * (7 * v - 4 * u) / 155
  set t : ℝ := 4 * (33 * u - 19 * v) / 155
  have hs : 0 < s := by dsimp [s]; linarith
  have ht : 0 < t := by dsimp [t]; linarith
  have hu_st : (19 / 33 : ℝ) * s + (7 / 4 : ℝ) * t = u := by dsimp [s, t]; ring
  have hv_st : s + t = v := by dsimp [s, t]; ring
  have hQ_pos : 0 < 6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4 := by
    have hsq1 : (4 * u) ^ 2 < (7 * v) ^ 2 := by nlinarith
    have hsq2 : (19 * v) ^ 2 < (33 * u) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hu, sq_pos_of_pos hv,
      show (4 * u) ^ 2 = 16 * u ^ 2 by ring, show (7 * v) ^ 2 = 49 * v ^ 2 by ring,
      show (19 * v) ^ 2 = 361 * v ^ 2 by ring, show (33 * u) ^ 2 = 1089 * u ^ 2 by ring]
  have hD_sq :
      (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * K ^ 2 ≤ 16 * (u ^ 2 + v ^ 2) ^ 2 := by
    have h1 : ((6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) * K) ^ 2 ≤ (4 * (u ^ 2 + v ^ 2)) ^ 2 := by
      nlinarith [mul_pos hQ_pos hK]
    linarith [show ((6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) * K) ^ 2 =
        (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * K ^ 2 by ring,
      show (4 * (u ^ 2 + v ^ 2)) ^ 2 = 16 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  have hstep1 :
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 *
        (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 ≤
        32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hD_sq
      (show 0 ≤ 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 by positivity)
    linarith [show 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 *
        ((6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 * K ^ 2) =
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 *
        (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 by ring,
      show 2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (16 * (u ^ 2 + v ^ 2) ^ 2) =
      32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring]
  rcases hcost with hu13 | hv7
  · have hcone := poly_GB_cone3_u hs.le ht.le
    dsimp at hcone
    rw [hu_st, hv_st] at hcone
    have hpos_rhs :
        0 < 32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
      positivity
    have hmul13 :
        13 * (32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) <
          u ^ 2 * (32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) :=
      mul_lt_mul_of_pos_right hu13 hpos_rhs
    have hden_pos : 0 < 13 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 := by positivity
    exact lt_of_mul_lt_mul_right
      (by linarith [show u ^ 2 *
          (32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
        32 * u ^ 5 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring])
      hden_pos.le
  · have hcone := poly_GB_cone3_v hs.le ht.le
    dsimp at hcone
    rw [hu_st, hv_st] at hcone
    have hpos_rhs :
        0 < 32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
      positivity
    have hmul7 :
        7 * (32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) <
          v ^ 2 * (32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) :=
      mul_lt_mul_of_pos_right hv7 hpos_rhs
    have hden_pos : 0 < 7 * (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) ^ 2 := by positivity
    exact lt_of_mul_lt_mul_right
      (by linarith [show v ^ 2 *
          (32 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
        32 * u ^ 3 * v ^ 3 * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 by ring])
      hden_pos.le

private lemma R_GB1_neg_of_bounds {c₁ c₂ K : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hK : 0 < K)
    (hcost : 13 < c₁ ∨ 7 < c₂)
    (h2 : 0 ≤ R_GB2 c₁ c₂ K) (h3 : R_GB3 c₁ c₂ K ≤ 0) :
    R_GB1 c₁ c₂ K < 0 := by
  rw [R_GB2_def] at h2
  rw [R_GB3_def] at h3
  have hu : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have hv : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hc1 : c₁ = (Real.sqrt c₁) ^ 2 := (Real.sq_sqrt hc₁.le).symm
  have hc2 : c₂ = (Real.sqrt c₂) ^ 2 := (Real.sq_sqrt hc₂.le).symm
  set u := Real.sqrt c₁
  set v := Real.sqrt c₂
  clear_value u v
  rw [hc1, hc2] at hcost h2 h3 ⊢
  have hB : (v ^ 2 - u ^ 2) ^ 2 * K ≤ 2 * (u ^ 2 + v ^ 2) := by linarith
  have hD : (6 * u ^ 2 * v ^ 2 - u ^ 4 - v ^ 4) * K ≤ 4 * (u ^ 2 + v ^ 2) := by linarith
  have hmain :
      2 * u ^ 3 * v * (u ^ 2 + 6 * u * v + v ^ 2) ^ 2 * K ^ 2 <
        (u + v) ^ 4 * (3 * u + v) ^ 2 := by
    by_cases hcone1 : 33 * u ≤ 19 * v
    · exact R_GB1_bound_cone1 hu hv hK hcost hB hcone1
    · push Not at hcone1
      by_cases hcone2 : 7 * v ≤ 4 * u
      · exact R_GB1_bound_cone2 hu hv hK hcost hB hcone2
      · push Not at hcone2
        exact R_GB1_bound_cone3 hu hv hK hcost hD hcone1 hcone2
  rw [R_GB1_fac]
  exact mul_neg_of_neg_of_pos (by linarith) (R_GB1_second_fac_pos hu hv hK)

/-- Strict stability inclusion for Model `GB` (`duopoly_G.tex:347-353`): whenever $c_1 > 13$ or
$c_2 > 7$, the linear-cost stability region is strictly contained in the quadratic-cost stability
region. -/
theorem linGB_stable_ssubset_quadGB_stable {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcost : 13 < c₁ ∨ 7 < c₂) :
    (∀ K : ℝ, 0 < K →
      IsLocallyStableAt (linStepGB c₁ c₂ K) (linEq c₁ c₂) →
      IsLocallyStableAt (stepGB c₁ c₂ K) (quadEq c₁ c₂)) ∧
    (∃ K : ℝ, 0 < K ∧
      IsLocallyStableAt (stepGB c₁ c₂ K) (quadEq c₁ c₂) ∧
      ¬ IsLocallyStableAt (linStepGB c₁ c₂ K) (linEq c₁ c₂)) := by
  constructor
  · intro K hK hlin
    rw [isLocallyStableAt_linStepGB_iff hc₁ hc₂ hK] at hlin
    rw [isLocallyStableAt_stepGB_iff hc₁ hc₂ hK]
    exact R_GB1_neg_of_bounds hc₁ hc₂ hK hcost hlin.1.le hlin.2.le
  · by_cases hbranch : 6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2 ≤ 2 * (c₁ - c₂) ^ 2
    · have hdiff_ne : c₁ - c₂ ≠ 0 := by
        intro h0
        have heq : c₁ = c₂ := sub_eq_zero.mp h0
        subst heq
        nlinarith [sq_pos_of_pos hc₁]
      have hdiff_sq : 0 < (c₁ - c₂) ^ 2 := sq_pos_iff.mpr hdiff_ne
      set K : ℝ := 2 * (c₁ + c₂) / (c₁ - c₂) ^ 2
      have hK : 0 < K := by dsimp [K]; positivity
      have hR3 : R_GB3 c₁ c₂ K = 0 := by
        rw [R_GB3_def]; dsimp [K]; field_simp [hdiff_sq.ne']; ring
      have hR2 : 0 ≤ R_GB2 c₁ c₂ K := by
        rw [R_GB2_def]; dsimp [K]
        have hid :
            c₁ ^ 2 * (2 * (c₁ + c₂) / (c₁ - c₂) ^ 2) -
              6 * c₁ * c₂ * (2 * (c₁ + c₂) / (c₁ - c₂) ^ 2) +
              c₂ ^ 2 * (2 * (c₁ + c₂) / (c₁ - c₂) ^ 2) + 4 * c₁ + 4 * c₂ =
            2 * (2 * (c₁ - c₂) ^ 2 - (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2)) *
              (c₁ + c₂) / (c₁ - c₂) ^ 2 := by
          field_simp [hdiff_sq.ne']; ring
        rw [hid]
        have hnum : 0 ≤ 2 * (2 * (c₁ - c₂) ^ 2 - (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2)) * (c₁ + c₂) := by
          have : 0 ≤ 2 * (c₁ - c₂) ^ 2 - (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) := by linarith
          positivity
        exact div_nonneg hnum hdiff_sq.le
      refine ⟨K, hK, ?_, ?_⟩
      · rw [isLocallyStableAt_stepGB_iff hc₁ hc₂ hK]
        exact R_GB1_neg_of_bounds hc₁ hc₂ hK hcost hR2 (by linarith)
      · rw [isLocallyStableAt_linStepGB_iff hc₁ hc₂ hK]
        rintro ⟨_, hlt⟩
        linarith
    · push Not at hbranch
      have hslope_pos : 0 < 6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2 := by
        have : 0 ≤ 2 * (c₁ - c₂) ^ 2 := by positivity
        linarith
      set K : ℝ := 4 * (c₁ + c₂) / (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2)
      have hK : 0 < K := by dsimp [K]; positivity
      have hKmul : (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) * K = 4 * (c₁ + c₂) :=
        mul_div_cancel₀ _ hslope_pos.ne'
      have hR2 : R_GB2 c₁ c₂ K = 0 := by
        rw [R_GB2_def]
        linarith [show c₁ ^ 2 * K - 6 * c₁ * c₂ * K + c₂ ^ 2 * K + 4 * c₁ + 4 * c₂ =
          4 * (c₁ + c₂) - (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) * K by ring]
      have hR3 : R_GB3 c₁ c₂ K ≤ 0 := by
        rw [R_GB3_def]
        have hmul_le :
            (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) * R_GB3 c₁ c₂ K ≤ 0 := by
          rw [R_GB3_def]
          have hid :
              (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) *
                (c₁ ^ 2 * K - 2 * c₁ * c₂ * K + c₂ ^ 2 * K - 2 * c₁ - 2 * c₂) =
              (c₁ - c₂) ^ 2 * ((6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) * K) -
                2 * (c₁ + c₂) * (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) := by ring
          rw [hid, hKmul]
          have hfac :
              (c₁ - c₂) ^ 2 * (4 * (c₁ + c₂)) -
                2 * (c₁ + c₂) * (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2) =
              -(2 * (c₁ + c₂) * (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2 - 2 * (c₁ - c₂) ^ 2)) := by ring
          rw [hfac]
          have hnonneg :
              0 ≤ 2 * (c₁ + c₂) * (6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2 - 2 * (c₁ - c₂) ^ 2) := by
            have : 0 ≤ 6 * c₁ * c₂ - c₁ ^ 2 - c₂ ^ 2 - 2 * (c₁ - c₂) ^ 2 := by linarith
            positivity
          linarith
        exact nonpos_of_mul_nonpos_right hmul_le hslope_pos
      refine ⟨K, hK, ?_, ?_⟩
      · rw [isLocallyStableAt_stepGB_iff hc₁ hc₂ hK]
        exact R_GB1_neg_of_bounds hc₁ hc₂ hK hcost (by linarith) hR3
      · rw [isLocallyStableAt_linStepGB_iff hc₁ hc₂ hK]
        rintro ⟨hgt, _⟩
        linarith

end

end Papers.arxiv_2203_09972
