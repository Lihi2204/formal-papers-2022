module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v2),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.RegularQuadrature
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regular Quadrature Convergence Orders and min-vs-max Analysis

This module formalizes the asymptotic convergence bounds and $\min$-vs-$\max$ analysis at the end
of Section 4.3 (, lines 575–584) of `arXiv:2204.03940v2` under standard
Lean axioms:

1. **Asymptotic regular quadrature convergence orders**: sharp repaired $\max$ convergence bounds
   `regQuadErrorBound_le_max_H` in domain sizes $H_1, H_2$ and `regQuadErrorBound_le_max_nu` in
   directional node counts $\nu_1, \nu_2$.
2. **Smooth polynomial counterexamples to displayed $\min$ bounds**: `regQuad_min_H_counterexample`,
   `regQuad_min_nu_counterexample`, and `clampedLinear_actual_quadError_gt_min_nu` showing that for
   $f(t_1, t_2) = t_1^2$, both `regQuadErrorBound` and the actual regular quadrature error violate
   the displayed $\min$ expressions when directional orders or node counts differ.

## Main declarations

* `Papers.arxiv_2204_03940.regQuadErrorBound_le_max_H`,
  `Papers.arxiv_2204_03940.regQuadErrorBound_le_max_nu`,
  `Papers.arxiv_2204_03940.regQuad_min_H_counterexample`,
  `Papers.arxiv_2204_03940.regQuad_min_nu_counterexample`,
  `Papers.arxiv_2204_03940.clampedLinear_actual_quadError_gt_min_nu`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v2`):
* Section 4.3 (, lines 575–584): asymptotic convergence orders for
  `regQuadErrorBound`.

## Formalization notes

* Section 4.3, lines 576–582 (`arXiv:2204.03940v2`): for $0 < H_{1,\mathbf{j}} < 1$ and
  $\nu_1, \nu_2 \ge 2$, a sum of two directional error contributions is controlled by the larger
  (slower-decaying) power, i.e., $\max\{H_{1,\mathbf{j}}^{p_1+r_1+3},
  H_{1,\mathbf{j}}^{p_2+r_2+3}\}$ (`regQuadErrorBound_le_max_H`) and
  $\max\{(\nu_1 - 1)^{-p_1-r_1-1}, (\nu_2 - 1)^{-p_2-r_2-1}\}$ (`regQuadErrorBound_le_max_nu`),
  corresponding to exponent $\min\{p_1 + r_1, p_2 + r_2\} + 3$ (resp. $+ 1$). Writing $\min$
  outside the powers selects the smaller (faster-decaying) quantity and is refuted on the smooth
  polynomial $f(t_1, t_2) = t_1^2$ (`regQuad_min_H_counterexample`,
  `regQuad_min_nu_counterexample`, `clampedLinear_actual_quadError_gt_min_nu`). See
  `Papers/arxiv_2204_03940/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace MeasureTheory Metric Set WithLp
open scoped ContDiff Kronecker Matrix RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

noncomputable section

/-- **Repaired asymptotic convergence order of `regQuadErrorBound` in domain sizes $H_1, H_2$**:
for $0 < c_{\mathrm{ar}} \le 1$, $c_{\mathrm{ar}} H_2 \le H_1$, $0 \le H_1, H_2 \le 1$,
$\nu_1, \nu_2 \ge 2$, and $R_j \subseteq R_0$ ($R_0$ compact, $f$ of class $C^{p_1+r_1+p_2+r_2+2}$),
writing $r_i = \mathrm{evenParityBonus}(p_i)$, the error bound satisfies
`regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f R_j ≤ C₁ * max (H₁ ^ (p₁+r₁+3)) (H₁ ^ (p₂+r₂+3))`,
equivalently `O(H₁ ^ (min (p₁ + r₁) (p₂ + r₂) + 3))`. -/
theorem regQuadErrorBound_le_max_H (d₁ d₂ p₁ p₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    {c_ar H₁ H₂ : ℝ} (hc_ar : 0 < c_ar) (hc_ar_le : c_ar ≤ 1) (har : c_ar * H₂ ≤ H₁)
    (hH₁ : 0 ≤ H₁) (hH₁_le : H₁ ≤ 1) (hH₂ : 0 ≤ H₂) (hH₂_le : H₂ ≤ 1)
    {f : ℝ² → ℝ} {R_j R₀ : Set ℝ²} (hR₀ : IsCompact R₀) (hsub : R_j ⊆ R₀)
    (hf : ContDiff ℝ ((p₁ + evenParityBonus p₁ + (p₂ + evenParityBonus p₂) + 2 : ℕ) : ℕ∞) f) :
    let r₁ := evenParityBonus p₁
    let r₂ := evenParityBonus p₂
    let C₁ := ((supNormOn (mixedPartial (p₁ + r₁ + 1) 0 f) R₀ +
          supNormOn (mixedPartial 0 (p₂ + r₂ + 1) f) R₀ +
          supNormOn (mixedPartial (p₁ + r₁ + 1) (p₂ + r₂ + 1) f) R₀) /
        (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) * c_ar⁻¹ ^ (p₂ + r₂ + 2)
    regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f R_j ≤
      C₁ * max (H₁ ^ (p₁ + r₁ + 3)) (H₁ ^ (p₂ + r₂ + 3)) := by
  intro r₁ r₂ C₁
  let e₁ := p₁ + r₁ + 1
  let e₂ := p₂ + r₂ + 1
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁
    linarith
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂
    linarith
  have hc_inv_ge1 : 1 ≤ c_ar⁻¹ := (one_le_inv₀ hc_ar).mpr hc_ar_le
  have hc_pow_mono : ∀ {a b : ℕ}, a ≤ b → c_ar⁻¹ ^ a ≤ c_ar⁻¹ ^ b := fun hab ↦
    pow_le_pow_right₀ hc_inv_ge1 hab
  have hH₂_le_div : H₂ ≤ c_ar⁻¹ * H₁ := by
    rw [inv_mul_eq_div]; exact (le_div_iff₀ hc_ar).mpr (by linarith)
  have hpow₁ : (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ ≤ H₁ ^ e₁ :=
    pow_le_pow_left₀ (div_nonneg hH₁ (by linarith)) (div_le_self hH₁ hν₁_ge1) _
  have hpow₂ : (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂ ≤ H₂ ^ e₂ :=
    pow_le_pow_left₀ (div_nonneg hH₂ (by linarith)) (div_le_self hH₂ hν₂_ge1) _
  have hpow₂_le1 : (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂ ≤ 1 :=
    pow_le_one₀ (div_nonneg hH₂ (by linarith)) ((div_le_self hH₂ hν₂_ge1).trans hH₂_le)
  have hH_max_bound : ∀ {k : ℕ}, min e₁ e₂ ≤ k →
      H₁ ^ (k + 2) ≤ max (H₁ ^ (p₁ + r₁ + 3)) (H₁ ^ (p₂ + r₂ + 3)) := fun hk ↦ by
    rcases le_total e₁ e₂ with hle | hle
    · exact (pow_le_pow_of_le_one hH₁ hH₁_le (by omega)).trans (le_max_left _ _)
    · exact (pow_le_pow_of_le_one hH₁ hH₁_le (by omega)).trans (le_max_right _ _)
  let M := max (H₁ ^ (p₁ + r₁ + 3)) (H₁ ^ (p₂ + r₂ + 3))
  have h1 : H₁ * H₂ * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ ≤ c_ar⁻¹ ^ (p₂ + r₂ + 2) * M := by
    have hH₂_bound : H₁ * H₂ ≤ c_ar⁻¹ * H₁ ^ 2 := by
      calc H₁ * H₂ ≤ H₁ * (c_ar⁻¹ * H₁) := mul_le_mul_of_nonneg_left hH₂_le_div hH₁
        _ = c_ar⁻¹ * H₁ ^ 2 := by ring
    calc H₁ * H₂ * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁
        ≤ (c_ar⁻¹ * H₁ ^ 2) * H₁ ^ e₁ :=
          mul_le_mul hH₂_bound hpow₁ (pow_nonneg (div_nonneg hH₁ (by linarith)) _) (by positivity)
      _ = c_ar⁻¹ ^ 1 * H₁ ^ (e₁ + 2) := by rw [pow_one, pow_add]; ring
      _ ≤ c_ar⁻¹ ^ (p₂ + r₂ + 2) * M :=
          mul_le_mul (hc_pow_mono (by omega)) (hH_max_bound (min_le_left _ _))
            (by positivity) (by positivity)
  have h2 : H₁ * H₂ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂ ≤ c_ar⁻¹ ^ (p₂ + r₂ + 2) * M := by
    have hH₂_pow : H₂ ^ (e₂ + 1) ≤ (c_ar⁻¹ * H₁) ^ (e₂ + 1) :=
      pow_le_pow_left₀ hH₂ hH₂_le_div _
    calc H₁ * H₂ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂
        ≤ H₁ * H₂ * H₂ ^ e₂ :=
          mul_le_mul_of_nonneg_left hpow₂ (mul_nonneg hH₁ hH₂)
      _ = H₁ * H₂ ^ (e₂ + 1) := by rw [pow_succ]; ring
      _ ≤ H₁ * (c_ar⁻¹ * H₁) ^ (e₂ + 1) := mul_le_mul_of_nonneg_left hH₂_pow hH₁
      _ = c_ar⁻¹ ^ (p₂ + r₂ + 2) * H₁ ^ (e₂ + 2) := by
          rw [mul_pow, pow_succ H₁ (e₂ + 1)]; ring
      _ ≤ c_ar⁻¹ ^ (p₂ + r₂ + 2) * M :=
          mul_le_mul_of_nonneg_left (hH_max_bound (min_le_right _ _)) (by positivity)
  have h12 : H₁ * H₂ * ((H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂) ≤
      c_ar⁻¹ ^ (p₂ + r₂ + 2) * M :=
    (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg (div_nonneg hH₁ (by linarith)) _) hpow₂_le1)
      (mul_nonneg hH₁ hH₂)).trans h1
  have hc1 : ContinuousOn (mixedPartial e₁ 0 f) R₀ :=
    (contDiff_mixedPartial hf (by omega)).continuous.continuousOn
  have hc2 : ContinuousOn (mixedPartial 0 e₂ f) R₀ :=
    (contDiff_mixedPartial hf (by omega)).continuous.continuousOn
  have hc12 : ContinuousOn (mixedPartial e₁ e₂ f) R₀ :=
    (contDiff_mixedPartial hf (by omega)).continuous.continuousOn
  have hs1 : supNormOn (mixedPartial e₁ 0 f) R_j ≤ supNormOn (mixedPartial e₁ 0 f) R₀ :=
    supNormOn_mono hR₀ hc1 hsub
  have hs2 : supNormOn (mixedPartial 0 e₂ f) R_j ≤ supNormOn (mixedPartial 0 e₂ f) R₀ :=
    supNormOn_mono hR₀ hc2 hsub
  have hs12 : supNormOn (mixedPartial e₁ e₂ f) R_j ≤ supNormOn (mixedPartial e₁ e₂ f) R₀ :=
    supNormOn_mono hR₀ hc12 hsub
  let denom := ((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by positivity
  rw [regQuadErrorBound_apply, qiErrorBoundFormula_apply]
  change (H₁ * H₂ / denom) * _ ≤ _
  rw [div_eq_mul_inv, mul_assoc]
  have hA : (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R_j *
        (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁)) ≤
      denom⁻¹ * supNormOn (mixedPartial e₁ 0 f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by
    have hmul : supNormOn (mixedPartial e₁ 0 f) R_j *
          (H₁ * H₂ * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁) ≤
        supNormOn (mixedPartial e₁ 0 f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) :=
      mul_le_mul hs1 h1 (by positivity) (supNormOn_nonneg _ R₀)
    calc (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁))
        = denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R_j *
            (H₁ * H₂ * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁)) := by ring
      _ ≤ denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = denom⁻¹ * supNormOn (mixedPartial e₁ 0 f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by ring
  have hB : (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial 0 e₂ f) R_j *
        (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) ≤
      denom⁻¹ * supNormOn (mixedPartial 0 e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by
    have hmul : supNormOn (mixedPartial 0 e₂ f) R_j *
          (H₁ * H₂ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂) ≤
        supNormOn (mixedPartial 0 e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) :=
      mul_le_mul hs2 h2 (by positivity) (supNormOn_nonneg _ R₀)
    calc (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial 0 e₂ f) R_j *
            (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂))
        = denom⁻¹ * (supNormOn (mixedPartial 0 e₂ f) R_j *
            (H₁ * H₂ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) := by ring
      _ ≤ denom⁻¹ * (supNormOn (mixedPartial 0 e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = denom⁻¹ * supNormOn (mixedPartial 0 e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by ring
  have hC : (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ e₂ f) R_j *
        (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) ≤
      denom⁻¹ * supNormOn (mixedPartial e₁ e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by
    have hmul : supNormOn (mixedPartial e₁ e₂ f) R_j *
          (H₁ * H₂ * ((H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) ≤
        supNormOn (mixedPartial e₁ e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) :=
      mul_le_mul hs12 h12 (by positivity) (supNormOn_nonneg _ R₀)
    calc (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ e₂ f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂))
        = denom⁻¹ * (supNormOn (mixedPartial e₁ e₂ f) R_j *
            (H₁ * H₂ * ((H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂))) := by ring
      _ ≤ denom⁻¹ * (supNormOn (mixedPartial e₁ e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = denom⁻¹ * supNormOn (mixedPartial e₁ e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by ring
  change (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ +
          supNormOn (mixedPartial 0 e₂ f) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂ +
          supNormOn (mixedPartial e₁ e₂ f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ *
            (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) ≤ C₁ * M
  calc (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ +
          supNormOn (mixedPartial 0 e₂ f) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂ +
          supNormOn (mixedPartial e₁ e₂ f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ *
            (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂))
      = (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ 0 f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁)) +
          (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial 0 e₂ f) R_j *
            (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) +
          (H₁ * H₂) * (denom⁻¹ * (supNormOn (mixedPartial e₁ e₂ f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ e₁ * (H₂ / ((ν₂ : ℝ) - 1)) ^ e₂)) := by ring
    _ ≤ denom⁻¹ * supNormOn (mixedPartial e₁ 0 f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) +
          denom⁻¹ * supNormOn (mixedPartial 0 e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) +
          denom⁻¹ * supNormOn (mixedPartial e₁ e₂ f) R₀ * (c_ar⁻¹ ^ (p₂ + r₂ + 2) * M) := by
        linarith [hA, hB, hC]
    _ = C₁ * M := by
        simp only [C₁, div_eq_mul_inv, e₁, e₂, denom]; ring

/-- **Repaired asymptotic convergence order of `regQuadErrorBound` in $\nu_1, \nu_2$**:
for $\nu_1, \nu_2 \ge 2$ and $0 \le H_1, H_2$, writing $r_i = \mathrm{evenParityBonus}(p_i)$,
`regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f R_j ≤`
`C̃₁ * max (((ν₁ : ℝ) - 1)⁻¹ ^ (p₁ + r₁ + 1)) (((ν₂ : ℝ) - 1)⁻¹ ^ (p₂ + r₂ + 1))`. -/
theorem regQuadErrorBound_le_max_nu (d₁ d₂ p₁ p₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (f : ℝ² → ℝ) (R_j : Set ℝ²) :
    let r₁ := evenParityBonus p₁
    let r₂ := evenParityBonus p₂
    let Ctilde := ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
      (supNormOn (mixedPartial (p₁ + r₁ + 1) 0 f) R_j * H₁ ^ (p₁ + r₁ + 1) +
        supNormOn (mixedPartial 0 (p₂ + r₂ + 1) f) R_j * H₂ ^ (p₂ + r₂ + 1) +
        supNormOn (mixedPartial (p₁ + r₁ + 1) (p₂ + r₂ + 1) f) R_j *
          H₁ ^ (p₁ + r₁ + 1) * H₂ ^ (p₂ + r₂ + 1))
    regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f R_j ≤
      Ctilde * max ((((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + r₁ + 1)) ((((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + r₂ + 1)) := by
  intro r₁ r₂ Ctilde
  let e₁ := p₁ + r₁ + 1
  let e₂ := p₂ + r₂ + 1
  let d₁inv := ((ν₁ : ℝ) - 1)⁻¹
  let d₂inv := ((ν₂ : ℝ) - 1)⁻¹
  let M := max (d₁inv ^ e₁) (d₂inv ^ e₂)
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁
    linarith
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂
    linarith
  have h2_le1 : d₂inv ^ e₂ ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hν₂_ge1)
  have h12 : d₁inv ^ e₁ * d₂inv ^ e₂ ≤ M :=
    (mul_le_of_le_one_right (by positivity) h2_le1).trans (le_max_left _ _)
  rw [regQuadErrorBound_apply, qiErrorBoundFormula_apply]
  change ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
    (supNormOn (mixedPartial e₁ 0 f) R_j * (H₁ * d₁inv) ^ e₁ +
      supNormOn (mixedPartial 0 e₂ f) R_j * (H₂ * d₂inv) ^ e₂ +
      supNormOn (mixedPartial e₁ e₂ f) R_j * (H₁ * d₁inv) ^ e₁ * (H₂ * d₂inv) ^ e₂) ≤
    Ctilde * M
  have hpref_nn : 0 ≤ (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) := by positivity
  change _ ≤ ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
    (supNormOn (mixedPartial e₁ 0 f) R_j * H₁ ^ e₁ +
      supNormOn (mixedPartial 0 e₂ f) R_j * H₂ ^ e₂ +
      supNormOn (mixedPartial e₁ e₂ f) R_j * H₁ ^ e₁ * H₂ ^ e₂) * M
  rw [mul_assoc ((H₁ * H₂) / _) _ M]
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  simp_rw [mul_pow]
  have hA : supNormOn (mixedPartial e₁ 0 f) R_j * (H₁ ^ e₁ * d₁inv ^ e₁) ≤
      (supNormOn (mixedPartial e₁ 0 f) R_j * H₁ ^ e₁) * M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg (supNormOn_nonneg _ R_j) (pow_nonneg hH₁ _))
  have hB : supNormOn (mixedPartial 0 e₂ f) R_j * (H₂ ^ e₂ * d₂inv ^ e₂) ≤
      (supNormOn (mixedPartial 0 e₂ f) R_j * H₂ ^ e₂) * M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _)
      (mul_nonneg (supNormOn_nonneg _ R_j) (pow_nonneg hH₂ _))
  have hC : supNormOn (mixedPartial e₁ e₂ f) R_j * (H₁ ^ e₁ * d₁inv ^ e₁) * (H₂ ^ e₂ * d₂inv ^ e₂) ≤
      (supNormOn (mixedPartial e₁ e₂ f) R_j * H₁ ^ e₁ * H₂ ^ e₂) * M := by
    have heq : supNormOn (mixedPartial e₁ e₂ f) R_j * (H₁ ^ e₁ * d₁inv ^ e₁) *
          (H₂ ^ e₂ * d₂inv ^ e₂) =
        (supNormOn (mixedPartial e₁ e₂ f) R_j * H₁ ^ e₁ * H₂ ^ e₂) * (d₁inv ^ e₁ * d₂inv ^ e₂) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h12
      (mul_nonneg (mul_nonneg (supNormOn_nonneg _ R_j) (pow_nonneg hH₁ _)) (pow_nonneg hH₂ _))
  linarith [hA, hB, hC]

private lemma mixedPartial_sq_coord0_val (t : ℝ²) :
    mixedPartial 2 0 (fun p : ℝ² ↦ (p 0) ^ 2) t = 2 := by
  let f0 : ℝ² → ℝ := fun p ↦ (p 0) ^ 2
  let e0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he0_eq : ∀ p : ℝ², e0 p = p 0 := fun _ ↦ rfl
  have hd1 : ∀ p : ℝ², HasFDerivAt f0 ((2 * p 0) • e0) p := fun p ↦ by
    have hpow := (e0.hasFDerivAt (x := p)).pow 2
    refine hpow.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, he0_eq]
    ring
  have h1 : mixedPartial 1 0 f0 = fun p : ℝ² ↦ 2 * p 0 := by
    ext p
    rw [mixedPartial_succ_left, funext (mixedPartial_zero_zero f0), (hd1 p).fderiv]
    simp [he0_eq]
  rw [mixedPartial_succ_left, h1]
  have hd2 : HasFDerivAt (fun p : ℝ² ↦ 2 * p 0) ((2 : ℝ) • e0) t := by
    simpa [he0_eq] using (e0.hasFDerivAt (x := t)).const_mul (2 : ℝ)
  rw [hd2.fderiv]
  simp [he0_eq]

private lemma contDiff_sq_coord0 : ContDiff ℝ ⊤ (fun p : ℝ² ↦ (p 0) ^ 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2

/-- **Source erratum counterexample (`min`-vs-$\max$ in $H$)**: on the smooth polynomial
$f(t_1, t_2) = t_1^2$ with $d_1 = d_2 = 0$, $p_1 = 1$, $p_2 = 2$, $\nu_1 = \nu_2 = 2$, and square
subdomains $R_m = [0, 2^{-m}]^2$, for every $C_1 > 0$ there exists $m \ge 1$ such that
`regQuadErrorBound` strictly exceeds $C_1 \min\{H_1^{p_1 + r_1 + 3}, H_1^{p_2 + r_2 + 3}\}$. -/
theorem regQuad_min_H_counterexample (C₁ : ℝ) :
    let f : ℝ² → ℝ := fun t ↦ (t 0) ^ 2
    ∃ m : ℕ, 1 ≤ m ∧
      let h : ℝ := (2⁻¹ : ℝ) ^ m
      regQuadErrorBound 0 0 1 2 2 2 h h f (paramRect 0 0 h h) >
        C₁ * min (h ^ (1 + evenParityBonus 1 + 3)) (h ^ (2 + evenParityBonus 2 + 3)) := by
  intro f
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt C₁
  let m := max 1 (m₀ + 1)
  refine ⟨m, le_max_left _ _, ?_⟩
  let h : ℝ := (2⁻¹ : ℝ) ^ m
  have hh_pos : 0 < h := by positivity
  have hh_le1 : h ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hne : (paramRect 0 0 h h).Nonempty := by
    refine ⟨0, (mem_paramRect_iff 0 0 h h 0).mpr ⟨?_, ?_⟩⟩
    · exact ⟨by simp, by simp [hh_pos.le]⟩
    · exact ⟨by simp, by simp [hh_pos.le]⟩
  have hsn : supNormOn (mixedPartial 2 0 f) (paramRect 0 0 h h) = 2 := by
    rw [supNormOn_apply]
    have himg : (fun t ↦ |mixedPartial 2 0 f t|) '' paramRect 0 0 h h = {2} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨t, _, rfl⟩; rw [mixedPartial_sq_coord0_val]; norm_num
      · rintro rfl; rcases hne with ⟨t, ht⟩
        exact ⟨t, ht, by rw [mixedPartial_sq_coord0_val]; norm_num⟩
    rw [himg, csSup_singleton]
  have hmin : min (h ^ (1 + evenParityBonus 1 + 3)) (h ^ (2 + evenParityBonus 2 + 3)) = h ^ 6 := by
    rw [evenParityBonus_one, evenParityBonus_two]
    exact min_eq_right (pow_le_pow_of_le_one hh_pos.le hh_le1 (by decide))
  dsimp only
  rw [hmin, regQuadErrorBound_apply, evenParityBonus_one, evenParityBonus_two,
    qiErrorBoundFormula_apply]
  have hden : ((0 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
  have hnu : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hden, div_one, hnu, div_one]
  have hbound : 2 * h ^ 4 ≤
      (h * h) * (supNormOn (mixedPartial (1 + 0 + 1) 0 f) (paramRect 0 0 h h) * h ^ (1 + 0 + 1) +
        supNormOn (mixedPartial 0 (2 + 1 + 1) f) (paramRect 0 0 h h) * h ^ (2 + 1 + 1) +
        supNormOn (mixedPartial (1 + 0 + 1) (2 + 1 + 1) f) (paramRect 0 0 h h) *
          h ^ (1 + 0 + 1) * h ^ (2 + 1 + 1)) := by
    have hsn' : supNormOn (mixedPartial (1 + 0 + 1) 0 f) (paramRect 0 0 h h) = 2 := hsn
    rw [hsn']
    have := supNormOn_nonneg (mixedPartial 0 (2 + 1 + 1) f) (paramRect 0 0 h h)
    have := supNormOn_nonneg (mixedPartial (1 + 0 + 1) (2 + 1 + 1) f) (paramRect 0 0 h h)
    have hnn : 0 ≤ (h * h) *
        (supNormOn (mixedPartial 0 (2 + 1 + 1) f) (paramRect 0 0 h h) * h ^ (2 + 1 + 1) +
          supNormOn (mixedPartial (1 + 0 + 1) (2 + 1 + 1) f) (paramRect 0 0 h h) *
            h ^ (1 + 0 + 1) * h ^ (2 + 1 + 1)) := by positivity
    linarith [show (h * h) * (2 * h ^ (1 + 0 + 1)) = 2 * h ^ 4 by ring]
  have h2pow : C₁ < (2 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    have hpow_ge : ((m : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hm_gt : C₁ < (m : ℝ) := by
      have : ((m₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 (m₀ + 1)
      have : (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
      linarith
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hcmp : C₁ * h ^ 6 < 2 * h ^ 4 := by
    have hh4_pos : 0 < h ^ 4 := pow_pos hh_pos 4
    have hdiv : h ^ 6 = h ^ 4 * (((2 : ℝ) ^ m) ^ 2)⁻¹ := by simp only [h, inv_pow]; ring
    rw [hdiv]
    calc C₁ * (h ^ 4 * (((2 : ℝ) ^ m) ^ 2)⁻¹)
        = (C₁ / ((2 : ℝ) ^ m) ^ 2) * h ^ 4 := by ring
      _ < 2 * h ^ 4 := by
          refine mul_lt_mul_of_pos_right ?_ hh4_pos
          rw [div_lt_iff₀ (by positivity)]; exact h2pow
  exact lt_of_lt_of_le hcmp hbound

/-- **Source erratum counterexample (`min`-vs-$\max$ in $\nu$, upper bound)**: on $f(t_1, t_2) =
t_1^2$ over `unitSquare` with $p_1 = 1$, $p_2 = 2$, $d_1 = d_2 = 0$, and $\nu_1 = \nu_2 = \nu$,
for every $\tilde{C}_1 > 0$ there exists $\nu \ge 2$ with `regQuadErrorBound` strictly exceeding
$\tilde{C}_1 \min\{(\nu - 1)^{-(p_1 + r_1 + 1)}, (\nu - 1)^{-(p_2 + r_2 + 1)}\}$. -/
theorem regQuad_min_nu_counterexample (Ctilde : ℝ) :
    let f : ℝ² → ℝ := fun t ↦ (t 0) ^ 2
    ∃ ν : ℕ, 2 ≤ ν ∧
      regQuadErrorBound 0 0 1 2 ν ν 1 1 f unitSquare >
        Ctilde * min ((((ν : ℝ) - 1)⁻¹) ^ (1 + evenParityBonus 1 + 1))
          ((((ν : ℝ) - 1)⁻¹) ^ (2 + evenParityBonus 2 + 1)) := by
  intro f
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt Ctilde
  let ν := max 2 (m₀ + 2)
  refine ⟨ν, le_max_left _ _, ?_⟩
  have hν_ge2 : 2 ≤ ν := le_max_left _ _
  have hν_sub : (1 : ℝ) ≤ (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge2
    linarith
  have hinv_pos : 0 < ((ν : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le1 : ((ν : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hν_sub
  have hne : unitSquare.Nonempty := ⟨0, by simp [mem_unitSquare_iff]⟩
  have hsn : supNormOn (mixedPartial 2 0 f) unitSquare = 2 := by
    rw [supNormOn_apply]
    have himg : (fun t ↦ |mixedPartial 2 0 f t|) '' unitSquare = {2} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨t, _, rfl⟩; rw [mixedPartial_sq_coord0_val]; norm_num
      · rintro rfl; rcases hne with ⟨t, ht⟩
        exact ⟨t, ht, by rw [mixedPartial_sq_coord0_val]; norm_num⟩
    rw [himg, csSup_singleton]
  have hmin : min ((((ν : ℝ) - 1)⁻¹) ^ (1 + evenParityBonus 1 + 1))
      ((((ν : ℝ) - 1)⁻¹) ^ (2 + evenParityBonus 2 + 1)) = (((ν : ℝ) - 1)⁻¹) ^ 4 := by
    rw [evenParityBonus_one, evenParityBonus_two]
    exact min_eq_right (pow_le_pow_of_le_one hinv_pos.le hinv_le1 (by decide))
  rw [hmin, regQuadErrorBound_apply, evenParityBonus_one, evenParityBonus_two,
    qiErrorBoundFormula_apply]
  have hden : ((0 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hden, one_mul, div_one, one_mul, one_div]
  have hbound : 2 * (((ν : ℝ) - 1)⁻¹) ^ 2 ≤
      supNormOn (mixedPartial (1 + 0 + 1) 0 f) unitSquare * (((ν : ℝ) - 1)⁻¹) ^ (1 + 0 + 1) +
        supNormOn (mixedPartial 0 (2 + 1 + 1) f) unitSquare * (((ν : ℝ) - 1)⁻¹) ^ (2 + 1 + 1) +
        supNormOn (mixedPartial (1 + 0 + 1) (2 + 1 + 1) f) unitSquare *
          (((ν : ℝ) - 1)⁻¹) ^ (1 + 0 + 1) * (((ν : ℝ) - 1)⁻¹) ^ (2 + 1 + 1) := by
    have hsn' : supNormOn (mixedPartial (1 + 0 + 1) 0 f) unitSquare = 2 := hsn
    rw [hsn']
    have := supNormOn_nonneg (mixedPartial 0 (2 + 1 + 1) f) unitSquare
    have := supNormOn_nonneg (mixedPartial (1 + 0 + 1) (2 + 1 + 1) f) unitSquare
    have hnn : 0 ≤ supNormOn (mixedPartial 0 (2 + 1 + 1) f) unitSquare *
          (((ν : ℝ) - 1)⁻¹) ^ (2 + 1 + 1) +
        supNormOn (mixedPartial (1 + 0 + 1) (2 + 1 + 1) f) unitSquare *
          (((ν : ℝ) - 1)⁻¹) ^ (1 + 0 + 1) * (((ν : ℝ) - 1)⁻¹) ^ (2 + 1 + 1) := by positivity
    have hp : (((ν : ℝ) - 1)⁻¹) ^ (1 + 0 + 1) = (((ν : ℝ) - 1)⁻¹) ^ 2 := rfl
    rw [hp]; linarith
  have hC_lt : Ctilde * (((ν : ℝ) - 1)⁻¹) ^ 4 < 2 * (((ν : ℝ) - 1)⁻¹) ^ 2 := by
    have hm1 : Ctilde < (ν : ℝ) - 1 := by
      have hge : m₀ + 1 ≤ ν - 1 := by omega
      have hge_r : ((m₀ + 1 : ℕ) : ℝ) ≤ (ν : ℝ) - 1 := by
        have h1 : (m₀ + 1 : ℕ) ≤ ν - 1 := hge
        have h2 : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← h2]; exact_mod_cast h1
      have : (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
      linarith [hm₀]
    have hsq : Ctilde < 2 * ((ν : ℝ) - 1) ^ 2 := by nlinarith
    have hinv2_pos : 0 < (((ν : ℝ) - 1)⁻¹) ^ 2 := pow_pos hinv_pos 2
    have hsq_inv : (((ν : ℝ) - 1)⁻¹) ^ 4 = (((ν : ℝ) - 1) ^ 2)⁻¹ * (((ν : ℝ) - 1)⁻¹) ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, ← inv_pow]
    calc Ctilde * (((ν : ℝ) - 1)⁻¹) ^ 4
        = (Ctilde / ((ν : ℝ) - 1) ^ 2) * (((ν : ℝ) - 1)⁻¹) ^ 2 := by
          rw [hsq_inv, div_eq_mul_inv, mul_assoc]
      _ < 2 * (((ν : ℝ) - 1)⁻¹) ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ hinv2_pos
          rw [div_lt_iff₀ (by positivity)]; exact hsq
  linarith [hbound, hC_lt]

private def euclidTwoEquivProdConv : ℝ² ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_euclidTwoEquivProdConv_symm :
    MeasurePreserving euclidTwoEquivProdConv.symm volume volume :=
  ((volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))).symm

private lemma integrableOn_paramRect_of_bounded_conv {F : ℝ² → ℝ} {a₁ a₂ H₁ H₂ M : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ t ∈ paramRect a₁ a₂ H₁ H₂, |F t| ≤ M) :
    IntegrableOn F (paramRect a₁ a₂ H₁ H₂) volume :=
  volume.integrableOn_of_bounded (isCompact_paramRect a₁ a₂ H₁ H₂).measure_lt_top.ne
    hF_meas.aestronglyMeasurable (M := M) <|
    (ae_restrict_mem (measurableSet_paramRect a₁ a₂ H₁ H₂)).mono fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hF_bdd t ht

private lemma measurable_coord_conv (i : Fin 2) : Measurable (fun t : ℝ² ↦ t i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable

/-- **Actual quadrature error counterexample (`min`-vs-$\max$ in $\nu_1, \nu_2$)**: on
$f(t_1, t_2) = t_1^2$ over `unitSquare` with clamped bi-linear quasi-interpolation
($p_1 = p_2 = 1$, $d_1 = d_2 = 0$), fixing $\nu_1 = 2$ and letting $\nu_2 = \nu \to \infty$ gives
actual quadrature error $= 1/6$, strictly exceeding
$\tilde{C}_1 \min\{(\nu_1 - 1)^{-2}, (\nu_2 - 1)^{-2}\}$ for large $\nu$. -/
theorem clampedLinear_actual_quadError_gt_min_nu (Ctilde : ℝ) :
    let f : ℝ² → ℝ := fun t ↦ (t 0) ^ 2
    ∃ ν : ℕ, 2 ≤ ν ∧
      |(∫ t in unitSquare, f t * (BSpline.basis (fun m ↦ (m : ℝ)) 0 0 (t 0) *
            BSpline.basis (fun m ↦ (m : ℝ)) 0 0 (t 1))) -
        ∫ t in unitSquare, clampedLinearQISpline 0 0 1 1 2 ν f t *
          (BSpline.basis (fun m ↦ (m : ℝ)) 0 0 (t 0) *
            BSpline.basis (fun m ↦ (m : ℝ)) 0 0 (t 1))| >
        Ctilde * min ((((2 : ℕ) : ℝ) - 1)⁻¹ ^ (1 + evenParityBonus 1 + 1))
          ((((ν : ℝ) - 1)⁻¹) ^ (1 + evenParityBonus 1 + 1)) := by
  intro f
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (6 * Ctilde)
  let ν := max 2 (m₀ + 2)
  refine ⟨ν, le_max_left _ _, ?_⟩
  have hν_ge2 : 2 ≤ ν := le_max_left _ _
  have hν_pos : (0 : ℝ) < (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge2
    linarith
  let k₀ : ℕ → ℝ := fun m ↦ (m : ℝ)
  have hk₀_mono : Monotone k₀ := fun _ _ h ↦ Nat.cast_le.mpr h
  let ku₁ := BSpline.clampedUniformKnot 1 1 0 1
  let ku₂ := BSpline.clampedUniformKnot (ν - 1) 1 0 1
  have hku₁_mono : Monotone ku₁ := BSpline.monotone_clampedUniformKnot 1 1 (by norm_num)
  have hku₂_mono : Monotone ku₂ := BSpline.monotone_clampedUniformKnot (ν - 1) 1 (by norm_num)
  have hB₀_eq : ∀ s ∈ Ioo (0 : ℝ) 1, BSpline.basis k₀ 0 0 s = 1 := fun s hs ↦ by
    rw [BSpline.basis_zero_apply]; simp [k₀, hs.1.le, hs.2]
  have hB₀_meas :
      Measurable (fun t : ℝ² ↦ BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)) :=
    ((BSpline.measurable_basis k₀ 0 0).comp (measurable_coord_conv 0)).mul
      ((BSpline.measurable_basis k₀ 0 0).comp (measurable_coord_conv 1))
  have hB₀_abs : ∀ t : ℝ²,
      |BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)| ≤ 1 := fun t ↦ by
    have h1 := BSpline.basis_nonneg hk₀_mono 0 0 (t 0)
    have h2 := BSpline.basis_nonneg hk₀_mono 0 0 (t 1)
    have u1 := BSpline.basis_le_one hk₀_mono 0 0 (t 0)
    have u2 := BSpline.basis_le_one hk₀_mono 0 0 (t 1)
    rw [abs_of_nonneg (mul_nonneg h1 h2)]; nlinarith
  have hrect_eq : unitSquare = paramRect 0 0 1 1 := by
    ext p; simp [mem_unitSquare_iff, mem_paramRect_iff]
  have hB₀_int : ∀ (g : ℝ² → ℝ) (g_xy : ℝ → ℝ → ℝ),
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, g (toLp 2 ![x, y]) = g_xy x y) →
      IntegrableOn (fun t : ℝ² ↦ g t * (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)))
        unitSquare volume →
      (∫ t in unitSquare, g t * (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g_xy x y := by
    intro g g_xy hg_xy hg_int
    have hpre : euclidTwoEquivProdConv.symm ⁻¹' unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_unitSquare_iff, mem_prod, mem_Icc, euclidTwoEquivProdConv]
      simp
    have hprod_int : IntegrableOn
        (fun z : ℝ × ℝ ↦ g (euclidTwoEquivProdConv.symm z) *
          (BSpline.basis k₀ 0 0 (euclidTwoEquivProdConv.symm z 0) *
            BSpline.basis k₀ 0 0 (euclidTwoEquivProdConv.symm z 1)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hpre]
      exact (measurePreserving_euclidTwoEquivProdConv_symm.integrableOn_comp_preimage
        euclidTwoEquivProdConv.symm.measurableEmbedding).mpr hg_int
    have hpair : ∀ x y : ℝ, euclidTwoEquivProdConv.symm (x, y) = toLp 2 ![x, y] := fun x y ↦ by
      ext i; fin_cases i <;> simp [euclidTwoEquivProdConv]
    have hpre_rect : euclidTwoEquivProdConv.symm ⁻¹' paramRect 0 0 1 1 =
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rw [← hrect_eq]; exact hpre
    rw [hrect_eq, ← measurePreserving_euclidTwoEquivProdConv_symm.setIntegral_preimage_emb
      euclidTwoEquivProdConv.symm.measurableEmbedding _ (paramRect 0 0 1 1), hpre_rect]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hprod_int, integral_Icc_eq_integral_Ioo]
    have hcx : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
          g (euclidTwoEquivProdConv.symm (x, y)) *
            (BSpline.basis k₀ 0 0 (euclidTwoEquivProdConv.symm (x, y) 0) *
              BSpline.basis k₀ 0 0 (euclidTwoEquivProdConv.symm (x, y) 1)) =
        ∫ x in Ioo (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, g_xy x y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [integral_Icc_eq_integral_Ioo]
      have hcy : ∫ y in Ioo (0 : ℝ) 1,
            g (euclidTwoEquivProdConv.symm (x, y)) *
              (BSpline.basis k₀ 0 0 (euclidTwoEquivProdConv.symm (x, y) 0) *
                BSpline.basis k₀ 0 0 (euclidTwoEquivProdConv.symm (x, y) 1)) =
          ∫ y in Ioo (0 : ℝ) 1, g_xy x y := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        rw [hpair x y]
        change g (toLp 2 ![x, y]) * (BSpline.basis k₀ 0 0 x * BSpline.basis k₀ 0 0 y) = g_xy x y
        rw [hB₀_eq x hx, hB₀_eq y hy, hg_xy x hx y hy, mul_one, mul_one]
      rw [hcy, ← integral_Icc_eq_integral_Ioo,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [hcx, ← integral_Icc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hf_int : IntegrableOn
      (fun t : ℝ² ↦ f t * (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)))
      unitSquare volume := by
    rw [hrect_eq]
    refine integrableOn_paramRect_of_bounded_conv
      (contDiff_sq_coord0.continuous.measurable.mul hB₀_meas) (M := 1) fun t ht ↦ ?_
    rw [mem_paramRect_iff] at ht
    have h0 : |f t| ≤ 1 := by
      have ht0 : |t 0| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
      change |(t 0) ^ 2| ≤ 1
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht0
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hB₀_abs t)).trans h0
  have hI1 : (∫ t in unitSquare, f t * (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))) =
      1 / 3 := by
    rw [hB₀_int f (fun x _ ↦ x ^ 2) (fun x _ y _ ↦ by simp [f]) hf_int]
    have hinner : (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..1, x ^ 2) = ∫ x in (0 : ℝ)..1, x ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ by simp
    rw [hinner, integral_pow]; norm_num
  have hspline_eval : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      clampedLinearQISpline 0 0 1 1 2 ν f (toLp 2 ![x, y]) = x := by
    intro x hx y hy
    have hsum2 : ∑ i₂ : Fin ν, BSpline.clampedBasis ku₂ 1 (ν - 1) i₂.val y = 1 := by
      have h1 := BSpline.sum_clampedBasis_clampedUniformKnot_eq_one (n := ν - 1) (p := 1)
        (by omega) (by norm_num : (0 : ℝ) < 1) ⟨hy.1.le, hy.2.le⟩
      change ∑ i₂ : Fin ν, BSpline.clampedBasis ku₂ 1 (ν - 1) i₂.val y = 1
      rcases ν with _ | m
      · omega
      · exact h1
    have hk0 : uniformBreakpoint 0 1 2 0 = 0 := by simp [uniformBreakpoint_apply]
    have hk1 : uniformBreakpoint 0 1 2 1 = 1 := by
      simp [uniformBreakpoint_apply]; norm_num
    have hmars : ∑ i₁ : Fin 2, (uniformBreakpoint 0 1 2 i₁ - x) *
        BSpline.clampedBasis ku₁ 1 1 i₁.val x = 0 := by
      have hk_lt : ku₁ 1 < ku₁ (1 + 1) := by
        simp only [ku₁]
        rw [BSpline.clampedUniformKnot_of_le 1 1 0 1 le_rfl,
          BSpline.clampedUniformKnot_of_ge (n := 1) (p := 1) le_rfl 0 1 le_rfl]
        norm_num
      have hx_k : x ∈ Icc (ku₁ 1) (ku₁ (1 + 1)) := by
        simp only [ku₁]
        rw [BSpline.clampedUniformKnot_of_le 1 1 0 1 le_rfl,
          BSpline.clampedUniformKnot_of_ge (n := 1) (p := 1) le_rfl 0 1 le_rfl]
        exact ⟨hx.1.le, hx.2.le⟩
      have hm := BSpline.sum_marsdenPoly_mul_clampedBasis hku₁_mono (p := 1) (n := 1) le_rfl hk_lt
        (fun r hr ↦ by
          have hr1 : r = 1 := by rw [Finset.mem_Icc] at hr; omega
          subst hr1; rfl) hx_k x
      rw [← Fin.sum_univ_eq_sum_range] at hm
      simp only [sub_self, pow_one, BSpline.marsdenPoly_eval, Finset.Icc_self,
        Finset.prod_singleton] at hm
      have hcongr : ∑ i₁ : Fin 2, (uniformBreakpoint 0 1 2 i₁ - x) *
            BSpline.clampedBasis ku₁ 1 1 i₁.val x =
          ∑ i₁ : Fin 2, (ku₁ (i₁.val + 1) - x) * BSpline.clampedBasis ku₁ 1 1 i₁.val x :=
        Finset.sum_congr rfl fun i₁ _ ↦ by
          have hc := clampedUniformKnot_one_succ (by decide : 2 ≤ 2) 0 1 i₁
          rw [show (2 - 1 : ℕ) = 1 from rfl, zero_add] at hc
          exact congrArg (fun z ↦ (z - x) * BSpline.clampedBasis ku₁ 1 1 i₁.val x) hc.symm
      rw [hcongr]; exact hm
    have hpart1 : ∑ i₁ : Fin 2, BSpline.clampedBasis ku₁ 1 1 i₁.val x = 1 :=
      BSpline.sum_clampedBasis_clampedUniformKnot_eq_one (n := 1) (p := 1) le_rfl
        (by norm_num : (0 : ℝ) < 1) ⟨hx.1.le, hx.2.le⟩
    have hlin_id : ∑ i₁ : Fin 2, uniformBreakpoint 0 1 2 i₁ *
        BSpline.clampedBasis ku₁ 1 1 i₁.val x = x := by
      have hm' : ∑ i₁ : Fin 2, (uniformBreakpoint 0 1 2 i₁ * BSpline.clampedBasis ku₁ 1 1 i₁.val x -
          x * BSpline.clampedBasis ku₁ 1 1 i₁.val x) = 0 := by
        simpa [sub_mul] using hmars
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hpart1, mul_one] at hm'
      linarith
    rw [clampedLinearQISpline_apply, qiSpline_eq_iterated_univQISpline]
    simp only [univQISpline_apply, Matrix.transpose_one, Matrix.transpose_zero, zero_mul,
      sub_zero, Matrix.one_mulVec]
    have hinner : ∀ i₁ : Fin 2,
        ∑ i₂ : Fin ν, f (toLp 2 ![uniformBreakpoint 0 1 2 i₁, uniformBreakpoint 0 1 ν i₂]) *
            BSpline.clampedBasis ku₂ 1 (ν - 1) i₂.val y =
          (uniformBreakpoint 0 1 2 i₁) ^ 2 := fun i₁ ↦ by
      have hf_eq : ∀ i₂ : Fin ν,
          f (toLp 2 ![uniformBreakpoint 0 1 2 i₁, uniformBreakpoint 0 1 ν i₂]) =
            (uniformBreakpoint 0 1 2 i₁) ^ 2 := fun _ ↦ rfl
      simp_rw [hf_eq]
      rw [← Finset.mul_sum]
      change uniformBreakpoint 0 1 2 i₁ ^ 2 *
        (∑ i₂ : Fin ν, BSpline.clampedBasis ku₂ 1 (ν - 1) i₂.val y) = _
      rw [hsum2, mul_one]
    have hstep1 : ∑ i₁ : Fin 2,
          (∑ i₂ : Fin ν, f (toLp 2 ![uniformBreakpoint 0 1 2 i₁, uniformBreakpoint 0 1 ν i₂]) *
            BSpline.clampedBasis ku₂ 1 (ν - 1) i₂.val y) *
            BSpline.clampedBasis ku₁ 1 1 i₁.val x =
        ∑ i₁ : Fin 2, (uniformBreakpoint 0 1 2 i₁) ^ 2 * BSpline.clampedBasis ku₁ 1 1 i₁.val x := by
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [hinner i₁]
    have hco0 : (toLp 2 ![x, y] : ℝ²) 0 = x := rfl
    have hco1 : (toLp 2 ![x, y] : ℝ²) 1 = y := rfl
    have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    change ∑ i₁ : Fin 2,
        (∑ i₂ : Fin ν, f (toLp 2 ![uniformBreakpoint 0 1 2 i₁, uniformBreakpoint 0 1 ν i₂]) *
          BSpline.clampedBasis (BSpline.clampedUniformKnot (ν - 1) 1 0 (0 + 1)) 1 (ν - 1) i₂.val
            ((toLp 2 ![x, y] : ℝ²) 1)) *
        BSpline.clampedBasis (BSpline.clampedUniformKnot (2 - 1) 1 0 (0 + 1)) 1 (2 - 1) i₁.val
          ((toLp 2 ![x, y] : ℝ²) 0) = x
    rw [hco0, hco1, h01, h21]
    change ∑ i₁ : Fin 2,
        (∑ i₂ : Fin ν, f (toLp 2 ![uniformBreakpoint 0 1 2 i₁, uniformBreakpoint 0 1 ν i₂]) *
          BSpline.clampedBasis ku₂ 1 (ν - 1) i₂.val y) *
        BSpline.clampedBasis ku₁ 1 1 i₁.val x = x
    rw [hstep1, Fin.sum_univ_two, hk0, hk1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, one_pow,
      one_mul, zero_add]
    rw [Fin.sum_univ_two, hk0, hk1, zero_mul, zero_add, one_mul] at hlin_id
    exact hlin_id
  have hσ_int : IntegrableOn
      (fun t : ℝ² ↦ clampedLinearQISpline 0 0 1 1 2 ν f t *
        (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)))
      unitSquare volume := by
    rw [hrect_eq]
    let c_fn : Fin ν × Fin 2 → ℝ := fun idx ↦
      qiCoeffVec (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (1 : Matrix (Fin ν) (Fin ν) ℝ) 0 0
        (fun p : Fin ν × Fin 2 ↦
          f (toLp 2 ![uniformBreakpoint 0 1 2 p.2, uniformBreakpoint 0 1 ν p.1])) idx
    have hterm_int : ∀ idx ∈ (Finset.univ : Finset (Fin ν × Fin 2)), IntegrableOn
        (fun t : ℝ² ↦ c_fn idx *
          (BSpline.clampedBasis ku₁ 1 1 idx.2.val (t 0) *
            BSpline.clampedBasis ku₂ 1 (ν - 1) idx.1.val (t 1)) *
          (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)))
        (paramRect 0 0 1 1) volume := by
      intro idx _
      have hm1 := (BSpline.measurable_clampedBasis ku₁ 1 1 idx.2.val).comp (measurable_coord_conv 0)
      have hm2 := (BSpline.measurable_clampedBasis ku₂ 1 (ν - 1) idx.1.val).comp
        (measurable_coord_conv 1)
      refine integrableOn_paramRect_of_bounded_conv
        ((measurable_const.mul (hm1.mul hm2)).mul hB₀_meas) (M := |c_fn idx|) fun t _ ↦ ?_
      have hc1_nn := BSpline.clampedBasis_nonneg hku₁_mono 1 1 idx.2.val (t 0)
      have hc2_nn := BSpline.clampedBasis_nonneg hku₂_mono 1 (ν - 1) idx.1.val (t 1)
      have hc1_le := BSpline.clampedBasis_le_one hku₁_mono 1 1 idx.2.val (t 0)
      have hc2_le := BSpline.clampedBasis_le_one hku₂_mono 1 (ν - 1) idx.1.val (t 1)
      have hprod_le : |BSpline.clampedBasis ku₁ 1 1 idx.2.val (t 0) *
          BSpline.clampedBasis ku₂ 1 (ν - 1) idx.1.val (t 1)| *
          |BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hc1_nn hc2_nn)]
        have h12 : BSpline.clampedBasis ku₁ 1 1 idx.2.val (t 0) *
            BSpline.clampedBasis ku₂ 1 (ν - 1) idx.1.val (t 1) ≤ 1 := by nlinarith
        have hb := hB₀_abs t
        nlinarith [abs_nonneg (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))]
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) hprod_le
    have hsum : IntegrableOn
        (fun t : ℝ² ↦ ∑ idx : Fin ν × Fin 2, c_fn idx *
          (BSpline.clampedBasis ku₁ 1 1 idx.2.val (t 0) *
            BSpline.clampedBasis ku₂ 1 (ν - 1) idx.1.val (t 1)) *
          (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)))
        (paramRect 0 0 1 1) volume := by
      classical
      have hind : ∀ s : Finset (Fin ν × Fin 2), IntegrableOn
          (fun t : ℝ² ↦ ∑ idx ∈ s, c_fn idx *
            (BSpline.clampedBasis ku₁ 1 1 idx.2.val (t 0) *
              BSpline.clampedBasis ku₂ 1 (ν - 1) idx.1.val (t 1)) *
            (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)))
          (paramRect 0 0 1 1) volume := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm_int a (Finset.mem_univ a)).add ih
      exact hind Finset.univ
    have hfun : (fun t : ℝ² ↦ ∑ idx : Fin ν × Fin 2, c_fn idx *
          (BSpline.clampedBasis ku₁ 1 1 idx.2.val (t 0) *
            BSpline.clampedBasis ku₂ 1 (ν - 1) idx.1.val (t 1)) *
          (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))) =
        fun t : ℝ² ↦ clampedLinearQISpline 0 0 1 1 2 ν f t *
          (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1)) := by
      ext t
      simp only [clampedLinearQISpline_apply, qiSpline_apply, Finset.sum_mul, c_fn, ku₁, ku₂,
        zero_add]
    rwa [← hfun]
  have hI2 : (∫ t in unitSquare, clampedLinearQISpline 0 0 1 1 2 ν f t *
        (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))) = 1 / 2 := by
    rw [hB₀_int _ (fun x _ ↦ x) hspline_eval hσ_int]
    have hint_x : (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..1, x) = ∫ x in (0 : ℝ)..1, x ^ 1 := by
      refine intervalIntegral.integral_congr fun x _ ↦ by simp
    rw [hint_x, integral_pow]; norm_num
  have hmin : min ((((2 : ℕ) : ℝ) - 1)⁻¹ ^ (1 + evenParityBonus 1 + 1))
      ((((ν : ℝ) - 1)⁻¹) ^ (1 + evenParityBonus 1 + 1)) = (((ν : ℝ) - 1)⁻¹) ^ 2 := by
    rw [evenParityBonus_one]
    have h1 : (((2 : ℕ) : ℝ) - 1)⁻¹ = 1 := by norm_num
    rw [h1, one_pow]
    have hν1 : (1 : ℝ) ≤ (ν : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge2
      linarith
    exact min_eq_right (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hν1))
  change |(∫ t in unitSquare, f t * (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))) -
    ∫ t in unitSquare, clampedLinearQISpline 0 0 1 1 2 ν f t *
      (BSpline.basis k₀ 0 0 (t 0) * BSpline.basis k₀ 0 0 (t 1))| > _
  rw [hI1, hI2, hmin]
  have hdiff_abs : |(1 / 3 : ℝ) - 1 / 2| = 1 / 6 := by norm_num
  rw [hdiff_abs]
  have hm_gt : 6 * Ctilde < (ν : ℝ) - 1 := by
    have hge : m₀ + 1 ≤ ν - 1 := by omega
    have hge_r : ((m₀ + 1 : ℕ) : ℝ) ≤ (ν : ℝ) - 1 := by
      have h1 : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← h1]; exact_mod_cast hge
    have : (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
    linarith [hm₀]
  have hsq_gt : 6 * Ctilde < ((ν : ℝ) - 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (ν : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge2
      linarith
    nlinarith
  have hinv_pos : 0 < ((ν : ℝ) - 1)⁻¹ ^ 2 := pow_pos (inv_pos.mpr hν_pos) 2
  calc Ctilde * (((ν : ℝ) - 1)⁻¹) ^ 2
      < (((ν : ℝ) - 1) ^ 2 / 6) * (((ν : ℝ) - 1)⁻¹) ^ 2 := by
          refine mul_lt_mul_of_pos_right (by linarith) hinv_pos
    _ = 1 / 6 := by field_simp [hν_pos.ne']

end

end Papers.arxiv_2204_03940
