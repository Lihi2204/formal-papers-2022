module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v1), https://arxiv.org/abs/2208.06983v1, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06983.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Rényi and Natural Rényi Differential Cross-Entropies for Beta, Chi, Gamma, and Related Families

Closed-form expressions for the Rényi differential cross-entropy `h_α(f₁; f₂)` and Natural Rényi
differential cross-entropy `h̃_α(f₁; f₂)` (`0 < α`, `α ≠ 1`) for the first seven distribution
families in Section 3 (Tables 1 and 2) of Thierrin, Alajaji, and Linder (`arXiv:2208.06983v1`):
Beta, Chi (scaled), Chi (non-scaled), Chi-squared, Exponential, Gamma, and Half-Normal.

## Main declarations

- `beta_diffRenyiCrossEntropy`, `beta_diffNaturalRenyiCrossEntropy`: Beta family (`a₁, b₁, a₂, b₂`).
- `chi_diffRenyiCrossEntropy`, `chi_diffNaturalRenyiCrossEntropy`: scaled Chi family
  (`k₁, σ₁, k₂, σ₂`).
- `chiUnit_diffRenyiCrossEntropy`, `chiUnit_diffNaturalRenyiCrossEntropy`: non-scaled Chi family
  (`k₁, k₂`, `σ = 1`).
- `chiSquared_diffRenyiCrossEntropy`, `chiSquared_diffNaturalRenyiCrossEntropy`: Chi-squared
  family (`ν₁, ν₂`).
- `exponentialExpFamily_density_eq_exponentialPDFReal`, `exponential_diffRenyiCrossEntropy`,
  `exponential_diffNaturalRenyiCrossEntropy`, `exponential_tendsto_diffRenyiCrossEntropy_one`,
  `exponential_tendsto_diffNaturalRenyiCrossEntropy_one`: Exponential family (`r₁, r₂`) and its
  `α → 1` Shannon limits.
- `gamma_diffRenyiCrossEntropy`, `gamma_diffNaturalRenyiCrossEntropy`: Gamma family
  (`k₁, θ₁, k₂, θ₂`).
- `halfNormal_diffRenyiCrossEntropy`, `halfNormal_diffNaturalRenyiCrossEntropy`: Half-Normal
  family (`σ₁, σ₂`).

## Source correspondence

- `conference_101719.tex`, Section 3, Table 1, Table 2, and Appendix A.

## Formalization Notes

- **Beta**: Table 1 prints prefactor `1 / (α - 1)` instead of `(1 - α)⁻¹`;
  Table 2 omits the implicit convergence constraints `0 < α * (a₁ - 1) + 1`
  and `0 < α * (b₁ - 1) + 1`; Appendix A omits the reciprocal `1 / B(a, b)` in the Beta PDF.
- **Chi (scaled and non-scaled)**: Table 1 prints `1 / (α - 1)` instead of `(1 - α)⁻¹` on the
  second line of both rows; Table 2 for scaled Chi prints `-ln(2 σ₁² / α)` instead of
  `(-ln(2 α) + ln(σ₁²)) / 2`, and both rows omit `0 < α * (k₁ - 1) + 1`.
- **Chi-squared**: Table 1 prints `(2 - ν₂)/2 * ln α + (1 - α)⁻¹ * (ν₁/2 * ln α - ln Γ(ν₁/2) +
  ln Γ(ν_h/2))` with the opposite sign on the `ln α` term (`-ν_h / 2 * ln α` inside `(1 - α)⁻¹`);
  Table 2 prints `ν_α := α ν₁ + (1 - α) k` (typo `k` for `ν₂`) and `α ln Γ(ν₁/2)` inside
  `(1 - α)⁻¹` instead of `ln Γ((α(ν₁ - 2) + 2)/2) - (α(ν₁ - 2) + 2)/2 * ln α`, and omits
  `0 < α * (ν₁ - 2) + 2`.
- **Exponential**: Table 2 prints `(1 - α)⁻¹ ln(λ₁ / (α λ_α)) - ln λ₂` with the ratio inverted;
  the exact value is `(1 - α)⁻¹ ln(λ_α / (α λ₁)) - ln λ₂`.
- **Gamma**: Table 1 prints `k_h := k₁ + (α - 1) k₂` instead of `k_h := k₁ + (α - 1)(k₂ - 1)` and
  `θ_h := (θ₁ + (a - 1) θ₂) / ((α - 1) θ₁ θ₁)` instead of `θ_h := (θ₁⁻¹ + (α - 1) θ₂⁻¹)⁻¹`;
  Table 2 prints `(1 - α)⁻¹ (ln(Γ(k₁)/Γ(k_α)) - k_α ln θ_α - α² k₁ ln θ₁)` instead of
  `(1 - α)⁻¹ (ln Γ(α(k₁ - 1) + 1) - ln Γ(k_α) + k_α ln θ_α + (α(k₁ - 1) + 1) ln(θ₁ / α))` and
  omits `0 < α * (k₁ - 1) + 1`; Appendix A prints `e^{-k/θ}` instead of `e^{-x/θ}`.
- **Half-Normal**: Table 2 prints `(1 - α)⁻¹ ln(α σ₂² / (σ²)_α)` with the ratio inverted; the
  exact value uses `(1 - α)⁻¹ ln((σ²)_α / (α σ₂²))`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

noncomputable section

namespace Papers.arxiv_2208_06983

section Helpers

private lemma log_one_div_pos (a : ℝ) : Real.log (1 / a) = -Real.log a := by
  rw [one_div, Real.log_inv]

private lemma log_mul₃ {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a * b * c) = Real.log a + Real.log b + Real.log c := by
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne']

private lemma log_mul₄ {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b * c * d) = Real.log a + Real.log b + Real.log c + Real.log d := by
  rw [Real.log_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne', log_mul₃ ha hb hc]

private lemma log_mul₅ {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    Real.log (a * b * c * d * e) =
      Real.log a + Real.log b + Real.log c + Real.log d + Real.log e := by
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos ha hb) hc) hd).ne' he.ne', log_mul₄ ha hb hc hd]

private lemma diffNaturalRenyiCrossEntropy_eq_of_ne_one {α : ℝ} (hα : α ≠ 1) (f₁ f₂ : ℝ → ℝ) :
    diffNaturalRenyiCrossEntropy α f₁ f₂ =
      (1 - α)⁻¹ * (Real.log (∫ x : ℝ, (f₁ x) ^ α) -
        Real.log (∫ x : ℝ, (f₁ x) ^ α * (f₂ x) ^ (1 - α))) := by
  rw [diffNaturalRenyiCrossEntropy_def, diffRenyiDiv_of_ne_one hα,
    InformationTheory.renyiDiffEntropy_of_ne_one hα]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp [h1α, hα1]
  ring

private lemma integral_of_eq_zero_of_neg {f : ℝ → ℝ} (hf : ∀ x < 0, f x = 0) :
    ∫ x : ℝ, f x = ∫ x in Ioi (0 : ℝ), f x := by
  have hind : (Ici (0 : ℝ)).indicator f = f := funext fun x ↦ by
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, hf x (lt_of_not_ge hx)]
  conv_lhs => rw [← hind]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

private lemma betaPDFReal_of_pos_lt_one {a b x : ℝ} (hx1 : 0 < x) (hx2 : x < 1) :
    betaPDFReal a b x = (1 / ProbabilityTheory.beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx1, hx2⟩ h

private lemma betaPDFReal_of_not_mem {a b x : ℝ} (hx : ¬ (0 < x ∧ x < 1)) :
    betaPDFReal a b x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma betaPDFReal_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ betaPDFReal a b x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · simp [betaPDFReal_of_not_mem hx]

private lemma integral_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, betaPDFReal a b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ betaPDFReal_nonneg ha hb)
    (stronglyMeasurable_betaPDFReal a b).aestronglyMeasurable]
  change ENNReal.toReal (∫⁻ x : ℝ, betaPDF a b x) = 1
  rw [lintegral_betaPDF_eq_one ha hb, ENNReal.toReal_one]

private lemma integral_rpow_betaPDFReal_mul {a₁ b₁ a₂ b₂ p q : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hp : 0 < p)
    (ha' : 0 < p * (a₁ - 1) + q * (a₂ - 1) + 1)
    (hb' : 0 < p * (b₁ - 1) + q * (b₂ - 1) + 1) :
    ∫ x : ℝ, (betaPDFReal a₁ b₁ x) ^ p * (betaPDFReal a₂ b₂ x) ^ q =
      (1 / ProbabilityTheory.beta a₁ b₁) ^ p * (1 / ProbabilityTheory.beta a₂ b₂) ^ q *
        ProbabilityTheory.beta
          (p * (a₁ - 1) + q * (a₂ - 1) + 1) (p * (b₁ - 1) + q * (b₂ - 1) + 1) := by
  set a' := p * (a₁ - 1) + q * (a₂ - 1) + 1
  set b' := p * (b₁ - 1) + q * (b₂ - 1) + 1
  set c := (1 / ProbabilityTheory.beta a₁ b₁) ^ p * (1 / ProbabilityTheory.beta a₂ b₂) ^ q *
    ProbabilityTheory.beta a' b'
  have hpoint : (fun x : ℝ ↦ (betaPDFReal a₁ b₁ x) ^ p * (betaPDFReal a₂ b₂ x) ^ q) =
      fun x : ℝ ↦ c * betaPDFReal a' b' x := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · rcases hx with ⟨hx1, hx2⟩
      have h1x : 0 < 1 - x := sub_pos.mpr hx2
      have hB1 : 0 ≤ 1 / ProbabilityTheory.beta a₁ b₁ :=
        one_div_nonneg.mpr (beta_pos ha₁ hb₁).le
      have hB2 : 0 ≤ 1 / ProbabilityTheory.beta a₂ b₂ :=
        one_div_nonneg.mpr (beta_pos ha₂ hb₂).le
      rw [betaPDFReal_of_pos_lt_one hx1 hx2, betaPDFReal_of_pos_lt_one hx1 hx2,
        betaPDFReal_of_pos_lt_one hx1 hx2,
        Real.mul_rpow (mul_nonneg hB1 (Real.rpow_nonneg hx1.le _)) (Real.rpow_nonneg h1x.le _),
        Real.mul_rpow hB1 (Real.rpow_nonneg hx1.le _),
        Real.mul_rpow (mul_nonneg hB2 (Real.rpow_nonneg hx1.le _)) (Real.rpow_nonneg h1x.le _),
        Real.mul_rpow hB2 (Real.rpow_nonneg hx1.le _),
        ← Real.rpow_mul hx1.le, ← Real.rpow_mul hx1.le,
        ← Real.rpow_mul h1x.le, ← Real.rpow_mul h1x.le]
      have hxp : x ^ ((a₁ - 1) * p) * x ^ ((a₂ - 1) * q) = x ^ (a' - 1) := by
        rw [← Real.rpow_add hx1]; congr 1; dsimp only [a']; ring
      have h1xp : (1 - x) ^ ((b₁ - 1) * p) * (1 - x) ^ ((b₂ - 1) * q) = (1 - x) ^ (b' - 1) := by
        rw [← Real.rpow_add h1x]; congr 1; dsimp only [b']; ring
      have hBcancel : ProbabilityTheory.beta a' b' * (1 / ProbabilityTheory.beta a' b') = 1 :=
        mul_one_div_cancel (beta_pos ha' hb').ne'
      dsimp only [c]
      calc (1 / ProbabilityTheory.beta a₁ b₁) ^ p * x ^ ((a₁ - 1) * p) *
              (1 - x) ^ ((b₁ - 1) * p) *
              ((1 / ProbabilityTheory.beta a₂ b₂) ^ q * x ^ ((a₂ - 1) * q) *
                (1 - x) ^ ((b₂ - 1) * q))
          = (1 / ProbabilityTheory.beta a₁ b₁) ^ p * (1 / ProbabilityTheory.beta a₂ b₂) ^ q *
              (x ^ ((a₁ - 1) * p) * x ^ ((a₂ - 1) * q)) *
              ((1 - x) ^ ((b₁ - 1) * p) * (1 - x) ^ ((b₂ - 1) * q)) := by ring
        _ = (1 / ProbabilityTheory.beta a₁ b₁) ^ p * (1 / ProbabilityTheory.beta a₂ b₂) ^ q *
              (ProbabilityTheory.beta a' b' * (1 / ProbabilityTheory.beta a' b')) *
              x ^ (a' - 1) * (1 - x) ^ (b' - 1) := by rw [hxp, h1xp, hBcancel]; ring
        _ = (1 / ProbabilityTheory.beta a₁ b₁) ^ p * (1 / ProbabilityTheory.beta a₂ b₂) ^ q *
              ProbabilityTheory.beta a' b' *
              (1 / ProbabilityTheory.beta a' b' * x ^ (a' - 1) * (1 - x) ^ (b' - 1)) := by ring
    · simp [betaPDFReal_of_not_mem hx, Real.zero_rpow hp.ne']
  rw [hpoint, integral_const_mul, integral_betaPDFReal ha' hb', mul_one]

private lemma chiPDFReal_of_pos_eq {k σ x : ℝ} (hk : 0 < k) (hσ : 0 < σ) (hx : 0 < x) :
    chiPDFReal k σ x =
      ((2 : ℝ) ^ (1 - k / 2) / (σ ^ k * Real.Gamma (k / 2))) *
        x ^ (k - 1) * Real.exp (-(σ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ)) := by
  rw [chiPDFReal_of_pos hk hσ hx]
  have hdiv : (x / σ) ^ (k - 1) = x ^ (k - 1) / σ ^ (k - 1) :=
    Real.div_rpow hx.le hσ.le (k - 1)
  have hσpow : σ ^ (k - 1) * σ = σ ^ k := by
    calc σ ^ (k - 1) * σ = σ ^ (k - 1) * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = σ ^ (k - 1 + 1) := (Real.rpow_add hσ (k - 1) 1).symm
      _ = σ ^ k := by rw [sub_add_cancel]
  have hexp : -(x / σ) ^ 2 / 2 = -(σ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_neg hσ.le, Real.rpow_two]
    ring
  rw [hdiv, hexp]
  calc (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) * (x ^ (k - 1) / σ ^ (k - 1)) *
          Real.exp (-(σ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ)) / σ
      = (2 : ℝ) ^ (1 - k / 2) / (σ ^ (k - 1) * σ * Real.Gamma (k / 2)) *
          x ^ (k - 1) * Real.exp (-(σ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (1 - k / 2) / (σ ^ k * Real.Gamma (k / 2)) *
          x ^ (k - 1) * Real.exp (-(σ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ)) := by rw [hσpow]

private lemma integral_rpow_chiPDFReal_mul {k₁ σ₁ k₂ σ₂ p q : ℝ}
    (hk₁ : 0 < k₁) (hσ₁ : 0 < σ₁) (hk₂ : 0 < k₂) (hσ₂ : 0 < σ₂) (hp : 0 < p)
    (hk' : 0 < p * (k₁ - 1) + q * (k₂ - 1) + 1)
    (hS : 0 < p * σ₁ ^ (-2 : ℝ) + q * σ₂ ^ (-2 : ℝ)) :
    ∫ x : ℝ, (chiPDFReal k₁ σ₁ x) ^ p * (chiPDFReal k₂ σ₂ x) ^ q =
      ((2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2))) ^ p *
        ((2 : ℝ) ^ (1 - k₂ / 2) / (σ₂ ^ k₂ * Real.Gamma (k₂ / 2))) ^ q *
        ((p * σ₁ ^ (-2 : ℝ) + q * σ₂ ^ (-2 : ℝ)) / 2) ^
          (-(p * (k₁ - 1) + q * (k₂ - 1) + 1) / 2) *
        (1 / 2) * Real.Gamma ((p * (k₁ - 1) + q * (k₂ - 1) + 1) / 2) := by
  rw [integral_of_eq_zero_of_neg fun x hx ↦ by
    simp [chiPDFReal_of_nonpos hx.le, Real.zero_rpow hp.ne']]
  set c₁ := (2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2))
  set c₂ := (2 : ℝ) ^ (1 - k₂ / 2) / (σ₂ ^ k₂ * Real.Gamma (k₂ / 2))
  set k' := p * (k₁ - 1) + q * (k₂ - 1) + 1
  set S := p * σ₁ ^ (-2 : ℝ) + q * σ₂ ^ (-2 : ℝ)
  have hc₁ : 0 ≤ c₁ := div_nonneg (Real.rpow_nonneg zero_le_two _)
    (mul_nonneg (Real.rpow_nonneg hσ₁.le _) (Real.Gamma_pos_of_pos (half_pos hk₁)).le)
  have hc₂ : 0 ≤ c₂ := div_nonneg (Real.rpow_nonneg zero_le_two _)
    (mul_nonneg (Real.rpow_nonneg hσ₂.le _) (Real.Gamma_pos_of_pos (half_pos hk₂)).le)
  have hcongr : Set.EqOn (fun x : ℝ ↦ (chiPDFReal k₁ σ₁ x) ^ p * (chiPDFReal k₂ σ₂ x) ^ q)
      (fun x : ℝ ↦ (c₁ ^ p * c₂ ^ q) * (x ^ (k' - 1) * Real.exp (-(S / 2) * x ^ (2 : ℝ))))
      (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    dsimp only
    rw [chiPDFReal_of_pos_eq hk₁ hσ₁ hx, chiPDFReal_of_pos_eq hk₂ hσ₂ hx,
      Real.mul_rpow (mul_nonneg hc₁ (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hc₁ (Real.rpow_nonneg hx.le _),
      Real.mul_rpow (mul_nonneg hc₂ (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hc₂ (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.exp_mul, ← Real.exp_mul]
    have hxp : x ^ ((k₁ - 1) * p) * x ^ ((k₂ - 1) * q) = x ^ (k' - 1) := by
      rw [← Real.rpow_add hx]; congr 1; dsimp only [k']; ring
    have hexp : Real.exp (-(σ₁ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) * p) *
        Real.exp (-(σ₂ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) * q) =
        Real.exp (-(S / 2) * x ^ (2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [S]; ring
    calc c₁ ^ p * x ^ ((k₁ - 1) * p) * Real.exp (-(σ₁ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) * p) *
            (c₂ ^ q * x ^ ((k₂ - 1) * q) * Real.exp (-(σ₂ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) * q))
        = c₁ ^ p * c₂ ^ q * ((x ^ ((k₁ - 1) * p) * x ^ ((k₂ - 1) * q)) *
            (Real.exp (-(σ₁ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) * p) *
              Real.exp (-(σ₂ ^ (-2 : ℝ) / 2) * x ^ (2 : ℝ) * q))) := by ring
      _ = c₁ ^ p * c₂ ^ q * (x ^ (k' - 1) * Real.exp (-(S / 2) * x ^ (2 : ℝ))) := by
          rw [hxp, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k' - 1) (b := S / 2)
    zero_lt_two (by linarith) (half_pos hS)
  have hq1 : k' - 1 + 1 = k' := sub_add_cancel k' 1
  rw [hq1] at hint
  rw [hint]
  ring

private lemma integral_rpow_chiSquaredPDFReal_mul {ν₁ ν₂ p q : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hp : 0 < p)
    (hν' : 0 < p * (ν₁ - 2) + q * (ν₂ - 2) + 2) (hpq : 0 < p + q) :
    ∫ x : ℝ, (chiSquaredPDFReal ν₁ x) ^ p * (chiSquaredPDFReal ν₂ x) ^ q =
      (1 / (2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2))) ^ p *
        (1 / (2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2))) ^ q *
        ((p + q) / 2) ^ (-(p * (ν₁ - 2) + q * (ν₂ - 2) + 2) / 2) *
        Real.Gamma ((p * (ν₁ - 2) + q * (ν₂ - 2) + 2) / 2) := by
  rw [integral_of_eq_zero_of_neg fun x hx ↦ by
    simp [chiSquaredPDFReal_of_neg hx, Real.zero_rpow hp.ne']]
  set c₁ := 1 / (2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2))
  set c₂ := 1 / (2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2))
  set ν' := p * (ν₁ - 2) + q * (ν₂ - 2) + 2
  have hc₁ : 0 ≤ c₁ := one_div_nonneg.mpr
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.Gamma_pos_of_pos (half_pos hν₁)).le)
  have hc₂ : 0 ≤ c₂ := one_div_nonneg.mpr
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.Gamma_pos_of_pos (half_pos hν₂)).le)
  have hcongr : Set.EqOn (fun x : ℝ ↦ (chiSquaredPDFReal ν₁ x) ^ p * (chiSquaredPDFReal ν₂ x) ^ q)
      (fun x : ℝ ↦ (c₁ ^ p * c₂ ^ q) *
        (x ^ (ν' / 2 - 1) * Real.exp (-((p + q) / 2) * x ^ (1 : ℝ))))
      (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    dsimp only
    rw [chiSquaredPDFReal_of_nonneg hx.le, chiSquaredPDFReal_of_nonneg hx.le]
    have h1 : x ^ (ν₁ / 2 - 1) * Real.exp (-x / 2) / (2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2)) =
        c₁ * x ^ (ν₁ / 2 - 1) * Real.exp (-x / 2) := by dsimp only [c₁]; ring
    have h2 : x ^ (ν₂ / 2 - 1) * Real.exp (-x / 2) / (2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2)) =
        c₂ * x ^ (ν₂ / 2 - 1) * Real.exp (-x / 2) := by dsimp only [c₂]; ring
    rw [h1, h2,
      Real.mul_rpow (mul_nonneg hc₁ (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hc₁ (Real.rpow_nonneg hx.le _),
      Real.mul_rpow (mul_nonneg hc₂ (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hc₂ (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.exp_mul, ← Real.exp_mul]
    have hxp : x ^ ((ν₁ / 2 - 1) * p) * x ^ ((ν₂ / 2 - 1) * q) = x ^ (ν' / 2 - 1) := by
      rw [← Real.rpow_add hx]; congr 1; dsimp only [ν']; ring
    have hexp : Real.exp (-x / 2 * p) * Real.exp (-x / 2 * q) =
        Real.exp (-((p + q) / 2) * x ^ (1 : ℝ)) := by
      rw [← Real.exp_add, Real.rpow_one]; congr 1; ring
    calc c₁ ^ p * x ^ ((ν₁ / 2 - 1) * p) * Real.exp (-x / 2 * p) *
            (c₂ ^ q * x ^ ((ν₂ / 2 - 1) * q) * Real.exp (-x / 2 * q))
        = c₁ ^ p * c₂ ^ q * ((x ^ ((ν₁ / 2 - 1) * p) * x ^ ((ν₂ / 2 - 1) * q)) *
            (Real.exp (-x / 2 * p) * Real.exp (-x / 2 * q))) := by ring
      _ = c₁ ^ p * c₂ ^ q * (x ^ (ν' / 2 - 1) * Real.exp (-((p + q) / 2) * x ^ (1 : ℝ))) := by
          rw [hxp, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := ν' / 2 - 1) (b := (p + q) / 2)
    zero_lt_one (by linarith) (half_pos hpq)
  have hq1 : ν' / 2 - 1 + 1 = ν' / 2 := by ring
  rw [hq1, div_one, one_div, inv_one, mul_one] at hint
  rw [hint]
  ring

private lemma exponentialPDFReal_of_neg' {r x : ℝ} (hx : x < 0) : exponentialPDFReal r x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

private lemma exponentialPDFReal_of_nonneg' {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  simp [exponentialPDFReal, gammaPDFReal_of_nonneg hx]

private lemma gammaPDFReal_of_neg' {a r x : ℝ} (hx : x < 0) : gammaPDFReal a r x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

private lemma integral_rpow_gammaPDFReal_mul {k₁ θ₁ k₂ θ₂ p q : ℝ}
    (hk₁ : 0 < k₁) (hθ₁ : 0 < θ₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂) (hp : 0 < p)
    (hk' : 0 < p * (k₁ - 1) + q * (k₂ - 1) + 1) (hr' : 0 < p * θ₁⁻¹ + q * θ₂⁻¹) :
    ∫ x : ℝ, (gammaPDFReal k₁ θ₁⁻¹ x) ^ p * (gammaPDFReal k₂ θ₂⁻¹ x) ^ q =
      ((θ₁⁻¹) ^ k₁ / Real.Gamma k₁) ^ p * ((θ₂⁻¹) ^ k₂ / Real.Gamma k₂) ^ q *
        (p * θ₁⁻¹ + q * θ₂⁻¹) ^ (-(p * (k₁ - 1) + q * (k₂ - 1) + 1)) *
        Real.Gamma (p * (k₁ - 1) + q * (k₂ - 1) + 1) := by
  rw [integral_of_eq_zero_of_neg fun x hx ↦ by
    simp [gammaPDFReal_of_neg' hx, Real.zero_rpow hp.ne']]
  set c₁ := (θ₁⁻¹) ^ k₁ / Real.Gamma k₁
  set c₂ := (θ₂⁻¹) ^ k₂ / Real.Gamma k₂
  set k' := p * (k₁ - 1) + q * (k₂ - 1) + 1
  set r' := p * θ₁⁻¹ + q * θ₂⁻¹
  have hc₁ : 0 ≤ c₁ := div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hθ₁.le) _)
    (Real.Gamma_pos_of_pos hk₁).le
  have hc₂ : 0 ≤ c₂ := div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hθ₂.le) _)
    (Real.Gamma_pos_of_pos hk₂).le
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (gammaPDFReal k₁ θ₁⁻¹ x) ^ p * (gammaPDFReal k₂ θ₂⁻¹ x) ^ q)
      (fun x : ℝ ↦ (c₁ ^ p * c₂ ^ q) * (x ^ (k' - 1) * Real.exp (-r' * x ^ (1 : ℝ))))
      (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    dsimp only
    rw [gammaPDFReal_of_nonneg hx.le, gammaPDFReal_of_nonneg hx.le,
      Real.mul_rpow (mul_nonneg hc₁ (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hc₁ (Real.rpow_nonneg hx.le _),
      Real.mul_rpow (mul_nonneg hc₂ (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le,
      Real.mul_rpow hc₂ (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.exp_mul, ← Real.exp_mul,
      Real.rpow_one]
    have hxp : x ^ ((k₁ - 1) * p) * x ^ ((k₂ - 1) * q) = x ^ (k' - 1) := by
      rw [← Real.rpow_add hx]; congr 1; dsimp only [k']; ring
    have hexp : Real.exp (-(θ₁⁻¹ * x) * p) * Real.exp (-(θ₂⁻¹ * x) * q) =
        Real.exp (-r' * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [r']; ring
    calc c₁ ^ p * x ^ ((k₁ - 1) * p) * Real.exp (-(θ₁⁻¹ * x) * p) *
            (c₂ ^ q * x ^ ((k₂ - 1) * q) * Real.exp (-(θ₂⁻¹ * x) * q))
        = c₁ ^ p * c₂ ^ q * ((x ^ ((k₁ - 1) * p) * x ^ ((k₂ - 1) * q)) *
            (Real.exp (-(θ₁⁻¹ * x) * p) * Real.exp (-(θ₂⁻¹ * x) * q))) := by ring
      _ = c₁ ^ p * c₂ ^ q * (x ^ (k' - 1) * Real.exp (-r' * x)) := by rw [hxp, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := k' - 1) (b := r')
    zero_lt_one (by linarith) hr'
  have hq1 : k' - 1 + 1 = k' := sub_add_cancel k' 1
  rw [hq1, div_one, one_div, inv_one, mul_one] at hint
  rw [hint]
  ring

end Helpers

section BetaFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Beta distributions
`Beta(a₁, b₁)` and `Beta(a₂, b₂)` (`\label{RenDivTable}`, Row 1). -/
theorem beta_diffRenyiCrossEntropy {α a₁ b₁ a₂ b₂ : ℝ} (hα : α ≠ 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hah : 0 < a₁ + (α - 1) * (a₂ - 1)) (hbh : 0 < b₁ + (α - 1) * (b₂ - 1)) :
    diffRenyiCrossEntropy α (betaPDFReal a₁ b₁) (betaPDFReal a₂ b₂) =
      Real.log (ProbabilityTheory.beta a₂ b₂) +
        (1 - α)⁻¹ * Real.log
          (ProbabilityTheory.beta (a₁ + (α - 1) * (a₂ - 1)) (b₁ + (α - 1) * (b₂ - 1)) /
            ProbabilityTheory.beta a₁ b₁) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  have ha_eq : 1 * (a₁ - 1) + (α - 1) * (a₂ - 1) + 1 = a₁ + (α - 1) * (a₂ - 1) := by ring
  have hb_eq : 1 * (b₁ - 1) + (α - 1) * (b₂ - 1) + 1 = b₁ + (α - 1) * (b₂ - 1) := by ring
  have hint : (∫ x : ℝ, betaPDFReal a₁ b₁ x * (betaPDFReal a₂ b₂ x) ^ (α - 1)) =
      (1 / ProbabilityTheory.beta a₁ b₁) * (1 / ProbabilityTheory.beta a₂ b₂) ^ (α - 1) *
        ProbabilityTheory.beta (a₁ + (α - 1) * (a₂ - 1)) (b₁ + (α - 1) * (b₂ - 1)) := by
    have h := integral_rpow_betaPDFReal_mul (p := 1) (q := α - 1) ha₁ hb₁ ha₂ hb₂ zero_lt_one
      (ha_eq ▸ hah) (hb_eq ▸ hbh)
    simp only [Real.rpow_one, ha_eq, hb_eq] at h
    exact h
  set Bh := ProbabilityTheory.beta (a₁ + (α - 1) * (a₂ - 1)) (b₁ + (α - 1) * (b₂ - 1))
  have hB1 : 0 < ProbabilityTheory.beta a₁ b₁ := beta_pos ha₁ hb₁
  have hB2 : 0 < ProbabilityTheory.beta a₂ b₂ := beta_pos ha₂ hb₂
  have hBh : 0 < Bh := beta_pos hah hbh
  rw [hint, log_mul₃ (one_div_pos.mpr hB1) (Real.rpow_pos_of_pos (one_div_pos.mpr hB2) _) hBh,
    Real.log_rpow (one_div_pos.mpr hB2), log_one_div_pos, log_one_div_pos,
    Real.log_div hBh.ne' hB1.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Beta distributions
`Beta(a₁, b₁)` and `Beta(a₂, b₂)` (`\label{RenNatTable}`, Row 1). -/
theorem beta_diffNaturalRenyiCrossEntropy {α a₁ b₁ a₂ b₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (haα : 0 < α * a₁ + (1 - α) * a₂) (hbα : 0 < α * b₁ + (1 - α) * b₂)
    (ha1 : 0 < α * (a₁ - 1) + 1) (hb1 : 0 < α * (b₁ - 1) + 1) :
    diffNaturalRenyiCrossEntropy α (betaPDFReal a₁ b₁) (betaPDFReal a₂ b₂) =
      Real.log (ProbabilityTheory.beta a₂ b₂) +
        (α - 1)⁻¹ * Real.log
          (ProbabilityTheory.beta (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂) /
            ProbabilityTheory.beta (α * (a₁ - 1) + 1) (α * (b₁ - 1) + 1)) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  have ha_eq : α * (a₁ - 1) + (1 - α) * (a₂ - 1) + 1 = α * a₁ + (1 - α) * a₂ := by ring
  have hb_eq : α * (b₁ - 1) + (1 - α) * (b₂ - 1) + 1 = α * b₁ + (1 - α) * b₂ := by ring
  have ha0_eq : α * (a₁ - 1) + 0 * (a₂ - 1) + 1 = α * (a₁ - 1) + 1 := by ring
  have hb0_eq : α * (b₁ - 1) + 0 * (b₂ - 1) + 1 = α * (b₁ - 1) + 1 := by ring
  have hint1 : (∫ x : ℝ, (betaPDFReal a₁ b₁ x) ^ α * (betaPDFReal a₂ b₂ x) ^ (1 - α)) =
      (1 / ProbabilityTheory.beta a₁ b₁) ^ α * (1 / ProbabilityTheory.beta a₂ b₂) ^ (1 - α) *
        ProbabilityTheory.beta (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂) := by
    have h := integral_rpow_betaPDFReal_mul (p := α) (q := 1 - α) ha₁ hb₁ ha₂ hb₂ hα0
      (ha_eq ▸ haα) (hb_eq ▸ hbα)
    rwa [ha_eq, hb_eq] at h
  have hint2 : (∫ x : ℝ, (betaPDFReal a₁ b₁ x) ^ α) =
      (1 / ProbabilityTheory.beta a₁ b₁) ^ α *
        ProbabilityTheory.beta (α * (a₁ - 1) + 1) (α * (b₁ - 1) + 1) := by
    have h := integral_rpow_betaPDFReal_mul (p := α) (q := 0) ha₁ hb₁ ha₂ hb₂ hα0
      (ha0_eq ▸ ha1) (hb0_eq ▸ hb1)
    simp only [Real.rpow_zero, mul_one, ha0_eq, hb0_eq] at h
    exact h
  set Bα := ProbabilityTheory.beta (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂)
  set B1 := ProbabilityTheory.beta (α * (a₁ - 1) + 1) (α * (b₁ - 1) + 1)
  have hB1 : 0 < ProbabilityTheory.beta a₁ b₁ := beta_pos ha₁ hb₁
  have hB2 : 0 < ProbabilityTheory.beta a₂ b₂ := beta_pos ha₂ hb₂
  have hBα : 0 < Bα := beta_pos haα hbα
  have hB1' : 0 < B1 := beta_pos ha1 hb1
  rw [hint1, hint2,
    Real.log_mul (Real.rpow_pos_of_pos (one_div_pos.mpr hB1) _).ne' hB1'.ne',
    log_mul₃ (Real.rpow_pos_of_pos (one_div_pos.mpr hB1) _)
      (Real.rpow_pos_of_pos (one_div_pos.mpr hB2) _) hBα,
    Real.log_rpow (one_div_pos.mpr hB2), log_one_div_pos, Real.log_div hBα.ne' hB1'.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp [h1α, hα1]
  ring

end BetaFamily

section ChiFamilies

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two scaled Chi distributions
`χ(k₁, σ₁)` and `χ(k₂, σ₂)` (`\label{RenDivTable}`, Row 2). -/
theorem chi_diffRenyiCrossEntropy {α k₁ σ₁ k₂ σ₂ : ℝ} (hα : α ≠ 1)
    (hk₁ : 0 < k₁) (hσ₁ : 0 < σ₁) (hk₂ : 0 < k₂) (hσ₂ : 0 < σ₂)
    (hkh : 0 < k₁ + (α - 1) * (k₂ - 1))
    (hσh : 0 < σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) :
    diffRenyiCrossEntropy α (chiPDFReal k₁ σ₁) (chiPDFReal k₂ σ₂) =
      (k₂ * Real.log (σ₂ ^ 2 * (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ))) -
        Real.log (2 * (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)))) / 2 +
        Real.log (Real.Gamma (k₂ / 2)) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma ((k₁ + (α - 1) * (k₂ - 1)) / 2)) -
          Real.log (Real.Gamma (k₁ / 2)) -
          k₁ / 2 * Real.log (σ₁ ^ 2 * (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)))) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  set kh := k₁ + (α - 1) * (k₂ - 1)
  set σhSq := σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)
  have hkeq : 1 * (k₁ - 1) + (α - 1) * (k₂ - 1) + 1 = kh := by dsimp only [kh]; ring
  have hσeq : 1 * σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ) = σhSq := by dsimp only [σhSq]; ring
  have hint : (∫ x : ℝ, chiPDFReal k₁ σ₁ x * (chiPDFReal k₂ σ₂ x) ^ (α - 1)) =
      ((2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2))) *
        ((2 : ℝ) ^ (1 - k₂ / 2) / (σ₂ ^ k₂ * Real.Gamma (k₂ / 2))) ^ (α - 1) *
        (σhSq / 2) ^ (-kh / 2) * (1 / 2) * Real.Gamma (kh / 2) := by
    have h := integral_rpow_chiPDFReal_mul (p := 1) (q := α - 1) hk₁ hσ₁ hk₂ hσ₂ zero_lt_one
      (hkeq ▸ hkh) (hσeq ▸ hσh)
    simp only [Real.rpow_one, hkeq, hσeq] at h
    exact h
  set c₁ := (2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2))
  set c₂ := (2 : ℝ) ^ (1 - k₂ / 2) / (σ₂ ^ k₂ * Real.Gamma (k₂ / 2))
  have hc₁ : 0 < c₁ := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (mul_pos (Real.rpow_pos_of_pos hσ₁ _) (Real.Gamma_pos_of_pos (half_pos hk₁)))
  have hc₂ : 0 < c₂ := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (mul_pos (Real.rpow_pos_of_pos hσ₂ _) (Real.Gamma_pos_of_pos (half_pos hk₂)))
  have hGkh : 0 < Real.Gamma (kh / 2) := Real.Gamma_pos_of_pos (half_pos hkh)
  have hσh2 : 0 < σhSq / 2 := half_pos hσh
  rw [hint, log_mul₅ hc₁ (Real.rpow_pos_of_pos hc₂ _) (Real.rpow_pos_of_pos hσh2 _)
      one_half_pos hGkh,
    Real.log_rpow hc₂, Real.log_rpow hσh2,
    Real.log_div (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (mul_pos (Real.rpow_pos_of_pos hσ₁ _) (Real.Gamma_pos_of_pos (half_pos hk₁))).ne',
    Real.log_div (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (mul_pos (Real.rpow_pos_of_pos hσ₂ _) (Real.Gamma_pos_of_pos (half_pos hk₂))).ne',
    Real.log_mul (Real.rpow_pos_of_pos hσ₁ _).ne' (Real.Gamma_pos_of_pos (half_pos hk₁)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hσ₂ _).ne' (Real.Gamma_pos_of_pos (half_pos hk₂)).ne',
    Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two,
    Real.log_rpow hσ₁, Real.log_rpow hσ₂,
    Real.log_div hσh.ne' two_ne_zero, log_one_div_pos,
    Real.log_mul (sq_pos_of_pos hσ₂).ne' hσh.ne',
    Real.log_mul (sq_pos_of_pos hσ₁).ne' hσh.ne',
    Real.log_mul two_ne_zero hσh.ne', Real.log_pow, Real.log_pow]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [kh]
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two scaled Chi distributions
`χ(k₁, σ₁)` and `χ(k₂, σ₂)` (`\label{RenNatTable}`, Row 2). -/
theorem chi_diffNaturalRenyiCrossEntropy {α k₁ σ₁ k₂ σ₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hk₁ : 0 < k₁) (hσ₁ : 0 < σ₁) (hk₂ : 0 < k₂) (hσ₂ : 0 < σ₂)
    (hkα : 0 < α * k₁ + (1 - α) * k₂)
    (hσα : 0 < α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ))
    (hk1 : 0 < α * (k₁ - 1) + 1) :
    diffNaturalRenyiCrossEntropy α (chiPDFReal k₁ σ₁) (chiPDFReal k₂ σ₂) =
      ((-Real.log (2 * α) + Real.log (σ₁ ^ 2) +
        k₂ * Real.log (σ₂ ^ 2 * (α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)))) / 2 +
        Real.log (Real.Gamma (k₂ / 2)) +
        (1 - α)⁻¹ * (α * k₁ / 2 *
          Real.log ((α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)) * σ₁ ^ 2 / α) -
          Real.log (Real.Gamma ((α * k₁ + (1 - α) * k₂) / 2)) +
          Real.log (Real.Gamma ((α * (k₁ - 1) + 1) / 2)))) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  set kα := α * k₁ + (1 - α) * k₂
  set σαSq := α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)
  set kα1 := α * (k₁ - 1) + 1
  have hk_eq : α * (k₁ - 1) + (1 - α) * (k₂ - 1) + 1 = kα := by dsimp only [kα]; ring
  have hk0_eq : α * (k₁ - 1) + 0 * (k₂ - 1) + 1 = kα1 := by dsimp only [kα1]; ring
  have hS0 : 0 < α * σ₁ ^ (-2 : ℝ) := mul_pos hα0 (Real.rpow_pos_of_pos hσ₁ _)
  have hint1 : (∫ x : ℝ, (chiPDFReal k₁ σ₁ x) ^ α * (chiPDFReal k₂ σ₂ x) ^ (1 - α)) =
      ((2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2))) ^ α *
        ((2 : ℝ) ^ (1 - k₂ / 2) / (σ₂ ^ k₂ * Real.Gamma (k₂ / 2))) ^ (1 - α) *
        (σαSq / 2) ^ (-kα / 2) * (1 / 2) * Real.Gamma (kα / 2) := by
    have h := integral_rpow_chiPDFReal_mul (p := α) (q := 1 - α) hk₁ hσ₁ hk₂ hσ₂ hα0
      (hk_eq ▸ hkα) hσα
    rwa [hk_eq] at h
  have hint2 : (∫ x : ℝ, (chiPDFReal k₁ σ₁ x) ^ α) =
      ((2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2))) ^ α *
        (α * σ₁ ^ (-2 : ℝ) / 2) ^ (-kα1 / 2) * (1 / 2) * Real.Gamma (kα1 / 2) := by
    have h := integral_rpow_chiPDFReal_mul (p := α) (q := 0) hk₁ hσ₁ hk₂ hσ₂ hα0
      (hk0_eq ▸ hk1) (by simpa using hS0)
    simp only [Real.rpow_zero, mul_one, zero_mul, add_zero] at h
    exact h
  set c₂ := (2 : ℝ) ^ (1 - k₂ / 2) / (σ₂ ^ k₂ * Real.Gamma (k₂ / 2))
  have hc₁ : 0 < (2 : ℝ) ^ (1 - k₁ / 2) / (σ₁ ^ k₁ * Real.Gamma (k₁ / 2)) :=
    div_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (mul_pos (Real.rpow_pos_of_pos hσ₁ _) (Real.Gamma_pos_of_pos (half_pos hk₁)))
  have hc₂ : 0 < c₂ := div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (mul_pos (Real.rpow_pos_of_pos hσ₂ _) (Real.Gamma_pos_of_pos (half_pos hk₂)))
  have hGkα : 0 < Real.Gamma (kα / 2) := Real.Gamma_pos_of_pos (half_pos hkα)
  have hGkα1 : 0 < Real.Gamma (kα1 / 2) := Real.Gamma_pos_of_pos (half_pos hk1)
  have hσα2 : 0 < σαSq / 2 := half_pos hσα
  have hS02 : 0 < α * σ₁ ^ (-2 : ℝ) / 2 := half_pos hS0
  rw [hint1, hint2,
    log_mul₄ (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hS02 _) one_half_pos hGkα1,
    log_mul₅ (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _)
      (Real.rpow_pos_of_pos hσα2 _) one_half_pos hGkα,
    Real.log_rpow hc₂, Real.log_rpow hσα2, Real.log_rpow hS02,
    Real.log_div (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (mul_pos (Real.rpow_pos_of_pos hσ₂ _) (Real.Gamma_pos_of_pos (half_pos hk₂))).ne',
    Real.log_mul (Real.rpow_pos_of_pos hσ₂ _).ne' (Real.Gamma_pos_of_pos (half_pos hk₂)).ne',
    Real.log_rpow zero_lt_two, Real.log_rpow hσ₂,
    Real.log_div hσα.ne' two_ne_zero, Real.log_div hS0.ne' two_ne_zero,
    Real.log_mul hα0.ne' (Real.rpow_pos_of_pos hσ₁ _).ne', Real.log_rpow hσ₁,
    Real.log_mul two_ne_zero hα0.ne',
    Real.log_mul (sq_pos_of_pos hσ₂).ne' hσα.ne',
    Real.log_div (mul_pos hσα (sq_pos_of_pos hσ₁)).ne' hα0.ne',
    Real.log_mul hσα.ne' (sq_pos_of_pos hσ₁).ne']
  simp only [Real.log_pow]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [kα, kα1]
  field_simp [h1α]
  ring

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two non-scaled Chi distributions
`χ(k₁, 1)` and `χ(k₂, 1)` (`\label{RenDivTable}`, Row 3). -/
theorem chiUnit_diffRenyiCrossEntropy {α k₁ k₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkh : 0 < k₁ + (α - 1) * (k₂ - 1)) :
    diffRenyiCrossEntropy α (chiPDFReal k₁ 1) (chiPDFReal k₂ 1) =
      (k₂ * Real.log α - Real.log (2 * α)) / 2 + Real.log (Real.Gamma (k₂ / 2)) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma ((k₁ + (α - 1) * (k₂ - 1)) / 2)) -
          Real.log (Real.Gamma (k₁ / 2)) - k₁ / 2 * Real.log α) := by
  have hσh : (1 : ℝ) ^ (-2 : ℝ) + (α - 1) * (1 : ℝ) ^ (-2 : ℝ) = α := by simp
  have hσh_pos : 0 < (1 : ℝ) ^ (-2 : ℝ) + (α - 1) * (1 : ℝ) ^ (-2 : ℝ) := by
    rw [hσh]; exact hα0
  have h := chi_diffRenyiCrossEntropy hα hk₁ zero_lt_one hk₂ zero_lt_one hkh hσh_pos
  rw [hσh] at h
  simpa only [one_pow, one_mul] using h

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two non-scaled Chi
distributions `χ(k₁, 1)` and `χ(k₂, 1)` (`\label{RenNatTable}`, Row 3). -/
theorem chiUnit_diffNaturalRenyiCrossEntropy {α k₁ k₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hkα : 0 < α * k₁ + (1 - α) * k₂) (hk1 : 0 < α * (k₁ - 1) + 1) :
    diffNaturalRenyiCrossEntropy α (chiPDFReal k₁ 1) (chiPDFReal k₂ 1) =
      -Real.log (2 * α) / 2 + Real.log (Real.Gamma (k₂ / 2)) +
        (1 - α)⁻¹ * (-Real.log (Real.Gamma ((α * k₁ + (1 - α) * k₂) / 2)) -
          α * k₁ * Real.log α / 2 + Real.log (Real.Gamma ((α * (k₁ - 1) + 1) / 2))) := by
  have hσα : α * (1 : ℝ) ^ (-2 : ℝ) + (1 - α) * (1 : ℝ) ^ (-2 : ℝ) = 1 := by simp
  have hσα_pos : 0 < α * (1 : ℝ) ^ (-2 : ℝ) + (1 - α) * (1 : ℝ) ^ (-2 : ℝ) := by
    rw [hσα]; exact zero_lt_one
  have h := chi_diffNaturalRenyiCrossEntropy hα0 hα hk₁ zero_lt_one hk₂ zero_lt_one hkα
    hσα_pos hk1
  rw [hσα] at h
  simp only [one_pow, Real.log_one, mul_one, mul_zero, add_zero, one_div,
    Real.log_inv, mul_neg] at h
  rw [h]
  ring

end ChiFamilies

section ChiSquaredFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Chi-squared distributions
`χ²(ν₁)` and `χ²(ν₂)` (`\label{RenDivTable}`, Row 4). -/
theorem chiSquared_diffRenyiCrossEntropy {α ν₁ ν₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hνh : 0 < ν₁ + (α - 1) * (ν₂ - 2)) :
    diffRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) =
      Real.log (2 * Real.Gamma (ν₂ / 2)) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma ((ν₁ + (α - 1) * (ν₂ - 2)) / 2)) -
          Real.log (Real.Gamma (ν₁ / 2)) -
          (ν₁ + (α - 1) * (ν₂ - 2)) / 2 * Real.log α) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  set νh := ν₁ + (α - 1) * (ν₂ - 2)
  have hν_eq : 1 * (ν₁ - 2) + (α - 1) * (ν₂ - 2) + 2 = νh := by dsimp only [νh]; ring
  have hint : (∫ x : ℝ, chiSquaredPDFReal ν₁ x * (chiSquaredPDFReal ν₂ x) ^ (α - 1)) =
      (1 / (2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2))) *
        (1 / (2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2))) ^ (α - 1) *
        (α / 2) ^ (-νh / 2) * Real.Gamma (νh / 2) := by
    have h := integral_rpow_chiSquaredPDFReal_mul (p := 1) (q := α - 1) hν₁ hν₂ zero_lt_one
      (hν_eq ▸ hνh) (by linarith)
    simp only [Real.rpow_one, add_sub_cancel, hν_eq] at h
    exact h
  set d₁ := 2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2)
  set d₂ := 2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2)
  have hd₁ : 0 < d₁ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.Gamma_pos_of_pos (half_pos hν₁))
  have hd₂ : 0 < d₂ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.Gamma_pos_of_pos (half_pos hν₂))
  have hGνh : 0 < Real.Gamma (νh / 2) := Real.Gamma_pos_of_pos (half_pos hνh)
  have hα2 : 0 < α / 2 := half_pos hα0
  rw [hint, log_mul₄ (one_div_pos.mpr hd₁) (Real.rpow_pos_of_pos (one_div_pos.mpr hd₂) _)
      (Real.rpow_pos_of_pos hα2 _) hGνh,
    Real.log_rpow (one_div_pos.mpr hd₂), Real.log_rpow hα2,
    log_one_div_pos, log_one_div_pos,
    Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (Real.Gamma_pos_of_pos (half_pos hν₁)).ne',
    Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (Real.Gamma_pos_of_pos (half_pos hν₂)).ne',
    Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two,
    Real.log_div hα0.ne' two_ne_zero,
    Real.log_mul two_ne_zero (Real.Gamma_pos_of_pos (half_pos hν₂)).ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [νh]
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Chi-squared distributions
`χ²(ν₁)` and `χ²(ν₂)` (`\label{RenNatTable}`, Row 4). -/
theorem chiSquared_diffNaturalRenyiCrossEntropy {α ν₁ ν₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hνα : 0 < α * ν₁ + (1 - α) * ν₂) (hν1 : 0 < α * (ν₁ - 2) + 2) :
    diffNaturalRenyiCrossEntropy α (chiSquaredPDFReal ν₁) (chiSquaredPDFReal ν₂) =
      Real.log (2 * Real.Gamma (ν₂ / 2)) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma ((α * (ν₁ - 2) + 2) / 2)) -
          Real.log (Real.Gamma ((α * ν₁ + (1 - α) * ν₂) / 2)) -
          (α * (ν₁ - 2) + 2) / 2 * Real.log α) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  set να := α * ν₁ + (1 - α) * ν₂
  set να1 := α * (ν₁ - 2) + 2
  have hν_eq : α * (ν₁ - 2) + (1 - α) * (ν₂ - 2) + 2 = να := by dsimp only [να]; ring
  have hν0_eq : α * (ν₁ - 2) + 0 * (ν₂ - 2) + 2 = να1 := by dsimp only [να1]; ring
  have hint1 : (∫ x : ℝ, (chiSquaredPDFReal ν₁ x) ^ α * (chiSquaredPDFReal ν₂ x) ^ (1 - α)) =
      (1 / (2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2))) ^ α *
        (1 / (2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2))) ^ (1 - α) *
        ((1 : ℝ) / 2) ^ (-να / 2) * Real.Gamma (να / 2) := by
    have h := integral_rpow_chiSquaredPDFReal_mul (p := α) (q := 1 - α) hν₁ hν₂ hα0
      (hν_eq ▸ hνα) (by linarith)
    have hα1 : α + (1 - α) = 1 := by ring
    rwa [hν_eq, hα1] at h
  have hint2 : (∫ x : ℝ, (chiSquaredPDFReal ν₁ x) ^ α) =
      (1 / (2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2))) ^ α *
        (α / 2) ^ (-να1 / 2) * Real.Gamma (να1 / 2) := by
    have h := integral_rpow_chiSquaredPDFReal_mul (p := α) (q := 0) hν₁ hν₂ hα0
      (hν0_eq ▸ hν1) (by simpa using hα0)
    simp only [Real.rpow_zero, mul_one, add_zero, hν0_eq] at h
    exact h
  set d₁ := 2 ^ (ν₁ / 2) * Real.Gamma (ν₁ / 2)
  set d₂ := 2 ^ (ν₂ / 2) * Real.Gamma (ν₂ / 2)
  have hd₁ : 0 < d₁ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.Gamma_pos_of_pos (half_pos hν₁))
  have hd₂ : 0 < d₂ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.Gamma_pos_of_pos (half_pos hν₂))
  have hGνα : 0 < Real.Gamma (να / 2) := Real.Gamma_pos_of_pos (half_pos hνα)
  have hGνα1 : 0 < Real.Gamma (να1 / 2) := Real.Gamma_pos_of_pos (half_pos hν1)
  have hα2 : 0 < α / 2 := half_pos hα0
  rw [hint1, hint2,
    log_mul₃ (Real.rpow_pos_of_pos (one_div_pos.mpr hd₁) _) (Real.rpow_pos_of_pos hα2 _) hGνα1,
    log_mul₄ (Real.rpow_pos_of_pos (one_div_pos.mpr hd₁) _)
      (Real.rpow_pos_of_pos (one_div_pos.mpr hd₂) _)
      (Real.rpow_pos_of_pos one_half_pos _) hGνα,
    Real.log_rpow (one_div_pos.mpr hd₂), Real.log_rpow one_half_pos, Real.log_rpow hα2,
    log_one_div_pos, log_one_div_pos,
    Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne'
      (Real.Gamma_pos_of_pos (half_pos hν₂)).ne',
    Real.log_rpow zero_lt_two, Real.log_div hα0.ne' two_ne_zero,
    Real.log_mul two_ne_zero (Real.Gamma_pos_of_pos (half_pos hν₂)).ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [να, να1]
  field_simp [h1α]
  ring

end ChiSquaredFamily

section ExponentialFamilyCases

/-- Bridge identifying `exponentialExpFamily.density` at natural parameter `-r` with Mathlib's
`exponentialPDFReal r`. -/
theorem exponentialExpFamily_density_eq_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    exponentialExpFamily.density (WithLp.toLp 2 (fun _ : Fin 1 ↦ -r)) =
      exponentialPDFReal r := by
  ext x
  by_cases hx : 0 ≤ x
  · have hx_supp : x ∈ exponentialExpFamily.supp := mem_exponentialExpFamily_supp.mpr hx
    rw [exponentialExpFamily.density_of_mem _ hx_supp, exponentialPDFReal_of_nonneg' hx]
    simp only [exponentialExpFamily_baseMeasure, exponentialExpFamily_suffStat,
      exponentialExpFamily_logNorm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one, star_trivial, one_mul, neg_neg]
    rw [Real.exp_add, Real.exp_log hr, show x * -r = -(r * x) by ring, mul_comm]
  · have hx_not : x ∉ exponentialExpFamily.supp := by
      simpa [mem_exponentialExpFamily_supp] using hx
    rw [exponentialExpFamily.density_of_notMem _ hx_not,
      exponentialPDFReal_of_neg' (lt_of_not_ge hx)]

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Exponential distributions
`Exp(r₁)` and `Exp(r₂)` (`\label{RenDivTable}`, Row 5), deduced from the Section 2 exponential
family master formula `exponentialExpFamily_diffRenyiCrossEntropy`. -/
theorem exponential_diffRenyiCrossEntropy {α r₁ r₂ : ℝ} (hα : α ≠ 1)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrh : 0 < r₁ + (α - 1) * r₂) :
    diffRenyiCrossEntropy α (exponentialPDFReal r₁) (exponentialPDFReal r₂) =
      (1 - α)⁻¹ * Real.log (r₁ / (r₁ + (α - 1) * r₂)) - Real.log r₂ := by
  let η₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -r₁)
  let η₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -r₂)
  have hηh : η₁ + (α - 1) • η₂ ∈ exponentialExpFamily.paramDomain := by
    rw [mem_exponentialExpFamily_paramDomain]
    simp only [η₁, η₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hmaster := exponentialExpFamily_diffRenyiCrossEntropy hα hηh
  rw [exponentialExpFamily_density_eq_exponentialPDFReal hr₁,
    exponentialExpFamily_density_eq_exponentialPDFReal hr₂] at hmaster
  rw [hmaster]
  simp only [exponentialExpFamily_logNorm, η₁, η₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    neg_neg]
  rw [show -(-r₁ + (α - 1) * -r₂) = r₁ + (α - 1) * r₂ by ring,
    ← Real.log_div hr₁.ne' hrh.ne', div_eq_inv_mul]

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Exponential distributions
`Exp(r₁)` and `Exp(r₂)` (`\label{RenNatTable}`, Row 5), deduced from the Section 2 exponential
family master formula `exponentialExpFamily_diffNaturalRenyiCrossEntropy`. -/
theorem exponential_diffNaturalRenyiCrossEntropy {α r₁ r₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrα : 0 < α * r₁ + (1 - α) * r₂) :
    diffNaturalRenyiCrossEntropy α (exponentialPDFReal r₁) (exponentialPDFReal r₂) =
      (1 - α)⁻¹ * Real.log ((α * r₁ + (1 - α) * r₂) / (α * r₁)) - Real.log r₂ := by
  let η₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -r₁)
  let η₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -r₂)
  have hηα : α • η₁ + (1 - α) • η₂ ∈ exponentialExpFamily.paramDomain := by
    rw [mem_exponentialExpFamily_paramDomain]
    simp only [η₁, η₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hη1 : α • η₁ ∈ exponentialExpFamily.paramDomain := by
    rw [mem_exponentialExpFamily_paramDomain]
    simp only [η₁, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hmaster := exponentialExpFamily_diffNaturalRenyiCrossEntropy hα0 hα hηα hη1
  rw [exponentialExpFamily_density_eq_exponentialPDFReal hr₁,
    exponentialExpFamily_density_eq_exponentialPDFReal hr₂] at hmaster
  rw [hmaster]
  simp only [exponentialExpFamily_logNorm, η₁, η₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    neg_neg]
  rw [show -(α * -r₁ + (1 - α) * -r₂) = α * r₁ + (1 - α) * r₂ by ring,
    show -(α * -r₁) = α * r₁ by ring,
    ← Real.log_div hrα.ne' (mul_pos hα0 hr₁).ne', div_eq_inv_mul]

private lemma integral_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, exponentialPDFReal r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ exponentialPDFReal_nonneg hr x)
    (stronglyMeasurable_exponentialPDFReal r).aestronglyMeasurable]
  change ENNReal.toReal (∫⁻ x : ℝ, exponentialPDF r x) = 1
  rw [lintegral_exponentialPDF_eq_one hr, ENNReal.toReal_one]

private lemma rpow_le_add_of_mem_Icc {r a b t : ℝ} (hr : 0 < r) (hat : a ≤ t) (htb : t ≤ b) :
    r ^ t ≤ r ^ a + r ^ b := by
  rcases le_total 1 r with hr1 | hr1
  · exact (Real.rpow_le_rpow_of_exponent_le hr1 htb).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hr.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 hat).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))

private lemma integrable_indicator_Ici_aff_mul_exp_neg {b c₀ c₁ : ℝ} (hb : 0 < b) :
    Integrable
      ((Ici (0 : ℝ)).indicator (fun x : ℝ ↦ (c₀ + c₁ * x) * Real.exp (-(b * x)))) volume := by
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(b * x))) (Ioi 0) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := b)
      (by norm_num) zero_lt_one hb
  have h1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(b * x))) (Ioi 0) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b)
      (by norm_num) zero_lt_one hb
  exact Integrable.congr ((h0.const_mul c₀).add (h1.const_mul c₁))
    (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)

/-- Concrete `α → 1` Shannon limit of `h_α(f₁; f₂)` for Exponential densities
`exponentialPDFReal r₁` and `exponentialPDFReal r₂`, instantiating
`tendsto_diffRenyiCrossEntropy_one`. -/
theorem exponential_tendsto_diffRenyiCrossEntropy_one {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Tendsto (fun α : ℝ ↦ diffRenyiCrossEntropy α (exponentialPDFReal r₁) (exponentialPDFReal r₂))
      (𝓝[≠] 1) (𝓝 (diffShannonCrossEntropy (exponentialPDFReal r₁) (exponentialPDFReal r₂))) := by
  set ε : ℝ := min (1 / 2) (r₁ / (2 * r₂))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hr₁ (by positivity))
  set C₂ : ℝ := r₁ * (r₂ ^ (-1 / 2 : ℝ) + r₂ ^ (1 / 2 : ℝ))
  let bound : ℝ → ℝ := (Ici (0 : ℝ)).indicator
    (fun x : ℝ ↦ (C₂ * |Real.log r₂| + C₂ * r₂ * x) * Real.exp (-(r₁ / 2 * x)))
  have hbound_int : Integrable bound volume :=
    integrable_indicator_Ici_aff_mul_exp_neg (half_pos hr₁)
  refine tendsto_diffRenyiCrossEntropy_one (integral_exponentialPDFReal hr₁)
    (exponentialPDFReal_nonneg hr₁) (fun x hx ↦ ?_)
    (stronglyMeasurable_exponentialPDFReal r₂).aestronglyMeasurable hε hbound_int ?_
  · by_cases hx0 : 0 ≤ x
    · rw [exponentialPDFReal_of_nonneg' hx0]
      exact mul_pos hr₂ (Real.exp_pos _)
    · exact absurd (exponentialPDFReal_of_neg' (lt_of_not_ge hx0)) hx
  · refine ae_of_all _ fun x α hα ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ r₁ / (2 * r₂) := min_le_right _ _
    have hrpow_le : r₂ ^ (α - 1) ≤ r₂ ^ (-1 / 2 : ℝ) + r₂ ^ (1 / 2 : ℝ) :=
      rpow_le_add_of_mem_Icc hr₂ (by linarith) (by linarith)
    have hr_lo : r₁ / 2 ≤ r₁ + (α - 1) * r₂ := by
      have hbd : -(r₁ / 2) ≤ (α - 1) * r₂ := by
        have h1 : -(r₁ / (2 * r₂)) < α - 1 := by linarith
        nlinarith [mul_div_cancel₀ r₁ (by positivity : (2 * r₂) ≠ 0)]
      linarith
    by_cases hx0 : 0 ≤ x
    · have hlog_le : |Real.log (exponentialPDFReal r₂ x)| ≤ |Real.log r₂| + r₂ * x := by
        rw [exponentialPDFReal_of_nonneg' hx0,
          Real.log_mul hr₂.ne' (Real.exp_pos _).ne', Real.log_exp]
        calc |Real.log r₂ + -(r₂ * x)| ≤ |Real.log r₂| + |-(r₂ * x)| := abs_add_le _ _
          _ = |Real.log r₂| + r₂ * x := by rw [abs_neg, abs_of_nonneg (mul_nonneg hr₂.le hx0)]
      have hprod :
          exponentialPDFReal r₁ x * (exponentialPDFReal r₂ x) ^ (α - 1) =
            r₁ * r₂ ^ (α - 1) * Real.exp (-((r₁ + (α - 1) * r₂) * x)) := by
        rw [exponentialPDFReal_of_nonneg' hx0, exponentialPDFReal_of_nonneg' hx0,
          Real.mul_rpow hr₂.le (Real.exp_pos _).le, ← Real.exp_mul]
        calc r₁ * Real.exp (-(r₁ * x)) * (r₂ ^ (α - 1) * Real.exp (-(r₂ * x) * (α - 1)))
            = r₁ * r₂ ^ (α - 1) * (Real.exp (-(r₁ * x)) * Real.exp (-(r₂ * x) * (α - 1))) := by
              ring
          _ = r₁ * r₂ ^ (α - 1) * Real.exp (-((r₁ + (α - 1) * r₂) * x)) := by
              rw [← Real.exp_add]
              congr 2
              ring
      have hexp_le : Real.exp (-((r₁ + (α - 1) * r₂) * x)) ≤ Real.exp (-(r₁ / 2 * x)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hcoeff_le : r₁ * r₂ ^ (α - 1) ≤ C₂ :=
        mul_le_mul_of_nonneg_left hrpow_le hr₁.le
      have hnn2 : 0 ≤ C₂ * Real.exp (-(r₁ / 2 * x)) :=
        mul_nonneg (mul_nonneg hr₁.le (add_nonneg (Real.rpow_nonneg hr₂.le _)
          (Real.rpow_nonneg hr₂.le _))) (Real.exp_pos _).le
      have hle_exp :
          r₁ * r₂ ^ (α - 1) * Real.exp (-((r₁ + (α - 1) * r₂) * x)) ≤
            C₂ * Real.exp (-(r₁ / 2 * x)) :=
        mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le
          (mul_nonneg hr₁.le (add_nonneg (Real.rpow_nonneg hr₂.le _) (Real.rpow_nonneg hr₂.le _)))
      rw [hprod]
      dsimp only [bound]
      rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx0)]
      calc r₁ * r₂ ^ (α - 1) * Real.exp (-((r₁ + (α - 1) * r₂) * x)) *
              |Real.log (exponentialPDFReal r₂ x)|
          ≤ (C₂ * Real.exp (-(r₁ / 2 * x))) * (|Real.log r₂| + r₂ * x) :=
            mul_le_mul hle_exp hlog_le (abs_nonneg _) hnn2
        _ = (C₂ * |Real.log r₂| + C₂ * r₂ * x) * Real.exp (-(r₁ / 2 * x)) := by ring
    · have hxn : x < 0 := lt_of_not_ge hx0
      rw [exponentialPDFReal_of_neg' hxn, zero_mul, zero_mul]
      dsimp only [bound]
      rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx0)]

/-- Concrete `α → 1` Shannon limit of `h̃_α(f₁; f₂)` for Exponential densities
`exponentialPDFReal r₁` and `exponentialPDFReal r₂`, instantiating
`tendsto_diffNaturalRenyiCrossEntropy_one`. -/
theorem exponential_tendsto_diffNaturalRenyiCrossEntropy_one {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Tendsto
      (fun α : ℝ ↦ diffNaturalRenyiCrossEntropy α (exponentialPDFReal r₁) (exponentialPDFReal r₂))
      (𝓝[≠] 1) (𝓝 (diffShannonCrossEntropy (exponentialPDFReal r₁) (exponentialPDFReal r₂))) := by
  set ε : ℝ := min (1 / 2) (r₁ / (2 * (r₁ + r₂)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hr₁ (by positivity))
  set C₁ : ℝ := r₁ ^ (1 / 2 : ℝ) + r₁ ^ (3 / 2 : ℝ)
  set CD : ℝ := C₁ * (r₂ ^ (-1 / 2 : ℝ) + r₂ ^ (1 / 2 : ℝ))
  let boundD : ℝ → ℝ := (Ici (0 : ℝ)).indicator
    (fun x : ℝ ↦ (CD * |Real.log (r₁ / r₂)| + CD * |r₁ - r₂| * x) * Real.exp (-(r₁ / 2 * x)))
  let boundH : ℝ → ℝ := (Ici (0 : ℝ)).indicator
    (fun x : ℝ ↦ (C₁ * |Real.log r₁| + C₁ * r₁ * x) * Real.exp (-(r₁ / 2 * x)))
  have hboundD_int : Integrable boundD volume :=
    integrable_indicator_Ici_aff_mul_exp_neg (half_pos hr₁)
  have hboundH_int : Integrable boundH volume :=
    integrable_indicator_Ici_aff_mul_exp_neg (half_pos hr₁)
  refine tendsto_diffNaturalRenyiCrossEntropy_one (integral_exponentialPDFReal hr₁)
    (exponentialPDFReal_nonneg hr₁) (fun x hx ↦ ?_)
    (stronglyMeasurable_exponentialPDFReal r₂).aestronglyMeasurable hε
    hboundD_int hboundH_int ?_ ?_
  · by_cases hx0 : 0 ≤ x
    · rw [exponentialPDFReal_of_nonneg' hx0]
      exact mul_pos hr₂ (Real.exp_pos _)
    · exact absurd (exponentialPDFReal_of_neg' (lt_of_not_ge hx0)) hx
  · refine ae_of_all _ fun x α hα ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ r₁ / (2 * (r₁ + r₂)) := min_le_right _ _
    have hr1_le : r₁ ^ α ≤ C₁ := rpow_le_add_of_mem_Icc hr₁ (by linarith) (by linarith)
    have hr2_le : r₂ ^ (1 - α) ≤ r₂ ^ (-1 / 2 : ℝ) + r₂ ^ (1 / 2 : ℝ) :=
      rpow_le_add_of_mem_Icc hr₂ (by linarith) (by linarith)
    have hrate_lo : r₁ / 2 ≤ α * r₁ + (1 - α) * r₂ := by
      have habs : |α - 1| ≤ r₁ / (2 * (r₁ + r₂)) := (abs_lt.mpr hα).le.trans hε2
      have hmul : |α - 1| * |r₁ - r₂| ≤ (r₁ / (2 * (r₁ + r₂))) * (r₁ + r₂) :=
        mul_le_mul habs (le_trans (abs_sub _ _) (by rw [abs_of_pos hr₁, abs_of_pos hr₂]))
          (abs_nonneg _) (by positivity)
      have hprod_le : -(r₁ / 2) ≤ (α - 1) * (r₁ - r₂) := by
        have h1 : (r₁ / (2 * (r₁ + r₂))) * (r₁ + r₂) = r₁ / 2 := by
          field_simp [(by positivity : r₁ + r₂ ≠ 0)]
        have h2 : -(|α - 1| * |r₁ - r₂|) ≤ (α - 1) * (r₁ - r₂) := by
          rw [← abs_mul]; exact neg_abs_le _
        linarith
      linarith [show α * r₁ + (1 - α) * r₂ = r₁ + (α - 1) * (r₁ - r₂) by ring]
    by_cases hx0 : 0 ≤ x
    · have hlog_le : |Real.log (exponentialPDFReal r₁ x / exponentialPDFReal r₂ x)| ≤
          |Real.log (r₁ / r₂)| + |r₁ - r₂| * x := by
        rw [exponentialPDFReal_of_nonneg' hx0, exponentialPDFReal_of_nonneg' hx0]
        have hdiv : r₁ * Real.exp (-(r₁ * x)) / (r₂ * Real.exp (-(r₂ * x))) =
            (r₁ / r₂) * Real.exp (-((r₁ - r₂) * x)) := by
          rw [mul_div_mul_comm, ← Real.exp_sub]
          congr 2
          ring
        rw [hdiv, Real.log_mul (div_pos hr₁ hr₂).ne' (Real.exp_pos _).ne', Real.log_exp]
        calc |Real.log (r₁ / r₂) + -((r₁ - r₂) * x)|
            ≤ |Real.log (r₁ / r₂)| + |-((r₁ - r₂) * x)| := abs_add_le _ _
          _ = |Real.log (r₁ / r₂)| + |r₁ - r₂| * x := by
              rw [abs_neg, abs_mul, abs_of_nonneg hx0]
      have hprod :
          (exponentialPDFReal r₁ x) ^ α * (exponentialPDFReal r₂ x) ^ (1 - α) =
            r₁ ^ α * r₂ ^ (1 - α) * Real.exp (-((α * r₁ + (1 - α) * r₂) * x)) := by
        rw [exponentialPDFReal_of_nonneg' hx0, exponentialPDFReal_of_nonneg' hx0,
          Real.mul_rpow hr₁.le (Real.exp_pos _).le,
          Real.mul_rpow hr₂.le (Real.exp_pos _).le,
          ← Real.exp_mul, ← Real.exp_mul]
        calc r₁ ^ α * Real.exp (-(r₁ * x) * α) * (r₂ ^ (1 - α) * Real.exp (-(r₂ * x) * (1 - α)))
            = r₁ ^ α * r₂ ^ (1 - α) *
                (Real.exp (-(r₁ * x) * α) * Real.exp (-(r₂ * x) * (1 - α))) := by ring
          _ = r₁ ^ α * r₂ ^ (1 - α) * Real.exp (-((α * r₁ + (1 - α) * r₂) * x)) := by
              rw [← Real.exp_add]
              congr 2
              ring
      have hcoeff_le : r₁ ^ α * r₂ ^ (1 - α) ≤ CD :=
        mul_le_mul hr1_le hr2_le (Real.rpow_nonneg hr₂.le _)
          (add_nonneg (Real.rpow_nonneg hr₁.le _) (Real.rpow_nonneg hr₁.le _))
      have hexp_le : Real.exp (-((α * r₁ + (1 - α) * r₂) * x)) ≤ Real.exp (-(r₁ / 2 * x)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hCD_nn : 0 ≤ CD := mul_nonneg
        (add_nonneg (Real.rpow_nonneg hr₁.le _) (Real.rpow_nonneg hr₁.le _))
        (add_nonneg (Real.rpow_nonneg hr₂.le _) (Real.rpow_nonneg hr₂.le _))
      have hle_exp :
          r₁ ^ α * r₂ ^ (1 - α) * Real.exp (-((α * r₁ + (1 - α) * r₂) * x)) ≤
            CD * Real.exp (-(r₁ / 2 * x)) :=
        mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le hCD_nn
      rw [hprod]
      dsimp only [boundD]
      rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx0)]
      calc r₁ ^ α * r₂ ^ (1 - α) * Real.exp (-((α * r₁ + (1 - α) * r₂) * x)) *
              |Real.log (exponentialPDFReal r₁ x / exponentialPDFReal r₂ x)|
          ≤ (CD * Real.exp (-(r₁ / 2 * x))) * (|Real.log (r₁ / r₂)| + |r₁ - r₂| * x) :=
            mul_le_mul hle_exp hlog_le (abs_nonneg _) (mul_nonneg hCD_nn (Real.exp_pos _).le)
        _ = (CD * |Real.log (r₁ / r₂)| + CD * |r₁ - r₂| * x) * Real.exp (-(r₁ / 2 * x)) := by ring
    · have hxn : x < 0 := lt_of_not_ge hx0
      have hα0 : 0 < α := by linarith
      rw [exponentialPDFReal_of_neg' hxn, Real.zero_rpow hα0.ne', zero_mul, zero_mul]
      dsimp only [boundD]
      rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx0)]
  · refine ae_of_all _ fun x α hα ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hα0 : 0 < α := by linarith
    have hr1_le : r₁ ^ α ≤ C₁ := rpow_le_add_of_mem_Icc hr₁ (by linarith) (by linarith)
    have hrate_lo : r₁ / 2 ≤ α * r₁ := by nlinarith
    by_cases hx0 : 0 ≤ x
    · have hlog_le : |Real.log (exponentialPDFReal r₁ x)| ≤ |Real.log r₁| + r₁ * x := by
        rw [exponentialPDFReal_of_nonneg' hx0,
          Real.log_mul hr₁.ne' (Real.exp_pos _).ne', Real.log_exp]
        calc |Real.log r₁ + -(r₁ * x)| ≤ |Real.log r₁| + |-(r₁ * x)| := abs_add_le _ _
          _ = |Real.log r₁| + r₁ * x := by rw [abs_neg, abs_of_nonneg (mul_nonneg hr₁.le hx0)]
      have hprod :
          (exponentialPDFReal r₁ x) ^ α = r₁ ^ α * Real.exp (-(α * r₁ * x)) := by
        rw [exponentialPDFReal_of_nonneg' hx0, Real.mul_rpow hr₁.le (Real.exp_pos _).le,
          ← Real.exp_mul]
        congr 2
        ring
      have hexp_le : Real.exp (-(α * r₁ * x)) ≤ Real.exp (-(r₁ / 2 * x)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hC1_nn : 0 ≤ C₁ := add_nonneg (Real.rpow_nonneg hr₁.le _) (Real.rpow_nonneg hr₁.le _)
      have hle_exp :
          r₁ ^ α * Real.exp (-(α * r₁ * x)) ≤ C₁ * Real.exp (-(r₁ / 2 * x)) :=
        mul_le_mul hr1_le hexp_le (Real.exp_pos _).le hC1_nn
      rw [hprod]
      dsimp only [boundH]
      rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx0)]
      calc r₁ ^ α * Real.exp (-(α * r₁ * x)) * |Real.log (exponentialPDFReal r₁ x)|
          ≤ (C₁ * Real.exp (-(r₁ / 2 * x))) * (|Real.log r₁| + r₁ * x) :=
            mul_le_mul hle_exp hlog_le (abs_nonneg _) (mul_nonneg hC1_nn (Real.exp_pos _).le)
        _ = (C₁ * |Real.log r₁| + C₁ * r₁ * x) * Real.exp (-(r₁ / 2 * x)) := by ring
    · have hxn : x < 0 := lt_of_not_ge hx0
      rw [exponentialPDFReal_of_neg' hxn, Real.zero_rpow hα0.ne', zero_mul]
      dsimp only [boundH]
      rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx0)]

end ExponentialFamilyCases

section GammaFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Gamma distributions
`Gamma(k₁, θ₁⁻¹)` and `Gamma(k₂, θ₂⁻¹)` (`\label{RenDivTable}`, Row 6). -/
theorem gamma_diffRenyiCrossEntropy {α k₁ θ₁ k₂ θ₂ : ℝ} (hα : α ≠ 1)
    (hk₁ : 0 < k₁) (hθ₁ : 0 < θ₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂)
    (hkh : 0 < k₁ + (α - 1) * (k₂ - 1))
    (hθh : 0 < θ₁⁻¹ + (α - 1) * θ₂⁻¹) :
    diffRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) =
      Real.log (Real.Gamma k₂) + k₂ * Real.log θ₂ +
        (1 - α)⁻¹ * (Real.log (Real.Gamma (k₁ + (α - 1) * (k₂ - 1))) -
          Real.log (Real.Gamma k₁) +
          (k₁ + (α - 1) * (k₂ - 1)) * Real.log (θ₁⁻¹ + (α - 1) * θ₂⁻¹)⁻¹ -
          k₁ * Real.log θ₁) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  set kh := k₁ + (α - 1) * (k₂ - 1)
  set r := θ₁⁻¹ + (α - 1) * θ₂⁻¹
  have hk_eq : 1 * (k₁ - 1) + (α - 1) * (k₂ - 1) + 1 = kh := by dsimp only [kh]; ring
  have hr_eq : 1 * θ₁⁻¹ + (α - 1) * θ₂⁻¹ = r := by dsimp only [r]; ring
  have hint : (∫ x : ℝ, gammaPDFReal k₁ θ₁⁻¹ x * (gammaPDFReal k₂ θ₂⁻¹ x) ^ (α - 1)) =
      ((θ₁⁻¹) ^ k₁ / Real.Gamma k₁) * ((θ₂⁻¹) ^ k₂ / Real.Gamma k₂) ^ (α - 1) *
        r ^ (-kh) * Real.Gamma kh := by
    have h := integral_rpow_gammaPDFReal_mul (p := 1) (q := α - 1) hk₁ hθ₁ hk₂ hθ₂ zero_lt_one
      (hk_eq ▸ hkh) (hr_eq ▸ hθh)
    simp only [Real.rpow_one, hk_eq, hr_eq] at h
    exact h
  set c₁ := (θ₁⁻¹) ^ k₁ / Real.Gamma k₁
  set c₂ := (θ₂⁻¹) ^ k₂ / Real.Gamma k₂
  have hc₁ : 0 < c₁ := div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθ₁) _)
    (Real.Gamma_pos_of_pos hk₁)
  have hc₂ : 0 < c₂ := div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθ₂) _)
    (Real.Gamma_pos_of_pos hk₂)
  have hGkh : 0 < Real.Gamma kh := Real.Gamma_pos_of_pos hkh
  rw [hint, log_mul₄ hc₁ (Real.rpow_pos_of_pos hc₂ _) (Real.rpow_pos_of_pos hθh _) hGkh,
    Real.log_rpow hc₂, Real.log_rpow hθh,
    Real.log_div (Real.rpow_pos_of_pos (inv_pos.mpr hθ₁) _).ne'
      (Real.Gamma_pos_of_pos hk₁).ne',
    Real.log_div (Real.rpow_pos_of_pos (inv_pos.mpr hθ₂) _).ne'
      (Real.Gamma_pos_of_pos hk₂).ne',
    Real.log_rpow (inv_pos.mpr hθ₁), Real.log_rpow (inv_pos.mpr hθ₂),
    Real.log_inv, Real.log_inv, Real.log_inv]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [kh]
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Gamma distributions
`Gamma(k₁, θ₁⁻¹)` and `Gamma(k₂, θ₂⁻¹)` (`\label{RenNatTable}`, Row 6). -/
theorem gamma_diffNaturalRenyiCrossEntropy {α k₁ θ₁ k₂ θ₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hk₁ : 0 < k₁) (hθ₁ : 0 < θ₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂)
    (hkα : 0 < α * k₁ + (1 - α) * k₂)
    (hθα : 0 < α * θ₁⁻¹ + (1 - α) * θ₂⁻¹)
    (hk1 : 0 < α * (k₁ - 1) + 1) :
    diffNaturalRenyiCrossEntropy α (gammaPDFReal k₁ θ₁⁻¹) (gammaPDFReal k₂ θ₂⁻¹) =
      Real.log (Real.Gamma k₂) + k₂ * Real.log θ₂ +
        (1 - α)⁻¹ * (Real.log (Real.Gamma (α * (k₁ - 1) + 1)) -
          Real.log (Real.Gamma (α * k₁ + (1 - α) * k₂)) +
          (α * k₁ + (1 - α) * k₂) * Real.log (α * θ₁⁻¹ + (1 - α) * θ₂⁻¹) +
          (α * (k₁ - 1) + 1) * Real.log (θ₁ / α)) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  set kα := α * k₁ + (1 - α) * k₂
  set θα := α * θ₁⁻¹ + (1 - α) * θ₂⁻¹
  set kα1 := α * (k₁ - 1) + 1
  have hk_eq : α * (k₁ - 1) + (1 - α) * (k₂ - 1) + 1 = kα := by dsimp only [kα]; ring
  have hk0_eq : α * (k₁ - 1) + 0 * (k₂ - 1) + 1 = kα1 := by dsimp only [kα1]; ring
  have hr0 : 0 < α * θ₁⁻¹ := mul_pos hα0 (inv_pos.mpr hθ₁)
  have hint1 : (∫ x : ℝ, (gammaPDFReal k₁ θ₁⁻¹ x) ^ α * (gammaPDFReal k₂ θ₂⁻¹ x) ^ (1 - α)) =
      ((θ₁⁻¹) ^ k₁ / Real.Gamma k₁) ^ α * ((θ₂⁻¹) ^ k₂ / Real.Gamma k₂) ^ (1 - α) *
        θα ^ (-kα) * Real.Gamma kα := by
    have h := integral_rpow_gammaPDFReal_mul (p := α) (q := 1 - α) hk₁ hθ₁ hk₂ hθ₂ hα0
      (hk_eq ▸ hkα) hθα
    rwa [hk_eq] at h
  have hint2 : (∫ x : ℝ, (gammaPDFReal k₁ θ₁⁻¹ x) ^ α) =
      ((θ₁⁻¹) ^ k₁ / Real.Gamma k₁) ^ α * (α * θ₁⁻¹) ^ (-kα1) * Real.Gamma kα1 := by
    have h := integral_rpow_gammaPDFReal_mul (p := α) (q := 0) hk₁ hθ₁ hk₂ hθ₂ hα0
      (hk0_eq ▸ hk1) (by simpa using hr0)
    simp only [Real.rpow_zero, mul_one, zero_mul, add_zero] at h
    exact h
  set c₁ := (θ₁⁻¹) ^ k₁ / Real.Gamma k₁
  set c₂ := (θ₂⁻¹) ^ k₂ / Real.Gamma k₂
  have hc₁ : 0 < c₁ := div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθ₁) _)
    (Real.Gamma_pos_of_pos hk₁)
  have hc₂ : 0 < c₂ := div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hθ₂) _)
    (Real.Gamma_pos_of_pos hk₂)
  have hGkα : 0 < Real.Gamma kα := Real.Gamma_pos_of_pos hkα
  have hGkα1 : 0 < Real.Gamma kα1 := Real.Gamma_pos_of_pos hk1
  rw [hint1, hint2,
    log_mul₃ (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hr0 _) hGkα1,
    log_mul₄ (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _)
      (Real.rpow_pos_of_pos hθα _) hGkα,
    Real.log_rpow hc₂, Real.log_rpow hθα, Real.log_rpow hr0,
    Real.log_div (Real.rpow_pos_of_pos (inv_pos.mpr hθ₂) _).ne'
      (Real.Gamma_pos_of_pos hk₂).ne',
    Real.log_rpow (inv_pos.mpr hθ₂), Real.log_inv,
    Real.log_mul hα0.ne' (inv_pos.mpr hθ₁).ne', Real.log_inv,
    Real.log_div hθ₁.ne' hα0.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [kα, kα1]
  field_simp [h1α]
  ring

end GammaFamily

section HalfNormalFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Half-Normal distributions
`χ(1, σ₁)` and `χ(1, σ₂)` (`\label{RenDivTable}`, Row 10). -/
theorem halfNormal_diffRenyiCrossEntropy {α σ₁ σ₂ : ℝ} (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσh : 0 < σ₂ ^ 2 + (α - 1) * σ₁ ^ 2) :
    diffRenyiCrossEntropy α (chiPDFReal 1 σ₁) (chiPDFReal 1 σ₂) =
      (Real.log (Real.pi * σ₂ ^ 2 / 2) +
        (1 - α)⁻¹ * Real.log (σ₂ ^ 2 / (σ₂ ^ 2 + (α - 1) * σ₁ ^ 2))) / 2 := by
  set σhSq := σ₂ ^ 2 + (α - 1) * σ₁ ^ 2
  have hσ_rel : σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ) = σhSq / (σ₁ ^ 2 * σ₂ ^ 2) := by
    rw [Real.rpow_neg hσ₁.le, Real.rpow_neg hσ₂.le, Real.rpow_two, Real.rpow_two]
    dsimp only [σhSq]
    field_simp [hσ₁.ne', hσ₂.ne']
  have hσh_chi : 0 < σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ) := by
    rw [hσ_rel]
    exact div_pos hσh (mul_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂))
  rw [chi_diffRenyiCrossEntropy hα zero_lt_one hσ₁ zero_lt_one hσ₂ (by norm_num) hσh_chi,
    hσ_rel]
  have hG : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  simp only [sub_self, mul_zero, add_zero, one_mul, hG]
  have hprod : 0 < σ₁ ^ 2 * σ₂ ^ 2 := mul_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂)
  rw [Real.log_sqrt Real.pi_pos.le,
    Real.log_div (sq_pos_of_pos hσ₂).ne' hσh.ne',
    Real.log_div (mul_pos Real.pi_pos (sq_pos_of_pos hσ₂)).ne' two_ne_zero,
    Real.log_mul Real.pi_pos.ne' (sq_pos_of_pos hσ₂).ne',
    Real.log_mul (sq_pos_of_pos hσ₂).ne' (div_pos hσh hprod).ne',
    Real.log_mul (sq_pos_of_pos hσ₁).ne' (div_pos hσh hprod).ne',
    Real.log_mul two_ne_zero (div_pos hσh hprod).ne',
    Real.log_div hσh.ne' hprod.ne',
    Real.log_mul (sq_pos_of_pos hσ₁).ne' (sq_pos_of_pos hσ₂).ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Half-Normal distributions
`χ(1, σ₁)` and `χ(1, σ₂)` (`\label{RenNatTable}`, Row 10). -/
theorem halfNormal_diffNaturalRenyiCrossEntropy {α σ₁ σ₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσα : 0 < α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2) :
    diffNaturalRenyiCrossEntropy α (chiPDFReal 1 σ₁) (chiPDFReal 1 σ₂) =
      (Real.log (Real.pi * σ₂ ^ 2 / 2) +
        (1 - α)⁻¹ * Real.log ((α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2) / (α * σ₂ ^ 2))) / 2 := by
  set σαSq := α * σ₂ ^ 2 + (1 - α) * σ₁ ^ 2
  have hσ_rel : α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ) = σαSq / (σ₁ ^ 2 * σ₂ ^ 2) := by
    rw [Real.rpow_neg hσ₁.le, Real.rpow_neg hσ₂.le, Real.rpow_two, Real.rpow_two]
    dsimp only [σαSq]
    field_simp [hσ₁.ne', hσ₂.ne']
  have hσα_chi : 0 < α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ) := by
    rw [hσ_rel]
    exact div_pos hσα (mul_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂))
  have hkα : 0 < α * 1 + (1 - α) * 1 := by linarith
  rw [chi_diffNaturalRenyiCrossEntropy hα0 hα zero_lt_one hσ₁ zero_lt_one hσ₂
    hkα hσα_chi (by norm_num), hσ_rel]
  have hG : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hk1 : (α * 1 + (1 - α) * 1) / 2 = 1 / 2 := by ring
  rw [hk1]
  simp only [sub_self, mul_zero, zero_add, one_mul, mul_one, hG]
  have hprod : 0 < σ₁ ^ 2 * σ₂ ^ 2 := mul_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂)
  rw [Real.log_sqrt Real.pi_pos.le,
    Real.log_div hσα.ne' (mul_pos hα0 (sq_pos_of_pos hσ₂)).ne',
    Real.log_mul hα0.ne' (sq_pos_of_pos hσ₂).ne',
    Real.log_div (mul_pos Real.pi_pos (sq_pos_of_pos hσ₂)).ne' two_ne_zero,
    Real.log_mul Real.pi_pos.ne' (sq_pos_of_pos hσ₂).ne',
    Real.log_mul two_ne_zero hα0.ne',
    Real.log_mul (sq_pos_of_pos hσ₂).ne' (div_pos hσα hprod).ne',
    Real.log_div (mul_pos (div_pos hσα hprod) (sq_pos_of_pos hσ₁)).ne' hα0.ne',
    Real.log_mul (div_pos hσα hprod).ne' (sq_pos_of_pos hσ₁).ne',
    Real.log_div hσα.ne' hprod.ne',
    Real.log_mul (sq_pos_of_pos hσ₁).ne' (sq_pos_of_pos hσ₂).ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

end HalfNormalFamily

end Papers.arxiv_2208_06983
