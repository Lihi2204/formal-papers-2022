module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction
public import PaperLib.Probability.CentralLimitTheorem.TriangularArrayCLT
public import PaperLib.Probability.Distributions.MultivariateStable
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic

/-!
# Appendix A: Infinitely divisible limits, multivariate stable laws, and polar tails

This module formalizes the background distributional limit theorems collected in Appendix A
(`appendixid`, lines 1765–1909) of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v1`),
connecting them directly to canonical `PaperLib` carriers (`InfDivCharacteristics`,
`infDivMeasure`, `multivariateStableMeasure`, `HasMultivariateStableTail`):

* `eq_id`: characteristic function of `infDivMeasure c` (`\eqref{eq:id}`).
* `th_clt`, `th_clt_self`: Theorem 17, i.i.d. triangular-array weak convergence
  criterion, supplied with the essential diverging row-length hypothesis `Tendsto m atTop atTop`
  (see `Papers/arxiv_2206_08065/README.md` and `ErrataCounterexamples.lean`).
* `eq_stable_strict_convolutionPower_iff`, `eq_stable_strict_scaling_iff`,
  `isStrictlyStable_of_isSymmetricSpectralMeasure`: strict stability characterizations
  (`\eqref{eq:stable}`).
* `eq_levy_symmetric`, `eq_levy_domain_of_attraction`: polar tail identity `\eqref{eq:levy}` and
  multivariate $\alpha$-stable domain-of-attraction characterization.

## Source correspondence

* Section 2 (`sec2`, lines 233–235): `charFun_multivariateStableMeasure_of_isSymmetric`.
* Appendix A (`appendixid`, lines 1765–1909): `eq_id`, `th_clt`, `th_clt_self`,
  `eq_stable_strict_convolutionPower_iff`, `eq_stable_strict_scaling_iff`,
  `isStrictlyStable_of_isSymmetricSpectralMeasure`, `eq_levy_symmetric`,
  `eq_levy_domain_of_attraction`.

## Formalization notes

* Theorem 17 (`\label{th:clt}`, lines 1788–1796) omits `m_n → ∞` (`Tendsto m atTop atTop`);
  `th_clt` and `th_clt_self` supply `hm : Tendsto m atTop atTop`. See `README.md` (`## Formalization
  Notes`) and `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

/-! ### Characteristic Functions of Symmetric Stable and Infinitely Divisible Laws -/

/-- Characteristic function of a symmetric centered `k`-dimensional `α`-stable law
`\text{St}_k(\alpha, \Gamma)` (`FFP_ntk.tex`, lines 232–235). -/
theorem charFun_multivariateStableMeasure_of_isSymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsSymmetricAmbientSpectralMeasure Γ)
    (z : E) :
    charFun (multivariateStableMeasure α Γ) z =
      Complex.exp (-(∫ s, |⟪z, s⟫_ℝ| ^ α ∂Γ : ℝ)) := by
  rw [charFun_multivariateStableMeasure hα hΓ.isAmbientSpectralMeasure z,
    multivariateStableExponent_of_isSymmetric hα.1 hΓ z]

/-- **Equation `\eqref{eq:id}`** (`FFP_ntk.tex`, lines 1768–1772): characteristic function
representation `E[exp(i ⟪u, ξ⟫)] = exp(ψ(u))` of `infDivMeasure c`. -/
theorem eq_id {k : ℕ} (c : InfDivCharacteristics k) (u : EuclideanSpace ℝ (Fin k)) :
    charFun (infDivMeasure c) u = Complex.exp (infDivExponent c u) :=
  charFun_infDivMeasure c u

/-! ### Theorem 17 (`th:clt`): Triangular Array CLT Criterion -/

/-- **Theorem 17** (`FFP_ntk.tex`, lines 1788–1796, with the required diverging
row-length hypothesis `hm : Tendsto m atTop atTop`): an i.i.d. array `ξ n j` converges in
distribution to `infDivMeasure c` if and only if the vague convergence away from `0`, truncated
covariance, and truncated drift conditions hold at a continuity radius `h > 0`. -/
theorem th_clt {k : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ξ : ∀ n, Fin (m n) → Ω n → EuclideanSpace ℝ (Fin k)}
    (hξ_meas : ∀ n j, AEMeasurable (ξ n j) (P n))
    (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin k))) [∀ n, IsProbabilityMeasure (μs n)]
    (hξ_law : ∀ n j, (P n).map (ξ n j) = μs n)
    (c : InfDivCharacteristics k) {h : ℝ} (hh : 0 < h)
    (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), ξ n j ω) atTop id P (infDivMeasure c) ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) :=
  tendstoInDistribution_sum_iid_array_iff hm hξ_meas hξ_indep μs hξ_law c hh hcont

/-- Target random-variable formulation of Theorem 17 for any `Z` distributed as
`infDivMeasure c`, assuming `Tendsto m atTop atTop`. -/
theorem th_clt_self {k : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → EuclideanSpace ℝ (Fin k)} (hZ : AEMeasurable Z P₀)
    {c : InfDivCharacteristics k} (hc : P₀.map Z = infDivMeasure c)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ξ : ∀ n, Fin (m n) → Ω n → EuclideanSpace ℝ (Fin k)}
    (hξ_meas : ∀ n j, AEMeasurable (ξ n j) (P n))
    (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    (μs : ℕ → Measure (EuclideanSpace ℝ (Fin k))) [∀ n, IsProbabilityMeasure (μs n)]
    (hξ_law : ∀ n j, (P n).map (ξ n j) = μs n)
    {h : ℝ} (hh : 0 < h) (hcont : c.levyMeasure {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ ∑ j : Fin (m n), ξ n j ω) atTop Z P P₀ ↔
      TendstoVagueAwayFromZero (fun n ↦ (m n : ℝ≥0∞) • μs n) c.levyMeasure ∧
      Tendsto (fun n ↦ (m n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x | ‖x‖ < h}, x i * x j ∂(μs n)) atTop (𝓝 (modifiedCov c h)) ∧
      Tendsto (fun n ↦ (m n : ℝ) • ∫ x in {x | ‖x‖ < h}, x ∂(μs n)) atTop
        (𝓝 (modifiedDrift c h)) :=
  tendstoInDistribution_sum_iid_array_self_iff hZ hc hm hξ_meas hξ_indep μs hξ_law hh hcont

/-! ### Strict Stability and Polar Domain of Attraction (`eq:stable`, `eq:levy`) -/

/-- **Equation `\eqref{eq:stable}` (convolution-power characterization of strict stability)**
(`FFP_ntk.tex`, lines 1800–1805, 1893–1902): `μ^{*n} = (n^{1/α} ·)_* μ` for all `n ≥ 1` iff
`α ≠ 1` or `∫ s dΓ(s) = 0`. -/
theorem eq_stable_strict_convolutionPower_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    (∀ n : ℕ, 1 ≤ n →
        (multivariateStableMeasure α Γ).convolutionPower n =
          (multivariateStableMeasure α Γ).map (((n : ℝ) ^ (1 / α)) • ·)) ↔
      α ≠ 1 ∨ ∫ s, s ∂Γ = 0 :=
  convolutionPower_multivariateStableMeasure_eq_map_iff hα hΓ

/-- **Two-term strict stability scaling characterization** (`FFP_ntk.tex`, lines 1798–1804):
`((a ·)_* μ) ∗ ((b ·)_* μ) = ((a^α + b^α)^{1/α} ·)_* μ` for all `a, b > 0` iff
`α ≠ 1` or `∫ s dΓ(s) = 0`. -/
theorem eq_stable_strict_scaling_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    (∀ {a b : ℝ}, 0 < a → 0 < b →
        (multivariateStableMeasure α Γ).map (a • ·) ∗
          (multivariateStableMeasure α Γ).map (b • ·) =
          (multivariateStableMeasure α Γ).map (((a ^ α + b ^ α) ^ (1 / α)) • ·)) ↔
      α ≠ 1 ∨ ∫ s, s ∂Γ = 0 :=
  isStrictlyStable_multivariateStableMeasure_iff hα hΓ

/-- Every symmetric multivariate `α`-stable vector is strictly stable (`FFP_ntk.tex`,
line 1804). -/
theorem isStrictlyStable_of_isSymmetricSpectralMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsSymmetricAmbientSpectralMeasure Γ)
    {n : ℕ} (hn : 1 ≤ n) :
    (multivariateStableMeasure α Γ).convolutionPower n =
      (multivariateStableMeasure α Γ).map (((n : ℝ) ^ (1 / α)) • ·) :=
  (convolutionPower_multivariateStableMeasure_eq_map_iff hα hΓ.isAmbientSpectralMeasure).mpr
    (Or.inr hΓ.integral_id_eq_zero) n hn

/-- **Equation `\eqref{eq:levy}` for symmetric stable vectors** (`FFP_ntk.tex`, lines 1903–1907):
a symmetric `α`-stable random vector `ξ` satisfies
`n * P(‖ξ‖ > n^{1/α} x, ξ / ‖ξ‖ ∈ A) → C_α * x^{-α} * Γ(A)` on `Γ`-continuity sets `A`. -/
theorem eq_levy_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → E}
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsSymmetricAmbientSpectralMeasure Γ)
    (hξ : HasLaw ξ (multivariateStableMeasure α Γ) P)
    {x : ℝ} (hx : 0 < x) {A : Set E} (hAm : MeasurableSet A)
    (hA : Γ (Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' A)) = 0) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * P.real {ω : Ω | (n : ℝ) ^ (1 / α) * x < ‖ξ ω‖ ∧
        (‖ξ ω‖⁻¹ • ξ ω) ∈ A})
      atTop (𝓝 (twoSidedStableTailConst α * x ^ (-α) * Γ.real A)) :=
  tendsto_nat_mul_norm_gt_inter_of_isSymmetric hα hΓ hξ hx hAm hA

/-- **Multivariate $\alpha$-stable domain-of-attraction characterization** (`FFP_ntk.tex`,
line 1908): a distribution `μ` lies in the centered domain of attraction of
`multivariateStableMeasure α Γ` if and only if it satisfies the polar tail condition
`\eqref{eq:levy}` (`HasMultivariateStableTail μ α Γ`). -/
theorem eq_levy_domain_of_attraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω) -
          stableAttractionCentering μ α Γ n)
        atTop Z P P₀ ↔
      HasMultivariateStableTail μ α Γ :=
  tendstoInDistribution_sum_inv_rpow_sub_shift_iff_hasMultivariateStableTail
    hξ_indep hξ_law hα hΓ hZ

end Papers.arxiv_2206_08065
