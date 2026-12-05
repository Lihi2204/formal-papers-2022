module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Gamma

/-!
# Core Definitions for Design and Structure Dependent (DSD) Priors

Defines the distributions, sampling variances, hypergeometric continuations, Box approximation
parameters, DSD prior density, and Ruben quadratic-form series used in the formalization of
Gardini, Greco, and Trivisano (arXiv:2212.09544v1).

## Main declarations

* `b2Measure`, `b2PDFReal`, `b2PDF`: Beta distribution of the second kind `B2(b, p, q)`,
  realized on canonical `ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 b`.
* `centeringMatrix`, `samplingVariance`, `samplingCovariance`: centering matrix `M` and
  `(n - 1)`-normalized sampling variance/covariance tied to `unbiasedSampleVariance`.
* `hypergeometric2F0Neg`, `twoF0PDFReal`, `twoF0PDF`, `twoF0Measure`: Borel/Tricomi `₂F₀`
  evaluation and the `₂ℱ₀` Gamma-B2 mixture distribution.
* `gaussHypergeomNeg`, `dsdNormConst`, `dsdPDFReal`, `dsdPDF`, `dsdMeasure`: Pfaff-continued
  `₂F₁` on `(-∞, 1)` and the Design and Structure Dependent (DSD) prior density and measure.
* `boxTildeAlpha`, `boxTildeBeta`: Box (1954) two-moment Gamma approximation parameters.
* `rubenG`, `rubenCoeff`, `rubenPDFReal`: Ruben (1962) infinite Gamma-series density for
  positive-definite Gaussian quadratic forms.

## Source correspondence

* `2_latent_gaussian_models.tex`, Section 2.1 (`\label{sec:B2}`, `\eqref{eq:b2}`).
* `3_Balanced_priors.tex`, Sections 3.1–3.3 (`\eqref{eq:var_nu}`, Proposition `\ref{prop:2f0}`,
  `\eqref{eq:tildes}`, Theorem `\ref{thm:balpri}`, `\eqref{eq:dens_balpri}`).
* `appendices.tex`, Appendix B.

## Formalization notes

See `Papers/arxiv_2212_09544/README.md#formalization-notes` for documented statement
discrepancies (including the `Γ(p + q)` normalizing constant in Proposition `\ref{prop:2f0}` and
the corrected recurrence `g_k = ∑_i (1 - ρ / λ_i)^k` in Appendix B).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open MeasureTheory Set
open scoped ENNReal

/-! ### Beta distribution of the second kind (B2) -/

/-- The Beta distribution of the second kind `B2(b, p, q)` with scale `b > 0` and shape
parameters `p, q > 0`, defined directly on canonical `generalizedBetaPrimeMeasure p q 1 b`. -/
def b2Measure (b p q : ℝ) : Measure ℝ :=
  ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 b

/-- Real-valued Lebesgue density of `B2(b, p, q)`. -/
def b2PDFReal (b p q s : ℝ) : ℝ :=
  ProbabilityTheory.generalizedBetaPrimePDFReal p q 1 b s

/-- Extended-nonnegative Lebesgue density of `B2(b, p, q)`. -/
def b2PDF (b p q s : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.generalizedBetaPrimePDF p q 1 b s

/-- Definitional unfolding of `b2Measure`. -/
lemma b2Measure_def (b p q : ℝ) :
    b2Measure b p q = ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 b := by rfl

/-- Definitional unfolding of `b2PDFReal`. -/
lemma b2PDFReal_def (b p q s : ℝ) :
    b2PDFReal b p q s = ProbabilityTheory.generalizedBetaPrimePDFReal p q 1 b s := by rfl

/-- Definitional unfolding of `b2PDF`. -/
lemma b2PDF_def (b p q s : ℝ) :
    b2PDF b p q s = ProbabilityTheory.generalizedBetaPrimePDF p q 1 b s := by rfl

/-- The `ℝ≥0∞`-valued B2 density is `ENNReal.ofReal` of `b2PDFReal`. -/
lemma b2PDF_eq_ofReal (b p q s : ℝ) :
    b2PDF b p q s = ENNReal.ofReal (b2PDFReal b p q s) := by rfl

/-- `b2PDFReal` is everywhere nonnegative. -/
lemma b2PDFReal_nonneg (b p q s : ℝ) : 0 ≤ b2PDFReal b p q s :=
  ProbabilityTheory.generalizedBetaPrimePDFReal_nonneg p q 1 b s

/-- `b2PDFReal` vanishes for `s ≤ 0`. -/
@[simp]
lemma b2PDFReal_of_nonpos {s : ℝ} (hs : s ≤ 0) (b p q : ℝ) :
    b2PDFReal b p q s = 0 :=
  ProbabilityTheory.generalizedBetaPrimePDFReal_of_nonpos hs p q 1 b

/-- `b2PDF` vanishes for `s ≤ 0`. -/
@[simp]
lemma b2PDF_of_nonpos {s : ℝ} (hs : s ≤ 0) (b p q : ℝ) :
    b2PDF b p q s = 0 :=
  ProbabilityTheory.generalizedBetaPrimePDF_of_nonpos hs p q 1 b

/-- Outside the positive parameter orthant, `b2Measure` vanishes. -/
@[simp]
lemma b2Measure_of_not_pos {b p q : ℝ} (h : ¬ (0 < b ∧ 0 < p ∧ 0 < q)) :
    b2Measure b p q = 0 := by
  rw [b2Measure_def]
  refine ProbabilityTheory.generalizedBetaPrimeMeasure_of_not_pos ?_
  intro ⟨hp, hq, _, hb⟩
  exact h ⟨hb, hp, hq⟩

/-- Measurability of `b2PDFReal b p q`. -/
lemma measurable_b2PDFReal (b p q : ℝ) : Measurable (b2PDFReal b p q) :=
  ProbabilityTheory.measurable_generalizedBetaPrimePDFReal p q 1 b

/-- Measurability of `b2PDF b p q`. -/
lemma measurable_b2PDF (b p q : ℝ) : Measurable (b2PDF b p q) :=
  ProbabilityTheory.measurable_generalizedBetaPrimePDF p q 1 b

/-- `b2Measure b p q` equals Lebesgue measure with density `b2PDF b p q`. -/
lemma b2Measure_eq_withDensity (b p q : ℝ) :
    b2Measure b p q = volume.withDensity (b2PDF b p q) :=
  ProbabilityTheory.generalizedBetaPrimeMeasure_eq_withDensity p q 1 b

/-! ### Centering matrix and sampling variance/covariance -/

/-- The `n × n` centering matrix `M = I - n⁻¹ 1 1ᵀ`. For empty index types, `n⁻¹ = 0` so
`M = 1`. -/
def centeringMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `centeringMatrix`. -/
lemma centeringMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    centeringMatrix ι = 1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1) := by rfl

/-- Entrywise evaluation of `centeringMatrix`. -/
@[simp]
lemma centeringMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    centeringMatrix ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- The `(n - 1)`-normalized sampling variance `V_ν = (n - 1)⁻¹ ∑ (ν_i - ν̄)^2` of a vector
`ν : ι → ℝ`, defined directly as `ProbabilityTheory.unbiasedSampleVariance ν`. -/
def samplingVariance {ι : Type*} [Fintype ι] (ν : ι → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance ν

/-- Definitional unfolding of `samplingVariance`. -/
lemma samplingVariance_def {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    samplingVariance ν = ProbabilityTheory.unbiasedSampleVariance ν := by rfl

/-- `samplingVariance` is always nonnegative. -/
@[simp]
lemma samplingVariance_nonneg {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    0 ≤ samplingVariance ν :=
  ProbabilityTheory.unbiasedSampleVariance_nonneg ν

/-- `samplingVariance` of a constant vector is zero. -/
@[simp]
lemma samplingVariance_const {ι : Type*} [Fintype ι] (c : ℝ) :
    samplingVariance (fun _ : ι ↦ c) = 0 :=
  ProbabilityTheory.unbiasedSampleVariance_const c

/-- Negating a vector leaves `samplingVariance` unchanged. -/
@[simp]
lemma samplingVariance_neg {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    samplingVariance (-ν) = samplingVariance ν :=
  ProbabilityTheory.unbiasedSampleVariance_neg ν

/-- Scaling a vector multiplies `samplingVariance` by the squared scalar. -/
@[simp]
lemma samplingVariance_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (ν : ι → ℝ) :
    samplingVariance (fun i ↦ c * ν i) = c ^ 2 * samplingVariance ν :=
  ProbabilityTheory.unbiasedSampleVariance_const_mul c ν

/-- Adding a constant leaves `samplingVariance` unchanged. -/
@[simp]
lemma samplingVariance_add_const {ι : Type*} [Fintype ι] (ν : ι → ℝ) (c : ℝ) :
    samplingVariance (fun i ↦ ν i + c) = samplingVariance ν :=
  ProbabilityTheory.unbiasedSampleVariance_add_const ν c

/-- Measurability of `samplingVariance`. -/
lemma measurable_samplingVariance {ι : Type*} [Fintype ι] :
    Measurable (samplingVariance : (ι → ℝ) → ℝ) :=
  ProbabilityTheory.measurable_unbiasedSampleVariance

/-- The `(n - 1)`-normalized sampling covariance `C_{ν₁, ν₂} = (n - 1)⁻¹ ν₁ᵀ M ν₂`,
tied to `ProbabilityTheory.sampleCovariance`. -/
def samplingCovariance {ι : Type*} [Fintype ι] (ν₁ ν₂ : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
    ProbabilityTheory.sampleCovariance ν₁ ν₂

/-- Definitional unfolding of `samplingCovariance`. -/
lemma samplingCovariance_def {ι : Type*} [Fintype ι] (ν₁ ν₂ : ι → ℝ) :
    samplingCovariance ν₁ ν₂ =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        ProbabilityTheory.sampleCovariance ν₁ ν₂ := by rfl

/-- Symmetry of `samplingCovariance`. -/
lemma samplingCovariance_comm {ι : Type*} [Fintype ι] (ν₁ ν₂ : ι → ℝ) :
    samplingCovariance ν₁ ν₂ = samplingCovariance ν₂ ν₁ := by
  simp only [samplingCovariance_def, ProbabilityTheory.sampleCovariance_comm]

/-- Self-covariance equals `samplingVariance`. -/
lemma samplingCovariance_self {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    samplingCovariance ν ν = samplingVariance ν := by
  rw [samplingCovariance_def, ProbabilityTheory.sampleCovariance_self, samplingVariance_def,
    ProbabilityTheory.unbiasedSampleVariance_eq_div_mul_sampleVariance]

/-! ### Confluent `₂F₀`, `₂ℱ₀` mixture distribution, and Box approximation -/

/-- Analytic evaluation of the generalized hypergeometric function `₂F₀(a, b; -; x)` on
`(-∞, 0]` via Tricomi's confluent hypergeometric function `Complex.kummerU`:
for `x < 0`, `₂F₀(a, b; -; x) = (-x) ^ (-a) * Re(U(a, 1 + a - b, -x⁻¹))`, and `1` at `0`. -/
def hypergeometric2F0Neg (a b x : ℝ) : ℝ :=
  if x < 0 then
    (-x) ^ (-a) * (Complex.kummerU (a : ℂ) ((1 + a - b : ℝ) : ℂ) ((-x⁻¹ : ℝ) : ℂ)).re
  else if x = 0 then 1 else 0

/-- Definitional unfolding of `hypergeometric2F0Neg`. -/
lemma hypergeometric2F0Neg_def (a b x : ℝ) :
    hypergeometric2F0Neg a b x =
      if x < 0 then
        (-x) ^ (-a) * (Complex.kummerU (a : ℂ) ((1 + a - b : ℝ) : ℂ) ((-x⁻¹ : ℝ) : ℂ)).re
      else if x = 0 then 1 else 0 := by rfl

/-- Evaluation of `hypergeometric2F0Neg` on negative arguments `x < 0`. -/
@[simp]
lemma hypergeometric2F0Neg_of_neg (a b : ℝ) {x : ℝ} (hx : x < 0) :
    hypergeometric2F0Neg a b x =
      (-x) ^ (-a) * (Complex.kummerU (a : ℂ) ((1 + a - b : ℝ) : ℂ) ((-x⁻¹ : ℝ) : ℂ)).re := by
  rw [hypergeometric2F0Neg_def, ite_eq_left hx]

/-- `hypergeometric2F0Neg` evaluates to `1` at `0`. -/
@[simp]
lemma hypergeometric2F0Neg_zero (a b : ℝ) : hypergeometric2F0Neg a b 0 = 1 := by
  simp [hypergeometric2F0Neg_def]

/-- Real-valued Lebesgue density of the `₂ℱ₀(α, scale, p, q)` distribution (with `scale = β / b`
in the Gamma–B2 mixture `X | y ~ Gamma(α, β / y)`, `Y ~ B2(b, p, q)`). Expressed directly via
Tricomi's `Complex.kummerU` with the exact normalizing factor `Γ(p + q)`. -/
def twoF0PDFReal (α scale p q x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q ∧ 0 < x then
    scale * (Real.Gamma (α + q) * Real.Gamma (p + q) /
      (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
      (x * scale) ^ (α - 1) *
      (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((x * scale : ℝ) : ℂ)).re
  else 0

/-- Extended-nonnegative Lebesgue density of `₂ℱ₀(α, scale, p, q)`. -/
def twoF0PDF (α scale p q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (twoF0PDFReal α scale p q x)

/-- Probability measure of `₂ℱ₀(α, scale, p, q)` (totalized to `0` if any parameter is `≤ 0`). -/
def twoF0Measure (α scale p q : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q then
    volume.withDensity (twoF0PDF α scale p q)
  else 0

/-- Definitional unfolding of `twoF0PDFReal`. -/
lemma twoF0PDFReal_def (α scale p q x : ℝ) :
    twoF0PDFReal α scale p q x =
      if 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q ∧ 0 < x then
        scale * (Real.Gamma (α + q) * Real.Gamma (p + q) /
          (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
          (x * scale) ^ (α - 1) *
          (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((x * scale : ℝ) : ℂ)).re
      else 0 := by rfl

/-- Definitional unfolding of `twoF0PDF`. -/
lemma twoF0PDF_def (α scale p q x : ℝ) :
    twoF0PDF α scale p q x = ENNReal.ofReal (twoF0PDFReal α scale p q x) := by rfl

/-- The `ℝ≥0∞`-valued `₂ℱ₀` density is `ENNReal.ofReal` of `twoF0PDFReal`. -/
lemma twoF0PDF_eq_ofReal (α scale p q x : ℝ) :
    twoF0PDF α scale p q x = ENNReal.ofReal (twoF0PDFReal α scale p q x) := by rfl

/-- Definitional unfolding of `twoF0Measure`. -/
lemma twoF0Measure_def (α scale p q : ℝ) :
    twoF0Measure α scale p q =
      if 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q then
        volume.withDensity (twoF0PDF α scale p q)
      else 0 := by rfl

/-- Closed-form evaluation of `twoF0PDFReal` at positive parameters and `0 < x`. -/
@[simp]
lemma twoF0PDFReal_of_pos {α scale p q x : ℝ} (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    twoF0PDFReal α scale p q x =
      scale * (Real.Gamma (α + q) * Real.Gamma (p + q) /
        (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
        (x * scale) ^ (α - 1) *
        (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((x * scale : ℝ) : ℂ)).re := by
  rw [twoF0PDFReal_def, ite_eq_left ⟨hα, hs, hp, hq, hx⟩]

/-- `twoF0PDFReal` vanishes for `x ≤ 0`. -/
@[simp]
lemma twoF0PDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (α scale p q : ℝ) :
    twoF0PDFReal α scale p q x = 0 := by
  rw [twoF0PDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2.2.2.2]

/-- `twoF0PDF` vanishes for `x ≤ 0`. -/
@[simp]
lemma twoF0PDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (α scale p q : ℝ) :
    twoF0PDF α scale p q x = 0 := by
  rw [twoF0PDF_eq_ofReal, twoF0PDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- `twoF0Measure` vanishes outside the positive parameter orthant. -/
@[simp]
lemma twoF0Measure_of_not_pos {α scale p q : ℝ} (h : ¬ (0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q)) :
    twoF0Measure α scale p q = 0 := by
  rw [twoF0Measure_def, ite_eq_right h]

/-- At positive parameters, `twoF0Measure` is `volume.withDensity (twoF0PDF ...)`. -/
lemma twoF0Measure_of_pos {α scale p q : ℝ} (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p)
    (hq : 0 < q) :
    twoF0Measure α scale p q = volume.withDensity (twoF0PDF α scale p q) := by
  rw [twoF0Measure_def, ite_eq_left ⟨hα, hs, hp, hq⟩]

/-- Box (1954) two-moment shape parameter `α̃ = (∑ λ_i)^2 / (2 ∑ λ_i^2)` for the Gamma
approximation to a non-negative linear combination of independent `χ²_1` variables. -/
def boxTildeAlpha {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  (∑ i, lam i) ^ 2 / (2 * ∑ i, lam i ^ 2)

/-- Box (1954) two-moment rate parameter `β̃ = ((n - 1) / 2) * (∑ λ_i / ∑ λ_i^2)`. -/
def boxTildeBeta {ι : Type*} [Fintype ι] (n : ℕ) (lam : ι → ℝ) : ℝ :=
  ((n : ℝ) - 1) / 2 * ((∑ i, lam i) / ∑ i, lam i ^ 2)

/-- Definitional unfolding of `boxTildeAlpha`. -/
lemma boxTildeAlpha_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    boxTildeAlpha lam = (∑ i, lam i) ^ 2 / (2 * ∑ i, lam i ^ 2) := by rfl

/-- Definitional unfolding of `boxTildeBeta`. -/
lemma boxTildeBeta_def {ι : Type*} [Fintype ι] (n : ℕ) (lam : ι → ℝ) :
    boxTildeBeta n lam = ((n : ℝ) - 1) / 2 * ((∑ i, lam i) / ∑ i, lam i ^ 2) := by rfl

/-! ### Gauss `₂F₁` continuation on `(-∞, 1)` and DSD prior -/

/-- Analytic continuation of Gauss's hypergeometric function `₂F₁(a, b; c; x)` to `x ∈ (-∞, 1)`
via Pfaff's transformation `(1 - x)^(-a) * ₂F₁(a, c - b; c; x / (x - 1))`, where `x / (x - 1)`
lies in `[0, 1)` whenever `x ≤ 0`. Totalized to `0` for `1 ≤ x`. -/
def gaussHypergeomNeg (a b c x : ℝ) : ℝ :=
  if x < 1 then (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) else 0

/-- Definitional unfolding of `gaussHypergeomNeg`. -/
lemma gaussHypergeomNeg_def (a b c x : ℝ) :
    gaussHypergeomNeg a b c x =
      if x < 1 then
        (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))
      else 0 := by rfl

/-- Evaluation of `gaussHypergeomNeg` on `x < 1`. -/
@[simp]
lemma gaussHypergeomNeg_of_lt_one (a b c : ℝ) {x : ℝ} (hx : x < 1) :
    gaussHypergeomNeg a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  rw [gaussHypergeomNeg_def, ite_eq_left hx]

/-- `gaussHypergeomNeg` evaluates to `1` at `0`. -/
lemma gaussHypergeomNeg_zero (a b c : ℝ) : gaussHypergeomNeg a b c 0 = 1 := by
  simp [ordinaryHypergeometric_zero]

/-- Normalizing constant `𝒦_DSD` of the DSD prior density (`\eqref{eq:dens_balpri}`). -/
def dsdNormConst (α β αTilde βTilde b p q : ℝ) : ℝ :=
  (b * βTilde / β) ^ q / ProbabilityTheory.beta p q *
    (Real.Gamma αTilde / Real.Gamma (q + αTilde)) * (Real.Gamma (q + α) / Real.Gamma α)

/-- Definitional unfolding of `dsdNormConst`. -/
lemma dsdNormConst_def (α β αTilde βTilde b p q : ℝ) :
    dsdNormConst α β αTilde βTilde b p q =
      (b * βTilde / β) ^ q / ProbabilityTheory.beta p q *
        (Real.Gamma αTilde / Real.Gamma (q + αTilde)) *
        (Real.Gamma (q + α) / Real.Gamma α) := by rfl

/-- Real-valued density formula `f_σ²^DSD(s)` of the Design and Structure Dependent (DSD) prior
(`\eqref{eq:dens_balpri}`). Intentionally omits `p ≤ αTilde` from its `if` guard so the
necessity counterexample for `p > αTilde` evaluates the actual signed formula. -/
def dsdPDFReal (α β αTilde βTilde b p q s : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < αTilde ∧ 0 < βTilde ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ 0 < s then
    dsdNormConst α β αTilde βTilde b p q * s ^ (-q - 1) *
      gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(b * βTilde / (s * β)))
  else 0

/-- Extended-nonnegative Lebesgue density of the DSD prior. -/
def dsdPDF (α β αTilde βTilde b p q s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dsdPDFReal α β αTilde βTilde b p q s)

/-- Probability measure of the DSD prior (totalized to `0` unless all parameters are positive
and `p ≤ αTilde`). -/
def dsdMeasure (α β αTilde βTilde b p q : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < αTilde ∧ 0 < βTilde ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ p ≤ αTilde then
    volume.withDensity (dsdPDF α β αTilde βTilde b p q)
  else 0

/-- Definitional unfolding of `dsdPDFReal`. -/
lemma dsdPDFReal_def (α β αTilde βTilde b p q s : ℝ) :
    dsdPDFReal α β αTilde βTilde b p q s =
      if 0 < α ∧ 0 < β ∧ 0 < αTilde ∧ 0 < βTilde ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ 0 < s then
        dsdNormConst α β αTilde βTilde b p q * s ^ (-q - 1) *
          gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(b * βTilde / (s * β)))
      else 0 := by rfl

/-- Definitional unfolding of `dsdPDF`. -/
lemma dsdPDF_def (α β αTilde βTilde b p q s : ℝ) :
    dsdPDF α β αTilde βTilde b p q s =
      ENNReal.ofReal (dsdPDFReal α β αTilde βTilde b p q s) := by rfl

/-- The `ℝ≥0∞`-valued DSD density is `ENNReal.ofReal` of `dsdPDFReal`. -/
lemma dsdPDF_eq_ofReal (α β αTilde βTilde b p q s : ℝ) :
    dsdPDF α β αTilde βTilde b p q s =
      ENNReal.ofReal (dsdPDFReal α β αTilde βTilde b p q s) := by rfl

/-- Definitional unfolding of `dsdMeasure`. -/
lemma dsdMeasure_def (α β αTilde βTilde b p q : ℝ) :
    dsdMeasure α β αTilde βTilde b p q =
      if 0 < α ∧ 0 < β ∧ 0 < αTilde ∧ 0 < βTilde ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ p ≤ αTilde then
        volume.withDensity (dsdPDF α β αTilde βTilde b p q)
      else 0 := by rfl

/-- Closed-form evaluation of `dsdPDFReal` at positive parameters and `0 < s`. -/
@[simp]
lemma dsdPDFReal_of_pos {α β αTilde βTilde b p q s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαT : 0 < αTilde) (hβT : 0 < βTilde) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    dsdPDFReal α β αTilde βTilde b p q s =
      dsdNormConst α β αTilde βTilde b p q * s ^ (-q - 1) *
        gaussHypergeomNeg (q + α) (q + p) (q + αTilde) (-(b * βTilde / (s * β))) := by
  rw [dsdPDFReal_def, ite_eq_left ⟨hα, hβ, hαT, hβT, hb, hp, hq, hs⟩]

/-- `dsdPDFReal` vanishes for `s ≤ 0`. -/
@[simp]
lemma dsdPDFReal_of_nonpos {s : ℝ} (hs : s ≤ 0) (α β αTilde βTilde b p q : ℝ) :
    dsdPDFReal α β αTilde βTilde b p q s = 0 := by
  rw [dsdPDFReal_def, ite_eq_right fun h ↦ hs.not_gt h.2.2.2.2.2.2.2]

/-- `dsdPDF` vanishes for `s ≤ 0`. -/
@[simp]
lemma dsdPDF_of_nonpos {s : ℝ} (hs : s ≤ 0) (α β αTilde βTilde b p q : ℝ) :
    dsdPDF α β αTilde βTilde b p q s = 0 := by
  rw [dsdPDF_eq_ofReal, dsdPDFReal_of_nonpos hs, ENNReal.ofReal_zero]

/-- At positive parameters with `p ≤ αTilde`, `dsdMeasure` is `volume.withDensity (dsdPDF ...)`. -/
lemma dsdMeasure_of_pos {α β αTilde βTilde b p q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαT : 0 < αTilde) (hβT : 0 < βTilde) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hpαT : p ≤ αTilde) :
    dsdMeasure α β αTilde βTilde b p q =
      volume.withDensity (dsdPDF α β αTilde βTilde b p q) := by
  rw [dsdMeasure_def, ite_eq_left ⟨hα, hβ, hαT, hβT, hb, hp, hq, hpαT⟩]

/-! ### Ruben (1962) quadratic-form Gamma-series density -/

/-- Corrected Ruben (1962) auxiliary power sum `g_k = ∑_i (1 - ρ / λ_i)^k` (without the
spurious leading factor `k` present in the source appendix). -/
def rubenG {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin r, (1 - ρ / lam i) ^ k

/-- Definitional unfolding of `rubenG`. -/
lemma rubenG_def {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) (k : ℕ) :
    rubenG lam ρ k = ∑ i : Fin r, (1 - ρ / lam i) ^ k := by rfl

/-- Ruben (1962) recursive series coefficients `c_k` with
`c_0 = ∏_i √(ρ / λ_i)` and `c_k = (2k)⁻¹ ∑_{l < k} g_{k - l} c_l`. -/
def rubenCoeff {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) : ℕ → ℝ
  | 0 => ∏ i : Fin r, √(ρ / lam i)
  | k + 1 => (2 * ((k : ℝ) + 1))⁻¹ *
      ∑ l : Fin (k + 1), rubenG lam ρ (k + 1 - l.1) * rubenCoeff lam ρ l.1
termination_by k => k
decreasing_by exact l.isLt

/-- Base coefficient `c_0` of the Ruben (1962) series. -/
@[simp]
lemma rubenCoeff_zero {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) :
    rubenCoeff lam ρ 0 = ∏ i : Fin r, √(ρ / lam i) := by
  rw [rubenCoeff]

/-- Recursive step `c_{k+1}` of the Ruben (1962) series. -/
lemma rubenCoeff_succ {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) (k : ℕ) :
    rubenCoeff lam ρ (k + 1) = (2 * ((k : ℝ) + 1))⁻¹ *
      ∑ l : Fin (k + 1), rubenG lam ρ (k + 1 - l.1) * rubenCoeff lam ρ l.1 := by
  rw [rubenCoeff]

/-- Ruben (1962) infinite Gamma-mixture series density `f_Q(q)` for `∑_{i=1}^r λ_i χ²_1`
on `(0, ∞)`. -/
def rubenPDFReal {r : ℕ} (lam : Fin r → ℝ) (ρ q : ℝ) : ℝ :=
  if 0 < q then
    ∑' k : ℕ, rubenCoeff lam ρ k *
      ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) (2 * ρ)⁻¹ q
  else 0

/-- Definitional unfolding of `rubenPDFReal`. -/
lemma rubenPDFReal_def {r : ℕ} (lam : Fin r → ℝ) (ρ q : ℝ) :
    rubenPDFReal lam ρ q =
      if 0 < q then
        ∑' k : ℕ, rubenCoeff lam ρ k *
          ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) (2 * ρ)⁻¹ q
      else 0 := by rfl

/-- Evaluation of `rubenPDFReal` for `0 < q`. -/
@[simp]
lemma rubenPDFReal_of_pos {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) {q : ℝ} (hq : 0 < q) :
    rubenPDFReal lam ρ q =
      ∑' k : ℕ, rubenCoeff lam ρ k *
        ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) (2 * ρ)⁻¹ q := by
  rw [rubenPDFReal_def, ite_eq_left hq]

/-- `rubenPDFReal` vanishes for `q ≤ 0`. -/
@[simp]
lemma rubenPDFReal_of_nonpos {r : ℕ} (lam : Fin r → ℝ) (ρ : ℝ) {q : ℝ} (hq : q ≤ 0) :
    rubenPDFReal lam ρ q = 0 := by
  rw [rubenPDFReal_def, ite_eq_right hq.not_gt]

end Papers.arxiv_2212_09544
