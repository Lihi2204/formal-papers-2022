module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v2, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Probability.Distributions.FourParamBeta
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Basic

/-!
# Fractional Brownian Motion with Random Hurst Exponent: Definitions and API

Core definitions and API lemmas for fractional Brownian motion (FBM), fractional Gaussian
noise (FGN), fractional Brownian motion with random Hurst exponent (FBMRE), and the three
Hurst exponent distributions (two-point, uniform on `[H₁, H₂]`, and beta on `(0, 1)` and
`[H₁, H₂]`) studied in Balcerek et al. (`arXiv:2206.03818v2`).

## Main declarations

* `Papers.arxiv_2206_03818.fbmPrefactor`: Mandelbrot–van Ness normalization constant `A_H`.
* `Papers.arxiv_2206_03818.mandelbrotVanNessKernel`: Mandelbrot–van Ness integration kernel.
* `Papers.arxiv_2206_03818.incompleteBetaTailIntegral`: Incomplete-beta auxiliary integral
  `I(a, H)` from Appendix A.
* `Papers.arxiv_2206_03818.fgnIncrement`: Increment process `b_H^Δ(t) = X(t + Δ) - X(t)`.
* `Papers.arxiv_2206_03818.fgnACVF`: Autocovariance function `C_H(τ, Δ)` of FGN.
* `Papers.arxiv_2206_03818.gaussianAbsMomentConst`: `q`-th absolute standard normal moment `c_q`.
* `Papers.arxiv_2206_03818.fbmrePDF`, `fbmreMoment`, `fbmreMSD`, `fbmreACVF`: Marginal PDF,
  `q`-th absolute moment, mean squared displacement, and increment autocovariance for FBMRE.
* `Papers.arxiv_2206_03818.twoPointHurstMeasure`, `uniformHurstMeasure`,
  `betaUnitHurstMeasure`, `betaIntervalHurstMeasure`: Probability laws of the random Hurst
  exponent `ℋ`.
* `Papers.arxiv_2206_03818.IsFBMRE`: Stochastic process predicate characterizing FBMRE on a
  probability space via regular conditional fractional Brownian motion laws given `ℋ`.

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v2`):
* `\label{FBM_main}` (ll. 163–175) and `\label{appA}` (ll. 858–904): `fbmPrefactor`,
  `mandelbrotVanNessKernel`, `incompleteBetaTailIntegral`.
* `\label{inc}` (l. 182) and `\label{ACVF_FGN}` (l. 188): `fgnIncrement`, `fgnACVF`.
* `\label{for1}`–`\label{for4}` (ll. 219–261): `fbmrePDF`, `fbmreMoment`, `gaussianAbsMomentConst`,
  `fbmreMSD`, `fbmreACVF`.
* `\label{two_pdf}` (l. 270), `\label{unif_pdf}` (l. 316), `\label{beta_pdf}` (l. 915), and
  Section 3.3 (ll. 375–384): `twoPointHurstMeasure`, `uniformHurstMeasure`,
  `betaUnitHurstMeasure`, `betaIntervalHurstMeasure`.

## Formalization notes

None in definitions; compiled-source statement discrepancies in Section 3.2, Section 3.3, and
Appendices A, B, and D are documented in `Papers/arxiv_2206_03818/README.md`
(`## Formalization Notes`) and proved in `PrefactorAndFGN.lean` and
`NumericalBenchmarksAndErrata.lean`.
-/

public section

namespace Papers.arxiv_2206_03818

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- Mandelbrot–van Ness normalization prefactor
`A_H = √(Γ(2H + 1) sin(π H)) / Γ(H + 1/2)` ensuring `𝔼[B_H(t)^2] = t^{2H}`. -/
@[expose]
noncomputable def fbmPrefactor (H : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) / Real.Gamma (H + 1 / 2)

/-- Unapplied definitional equation for `fbmPrefactor`. -/
theorem fbmPrefactor_def :
    fbmPrefactor = fun H ↦
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) / Real.Gamma (H + 1 / 2) :=
  rfl

/-- Applied definitional equation for `fbmPrefactor`. -/
@[simp]
theorem fbmPrefactor_apply (H : ℝ) :
    fbmPrefactor H =
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H)) / Real.Gamma (H + 1 / 2) :=
  rfl

/-- Mandelbrot–van Ness white-noise integration kernel
`K_H(t, u) = (t - u)_{+}^{H - 1/2} - (-u)_{+}^{H - 1/2}` for `t ≥ 0`. -/
@[expose]
noncomputable def mandelbrotVanNessKernel (H t u : ℝ) : ℝ :=
  if u ≤ 0 then (t - u) ^ (H - 1 / 2) - (-u) ^ (H - 1 / 2)
  else if u < t then (t - u) ^ (H - 1 / 2)
  else 0

/-- Unapplied definitional equation for `mandelbrotVanNessKernel`. -/
theorem mandelbrotVanNessKernel_def :
    mandelbrotVanNessKernel = fun H t u ↦
      if u ≤ 0 then (t - u) ^ (H - 1 / 2) - (-u) ^ (H - 1 / 2)
      else if u < t then (t - u) ^ (H - 1 / 2)
      else 0 :=
  rfl

/-- Applied definitional equation for `mandelbrotVanNessKernel`. -/
@[simp]
theorem mandelbrotVanNessKernel_apply (H t u : ℝ) :
    mandelbrotVanNessKernel H t u =
      if u ≤ 0 then (t - u) ^ (H - 1 / 2) - (-u) ^ (H - 1 / 2)
      else if u < t then (t - u) ^ (H - 1 / 2)
      else 0 :=
  rfl

/-- Auxiliary incomplete-beta integral `I(a, H) = ∫_0^a u^{2H - 1} (1 + 1/u)^{H - 1/2} du`
used in the derivation of `A_H` in Appendix A. -/
@[expose]
noncomputable def incompleteBetaTailIntegral (a H : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..a, u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2)

/-- Unapplied definitional equation for `incompleteBetaTailIntegral`. -/
theorem incompleteBetaTailIntegral_def :
    incompleteBetaTailIntegral = fun a H ↦
      ∫ u in (0 : ℝ)..a, u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2) :=
  rfl

/-- Applied definitional equation for `incompleteBetaTailIntegral`. -/
@[simp]
theorem incompleteBetaTailIntegral_apply (a H : ℝ) :
    incompleteBetaTailIntegral a H =
      ∫ u in (0 : ℝ)..a, u ^ (2 * H - 1) * (1 + 1 / u) ^ (H - 1 / 2) :=
  rfl

/-- Two-sided extension `B̃(t) = B₁(t)` for `t > 0` and `B₂(-t)` for `t ≤ 0` of ordinary
Brownian motion to the real line from two processes `B₁, B₂ : ℝ≥0 → Ω → ℝ`. -/
@[expose]
noncomputable def twoSidedBrownianExt {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if 0 < t then B₁ t.toNNReal ω else B₂ (-t).toNNReal ω

/-- Unapplied definitional equation for `twoSidedBrownianExt`. -/
theorem twoSidedBrownianExt_def {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) :
    twoSidedBrownianExt B₁ B₂ = fun t ω ↦
      if 0 < t then B₁ t.toNNReal ω else B₂ (-t).toNNReal ω :=
  rfl

/-- Applied definitional equation for `twoSidedBrownianExt`. -/
@[simp]
theorem twoSidedBrownianExt_apply {Ω : Type*} (B₁ B₂ : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    twoSidedBrownianExt B₁ B₂ t ω =
      if 0 < t then B₁ t.toNNReal ω else B₂ (-t).toNNReal ω :=
  rfl

/-- Increment process `b^Δ(t) = X(t + Δ) - X(t)` with step `Δ : ℝ≥0`. -/
@[expose]
def fgnIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Δ t : ℝ≥0) (ω : Ω) : ℝ :=
  X (t + Δ) ω - X t ω

/-- Unapplied definitional equation for `fgnIncrement`. -/
theorem fgnIncrement_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) :
    fgnIncrement X = fun Δ t ω ↦ X (t + Δ) ω - X t ω :=
  rfl

/-- Applied definitional equation for `fgnIncrement`. -/
@[simp]
theorem fgnIncrement_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Δ t : ℝ≥0) (ω : Ω) :
    fgnIncrement X Δ t ω = X (t + Δ) ω - X t ω :=
  rfl

/-- Autocovariance function `C_H(τ, Δ) = (1/2) * ((τ + Δ)^{2H} + |τ - Δ|^{2H} - 2 τ^{2H})` of
fractional Gaussian noise with Hurst exponent `H`, lag `τ`, and step `Δ`. -/
@[expose]
noncomputable def fgnACVF (H τ Δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((τ + Δ) ^ (2 * H) + |τ - Δ| ^ (2 * H) - 2 * τ ^ (2 * H))

/-- Unapplied definitional equation for `fgnACVF`. -/
theorem fgnACVF_def :
    fgnACVF = fun H τ Δ ↦
      (1 / 2 : ℝ) * ((τ + Δ) ^ (2 * H) + |τ - Δ| ^ (2 * H) - 2 * τ ^ (2 * H)) :=
  rfl

/-- Applied definitional equation for `fgnACVF`. -/
@[simp]
theorem fgnACVF_apply (H τ Δ : ℝ) :
    fgnACVF H τ Δ =
      (1 / 2 : ℝ) * ((τ + Δ) ^ (2 * H) + |τ - Δ| ^ (2 * H) - 2 * τ ^ (2 * H)) :=
  rfl

/-- `q`-th absolute moment constant `c_q = 2^{q/2} Γ((q + 1)/2) / √π` of a standard normal
random variable `Z ~ 𝒩(0, 1)`. -/
@[expose]
noncomputable def gaussianAbsMomentConst (q : ℝ) : ℝ :=
  (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi

/-- Unapplied definitional equation for `gaussianAbsMomentConst`. -/
theorem gaussianAbsMomentConst_def :
    gaussianAbsMomentConst = fun q ↦
      (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi :=
  rfl

/-- Applied definitional equation for `gaussianAbsMomentConst`. -/
@[simp]
theorem gaussianAbsMomentConst_apply (q : ℝ) :
    gaussianAbsMomentConst q =
      (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi :=
  rfl

/-- Cumulative distribution function `Φ(x) = ∫_{-∞}^x (2π)^{-1/2} exp(-u^2 / 2) du` of the
standard normal distribution `𝒩(0, 1)`. -/
@[expose]
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ u in Set.Iic x, gaussianPDFReal 0 1 u

/-- Unapplied definitional equation for `stdNormalCDF`. -/
theorem stdNormalCDF_def :
    stdNormalCDF = fun x ↦ ∫ u in Set.Iic x, gaussianPDFReal 0 1 u :=
  rfl

/-- Applied definitional equation for `stdNormalCDF`. -/
@[simp]
theorem stdNormalCDF_apply (x : ℝ) :
    stdNormalCDF x = ∫ u in Set.Iic x, gaussianPDFReal 0 1 u :=
  rfl

/-- Marginal probability density function `f_{B_ℋ}(x, t)` of FBMRE at position `x` and time
`t > 0` for a Hurst exponent law `μ` on `(0, 1)`. -/
@[expose]
noncomputable def fbmrePDF (μ : Measure ℝ) (x t : ℝ) : ℝ :=
  ∫ h, gaussianPDFReal 0 ((t ^ (2 * h)).toNNReal) x ∂μ

/-- Unapplied definitional equation for `fbmrePDF`. -/
theorem fbmrePDF_def (μ : Measure ℝ) :
    fbmrePDF μ = fun x t ↦ ∫ h, gaussianPDFReal 0 ((t ^ (2 * h)).toNNReal) x ∂μ :=
  rfl

/-- Applied definitional equation for `fbmrePDF`. -/
@[simp]
theorem fbmrePDF_apply (μ : Measure ℝ) (x t : ℝ) :
    fbmrePDF μ x t = ∫ h, gaussianPDFReal 0 ((t ^ (2 * h)).toNNReal) x ∂μ :=
  rfl

/-- `q`-th absolute moment `𝔼[|B_ℋ(t)|^q] = c_q M_ℋ(q log t)` of FBMRE at time `t > 0` for a
Hurst exponent law `μ` on `(0, 1)`. -/
@[expose]
noncomputable def fbmreMoment (μ : Measure ℝ) (q t : ℝ) : ℝ :=
  gaussianAbsMomentConst q * mgf id μ (q * Real.log t)

/-- Unapplied definitional equation for `fbmreMoment`. -/
theorem fbmreMoment_def (μ : Measure ℝ) :
    fbmreMoment μ = fun q t ↦
      gaussianAbsMomentConst q * mgf id μ (q * Real.log t) :=
  rfl

/-- Applied definitional equation for `fbmreMoment`. -/
@[simp]
theorem fbmreMoment_apply (μ : Measure ℝ) (q t : ℝ) :
    fbmreMoment μ q t =
      gaussianAbsMomentConst q * mgf id μ (q * Real.log t) :=
  rfl

/-- Mean squared displacement `𝔼[B_ℋ(t)^2] = M_ℋ(2 log t)` of FBMRE at time `t > 0` for a Hurst
exponent law `μ` on `(0, 1)`. -/
@[expose]
noncomputable def fbmreMSD (μ : Measure ℝ) (t : ℝ) : ℝ :=
  mgf id μ (2 * Real.log t)

/-- Unapplied definitional equation for `fbmreMSD`. -/
theorem fbmreMSD_def (μ : Measure ℝ) :
    fbmreMSD μ = fun t ↦ mgf id μ (2 * Real.log t) :=
  rfl

/-- Applied definitional equation for `fbmreMSD`. -/
@[simp]
theorem fbmreMSD_apply (μ : Measure ℝ) (t : ℝ) :
    fbmreMSD μ t = mgf id μ (2 * Real.log t) :=
  rfl

/-- Autocovariance function `C_ℋ(τ, Δ) = ∫ C_h(τ, Δ) dμ(h)` of the FBMRE increment process
`b_ℋ^Δ` at lag `τ` and time step `Δ`. -/
@[expose]
noncomputable def fbmreACVF (μ : Measure ℝ) (τ Δ : ℝ) : ℝ :=
  ∫ h, fgnACVF h τ Δ ∂μ

/-- Unapplied definitional equation for `fbmreACVF`. -/
theorem fbmreACVF_def (μ : Measure ℝ) :
    fbmreACVF μ = fun τ Δ ↦ ∫ h, fgnACVF h τ Δ ∂μ :=
  rfl

/-- Applied definitional equation for `fbmreACVF`. -/
@[simp]
theorem fbmreACVF_apply (μ : Measure ℝ) (τ Δ : ℝ) :
    fbmreACVF μ τ Δ = ∫ h, fgnACVF h τ Δ ∂μ :=
  rfl

/-- Two-point probability measure `p δ_{H₁} + (1 - p) δ_{H₂}` for `0 < H₁ < H₂ < 1` and
`p ∈ (0, 1)`. -/
@[expose]
noncomputable def twoPointHurstMeasure (H₁ H₂ p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac H₁ + ENNReal.ofReal (1 - p) • Measure.dirac H₂

/-- Unapplied definitional equation for `twoPointHurstMeasure`. -/
theorem twoPointHurstMeasure_def :
    twoPointHurstMeasure = fun H₁ H₂ p ↦
      ENNReal.ofReal p • Measure.dirac H₁ + ENNReal.ofReal (1 - p) • Measure.dirac H₂ :=
  rfl

/-- Applied definitional equation for `twoPointHurstMeasure`. -/
@[simp]
theorem twoPointHurstMeasure_apply (H₁ H₂ p : ℝ) :
    twoPointHurstMeasure H₁ H₂ p =
      ENNReal.ofReal p • Measure.dirac H₁ + ENNReal.ofReal (1 - p) • Measure.dirac H₂ :=
  rfl

/-- Probability density function `f_ℋ(h) = 1_{[H₁, H₂]}(h) / (H₂ - H₁)` of the uniform
distribution on `[H₁, H₂]`. -/
@[expose]
noncomputable def uniformHurstPDF (H₁ H₂ h : ℝ) : ℝ :=
  Set.indicator (Set.Icc H₁ H₂) (fun _ ↦ (H₂ - H₁)⁻¹) h

/-- Unapplied definitional equation for `uniformHurstPDF`. -/
theorem uniformHurstPDF_def :
    uniformHurstPDF = fun H₁ H₂ h ↦ Set.indicator (Set.Icc H₁ H₂) (fun _ ↦ (H₂ - H₁)⁻¹) h :=
  rfl

/-- Applied definitional equation for `uniformHurstPDF`. -/
@[simp]
theorem uniformHurstPDF_apply (H₁ H₂ h : ℝ) :
    uniformHurstPDF H₁ H₂ h = Set.indicator (Set.Icc H₁ H₂) (fun _ ↦ (H₂ - H₁)⁻¹) h :=
  rfl

/-- Uniform probability measure on `[H₁, H₂]`. -/
@[expose]
noncomputable def uniformHurstMeasure (H₁ H₂ : ℝ) : Measure ℝ :=
  volume.withDensity (fun h ↦ ENNReal.ofReal (uniformHurstPDF H₁ H₂ h))

/-- Unapplied definitional equation for `uniformHurstMeasure`. -/
theorem uniformHurstMeasure_def :
    uniformHurstMeasure = fun H₁ H₂ ↦
      volume.withDensity (fun h ↦ ENNReal.ofReal (uniformHurstPDF H₁ H₂ h)) :=
  rfl

/-- Applied definitional equation for `uniformHurstMeasure`. -/
@[simp]
theorem uniformHurstMeasure_apply (H₁ H₂ : ℝ) :
    uniformHurstMeasure H₁ H₂ =
      volume.withDensity (fun h ↦ ENNReal.ofReal (uniformHurstPDF H₁ H₂ h)) :=
  rfl

/-- Probability density function `f_{ℋ₁}(h) = h^{α - 1} (1 - h)^{β - 1} / B(α, β) 1_{(0, 1)}(h)`
of the Beta distribution on `(0, 1)` with parameters `α, β > 0`, matching `betaPDFReal α β`. -/
@[expose]
noncomputable def betaUnitHurstPDF (α β h : ℝ) : ℝ :=
  betaPDFReal α β h

/-- Unapplied definitional equation for `betaUnitHurstPDF`. -/
theorem betaUnitHurstPDF_def :
    betaUnitHurstPDF = betaPDFReal :=
  rfl

/-- Applied definitional equation for `betaUnitHurstPDF`. -/
@[simp]
theorem betaUnitHurstPDF_apply (α β h : ℝ) :
    betaUnitHurstPDF α β h = betaPDFReal α β h :=
  rfl

/-- Beta probability measure on `(0, 1)` with shape parameters `α, β > 0`, defined directly on the
canonical `ProbabilityTheory.betaMeasure α β` carrier. -/
@[expose]
noncomputable def betaUnitHurstMeasure (α β : ℝ) : Measure ℝ :=
  betaMeasure α β

/-- Unapplied definitional equation for `betaUnitHurstMeasure`. -/
theorem betaUnitHurstMeasure_def :
    betaUnitHurstMeasure = betaMeasure :=
  rfl

/-- Applied definitional equation for `betaUnitHurstMeasure`. -/
@[simp]
theorem betaUnitHurstMeasure_apply (α β : ℝ) :
    betaUnitHurstMeasure α β = betaMeasure α β :=
  rfl

/-- Probability density function
`f_ℋ(h) = (h - H₁)^{α - 1} (H₂ - h)^{β - 1} / (B(α, β) (H₂ - H₁)^{α + β - 1}) 1_{(H₁, H₂)}(h)`
of the scaled Beta distribution on `(H₁, H₂)`. -/
@[expose]
noncomputable def betaIntervalHurstPDF (H₁ H₂ α β h : ℝ) : ℝ :=
  Set.indicator (Set.Ioo H₁ H₂)
    (fun u ↦ (u - H₁) ^ (α - 1) * (H₂ - u) ^ (β - 1) /
      (beta α β * (H₂ - H₁) ^ (α + β - 1))) h

/-- Unapplied definitional equation for `betaIntervalHurstPDF`. -/
theorem betaIntervalHurstPDF_def :
    betaIntervalHurstPDF = fun H₁ H₂ α β h ↦
      Set.indicator (Set.Ioo H₁ H₂)
        (fun u ↦ (u - H₁) ^ (α - 1) * (H₂ - u) ^ (β - 1) /
          (beta α β * (H₂ - H₁) ^ (α + β - 1))) h :=
  rfl

/-- Applied definitional equation for `betaIntervalHurstPDF`. -/
@[simp]
theorem betaIntervalHurstPDF_apply (H₁ H₂ α β h : ℝ) :
    betaIntervalHurstPDF H₁ H₂ α β h =
      Set.indicator (Set.Ioo H₁ H₂)
        (fun u ↦ (u - H₁) ^ (α - 1) * (H₂ - u) ^ (β - 1) /
          (beta α β * (H₂ - H₁) ^ (α + β - 1))) h :=
  rfl

/-- Scaled Beta probability measure on `[H₁, H₂]` with shape parameters `α, β > 0`, defined on the
canonical `ProbabilityTheory.fourParamBetaMeasure α β H₁ H₂` carrier
`(betaMeasure α β).map (fun x ↦ H₁ + (H₂ - H₁) * x)`. -/
@[expose]
noncomputable def betaIntervalHurstMeasure (H₁ H₂ α β : ℝ) : Measure ℝ :=
  fourParamBetaMeasure α β H₁ H₂

/-- Unapplied definitional equation for `betaIntervalHurstMeasure`. -/
theorem betaIntervalHurstMeasure_def :
    betaIntervalHurstMeasure = fun H₁ H₂ α β ↦ fourParamBetaMeasure α β H₁ H₂ :=
  rfl

/-- Applied definitional equation for `betaIntervalHurstMeasure`. -/
@[simp]
theorem betaIntervalHurstMeasure_apply (H₁ H₂ α β : ℝ) :
    betaIntervalHurstMeasure H₁ H₂ α β = fourParamBetaMeasure α β H₁ H₂ :=
  rfl

/-- Predicate stating that `{X(t), t ≥ 0}` on `(Ω, P)` is a fractional Brownian motion with
random Hurst exponent `H : Ω → ℝ` supported on `(0, 1)`: `H` is measurable with law supported
on `(0, 1)`, sample paths `t ↦ X t ω` are continuous, and there exists a Markov kernel
`κ : Kernel ℝ C(ℝ≥0, ℝ)` on continuous path space such that the joint law of `(H, X)` is
`(P.map H) ⊗ₘ κ` and for `(P.map H)`-almost every `h`, the canonical coordinate process under
`κ h` is a fractional Brownian motion with Hurst exponent `h`. -/
structure IsFBMRE {Ω : Type*} {mΩ : MeasurableSpace Ω} (H : Ω → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The random Hurst exponent `H` is measurable. -/
  measurable_hurst : Measurable H
  /-- Almost surely `0 < H ω < 1`. -/
  hurst_mem_Ioo : ∀ᵐ ω ∂P, H ω ∈ Set.Ioo (0 : ℝ) 1
  /-- Each time evaluation `X t` is measurable. -/
  measurable_process : ∀ t : ℝ≥0, Measurable (X t)
  /-- Every sample path `t ↦ X t ω` is continuous on `ℝ≥0`. -/
  continuous_paths : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X t ω)
  /-- Regular conditional continuous-path law `κ` given `H` whose fibers are fractional Brownian
  motions. -/
  exists_condKernel : ∃ κ : Kernel ℝ C(ℝ≥0, ℝ),
    IsMarkovKernel κ ∧
    P.map (fun ω ↦ (H ω, ContinuousMap.mk (fun t ↦ X t ω) (continuous_paths ω))) =
      (P.map H) ⊗ₘ κ ∧
    ∀ᵐ h ∂(P.map H), IsFractionalBrownianMotion h (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t) (κ h)

end Papers.arxiv_2206_03818
