module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF

/-!
# Shared Definitions for $p$-Tempered $\alpha$-Stable OU Processes and GGSM Laws

Core definitions and evaluation APIs for `arXiv:2203.00635v1` under standard Lean axioms:
generalized gamma (`GGa`) and generalized gamma scale mixture (`GGSM`) distributions, the power-law
proposal family $\ell_{\delta,\eta}$, the incomplete gamma (`IGa`) distribution and its mixing law,
the incomplete beta gamma mixture (`IBGM`) distribution and its mixing law, the difference
generalized gamma (`DGGa`) distribution, and Rosiński measures, Lévy measures, and characteristic
exponents of $d$-dimensional $p$-tempered $\alpha$-stable ($\mathrm{TS}^p_\alpha$) laws.

## Main declarations

- `Papers.arxiv_2203_00635.rpowQuot`, `Papers.arxiv_2203_00635.expQuot`,
  `Papers.arxiv_2203_00635.ibgmLogTerm`, `Papers.arxiv_2203_00635.ibgmMomentTerm`:
  removable-singularity-resolved power and logarithmic difference quotients.
- `Papers.arxiv_2203_00635.ggaPDF`, `Papers.arxiv_2203_00635.ggaMeasure`,
  `Papers.arxiv_2203_00635.ggsmPDF`, `Papers.arxiv_2203_00635.ggsmMeasure`,
  `Papers.arxiv_2203_00635.ggsmEnvelopeConst`, `Papers.arxiv_2203_00635.ggsmAcceptRatio`:
  generalized gamma laws on `TauCeti.Probability.generalizedGammaMeasure` and GGSM mixtures.
- `Papers.arxiv_2203_00635.powerMixPDF`, `Papers.arxiv_2203_00635.powerMixMeasure`,
  `Papers.arxiv_2203_00635.powerMixSampler`: power-law density $\ell_{\delta,\eta}$ and sampler.
- `Papers.arxiv_2203_00635.igaConstKStar`, `Papers.arxiv_2203_00635.igaConstK`,
  `Papers.arxiv_2203_00635.igaPDF`, `Papers.arxiv_2203_00635.igaMeasure`,
  `Papers.arxiv_2203_00635.igaMixPDF`, `Papers.arxiv_2203_00635.igaMixMeasure`:
  incomplete gamma distribution $\mathrm{IGa}(\beta,\gamma,p,\eta)$ and mixing law.
- `Papers.arxiv_2203_00635.ibgmConstCStar`, `Papers.arxiv_2203_00635.ibgmConstC`,
  `Papers.arxiv_2203_00635.ibgmPDF`, `Papers.arxiv_2203_00635.ibgmMeasure`,
  `Papers.arxiv_2203_00635.ibgmMixPDF`, `Papers.arxiv_2203_00635.ibgmMixMeasure`:
  incomplete beta gamma mixture distribution $\mathrm{IBGM}(\beta,\gamma,p,\eta)$ and mixing law.
- `Papers.arxiv_2203_00635.diffScalePDF`, `Papers.arxiv_2203_00635.dggaPDF`,
  `Papers.arxiv_2203_00635.dggaMeasure`:
  difference generalized gamma distribution $\mathrm{DGGa}$.
- `Papers.arxiv_2203_00635.rosinskiTailIntegrand`, `Papers.arxiv_2203_00635.IsRosinskiMeasure`,
  `Papers.arxiv_2203_00635.tsPsi`, `Papers.arxiv_2203_00635.tsRadialMeasure`,
  `Papers.arxiv_2203_00635.tsLevyMeasure`, `Papers.arxiv_2203_00635.tsCharExp`:
  Rosiński measure conditions, Lévy measure, and characteristic exponent for $\mathrm{TS}^p_\alpha$.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2 and §3.

## Formalization notes

None in this definitions module; see `Papers/arxiv_2203_00635/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open MeasureTheory Set
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### Removable-singularity difference quotients -/

/-- Power difference quotient $(\eta^r - 1) / r$ extended continuously at $r = 0$ by $\log \eta$. -/
def rpowQuot (η r : ℝ) : ℝ :=
  if r = 0 then Real.log η else (η ^ r - 1) / r

theorem rpowQuot_def (η r : ℝ) :
    rpowQuot η r = if r = 0 then Real.log η else (η ^ r - 1) / r := by rfl

@[simp, grind =]
theorem rpowQuot_zero (η : ℝ) : rpowQuot η 0 = Real.log η := by
  simp [rpowQuot]

theorem rpowQuot_of_ne_zero (η : ℝ) {r : ℝ} (hr : r ≠ 0) :
    rpowQuot η r = (η ^ r - 1) / r := by
  simp [rpowQuot, hr]

/-- Exponential difference quotient $(e^{\alpha t} - 1) / \alpha$ extended continuously at
$\alpha = 0$ by $t$. -/
def expQuot (t α : ℝ) : ℝ :=
  if α = 0 then t else (Real.exp (α * t) - 1) / α

theorem expQuot_def (t α : ℝ) :
    expQuot t α = if α = 0 then t else (Real.exp (α * t) - 1) / α := by rfl

@[simp, grind =]
theorem expQuot_zero (t : ℝ) : expQuot t 0 = t := by
  simp [expQuot]

theorem expQuot_of_ne_zero (t : ℝ) {α : ℝ} (hα : α ≠ 0) :
    expQuot t α = (Real.exp (α * t) - 1) / α := by
  simp [expQuot, hα]

/-- Logarithmic-power CDF kernel $(s \log y - 1 + y^{-s}) / s^2$ extended continuously at $s = 0$
by $(\log y)^2 / 2$. -/
def ibgmLogTerm (y s : ℝ) : ℝ :=
  if s = 0 then (Real.log y) ^ 2 / 2 else (s * Real.log y - 1 + y ^ (-s)) / s ^ 2

theorem ibgmLogTerm_def (y s : ℝ) :
    ibgmLogTerm y s =
      if s = 0 then (Real.log y) ^ 2 / 2 else (s * Real.log y - 1 + y ^ (-s)) / s ^ 2 := by rfl

@[simp, grind =]
theorem ibgmLogTerm_zero (y : ℝ) : ibgmLogTerm y 0 = (Real.log y) ^ 2 / 2 := by
  simp [ibgmLogTerm]

theorem ibgmLogTerm_of_ne_zero (y : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ibgmLogTerm y s = (s * Real.log y - 1 + y ^ (-s)) / s ^ 2 := by
  simp [ibgmLogTerm, hs]

/-- Moment integral kernel $\int_1^\eta \theta^{-\xi - 1}\,\mathrm{rpowQuot}(\theta, -s)\,d\theta$
in closed form, resolving removable singularities at $s = 0$, $\xi = 0$, and $s + \xi = 0$. -/
def ibgmMomentTerm (η s ξ : ℝ) : ℝ :=
  if s = 0 then
    if ξ = 0 then (Real.log η) ^ 2 / 2
    else (1 - η ^ (-ξ) * (ξ * Real.log η + 1)) / ξ ^ 2
  else (rpowQuot η (-ξ) - rpowQuot η (-s - ξ)) / s

theorem ibgmMomentTerm_def (η s ξ : ℝ) :
    ibgmMomentTerm η s ξ =
      if s = 0 then
        if ξ = 0 then (Real.log η) ^ 2 / 2
        else (1 - η ^ (-ξ) * (ξ * Real.log η + 1)) / ξ ^ 2
      else (rpowQuot η (-ξ) - rpowQuot η (-s - ξ)) / s := by rfl

@[simp, grind =]
theorem ibgmMomentTerm_zero_left (η ξ : ℝ) :
    ibgmMomentTerm η 0 ξ =
      if ξ = 0 then (Real.log η) ^ 2 / 2
      else (1 - η ^ (-ξ) * (ξ * Real.log η + 1)) / ξ ^ 2 := by
  simp [ibgmMomentTerm]

theorem ibgmMomentTerm_of_ne_zero (η : ℝ) {s ξ : ℝ} (hs : s ≠ 0) (hξ : ξ ≠ 0)
    (hsξ : -s - ξ ≠ 0) :
    ibgmMomentTerm η s ξ =
      ((1 - η ^ (-ξ)) / ξ + (1 - η ^ (-s - ξ)) / (-s - ξ)) / s := by
  rw [ibgmMomentTerm, ite_eq_right_iff.mpr fun h ↦ (hs h).elim,
    rpowQuot_of_ne_zero η (neg_ne_zero.mpr hξ), rpowQuot_of_ne_zero η hsξ]
  ring

/-! ### Generalized Gamma (`GGa`) and Generalized Gamma Scale Mixtures (`GGSM`) -/

/-- Probability density $g_{\gamma,p,\theta}(u)$ of the generalized gamma distribution
$\mathrm{GGa}(\gamma,p,\theta)$ for $\gamma, p, \theta > 0$, expressed via
`TauCeti.Probability.generalizedGammaPDFReal` with shape $\gamma / p$, power $p$, and scale
$\theta^{-1/p}$ (guarded to $0$ outside $\gamma, p, \theta > 0$). -/
def ggaPDF (γ p θ u : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < p ∧ 0 < θ then
    TauCeti.Probability.generalizedGammaPDFReal (γ / p) p (θ ^ (-1 / p)) u
  else 0

theorem ggaPDF_def (γ p θ : ℝ) :
    ggaPDF γ p θ = fun u ↦
      if 0 < γ ∧ 0 < p ∧ 0 < θ then
        TauCeti.Probability.generalizedGammaPDFReal (γ / p) p (θ ^ (-1 / p)) u
      else 0 := by rfl

@[simp, grind =]
theorem ggaPDF_apply (γ p θ u : ℝ) :
    ggaPDF γ p θ u =
      if 0 < γ ∧ 0 < p ∧ 0 < θ then
        TauCeti.Probability.generalizedGammaPDFReal (γ / p) p (θ ^ (-1 / p)) u
      else 0 := by rfl

/-- Probability measure of $\mathrm{GGa}(\gamma,p,\theta)$, defined directly via
`TauCeti.Probability.generalizedGammaMeasure` with shape $\gamma / p$, power $p$, and scale
$\theta^{-1/p}$ when $\gamma, p, \theta > 0$ (and $0$ otherwise). -/
def ggaMeasure (γ p θ : ℝ) : Measure ℝ :=
  if 0 < γ ∧ 0 < p ∧ 0 < θ then
    TauCeti.Probability.generalizedGammaMeasure (γ / p) p (θ ^ (-1 / p))
  else 0

theorem ggaMeasure_def (γ p θ : ℝ) :
    ggaMeasure γ p θ =
      if 0 < γ ∧ 0 < p ∧ 0 < θ then
        TauCeti.Probability.generalizedGammaMeasure (γ / p) p (θ ^ (-1 / p))
      else 0 := by rfl

theorem ggaMeasure_of_pos {γ p θ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ) :
    ggaMeasure γ p θ =
      TauCeti.Probability.generalizedGammaMeasure (γ / p) p (θ ^ (-1 / p)) := by
  simp [ggaMeasure, hγ, hp, hθ]

/-- Generalized gamma scale mixture (GGSM) density
$f(u) = \int_0^\infty g_{\gamma,p,\theta^p}(u)\,m(\theta)\,d\theta$. -/
def ggsmPDF (γ p : ℝ) (m : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ θ in Ioi (0 : ℝ), ggaPDF γ p (θ ^ p) u * m θ

theorem ggsmPDF_def (γ p : ℝ) (m : ℝ → ℝ) :
    ggsmPDF γ p m = fun u ↦ ∫ θ in Ioi (0 : ℝ), ggaPDF γ p (θ ^ p) u * m θ := by rfl

@[simp, grind =]
theorem ggsmPDF_apply (γ p : ℝ) (m : ℝ → ℝ) (u : ℝ) :
    ggsmPDF γ p m u = ∫ θ in Ioi (0 : ℝ), ggaPDF γ p (θ ^ p) u * m θ := by rfl

/-- Generalized gamma scale mixture (GGSM) measure on $\mathbb{R}$ with Lebesgue density
`ggsmPDF γ p m`. -/
def ggsmMeasure (γ p : ℝ) (m : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (ggsmPDF γ p m u)

theorem ggsmMeasure_def (γ p : ℝ) (m : ℝ → ℝ) :
    ggsmMeasure γ p m = volume.withDensity fun u ↦ ENNReal.ofReal (ggsmPDF γ p m u) := by rfl

/-- Rejection envelope constant $V = a^{-\gamma} \int_a^\infty \theta^\gamma m(\theta)\,d\theta$
for a GGSM mixing density $m$ supported on $[a, \infty)$. -/
def ggsmEnvelopeConst (γ a : ℝ) (m : ℝ → ℝ) : ℝ :=
  a ^ (-γ) * ∫ θ in Ioi a, θ ^ γ * m θ

theorem ggsmEnvelopeConst_def (γ a : ℝ) (m : ℝ → ℝ) :
    ggsmEnvelopeConst γ a m = a ^ (-γ) * ∫ θ in Ioi a, θ ^ γ * m θ := by rfl

@[simp, grind =]
theorem ggsmEnvelopeConst_apply (γ a : ℝ) (m : ℝ → ℝ) :
    ggsmEnvelopeConst γ a m = a ^ (-γ) * ∫ θ in Ioi a, θ ^ γ * m θ := by rfl

/-- Acceptance ratio function
$\varphi(u) = (\int_a^\infty e^{-u(\theta^p - a^p)} \theta^\gamma m(\theta)\,d\theta) /
(\int_a^\infty \theta^\gamma m(\theta)\,d\theta)$ for rejection sampling from a GGSM. -/
def ggsmAcceptRatio (γ p a : ℝ) (m : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∫ θ in Ioi a, Real.exp (-u * (θ ^ p - a ^ p)) * θ ^ γ * m θ) /
    (∫ θ in Ioi a, θ ^ γ * m θ)

theorem ggsmAcceptRatio_def (γ p a : ℝ) (m : ℝ → ℝ) :
    ggsmAcceptRatio γ p a m = fun u ↦
      (∫ θ in Ioi a, Real.exp (-u * (θ ^ p - a ^ p)) * θ ^ γ * m θ) /
        (∫ θ in Ioi a, θ ^ γ * m θ) := by rfl

@[simp, grind =]
theorem ggsmAcceptRatio_apply (γ p a : ℝ) (m : ℝ → ℝ) (u : ℝ) :
    ggsmAcceptRatio γ p a m u =
      (∫ θ in Ioi a, Real.exp (-u * (θ ^ p - a ^ p)) * θ ^ γ * m θ) /
        (∫ θ in Ioi a, θ ^ γ * m θ) := by rfl

/-! ### Power-law proposal family $\ell_{\delta,\eta}$ on $(1, \eta)$ -/

/-- Power-law probability density $\ell_{\delta,\eta}(\theta) = \frac{\delta+1}{\eta^{\delta+1}-1}
\theta^\delta$ on $(1, \eta)$ for $\delta \in \mathbb{R}$ and $\eta > 1$ (with limiting value
$(\log \eta)^{-1} \theta^{-1}$ at $\delta = -1$). -/
def powerMixPDF (δ η θ : ℝ) : ℝ :=
  if 1 < η ∧ 1 < θ ∧ θ < η then θ ^ δ / rpowQuot η (δ + 1) else 0

theorem powerMixPDF_def (δ η : ℝ) :
    powerMixPDF δ η = fun θ ↦
      if 1 < η ∧ 1 < θ ∧ θ < η then θ ^ δ / rpowQuot η (δ + 1) else 0 := by rfl

@[simp, grind =]
theorem powerMixPDF_apply (δ η θ : ℝ) :
    powerMixPDF δ η θ =
      if 1 < η ∧ 1 < θ ∧ θ < η then θ ^ δ / rpowQuot η (δ + 1) else 0 := by rfl

/-- Probability measure on $\mathbb{R}$ with Lebesgue density `powerMixPDF δ η`. -/
def powerMixMeasure (δ η : ℝ) : Measure ℝ :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (powerMixPDF δ η θ)

theorem powerMixMeasure_def (δ η : ℝ) :
    powerMixMeasure δ η = volume.withDensity fun θ ↦ ENNReal.ofReal (powerMixPDF δ η θ) := by rfl

/-- Inverse-transform map mapping $U \sim U(0,1)$ to $\ell_{\delta,\eta}$: $\eta^u$ when
$\delta = -1$, and $(1 + u(\eta^{\delta+1} - 1))^{1/(\delta+1)}$ otherwise. -/
def powerMixSampler (δ η u : ℝ) : ℝ :=
  if δ = -1 then η ^ u else (1 + u * (η ^ (δ + 1) - 1)) ^ (1 / (δ + 1))

theorem powerMixSampler_def (δ η : ℝ) :
    powerMixSampler δ η = fun u ↦
      if δ = -1 then η ^ u else (1 + u * (η ^ (δ + 1) - 1)) ^ (1 / (δ + 1)) := by rfl

@[simp, grind =]
theorem powerMixSampler_apply (δ η u : ℝ) :
    powerMixSampler δ η u =
      if δ = -1 then η ^ u else (1 + u * (η ^ (δ + 1) - 1)) ^ (1 / (δ + 1)) := by rfl

/-! ### Incomplete Gamma (`IGa`) distribution and mixing law -/

/-- Auxiliary normalizing constant $K^*_{\beta,\gamma,p,\eta} =
\int_{1/\eta}^1 (1 - x)^{\gamma - 1} x^{-\beta/p - 1}\,dx$. -/
def igaConstKStar (β γ p η : ℝ) : ℝ :=
  ∫ x in Ioo (1 / η) 1, (1 - x) ^ (γ - 1) * x ^ (-β / p - 1)

theorem igaConstKStar_def (β γ p η : ℝ) :
    igaConstKStar β γ p η =
      ∫ x in Ioo (1 / η) 1, (1 - x) ^ (γ - 1) * x ^ (-β / p - 1) := by rfl

/-- Normalizing constant $K_{\beta,\gamma,p,\eta} =
\frac{\Gamma(\gamma - \beta/p)}{p\,\Gamma(\gamma)} K^*_{\beta,\gamma,p,\eta}$. -/
def igaConstK (β γ p η : ℝ) : ℝ :=
  Real.Gamma (γ - β / p) / (p * Real.Gamma γ) * igaConstKStar β γ p η

theorem igaConstK_def (β γ p η : ℝ) :
    igaConstK β γ p η =
      Real.Gamma (γ - β / p) / (p * Real.Gamma γ) * igaConstKStar β γ p η := by rfl

/-- Probability density $f_{\beta,\gamma,p,\eta}(u) = K_{\beta,\gamma,p,\eta}^{-1}
G_\gamma(u^p(\eta - 1)) e^{-u^p} u^{-1-\beta}$ of the incomplete gamma distribution
$\mathrm{IGa}(\beta,\gamma,p,\eta)$ for $\gamma > 0$, $p > 0$, $\eta > 1$, $\beta < p\gamma$,
and $u > 0$, where $G_\gamma$ is `TauCeti.regularizedGamma γ`. -/
def igaPDF (β γ p η u : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u then
    (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
      Real.exp (-(u ^ p)) * u ^ (-1 - β)
  else 0

theorem igaPDF_def (β γ p η : ℝ) :
    igaPDF β γ p η = fun u ↦
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u then
        (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
          Real.exp (-(u ^ p)) * u ^ (-1 - β)
      else 0 := by rfl

@[simp, grind =]
theorem igaPDF_apply (β γ p η u : ℝ) :
    igaPDF β γ p η u =
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u then
        (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
          Real.exp (-(u ^ p)) * u ^ (-1 - β)
      else 0 := by rfl

/-- Probability measure of the incomplete gamma distribution $\mathrm{IGa}(\beta,\gamma,p,\eta)$. -/
def igaMeasure (β γ p η : ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (igaPDF β γ p η u)

theorem igaMeasure_def (β γ p η : ℝ) :
    igaMeasure β γ p η = volume.withDensity fun u ↦ ENNReal.ofReal (igaPDF β γ p η u) := by rfl

/-- GGSM mixing density $m_{\beta,\gamma,p,\eta}(\theta) =
\frac{p}{K^*_{\beta,\gamma,p,\eta}} (\theta^p - 1)^{\gamma - 1} \theta^{p + \beta - p\gamma - 1}$
on $(1, \eta^{1/p})$ for $\mathrm{IGa}(\beta,\gamma,p,\eta)$. -/
def igaMixPDF (β γ p η θ : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 1 < θ ∧ θ < η ^ (1 / p) then
    (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1)
  else 0

theorem igaMixPDF_def (β γ p η : ℝ) :
    igaMixPDF β γ p η = fun θ ↦
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 1 < θ ∧ θ < η ^ (1 / p) then
        (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1)
      else 0 := by rfl

@[simp, grind =]
theorem igaMixPDF_apply (β γ p η θ : ℝ) :
    igaMixPDF β γ p η θ =
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 1 < θ ∧ θ < η ^ (1 / p) then
        (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1)
      else 0 := by rfl

/-- Mixing probability measure on $\mathbb{R}$ with Lebesgue density `igaMixPDF β γ p η`. -/
def igaMixMeasure (β γ p η : ℝ) : Measure ℝ :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (igaMixPDF β γ p η θ)

theorem igaMixMeasure_def (β γ p η : ℝ) :
    igaMixMeasure β γ p η =
      volume.withDensity fun θ ↦ ENNReal.ofReal (igaMixPDF β γ p η θ) := by rfl

/-! ### Incomplete Beta Gamma Mixture (`IBGM`) distribution and mixing law -/

/-- Auxiliary normalizing constant $C^*_{\beta,\gamma,p,\eta} =
\int_1^\eta \theta^{-1} \int_{1/\theta}^1 (1 - u^p)^{\gamma - 1} u^{-1-\beta}\,du\,d\theta$. -/
def ibgmConstCStar (β γ p η : ℝ) : ℝ :=
  ∫ θ in Ioo 1 η, θ⁻¹ * ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)

theorem ibgmConstCStar_def (β γ p η : ℝ) :
    ibgmConstCStar β γ p η =
      ∫ θ in Ioo 1 η, θ⁻¹ * ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by rfl

/-- Normalizing constant $C_{\beta,\gamma,p,\eta} = p^{-1}\Gamma(\gamma - \beta/p)
C^*_{\beta,\gamma,p,\eta}$. -/
def ibgmConstC (β γ p η : ℝ) : ℝ :=
  p⁻¹ * Real.Gamma (γ - β / p) * ibgmConstCStar β γ p η

theorem ibgmConstC_def (β γ p η : ℝ) :
    ibgmConstC β γ p η = p⁻¹ * Real.Gamma (γ - β / p) * ibgmConstCStar β γ p η := by rfl

/-- Probability density $f^\sharp_{\beta,\gamma,p,\eta}(v)$ of the incomplete beta gamma mixture
distribution $\mathrm{IBGM}(\beta,\gamma,p,\eta)$ for $\gamma > 0$, $p > 0$, $\eta > 1$,
$\beta < p\gamma$, and $v > 0$. -/
def ibgmPDF (β γ p η v : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < v then
    (ibgmConstC β γ p η)⁻¹ * v ^ (p * γ - β - 1) *
      ∫ θ in Ioo 1 η, θ ^ (p * γ - β - 1) * Real.exp (-(v ^ p * θ ^ p)) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
  else 0

theorem ibgmPDF_def (β γ p η : ℝ) :
    ibgmPDF β γ p η = fun v ↦
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < v then
        (ibgmConstC β γ p η)⁻¹ * v ^ (p * γ - β - 1) *
          ∫ θ in Ioo 1 η, θ ^ (p * γ - β - 1) * Real.exp (-(v ^ p * θ ^ p)) *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
      else 0 := by rfl

@[simp, grind =]
theorem ibgmPDF_apply (β γ p η v : ℝ) :
    ibgmPDF β γ p η v =
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < v then
        (ibgmConstC β γ p η)⁻¹ * v ^ (p * γ - β - 1) *
          ∫ θ in Ioo 1 η, θ ^ (p * γ - β - 1) * Real.exp (-(v ^ p * θ ^ p)) *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
      else 0 := by rfl

/-- Probability measure of $\mathrm{IBGM}(\beta,\gamma,p,\eta)$. -/
def ibgmMeasure (β γ p η : ℝ) : Measure ℝ :=
  volume.withDensity fun v ↦ ENNReal.ofReal (ibgmPDF β γ p η v)

theorem ibgmMeasure_def (β γ p η : ℝ) :
    ibgmMeasure β γ p η = volume.withDensity fun v ↦ ENNReal.ofReal (ibgmPDF β γ p η v) := by rfl

/-- GGSM mixing density $m^\sharp_{\beta,\gamma,p,\eta}(\theta)$ of $\mathrm{IBGM}$ on
$(1, \eta)$ for $\gamma > 0$, $p > 0$, $\eta > 1$, and $\beta \in \mathbb{R}$. -/
def ibgmMixPDF (β γ p η θ : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 1 < θ ∧ θ < η then
    (ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
      ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
  else 0

theorem ibgmMixPDF_def (β γ p η : ℝ) :
    ibgmMixPDF β γ p η = fun θ ↦
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 1 < θ ∧ θ < η then
        (ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
          ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
      else 0 := by rfl

@[simp, grind =]
theorem ibgmMixPDF_apply (β γ p η θ : ℝ) :
    ibgmMixPDF β γ p η θ =
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 1 < θ ∧ θ < η then
        (ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
          ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
      else 0 := by rfl

/-- Mixing probability measure on $\mathbb{R}$ with Lebesgue density `ibgmMixPDF β γ p η`. -/
def ibgmMixMeasure (β γ p η : ℝ) : Measure ℝ :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (ibgmMixPDF β γ p η θ)

theorem ibgmMixMeasure_def (β γ p η : ℝ) :
    ibgmMixMeasure β γ p η =
      volume.withDensity fun θ ↦ ENNReal.ofReal (ibgmMixPDF β γ p η θ) := by rfl

/-! ### Difference Generalized Gamma (`DGGa`) distribution -/

/-- General log-scale difference density $(F(\eta x) - F(x)) / (x \log \eta)$ for $x > 0$ and
$\eta > 1$. -/
def diffScalePDF (F : ℝ → ℝ) (η x : ℝ) : ℝ :=
  if 1 < η ∧ 0 < x then (F (η * x) - F x) / (x * Real.log η) else 0

theorem diffScalePDF_def (F : ℝ → ℝ) (η : ℝ) :
    diffScalePDF F η = fun x ↦
      if 1 < η ∧ 0 < x then (F (η * x) - F x) / (x * Real.log η) else 0 := by rfl

@[simp, grind =]
theorem diffScalePDF_apply (F : ℝ → ℝ) (η x : ℝ) :
    diffScalePDF F η x =
      if 1 < η ∧ 0 < x then (F (η * x) - F x) / (x * Real.log η) else 0 := by rfl

/-- Probability density $h_{\gamma,p,\eta}(x) = (x \log \eta)^{-1} \int_x^{x\eta} g_{\gamma,p,1}(u)
\,du$ of the difference generalized gamma distribution $\mathrm{DGGa}(\gamma,p,\eta)$ for
$\gamma, p > 0$, $\eta > 1$, and $x > 0$. -/
def dggaPDF (γ p η x : ℝ) : ℝ :=
  if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 0 < x then
    (x * Real.log η)⁻¹ * ∫ u in Ioo x (x * η), ggaPDF γ p 1 u
  else 0

theorem dggaPDF_def (γ p η : ℝ) :
    dggaPDF γ p η = fun x ↦
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 0 < x then
        (x * Real.log η)⁻¹ * ∫ u in Ioo x (x * η), ggaPDF γ p 1 u
      else 0 := by rfl

@[simp, grind =]
theorem dggaPDF_apply (γ p η x : ℝ) :
    dggaPDF γ p η x =
      if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 0 < x then
        (x * Real.log η)⁻¹ * ∫ u in Ioo x (x * η), ggaPDF γ p 1 u
      else 0 := by rfl

/-- Probability measure of $\mathrm{DGGa}(\gamma,p,\eta)$. -/
def dggaMeasure (γ p η : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (dggaPDF γ p η x)

theorem dggaMeasure_def (γ p η : ℝ) :
    dggaMeasure γ p η = volume.withDensity fun x ↦ ENNReal.ofReal (dggaPDF γ p η x) := by rfl

/-! ### Rosiński measures, Lévy measures, and characteristic exponents for $\mathrm{TS}^p_\alpha$ -/

/-- Tail moment integrand on $\{x \in \mathbb{R}^d : \|x\| > 2\}$ characterizing Rosiński measures
for index $\alpha < 2$: $0$ for $\alpha < 0$, $\log r$ for $\alpha = 0$, $r \log r$ for
$\alpha = 1$, and $r^\alpha$ for $\alpha \in (0, 2) \setminus \{1\}$. -/
def rosinskiTailIntegrand (α r : ℝ) : ℝ :=
  if α < 0 then 0
  else if α = 0 then Real.log r
  else if α = 1 then r * Real.log r
  else r ^ α

theorem rosinskiTailIntegrand_def (α r : ℝ) :
    rosinskiTailIntegrand α r =
      if α < 0 then 0
      else if α = 0 then Real.log r
      else if α = 1 then r * Real.log r
      else r ^ α := by rfl

@[simp, grind =]
theorem rosinskiTailIntegrand_apply (α r : ℝ) :
    rosinskiTailIntegrand α r =
      if α < 0 then 0
      else if α = 0 then Real.log r
      else if α = 1 then r * Real.log r
      else r ^ α := by rfl

/-- A Borel measure $R$ on $\mathbb{R}^d$ is a finite Rosiński measure for stability index
$\alpha$ if $R$ is finite, $R(\{0\}) = 0$, and the corresponding tail moment on $\{\|x\| > 2\}$ is
finite. -/
def IsRosinskiMeasure {d : ℕ} (α : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFiniteMeasure R ∧ R {0} = 0 ∧
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | 2 < ‖x‖},
      ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖) ∂R < ⊤

theorem isRosinskiMeasure_def {d : ℕ} (α : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    IsRosinskiMeasure α R =
      (IsFiniteMeasure R ∧ R {0} = 0 ∧
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | 2 < ‖x‖},
          ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖) ∂R < ⊤) := by rfl

@[simp, grind =]
theorem isRosinskiMeasure_iff {d : ℕ} {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRosinskiMeasure α R ↔
      IsFiniteMeasure R ∧ R {0} = 0 ∧
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | 2 < ‖x‖},
          ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖) ∂R < ⊤ := by rfl

/-- Compensated exponential kernel $\psi_\alpha(z, x) = e^{i\langle z, x\rangle} - 1 -
i\langle z, x\rangle \mathbf{1}_{[\alpha \ge 1]}$ on $\mathbb{R}^d$. -/
def tsPsi {d : ℕ} (α : ℝ) (z x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1 -
    if 1 ≤ α then (⟪z, x⟫_ℝ : ℂ) * Complex.I else 0

theorem tsPsi_def {d : ℕ} (α : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    tsPsi α z x =
      Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1 -
        if 1 ≤ α then (⟪z, x⟫_ℝ : ℂ) * Complex.I else 0 := by rfl

@[simp, grind =]
theorem tsPsi_apply {d : ℕ} (α : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    tsPsi α z x =
      Complex.exp ((⟪z, x⟫_ℝ : ℂ) * Complex.I) - 1 -
        if 1 ≤ α then (⟪z, x⟫_ℝ : ℂ) * Complex.I else 0 := by rfl

/-- Radial tempering measure $t^{-1-\alpha} e^{-t^p}\,dt$ on $(0, \infty)$. -/
def tsRadialMeasure (α p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦
    ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))

theorem tsRadialMeasure_def (α p : ℝ) :
    tsRadialMeasure α p =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦
        ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p))) := by rfl

/-- Lévy measure $M(B) = \int_{\mathbb{R}^d}\int_0^\infty \mathbf{1}_B(t x)\,t^{-1-\alpha} e^{-t^p}
\,dt\,R(dx)$ of $\mathrm{TS}^p_\alpha(R, b)$, defined as the polar pushforward of
$R \otimes \mathrm{tsRadialMeasure}(\alpha, p)$ under $(x, t) \mapsto t \cdot x$. -/
def tsLevyMeasure {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (R.prod (tsRadialMeasure α p)).map fun q ↦ q.2 • q.1

theorem tsLevyMeasure_def {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    tsLevyMeasure α p R = (R.prod (tsRadialMeasure α p)).map fun q ↦ q.2 • q.1 := by rfl

/-- Characteristic exponent $c_\mu(z) = i\langle b, z\rangle + \int_{\mathbb{R}^d}\int_0^\infty
\psi_\alpha(z, t x)\,t^{-1-\alpha} e^{-t^p}\,dt\,R(dx)$ of $\mathrm{TS}^p_\alpha(R, b)$. -/
def tsCharExp {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (⟪b, z⟫_ℝ : ℂ) * Complex.I +
    ∫ x, (∫ t in Ioi (0 : ℝ),
      tsPsi α z (t • x) * ((t ^ (-1 - α) * Real.exp (-(t ^ p)) : ℝ) : ℂ)) ∂R

theorem tsCharExp_def {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) :
    tsCharExp α p R b = fun z ↦
      (⟪b, z⟫_ℝ : ℂ) * Complex.I +
        ∫ x, (∫ t in Ioi (0 : ℝ),
          tsPsi α z (t • x) * ((t ^ (-1 - α) * Real.exp (-(t ^ p)) : ℝ) : ℂ)) ∂R := by rfl

@[simp, grind =]
theorem tsCharExp_apply {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b z : EuclideanSpace ℝ (Fin d)) :
    tsCharExp α p R b z =
      (⟪b, z⟫_ℝ : ℂ) * Complex.I +
        ∫ x, (∫ t in Ioi (0 : ℝ),
          tsPsi α z (t • x) * ((t ^ (-1 - α) * Real.exp (-(t ^ p)) : ℝ) : ℂ)) ∂R := by rfl

/-- Normalized probability measure $R^1(dx) = R(dx) / R(\mathbb{R}^d)$ associated with a finite
measure $R$ on $\mathbb{R}^d$. -/
def normalizedMeasure {d : ℕ} (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (R univ)⁻¹ • R

theorem normalizedMeasure_def {d : ℕ} (R : Measure (EuclideanSpace ℝ (Fin d))) :
    normalizedMeasure R = (R univ)⁻¹ • R := by rfl

end Papers.arxiv_2203_00635
