module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangfang Liu, Wanjie Tong, Yang Yang,
   Zhengfen Sun, Caili Guo, "Task-Oriented Image Semantic Communication Based on Rate-Distortion
   Theory", arXiv:2201.10929 (v3), https://arxiv.org/abs/2201.10929. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.VariationalBounds
public import PaperLib.InformationTheory.RateDistortion.Basic
public import PaperLib.InformationTheory.RateDistortion.GibbsSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

/-!
# TOSC-SR System Model, Distortions, and Extended Rate–Distortion Objectives

Core mathematical definitions and API lemmas for *Task-Oriented Image Semantic Communication Based
on Rate-Distortion Theory* (`arXiv:2201.10929v3`):
1. The deterministic encoder–quantizer–decoder–classifier pipeline (`SemanticCodec`), stochastic
   Rayleigh fading channel transfer (`rayleighChannelOutput`), and quantized Gaussian mixture bin
   probability and base-2 rate loss (`gmmBinProb`, `gmmRateLossBase2`) built on canonical
   `TauCeti.Probability.gaussianMixturePDFReal`.
2. Pixel-level squared Euclidean distortion (`pixelDistortion`, `expectedPixelDistortionRV`,
   `expectedDistortionKernel`), task-relevant conditional Kullback–Leibler distortion
   (`pointwiseTaskDistortion`, `expectedTaskDistortionKernel`), and combined semantic distortion
   (`pointwiseSemanticDistortion`, `expectedSemanticDistortion`).
3. The extended rate–distortion Lagrangian (`extendedRateDistortionLagrangian`) and coupled
   variational relaxed TOSC-SR objective (`relaxedToscSrLoss`).
4. Concrete non-degenerate instantiations on `EuclideanSpace ℝ (Fin 2)` and `ℂ`.

## Source correspondence

In `main.tex` (`arXiv:2201.10929v3`):
- Section III-A (Eqs. (1)–(9), `main.tex:244–289`): `SemanticCodec`, `rayleighChannelOutput`.
- Section III-B (Eqs. (10)–(17), `main.tex:294–363`): `pixelDistortion`,
  `expectedPixelDistortionRV`, `expectedDistortionKernel`, `pointwiseTaskDistortion`,
  `expectedTaskDistortionKernel`, `pointwiseSemanticDistortion`, `expectedSemanticDistortion`.
- Section IV-A & IV-B1 (Eqs. (25)–(35), `main.tex:449–515`): `gmmBinProb`, `gmmRateLossBase2`,
  `relaxedToscSrLoss`.
- Appendix B (Eqs. (51)–(55), `main.tex:1020–1061`): `downstreamJointLaw`,
  `downstreamCondLaw`, `downstreamMutualInfoSum`, `extendedRateDistortionLagrangian`.

## Formalization notes

See `Papers/arxiv_2201_10929/Errata.lean` and `README.md#formalization-notes` for compiled
discrepancies in `arXiv:2201.10929v3`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Convexity MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2201_10929

section SystemPipeline

/-- Deterministic semantic communication pipeline comprising semantic encoding and quantization
`encoder : Img → Lat`, semantic reconstruction `decoder : Lat → Rec`, and downstream task
inference `classifier : Rec → Lbl` (Section III-A, Eqs. (1)–(2), (8)–(9)). -/
@[ext]
structure SemanticCodec (Img Lat Rec Lbl : Type*) where
  /-- Combined semantic encoder and quantizer $Q \circ S_{\bm{\theta}}$. -/
  encoder : Img → Lat
  /-- Semantic decoder $S_{\bm{\phi}}^{-1}$. -/
  decoder : Lat → Rec
  /-- Downstream AI task network $F_{\bm{\chi}}$. -/
  classifier : Rec → Lbl

/-- End-to-end reconstruction map
$\hat{\bm{x}} = S_{\bm{\phi}}^{-1}(Q(S_{\bm{\theta}}(\bm{x})))$ of a `SemanticCodec`. -/
def SemanticCodec.reconstruct {Img Lat Rec Lbl : Type*}
    (c : SemanticCodec Img Lat Rec Lbl) : Img → Rec :=
  c.decoder ∘ c.encoder

/-- Definitional unfolding of `SemanticCodec.reconstruct`. -/
lemma SemanticCodec.reconstruct_def {Img Lat Rec Lbl : Type*}
    (c : SemanticCodec Img Lat Rec Lbl) :
    c.reconstruct = c.decoder ∘ c.encoder := by
  unfold SemanticCodec.reconstruct; rfl

/-- Pointwise evaluation of `SemanticCodec.reconstruct`. -/
@[simp, grind =]
lemma SemanticCodec.reconstruct_apply {Img Lat Rec Lbl : Type*}
    (c : SemanticCodec Img Lat Rec Lbl) (x : Img) :
    c.reconstruct x = c.decoder (c.encoder x) := by
  unfold SemanticCodec.reconstruct; rfl

/-- End-to-end task prediction map $\hat{\bm{y}} = F_{\bm{\chi}}(\hat{\bm{x}})$ of a
`SemanticCodec`. -/
def SemanticCodec.predict {Img Lat Rec Lbl : Type*}
    (c : SemanticCodec Img Lat Rec Lbl) : Img → Lbl :=
  c.classifier ∘ c.reconstruct

/-- Definitional unfolding of `SemanticCodec.predict`. -/
lemma SemanticCodec.predict_def {Img Lat Rec Lbl : Type*}
    (c : SemanticCodec Img Lat Rec Lbl) :
    c.predict = c.classifier ∘ c.reconstruct := by
  unfold SemanticCodec.predict; rfl

/-- Pointwise evaluation of `SemanticCodec.predict`. -/
@[simp, grind =]
lemma SemanticCodec.predict_apply {Img Lat Rec Lbl : Type*}
    (c : SemanticCodec Img Lat Rec Lbl) (x : Img) :
    c.predict x = c.classifier (c.decoder (c.encoder x)) := by
  unfold SemanticCodec.predict SemanticCodec.reconstruct; rfl

/-- Rayleigh fading channel output $\hat{\bm{s}}(\omega)_i = h(\omega)\, s_i + n(\omega)_i$
on $k$ complex channel uses for modulated symbols $\bm{s} \in \mathbb{R}^k$, complex fading gain
$h : \Omega \to \mathbb{C}$, and additive complex noise $\bm{n} : \Omega \to (\mathrm{Fin}\,k \to
\mathbb{C})$ (Section III-A, Eq. (5), lines 261–265). -/
def rayleighChannelOutput {k : ℕ} (h : ℂ) (n : Fin k → ℂ) (s : Fin k → ℝ) : Fin k → ℂ :=
  fun i ↦ h * (s i : ℂ) + n i

/-- Definitional unfolding of `rayleighChannelOutput`. -/
lemma rayleighChannelOutput_def {k : ℕ} (h : ℂ) (n : Fin k → ℂ) (s : Fin k → ℝ) :
    rayleighChannelOutput h n s = fun i ↦ h * (s i : ℂ) + n i := by
  unfold rayleighChannelOutput; rfl

/-- Coordinate evaluation of `rayleighChannelOutput`. -/
@[simp, grind =]
lemma rayleighChannelOutput_apply {k : ℕ} (h : ℂ) (n : Fin k → ℂ) (s : Fin k → ℝ) (i : Fin k) :
    rayleighChannelOutput h n s i = h * (s i : ℂ) + n i := by
  unfold rayleighChannelOutput; rfl

/-- Unit-bin quantized probability $p(z_i) = \int_{z_i - 1/2}^{z_i + 1/2} p_c(x)\,dx$ induced by
the canonical univariate Gaussian mixture density `TauCeti.Probability.gaussianMixturePDFReal p m v`
(Section IV-A, Eq. (26), lines 453–455). -/
def gmmBinProb {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) (v : ι → ℝ≥0)
    (z : ℝ) : ℝ :=
  ∫ x in Set.Icc (z - 1 / 2) (z + 1 / 2), gaussianMixturePDFReal p m v x

/-- Definitional unfolding of `gmmBinProb`. -/
lemma gmmBinProb_def {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) (v : ι → ℝ≥0)
    (z : ℝ) :
    gmmBinProb p m v z =
      ∫ x in Set.Icc (z - 1 / 2) (z + 1 / 2), gaussianMixturePDFReal p m v x := by
  unfold gmmBinProb; rfl

/-- Nonnegativity of `gmmBinProb`. -/
theorem gmmBinProb_nonneg {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ)
    (v : ι → ℝ≥0) (z : ℝ) :
    0 ≤ gmmBinProb p m v z := by
  rw [gmmBinProb_def]
  exact setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianMixturePDFReal_nonneg p m v x

/-- Base-2 quantized latent rate loss $L_R(\bm{z}) = -\log_2 \prod_i p(z_i)$ for factorized
Gaussian mixture bin probabilities `gmmBinProb p m v (z i)` (Section IV-A, Eq. (27), lines
457–459). -/
def gmmRateLossBase2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) (v : ι → ℝ≥0) (z : κ → ℝ) : ℝ :=
  - Real.logb 2 (∏ i : κ, gmmBinProb p m v (z i))

/-- Definitional unfolding of `gmmRateLossBase2`. -/
lemma gmmRateLossBase2_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) (v : ι → ℝ≥0) (z : κ → ℝ) :
    gmmRateLossBase2 p m v z = - Real.logb 2 (∏ i : κ, gmmBinProb p m v (z i)) := by
  unfold gmmRateLossBase2; rfl

end SystemPipeline

section DistortionsAndObjectives

/-- Pointwise pixel-level squared Euclidean distortion $\|\bm{x} - \hat{\bm{x}}\|^2$ on
`EuclideanSpace ℝ (Fin d)` (Section III-B, Eq. (10), `main.tex:294–296`). -/
def pixelDistortion (d : ℕ) (x xHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - xHat‖ ^ 2

/-- Definitional unfolding of `pixelDistortion`. -/
lemma pixelDistortion_def (d : ℕ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    pixelDistortion d x xHat = ‖x - xHat‖ ^ 2 := by
  unfold pixelDistortion; rfl

/-- Nonnegativity of `pixelDistortion`. -/
@[simp]
lemma pixelDistortion_nonneg (d : ℕ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pixelDistortion d x xHat := by
  rw [pixelDistortion_def]; exact sq_nonneg _

/-- Zero pixel distortion characterizes equality $\bm{x} = \hat{\bm{x}}$. -/
@[simp]
lemma pixelDistortion_eq_zero_iff (d : ℕ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    pixelDistortion d x xHat = 0 ↔ x = xHat := by
  rw [pixelDistortion_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Coordinate sum representation of `pixelDistortion` on `EuclideanSpace ℝ (Fin d)`. -/
theorem pixelDistortion_eq_sum_sq (d : ℕ) (x xHat : EuclideanSpace ℝ (Fin d)) :
    pixelDistortion d x xHat = ∑ i : Fin d, (x i - xHat i) ^ 2 := by
  rw [pixelDistortion_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Expected pixel-level MSE reconstruction distortion
$D_R(\bm{X}, \hat{\bm{X}}) = \mathbb{E}_P[\|\bm{X} - \hat{\bm{X}}\|^2]$
(Section III-B, Eq. (10), `main.tex:294–296`). -/
def expectedPixelDistortionRV {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X XHat : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : ℝ :=
  ∫ ω, pixelDistortion d (X ω) (XHat ω) ∂P

/-- Definitional unfolding of `expectedPixelDistortionRV`. -/
lemma expectedPixelDistortionRV_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X XHat : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    expectedPixelDistortionRV X XHat P = ∫ ω, pixelDistortion d (X ω) (XHat ω) ∂P := by
  unfold expectedPixelDistortionRV; rfl

/-- Nonnegativity of `expectedPixelDistortionRV`. -/
theorem expectedPixelDistortionRV_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X XHat : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    0 ≤ expectedPixelDistortionRV X XHat P := by
  rw [expectedPixelDistortionRV_def]
  exact integral_nonneg fun ω ↦ pixelDistortion_nonneg d (X ω) (XHat ω)

/-- Expected single-letter distortion $\sum_{x, \hat{x}} p_X(x) q(x, \hat{x}) d(x, \hat{x})$ for
a source distribution $p_X$ and transition kernel $q$. -/
def expectedDistortionKernel {ιX ιXHat : Type*} [Fintype ιX] [Fintype ιXHat]
    (pX : ιX → ℝ) (q : ιX → ιXHat → ℝ) (d : ιX → ιXHat → ℝ) : ℝ :=
  ∑ x : ιX, ∑ xHat : ιXHat, pX x * q x xHat * d x xHat

/-- Definitional unfolding of `expectedDistortionKernel`. -/
lemma expectedDistortionKernel_def {ιX ιXHat : Type*} [Fintype ιX] [Fintype ιXHat]
    (pX : ιX → ℝ) (q : ιX → ιXHat → ℝ) (d : ιX → ιXHat → ℝ) :
    expectedDistortionKernel pX q d = ∑ x : ιX, ∑ xHat : ιXHat, pX x * q x xHat * d x xHat := by
  unfold expectedDistortionKernel; rfl

/-- Linearity of `expectedDistortionKernel` in the distortion matrix. -/
theorem expectedDistortionKernel_add_smul {ιX ιXHat : Type*} [Fintype ιX] [Fintype ιXHat]
    (pX : ιX → ℝ) (q : ιX → ιXHat → ℝ) (d₁ d₂ : ιX → ιXHat → ℝ) (β : ℝ) :
    expectedDistortionKernel pX q (fun x xHat ↦ d₁ x xHat + β * d₂ x xHat) =
      expectedDistortionKernel pX q d₁ + β * expectedDistortionKernel pX q d₂ := by
  rw [expectedDistortionKernel_def, expectedDistortionKernel_def, expectedDistortionKernel_def,
    Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xHat _ ↦ ?_
  ring

/-- Pointwise task-relevant distortion
$d_T(\bm{x}, \hat{\bm{x}}) = D_{\mathrm{KL}}[p(\bm{y}|\bm{x}) \,\Vert\, p(\bm{y}|\hat{\bm{x}})]$
(Section III-B, Eq. (13), `main.tex:318–320`). -/
def pointwiseTaskDistortion {ιY : Type*} [Fintype ιY]
    (pYGivenX pYGivenXHat : ιY → ℝ) : ℝ :=
  discreteKLDiv pYGivenX pYGivenXHat

/-- Definitional unfolding of `pointwiseTaskDistortion`. -/
lemma pointwiseTaskDistortion_def {ιY : Type*} [Fintype ιY]
    (pYGivenX pYGivenXHat : ιY → ℝ) :
    pointwiseTaskDistortion pYGivenX pYGivenXHat = discreteKLDiv pYGivenX pYGivenXHat := by
  unfold pointwiseTaskDistortion; rfl

/-- Sum formula for `pointwiseTaskDistortion`. -/
theorem pointwiseTaskDistortion_eq_sum {ιY : Type*} [Fintype ιY]
    (pYGivenX pYGivenXHat : ιY → ℝ) :
    pointwiseTaskDistortion pYGivenX pYGivenXHat =
      ∑ y : ιY, pYGivenX y * Real.log (pYGivenX y / pYGivenXHat y) := by
  rw [pointwiseTaskDistortion_def, discreteKLDiv_eq_sum]

/-- Downstream joint distribution
$J_q(\hat{x}, y) = \sum_x p_X(x) q(x, \hat{x}) p_{Y \mid X}(x, y)$ induced by encoder transition
kernel $q$ under the Markov chain $Y \leftrightarrow X \leftrightarrow \hat{X}$. -/
def downstreamJointLaw {ιX ιXHat ιY : Type*} [Fintype ιX]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ)
    (xHat : ιXHat) (y : ιY) : ℝ :=
  ∑ x : ιX, pX x * q x xHat * pYGivenX x y

/-- Definitional unfolding of `downstreamJointLaw`. -/
lemma downstreamJointLaw_def {ιX ιXHat ιY : Type*} [Fintype ιX]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ)
    (xHat : ιXHat) (y : ιY) :
    downstreamJointLaw pX pYGivenX q xHat y = ∑ x : ιX, pX x * q x xHat * pYGivenX x y := by
  unfold downstreamJointLaw; rfl

/-- Induced downstream conditional distribution
$p_{Y \mid \hat{X}}(\hat{x}, y) = J_q(\hat{x}, y) / \hat{q}_q(\hat{x})$. -/
def downstreamCondLaw {ιX ιXHat ιY : Type*} [Fintype ιX]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ)
    (xHat : ιXHat) (y : ιY) : ℝ :=
  downstreamJointLaw pX pYGivenX q xHat y / channelMarginal pX q xHat

/-- Definitional unfolding of `downstreamCondLaw`. -/
lemma downstreamCondLaw_def {ιX ιXHat ιY : Type*} [Fintype ιX]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ)
    (xHat : ιXHat) (y : ιY) :
    downstreamCondLaw pX pYGivenX q xHat y =
      downstreamJointLaw pX pYGivenX q xHat y / channelMarginal pX q xHat := by
  unfold downstreamCondLaw; rfl

/-- Downstream mutual information $I(\hat{X}; Y)$ for encoder kernel $q$ under
$Y \leftrightarrow X \leftrightarrow \hat{X}$. -/
def downstreamMutualInfoSum {ιX ιXHat ιY : Type*} [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ) (q : ιX → ιXHat → ℝ) : ℝ :=
  ∑ xHat : ιXHat, ∑ y : ιY, downstreamJointLaw pX pYGivenX q xHat y *
    Real.log (downstreamJointLaw pX pYGivenX q xHat y / (channelMarginal pX q xHat * pY y))

/-- Definitional unfolding of `downstreamMutualInfoSum`. -/
lemma downstreamMutualInfoSum_def {ιX ιXHat ιY : Type*}
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ) (q : ιX → ιXHat → ℝ) :
    downstreamMutualInfoSum pX pYGivenX pY q =
      ∑ xHat : ιXHat, ∑ y : ιY, downstreamJointLaw pX pYGivenX q xHat y *
        Real.log (downstreamJointLaw pX pYGivenX q xHat y /
          (channelMarginal pX q xHat * pY y)) := by
  unfold downstreamMutualInfoSum; rfl

/-- Expected task-relevant distortion $D_T(\bm{X}, \hat{\bm{X}})$ for a discrete encoder kernel
$q(\hat{x} \mid x)$ under $Y \leftrightarrow X \leftrightarrow \hat{X}$
(Section III-B, Eq. (14), `main.tex:323–328`). -/
def expectedTaskDistortionKernel {ιX ιXHat ιY : Type*}
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) : ℝ :=
  expectedDistortionKernel pX q
    (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat))

/-- Definitional unfolding of `expectedTaskDistortionKernel`. -/
lemma expectedTaskDistortionKernel_def {ιX ιXHat ιY : Type*}
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) :
    expectedTaskDistortionKernel pX pYGivenX q =
      expectedDistortionKernel pX q
        (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x)
          (downstreamCondLaw pX pYGivenX q xHat)) := by
  unfold expectedTaskDistortionKernel; rfl

/-- Pointwise combined semantic distortion
$d_S(x, \hat{x}) = d_R(x, \hat{x}) + \beta d_T(x, \hat{x})$. -/
def pointwiseSemanticDistortion (dR dT β : ℝ) : ℝ :=
  dR + β * dT

/-- Definitional unfolding of `pointwiseSemanticDistortion`. -/
lemma pointwiseSemanticDistortion_def (dR dT β : ℝ) :
    pointwiseSemanticDistortion dR dT β = dR + β * dT := by
  unfold pointwiseSemanticDistortion; rfl

/-- Expected combined semantic distortion
$D_S(X, \hat{X}) = D_R(X, \hat{X}) + \beta D_T(X, \hat{X})$
(Section III-B, Eq. (16), `main.tex:349–351`). -/
def expectedSemanticDistortion (DR DT β : ℝ) : ℝ :=
  DR + β * DT

/-- Definitional unfolding of `expectedSemanticDistortion`. -/
lemma expectedSemanticDistortion_def (DR DT β : ℝ) :
    expectedSemanticDistortion DR DT β = DR + β * DT := by
  unfold expectedSemanticDistortion; rfl

/-- Extended rate–distortion Lagrangian
$\mathcal{L}_{\lambda, \beta}(q) = \lambda I(X; \hat{X}) + D_R(X, \hat{X}) - \beta I(\hat{X}; Y)$
of Section III-B (Eq. (17), `main.tex:355–363`) and Appendix B (Eq. (52), `main.tex:1034–1040`).
-/
def extendedRateDistortionLagrangian {ιX ιXHat ιY : Type*}
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ)
    (lam β : ℝ) (q : ιX → ιXHat → ℝ) : ℝ :=
  lam * channelMutualInfoSum pX q + expectedDistortionKernel pX q dR -
    β * downstreamMutualInfoSum pX pYGivenX pY q

/-- Definitional unfolding of `extendedRateDistortionLagrangian`. -/
lemma extendedRateDistortionLagrangian_def {ιX ιXHat ιY : Type*}
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ)
    (lam β : ℝ) (q : ιX → ιXHat → ℝ) :
    extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q =
      lam * channelMutualInfoSum pX q + expectedDistortionKernel pX q dR -
        β * downstreamMutualInfoSum pX pYGivenX pY q := by
  unfold extendedRateDistortionLagrangian; rfl

/-- Coupled relaxed variational TOSC-SR loss functional
$\mathcal{L}_{\mathrm{relax}} = H(Z) + \lambda D_R(\mathrm{embed}_X \circ X,
\mathrm{embed}_{\hat{X}} \circ \hat{X}) -
\beta \mathbb{E}_{P(\hat{X}, Y)}[\log q(\bm{y} \mid \hat{\bm{x}})]$ of Section IV-B1
(Eqs. (34)–(35), `main.tex:508–515`). -/
def relaxedToscSrLoss {Ω ιX ιZ ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιZ] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιZ] {d : ℕ}
    (embedX : ιX → EuclideanSpace ℝ (Fin d))
    (embedXHat : ιXHat → EuclideanSpace ℝ (Fin d))
    (X : Ω → ιX) (Z : Ω → ιZ) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) (P : Measure Ω)
    (qVar : ιXHat → ιY → ℝ) (lam β : ℝ) : ℝ :=
  shannonEntropyRVReal Z P +
    lam * expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P -
    β * expectedLogCondRV XHat Y P qVar

/-- Definitional unfolding of `relaxedToscSrLoss`. -/
lemma relaxedToscSrLoss_def {Ω ιX ιZ ιXHat ιY : Type*} [MeasurableSpace Ω]
    [Fintype ιZ] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιZ] {d : ℕ}
    (embedX : ιX → EuclideanSpace ℝ (Fin d))
    (embedXHat : ιXHat → EuclideanSpace ℝ (Fin d))
    (X : Ω → ιX) (Z : Ω → ιZ) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) (P : Measure Ω)
    (qVar : ιXHat → ιY → ℝ) (lam β : ℝ) :
    relaxedToscSrLoss embedX embedXHat X Z XHat Y P qVar lam β =
      shannonEntropyRVReal Z P +
        lam * expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P -
        β * expectedLogCondRV XHat Y P qVar := by
  unfold relaxedToscSrLoss; rfl

end DistortionsAndObjectives

section NonVacuityInstances

/-- Concrete non-degenerate `SemanticCodec` on `EuclideanSpace ℝ (Fin 2)` projecting onto the first
coordinate and thresholding to `Bool`. -/
def sampleSemanticCodec :
    SemanticCodec (EuclideanSpace ℝ (Fin 2)) ℝ (EuclideanSpace ℝ (Fin 2)) Bool where
  encoder x := x 0
  decoder z := !₂[z, 0]
  classifier xHat := decide (0 ≤ xHat 0)

/-- Definitional unfolding of `sampleSemanticCodec`. -/
lemma sampleSemanticCodec_def :
    sampleSemanticCodec =
      ⟨fun x ↦ x 0, fun z ↦ !₂[z, 0], fun xHat ↦ decide (0 ≤ xHat 0)⟩ := by
  unfold sampleSemanticCodec; rfl

/-- Concrete 2-component `StdSimplex ℝ≥0 (Fin 2)` weight vector `(1/3, 2/3)` for
`TauCeti.Probability.gaussianMixturePDFReal`. -/
def sampleGmmSimplex : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 2 / 3]
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ext; push_cast; norm_num

/-- Definitional unfolding of `sampleGmmSimplex` weights. -/
lemma sampleGmmSimplex_def :
    sampleGmmSimplex.weights = Finsupp.equivFunOnFinite.symm ![1 / 3, 2 / 3] := by
  unfold sampleGmmSimplex; rfl

/-- First mixture weight of `sampleGmmSimplex` equals `1 / 3`. -/
@[simp]
lemma sampleGmmSimplex_weights_zero : sampleGmmSimplex.weights 0 = 1 / 3 := by
  unfold sampleGmmSimplex
  simp

/-- Non-vacuity check verifying nontrivial distortion, Rayleigh channel transmission, and positive
canonical `gaussianMixturePDFReal` evaluation on the concrete TOSC-SR instances. -/
theorem exists_sampleToscSr_instances :
    0 < pixelDistortion 2 !₂[1, 2] (sampleSemanticCodec.reconstruct !₂[1, 2]) ∧
    rayleighChannelOutput (1 + Complex.I) ![0, Complex.I] ![1, 0] 0 = 1 + Complex.I ∧
    0 < gaussianMixturePDFReal sampleGmmSimplex ![-1, 1] ![1, 4] 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pixelDistortion_eq_sum_sq, Fin.sum_univ_two]
    simp [sampleSemanticCodec]
  · simp
  · refine gaussianMixturePDFReal_pos ⟨0, ?_, ?_⟩ 0
    · simp only [sampleGmmSimplex, Finsupp.equivFunOnFinite_symm_apply_apply,
        Matrix.cons_val_zero]
      exact NNReal.coe_pos.mp (by push_cast; norm_num)
    · simp

end NonVacuityInstances

end Papers.arxiv_2201_10929

end
