module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshi Mukherjee, Constantinos Psomas,
   Ioannis Krikidis, "On the Level Crossing Rate of Fluid Antenna Systems", arXiv:2205.01711
   (v1), https://arxiv.org/abs/2205.01711. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.NoncentralChi.PDF
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# System Model, Spatial Correlation, and Envelope Densities for Fluid Antenna Systems

Formalizes Section II (*System model*) of Priyadarshi Mukherjee, Constantinos Psomas, and Ioannis
Krikidis, *On the Level Crossing Rate of Fluid Antenna Systems* (`arXiv:2205.01711v1`).

## Main declarations

* `Papers.arxiv_2205_01711.fasReferenceChannel`, `Papers.arxiv_2205_01711.fasPortChannel`,
  `Papers.arxiv_2205_01711.fasChannelVec`: complex Gaussian channel model at the reference port
  and the $N$ ports of a fluid antenna system.
* `Papers.arxiv_2205_01711.hasLaw_re_fasPortChannel`,
  `Papers.arxiv_2205_01711.hasLaw_im_fasPortChannel`,
  `Papers.arxiv_2205_01711.integral_norm_sq_fasReferenceChannel`,
  `Papers.arxiv_2205_01711.integral_norm_sq_fasPortChannel`: Gaussian marginal laws of the real
  and imaginary channel components and the second-moment identity $\mathbb{E}[\lvert h_k\rvert^2] =
  \sigma^2$.
* `Papers.arxiv_2205_01711.spatialCorrelation`,
  `Papers.arxiv_2205_01711.spatialCorrelationVec`,
  `Papers.arxiv_2205_01711.strictAntiOn_spatialCorrelation_Icc_038`,
  `Papers.arxiv_2205_01711.spatialCorrelation_mem_Ioo_of_mem_Ioc_038`,
  `Papers.arxiv_2205_01711.spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038`: spatial correlation
  parameter $\mu_k = J_0\left(\frac{2\pi(k-1)}{N-1} W\right)$, strict monotonicity on
  $W \in [0, 0.38]$ up to the first positive zero of $J_0$, and strict interior bounds
  $0 < \mu_k < 1$ on $W \in (0, 0.38]$.
* `Papers.arxiv_2205_01711.fasEnvelope`,
  `Papers.arxiv_2205_01711.fasEnvelope_eq_reference_of_fullyCorrelated`: strongest-port envelope
  selection $\lvert h_{\mathrm{FAS}}\rvert = \max\{\lvert h_1\rvert, \dots, \lvert h_N\rvert\}$.
* `Papers.arxiv_2205_01711.fasPortConditionalPDF`,
  `Papers.arxiv_2205_01711.fasJointEnvelopePDF`,
  `Papers.arxiv_2205_01711.fasPortConditionalPDF_zero_corr_eq_rayleighPDFReal`,
  `Papers.arxiv_2205_01711.fasPortConditionalPDF_eq_noncentralChiPDFReal`: conditional Rician /
  marginal Rayleigh port density factor and $N$-port joint envelope PDF, together with bridges to
  `ProbabilityTheory.rayleighPDFReal` and `TauCeti.Probability.noncentralChiPDFReal`.

## Source correspondence

* `Draft_SPAWC22.tex` (`arXiv:2205.01711v1`):
  - Section II, Eq. (1) (lines 75–80): `fasReferenceChannel`, `fasPortChannel`, `fasChannelVec`,
    `hasLaw_re_fasPortChannel`, `hasLaw_im_fasPortChannel`,
    `integral_norm_sq_fasReferenceChannel`, `integral_norm_sq_fasPortChannel`.
  - Section II, Eq. (2),  (lines 81–84): `spatialCorrelation`,
    `spatialCorrelationVec`, `abs_spatialCorrelation_le_one`, `spatialCorrelation_sq_le_one`,
    `spatialCorrelation_zero_width`, `spatialCorrelation_eq_zero_of_eq_besselJZero`,
    `two_pi_mul_038_lt_besselJZero_one`, `strictAntiOn_spatialCorrelation_Icc_038`,
    `spatialCorrelation_mem_Ioo_of_mem_Ioc_038`, `spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038`.
  - Section II, Eq. (3) (line 86): `fasEnvelope`, `le_fasEnvelope`, `fasEnvelope_nonneg`,
    `fasEnvelope_eq_reference_of_fullyCorrelated`.
  - Section II, Eq. (4),  (lines 89–93): `fasPortConditionalPDF`,
    `fasJointEnvelopePDF`, `fasPortConditionalPDF_zero_corr`,
    `fasPortConditionalPDF_zero_corr_eq_rayleighPDFReal`,
    `fasPortConditionalPDF_eq_noncentralChiPDFReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_01711

/-! ### Complex Gaussian channel model at the FAS ports -/

/-- Complex channel gain $h_1 = \sigma x_0 + j \sigma y_0$ at the reference port of a fluid antenna
system, where $\sigma$ is the channel scale and $x_0, y_0$ are the in-phase and quadrature Gaussian
components. -/
def fasReferenceChannel (σ x₀ y₀ : ℝ) : ℂ :=
  ((σ * x₀ : ℝ) : ℂ) + ((σ * y₀ : ℝ) : ℂ) * Complex.I

/-- Unfolds `fasReferenceChannel` to its defining complex expression. -/
theorem fasReferenceChannel_def (σ x₀ y₀ : ℝ) :
    fasReferenceChannel σ x₀ y₀ = ((σ * x₀ : ℝ) : ℂ) + ((σ * y₀ : ℝ) : ℂ) * Complex.I := by rfl

@[simp]
theorem fasReferenceChannel_re (σ x₀ y₀ : ℝ) :
    (fasReferenceChannel σ x₀ y₀).re = σ * x₀ := by
  simp [fasReferenceChannel]

@[simp]
theorem fasReferenceChannel_im (σ x₀ y₀ : ℝ) :
    (fasReferenceChannel σ x₀ y₀).im = σ * y₀ := by
  simp [fasReferenceChannel]

/-- Squared Euclidean norm $\lvert h_1\rvert^2 = \sigma^2 (x_0^2 + y_0^2)$ of the reference port
channel. -/
theorem norm_sq_fasReferenceChannel (σ x₀ y₀ : ℝ) :
    ‖fasReferenceChannel σ x₀ y₀‖ ^ 2 = σ ^ 2 * (x₀ ^ 2 + y₀ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [fasReferenceChannel_re, fasReferenceChannel_im]
  ring

/-- Complex channel gain
$h_k = \sigma (\sqrt{1 - \mu_k^2} x_k + \mu_k x_0) + j \sigma (\sqrt{1 - \mu_k^2} y_k + \mu_k y_0)$
at port $k$ of a fluid antenna system with spatial correlation parameter $\mu_k$ relative to the
reference port $(x_0, y_0)$. -/
def fasPortChannel (σ μ x₀ y₀ x y : ℝ) : ℂ :=
  ((σ * (√(1 - μ ^ 2) * x + μ * x₀) : ℝ) : ℂ) +
    ((σ * (√(1 - μ ^ 2) * y + μ * y₀) : ℝ) : ℂ) * Complex.I

/-- Unfolds `fasPortChannel` to its defining complex expression. -/
theorem fasPortChannel_def (σ μ x₀ y₀ x y : ℝ) :
    fasPortChannel σ μ x₀ y₀ x y =
      ((σ * (√(1 - μ ^ 2) * x + μ * x₀) : ℝ) : ℂ) +
        ((σ * (√(1 - μ ^ 2) * y + μ * y₀) : ℝ) : ℂ) * Complex.I := by rfl

@[simp]
theorem fasPortChannel_re (σ μ x₀ y₀ x y : ℝ) :
    (fasPortChannel σ μ x₀ y₀ x y).re = σ * (√(1 - μ ^ 2) * x + μ * x₀) := by
  simp [fasPortChannel]

@[simp]
theorem fasPortChannel_im (σ μ x₀ y₀ x y : ℝ) :
    (fasPortChannel σ μ x₀ y₀ x y).im = σ * (√(1 - μ ^ 2) * y + μ * y₀) := by
  simp [fasPortChannel]

/-- At zero correlation $\mu = 0$ and $(x, y) = (x_0, y_0)$, `fasPortChannel` coincides with
`fasReferenceChannel`. -/
@[simp]
theorem fasPortChannel_zero_self (σ x₀ y₀ : ℝ) :
    fasPortChannel σ 0 x₀ y₀ x₀ y₀ = fasReferenceChannel σ x₀ y₀ := by
  simp [fasPortChannel, fasReferenceChannel]

/-- At unit spatial correlation $\mu = 1$, port $k$ has identical channel gain to the reference
port: $h_k = h_1$ regardless of $(x_k, y_k)$. -/
@[simp]
theorem fasPortChannel_one (σ x₀ y₀ x y : ℝ) :
    fasPortChannel σ 1 x₀ y₀ x y = fasReferenceChannel σ x₀ y₀ := by
  simp [fasPortChannel, fasReferenceChannel]

/-- Squared Euclidean norm of `fasPortChannel` in terms of its in-phase and quadrature components.
-/
theorem norm_sq_fasPortChannel (σ μ x₀ y₀ x y : ℝ) :
    ‖fasPortChannel σ μ x₀ y₀ x y‖ ^ 2 =
      σ ^ 2 * ((√(1 - μ ^ 2) * x + μ * x₀) ^ 2 + (√(1 - μ ^ 2) * y + μ * y₀) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [fasPortChannel_re, fasPortChannel_im]
  ring

/-- Full $N$-port channel vector $(h_1, \dots, h_N)$ indexed by `Fin N`, where port `0` is the
reference port $h_1 = \sigma x_0 + j \sigma y_0$ and port `k` ($k \ge 1$) is given by
`fasPortChannel` with spatial correlation `μ k`. -/
def fasChannelVec {N : ℕ} (σ : ℝ) (μ : Fin N → ℝ) (x₀ y₀ : ℝ) (x y : Fin N → ℝ) (k : Fin N) : ℂ :=
  if k.val = 0 then fasReferenceChannel σ x₀ y₀
  else fasPortChannel σ (μ k) x₀ y₀ (x k) (y k)

/-- Unfolds `fasChannelVec` at port `k`. -/
theorem fasChannelVec_def {N : ℕ} (σ : ℝ) (μ : Fin N → ℝ) (x₀ y₀ : ℝ) (x y : Fin N → ℝ)
    (k : Fin N) :
    fasChannelVec σ μ x₀ y₀ x y k =
      if k.val = 0 then fasReferenceChannel σ x₀ y₀
      else fasPortChannel σ (μ k) x₀ y₀ (x k) (y k) := by rfl

@[simp]
theorem fasChannelVec_zero {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) (x₀ y₀ : ℝ)
    (x y : Fin N → ℝ) :
    fasChannelVec σ μ x₀ y₀ x y 0 = fasReferenceChannel σ x₀ y₀ := by
  simp [fasChannelVec]

/-- For a non-reference port $k \neq 0$, `fasChannelVec` reduces to `fasPortChannel`. -/
theorem fasChannelVec_of_ne_zero {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) (x₀ y₀ : ℝ)
    (x y : Fin N → ℝ) {k : Fin N} (hk : k ≠ 0) :
    fasChannelVec σ μ x₀ y₀ x y k = fasPortChannel σ (μ k) x₀ y₀ (x k) (y k) := by
  have hk' : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  simp [fasChannelVec, hk']

/-- In the fully correlated scenario $\mu_k = 1$ for all $k \ge 2$, every port channel in
`fasChannelVec` equals the reference channel $h_1$. -/
theorem fasChannelVec_eq_reference_of_forall_one {N : ℕ} (σ : ℝ) (μ : Fin N → ℝ)
    (hμ : ∀ k : Fin N, k.val ≠ 0 → μ k = 1) (x₀ y₀ : ℝ) (x y : Fin N → ℝ) (k : Fin N) :
    fasChannelVec σ μ x₀ y₀ x y k = fasReferenceChannel σ x₀ y₀ := by
  unfold fasChannelVec
  split_ifs with hk
  · rfl
  · rw [hμ k hk, fasPortChannel_one]

/-! ### Gaussian laws and second-moment identity $\mathbb{E}[\lvert h_k\rvert^2] = \sigma^2$ -/

section GaussianChannelMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For a zero-mean real Gaussian random variable $X$ with variance $v$, its second moment is
$\mathbb{E}[X^2] = v$. -/
theorem integral_sq_of_hasLaw_gaussianReal_zero {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, (X ω) ^ 2 ∂P = (v : ℝ) := by
  have hmap : ∫ ω, (X ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂gaussianReal 0 v := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
  rw [hmap, ← variance_fun_id_gaussianReal (μ := 0) (v := v),
    variance_eq_integral measurable_id'.aemeasurable]
  simp

/-- For a zero-mean real Gaussian random variable $X$ with variance $v$, $X^2$ is integrable. -/
theorem integrable_sq_of_hasLaw_gaussianReal_zero {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ (X ω) ^ 2) P := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← hX.map_eq] at hint
  exact hint.comp_aemeasurable hX.aemeasurable

/-- If $X_0$ and $X_k$ are independent zero-mean Gaussian random variables with variance $1/2$ and
$\mu^2 \le 1$, then the in-phase component
$\mathrm{Re}(h_k) = \sigma (\sqrt{1 - \mu^2} X_k + \mu X_0)$ has Gaussian distribution
$\mathcal{N}(0, \sigma^2 / 2)$ for any quadrature inputs $Y_0, Y_k$. -/
theorem hasLaw_re_fasPortChannel {X₀ Y₀ Xk Yk : Ω → ℝ} (σ μ : ℝ) (hμ : μ ^ 2 ≤ 1)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hXk : HasLaw Xk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindep : IndepFun Xk X₀ P) :
    HasLaw (fun ω ↦ (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).re)
      (gaussianReal 0 (σ ^ 2 / 2).toNNReal) P := by
  have h1 := gaussianReal_const_mul hXk (σ * √(1 - μ ^ 2))
  simp only [mul_zero] at h1
  have h2 := gaussianReal_const_mul hX₀ (σ * μ)
  simp only [mul_zero] at h2
  have hindep' : IndepFun (fun ω ↦ (σ * √(1 - μ ^ 2)) * Xk ω) (fun ω ↦ (σ * μ) * X₀ ω) P :=
    hindep.comp (by fun_prop) (by fun_prop)
  have hsum_map := gaussianReal_add_gaussianReal_of_indepFun hindep' h1 h2
  have hvar : NNReal.mk ((σ * √(1 - μ ^ 2)) ^ 2) (sq_nonneg _) * (2⁻¹ : ℝ≥0) +
      NNReal.mk ((σ * μ) ^ 2) (sq_nonneg _) * (2⁻¹ : ℝ≥0) =
      (σ ^ 2 / 2).toNNReal := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    have hsq : √(1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt (by linarith)
    calc (σ * √(1 - μ ^ 2)) ^ 2 * 2⁻¹ + (σ * μ) ^ 2 * 2⁻¹
        = σ ^ 2 * (√(1 - μ ^ 2) ^ 2 + μ ^ 2) * 2⁻¹ := by ring
      _ = σ ^ 2 / 2 := by rw [hsq]; ring
  have hfun : (fun ω ↦ (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).re) =
      ((fun ω ↦ (σ * √(1 - μ ^ 2)) * Xk ω) + (fun ω ↦ (σ * μ) * X₀ ω)) := by
    ext ω
    simp only [fasPortChannel_re, Pi.add_apply]
    ring
  rw [hfun]
  refine ⟨h1.aemeasurable.add h2.aemeasurable, ?_⟩
  simpa [hvar] using hsum_map

/-- If $Y_0$ and $Y_k$ are independent zero-mean Gaussian random variables with variance $1/2$ and
$\mu^2 \le 1$, then the quadrature component
$\mathrm{Im}(h_k) = \sigma (\sqrt{1 - \mu^2} Y_k + \mu Y_0)$ has Gaussian distribution
$\mathcal{N}(0, \sigma^2 / 2)$ for any in-phase inputs $X_0, X_k$. -/
theorem hasLaw_im_fasPortChannel {X₀ Y₀ Xk Yk : Ω → ℝ} (σ μ : ℝ) (hμ : μ ^ 2 ≤ 1)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hYk : HasLaw Yk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindep : IndepFun Yk Y₀ P) :
    HasLaw (fun ω ↦ (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).im)
      (gaussianReal 0 (σ ^ 2 / 2).toNNReal) P := by
  have h := hasLaw_re_fasPortChannel (Y₀ := X₀) (Yk := Xk) σ μ hμ hY₀ hYk hindep
  convert h using 1
  ext ω
  simp [fasPortChannel]

/-- The reference port channel $h_1 = \sigma x_0 + j \sigma y_0$ satisfies
$\mathbb{E}[\lvert h_1\rvert^2] = \sigma^2$ when $x_0, y_0$ are zero-mean Gaussian random variables
with variance $1/2$. -/
theorem integral_norm_sq_fasReferenceChannel {X₀ Y₀ : Ω → ℝ} (σ : ℝ)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P) :
    ∫ ω, ‖fasReferenceChannel σ (X₀ ω) (Y₀ ω)‖ ^ 2 ∂P = σ ^ 2 := by
  have hintX : Integrable (fun ω ↦ (X₀ ω) ^ 2) P :=
    integrable_sq_of_hasLaw_gaussianReal_zero hX₀
  have hintY : Integrable (fun ω ↦ (Y₀ ω) ^ 2) P :=
    integrable_sq_of_hasLaw_gaussianReal_zero hY₀
  simp_rw [norm_sq_fasReferenceChannel]
  rw [integral_const_mul, integral_add hintX hintY,
    integral_sq_of_hasLaw_gaussianReal_zero hX₀,
    integral_sq_of_hasLaw_gaussianReal_zero hY₀]
  push_cast
  ring

/-- Each port channel $h_k$ satisfies $\mathbb{E}[\lvert h_k\rvert^2] = \sigma^2$ when $x_0, x_k$
and $y_0, y_k$ are independent zero-mean Gaussian random variables with variance $1/2$ and
$\mu^2 \le 1$. -/
theorem integral_norm_sq_fasPortChannel {X₀ Y₀ Xk Yk : Ω → ℝ} (σ μ : ℝ) (hμ : μ ^ 2 ≤ 1)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hXk : HasLaw Xk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hYk : HasLaw Yk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindepX : IndepFun Xk X₀ P) (hindepY : IndepFun Yk Y₀ P) :
    ∫ ω, ‖fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)‖ ^ 2 ∂P = σ ^ 2 := by
  have hre := hasLaw_re_fasPortChannel (Y₀ := Y₀) (Yk := Yk) σ μ hμ hX₀ hXk hindepX
  have him := hasLaw_im_fasPortChannel (X₀ := X₀) (Xk := Xk) σ μ hμ hY₀ hYk hindepY
  have hintRe : Integrable (fun ω ↦ ((fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).re) ^ 2) P :=
    integrable_sq_of_hasLaw_gaussianReal_zero hre
  have hintIm : Integrable (fun ω ↦ ((fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).im) ^ 2) P :=
    integrable_sq_of_hasLaw_gaussianReal_zero him
  have hdecomp (ω : Ω) : ‖fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)‖ ^ 2 =
      ((fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).re) ^ 2 +
        ((fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).im) ^ 2 := by
    rw [norm_sq_fasPortChannel]
    simp only [fasPortChannel_re, fasPortChannel_im]
    ring
  simp_rw [hdecomp]
  rw [integral_add hintRe hintIm,
    integral_sq_of_hasLaw_gaussianReal_zero hre,
    integral_sq_of_hasLaw_gaussianReal_zero him,
    Real.coe_toNNReal _ (by positivity)]
  ring

end GaussianChannelMoments

/-! ### Spatial correlation via $J_0$ and monotonicity on $W \in [0, 0.38]$ -/

/-- Spatial correlation parameter $\mu_k = J_0\left(\frac{2\pi (k-1)}{N-1} W\right)$ for port
offset `j = k - 1` in an $N$-port linear fluid antenna system of normalized length $W$, where
`Real.besselJ 0` is the zero-order Bessel function of the first kind. -/
def spatialCorrelation (N : ℕ) (W : ℝ) (j : ℕ) : ℝ :=
  Real.besselJ 0 (2 * π * (j : ℝ) / ((N : ℝ) - 1) * W)

/-- Unfolds `spatialCorrelation` to `Real.besselJ 0`. -/
theorem spatialCorrelation_def (N : ℕ) (W : ℝ) (j : ℕ) :
    spatialCorrelation N W j = Real.besselJ 0 (2 * π * (j : ℝ) / ((N : ℝ) - 1) * W) := by rfl

/-- Vector of spatial correlation parameters $(\mu_1, \dots, \mu_N)$ indexed by `k : Fin N`, with
$\mu_1 = 0$ at the reference port `k.val = 0` and
$\mu_k = J_0\left(\frac{2\pi(k-1)}{N-1} W\right)$ for $k \ge 2$ (`k.val ≥ 1`). -/
def spatialCorrelationVec (N : ℕ) (W : ℝ) (k : Fin N) : ℝ :=
  if k.val = 0 then 0 else spatialCorrelation N W k.val

/-- Unfolds `spatialCorrelationVec`. -/
theorem spatialCorrelationVec_def (N : ℕ) (W : ℝ) (k : Fin N) :
    spatialCorrelationVec N W k = if k.val = 0 then 0 else spatialCorrelation N W k.val := by rfl

@[simp]
theorem spatialCorrelationVec_zero {N : ℕ} [NeZero N] (W : ℝ) :
    spatialCorrelationVec N W 0 = 0 := by
  simp [spatialCorrelationVec]

theorem spatialCorrelationVec_of_ne_zero {N : ℕ} (W : ℝ) {k : Fin N} (hk : k.val ≠ 0) :
    spatialCorrelationVec N W k = Real.besselJ 0 (2 * π * (k.val : ℝ) / ((N : ℝ) - 1) * W) := by
  simp [spatialCorrelationVec, spatialCorrelation, hk]

/-- Bridge between `spatialCorrelation` and `Complex.besselJ 0` along the real axis. -/
theorem ofReal_spatialCorrelation (N : ℕ) (W : ℝ) (j : ℕ) :
    (spatialCorrelation N W j : ℂ) =
      Complex.besselJ 0 ((2 * π * (j : ℝ) / ((N : ℝ) - 1) * W : ℝ) : ℂ) := by
  simpa [spatialCorrelation] using
    Real.ofReal_besselJ_natCast 0 (2 * π * (j : ℝ) / ((N : ℝ) - 1) * W)

/-- Every spatial correlation parameter satisfies $\lvert\mu_k\rvert \le 1$, since
$\lvert J_0(x)\rvert \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_spatialCorrelation_le_one (N : ℕ) (W : ℝ) (j : ℕ) :
    |spatialCorrelation N W j| ≤ 1 := by
  simpa [spatialCorrelation] using
    Real.abs_besselJ_natCast_le_one 0 (2 * π * (j : ℝ) / ((N : ℝ) - 1) * W)

/-- Every spatial correlation parameter satisfies $\mu_k^2 \le 1$. -/
theorem spatialCorrelation_sq_le_one (N : ℕ) (W : ℝ) (j : ℕ) :
    spatialCorrelation N W j ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_spatialCorrelation_le_one N W j, abs_nonneg (spatialCorrelation N W j)]

/-- Every entry of `spatialCorrelationVec` satisfies $\lvert\mu_k\rvert \le 1$. -/
theorem abs_spatialCorrelationVec_le_one {N : ℕ} (W : ℝ) (k : Fin N) :
    |spatialCorrelationVec N W k| ≤ 1 := by
  unfold spatialCorrelationVec
  split_ifs
  · simp
  · exact abs_spatialCorrelation_le_one N W k.val

/-- Every entry of `spatialCorrelationVec` satisfies $\mu_k^2 \le 1$. -/
theorem spatialCorrelationVec_sq_le_one {N : ℕ} (W : ℝ) (k : Fin N) :
    spatialCorrelationVec N W k ^ 2 ≤ 1 := by
  unfold spatialCorrelationVec
  split_ifs
  · norm_num
  · exact spatialCorrelation_sq_le_one N W k.val

/-- At zero antenna length $W = 0$, $\mu_k = J_0(0) = 1$ for every port offset $j$. -/
@[simp]
theorem spatialCorrelation_zero_width (N : ℕ) (j : ℕ) :
    spatialCorrelation N 0 j = 1 := by
  simp [spatialCorrelation]

/-- At a positive zero of $J_0$ (`Real.besselJZero m` for $m \ge 1$), the spatial correlation
vanishes. -/
theorem spatialCorrelation_eq_zero_of_eq_besselJZero {N : ℕ} {W : ℝ} {j m : ℕ} (hm : 1 ≤ m)
    (h : 2 * π * (j : ℝ) / ((N : ℝ) - 1) * W = Real.besselJZero m) :
    spatialCorrelation N W j = 0 := by
  rw [spatialCorrelation, h]
  exact Real.besselJ_besselJZero hm

/-- On $[0, 2.39]$, the zero-order Bessel function $J_0(x)$ is strictly positive. -/
theorem besselJ_zero_pos_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (239 / 100)) :
    0 < Real.besselJ 0 x := by
  set t : ℝ := (x / 2) ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht_le : t ≤ (239 / 200 : ℝ) ^ 2 := by
    dsimp [t]
    have h1 : x / 2 ≤ 239 / 200 := by linarith [hx.2]
    exact pow_le_pow_left₀ (by linarith [hx.1]) h1 2
  have hsum := Real.hasSum_besselJ_natCast 0 x
  simp only [Nat.cast_zero] at hsum
  let a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 0) / (j.factorial * (j + 0).factorial)
  have ha_eq (j : ℕ) : a j = (-1 : ℝ) ^ j * t ^ j / ((j.factorial : ℝ) ^ 2) := by
    dsimp [a, t]
    rw [pow_mul]
    ring
  have hpair_hasSum : HasSum (fun m : ℕ ↦ a (2 * m) + a (2 * m + 1)) (Real.besselJ 0 x) := by
    have hsumm : Summable a := hsum.summable
    have heven : Summable (fun m : ℕ ↦ a (2 * m)) :=
      hsumm.comp_injective (fun _ _ h ↦ by omega)
    have hodd : Summable (fun m : ℕ ↦ a (2 * m + 1)) :=
      hsumm.comp_injective (fun _ _ h ↦ by omega)
    have hadd := heven.hasSum.even_add_odd hodd.hasSum
    rw [hsum.unique hadd]
    exact heven.hasSum.add hodd.hasSum
  have hpair_nonneg (m : ℕ) (hm : 2 ≤ m) : 0 ≤ a (2 * m) + a (2 * m + 1) := by
    rw [ha_eq (2 * m), ha_eq (2 * m + 1)]
    have heven_pow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have hodd_pow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [heven_pow, hodd_pow, one_mul, neg_one_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
    have hfac : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * m)
    have hpos_fac : (0 : ℝ) < ((2 * m).factorial : ℝ) ^ 2 := by positivity
    have hden_ge : (16 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      have h5 : (5 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * m + 1)
      nlinarith
    have ht_le_16 : t ≤ 16 := by linarith [ht_le]
    rw [pow_succ, hfac, mul_pow]
    have hrat : t / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (ht_le_16.trans hden_ge)
    have hterm_nonneg : 0 ≤ t ^ (2 * m) / ((2 * m).factorial : ℝ) ^ 2 := by positivity
    calc t ^ (2 * m) * t / (((2 * m + 1 : ℕ) : ℝ) ^ 2 * ((2 * m).factorial : ℝ) ^ 2)
        = (t ^ (2 * m) / ((2 * m).factorial : ℝ) ^ 2) * (t / ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
          ring
      _ ≤ (t ^ (2 * m) / ((2 * m).factorial : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hrat hterm_nonneg
      _ = t ^ (2 * m) / ((2 * m).factorial : ℝ) ^ 2 := mul_one _
  have hge : (a 0 + a 1) + (a 2 + a 3) ≤ Real.besselJ 0 x := by
    have hsum_ge := hpair_hasSum.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hpair_nonneg m (by omega))
    rw [hpair_hasSum.tsum_eq] at hsum_ge
    simpa [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] using hsum_ge
  have hpoly : (a 0 + a 1) + (a 2 + a 3) = 1 - t + t ^ 2 / 4 - t ^ 3 / 36 := by
    rw [ha_eq 0, ha_eq 1, ha_eq 2, ha_eq 3]
    norm_num [Nat.factorial]
    ring
  rw [hpoly] at hge
  have hpoly_pos : 0 < 1 - t + t ^ 2 / 4 - t ^ 3 / 36 := by
    have hdiff : (1 - t + t ^ 2 / 4 - t ^ 3 / 36) -
        (1 - (239 / 200 : ℝ) ^ 2 + ((239 / 200 : ℝ) ^ 2) ^ 2 / 4 -
          ((239 / 200 : ℝ) ^ 2) ^ 3 / 36) =
        ((239 / 200 : ℝ) ^ 2 - t) *
          (1 - (t + (239 / 200 : ℝ) ^ 2) / 4 +
            (t ^ 2 + t * (239 / 200 : ℝ) ^ 2 + ((239 / 200 : ℝ) ^ 2) ^ 2) / 36) := by ring
    have hval : (0 : ℝ) < 1 - (239 / 200 : ℝ) ^ 2 + ((239 / 200 : ℝ) ^ 2) ^ 2 / 4 -
        ((239 / 200 : ℝ) ^ 2) ^ 3 / 36 := by norm_num
    have hfac2 : 0 ≤ 1 - (t + (239 / 200 : ℝ) ^ 2) / 4 +
        (t ^ 2 + t * (239 / 200 : ℝ) ^ 2 + ((239 / 200 : ℝ) ^ 2) ^ 2) / 36 := by nlinarith
    have hmul : 0 ≤ ((239 / 200 : ℝ) ^ 2 - t) *
        (1 - (t + (239 / 200 : ℝ) ^ 2) / 4 +
          (t ^ 2 + t * (239 / 200 : ℝ) ^ 2 + ((239 / 200 : ℝ) ^ 2) ^ 2) / 36) :=
      mul_nonneg (sub_nonneg.mpr ht_le) hfac2
    linarith
  exact hpoly_pos.trans_le hge

/-- The first positive zero $j_{0, 1}$ of $J_0$ satisfies $2.39 < j_{0, 1}$. -/
theorem lt_besselJZero_one_239_div_100 : (239 / 100 : ℝ) < Real.besselJZero 1 := by
  by_contra! hle
  have hpos := besselJ_zero_pos_of_mem_Icc ⟨(Real.besselJZero_pos le_rfl).le, hle⟩
  rw [Real.besselJ_besselJZero le_rfl] at hpos
  exact lt_irrefl 0 hpos

/-- For normalized antenna length $W = 0.38$, the maximum Bessel argument $2 \pi W$ lies strictly
below the first positive zero $j_{0, 1}$ of $J_0$. -/
theorem two_pi_mul_038_lt_besselJZero_one : 2 * π * (38 / 100 : ℝ) < Real.besselJZero 1 := by
  have hpi : π < 3.1416 := Real.pi_lt_d4
  linarith [lt_besselJZero_one_239_div_100]

/-- On $(0, j_{0, 1})$, the zero-order Bessel function $J_0$ is strictly positive. -/
theorem besselJ_zero_pos_of_mem_Ioo_besselJZero_one {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.besselJZero 1)) :
    0 < Real.besselJ 0 x := by
  have hcontJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  by_contra! hle
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1.le hcontJ0.continuousOn ⟨hle, by simp⟩
  have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h0 ↦ by
    rw [← h0, Real.besselJ_zero_zero] at hc0; norm_num at hc0
  have hle_inf : Real.besselJZero 1 ≤ c := by
    rw [Real.besselJZero_succ, Real.besselJZero_zero]
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hc0⟩
  linarith [hc.2, hx.2]

/-- On $[0, j_{0, 1}]$, the zero-order Bessel function $J_0$ is strictly decreasing. -/
theorem strictAntiOn_besselJ_zero_Icc_besselJZero_one :
    StrictAntiOn (Real.besselJ 0) (Icc 0 (Real.besselJZero 1)) := by
  have hcontJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hcont_mul : Continuous (fun y : ℝ ↦ y * Real.besselJ 0 y) := continuous_id.mul hcontJ0
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.besselJZero 1)) hcontJ0.continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [Real.deriv_besselJ_zero, neg_lt_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ y * Real.besselJ 1 y) (f' := fun y : ℝ ↦ y * Real.besselJ 0 y)
    (fun y _ ↦ Real.hasDerivAt_mul_besselJ_one y) (hcont_mul.intervalIntegrable 0 t)
  simp only [zero_mul, sub_zero] at hftc
  have hmid : 0 < t / 2 ∧ t / 2 < Real.besselJZero 1 :=
    ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  have hint_pos : 0 < ∫ y in (0 : ℝ)..t, y * Real.besselJ 0 y := by
    refine intervalIntegral.integral_pos ht.1 hcont_mul.continuousOn
      (fun y hy ↦ mul_nonneg hy.1.le
        (besselJ_zero_pos_of_mem_Ioo_besselJZero_one ⟨hy.1, hy.2.trans_lt ht.2⟩).le)
      ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩,
        mul_pos hmid.1 (besselJ_zero_pos_of_mem_Ioo_besselJZero_one hmid)⟩
  rw [hftc] at hint_pos
  exact pos_of_mul_pos_right hint_pos ht.1.le

/-- On $(0, j_{0, 1})$ (strictly before the first positive zero `Real.besselJZero 1` of $J_0$),
$J_0$ takes values strictly in $(0, 1)$: $0 < J_0(x) < 1$. -/
theorem besselJ_zero_mem_Ioo_of_mem_Ioo_besselJZero_one {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.besselJZero 1)) :
    Real.besselJ 0 x ∈ Ioo 0 1 := by
  refine ⟨besselJ_zero_pos_of_mem_Ioo_besselJZero_one hx, ?_⟩
  have hlt := strictAntiOn_besselJ_zero_Icc_besselJZero_one
    ⟨le_rfl, (Real.besselJZero_pos le_rfl).le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  rwa [Real.besselJ_zero_zero] at hlt

/-- For any $N \ge 2$, port offset $1 \le j \le N - 1$, and normalized antenna width $W > 0$ such
that $\frac{2\pi j}{N - 1} W < j_{0, 1}$, the spatial correlation $\mu_{j + 1}$ satisfies
$0 < \mu_{j + 1} < 1$ and $\mu_{j + 1}^2 < 1$. -/
theorem spatialCorrelation_mem_Ioo_of_lt_besselJZero_one {N j : ℕ} {W : ℝ}
    (hN : 2 ≤ N) (hj : 1 ≤ j) (hW : 0 < W)
    (harg : 2 * π * (j : ℝ) / ((N : ℝ) - 1) * W < Real.besselJZero 1) :
    spatialCorrelation N W j ∈ Ioo 0 1 ∧ spatialCorrelation N W j ^ 2 < 1 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have harg_pos : 0 < 2 * π * (j : ℝ) / ((N : ℝ) - 1) * W := by positivity
  have hmem := besselJ_zero_mem_Ioo_of_mem_Ioo_besselJZero_one ⟨harg_pos, harg⟩
  rw [← spatialCorrelation_def] at hmem
  exact ⟨hmem, by nlinarith [hmem.1, hmem.2]⟩

/-- For any $N \ge 2$ and port offset $1 \le j \le N - 1$, the spatial correlation
$W \mapsto \mu_{j + 1}(W)$ is strictly decreasing on $W \in [0, 0.38]$. -/
theorem strictAntiOn_spatialCorrelation_Icc_038 {N j : ℕ} (hN : 2 ≤ N) (hj1 : 1 ≤ j)
    (hjN : j ≤ N - 1) :
    StrictAntiOn (fun W : ℝ ↦ spatialCorrelation N W j) (Icc 0 (38 / 100)) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hj_le : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hjN
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
  have hcoef_pos : 0 < 2 * π * (j : ℝ) / ((N : ℝ) - 1) := by positivity
  have hcoef_le : 2 * π * (j : ℝ) / ((N : ℝ) - 1) ≤ 2 * π := by
    rw [div_le_iff₀ hN1]
    nlinarith [Real.pi_pos]
  intro W₁ hW₁ W₂ hW₂ hlt
  have harg_le (W : ℝ) (hW : W ∈ Icc (0 : ℝ) (38 / 100)) :
      2 * π * (j : ℝ) / ((N : ℝ) - 1) * W ∈ Icc 0 (Real.besselJZero 1) := by
    refine ⟨mul_nonneg hcoef_pos.le hW.1, ?_⟩
    have h1 : 2 * π * (j : ℝ) / ((N : ℝ) - 1) * W ≤ 2 * π * (38 / 100 : ℝ) :=
      mul_le_mul hcoef_le hW.2 hW.1 (by positivity)
    exact h1.trans two_pi_mul_038_lt_besselJZero_one.le
  dsimp only
  rw [spatialCorrelation_def, spatialCorrelation_def]
  exact strictAntiOn_besselJ_zero_Icc_besselJZero_one (harg_le W₁ hW₁) (harg_le W₂ hW₂)
    (mul_lt_mul_of_pos_left hlt hcoef_pos)

/-- For any $N \ge 2$, port offset $1 \le j \le N - 1$, and normalized antenna width
$W \in (0, 0.38]$, the spatial correlation $\mu_{j + 1}$ satisfies $0 < \mu_{j + 1} < 1$ and
$\mu_{j + 1}^2 < 1$. -/
theorem spatialCorrelation_mem_Ioo_of_mem_Ioc_038 {N j : ℕ} {W : ℝ}
    (hN : 2 ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N - 1) (hW : W ∈ Ioc (0 : ℝ) (38 / 100)) :
    spatialCorrelation N W j ∈ Ioo 0 1 ∧ spatialCorrelation N W j ^ 2 < 1 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hj_le : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hjN
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
  have hcoef_le : 2 * π * (j : ℝ) / ((N : ℝ) - 1) ≤ 2 * π := by
    rw [div_le_iff₀ hN1]
    nlinarith [Real.pi_pos]
  have harg : 2 * π * (j : ℝ) / ((N : ℝ) - 1) * W < Real.besselJZero 1 :=
    (mul_le_mul hcoef_le hW.2 hW.1.le (by positivity)).trans_lt two_pi_mul_038_lt_besselJZero_one
  exact spatialCorrelation_mem_Ioo_of_lt_besselJZero_one hN hj1 hW.1 harg

/-- For any $N \ge 2$ and normalized antenna width $W \in (0, 0.38]$, every entry of
`spatialCorrelationVec N W` satisfies $\mu_k^2 < 1$. -/
theorem spatialCorrelationVec_sq_lt_one_of_mem_Ioc_038 {N : ℕ} {W : ℝ}
    (hN : 2 ≤ N) (hW : W ∈ Ioc (0 : ℝ) (38 / 100)) (k : Fin N) :
    spatialCorrelationVec N W k ^ 2 < 1 := by
  by_cases hk : k.val = 0
  · simp [spatialCorrelationVec, hk]
  · simp only [spatialCorrelationVec_def, hk, ↓reduceIte]
    exact (spatialCorrelation_mem_Ioo_of_mem_Ioc_038 hN (by omega) (by omega) hW).2

/-! ### Strongest-port FAS envelope selection -/

/-- The selected FAS channel envelope $\lvert h_{\mathrm{FAS}}\rvert =
\max \{\lvert h_1\rvert, \dots, \lvert h_N\rvert\}$ across the $N$ ports. -/
def fasEnvelope {N : ℕ} [NeZero N] (h : Fin N → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖h k‖)

/-- Unfolds `fasEnvelope` to the supremum of port norms over `Fin N`. -/
theorem fasEnvelope_def {N : ℕ} [NeZero N] (h : Fin N → ℂ) :
    fasEnvelope h = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖h k‖) := by rfl

/-- The FAS envelope dominates the channel envelope at every port $k \in \mathrm{Fin}\, N$. -/
theorem le_fasEnvelope {N : ℕ} [NeZero N] (h : Fin N → ℂ) (k : Fin N) :
    ‖h k‖ ≤ fasEnvelope h :=
  Finset.le_sup' (fun i ↦ ‖h i‖) (Finset.mem_univ k)

/-- The FAS envelope is bounded above by $c$ iff every port envelope is bounded above by $c$. -/
@[simp]
theorem fasEnvelope_le_iff {N : ℕ} [NeZero N] (h : Fin N → ℂ) (c : ℝ) :
    fasEnvelope h ≤ c ↔ ∀ k : Fin N, ‖h k‖ ≤ c := by
  simp [fasEnvelope]

/-- The FAS envelope is nonnegative. -/
theorem fasEnvelope_nonneg {N : ℕ} [NeZero N] (h : Fin N → ℂ) :
    0 ≤ fasEnvelope h :=
  (norm_nonneg (h 0)).trans (le_fasEnvelope h 0)

/-- There exists a port $k$ attaining the maximum envelope $\lvert h_{\mathrm{FAS}}\rvert =
\lvert h_k\rvert$. -/
theorem exists_port_eq_fasEnvelope {N : ℕ} [NeZero N] (h : Fin N → ℂ) :
    ∃ k : Fin N, ‖h k‖ = fasEnvelope h := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖h i‖)
  exact ⟨k, hk.symm⟩

/-- In the fully correlated case $\mu_k = 1$ for all $k \ge 2$, switching among ports is
unnecessary and $\lvert h_{\mathrm{FAS}}\rvert = \lvert h_1\rvert$. -/
theorem fasEnvelope_eq_reference_of_fullyCorrelated {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ)
    (hμ : ∀ k : Fin N, k.val ≠ 0 → μ k = 1) (x₀ y₀ : ℝ) (x y : Fin N → ℝ) :
    fasEnvelope (fasChannelVec σ μ x₀ y₀ x y) = ‖fasReferenceChannel σ x₀ y₀‖ := by
  apply le_antisymm
  · rw [fasEnvelope_le_iff]
    intro k
    rw [fasChannelVec_eq_reference_of_forall_one σ μ hμ x₀ y₀ x y k]
  · simpa [fasChannelVec_zero] using le_fasEnvelope (fasChannelVec σ μ x₀ y₀ x y) 0

/-! ### Joint envelope PDF and canonical Rayleigh / Rice density bridges -/

/-- The individual port density factor
$$\frac{2 x_k}{\sigma^2 (1 - \mu_k^2)}
\exp\left(-\frac{x_k^2 + \mu_k^2 x_1^2}{\sigma^2 (1 - \mu_k^2)}\right)
I_0\left(\frac{2 \mu_k x_1 x_k}{\sigma^2 (1 - \mu_k^2)}\right)$$
appearing in the $N$-port joint envelope PDF. For $\mu_1 = 0$ at the reference port $k = 1$, this
is the Rayleigh marginal density of $\lvert h_1\rvert$; for $k \ge 2$, it is the conditional Rician
density of $\lvert h_k\rvert$ given $\lvert h_1\rvert = x_1$. -/
def fasPortConditionalPDF (σ μ x₁ xk : ℝ) : ℝ :=
  2 * xk / (σ ^ 2 * (1 - μ ^ 2)) *
    Real.exp (-(xk ^ 2 + μ ^ 2 * x₁ ^ 2) / (σ ^ 2 * (1 - μ ^ 2))) *
    Real.besselI 0 (2 * μ * x₁ * xk / (σ ^ 2 * (1 - μ ^ 2)))

/-- Unfolds `fasPortConditionalPDF`. -/
theorem fasPortConditionalPDF_def (σ μ x₁ xk : ℝ) :
    fasPortConditionalPDF σ μ x₁ xk =
      2 * xk / (σ ^ 2 * (1 - μ ^ 2)) *
        Real.exp (-(xk ^ 2 + μ ^ 2 * x₁ ^ 2) / (σ ^ 2 * (1 - μ ^ 2))) *
        Real.besselI 0 (2 * μ * x₁ * xk / (σ ^ 2 * (1 - μ ^ 2))) := by rfl

/-- At zero correlation $\mu = 0$ (in particular at the reference port $k = 1$ where $\mu_1 = 0$),
`fasPortConditionalPDF` reduces to $\frac{2 x_k}{\sigma^2} \exp(-x_k^2 / \sigma^2)$. -/
@[simp]
theorem fasPortConditionalPDF_zero_corr (σ x₁ xk : ℝ) :
    fasPortConditionalPDF σ 0 x₁ xk = 2 * xk / σ ^ 2 * Real.exp (-xk ^ 2 / σ ^ 2) := by
  simp [fasPortConditionalPDF]

/-- Bridge between the zero-correlation Rayleigh density factor and the canonical
`ProbabilityTheory.rayleighPDFReal (σ / √2)` density on $[0, \infty)$. -/
theorem fasPortConditionalPDF_zero_corr_eq_rayleighPDFReal {σ xk : ℝ} (hσ : 0 < σ)
    (hxk : 0 ≤ xk) (x₁ : ℝ) :
    fasPortConditionalPDF σ 0 x₁ xk = ProbabilityTheory.rayleighPDFReal (σ / √2) xk := by
  rw [fasPortConditionalPDF_zero_corr]
  rcases hxk.eq_or_lt with rfl | hxk_pos
  · simp [ProbabilityTheory.rayleighPDFReal_of_nonpos]
  · have hs : 0 < σ / √2 := div_pos hσ (Real.sqrt_pos.mpr two_pos)
    rw [ProbabilityTheory.rayleighPDFReal_of_pos hs hxk_pos, div_pow, Real.sq_sqrt two_pos.le]
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have h1 : xk / (σ ^ 2 / 2) = 2 * xk / σ ^ 2 := by field_simp [hσ2]
    have h2 : -xk ^ 2 / (2 * (σ ^ 2 / 2)) = -xk ^ 2 / σ ^ 2 := by field_simp [hσ2]
    rw [h1, h2]

@[simp]
theorem fasPortConditionalPDF_at_zero (σ μ x₁ : ℝ) :
    fasPortConditionalPDF σ μ x₁ 0 = 0 := by
  simp [fasPortConditionalPDF]

/-- `Real.besselI 0` is an even function: $I_0(-z) = I_0(z)$ for all $z \in \mathbb{R}$. -/
theorem besselI_zero_neg (z : ℝ) : Real.besselI 0 (-z) = Real.besselI 0 z := by
  have h1 := Real.hasSum_besselI_natCast 0 (-z)
  have h2 := Real.hasSum_besselI_natCast 0 z
  simp only [Nat.cast_zero, add_zero, pow_mul, neg_div, neg_sq] at h1 h2
  exact h1.unique h2

/-- `Real.besselI 0` is invariant under taking the absolute value of its argument:
$I_0(\lvert z\rvert) = I_0(z)$. -/
theorem besselI_zero_abs (z : ℝ) : Real.besselI 0 |z| = Real.besselI 0 z := by
  rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, besselI_zero_neg]

/-- `fasPortConditionalPDF` depends on $\mu$ only through $\lvert\mu\rvert$. -/
theorem fasPortConditionalPDF_abs_corr (σ μ x₁ xk : ℝ) :
    fasPortConditionalPDF σ |μ| x₁ xk = fasPortConditionalPDF σ μ x₁ xk := by
  unfold fasPortConditionalPDF
  rw [sq_abs]
  congr 1
  rcases abs_cases μ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, ← besselI_zero_neg]
    congr 1
    ring

/-- For $\sigma > 0$, $\mu^2 < 1$, and $x_k \ge 0$, `fasPortConditionalPDF` is nonnegative. -/
theorem fasPortConditionalPDF_nonneg {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (x₁ : ℝ)
    {xk : ℝ} (hxk : 0 ≤ xk) :
    0 ≤ fasPortConditionalPDF σ μ x₁ xk := by
  unfold fasPortConditionalPDF
  have hden : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  have hI : 0 < Real.besselI 0 (2 * μ * x₁ * xk / (σ ^ 2 * (1 - μ ^ 2))) :=
    Real.besselI_zero_left_pos _
  positivity

/-- Canonical Rice-distribution bridge: for $\sigma > 0$, $\mu^2 < 1$, $x_1 \ge 0$, and $x_k > 0$,
`fasPortConditionalPDF σ μ x₁ xk` coincides with `TauCeti`'s degree-two noncentral chi (Rice)
density `TauCeti.Probability.noncentralChiPDFReal 2` with scale
$s = \sqrt{\sigma^2 (1 - \mu^2) / 2}$ and mean norm $\nu = \lvert\mu\rvert x_1$. -/
theorem fasPortConditionalPDF_eq_noncentralChiPDFReal {σ μ x₁ xk : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hx₁ : 0 ≤ x₁) (hxk : 0 < xk) :
    fasPortConditionalPDF σ μ x₁ xk =
      TauCeti.Probability.noncentralChiPDFReal 2
        ((|μ| * x₁).toNNReal / (√(σ ^ 2 * (1 - μ ^ 2) / 2)).toNNReal)
        (√(σ ^ 2 * (1 - μ ^ 2) / 2)) xk := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  set s : ℝ := √(A / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = A / 2 := Real.sq_sqrt (by positivity)
  have htwo_s2 : 2 * s ^ 2 = A := by rw [hs2]; ring
  set ν : ℝ≥0 := (|μ| * x₁).toNNReal
  have hν : (ν : ℝ) = |μ| * x₁ := Real.coe_toNNReal _ (by positivity)
  rw [TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI ν hs hxk,
    hν, htwo_s2, ← fasPortConditionalPDF_abs_corr]
  unfold fasPortConditionalPDF
  have hA_abs : σ ^ 2 * (1 - |μ| ^ 2) = A := by
    dsimp [A]
    rw [sq_abs]
  rw [hA_abs]
  have h1 : xk / s ^ 2 = 2 * xk / A := by
    rw [hs2]
    field_simp [hA.ne']
  have h2 : xk * (|μ| * x₁) / s ^ 2 = 2 * |μ| * x₁ * xk / A := by
    rw [hs2]
    field_simp [hA.ne']
  have h3 : (|μ| * x₁) ^ 2 = |μ| ^ 2 * x₁ ^ 2 := by ring
  rw [h1, h2, h3]

/-- The $N$-port joint envelope PDF
$p_{\lvert h_1\rvert, \dots, \lvert h_N\rvert}(x_1, \dots, x_N)$, defined as the product over
ports $k \in \mathrm{Fin}\, N$ of `fasPortConditionalPDF σ (μ k) (x 0) (x k)` (with port `0` as
the reference port $x_1$ and $\mu_1 = \mu(0) = 0$). -/
def fasJointEnvelopePDF {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ k : Fin N, fasPortConditionalPDF σ (μ k) (x 0) (x k)

/-- Unfolds `fasJointEnvelopePDF` to its defining product over `Fin N`. -/
theorem fasJointEnvelopePDF_def {N : ℕ} [NeZero N] (σ : ℝ) (μ : Fin N → ℝ) (x : Fin N → ℝ) :
    fasJointEnvelopePDF σ μ x =
      ∏ k : Fin N, fasPortConditionalPDF σ (μ k) (x 0) (x k) := by rfl

/-- When $\sigma > 0$, $\mu_k^2 < 1$ for all $k$, and $x_k \ge 0$ for all $k$, the joint envelope
PDF `fasJointEnvelopePDF` is nonnegative. -/
theorem fasJointEnvelopePDF_nonneg {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    {μ : Fin N → ℝ} (hμ : ∀ k, μ k ^ 2 < 1) {x : Fin N → ℝ} (hx : ∀ k, 0 ≤ x k) :
    0 ≤ fasJointEnvelopePDF σ μ x :=
  Finset.prod_nonneg fun k _ ↦ fasPortConditionalPDF_nonneg hσ (hμ k) (x 0) (hx k)

end Papers.arxiv_2205_01711
