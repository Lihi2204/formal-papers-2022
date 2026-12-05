module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Baseband Signal Model and Integral Mutual Information of the ED-CD Splitting Receiver

This module formalizes Section II and the exact integral mutual information model in Section III of
Yanyan Wang, Wanchun Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent
Detection"* (`arXiv:2203.00909v1`):

1. **Baseband Digitized Signals Before and After Phase De-rotation (Section II, Eqs. (1)–(4))**:
   - `rawCDSignal` (Equation (1), ):
     $\tilde{Y}'_1 = \sqrt{\rho}(\sqrt{P}\tilde{h}\tilde{X} + \tilde{W}') + \tilde{Z}'$.
   - `rawEDSignal` (Equation (2), ):
     $Y_2 = \sqrt{1 - \rho}\|\sqrt{P}\tilde{h}\tilde{X} + \tilde{W}'\| + N$.
   - `phaseFactor`, `equivCDSignal` (Equation (3), ), and `equivEDSignal`
     (Equation (4), ): phase de-rotation
     $\tilde{Y}_1 = e^{-j\phi}\tilde{Y}'_1$, $\tilde{W} = e^{-j\phi}\tilde{W}'$,
     $\tilde{Z} = e^{-j\phi}\tilde{Z}'$ under $\tilde{h} = \|\tilde{h}\|e^{j\phi}$, with exact
     equivalence theorems `phaseDerotate_rawCDSignal_eq_equivCDSignal` and
     `rawEDSignal_eq_equivEDSignal` and boundary specializations at $\rho = 1$ (traditional CD
     receiver) and $\rho = 0$ (traditional ED receiver).
2. **Circularly Symmetric Complex Gaussian Density and Conditional Output Densities (Section III)**:
   - `complexGaussianPDF`: circularly symmetric complex Gaussian density
     $\mathcal{CN}(\mu, v)(z) = (\pi v)^{-1}\exp(-\|z - \mu\|^2 / v)$ on $\mathbb{C}$, factored into
     independent in-phase and quadrature `ProbabilityTheory.gaussianPDFReal` components of variance
     $v / 2$ (`complexGaussianPDF_eq_mul_gaussianPDFReal`), phase-rotation invariance at zero mean
     (`complexGaussianPDF_zero_phaseRotate`), and nonnegativity/positivity.
   - `condCDPDF`, `condEDPDF`, and `integrable_and_integral_condEDPDF`: conditional densities
     $f_{\tilde{Y}_1}(\tilde{y}_1 \mid \tilde{x}, \tilde{w})$ and
     $f_{Y_2}(y_2 \mid \tilde{x}, \tilde{w})$ and connection to `ProbabilityTheory.gaussianReal`.
3. **Marginal Joint Density and Exact Mutual Information Integral (Section III, Eqs. (5)–(6))**:
   - `condJointPDFGivenXW`, `condJointPDFGivenX`, and `jointOutputPDF` (Equation (6),
     ), with marginalization identity
     `jointOutputPDF_eq_integral_condJointPDFGivenX`.
   - `outputDiffEntropyBits`, `condOutputDiffEntropyBits`, and `exactSplittingMutualInfo`
     (Equation (5), ), with expansion identity
     `exactSplittingMutualInfo_eq_integral_add_integral`.

## Main declarations

- `Papers.arxiv_2203_00909.rawCDSignal`, `Papers.arxiv_2203_00909.rawEDSignal`
- `Papers.arxiv_2203_00909.equivCDSignal`, `Papers.arxiv_2203_00909.equivEDSignal`
- `Papers.arxiv_2203_00909.phaseDerotate_rawCDSignal_eq_equivCDSignal`,
  `Papers.arxiv_2203_00909.rawEDSignal_eq_equivEDSignal`
- `Papers.arxiv_2203_00909.complexGaussianPDF`,
  `Papers.arxiv_2203_00909.complexGaussianPDF_eq_mul_gaussianPDFReal`,
  `Papers.arxiv_2203_00909.complexGaussianPDF_zero_phaseRotate`
- `Papers.arxiv_2203_00909.condCDPDF`, `Papers.arxiv_2203_00909.condEDPDF`,
  `Papers.arxiv_2203_00909.integrable_and_integral_condEDPDF`,
  `Papers.arxiv_2203_00909.condJointPDFGivenXW`, `Papers.arxiv_2203_00909.condJointPDFGivenX`,
  `Papers.arxiv_2203_00909.jointOutputPDF`,
  `Papers.arxiv_2203_00909.jointOutputPDF_eq_integral_condJointPDFGivenX`
- `Papers.arxiv_2203_00909.outputDiffEntropyBits`,
  `Papers.arxiv_2203_00909.condOutputDiffEntropyBits`,
  `Papers.arxiv_2203_00909.exactSplittingMutualInfo`,
  `Papers.arxiv_2203_00909.exactSplittingMutualInfo_eq_integral_add_integral`
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Baseband Signals Before and After Phase De-rotation (Section II, Eqs. (1)–(4)) -/

/-- Phase rotation factor $e^{j\phi} \in \mathbb{C}$ for a real phase angle $\phi$. -/
noncomputable def phaseFactor (φ : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * Complex.I)

/-- Definitional unfolding of `phaseFactor`. -/
theorem phaseFactor_def (φ : ℝ) :
    phaseFactor φ = Complex.exp ((φ : ℂ) * Complex.I) := rfl

/-- The phase factor $e^{j\phi}$ has unit complex norm $\|e^{j\phi}\| = 1$. -/
@[simp, grind =]
theorem norm_phaseFactor (φ : ℝ) : ‖phaseFactor φ‖ = 1 := by
  rw [phaseFactor_def, Complex.norm_exp_ofReal_mul_I]

/-- Multiplying $e^{-j\phi}$ and $e^{j\phi}$ yields $1$. -/
@[simp, grind =]
theorem phaseFactor_neg_mul_self (φ : ℝ) :
    phaseFactor (-φ) * phaseFactor φ = 1 := by
  rw [phaseFactor_def, phaseFactor_def, ← Complex.exp_add]
  have hzero : ((-φ : ℝ) : ℂ) * Complex.I + (φ : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [hzero, Complex.exp_zero]

/-- Multiplying $e^{j\phi}$ and $e^{-j\phi}$ yields $1$. -/
@[simp, grind =]
theorem phaseFactor_mul_neg_self (φ : ℝ) :
    phaseFactor φ * phaseFactor (-φ) = 1 := by
  rw [mul_comm, phaseFactor_neg_mul_self]

/-- **Equation (1)**: baseband digitized coherent detection (CD) stream
before phase de-rotation,
$\tilde{Y}'_1 = \sqrt{\rho}\,(\sqrt{P}\tilde{h}\tilde{X} + \tilde{W}') + \tilde{Z}'$. -/
noncomputable def rawCDSignal (ρ P : ℝ) (h X W' Z' : ℂ) : ℂ :=
  (Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * h * X + W') + Z'

/-- Definitional unfolding of `rawCDSignal`. -/
theorem rawCDSignal_def (ρ P : ℝ) (h X W' Z' : ℂ) :
    rawCDSignal ρ P h X W' Z' =
      (Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * h * X + W') + Z' := rfl

/-- **Equation (2)**: baseband digitized envelope detection (ED) stream
before phase de-rotation,
$Y_2 = \sqrt{1 - \rho}\,\|\sqrt{P}\tilde{h}\tilde{X} + \tilde{W}'\| + N$. -/
noncomputable def rawEDSignal (ρ P : ℝ) (h X W' : ℂ) (N : ℝ) : ℝ :=
  Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * h * X + W'‖ + N

/-- Definitional unfolding of `rawEDSignal`. -/
theorem rawEDSignal_def (ρ P : ℝ) (h X W' : ℂ) (N : ℝ) :
    rawEDSignal ρ P h X W' N =
      Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * h * X + W'‖ + N := rfl

/-- **Equation (3)**: equivalent baseband CD signal after phase
de-rotation by $e^{-j\phi}$,
$\tilde{Y}_1 = \sqrt{\rho}\,(\sqrt{P}\|\tilde{h}\|\tilde{X} + \tilde{W}) + \tilde{Z}$. -/
noncomputable def equivCDSignal (ρ P : ℝ) (h X W Z : ℂ) : ℂ :=
  (Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + W) + Z

/-- Definitional unfolding of `equivCDSignal`. -/
theorem equivCDSignal_def (ρ P : ℝ) (h X W Z : ℂ) :
    equivCDSignal ρ P h X W Z =
      (Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + W) + Z := rfl

/-- **Equation (4)**: equivalent baseband ED signal after phase
de-rotation,
$Y_2 = \sqrt{1 - \rho}\,\|\sqrt{P}\|\tilde{h}\|\tilde{X} + \tilde{W}\| + N$. -/
noncomputable def equivEDSignal (ρ P : ℝ) (h X W : ℂ) (N : ℝ) : ℝ :=
  Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + W‖ + N

/-- Definitional unfolding of `equivEDSignal`. -/
theorem equivEDSignal_def (ρ P : ℝ) (h X W : ℂ) (N : ℝ) :
    equivEDSignal ρ P h X W N =
      Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + W‖ + N := rfl

/-- **Phase de-rotation equivalence for the CD branch (Section II, Equation (1) to Equation (3))**:
when $\tilde{h} = \|\tilde{h}\|e^{j\phi}$, $\tilde{W} = e^{-j\phi}\tilde{W}'$, and
$\tilde{Z} = e^{-j\phi}\tilde{Z}'$, the de-rotated signal $\tilde{Y}_1 = e^{-j\phi}\tilde{Y}'_1$
equals `equivCDSignal`. -/
theorem phaseDerotate_rawCDSignal_eq_equivCDSignal (ρ P φ : ℝ) (h X W' Z' : ℂ)
    (hh : h = (‖h‖ : ℂ) * phaseFactor φ) :
    phaseFactor (-φ) * rawCDSignal ρ P h X W' Z' =
      equivCDSignal ρ P h X (phaseFactor (-φ) * W') (phaseFactor (-φ) * Z') := by
  rw [rawCDSignal_def, equivCDSignal_def]
  conv_lhs => rw [hh]
  calc
    phaseFactor (-φ) *
        ((Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * ((‖h‖ : ℂ) * phaseFactor φ) * X + W') + Z')
      = (Real.sqrt ρ : ℂ) *
          ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * (phaseFactor (-φ) * phaseFactor φ) * X +
            phaseFactor (-φ) * W') +
          phaseFactor (-φ) * Z' := by ring
    _ = (Real.sqrt ρ : ℂ) *
          ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + phaseFactor (-φ) * W') +
          phaseFactor (-φ) * Z' := by
      rw [phaseFactor_neg_mul_self, mul_one]

/-- **Phase invariance for the ED branch (Section II, Equation (2) to Equation (4))**:
when $\tilde{h} = \|\tilde{h}\|e^{j\phi}$ and $\tilde{W} = e^{-j\phi}\tilde{W}'$, the envelope
detector output `rawEDSignal` equals `equivEDSignal`. -/
theorem rawEDSignal_eq_equivEDSignal (ρ P φ : ℝ) (h X W' : ℂ) (N : ℝ)
    (hh : h = (‖h‖ : ℂ) * phaseFactor φ) :
    rawEDSignal ρ P h X W' N =
      equivEDSignal ρ P h X (phaseFactor (-φ) * W') N := by
  rw [rawEDSignal_def, equivEDSignal_def]
  congr 2
  have hfactor :
      (Real.sqrt P : ℂ) * h * X + W' =
        phaseFactor φ * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + phaseFactor (-φ) * W') := by
    conv_lhs => rw [hh]
    calc
      (Real.sqrt P : ℂ) * ((‖h‖ : ℂ) * phaseFactor φ) * X + W'
        = phaseFactor φ * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X) +
            (phaseFactor φ * phaseFactor (-φ)) * W' := by
          rw [phaseFactor_mul_neg_self, one_mul]; ring
      _ = phaseFactor φ * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + phaseFactor (-φ) * W') := by
          ring
  rw [hfactor, norm_mul, norm_phaseFactor, one_mul]

/-- At $\rho = 0$ (traditional ED receiver), the CD branch carries only conversion noise
$\tilde{Z}$. -/
@[simp, grind =]
theorem equivCDSignal_zero (P : ℝ) (h X W Z : ℂ) :
    equivCDSignal 0 P h X W Z = Z := by
  simp [equivCDSignal_def]

/-- At $\rho = 1$ (traditional CD receiver), the CD branch receives the full signal-plus-antenna
noise $\sqrt{P}\|\tilde{h}\|\tilde{X} + \tilde{W} + \tilde{Z}$. -/
@[simp, grind =]
theorem equivCDSignal_one (P : ℝ) (h X W Z : ℂ) :
    equivCDSignal 1 P h X W Z = (Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + W + Z := by
  simp [equivCDSignal_def]

/-- At $\rho = 0$ (traditional ED receiver), the ED branch receives the full envelope
$\|\sqrt{P}\|\tilde{h}\|\tilde{X} + \tilde{W}\| + N$. -/
@[simp, grind =]
theorem equivEDSignal_zero (P : ℝ) (h X W : ℂ) (N : ℝ) :
    equivEDSignal 0 P h X W N = ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * X + W‖ + N := by
  simp [equivEDSignal_def]

/-- At $\rho = 1$ (traditional CD receiver), the ED branch carries only rectifier noise $N$. -/
@[simp, grind =]
theorem equivEDSignal_one (P : ℝ) (h X W : ℂ) (N : ℝ) :
    equivEDSignal 1 P h X W N = N := by
  simp [equivEDSignal_def]

/-! ### 2. Complex Gaussian Density and Conditional Output Densities (Section III) -/

/-- The circularly symmetric complex Gaussian probability density function
$f_{\mathcal{CN}(\mu, v)}(z) = (\pi v)^{-1} \exp(-\|z - \mu\|^2 / v)$ on $\mathbb{C}$ with mean
$\mu \in \mathbb{C}$ and total variance $v > 0$ (so the independent real and imaginary components
each have variance $v / 2$). -/
noncomputable def complexGaussianPDF (μ : ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq (z - μ) / v)

/-- Definitional unfolding of `complexGaussianPDF`. -/
theorem complexGaussianPDF_def (μ : ℂ) (v : ℝ) (z : ℂ) :
    complexGaussianPDF μ v z =
      (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq (z - μ) / v) := rfl

/-- For $v \ge 0$, `complexGaussianPDF μ v z` is nonnegative. -/
theorem complexGaussianPDF_nonneg (μ : ℂ) {v : ℝ} (hv : 0 ≤ v) (z : ℂ) :
    0 ≤ complexGaussianPDF μ v z := by
  rw [complexGaussianPDF_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_nonneg hv)) (Real.exp_nonneg _)

/-- For $v > 0$, `complexGaussianPDF μ v z` is strictly positive. -/
theorem complexGaussianPDF_pos (μ : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < complexGaussianPDF μ v z := by
  rw [complexGaussianPDF_def]
  exact mul_pos (inv_pos.mpr (mul_pos Real.pi_pos hv)) (Real.exp_pos _)

/-- **Factorization of $\mathcal{CN}(\mu, v)$ into in-phase and quadrature `gaussianPDFReal`**:
for $v > 0$, the circularly symmetric complex Gaussian density with variance $v$ equals the product
of independent real Gaussian densities `ProbabilityTheory.gaussianPDFReal` of variance $v / 2$ on
the real and imaginary parts. -/
theorem complexGaussianPDF_eq_mul_gaussianPDFReal (μ : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    complexGaussianPDF μ v z =
      gaussianPDFReal μ.re (v / 2).toNNReal z.re *
        gaussianPDFReal μ.im (v / 2).toNNReal z.im := by
  have hv2 : 0 < v / 2 := half_pos hv
  rw [complexGaussianPDF_def, gaussianPDFReal_def, gaussianPDFReal_def,
    Real.coe_toNNReal (v / 2) hv2.le]
  have hpi : 0 < Real.pi * v := mul_pos Real.pi_pos hv
  have h2v : 2 * (v / 2) = v := by ring
  have h2piv : 2 * Real.pi * (v / 2) = Real.pi * v := by ring
  rw [h2v, h2piv]
  have hsqrt :
      (Real.sqrt (Real.pi * v))⁻¹ * (Real.sqrt (Real.pi * v))⁻¹ = (Real.pi * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpi.le]
  have hnorm :
      -Complex.normSq (z - μ) / v =
        -(z.re - μ.re) ^ 2 / v + -(z.im - μ.im) ^ 2 / v := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [hnorm, Real.exp_add]
  calc
    (Real.pi * v)⁻¹ *
        (Real.exp (-(z.re - μ.re) ^ 2 / v) * Real.exp (-(z.im - μ.im) ^ 2 / v))
      = ((Real.sqrt (Real.pi * v))⁻¹ * (Real.sqrt (Real.pi * v))⁻¹) *
          (Real.exp (-(z.re - μ.re) ^ 2 / v) * Real.exp (-(z.im - μ.im) ^ 2 / v)) := by
        rw [hsqrt]
    _ = (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(z.re - μ.re) ^ 2 / v) *
          ((Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(z.im - μ.im) ^ 2 / v)) := by
        ring

/-- **Phase-rotation invariance of the zero-mean complex Gaussian density**:
for every $\phi \in \mathbb{R}$, $f_{\mathcal{CN}(0, v)}(e^{j\phi} z) = f_{\mathcal{CN}(0, v)}(z)$.
This justifies that the phase-rotated noises $\tilde{W} = e^{-j\phi}\tilde{W}'$ and
$\tilde{Z} = e^{-j\phi}\tilde{Z}'$ in Section II preserve the distributions
$\mathcal{CN}(0, \sigma_{\mathrm{A}}^2)$ and $\mathcal{CN}(0, \sigma_{\mathrm{cov}}^2)$. -/
@[simp, grind =]
theorem complexGaussianPDF_zero_phaseRotate (φ v : ℝ) (z : ℂ) :
    complexGaussianPDF 0 v (phaseFactor φ * z) = complexGaussianPDF 0 v z := by
  have hns : Complex.normSq (phaseFactor φ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_phaseFactor, one_pow]
  simp [complexGaussianPDF_def, hns]

/-- **Conditional CD output PDF** $f_{\tilde{Y}_1}(\tilde{y}_1 \mid \tilde{x}, \tilde{w})$
(Section III, line 193):
$\mathcal{CN}\bigl(\sqrt{\rho}(\sqrt{P}\|\tilde{h}\|\tilde{x} + \tilde{w}),
\sigma_{\mathrm{cov}}^2\bigr)$. -/
noncomputable def condCDPDF (ρ P : ℝ) (h : ℂ) (σ_cov_sq : ℝ) (x w y₁ : ℂ) : ℝ :=
  complexGaussianPDF ((Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w)) σ_cov_sq y₁

/-- Definitional unfolding of `condCDPDF`. -/
theorem condCDPDF_def (ρ P : ℝ) (h : ℂ) (σ_cov_sq : ℝ) (x w y₁ : ℂ) :
    condCDPDF ρ P h σ_cov_sq x w y₁ =
      complexGaussianPDF
        ((Real.sqrt ρ : ℂ) * ((Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w)) σ_cov_sq y₁ := rfl

/-- **Conditional ED output PDF** $f_{Y_2}(y_2 \mid \tilde{x}, \tilde{w})$ (Section III, line 193):
$\mathcal{N}\bigl(\sqrt{1 - \rho}\,\|\sqrt{P}\|\tilde{h}\|\tilde{x} + \tilde{w}\|,
\sigma_{\mathrm{rec}}^2\bigr)$, stated on `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def condEDPDF (ρ P : ℝ) (h : ℂ) (σ_rec_sq : ℝ) (x w : ℂ) (y₂ : ℝ) : ℝ :=
  gaussianPDFReal
    (Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w‖)
    σ_rec_sq.toNNReal y₂

/-- Definitional unfolding of `condEDPDF`. -/
theorem condEDPDF_def (ρ P : ℝ) (h : ℂ) (σ_rec_sq : ℝ) (x w : ℂ) (y₂ : ℝ) :
    condEDPDF ρ P h σ_rec_sq x w y₂ =
      gaussianPDFReal
        (Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w‖)
        σ_rec_sq.toNNReal y₂ := rfl

/-- For $\sigma_{\mathrm{rec}}^2 > 0$, `condEDPDF ρ P h σ_rec_sq x w` is nonnegative, integrable,
and integrates to $1$ on $\mathbb{R}$, and its density measure equals the canonical Gaussian law
`ProbabilityTheory.gaussianReal`. -/
theorem integrable_and_integral_condEDPDF (ρ P : ℝ) (h : ℂ) {σ_rec_sq : ℝ} (hrec : 0 < σ_rec_sq)
    (x w : ℂ) :
    (∀ y₂, 0 ≤ condEDPDF ρ P h σ_rec_sq x w y₂) ∧
      Integrable (condEDPDF ρ P h σ_rec_sq x w) volume ∧
      (∫ y₂, condEDPDF ρ P h σ_rec_sq x w y₂ = 1) ∧
      volume.withDensity (fun y₂ ↦ ENNReal.ofReal (condEDPDF ρ P h σ_rec_sq x w y₂)) =
        gaussianReal (Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w‖)
          σ_rec_sq.toNNReal := by
  have hne : σ_rec_sq.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hrec).ne'
  have hfun :
      condEDPDF ρ P h σ_rec_sq x w =
        gaussianPDFReal (Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w‖)
          σ_rec_sq.toNNReal :=
    funext (condEDPDF_def ρ P h σ_rec_sq x w)
  rw [hfun]
  refine ⟨fun y₂ ↦ gaussianPDFReal_nonneg _ _ y₂, ?_, integral_gaussianPDFReal_eq_one _ hne, ?_⟩
  · simpa using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := Real.sqrt (1 - ρ) * ‖(Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + w‖)
        (v := σ_rec_sq.toNNReal) hne).mp (integrable_const (1 : ℝ))
  · rw [gaussianReal_of_var_ne_zero _ hne]
    rfl

/-! ### 3. Marginal Density and Exact Mutual Information Integral (Section III, Eqs. (5)–(6)) -/

/-- Conditional joint density of $(\tilde{Y}_1, Y_2)$ given $(\tilde{X}, \tilde{W}) = (\tilde{x},
\tilde{w})$ (Section III, Equation (6), line 188): by conditional independence of the processing
noises $\tilde{Z}$ and $N$ given $(\tilde{X}, \tilde{W})$,
$f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2 \mid \tilde{x}, \tilde{w}) =
f_{\tilde{Y}_1}(\tilde{y}_1 \mid \tilde{x}, \tilde{w})\,
f_{Y_2}(y_2 \mid \tilde{x}, \tilde{w})$. -/
noncomputable def condJointPDFGivenXW (ρ P : ℝ) (h : ℂ) (σ_cov_sq σ_rec_sq : ℝ)
    (x w y₁ : ℂ) (y₂ : ℝ) : ℝ :=
  condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂

/-- Definitional unfolding of `condJointPDFGivenXW`. -/
theorem condJointPDFGivenXW_def (ρ P : ℝ) (h : ℂ) (σ_cov_sq σ_rec_sq : ℝ)
    (x w y₁ : ℂ) (y₂ : ℝ) :
    condJointPDFGivenXW ρ P h σ_cov_sq σ_rec_sq x w y₁ y₂ =
      condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ := rfl

/-- Conditional joint PDF $f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2 \mid \tilde{x})$ given the
transmitted symbol $\tilde{x}$ (Section III, lines 191–192):
$\int_{\mathbb{C}} f_{\tilde{Y}_1}(\tilde{y}_1 \mid \tilde{x}, \tilde{w})\,
f_{Y_2}(y_2 \mid \tilde{x}, \tilde{w})\, f_{\tilde{W}}(\tilde{w})\,\mathrm{d}\tilde{w}$,
where $f_{\tilde{W}} = \mathcal{CN}(0, \sigma_{\mathrm{A}}^2)$. -/
noncomputable def condJointPDFGivenX (ρ P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ)
    (x y₁ : ℂ) (y₂ : ℝ) : ℝ :=
  ∫ w : ℂ,
    condCDPDF ρ P h σ_cov_sq x w y₁ *
      condEDPDF ρ P h σ_rec_sq x w y₂ *
      complexGaussianPDF 0 σ_A_sq w

/-- Definitional unfolding of `condJointPDFGivenX`. -/
theorem condJointPDFGivenX_def (ρ P : ℝ) (h : ℂ) (σ_A_sq σ_cov_sq σ_rec_sq : ℝ)
    (x y₁ : ℂ) (y₂ : ℝ) :
    condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ =
      ∫ w : ℂ,
        condCDPDF ρ P h σ_cov_sq x w y₁ *
          condEDPDF ρ P h σ_rec_sq x w y₂ *
          complexGaussianPDF 0 σ_A_sq w := rfl

/-- **Equation (6)**: marginal joint PDF
$f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2)$ of the splitting receiver outputs under an input PDF
$f_{\tilde{X}} : \mathbb{C} \to \mathbb{R}$,
$\int_{\mathbb{C}} \int_{\mathbb{C}} f_{\tilde{Y}_1}(\tilde{y}_1 \mid \tilde{x}, \tilde{w})\,
f_{Y_2}(y_2 \mid \tilde{x}, \tilde{w})\, f_{\tilde{X}}(\tilde{x})\,
f_{\tilde{W}}(\tilde{w})\,\mathrm{d}\tilde{w}\,\mathrm{d}\tilde{x}$. -/
noncomputable def jointOutputPDF (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) (y₁ : ℂ) (y₂ : ℝ) : ℝ :=
  ∫ x : ℂ, ∫ w : ℂ,
    condCDPDF ρ P h σ_cov_sq x w y₁ *
      condEDPDF ρ P h σ_rec_sq x w y₂ *
      fX x *
      complexGaussianPDF 0 σ_A_sq w

/-- Definitional unfolding of `jointOutputPDF`. -/
theorem jointOutputPDF_def (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) (y₁ : ℂ) (y₂ : ℝ) :
    jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ =
      ∫ x : ℂ, ∫ w : ℂ,
        condCDPDF ρ P h σ_cov_sq x w y₁ *
          condEDPDF ρ P h σ_rec_sq x w y₂ *
          fX x *
          complexGaussianPDF 0 σ_A_sq w := rfl

/-- **Marginalization of `condJointPDFGivenX` into `jointOutputPDF` (Section III, Eq. (6))**:
integrating $f_{\tilde{X}}(\tilde{x})\, f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2 \mid \tilde{x})$ over
$\tilde{x} \in \mathbb{C}$ reproduces the double integral `jointOutputPDF` of Equation (6). -/
theorem jointOutputPDF_eq_integral_condJointPDFGivenX (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) (y₁ : ℂ) (y₂ : ℝ) :
    jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ =
      ∫ x : ℂ, fX x * condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ := by
  rw [jointOutputPDF_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [condJointPDFGivenX_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  ring

/-- Standard Gaussian input density $f_{\tilde{X}} = \mathcal{CN}(0, 1)$ adopted in Section III
(line 196). -/
noncomputable def standardComplexGaussianInputPDF (x : ℂ) : ℝ :=
  complexGaussianPDF 0 1 x

/-- Definitional unfolding of `standardComplexGaussianInputPDF`. -/
theorem standardComplexGaussianInputPDF_def (x : ℂ) :
    standardComplexGaussianInputPDF x = complexGaussianPDF 0 1 x := rfl

/-- Joint output differential entropy $\mathcal{H}(\tilde{Y}_1, Y_2)$ in bits (first integral in
Equation (5), ):
$-\int_{\mathbb{R}} \int_{\mathbb{C}} f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2)
\log_2 f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2)\,\mathrm{d}\tilde{y}_1\,\mathrm{d}y_2$. -/
noncomputable def outputDiffEntropyBits (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  -∫ y₂ : ℝ, ∫ y₁ : ℂ,
    jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ *
      Real.logb 2 (jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂)

/-- Definitional unfolding of `outputDiffEntropyBits`. -/
theorem outputDiffEntropyBits_def (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    outputDiffEntropyBits fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      -∫ y₂ : ℝ, ∫ y₁ : ℂ,
        jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ *
          Real.logb 2 (jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂) := rfl

/-- Conditional output differential entropy $\mathcal{H}(\tilde{Y}_1, Y_2 \mid \tilde{X})$ in bits
(negative of the second integral in Equation (5), ):
$-\int_{\mathbb{C}} \int_{\mathbb{C}} \int_{\mathbb{R}} f_{\tilde{X}}(\tilde{x})\,
f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2 \mid \tilde{x})
\log_2 f_{\tilde{Y}_1, Y_2}(\tilde{y}_1, y_2 \mid \tilde{x})\,
\mathrm{d}y_2\,\mathrm{d}\tilde{y}_1\,\mathrm{d}\tilde{x}$. -/
noncomputable def condOutputDiffEntropyBits (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  -∫ x : ℂ, ∫ y₁ : ℂ, ∫ y₂ : ℝ,
    fX x * condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ *
      Real.logb 2 (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂)

/-- Definitional unfolding of `condOutputDiffEntropyBits`. -/
theorem condOutputDiffEntropyBits_def (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    condOutputDiffEntropyBits fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      -∫ x : ℂ, ∫ y₁ : ℂ, ∫ y₂ : ℝ,
        fX x * condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ *
          Real.logb 2 (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) := rfl

/-- **Equation (5)**: exact mutual information
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2) =
\mathcal{H}(\tilde{Y}_1, Y_2) - \mathcal{H}(\tilde{Y}_1, Y_2 \mid \tilde{X})$ in bits between the
input $\tilde{X}$ and the joint splitting receiver output $(\tilde{Y}_1, Y_2)$. -/
noncomputable def exactSplittingMutualInfo (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  outputDiffEntropyBits fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
    condOutputDiffEntropyBits fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq

/-- Definitional unfolding of `exactSplittingMutualInfo`. -/
theorem exactSplittingMutualInfo_def (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    exactSplittingMutualInfo fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      outputDiffEntropyBits fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq -
        condOutputDiffEntropyBits fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq := rfl

/-- **Equation (5) integral expansion** (, lines 176–180):
$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)$ expands as the sum of the negative unconditional entropy
integral and the positive conditional entropy integral. -/
theorem exactSplittingMutualInfo_eq_integral_add_integral (fX : ℂ → ℝ) (ρ P : ℝ) (h : ℂ)
    (σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    exactSplittingMutualInfo fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      (-∫ y₂ : ℝ, ∫ y₁ : ℂ,
        jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂ *
          Real.logb 2 (jointOutputPDF fX ρ P h σ_A_sq σ_cov_sq σ_rec_sq y₁ y₂)) +
      (∫ x : ℂ, ∫ y₁ : ℂ, ∫ y₂ : ℝ,
        fX x * condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ *
          Real.logb 2 (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂)) := by
  rw [exactSplittingMutualInfo_def, outputDiffEntropyBits_def, condOutputDiffEntropyBits_def,
    sub_neg_eq_add]

end Papers.arxiv_2203_00909
