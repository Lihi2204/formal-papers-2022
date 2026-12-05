module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson de Souza Junior, Taufik Abrao,
   "RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-m Channels",
   arXiv:2204.01900 (v1), https://arxiv.org/abs/2204.01900. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Probability.Distributions.Rayleigh
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Nakagami.Moments
import Mathlib.Probability.Independence.Integration

/-!
# RIS-Aided Cooperative FD-SWIPT-NOMA System Model and Channel Statistics

This module formalizes the downlink reconfigurable intelligent surface (RIS)-assisted cooperative
full-duplex simultaneous wireless information and power transfer non-orthogonal multiple access
(FD-SWIPT-NOMA) system model and statistical channel characterization over Nakagami-$m$ fading
links.

## Main declarations

* `Papers.arxiv_2204_01900.risPhaseMatrix`, `Papers.arxiv_2204_01900.cascadedChannel`,
  `Papers.arxiv_2204_01900.coherentPhase`, `Papers.arxiv_2204_01900.risCascadeD1Amp`,
  `Papers.arxiv_2204_01900.risCascadeD2Amp`: diagonal RIS phase-shift matrix, lossless unitary
  relation, cascaded complex channels, coherent phase alignment for the cell-center relay $D_1$,
  and exact coherent phase-cancellation theorems `cascadedChannel_coherentPhase`,
  `norm_sq_cascadedChannel_coherentPhase`, and `norm_sq_cascadedChannel`.
* `Papers.arxiv_2204_01900.superimposedSignal`, `Papers.arxiv_2204_01900.receivedSignalD1`,
  `Papers.arxiv_2204_01900.receivedSignalD2`, `Papers.arxiv_2204_01900.ehLogistic`,
  `Papers.arxiv_2204_01900.harvestedPower`: NOMA superimposed signal observations and practical
  non-linear logistic energy harvesting circuit model, with monotonicity, saturation bound, and
  high-power saturation limit `tendsto_harvestedPower_atTop`.
* `Papers.arxiv_2204_01900.sinrD1x2`, `Papers.arxiv_2204_01900.sinrD1x1`,
  `Papers.arxiv_2204_01900.sinrD2S`, `Papers.arxiv_2204_01900.snrD2D1`,
  `Papers.arxiv_2204_01900.sinrD2`, `Papers.arxiv_2204_01900.targetSinr`: decoding SINRs and
  maximum-ratio combining SINR at $D_1$ and $D_2$, with asymptotic limit `tendsto_sinrD2S_atTop`.
* `Papers.arxiv_2204_01900.nakagamiMean`, `Papers.arxiv_2204_01900.gammaShapeX1`,
  `Papers.arxiv_2204_01900.gammaScaleX1`, `Papers.arxiv_2204_01900.gammaMoment`,
  `Papers.arxiv_2204_01900.k1Param`, `Papers.arxiv_2204_01900.theta1Param`: Nakagami-$m$ and
  Rayleigh/Gamma/Exponential channel statistics, exact mean and variance matching for the RIS
  cascade sum $X_1 = \sum_{n=1}^N |h_{ss,n}| |h_{s1,n}|$, and second- and fourth-moment matching
  for $X_1^2$.

## Source correspondence

* `arXiv:2204.01900v1`, Section II, Eqs. (5), (6), (8), and (11).
* `arXiv:2204.01900v1`, Section III-A, Eqs. (22) and (23).
-/

public section

namespace Papers.arxiv_2204_01900

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Matrix Topology

/-! ### Section II: RIS Phase-Shift Matrix and Cascaded Channels -/

/-- Diagonal RIS phase-shift matrix $\mathbf{\Phi} = \mathrm{diag}(e^{i\phi_1}, \dots, e^{i\phi_N})$
for an $N$-element lossless reflecting surface. -/
noncomputable def risPhaseMatrix {N : ℕ} (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * φ n)

theorem risPhaseMatrix_def {N : ℕ} (φ : Fin N → ℝ) :
    risPhaseMatrix φ = Matrix.diagonal fun n ↦ Complex.exp (Complex.I * φ n) := by
  rfl

@[simp, grind =]
theorem risPhaseMatrix_apply_same {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    risPhaseMatrix φ n n = Complex.exp (Complex.I * φ n) := by
  simp [risPhaseMatrix_def]

theorem risPhaseMatrix_apply_ne {N : ℕ} (φ : Fin N → ℝ) {m n : Fin N} (h : m ≠ n) :
    risPhaseMatrix φ m n = 0 := by
  simp [risPhaseMatrix_def, h]

/-- The diagonal RIS phase-shift matrix is unitary (lossless reflection):
$\mathbf{\Phi}^{\mathrm{H}} \mathbf{\Phi} = \mathbf{I}_N$. -/
theorem risPhaseMatrix_conjTranspose_mul_self {N : ℕ} (φ : Fin N → ℝ) :
    (risPhaseMatrix φ).conjTranspose * risPhaseMatrix φ = 1 := by
  rw [risPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin N) (α := ℂ) with n
  change star (Complex.exp (Complex.I * ↑(φ n))) * Complex.exp (Complex.I * ↑(φ n)) = 1
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  simp

/-- Equivalent cascaded $S \to \mathrm{RIS} \to D_\ell$ complex channel gain
$h_\ell = \sqrt{\beta_{ss}\beta_{s\ell}} \sum_{n=1}^N h_{ss,n} e^{i\phi_n} h_{s\ell,n}$. -/
noncomputable def cascadedChannel {N : ℕ} (βss βsℓ : ℝ) (hss hsℓ : Fin N → ℂ)
    (φ : Fin N → ℝ) : ℂ :=
  ↑(Real.sqrt (βss * βsℓ)) * ∑ n : Fin N, hss n * Complex.exp (Complex.I * φ n) * hsℓ n

theorem cascadedChannel_def {N : ℕ} (βss βsℓ : ℝ) (hss hsℓ : Fin N → ℂ) (φ : Fin N → ℝ) :
    cascadedChannel βss βsℓ hss hsℓ φ =
      ↑(Real.sqrt (βss * βsℓ)) * ∑ n : Fin N, hss n * Complex.exp (Complex.I * φ n) * hsℓ n := by
  rfl

/-- Matrix-vector quadratic-form representation of the unscaled RIS cascade sum
$\sum_{n=1}^N h_{ss,n} e^{i\phi_n} h_{s\ell,n} = \mathbf{h}_{ss}^\top \mathbf{\Phi}
\mathbf{h}_{s\ell} = (\overline{\mathbf{h}_{ss}})^{\mathrm{H}} \mathbf{\Phi} \mathbf{h}_{s\ell}$. -/
theorem cascadedChannel_sum_eq_dotProduct {N : ℕ} (hss hsℓ : Fin N → ℂ) (φ : Fin N → ℝ) :
    (∑ n : Fin N, hss n * Complex.exp (Complex.I * φ n) * hsℓ n) =
      hss ⬝ᵥ (risPhaseMatrix φ *ᵥ hsℓ) := by
  simp only [dotProduct, risPhaseMatrix_def, Matrix.mulVec_diagonal, mul_assoc]

/-- Matrix-form representation of the cascaded channel gain via `risPhaseMatrix`. -/
theorem cascadedChannel_eq_dotProduct {N : ℕ} (βss βsℓ : ℝ) (hss hsℓ : Fin N → ℂ)
    (φ : Fin N → ℝ) :
    cascadedChannel βss βsℓ hss hsℓ φ =
      ↑(Real.sqrt (βss * βsℓ)) * (hss ⬝ᵥ (risPhaseMatrix φ *ᵥ hsℓ)) := by
  rw [cascadedChannel_def, cascadedChannel_sum_eq_dotProduct]

/-- Coherent RIS phase-shift configuration $\phi_n = -\arg(h_{ss,n}) - \arg(h_{s1,n})$ aligning
all $N$ reflected paths toward the cell-center relay device $D_1$. -/
noncomputable def coherentPhase {N : ℕ} (hss hs1 : Fin N → ℂ) : Fin N → ℝ :=
  fun n ↦ -Complex.arg (hss n) - Complex.arg (hs1 n)

theorem coherentPhase_def {N : ℕ} (hss hs1 : Fin N → ℂ) :
    coherentPhase hss hs1 = fun n ↦ -Complex.arg (hss n) - Complex.arg (hs1 n) := by
  rfl

@[simp, grind =]
theorem coherentPhase_apply {N : ℕ} (hss hs1 : Fin N → ℂ) (n : Fin N) :
    coherentPhase hss hs1 n = -Complex.arg (hss n) - Complex.arg (hs1 n) := by
  rfl

/-- Coherently aligned small-scale RIS cascade amplitude $X_1 = \sum_{n=1}^N |h_{ss,n}|\,|h_{s1,n}|$
at the cell-center device $D_1$. -/
noncomputable def risCascadeD1Amp {N : ℕ} (hss hs1 : Fin N → ℂ) : ℝ :=
  ∑ n : Fin N, ‖hss n‖ * ‖hs1 n‖

theorem risCascadeD1Amp_def {N : ℕ} (hss hs1 : Fin N → ℂ) :
    risCascadeD1Amp hss hs1 = ∑ n : Fin N, ‖hss n‖ * ‖hs1 n‖ := by
  rfl

/-- The coherently aligned RIS cascade amplitude $X_1$ is nonnegative. -/
theorem risCascadeD1Amp_nonneg {N : ℕ} (hss hs1 : Fin N → ℂ) :
    0 ≤ risCascadeD1Amp hss hs1 :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Small-scale RIS cascade amplitude
$X_2 = \left|\sum_{n=1}^N e^{i\phi_n} h_{ss,n} h_{s2,n}\right|$ at the cell-edge device $D_2$. -/
noncomputable def risCascadeD2Amp {N : ℕ} (hss hs2 : Fin N → ℂ) (φ : Fin N → ℝ) : ℝ :=
  ‖∑ n : Fin N, Complex.exp (Complex.I * φ n) * hss n * hs2 n‖

theorem risCascadeD2Amp_def {N : ℕ} (hss hs2 : Fin N → ℂ) (φ : Fin N → ℝ) :
    risCascadeD2Amp hss hs2 φ =
      ‖∑ n : Fin N, Complex.exp (Complex.I * φ n) * hss n * hs2 n‖ := by
  rfl

/-- The cell-edge RIS cascade amplitude $X_2$ is nonnegative. -/
theorem risCascadeD2Amp_nonneg {N : ℕ} (hss hs2 : Fin N → ℂ) (φ : Fin N → ℝ) :
    0 ≤ risCascadeD2Amp hss hs2 φ :=
  norm_nonneg _

private lemma mul_exp_neg_arg_mul_I (z : ℂ) :
    z * Complex.exp (-↑(Complex.arg z) * Complex.I) = ↑‖z‖ := by
  calc
    z * Complex.exp (-↑(Complex.arg z) * Complex.I)
      = (↑‖z‖ * Complex.exp (↑(Complex.arg z) * Complex.I)) *
          Complex.exp (-↑(Complex.arg z) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
    _ = ↑‖z‖ * Complex.exp (↑(Complex.arg z) * Complex.I + -↑(Complex.arg z) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]
    _ = ↑‖z‖ := by simp

/-- Under coherent phase alignment `coherentPhase`, all $N$ small-scale phases cancel and the
cascaded channel to $D_1$ becomes the real nonnegative scalar
$\sqrt{\beta_{ss}\beta_{s1}} \sum_{n=1}^N |h_{ss,n}|\,|h_{s1,n}|$. -/
theorem cascadedChannel_coherentPhase {N : ℕ} (βss βs1 : ℝ) (hss hs1 : Fin N → ℂ) :
    cascadedChannel βss βs1 hss hs1 (coherentPhase hss hs1) =
      ↑(Real.sqrt (βss * βs1) * risCascadeD1Amp hss hs1) := by
  rw [cascadedChannel_def, risCascadeD1Amp_def, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hphase :
      Complex.I * ↑(coherentPhase hss hs1 n) =
        (-↑(Complex.arg (hss n)) * Complex.I) + (-↑(Complex.arg (hs1 n)) * Complex.I) := by
    simp only [coherentPhase_apply, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  calc
    hss n * Complex.exp (Complex.I * ↑(coherentPhase hss hs1 n)) * hs1 n
      = (hss n * Complex.exp (-↑(Complex.arg (hss n)) * Complex.I)) *
          (hs1 n * Complex.exp (-↑(Complex.arg (hs1 n)) * Complex.I)) := by
          rw [hphase, Complex.exp_add]
          ring
    _ = ↑(‖hss n‖ * ‖hs1 n‖) := by
          rw [mul_exp_neg_arg_mul_I, mul_exp_neg_arg_mul_I, Complex.ofReal_mul]

/-- Squared magnitude $|h_1|^2 = \beta_{ss}\beta_{s1} X_1^2$ of the coherently aligned cascaded
channel at $D_1$ for nonnegative path-loss factors. -/
theorem norm_sq_cascadedChannel_coherentPhase {N : ℕ} {βss βs1 : ℝ} (hβss : 0 ≤ βss)
    (hβs1 : 0 ≤ βs1) (hss hs1 : Fin N → ℂ) :
    ‖cascadedChannel βss βs1 hss hs1 (coherentPhase hss hs1)‖ ^ 2 =
      βss * βs1 * risCascadeD1Amp hss hs1 ^ 2 := by
  rw [cascadedChannel_coherentPhase, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (mul_nonneg hβss hβs1)]

/-- Squared magnitude $|h_2|^2 = \beta_{ss}\beta_{s2} X_2^2$ of the cascaded channel for an
arbitrary phase-shift profile $\phi$ and nonnegative path-loss factors. -/
theorem norm_sq_cascadedChannel {N : ℕ} {βss βs2 : ℝ} (hβss : 0 ≤ βss) (hβs2 : 0 ≤ βs2)
    (hss hs2 : Fin N → ℂ) (φ : Fin N → ℝ) :
    ‖cascadedChannel βss βs2 hss hs2 φ‖ ^ 2 =
      βss * βs2 * risCascadeD2Amp hss hs2 φ ^ 2 := by
  rw [cascadedChannel_def, risCascadeD2Amp_def, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg hβss hβs2)]
  have hsum :
      (∑ n : Fin N, hss n * Complex.exp (Complex.I * ↑(φ n)) * hs2 n) =
        ∑ n : Fin N, Complex.exp (Complex.I * ↑(φ n)) * hss n * hs2 n :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]

/-! ### Section II-A: NOMA Signal Model and Non-Linear Energy Harvesting -/

/-- Downlink NOMA superimposed transmit signal $x = \sqrt{\alpha_1} x_1 + \sqrt{\alpha_2} x_2$. -/
noncomputable def superimposedSignal (α1 α2 : ℝ) (x1 x2 : ℂ) : ℂ :=
  ↑(Real.sqrt α1) * x1 + ↑(Real.sqrt α2) * x2

theorem superimposedSignal_def (α1 α2 : ℝ) (x1 x2 : ℂ) :
    superimposedSignal α1 α2 x1 x2 = ↑(Real.sqrt α1) * x1 + ↑(Real.sqrt α2) * x2 := by
  rfl

/-- Information-decoding observation $y_1^{\mathrm{ID}} = h_1 \sqrt{P_t(1-\rho)}\, x +
h_{\mathrm{SI}} \sqrt{P_H}\, \hat{x}_2 + n_1$ at the full-duplex power-splitting relay $D_1$. -/
noncomputable def receivedSignalD1 (h1 hSI : ℂ) (Pt ρ ph : ℝ) (x x2Hat n1 : ℂ) : ℂ :=
  h1 * ↑(Real.sqrt (Pt * (1 - ρ))) * x + hSI * ↑(Real.sqrt ph) * x2Hat + n1

theorem receivedSignalD1_def (h1 hSI : ℂ) (Pt ρ ph : ℝ) (x x2Hat n1 : ℂ) :
    receivedSignalD1 h1 hSI Pt ρ ph x x2Hat n1 =
      h1 * ↑(Real.sqrt (Pt * (1 - ρ))) * x + hSI * ↑(Real.sqrt ph) * x2Hat + n1 := by
  rfl

/-- Received baseband observation $y_2 = h_2 \sqrt{P_t}\, x + h_{12} \sqrt{P_H}\, \hat{x}_2 + n_2$
at the cell-edge device $D_2$. -/
noncomputable def receivedSignalD2 (h2 h12 : ℂ) (Pt ph : ℝ) (x x2Hat n2 : ℂ) : ℂ :=
  h2 * ↑(Real.sqrt Pt) * x + h12 * ↑(Real.sqrt ph) * x2Hat + n2

theorem receivedSignalD2_def (h2 h12 : ℂ) (Pt ph : ℝ) (x x2Hat n2 : ℂ) :
    receivedSignalD2 h2 h12 Pt ph x x2Hat n2 =
      h2 * ↑(Real.sqrt Pt) * x + h12 * ↑(Real.sqrt ph) * x2Hat + n2 := by
  rfl

/-- Logistic response $Y = (1 + e^{-a(\rho P_{\mathrm{in}} - b)})^{-1}$ of the non-linear RF
energy harvesting circuit. -/
noncomputable def ehLogistic (a b ρ Pin : ℝ) : ℝ :=
  1 / (1 + Real.exp (-a * (ρ * Pin - b)))

theorem ehLogistic_def (a b ρ Pin : ℝ) :
    ehLogistic a b ρ Pin = 1 / (1 + Real.exp (-a * (ρ * Pin - b))) := by
  rfl

@[simp, grind =]
theorem ehLogistic_rho_zero (a b Pin : ℝ) :
    ehLogistic a b 0 Pin = 1 / (1 + Real.exp (a * b)) := by
  simp [ehLogistic_def]

@[simp, grind =]
theorem ehLogistic_pin_zero (a b ρ : ℝ) :
    ehLogistic a b ρ 0 = 1 / (1 + Real.exp (a * b)) := by
  simp [ehLogistic_def]

/-- Non-linear harvested RF power
$P_H(P_{\mathrm{in}}) = P_{th} \frac{(1 + e^{-a(\rho P_{\mathrm{in}} - b)})^{-1} -
(1 + e^{ab})^{-1}}{1 - (1 + e^{ab})^{-1}}$ at the power-splitting relay $D_1$. -/
noncomputable def harvestedPower (Pth a b ρ Pin : ℝ) : ℝ :=
  Pth * (ehLogistic a b ρ Pin - 1 / (1 + Real.exp (a * b))) /
    (1 - 1 / (1 + Real.exp (a * b)))

theorem harvestedPower_def (Pth a b ρ Pin : ℝ) :
    harvestedPower Pth a b ρ Pin =
      Pth * (ehLogistic a b ρ Pin - 1 / (1 + Real.exp (a * b))) /
        (1 - 1 / (1 + Real.exp (a * b))) := by
  rfl

@[simp, grind =]
theorem harvestedPower_rho_zero (Pth a b Pin : ℝ) :
    harvestedPower Pth a b 0 Pin = 0 := by
  simp [harvestedPower_def]

@[simp, grind =]
theorem harvestedPower_pin_zero (Pth a b ρ : ℝ) :
    harvestedPower Pth a b ρ 0 = 0 := by
  simp [harvestedPower_def]

private lemma one_sub_inv_one_add_exp_eq (a b : ℝ) :
    1 - 1 / (1 + Real.exp (a * b)) = Real.exp (a * b) / (1 + Real.exp (a * b)) := by
  have hpos : (0 : ℝ) < 1 + Real.exp (a * b) := by positivity
  field_simp
  ring

private lemma one_sub_inv_one_add_exp_pos (a b : ℝ) :
    0 < 1 - 1 / (1 + Real.exp (a * b)) := by
  rw [one_sub_inv_one_add_exp_eq]
  positivity

/-- The harvested RF power is nonnegative for nonnegative saturation threshold, circuit slope,
power-splitting ratio, and incident RF power. -/
theorem harvestedPower_nonneg {Pth a ρ Pin : ℝ} (hPth : 0 ≤ Pth) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hPin : 0 ≤ Pin) (b : ℝ) :
    0 ≤ harvestedPower Pth a b ρ Pin := by
  rw [harvestedPower_def, ehLogistic_def]
  have hden : 0 < 1 - 1 / (1 + Real.exp (a * b)) := one_sub_inv_one_add_exp_pos a b
  have hexp : Real.exp (-a * (ρ * Pin - b)) ≤ Real.exp (a * b) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hρ hPin]
  have hsub : 0 ≤ 1 / (1 + Real.exp (-a * (ρ * Pin - b))) - 1 / (1 + Real.exp (a * b)) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact div_nonneg (mul_nonneg hPth hsub) hden.le

/-- The non-linear harvested RF power is strictly bounded above by the saturation threshold $P_{th}$
whenever $P_{th} > 0$. -/
theorem harvestedPower_lt_threshold {Pth : ℝ} (hPth : 0 < Pth) (a b ρ Pin : ℝ) :
    harvestedPower Pth a b ρ Pin < Pth := by
  rw [harvestedPower_def, ehLogistic_def]
  have hden : 0 < 1 - 1 / (1 + Real.exp (a * b)) := one_sub_inv_one_add_exp_pos a b
  have hlog_lt : 1 / (1 + Real.exp (-a * (ρ * Pin - b))) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (-a * (ρ * Pin - b))]
  rw [div_lt_iff₀ hden]
  nlinarith

/-- For nonnegative $P_{th}$, $a$, and $\rho$, the harvested RF power is monotone nondecreasing in
the incident RF power $P_{\mathrm{in}}$. -/
theorem harvestedPower_mono_pin {Pth a ρ : ℝ} (hPth : 0 ≤ Pth) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (b : ℝ) :
    Monotone (harvestedPower Pth a b ρ) := by
  intro x y hxy
  rw [harvestedPower_def, harvestedPower_def, ehLogistic_def, ehLogistic_def]
  have hden : 0 ≤ 1 - 1 / (1 + Real.exp (a * b)) := (one_sub_inv_one_add_exp_pos a b).le
  have hexp : Real.exp (-a * (ρ * y - b)) ≤ Real.exp (-a * (ρ * x - b)) := by
    apply Real.exp_le_exp.mpr
    have hρxy : ρ * x ≤ ρ * y := mul_le_mul_of_nonneg_left hxy hρ
    nlinarith
  have hfrac : 1 / (1 + Real.exp (-a * (ρ * x - b))) ≤ 1 / (1 + Real.exp (-a * (ρ * y - b))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hPth) hden

/-- High-power saturation of the non-linear EH circuit: as $P_t \to \infty$ with $a > 0$,
$\rho > 0$, and $|h_1|^2 > 0$, the harvested power $P_H(P_t |h_1|^2)$ converges to $P_{th}$. -/
theorem tendsto_harvestedPower_atTop {a ρ h1Sq : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hh1 : 0 < h1Sq)
    (Pth b : ℝ) :
    Tendsto (fun Pt : ℝ ↦ harvestedPower Pth a b ρ (Pt * h1Sq)) atTop (𝓝 Pth) := by
  have hlin : Tendsto (fun Pt : ℝ ↦ -a * (ρ * (Pt * h1Sq) - b)) atTop atBot := by
    have hpos : 0 < a * (ρ * h1Sq) := by positivity
    have h1 : Tendsto (fun Pt : ℝ ↦ -(a * (ρ * h1Sq)) * Pt + a * b) atTop atBot :=
      Tendsto.atBot_add
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)) tendsto_const_nhds
    refine h1.congr fun Pt ↦ ?_
    ring
  have hexp : Tendsto (fun Pt : ℝ ↦ Real.exp (-a * (ρ * (Pt * h1Sq) - b))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have heh : Tendsto (fun Pt : ℝ ↦ ehLogistic a b ρ (Pt * h1Sq)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.add hexp).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa [ehLogistic_def, one_div] using h
  have hden_ne : 1 - 1 / (1 + Real.exp (a * b)) ≠ 0 := (one_sub_inv_one_add_exp_pos a b).ne'
  have hlim :
      Pth * (1 - 1 / (1 + Real.exp (a * b))) / (1 - 1 / (1 + Real.exp (a * b))) = Pth :=
    mul_div_cancel_right₀ Pth hden_ne
  have hhp :
      Tendsto (fun Pt : ℝ ↦ harvestedPower Pth a b ρ (Pt * h1Sq)) atTop
        (𝓝 (Pth * (1 - 1 / (1 + Real.exp (a * b))) / (1 - 1 / (1 + Real.exp (a * b))))) := by
    simpa only [harvestedPower_def] using
      (tendsto_const_nhds.mul (heh.sub tendsto_const_nhds)).div_const _
  rwa [hlim] at hhp

/-! ### Section II-B: Decoding SINRs and Target Rate Threshold -/

/-- Received SINR at $D_1$ for decoding the cell-edge message $x_2$ prior to SIC:
$\mathrm{SINR}_{D_1}^{x_2} = \frac{|h_1|^2 (1-\rho) P_t \alpha_2}{|h_1|^2 (1-\rho) P_t \alpha_1 +
I_{\mathrm{SI}} + \sigma^2}$. -/
noncomputable def sinrD1x2 (h1Sq isi Pt ρ α1 α2 σSq : ℝ) : ℝ :=
  h1Sq * (1 - ρ) * Pt * α2 / (h1Sq * (1 - ρ) * Pt * α1 + isi + σSq)

theorem sinrD1x2_def (h1Sq isi Pt ρ α1 α2 σSq : ℝ) :
    sinrD1x2 h1Sq isi Pt ρ α1 α2 σSq =
      h1Sq * (1 - ρ) * Pt * α2 / (h1Sq * (1 - ρ) * Pt * α1 + isi + σSq) := by
  rfl

/-- Received SINR at $D_1$ for decoding its own message $x_1$ after perfect SIC:
$\mathrm{SINR}_{D_1}^{x_1} = \frac{|h_1|^2 (1-\rho) P_t \alpha_1}{I_{\mathrm{SI}} + \sigma^2}$. -/
noncomputable def sinrD1x1 (h1Sq isi Pt ρ α1 σSq : ℝ) : ℝ :=
  h1Sq * (1 - ρ) * Pt * α1 / (isi + σSq)

theorem sinrD1x1_def (h1Sq isi Pt ρ α1 σSq : ℝ) :
    sinrD1x1 h1Sq isi Pt ρ α1 σSq = h1Sq * (1 - ρ) * Pt * α1 / (isi + σSq) := by
  rfl

/-- Direct RIS-cascade SINR at $D_2$ for decoding $x_2$:
$\mathrm{SINR}_{D_2,S}^{x_2} = \frac{|h_2|^2 P_t \alpha_2}{|h_2|^2 P_t \alpha_1 + \sigma^2}$. -/
noncomputable def sinrD2S (h2Sq Pt α1 α2 σSq : ℝ) : ℝ :=
  h2Sq * Pt * α2 / (h2Sq * Pt * α1 + σSq)

theorem sinrD2S_def (h2Sq Pt α1 α2 σSq : ℝ) :
    sinrD2S h2Sq Pt α1 α2 σSq = h2Sq * Pt * α2 / (h2Sq * Pt * α1 + σSq) := by
  rfl

/-- Cooperative D2D relay link SNR at $D_2$:
$\mathrm{SNR}_{D_2,D_1}^{x_2} = \frac{P_H |h_{12}|^2}{\sigma^2}$. -/
noncomputable def snrD2D1 (ph h12Sq σSq : ℝ) : ℝ :=
  ph * h12Sq / σSq

theorem snrD2D1_def (ph h12Sq σSq : ℝ) :
    snrD2D1 ph h12Sq σSq = ph * h12Sq / σSq := by
  rfl

/-- Combined MRC SINR at $D_2$:
$\mathrm{SINR}_{D_2}^{x_2} = \mathrm{SINR}_{D_2,S}^{x_2} + \mathrm{SNR}_{D_2,D_1}^{x_2}$. -/
noncomputable def sinrD2 (h2Sq ph h12Sq Pt α1 α2 σSq : ℝ) : ℝ :=
  sinrD2S h2Sq Pt α1 α2 σSq + snrD2D1 ph h12Sq σSq

theorem sinrD2_def (h2Sq ph h12Sq Pt α1 α2 σSq : ℝ) :
    sinrD2 h2Sq ph h12Sq Pt α1 α2 σSq = sinrD2S h2Sq Pt α1 α2 σSq + snrD2D1 ph h12Sq σSq := by
  rfl

/-- Target SINR threshold $\gamma_{th} = 2^R - 1$ associated with target spectral efficiency $R$. -/
noncomputable def targetSinr (R : ℝ) : ℝ :=
  (2 : ℝ) ^ R - 1

theorem targetSinr_def (R : ℝ) :
    targetSinr R = (2 : ℝ) ^ R - 1 := by
  rfl

@[simp, grind =]
theorem snrD2D1_zero_left (h12Sq σSq : ℝ) :
    snrD2D1 0 h12Sq σSq = 0 := by
  simp [snrD2D1_def]

@[simp, grind =]
theorem sinrD2_zero_ph (h2Sq h12Sq Pt α1 α2 σSq : ℝ) :
    sinrD2 h2Sq 0 h12Sq Pt α1 α2 σSq = sinrD2S h2Sq Pt α1 α2 σSq := by
  simp [sinrD2_def]

@[simp, grind =]
theorem targetSinr_zero : targetSinr 0 = 0 := by
  simp [targetSinr_def]

/-- The target SINR threshold $2^R - 1$ is strictly positive whenever $R > 0$. -/
theorem targetSinr_pos {R : ℝ} (hR : 0 < R) : 0 < targetSinr R := by
  rw [targetSinr_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- Nonnegativity of $\mathrm{SINR}_{D_1}^{x_2}$ under physical nonnegative power parameters and
$\rho \le 1$. -/
theorem sinrD1x2_nonneg {h1Sq isi Pt ρ α1 α2 σSq : ℝ} (hh1 : 0 ≤ h1Sq) (hisi : 0 ≤ isi)
    (hPt : 0 ≤ Pt) (hρ : ρ ≤ 1) (hα1 : 0 ≤ α1) (hα2 : 0 ≤ α2) (hσ : 0 ≤ σSq) :
    0 ≤ sinrD1x2 h1Sq isi Pt ρ α1 α2 σSq := by
  rw [sinrD1x2_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  positivity

/-- Nonnegativity of $\mathrm{SINR}_{D_1}^{x_1}$ under physical nonnegative power parameters and
$\rho \le 1$. -/
theorem sinrD1x1_nonneg {h1Sq isi Pt ρ α1 σSq : ℝ} (hh1 : 0 ≤ h1Sq) (hisi : 0 ≤ isi)
    (hPt : 0 ≤ Pt) (hρ : ρ ≤ 1) (hα1 : 0 ≤ α1) (hσ : 0 ≤ σSq) :
    0 ≤ sinrD1x1 h1Sq isi Pt ρ α1 σSq := by
  rw [sinrD1x1_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  positivity

/-- Nonnegativity of $\mathrm{SINR}_{D_2,S}^{x_2}$ under nonnegative channel and power
parameters. -/
theorem sinrD2S_nonneg {h2Sq Pt α1 α2 σSq : ℝ} (hh2 : 0 ≤ h2Sq) (hPt : 0 ≤ Pt) (hα1 : 0 ≤ α1)
    (hα2 : 0 ≤ α2) (hσ : 0 ≤ σSq) :
    0 ≤ sinrD2S h2Sq Pt α1 α2 σSq := by
  rw [sinrD2S_def]
  positivity

/-- Nonnegativity of $\mathrm{SNR}_{D_2,D_1}^{x_2}$ under nonnegative power and noise parameters. -/
theorem snrD2D1_nonneg {ph h12Sq σSq : ℝ} (hph : 0 ≤ ph) (hh12 : 0 ≤ h12Sq) (hσ : 0 ≤ σSq) :
    0 ≤ snrD2D1 ph h12Sq σSq := by
  rw [snrD2D1_def]
  positivity

/-- Nonnegativity of the MRC combined SINR $\mathrm{SINR}_{D_2}^{x_2}$. -/
theorem sinrD2_nonneg {h2Sq ph h12Sq Pt α1 α2 σSq : ℝ} (hh2 : 0 ≤ h2Sq) (hph : 0 ≤ ph)
    (hh12 : 0 ≤ h12Sq) (hPt : 0 ≤ Pt) (hα1 : 0 ≤ α1) (hα2 : 0 ≤ α2) (hσ : 0 ≤ σSq) :
    0 ≤ sinrD2 h2Sq ph h12Sq Pt α1 α2 σSq :=
  add_nonneg (sinrD2S_nonneg hh2 hPt hα1 hα2 hσ) (snrD2D1_nonneg hph hh12 hσ)

/-- Interference-limited upper bound $\mathrm{SINR}_{D_2,S}^{x_2} < \alpha_2 / \alpha_1$ on the
direct NOMA link whenever $\alpha_1, \alpha_2, \sigma^2 > 0$ and $|h_2|^2, P_t \ge 0$. -/
theorem sinrD2S_lt_div {h2Sq Pt α1 α2 σSq : ℝ} (hh2 : 0 ≤ h2Sq) (hPt : 0 ≤ Pt) (hα1 : 0 < α1)
    (hα2 : 0 < α2) (hσ : 0 < σSq) :
    sinrD2S h2Sq Pt α1 α2 σSq < α2 / α1 := by
  rw [sinrD2S_def, div_lt_div_iff₀ (by positivity) hα1]
  nlinarith

/-- High-SNR limit $\lim_{P_t \to \infty} \mathrm{SINR}_{D_2,S}^{x_2} = \alpha_2 / \alpha_1$ for
$|h_2|^2 > 0$ and $\alpha_1 > 0$. -/
theorem tendsto_sinrD2S_atTop {h2Sq α1 : ℝ} (hh2 : 0 < h2Sq) (hα1 : 0 < α1) (α2 σSq : ℝ) :
    Tendsto (fun Pt : ℝ ↦ sinrD2S h2Sq Pt α1 α2 σSq) atTop (𝓝 (α2 / α1)) := by
  have hinv : Tendsto (fun Pt : ℝ ↦ σSq * Pt⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hden : Tendsto (fun Pt : ℝ ↦ h2Sq * α1 + σSq * Pt⁻¹) atTop (𝓝 (h2Sq * α1)) := by
    simpa using tendsto_const_nhds.add hinv
  have hquot :
      Tendsto (fun Pt : ℝ ↦ (h2Sq * α2) / (h2Sq * α1 + σSq * Pt⁻¹)) atTop
        (𝓝 ((h2Sq * α2) / (h2Sq * α1))) :=
    tendsto_const_nhds.div hden (mul_pos hh2 hα1).ne'
  have heq : (h2Sq * α2) / (h2Sq * α1) = α2 / α1 :=
    mul_div_mul_left α2 α1 hh2.ne'
  rw [← heq]
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Pt hPt
  rw [sinrD2S_def]
  have hPt_ne : Pt ≠ 0 := hPt.ne'
  field_simp

/-! ### Section III-A: Statistical Channel Characterization -/

/-- Scale-parameterized Gamma probability density formula
$f(x) = \frac{x^{k_1 - 1} e^{-x / \theta_1}}{\Gamma(k_1) \theta_1^{k_1}}$ for $\theta_1 > 0$ and
$x > 0$. -/
theorem gammaPDFReal_scale_of_pos {k1 θ1 x : ℝ} (hθ1 : 0 < θ1) (hx : 0 < x) :
    ProbabilityTheory.gammaPDFReal k1 θ1⁻¹ x =
      x ^ (k1 - 1) * Real.exp (-x / θ1) / (Real.Gamma k1 * θ1 ^ k1) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, Real.inv_rpow hθ1.le]
  have hneg : -(θ1⁻¹ * x) = -x / θ1 := by ring
  rw [hneg]
  ring

/-- Scale-parameterized Gamma cumulative distribution formula
$F(x) = \frac{\gamma(k_1, x / \theta_1)}{\Gamma(k_1)}$ for $k_1 > 0$ and $\theta_1 > 0$. -/
theorem cdf_gammaMeasure_scale_eq {k1 θ1 : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1) (x : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) x =
      TauCeti.lowerIncompleteGamma k1 (x / θ1) / Real.Gamma k1 := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq hk1 (inv_pos.mpr hθ1),
    TauCeti.regularizedGamma_eq_div, inv_mul_eq_div]

/-- Scale-parameterized Exponential probability density formula
$f(x) = \frac{1}{\beta} e^{-x / \beta}$ for $x \ge 0$. -/
theorem exponentialPDFReal_scale_of_nonneg (β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.exponentialPDFReal β⁻¹ x = (1 / β) * Real.exp (-x / β) := by
  change ProbabilityTheory.gammaPDFReal 1 β⁻¹ x = (1 / β) * Real.exp (-x / β)
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, Real.rpow_one, Real.Gamma_one, div_one,
    sub_self, Real.rpow_zero, mul_one, one_div]
  have hneg : -(β⁻¹ * x) = -x / β := by ring
  rw [hneg]

/-- Scale-parameterized Exponential cumulative distribution formula
$F(x) = 1 - e^{-x / \beta}$ for $\beta > 0$ and $x \ge 0$. -/
theorem cdf_expMeasure_scale_of_nonneg {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure β⁻¹) x = 1 - Real.exp (-x / β) := by
  rw [ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hβ), ite_eq_left hx]
  have hneg : -(β⁻¹ * x) = -x / β := by ring
  rw [hneg]

/-- Exact Rayleigh-to-Exponential squaring law for the cell-edge RIS cascade amplitude: if
$X_2 \sim \mathrm{Rayleigh}(\sqrt{N/2})$ with $N > 0$, then $X_2^2$ has rate-$N^{-1}$ (scale-$N$)
Exponential law `expMeasure (N : ℝ)⁻¹`. -/
theorem hasLaw_sq_expMeasure_of_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (hN : 0 < N) {X2 : Ω → ℝ}
    (hX2 : HasLaw X2 (ProbabilityTheory.rayleighMeasure (Real.sqrt ((N : ℝ) / 2))) P) :
    HasLaw (fun ω ↦ X2 ω ^ 2) (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hσ : 0 < Real.sqrt ((N : ℝ) / 2) := by positivity
  have hsq :
      HasLaw (fun x : ℝ ↦ x ^ 2)
        ((ProbabilityTheory.rayleighMeasure (Real.sqrt ((N : ℝ) / 2))).map (fun x ↦ x ^ 2))
        (ProbabilityTheory.rayleighMeasure (Real.sqrt ((N : ℝ) / 2))) :=
    ProbabilityTheory.hasLaw_map (Measurable.aemeasurable (by fun_prop))
  rw [ProbabilityTheory.rayleighMeasure_map_sq hσ, Real.sq_sqrt (by positivity),
    mul_div_cancel₀ _ two_ne_zero] at hsq
  exact hsq.fun_comp hX2

/-- Mean $\mu = \frac{\Gamma(m + 1/2)}{\Gamma(m)} \sqrt{\frac{\Omega}{m}}$ of a
$\mathrm{Nakagami}(m, \Omega)$ random variable. -/
noncomputable def nakagamiMean (m Ω : ℝ) : ℝ :=
  (Real.Gamma (m + 1 / 2) / Real.Gamma m) * Real.sqrt (Ω / m)

theorem nakagamiMean_def (m Ω : ℝ) :
    nakagamiMean m Ω = (Real.Gamma (m + 1 / 2) / Real.Gamma m) * Real.sqrt (Ω / m) := by
  rfl

/-- Expectation of a $\mathrm{Nakagami}(m, \Omega)$ law equals `nakagamiMean m Ω` for
$m, \Omega > 0$. -/
theorem integral_id_nakagamiMeasure_eq_nakagamiMean {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∫ x, x ∂nakagamiMeasure m Ω = nakagamiMean m Ω := by
  rw [TauCeti.Probability.integral_id_nakagamiMeasure hm hΩ, nakagamiMean_def]
  ring

/-- Strict positivity of the Nakagami-$m$ mean for $m > 0$ and $\Omega > 0$. -/
theorem nakagamiMean_pos {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    0 < nakagamiMean m Ω := by
  rw [nakagamiMean_def]
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hGm2 : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Strict Jensen / Cauchy--Schwarz inequality $\mu^2 < \Omega$ for the squared mean of a
non-degenerate $\mathrm{Nakagami}(m, \Omega)$ distribution ($m > 0$, $\Omega > 0$). -/
theorem nakagamiMean_sq_lt_omega {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    nakagamiMean m Ω ^ 2 < Ω := by
  let _ : IsProbabilityMeasure (nakagamiMeasure m Ω) := isProbabilityMeasure_nakagamiMeasure hm hΩ
  have hLp : MemLp id 2 (nakagamiMeasure m Ω) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_nakagamiMeasure m Ω 2)
  have hvar_eq : variance id (nakagamiMeasure m Ω) = Ω - nakagamiMean m Ω ^ 2 := by
    rw [variance_eq_sub hLp]
    change ∫ x, x ^ 2 ∂nakagamiMeasure m Ω - (∫ x, x ∂nakagamiMeasure m Ω) ^ 2 =
      Ω - nakagamiMean m Ω ^ 2
    rw [integral_sq_nakagamiMeasure hm hΩ, integral_id_nakagamiMeasure_eq_nakagamiMean hm hΩ]
  have hvar_ne : variance id (nakagamiMeasure m Ω) ≠ 0 := by
    intro hzero
    have hae : ∀ᵐ x ∂nakagamiMeasure m Ω, x = ∫ y, y ∂nakagamiMeasure m Ω :=
      ae_eq_integral_of_variance_eq_zero hLp hzero
    let t : ℝ := max (∫ y, y ∂nakagamiMeasure m Ω) 0 + 1
    have ht_pos : 0 < t := by positivity
    have hae_le : ∀ᵐ x ∂nakagamiMeasure m Ω, x ∈ Iic t := by
      filter_upwards [hae] with x hx
      change x ≤ max (∫ y, y ∂nakagamiMeasure m Ω) 0 + 1
      linarith [le_max_left (∫ y, y ∂nakagamiMeasure m Ω) 0]
    have hcompl : (nakagamiMeasure m Ω) (Iic t)ᶜ = 0 := ae_iff.mp hae_le
    have hmeas_one : (nakagamiMeasure m Ω) (Iic t) = 1 := by
      have h := measure_add_measure_compl (μ := nakagamiMeasure m Ω) (s := Iic t) measurableSet_Iic
      rw [hcompl, add_zero, measure_univ] at h
      exact h
    have hcdf_one : cdf (nakagamiMeasure m Ω) t = 1 := by
      rw [cdf_eq_real, measureReal_def, hmeas_one, ENNReal.toReal_one]
    have hcdf_lt : cdf (nakagamiMeasure m Ω) t < 1 := by
      rw [cdf_nakagamiMeasure_eq hm hΩ t, ite_eq_right (not_lt.mpr ht_pos.le)]
      exact regularizedGamma_lt_one m (m / Ω * t ^ 2)
    linarith
  have hvar_pos : 0 < variance id (nakagamiMeasure m Ω) :=
    lt_of_le_of_ne (variance_nonneg id (nakagamiMeasure m Ω)) hvar_ne.symm
  linarith

/-- Moment-matched Gamma shape parameter
$k_{X_1} = N \frac{\mu_{ss}^2 \mu_{s1}^2}{1 - \mu_{ss}^2 \mu_{s1}^2}$ for the coherently aligned
RIS cascade sum $X_1 = \sum_{n=1}^N |h_{ss,n}|\,|h_{s1,n}|$. -/
noncomputable def gammaShapeX1 (N : ℕ) (μss μs1 : ℝ) : ℝ :=
  (N : ℝ) * (μss ^ 2 * μs1 ^ 2) / (1 - μss ^ 2 * μs1 ^ 2)

theorem gammaShapeX1_def (N : ℕ) (μss μs1 : ℝ) :
    gammaShapeX1 N μss μs1 = (N : ℝ) * (μss ^ 2 * μs1 ^ 2) / (1 - μss ^ 2 * μs1 ^ 2) := by
  rfl

/-- Moment-matched Gamma scale parameter
$\theta_{X_1} = \frac{1 - \mu_{ss}^2 \mu_{s1}^2}{\mu_{ss} \mu_{s1}}$ for the coherently aligned
RIS cascade sum $X_1$. -/
noncomputable def gammaScaleX1 (μss μs1 : ℝ) : ℝ :=
  (1 - μss ^ 2 * μs1 ^ 2) / (μss * μs1)

theorem gammaScaleX1_def (μss μs1 : ℝ) :
    gammaScaleX1 μss μs1 = (1 - μss ^ 2 * μs1 ^ 2) / (μss * μs1) := by
  rfl

/-- Strict positivity of `gammaShapeX1` when $N \ge 1$, $\mu_{ss}, \mu_{s1} > 0$, and
$\mu_{ss}^2 \mu_{s1}^2 < 1$. -/
theorem gammaShapeX1_pos {N : ℕ} {μss μs1 : ℝ} (hN : 1 ≤ N) (hss : 0 < μss) (hs1 : 0 < μs1)
    (hlt : μss ^ 2 * μs1 ^ 2 < 1) :
    0 < gammaShapeX1 N μss μs1 := by
  rw [gammaShapeX1_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : 0 < 1 - μss ^ 2 * μs1 ^ 2 := sub_pos.mpr hlt
  positivity

/-- Strict positivity of `gammaScaleX1` when $\mu_{ss}, \mu_{s1} > 0$ and
$\mu_{ss}^2 \mu_{s1}^2 < 1$. -/
theorem gammaScaleX1_pos {μss μs1 : ℝ} (hss : 0 < μss) (hs1 : 0 < μs1)
    (hlt : μss ^ 2 * μs1 ^ 2 < 1) :
    0 < gammaScaleX1 μss μs1 := by
  rw [gammaScaleX1_def]
  have hsub : 0 < 1 - μss ^ 2 * μs1 ^ 2 := sub_pos.mpr hlt
  positivity

/-- For unit-spread Nakagami-$m$ links ($m_{ss} > 0$, $m_{s1} > 0$), the product of squared means
satisfies $\mu_{ss}^2 \mu_{s1}^2 < 1$. -/
theorem nakagamiMean_one_mul_sq_lt_one {mss ms1 : ℝ} (hmss : 0 < mss) (hms1 : 0 < ms1) :
    nakagamiMean mss 1 ^ 2 * nakagamiMean ms1 1 ^ 2 < 1 := by
  have h1 : nakagamiMean mss 1 ^ 2 < 1 := nakagamiMean_sq_lt_omega hmss zero_lt_one
  have h2 : nakagamiMean ms1 1 ^ 2 < 1 := nakagamiMean_sq_lt_omega hms1 zero_lt_one
  have hpos1 : 0 ≤ nakagamiMean mss 1 ^ 2 := sq_nonneg _
  nlinarith

/-- Strict positivity of `gammaShapeX1` specialized to unit-spread Nakagami-$m$ means. -/
theorem gammaShapeX1_nakagamiMean_pos {N : ℕ} {mss ms1 : ℝ} (hN : 1 ≤ N) (hmss : 0 < mss)
    (hms1 : 0 < ms1) :
    0 < gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1) :=
  gammaShapeX1_pos hN (nakagamiMean_pos hmss zero_lt_one) (nakagamiMean_pos hms1 zero_lt_one)
    (nakagamiMean_one_mul_sq_lt_one hmss hms1)

/-- Strict positivity of `gammaScaleX1` specialized to unit-spread Nakagami-$m$ means. -/
theorem gammaScaleX1_nakagamiMean_pos {mss ms1 : ℝ} (hmss : 0 < mss) (hms1 : 0 < ms1) :
    0 < gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1) :=
  gammaScaleX1_pos (nakagamiMean_pos hmss zero_lt_one) (nakagamiMean_pos hms1 zero_lt_one)
    (nakagamiMean_one_mul_sq_lt_one hmss hms1)

/-- Exact first-moment matching for the RIS cascade sum $X_1 = \sum_{n=1}^N |h_{ss,n}|\,|h_{s1,n}|$
of independent unit-spread Nakagami-$m$ amplitudes:
$\mathbb{E}[X_1] = k_{X_1} \theta_{X_1}$. -/
theorem integral_risCascadeD1_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {mss ms1 : ℝ} (hmss : 0 < mss) (hms1 : 0 < ms1) {hssAmp hs1Amp : Fin N → Ω → ℝ}
    (hlaw_ss : ∀ n : Fin N, HasLaw (hssAmp n) (nakagamiMeasure mss 1) P)
    (hlaw_s1 : ∀ n : Fin N, HasLaw (hs1Amp n) (nakagamiMeasure ms1 1) P)
    (hindep : iIndepFun (Sum.elim hssAmp hs1Amp) P) :
    ∫ ω, (∑ n : Fin N, hssAmp n ω * hs1Amp n ω) ∂P =
      gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1) *
        gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1) := by
  have hint_prod : ∀ n : Fin N, Integrable (fun ω ↦ hssAmp n ω * hs1Amp n ω) P := fun n ↦ by
    have hind : IndepFun (hssAmp n) (hs1Amp n) P := hindep.indepFun Sum.inl_ne_inr
    have h_id1 : Integrable id (nakagamiMeasure mss 1) := by
      change Integrable (fun x ↦ x) _
      simpa using integrable_pow_nakagamiMeasure mss 1 1
    have h_id2 : Integrable id (nakagamiMeasure ms1 1) := by
      change Integrable (fun x ↦ x) _
      simpa using integrable_pow_nakagamiMeasure ms1 1 1
    exact hind.integrable_mul ((hlaw_ss n).integrable h_id1) ((hlaw_s1 n).integrable h_id2)
  rw [integral_finsetSum _ fun n _ ↦ hint_prod n]
  have hterm : ∀ n : Fin N,
      ∫ ω, hssAmp n ω * hs1Amp n ω ∂P = nakagamiMean mss 1 * nakagamiMean ms1 1 := fun n ↦ by
    have hind : IndepFun (hssAmp n) (hs1Amp n) P := hindep.indepFun Sum.inl_ne_inr
    rw [hind.integral_fun_mul_eq_mul_integral (hlaw_ss n).aemeasurable.aestronglyMeasurable
      (hlaw_s1 n).aemeasurable.aestronglyMeasurable,
      (hlaw_ss n).integral_eq, (hlaw_s1 n).integral_eq,
      integral_id_nakagamiMeasure_eq_nakagamiMean hmss zero_lt_one,
      integral_id_nakagamiMeasure_eq_nakagamiMean hms1 zero_lt_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [gammaShapeX1_def, gammaScaleX1_def]
  have hss_ne : nakagamiMean mss 1 ≠ 0 := (nakagamiMean_pos hmss zero_lt_one).ne'
  have hs1_ne : nakagamiMean ms1 1 ≠ 0 := (nakagamiMean_pos hms1 zero_lt_one).ne'
  have hsub_ne : 1 - nakagamiMean mss 1 ^ 2 * nakagamiMean ms1 1 ^ 2 ≠ 0 :=
    (sub_pos.mpr (nakagamiMean_one_mul_sq_lt_one hmss hms1)).ne'
  field_simp

/-- Exact variance matching for the RIS cascade sum $X_1 = \sum_{n=1}^N |h_{ss,n}|\,|h_{s1,n}|$ of
independent unit-spread Nakagami-$m$ amplitudes:
$\mathrm{Var}(X_1) = k_{X_1} \theta_{X_1}^2$. -/
theorem variance_risCascadeD1_eq_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {mss ms1 : ℝ} (hmss : 0 < mss) (hms1 : 0 < ms1) {hssAmp hs1Amp : Fin N → Ω → ℝ}
    (hlaw_ss : ∀ n : Fin N, HasLaw (hssAmp n) (nakagamiMeasure mss 1) P)
    (hlaw_s1 : ∀ n : Fin N, HasLaw (hs1Amp n) (nakagamiMeasure ms1 1) P)
    (hindep : iIndepFun (Sum.elim hssAmp hs1Amp) P) :
    variance (fun ω ↦ ∑ n : Fin N, hssAmp n ω * hs1Amp n ω) P =
      gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1) *
        gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1) ^ 2 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Z : Fin N → Ω → ℝ := fun n ω ↦ hssAmp n ω * hs1Amp n ω
  have hf_meas : ∀ p : Fin N ⊕ Fin N, AEMeasurable (Sum.elim hssAmp hs1Amp p) P := by
    rintro (n | n)
    · exact (hlaw_ss n).aemeasurable
    · exact (hlaw_s1 n).aemeasurable
  have hZ_lp : ∀ n : Fin N, MemLp (Z n) 2 P := fun n ↦ by
    have hind_sq : IndepFun (fun ω ↦ hssAmp n ω ^ 2) (fun ω ↦ hs1Amp n ω ^ 2) P :=
      (hindep.indepFun Sum.inl_ne_inr).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)
    have hsq1 : Integrable (fun ω ↦ hssAmp n ω ^ 2) P :=
      (hlaw_ss n).integrable_comp (integrable_pow_nakagamiMeasure mss 1 2)
    have hsq2 : Integrable (fun ω ↦ hs1Amp n ω ^ 2) P :=
      (hlaw_s1 n).integrable_comp (integrable_pow_nakagamiMeasure ms1 1 2)
    have hZ_meas : AEStronglyMeasurable (Z n) P :=
      ((hlaw_ss n).aemeasurable.mul (hlaw_s1 n).aemeasurable).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hZ_meas]
    have heq : (fun ω ↦ Z n ω ^ 2) = fun ω ↦ hssAmp n ω ^ 2 * hs1Amp n ω ^ 2 := by
      ext ω; simp [Z, mul_pow]
    rw [heq]
    exact hind_sq.integrable_mul hsq1 hsq2
  change variance (fun ω ↦ ∑ n : Fin N, Z n ω) P = _
  rw [variance_fun_sum hZ_lp]
  have hcov : ∀ m n : Fin N,
      cov[Z m, Z n; P] =
        if m = n then 1 - nakagamiMean mss 1 ^ 2 * nakagamiMean ms1 1 ^ 2 else 0 := by
    intro m n
    split_ifs with hmn
    · subst hmn
      rw [covariance_self (hZ_lp m).aestronglyMeasurable.aemeasurable, variance_eq_sub (hZ_lp m)]
      have hind : IndepFun (hssAmp m) (hs1Amp m) P := hindep.indepFun Sum.inl_ne_inr
      have hind_sq : IndepFun (fun ω ↦ hssAmp m ω ^ 2) (fun ω ↦ hs1Amp m ω ^ 2) P :=
        hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have hEZ : P[Z m] = nakagamiMean mss 1 * nakagamiMean ms1 1 := by
        change ∫ ω, hssAmp m ω * hs1Amp m ω ∂P = _
        rw [hind.integral_fun_mul_eq_mul_integral
          (hlaw_ss m).aemeasurable.aestronglyMeasurable
          (hlaw_s1 m).aemeasurable.aestronglyMeasurable,
          (hlaw_ss m).integral_eq, (hlaw_s1 m).integral_eq,
          integral_id_nakagamiMeasure_eq_nakagamiMean hmss zero_lt_one,
          integral_id_nakagamiMeasure_eq_nakagamiMean hms1 zero_lt_one]
      have hEZ2 : P[Z m ^ 2] = 1 := by
        have heq : Z m ^ 2 = fun ω ↦ hssAmp m ω ^ 2 * hs1Amp m ω ^ 2 := by
          ext ω; simp [Z, mul_pow]
        rw [heq]
        change ∫ ω, hssAmp m ω ^ 2 * hs1Amp m ω ^ 2 ∂P = 1
        rw [hind_sq.integral_fun_mul_eq_mul_integral
          ((hlaw_ss m).aemeasurable.pow_const 2).aestronglyMeasurable
          ((hlaw_s1 m).aemeasurable.pow_const 2).aestronglyMeasurable]
        have hI1 : ∫ ω, hssAmp m ω ^ 2 ∂P = 1 :=
          ((hlaw_ss m).integral_comp (f := fun x : ℝ ↦ x ^ 2)
            (measurable_id.pow_const 2).aestronglyMeasurable).trans
            (integral_sq_nakagamiMeasure hmss zero_lt_one)
        have hI2 : ∫ ω, hs1Amp m ω ^ 2 ∂P = 1 :=
          ((hlaw_s1 m).integral_comp (f := fun x : ℝ ↦ x ^ 2)
            (measurable_id.pow_const 2).aestronglyMeasurable).trans
            (integral_sq_nakagamiMeasure hms1 zero_lt_one)
        rw [hI1, hI2, mul_one]
      rw [hEZ2, hEZ]
      ring
    · have hind_mn : IndepFun (Z m) (Z n) P :=
        hindep.indepFun_mul_mul₀ hf_meas (Sum.inl m) (Sum.inr m) (Sum.inl n) (Sum.inr n)
          (Sum.inl_injective.ne hmn) Sum.inl_ne_inr Sum.inl_ne_inr.symm
          (Sum.inr_injective.ne hmn)
      exact hind_mn.covariance_eq_zero (hZ_lp m) (hZ_lp n)
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [gammaShapeX1_def, gammaScaleX1_def]
  have hss_ne : nakagamiMean mss 1 ≠ 0 := (nakagamiMean_pos hmss zero_lt_one).ne'
  have hs1_ne : nakagamiMean ms1 1 ≠ 0 := (nakagamiMean_pos hms1 zero_lt_one).ne'
  have hsub_ne : 1 - nakagamiMean mss 1 ^ 2 * nakagamiMean ms1 1 ^ 2 ≠ 0 :=
    (sub_pos.mpr (nakagamiMean_one_mul_sq_lt_one hmss hms1)).ne'
  field_simp

/-- Raw $m$-th moment $\mu_{X_1}^{(m)} = \theta_{X_1}^m \frac{\Gamma(k_{X_1} + m)}{\Gamma(k_{X_1})}$
of a Gamma distribution with shape $k_{X_1}$ and scale $\theta_{X_1}$. -/
noncomputable def gammaMoment (kX1 θX1 : ℝ) (m : ℕ) : ℝ :=
  θX1 ^ m * Real.Gamma (kX1 + m) / Real.Gamma kX1

theorem gammaMoment_def (kX1 θX1 : ℝ) (m : ℕ) :
    gammaMoment kX1 θX1 m = θX1 ^ m * Real.Gamma (kX1 + m) / Real.Gamma kX1 := by
  rfl

/-- Raw $m$-th moment of `gammaMeasure kX1 θX1⁻¹` equals `gammaMoment kX1 θX1 m` for
$k_{X_1}, \theta_{X_1} > 0$. -/
theorem integral_pow_gammaMeasure_eq_gammaMoment {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1)
    (m : ℕ) :
    ∫ x, x ^ m ∂ProbabilityTheory.gammaMeasure kX1 θX1⁻¹ = gammaMoment kX1 θX1 m := by
  rw [TauCeti.Probability.integral_pow_gammaMeasure hk (inv_pos.mpr hθ) m, gammaMoment_def,
    inv_pow]
  have hGm : Real.Gamma kX1 ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hθm : θX1 ^ m ≠ 0 := pow_ne_zero m hθ.ne'
  field_simp

/-- Moment-matched Gamma shape parameter
$k_1 = \frac{(\mu_{X_1}^{(2)})^2}{\mu_{X_1}^{(4)} - (\mu_{X_1}^{(2)})^2}$ for $X_1^2$. -/
noncomputable def k1Param (kX1 θX1 : ℝ) : ℝ :=
  (gammaMoment kX1 θX1 2) ^ 2 / (gammaMoment kX1 θX1 4 - (gammaMoment kX1 θX1 2) ^ 2)

theorem k1Param_def (kX1 θX1 : ℝ) :
    k1Param kX1 θX1 =
      (gammaMoment kX1 θX1 2) ^ 2 / (gammaMoment kX1 θX1 4 - (gammaMoment kX1 θX1 2) ^ 2) := by
  rfl

/-- Moment-matched Gamma scale parameter
$\theta_1 = \frac{\mu_{X_1}^{(4)} - (\mu_{X_1}^{(2)})^2}{\mu_{X_1}^{(2)}}$ for $X_1^2$. -/
noncomputable def theta1Param (kX1 θX1 : ℝ) : ℝ :=
  (gammaMoment kX1 θX1 4 - (gammaMoment kX1 θX1 2) ^ 2) / gammaMoment kX1 θX1 2

theorem theta1Param_def (kX1 θX1 : ℝ) :
    theta1Param kX1 θX1 =
      (gammaMoment kX1 θX1 4 - (gammaMoment kX1 θX1 2) ^ 2) / gammaMoment kX1 θX1 2 := by
  rfl

private lemma gammaMoment_two_eq {kX1 : ℝ} (hk : 0 < kX1) (θX1 : ℝ) :
    gammaMoment kX1 θX1 2 = θX1 ^ 2 * kX1 * (kX1 + 1) := by
  rw [gammaMoment_def]
  have hGm : Real.Gamma kX1 ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hG2 : Real.Gamma (kX1 + (2 : ℕ)) = (kX1 + 1) * kX1 * Real.Gamma kX1 := by
    push_cast
    rw [show kX1 + 2 = (kX1 + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hk.ne']
    ring
  rw [hG2]
  field_simp

private lemma gammaMoment_four_eq {kX1 : ℝ} (hk : 0 < kX1) (θX1 : ℝ) :
    gammaMoment kX1 θX1 4 = θX1 ^ 4 * kX1 * (kX1 + 1) * (kX1 + 2) * (kX1 + 3) := by
  rw [gammaMoment_def]
  have hGm : Real.Gamma kX1 ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hG4 :
      Real.Gamma (kX1 + (4 : ℕ)) =
        (kX1 + 3) * (kX1 + 2) * (kX1 + 1) * kX1 * Real.Gamma kX1 := by
    push_cast
    rw [show kX1 + 4 = (kX1 + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
      show kX1 + 3 = (kX1 + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
      show kX1 + 2 = (kX1 + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hk.ne']
    ring
  rw [hG4]
  field_simp

/-- Closed-form rational simplification $k_1 = \frac{k_{X_1}(k_{X_1} + 1)}{4 k_{X_1} + 6}$ for
$k_{X_1}, \theta_{X_1} > 0$. -/
theorem k1Param_eq {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1) :
    k1Param kX1 θX1 = kX1 * (kX1 + 1) / (4 * kX1 + 6) := by
  rw [k1Param_def, gammaMoment_two_eq hk, gammaMoment_four_eq hk]
  have hsub :
      θX1 ^ 4 * kX1 * (kX1 + 1) * (kX1 + 2) * (kX1 + 3) - (θX1 ^ 2 * kX1 * (kX1 + 1)) ^ 2 =
        θX1 ^ 4 * kX1 * (kX1 + 1) * (4 * kX1 + 6) := by
    ring
  rw [hsub]
  have hk_ne : kX1 ≠ 0 := hk.ne'
  have hk1_ne : kX1 + 1 ≠ 0 := by linarith
  have hk4_ne : 4 * kX1 + 6 ≠ 0 := by linarith
  have hθ_ne : θX1 ≠ 0 := hθ.ne'
  field_simp

/-- Closed-form polynomial simplification $\theta_1 = \theta_{X_1}^2 (4 k_{X_1} + 6)$ for
$k_{X_1}, \theta_{X_1} > 0$. -/
theorem theta1Param_eq {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1) :
    theta1Param kX1 θX1 = θX1 ^ 2 * (4 * kX1 + 6) := by
  rw [theta1Param_def, gammaMoment_two_eq hk, gammaMoment_four_eq hk]
  have hsub :
      θX1 ^ 4 * kX1 * (kX1 + 1) * (kX1 + 2) * (kX1 + 3) - (θX1 ^ 2 * kX1 * (kX1 + 1)) ^ 2 =
        θX1 ^ 4 * kX1 * (kX1 + 1) * (4 * kX1 + 6) := by
    ring
  rw [hsub]
  have hk_ne : kX1 ≠ 0 := hk.ne'
  have hk1_ne : kX1 + 1 ≠ 0 := by linarith
  have hθ_ne : θX1 ≠ 0 := hθ.ne'
  field_simp

/-- Strict positivity of the moment-matched Gamma shape parameter $k_1$ for $k_{X_1},
\theta_{X_1} > 0$. -/
theorem k1Param_pos {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1) :
    0 < k1Param kX1 θX1 := by
  rw [k1Param_eq hk hθ]
  positivity

/-- Strict positivity of the moment-matched Gamma scale parameter $\theta_1$ for
$k_{X_1}, \theta_{X_1} > 0$. -/
theorem theta1Param_pos {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1) :
    0 < theta1Param kX1 θX1 := by
  rw [theta1Param_eq hk hθ]
  positivity

/-- First-moment matching between $\mathrm{Gamma}(k_1, \theta_1)$ and the squared variable $X_1^2$
under $\mathrm{Gamma}(k_{X_1}, \theta_{X_1})$:
$\mathbb{E}_{\mathrm{Gamma}(k_1,\theta_1)}[x] =
\mathbb{E}_{\mathrm{Gamma}(k_{X_1},\theta_{X_1})}[x^2]$. -/
theorem integral_id_gammaMeasure_k1Param_eq {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1) :
    ∫ x, x ∂ProbabilityTheory.gammaMeasure (k1Param kX1 θX1) (theta1Param kX1 θX1)⁻¹ =
      ∫ x, x ^ 2 ∂ProbabilityTheory.gammaMeasure kX1 θX1⁻¹ := by
  have hk1 : 0 < k1Param kX1 θX1 := k1Param_pos hk hθ
  have hθ1 : 0 < theta1Param kX1 θX1 := theta1Param_pos hk hθ
  rw [TauCeti.Probability.integral_id_gammaMeasure hk1 (inv_pos.mpr hθ1),
    TauCeti.Probability.integral_sq_gammaMeasure hk (inv_pos.mpr hθ),
    k1Param_eq hk hθ, theta1Param_eq hk hθ]
  have hk4_ne : 4 * kX1 + 6 ≠ 0 := by linarith
  have hθ_ne : θX1 ≠ 0 := hθ.ne'
  field_simp

/-- Variance matching between $\mathrm{Gamma}(k_1, \theta_1)$ and the squared variable $X_1^2$ under
$\mathrm{Gamma}(k_{X_1}, \theta_{X_1})$:
$\mathrm{Var}_{\mathrm{Gamma}(k_1,\theta_1)}(x) =
\mathrm{Var}_{\mathrm{Gamma}(k_{X_1},\theta_{X_1})}(x^2)$. -/
theorem variance_gammaMeasure_k1Param_eq {kX1 θX1 : ℝ} (hk : 0 < kX1) (hθ : 0 < θX1) :
    ProbabilityTheory.variance id
        (ProbabilityTheory.gammaMeasure (k1Param kX1 θX1) (theta1Param kX1 θX1)⁻¹) =
      ProbabilityTheory.variance (fun x ↦ x ^ 2)
        (ProbabilityTheory.gammaMeasure kX1 θX1⁻¹) := by
  have hk1 : 0 < k1Param kX1 θX1 := k1Param_pos hk hθ
  have hθ1 : 0 < theta1Param kX1 θX1 := theta1Param_pos hk hθ
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure kX1 θX1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk (inv_pos.mpr hθ)
  have hint4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (ProbabilityTheory.gammaMeasure kX1 θX1⁻¹) := by
    have heq4 : (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ x ^ 4 := by ext x; ring
    rw [heq4]
    exact TauCeti.Probability.integrable_pow_gammaMeasure hk (inv_pos.mpr hθ) 4
  have hLp_sq : MemLp (fun x : ℝ ↦ x ^ 2) 2 (ProbabilityTheory.gammaMeasure kX1 θX1⁻¹) :=
    (memLp_two_iff_integrable_sq (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable).2 hint4
  rw [TauCeti.Probability.variance_id_gammaMeasure hk1 (inv_pos.mpr hθ1), variance_eq_sub hLp_sq]
  have hE4 :
      (ProbabilityTheory.gammaMeasure kX1 θX1⁻¹)[(fun x : ℝ ↦ x ^ 2) ^ 2] =
        gammaMoment kX1 θX1 4 := by
    have heq : ((fun x : ℝ ↦ x ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 := by
      ext x; simp only [Pi.pow_apply]; ring
    rw [heq]
    exact integral_pow_gammaMeasure_eq_gammaMoment hk hθ 4
  have hE2 :
      (ProbabilityTheory.gammaMeasure kX1 θX1⁻¹)[fun x : ℝ ↦ x ^ 2] =
        gammaMoment kX1 θX1 2 :=
    integral_pow_gammaMeasure_eq_gammaMoment hk hθ 2
  rw [hE4, hE2, gammaMoment_four_eq hk, gammaMoment_two_eq hk, k1Param_eq hk hθ,
    theta1Param_eq hk hθ]
  have hk4_ne : 4 * kX1 + 6 ≠ 0 := by linarith
  have hθ_ne : θX1 ≠ 0 := hθ.ne'
  field_simp
  ring

end Papers.arxiv_2204_01900
