module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaoshen Cui, Haifan Yin, Li Tan, Marco Di
   Renzo, "A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave
   Communications", arXiv:2203.14636 (v1), https://arxiv.org/abs/2203.14636v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RIS-Aided mmWave Channel Model and Reflecting Unit Set (RUS) DFT Codebook

This module formalizes the reconfigurable intelligent surface (RIS) uniform planar array (UPA)
geometry, reflection coefficient model, base-station-to-RIS (BS-RIS) and user-equipment-to-RIS
(UE-RIS) line-of-sight (LOS) channel models, cascaded BS-RIS-UE channel representations, optimal
reflection coefficient design, and Reflecting Unit Set (RUS) 3GPP discrete Fourier transform (DFT)
beamforming codebook from Sections II, III-A, III-C, and IV of Yaoshen Cui, Haifan Yin, Li Tan,
and Marco Di Renzo, *A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave
Communications* (`arXiv:2203.14636v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_14636.elementArea`: area $A_u = D_h D_v$ of each RIS reflecting element.
* `Papers.arxiv_2203_14636.risElementCoord`: 3D Cartesian coordinate $(0, c D_h, r D_v)$ of an
  RIS reflecting unit on the $y$-$z$ plane.
* `Papers.arxiv_2203_14636.receiveAperture`: receiving antenna aperture
  $A_r = \frac{\lambda^2}{4\pi}$.
* `Papers.arxiv_2203_14636.cosCubedRadiationPattern`: $\cos^3(\vartheta)$ normalized power
  radiation pattern $F(\vartheta, \varphi)$ on $[0, \pi/2] \times [0, 2\pi]$.
* `Papers.arxiv_2203_14636.reflectionCoeff` and `Papers.arxiv_2203_14636.reflectionCoeffVec`:
  scalar $\theta_n = \beta_n e^{j\phi_n}$ and vector $\bm{\theta}$ of RIS reflection coefficients.
* `Papers.arxiv_2203_14636.bsRisElementChannel` and `Papers.arxiv_2203_14636.bsRisChannel`:
  BS-RIS LOS channel $h_n$ and vector $\bm{h}$.
* `Papers.arxiv_2203_14636.ueRisElementChannel` and `Papers.arxiv_2203_14636.ueRisChannel`:
  UE-RIS LOS channel $g_n$ and vector $\bm{g}$.
* `Papers.arxiv_2203_14636.combinedRadiationPattern`: combined four-factor normalized power
  radiation pattern $\tilde{F}_n = F^{tx}_n F^t_n F^{rx}_n F^r_n$.
* `Papers.arxiv_2203_14636.hadamardBilinear` and `Papers.arxiv_2203_14636.cascadedChannel`:
  Hadamard bilinear form $(\bm{g} \odot \bm{h})^T \bm{\theta}$ and cascaded BS-RIS-UE channel $w$.
* `Papers.arxiv_2203_14636.cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear` and
  `Papers.arxiv_2203_14636.cascadedChannel_eq_explicit_sum`: proof of both algebraic identities
  for the cascaded BS-RIS-UE channel.
* `Papers.arxiv_2203_14636.receivedSignal` and
  `Papers.arxiv_2203_14636.receivedSignal_eq_explicit_sum`: received signal $r = s w + \eta$ and
  its explicit multi-element expansion.
* `Papers.arxiv_2203_14636.optReflectionCoeff`,
  `Papers.arxiv_2203_14636.norm_sq_hadamardBilinear_le_optReflectionCoeff`, and
  `Papers.arxiv_2203_14636.optReflectionCoeff_los_eq_exp_phase`: closed-form optimal reflection
  coefficients $\check{\theta}_n = \frac{g_n^* h_n^*}{|g_n h_n|}$, global optimality for received
  signal power maximization over unit-modulus-bounded reflection vectors, and exact cancellation of
  radiation patterns and apertures in the LOS optimal phase alignment.
* `Papers.arxiv_2203_14636.dftVerticalVec`, `Papers.arxiv_2203_14636.dftCodeword`,
  `Papers.arxiv_2203_14636.codewordIndex`, and `Papers.arxiv_2203_14636.rusCodebook`: 3GPP 2D
  DFT codebook vectors $\bm{u}_p$, $\bm{v}_{l,p}$, 1-based linear index
  $\tilde{n} = (l - 1)\tilde{N}_v + p$, and full RUS codebook $\tilde{\bm{\Theta}}$.
* `Papers.arxiv_2203_14636.rusCascadedChannel`, `Papers.arxiv_2203_14636.rusReceivedSignal`,
  `Papers.arxiv_2203_14636.exists_opt_codeword_power`, and
  `Papers.arxiv_2203_14636.sharedCodebookPilotOverhead`: RUS cascaded channel
  $\tilde{w}_{\tilde{n}}$, received signal $\tilde{r}_{\tilde{n}}$, optimal power-maximizing
  codeword selection, and shared-codebook pilot overhead $\tilde{N} + M$.

## Source correspondence

* Section II (`\label{sec:model}`, lines 126–215):
  * RIS UPA geometry and element area $A_u = D_h \times D_v$: `elementArea`, `risElementCoord`.
  * Eq. (1): `reflectionCoeff`, `reflectionCoeffVec`,
    `norm_reflectionCoeff`, `norm_reflectionCoeff_le_one`.
  * Eqs. (2)–(3): `bsRisElementChannel`,
    `bsRisChannel`.
  * Eqs. (4)–(5): `ueRisElementChannel`,
    `ueRisChannel`.
  * Eq. (6): `combinedRadiationPattern`, `hadamardBilinear`,
    `cascadedChannel`, `cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear`,
    `cascadedChannel_eq_explicit_sum`.
  * Eq. (7): `receivedSignal`, `receivedSignal_eq_explicit_sum`.
  * Eqs. (8)–(9):
    `optReflectionCoeff`, `hadamardBilinear_optReflectionCoeff`,
    `norm_sq_hadamardBilinear_le_optReflectionCoeff`,
    `norm_sq_hadamardBilinear_reflectionCoeffVec_le_optReflectionCoeff`.
* Section III-A (`\label{sec:RUS}`, lines 225–284):
  * Active/inactive RUS state: `rusCascadedChannel_inactive`, `rusReceivedSignal_inactive`.
  * Eqs. (10)–(11): `dftVerticalVec`, `dftCodeword`, `norm_dftVerticalVec`, `norm_dftCodeword`.
  * Eqs. (12)–(13): `codewordIndex`,
    `codewordIndex_mem_Icc`, `codewordIndex_injective`, `codewordIndex_surjective`, `rusCodebook`,
    `rusCodebook_at_codewordIndex`.
  * Eqs. (14)–(16): `rusCascadedChannel`, `rusReceivedSignal`,
    `exists_opt_codeword_power`, `exists_opt_codeword_wideband_power`.
* Section III-C (lines 541–548):
  * Cancellation of radiation patterns in $\check{\theta}_n$: `optReflectionCoeff_los_eq_exp_phase`.
  * Shared-codebook OFDM pilot symbol count $\tilde{N} + M = 16 + 4 = 20$:
    `sharedCodebookPilotOverhead`, `sharedCodebookPilotOverhead_four_by_four`.
* Section IV (`\label{sec:simulation}`, lines 578–590):
  * Receive antenna aperture $A_r = \frac{\lambda^2}{4\pi}$: `receiveAperture`.
  * Eq. (54): `cosCubedRadiationPattern`.

## Formalization Notes

* Section IV, Eq. (54): the second piecewise branch in
  `arXiv:2203.14636v1` is printed with domain $\vartheta \in (0, \pi / 2]$, overlapping the first
  branch $[0, \pi / 2]$ where $\cos^3(\vartheta) > 0$. `cosCubedRadiationPattern` uses the intended
  front-half-space support $[0, \pi / 2] \times [0, 2\pi]$ and $0$ outside; see
  `README.md#formalization-notes` and `Papers/arxiv_2203_14636/SourceErrata.lean`.
-/

public section

namespace Papers.arxiv_2203_14636

/-! ### Section II & IV: RIS UPA Geometry, Receive Aperture, and Power Radiation Pattern -/

/-- Area $A_u = D_h D_v$ of a single reflecting element of the RIS uniform planar array with
horizontal spacing $D_h$ and vertical spacing $D_v$. -/
def elementArea (D_h D_v : ℝ) : ℝ := D_h * D_v

theorem elementArea_def (D_h D_v : ℝ) : elementArea D_h D_v = D_h * D_v := by rfl

@[simp, grind =]
theorem elementArea_apply (D_h D_v : ℝ) : elementArea D_h D_v = D_h * D_v := by rfl

theorem elementArea_nonneg {D_h D_v : ℝ} (hDh : 0 ≤ D_h) (hDv : 0 ≤ D_v) :
    0 ≤ elementArea D_h D_v :=
  mul_nonneg hDh hDv

theorem elementArea_pos {D_h D_v : ℝ} (hDh : 0 < D_h) (hDv : 0 < D_v) :
    0 < elementArea D_h D_v :=
  mul_pos hDh hDv

/-- Three-dimensional Cartesian coordinates $(0, c D_h, r D_v)$ of the RIS reflecting element at
column index $c$ and row index $r$, when the RIS is deployed on the $y$-$z$ plane with its
bottom-left corner at the origin $(0, 0, 0)$. -/
def risElementCoord (D_h D_v : ℝ) (col row : ℕ) : Fin 3 → ℝ :=
  ![0, (col : ℝ) * D_h, (row : ℝ) * D_v]

theorem risElementCoord_def (D_h D_v : ℝ) (col row : ℕ) :
    risElementCoord D_h D_v col row = ![0, (col : ℝ) * D_h, (row : ℝ) * D_v] := by rfl

@[simp, grind =]
theorem risElementCoord_zero (D_h D_v : ℝ) (col row : ℕ) :
    risElementCoord D_h D_v col row 0 = 0 := by rfl

@[simp, grind =]
theorem risElementCoord_one (D_h D_v : ℝ) (col row : ℕ) :
    risElementCoord D_h D_v col row 1 = (col : ℝ) * D_h := by rfl

@[simp, grind =]
theorem risElementCoord_two (D_h D_v : ℝ) (col row : ℕ) :
    risElementCoord D_h D_v col row 2 = (row : ℝ) * D_v := by rfl

theorem risElementCoord_origin (D_h D_v : ℝ) :
    risElementCoord D_h D_v 0 0 = ![0, 0, 0] := by
  ext i; fin_cases i <;> simp

/-- Receiving antenna aperture $A_r = \frac{\lambda^2}{4\pi}$ at carrier wavelength $\lambda$. -/
noncomputable def receiveAperture (lam : ℝ) : ℝ := lam ^ 2 / (4 * Real.pi)

theorem receiveAperture_def (lam : ℝ) : receiveAperture lam = lam ^ 2 / (4 * Real.pi) := by rfl

@[simp, grind =]
theorem receiveAperture_zero : receiveAperture 0 = 0 := by simp [receiveAperture]

theorem receiveAperture_nonneg (lam : ℝ) : 0 ≤ receiveAperture lam := by
  unfold receiveAperture; positivity

theorem receiveAperture_pos {lam : ℝ} (hlam : 0 < lam) : 0 < receiveAperture lam := by
  unfold receiveAperture; positivity

/-- Normalized power radiation pattern $F(\vartheta, \varphi)$ of each RIS reflecting element, equal
to $\cos^3(\vartheta)$ in the front half-space $\vartheta \in [0, \pi / 2]$,
$\varphi \in [0, 2\pi]$ and $0$ outside. -/
noncomputable def cosCubedRadiationPattern (ϑ φ : ℝ) : ℝ :=
  if ϑ ∈ Set.Icc 0 (Real.pi / 2) ∧ φ ∈ Set.Icc 0 (2 * Real.pi) then (Real.cos ϑ) ^ 3 else 0

theorem cosCubedRadiationPattern_def (ϑ φ : ℝ) :
    cosCubedRadiationPattern ϑ φ =
      if ϑ ∈ Set.Icc 0 (Real.pi / 2) ∧ φ ∈ Set.Icc 0 (2 * Real.pi) then
        (Real.cos ϑ) ^ 3
      else
        0 := by rfl

theorem cosCubedRadiationPattern_of_mem {ϑ φ : ℝ}
    (hϑ : ϑ ∈ Set.Icc 0 (Real.pi / 2)) (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) :
    cosCubedRadiationPattern ϑ φ = (Real.cos ϑ) ^ 3 := by
  simp [cosCubedRadiationPattern, hϑ, hφ]

theorem cosCubedRadiationPattern_of_not_mem {ϑ φ : ℝ}
    (h : ¬ (ϑ ∈ Set.Icc 0 (Real.pi / 2) ∧ φ ∈ Set.Icc 0 (2 * Real.pi))) :
    cosCubedRadiationPattern ϑ φ = 0 := by
  unfold cosCubedRadiationPattern
  split_ifs with h'
  · exact False.elim (h h')
  · rfl

theorem cosCubedRadiationPattern_nonneg (ϑ φ : ℝ) :
    0 ≤ cosCubedRadiationPattern ϑ φ := by
  unfold cosCubedRadiationPattern
  split_ifs with h
  · rcases h with ⟨⟨_, hϑ1⟩, _⟩
    have hcos : 0 ≤ Real.cos ϑ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hϑ1⟩
    positivity
  · exact le_rfl

theorem cosCubedRadiationPattern_le_one (ϑ φ : ℝ) :
    cosCubedRadiationPattern ϑ φ ≤ 1 := by
  unfold cosCubedRadiationPattern
  split_ifs with h
  · rcases h with ⟨⟨_, hϑ1⟩, _⟩
    have hcos0 : 0 ≤ Real.cos ϑ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hϑ1⟩
    calc
      (Real.cos ϑ) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hcos0 (Real.cos_le_one ϑ) 3
      _ = 1 := one_pow 3
  · norm_num

@[simp, grind =]
theorem cosCubedRadiationPattern_zero_left {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) :
    cosCubedRadiationPattern 0 φ = 1 := by
  have hϑ : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  rw [cosCubedRadiationPattern_of_mem hϑ hφ, Real.cos_zero, one_pow]

@[simp, grind =]
theorem cosCubedRadiationPattern_pi_div_two_left (φ : ℝ) :
    cosCubedRadiationPattern (Real.pi / 2) φ = 0 := by
  unfold cosCubedRadiationPattern
  split_ifs
  · simp [Real.cos_pi_div_two]
  · rfl

/-! ### Section II: RIS Reflection Coefficient Vector -/

/-- Complex reflection coefficient $\theta_n = \beta_n e^{j\phi_n}$ of an RIS reflecting element
with amplitude $\beta$ and phase shift $\phi$. -/
noncomputable def reflectionCoeff (β φ : ℝ) : ℂ :=
  (β : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

theorem reflectionCoeff_def (β φ : ℝ) :
    reflectionCoeff β φ = (β : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by rfl

/-- Vector $\bm{\theta} = [\beta_1 e^{j\phi_1}, \dots, \beta_N e^{j\phi_N}]^T$ of reflection
coefficients across an $N$-element RIS. -/
noncomputable def reflectionCoeffVec {N : ℕ} (β φ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ reflectionCoeff (β n) (φ n)

theorem reflectionCoeffVec_def {N : ℕ} (β φ : Fin N → ℝ) :
    reflectionCoeffVec β φ = fun n ↦ reflectionCoeff (β n) (φ n) := by rfl

@[simp, grind =]
theorem reflectionCoeffVec_apply {N : ℕ} (β φ : Fin N → ℝ) (n : Fin N) :
    reflectionCoeffVec β φ n = reflectionCoeff (β n) (φ n) := by rfl

private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private theorem norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-x)

@[simp, grind =]
theorem norm_reflectionCoeff (β φ : ℝ) :
    ‖reflectionCoeff β φ‖ = |β| := by
  rw [reflectionCoeff_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_exp_I_mul_ofReal, mul_one]

theorem norm_reflectionCoeff_of_nonneg {β : ℝ} (hβ : 0 ≤ β) (φ : ℝ) :
    ‖reflectionCoeff β φ‖ = β := by
  rw [norm_reflectionCoeff, abs_of_nonneg hβ]

theorem norm_reflectionCoeff_le_one {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    ‖reflectionCoeff β φ‖ ≤ 1 := by
  rw [norm_reflectionCoeff_of_nonneg hβ.1]
  exact hβ.2

theorem norm_reflectionCoeffVec_le_one {N : ℕ} {β φ : Fin N → ℝ}
    (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) (n : Fin N) :
    ‖reflectionCoeffVec β φ n‖ ≤ 1 :=
  norm_reflectionCoeff_le_one (hβ n) (φ n)

/-! ### Section II: BS-RIS, UE-RIS, and Cascaded BS-RIS-UE Channels -/

/-- Line-of-sight channel coefficient
$h_n = \sqrt{\frac{A_u F^{tx}_n F^t_n}{4\pi d_{t,n}^2}} e^{-j \frac{2\pi d_{t,n}}{\lambda}}$
between the base station and the $n$-th reflecting unit of the RIS. -/
noncomputable def bsRisElementChannel (A_u F_tx F_t d_t lam : ℝ) : ℂ :=
  (Real.sqrt (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * d_t / lam : ℝ) : ℂ))

theorem bsRisElementChannel_def (A_u F_tx F_t d_t lam : ℝ) :
    bsRisElementChannel A_u F_tx F_t d_t lam =
      (Real.sqrt (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * d_t / lam : ℝ) : ℂ)) := by rfl

/-- Base-station-to-RIS channel vector $\bm{h} = [h_1, \dots, h_N]^T \in \mathbb{C}^N$. -/
noncomputable def bsRisChannel {N : ℕ} (A_u lam : ℝ) (F_tx F_t d_t : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ bsRisElementChannel A_u (F_tx n) (F_t n) (d_t n) lam

theorem bsRisChannel_def {N : ℕ} (A_u lam : ℝ) (F_tx F_t d_t : Fin N → ℝ) :
    bsRisChannel A_u lam F_tx F_t d_t =
      fun n ↦ bsRisElementChannel A_u (F_tx n) (F_t n) (d_t n) lam := by rfl

@[simp, grind =]
theorem bsRisChannel_apply {N : ℕ} (A_u lam : ℝ) (F_tx F_t d_t : Fin N → ℝ) (n : Fin N) :
    bsRisChannel A_u lam F_tx F_t d_t n =
      bsRisElementChannel A_u (F_tx n) (F_t n) (d_t n) lam := by rfl

@[simp, grind =]
theorem norm_bsRisElementChannel (A_u F_tx F_t d_t lam : ℝ) :
    ‖bsRisElementChannel A_u F_tx F_t d_t lam‖ =
      Real.sqrt (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) := by
  rw [bsRisElementChannel_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_exp_neg_I_mul_ofReal, mul_one]

/-- Line-of-sight channel coefficient
$g_n = \sqrt{\frac{A_r F^{rx}_n F^r_n}{4\pi d_{r,n}^2}} e^{-j \frac{2\pi d_{r,n}}{\lambda}}$
between the user equipment and the $n$-th reflecting unit of the RIS. -/
noncomputable def ueRisElementChannel (A_r F_rx F_r d_r lam : ℝ) : ℂ :=
  (Real.sqrt (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * d_r / lam : ℝ) : ℂ))

theorem ueRisElementChannel_def (A_r F_rx F_r d_r lam : ℝ) :
    ueRisElementChannel A_r F_rx F_r d_r lam =
      (Real.sqrt (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * d_r / lam : ℝ) : ℂ)) := by rfl

/-- User-equipment-to-RIS channel vector $\bm{g} = [g_1, \dots, g_N]^T \in \mathbb{C}^N$. -/
noncomputable def ueRisChannel {N : ℕ} (A_r lam : ℝ) (F_rx F_r d_r : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ ueRisElementChannel A_r (F_rx n) (F_r n) (d_r n) lam

theorem ueRisChannel_def {N : ℕ} (A_r lam : ℝ) (F_rx F_r d_r : Fin N → ℝ) :
    ueRisChannel A_r lam F_rx F_r d_r =
      fun n ↦ ueRisElementChannel A_r (F_rx n) (F_r n) (d_r n) lam := by rfl

@[simp, grind =]
theorem ueRisChannel_apply {N : ℕ} (A_r lam : ℝ) (F_rx F_r d_r : Fin N → ℝ) (n : Fin N) :
    ueRisChannel A_r lam F_rx F_r d_r n =
      ueRisElementChannel A_r (F_rx n) (F_r n) (d_r n) lam := by rfl

@[simp, grind =]
theorem norm_ueRisElementChannel (A_r F_rx F_r d_r lam : ℝ) :
    ‖ueRisElementChannel A_r F_rx F_r d_r lam‖ =
      Real.sqrt (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) := by
  rw [ueRisElementChannel_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_exp_neg_I_mul_ofReal, mul_one]

/-- Combined four-factor normalized power radiation pattern
$\tilde{F}_n = F^{tx}_n F^t_n F^{rx}_n F^r_n$ for the $n$-th RIS reflecting unit. -/
def combinedRadiationPattern {N : ℕ} (F_tx F_t F_rx F_r : Fin N → ℝ) (n : Fin N) : ℝ :=
  F_tx n * F_t n * F_rx n * F_r n

theorem combinedRadiationPattern_def {N : ℕ} (F_tx F_t F_rx F_r : Fin N → ℝ) (n : Fin N) :
    combinedRadiationPattern F_tx F_t F_rx F_r n = F_tx n * F_t n * F_rx n * F_r n := by rfl

@[simp, grind =]
theorem combinedRadiationPattern_apply {N : ℕ} (F_tx F_t F_rx F_r : Fin N → ℝ) (n : Fin N) :
    combinedRadiationPattern F_tx F_t F_rx F_r n = F_tx n * F_t n * F_rx n * F_r n := by rfl

theorem combinedRadiationPattern_nonneg {N : ℕ} {F_tx F_t F_rx F_r : Fin N → ℝ} {n : Fin N}
    (hFtx : 0 ≤ F_tx n) (hFt : 0 ≤ F_t n) (hFrx : 0 ≤ F_rx n) (hFr : 0 ≤ F_r n) :
    0 ≤ combinedRadiationPattern F_tx F_t F_rx F_r n := by
  unfold combinedRadiationPattern; positivity

theorem combinedRadiationPattern_pos {N : ℕ} {F_tx F_t F_rx F_r : Fin N → ℝ} {n : Fin N}
    (hFtx : 0 < F_tx n) (hFt : 0 < F_t n) (hFrx : 0 < F_rx n) (hFr : 0 < F_r n) :
    0 < combinedRadiationPattern F_tx F_t F_rx F_r n := by
  unfold combinedRadiationPattern; positivity

/-- Hadamard bilinear combination $(\bm{g} \odot \bm{h})^T \bm{\theta} = \sum_{n=1}^N g_n h_n
\theta_n$ of the UE-RIS channel $\bm{g}$, BS-RIS channel $\bm{h}$, and reflection coefficient
vector $\bm{\theta}$. -/
def hadamardBilinear {N : ℕ} (g h θ : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, (g n * h n) * θ n

theorem hadamardBilinear_def {N : ℕ} (g h θ : Fin N → ℂ) :
    hadamardBilinear g h θ = ∑ n : Fin N, (g n * h n) * θ n := by rfl

/-- Cascaded BS-RIS-UE scalar channel
$w = \left((\sqrt{G_r}\bm{g}) \odot (\sqrt{G_t}\bm{h})\right)^T (\sqrt{G_u}\bm{\theta})$ with
receive antenna gain $G_r$, RIS element gain $G_u$, and transmit antenna gain $G_t$. -/
noncomputable def cascadedChannel {N : ℕ} (G_r G_u G_t : ℝ) (g h θ : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N,
    (((Real.sqrt G_r : ℂ) * g n) * ((Real.sqrt G_t : ℂ) * h n)) *
      ((Real.sqrt G_u : ℂ) * θ n)

theorem cascadedChannel_def {N : ℕ} (G_r G_u G_t : ℝ) (g h θ : Fin N → ℂ) :
    cascadedChannel G_r G_u G_t g h θ =
      ∑ n : Fin N,
        (((Real.sqrt G_r : ℂ) * g n) * ((Real.sqrt G_t : ℂ) * h n)) *
          ((Real.sqrt G_u : ℂ) * θ n) := by rfl

/-- Factoring the antenna and element gains out of the Hadamard product gives
$w = \sqrt{G_r G_u G_t} (\bm{g} \odot \bm{h})^T \bm{\theta}$. -/
theorem cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear {N : ℕ}
    {G_r G_u G_t : ℝ} (hGr : 0 ≤ G_r) (hGu : 0 ≤ G_u)
    (g h θ : Fin N → ℂ) :
    cascadedChannel G_r G_u G_t g h θ =
      (Real.sqrt (G_r * G_u * G_t) : ℂ) * hadamardBilinear g h θ := by
  rw [cascadedChannel_def, hadamardBilinear_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsqrt :
      Real.sqrt (G_r * G_u * G_t) = Real.sqrt G_r * Real.sqrt G_u * Real.sqrt G_t := by
    rw [Real.sqrt_mul (mul_nonneg hGr hGu), Real.sqrt_mul hGr]
  rw [hsqrt]
  push_cast
  ring

private theorem ueRisElementChannel_mul_bsRisElementChannel
    {A_r A_u F_rx F_r F_tx F_t d_r d_t : ℝ} (lam : ℝ)
    (hAr : 0 ≤ A_r) (hAu : 0 ≤ A_u)
    (hFrx : 0 ≤ F_rx) (hFr : 0 ≤ F_r) (hFtx : 0 ≤ F_tx) (hFt : 0 ≤ F_t)
    (hdr : 0 < d_r) (hdt : 0 < d_t) :
    ueRisElementChannel A_r F_rx F_r d_r lam * bsRisElementChannel A_u F_tx F_t d_t lam =
      ((Real.sqrt (A_r * A_u) / (4 * Real.pi) : ℝ) : ℂ) *
        ((Real.sqrt (F_tx * F_t * F_rx * F_r) : ℂ) / ((d_t : ℂ) * (d_r : ℂ))) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (d_t + d_r) / lam : ℝ) : ℂ)) := by
  rw [ueRisElementChannel_def, bsRisElementChannel_def]
  have hpi : 0 < 4 * Real.pi := by positivity
  have hdr_ne : d_r ≠ 0 := hdr.ne'
  have hdt_ne : d_t ≠ 0 := hdt.ne'
  have hamp :
      Real.sqrt (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) *
          Real.sqrt (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) =
        (Real.sqrt (A_r * A_u) / (4 * Real.pi)) *
          (Real.sqrt (F_tx * F_t * F_rx * F_r) / (d_t * d_r)) := by
    have h1 : 0 ≤ A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2) := by positivity
    rw [← Real.sqrt_mul h1]
    have hrad :
        (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) *
            (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) =
          ((A_r * A_u) * (F_tx * F_t * F_rx * F_r)) / ((4 * Real.pi * d_t * d_r) ^ 2) := by
      field_simp
    rw [hrad, Real.sqrt_div (by positivity),
      Real.sqrt_mul (mul_nonneg hAr hAu),
      Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.pi * d_t * d_r)]
    ring
  have hexp :
      Complex.exp (-Complex.I * ((2 * Real.pi * d_r / lam : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * d_t / lam : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((2 * Real.pi * (d_t + d_r) / lam : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (Real.sqrt (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * d_r / lam : ℝ) : ℂ)) *
        ((Real.sqrt (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi * d_t / lam : ℝ) : ℂ)))
      = ((Real.sqrt (A_r * F_rx * F_r / (4 * Real.pi * d_r ^ 2)) *
            Real.sqrt (A_u * F_tx * F_t / (4 * Real.pi * d_t ^ 2)) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((2 * Real.pi * d_r / lam : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi * d_t / lam : ℝ) : ℂ))) := by
      push_cast; ring
    _ = ((Real.sqrt (A_r * A_u) / (4 * Real.pi) : ℝ) : ℂ) *
          ((Real.sqrt (F_tx * F_t * F_rx * F_r) : ℂ) / ((d_t : ℂ) * (d_r : ℂ))) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (d_t + d_r) / lam : ℝ) : ℂ)) := by
      rw [hamp, hexp]; push_cast; ring

/-- Explicit expansion of the cascaded BS-RIS-UE channel
$w = \frac{\sqrt{G_r G_u G_t A_r A_u}}{4\pi} \sum_{n=1}^N
\frac{\sqrt{\tilde{F}_n}\theta_n}{d_{t,n} d_{r,n}}
e^{-j \frac{2\pi(d_{t,n} + d_{r,n})}{\lambda}}$. -/
theorem cascadedChannel_eq_explicit_sum {N : ℕ}
    {G_r G_u G_t A_r A_u : ℝ} (lam : ℝ)
    {F_tx F_t F_rx F_r d_t d_r : Fin N → ℝ} (θ : Fin N → ℂ)
    (hGr : 0 ≤ G_r) (hGu : 0 ≤ G_u) (hGt : 0 ≤ G_t) (hAr : 0 ≤ A_r) (hAu : 0 ≤ A_u)
    (hFtx : ∀ n, 0 ≤ F_tx n) (hFt : ∀ n, 0 ≤ F_t n)
    (hFrx : ∀ n, 0 ≤ F_rx n) (hFr : ∀ n, 0 ≤ F_r n)
    (hdt : ∀ n, 0 < d_t n) (hdr : ∀ n, 0 < d_r n) :
    cascadedChannel G_r G_u G_t
        (ueRisChannel A_r lam F_rx F_r d_r) (bsRisChannel A_u lam F_tx F_t d_t) θ =
      ((Real.sqrt (G_r * G_u * G_t * A_r * A_u) / (4 * Real.pi) : ℝ) : ℂ) *
        ∑ n : Fin N,
          ((Real.sqrt (combinedRadiationPattern F_tx F_t F_rx F_r n) : ℂ) * θ n /
            ((d_t n : ℂ) * (d_r n : ℂ))) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (d_t n + d_r n) / lam : ℝ) : ℂ)) := by
  rw [cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear hGr hGu, hadamardBilinear_def]
  have hgain_ap :
      Real.sqrt (G_r * G_u * G_t * A_r * A_u) =
        Real.sqrt (G_r * G_u * G_t) * Real.sqrt (A_r * A_u) := by
    have hG : 0 ≤ G_r * G_u * G_t := mul_nonneg (mul_nonneg hGr hGu) hGt
    have hassoc : G_r * G_u * G_t * A_r * A_u = (G_r * G_u * G_t) * (A_r * A_u) := by ring
    rw [hassoc, Real.sqrt_mul hG]
  rw [hgain_ap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ueRisChannel_apply, bsRisChannel_apply,
    ueRisElementChannel_mul_bsRisElementChannel lam hAr hAu
      (hFrx n) (hFr n) (hFtx n) (hFt n) (hdr n) (hdt n),
    combinedRadiationPattern_apply]
  push_cast
  ring

/-- Complex baseband signal $r = s w + \eta$ received at the user equipment, where $s$ is the
transmitted symbol, $w$ is the cascaded BS-RIS-UE channel, and $\eta$ is additive noise. -/
def receivedSignal (s w η : ℂ) : ℂ := s * w + η

theorem receivedSignal_def (s w η : ℂ) : receivedSignal s w η = s * w + η := by rfl

@[simp, grind =]
theorem receivedSignal_apply (s w η : ℂ) : receivedSignal s w η = s * w + η := by rfl

/-- Explicit multi-element expansion of the received signal at the user equipment
$r = s \frac{\sqrt{G_r G_u G_t A_r A_u}}{4\pi} \sum_{n=1}^N
\frac{\sqrt{\tilde{F}_n}\theta_n}{d_{t,n} d_{r,n}}
e^{-j \frac{2\pi(d_{t,n} + d_{r,n})}{\lambda}} + \eta$. -/
theorem receivedSignal_eq_explicit_sum {N : ℕ}
    (s η : ℂ) {G_r G_u G_t A_r A_u : ℝ} (lam : ℝ)
    {F_tx F_t F_rx F_r d_t d_r : Fin N → ℝ} (θ : Fin N → ℂ)
    (hGr : 0 ≤ G_r) (hGu : 0 ≤ G_u) (hGt : 0 ≤ G_t) (hAr : 0 ≤ A_r) (hAu : 0 ≤ A_u)
    (hFtx : ∀ n, 0 ≤ F_tx n) (hFt : ∀ n, 0 ≤ F_t n)
    (hFrx : ∀ n, 0 ≤ F_rx n) (hFr : ∀ n, 0 ≤ F_r n)
    (hdt : ∀ n, 0 < d_t n) (hdr : ∀ n, 0 < d_r n) :
    receivedSignal s
        (cascadedChannel G_r G_u G_t
          (ueRisChannel A_r lam F_rx F_r d_r) (bsRisChannel A_u lam F_tx F_t d_t) θ) η =
      s * (((Real.sqrt (G_r * G_u * G_t * A_r * A_u) / (4 * Real.pi) : ℝ) : ℂ) *
        ∑ n : Fin N,
          ((Real.sqrt (combinedRadiationPattern F_tx F_t F_rx F_r n) : ℂ) * θ n /
            ((d_t n : ℂ) * (d_r n : ℂ))) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (d_t n + d_r n) / lam : ℝ) : ℂ))) + η := by
  rw [receivedSignal_def,
    cascadedChannel_eq_explicit_sum lam θ hGr hGu hGt hAr hAu hFtx hFt hFrx hFr hdt hdr]

/-! ### Section II & III-C: Optimal RIS Reflection Coefficients and Phase Alignment -/

/-- Closed-form optimal reflection coefficient
$\check{\theta}_n = \frac{g_n^* h_n^*}{|g_n h_n|}$ for the $n$-th reflecting unit of the RIS under
perfect channel state information. -/
noncomputable def optReflectionCoeff {N : ℕ} (g h : Fin N → ℂ) (n : Fin N) : ℂ :=
  star (g n) * star (h n) / (‖g n * h n‖ : ℂ)

theorem optReflectionCoeff_def {N : ℕ} (g h : Fin N → ℂ) (n : Fin N) :
    optReflectionCoeff g h n = star (g n) * star (h n) / (‖g n * h n‖ : ℂ) := by rfl

@[simp, grind =]
theorem optReflectionCoeff_apply {N : ℕ} (g h : Fin N → ℂ) (n : Fin N) :
    optReflectionCoeff g h n = star (g n) * star (h n) / (‖g n * h n‖ : ℂ) := by rfl

theorem norm_optReflectionCoeff {N : ℕ} {g h : Fin N → ℂ} {n : Fin N}
    (hg : g n ≠ 0) (hh : h n ≠ 0) :
    ‖optReflectionCoeff g h n‖ = 1 := by
  rw [optReflectionCoeff_def, norm_div, norm_mul, norm_star, norm_star,
    Complex.norm_real, Real.norm_eq_abs, abs_norm, norm_mul]
  have hne : ‖g n‖ * ‖h n‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hg) (norm_ne_zero_iff.mpr hh)
  exact div_self hne

theorem norm_optReflectionCoeff_le_one {N : ℕ} (g h : Fin N → ℂ) (n : Fin N) :
    ‖optReflectionCoeff g h n‖ ≤ 1 := by
  by_cases hgh : g n * h n = 0
  · rw [optReflectionCoeff_def, hgh, norm_zero, Complex.ofReal_zero, div_zero, norm_zero]
    exact zero_le_one
  · have hg : g n ≠ 0 := left_ne_zero_of_mul hgh
    have hh : h n ≠ 0 := right_ne_zero_of_mul hgh
    rw [norm_optReflectionCoeff hg hh]

private theorem mul_optReflectionCoeff_eq_norm {N : ℕ} (g h : Fin N → ℂ) (n : Fin N) :
    (g n * h n) * optReflectionCoeff g h n = (‖g n * h n‖ : ℂ) := by
  rw [optReflectionCoeff_def]
  by_cases hgh : g n * h n = 0
  · simp [hgh]
  · have hnorm_ne : (‖g n * h n‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgh)
    have hstar : star (g n) * star (h n) = (starRingEnd ℂ) (g n * h n) := by
      rw [← Complex.star_def, star_mul, mul_comm]
    rw [hstar, ← mul_div_assoc, Complex.mul_conj', sq]
    exact mul_div_cancel_right₀ _ hnorm_ne

/-- Evaluating $(\bm{g} \odot \bm{h})^T \check{\bm{\theta}}$ at the optimal reflection coefficients
aligns all phases and yields $\sum_{n=1}^N |g_n h_n|$. -/
theorem hadamardBilinear_optReflectionCoeff {N : ℕ} (g h : Fin N → ℂ) :
    hadamardBilinear g h (optReflectionCoeff g h) =
      ∑ n : Fin N, (‖g n * h n‖ : ℂ) := by
  rw [hadamardBilinear_def]
  refine Finset.sum_congr rfl fun n _ ↦ mul_optReflectionCoeff_eq_norm g h n

@[simp, grind =]
theorem norm_hadamardBilinear_optReflectionCoeff {N : ℕ} (g h : Fin N → ℂ) :
    ‖hadamardBilinear g h (optReflectionCoeff g h)‖ =
      ∑ n : Fin N, ‖g n * h n‖ := by
  rw [hadamardBilinear_optReflectionCoeff, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ norm_nonneg _)]

theorem norm_sq_hadamardBilinear_optReflectionCoeff {N : ℕ} (g h : Fin N → ℂ) :
    ‖hadamardBilinear g h (optReflectionCoeff g h)‖ ^ 2 =
      (∑ n : Fin N, ‖g n * h n‖) ^ 2 := by
  rw [norm_hadamardBilinear_optReflectionCoeff]

/-- Any reflection coefficient vector $\bm{\theta}$ with unit-bounded element amplitudes
$\|\theta_n\| \le 1$ satisfies
$|(\bm{g} \odot \bm{h})^T \bm{\theta}| \le |(\bm{g} \odot \bm{h})^T \check{\bm{\theta}}|$. -/
theorem norm_hadamardBilinear_le_optReflectionCoeff {N : ℕ}
    (g h : Fin N → ℂ) {θ : Fin N → ℂ} (hθ : ∀ n, ‖θ n‖ ≤ 1) :
    ‖hadamardBilinear g h θ‖ ≤ ‖hadamardBilinear g h (optReflectionCoeff g h)‖ := by
  rw [norm_hadamardBilinear_optReflectionCoeff, hadamardBilinear_def]
  calc
    ‖∑ n : Fin N, (g n * h n) * θ n‖
      ≤ ∑ n : Fin N, ‖(g n * h n) * θ n‖ := norm_sum_le _ _
    _ = ∑ n : Fin N, ‖g n * h n‖ * ‖θ n‖ :=
      Finset.sum_congr rfl fun n _ ↦ norm_mul (g n * h n) (θ n)
    _ ≤ ∑ n : Fin N, ‖g n * h n‖ * 1 :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hθ n) (norm_nonneg _)
    _ = ∑ n : Fin N, ‖g n * h n‖ := by simp

/-- Optimality of $\check{\bm{\theta}}$ for maximizing the squared channel power objective
$|(\bm{g} \odot \bm{h})^T \bm{\theta}|^2$ over all reflection coefficient vectors with
$\|\theta_n\| \le 1$. -/
theorem norm_sq_hadamardBilinear_le_optReflectionCoeff {N : ℕ}
    (g h : Fin N → ℂ) {θ : Fin N → ℂ} (hθ : ∀ n, ‖θ n‖ ≤ 1) :
    ‖hadamardBilinear g h θ‖ ^ 2 ≤
      ‖hadamardBilinear g h (optReflectionCoeff g h)‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_hadamardBilinear_le_optReflectionCoeff g h hθ) 2

/-- Optimality of $\check{\bm{\theta}}$ over all physical RIS reflection coefficient vectors
$\bm{\theta} = [\beta_1 e^{j\phi_1}, \dots, \beta_N e^{j\phi_N}]^T$ with $\beta_n \in [0, 1]$ and
$\phi_n \in \mathbb{R}$. -/
theorem norm_sq_hadamardBilinear_reflectionCoeffVec_le_optReflectionCoeff {N : ℕ}
    (g h : Fin N → ℂ) {β φ : Fin N → ℝ} (hβ : ∀ n, β n ∈ Set.Icc (0 : ℝ) 1) :
    ‖hadamardBilinear g h (reflectionCoeffVec β φ)‖ ^ 2 ≤
      ‖hadamardBilinear g h (optReflectionCoeff g h)‖ ^ 2 :=
  norm_sq_hadamardBilinear_le_optReflectionCoeff g h (norm_reflectionCoeffVec_le_one hβ)

/-- The optimal reflection coefficient vector $\check{\bm{\theta}}$ maximizes the cascaded
BS-RIS-UE channel power $|w|^2$ over all $\bm{\theta}$ with $\|\theta_n\| \le 1$. -/
theorem norm_sq_cascadedChannel_le_optReflectionCoeff {N : ℕ}
    {G_r G_u G_t : ℝ} (hGr : 0 ≤ G_r) (hGu : 0 ≤ G_u)
    (g h : Fin N → ℂ) {θ : Fin N → ℂ} (hθ : ∀ n, ‖θ n‖ ≤ 1) :
    ‖cascadedChannel G_r G_u G_t g h θ‖ ^ 2 ≤
      ‖cascadedChannel G_r G_u G_t g h (optReflectionCoeff g h)‖ ^ 2 := by
  rw [cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear hGr hGu g h θ,
    cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear hGr hGu g h (optReflectionCoeff g h),
    norm_mul, norm_mul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (norm_sq_hadamardBilinear_le_optReflectionCoeff g h hθ) (sq_nonneg _)

private theorem star_exp_neg_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (-Complex.I * (x : ℂ))) =
    Complex.exp (Complex.I * (x : ℂ))
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- In the line-of-sight BS-RIS and UE-RIS channel model, all positive aperture areas, normalized
power radiation patterns, and path-loss denominators cancel out of the optimal reflection
coefficient $\check{\theta}_n = \frac{g_n^* h_n^*}{|g_n h_n|}$, leaving only the phase alignment
factor $e^{j \frac{2\pi(d_{t,n} + d_{r,n})}{\lambda}}$. -/
theorem optReflectionCoeff_los_eq_exp_phase {N : ℕ}
    {A_r A_u : ℝ} (lam : ℝ)
    {F_tx F_t F_rx F_r d_t d_r : Fin N → ℝ} (n : Fin N)
    (hAr : 0 < A_r) (hAu : 0 < A_u)
    (hFtx : 0 < F_tx n) (hFt : 0 < F_t n)
    (hFrx : 0 < F_rx n) (hFr : 0 < F_r n)
    (hdt : 0 < d_t n) (hdr : 0 < d_r n) :
    optReflectionCoeff
        (ueRisChannel A_r lam F_rx F_r d_r)
        (bsRisChannel A_u lam F_tx F_t d_t) n =
      Complex.exp (Complex.I * ((2 * Real.pi * (d_t n + d_r n) / lam : ℝ) : ℂ)) := by
  rw [optReflectionCoeff_def, ueRisChannel_apply, bsRisChannel_apply]
  set ar := Real.sqrt (A_r * F_rx n * F_r n / (4 * Real.pi * d_r n ^ 2))
  set at_ := Real.sqrt (A_u * F_tx n * F_t n / (4 * Real.pi * d_t n ^ 2))
  have har_pos : 0 < ar := by dsimp [ar]; positivity
  have hat_pos : 0 < at_ := by dsimp [at_]; positivity
  have hnorm_prod :
      ‖ueRisElementChannel A_r (F_rx n) (F_r n) (d_r n) lam *
          bsRisElementChannel A_u (F_tx n) (F_t n) (d_t n) lam‖ = ar * at_ := by
    rw [norm_mul, norm_ueRisElementChannel, norm_bsRisElementChannel]
  rw [hnorm_prod]
  have hstar_g :
      star (ueRisElementChannel A_r (F_rx n) (F_r n) (d_r n) lam) =
        (ar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * d_r n / lam : ℝ) : ℂ)) := by
    rw [ueRisElementChannel_def, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, star_exp_neg_I_mul_ofReal, mul_comm]
  have hstar_h :
      star (bsRisElementChannel A_u (F_tx n) (F_t n) (d_t n) lam) =
        (at_ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * d_t n / lam : ℝ) : ℂ)) := by
    rw [bsRisElementChannel_def, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, star_exp_neg_I_mul_ofReal, mul_comm]
  rw [hstar_g, hstar_h]
  have har_ne : (ar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr har_pos.ne'
  have hat_ne : (at_ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hat_pos.ne'
  have hexp_mul :
      Complex.exp (Complex.I * ((2 * Real.pi * d_r n / lam : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * d_t n / lam : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * (d_t n + d_r n) / lam : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc
    (ar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * d_r n / lam : ℝ) : ℂ)) *
        ((at_ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * d_t n / lam : ℝ) : ℂ))) /
        ((ar * at_ : ℝ) : ℂ)
      = ((ar : ℂ) * (at_ : ℂ)) *
          (Complex.exp (Complex.I * ((2 * Real.pi * d_r n / lam : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * d_t n / lam : ℝ) : ℂ))) /
          ((ar : ℂ) * (at_ : ℂ)) := by push_cast; ring
    _ = Complex.exp (Complex.I * ((2 * Real.pi * d_r n / lam : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * d_t n / lam : ℝ) : ℂ)) :=
      mul_div_cancel_left₀ _ (mul_ne_zero har_ne hat_ne)
    _ = Complex.exp (Complex.I * ((2 * Real.pi * (d_t n + d_r n) / lam : ℝ) : ℂ)) := hexp_mul

/-! ### Section III-A & III-C: Reflecting Unit Set (RUS) and 3GPP 2D DFT Codebook -/

/-- Vertical 3GPP DFT steering sub-vector entry
$(\bm{u}_p)_v = e^{j \frac{2\pi p v}{O_1 \tilde{N}_v}}$ for vertical beam index $p$, vertical
oversampling factor $O_1$, and row index $v \in \{0, \dots, \tilde{N}_v - 1\}$. -/
noncomputable def dftVerticalVec (O_1 N_v : ℕ) (p : ℕ) (v : Fin N_v) : ℂ :=
  Complex.exp
    (Complex.I * ((2 * Real.pi * (p : ℝ) * (v.val : ℝ) / ((O_1 : ℝ) * (N_v : ℝ)) : ℝ) : ℂ))

theorem dftVerticalVec_def (O_1 N_v : ℕ) (p : ℕ) (v : Fin N_v) :
    dftVerticalVec O_1 N_v p v =
      Complex.exp
        (Complex.I *
          ((2 * Real.pi * (p : ℝ) * (v.val : ℝ) / ((O_1 : ℝ) * (N_v : ℝ)) : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem dftVerticalVec_zero_row {O_1 N_v : ℕ} [NeZero N_v] (p : ℕ) :
    dftVerticalVec O_1 N_v p 0 = 1 := by
  simp [dftVerticalVec]

@[simp, grind =]
theorem norm_dftVerticalVec (O_1 N_v : ℕ) (p : ℕ) (v : Fin N_v) :
    ‖dftVerticalVec O_1 N_v p v‖ = 1 := by
  rw [dftVerticalVec_def]
  exact norm_exp_I_mul_ofReal _

/-- Two-dimensional 3GPP DFT codeword entry
$(\bm{v}_{l,p})_{h,v} = e^{j \frac{2\pi l h}{O_2 \tilde{N}_h}} (\bm{u}_p)_v$ for horizontal beam
index $l$, vertical beam index $p$, oversampling factors $(O_1, O_2)$, and element grid coordinates
$(h, v) \in \mathrm{Fin}\,\tilde{N}_h \times \mathrm{Fin}\,\tilde{N}_v$. -/
noncomputable def dftCodeword (O_1 O_2 N_v N_h : ℕ) (l p : ℕ) (idx : Fin N_h × Fin N_v) : ℂ :=
  Complex.exp
    (Complex.I * ((2 * Real.pi * (l : ℝ) * (idx.1.val : ℝ) / ((O_2 : ℝ) * (N_h : ℝ)) : ℝ) : ℂ)) *
    dftVerticalVec O_1 N_v p idx.2

theorem dftCodeword_def (O_1 O_2 N_v N_h : ℕ) (l p : ℕ) (idx : Fin N_h × Fin N_v) :
    dftCodeword O_1 O_2 N_v N_h l p idx =
      Complex.exp
        (Complex.I *
          ((2 * Real.pi * (l : ℝ) * (idx.1.val : ℝ) / ((O_2 : ℝ) * (N_h : ℝ)) : ℝ) : ℂ)) *
        dftVerticalVec O_1 N_v p idx.2 := by rfl

@[simp, grind =]
theorem dftCodeword_origin {O_1 O_2 N_v N_h : ℕ} [NeZero N_v] [NeZero N_h] (l p : ℕ) :
    dftCodeword O_1 O_2 N_v N_h l p (0, 0) = 1 := by
  simp [dftCodeword]

@[simp, grind =]
theorem norm_dftCodeword (O_1 O_2 N_v N_h : ℕ) (l p : ℕ) (idx : Fin N_h × Fin N_v) :
    ‖dftCodeword O_1 O_2 N_v N_h l p idx‖ = 1 := by
  rw [dftCodeword_def, norm_mul, norm_exp_I_mul_ofReal, norm_dftVerticalVec, mul_one]

/-- One-based linear codeword index $\tilde{n} = (l - 1)\tilde{N}_v + p$ mapping horizontal beam
direction $l \in \{1, \dots, \tilde{N}_h\}$ and vertical beam direction
$p \in \{1, \dots, \tilde{N}_v\}$ to $\{1, \dots, \tilde{N}_h \tilde{N}_v\}$. -/
def codewordIndex (N_v l p : ℕ) : ℕ := (l - 1) * N_v + p

theorem codewordIndex_def (N_v l p : ℕ) : codewordIndex N_v l p = (l - 1) * N_v + p := by rfl

@[simp, grind =]
theorem codewordIndex_one_left (N_v p : ℕ) : codewordIndex N_v 1 p = p := by
  simp [codewordIndex]

@[simp, grind =]
theorem codewordIndex_max (N_h N_v : ℕ) (hNh : 1 ≤ N_h) :
    codewordIndex N_v N_h N_v = N_h * N_v := by
  unfold codewordIndex
  calc
    (N_h - 1) * N_v + N_v = (N_h - 1 + 1) * N_v := by ring
    _ = N_h * N_v := by rw [Nat.sub_add_cancel hNh]

/-- For $1 \le l \le \tilde{N}_h$ and $1 \le p \le \tilde{N}_v$, the linear codeword index
$\tilde{n} = (l - 1)\tilde{N}_v + p$ lies in $[1, \tilde{N}_h \tilde{N}_v]$. -/
theorem codewordIndex_mem_Icc {N_h N_v l p : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ N_h) (hp1 : 1 ≤ p) (hp2 : p ≤ N_v) :
    codewordIndex N_v l p ∈ Set.Icc 1 (N_h * N_v) := by
  rw [Set.mem_Icc, codewordIndex_def]
  refine ⟨by omega, ?_⟩
  have hsub : l - 1 + 1 ≤ N_h := by omega
  calc
    (l - 1) * N_v + p ≤ (l - 1) * N_v + N_v := Nat.add_le_add_left hp2 _
    _ = (l - 1 + 1) * N_v := by ring
    _ ≤ N_h * N_v := Nat.mul_le_mul_right N_v hsub

/-- The linear codeword index mapping $(l, p) \mapsto (l - 1)\tilde{N}_v + p$ is injective on
$l \ge 1$ and $1 \le p \le \tilde{N}_v$. -/
theorem codewordIndex_injective {N_v l₁ p₁ l₂ p₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hp₁_lo : 1 ≤ p₁) (hp₁_hi : p₁ ≤ N_v)
    (hp₂_lo : 1 ≤ p₂) (hp₂_hi : p₂ ≤ N_v)
    (heq : codewordIndex N_v l₁ p₁ = codewordIndex N_v l₂ p₂) :
    l₁ = l₂ ∧ p₁ = p₂ := by
  rw [codewordIndex_def, codewordIndex_def] at heq
  have hNv : 0 < N_v := lt_of_lt_of_le Nat.zero_lt_one (le_trans hp₁_lo hp₁_hi)
  have hsub1 : (l₁ - 1) * N_v + (p₁ - 1) = (l₂ - 1) * N_v + (p₂ - 1) := by omega
  have hdiv1 : ((l₁ - 1) * N_v + (p₁ - 1)) / N_v = l₁ - 1 := by
    rw [Nat.mul_comm (l₁ - 1) N_v, Nat.mul_add_div hNv, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 : ((l₂ - 1) * N_v + (p₂ - 1)) / N_v = l₂ - 1 := by
    rw [Nat.mul_comm (l₂ - 1) N_v, Nat.mul_add_div hNv, Nat.div_eq_of_lt (by omega), add_zero]
  have hl_sub : l₁ - 1 = l₂ - 1 := by rw [← hdiv1, hsub1, hdiv2]
  rw [hl_sub] at heq
  omega

/-- Surjectivity of the 1-based linear codeword index mapping onto $[1, \tilde{N}_h \tilde{N}_v]$
for any positive grid dimensions $\tilde{N}_h, \tilde{N}_v \ge 1$. -/
theorem codewordIndex_surjective {N_h N_v n : ℕ} (hNv : 1 ≤ N_v)
    (hn1 : 1 ≤ n) (hn2 : n ≤ N_h * N_v) :
    ∃ l p : ℕ, 1 ≤ l ∧ l ≤ N_h ∧ 1 ≤ p ∧ p ≤ N_v ∧ codewordIndex N_v l p = n := by
  have hNv_pos : 0 < N_v := by omega
  have hdiv : (n - 1) / N_v < N_h := by
    rw [Nat.div_lt_iff_lt_mul hNv_pos]
    omega
  have hmod : (n - 1) % N_v < N_v := Nat.mod_lt _ hNv_pos
  have hdivmod := Nat.div_add_mod (n - 1) N_v
  refine ⟨(n - 1) / N_v + 1, (n - 1) % N_v + 1, Nat.le_add_left 1 _, by omega,
    Nat.le_add_left 1 _, by omega, ?_⟩
  unfold codewordIndex
  rw [Nat.add_sub_cancel, Nat.mul_comm ((n - 1) / N_v) N_v]
  omega

/-- Full 3GPP DFT codebook $\tilde{\bm{\Theta}} = [\tilde{\bm{\theta}}_1, \dots,
\tilde{\bm{\theta}}_{\tilde{N}}]$ for an $\tilde{N}_h \times \tilde{N}_v$ Reflecting Unit Set,
mapping 0-based codeword index $k \in \mathrm{Fin}(\tilde{N}_h \tilde{N}_v)$ to codeword
$\bm{v}_{l,p}$ where $l = k / \tilde{N}_v + 1$ and $p = k \bmod \tilde{N}_v + 1$. -/
noncomputable def rusCodebook (O_1 O_2 N_v N_h : ℕ) (k : Fin (N_h * N_v))
    (idx : Fin N_h × Fin N_v) : ℂ :=
  dftCodeword O_1 O_2 N_v N_h (k.val / N_v + 1) (k.val % N_v + 1) idx

theorem rusCodebook_def (O_1 O_2 N_v N_h : ℕ) (k : Fin (N_h * N_v))
    (idx : Fin N_h × Fin N_v) :
    rusCodebook O_1 O_2 N_v N_h k idx =
      dftCodeword O_1 O_2 N_v N_h (k.val / N_v + 1) (k.val % N_v + 1) idx := by rfl

@[simp, grind =]
theorem norm_rusCodebook (O_1 O_2 N_v N_h : ℕ) (k : Fin (N_h * N_v))
    (idx : Fin N_h × Fin N_v) :
    ‖rusCodebook O_1 O_2 N_v N_h k idx‖ = 1 :=
  norm_dftCodeword O_1 O_2 N_v N_h _ _ idx

/-- Evaluating `rusCodebook` at the 0-based index corresponding to `codewordIndex N_v l p`
recovers `dftCodeword O_1 O_2 N_v N_h l p`. -/
theorem rusCodebook_at_codewordIndex {O_1 O_2 N_v N_h l p : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ N_h) (hp1 : 1 ≤ p) (hp2 : p ≤ N_v)
    (idx : Fin N_h × Fin N_v) :
    let hmem := codewordIndex_mem_Icc hl1 hl2 hp1 hp2
    rusCodebook O_1 O_2 N_v N_h ⟨codewordIndex N_v l p - 1, by
        have h1 := hmem.1; have h2 := hmem.2; omega⟩ idx =
      dftCodeword O_1 O_2 N_v N_h l p idx := by
  dsimp only [rusCodebook]
  have hNv : 0 < N_v := by omega
  have hval : codewordIndex N_v l p - 1 = N_v * (l - 1) + (p - 1) := by
    unfold codewordIndex
    have hmul : (l - 1) * N_v = N_v * (l - 1) := Nat.mul_comm _ _
    omega
  rw [hval, Nat.mul_add_div hNv, Nat.div_eq_of_lt (by omega), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
    Nat.sub_add_cancel hl1, Nat.sub_add_cancel hp1]

/-- Cascaded BS-RUS-UE channel
$\tilde{w}_{\tilde{n}} = \sqrt{G_r G_u G_t}
(\tilde{\bm{g}} \odot \tilde{\bm{h}})^T \tilde{\bm{\theta}}_{\tilde{n}}$
corresponding to an $\tilde{N}$-element Reflecting Unit Set configured with codeword
$\tilde{\bm{\theta}}_{\tilde{n}}$. -/
noncomputable def rusCascadedChannel {N_tilde : ℕ} (G_r G_u G_t : ℝ)
    (g_tilde h_tilde θ_tilde : Fin N_tilde → ℂ) : ℂ :=
  (Real.sqrt (G_r * G_u * G_t) : ℂ) * hadamardBilinear g_tilde h_tilde θ_tilde

theorem rusCascadedChannel_def {N_tilde : ℕ} (G_r G_u G_t : ℝ)
    (g_tilde h_tilde θ_tilde : Fin N_tilde → ℂ) :
    rusCascadedChannel G_r G_u G_t g_tilde h_tilde θ_tilde =
      (Real.sqrt (G_r * G_u * G_t) : ℂ) * hadamardBilinear g_tilde h_tilde θ_tilde := by rfl

/-- When a Reflecting Unit Set is in the inactive (absorbing) state ($\tilde{\bm{\theta}} = 0$),
its cascaded BS-RUS-UE channel vanishes identically. -/
@[simp]
theorem rusCascadedChannel_inactive {N_tilde : ℕ} (G_r G_u G_t : ℝ)
    (g_tilde h_tilde : Fin N_tilde → ℂ) :
    rusCascadedChannel G_r G_u G_t g_tilde h_tilde 0 = 0 := by
  simp [rusCascadedChannel, hadamardBilinear]

/-- An RUS acts as a sub-RIS: for nonnegative antenna and element gains, `rusCascadedChannel` agrees
with `cascadedChannel`. -/
theorem rusCascadedChannel_eq_cascadedChannel {N_tilde : ℕ}
    {G_r G_u G_t : ℝ} (hGr : 0 ≤ G_r) (hGu : 0 ≤ G_u)
    (g_tilde h_tilde θ_tilde : Fin N_tilde → ℂ) :
    rusCascadedChannel G_r G_u G_t g_tilde h_tilde θ_tilde =
      cascadedChannel G_r G_u G_t g_tilde h_tilde θ_tilde :=
  (cascadedChannel_eq_sqrt_gains_mul_hadamardBilinear hGr hGu g_tilde h_tilde θ_tilde).symm

/-- Signal $\tilde{r}_{\tilde{n}} = s \tilde{w}_{\tilde{n}} + \eta$ received at the UE via an
active Reflecting Unit Set configured with codeword $\tilde{\bm{\theta}}_{\tilde{n}}$. -/
noncomputable def rusReceivedSignal {N_tilde : ℕ} (s : ℂ) (G_r G_u G_t : ℝ)
    (g_tilde h_tilde θ_tilde : Fin N_tilde → ℂ) (η : ℂ) : ℂ :=
  receivedSignal s (rusCascadedChannel G_r G_u G_t g_tilde h_tilde θ_tilde) η

theorem rusReceivedSignal_def {N_tilde : ℕ} (s : ℂ) (G_r G_u G_t : ℝ)
    (g_tilde h_tilde θ_tilde : Fin N_tilde → ℂ) (η : ℂ) :
    rusReceivedSignal s G_r G_u G_t g_tilde h_tilde θ_tilde η =
      receivedSignal s (rusCascadedChannel G_r G_u G_t g_tilde h_tilde θ_tilde) η := by rfl

@[grind =]
theorem rusReceivedSignal_apply {N_tilde : ℕ} (s : ℂ) (G_r G_u G_t : ℝ)
    (g_tilde h_tilde θ_tilde : Fin N_tilde → ℂ) (η : ℂ) :
    rusReceivedSignal s G_r G_u G_t g_tilde h_tilde θ_tilde η =
      s * ((Real.sqrt (G_r * G_u * G_t) : ℂ) * hadamardBilinear g_tilde h_tilde θ_tilde) + η := by
  rfl

/-- In the inactive (absorbing) state ($\tilde{\bm{\theta}} = 0$), the received signal via the RUS
consists solely of additive noise $\eta$. -/
@[simp]
theorem rusReceivedSignal_inactive {N_tilde : ℕ} (s : ℂ) (G_r G_u G_t : ℝ)
    (g_tilde h_tilde : Fin N_tilde → ℂ) (η : ℂ) :
    rusReceivedSignal s G_r G_u G_t g_tilde h_tilde 0 η = η := by
  simp [rusReceivedSignal]

/-- For any nonempty finite RUS codebook (`0 < N_tilde`), there exists an optimal codeword index
$\tilde{n}_{\mathrm{opt}}$ maximizing the received signal power $|\tilde{r}_{\tilde{n}}|^2$. -/
theorem exists_opt_codeword_power {N_tilde : ℕ} (hN : 0 < N_tilde) (r : Fin N_tilde → ℂ) :
    ∃ n_opt : Fin N_tilde, ∀ n : Fin N_tilde, ‖r n‖ ^ 2 ≤ ‖r n_opt‖ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin N_tilde)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun n : Fin N_tilde ↦ ‖r n‖ ^ 2) hne with
    ⟨n_opt, _, hmax⟩
  exact ⟨n_opt, fun n ↦ hmax n (Finset.mem_univ n)⟩

/-- For any nonempty finite RUS codebook (`0 < N_tilde`) and $K$ wideband sub-bands, there exists
an optimal codeword index $\tilde{n}_{\mathrm{opt}}$ maximizing the wideband pilot energy
$\|\tilde{\bm{r}}_{\tilde{n}}\|^2 = \sum_{k=1}^K |\tilde{r}_{\tilde{n},k}|^2$. -/
theorem exists_opt_codeword_wideband_power {N_tilde K : ℕ} (hN : 0 < N_tilde)
    (r : Fin N_tilde → Fin K → ℂ) :
    ∃ n_opt : Fin N_tilde, ∀ n : Fin N_tilde,
      (∑ k : Fin K, ‖r n k‖ ^ 2) ≤ ∑ k : Fin K, ‖r n_opt k‖ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin N_tilde)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ
      (fun n : Fin N_tilde ↦ ∑ k : Fin K, ‖r n k‖ ^ 2) hne with
    ⟨n_opt, _, hmax⟩
  exact ⟨n_opt, fun n ↦ hmax n (Finset.mem_univ n)⟩

/-- Total number of OFDM pilot symbols $\tilde{N} + M$ required when an $\tilde{N}$-codeword DFT
codebook is searched once in common across $M$ Reflecting Unit Sets and followed by $M$ individual
RUS activations. -/
def sharedCodebookPilotOverhead (N_tilde M : ℕ) : ℕ := N_tilde + M

theorem sharedCodebookPilotOverhead_def (N_tilde M : ℕ) :
    sharedCodebookPilotOverhead N_tilde M = N_tilde + M := by rfl

@[simp, grind =]
theorem sharedCodebookPilotOverhead_apply (N_tilde M : ℕ) :
    sharedCodebookPilotOverhead N_tilde M = N_tilde + M := by rfl

/-- For $M = 4$ Reflecting Unit Sets each of size $4 \times 4 = 16$ elements sharing a 16-codeword
DFT codebook, the total pilot training overhead is $16 + 4 = 20$ OFDM symbols (compared to
$N = 8192$ elements on the full $64 \times 128$ RIS). -/
theorem sharedCodebookPilotOverhead_four_by_four :
    sharedCodebookPilotOverhead (4 * 4) 4 = 20 ∧
      sharedCodebookPilotOverhead (4 * 4) 4 < 64 * 128 := by
  decide

end Papers.arxiv_2203_14636

end
