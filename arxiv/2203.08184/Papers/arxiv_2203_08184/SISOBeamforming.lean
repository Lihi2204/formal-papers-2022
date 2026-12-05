module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08184.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Rearrangement

/-!
# SISO Beamforming Design for Non-Diagonal RIS (`arXiv:2203.08184v1`)

This module formalizes Section III-A ("Beamforming Design for SISO Systems") and the Section II-B
$4$-element numerical SISO example of Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman
Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, and Lajos Hanzo, *Reconfigurable Intelligent
Surfaces Relying on Non-Diagonal Phase Shift Matrices* (`arXiv:2203.08184v1`).

## Main declarations

* `Papers.arxiv_2203_08184.sisoReceivedSignal`,
  `Papers.arxiv_2203_08184.sisoChannelGain`,
  `Papers.arxiv_2203_08184.sisoAchievableRate`,
  `Papers.arxiv_2203_08184.isMaxOn_sisoAchievableRate_iff_sisoChannelGain`:
  SISO received signal model, channel gain, achievable rate, and equivalence of rate
  maximization and channel-gain maximization.
* `Papers.arxiv_2203_08184.phaseWrap2Pi`,
  `Papers.arxiv_2203_08184.diagPhaseMatrices`,
  `Papers.arxiv_2203_08184.nonDiagPhaseMatrices`: $[0, 2\pi)$ phase wrapping and feasible RIS
  matrix families showing the $[0, 2\pi)$ constraint incurs no loss of generality.
* `Papers.arxiv_2203_08184.coherentDiagPhase`,
  `Papers.arxiv_2203_08184.isMaxOn_sisoChannelGain_diagPhaseMatrix`: closed-form coherent phase
  design and global optimality for conventional diagonal RIS.
* `Papers.arxiv_2203_08184.coherentNonDiagPhase`,
  `Papers.arxiv_2203_08184.optimalNonDiagPerm`,
  `Papers.arxiv_2203_08184.optimalDiagAngles`,
  `Papers.arxiv_2203_08184.optimalNonDiagPhaseMatrix`,
  `Papers.arxiv_2203_08184.isMaxOn_sisoChannelGain_optimalNonDiagPhaseMatrix`,
  `Papers.arxiv_2203_08184.sisoChannelGain_diagPhaseMatrix_lt_optimal_of_not_monovary`:
  closed-form global optimality of the proposed non-diagonal RIS via sorting permutation matrices
  and the rearrangement inequality, plus dominance over conventional diagonal RIS.
* `Papers.arxiv_2203_08184.example4G`, `Papers.arxiv_2203_08184.example4H`: exact
  verification of the $4$-element SISO numerical and matrix examples.

## Source correspondence

* Section III-A (`TAMS.tex:337–445`):
  * SISO signal model and problem equivalence (`beamforming_design_1`, `beamforming_design_1_1`,
    `beamforming_design_1_2`, `beamforming_design_3`) → `sisoReceivedSignal`, `sisoChannelGain`,
    `sisoAchievableRate`, `isMaxOn_sisoAchievableRate_iff_sisoChannelGain`.
  * Conventional diagonal RIS optimal design (`beamforming_design_4`, `beamforming_design_5`,
    `beamforming_design_6`) → `coherentDiagPhase`, `sisoChannelGain_diagPhaseMatrix_le`,
    `sisoChannelGain_diagPhaseMatrix_coherentDiagPhase`,
    `isMaxOn_sisoChannelGain_diagPhaseMatrix`.
  * Proposed non-diagonal RIS optimal design (`beamforming_design_7`–`beamforming_design_12`) →
    `coherentNonDiagPhase`, `optimalNonDiagPerm`, `optimalDiagAngles`,
    `optimalNonDiagPhaseMatrix`, `sisoChannelGain_optimalNonDiagPhaseMatrix`,
    `isMaxOn_sisoChannelGain_optimalNonDiagPhaseMatrix`.
* $4$-element SISO numerical and matrix examples (`TAMS.tex:300, 406–438`, `permutation_matrix_J`,
  `Theta_example`, `channel_gain_example`) → `example4G`, `example4H`, `example4SortG`,
  `example4SortH`, and associated theorems.

## Formalization notes

* In `TAMS.tex:360` (`beamforming_design_4`) and `TAMS.tex:375` (`beamforming_design_7`), the
  printed right-hand side writes $(\sum_{i=1}^N \dots)^2$ without the outer modulus bars
  $|\sum_{i=1}^N \dots|^2$; we prove the true modulus-squared identity for arbitrary phases,
  agreement with the complex square at coherent phases, and an explicit non-coherent
  counterexample.
* In `TAMS.tex:300`, the conventional angle $\theta_3 = -(\angle[\mathbf{g}]_3 +
  \angle[\mathbf{h}^{\mathrm{H}}]_3)$ is printed as $5\pi/8$ instead of $13\pi/24$ (which
  appears correctly as $\theta_{3,3} = 13\pi/24$ later in the same paragraph), and the
  conventional and proposed amplitude-product sums $31/25 = 1.24$ and $101/50 = 2.02$ are
  misprinted by a factor of $10$ as $12.4$ and $20.2$. We prove both the exact values and the
  discrepancy inequalities.
-/

public section

namespace Papers.arxiv_2203_08184

open Matrix

/-! ### SISO Signal Model, Channel Gain, and Achievable Rate -/

/-- Single-input single-output (SISO) RIS-assisted received signal
$y = \sqrt{P_t}\,\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{g}\,x + n$. -/
noncomputable def sisoReceivedSignal {N : ℕ} (P_t : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) (x n : ℂ) : ℂ :=
  (Real.sqrt P_t : ℂ) * (h_row ⬝ᵥ (Θ *ᵥ g_col)) * x + n

theorem sisoReceivedSignal_def {N : ℕ} (P_t : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) (x n : ℂ) :
    sisoReceivedSignal P_t h_row Θ g_col x n =
      (Real.sqrt P_t : ℂ) * (h_row ⬝ᵥ (Θ *ᵥ g_col)) * x + n := by
  rfl

/-- Specialization of the multi-user MIMO downlink `receivedSignal` to $M = 1$, $K = 1$, unit
beamformer $\mathbf{W} = \mathbf{1}$, and unit power allocation $\lambda_0 = 1$ recovers
`sisoReceivedSignal`. -/
theorem receivedSignal_one_one {N : ℕ} (P_t : ℝ) (H : Matrix (Fin 1) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin 1) ℂ) (x n : Fin 1 → ℂ) :
    receivedSignal P_t H Θ G (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ 1) x n 0 =
      sisoReceivedSignal P_t (H 0) Θ (fun i ↦ G i 0) (x 0) (n 0) := by
  rw [receivedSignal_apply, sisoReceivedSignal_def]
  have hsqrt : sqrtPowerDiagMatrix (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [sqrtPowerDiagMatrix_apply_same]
  rw [hsqrt, Matrix.mul_one, Matrix.mul_one]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Effective cascaded SISO RIS channel gain
$|\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{g}|^2$. -/
noncomputable def sisoChannelGain {N : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) : ℝ :=
  ‖h_row ⬝ᵥ (Θ *ᵥ g_col)‖ ^ 2

theorem sisoChannelGain_def {N : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) :
    sisoChannelGain h_row Θ g_col = ‖h_row ⬝ᵥ (Θ *ᵥ g_col)‖ ^ 2 := by
  rfl

theorem sisoChannelGain_nonneg {N : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) :
    0 ≤ sisoChannelGain h_row Θ g_col := by
  rw [sisoChannelGain_def]
  exact sq_nonneg _

/-- Achievable rate
$R_{\mathrm{SISO}} = \log_2\!\left(1 + \frac{P_t}{\sigma_n^2}
|\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{g}|^2\right)$ of the SISO RIS-assisted link. -/
noncomputable def sisoAchievableRate {N : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) : ℝ :=
  Real.logb 2 (1 + P_t / σ_n ^ 2 * sisoChannelGain h_row Θ g_col)

theorem sisoAchievableRate_def {N : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) :
    sisoAchievableRate P_t σ_n h_row Θ g_col =
      Real.logb 2 (1 + P_t / σ_n ^ 2 * sisoChannelGain h_row Θ g_col) := by
  rfl

/-- For nonnegative transmit power $P_t \ge 0$, the SISO achievable rate is nonnegative. -/
theorem sisoAchievableRate_nonneg {N : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (g_col : Fin N → ℂ) :
    0 ≤ sisoAchievableRate P_t σ_n h_row Θ g_col := by
  rw [sisoAchievableRate_def]
  refine Real.logb_nonneg (by norm_num) ?_
  have hterm : 0 ≤ P_t / σ_n ^ 2 * sisoChannelGain h_row Θ g_col :=
    mul_nonneg (div_nonneg hPt (sq_nonneg σ_n)) (sisoChannelGain_nonneg h_row Θ g_col)
  linarith

/-- Monotonicity of `sisoAchievableRate` in `sisoChannelGain` for $P_t \ge 0$. -/
theorem sisoAchievableRate_le_sisoAchievableRate {N : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row g_col : Fin N → ℂ) {Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ}
    (hgain : sisoChannelGain h_row Θ₁ g_col ≤ sisoChannelGain h_row Θ₂ g_col) :
    sisoAchievableRate P_t σ_n h_row Θ₁ g_col ≤ sisoAchievableRate P_t σ_n h_row Θ₂ g_col := by
  rw [sisoAchievableRate_def, sisoAchievableRate_def]
  have hsnr : 0 ≤ P_t / σ_n ^ 2 := div_nonneg hPt (sq_nonneg σ_n)
  have h1 : 0 < 1 + P_t / σ_n ^ 2 * sisoChannelGain h_row Θ₁ g_col := by
    have : 0 ≤ P_t / σ_n ^ 2 * sisoChannelGain h_row Θ₁ g_col :=
      mul_nonneg hsnr (sisoChannelGain_nonneg h_row Θ₁ g_col)
    linarith
  refine Real.logb_le_logb_of_le (by norm_num) h1 ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left hgain hsnr) 1

/-- Strict equivalence between comparing SISO achievable rates and comparing SISO channel gains
when $P_t > 0$ and $\sigma_n \ne 0$. -/
theorem sisoAchievableRate_le_iff_sisoChannelGain_le {N : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row g_col : Fin N → ℂ)
    (Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ) :
    sisoAchievableRate P_t σ_n h_row Θ₁ g_col ≤ sisoAchievableRate P_t σ_n h_row Θ₂ g_col ↔
      sisoChannelGain h_row Θ₁ g_col ≤ sisoChannelGain h_row Θ₂ g_col := by
  have hsnr : 0 < P_t / σ_n ^ 2 := div_pos hPt (sq_pos_iff.mpr hσ)
  have h1 : 0 < 1 + P_t / σ_n ^ 2 * sisoChannelGain h_row Θ₁ g_col := by
    have : 0 ≤ P_t / σ_n ^ 2 * sisoChannelGain h_row Θ₁ g_col :=
      mul_nonneg hsnr.le (sisoChannelGain_nonneg h_row Θ₁ g_col)
    linarith
  have h2 : 0 < 1 + P_t / σ_n ^ 2 * sisoChannelGain h_row Θ₂ g_col := by
    have : 0 ≤ P_t / σ_n ^ 2 * sisoChannelGain h_row Θ₂ g_col :=
      mul_nonneg hsnr.le (sisoChannelGain_nonneg h_row Θ₂ g_col)
    linarith
  rw [sisoAchievableRate_def, sisoAchievableRate_def,
    Real.logb_le_logb (by norm_num) h1 h2, add_le_add_iff_left, mul_le_mul_iff_right₀ hsnr]

/-- Equivalence of the SISO rate-maximization and channel-gain-maximization problems over any
feasible set `S` when $P_t > 0$ and $\sigma_n \ne 0$. -/
theorem isMaxOn_sisoAchievableRate_iff_sisoChannelGain {N : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row g_col : Fin N → ℂ)
    (S : Set (Matrix (Fin N) (Fin N) ℂ)) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsMaxOn (fun M ↦ sisoAchievableRate P_t σ_n h_row M g_col) S Θ ↔
      IsMaxOn (fun M ↦ sisoChannelGain h_row M g_col) S Θ := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  refine forall₂_congr fun M _ ↦ ?_
  exact sisoAchievableRate_le_iff_sisoChannelGain_le hPt hσ h_row g_col M Θ

/-! ### Phase Wrapping into $[0, 2\pi)$ and Feasible RIS Matrix Families -/

/-- Canonical reduction of a real phase angle $\theta$ modulo $2\pi$ into the half-open interval
$[0, 2\pi)$. -/
noncomputable def phaseWrap2Pi (θ : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 θ

theorem phaseWrap2Pi_def (θ : ℝ) : phaseWrap2Pi θ = toIcoMod Real.two_pi_pos 0 θ := by
  rfl

theorem phaseWrap2Pi_mem_Ico (θ : ℝ) : phaseWrap2Pi θ ∈ Set.Ico 0 (2 * Real.pi) :=
  toIcoMod_mem_Ico' Real.two_pi_pos θ

theorem phaseWrap2Pi_nonneg (θ : ℝ) : 0 ≤ phaseWrap2Pi θ :=
  (phaseWrap2Pi_mem_Ico θ).1

theorem phaseWrap2Pi_lt_two_pi (θ : ℝ) : phaseWrap2Pi θ < 2 * Real.pi :=
  (phaseWrap2Pi_mem_Ico θ).2

theorem phaseWrap2Pi_eq_iff {θ ψ : ℝ} :
    phaseWrap2Pi θ = ψ ↔
      ψ ∈ Set.Ico 0 (2 * Real.pi) ∧ ∃ k : ℤ, θ = ψ + k • (2 * Real.pi) := by
  simpa [phaseWrap2Pi_def, zero_add] using
    (toIcoMod_eq_iff (hp := Real.two_pi_pos) (a := (0 : ℝ)) (b := θ) (c := ψ))

@[simp]
theorem phaseWrap2Pi_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    phaseWrap2Pi θ = θ :=
  phaseWrap2Pi_eq_iff.mpr ⟨hθ, 0, by simp⟩

/-- Wrapping an angle into $[0, 2\pi)$ preserves the complex phase factor $e^{j\theta}$. -/
@[simp]
theorem exp_I_mul_phaseWrap2Pi (θ : ℝ) :
    Complex.exp (Complex.I * (phaseWrap2Pi θ : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [phaseWrap2Pi_def, toIcoMod, mul_comm Complex.I, mul_comm Complex.I]
  have hper := Complex.exp_mul_I_periodic.sub_zsmul_eq
    (toIcoDiv Real.two_pi_pos 0 θ) (x := (θ : ℂ))
  push_cast
  simpa [zsmul_eq_mul] using hper

/-- Wrapping the phase vector into $[0, 2\pi)$ leaves `diagPhaseMatrix` invariant. -/
@[simp]
theorem diagPhaseMatrix_phaseWrap2Pi {N : ℕ} (θ : Fin N → ℝ) :
    diagPhaseMatrix (fun i ↦ phaseWrap2Pi (θ i)) = diagPhaseMatrix θ := by
  ext r c
  by_cases hrc : r = c
  · subst hrc
    simp [diagPhaseMatrix_apply_same]
  · simp [diagPhaseMatrix_apply_of_ne _ hrc]

/-- Wrapping the phase vector into $[0, 2\pi)$ leaves `nonDiagPhaseMatrix` invariant. -/
@[simp]
theorem nonDiagPhaseMatrix_phaseWrap2Pi {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    nonDiagPhaseMatrix σ (fun i ↦ phaseWrap2Pi (θ i)) = nonDiagPhaseMatrix σ θ := by
  ext r c
  simp [nonDiagPhaseMatrix_apply]

/-- Feasible set of conventional diagonal RIS phase shift matrices satisfying
$0 \le \theta_i < 2\pi$ for all $i$. -/
def diagPhaseMatrices (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {Θ | ∃ θ : Fin N → ℝ, (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = diagPhaseMatrix θ}

theorem diagPhaseMatrices_def (N : ℕ) :
    diagPhaseMatrices N =
      {Θ | ∃ θ : Fin N → ℝ, (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = diagPhaseMatrix θ} := by
  rfl

@[simp]
theorem mem_diagPhaseMatrices_iff {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ} :
    Θ ∈ diagPhaseMatrices N ↔
      ∃ θ : Fin N → ℝ, (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = diagPhaseMatrix θ := by
  rfl

/-- Every `diagPhaseMatrix θ` belongs to the $[0, 2\pi)$-constrained feasible set
`diagPhaseMatrices N`. -/
theorem diagPhaseMatrix_mem_diagPhaseMatrices {N : ℕ} (θ : Fin N → ℝ) :
    diagPhaseMatrix θ ∈ diagPhaseMatrices N :=
  ⟨fun i ↦ phaseWrap2Pi (θ i), fun i ↦ phaseWrap2Pi_mem_Ico (θ i),
    (diagPhaseMatrix_phaseWrap2Pi θ).symm⟩

/-- Feasible set of proposed non-diagonal RIS phase shift matrices satisfying
$0 \le \theta_{\mathcal{M}(i), i} < 2\pi$ for all $i$. -/
def nonDiagPhaseMatrices (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {Θ | ∃ (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ),
    (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = nonDiagPhaseMatrix σ θ}

theorem nonDiagPhaseMatrices_def (N : ℕ) :
    nonDiagPhaseMatrices N =
      {Θ | ∃ (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ),
        (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = nonDiagPhaseMatrix σ θ} := by
  rfl

@[simp]
theorem mem_nonDiagPhaseMatrices_iff {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ} :
    Θ ∈ nonDiagPhaseMatrices N ↔
      ∃ (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ),
        (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = nonDiagPhaseMatrix σ θ := by
  rfl

/-- Every `nonDiagPhaseMatrix σ θ` belongs to the $[0, 2\pi)$-constrained feasible set
`nonDiagPhaseMatrices N`. -/
theorem nonDiagPhaseMatrix_mem_nonDiagPhaseMatrices {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    nonDiagPhaseMatrix σ θ ∈ nonDiagPhaseMatrices N :=
  ⟨σ, fun i ↦ phaseWrap2Pi (θ i), fun i ↦ phaseWrap2Pi_mem_Ico (θ i),
    (nonDiagPhaseMatrix_phaseWrap2Pi σ θ).symm⟩

theorem diagPhaseMatrices_subset_nonDiagPhaseMatrices (N : ℕ) :
    diagPhaseMatrices N ⊆ nonDiagPhaseMatrices N := by
  rintro _ ⟨θ, hθ, rfl⟩
  exact ⟨1, θ, hθ, (nonDiagPhaseMatrix_one θ).symm⟩

/-! ### Conventional Diagonal RIS Optimal Beamforming -/

/-- Closed-form coherent phase shift design
$\theta_i = -(\angle[\mathbf{h}^{\mathrm{H}}]_i + \angle[\mathbf{g}]_i)$ for the conventional
diagonal RIS architecture. -/
noncomputable def coherentDiagPhase {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) : ℝ :=
  -(Complex.arg (h_row i) + Complex.arg (g_col i))

theorem coherentDiagPhase_def {N : ℕ} (h_row g_col : Fin N → ℂ) :
    coherentDiagPhase h_row g_col =
      fun i ↦ -(Complex.arg (h_row i) + Complex.arg (g_col i)) := by
  rfl

@[simp]
theorem coherentDiagPhase_apply {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    coherentDiagPhase h_row g_col i = -(Complex.arg (h_row i) + Complex.arg (g_col i)) := by
  rfl

/-- The $[0, 2\pi)$-wrapped conventional coherent phase shift design. -/
noncomputable def coherentDiagPhaseWrapped {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) : ℝ :=
  phaseWrap2Pi (coherentDiagPhase h_row g_col i)

theorem coherentDiagPhaseWrapped_def {N : ℕ} (h_row g_col : Fin N → ℂ) :
    coherentDiagPhaseWrapped h_row g_col =
      fun i ↦ phaseWrap2Pi (coherentDiagPhase h_row g_col i) := by
  rfl

@[simp]
theorem coherentDiagPhaseWrapped_apply {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    coherentDiagPhaseWrapped h_row g_col i = phaseWrap2Pi (coherentDiagPhase h_row g_col i) := by
  rfl

theorem coherentDiagPhaseWrapped_mem_Ico {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    coherentDiagPhaseWrapped h_row g_col i ∈ Set.Ico 0 (2 * Real.pi) :=
  phaseWrap2Pi_mem_Ico _

@[simp]
theorem diagPhaseMatrix_coherentDiagPhaseWrapped {N : ℕ} (h_row g_col : Fin N → ℂ) :
    diagPhaseMatrix (coherentDiagPhaseWrapped h_row g_col) =
      diagPhaseMatrix (coherentDiagPhase h_row g_col) :=
  diagPhaseMatrix_phaseWrap2Pi _

/-- Exact modulus-squared expression for the conventional diagonal RIS channel gain. -/
theorem sisoChannelGain_diagPhaseMatrix_eq_norm_sq {N : ℕ}
    (h_row g_col : Fin N → ℂ) (θ : Fin N → ℝ) :
    sisoChannelGain h_row (diagPhaseMatrix θ) g_col =
      ‖∑ i : Fin N, h_row i * g_col i * Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2 := by
  rw [sisoChannelGain_def, dotProduct_diagPhaseMatrix_mulVec]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Complex triangle inequality upper bound on the conventional diagonal RIS cascaded channel
amplitude. -/
theorem norm_dotProduct_diagPhaseMatrix_mulVec_le {N : ℕ}
    (h_row g_col : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖h_row ⬝ᵥ (diagPhaseMatrix θ *ᵥ g_col)‖ ≤ ∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖ := by
  rw [dotProduct_diagPhaseMatrix_mulVec]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Triangle inequality upper bound on the conventional diagonal RIS SISO channel gain. -/
theorem sisoChannelGain_diagPhaseMatrix_le {N : ℕ} (h_row g_col : Fin N → ℂ) (θ : Fin N → ℝ) :
    sisoChannelGain h_row (diagPhaseMatrix θ) g_col ≤
      (∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖) ^ 2 := by
  rw [sisoChannelGain_def]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_dotProduct_diagPhaseMatrix_mulVec_le h_row g_col θ) 2

/-- Coherent signal alignment for the conventional diagonal RIS at `coherentDiagPhase`. -/
theorem dotProduct_diagPhaseMatrix_coherentDiagPhase {N : ℕ} (h_row g_col : Fin N → ℂ) :
    h_row ⬝ᵥ (diagPhaseMatrix (coherentDiagPhase h_row g_col) *ᵥ g_col) =
      ((∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖ : ℝ) : ℂ) := by
  rw [dotProduct_diagPhaseMatrix_mulVec_polar, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : coherentDiagPhase h_row g_col i +
      Complex.arg (h_row i) + Complex.arg (g_col i) = 0 := by
    rw [coherentDiagPhase_apply]
    ring
  rw [hzero]
  simp

/-- Closed-form maximum SISO channel gain of the conventional diagonal RIS at `coherentDiagPhase`.
-/
theorem sisoChannelGain_diagPhaseMatrix_coherentDiagPhase {N : ℕ} (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (diagPhaseMatrix (coherentDiagPhase h_row g_col)) g_col =
      (∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖) ^ 2 := by
  rw [sisoChannelGain_def, dotProduct_diagPhaseMatrix_coherentDiagPhase, Complex.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Path-loss factored expression for the maximum SISO channel gain of the conventional diagonal
RIS with normalized amplitudes $a_i = |[\mathbf{g}]_i|/\sqrt{\varrho_t}$ and
$b_i = |[\mathbf{h}^{\mathrm{H}}]_i|/\sqrt{\varrho_r}$. -/
theorem sisoChannelGain_diagPhaseMatrix_coherentDiagPhase_pathLoss {N : ℕ}
    {ϱ_t ϱ_r : ℝ} (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (diagPhaseMatrix (coherentDiagPhase h_row g_col)) g_col =
      ϱ_t * ϱ_r *
        (∑ i : Fin N, (‖g_col i‖ / Real.sqrt ϱ_t) * (‖h_row i‖ / Real.sqrt ϱ_r)) ^ 2 := by
  rw [sisoChannelGain_diagPhaseMatrix_coherentDiagPhase]
  have hsq : Real.sqrt ϱ_t ^ 2 = ϱ_t := Real.sq_sqrt hϱt.le
  have hsr : Real.sqrt ϱ_r ^ 2 = ϱ_r := Real.sq_sqrt hϱr.le
  have ht0 : Real.sqrt ϱ_t ≠ 0 := (Real.sqrt_pos.mpr hϱt).ne'
  have hr0 : Real.sqrt ϱ_r ≠ 0 := (Real.sqrt_pos.mpr hϱr).ne'
  have hsum :
      ∑ i : Fin N, (‖g_col i‖ / Real.sqrt ϱ_t) * (‖h_row i‖ / Real.sqrt ϱ_r) =
        (∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖) / (Real.sqrt ϱ_t * Real.sqrt ϱ_r) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [ht0, hr0]
  rw [hsum, div_pow, mul_pow, hsq, hsr]
  field_simp [hϱt.ne', hϱr.ne']

/-- Global optimality of `coherentDiagPhase` over all phase vectors $\theta \in \mathbb{R}^N$. -/
theorem isMaxOn_sisoChannelGain_diagPhaseMatrix {N : ℕ} (h_row g_col : Fin N → ℂ) :
    IsMaxOn (fun θ : Fin N → ℝ ↦ sisoChannelGain h_row (diagPhaseMatrix θ) g_col)
      Set.univ (coherentDiagPhase h_row g_col) := by
  intro θ _
  exact (sisoChannelGain_diagPhaseMatrix_le h_row g_col θ).trans_eq
    (sisoChannelGain_diagPhaseMatrix_coherentDiagPhase h_row g_col).symm

/-- Global optimality of `diagPhaseMatrix (coherentDiagPhaseWrapped h_row g_col)` over the
$[0, 2\pi)$-constrained diagonal RIS feasible set `diagPhaseMatrices N`. -/
theorem isMaxOn_sisoChannelGain_diagPhaseMatrices {N : ℕ} (h_row g_col : Fin N → ℂ) :
    IsMaxOn (fun Θ ↦ sisoChannelGain h_row Θ g_col)
      (diagPhaseMatrices N) (diagPhaseMatrix (coherentDiagPhaseWrapped h_row g_col)) := by
  rintro Θ ⟨θ, _, rfl⟩
  rw [diagPhaseMatrix_coherentDiagPhaseWrapped]
  exact isMaxOn_sisoChannelGain_diagPhaseMatrix h_row g_col (Set.mem_univ θ)

/-- Rate optimality of `diagPhaseMatrix (coherentDiagPhaseWrapped h_row g_col)` over
`diagPhaseMatrices N` for $P_t > 0$ and $\sigma_n \ne 0$. -/
theorem isMaxOn_sisoAchievableRate_diagPhaseMatrices {N : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row g_col : Fin N → ℂ) :
    IsMaxOn (fun Θ ↦ sisoAchievableRate P_t σ_n h_row Θ g_col)
      (diagPhaseMatrices N) (diagPhaseMatrix (coherentDiagPhaseWrapped h_row g_col)) :=
  (isMaxOn_sisoAchievableRate_iff_sisoChannelGain hPt hσ h_row g_col
    (diagPhaseMatrices N) _).mpr (isMaxOn_sisoChannelGain_diagPhaseMatrices h_row g_col)

/-- At `coherentDiagPhase`, the complex square of the conventional RIS channel sum agrees with
the real channel gain cast to `ℂ`. -/
theorem complex_sq_diagPhaseMatrix_coherentDiagPhase_eq {N : ℕ} (h_row g_col : Fin N → ℂ) :
    (∑ i : Fin N,
      h_row i * g_col i * Complex.exp (Complex.I * (coherentDiagPhase h_row g_col i : ℂ))) ^ 2 =
      (sisoChannelGain h_row (diagPhaseMatrix (coherentDiagPhase h_row g_col)) g_col : ℂ) := by
  have hsum :
      ∑ i : Fin N,
        h_row i * g_col i * Complex.exp (Complex.I * (coherentDiagPhase h_row g_col i : ℂ)) =
        ((∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖ : ℝ) : ℂ) := by
    rw [← dotProduct_diagPhaseMatrix_coherentDiagPhase h_row g_col,
      dotProduct_diagPhaseMatrix_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, sisoChannelGain_diagPhaseMatrix_coherentDiagPhase]
  norm_cast

/-- Counterexample showing that omitting the outer modulus bars on the conventional RIS sum fails
for non-coherent phases, where $(\sum_i h_i g_i e^{j\theta_i})^2$ can be strictly non-real and
unequal to $|\mathbf{h}^{\mathrm{H}}\overline{\mathbf{\Theta}}\mathbf{g}|^2$. -/
theorem exists_not_complex_sq_eq_sisoChannelGain_diagPhaseMatrix :
    ∃ (h_row g_col : Fin 1 → ℂ) (θ : Fin 1 → ℝ),
      (∑ i : Fin 1, h_row i * g_col i * Complex.exp (Complex.I * (θ i : ℂ))) ^ 2 ≠
        (sisoChannelGain h_row (diagPhaseMatrix θ) g_col : ℂ) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Real.pi / 4, ?_⟩
  have hsum :
      (∑ i : Fin 1, (1 : ℂ) * 1 * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ 2 =
        Complex.I := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      one_mul, ← Complex.exp_nat_mul]
    push_cast
    have hexp :
        (2 : ℂ) * (Complex.I * ((Real.pi : ℂ) / 4)) = (Real.pi : ℂ) / 2 * Complex.I := by
      ring
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  rw [hsum]
  intro heq
  have him := congrArg Complex.im heq
  simp at him

/-! ### Proposed Non-Diagonal RIS Optimal Beamforming -/

/-- Coherent phase shifts
$\theta_{\mathcal{M}(i), i} = -(\angle[\mathbf{h}^{\mathrm{H}}]_{\mathcal{M}(i)} +
\angle[\mathbf{g}]_i)$ for a prescribed non-diagonal RIS routing permutation
$\sigma : \mathrm{Fin}\,N \simeq \mathrm{Fin}\,N$. -/
noncomputable def coherentNonDiagPhase {N : ℕ} (σ : Equiv.Perm (Fin N))
    (h_row g_col : Fin N → ℂ) (i : Fin N) : ℝ :=
  -(Complex.arg (h_row (σ i)) + Complex.arg (g_col i))

theorem coherentNonDiagPhase_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (h_row g_col : Fin N → ℂ) :
    coherentNonDiagPhase σ h_row g_col =
      fun i ↦ -(Complex.arg (h_row (σ i)) + Complex.arg (g_col i)) := by
  rfl

@[simp]
theorem coherentNonDiagPhase_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (h_row g_col : Fin N → ℂ) (i : Fin N) :
    coherentNonDiagPhase σ h_row g_col i =
      -(Complex.arg (h_row (σ i)) + Complex.arg (g_col i)) := by
  rfl

/-- The $[0, 2\pi)$-wrapped coherent phase shifts for a non-diagonal RIS permutation $\sigma$. -/
noncomputable def coherentNonDiagPhaseWrapped {N : ℕ} (σ : Equiv.Perm (Fin N))
    (h_row g_col : Fin N → ℂ) (i : Fin N) : ℝ :=
  phaseWrap2Pi (coherentNonDiagPhase σ h_row g_col i)

theorem coherentNonDiagPhaseWrapped_def {N : ℕ} (σ : Equiv.Perm (Fin N))
    (h_row g_col : Fin N → ℂ) :
    coherentNonDiagPhaseWrapped σ h_row g_col =
      fun i ↦ phaseWrap2Pi (coherentNonDiagPhase σ h_row g_col i) := by
  rfl

@[simp]
theorem coherentNonDiagPhaseWrapped_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (h_row g_col : Fin N → ℂ) (i : Fin N) :
    coherentNonDiagPhaseWrapped σ h_row g_col i =
      phaseWrap2Pi (coherentNonDiagPhase σ h_row g_col i) := by
  rfl

theorem coherentNonDiagPhaseWrapped_mem_Ico {N : ℕ} (σ : Equiv.Perm (Fin N))
    (h_row g_col : Fin N → ℂ) (i : Fin N) :
    coherentNonDiagPhaseWrapped σ h_row g_col i ∈ Set.Ico 0 (2 * Real.pi) :=
  phaseWrap2Pi_mem_Ico _

@[simp]
theorem nonDiagPhaseMatrix_coherentNonDiagPhaseWrapped {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (h_row g_col : Fin N → ℂ) :
    nonDiagPhaseMatrix σ (coherentNonDiagPhaseWrapped σ h_row g_col) =
      nonDiagPhaseMatrix σ (coherentNonDiagPhase σ h_row g_col) :=
  nonDiagPhaseMatrix_phaseWrap2Pi σ _

/-- Polar magnitude-and-phase expansion of the cascaded SISO channel under a non-diagonal RIS
phase shift matrix. -/
theorem dotProduct_nonDiagPhaseMatrix_mulVec_polar {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    h_row ⬝ᵥ (nonDiagPhaseMatrix σ θ *ᵥ g_col) =
      ∑ i : Fin N, (‖h_row (σ i)‖ : ℂ) * (‖g_col i‖ : ℂ) *
        Complex.exp (Complex.I *
          ((θ i + Complex.arg (h_row (σ i)) + Complex.arg (g_col i) : ℝ) : ℂ)) := by
  rw [dotProduct_nonDiagPhaseMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh :
      h_row (σ i) =
        (‖h_row (σ i)‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg (h_row (σ i)) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hg :
      g_col i = (‖g_col i‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg (g_col i) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [hh, hg]
  have hexp :
      Complex.exp (Complex.I *
          ((θ i + Complex.arg (h_row (σ i)) + Complex.arg (g_col i) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ i : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (h_row (σ i)) : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (g_col i) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Exact modulus-squared expression for the non-diagonal RIS SISO channel gain. -/
theorem sisoChannelGain_nonDiagPhaseMatrix_eq_norm_sq {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (nonDiagPhaseMatrix σ θ) g_col =
      ‖∑ i : Fin N, h_row (σ i) * g_col i * Complex.exp (Complex.I * (θ i : ℂ))‖ ^ 2 := by
  rw [sisoChannelGain_def, dotProduct_nonDiagPhaseMatrix_mulVec]

/-- Complex triangle inequality upper bound on the non-diagonal RIS cascaded channel amplitude for
a fixed permutation $\sigma$. -/
theorem norm_dotProduct_nonDiagPhaseMatrix_mulVec_le {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    ‖h_row ⬝ᵥ (nonDiagPhaseMatrix σ θ *ᵥ g_col)‖ ≤ ∑ i : Fin N, ‖h_row (σ i)‖ * ‖g_col i‖ := by
  rw [dotProduct_nonDiagPhaseMatrix_mulVec]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Fixed-permutation upper bound on the non-diagonal RIS SISO channel gain. -/
theorem sisoChannelGain_nonDiagPhaseMatrix_le {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (nonDiagPhaseMatrix σ θ) g_col ≤
      (∑ i : Fin N, ‖h_row (σ i)‖ * ‖g_col i‖) ^ 2 := by
  rw [sisoChannelGain_def]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_dotProduct_nonDiagPhaseMatrix_mulVec_le σ θ h_row g_col) 2

/-- Coherent signal alignment for a fixed routing permutation $\sigma$ at `coherentNonDiagPhase`.
-/
theorem dotProduct_nonDiagPhaseMatrix_coherentNonDiagPhase {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (h_row g_col : Fin N → ℂ) :
    h_row ⬝ᵥ (nonDiagPhaseMatrix σ (coherentNonDiagPhase σ h_row g_col) *ᵥ g_col) =
      ((∑ i : Fin N, ‖h_row (σ i)‖ * ‖g_col i‖ : ℝ) : ℂ) := by
  rw [dotProduct_nonDiagPhaseMatrix_mulVec_polar, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : coherentNonDiagPhase σ h_row g_col i +
      Complex.arg (h_row (σ i)) + Complex.arg (g_col i) = 0 := by
    rw [coherentNonDiagPhase_apply]
    ring
  rw [hzero]
  simp

/-- Fixed-permutation maximum SISO channel gain achieved by `coherentNonDiagPhase`. -/
theorem sisoChannelGain_nonDiagPhaseMatrix_coherentNonDiagPhase {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (nonDiagPhaseMatrix σ (coherentNonDiagPhase σ h_row g_col)) g_col =
      (∑ i : Fin N, ‖h_row (σ i)‖ * ‖g_col i‖) ^ 2 := by
  rw [sisoChannelGain_def, dotProduct_nonDiagPhaseMatrix_coherentNonDiagPhase,
    Complex.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At `coherentNonDiagPhase`, the complex square of the non-diagonal RIS channel sum agrees with
the real channel gain cast to `ℂ`. -/
theorem complex_sq_nonDiagPhaseMatrix_coherentNonDiagPhase_eq {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (h_row g_col : Fin N → ℂ) :
    (∑ i : Fin N, h_row (σ i) * g_col i *
        Complex.exp (Complex.I * (coherentNonDiagPhase σ h_row g_col i : ℂ))) ^ 2 =
      (sisoChannelGain h_row
        (nonDiagPhaseMatrix σ (coherentNonDiagPhase σ h_row g_col)) g_col : ℂ) := by
  have hsum :
      ∑ i : Fin N, h_row (σ i) * g_col i *
          Complex.exp (Complex.I * (coherentNonDiagPhase σ h_row g_col i : ℂ)) =
        ((∑ i : Fin N, ‖h_row (σ i)‖ * ‖g_col i‖ : ℝ) : ℂ) := by
    rw [← dotProduct_nonDiagPhaseMatrix_coherentNonDiagPhase σ h_row g_col,
      dotProduct_nonDiagPhaseMatrix_mulVec]
  rw [hsum, sisoChannelGain_nonDiagPhaseMatrix_coherentNonDiagPhase]
  norm_cast

/-- Counterexample showing that omitting the outer modulus bars on the non-diagonal RIS sum fails
for non-coherent phases. -/
theorem exists_not_complex_sq_eq_sisoChannelGain_nonDiagPhaseMatrix :
    ∃ (σ : Equiv.Perm (Fin 1)) (h_row g_col : Fin 1 → ℂ) (θ : Fin 1 → ℝ),
      (∑ i : Fin 1, h_row (σ i) * g_col i * Complex.exp (Complex.I * (θ i : ℂ))) ^ 2 ≠
        (sisoChannelGain h_row (nonDiagPhaseMatrix σ θ) g_col : ℂ) := by
  obtain ⟨h_row, g_col, θ, hne⟩ := exists_not_complex_sq_eq_sisoChannelGain_diagPhaseMatrix
  refine ⟨1, h_row, g_col, θ, ?_⟩
  simpa [nonDiagPhaseMatrix_one] using hne

/-- Fixed-permutation optimality of `coherentNonDiagPhase` over all phase vectors
$\theta \in \mathbb{R}^N$. -/
theorem isMaxOn_sisoChannelGain_nonDiagPhaseMatrix_fixedPerm {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (h_row g_col : Fin N → ℂ) :
    IsMaxOn (fun θ : Fin N → ℝ ↦ sisoChannelGain h_row (nonDiagPhaseMatrix σ θ) g_col)
      Set.univ (coherentNonDiagPhase σ h_row g_col) := by
  intro θ _
  exact (sisoChannelGain_nonDiagPhaseMatrix_le σ θ h_row g_col).trans_eq
    (sisoChannelGain_nonDiagPhaseMatrix_coherentNonDiagPhase σ h_row g_col).symm

/-- Optimal non-diagonal RIS routing permutation
$\mathcal{M}_{\mathrm{opt}} = \sigma_r \circ \sigma_t^{-1}$, pairing the $k$-th smallest
entry modulus of $\mathbf{g}$ with the $k$-th smallest entry modulus of $\mathbf{h}^{\mathrm{H}}$.
-/
noncomputable def optimalNonDiagPerm {N : ℕ} (h_row g_col : Fin N → ℂ) : Equiv.Perm (Fin N) :=
  Tuple.sort (fun i ↦ ‖h_row i‖) * (Tuple.sort fun i ↦ ‖g_col i‖)⁻¹

theorem optimalNonDiagPerm_def {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPerm h_row g_col =
      Tuple.sort (fun i ↦ ‖h_row i‖) * (Tuple.sort fun i ↦ ‖g_col i‖)⁻¹ := by
  rfl

theorem optimalNonDiagPerm_apply {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    optimalNonDiagPerm h_row g_col i =
      Tuple.sort (fun j ↦ ‖h_row j‖) ((Tuple.sort fun j ↦ ‖g_col j‖)⁻¹ i) := by
  rfl

/-- Diagonal phase vector $\mathbf{\bar{\Theta}}$ in the factorized optimal non-diagonal RIS
decomposition $\mathbf{J}_r \mathbf{\bar{\Theta}} \mathbf{J}_t$, coherently aligning
$\mathbf{h}^{\mathrm{H}}\mathbf{J}_r$ and $\mathbf{J}_t\mathbf{g}$. -/
noncomputable def optimalDiagAngles {N : ℕ} (h_row g_col : Fin N → ℂ) : Fin N → ℝ :=
  coherentDiagPhase
    (h_row ᵥ* sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖))
    (sortLeftPermMatrix (Tuple.sort fun i ↦ ‖g_col i‖) *ᵥ g_col)

theorem optimalDiagAngles_def {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalDiagAngles h_row g_col =
      coherentDiagPhase
        (h_row ᵥ* sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖))
        (sortLeftPermMatrix (Tuple.sort fun i ↦ ‖g_col i‖) *ᵥ g_col) := by
  rfl

@[simp]
theorem optimalDiagAngles_apply {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    optimalDiagAngles h_row g_col i =
      -(Complex.arg (h_row (Tuple.sort (fun j ↦ ‖h_row j‖) i)) +
        Complex.arg (g_col (Tuple.sort (fun j ↦ ‖g_col j‖) i))) := by
  rw [optimalDiagAngles_def, coherentDiagPhase_apply, vecMul_sortRightPermMatrix,
    sortLeftPermMatrix_mulVec]
  rfl

/-- The $[0, 2\pi)$-wrapped diagonal phase angles for the factorized optimal non-diagonal RIS
matrix. -/
noncomputable def optimalDiagAnglesWrapped {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) : ℝ :=
  phaseWrap2Pi (optimalDiagAngles h_row g_col i)

theorem optimalDiagAnglesWrapped_def {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalDiagAnglesWrapped h_row g_col =
      fun i ↦ phaseWrap2Pi (optimalDiagAngles h_row g_col i) := by
  rfl

@[simp]
theorem optimalDiagAnglesWrapped_apply {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    optimalDiagAnglesWrapped h_row g_col i = phaseWrap2Pi (optimalDiagAngles h_row g_col i) := by
  rfl

theorem optimalDiagAnglesWrapped_mem_Ico {N : ℕ} (h_row g_col : Fin N → ℂ) (i : Fin N) :
    optimalDiagAnglesWrapped h_row g_col i ∈ Set.Ico 0 (2 * Real.pi) :=
  phaseWrap2Pi_mem_Ico _

/-- Optimal non-diagonal RIS phase shift matrix
$\widetilde{\mathbf{\Theta}}_{\mathrm{opt}} = \mathbf{J}_r \overline{\mathbf{\Theta}}
\mathbf{J}_t$ maximizing the SISO channel gain and achievable rate. -/
noncomputable def optimalNonDiagPhaseMatrix {N : ℕ} (h_row g_col : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖) *
    diagPhaseMatrix (optimalDiagAngles h_row g_col) *
    sortLeftPermMatrix (Tuple.sort fun i ↦ ‖g_col i‖)

theorem optimalNonDiagPhaseMatrix_def {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPhaseMatrix h_row g_col =
      sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖) *
        diagPhaseMatrix (optimalDiagAngles h_row g_col) *
        sortLeftPermMatrix (Tuple.sort fun i ↦ ‖g_col i‖) := by
  rfl

/-- Composing `optimalDiagAngles` with $\sigma_t^{-1}$ yields `coherentNonDiagPhase` for
`optimalNonDiagPerm`. -/
theorem optimalDiagAngles_comp_inv {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalDiagAngles h_row g_col ∘ ⇑(Tuple.sort fun i ↦ ‖g_col i‖)⁻¹ =
      coherentNonDiagPhase (optimalNonDiagPerm h_row g_col) h_row g_col := by
  ext i
  rw [Function.comp_apply, optimalDiagAngles_apply, coherentNonDiagPhase_apply,
    optimalNonDiagPerm_apply]
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Equivalence between the factorized optimal non-diagonal RIS matrix
$\mathbf{J}_r \overline{\mathbf{\Theta}} \mathbf{J}_t$ and the explicit permutation-routed
matrix `nonDiagPhaseMatrix`. -/
theorem optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPhaseMatrix h_row g_col =
      nonDiagPhaseMatrix (optimalNonDiagPerm h_row g_col)
        (coherentNonDiagPhase (optimalNonDiagPerm h_row g_col) h_row g_col) := by
  rw [optimalNonDiagPhaseMatrix_def,
    sortRightPermMatrix_mul_diagPhaseMatrix_mul_sortLeftPermMatrix,
    optimalDiagAngles_comp_inv, optimalNonDiagPerm_def]

/-- Wrapped factorized representation of `optimalNonDiagPhaseMatrix` with diagonal phase angles
in $[0, 2\pi)$. -/
theorem optimalNonDiagPhaseMatrix_eq_wrapped_factorized {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPhaseMatrix h_row g_col =
      sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖) *
        diagPhaseMatrix (optimalDiagAnglesWrapped h_row g_col) *
        sortLeftPermMatrix (Tuple.sort fun i ↦ ‖g_col i‖) := by
  rw [optimalNonDiagPhaseMatrix_def, optimalDiagAnglesWrapped_def, diagPhaseMatrix_phaseWrap2Pi]

/-- Cascaded SISO channel expansion for a permutation-diagonal-permutation matrix
$\mathbf{J}_r \overline{\mathbf{\Theta}} \mathbf{J}_t$:
$\mathbf{h}^{\mathrm{H}} (\mathbf{J}_r \overline{\mathbf{\Theta}} \mathbf{J}_t) \mathbf{g} =
\sum_{k=0}^{N-1} [\mathbf{h}^{\mathrm{H}}]_{\sigma_r(k)}\, e^{j\theta_k}\,
[\mathbf{g}]_{\sigma_t(k)}$. -/
theorem dotProduct_sortRight_diag_sortLeft_mulVec {N : ℕ}
    (σ_r σ_t : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    h_row ⬝ᵥ
        ((sortRightPermMatrix σ_r * diagPhaseMatrix θ * sortLeftPermMatrix σ_t) *ᵥ g_col) =
      ∑ k : Fin N, h_row (σ_r k) * Complex.exp (Complex.I * (θ k : ℂ)) * g_col (σ_t k) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_mulVec, vecMul_sortRightPermMatrix, sortLeftPermMatrix_mulVec,
    dotProduct_diagPhaseMatrix_mulVec]
  rfl

/-- Wrapped representation of `optimalNonDiagPhaseMatrix` with all phase angles in $[0, 2\pi)$. -/
theorem optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix_wrapped {N : ℕ}
    (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPhaseMatrix h_row g_col =
      nonDiagPhaseMatrix (optimalNonDiagPerm h_row g_col)
        (coherentNonDiagPhaseWrapped (optimalNonDiagPerm h_row g_col) h_row g_col) := by
  rw [optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix,
    nonDiagPhaseMatrix_coherentNonDiagPhaseWrapped]

/-- The optimal non-diagonal phase shift matrix is unitary. -/
theorem optimalNonDiagPhaseMatrix_mem_unitaryGroup {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPhaseMatrix h_row g_col ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix]
  exact nonDiagPhaseMatrix_mem_unitaryGroup _ _

/-- The optimal non-diagonal phase shift matrix lies in the $[0, 2\pi)$-constrained feasible set
`nonDiagPhaseMatrices N`. -/
theorem optimalNonDiagPhaseMatrix_mem_nonDiagPhaseMatrices {N : ℕ} (h_row g_col : Fin N → ℂ) :
    optimalNonDiagPhaseMatrix h_row g_col ∈ nonDiagPhaseMatrices N := by
  rw [optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix]
  exact nonDiagPhaseMatrix_mem_nonDiagPhaseMatrices _ _

/-- Exact SISO channel gain achieved by `optimalNonDiagPhaseMatrix` in terms of sorted modulus
order statistics:
$|\mathbf{h}^{\mathrm{H}}\widetilde{\mathbf{\Theta}}_{\mathrm{opt}}\mathbf{g}|^2 =
\left(\sum_{k=0}^{N-1} a_{(k)} b_{(k)}\right)^2$. -/
theorem sisoChannelGain_optimalNonDiagPhaseMatrix {N : ℕ} (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col =
      (∑ k : Fin N, TauCeti.orderStatistic k (fun i ↦ ‖g_col i‖) *
        TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖)) ^ 2 := by
  rw [optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix,
    sisoChannelGain_nonDiagPhaseMatrix_coherentNonDiagPhase]
  congr 1
  let σ_t := Tuple.sort fun i ↦ ‖g_col i‖
  let σ_r := Tuple.sort fun i ↦ ‖h_row i‖
  rw [← Equiv.sum_comp σ_t]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [optimalNonDiagPerm_apply]
  change ‖h_row (σ_r (σ_t⁻¹ (σ_t k)))‖ * ‖g_col (σ_t k)‖ =
    TauCeti.orderStatistic k (fun i ↦ ‖g_col i‖) *
      TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖)
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, TauCeti.orderStatistic_def]
  rw [mul_comm]

/-- Path-loss factored expression for the optimal non-diagonal RIS channel gain using normalized
order statistics $a_{(k)}$ and $b_{(k)}$. -/
theorem sisoChannelGain_optimalNonDiagPhaseMatrix_pathLoss {N : ℕ}
    {ϱ_t ϱ_r : ℝ} (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col =
      ϱ_t * ϱ_r * (∑ k : Fin N,
        TauCeti.orderStatistic k (fun i ↦ ‖g_col i‖ / Real.sqrt ϱ_t) *
        TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖ / Real.sqrt ϱ_r)) ^ 2 := by
  rw [sisoChannelGain_optimalNonDiagPhaseMatrix]
  have hmt : Monotone (fun x : ℝ ↦ x / Real.sqrt ϱ_t) :=
    fun x y hxy ↦ div_le_div_of_nonneg_right hxy (Real.sqrt_nonneg _)
  have hmr : Monotone (fun x : ℝ ↦ x / Real.sqrt ϱ_r) :=
    fun x y hxy ↦ div_le_div_of_nonneg_right hxy (Real.sqrt_nonneg _)
  have ht0 : Real.sqrt ϱ_t ≠ 0 := (Real.sqrt_pos.mpr hϱt).ne'
  have hr0 : Real.sqrt ϱ_r ≠ 0 := (Real.sqrt_pos.mpr hϱr).ne'
  have hsum :
      ∑ k : Fin N,
          TauCeti.orderStatistic k (fun i ↦ ‖g_col i‖ / Real.sqrt ϱ_t) *
          TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖ / Real.sqrt ϱ_r) =
        (∑ k : Fin N, TauCeti.orderStatistic k (fun i ↦ ‖g_col i‖) *
          TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖)) /
          (Real.sqrt ϱ_t * Real.sqrt ϱ_r) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change TauCeti.orderStatistic k ((fun x : ℝ ↦ x / Real.sqrt ϱ_t) ∘ fun i ↦ ‖g_col i‖) *
        TauCeti.orderStatistic k ((fun x : ℝ ↦ x / Real.sqrt ϱ_r) ∘ fun i ↦ ‖h_row i‖) = _
    rw [TauCeti.orderStatistic_comp_of_monotone _ hmt,
      TauCeti.orderStatistic_comp_of_monotone _ hmr]
    field_simp [ht0, hr0]
  rw [hsum, div_pow, mul_pow, Real.sq_sqrt hϱt.le, Real.sq_sqrt hϱr.le]
  field_simp [hϱt.ne', hϱr.ne']

/-- Rearrangement inequality upper bound: for real tuples
$a, b : \mathrm{Fin}\,N \to \mathbb{R}$ and any permutation $\sigma$,
$\sum_i b_{\sigma(i)} a_i \le \sum_k a_{(k)} b_{(k)}$. -/
theorem sum_perm_mul_le_sum_orderStatistic {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b : Fin N → ℝ) :
    ∑ i : Fin N, b (σ i) * a i ≤
      ∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b := by
  let σ_t := Tuple.sort a
  let σ_r := Tuple.sort b
  have hmono : Monovary (a ∘ σ_t) (b ∘ σ_r) :=
    (Tuple.monotone_sort a).monovary (Tuple.monotone_sort b)
  let τ : Equiv.Perm (Fin N) := σ_r⁻¹ * σ * σ_t
  calc ∑ i : Fin N, b (σ i) * a i
      = ∑ k : Fin N, (a ∘ σ_t) k * (b ∘ σ_r) (τ k) := by
        rw [← Equiv.sum_comp σ_t]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [τ, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply]
        ring
    _ ≤ ∑ k : Fin N, (a ∘ σ_t) k * (b ∘ σ_r) k := hmono.sum_mul_comp_perm_le_sum_mul
    _ = ∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b := by
        simp_rw [TauCeti.orderStatistic_def]
        rfl

/-- Rearrangement inequality upper bound at the identity permutation:
$\sum_i a_i b_i \le \sum_k a_{(k)} b_{(k)}$. -/
theorem sum_mul_le_sum_orderStatistic {N : ℕ} (a b : Fin N → ℝ) :
    ∑ i : Fin N, a i * b i ≤
      ∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b := by
  have h := sum_perm_mul_le_sum_orderStatistic 1 a b
  simpa [mul_comm] using h

/-- Squared rearrangement inequality upper bound for nonnegative tuples $a, b \ge 0$:
$(\sum_i a_i b_i)^2 \le (\sum_k a_{(k)} b_{(k)})^2$. -/
theorem sq_sum_mul_le_sq_sum_orderStatistic {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i : Fin N, a i * b i) ^ 2 ≤
      (∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b) ^ 2 :=
  pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i))
    (sum_mul_le_sum_orderStatistic a b) 2

/-- Global optimality of `optimalNonDiagPhaseMatrix` over all pairs
$(\sigma, \theta) \in S_N \times \mathbb{R}^N$. -/
theorem sisoChannelGain_nonDiagPhaseMatrix_le_optimal {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (nonDiagPhaseMatrix σ θ) g_col ≤
      sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col := by
  rw [sisoChannelGain_optimalNonDiagPhaseMatrix]
  refine (sisoChannelGain_nonDiagPhaseMatrix_le σ θ h_row g_col).trans ?_
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (sum_perm_mul_le_sum_orderStatistic σ (fun i ↦ ‖g_col i‖) (fun i ↦ ‖h_row i‖)) 2

/-- Global optimality (`IsMaxOn`) of `optimalNonDiagPhaseMatrix h_row g_col` over the entire
$[0, 2\pi)$-constrained non-diagonal RIS feasible set `nonDiagPhaseMatrices N`. -/
theorem isMaxOn_sisoChannelGain_optimalNonDiagPhaseMatrix {N : ℕ} (h_row g_col : Fin N → ℂ) :
    IsMaxOn (fun Θ ↦ sisoChannelGain h_row Θ g_col)
      (nonDiagPhaseMatrices N) (optimalNonDiagPhaseMatrix h_row g_col) := by
  rintro Θ ⟨σ, θ, _, rfl⟩
  exact sisoChannelGain_nonDiagPhaseMatrix_le_optimal σ θ h_row g_col

/-- Global rate optimality (`IsMaxOn`) of `optimalNonDiagPhaseMatrix h_row g_col` over
`nonDiagPhaseMatrices N` when $P_t > 0$ and $\sigma_n \ne 0$. -/
theorem isMaxOn_sisoAchievableRate_optimalNonDiagPhaseMatrix {N : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row g_col : Fin N → ℂ) :
    IsMaxOn (fun Θ ↦ sisoAchievableRate P_t σ_n h_row Θ g_col)
      (nonDiagPhaseMatrices N) (optimalNonDiagPhaseMatrix h_row g_col) :=
  (isMaxOn_sisoAchievableRate_iff_sisoChannelGain hPt hσ h_row g_col
    (nonDiagPhaseMatrices N) _).mpr
    (isMaxOn_sisoChannelGain_optimalNonDiagPhaseMatrix h_row g_col)

/-- Dominance of the proposed non-diagonal RIS over any conventional diagonal RIS phase shift
matrix. -/
theorem sisoChannelGain_diagPhaseMatrix_le_optimal {N : ℕ}
    (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (diagPhaseMatrix θ) g_col ≤
      sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col := by
  rw [← nonDiagPhaseMatrix_one θ]
  exact sisoChannelGain_nonDiagPhaseMatrix_le_optimal 1 θ h_row g_col

/-- Rate dominance of the proposed non-diagonal RIS over any conventional diagonal RIS when
$P_t \ge 0$. -/
theorem sisoAchievableRate_diagPhaseMatrix_le_optimal {N : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t)
    (σ_n : ℝ) (θ : Fin N → ℝ) (h_row g_col : Fin N → ℂ) :
    sisoAchievableRate P_t σ_n h_row (diagPhaseMatrix θ) g_col ≤
      sisoAchievableRate P_t σ_n h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col :=
  sisoAchievableRate_le_sisoAchievableRate hPt σ_n h_row g_col
    (sisoChannelGain_diagPhaseMatrix_le_optimal θ h_row g_col)

/-- Necessary and sufficient condition for the proposed non-diagonal RIS to strictly outperform
the optimal conventional diagonal RIS: the channel moduli $|[\mathbf{g}]_i|$ and
$|[\mathbf{h}^{\mathrm{H}}]_i|$ do not monovary together. -/
theorem sisoChannelGain_diagPhaseMatrix_coherent_lt_optimal_iff {N : ℕ}
    (h_row g_col : Fin N → ℂ) :
    sisoChannelGain h_row (diagPhaseMatrix (coherentDiagPhase h_row g_col)) g_col <
        sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col ↔
      ¬ Monovary (fun i ↦ ‖g_col i‖) (fun i ↦ ‖h_row i‖) := by
  rw [sisoChannelGain_diagPhaseMatrix_coherentDiagPhase,
    sisoChannelGain_optimalNonDiagPhaseMatrix]
  let a : Fin N → ℝ := fun i ↦ ‖g_col i‖
  let b : Fin N → ℝ := fun i ↦ ‖h_row i‖
  let σ_t := Tuple.sort a
  let σ_r := Tuple.sort b
  let τ : Equiv.Perm (Fin N) := σ_r⁻¹ * σ_t
  have hmono : Monovary (a ∘ σ_t) (b ∘ σ_r) :=
    (Tuple.monotone_sort a).monovary (Tuple.monotone_sort b)
  have heqSum :
      ∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖ =
        ∑ k : Fin N, (a ∘ σ_t) k * (b ∘ σ_r) (τ k) := by
    rw [← Equiv.sum_comp σ_t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a, b, τ, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
    ring
  have heqRhs :
      ∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b =
        ∑ k : Fin N, (a ∘ σ_t) k * (b ∘ σ_r) k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    rfl
  have hnonnegL : 0 ≤ ∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnonnegR : 0 ≤ ∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
      exact mul_nonneg (norm_nonneg (g_col (Tuple.sort a k)))
        (norm_nonneg (h_row (Tuple.sort b k)))
  have hsqIff :
      (∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖) ^ 2 <
          (∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b) ^ 2 ↔
        ∑ i : Fin N, ‖h_row i‖ * ‖g_col i‖ <
          ∑ k : Fin N, TauCeti.orderStatistic k a * TauCeti.orderStatistic k b := by
    rw [← sq_lt_sq₀ hnonnegL hnonnegR]
  have hmonoIff : Monovary (a ∘ σ_t) ((b ∘ σ_r) ∘ τ) ↔ Monovary a b := by
    have hcomp : (b ∘ σ_r) ∘ τ = b ∘ σ_t := by
      ext k
      simp only [τ, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
    rw [hcomp]
    constructor
    · intro h i j hij
      simpa [Equiv.Perm.inv_def] using h (i := σ_t⁻¹ i) (j := σ_t⁻¹ j)
        (by simpa [Equiv.Perm.inv_def] using hij)
    · intro h k₁ k₂ hlt
      exact h hlt
  rw [hsqIff, heqSum, heqRhs, hmono.sum_mul_comp_perm_lt_sum_mul_iff, hmonoIff]

/-- Whenever channel moduli $|[\mathbf{g}]_i|$ and $|[\mathbf{h}^{\mathrm{H}}]_i|$ do not
monovary together, the optimal non-diagonal RIS strictly outperforms every conventional diagonal
RIS phase shift matrix. -/
theorem sisoChannelGain_diagPhaseMatrix_lt_optimal_of_not_monovary {N : ℕ}
    {h_row g_col : Fin N → ℂ} (hnm : ¬ Monovary (fun i ↦ ‖g_col i‖) (fun i ↦ ‖h_row i‖))
    (θ : Fin N → ℝ) :
    sisoChannelGain h_row (diagPhaseMatrix θ) g_col <
      sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col :=
  lt_of_le_of_lt
    (isMaxOn_sisoChannelGain_diagPhaseMatrix h_row g_col (Set.mem_univ θ))
    ((sisoChannelGain_diagPhaseMatrix_coherent_lt_optimal_iff h_row g_col).mpr hnm)

/-! ### Concrete $4$-Element SISO Examples and Numerical Discrepancy Proofs -/

private lemma norm_ofReal_mul_exp_I_mul {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma arg_ofReal_mul_exp_I_mul {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = θ := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

private lemma eq_tuple_sort_of_strictMono {n : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin n → α} {σ : Equiv.Perm (Fin n)} (h : StrictMono (f ∘ σ)) :
    σ = Tuple.sort f :=
  Tuple.eq_sort_iff.mpr ⟨h.monotone, fun _ _ _ hf ↦ (congrArg σ (h.injective hf)).le⟩

/-- Concrete $4$-element BS-RIS channel vector
$\mathbf{g} = [1.4 e^{-j 3\pi/4},\, 0.2 e^{j 5\pi/6},\, 0.4 e^{-j 7\pi/8},\,
0.8 e^{-j \pi/6}]^{\mathrm{T}}$. -/
noncomputable def example4G : Fin 4 → ℂ :=
  ![((7 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-3 * Real.pi / 4 : ℝ) : ℂ)),
    ((1 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 * Real.pi / 6 : ℝ) : ℂ)),
    ((2 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-7 * Real.pi / 8 : ℝ) : ℂ)),
    ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ))]

theorem example4G_def :
    example4G =
      ![((7 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-3 * Real.pi / 4 : ℝ) : ℂ)),
        ((1 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 * Real.pi / 6 : ℝ) : ℂ)),
        ((2 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-7 * Real.pi / 8 : ℝ) : ℂ)),
        ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ))] := by
  rfl

@[simp] theorem example4G_zero :
    example4G 0 = ((7 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-3 * Real.pi / 4 : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem example4G_one :
    example4G 1 = ((1 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 * Real.pi / 6 : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem example4G_two :
    example4G 2 = ((2 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-7 * Real.pi / 8 : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem example4G_three :
    example4G 3 = ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) :=
  by rfl

/-- Concrete $4$-element RIS-user channel row vector
$\mathbf{h}^{\mathrm{H}} = [0.6 e^{-j \pi/4},\, 1 e^{j 2\pi/3},\, 0.3 e^{j \pi/3},\,
0.1 e^{j \pi/8}]$. -/
noncomputable def example4H : Fin 4 → ℂ :=
  ![((3 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)),
    ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)),
    ((3 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)),
    ((1 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))]

theorem example4H_def :
    example4H =
      ![((3 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)),
        ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)),
        ((3 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)),
        ((1 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))] := by
  rfl

@[simp] theorem example4H_zero :
    example4H 0 = ((3 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem example4H_one :
    example4H 1 = ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem example4H_two :
    example4H 2 = ((3 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) :=
  by rfl

@[simp] theorem example4H_three :
    example4H 3 = ((1 / 10 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) :=
  by rfl

theorem norm_example4G_zero : ‖example4G 0‖ = 7 / 5 := by
  rw [example4G_zero]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4G_one : ‖example4G 1‖ = 1 / 5 := by
  rw [example4G_one]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4G_two : ‖example4G 2‖ = 2 / 5 := by
  rw [example4G_two]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4G_three : ‖example4G 3‖ = 4 / 5 := by
  rw [example4G_three]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4H_zero : ‖example4H 0‖ = 3 / 5 := by
  rw [example4H_zero]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4H_one : ‖example4H 1‖ = 1 := by
  rw [example4H_one]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4H_two : ‖example4H 2‖ = 3 / 10 := by
  rw [example4H_two]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem norm_example4H_three : ‖example4H 3‖ = 1 / 10 := by
  rw [example4H_three]; exact norm_ofReal_mul_exp_I_mul (by norm_num) _

theorem arg_example4G_zero : Complex.arg (example4G 0) = -3 * Real.pi / 4 := by
  rw [example4G_zero]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4G_one : Complex.arg (example4G 1) = 5 * Real.pi / 6 := by
  rw [example4G_one]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4G_two : Complex.arg (example4G 2) = -7 * Real.pi / 8 := by
  rw [example4G_two]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4G_three : Complex.arg (example4G 3) = -Real.pi / 6 := by
  rw [example4G_three]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4H_zero : Complex.arg (example4H 0) = -Real.pi / 4 := by
  rw [example4H_zero]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4H_one : Complex.arg (example4H 1) = 2 * Real.pi / 3 := by
  rw [example4H_one]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4H_two : Complex.arg (example4H 2) = Real.pi / 3 := by
  rw [example4H_two]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem arg_example4H_three : Complex.arg (example4H 3) = Real.pi / 8 := by
  rw [example4H_three]
  exact arg_ofReal_mul_exp_I_mul (by norm_num)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Sorting permutation $\sigma_t = [1, 2, 3, 0]$ ordering the moduli of `example4G` in ascending
order ($0.2 < 0.4 < 0.8 < 1.4$). -/
def example4SortG : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

theorem example4SortG_def : example4SortG.toFun = ![1, 2, 3, 0] := by rfl

@[simp] theorem example4SortG_zero : example4SortG 0 = 1 := by rfl
@[simp] theorem example4SortG_one : example4SortG 1 = 2 := by rfl
@[simp] theorem example4SortG_two : example4SortG 2 = 3 := by rfl
@[simp] theorem example4SortG_three : example4SortG 3 = 0 := by rfl

/-- Sorting permutation $\sigma_r = [3, 2, 0, 1]$ ordering the moduli of `example4H` in ascending
order ($0.1 < 0.3 < 0.6 < 1.0$). -/
def example4SortH : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 0, 1]
  invFun := ![2, 3, 1, 0]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

theorem example4SortH_def : example4SortH.toFun = ![3, 2, 0, 1] := by rfl

@[simp] theorem example4SortH_zero : example4SortH 0 = 3 := by rfl
@[simp] theorem example4SortH_one : example4SortH 1 = 2 := by rfl
@[simp] theorem example4SortH_two : example4SortH 2 = 0 := by rfl
@[simp] theorem example4SortH_three : example4SortH 3 = 1 := by rfl

theorem tupleSort_norm_example4G :
    Tuple.sort (fun i ↦ ‖example4G i‖) = example4SortG := by
  have hnorm : (fun i ↦ ‖example4G i‖) = ![7 / 5, 1 / 5, 2 / 5, 4 / 5] := by
    ext i
    fin_cases i
    · exact norm_example4G_zero
    · exact norm_example4G_one
    · exact norm_example4G_two
    · exact norm_example4G_three
  rw [hnorm]
  symm
  refine eq_tuple_sort_of_strictMono ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [Function.comp_apply] at hij ⊢ <;>
    first
    | exact absurd hij (by decide)
    | norm_num

theorem tupleSort_norm_example4H :
    Tuple.sort (fun i ↦ ‖example4H i‖) = example4SortH := by
  have hnorm : (fun i ↦ ‖example4H i‖) = ![3 / 5, 1, 3 / 10, 1 / 10] := by
    ext i
    fin_cases i
    · exact norm_example4H_zero
    · exact norm_example4H_one
    · exact norm_example4H_two
    · exact norm_example4H_three
  rw [hnorm]
  symm
  refine eq_tuple_sort_of_strictMono ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [Function.comp_apply] at hij ⊢ <;>
    first
    | exact absurd hij (by decide)
    | norm_num

/-- In the $4$-element example, `optimalNonDiagPerm example4H example4G` equals `fig2a2Perm`. -/
theorem optimalNonDiagPerm_example4 :
    optimalNonDiagPerm example4H example4G = fig2a2Perm := by
  rw [optimalNonDiagPerm_def, tupleSort_norm_example4H, tupleSort_norm_example4G]
  ext i
  fin_cases i <;>
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, show example4SortG.symm 0 = 3 from rfl,
      show example4SortG.symm 1 = 0 from rfl, show example4SortG.symm 2 = 1 from rfl,
      show example4SortG.symm 3 = 2 from rfl]

/-- Explicit $4 \times 4$ sorting matrix $\mathbf{J}_t$ for `example4G`. -/
theorem sortLeftPermMatrix_example4G :
    sortLeftPermMatrix (Tuple.sort fun i ↦ ‖example4G i‖) =
      Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]] := by
  rw [tupleSort_norm_example4G, sortLeftPermMatrix_def]
  ext r c
  change PEquiv.toMatrix (Equiv.toPEquiv example4SortG) r c = _
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  fin_cases r <;> fin_cases c <;> simp

/-- Explicit $4 \times 4$ sorting matrix $\mathbf{J}_r$ for `example4H`. -/
theorem sortRightPermMatrix_example4H :
    sortRightPermMatrix (Tuple.sort fun i ↦ ‖example4H i‖) =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]] := by
  rw [tupleSort_norm_example4H, sortRightPermMatrix_def]
  ext r c
  change PEquiv.toMatrix (Equiv.toPEquiv example4SortH⁻¹) r c = _
  rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  fin_cases r <;> fin_cases c <;> simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- Exact conventional coherent phase shifts for `example4H` and `example4G`, together with the
discrepancy $\theta_2 = 13\pi/24 \ne 5\pi/8$ (1-based index $3$). -/
theorem coherentDiagPhase_example4 :
    coherentDiagPhase example4H example4G 0 = Real.pi ∧
      coherentDiagPhase example4H example4G 1 = -3 * Real.pi / 2 ∧
      coherentDiagPhase example4H example4G 2 = 13 * Real.pi / 24 ∧
      coherentDiagPhase example4H example4G 3 = Real.pi / 24 ∧
      coherentDiagPhase example4H example4G 2 ≠ 5 * Real.pi / 8 := by
  simp only [coherentDiagPhase_apply, arg_example4H_zero, arg_example4H_one,
    arg_example4H_two, arg_example4H_three, arg_example4G_zero, arg_example4G_one,
    arg_example4G_two, arg_example4G_three]
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  intro h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  linarith [Real.pi_pos]

/-- Exact proposed coherent phase shifts for `example4H` and `example4G` under `fig2a2Perm`. -/
theorem coherentNonDiagPhase_example4 :
    coherentNonDiagPhase fig2a2Perm example4H example4G 0 = Real.pi / 12 ∧
      coherentNonDiagPhase fig2a2Perm example4H example4G 1 = -23 * Real.pi / 24 ∧
      coherentNonDiagPhase fig2a2Perm example4H example4G 2 = 13 * Real.pi / 24 ∧
      coherentNonDiagPhase fig2a2Perm example4H example4G 3 = 5 * Real.pi / 12 := by
  simp only [coherentNonDiagPhase_apply, fig2a2Perm_zero, fig2a2Perm_one, fig2a2Perm_two,
    fig2a2Perm_three, arg_example4H_zero, arg_example4H_one, arg_example4H_two,
    arg_example4H_three, arg_example4G_zero, arg_example4G_one, arg_example4G_two,
    arg_example4G_three]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Explicit $4 \times 4$ optimal non-diagonal phase shift matrix for `example4H` and `example4G`.
-/
theorem optimalNonDiagPhaseMatrix_example4 :
    optimalNonDiagPhaseMatrix example4H example4G =
      Matrix.of
        ![![0, 0, 0, Complex.exp (Complex.I * ((5 * Real.pi / 12 : ℝ) : ℂ))],
          ![Complex.exp (Complex.I * ((Real.pi / 12 : ℝ) : ℂ)), 0, 0, 0],
          ![0, 0, Complex.exp (Complex.I * ((13 * Real.pi / 24 : ℝ) : ℂ)), 0],
          ![0, Complex.exp (Complex.I * ((-23 * Real.pi / 24 : ℝ) : ℂ)), 0, 0]] := by
  rw [optimalNonDiagPhaseMatrix_eq_nonDiagPhaseMatrix, optimalNonDiagPerm_example4,
    nonDiagPhaseMatrix_fig2a2Perm]
  obtain ⟨h0, h1, h2, h3⟩ := coherentNonDiagPhase_example4
  rw [h0, h1, h2, h3]

/-- Exact conventional amplitude-product sum $31/25 = 1.24$ (and discrepancy $31/25 \ne 124/10$)
and squared channel gain $961/625$ for `example4H` and `example4G`. -/
theorem example4_conventional_sum_and_gain :
    (∑ i : Fin 4, ‖example4H i‖ * ‖example4G i‖) = 31 / 25 ∧
      (∑ i : Fin 4, ‖example4H i‖ * ‖example4G i‖) ≠ 124 / 10 ∧
      sisoChannelGain example4H
        (diagPhaseMatrix (coherentDiagPhase example4H example4G)) example4G = 961 / 625 := by
  have hsum : ∑ i : Fin 4, ‖example4H i‖ * ‖example4G i‖ = 31 / 25 := by
    rw [Fin.sum_univ_four, norm_example4H_zero, norm_example4H_one, norm_example4H_two,
      norm_example4H_three, norm_example4G_zero, norm_example4G_one, norm_example4G_two,
      norm_example4G_three]
    norm_num
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]; norm_num
  · rw [sisoChannelGain_diagPhaseMatrix_coherentDiagPhase, hsum]
    norm_num

/-- Exact proposed amplitude-product sum $101/50 = 2.02$ (and discrepancy $101/50 \ne 202/10$)
and squared channel gain $10201/2500$ for `example4H` and `example4G`. -/
theorem example4_proposed_sum_and_gain :
    (∑ k : Fin 4, TauCeti.orderStatistic k (fun i ↦ ‖example4G i‖) *
        TauCeti.orderStatistic k (fun i ↦ ‖example4H i‖)) = 101 / 50 ∧
      (∑ k : Fin 4, TauCeti.orderStatistic k (fun i ↦ ‖example4G i‖) *
        TauCeti.orderStatistic k (fun i ↦ ‖example4H i‖)) ≠ 202 / 10 ∧
      sisoChannelGain example4H (optimalNonDiagPhaseMatrix example4H example4G) example4G =
        10201 / 2500 := by
  have hsum :
      ∑ k : Fin 4, TauCeti.orderStatistic k (fun i ↦ ‖example4G i‖) *
          TauCeti.orderStatistic k (fun i ↦ ‖example4H i‖) = 101 / 50 := by
    simp only [TauCeti.orderStatistic_def, tupleSort_norm_example4G, tupleSort_norm_example4H]
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, example4SortG_zero, example4SortG_one, example4SortG_two,
      example4SortG_three, example4SortH_zero, example4SortH_one, example4SortH_two,
      example4SortH_three, norm_example4G_zero, norm_example4G_one, norm_example4G_two,
      norm_example4G_three, norm_example4H_zero, norm_example4H_one, norm_example4H_two,
      norm_example4H_three]
    norm_num
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]; norm_num
  · rw [sisoChannelGain_optimalNonDiagPhaseMatrix, hsum]
    norm_num

/-- Strict channel-gain superiority $961/625 < 10201/2500$ of the proposed non-diagonal RIS over
the conventional diagonal RIS on the $4$-element example. -/
theorem example4_conventional_lt_proposed :
    sisoChannelGain example4H
        (diagPhaseMatrix (coherentDiagPhase example4H example4G)) example4G <
      sisoChannelGain example4H (optimalNonDiagPhaseMatrix example4H example4G) example4G := by
  rw [example4_conventional_sum_and_gain.2.2, example4_proposed_sum_and_gain.2.2]
  norm_num

/-- Exact $[0, 2\pi)$-wrapped conventional and proposed coherent phase shifts for the
$4$-element example. -/
theorem wrapped_phases_example4 :
    coherentDiagPhaseWrapped example4H example4G 0 = Real.pi ∧
      coherentDiagPhaseWrapped example4H example4G 1 = Real.pi / 2 ∧
      coherentDiagPhaseWrapped example4H example4G 2 = 13 * Real.pi / 24 ∧
      coherentDiagPhaseWrapped example4H example4G 3 = Real.pi / 24 ∧
      coherentNonDiagPhaseWrapped fig2a2Perm example4H example4G 0 = Real.pi / 12 ∧
      coherentNonDiagPhaseWrapped fig2a2Perm example4H example4G 1 = 25 * Real.pi / 24 ∧
      coherentNonDiagPhaseWrapped fig2a2Perm example4H example4G 2 = 13 * Real.pi / 24 ∧
      coherentNonDiagPhaseWrapped fig2a2Perm example4H example4G 3 = 5 * Real.pi / 12 := by
  obtain ⟨hd0, hd1, hd2, hd3, _⟩ := coherentDiagPhase_example4
  obtain ⟨hn0, hn1, hn2, hn3⟩ := coherentNonDiagPhase_example4
  simp only [coherentDiagPhaseWrapped_apply, coherentNonDiagPhaseWrapped_apply,
    hd0, hd1, hd2, hd3, hn0, hn1, hn2, hn3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact phaseWrap2Pi_of_mem_Ico ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  · exact phaseWrap2Pi_eq_iff.mpr
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, -1, by simp; ring⟩
  · exact phaseWrap2Pi_of_mem_Ico ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact phaseWrap2Pi_of_mem_Ico ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact phaseWrap2Pi_of_mem_Ico ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact phaseWrap2Pi_eq_iff.mpr
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, -1, by simp; ring⟩
  · exact phaseWrap2Pi_of_mem_Ico ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact phaseWrap2Pi_of_mem_Ico ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end Papers.arxiv_2203_08184
