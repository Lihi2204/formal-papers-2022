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
public import Papers.arxiv_2203_08184.SISOBeamforming

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Single-User MISO Beamforming Design for Non-Diagonal RIS (`arXiv:2203.08184v1`)

This module formalizes Section III-B ("Beamforming Design for Single-user MISO Systems",
`TAMS.tex:449–510`), equations `beamforming_design_miso_1`–`beamforming_design_miso_3_1`, and
Algorithm 1 (`algorithm_1`) of Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman
Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, and Lajos Hanzo, *Reconfigurable Intelligent
Surfaces Relying on Non-Diagonal Phase Shift Matrices* (`arXiv:2203.08184v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_08184.misoReceivedSignal`,
  `Papers.arxiv_2203_08184.receivedSignal_miso`,
  `Papers.arxiv_2203_08184.misoChannelGain`,
  `Papers.arxiv_2203_08184.misoChannelGain_eq_sisoChannelGain`,
  `Papers.arxiv_2203_08184.misoAchievableRate`: single-user MISO received signal model,
  specialization from the general multi-user MIMO received signal, effective cascaded channel gain,
  and achievable rate.
* `Papers.arxiv_2203_08184.IsUnitVec`,
  `Papers.arxiv_2203_08184.isUnitTBFColumns_singleCol_iff`,
  `Papers.arxiv_2203_08184.exists_isUnitVec`,
  `Papers.arxiv_2203_08184.isMaxOn_misoAchievableRate_iff_misoChannelGain`: unit-norm transmit
  beamforming (TBF) constraint and equivalence between rate maximization `(P2.a)` and channel-gain
  maximization `(P2.b)` over `nonDiagPhaseMatrices N ×ˢ {w | IsUnitVec w}`.
* `Papers.arxiv_2203_08184.mrtBeamformer`,
  `Papers.arxiv_2203_08184.isUnitVec_mrtBeamformer`,
  `Papers.arxiv_2203_08184.norm_dotProduct_sq_le_sum_norm_sq`,
  `Papers.arxiv_2203_08184.norm_dotProduct_mrtBeamformer_sq`,
  `Papers.arxiv_2203_08184.isMaxOn_misoChannelGain_mrtBeamformer`: maximum ratio transmission
  (MRT) active beamforming vector, Cauchy-Schwarz upper bound, exact attainment, and global
  optimality for a fixed RIS phase shift matrix.
* `Papers.arxiv_2203_08184.misoSortRightPerm`,
  `Papers.arxiv_2203_08184.misoSortLeftPerm`,
  `Papers.arxiv_2203_08184.misoAltOptPhase`,
  `Papers.arxiv_2203_08184.misoAltOptStep`,
  `Papers.arxiv_2203_08184.misoAltOptIter`,
  `Papers.arxiv_2203_08184.misoAltOptGainSeq`,
  `Papers.arxiv_2203_08184.misoAltOptRateSeq`,
  `Papers.arxiv_2203_08184.misoChannelGain_le_frobenius_bound`,
  `Papers.arxiv_2203_08184.tendsto_misoAltOptGainSeq`,
  `Papers.arxiv_2203_08184.exists_misoAltOpt_increment_lt`: Algorithm 1 alternating optimization
  of the non-diagonal RIS phase shift matrix and MRT active beamformer, two-step monotonic ascent,
  Frobenius upper bound, convergence, and finite-threshold termination.

## Source correspondence

* Section III-B (`TAMS.tex:449–510`):
  * Single-user MISO signal model and rate (`beamforming_design_miso_1`,
    `beamforming_design_miso_1_1`, `beamforming_design_miso_3_1`) → `misoReceivedSignal`,
    `receivedSignal_miso`, `misoChannelGain`, `misoChannelGain_eq_sisoChannelGain`,
    `misoAchievableRate`.
  * Unit-norm TBF constraint and `(P2.a)`/`(P2.b)` equivalence (`beamforming_design_miso_1_2`,
    `beamforming_design_miso_3`) → `IsUnitVec`, `isUnitTBFColumns_singleCol_iff`,
    `exists_isUnitVec`, `isMaxOn_misoAchievableRate_iff_misoChannelGain`,
    `isMaxOn_misoAchievableRate_feasible_iff`.
  * MRT active beamforming (`TAMS.tex:475`) → `mrtBeamformer`, `isUnitVec_mrtBeamformer`,
    `norm_dotProduct_sq_le_sum_norm_sq`, `norm_dotProduct_mrtBeamformer_sq`,
    `isMaxOn_misoChannelGain_mrtBeamformer`.
  * Alternating optimization (`algorithm_1`, `TAMS.tex:483–510`) → `misoSortRightPerm`,
    `misoSortLeftPerm`, `misoAltOptPhase`, `misoAltOptPhase_eq_sortRight_diag_sortLeft`,
    `misoAltOptStep`, `misoAltOptIter`, `isUnitVec_misoAltOptIter`,
    `misoChannelGain_misoAltOptStep_ge`, `misoAltOptGainSeq`, `misoAltOptRateSeq`,
    `misoChannelGain_le_frobenius_bound`, `tendsto_misoAltOptGainSeq`,
    `exists_misoAltOpt_increment_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_08184

open Filter Matrix
open scoped Topology

/-! ### Single-User MISO Signal Model, Channel Gain, and Achievable Rate -/

/-- Single-user MISO RIS-assisted received signal
$y = \sqrt{P_t}\,\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\mathbf{w}\,x + n$. -/
noncomputable def misoReceivedSignal {N M : ℕ} (P_t : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) (x n : ℂ) : ℂ :=
  (Real.sqrt P_t : ℂ) * (h_row ⬝ᵥ (Θ *ᵥ (G *ᵥ w))) * x + n

theorem misoReceivedSignal_def {N M : ℕ} (P_t : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) (x n : ℂ) :
    misoReceivedSignal P_t h_row Θ G w x n =
      (Real.sqrt P_t : ℂ) * (h_row ⬝ᵥ (Θ *ᵥ (G *ᵥ w))) * x + n := by
  rfl

/-- Bridge expressing `misoReceivedSignal` as `sisoReceivedSignal` with effective BS-RIS
channel vector $\mathbf{G}\mathbf{w}$. -/
theorem misoReceivedSignal_eq_sisoReceivedSignal {N M : ℕ} (P_t : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) (x n : ℂ) :
    misoReceivedSignal P_t h_row Θ G w x n =
      sisoReceivedSignal P_t h_row Θ (G *ᵥ w) x n := by
  rw [misoReceivedSignal_def, sisoReceivedSignal_def]

/-- Specialization of the multi-user MIMO downlink `receivedSignal` to $K = 1$, single-column TBF
matrix $\mathbf{W} = [\mathbf{w}] \in \mathbb{C}^{M \times 1}$, and unit power allocation
$\lambda_0 = 1$ recovers `misoReceivedSignal`. -/
theorem receivedSignal_miso {N M : ℕ} (P_t : ℝ) (H : Matrix (Fin 1) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) (x n : Fin 1 → ℂ) :
    receivedSignal P_t H Θ G (Matrix.of fun m _ ↦ w m) (fun _ ↦ 1) x n 0 =
      misoReceivedSignal P_t (H 0) Θ G w (x 0) (n 0) := by
  rw [receivedSignal_apply, misoReceivedSignal_def]
  have hsqrt : sqrtPowerDiagMatrix (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [sqrtPowerDiagMatrix_apply_same]
  have hwx : (Matrix.of fun m (_ : Fin 1) ↦ w m) *ᵥ x = x 0 • w := by
    ext m
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hsqrt, Matrix.mul_one]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hwx,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  change (Real.sqrt P_t : ℂ) * (x 0 * (H 0 ⬝ᵥ (Θ *ᵥ (G *ᵥ w)))) =
    (Real.sqrt P_t : ℂ) * (H 0 ⬝ᵥ (Θ *ᵥ (G *ᵥ w))) * x 0
  ring

/-- Effective cascaded single-user MISO RIS channel gain
$|\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\mathbf{w}|^2$. -/
noncomputable def misoChannelGain {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) : ℝ :=
  ‖h_row ⬝ᵥ (Θ *ᵥ (G *ᵥ w))‖ ^ 2

theorem misoChannelGain_def {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoChannelGain h_row Θ G w = ‖h_row ⬝ᵥ (Θ *ᵥ (G *ᵥ w))‖ ^ 2 := by
  rfl

theorem misoChannelGain_nonneg {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    0 ≤ misoChannelGain h_row Θ G w := by
  rw [misoChannelGain_def]
  exact sq_nonneg _

/-- Bridge identifying `misoChannelGain` with `sisoChannelGain` at effective BS-RIS channel
vector $\mathbf{G}\mathbf{w}$. -/
theorem misoChannelGain_eq_sisoChannelGain {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoChannelGain h_row Θ G w = sisoChannelGain h_row Θ (G *ᵥ w) := by
  rw [misoChannelGain_def, sisoChannelGain_def]

/-- Equivalent MISO channel form
$|\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\mathbf{w}|^2 =
|(\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G})\mathbf{w}|^2$ isolating the active TBF
vector $\mathbf{w}$. -/
theorem misoChannelGain_eq_norm_vecMul_dotProduct_sq {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoChannelGain h_row Θ G w = ‖(h_row ᵥ* (Θ * G)) ⬝ᵥ w‖ ^ 2 := by
  rw [misoChannelGain_def, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

/-- Achievable rate
$R_{\mathrm{MISO}} = \log_2\!\left(1 + \frac{P_t}{\sigma_n^2}
|\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\mathbf{w}|^2\right)$ of the single-user MISO
RIS-assisted link. -/
noncomputable def misoAchievableRate {N M : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) : ℝ :=
  Real.logb 2 (1 + (P_t / σ_n ^ 2) * misoChannelGain h_row Θ G w)

theorem misoAchievableRate_def {N M : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAchievableRate P_t σ_n h_row Θ G w =
      Real.logb 2 (1 + (P_t / σ_n ^ 2) * misoChannelGain h_row Θ G w) := by
  rfl

theorem misoAchievableRate_eq_sisoAchievableRate {N M : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAchievableRate P_t σ_n h_row Θ G w =
      sisoAchievableRate P_t σ_n h_row Θ (G *ᵥ w) := by
  rw [misoAchievableRate_def, sisoAchievableRate_def, misoChannelGain_eq_sisoChannelGain]

theorem misoAchievableRate_nonneg {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (w : Fin M → ℂ) :
    0 ≤ misoAchievableRate P_t σ_n h_row Θ G w := by
  rw [misoAchievableRate_eq_sisoAchievableRate]
  exact sisoAchievableRate_nonneg hPt σ_n h_row Θ (G *ᵥ w)

theorem misoAchievableRate_le_misoAchievableRate {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    {Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ} {w₁ w₂ : Fin M → ℂ}
    (hgain : misoChannelGain h_row Θ₁ G w₁ ≤ misoChannelGain h_row Θ₂ G w₂) :
    misoAchievableRate P_t σ_n h_row Θ₁ G w₁ ≤ misoAchievableRate P_t σ_n h_row Θ₂ G w₂ := by
  rw [misoAchievableRate_def, misoAchievableRate_def]
  have hsnr : 0 ≤ P_t / σ_n ^ 2 := div_nonneg hPt (sq_nonneg σ_n)
  have h1 : 0 < 1 + (P_t / σ_n ^ 2) * misoChannelGain h_row Θ₁ G w₁ := by
    have : 0 ≤ (P_t / σ_n ^ 2) * misoChannelGain h_row Θ₁ G w₁ :=
      mul_nonneg hsnr (misoChannelGain_nonneg h_row Θ₁ G w₁)
    linarith
  refine Real.logb_le_logb_of_le (by norm_num) h1 ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left hgain hsnr) 1

theorem misoAchievableRate_le_iff_misoChannelGain_le {N M : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ) (w₁ w₂ : Fin M → ℂ) :
    misoAchievableRate P_t σ_n h_row Θ₁ G w₁ ≤ misoAchievableRate P_t σ_n h_row Θ₂ G w₂ ↔
      misoChannelGain h_row Θ₁ G w₁ ≤ misoChannelGain h_row Θ₂ G w₂ := by
  have hsnr : 0 < P_t / σ_n ^ 2 := div_pos hPt (sq_pos_iff.mpr hσ)
  have h1 : 0 < 1 + (P_t / σ_n ^ 2) * misoChannelGain h_row Θ₁ G w₁ := by
    have : 0 ≤ (P_t / σ_n ^ 2) * misoChannelGain h_row Θ₁ G w₁ :=
      mul_nonneg hsnr.le (misoChannelGain_nonneg h_row Θ₁ G w₁)
    linarith
  have h2 : 0 < 1 + (P_t / σ_n ^ 2) * misoChannelGain h_row Θ₂ G w₂ := by
    have : 0 ≤ (P_t / σ_n ^ 2) * misoChannelGain h_row Θ₂ G w₂ :=
      mul_nonneg hsnr.le (misoChannelGain_nonneg h_row Θ₂ G w₂)
    linarith
  rw [misoAchievableRate_def, misoAchievableRate_def,
    Real.logb_le_logb (by norm_num) h1 h2, add_le_add_iff_left, mul_le_mul_iff_right₀ hsnr]

/-! ### Unit-Norm TBF Constraint and Equivalence of `(P2.a)` and `(P2.b)` -/

/-- Unit-norm active transmit beamforming vector constraint
$\|\mathbf{w}\|_2^2 = \sum_{m=1}^{M} |w_m|^2 = 1$. -/
def IsUnitVec {M : ℕ} (w : Fin M → ℂ) : Prop :=
  ∑ m : Fin M, ‖w m‖ ^ 2 = 1

theorem isUnitVec_def {M : ℕ} (w : Fin M → ℂ) :
    IsUnitVec w = (∑ m : Fin M, ‖w m‖ ^ 2 = 1) := by
  rfl

@[simp]
theorem isUnitVec_iff {M : ℕ} {w : Fin M → ℂ} :
    IsUnitVec w ↔ ∑ m : Fin M, ‖w m‖ ^ 2 = 1 := by
  exact Iff.rfl

theorem IsUnitVec.ne_zero {M : ℕ} {w : Fin M → ℂ} (hw : IsUnitVec w) : w ≠ 0 := by
  intro h0
  rw [isUnitVec_def, h0] at hw
  simp at hw

/-- A single-column TBF matrix $[\mathbf{w}] \in \mathbb{C}^{M \times 1}$ satisfies
`IsUnitTBFColumns` if and only if $\mathbf{w}$ satisfies `IsUnitVec`. -/
theorem isUnitTBFColumns_singleCol_iff {M : ℕ} (w : Fin M → ℂ) :
    IsUnitTBFColumns (Matrix.of fun m (_ : Fin 1) ↦ w m) ↔ IsUnitVec w := by
  simp [isUnitTBFColumns_iff, isUnitVec_iff]

/-- Existence of a unit-norm TBF vector whenever the BS has at least one transmit antenna
(`[NeZero M]`). -/
theorem exists_isUnitVec (M : ℕ) [NeZero M] : ∃ w : Fin M → ℂ, IsUnitVec w := by
  refine ⟨fun m ↦ if m = 0 then 1 else 0, ?_⟩
  rw [isUnitVec_def]
  have hterm : ∀ m : Fin M, ‖(if m = (0 : Fin M) then (1 : ℂ) else 0)‖ ^ 2 =
      if m = 0 then (1 : ℝ) else 0 := by
    intro m
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Existence of a unit-norm TBF vector for $M \ge 1$. -/
theorem exists_isUnitVec_of_one_le {M : ℕ} (hM : 1 ≤ M) : ∃ w : Fin M → ℂ, IsUnitVec w := by
  have : NeZero M := ⟨by omega⟩
  exact exists_isUnitVec M

/-- Equivalence between maximizing the MISO achievable rate `(P2.a)` and maximizing the MISO
channel gain `(P2.b)` over any feasible set `S` when $P_t > 0$ and $\sigma_n \ne 0$. -/
theorem isMaxOn_misoAchievableRate_iff_misoChannelGain {N M : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (S : Set (Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ)))
    (p : Matrix (Fin N) (Fin N) ℂ × (Fin M → ℂ)) :
    IsMaxOn (fun q ↦ misoAchievableRate P_t σ_n h_row q.1 G q.2) S p ↔
      IsMaxOn (fun q ↦ misoChannelGain h_row q.1 G q.2) S p := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  refine forall₂_congr fun q _ ↦ ?_
  exact misoAchievableRate_le_iff_misoChannelGain_le hPt hσ h_row G q.1 p.1 q.2 p.2

/-- Instantiation of `(P2.a)`/`(P2.b)` equivalence on the joint non-diagonal RIS and unit-norm
TBF feasible set `nonDiagPhaseMatrices N ×ˢ {w | IsUnitVec w}`. -/
theorem isMaxOn_misoAchievableRate_feasible_iff {N M : ℕ} {P_t σ_n : ℝ}
    (hPt : 0 < P_t) (hσ : σ_n ≠ 0) (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (w : Fin M → ℂ) :
    IsMaxOn (fun q ↦ misoAchievableRate P_t σ_n h_row q.1 G q.2)
        (nonDiagPhaseMatrices N ×ˢ {w | IsUnitVec w}) (Θ, w) ↔
      IsMaxOn (fun q ↦ misoChannelGain h_row q.1 G q.2)
        (nonDiagPhaseMatrices N ×ˢ {w | IsUnitVec w}) (Θ, w) :=
  isMaxOn_misoAchievableRate_iff_misoChannelGain hPt hσ h_row G _ (Θ, w)

/-! ### Maximum Ratio Transmission (MRT) Active Beamforming -/

/-- Maximum ratio transmission (MRT) active beamforming vector
$\mathbf{w} = \frac{\mathbf{h}_{\mathrm{eq}}^{\mathrm{H}}}{\|\mathbf{h}_{\mathrm{eq}}\|}$
associated with an equivalent row channel $\mathbf{h}_{\mathrm{eq}} \in \mathbb{C}^{1 \times M}$.
-/
noncomputable def mrtBeamformer {M : ℕ} (h_eq : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ star (h_eq m) / (Real.sqrt (∑ j : Fin M, ‖h_eq j‖ ^ 2) : ℂ)

theorem mrtBeamformer_def {M : ℕ} (h_eq : Fin M → ℂ) :
    mrtBeamformer h_eq =
      fun m ↦ star (h_eq m) / (Real.sqrt (∑ j : Fin M, ‖h_eq j‖ ^ 2) : ℂ) := by
  rfl

theorem mrtBeamformer_apply {M : ℕ} (h_eq : Fin M → ℂ) (m : Fin M) :
    mrtBeamformer h_eq m =
      star (h_eq m) / (Real.sqrt (∑ j : Fin M, ‖h_eq j‖ ^ 2) : ℂ) := by
  rfl

private lemma sum_norm_sq_pos_of_ne_zero {M : ℕ} {v : Fin M → ℂ} (hv : v ≠ 0) :
    0 < ∑ j : Fin M, ‖v j‖ ^ 2 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖v j‖)) (Finset.mem_univ j₀))

/-- For any nonzero equivalent channel $\mathbf{h}_{\mathrm{eq}} \ne \mathbf{0}$, the MRT
beamforming vector `mrtBeamformer h_eq` has unit Euclidean norm. -/
theorem isUnitVec_mrtBeamformer {M : ℕ} {h_eq : Fin M → ℂ} (hne : h_eq ≠ 0) :
    IsUnitVec (mrtBeamformer h_eq) := by
  rw [isUnitVec_def]
  have hS : 0 < ∑ j : Fin M, ‖h_eq j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hne
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ j : Fin M, ‖h_eq j‖ ^ 2) := Real.sqrt_nonneg _
  have hterm : ∀ m : Fin M,
      ‖mrtBeamformer h_eq m‖ ^ 2 = ‖h_eq m‖ ^ 2 / ∑ j : Fin M, ‖h_eq j‖ ^ 2 := by
    intro m
    rw [mrtBeamformer_apply, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_nonneg, div_pow, Real.sq_sqrt hS.le]
  simp_rw [hterm, ← Finset.sum_div]
  exact div_self hS.ne'

/-- General complex Cauchy-Schwarz inequality on `Fin M`:
$|\mathbf{h}_{\mathrm{eq}} \cdot \mathbf{w}|^2 \le
(\sum_{m=1}^{M} |h_{\mathrm{eq}, m}|^2)(\sum_{m=1}^{M} |w_m|^2)$. -/
theorem norm_dotProduct_sq_le {M : ℕ} (h_eq w : Fin M → ℂ) :
    ‖h_eq ⬝ᵥ w‖ ^ 2 ≤ (∑ m : Fin M, ‖h_eq m‖ ^ 2) * (∑ m : Fin M, ‖w m‖ ^ 2) := by
  have htri : ‖h_eq ⬝ᵥ w‖ ≤ ∑ m : Fin M, ‖h_eq m‖ * ‖w m‖ := by
    rw [dotProduct]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun m _ ↦ norm_mul (h_eq m) (w m)
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖h_eq m‖) (fun m ↦ ‖w m‖)

/-- Cauchy-Schwarz upper bound under the unit-norm TBF constraint `IsUnitVec w`:
$|\mathbf{h}_{\mathrm{eq}} \cdot \mathbf{w}|^2 \le \sum_{m=1}^{M} |h_{\mathrm{eq}, m}|^2$. -/
theorem norm_dotProduct_sq_le_sum_norm_sq {M : ℕ} (h_eq w : Fin M → ℂ) (hw : IsUnitVec w) :
    ‖h_eq ⬝ᵥ w‖ ^ 2 ≤ ∑ m : Fin M, ‖h_eq m‖ ^ 2 := by
  refine (norm_dotProduct_sq_le h_eq w).trans_eq ?_
  rw [isUnitVec_iff.mp hw, mul_one]

/-- Exact coherent inner product
$\mathbf{h}_{\mathrm{eq}} \cdot \mathrm{mrtBeamformer}(\mathbf{h}_{\mathrm{eq}}) =
\sqrt{\sum_m |h_{\mathrm{eq}, m}|^2}$ for all $\mathbf{h}_{\mathrm{eq}}$. -/
theorem dotProduct_mrtBeamformer {M : ℕ} (h_eq : Fin M → ℂ) :
    h_eq ⬝ᵥ mrtBeamformer h_eq =
      (Real.sqrt (∑ m : Fin M, ‖h_eq m‖ ^ 2) : ℂ) := by
  by_cases h0 : h_eq = 0
  · subst h0
    simp [dotProduct]
  · have hS : 0 < ∑ m : Fin M, ‖h_eq m‖ ^ 2 := sum_norm_sq_pos_of_ne_zero h0
    have hsum :
        ∑ m : Fin M, h_eq m * star (h_eq m) =
          ((∑ m : Fin M, ‖h_eq m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [dotProduct]
    simp_rw [mrtBeamformer_apply, ← mul_div_assoc]
    rw [← Finset.sum_div, hsum]
    norm_cast
    exact Real.div_sqrt

/-- Exact squared modulus attainment of the Cauchy-Schwarz bound by `mrtBeamformer h_eq` for all
$\mathbf{h}_{\mathrm{eq}}$ (including $\mathbf{h}_{\mathrm{eq}} = \mathbf{0}$). -/
theorem norm_dotProduct_mrtBeamformer_sq {M : ℕ} (h_eq : Fin M → ℂ) :
    ‖h_eq ⬝ᵥ mrtBeamformer h_eq‖ ^ 2 = ∑ m : Fin M, ‖h_eq m‖ ^ 2 := by
  rw [dotProduct_mrtBeamformer, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
  exact Finset.sum_nonneg fun m _ ↦ sq_nonneg (‖h_eq m‖)

/-- Upper bound on `misoChannelGain` over unit-norm TBF vectors for a fixed RIS phase shift matrix
$\mathbf{\Theta}$. -/
theorem misoChannelGain_le_sum_norm_sq_vecMul {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    {w : Fin M → ℂ} (hw : IsUnitVec w) :
    misoChannelGain h_row Θ G w ≤ ∑ m : Fin M, ‖(h_row ᵥ* (Θ * G)) m‖ ^ 2 := by
  rw [misoChannelGain_eq_norm_vecMul_dotProduct_sq]
  exact norm_dotProduct_sq_le_sum_norm_sq (h_row ᵥ* (Θ * G)) w hw

/-- Exact MISO channel gain achieved by the MRT active beamformer for a fixed RIS phase shift
matrix $\mathbf{\Theta}$. -/
theorem misoChannelGain_mrtBeamformer {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    misoChannelGain h_row Θ G (mrtBeamformer (h_row ᵥ* (Θ * G))) =
      ∑ m : Fin M, ‖(h_row ᵥ* (Θ * G)) m‖ ^ 2 := by
  rw [misoChannelGain_eq_norm_vecMul_dotProduct_sq]
  exact norm_dotProduct_mrtBeamformer_sq (h_row ᵥ* (Θ * G))

/-- When $\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G} \ne \mathbf{0}$, the MRT active
beamformer belongs to `{w | IsUnitVec w}`. -/
theorem isUnitVec_mrtBeamformer_vecMul {N M : ℕ} {h_row : Fin N → ℂ}
    {Θ : Matrix (Fin N) (Fin N) ℂ} {G : Matrix (Fin N) (Fin M) ℂ}
    (hne : h_row ᵥ* (Θ * G) ≠ 0) :
    IsUnitVec (mrtBeamformer (h_row ᵥ* (Θ * G))) :=
  isUnitVec_mrtBeamformer hne

/-- Global optimality (`IsMaxOn`) of `mrtBeamformer (h_row ᵥ* (Θ * G))` for maximizing
$\mathbf{w} \mapsto |\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\mathbf{w}|^2$ over the
unit-norm TBF set `{w | IsUnitVec w}` for a fixed RIS matrix $\mathbf{\Theta}$. -/
theorem isMaxOn_misoChannelGain_mrtBeamformer {N M : ℕ} (h_row : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    IsMaxOn (fun w ↦ misoChannelGain h_row Θ G w) {w | IsUnitVec w}
      (mrtBeamformer (h_row ᵥ* (Θ * G))) := by
  intro w hw
  exact (misoChannelGain_le_sum_norm_sq_vecMul h_row Θ G hw).trans_eq
    (misoChannelGain_mrtBeamformer h_row Θ G).symm

/-- Global achievable-rate optimality (`IsMaxOn`) of `mrtBeamformer (h_row ᵥ* (Θ * G))` over
`{w | IsUnitVec w}` for a fixed RIS matrix $\mathbf{\Theta}$ when $P_t \ge 0$. -/
theorem isMaxOn_misoAchievableRate_mrtBeamformer {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t)
    (σ_n : ℝ) (h_row : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) :
    IsMaxOn (fun w ↦ misoAchievableRate P_t σ_n h_row Θ G w) {w | IsUnitVec w}
      (mrtBeamformer (h_row ᵥ* (Θ * G))) := by
  intro w hw
  exact misoAchievableRate_le_misoAchievableRate hPt σ_n h_row G
    (isMaxOn_misoChannelGain_mrtBeamformer h_row Θ G hw)

/-! ### Algorithm 1: Alternating Optimization for Single-User MISO Systems -/

/-- Right permutation matrix $\mathbf{J}_r$ sorting the entry moduli of $\mathbf{h}^{\mathrm{H}}$
in ascending order (Algorithm 1, Step 1). -/
noncomputable def misoSortRightPerm {N : ℕ} (h_row : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖)

theorem misoSortRightPerm_def {N : ℕ} (h_row : Fin N → ℂ) :
    misoSortRightPerm h_row = sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖) := by
  rfl

/-- Left permutation matrix $\mathbf{J}_t$ sorting the entry moduli of the effective column
vector $\mathbf{G}\mathbf{w}$ in ascending order (Algorithm 1, Step 4). -/
noncomputable def misoSortLeftPerm {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sortLeftPermMatrix (Tuple.sort fun i ↦ ‖(G *ᵥ w) i‖)

theorem misoSortLeftPerm_def {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoSortLeftPerm G w = sortLeftPermMatrix (Tuple.sort fun i ↦ ‖(G *ᵥ w) i‖) := by
  rfl

/-- Optimal non-diagonal RIS phase shift matrix $\mathbf{\widetilde{\Theta}}$ for a given TBF
vector $\mathbf{w}$ in Algorithm 1. -/
noncomputable def misoAltOptPhase {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  optimalNonDiagPhaseMatrix h_row (G *ᵥ w)

theorem misoAltOptPhase_def {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAltOptPhase h_row G w = optimalNonDiagPhaseMatrix h_row (G *ᵥ w) := by
  rfl

/-- Factorized representation $\mathbf{\widetilde{\Theta}} =
\mathbf{J}_r \overline{\mathbf{\Theta}} \mathbf{J}_t$ matching Algorithm 1 Steps 4–5, where
$\theta_i = -(\angle[\mathbf{h}^{\mathrm{H}}\mathbf{J}_r]_i +
\angle[\mathbf{J}_t\mathbf{G}\mathbf{w}]_i)$. -/
theorem misoAltOptPhase_eq_sortRight_diag_sortLeft {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAltOptPhase h_row G w =
      misoSortRightPerm h_row *
        diagPhaseMatrix (coherentDiagPhase
          (h_row ᵥ* misoSortRightPerm h_row)
          (misoSortLeftPerm G w *ᵥ (G *ᵥ w))) *
        misoSortLeftPerm G w := by
  rw [misoAltOptPhase_def, optimalNonDiagPhaseMatrix_def, optimalDiagAngles_def,
    misoSortRightPerm_def, misoSortLeftPerm_def]

/-- Wrapped factorized representation of `misoAltOptPhase` with diagonal phases reduced into
$[0, 2\pi)$. -/
theorem misoAltOptPhase_eq_wrapped_sortRight_diag_sortLeft {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAltOptPhase h_row G w =
      misoSortRightPerm h_row *
        diagPhaseMatrix (coherentDiagPhaseWrapped
          (h_row ᵥ* misoSortRightPerm h_row)
          (misoSortLeftPerm G w *ᵥ (G *ᵥ w))) *
        misoSortLeftPerm G w := by
  rw [misoAltOptPhase_eq_sortRight_diag_sortLeft, coherentDiagPhaseWrapped_def,
    diagPhaseMatrix_phaseWrap2Pi]

theorem misoAltOptPhase_mem_unitaryGroup {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAltOptPhase h_row G w ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  optimalNonDiagPhaseMatrix_mem_unitaryGroup h_row (G *ᵥ w)

/-- `misoAltOptPhase` lies in the $[0, 2\pi)$-constrained feasible set `nonDiagPhaseMatrices N`.
-/
theorem misoAltOptPhase_mem_nonDiagPhaseMatrices {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAltOptPhase h_row G w ∈ nonDiagPhaseMatrices N :=
  optimalNonDiagPhaseMatrix_mem_nonDiagPhaseMatrices h_row (G *ᵥ w)

/-- Exact MISO channel gain attained by `misoAltOptPhase h_row G w` for a fixed TBF vector
$\mathbf{w}$. -/
theorem misoChannelGain_misoAltOptPhase {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoChannelGain h_row (misoAltOptPhase h_row G w) G w =
      (∑ k : Fin N, TauCeti.orderStatistic k (fun i ↦ ‖(G *ᵥ w) i‖) *
        TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖)) ^ 2 := by
  rw [misoChannelGain_eq_sisoChannelGain, misoAltOptPhase_def]
  exact sisoChannelGain_optimalNonDiagPhaseMatrix h_row (G *ᵥ w)

/-- Global optimality (`IsMaxOn`) of `misoAltOptPhase h_row G w` over `nonDiagPhaseMatrices N`
for a fixed TBF vector $\mathbf{w}$. -/
theorem isMaxOn_misoChannelGain_misoAltOptPhase {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    IsMaxOn (fun Θ ↦ misoChannelGain h_row Θ G w) (nonDiagPhaseMatrices N)
      (misoAltOptPhase h_row G w) := by
  intro Θ hΘ
  change misoChannelGain h_row Θ G w ≤ misoChannelGain h_row (misoAltOptPhase h_row G w) G w
  rw [misoChannelGain_eq_sisoChannelGain, misoChannelGain_eq_sisoChannelGain, misoAltOptPhase_def]
  exact isMaxOn_sisoChannelGain_optimalNonDiagPhaseMatrix h_row (G *ᵥ w) hΘ

/-- Global achievable-rate optimality (`IsMaxOn`) of `misoAltOptPhase h_row G w` over
`nonDiagPhaseMatrices N` for a fixed TBF vector $\mathbf{w}$ when $P_t \ge 0$. -/
theorem isMaxOn_misoAchievableRate_misoAltOptPhase {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t)
    (σ_n : ℝ) (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    IsMaxOn (fun Θ ↦ misoAchievableRate P_t σ_n h_row Θ G w) (nonDiagPhaseMatrices N)
      (misoAltOptPhase h_row G w) := by
  intro Θ hΘ
  exact misoAchievableRate_le_misoAchievableRate hPt σ_n h_row G
    (isMaxOn_misoChannelGain_misoAltOptPhase h_row G w hΘ)

/-- One full alternating-optimization TBF update step of Algorithm 1: given $\mathbf{w}$, update
$\mathbf{\widetilde{\Theta}} = \mathrm{misoAltOptPhase}(\mathbf{h}^{\mathrm{H}}, \mathbf{G},
\mathbf{w})$ and apply MRT to $\mathbf{h}^{\mathrm{H}}\mathbf{\widetilde{\Theta}}\mathbf{G}$
(retaining $\mathbf{w}$ in the degenerate zero-channel case so unit norm is preserved). -/
noncomputable def misoAltOptStep {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) : Fin M → ℂ :=
  if h_row ᵥ* (misoAltOptPhase h_row G w * G) = 0 then w
  else mrtBeamformer (h_row ᵥ* (misoAltOptPhase h_row G w * G))

theorem misoAltOptStep_def {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoAltOptStep h_row G w =
      if h_row ᵥ* (misoAltOptPhase h_row G w * G) = 0 then w
      else mrtBeamformer (h_row ᵥ* (misoAltOptPhase h_row G w * G)) := by
  rfl

theorem misoAltOptStep_of_eq_zero {N M : ℕ} {h_row : Fin N → ℂ}
    {G : Matrix (Fin N) (Fin M) ℂ} {w : Fin M → ℂ}
    (h0 : h_row ᵥ* (misoAltOptPhase h_row G w * G) = 0) :
    misoAltOptStep h_row G w = w := by
  simp [misoAltOptStep_def, h0]

theorem misoAltOptStep_of_ne_zero {N M : ℕ} {h_row : Fin N → ℂ}
    {G : Matrix (Fin N) (Fin M) ℂ} {w : Fin M → ℂ}
    (hne : h_row ᵥ* (misoAltOptPhase h_row G w * G) ≠ 0) :
    misoAltOptStep h_row G w = mrtBeamformer (h_row ᵥ* (misoAltOptPhase h_row G w * G)) := by
  simp [misoAltOptStep_def, hne]

/-- `misoAltOptStep` preserves the unit-norm TBF constraint `IsUnitVec`. -/
theorem isUnitVec_misoAltOptStep {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w : Fin M → ℂ} (hw : IsUnitVec w) :
    IsUnitVec (misoAltOptStep h_row G w) := by
  by_cases h0 : h_row ᵥ* (misoAltOptPhase h_row G w * G) = 0
  · rw [misoAltOptStep_of_eq_zero h0]
    exact hw
  · rw [misoAltOptStep_of_ne_zero h0]
    exact isUnitVec_mrtBeamformer h0

/-- Iterates $\mathbf{w}^{(t)}$ generated by Algorithm 1 starting from an initial TBF vector
$\mathbf{w}^{(0)}$. -/
noncomputable def misoAltOptIter {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) : ℕ → Fin M → ℂ
  | 0 => w₀
  | t + 1 => misoAltOptStep h_row G (misoAltOptIter h_row G w₀ t)

@[simp]
theorem misoAltOptIter_zero {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) :
    misoAltOptIter h_row G w₀ 0 = w₀ := by
  rfl

@[simp]
theorem misoAltOptIter_succ {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) :
    misoAltOptIter h_row G w₀ (t + 1) = misoAltOptStep h_row G (misoAltOptIter h_row G w₀ t) := by
  rfl

/-- Every iterate $\mathbf{w}^{(t)}$ of Algorithm 1 satisfies `IsUnitVec` when $\mathbf{w}^{(0)}$
is unit-norm. -/
theorem isUnitVec_misoAltOptIter {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) (t : ℕ) :
    IsUnitVec (misoAltOptIter h_row G w₀ t) := by
  induction t with
  | zero => exact hw₀
  | succ t ih => exact isUnitVec_misoAltOptStep h_row G ih

/-- Substep 1 of Algorithm 1 (active MRT update at fixed RIS phase matrix): updating
$\mathbf{w} \mapsto \mathrm{misoAltOptStep}(\mathbf{h}^{\mathrm{H}}, \mathbf{G}, \mathbf{w})$
does not decrease the channel gain at $\mathbf{\Theta} =
  \mathrm{misoAltOptPhase}(\mathbf{h}^{\mathrm{H}}, \mathbf{G}, \mathbf{w})$. -/
theorem misoChannelGain_le_misoAltOptStep {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w : Fin M → ℂ} (hw : IsUnitVec w) :
    misoChannelGain h_row (misoAltOptPhase h_row G w) G w ≤
      misoChannelGain h_row (misoAltOptPhase h_row G w) G (misoAltOptStep h_row G w) := by
  by_cases h0 : h_row ᵥ* (misoAltOptPhase h_row G w * G) = 0
  · rw [misoAltOptStep_of_eq_zero h0]
  · rw [misoAltOptStep_of_ne_zero h0]
    exact isMaxOn_misoChannelGain_mrtBeamformer h_row (misoAltOptPhase h_row G w) G hw

/-- Substep 2 of Algorithm 1 (passive RIS phase update at updated TBF vector $\mathbf{w}'$):
re-optimizing $\mathbf{\Theta}$ for $\mathbf{w}' =
  \mathrm{misoAltOptStep}(\mathbf{h}^{\mathrm{H}}, \mathbf{G},
    \mathbf{w})$ further increases or maintains the channel gain. -/
theorem misoChannelGain_misoAltOptStep_le_phase {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w : Fin M → ℂ) :
    misoChannelGain h_row (misoAltOptPhase h_row G w) G (misoAltOptStep h_row G w) ≤
      misoChannelGain h_row (misoAltOptPhase h_row G (misoAltOptStep h_row G w)) G
        (misoAltOptStep h_row G w) :=
  isMaxOn_misoChannelGain_misoAltOptPhase h_row G (misoAltOptStep h_row G w)
    (misoAltOptPhase_mem_nonDiagPhaseMatrices h_row G w)

/-- Combined two-step monotonic ascent of `misoChannelGain` across one full iteration of
Algorithm 1. -/
theorem misoChannelGain_misoAltOptStep_ge {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w : Fin M → ℂ} (hw : IsUnitVec w) :
    misoChannelGain h_row (misoAltOptPhase h_row G w) G w ≤
      misoChannelGain h_row (misoAltOptPhase h_row G (misoAltOptStep h_row G w)) G
        (misoAltOptStep h_row G w) :=
  (misoChannelGain_le_misoAltOptStep h_row G hw).trans
    (misoChannelGain_misoAltOptStep_le_phase h_row G w)

/-- Sequence of objective channel gains
$g^{(t)} = |\mathbf{h}^{\mathrm{H}}\mathbf{\widetilde{\Theta}}^{(t)}\mathbf{G}\mathbf{w}^{(t)}|^2$
generated by Algorithm 1. -/
noncomputable def misoAltOptGainSeq {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) : ℝ :=
  misoChannelGain h_row (misoAltOptPhase h_row G (misoAltOptIter h_row G w₀ t)) G
    (misoAltOptIter h_row G w₀ t)

theorem misoAltOptGainSeq_def {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) :
    misoAltOptGainSeq h_row G w₀ = fun t ↦
      misoChannelGain h_row (misoAltOptPhase h_row G (misoAltOptIter h_row G w₀ t)) G
        (misoAltOptIter h_row G w₀ t) := by
  rfl

theorem misoAltOptGainSeq_apply {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) :
    misoAltOptGainSeq h_row G w₀ t =
      misoChannelGain h_row (misoAltOptPhase h_row G (misoAltOptIter h_row G w₀ t)) G
        (misoAltOptIter h_row G w₀ t) := by
  rfl

theorem misoAltOptGainSeq_nonneg {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) :
    0 ≤ misoAltOptGainSeq h_row G w₀ t :=
  misoChannelGain_nonneg _ _ _ _

/-- Monotonicity of the channel-gain sequence `misoAltOptGainSeq` generated by Algorithm 1 when
initialized with a unit-norm TBF vector $\mathbf{w}^{(0)}$. -/
theorem monotone_misoAltOptGainSeq {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    Monotone (misoAltOptGainSeq h_row G w₀) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [misoAltOptGainSeq_apply, misoAltOptGainSeq_apply, misoAltOptIter_succ]
  exact misoChannelGain_misoAltOptStep_ge h_row G (isUnitVec_misoAltOptIter h_row G hw₀ t)

/-- Sequence of achievable rates $R_{\mathrm{MISO}}^{(t)}$ generated by Algorithm 1. -/
noncomputable def misoAltOptRateSeq {N M : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) : ℝ :=
  misoAchievableRate P_t σ_n h_row (misoAltOptPhase h_row G (misoAltOptIter h_row G w₀ t)) G
    (misoAltOptIter h_row G w₀ t)

theorem misoAltOptRateSeq_def {N M : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) :
    misoAltOptRateSeq P_t σ_n h_row G w₀ = fun t ↦
      misoAchievableRate P_t σ_n h_row (misoAltOptPhase h_row G (misoAltOptIter h_row G w₀ t)) G
        (misoAltOptIter h_row G w₀ t) := by
  rfl

theorem misoAltOptRateSeq_apply {N M : ℕ} (P_t σ_n : ℝ) (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) :
    misoAltOptRateSeq P_t σ_n h_row G w₀ t =
      Real.logb 2 (1 + (P_t / σ_n ^ 2) * misoAltOptGainSeq h_row G w₀ t) := by
  rfl

theorem misoAltOptRateSeq_nonneg {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (w₀ : Fin M → ℂ) (t : ℕ) :
    0 ≤ misoAltOptRateSeq P_t σ_n h_row G w₀ t :=
  misoAchievableRate_nonneg hPt σ_n _ _ _ _

/-- Monotonicity of the achievable-rate sequence `misoAltOptRateSeq` generated by Algorithm 1 for
$P_t \ge 0$ and unit-norm initial TBF vector $\mathbf{w}^{(0)}$. -/
theorem monotone_misoAltOptRateSeq {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    Monotone (misoAltOptRateSeq P_t σ_n h_row G w₀) := by
  intro s t hst
  exact misoAchievableRate_le_misoAchievableRate hPt σ_n h_row G
    (monotone_misoAltOptGainSeq h_row G hw₀ hst)

private lemma sum_norm_sq_nonDiagPhaseMatrix_mulVec {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (v : Fin N → ℂ) :
    ∑ i : Fin N, ‖(nonDiagPhaseMatrix σ θ *ᵥ v) i‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nonDiagPhaseMatrix_mulVec_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Uniform Cauchy-Schwarz / Frobenius upper bound on `misoChannelGain` over the entire feasible
set `nonDiagPhaseMatrices N ×ˢ {w | IsUnitVec w}`:
$|\mathbf{h}^{\mathrm{H}}\mathbf{\Theta}\mathbf{G}\mathbf{w}|^2 \le
\|\mathbf{h}^{\mathrm{H}}\|_2^2 \, \|\mathbf{G}\|_F^2$. -/
theorem misoChannelGain_le_frobenius_bound {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θ ∈ nonDiagPhaseMatrices N) {w : Fin M → ℂ} (hw : IsUnitVec w) :
    misoChannelGain h_row Θ G w ≤
      (∑ i : Fin N, ‖h_row i‖ ^ 2) * (∑ i : Fin N, ∑ m : Fin M, ‖G i m‖ ^ 2) := by
  obtain ⟨σ, θ, _, rfl⟩ := mem_nonDiagPhaseMatrices_iff.mp hΘ
  rw [misoChannelGain_def]
  have hcs :
      ‖h_row ⬝ᵥ (nonDiagPhaseMatrix σ θ *ᵥ (G *ᵥ w))‖ ^ 2 ≤
        (∑ i : Fin N, ‖h_row i‖ ^ 2) *
          (∑ i : Fin N, ‖(nonDiagPhaseMatrix σ θ *ᵥ (G *ᵥ w)) i‖ ^ 2) :=
    norm_dotProduct_sq_le h_row (nonDiagPhaseMatrix σ θ *ᵥ (G *ᵥ w))
  have hunit :
      ∑ i : Fin N, ‖(nonDiagPhaseMatrix σ θ *ᵥ (G *ᵥ w)) i‖ ^ 2 =
        ∑ i : Fin N, ‖(G *ᵥ w) i‖ ^ 2 :=
    sum_norm_sq_nonDiagPhaseMatrix_mulVec σ θ (G *ᵥ w)
  have hGw :
      ∑ i : Fin N, ‖(G *ᵥ w) i‖ ^ 2 ≤
        ∑ i : Fin N, ∑ m : Fin M, ‖G i m‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖(fun m ↦ G i m) ⬝ᵥ w‖ ^ 2 ≤ ∑ m : Fin M, ‖G i m‖ ^ 2
    exact norm_dotProduct_sq_le_sum_norm_sq (fun m ↦ G i m) w hw
  calc ‖h_row ⬝ᵥ (nonDiagPhaseMatrix σ θ *ᵥ (G *ᵥ w))‖ ^ 2
      ≤ (∑ i : Fin N, ‖h_row i‖ ^ 2) *
          (∑ i : Fin N, ‖(nonDiagPhaseMatrix σ θ *ᵥ (G *ᵥ w)) i‖ ^ 2) := hcs
    _ = (∑ i : Fin N, ‖h_row i‖ ^ 2) * (∑ i : Fin N, ‖(G *ᵥ w) i‖ ^ 2) := by rw [hunit]
    _ ≤ (∑ i : Fin N, ‖h_row i‖ ^ 2) * (∑ i : Fin N, ∑ m : Fin M, ‖G i m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hGw (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Boundedness above of the channel-gain sequence `misoAltOptGainSeq` generated by Algorithm 1.
-/
theorem bddAbove_misoAltOptGainSeq {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    BddAbove (Set.range (misoAltOptGainSeq h_row G w₀)) := by
  refine ⟨(∑ i : Fin N, ‖h_row i‖ ^ 2) * (∑ i : Fin N, ∑ m : Fin M, ‖G i m‖ ^ 2), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact misoChannelGain_le_frobenius_bound h_row G
    (misoAltOptPhase_mem_nonDiagPhaseMatrices h_row G _)
    (isUnitVec_misoAltOptIter h_row G hw₀ t)

/-- Boundedness above of the achievable-rate sequence `misoAltOptRateSeq` for $P_t \ge 0$. -/
theorem bddAbove_misoAltOptRateSeq {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    BddAbove (Set.range (misoAltOptRateSeq P_t σ_n h_row G w₀)) := by
  let B := (∑ i : Fin N, ‖h_row i‖ ^ 2) * (∑ i : Fin N, ∑ m : Fin M, ‖G i m‖ ^ 2)
  refine ⟨Real.logb 2 (1 + (P_t / σ_n ^ 2) * B), ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [misoAltOptRateSeq_apply]
  have hsnr : 0 ≤ P_t / σ_n ^ 2 := div_nonneg hPt (sq_nonneg σ_n)
  have h1 : 0 < 1 + (P_t / σ_n ^ 2) * misoAltOptGainSeq h_row G w₀ t := by
    have : 0 ≤ (P_t / σ_n ^ 2) * misoAltOptGainSeq h_row G w₀ t :=
      mul_nonneg hsnr (misoAltOptGainSeq_nonneg h_row G w₀ t)
    linarith
  have hle : misoAltOptGainSeq h_row G w₀ t ≤ B :=
    misoChannelGain_le_frobenius_bound h_row G
      (misoAltOptPhase_mem_nonDiagPhaseMatrices h_row G _)
      (isUnitVec_misoAltOptIter h_row G hw₀ t)
  exact Real.logb_le_logb_of_le (by norm_num) h1
    (add_le_add_right (mul_le_mul_of_nonneg_left hle hsnr) 1)

/-- Convergence of the channel-gain sequence `misoAltOptGainSeq` to its supremum as
$t \to \infty$. -/
theorem tendsto_misoAltOptGainSeq_ciSup {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    Tendsto (misoAltOptGainSeq h_row G w₀) atTop
      (𝓝 (⨆ t, misoAltOptGainSeq h_row G w₀ t)) :=
  tendsto_atTop_ciSup (monotone_misoAltOptGainSeq h_row G hw₀)
    (bddAbove_misoAltOptGainSeq h_row G hw₀)

/-- Existence of a finite limit $L \in \mathbb{R}$ for the channel-gain sequence
`misoAltOptGainSeq` generated by Algorithm 1. -/
theorem tendsto_misoAltOptGainSeq {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    ∃ L : ℝ, Tendsto (misoAltOptGainSeq h_row G w₀) atTop (𝓝 L) :=
  ⟨⨆ t, misoAltOptGainSeq h_row G w₀ t, tendsto_misoAltOptGainSeq_ciSup h_row G hw₀⟩

/-- Convergence of the achievable-rate sequence `misoAltOptRateSeq` to its supremum when
$P_t \ge 0$. -/
theorem tendsto_misoAltOptRateSeq_ciSup {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀) :
    Tendsto (misoAltOptRateSeq P_t σ_n h_row G w₀) atTop
      (𝓝 (⨆ t, misoAltOptRateSeq P_t σ_n h_row G w₀ t)) :=
  tendsto_atTop_ciSup (monotone_misoAltOptRateSeq hPt σ_n h_row G hw₀)
    (bddAbove_misoAltOptRateSeq hPt σ_n h_row G hw₀)

/-- Finite-threshold termination of Algorithm 1 (Step 7): for every precision threshold
$\varepsilon > 0$ and unit-norm initial TBF vector $\mathbf{w}^{(0)}$, there exists an iteration
index $t \in \mathbb{N}$ whose objective increment is strictly smaller than $\varepsilon$. -/
theorem exists_misoAltOpt_increment_lt {N M : ℕ} (h_row : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, misoAltOptGainSeq h_row G w₀ (t + 1) - misoAltOptGainSeq h_row G w₀ t < ε := by
  obtain ⟨L, hL⟩ := tendsto_misoAltOptGainSeq h_row G hw₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
  refine ⟨N₀, ?_⟩
  have h1 : |misoAltOptGainSeq h_row G w₀ (N₀ + 1) - L| < ε / 2 := by
    simpa [Real.dist_eq] using hN₀ (N₀ + 1) (Nat.le_succ N₀)
  have h0 : |misoAltOptGainSeq h_row G w₀ N₀ - L| < ε / 2 := by
    simpa [Real.dist_eq] using hN₀ N₀ le_rfl
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h0).1]

/-- Finite-threshold termination of Algorithm 1 in terms of the achievable-rate increment when
$P_t \ge 0$. -/
theorem exists_misoAltOpt_rate_increment_lt {N M : ℕ} {P_t : ℝ} (hPt : 0 ≤ P_t) (σ_n : ℝ)
    (h_row : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) {w₀ : Fin M → ℂ} (hw₀ : IsUnitVec w₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ,
      misoAltOptRateSeq P_t σ_n h_row G w₀ (t + 1) -
        misoAltOptRateSeq P_t σ_n h_row G w₀ t < ε := by
  have hL := tendsto_misoAltOptRateSeq_ciSup hPt σ_n h_row G hw₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
  refine ⟨N₀, ?_⟩
  have h1 : |misoAltOptRateSeq P_t σ_n h_row G w₀ (N₀ + 1) -
      ⨆ t, misoAltOptRateSeq P_t σ_n h_row G w₀ t| < ε / 2 := by
    simpa [Real.dist_eq] using hN₀ (N₀ + 1) (Nat.le_succ N₀)
  have h0 : |misoAltOptRateSeq P_t σ_n h_row G w₀ N₀ -
      ⨆ t, misoAltOptRateSeq P_t σ_n h_row G w₀ t| < ε / 2 := by
    simpa [Real.dist_eq] using hN₀ N₀ le_rfl
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h0).1]

/-- Joint non-vacuity witness confirming that all MISO optimization and Algorithm 1 hypotheses
(`0 < P_t`, `σ_n ≠ 0`, `Θ ∈ nonDiagPhaseMatrices 2`, `IsUnitVec w₀`, non-vanishing equivalent
channel, and strictly positive MISO channel gain and rate) are simultaneously inhabited on a
$2 \times 2$ system. -/
theorem exists_misoBeamforming_nondegenerate_witness :
    ∃ (P_t σ_n : ℝ) (h_row : Fin 2 → ℂ) (Θ : Matrix (Fin 2) (Fin 2) ℂ)
      (G : Matrix (Fin 2) (Fin 2) ℂ) (w₀ : Fin 2 → ℂ),
      0 < P_t ∧ σ_n ≠ 0 ∧ Θ ∈ nonDiagPhaseMatrices 2 ∧ IsUnitVec w₀ ∧
        h_row ᵥ* (Θ * G) ≠ 0 ∧ 0 < misoChannelGain h_row Θ G w₀ ∧
        0 < misoAchievableRate P_t σ_n h_row Θ G w₀ := by
  refine ⟨1, 1, fun _ ↦ 1, nonDiagPhaseMatrix 1 0, 1, ![1, 0],
    zero_lt_one, one_ne_zero, nonDiagPhaseMatrix_mem_nonDiagPhaseMatrices 1 0, ?_, ?_, ?_, ?_⟩
  · rw [isUnitVec_def, Fin.sum_univ_two]
    simp
  · intro h0
    have h00 := congr_fun h0 0
    simp [nonDiagPhaseMatrix_one, Matrix.vecMul, dotProduct] at h00
  · rw [misoChannelGain_def]
    have hval : (fun _ : Fin 2 ↦ (1 : ℂ)) ⬝ᵥ
        (nonDiagPhaseMatrix (1 : Equiv.Perm (Fin 2)) 0 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ![1, 0])) = 1 := by
      rw [nonDiagPhaseMatrix_one, diagPhaseMatrix_zero, Matrix.one_mulVec, Matrix.one_mulVec,
        dotProduct, Fin.sum_univ_two]
      simp
    rw [hval]
    norm_num
  · rw [misoAchievableRate_def]
    refine Real.logb_pos (by norm_num) ?_
    have hpos : 0 < misoChannelGain (fun _ : Fin 2 ↦ (1 : ℂ)) (nonDiagPhaseMatrix 1 0) 1 ![1,
      0] := by
      rw [misoChannelGain_def]
      have hval : (fun _ : Fin 2 ↦ (1 : ℂ)) ⬝ᵥ
          (nonDiagPhaseMatrix (1 : Equiv.Perm (Fin 2)) 0 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            ![1, 0])) = 1 := by
        rw [nonDiagPhaseMatrix_one, diagPhaseMatrix_zero, Matrix.one_mulVec, Matrix.one_mulVec,
          dotProduct, Fin.sum_univ_two]
        simp
      rw [hval]
      norm_num
    linarith

end Papers.arxiv_2203_08184
