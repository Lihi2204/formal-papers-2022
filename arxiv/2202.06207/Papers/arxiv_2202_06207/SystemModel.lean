module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems",
   arXiv:2202.06207 (v1), https://arxiv.org/abs/2202.06207. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Nat.Dist
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2202_06207.ComplexWishart
public import Papers.arxiv_2202_06207.MatrixHelpers

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Downlink and Uplink ISAC System Model, Covariance Identities, and Rate Regions

This module formalizes the baseband signal models, average power constraints,
interference-plus-noise covariance identities, dirty-paper coding (DPC) and minimum mean-square
error successive interference cancellation (MMSE-SIC) communication rates, water-filling radar
sensing rates, frequency-division sensing and communications (FDSAC) benchmarks,
communication-sensing rate regions, and exponential Toeplitz correlation matrices of Ouyang, Liu,
and Yang (arXiv:2202.06207v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_06207.downlinkUserSignal`, `Papers.arxiv_2202_06207.downlinkSensingEcho`,
  `Papers.arxiv_2202_06207.uplinkReceivedEcho`, `Papers.arxiv_2202_06207.SatisfiesRadarPower`,
  `Papers.arxiv_2202_06207.SatisfiesDownlinkCommPower`, and
  `Papers.arxiv_2202_06207.SatisfiesUplinkCommPower` — baseband signal models and power budgets.
* `Papers.arxiv_2202_06207.powerSimplex`, `Papers.arxiv_2202_06207.downlinkSumCRFromCols`,
  `Papers.arxiv_2202_06207.downlinkSumCR`, `Papers.arxiv_2202_06207.downlinkOutageProb`, and
  `Papers.arxiv_2202_06207.downlinkECR` — downlink DPC sum rate, outage probability, and ECR.
* `Papers.arxiv_2202_06207.downlink_interferencePlusNoise_cov`,
  `Papers.arxiv_2202_06207.varrhoSq`, and
  `Papers.arxiv_2202_06207.uplink_interferencePlusNoise_cov` — aggregate interference-plus-noise
  covariance identities.
* `Papers.arxiv_2202_06207.sensingMIFormula`, `Papers.arxiv_2202_06207.maxSensingRate`, and
  `Papers.arxiv_2202_06207.maxSensingRate_eq_waterFilling` — sensing mutual information and
  water-filling maximal sensing rate.
* `Papers.arxiv_2202_06207.uplinkSlotCR`, `Papers.arxiv_2202_06207.uplinkSumCR`,
  `Papers.arxiv_2202_06207.uplinkSumCRFromCols`, `Papers.arxiv_2202_06207.uplinkOutageProb`,
  and `Papers.arxiv_2202_06207.uplinkECR` — uplink MMSE-SIC sum rate, outage probability, and ECR.
* `Papers.arxiv_2202_06207.downlinkFDSACECR`, `Papers.arxiv_2202_06207.downlinkFDSACMaxSR`,
  `Papers.arxiv_2202_06207.uplinkFDSACECR`, `Papers.arxiv_2202_06207.uplinkFDSACMaxSR`,
  `Papers.arxiv_2202_06207.downlinkISACRateRegion`,
  `Papers.arxiv_2202_06207.uplinkISACRateRegion`,
  `Papers.arxiv_2202_06207.downlinkFDSACRateRegion`,
  `Papers.arxiv_2202_06207.uplinkFDSACRateRegion`, `Papers.arxiv_2202_06207.toeplitzCorrMatrix`,
  and `Papers.arxiv_2202_06207.posDef_toeplitzCorrMatrix_two` — FDSAC rates, CR-SR rate regions,
  and exponential Toeplitz correlation matrices.

## Source correspondence

* Section II (Eqs. (1)–(3)): `downlinkUserSignal`, `downlinkSensingEcho`, `uplinkReceivedEcho`,
  `SatisfiesRadarPower`, `SatisfiesDownlinkCommPower`, and `SatisfiesUplinkCommPower`.
* Section III-A, Section III-B, and Appendix C (Eqs. (4), (7)–(8)): `downlinkSumCR`,
  `downlinkOutageProb`, `downlinkECR`, `downlink_interferencePlusNoise_cov`, `sensingMIFormula`,
  and `maxSensingRate_eq_waterFilling`.
* Section III-C and Section IV-C: `downlinkFDSACECR`, `downlinkFDSACMaxSR`, `uplinkFDSACECR`,
  and `uplinkFDSACMaxSR`.
* Section IV-A and Section IV-B (Eqs. (9)–(11)): `varrhoSq`, `uplink_interferencePlusNoise_cov`,
  `uplinkSlotCR`, `uplinkSumCR`, `uplinkOutageProb`, and `uplinkECR`.
* Section V and Section VI (Eqs. (13)–(16)): `downlinkISACRateRegion`, `uplinkISACRateRegion`,
  `downlinkFDSACRateRegion`, `uplinkFDSACRateRegion`, and `toeplitzCorrMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix MatrixOrder ENNReal Topology

namespace Papers.arxiv_2202_06207

/-! ### 0. Internal analytic and probabilistic helpers -/

private lemma continuous_finsetSum {α ι : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] {β : Type*} [TopologicalSpace β] (s : Finset ι) {f : ι → β → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finsetSum {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) : Integrable (fun ω ↦ star (f ω)) P :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hf

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def, ← probReal_univ (μ := P), measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P Set.univ) (measure_mono (Set.subset_univ s))

private lemma logb_det_one_add_le_trace_div_log {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) : Real.logb 2 (1 + B).det.re ≤ B.trace.re / Real.log 2 := by
  have h1 : 1 + B = 1 - (-1 : ℂ) • B := by simp
  have hdet_eq : (1 + B).det.re = ∏ i : Fin n, (1 + hB.isHermitian.eigenvalues i) := by
    rw [h1, hB.isHermitian.det_one_sub_smul (-1)]
    have hprod : (∏ j : Fin n, (1 - (-1 : ℂ) * (hB.isHermitian.eigenvalues j : ℂ))) =
        ((∏ i : Fin n, (1 + hB.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_; push_cast; ring
    exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)
  have hlog : Real.log (1 + B).det.re ≤ B.trace.re := by
    rw [hdet_eq, Real.log_prod]
    · have htr_ev : B.trace.re = ∑ i : Fin n, hB.isHermitian.eigenvalues i := by
        rw [hB.isHermitian.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
      rw [htr_ev]; refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + hB.isHermitian.eigenvalues i by
        linarith [hB.eigenvalues_nonneg i])]
    · intro i _; linarith [hB.eigenvalues_nonneg i]
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le

private lemma integral_mul_eq_mul_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y P)
    {φ : α → ℂ} {ψ : β → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hX : Integrable (fun ω ↦ φ (X ω)) P) (hY : Integrable (fun ω ↦ ψ (Y ω)) P) :
    Integrable (fun ω ↦ φ (X ω) * ψ (Y ω)) P ∧
      ∫ ω, φ (X ω) * ψ (Y ω) ∂P = (∫ ω, φ (X ω) ∂P) * (∫ ω, ψ (Y ω) ∂P) := by
  have hind : IndepFun (fun ω ↦ φ (X ω)) (fun ω ↦ ψ (Y ω)) P := hXY.comp hφ hψ
  exact ⟨hind.integrable_mul hX hY, hind.integral_fun_mul_eq_mul_integral hX.1 hY.1⟩

private lemma integral_star_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) (h0 : ∫ ω, f ω ∂P = 0) : ∫ ω, star (f ω) ∂P = 0 := by
  simpa [h0] using ContinuousLinearMap.integral_comp_comm
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap hf

private lemma integral_add_mul_star_add_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' Y Y' : Ω → ℂ}
    (hX : Integrable X P) (hX' : Integrable X' P) (hY : Integrable Y P) (hY' : Integrable Y' P)
    (hXX' : Integrable (fun ω ↦ X ω * star (X' ω)) P)
    (hYY' : Integrable (fun ω ↦ Y ω * star (Y' ω)) P)
    (hXY'_ind : IndepFun X (fun ω ↦ star (Y' ω)) P)
    (hYX'_ind : IndepFun Y (fun ω ↦ star (X' ω)) P)
    (hY0 : ∫ ω, Y ω ∂P = 0) (hY'0 : ∫ ω, Y' ω ∂P = 0) :
    ∫ ω, (X ω + Y ω) * star (X' ω + Y' ω) ∂P =
      (∫ ω, X ω * star (X' ω) ∂P) + (∫ ω, Y ω * star (Y' ω) ∂P) := by
  have hXY'_int : Integrable (fun ω ↦ X ω * star (Y' ω)) P :=
    hXY'_ind.integrable_mul hX (integrable_star hY')
  have hYX'_int : Integrable (fun ω ↦ Y ω * star (X' ω)) P :=
    hYX'_ind.integrable_mul hY (integrable_star hX')
  have heq : (fun ω ↦ (X ω + Y ω) * star (X' ω + Y' ω)) =
      fun ω ↦ X ω * star (X' ω) + X ω * star (Y' ω) +
        Y ω * star (X' ω) + Y ω * star (Y' ω) := by ext ω; simp only [star_add]; ring
  rw [heq,
    integral_add (f := fun ω ↦ X ω * star (X' ω) + X ω * star (Y' ω) + Y ω * star (X' ω))
      (g := fun ω ↦ Y ω * star (Y' ω)) ((hXX'.add hXY'_int).add hYX'_int) hYY',
    integral_add (f := fun ω ↦ X ω * star (X' ω) + X ω * star (Y' ω))
      (g := fun ω ↦ Y ω * star (X' ω)) (hXX'.add hXY'_int) hYX'_int,
    integral_add (f := fun ω ↦ X ω * star (X' ω))
      (g := fun ω ↦ X ω * star (Y' ω)) hXX' hXY'_int,
    hXY'_ind.integral_fun_mul_eq_mul_integral hX.1 (integrable_star hY').1,
    hYX'_ind.integral_fun_mul_eq_mul_integral hY.1 (integrable_star hX').1,
    integral_star_eq_zero hY' hY'0, hY0, mul_zero, zero_mul, add_zero, add_zero]

/-! ### 1. Baseband signal models and power constraints -/

/-- Downlink received signal vector $\mathbf{y}_{\mathrm{d}, k} = (\mathbf{X}_{\mathrm{d}} +
\mathbf{S})^{\mathsf{H}} \mathbf{h}_{\mathrm{d}, k} + \mathbf{n}_{\mathrm{d}, k}$. -/
def downlinkUserSignal {M L : ℕ} (h_dk : Fin M → ℂ) (X_d S : Matrix (Fin M) (Fin L) ℂ)
    (n_dk : Fin L → ℂ) : Fin L → ℂ := (X_d + S)ᴴ *ᵥ h_dk + n_dk

/-- Definitional unfolding of `downlinkUserSignal`. -/
theorem downlinkUserSignal_def {M L : ℕ} (h_dk : Fin M → ℂ) (X_d S : Matrix (Fin M) (Fin L) ℂ)
    (n_dk : Fin L → ℂ) : downlinkUserSignal h_dk X_d S n_dk = (X_d + S)ᴴ *ᵥ h_dk + n_dk := rfl

/-- Conjugate-transpose form $\mathbf{y}_{\mathrm{d}, k}^{\mathsf{H}}$ of `downlinkUserSignal`. -/
theorem star_downlinkUserSignal {M L : ℕ} (h_dk : Fin M → ℂ) (X_d S : Matrix (Fin M) (Fin L) ℂ)
    (n_dk : Fin L → ℂ) :
    star (downlinkUserSignal h_dk X_d S n_dk) = (X_d + S)ᵀ *ᵥ star h_dk + star n_dk := by
  ext l; simp [downlinkUserSignal, Matrix.mulVec, dotProduct, mul_comm]

/-- Slot-wise conjugate form of `downlinkUserSignal`. -/
theorem star_downlinkUserSignal_apply {M L : ℕ} (h_dk : Fin M → ℂ)
    (X_d S : Matrix (Fin M) (Fin L) ℂ) (n_dk : Fin L → ℂ) (l : Fin L) :
    star (downlinkUserSignal h_dk X_d S n_dk l) =
      (star h_dk ⬝ᵥ (X_d + S).col l) + star (n_dk l) := by
  simp [downlinkUserSignal, Matrix.mulVec, dotProduct, mul_comm]

/-- Downlink radar sensing echo matrix $\mathbf{Y}_{\mathrm{d}} = \mathbf{G}^{\mathsf{H}}
(\mathbf{S} + \mathbf{X}_{\mathrm{d}}) + \mathbf{N}^{\mathsf{H}}$. -/
def downlinkSensingEcho {M N L : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (S X_d : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin L) (Fin N) ℂ) :
    Matrix (Fin N) (Fin L) ℂ := Gᴴ * (S + X_d) + N_matᴴ

/-- Definitional unfolding of `downlinkSensingEcho`. -/
theorem downlinkSensingEcho_def {M N L : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (S X_d : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin L) (Fin N) ℂ) :
    downlinkSensingEcho G S X_d N_mat = Gᴴ * (S + X_d) + N_matᴴ := rfl

/-- Uplink received echo matrix $\mathbf{Y}_{\mathrm{u}} = \mathbf{H}_{\mathrm{u}}
\mathbf{X}_{\mathrm{u}} + \mathbf{G}^{\mathsf{H}} \mathbf{S} + \mathbf{N}^{\mathsf{H}}$. -/
def uplinkReceivedEcho {M N K L : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ)
    (X_u : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin L) (Fin N) ℂ) :
    Matrix (Fin N) (Fin L) ℂ := H_u * X_u + Gᴴ * S + N_matᴴ

/-- Definitional unfolding of `uplinkReceivedEcho`. -/
theorem uplinkReceivedEcho_def {M N K L : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ)
    (X_u : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin L) (Fin N) ℂ) :
    uplinkReceivedEcho H_u X_u G S N_mat = H_u * X_u + Gᴴ * S + N_matᴴ := rfl

/-- Entrywise expansion of `uplinkReceivedEcho` as a sum over the $K$ uplink users. -/
theorem uplinkReceivedEcho_apply {M N K L : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ)
    (X_u : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin L) (Fin N) ℂ) (n : Fin N) (l : Fin L) :
    uplinkReceivedEcho H_u X_u G S N_mat n l =
      (∑ k : Fin K, H_u n k * X_u k l) + (Gᴴ * S) n l + star (N_mat l n) := by
  simp [uplinkReceivedEcho, Matrix.mul_apply]

/-- Radar waveform average power constraint $\mathrm{Re}(\mathrm{tr}(\mathbf{S}
\mathbf{S}^{\mathsf{H}})) \le p_{\mathrm{s}}$. -/
def SatisfiesRadarPower {M L : ℕ} (S : Matrix (Fin M) (Fin L) ℂ) (p_s : ℝ) : Prop :=
  (S * Sᴴ).trace.re ≤ p_s

/-- Definitional unfolding of `SatisfiesRadarPower`. -/
theorem SatisfiesRadarPower_def {M L : ℕ} (S : Matrix (Fin M) (Fin L) ℂ) (p_s : ℝ) :
    SatisfiesRadarPower S p_s = ((S * Sᴴ).trace.re ≤ p_s) := rfl

/-- The zero radar waveform satisfies `SatisfiesRadarPower` for any $p_{\mathrm{s}} \ge 0$. -/
theorem satisfiesRadarPower_zero {M L : ℕ} {p_s : ℝ} (hps : 0 ≤ p_s) :
    SatisfiesRadarPower (0 : Matrix (Fin M) (Fin L) ℂ) p_s := by
  simpa [SatisfiesRadarPower] using hps

/-- Downlink communication signal power constraint
$\mathbb{E}\{\mathbf{x}_{\mathrm{d}, l}^{\mathsf{H}} \mathbf{x}_{\mathrm{d}, l}\} \le
p_{\mathrm{c}}$ across every time slot $l$. -/
def SatisfiesDownlinkCommPower {Ω : Type*} [MeasurableSpace Ω] {M L : ℕ}
    (P : Measure Ω) (X_d : Ω → Fin L → Fin M → ℂ) (p_c : ℝ) : Prop :=
  ∀ l : Fin L, ∫ ω, (star (X_d ω l) ⬝ᵥ X_d ω l).re ∂P ≤ p_c

/-- Definitional unfolding of `SatisfiesDownlinkCommPower`. -/
theorem SatisfiesDownlinkCommPower_def {Ω : Type*} [MeasurableSpace Ω] {M L : ℕ}
    (P : Measure Ω) (X_d : Ω → Fin L → Fin M → ℂ) (p_c : ℝ) :
    SatisfiesDownlinkCommPower P X_d p_c =
      (∀ l : Fin L, ∫ ω, (star (X_d ω l) ⬝ᵥ X_d ω l).re ∂P ≤ p_c) := rfl

/-- The zero downlink communication signal satisfies `SatisfiesDownlinkCommPower`. -/
theorem satisfiesDownlinkCommPower_zero {Ω : Type*} [MeasurableSpace Ω] {M L : ℕ}
    (P : Measure Ω) {p_c : ℝ} (hpc : 0 ≤ p_c) :
    SatisfiesDownlinkCommPower (M := M) (L := L) P (fun _ _ _ ↦ (0 : ℂ)) p_c := fun _ ↦ by
  simpa using hpc

/-- Uplink communication signal power constraint $\mathbb{E}\{|x_{\mathrm{u}, k, l}|^2\} \le
p_{\mathrm{c}}$ for every user $k$ and time slot $l$. -/
def SatisfiesUplinkCommPower {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    (P : Measure Ω) (x_u : Fin K → Fin L → Ω → ℂ) (p_c : ℝ) : Prop :=
  ∀ k l, ∫ ω, ‖x_u k l ω‖ ^ 2 ∂P ≤ p_c

/-- Definitional unfolding of `SatisfiesUplinkCommPower`. -/
theorem SatisfiesUplinkCommPower_def {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    (P : Measure Ω) (x_u : Fin K → Fin L → Ω → ℂ) (p_c : ℝ) :
    SatisfiesUplinkCommPower P x_u p_c = (∀ k l, ∫ ω, ‖x_u k l ω‖ ^ 2 ∂P ≤ p_c) := rfl

/-- The zero uplink communication signal satisfies `SatisfiesUplinkCommPower`. -/
theorem satisfiesUplinkCommPower_zero {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    (P : Measure Ω) {p_c : ℝ} (hpc : 0 ≤ p_c) :
    SatisfiesUplinkCommPower (K := K) (L := L) P (fun _ _ _ ↦ (0 : ℂ)) p_c := fun _ _ ↦ by
  simpa using hpc

/-! ### 2. Downlink DPC sum communication rate, outage probability, and ergodic rate -/

/-- The $K$-user downlink power allocation simplex $\{p \in \mathbb{R}^K : p_k \ge 0,\,
\sum_{k=1}^K p_k \le p_{\mathrm{c}}\}$. -/
def powerSimplex (K : ℕ) (p_c : ℝ) : Set (Fin K → ℝ) :=
  {p | (∀ k, 0 ≤ p k) ∧ ∑ k : Fin K, p k ≤ p_c}

/-- Definitional unfolding of `powerSimplex`. -/
theorem powerSimplex_def (K : ℕ) (p_c : ℝ) :
    powerSimplex K p_c = {p | (∀ k, 0 ≤ p k) ∧ ∑ k : Fin K, p k ≤ p_c} := rfl

/-- `powerSimplex K p_c` is nonempty whenever $p_{\mathrm{c}} \ge 0$. -/
theorem nonempty_powerSimplex (K : ℕ) {p_c : ℝ} (hpc : 0 ≤ p_c) :
    (powerSimplex K p_c).Nonempty := ⟨0, fun _ ↦ le_rfl, by simpa using hpc⟩

/-- `powerSimplex K p_c` is compact in $\mathbb{R}^K$. -/
theorem isCompact_powerSimplex (K : ℕ) (p_c : ℝ) : IsCompact (powerSimplex K p_c) := by
  have hclosed : IsClosed (powerSimplex K p_c) := by
    have heq : powerSimplex K p_c = (⋂ k : Fin K, {p : Fin K → ℝ | 0 ≤ p k}) ∩
        {p : Fin K → ℝ | ∑ k : Fin K, p k ≤ p_c} := by ext p; simp [powerSimplex]
    rw [heq]
    exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k) continuous_const)
  have hbounded : Bornology.IsBounded (powerSimplex K p_c) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin K → ℝ)) (r := max p_c 0)).subset
      fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right p_c 0)]
    intro k; rw [Real.norm_of_nonneg (hp.1 k)]
    exact ((Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans hp.2).trans
      (le_max_left p_c 0)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

private def dpcOuterSum {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p : Fin K → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))

private def dpcRateObj {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p : Fin K → ℝ) : ℝ :=
  Real.logb 2 (1 + dpcOuterSum cols p).det.re

private lemma posSemidef_dpcOuterSum {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) : (dpcOuterSum cols p).PosSemidef := by
  let H : Matrix (Fin M) (Fin K) ℂ := colsToMatrix cols
  let Dsqrt : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ))
  have hH_col : ∀ k : Fin K, (fun i ↦ H i k) = cols k := fun _ ↦ rfl
  have hsum : dpcOuterSum cols p = H * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Hᴴ := by
    simpa only [dpcOuterSum, hH_col] using sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose H p
  have hD_herm : Dsqrtᴴ = Dsqrt := by
    ext i j; simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hD : Dsqrt * Dsqrtᴴ = Matrix.diagonal (fun k ↦ (p k : ℂ)) := by
    rw [hD_herm, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
    · simp [hij]
  have hfactor : H * (Dsqrt * Dsqrtᴴ) * Hᴴ = (H * Dsqrt) * (H * Dsqrt)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hsum, ← hD, hfactor]
  exact Matrix.posSemidef_self_mul_conjTranspose (H * Dsqrt)

private lemma one_le_det_one_add_dpcOuterSum {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) : 1 ≤ (1 + dpcOuterSum cols p).det.re := by
  have hpsd := posSemidef_dpcOuterSum cols hp
  have htr : 0 ≤ (dpcOuterSum cols p).trace.re := (Complex.le_def.mp hpsd.trace_nonneg).1
  linarith [one_add_trace_le_det_one_add hpsd]

private lemma dpcOuterSum_trace_re {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p : Fin K → ℝ) :
    (dpcOuterSum cols p).trace.re = ∑ k : Fin K, p k * ∑ m : Fin M, ‖cols k m‖ ^ 2 := by
  unfold dpcOuterSum; rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma dpcRateObj_nonneg {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) : 0 ≤ dpcRateObj cols p :=
  Real.logb_nonneg one_lt_two (one_le_det_one_add_dpcOuterSum cols hp)

private lemma dpcRateObj_le_mul_frobNormSq {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p : Fin K → ℝ} {p_c : ℝ} (hp : p ∈ powerSimplex K p_c) :
    dpcRateObj cols p ≤ (p_c / Real.log 2) * frobNormSq cols := by
  have htr_le : (dpcOuterSum cols p).trace.re ≤ p_c * frobNormSq cols := by
    rw [dpcOuterSum_trace_re, frobNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans hp.2)
      (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
  calc dpcRateObj cols p ≤ (dpcOuterSum cols p).trace.re / Real.log 2 :=
        logb_det_one_add_le_trace_div_log (posSemidef_dpcOuterSum cols hp.1)
    _ ≤ (p_c * frobNormSq cols) / Real.log 2 :=
        div_le_div_of_nonneg_right htr_le (Real.log_pos one_lt_two).le
    _ = (p_c / Real.log 2) * frobNormSq cols := by ring

private lemma continuous_det_one_add_dpcOuterSum {M K : ℕ} :
    Continuous (fun q : (Fin K → Fin M → ℂ) × (Fin K → ℝ) ↦
      (1 + dpcOuterSum q.1 q.2).det.re) := by
  have hmat : Continuous (fun q : (Fin K → Fin M → ℂ) × (Fin K → ℝ) ↦
      1 + dpcOuterSum q.1 q.2) := by
    refine continuous_const.add ?_; unfold dpcOuterSum
    refine continuous_finsetSum Finset.univ fun k _ ↦
      (Complex.continuous_ofReal.comp ((continuous_apply k).comp continuous_snd)).smul
        (continuous_matrix fun i j ↦ ?_)
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases hij : i = j <;> fun_prop
  exact Complex.continuous_re.comp hmat.matrix_det

private lemma continuousAt_logb_det_one_add {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) {x : α} (hpos : 0 < f x) :
    ContinuousAt (fun y ↦ Real.logb 2 (f y)) x :=
  (ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hpos.ne') hf.continuousAt).div_const
    (Real.log 2)

private lemma continuousOn_dpcRateObj {M K : ℕ} (p_c : ℝ) :
    ContinuousOn (fun q : (Fin K → Fin M → ℂ) × (Fin K → ℝ) ↦ dpcRateObj q.1 q.2)
      (Set.univ ×ˢ powerSimplex K p_c) := fun q hq ↦
  (continuousAt_logb_det_one_add continuous_det_one_add_dpcOuterSum
    (zero_lt_one.trans_le (one_le_det_one_add_dpcOuterSum q.1 hq.2.1))).continuousWithinAt

private lemma continuousOn_dpcRateObj_cols {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p_c : ℝ) :
    ContinuousOn (fun p : Fin K → ℝ ↦ dpcRateObj cols p) (powerSimplex K p_c) := fun _ hp ↦
  (continuousAt_logb_det_one_add
    (continuous_det_one_add_dpcOuterSum.comp (continuous_const.prodMk continuous_id))
    (zero_lt_one.trans_le (one_le_det_one_add_dpcOuterSum cols hp.1))).continuousWithinAt

/-- Downlink dirty-paper coding sum communication rate
$\mathcal{R}_{\mathrm{d}} = \max_{\sum_{k=1}^K p_k \le p_{\mathrm{c}}} \log_2 \det(\mathbf{I}_M +
\sum_{k=1}^K p_k \mathbf{h}_{\mathrm{d}, k} \mathbf{h}_{\mathrm{d}, k}^{\mathsf{H}})$. -/
def downlinkSumCRFromCols {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p_c : ℝ) : ℝ :=
  sSup ((fun p : Fin K → ℝ ↦
    Real.logb 2 (1 + ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))).det.re) ''
    powerSimplex K p_c)

/-- Definitional unfolding of `downlinkSumCRFromCols`. -/
theorem downlinkSumCRFromCols_def {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p_c : ℝ) :
    downlinkSumCRFromCols cols p_c = sSup ((fun p : Fin K → ℝ ↦
      Real.logb 2 (1 + ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))).det.re)
      '' powerSimplex K p_c) := rfl

/-- Downlink dirty-paper coding sum communication rate as a function of the channel matrix
$\mathbf{H}_{\mathrm{d}} \in \mathbb{C}^{M \times K}$. -/
def downlinkSumCR {M K : ℕ} (H_d : Matrix (Fin M) (Fin K) ℂ) (p_c : ℝ) : ℝ :=
  downlinkSumCRFromCols (fun k i ↦ H_d i k) p_c

/-- Definitional unfolding of `downlinkSumCR`. -/
theorem downlinkSumCR_def {M K : ℕ} (H_d : Matrix (Fin M) (Fin K) ℂ) (p_c : ℝ) :
    downlinkSumCR H_d p_c = downlinkSumCRFromCols (fun k i ↦ H_d i k) p_c := rfl

/-- Evaluating `downlinkSumCR` on `colsToMatrix cols` agrees with `downlinkSumCRFromCols cols`. -/
@[simp] theorem downlinkSumCR_colsToMatrix {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p_c : ℝ) :
    downlinkSumCR (colsToMatrix cols) p_c = downlinkSumCRFromCols cols p_c := rfl

/-- Attainment of the supremum in `downlinkSumCRFromCols` on `powerSimplex K p_c`. -/
theorem exists_powerSimplex_eq_downlinkSumCRFromCols {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p_c : ℝ} (hpc : 0 ≤ p_c) : ∃ p ∈ powerSimplex K p_c, Real.logb 2
      (1 + ∑ k : Fin K, (p k : ℂ) • Matrix.vecMulVec (cols k) (star (cols k))).det.re =
      downlinkSumCRFromCols cols p_c :=
  ((isCompact_powerSimplex K p_c).image_of_continuousOn
    (continuousOn_dpcRateObj_cols cols p_c)).sSup_mem
    ((nonempty_powerSimplex K hpc).image (dpcRateObj cols))

private lemma bddAbove_dpcRateObj_image {M K : ℕ} (cols : Fin K → Fin M → ℂ) (p_c : ℝ) :
    BddAbove (dpcRateObj cols '' powerSimplex K p_c) :=
  ((isCompact_powerSimplex K p_c).image_of_continuousOn
    (continuousOn_dpcRateObj_cols cols p_c)).bddAbove

/-- `downlinkSumCRFromCols` is nonnegative whenever $p_{\mathrm{c}} \ge 0$. -/
theorem downlinkSumCRFromCols_nonneg {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p_c : ℝ} (hpc : 0 ≤ p_c) : 0 ≤ downlinkSumCRFromCols cols p_c := by
  obtain ⟨p, hp, heq⟩ := exists_powerSimplex_eq_downlinkSumCRFromCols cols hpc
  rw [← heq]; exact dpcRateObj_nonneg cols hp.1

/-- `downlinkSumCR` is nonnegative whenever $p_{\mathrm{c}} \ge 0$. -/
theorem downlinkSumCR_nonneg {M K : ℕ} (H_d : Matrix (Fin M) (Fin K) ℂ)
    {p_c : ℝ} (hpc : 0 ≤ p_c) : 0 ≤ downlinkSumCR H_d p_c :=
  downlinkSumCRFromCols_nonneg _ hpc

/-- Any feasible power allocation in `powerSimplex K p_c` lower-bounds `downlinkSumCR`. -/
theorem downlinkSumCR_ge_of_mem_powerSimplex {M K : ℕ} (H_d : Matrix (Fin M) (Fin K) ℂ)
    {p : Fin K → ℝ} {p_c : ℝ} (hp : p ∈ powerSimplex K p_c) :
    Real.logb 2 (1 + ∑ k : Fin K, (p k : ℂ) •
      Matrix.vecMulVec (fun i ↦ H_d i k) (star (fun i ↦ H_d i k))).det.re ≤
      downlinkSumCR H_d p_c :=
  le_csSup (bddAbove_dpcRateObj_image _ p_c) ⟨p, hp, rfl⟩

/-- An upper bound valid across `powerSimplex K p_c` upper-bounds `downlinkSumCR`. -/
theorem downlinkSumCR_le_of_forall {M K : ℕ} (H_d : Matrix (Fin M) (Fin K) ℂ)
    {p_c B : ℝ} (hpc : 0 ≤ p_c) (hB : ∀ p ∈ powerSimplex K p_c, Real.logb 2
      (1 + ∑ k : Fin K, (p k : ℂ) •
        Matrix.vecMulVec (fun i ↦ H_d i k) (star (fun i ↦ H_d i k))).det.re ≤ B) :
    downlinkSumCR H_d p_c ≤ B := by
  obtain ⟨p, hp, heq⟩ := exists_powerSimplex_eq_downlinkSumCRFromCols (fun k i ↦ H_d i k) hpc
  rw [downlinkSumCR_def, ← heq]; exact hB p hp

/-- At $p_{\mathrm{c}} \le 0$, `downlinkSumCR` vanishes. -/
theorem downlinkSumCR_eq_zero_of_nonpos {M K : ℕ} (H_d : Matrix (Fin M) (Fin K) ℂ)
    {p_c : ℝ} (hpc : p_c ≤ 0) : downlinkSumCR H_d p_c = 0 := by
  rcases hpc.eq_or_lt with rfl | hlt
  · apply le_antisymm _ (downlinkSumCR_nonneg H_d le_rfl)
    refine downlinkSumCR_le_of_forall H_d le_rfl fun p hp ↦ ?_
    have hp0 : p = 0 := by
      ext k; exact le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ k)).trans hp.2) (hp.1 k)
    subst hp0; simp
  · have hemp : powerSimplex K p_c = ∅ := by
      ext p; simp only [powerSimplex, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro hp1; exact hlt.trans_le (Finset.sum_nonneg fun k _ ↦ hp1 k)
    simp [downlinkSumCR, downlinkSumCRFromCols, hemp]

/-- Linear Frobenius-norm upper bound on `downlinkSumCRFromCols`. -/
theorem downlinkSumCRFromCols_le_mul_frobNormSq {M K : ℕ} (cols : Fin K → Fin M → ℂ)
    {p_c : ℝ} (hpc : 0 ≤ p_c) :
    downlinkSumCRFromCols cols p_c ≤ (p_c / Real.log 2) * frobNormSq cols := by
  obtain ⟨p, hp, heq⟩ := exists_powerSimplex_eq_downlinkSumCRFromCols cols hpc
  rw [← heq]; exact dpcRateObj_le_mul_frobNormSq cols hp

/-- `downlinkSumCRFromCols` is continuous in the channel column vectors. -/
@[fun_prop]
theorem continuous_downlinkSumCRFromCols {M K : ℕ} (p_c : ℝ) :
    Continuous (fun cols : Fin K → Fin M → ℂ ↦ downlinkSumCRFromCols cols p_c) := by
  by_cases hpc : 0 ≤ p_c
  · rw [Metric.continuous_iff]; intro cols₀ ε hε
    have hunif := ((isCompact_closedBall cols₀ 1).prod
      (isCompact_powerSimplex K p_c)).uniformContinuousOn_of_continuous
      ((continuousOn_dpcRateObj p_c).mono (Set.prod_mono_left (Set.subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun cols hdist ↦ ?_⟩
    obtain ⟨p₀, hp₀, heq₀⟩ := exists_powerSimplex_eq_downlinkSumCRFromCols cols₀ hpc
    obtain ⟨p₁, hp₁, heq₁⟩ := exists_powerSimplex_eq_downlinkSumCRFromCols cols hpc
    have hdiff₀ := hδ (cols, p₀)
      ⟨Metric.mem_closedBall.mpr (hdist.trans_le (min_le_left 1 δ)).le, hp₀⟩
      (cols₀, p₀) ⟨Metric.mem_closedBall_self zero_le_one, hp₀⟩
      (by simpa [Prod.dist_eq] using hdist.trans_le (min_le_right 1 δ))
    have hdiff₁ := hδ (cols, p₁)
      ⟨Metric.mem_closedBall.mpr (hdist.trans_le (min_le_left 1 δ)).le, hp₁⟩
      (cols₀, p₁) ⟨Metric.mem_closedBall_self zero_le_one, hp₁⟩
      (by simpa [Prod.dist_eq] using hdist.trans_le (min_le_right 1 δ))
    have hle_cols₀ : dpcRateObj cols₀ p₁ ≤ downlinkSumCRFromCols cols₀ p_c :=
      le_csSup (bddAbove_dpcRateObj_image cols₀ p_c) ⟨p₁, hp₁, rfl⟩
    have hle_cols : dpcRateObj cols p₀ ≤ downlinkSumCRFromCols cols p_c :=
      le_csSup (bddAbove_dpcRateObj_image cols p_c) ⟨p₀, hp₀, rfl⟩
    change dpcRateObj cols₀ p₀ = downlinkSumCRFromCols cols₀ p_c at heq₀
    change dpcRateObj cols p₁ = downlinkSumCRFromCols cols p_c at heq₁
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(abs_lt.mp hdiff₁).2, (abs_lt.mp hdiff₀).1]
  · push Not at hpc
    have hconst : (fun cols : Fin K → Fin M → ℂ ↦ downlinkSumCRFromCols cols p_c) = fun _ ↦ 0 := by
      ext cols; exact downlinkSumCR_eq_zero_of_nonpos (colsToMatrix cols) hpc.le
    rw [hconst]; exact continuous_const

/-- `downlinkSumCRFromCols` is Borel measurable in the channel column vectors. -/
@[fun_prop]
theorem measurable_downlinkSumCRFromCols {M K : ℕ} (p_c : ℝ) :
    Measurable (fun cols : Fin K → Fin M → ℂ ↦ downlinkSumCRFromCols cols p_c) :=
  (continuous_downlinkSumCRFromCols p_c).measurable

/-- `downlinkSumCRFromCols` is Bochner integrable under `complexGaussianMatrixMeasure M K R`. -/
theorem integrable_downlinkSumCRFromCols {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hR : ∀ k, (R k).PosDef) {p_c : ℝ} (hpc : 0 ≤ p_c) :
    Integrable (fun cols ↦ downlinkSumCRFromCols cols p_c)
      (complexGaussianMatrixMeasure M K R) := by
  refine ((integrable_frobNormSq_complexGaussianMatrixMeasure hR).const_mul
    (p_c / Real.log 2)).mono' (continuous_downlinkSumCRFromCols p_c).aestronglyMeasurable ?_
  filter_upwards with cols
  rw [Real.norm_of_nonneg (downlinkSumCRFromCols_nonneg cols hpc)]
  exact downlinkSumCRFromCols_le_mul_frobNormSq cols hpc

/-- Downlink communication outage probability $P_{\mathrm{d}} = \Pr(\mathcal{R}_{\mathrm{d}} <
\mathcal{R})$. -/
def downlinkOutageProb (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c targetRate : ℝ) : ℝ :=
  (complexGaussianMatrixMeasure M K R).real {cols | downlinkSumCRFromCols cols p_c < targetRate}

/-- Definitional unfolding of `downlinkOutageProb`. -/
theorem downlinkOutageProb_def (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate : ℝ) : downlinkOutageProb M K R p_c targetRate =
      (complexGaussianMatrixMeasure M K R).real
        {cols | downlinkSumCRFromCols cols p_c < targetRate} := rfl

/-- `downlinkOutageProb` is nonnegative. -/
theorem downlinkOutageProb_nonneg (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate : ℝ) : 0 ≤ downlinkOutageProb M K R p_c targetRate := measureReal_nonneg

/-- `downlinkOutageProb` is at most $1$. -/
theorem downlinkOutageProb_le_one (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c targetRate : ℝ) : downlinkOutageProb M K R p_c targetRate ≤ 1 :=
  measureReal_le_one_of_prob _ _

/-- Downlink ergodic communication rate $\mathcal{R}_{\mathrm{d}, \mathrm{c}} =
\mathbb{E}\{\mathcal{R}_{\mathrm{d}}\}$. -/
def downlinkECR (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c : ℝ) : ℝ :=
  ∫ cols, downlinkSumCRFromCols cols p_c ∂complexGaussianMatrixMeasure M K R

/-- Definitional unfolding of `downlinkECR`. -/
theorem downlinkECR_def (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c : ℝ) :
    downlinkECR M K R p_c =
      ∫ cols, downlinkSumCRFromCols cols p_c ∂complexGaussianMatrixMeasure M K R := rfl

/-- `downlinkECR` is nonnegative whenever $p_{\mathrm{c}} \ge 0$. -/
theorem downlinkECR_nonneg (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) {p_c : ℝ}
    (hpc : 0 ≤ p_c) : 0 ≤ downlinkECR M K R p_c :=
  integral_nonneg fun cols ↦ downlinkSumCRFromCols_nonneg cols hpc

/-! ### 3. Interference-plus-noise covariances and sensing rates -/

private lemma integral_properComplexGaussian_eval_zero {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ∫ z : Fin d → ℂ, z i ∂TauCeti.Probability.properComplexGaussianMeasure 0 C = 0 := by
  have hint : Integrable (fun z : Fin d → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) :=
    integrable_pi_iff.mpr fun j ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C j 1
        (by simp)).integrable le_rfl
  simpa using ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) i) hint

private lemma integral_properComplexGaussian_mul_conj {d : ℕ}
    {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosSemidef) (i j : Fin d) :
    ∫ z : Fin d → ℂ, z i * star (z j) ∂TauCeti.Probability.properComplexGaussianMeasure 0 C =
      C i j := by
  simpa using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j

private lemma integrable_properComplexGaussian_mul_conj {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    Integrable (fun z : Fin d → ℂ ↦ z i * star (z j))
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) := by
  simpa using TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 C i j

private lemma hasLaw_stdGaussian_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {n_vec : Ω → Fin d → ℂ}
    (hn : HasLaw n_vec (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (i j : Fin d) : ∫ ω, n_vec ω i * star (n_vec ω j) ∂P = if i = j then 1 else 0 := by
  have hψ : Measurable (fun v : Fin d → ℂ ↦ v i * star (v j)) := by fun_prop
  change ∫ ω, ((fun v : Fin d → ℂ ↦ v i * star (v j)) ∘ n_vec) ω ∂P = _
  rw [hn.integral_comp hψ.aestronglyMeasurable,
    integral_properComplexGaussian_mul_conj Matrix.PosDef.one.posSemidef i j]
  simp [Matrix.one_apply]

/-- Downlink aggregate interference-plus-noise covariance identity: for $\mathbf{z}_n =
\mathbf{X}_{\mathrm{d}}^{\mathsf{H}} \mathbf{g}_n + \mathbf{n}_n$ with $\mathbf{g}_n \sim
\mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{T}})$, $\mathbf{n}_n \sim \mathcal{CN}(\mathbf{0},
\mathbf{I}_L)$, $\mathbb{E}\{\mathbf{x}_{\mathrm{d}, l} \mathbf{x}_{\mathrm{d}, l'}^{\mathsf{H}}\}
= \delta_{l, l'} \mathbf{\Sigma}$, and mutually independent $(\mathbf{X}_{\mathrm{d}},
\mathbf{g}_n, \mathbf{n}_n)$, the covariance matrix is $(1 + \mathrm{Re}\,\mathrm{tr}
(\mathbf{R}_{\mathrm{T}} \mathbf{\Sigma})) \mathbf{I}_L$. -/
theorem downlink_interferencePlusNoise_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M L : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (Sigma_d : Matrix (Fin M) (Fin M) ℂ)
    {g : Ω → Fin M → ℂ} {n_vec : Ω → Fin L → ℂ} {X_d : Ω → Matrix (Fin M) (Fin L) ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0 R_T) P)
    (hn : HasLaw n_vec (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hX_memLp : ∀ i l, MemLp (fun ω ↦ X_d ω i l) 2 P)
    (hX_cov : ∀ i j l l',
      ∫ ω, X_d ω i l * star (X_d ω j l') ∂P = if l = l' then Sigma_d i j else 0)
    (hXg : IndepFun X_d g P)
    (hXgn : IndepFun (fun ω ↦ (X_d ω, g ω)) n_vec P)
    (l l' : Fin L) :
    ∫ ω, ((X_d ω)ᴴ *ᵥ g ω + n_vec ω) l *
      star (((X_d ω)ᴴ *ᵥ g ω + n_vec ω) l') ∂P =
      if l = l' then ((1 + (R_T * Sigma_d).trace.re : ℝ) : ℂ) else 0 := by
  let u : Ω → Fin L → ℂ := fun ω r ↦ ((X_d ω)ᴴ *ᵥ g ω) r
  have hg_memLp : ∀ i : Fin M, MemLp (fun ω ↦ g ω i) 2 P := fun i ↦
    (hg.map_eq ▸ TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_T i 2
      (by simp)).comp_of_map hg.aemeasurable
  have hn_memLp : ∀ r : Fin L, MemLp (fun ω ↦ n_vec ω r) 2 P := fun r ↦
    (hn.map_eq ▸ TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 r 2
      (by simp)).comp_of_map hn.aemeasurable
  have hg_int : ∀ i : Fin M, Integrable (fun ω ↦ g ω i) P :=
    fun i ↦ (hg_memLp i).integrable one_le_two
  have hn_int : ∀ r : Fin L, Integrable (fun ω ↦ n_vec ω r) P :=
    fun r ↦ (hn_memLp r).integrable one_le_two
  have hn_mean : ∀ r : Fin L, ∫ ω, n_vec ω r ∂P = 0 := fun r ↦ by
    change ∫ ω, ((fun v : Fin L → ℂ ↦ v r) ∘ n_vec) ω ∂P = 0
    rw [hn.integral_comp (continuous_apply r).measurable.aestronglyMeasurable]
    exact integral_properComplexGaussian_eval_zero 1 r
  have hu_int : ∀ r : Fin L, Integrable (fun ω ↦ u ω r) P := fun r ↦ by
    have heq : (fun ω ↦ u ω r) = fun ω ↦ ∑ i : Fin M, star (X_d ω i r) * g ω i := by
      ext ω; simp [u, Matrix.mulVec, dotProduct]
    rw [heq]; refine integrable_finsetSum _ fun i _ ↦ ?_
    exact (integral_mul_eq_mul_of_indepFun hXg
      (by fun_prop : Measurable fun A : Matrix (Fin M) (Fin L) ℂ ↦ star (A i r))
      (continuous_apply i).measurable
      (integrable_star ((hX_memLp i r).integrable one_le_two)) (hg_int i)).1
  have hu_pair : ∀ r : Fin L,
      Measurable (fun p : Matrix (Fin M) (Fin L) ℂ × (Fin M → ℂ) ↦ ((p.1)ᴴ *ᵥ p.2) r) := by
    intro r
    have hc : Continuous
        (fun p : Matrix (Fin M) (Fin L) ℂ × (Fin M → ℂ) ↦ ((p.1)ᴴ *ᵥ p.2) r) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦ by fun_prop
    exact hc.measurable
  have hterm_ind : ∀ i j : Fin M,
      Integrable (fun ω ↦ (X_d ω j l' * star (X_d ω i l)) * (g ω i * star (g ω j))) P ∧
      ∫ ω, (X_d ω j l' * star (X_d ω i l)) * (g ω i * star (g ω j)) ∂P =
        (if l' = l then Sigma_d j i else 0) * R_T i j := fun i j ↦ by
    have hφ : Measurable (fun A : Matrix (Fin M) (Fin L) ℂ ↦ A j l' * star (A i l)) := by fun_prop
    have hψ : Measurable (fun v : Fin M → ℂ ↦ v i * star (v j)) := by fun_prop
    have hprod := integral_mul_eq_mul_of_indepFun hXg hφ hψ
      ((hX_memLp j l').integrable_mul (hX_memLp i l).star)
      ((hg_memLp i).integrable_mul (hg_memLp j).star)
    refine ⟨hprod.1, ?_⟩
    rw [hprod.2, hX_cov j i l' l]; congr 1
    change ∫ ω, ((fun v : Fin M → ℂ ↦ v i * star (v j)) ∘ g) ω ∂P = R_T i j
    rw [hg.integral_comp hψ.aestronglyMeasurable,
      integral_properComplexGaussian_mul_conj hRT.posSemidef i j]
  have huu_eq : (fun ω ↦ u ω l * star (u ω l')) =
      fun ω ↦ ∑ i : Fin M, ∑ j : Fin M,
        (X_d ω j l' * star (X_d ω i l)) * (g ω i * star (g ω j)) := by
    ext ω
    simp only [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hu_uu_int : Integrable (fun ω ↦ u ω l * star (u ω l')) P := by
    rw [huu_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hterm_ind i j).1
  change ∫ ω, (u ω l + n_vec ω l) * star (u ω l' + n_vec ω l') ∂P = _
  rw [integral_add_mul_star_add_of_indep (hu_int l) (hu_int l') (hn_int l) (hn_int l')
    hu_uu_int ((hn_memLp l).integrable_mul (hn_memLp l').star)
    (hXgn.comp (hu_pair l) (continuous_star.comp (continuous_apply l')).measurable)
    (hXgn.symm.comp (continuous_apply l).measurable (continuous_star.measurable.comp (hu_pair l')))
    (hn_mean l) (hn_mean l'), hasLaw_stdGaussian_cov hn l l']
  have hint_uu : ∫ ω, u ω l * star (u ω l') ∂P =
      if l = l' then (R_T * Sigma_d).trace else 0 := by
    rw [huu_eq, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hterm_ind i j).1]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hterm_ind _ j).1,
      fun i j ↦ (hterm_ind i j).2]
    by_cases hll : l = l'
    · subst hll; simp only [↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · have hll' : l' ≠ l := Ne.symm hll; simp [hll, hll']
  rw [hint_uu]
  by_cases hll : l = l'
  · subst hll; simp only [↓reduceIte]
    have hSigma_herm : Sigma_d.IsHermitian := by
      ext i j
      have hji : Sigma_d j i = ∫ ω, X_d ω j l * star (X_d ω i l) ∂P := by
        simpa using (hX_cov j i l l).symm
      have hij : Sigma_d i j = ∫ ω, X_d ω i l * star (X_d ω j l) ∂P := by
        simpa using (hX_cov i j l l).symm
      rw [Matrix.conjTranspose_apply, hji, hij]
      exact (ContinuousLinearMap.integral_comp_comm
        (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
        (φ := fun ω ↦ X_d ω j l * star (X_d ω i l))
        ((hX_memLp j l).integrable_mul (hX_memLp i l).star)).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [mul_comm]))
    have htr_star : star (R_T * Sigma_d).trace = (R_T * Sigma_d).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hSigma_herm.eq,
        hRT.isHermitian.eq, Matrix.trace_mul_comm]
    apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp htr_star, add_comm]
  · simp [hll]

/-- Uplink slot-$l$ interference-plus-noise variance factor
$\varrho_l^2 = 1 + \|\mathbf{s}_l^{\mathsf{H}} \mathbf{R}_{\mathrm{T}} \mathbf{s}_l\|$. -/
def varrhoSq {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (s_l : Fin M → ℂ) : ℝ :=
  1 + ‖star s_l ⬝ᵥ R_T *ᵥ s_l‖

/-- Definitional unfolding of `varrhoSq`. -/
theorem varrhoSq_def {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (s_l : Fin M → ℂ) :
    varrhoSq R_T s_l = 1 + ‖star s_l ⬝ᵥ R_T *ᵥ s_l‖ := rfl

/-- `varrhoSq` is always at least $1$. -/
theorem one_le_varrhoSq {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (s_l : Fin M → ℂ) :
    1 ≤ varrhoSq R_T s_l := le_add_of_nonneg_right (norm_nonneg _)

/-- `varrhoSq` is strictly positive. -/
theorem varrhoSq_pos {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (s_l : Fin M → ℂ) :
    0 < varrhoSq R_T s_l := zero_lt_one.trans_le (one_le_varrhoSq R_T s_l)

/-- When $\mathbf{R}_{\mathrm{T}} \succeq \mathbf{0}$, `varrhoSq` simplifies to
$1 + \mathrm{Re}(\mathbf{s}_l^{\mathsf{H}} \mathbf{R}_{\mathrm{T}} \mathbf{s}_l)$. -/
theorem varrhoSq_eq_one_add_re {M : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    (s_l : Fin M → ℂ) : varrhoSq R_T s_l = 1 + (star s_l ⬝ᵥ R_T *ᵥ s_l).re := by
  have hnonneg := Complex.nonneg_iff.mp (hRT.dotProduct_mulVec_nonneg s_l)
  have hreal : star s_l ⬝ᵥ R_T *ᵥ s_l = ((star s_l ⬝ᵥ R_T *ᵥ s_l).re : ℂ) :=
    Complex.ext rfl hnonneg.2.symm
  rw [varrhoSq_def, hreal, Complex.norm_real, Real.norm_of_nonneg hnonneg.1, Complex.ofReal_re]

/-- At zero radar slot vector $\mathbf{s}_l = \mathbf{0}$, `varrhoSq R_T 0 = 1`. -/
@[simp]
theorem varrhoSq_zero {M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) : varrhoSq R_T 0 = 1 := by
  simp [varrhoSq]

/-- Uplink aggregate interference-plus-noise covariance identity: for $\mathbf{b}_l =
\mathbf{G}^{\mathsf{H}} \mathbf{s}_l + \mathbf{n}_{\mathrm{u}, l}$ with i.i.d. columns
$\mathbf{g}_n \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{T}})$ and independent
$\mathbf{n}_{\mathrm{u}, l} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$, the covariance
matrix is $\mathbf{W}_l = \varrho_l^2 \mathbf{I}_N$. -/
theorem uplink_interferencePlusNoise_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M N : ℕ} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (s_l : Fin M → ℂ)
    {G : Ω → Fin N → Fin M → ℂ} {n_ul : Ω → Fin N → ℂ}
    (hG : HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    (hn : HasLaw n_ul (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hGn : IndepFun G n_ul P)
    (n n' : Fin N) :
    ∫ ω, ((star (G ω n) ⬝ᵥ s_l) + n_ul ω n) *
      star ((star (G ω n') ⬝ᵥ s_l) + n_ul ω n') ∂P =
      if n = n' then (varrhoSq R_T s_l : ℂ) else 0 := by
  let v : Ω → Fin N → ℂ := fun ω r ↦ star (G ω r) ⬝ᵥ s_l
  let φ : Fin N → (Fin N → Fin M → ℂ) → ℂ := fun r cols ↦ star (cols r) ⬝ᵥ s_l
  have hψ_cont : Continuous (fun g : Fin M → ℂ ↦ star g ⬝ᵥ s_l) := by
    simp only [dotProduct]; exact continuous_finsetSum Finset.univ fun m _ ↦ by fun_prop
  have hφ_cont : ∀ r : Fin N, Continuous (φ r) := fun r ↦ hψ_cont.comp (continuous_apply r)
  have hlaw_eval : ∀ r : Fin N, HasLaw (fun cols : Fin N → Fin M → ℂ ↦ cols r)
      (TauCeti.Probability.properComplexGaussianMeasure 0 R_T)
      (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) := fun r ↦
    HasLaw.mk (measurable_pi_apply r).aemeasurable
      (by rw [complexGaussianMatrixMeasure_def]; exact (measurePreserving_eval _ r).map_eq)
  have hv_memLp : ∀ r : Fin N, MemLp (fun ω ↦ v ω r) 2 P := fun r ↦ by
    have heq : (fun ω ↦ v ω r) = fun ω ↦ ∑ m : Fin M, star (G ω r m) * s_l m := by
      ext ω; simp [v, dotProduct]
    rw [heq]; refine memLp_finsetSum Finset.univ fun m _ ↦ ?_
    have hGr := (hlaw_eval r).comp hG
    have hGrm : MemLp (fun ω ↦ G ω r m) 2 P :=
      (hGr.map_eq ▸ TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_T m 2
        (by simp)).comp_of_map hGr.aemeasurable
    simpa [mul_comm] using hGrm.star.const_mul (s_l m)
  have hn_memLp : ∀ r : Fin N, MemLp (fun ω ↦ n_ul ω r) 2 P := fun r ↦
    (hn.map_eq ▸ TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 r 2
      (by simp)).comp_of_map hn.aemeasurable
  have hn_mean : ∀ r : Fin N, ∫ ω, n_ul ω r ∂P = 0 := fun r ↦ by
    change ∫ ω, ((fun u : Fin N → ℂ ↦ u r) ∘ n_ul) ω ∂P = 0
    rw [hn.integral_comp (continuous_apply r).measurable.aestronglyMeasurable]
    exact integral_properComplexGaussian_eval_zero 1 r
  change ∫ ω, (v ω n + n_ul ω n) * star (v ω n' + n_ul ω n') ∂P = _
  rw [integral_add_mul_star_add_of_indep
    ((hv_memLp n).integrable one_le_two) ((hv_memLp n').integrable one_le_two)
    ((hn_memLp n).integrable one_le_two) ((hn_memLp n').integrable one_le_two)
    ((hv_memLp n).integrable_mul (hv_memLp n').star)
    ((hn_memLp n).integrable_mul (hn_memLp n').star)
    (hGn.comp (hφ_cont n).measurable (continuous_star.comp (continuous_apply n')).measurable)
    (hGn.symm.comp (continuous_apply n).measurable
      (continuous_star.measurable.comp (hφ_cont n').measurable))
    (hn_mean n) (hn_mean n'), hasLaw_stdGaussian_cov hn n n']
  have hint_vv : ∫ ω, v ω n * star (v ω n') ∂P =
      if n = n' then (star s_l ⬝ᵥ R_T *ᵥ s_l) else 0 := by
    have hψ : Measurable (fun cols : Fin N → Fin M → ℂ ↦ φ n cols * star (φ n' cols)) := by
      have hc1 := hφ_cont n; have hc2 := hφ_cont n'; fun_prop
    change ∫ ω, ((fun cols : Fin N → Fin M → ℂ ↦ φ n cols * star (φ n' cols)) ∘ G) ω ∂P = _
    rw [hG.integral_comp hψ.aestronglyMeasurable]
    by_cases hnn : n = n'
    · subst hnn; simp only [↓reduceIte]
      have hψ_g : Measurable (fun g : Fin M → ℂ ↦ (star g ⬝ᵥ s_l) * star (star g ⬝ᵥ s_l)) := by
        fun_prop
      change ∫ cols, ((fun g : Fin M → ℂ ↦ (star g ⬝ᵥ s_l) * star (star g ⬝ᵥ s_l)) ∘
        (fun cols : Fin N → Fin M → ℂ ↦ cols n)) cols ∂_ = _
      rw [(hlaw_eval n).integral_comp hψ_g.aestronglyMeasurable]
      have hexp_g : (fun g : Fin M → ℂ ↦ (star g ⬝ᵥ s_l) * star (star g ⬝ᵥ s_l)) =
          fun g : Fin M → ℂ ↦ ∑ m : Fin M, ∑ m' : Fin M,
            star (s_l m') * s_l m * (g m' * star (g m)) := by
        ext g
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_; ring
      rw [hexp_g, integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ
        fun m' _ ↦ (integrable_properComplexGaussian_mul_conj R_T m' m).const_mul _,
        Finset.sum_congr rfl fun m _ ↦ integral_finsetSum Finset.univ fun m' _ ↦
          (integrable_properComplexGaussian_mul_conj R_T m' m).const_mul _]
      simp_rw [integral_const_mul, integral_properComplexGaussian_mul_conj hRT.posSemidef]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring
    · simp only [hnn, ↓reduceIte]
      have hind_pi : IndepFun (fun cols : Fin N → Fin M → ℂ ↦ cols n)
          (fun cols : Fin N → Fin M → ℂ ↦ cols n')
          (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) := by
        rw [complexGaussianMatrixMeasure_def]
        exact (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).indepFun hnn
      have hind_φ : IndepFun (φ n) (fun cols ↦ star (φ n' cols))
          (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) :=
        hind_pi.comp hψ_cont.measurable (continuous_star.comp hψ_cont).measurable
      rw [hind_φ.integral_fun_mul_eq_mul_integral
        (hφ_cont n).aestronglyMeasurable (continuous_star.comp (hφ_cont n')).aestronglyMeasurable]
      have hφ_zero : ∫ cols, φ n cols ∂complexGaussianMatrixMeasure M N (fun _ ↦ R_T) = 0 := by
        change ∫ cols, ((fun g : Fin M → ℂ ↦ star g ⬝ᵥ s_l) ∘
          (fun cols : Fin N → Fin M → ℂ ↦ cols n)) cols ∂_ = 0
        rw [(hlaw_eval n).integral_comp hψ_cont.aestronglyMeasurable]
        have hexp_lin : (fun g : Fin M → ℂ ↦ star g ⬝ᵥ s_l) =
            fun g : Fin M → ℂ ↦ ∑ m : Fin M, s_l m * star (g m) := by
          ext g; simp [dotProduct, mul_comm]
        rw [hexp_lin, integral_finsetSum Finset.univ fun m _ ↦
          (integrable_star ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_T m 1
            (by simp)).integrable le_rfl)).const_mul _]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [integral_const_mul, integral_star_eq_zero
          ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_T m 1
            (by simp)).integrable le_rfl)
          (integral_properComplexGaussian_eval_zero R_T m), mul_zero]
      rw [hφ_zero, zero_mul]
  rw [hint_vv]
  by_cases hnn : n = n'
  · subst hnn; simp only [↓reduceIte, varrhoSq_eq_one_add_re hRT.posSemidef]
    have hnonneg := Complex.nonneg_iff.mp (hRT.posSemidef.dotProduct_mulVec_nonneg s_l)
    have hreal : star s_l ⬝ᵥ R_T *ᵥ s_l = ((star s_l ⬝ᵥ R_T *ᵥ s_l).re : ℂ) :=
      Complex.ext rfl hnonneg.2.symm
    rw [hreal, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_re, add_comm]
  · simp [hnn]

/-- Radar sensing mutual information over $L$ time slots:
$\mathcal{I}_{L}(\sigma^2) = N \log_2 \det(\mathbf{I}_L + \sigma^{-2} \mathbf{S}^{\mathsf{H}}
\mathbf{R}_{\mathrm{T}} \mathbf{S})$. -/
def sensingMIFormula {M : ℕ} (N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (σ_sq : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) : ℝ :=
  (N : ℝ) * Real.logb 2 (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re

/-- Definitional unfolding of `sensingMIFormula`. -/
theorem sensingMIFormula_def {M : ℕ} (N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (σ_sq : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) :
    sensingMIFormula N L R_T σ_sq S =
      (N : ℝ) * Real.logb 2 (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re := rfl

private lemma posSemidef_conjTranspose_mul_posSemidef_mul {M L : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    (S : Matrix (Fin M) (Fin L) ℂ) : (Sᴴ * R_T * S).PosSemidef := by
  let U : Matrix (Fin M) (Fin M) ℂ := hRT.isHermitian.eigenvectorUnitary
  let Dsqrt : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun m ↦ (Real.sqrt (hRT.isHermitian.eigenvalues m) : ℂ))
  have hD_herm : Dsqrtᴴ = Dsqrt := by
    ext i j; simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hD_sq : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ hRT.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hRT.eigenvalues_nonneg i),
        RCLike.ofReal_eq_complex_ofReal]
    · simp [hij]
  have hR_spec : R_T = U * Matrix.diagonal (RCLike.ofReal ∘ hRT.isHermitian.eigenvalues) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hRT.isHermitian.spectral_theorem
  have hfactor : Sᴴ * R_T * S = (Dsqrt * (Uᴴ * S))ᴴ * (Dsqrt * (Uᴴ * S)) := by
    rw [hR_spec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_herm]
    have hreassoc : (Sᴴ * U * Dsqrt) * (Dsqrt * (Uᴴ * S)) =
        Sᴴ * U * (Dsqrt * Dsqrt) * Uᴴ * S := by simp only [Matrix.mul_assoc]
    rw [hreassoc, hD_sq]; simp only [Matrix.mul_assoc]
  rw [hfactor]; exact Matrix.posSemidef_conjTranspose_mul_self (Dsqrt * (Uᴴ * S))

/-- `sensingMIFormula` is nonnegative whenever $\mathbf{R}_{\mathrm{T}} \succeq \mathbf{0}$ and
$\sigma^2 \ge 0$. -/
theorem sensingMIFormula_nonneg {M : ℕ} (N L : ℕ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosSemidef) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (S : Matrix (Fin M) (Fin L) ℂ) :
    0 ≤ sensingMIFormula N L R_T σ_sq S := by
  have hpsd : (((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).PosSemidef :=
    (posSemidef_conjTranspose_mul_posSemidef_mul hRT S).smul
      (Complex.le_def.mpr ⟨inv_nonneg.mpr hσ, rfl⟩)
  have htr : 0 ≤ (((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).trace.re :=
    (Complex.le_def.mp hpsd.trace_nonneg).1
  exact mul_nonneg (Nat.cast_nonneg N) (Real.logb_nonneg one_lt_two
    (by linarith [one_add_trace_le_det_one_add hpsd]))

/-- Maximal radar sensing rate
$\mathcal{R}_{\mathrm{s}} = \frac{1}{L} \max_{\mathrm{tr}(\mathbf{S} \mathbf{S}^{\mathsf{H}})
\le p_{\mathrm{s}}} \mathcal{I}_L(\sigma^2)$. -/
def maxSensingRate (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (σ_sq p_s : ℝ) : ℝ :=
  (1 / (L : ℝ)) * sSup ((fun S : Matrix (Fin M) (Fin L) ℂ ↦ sensingMIFormula N L R_T σ_sq S) ''
    {S | SatisfiesRadarPower S p_s})

/-- Definitional unfolding of `maxSensingRate`. -/
theorem maxSensingRate_def (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (σ_sq p_s : ℝ) :
    maxSensingRate M N L R_T σ_sq p_s = (1 / (L : ℝ)) *
      sSup ((fun S : Matrix (Fin M) (Fin L) ℂ ↦ sensingMIFormula N L R_T σ_sq S) ''
        {S | SatisfiesRadarPower S p_s}) := rfl

/-- `maxSensingRate` is nonnegative whenever $\mathbf{R}_{\mathrm{T}} \succeq \mathbf{0}$ and
$\sigma^2 \ge 0$. -/
theorem maxSensingRate_nonneg (M N L : ℕ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosSemidef) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (p_s : ℝ) :
    0 ≤ maxSensingRate M N L R_T σ_sq p_s := by
  rw [maxSensingRate_def]; refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro _ ⟨S, _, rfl⟩; exact sensingMIFormula_nonneg N L hRT hσ S

/-- Water-filling characterization of the maximal sensing rate: for $1 \le M \le L$,
$\mathbf{R}_{\mathrm{T}} \succ \mathbf{0}$, $\sigma^2 > 0$, and $p_{\mathrm{s}} \ge 0$,
$\mathcal{R}_{\mathrm{s}} = \frac{N}{L} \sum_{m=1}^M \log_2(1 + \sigma^{-2} \lambda_m
s_m^\star)$. -/
theorem maxSensingRate_eq_waterFilling {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {σ_sq p_s : ℝ} (hσ : 0 < σ_sq)
    (hps : 0 ≤ p_s) : maxSensingRate M N L R_T σ_sq p_s = ((N : ℝ) / (L : ℝ)) *
      ∑ m : Fin M, Real.logb 2 (1 + σ_sq⁻¹ * hRT.isHermitian.eigenvalues m *
        waterFillingAlloc (fun m ↦ σ_sq⁻¹ * hRT.isHermitian.eigenvalues m) p_s m) := by
  let V : ℝ := (N : ℝ) * ∑ m : Fin M, Real.logb 2 (1 + σ_sq⁻¹ * hRT.isHermitian.eigenvalues m *
    waterFillingAlloc (fun m ↦ σ_sq⁻¹ * hRT.isHermitian.eigenvalues m) p_s m)
  obtain ⟨S₀, hS₀_tr, _, hS₀_mi⟩ :=
    exists_waveform_eq_waterFilling hM hML hRT (inv_pos.mpr hσ) hps
  have hS₀_mem : S₀ ∈ {S : Matrix (Fin M) (Fin L) ℂ | SatisfiesRadarPower S p_s} := le_of_eq hS₀_tr
  have hS_le : ∀ y ∈ (fun S : Matrix (Fin M) (Fin L) ℂ ↦ sensingMIFormula N L R_T σ_sq S) ''
      {S | SatisfiesRadarPower S p_s}, y ≤ V := by
    rintro _ ⟨S, hS, rfl⟩; dsimp only; rw [sensingMIFormula_def]
    exact mul_le_mul_of_nonneg_left
      (logb_det_one_add_smul_conjTranspose_mul_le_waterFilling hRT (inv_pos.mpr hσ) hS)
      (Nat.cast_nonneg N)
  have hsup_eq : sSup ((fun S : Matrix (Fin M) (Fin L) ℂ ↦ sensingMIFormula N L R_T σ_sq S) ''
      {S | SatisfiesRadarPower S p_s}) = V :=
    le_antisymm (csSup_le ⟨sensingMIFormula N L R_T σ_sq S₀, ⟨S₀, hS₀_mem, rfl⟩⟩ hS_le)
      (le_csSup ⟨V, hS_le⟩ ⟨S₀, hS₀_mem, by dsimp only; rw [sensingMIFormula_def, hS₀_mi]⟩)
  rw [maxSensingRate_def, hsup_eq]; dsimp only [V]; ring

/-- Uplink water-filling characterization of `maxSensingRate` at unit noise variance
$\sigma^2 = 1$. -/
theorem maxSensingRate_one_eq_waterFilling {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {p_s : ℝ} (hps : 0 ≤ p_s) :
    maxSensingRate M N L R_T 1 p_s = ((N : ℝ) / (L : ℝ)) *
      ∑ m : Fin M, Real.logb 2 (1 + hRT.isHermitian.eigenvalues m *
        waterFillingAlloc (fun m ↦ hRT.isHermitian.eigenvalues m) p_s m) := by
  simpa using maxSensingRate_eq_waterFilling hM hML hRT zero_lt_one hps

/-! ### 4. Uplink sum CR, FDSAC rates, rate regions, and Toeplitz correlation matrices -/

/-- Uplink per-slot MMSE-SIC sum communication rate
$\mathcal{R}_{\mathrm{u}, l} = \log_2 \det(\mathbf{I}_N + p_{\mathrm{c}} \varrho_l^{-2}
\mathbf{H}_{\mathrm{u}} \mathbf{H}_{\mathrm{u}}^{\mathsf{H}})$. -/
def uplinkSlotCR {N K : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ) (p_c varrho_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + ((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).det.re

/-- Definitional unfolding of `uplinkSlotCR`. -/
theorem uplinkSlotCR_def {N K : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ) (p_c varrho_sq : ℝ) :
    uplinkSlotCR H_u p_c varrho_sq =
      Real.logb 2 (1 + ((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).det.re := rfl

private lemma posSemidef_smul_self_mul_conjTranspose {N K : ℕ}
    (H_u : Matrix (Fin N) (Fin K) ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (H_u * H_uᴴ)).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose H_u).smul (Complex.le_def.mpr ⟨hc, rfl⟩)

/-- `uplinkSlotCR` is nonnegative whenever $p_{\mathrm{c}} \ge 0$ and $\varrho^2 > 0$. -/
theorem uplinkSlotCR_nonneg {N K : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ)
    {p_c varrho_sq : ℝ} (hpc : 0 ≤ p_c) (hv : 0 < varrho_sq) :
    0 ≤ uplinkSlotCR H_u p_c varrho_sq := by
  have hpsd := posSemidef_smul_self_mul_conjTranspose H_u (div_nonneg hpc hv.le)
  have htr : 0 ≤ (((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).trace.re :=
    (Complex.le_def.mp hpsd.trace_nonneg).1
  exact Real.logb_nonneg one_lt_two (by linarith [one_add_trace_le_det_one_add hpsd])

/-- `uplinkSlotCR` is continuous in the channel matrix when $p_{\mathrm{c}} \ge 0$ and
$\varrho^2 > 0$. -/
theorem continuous_uplinkSlotCR {N K : ℕ} {p_c varrho_sq : ℝ}
    (hpc : 0 ≤ p_c) (hv : 0 < varrho_sq) :
    Continuous (fun H_u : Matrix (Fin N) (Fin K) ℂ ↦ uplinkSlotCR H_u p_c varrho_sq) := by
  have hmat : Continuous (fun H_u : Matrix (Fin N) (Fin K) ℂ ↦
      (1 + ((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).det.re) :=
    Complex.continuous_re.comp (continuous_const.add
      ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).const_smul
        ((p_c / varrho_sq : ℝ) : ℂ))).matrix_det
  rw [continuous_iff_continuousAt]; intro H_u
  have hpsd := posSemidef_smul_self_mul_conjTranspose H_u (div_nonneg hpc hv.le)
  have htr : 0 ≤ (((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).trace.re :=
    (Complex.le_def.mp hpsd.trace_nonneg).1
  have hpos : (1 + ((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).det.re ≠ 0 := by
    linarith [one_add_trace_le_det_one_add hpsd]
  exact (ContinuousAt.comp (g := Real.log)
    (f := fun H_u : Matrix (Fin N) (Fin K) ℂ ↦
      (1 + ((p_c / varrho_sq : ℝ) : ℂ) • (H_u * H_uᴴ)).det.re)
    (Real.continuousAt_log hpos) hmat.continuousAt).div_const (Real.log 2)

/-- Uplink time-averaged MMSE-SIC sum communication rate
$\mathcal{R}_{\mathrm{u}} = \frac{1}{L} \sum_{l=1}^L \mathcal{R}_{\mathrm{u}, l}$. -/
def uplinkSumCR {M N K L : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ) (p_c : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L, uplinkSlotCR H_u p_c (varrhoSq R_T (fun m ↦ S m l))

/-- Definitional unfolding of `uplinkSumCR`. -/
theorem uplinkSumCR_def {M N K L : ℕ} (H_u : Matrix (Fin N) (Fin K) ℂ) (p_c : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    uplinkSumCR H_u p_c S R_T =
      (1 / (L : ℝ)) * ∑ l : Fin L, uplinkSlotCR H_u p_c (varrhoSq R_T (fun m ↦ S m l)) := rfl

/-- Uplink time-averaged MMSE-SIC sum communication rate as a function of the $K$ column
vectors of $\mathbf{H}_{\mathrm{u}}$. -/
def uplinkSumCRFromCols {M N K L : ℕ} (cols : Fin K → Fin N → ℂ) (p_c : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  uplinkSumCR (colsToMatrix cols) p_c S R_T

/-- Definitional unfolding of `uplinkSumCRFromCols`. -/
theorem uplinkSumCRFromCols_def {M N K L : ℕ} (cols : Fin K → Fin N → ℂ) (p_c : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    uplinkSumCRFromCols cols p_c S R_T = uplinkSumCR (colsToMatrix cols) p_c S R_T := rfl

/-- `uplinkSumCRFromCols` is nonnegative whenever $p_{\mathrm{c}} \ge 0$. -/
theorem uplinkSumCRFromCols_nonneg {M N K L : ℕ} (cols : Fin K → Fin N → ℂ)
    {p_c : ℝ} (hpc : 0 ≤ p_c) (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    0 ≤ uplinkSumCRFromCols cols p_c S R_T := by
  rw [uplinkSumCRFromCols_def, uplinkSumCR_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l _ ↦ uplinkSlotCR_nonneg _ hpc (varrhoSq_pos R_T _))

/-- `uplinkSumCRFromCols` is continuous in the channel column vectors when
$p_{\mathrm{c}} \ge 0$. -/
@[fun_prop] theorem continuous_uplinkSumCRFromCols {M N K L : ℕ} {p_c : ℝ} (hpc : 0 ≤ p_c)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    Continuous (fun cols : Fin K → Fin N → ℂ ↦ uplinkSumCRFromCols cols p_c S R_T) := by
  simp only [uplinkSumCRFromCols_def, uplinkSumCR_def]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦
    (continuous_uplinkSlotCR hpc (varrhoSq_pos R_T _)).comp continuous_colsToMatrix)

/-- `uplinkSumCRFromCols` is Borel measurable in the channel column vectors when
$p_{\mathrm{c}} \ge 0$. -/
@[fun_prop] theorem measurable_uplinkSumCRFromCols {M N K L : ℕ} {p_c : ℝ} (hpc : 0 ≤ p_c)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (fun cols : Fin K → Fin N → ℂ ↦ uplinkSumCRFromCols cols p_c S R_T) :=
  (continuous_uplinkSumCRFromCols hpc S R_T).measurable

private lemma uplinkSlotCR_colsToMatrix_le_mul_frobNormSq {N K : ℕ}
    (cols : Fin K → Fin N → ℂ) {p_c varrho_sq : ℝ} (hpc : 0 ≤ p_c) (hv : 1 ≤ varrho_sq) :
    uplinkSlotCR (colsToMatrix cols) p_c varrho_sq ≤ (p_c / Real.log 2) * frobNormSq cols := by
  have hv_pos : 0 < varrho_sq := zero_lt_one.trans_le hv
  set c : ℝ := p_c / varrho_sq
  have hc_nonneg : 0 ≤ c := div_nonneg hpc hv_pos.le
  let H := colsToMatrix cols
  let B : Matrix (Fin N) (Fin N) ℂ := (c : ℂ) • (H * Hᴴ)
  have htrB : B.trace.re = c * frobNormSq cols := by
    dsimp only [B]; rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm H Hᴴ, ← frobNormSq_eq_trace_gram]
  rw [uplinkSlotCR_def]; change Real.logb 2 (1 + B).det.re ≤ _
  calc Real.logb 2 (1 + B).det.re ≤ B.trace.re / Real.log 2 :=
        logb_det_one_add_le_trace_div_log (posSemidef_smul_self_mul_conjTranspose H hc_nonneg)
    _ = (c * frobNormSq cols) / Real.log 2 := by rw [htrB]
    _ ≤ (p_c * frobNormSq cols) / Real.log 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_self hpc hv) (frobNormSq_nonneg cols))
        (Real.log_pos one_lt_two).le
    _ = (p_c / Real.log 2) * frobNormSq cols := by ring

/-- `uplinkSumCRFromCols` is Bochner integrable under `stdComplexGaussianMatrixMeasure N K`. -/
theorem integrable_uplinkSumCRFromCols {M N K L : ℕ} {p_c : ℝ} (hpc : 0 ≤ p_c)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    Integrable (fun cols ↦ uplinkSumCRFromCols cols p_c S R_T)
      (stdComplexGaussianMatrixMeasure N K) := by
  have hR_one : ∀ _ : Fin K, (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := fun _ ↦ Matrix.PosDef.one
  refine ((integrable_frobNormSq_complexGaussianMatrixMeasure hR_one).const_mul
    (p_c / Real.log 2)).mono' (continuous_uplinkSumCRFromCols hpc S R_T).aestronglyMeasurable ?_
  filter_upwards with cols
  rw [Real.norm_of_nonneg (uplinkSumCRFromCols_nonneg cols hpc S R_T),
    uplinkSumCRFromCols_def, uplinkSumCR_def]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [mul_nonneg (div_nonneg hpc (Real.log_pos one_lt_two).le) (frobNormSq_nonneg cols)]
  · have hsum_le : ∑ l : Fin L,
        uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l)) ≤
        (L : ℝ) * ((p_c / Real.log 2) * frobNormSq cols) := (Finset.sum_le_sum fun l _ ↦
        uplinkSlotCR_colsToMatrix_le_mul_frobNormSq cols hpc (one_le_varrhoSq R_T _)).trans_eq
        (by simp)
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    calc (1 / (L : ℝ)) *
          ∑ l : Fin L, uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l))
        ≤ (1 / (L : ℝ)) * ((L : ℝ) * ((p_c / Real.log 2) * frobNormSq cols)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (p_c / Real.log 2) * frobNormSq cols := by
          rw [← mul_assoc, one_div_mul_cancel hL_pos.ne', one_mul]

/-- Uplink communication outage probability $P_{\mathrm{u}} = \Pr(\mathcal{R}_{\mathrm{u}} <
\mathcal{R})$. -/
def uplinkOutageProb (M N K L : ℕ) (p_c targetRate : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (stdComplexGaussianMatrixMeasure N K).real
    {cols | uplinkSumCRFromCols cols p_c S R_T < targetRate}

/-- Definitional unfolding of `uplinkOutageProb`. -/
theorem uplinkOutageProb_def (M N K L : ℕ) (p_c targetRate : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    uplinkOutageProb M N K L p_c targetRate S R_T = (stdComplexGaussianMatrixMeasure N K).real
      {cols | uplinkSumCRFromCols cols p_c S R_T < targetRate} := rfl

/-- `uplinkOutageProb` is nonnegative. -/
theorem uplinkOutageProb_nonneg (M N K L : ℕ) (p_c targetRate : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    0 ≤ uplinkOutageProb M N K L p_c targetRate S R_T := measureReal_nonneg

/-- `uplinkOutageProb` is at most $1$. -/
theorem uplinkOutageProb_le_one (M N K L : ℕ) (p_c targetRate : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    uplinkOutageProb M N K L p_c targetRate S R_T ≤ 1 := measureReal_le_one_of_prob _ _

/-- Uplink ergodic communication rate $\mathcal{R}_{\mathrm{u}, \mathrm{c}} =
\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\}$. -/
def uplinkECR (M N K L : ℕ) (p_c : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∫ cols, uplinkSumCRFromCols cols p_c S R_T ∂stdComplexGaussianMatrixMeasure N K

/-- Definitional unfolding of `uplinkECR`. -/
theorem uplinkECR_def (M N K L : ℕ) (p_c : ℝ)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    uplinkECR M N K L p_c S R_T =
      ∫ cols, uplinkSumCRFromCols cols p_c S R_T ∂stdComplexGaussianMatrixMeasure N K := rfl

/-- `uplinkECR` is nonnegative whenever $p_{\mathrm{c}} \ge 0$. -/
theorem uplinkECR_nonneg (M N K L : ℕ) {p_c : ℝ} (hpc : 0 ≤ p_c)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    0 ≤ uplinkECR M N K L p_c S R_T :=
  integral_nonneg fun cols ↦ uplinkSumCRFromCols_nonneg cols hpc S R_T

/-- Downlink FDSAC ergodic communication rate $\mathcal{R}_{\mathrm{d}, \mathrm{c}}^{\alpha} =
\alpha\, \mathcal{R}_{\mathrm{d}, \mathrm{c}}(p_{\mathrm{c}} / \alpha)$. -/
def downlinkFDSACECR (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c α : ℝ) : ℝ :=
  α * downlinkECR M K R (p_c / α)

/-- Definitional unfolding of `downlinkFDSACECR`. -/
theorem downlinkFDSACECR_def (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c α : ℝ) :
    downlinkFDSACECR M K R p_c α = α * downlinkECR M K R (p_c / α) := rfl

/-- At $\alpha = 0$, `downlinkFDSACECR` vanishes. -/
@[simp] theorem downlinkFDSACECR_zero (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c : ℝ) :
    downlinkFDSACECR M K R p_c 0 = 0 := by simp [downlinkFDSACECR]

/-- At $\alpha = 1$, `downlinkFDSACECR` equals `downlinkECR`. -/
@[simp] theorem downlinkFDSACECR_one (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (p_c : ℝ) :
    downlinkFDSACECR M K R p_c 1 = downlinkECR M K R p_c := by simp [downlinkFDSACECR]

/-- Integral representation of `downlinkFDSACECR` for $\alpha > 0$. -/
theorem downlinkFDSACECR_eq_integral (M K : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (p_c : ℝ) {α : ℝ} (hα : 0 < α) :
    downlinkFDSACECR M K R p_c α =
      ∫ cols, α * sSup ((fun p : Fin K → ℝ ↦
        Real.logb 2 (1 + ∑ k : Fin K, ((p k / α : ℝ) : ℂ) •
          Matrix.vecMulVec (cols k) (star (cols k))).det.re) '' powerSimplex K p_c)
        ∂complexGaussianMatrixMeasure M K R := by
  rw [downlinkFDSACECR_def, downlinkECR_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun cols ↦ ?_)
  dsimp only; rw [downlinkSumCRFromCols_def]
  refine congrArg (α * ·) (congrArg sSup ?_)
  ext y; constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun k ↦ α * q k, ⟨fun k ↦ mul_nonneg hα.le (hq.1 k), ?_⟩, ?_⟩
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hq.2 hα.le).trans_eq (mul_div_cancel₀ p_c hα.ne')
    · simp [mul_div_cancel_left₀ _ hα.ne']
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun k ↦ p k / α, ⟨fun k ↦ div_nonneg (hp.1 k) hα.le, ?_⟩, rfl⟩
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hp.2 hα.le

/-- Downlink FDSAC maximal sensing rate $\mathcal{R}_{\mathrm{d}, \mathrm{s}}^{\alpha} =
(1 - \alpha)\, \mathcal{R}_{\mathrm{s}}(1 - \alpha, p_{\mathrm{s}})$. -/
def downlinkFDSACMaxSR (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (p_s α : ℝ) : ℝ :=
  (1 - α) * maxSensingRate M N L R_T (1 - α) p_s

/-- Definitional unfolding of `downlinkFDSACMaxSR`. -/
theorem downlinkFDSACMaxSR_def (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (p_s α : ℝ) :
    downlinkFDSACMaxSR M N L R_T p_s α = (1 - α) * maxSensingRate M N L R_T (1 - α) p_s := rfl

/-- At $\alpha = 1$, `downlinkFDSACMaxSR` vanishes. -/
@[simp] theorem downlinkFDSACMaxSR_one (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (p_s : ℝ) :
    downlinkFDSACMaxSR M N L R_T p_s 1 = 0 := by simp [downlinkFDSACMaxSR]

/-- Water-filling evaluation of `downlinkFDSACMaxSR` for $\alpha < 1$. -/
theorem downlinkFDSACMaxSR_eq_waterFilling {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {p_s α : ℝ} (hps : 0 ≤ p_s) (hα : α < 1) :
    downlinkFDSACMaxSR M N L R_T p_s α = (((N : ℝ) * (1 - α)) / (L : ℝ)) *
      ∑ m : Fin M, Real.logb 2 (1 + (1 - α)⁻¹ * hRT.isHermitian.eigenvalues m *
        waterFillingAlloc (fun m ↦ (1 - α)⁻¹ * hRT.isHermitian.eigenvalues m) p_s m) := by
  rw [downlinkFDSACMaxSR_def, maxSensingRate_eq_waterFilling hM hML hRT (sub_pos.mpr hα) hps]; ring

/-- Uplink FDSAC ergodic communication rate $\mathcal{R}_{\mathrm{u}, \mathrm{c}}^{\alpha} =
\mathbb{E}\{\alpha \log_2 \det(\mathbf{I}_N + \frac{p_{\mathrm{c}}}{\alpha}
\mathbf{H}_{\mathrm{u}} \mathbf{H}_{\mathrm{u}}^{\mathsf{H}})\}$. -/
def uplinkFDSACECR (N K : ℕ) (p_c α : ℝ) : ℝ :=
  ∫ cols, α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 ∂stdComplexGaussianMatrixMeasure N K

/-- Definitional unfolding of `uplinkFDSACECR`. -/
theorem uplinkFDSACECR_def (N K : ℕ) (p_c α : ℝ) :
    uplinkFDSACECR N K p_c α =
      ∫ cols, α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1
        ∂stdComplexGaussianMatrixMeasure N K := rfl

/-- At $\alpha = 0$, `uplinkFDSACECR` vanishes. -/
@[simp] theorem uplinkFDSACECR_zero (N K : ℕ) (p_c : ℝ) :
    uplinkFDSACECR N K p_c 0 = 0 := by simp [uplinkFDSACECR]

/-- Factoring the scalar $\alpha$ out of `uplinkFDSACECR`. -/
theorem uplinkFDSACECR_eq_mul_integral (N K : ℕ) (p_c α : ℝ) :
    uplinkFDSACECR N K p_c α =
      α * ∫ cols, uplinkSlotCR (colsToMatrix cols) (p_c / α) 1
        ∂stdComplexGaussianMatrixMeasure N K := by
  rw [uplinkFDSACECR_def, integral_const_mul]

/-- Uplink FDSAC maximal sensing rate $\mathcal{R}_{\mathrm{u}, \mathrm{s}}^{\alpha} =
(1 - \alpha)\, \mathcal{R}_{\mathrm{s}}(1 - \alpha, p_{\mathrm{s}})$. -/
def uplinkFDSACMaxSR (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (p_s α : ℝ) : ℝ :=
  (1 - α) * maxSensingRate M N L R_T (1 - α) p_s

/-- Definitional unfolding of `uplinkFDSACMaxSR`. -/
theorem uplinkFDSACMaxSR_def (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (p_s α : ℝ) :
    uplinkFDSACMaxSR M N L R_T p_s α = (1 - α) * maxSensingRate M N L R_T (1 - α) p_s := rfl

/-- At $\alpha = 1$, `uplinkFDSACMaxSR` vanishes. -/
@[simp] theorem uplinkFDSACMaxSR_one (M N L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ) (p_s : ℝ) :
    uplinkFDSACMaxSR M N L R_T p_s 1 = 0 := by simp [uplinkFDSACMaxSR]

/-- Water-filling evaluation of `uplinkFDSACMaxSR` for $\alpha < 1$. -/
theorem uplinkFDSACMaxSR_eq_waterFilling {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {p_s α : ℝ} (hps : 0 ≤ p_s) (hα : α < 1) :
    uplinkFDSACMaxSR M N L R_T p_s α = (((N : ℝ) * (1 - α)) / (L : ℝ)) *
      ∑ m : Fin M, Real.logb 2 (1 + (1 - α)⁻¹ * hRT.isHermitian.eigenvalues m *
        waterFillingAlloc (fun m ↦ (1 - α)⁻¹ * hRT.isHermitian.eigenvalues m) p_s m) :=
  downlinkFDSACMaxSR_eq_waterFilling hM hML hRT hps hα

/-- Achievable downlink ISAC communication-sensing rate region. -/
def downlinkISACRateRegion (M N K L : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Sigma : ℝ → Matrix (Fin M) (Fin M) ℂ)
    (p_c_max p_s_max : ℝ) : Set (ℝ × ℝ) :=
  {pair : ℝ × ℝ | ∃ p_c ∈ Set.Icc (0 : ℝ) p_c_max,
    pair.1 ∈ Set.Icc (0 : ℝ) (downlinkECR M K R p_c) ∧
    pair.2 ∈ Set.Icc (0 : ℝ) (maxSensingRate M N L R_T (1 + (R_T * Sigma p_c).trace.re) p_s_max)}

/-- Definitional unfolding of `downlinkISACRateRegion`. -/
theorem downlinkISACRateRegion_def (M N K L : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Sigma : ℝ → Matrix (Fin M) (Fin M) ℂ)
    (p_c_max p_s_max : ℝ) : downlinkISACRateRegion M N K L R R_T Sigma p_c_max p_s_max =
      {pair : ℝ × ℝ | ∃ p_c ∈ Set.Icc (0 : ℝ) p_c_max,
        pair.1 ∈ Set.Icc (0 : ℝ) (downlinkECR M K R p_c) ∧ pair.2 ∈ Set.Icc (0 : ℝ)
          (maxSensingRate M N L R_T (1 + (R_T * Sigma p_c).trace.re) p_s_max)} := rfl

/-- Achievable uplink ISAC communication-sensing rate region. -/
def uplinkISACRateRegion (M N K L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : ℝ → Matrix (Fin M) (Fin L) ℂ) (p_c_max p_s_max : ℝ) : Set (ℝ × ℝ) :=
  {pair : ℝ × ℝ | ∃ p_s ∈ Set.Icc (0 : ℝ) p_s_max,
    pair.1 ∈ Set.Icc (0 : ℝ) (uplinkECR M N K L p_c_max (S p_s) R_T) ∧
    pair.2 ∈ Set.Icc (0 : ℝ) (maxSensingRate M N L R_T 1 p_s)}

/-- Definitional unfolding of `uplinkISACRateRegion`. -/
theorem uplinkISACRateRegion_def (M N K L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : ℝ → Matrix (Fin M) (Fin L) ℂ) (p_c_max p_s_max : ℝ) :
    uplinkISACRateRegion M N K L R_T S p_c_max p_s_max =
      {pair : ℝ × ℝ | ∃ p_s ∈ Set.Icc (0 : ℝ) p_s_max,
        pair.1 ∈ Set.Icc (0 : ℝ) (uplinkECR M N K L p_c_max (S p_s) R_T) ∧
        pair.2 ∈ Set.Icc (0 : ℝ) (maxSensingRate M N L R_T 1 p_s)} := rfl

/-- Achievable downlink FDSAC communication-sensing rate region. -/
def downlinkFDSACRateRegion (M N K L : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (p_c_max p_s_max : ℝ) : Set (ℝ × ℝ) :=
  {pair : ℝ × ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1,
    pair.1 ∈ Set.Icc (0 : ℝ) (downlinkFDSACECR M K R p_c_max α) ∧
    pair.2 ∈ Set.Icc (0 : ℝ) (downlinkFDSACMaxSR M N L R_T p_s_max α)}

/-- Definitional unfolding of `downlinkFDSACRateRegion`. -/
theorem downlinkFDSACRateRegion_def (M N K L : ℕ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (p_c_max p_s_max : ℝ) :
    downlinkFDSACRateRegion M N K L R R_T p_c_max p_s_max =
      {pair : ℝ × ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1,
        pair.1 ∈ Set.Icc (0 : ℝ) (downlinkFDSACECR M K R p_c_max α) ∧
        pair.2 ∈ Set.Icc (0 : ℝ) (downlinkFDSACMaxSR M N L R_T p_s_max α)} := rfl

/-- Achievable uplink FDSAC communication-sensing rate region. -/
def uplinkFDSACRateRegion (M N K L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (p_c_max p_s_max : ℝ) : Set (ℝ × ℝ) :=
  {pair : ℝ × ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1,
    pair.1 ∈ Set.Icc (0 : ℝ) (uplinkFDSACECR N K p_c_max α) ∧
    pair.2 ∈ Set.Icc (0 : ℝ) (uplinkFDSACMaxSR M N L R_T p_s_max α)}

/-- Definitional unfolding of `uplinkFDSACRateRegion`. -/
theorem uplinkFDSACRateRegion_def (M N K L : ℕ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (p_c_max p_s_max : ℝ) :
    uplinkFDSACRateRegion M N K L R_T p_c_max p_s_max =
      {pair : ℝ × ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1,
        pair.1 ∈ Set.Icc (0 : ℝ) (uplinkFDSACECR N K p_c_max α) ∧
        pair.2 ∈ Set.Icc (0 : ℝ) (uplinkFDSACMaxSR M N L R_T p_s_max α)} := rfl

/-- The sensing-only corner point belongs to `downlinkFDSACRateRegion`. -/
theorem sensingCorner_mem_downlinkFDSACRateRegion (M N K L : ℕ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef) (p_c_max p_s_max : ℝ) :
    (0, maxSensingRate M N L R_T 1 p_s_max) ∈
      downlinkFDSACRateRegion M N K L R R_T p_c_max p_s_max :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by simp⟩,
    ⟨maxSensingRate_nonneg M N L hRT zero_le_one p_s_max, by simp [downlinkFDSACMaxSR]⟩⟩

/-- The communication-only corner point belongs to `downlinkFDSACRateRegion`. -/
theorem commCorner_mem_downlinkFDSACRateRegion (M N K L : ℕ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    {p_c_max : ℝ} (hpc : 0 ≤ p_c_max) (p_s_max : ℝ) :
    (downlinkECR M K R p_c_max, 0) ∈ downlinkFDSACRateRegion M N K L R R_T p_c_max p_s_max :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨downlinkECR_nonneg M K R hpc, by simp⟩, ⟨le_rfl, by simp⟩⟩

/-- The sensing-only corner point belongs to `uplinkFDSACRateRegion`. -/
theorem sensingCorner_mem_uplinkFDSACRateRegion (M N K L : ℕ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef) (p_c_max p_s_max : ℝ) :
    (0, maxSensingRate M N L R_T 1 p_s_max) ∈
      uplinkFDSACRateRegion M N K L R_T p_c_max p_s_max :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by simp⟩,
    ⟨maxSensingRate_nonneg M N L hRT zero_le_one p_s_max, by simp [uplinkFDSACMaxSR]⟩⟩

private lemma trace_mul_re_nonneg_of_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary
  have hB_spec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have hUAU : (Uᴴ * A * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same U
  rw [hB_spec, ← Matrix.mul_assoc A, Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc (Uᴴ * A)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hB.eigenvalues_nonneg i)
  have hdiag : (0 : ℂ) ≤ star (Pi.single i 1) ⬝ᵥ (Uᴴ * A * U) *ᵥ (Pi.single i 1) :=
    hUAU.dotProduct_mulVec_nonneg (Pi.single i 1)
  have heq : star (Pi.single i 1) ⬝ᵥ (Uᴴ * A * U) *ᵥ (Pi.single i 1) = (Uᴴ * A * U) i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq] at hdiag
  exact (Complex.nonneg_iff.mp hdiag).1

/-- The communication-only corner point belongs to `downlinkISACRateRegion`. -/
theorem commCorner_mem_downlinkISACRateRegion (M N K L : ℕ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    {Sigma : ℝ → Matrix (Fin M) (Fin M) ℂ}
    {p_c_max : ℝ} (hpc : 0 ≤ p_c_max) (hSigma : (Sigma p_c_max).PosSemidef) (p_s_max : ℝ) :
    (downlinkECR M K R p_c_max, 0) ∈ downlinkISACRateRegion M N K L R R_T Sigma p_c_max p_s_max :=
  ⟨p_c_max, ⟨hpc, le_rfl⟩, ⟨downlinkECR_nonneg M K R hpc, le_rfl⟩,
    ⟨le_rfl, maxSensingRate_nonneg M N L hRT
      (by linarith [trace_mul_re_nonneg_of_posSemidef hRT hSigma]) p_s_max⟩⟩

/-- The maximum-sensing corner point belongs to `uplinkISACRateRegion`. -/
theorem sensingCorner_mem_uplinkISACRateRegion (M N K L : ℕ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef) (S : ℝ → Matrix (Fin M) (Fin L) ℂ)
    {p_c_max p_s_max : ℝ} (hpc : 0 ≤ p_c_max) (hps : 0 ≤ p_s_max) :
    (uplinkECR M N K L p_c_max (S p_s_max) R_T, maxSensingRate M N L R_T 1 p_s_max) ∈
      uplinkISACRateRegion M N K L R_T S p_c_max p_s_max :=
  ⟨p_s_max, ⟨hps, le_rfl⟩, ⟨uplinkECR_nonneg M N K L hpc (S p_s_max) R_T, le_rfl⟩,
    ⟨maxSensingRate_nonneg M N L hRT zero_le_one p_s_max, le_rfl⟩⟩

/-- $n \times n$ exponential Toeplitz spatial correlation matrix with $(i, j)$ entry
$\rho^{|i - j|}$. -/
def toeplitzCorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j ↦ ((ρ ^ (Nat.dist i.1 j.1) : ℝ) : ℂ))

/-- Definitional unfolding of `toeplitzCorrMatrix`. -/
theorem toeplitzCorrMatrix_def (n : ℕ) (ρ : ℝ) :
    toeplitzCorrMatrix n ρ = Matrix.of (fun i j ↦ ((ρ ^ (Nat.dist i.1 j.1) : ℝ) : ℂ)) := rfl

/-- Entrywise evaluation of `toeplitzCorrMatrix`. -/
@[simp] theorem toeplitzCorrMatrix_apply (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    toeplitzCorrMatrix n ρ i j = ((ρ ^ (Nat.dist i.1 j.1) : ℝ) : ℂ) := rfl

/-- For $|\rho| < 1$, the $2 \times 2$ exponential Toeplitz correlation matrix is positive
definite. -/
theorem posDef_toeplitzCorrMatrix_two {ρ : ℝ} (hρ : |ρ| < 1) : (toeplitzCorrMatrix 2 ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [toeplitzCorrMatrix, Nat.dist]
  · have hρ_sq : ρ ^ 2 < 1 := by
      have hsq : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
      simpa [sq_abs] using hsq
    have h1m : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ_sq
    have h00 : toeplitzCorrMatrix 2 ρ 0 0 = 1 := by change ((ρ ^ 0 : ℝ) : ℂ) = 1; simp
    have h01 : toeplitzCorrMatrix 2 ρ 0 1 = (ρ : ℂ) := by change ((ρ ^ 1 : ℝ) : ℂ) = (ρ : ℂ); simp
    have h10 : toeplitzCorrMatrix 2 ρ 1 0 = (ρ : ℂ) := by change ((ρ ^ 1 : ℝ) : ℂ) = (ρ : ℂ); simp
    have h11 : toeplitzCorrMatrix 2 ρ 1 1 = 1 := by change ((ρ ^ 0 : ℝ) : ℂ) = 1; simp
    have hquad_eq : star x ⬝ᵥ (toeplitzCorrMatrix 2 ρ) *ᵥ x =
        ((Complex.normSq (x 0 + (ρ : ℂ) * x 1) + (1 - ρ ^ 2) * Complex.normSq (x 1) : ℝ) : ℂ) := by
      have hlhs : star x ⬝ᵥ (toeplitzCorrMatrix 2 ρ) *ᵥ x = star (x 0) * x 0 +
          (ρ : ℂ) * star (x 0) * x 1 + (ρ : ℂ) * star (x 1) * x 0 + star (x 1) * x 1 := by
        simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, h00, h01, h10, h11, Pi.star_apply]
        ring
      have hrhs : ((Complex.normSq (x 0 + (ρ : ℂ) * x 1) +
          (1 - ρ ^ 2) * Complex.normSq (x 1) : ℝ) : ℂ) =
          (x 0 + (ρ : ℂ) * x 1) * star (x 0 + (ρ : ℂ) * x 1) +
            ((1 - ρ ^ 2 : ℝ) : ℂ) * (x 1 * star (x 1)) := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.star_def, ← Complex.mul_conj,
          ← Complex.mul_conj]
      rw [hlhs, hrhs]; simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]; ring
    rw [hquad_eq, Complex.pos_iff, Complex.ofReal_re]
    refine ⟨?_, (Complex.ofReal_im _).symm⟩
    by_contra hle; push Not at hle
    have hx1 : x 1 = 0 := Complex.normSq_eq_zero.mp (by
      nlinarith [Complex.normSq_nonneg (x 0 + (ρ : ℂ) * x 1), Complex.normSq_nonneg (x 1)])
    have hx0 : x 0 = 0 := Complex.normSq_eq_zero.mp (by
      rw [hx1, mul_zero, add_zero, Complex.normSq_zero, mul_zero, add_zero] at hle
      linarith [Complex.normSq_nonneg (x 0)])
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Positive definiteness of the benchmark transmit target correlation matrix
$\mathbf{R}_{\mathrm{T}}$ with correlation coefficient $\rho = 0.7$. -/
theorem posDef_toeplitzCorrMatrix_benchmark_RT : (toeplitzCorrMatrix 2 (7 / 10)).PosDef :=
  posDef_toeplitzCorrMatrix_two (by norm_num)

/-- Positive definiteness of the benchmark user channel correlation matrix
$\mathbf{R}_k$ with correlation coefficient $\rho = 0.8$. -/
theorem posDef_toeplitzCorrMatrix_benchmark_R : (toeplitzCorrMatrix 2 (4 / 5)).PosDef :=
  posDef_toeplitzCorrMatrix_two (by norm_num)

end Papers.arxiv_2202_06207
