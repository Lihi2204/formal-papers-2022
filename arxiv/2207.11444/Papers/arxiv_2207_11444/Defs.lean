module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Abughalwa, H. D. Tuan, D. N. Nguyen, H.
   V. Poor, L. Hanzo, "Finite-Blocklength RIS-Aided Transmit Beamforming", arXiv:2207.11444
   (v1), https://arxiv.org/abs/2207.11444. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite-Blocklength RIS-Aided Transmit Beamforming: System Model & Rate Definitions

This module formalizes the system model, cascaded reconfigurable intelligent surface (RIS) channel
decomposition, signal-to-interference-plus-noise ratio (SINR), long-blocklength (LBL) rate,
finite-blocklength (FBL / URLLC) dispersion and achievable rate, geometric-mean rate (GM-rate),
power feasibility, and weighted-sum iteration surrogate from Section II of
M. Abughalwa, H. D. Tuan, D. N. Nguyen, H. V. Poor, and L. Hanzo,
*Finite-Blocklength RIS-Aided Transmit Beamforming* (`arXiv:2207.11444v1`).

## Main declarations

- `phaseVec`: unit-modulus RIS reflection vector $e^{\jmath \boldsymbol{\theta}} \in \mathbb{C}^N$.
- `elementChannel`, `cascadedChannel`, `cascadedChannel_eq_sum`: BS–RIS–UE cascaded channel
  decomposition $\mathcal{H}_k(\boldsymbol{\theta}) = \sum_n e^{\jmath \theta_n} \mathcal{H}_{k,n}$.
- `interferenceNoise`, `totalPowerNoise`, `sinr`: interference-plus-noise power $\alpha_k$, total
  received power $\beta_k$, and effective SINR $g_k(\mathbf{w}, \boldsymbol{\theta})$.
- `lblRate`, `dispersion`, `dispersion_eq_two_mul_one_sub_div`, `fblRate`: LBL Shannon rate $r_k$,
  channel dispersion $\upsilon_k$, and URLLC FBL rate $\hat{r}_k = r_k - a\sqrt{\upsilon_k}$.
- `gmRate`, `lblGmRate`, `IsBeamformerFeasible`, `IsFeasiblePoint`: GM-rate objectives $\hat{f}$,
  $f$ and transmit power constraint $\sum_k \|\mathbf{w}_k\|^2 \le P$.
- `iterWeight`, `weightedSumFblRate`: adaptive weights $\gamma_k^{(\kappa)}$ and linearized
  weighted-sum surrogate $\hat{f}^{(\kappa)}(\mathbf{w}, \boldsymbol{\theta})$.

## Source correspondence

- `TVT_final_21_07_22.tex`, Section II,
  equations `(1)`–`(9)`.

## Formalization Notes

None in this module; formula discrepancies in Section II-A and II-B are recorded in
`README.md#formalization-notes` and `Papers/arxiv_2207_11444/ErrataVerification.lean`.
-/

public section

namespace Papers.arxiv_2207_11444

open scoped BigOperators InnerProductSpace ComplexConjugate

section ChannelModel

/-- Unit-modulus RIS reflection vector $e^{\jmath \boldsymbol{\theta}} \in \mathbb{C}^N$
associated with phase shifts $\boldsymbol{\theta} \in \mathbb{R}^N$. -/
@[expose] noncomputable def phaseVec {N : ℕ} (θ : Fin N → ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℂ)).symm fun n ↦ Complex.exp (Complex.I * (θ n : ℂ))

@[simp]
lemma phaseVec_apply {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    phaseVec θ n = Complex.exp (Complex.I * (θ n : ℂ)) :=
  rfl

lemma norm_phaseVec_entry {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    ‖phaseVec θ n‖ = 1 := by
  rw [phaseVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ n)

lemma norm_sq_phaseVec {N : ℕ} (θ : Fin N → ℝ) :
    ‖phaseVec θ‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Single-element selection matrix $\Upsilon_n \in \mathbb{C}^{N \times N}$ with $(n, n)$-entry $1$
and all other entries $0$. -/
@[expose] def selectionMatrix (N : ℕ) (n : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single n n 1

lemma selectionMatrix_apply (N : ℕ) (n i j : Fin N) :
    selectionMatrix N n i j = if i = n ∧ j = n then 1 else 0 := by
  simp [selectionMatrix, Matrix.single_apply, eq_comm]

/-- Effective RIS-to-UE $k$ vector $\tilde{h}_{\text{BR-}k} \in \mathbb{C}^{1 \times N}$ combining
path-loss factors $\sqrt{\beta_{\text{B-R}}}\sqrt{\beta_{\text{R-}k}}$, small-scale fading
$h_{\text{R-}k}$, and spatial correlation factor $\mathcal{R}_{\text{R-}k}^{1/2}$. -/
noncomputable def effectiveRisUserRow {N : ℕ} (βBR βRk : ℝ) (hRk : Fin N → ℂ)
    (corrSqrt : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℂ :=
  fun n ↦ ((Real.sqrt βBR * Real.sqrt βRk : ℝ) : ℂ) * ∑ m : Fin N, hRk m * corrSqrt m n

/-- Per-element BS–RIS–UE $k$ channel row $\mathcal{H}_{k,n} = \tilde{h}_{\text{BR-}k} \Upsilon_n
H_{\text{B-R}} \in \mathbb{C}^{1 \times M}$ from equation `(1)`. -/
@[expose] def elementChannel {N M : ℕ} (hBRk : Fin N → ℂ) (HBR : Matrix (Fin N) (Fin M) ℂ)
    (n : Fin N) : Fin M → ℂ :=
  fun m ↦ hBRk n * HBR n m

@[simp]
lemma elementChannel_apply {N M : ℕ} (hBRk : Fin N → ℂ) (HBR : Matrix (Fin N) (Fin M) ℂ)
    (n : Fin N) (m : Fin M) :
    elementChannel hBRk HBR n m = hBRk n * HBR n m :=
  rfl

/-- Equivalence between `elementChannel` and matrix multiplication
$\tilde{h}_{\text{BR-}k} \Upsilon_n H_{\text{B-R}}$ on row vectors. -/
lemma elementChannel_eq_vecMul_selection {N M : ℕ} (hBRk : Fin N → ℂ)
    (HBR : Matrix (Fin N) (Fin M) ℂ) (n : Fin N) :
    elementChannel hBRk HBR n = Matrix.vecMul (Matrix.vecMul hBRk (selectionMatrix N n)) HBR := by
  ext m
  simp [elementChannel_apply, Matrix.vecMul, dotProduct, selectionMatrix_apply, ite_and]

/-- Cascaded BS–RIS–UE $k$ channel $\mathcal{H}_k(\boldsymbol{\theta}) = \tilde{h}_{\text{BR-}k}
\mathrm{diag}(e^{\jmath \boldsymbol{\theta}}) H_{\text{B-R}} \in \mathbb{C}^{1 \times M}$
from equation `(1)`. -/
noncomputable def cascadedChannel {N M : ℕ} (hBRk : Fin N → ℂ)
    (HBR : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) : Fin M → ℂ :=
  Matrix.vecMul (Matrix.vecMul hBRk (Matrix.diagonal (fun n ↦ phaseVec θ n))) HBR

lemma cascadedChannel_apply {N M : ℕ} (hBRk : Fin N → ℂ)
    (HBR : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) (m : Fin M) :
    cascadedChannel hBRk HBR θ m = ∑ n : Fin N, hBRk n * phaseVec θ n * HBR n m := by
  simp [cascadedChannel, Matrix.vecMul, dotProduct, Matrix.diagonal]

/-- Decomposition $\mathcal{H}_k(\boldsymbol{\theta}) = \sum_{n=1}^N e^{\jmath \theta_n}
\mathcal{H}_{k,n}$ from equation `(1)`. -/
theorem cascadedChannel_eq_sum {N M : ℕ} (hBRk : Fin N → ℂ)
    (HBR : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) :
    cascadedChannel hBRk HBR θ = ∑ n : Fin N, phaseVec θ n • elementChannel hBRk HBR n := by
  ext m
  rw [cascadedChannel_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Pi.smul_apply, elementChannel_apply, smul_eq_mul]
  ring

/-- Complex inner-product pairing $\mathcal{H}_k \mathbf{w}_j = \sum_{m=1}^M \mathcal{H}_k(m)
\mathbf{w}_j(m)$ between a channel row vector and a beamforming vector. -/
@[expose] def channelBeamInner {M : ℕ} (h : Fin M → ℂ) (w : EuclideanSpace ℂ (Fin M)) : ℂ :=
  ∑ m : Fin M, h m * w m

lemma channelBeamInner_def {M : ℕ} (h : Fin M → ℂ) (w : EuclideanSpace ℂ (Fin M)) :
    channelBeamInner h w = ∑ m : Fin M, h m * w m :=
  rfl

@[simp]
lemma channelBeamInner_zero {M : ℕ} (h : Fin M → ℂ) :
    channelBeamInner h 0 = 0 := by
  simp [channelBeamInner]

lemma channelBeamInner_add {M : ℕ} (h : Fin M → ℂ) (u v : EuclideanSpace ℂ (Fin M)) :
    channelBeamInner h (u + v) = channelBeamInner h u + channelBeamInner h v := by
  simp [channelBeamInner, mul_add, Finset.sum_add_distrib]

lemma channelBeamInner_sub {M : ℕ} (h : Fin M → ℂ) (u v : EuclideanSpace ℂ (Fin M)) :
    channelBeamInner h (u - v) = channelBeamInner h u - channelBeamInner h v := by
  simp [channelBeamInner, mul_sub, Finset.sum_sub_distrib]

lemma channelBeamInner_smul {M : ℕ} (h : Fin M → ℂ) (c : ℂ) (w : EuclideanSpace ℂ (Fin M)) :
    channelBeamInner h (c • w) = c * channelBeamInner h w := by
  simp only [channelBeamInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Expansion $\mathcal{H}_k(\boldsymbol{\theta}) \mathbf{w}_j = \sum_{n=1}^N e^{\jmath \theta_n}
(\mathcal{H}_{k,n} \mathbf{w}_j)$. -/
theorem cascadedChannelBeamInner_eq_sum {N M : ℕ} (hBRk : Fin N → ℂ)
    (HBR : Matrix (Fin N) (Fin M) ℂ) (θ : Fin N → ℝ) (w : EuclideanSpace ℂ (Fin M)) :
    channelBeamInner (cascadedChannel hBRk HBR θ) w =
      ∑ n : Fin N, phaseVec θ n * channelBeamInner (elementChannel hBRk HBR n) w := by
  simp only [channelBeamInner, cascadedChannel_apply, elementChannel_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

end ChannelModel

section RatesAndObjectives

/-- Multi-user RIS system parameters: channel rows `hBR k`, BS–RIS matrix `HBR`, noise power
`σ`, transmit power budget `P`, and URLLC dispersion coefficient `a`. -/
structure RisSystem (K M N : ℕ) where
  /-- Direct RIS-to-user channel row vector `h_{R,k}` of length `N` for user `k`. -/
  hBR : Fin K → Fin N → ℂ
  /-- Base-station-to-RIS channel matrix `H_{B,R}` of size `N × M`. -/
  HBR : Matrix (Fin N) (Fin M) ℂ
  /-- Receiver additive white Gaussian noise variance `σ > 0`. -/
  σ : ℝ
  /-- Base-station total transmit power budget `P > 0`. -/
  P : ℝ
  /-- Finite-blocklength dispersion scaling factor `a ≥ 0`. -/
  a : ℝ

/-- Dispersion scaling factor $a = \frac{1}{\sqrt{\mathcal{B} t_t}} Q_G^{-1}(\epsilon^c)$
from Section II (`TVT_final_21_07_22.tex:391`). -/
noncomputable def dispersionCoeff (bandwidth duration qInvErr : ℝ) : ℝ :=
  qInvErr / Real.sqrt (bandwidth * duration)

lemma dispersionCoeff_nonneg {bandwidth duration qInvErr : ℝ} (hq : 0 ≤ qInvErr) :
    0 ≤ dispersionCoeff bandwidth duration qInvErr :=
  div_nonneg hq (Real.sqrt_nonneg _)

/-- Interference-plus-noise power at UE $k$,
$\alpha_k(\mathbf{w}, \boldsymbol{\theta}) = \sum_{j \in \mathcal{K} \setminus \{k\}}
|\mathcal{H}_k(\boldsymbol{\theta}) \mathbf{w}_j|^2 + \sigma$, from equation `(2)`. -/
noncomputable def interferenceNoise {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k,
    ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w j)‖ ^ 2) + sys.σ

lemma interferenceNoise_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    interferenceNoise sys w θ k =
      (∑ j ∈ Finset.univ.erase k,
        ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w j)‖ ^ 2) + sys.σ := by
  unfold interferenceNoise; rfl

/-- Total received signal-plus-interference-plus-noise power at UE $k$,
$\beta_k(\mathbf{w}, \boldsymbol{\theta}) = \sum_{j \in \mathcal{K}}
|\mathcal{H}_k(\boldsymbol{\theta}) \mathbf{w}_j|^2 + \sigma$, from equation `(6)`. -/
noncomputable def totalPowerNoise {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w j)‖ ^ 2) + sys.σ

lemma totalPowerNoise_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    totalPowerNoise sys w θ k =
      (∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w j)‖ ^ 2) +
        sys.σ := by
  unfold totalPowerNoise; rfl

theorem totalPowerNoise_eq_interferenceNoise_add {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    totalPowerNoise sys w θ k =
      interferenceNoise sys w θ k +
        ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w k)‖ ^ 2 := by
  simp only [totalPowerNoise, interferenceNoise]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w j)‖ ^ 2)
    (Finset.mem_univ k)
  linarith

lemma interferenceNoise_pos {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    0 < interferenceNoise sys w θ k := by
  unfold interferenceNoise
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

lemma interferenceNoise_le_totalPowerNoise {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    interferenceNoise sys w θ k ≤ totalPowerNoise sys w θ k := by
  rw [totalPowerNoise_eq_interferenceNoise_add]
  linarith [sq_nonneg ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w k)‖]

lemma totalPowerNoise_pos {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    0 < totalPowerNoise sys w θ k :=
  lt_of_lt_of_le (interferenceNoise_pos hσ w θ k) (interferenceNoise_le_totalPowerNoise sys w θ k)

/-- Effective SINR at UE $k$,
$g_k(\mathbf{w}, \boldsymbol{\theta}) = |\mathcal{H}_k(\boldsymbol{\theta})\mathbf{w}_k|^2 /
\alpha_k(\mathbf{w}, \boldsymbol{\theta})$, from equation `(2)`. -/
noncomputable def sinr {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w k)‖ ^ 2 /
    interferenceNoise sys w θ k

lemma sinr_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    sinr sys w θ k =
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w k)‖ ^ 2 /
        interferenceNoise sys w θ k := by
  unfold sinr; rfl

lemma sinr_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ sinr sys w θ k :=
  div_nonneg (sq_nonneg _) (le_of_lt (interferenceNoise_pos hσ w θ k))

lemma sinr_pos_iff {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    0 < sinr sys w θ k ↔ channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (w k) ≠ 0 := by
  rw [sinr, div_pos_iff_of_pos_right (interferenceNoise_pos hσ w θ k)]
  simp [sq_pos_iff]

lemma one_add_sinr_eq_div {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    1 + sinr sys w θ k = totalPowerNoise sys w θ k / interferenceNoise sys w θ k := by
  have hα : interferenceNoise sys w θ k ≠ 0 := ne_of_gt (interferenceNoise_pos hσ w θ k)
  rw [sinr, one_add_div hα, totalPowerNoise_eq_interferenceNoise_add]

/-- Long-blocklength (LBL) rate $r_k(\mathbf{w}, \boldsymbol{\theta}) = \ln(1 + g_k(\mathbf{w},
\boldsymbol{\theta}))$ in nats/sec/Hz (`TVT_final_21_07_22.tex:374`). -/
noncomputable def lblRate {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  Real.log (1 + sinr sys w θ k)

lemma lblRate_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    lblRate sys w θ k = Real.log (1 + sinr sys w θ k) := by
  unfold lblRate; rfl

lemma lblRate_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ lblRate sys w θ k := by
  apply Real.log_nonneg
  linarith [sinr_nonneg hσ w θ k]

/-- Channel dispersion $\upsilon_k(\mathbf{w}, \boldsymbol{\theta}) = 2 \frac{g_k(\mathbf{w},
\boldsymbol{\theta})}{1 + g_k(\mathbf{w}, \boldsymbol{\theta})}$ from equation `(4)`. -/
noncomputable def dispersion {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  2 * (sinr sys w θ k / (1 + sinr sys w θ k))

lemma dispersion_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    dispersion sys w θ k = 2 * (sinr sys w θ k / (1 + sinr sys w θ k)) := by
  unfold dispersion; rfl

/-- Equivalent dispersion identity $\upsilon_k(\mathbf{w}, \boldsymbol{\theta}) =
2(1 - \alpha_k(\mathbf{w}, \boldsymbol{\theta}) / \beta_k(\mathbf{w}, \boldsymbol{\theta}))$
from equation `(5)`. -/
theorem dispersion_eq_two_mul_one_sub_div {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    dispersion sys w θ k =
      2 * (1 - interferenceNoise sys w θ k / totalPowerNoise sys w θ k) := by
  have hα : interferenceNoise sys w θ k ≠ 0 := ne_of_gt (interferenceNoise_pos hσ w θ k)
  have hβ : totalPowerNoise sys w θ k ≠ 0 := ne_of_gt (totalPowerNoise_pos hσ w θ k)
  rw [totalPowerNoise_eq_interferenceNoise_add] at hβ ⊢
  rw [dispersion, sinr]
  field_simp [hα, hβ]
  ring

lemma dispersion_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ dispersion sys w θ k := by
  rw [dispersion]
  have hg := sinr_nonneg hσ w θ k
  positivity

lemma dispersion_pos_of_sinr_pos {K M N : ℕ} (sys : RisSystem K M N)
    {w : Fin K → EuclideanSpace ℂ (Fin M)} {θ : Fin N → ℝ} {k : Fin K}
    (hg : 0 < sinr sys w θ k) :
    0 < dispersion sys w θ k := by
  rw [dispersion]
  positivity

lemma dispersion_lt_two {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    dispersion sys w θ k < 2 := by
  rw [dispersion_eq_two_mul_one_sub_div hσ]
  have hα := interferenceNoise_pos hσ w θ k
  have hβ := totalPowerNoise_pos hσ w θ k
  have hdiv : 0 < interferenceNoise sys w θ k / totalPowerNoise sys w θ k := div_pos hα hβ
  linarith

/-- Achievable finite-blocklength (URLLC) rate
$\hat{r}_k(\mathbf{w}, \boldsymbol{\theta}) = r_k(\mathbf{w}, \boldsymbol{\theta}) -
a \upsilon_k^{1/2}(\mathbf{w}, \boldsymbol{\theta})$ from equation `(3)`. -/
noncomputable def fblRate {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  lblRate sys w θ k - sys.a * Real.sqrt (dispersion sys w θ k)

lemma fblRate_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) :
    fblRate sys w θ k = lblRate sys w θ k - sys.a * Real.sqrt (dispersion sys w θ k) := by
  unfold fblRate; rfl

/-- Geometric-mean FBL rate (GM-rate)
$\hat{f}(\mathbf{w}, \boldsymbol{\theta}) = \left(\prod_{k=1}^K \hat{r}_k(\mathbf{w},
\boldsymbol{\theta})\right)^{1/K}$ from equation `(7a)`. -/
noncomputable def gmRate {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) : ℝ :=
  (∏ k : Fin K, fblRate sys w θ k) ^ ((1 : ℝ) / (K : ℝ))

lemma gmRate_def {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) :
    gmRate sys w θ = (∏ k : Fin K, fblRate sys w θ k) ^ ((1 : ℝ) / (K : ℝ)) := by
  unfold gmRate; rfl

/-- Geometric-mean LBL rate $f(\mathbf{w}, \boldsymbol{\theta}) = \left(\prod_{k=1}^K
r_k(\mathbf{w}, \boldsymbol{\theta})\right)^{1/K}$ from equation `(8)`. -/
noncomputable def lblGmRate {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) : ℝ :=
  (∏ k : Fin K, lblRate sys w θ k) ^ ((1 : ℝ) / (K : ℝ))

lemma gmRate_le_lblGmRate {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (ha : 0 ≤ sys.a) (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ)
    (hfbl : ∀ k : Fin K, 0 ≤ fblRate sys w θ k) :
    gmRate sys w θ ≤ lblGmRate sys w θ := by
  unfold gmRate lblGmRate
  refine Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hfbl k) ?_ (by positivity)
  have hle : ∀ k : Fin K, fblRate sys w θ k ≤ lblRate sys w θ k := by
    intro k
    unfold fblRate
    have hdisp : 0 ≤ sys.a * Real.sqrt (dispersion sys w θ k) :=
      mul_nonneg ha (Real.sqrt_nonneg _)
    linarith [lblRate_nonneg hσ w θ k]
  have hprod : ∀ s : Finset (Fin K), ∏ k ∈ s, fblRate sys w θ k ≤ ∏ k ∈ s, lblRate sys w θ k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      exact mul_le_mul (hle k) ih (Finset.prod_nonneg fun j _ ↦ hfbl j) (lblRate_nonneg hσ w θ k)
  exact hprod Finset.univ

/-- Transmit sum-power constraint $\sum_{k=1}^K \|\mathbf{w}_k\|^2 \le P$ from equation `(7b)`. -/
def IsBeamformerFeasible {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : Prop :=
  ∑ k : Fin K, ‖w k‖ ^ 2 ≤ sys.P

@[simp]
theorem isBeamformerFeasible_iff {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    IsBeamformerFeasible sys w ↔ ∑ k : Fin K, ‖w k‖ ^ 2 ≤ sys.P := Iff.rfl

/-- Joint feasibility of $(\mathbf{w}, \boldsymbol{\theta})$ for the FBL GM-rate problem `(7)`:
sum power within budget $P$ and strictly positive FBL rate for every user. -/
def IsFeasiblePoint {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) : Prop :=
  IsBeamformerFeasible sys w ∧ ∀ k : Fin K, 0 < fblRate sys w θ k

@[simp]
theorem isFeasiblePoint_iff {K M N : ℕ} (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) :
    IsFeasiblePoint sys w θ ↔ IsBeamformerFeasible sys w ∧ ∀ k : Fin K, 0 < fblRate sys w θ k :=
  Iff.rfl

/-- Adaptive iteration weight
$\gamma_k^{(\kappa)} = \frac{\max_{k' \in \mathcal{K}} \hat{r}_{k'}(\mathbf{w}^{(\kappa)},
\boldsymbol{\theta}^{(\kappa)})}{\hat{r}_k(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)})}$
from equation `(9)`. -/
noncomputable def iterWeight {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k : Fin K) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun k' ↦ fblRate sys w θ k') / fblRate sys w θ k

lemma iterWeight_pos {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    {w : Fin K → EuclideanSpace ℂ (Fin M)} {θ : Fin N → ℝ}
    (hr : ∀ k : Fin K, 0 < fblRate sys w θ k) (k : Fin K) :
    0 < iterWeight sys w θ k := by
  unfold iterWeight
  have hmax : 0 < Finset.univ.sup' Finset.univ_nonempty fun k' ↦ fblRate sys w θ k' :=
    lt_of_lt_of_le (hr k) (Finset.le_sup' (fun k' ↦ fblRate sys w θ k') (Finset.mem_univ k))
  exact div_pos hmax (hr k)

lemma one_le_iterWeight {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    {w : Fin K → EuclideanSpace ℂ (Fin M)} {θ : Fin N → ℝ}
    (hr : ∀ k : Fin K, 0 < fblRate sys w θ k) (k : Fin K) :
    1 ≤ iterWeight sys w θ k := by
  unfold iterWeight
  rw [one_le_div (hr k)]
  exact Finset.le_sup' (fun k' ↦ fblRate sys w θ k') (Finset.mem_univ k)

/-- Weighted sum FBL rate objective
$\hat{f}^{(\kappa)}(\mathbf{w}, \boldsymbol{\theta}) = \sum_{k=1}^K \gamma_k^{(\kappa)}
\hat{r}_k(\mathbf{w}, \boldsymbol{\theta})$ from equation `(10)`. -/
noncomputable def weightedSumFblRate {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, iterWeight sys wk θk k * fblRate sys w θ k

lemma weightedSumFblRate_def {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) :
    weightedSumFblRate sys wk θk w θ =
      ∑ k : Fin K, iterWeight sys wk θk k * fblRate sys w θ k := by
  unfold weightedSumFblRate; rfl

lemma weightedSumFblRate_self {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    {wk : Fin K → EuclideanSpace ℂ (Fin M)} {θk : Fin N → ℝ}
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    weightedSumFblRate sys wk θk wk θk =
      (K : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k' ↦ fblRate sys wk θk k') := by
  unfold weightedSumFblRate iterWeight
  have hterm : ∀ k : Fin K,
      ((Finset.univ.sup' Finset.univ_nonempty fun k' ↦ fblRate sys wk θk k') /
        fblRate sys wk θk k) * fblRate sys wk θk k =
      Finset.univ.sup' Finset.univ_nonempty fun k' ↦ fblRate sys wk θk k' := fun k ↦
    div_mul_cancel₀ _ (ne_of_gt (hr k))
  simp [hterm]

end RatesAndObjectives

end Papers.arxiv_2207_11444

end
