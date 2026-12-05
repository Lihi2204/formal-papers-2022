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

public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2207_11444.Beamforming

/-!
# Finite-Blocklength RIS-Aided Transmit Beamforming: RIS Phase-Shift Iteration & Algorithm 1

This module formalizes Section II-B ("Programmable reflecting elements' descent iteration") and
Section II-C ("Algorithm") of M. Abughalwa, H. D. Tuan, D. N. Nguyen, H. V. Poor, and L. Hanzo,
*Finite-Blocklength RIS-Aided Transmit Beamforming* (`arXiv:2207.11444v1`).

## Main declarations

- `ellVec`, `risCoeffC1`, `risCoeffB1`, `risCoeffA1`, `risPsiSingle`: per-user quadratic surrogate
  coefficients $\tilde{a}_{k,1}^{(\kappa)}, \tilde{\mathbf{b}}_{k,1}^{(\kappa)},
  \tilde{c}_{k,1}^{(\kappa)}, \Psi_p^{(\kappa)}$ for LBL rate `(24)`.
- `risCoeffC2`, `risCoeffB2`, `risCoeffA2`: per-user dispersion upper-bound coefficients `(25)`,
  restoring the missing factor $a$ on the $\sigma$ term and omitting the stray
  outer sum over $j$ in `(25)`.
- `risCoeffA`, `risCoeffB`, `risCoeffC`, `risPsiHat`, `risQuadObj`: aggregated quadratic phase
  surrogate `(27)`.
- `risLinearSurrogate`, `risLinearCoeff`: linear trigonometric minorant $\hat{f}_p^{(\kappa)}$ in
  `(28)` derived from the Hermitian eigenvalue majorization
  $\lambda_{\max}(\hat{\Psi}_p^{(\kappa)}) I_N - \hat{\Psi}_p^{(\kappa)} \succeq 0$.
- `risAngle`, `phaseUpdate`: closed-form PRE phase update $\theta_n^{(\kappa+1)} = 2\pi -
  \angle z_n$ `(30)`.
- `phase_step_nondecreasing`, `phase_step_strict_ascent`: monotonicity and strict ascent `(22)`.
- `algStep`, `algStopCondition`, `algStep_weightedSum_nondecreasing`,
  `algStep_weightedSum_strict_ascent`, `gmRate_ge_of_harmSum_le`: Algorithm 1 iteration,
  alternating weighted-sum ascent, and harmonic-sum GM ascent condition.

## Source correspondence

- `TVT_final_21_07_22.tex`, Section II-B (`(22)`–`(30)`) and Section II-C (Algorithm 1).

## Formalization Notes

In `TVT_final_21_07_22.tex:558`, the display prints a stray outer
$\sum_{j=1}^K$ before $(e^{\jmath \boldsymbol{\theta}})^H \Psi_p^{(\kappa)}
e^{\jmath \boldsymbol{\theta}}$, line 561 omits the factor $a$ on the $\sigma$ term of
$\tilde{a}_{k,2}^{(\kappa)}$, and line 591 writes
$-(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)}
e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ instead of
$+(e^{\jmath \boldsymbol{\theta}^{(\kappa)}})^H \hat{\Psi}_p^{(\kappa)}
e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ (required for tightness at
$\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$). This module formalizes the
mathematically valid bounds and `ErrataVerification.lean` exhibits counterexamples to the
literal source expressions. Note also that lines 551–552 define $\Psi_p^{(\kappa)}$ with user
index $k$ suppressed on the left-hand side, and lines 603–605 equate $\hat{f}_p^{(\kappa)}$
with $\tilde{\hat{f}}_p^{(\kappa)}$.
-/

public section

namespace Papers.arxiv_2207_11444

open scoped BigOperators InnerProductSpace ComplexConjugate ComplexOrder

section PhaseSurrogate

/-- Effective channel response $\ell_{k,j}^{(\kappa)} =
\mathcal{H}_k(\boldsymbol{\theta}^{(\kappa)}) \mathbf{w}_j^{(\kappa+1)} \in \mathbb{C}$
from Section II-B (`TVT_final_21_07_22.tex:528`). -/
noncomputable def ellVec {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k j : Fin K) : ℂ :=
  channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)

/-- Element-wise response vector $d_{k,j} \in \mathbb{C}^N$ with entries
$d_{k,j}(n) = \mathcal{H}_{k,n} \mathbf{w}_j^{(\kappa+1)}$ so that
$\mathcal{H}_k(\boldsymbol{\theta}) \mathbf{w}_j^{(\kappa+1)} = \sum_n e^{\jmath \theta_n}
d_{k,j}(n) = \langle e^{-\jmath \boldsymbol{\theta}}, d_{k,j} \rangle$. -/
def elemBeamVec {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (k j : Fin K) : Fin N → ℂ :=
  fun n ↦ channelBeamInner (elementChannel (sys.hBR k) sys.HBR n) (wko j)

lemma elemBeamVec_apply {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (k j : Fin K) (n : Fin N) :
    elemBeamVec sys wko k j n =
      channelBeamInner (elementChannel (sys.hBR k) sys.HBR n) (wko j) := by
  unfold elemBeamVec; rfl

lemma channelBeamInner_cascaded_eq_sum_elemBeamVec {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) (k j : Fin K) :
    channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j) =
      ∑ n : Fin N, phaseVec θ n * elemBeamVec sys wko k j n :=
  cascadedChannelBeamInner_eq_sum (sys.hBR k) sys.HBR θ (wko j)

lemma ellVec_eq_sum {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k j : Fin K) :
    ellVec sys wko θk k j = ∑ n : Fin N, phaseVec θk n * elemBeamVec sys wko k j n :=
  channelBeamInner_cascaded_eq_sum_elemBeamVec sys wko θk k j

/-- Per-user Hermitian RIS Gram matrix $\Psi_{p,k}^{(\kappa)} \in \mathbb{C}^{N \times N}$
with $(n', n)$-entry $\sum_{j=1}^K \overline{\mathcal{H}_{k,n'} \mathbf{w}_j^{(\kappa+1)}}
(\mathcal{H}_{k,n} \mathbf{w}_j^{(\kappa+1)}) = \langle \mathcal{H}_{k,n}
\mathcal{W}^{(\kappa+1)} \mathcal{H}_{k,n'}^H \rangle$ from `(24)`
(`TVT_final_21_07_22.tex:550-552`). -/
def risPsiSingle {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin K, Matrix.of fun n' n ↦ star (elemBeamVec sys wko k j n') * elemBeamVec sys wko k j n

lemma risPsiSingle_apply {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) (n' n : Fin N) :
    risPsiSingle sys wko k n' n =
      ∑ j : Fin K, star (elemBeamVec sys wko k j n') * elemBeamVec sys wko k j n := by
  simp [risPsiSingle, Matrix.sum_apply]

lemma risPsiSingle_posSemidef {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    (risPsiSingle sys wko k).PosSemidef := by
  unfold risPsiSingle
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  simpa [Matrix.vecMulVec, Pi.star_apply] using
    Matrix.posSemidef_vecMulVec_star_self (elemBeamVec sys wko k j)

lemma re_inner_risPsiSingle {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) (θ : Fin N → ℝ) :
    (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re =
      ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)‖ ^ 2 := by
  have hterm : ∀ j : Fin K,
      ⟪phaseVec θ, (Matrix.of fun n' n ↦
          star (elemBeamVec sys wko k j n') * elemBeamVec sys wko k j n).toEuclideanLin
          (phaseVec θ)⟫_ℂ =
        star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j) := by
    intro j
    rw [channelBeamInner_cascaded_eq_sum_elemBeamVec]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
      star_sum, star_mul, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, phaseVec_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  unfold risPsiSingle
  simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Quadratic coefficient $\tilde{c}_{k,1}^{(\kappa)} = 1 / \alpha_{p,k}^{(\kappa)} -
1 / \beta_{p,k}^{(\kappa)}$ from equation `(24)`. -/
noncomputable def risCoeffC1 {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  1 / interferenceNoise sys wko θk k - 1 / totalPowerNoise sys wko θk k

lemma risCoeffC1_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    0 ≤ risCoeffC1 sys wko θk k := by
  unfold risCoeffC1
  have hα := interferenceNoise_pos hσ wko θk k
  have hle := interferenceNoise_le_totalPowerNoise sys wko θk k
  have : 1 / totalPowerNoise sys wko θk k ≤ 1 / interferenceNoise sys wko θk k :=
    one_div_le_one_div_of_le hα hle
  linarith

lemma risCoeffC1_def {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    risCoeffC1 sys wko θk k =
      1 / interferenceNoise sys wko θk k - 1 / totalPowerNoise sys wko θk k := by
  unfold risCoeffC1; rfl

/-- Linear coefficient $\tilde{b}_{k,1}^{(\kappa)}(n) =
\overline{\ell_{k,k}^{(\kappa)}} \mathcal{H}_{k,n} \mathbf{w}_k^{(\kappa+1)} /
\alpha_{p,k}^{(\kappa)}$ from equation `(24)`. -/
noncomputable def risCoeffB1 {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℂ :=
  ((1 / interferenceNoise sys wko θk k : ℝ) : ℂ) *
    (star (ellVec sys wko θk k k) * elemBeamVec sys wko k k n)

/-- Constant coefficient $\tilde{a}_{k,1}^{(\kappa)} =
r_{p,k}^{(\kappa)}(\boldsymbol{\theta}^{(\kappa)}) -
g_k(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa)}) - \sigma \tilde{c}_{k,1}^{(\kappa)}$
from equation `(24)`. -/
noncomputable def risCoeffA1 {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  lblRate sys wko θk k - sinr sys wko θk k - sys.σ * risCoeffC1 sys wko θk k

/-- Lower-bounding trigonometric quadratic approximation `(24)` of
$r_{p,k}^{(\kappa)}(\boldsymbol{\theta}) = r_k(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta})$. -/
theorem lblRate_ge_risQuadLower {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ) (k : Fin K) :
    lblRate sys wko θ k ≥
      risCoeffA1 sys wko θk k +
        2 * (∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θ n).re -
        risCoeffC1 sys wko θk k *
          (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
  have hα := interferenceNoise_pos hσ wko θ k
  have hαbar := interferenceNoise_pos hσ wko θk k
  have hlog := log_one_add_normSq_div_ge
    (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko k))
    (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)) hα hαbar
  have hre_sum : (∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θ n).re =
      (1 / interferenceNoise sys wko θk k) *
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko k)).re := by
    have hprod : ∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θ n =
        ((1 / interferenceNoise sys wko θk k : ℝ) : ℂ) *
          (star (ellVec sys wko θk k k) *
            channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko k)) := by
      rw [channelBeamInner_cascaded_eq_sum_elemBeamVec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [risCoeffB1]
      ring
    rw [hprod, ellVec, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hβbar : interferenceNoise sys wko θk k +
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)‖ ^ 2 =
      totalPowerNoise sys wko θk k :=
    (totalPowerNoise_eq_interferenceNoise_add sys wko θk k).symm
  have hβ : ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko k)‖ ^ 2 +
      interferenceNoise sys wko θ k =
      (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re + sys.σ := by
    rw [add_comm, ← totalPowerNoise_eq_interferenceNoise_add, totalPowerNoise_def,
      re_inner_risPsiSingle]
  rw [lblRate_def, risCoeffA1, lblRate_def, sinr_def, sinr_def, risCoeffC1, hre_sum]
  rw [hβbar, hβ] at hlog
  ring_nf at hlog ⊢
  linarith

/-- Tightness of `(24)` at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$. -/
theorem lblRate_eq_risQuadLower_self {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    lblRate sys wko θk k =
      risCoeffA1 sys wko θk k +
        2 * (∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θk n).re -
        risCoeffC1 sys wko θk k *
          (⟪phaseVec θk, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θk)⟫_ℂ).re := by
  have hαbar := interferenceNoise_pos hσ wko θk k
  have hlog := log_one_add_normSq_div_self
    (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)) hαbar
  have hre_sum : (∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θk n).re =
      (1 / interferenceNoise sys wko θk k) *
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)).re := by
    have hprod : ∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θk n =
        ((1 / interferenceNoise sys wko θk k : ℝ) : ℂ) *
          (star (ellVec sys wko θk k k) *
            channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)) := by
      rw [channelBeamInner_cascaded_eq_sum_elemBeamVec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [risCoeffB1]
      ring
    rw [hprod, ellVec, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hβbar : interferenceNoise sys wko θk k +
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)‖ ^ 2 =
      totalPowerNoise sys wko θk k :=
    (totalPowerNoise_eq_interferenceNoise_add sys wko θk k).symm
  have hβ : ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko k)‖ ^ 2 +
      interferenceNoise sys wko θk k =
      (⟪phaseVec θk, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θk)⟫_ℂ).re + sys.σ := by
    rw [add_comm, ← totalPowerNoise_eq_interferenceNoise_add, totalPowerNoise_def,
      re_inner_risPsiSingle]
  rw [lblRate_def, risCoeffA1, lblRate_def, sinr_def, risCoeffC1, hre_sum]
  rw [hβbar, hβ] at hlog
  ring_nf at hlog ⊢
  linarith

/-- Quadratic coefficient $\tilde{c}_{k,2}^{(\kappa)} = \frac{a \alpha_{p,k}^{(\kappa)}}{
(\beta_{p,k}^{(\kappa)})^2 \sqrt{\upsilon_{p,k}^{(\kappa)}}}$ from `(25)`. -/
noncomputable def risCoeffC2 {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  sys.a * interferenceNoise sys wko θk k /
    (totalPowerNoise sys wko θk k ^ 2 * Real.sqrt (dispersion sys wko θk k))

lemma risCoeffC2_def {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    risCoeffC2 sys wko θk k =
      sys.a * interferenceNoise sys wko θk k /
        (totalPowerNoise sys wko θk k ^ 2 * Real.sqrt (dispersion sys wko θk k)) := by
  unfold risCoeffC2; rfl

lemma risCoeffC2_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    0 ≤ risCoeffC2 sys wko θk k := by
  unfold risCoeffC2
  have hα := interferenceNoise_pos hσ wko θk k
  have hβ := totalPowerNoise_pos hσ wko θk k
  have hv := Real.sqrt_nonneg (dispersion sys wko θk k)
  positivity

/-- Linear coefficient $\tilde{b}_{k,2}^{(\kappa)}(n) = \frac{a}{\beta_{p,k}^{(\kappa)}
\sqrt{\upsilon_{p,k}^{(\kappa)}}} \sum_{j \neq k} \overline{\ell_{k,j}^{(\kappa)}}
\mathcal{H}_{k,n} \mathbf{w}_j^{(\kappa+1)}$ from `(25)`. -/
noncomputable def risCoeffB2 {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℂ :=
  ((sys.a / (totalPowerNoise sys wko θk k * Real.sqrt (dispersion sys wko θk k)) : ℝ) : ℂ) *
    ∑ j ∈ Finset.univ.erase k, star (ellVec sys wko θk k j) * elemBeamVec sys wko k j n

/-- Constant coefficient $\tilde{a}_{k,2}^{(\kappa)}$ from `(25)`, with
the factor $a$ restored on the $\sigma$ term so that
$a\sqrt{\upsilon_{p,k}^{(\kappa)}(\boldsymbol{\theta})}$ is bounded tightly at
$\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$. -/
noncomputable def risCoeffA2 {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  sys.a * (Real.sqrt (dispersion sys wko θk k) / 2) * (1 + 2 / dispersion sys wko θk k) +
    sys.a * sys.σ * (interferenceNoise sys wko θk k /
      (totalPowerNoise sys wko θk k * Real.sqrt (dispersion sys wko θk k))) *
      (-2 / interferenceNoise sys wko θk k + 1 / totalPowerNoise sys wko θk k)

/-- Corrected convex upper-bounding quadratic approximation `(25)` of
$a\sqrt{\upsilon_{p,k}^{(\kappa)}(\boldsymbol{\theta})}$. -/
theorem a_mul_sqrt_dispersion_le_risQuadUpper {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wko θk k) :
    sys.a * Real.sqrt (dispersion sys wko θ k) ≤
      risCoeffA2 sys wko θk k -
        2 * (∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θ n).re +
        risCoeffC2 sys wko θk k *
          (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
  have h1 := sqrt_le_half_sqrt_mul_one_add_div (dispersion_nonneg hσ wko θ k) hv
  rw [dispersion_eq_two_mul_one_sub_div hσ wko θ k] at h1 ⊢
  set vbar := dispersion sys wko θk k
  set αbar := interferenceNoise sys wko θk k
  set βbar := totalPowerNoise sys wko θk k
  set α := interferenceNoise sys wko θ k
  set β := totalPowerNoise sys wko θ k
  have hαbar : 0 < αbar := interferenceNoise_pos hσ wko θk k
  have hβbar : 0 < βbar := totalPowerNoise_pos hσ wko θk k
  have hβ : 0 < β := totalPowerNoise_pos hσ wko θ k
  have hsv : 0 < Real.sqrt vbar := Real.sqrt_pos.mpr hv
  have hstep1 : Real.sqrt (2 * (1 - α / β)) ≤
      (Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β) := by
    have heq : (Real.sqrt vbar / 2) * (1 + 2 * (1 - α / β) / vbar) =
        (Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β) := by
      have hvne : vbar ≠ 0 := ne_of_gt hv
      have hsvne : Real.sqrt vbar ≠ 0 := ne_of_gt hsv
      have hβne : β ≠ 0 := ne_of_gt hβ
      have hsqv : Real.sqrt vbar ^ 2 = vbar := Real.sq_sqrt (le_of_lt hv)
      field_simp [hvne, hsvne, hβne]
      rw [hsqv]
      ring
    linarith [h1, heq]
  have hfrac := normSq_div_add_ge (Finset.univ.erase k)
    (fun j ↦ channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j))
    (fun j ↦ channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j))
    (y := ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)‖ ^ 2)
    (ybar := ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)‖ ^ 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
  have hre_sum : (∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θ n).re =
      (sys.a / (βbar * Real.sqrt vbar)) *
        ∑ j ∈ Finset.univ.erase k,
          (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)) *
            channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)).re := by
    have hprod : ∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θ n =
        ((sys.a / (βbar * Real.sqrt vbar) : ℝ) : ℂ) *
          ∑ j ∈ Finset.univ.erase k,
            star (ellVec sys wko θk k j) *
              channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j) := by
      unfold risCoeffB2
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [channelBeamInner_cascaded_eq_sum_elemBeamVec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [vbar, βbar]
      ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    rfl
  have hmul_a : sys.a * Real.sqrt (2 * (1 - α / β)) ≤
      sys.a * ((Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β)) :=
    mul_le_mul_of_nonneg_left hstep1 ha
  have hα_def : α = (∑ j ∈ Finset.univ.erase k,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)‖ ^ 2) + sys.σ :=
    interferenceNoise_def sys wko θ k
  have hβ_def : β = (∑ j : Fin K,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)‖ ^ 2) + sys.σ :=
    totalPowerNoise_def sys wko θ k
  have hαbar_def : αbar = (∑ j ∈ Finset.univ.erase k,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)‖ ^ 2) + sys.σ :=
    interferenceNoise_def sys wko θk k
  have hβbar_def : βbar = (∑ j : Fin K,
      ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)‖ ^ 2) + sys.σ :=
    totalPowerNoise_def sys wko θk k
  rw [← hα_def, ← hβ_def, ← hαbar_def, ← hβbar_def] at hfrac
  have hnonneg_c : 0 ≤ sys.a / Real.sqrt vbar := div_nonneg ha (le_of_lt hsv)
  have hscaled := mul_le_mul_of_nonneg_left hfrac hnonneg_c
  rw [hre_sum, re_inner_risPsiSingle]
  dsimp only [vbar, αbar, βbar] at hmul_a hscaled ⊢
  have halg :
      sys.a * ((Real.sqrt vbar / 2) * (1 + 2 / vbar) - (1 / Real.sqrt vbar) * (α / β)) -
        (risCoeffA2 sys wko θk k -
          2 * ((sys.a / (βbar * Real.sqrt vbar)) *
            ∑ j ∈ Finset.univ.erase k,
              (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)) *
                channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)).re) +
          risCoeffC2 sys wko θk k *
            ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)‖ ^ 2) =
      (sys.a / Real.sqrt vbar) *
        ((αbar / βbar) *
          (2 * ((∑ j ∈ Finset.univ.erase k,
            (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)) *
              channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)).re) + sys.σ) /
            αbar - β / βbar) - α / β) := by
    unfold risCoeffA2 risCoeffC2
    have hS : ∑ j : Fin K,
        ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θ) (wko j)‖ ^ 2 = β - sys.σ := by
      linarith [hβ_def]
    rw [hS]
    dsimp only [vbar, αbar, βbar]
    have hαne : interferenceNoise sys wko θk k ≠ 0 := ne_of_gt hαbar
    have hβne : totalPowerNoise sys wko θk k ≠ 0 := ne_of_gt hβbar
    have hsvne : Real.sqrt (dispersion sys wko θk k) ≠ 0 := ne_of_gt hsv
    have hβ0 : β ≠ 0 := ne_of_gt hβ
    field_simp [hαne, hβne, hsvne, hβ0]
    ring
  dsimp only [vbar, αbar, βbar] at halg
  ring_nf at hmul_a hscaled halg ⊢
  linarith [hmul_a, hscaled, halg]

/-- Tightness of `(25)` at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$. -/
theorem a_mul_sqrt_dispersion_eq_risQuadUpper_self {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wko θk k) :
    sys.a * Real.sqrt (dispersion sys wko θk k) =
      risCoeffA2 sys wko θk k -
        2 * (∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θk n).re +
        risCoeffC2 sys wko θk k *
          (⟪phaseVec θk, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θk)⟫_ℂ).re := by
  set vbar := dispersion sys wko θk k
  set αbar := interferenceNoise sys wko θk k
  set βbar := totalPowerNoise sys wko θk k
  have hαbar : 0 < αbar := interferenceNoise_pos hσ wko θk k
  have hβbar : 0 < βbar := totalPowerNoise_pos hσ wko θk k
  have hsv : 0 < Real.sqrt vbar := Real.sqrt_pos.mpr hv
  have hdisp : vbar = 2 * (1 - αbar / βbar) :=
    dispersion_eq_two_mul_one_sub_div hσ wko θk k
  have hsum_self :
      ∑ j ∈ Finset.univ.erase k,
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)).re =
      αbar - sys.σ := by
    have h1 : ∀ j ∈ Finset.univ.erase k,
        (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)) *
          channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)).re =
        ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)‖ ^ 2 := by
      intro j _
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [Finset.sum_congr rfl h1]
    have hα_def := interferenceNoise_def sys wko θk k
    dsimp [αbar]
    linarith
  have hre_sum : (∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θk n).re =
      (sys.a / (βbar * Real.sqrt vbar)) * (αbar - sys.σ) := by
    have hprod : ∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θk n =
        ((sys.a / (βbar * Real.sqrt vbar) : ℝ) : ℂ) *
          ∑ j ∈ Finset.univ.erase k,
            star (ellVec sys wko θk k j) *
              channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j) := by
      unfold risCoeffB2
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [channelBeamInner_cascaded_eq_sum_elemBeamVec, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [vbar, βbar]
      ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    change (sys.a / (βbar * Real.sqrt vbar)) *
        ∑ j ∈ Finset.univ.erase k,
          (star (channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)) *
            channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)).re = _
    rw [hsum_self]
  have htot :
      ∑ j : Fin K, ‖channelBeamInner (cascadedChannel (sys.hBR k) sys.HBR θk) (wko j)‖ ^ 2 =
        βbar - sys.σ := by
    have hβ_def := totalPowerNoise_def sys wko θk k
    dsimp [βbar]
    linarith
  have hαne : interferenceNoise sys wko θk k ≠ 0 := ne_of_gt hαbar
  have hβne : totalPowerNoise sys wko θk k ≠ 0 := ne_of_gt hβbar
  have hsvne : Real.sqrt (dispersion sys wko θk k) ≠ 0 := ne_of_gt hsv
  have hvne : dispersion sys wko θk k ≠ 0 := ne_of_gt hv
  rw [hre_sum, re_inner_risPsiSingle, htot]
  unfold risCoeffA2 risCoeffC2
  dsimp only [vbar, αbar, βbar]
  have hv_sq : Real.sqrt (dispersion sys wko θk k) ^ 2 = dispersion sys wko θk k :=
    Real.sq_sqrt (le_of_lt hv)
  have hdisp_mul : dispersion sys wko θk k * totalPowerNoise sys wko θk k =
      2 * (totalPowerNoise sys wko θk k - interferenceNoise sys wko θk k) := by
    change dispersion sys wko θk k =
      2 * (1 - interferenceNoise sys wko θk k / totalPowerNoise sys wko θk k) at hdisp
    rw [hdisp]
    field_simp [hβne]
  rw [← sub_eq_zero]
  field_simp [hαne, hβne, hsvne, hvne]
  rw [hv_sq]
  calc
    sys.a * (dispersion sys wko θk k * 2 * dispersion sys wko θk k *
        totalPowerNoise sys wko θk k ^ 2 -
      (dispersion sys wko θk k * (dispersion sys wko θk k + 2) *
          totalPowerNoise sys wko θk k ^ 2 +
        2 * dispersion sys wko θk k * sys.σ *
          (-(2 * totalPowerNoise sys wko θk k) + interferenceNoise sys wko θk k) -
        2 ^ 2 * dispersion sys wko θk k * totalPowerNoise sys wko θk k *
          (interferenceNoise sys wko θk k - sys.σ) +
        2 * dispersion sys wko θk k * interferenceNoise sys wko θk k *
          (totalPowerNoise sys wko θk k - sys.σ))) =
      sys.a * dispersion sys wko θk k * totalPowerNoise sys wko θk k *
        (dispersion sys wko θk k * totalPowerNoise sys wko θk k -
          2 * (totalPowerNoise sys wko θk k - interferenceNoise sys wko θk k)) := by
      ring
    _ = Real.sqrt (dispersion sys wko θk k) * 2 * dispersion sys wko θk k *
          totalPowerNoise sys wko θk k ^ 2 * 0 := by
      rw [hdisp_mul]
      ring

/-- Combined per-user constant $\tilde{a}_k^{(\kappa)} = \tilde{a}_{k,1}^{(\kappa)} -
\tilde{a}_{k,2}^{(\kappa)}$ from `(26)`. -/
noncomputable def risCoeffA {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  risCoeffA1 sys wko θk k - risCoeffA2 sys wko θk k

/-- Combined per-user linear coefficient $\tilde{b}_k^{(\kappa)}(n) =
\tilde{b}_{k,1}^{(\kappa)}(n) + \tilde{b}_{k,2}^{(\kappa)}(n)$ from `(26)`. -/
noncomputable def risCoeffB {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) (n : Fin N) : ℂ :=
  risCoeffB1 sys wko θk k n + risCoeffB2 sys wko θk k n

/-- Combined per-user quadratic coefficient $\tilde{c}_k^{(\kappa)} =
\tilde{c}_{k,1}^{(\kappa)} + \tilde{c}_{k,2}^{(\kappa)}$ from `(26)`. -/
noncomputable def risCoeffC {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) : ℝ :=
  risCoeffC1 sys wko θk k + risCoeffC2 sys wko θk k

lemma risCoeffC_def {K M N : ℕ} (sys : RisSystem K M N)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    risCoeffC sys wko θk k = risCoeffC1 sys wko θk k + risCoeffC2 sys wko θk k := by
  unfold risCoeffC; rfl

lemma risCoeffC_nonneg {K M N : ℕ} {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (k : Fin K) :
    0 ≤ risCoeffC sys wko θk k :=
  add_nonneg (risCoeffC1_nonneg hσ wko θk k) (risCoeffC2_nonneg hσ ha wko θk k)

/-- Combined per-user FBL lower bound `(26)` of $\hat{r}_{p,k}^{(\kappa)}(\boldsymbol{\theta})$. -/
theorem fblRate_ge_risQuadLower {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wko θk k) :
    fblRate sys wko θ k ≥
      risCoeffA sys wko θk k +
        2 * (∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θ n).re -
        risCoeffC sys wko θk k *
          (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re := by
  have h1 := lblRate_ge_risQuadLower hσ wko θk θ k
  have h2 := a_mul_sqrt_dispersion_le_risQuadUpper hσ ha wko θk θ hv
  have hb : ∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θ n =
      (∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θ n) +
        (∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θ n) := by
    simp only [risCoeffB, add_mul, Finset.sum_add_distrib]
  rw [fblRate_def, hb, Complex.add_re]
  unfold risCoeffA risCoeffC
  linarith

/-- Tightness of `(26)` at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$. -/
theorem fblRate_eq_risQuadLower_self {K M N : ℕ}
    {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) {k : Fin K}
    (hv : 0 < dispersion sys wko θk k) :
    fblRate sys wko θk k =
      risCoeffA sys wko θk k +
        2 * (∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θk n).re -
        risCoeffC sys wko θk k *
          (⟪phaseVec θk, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θk)⟫_ℂ).re := by
  have h1 := lblRate_eq_risQuadLower_self hσ wko θk k
  have h2 := a_mul_sqrt_dispersion_eq_risQuadUpper_self hσ wko θk hv
  have hb : ∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θk n =
      (∑ n : Fin N, risCoeffB1 sys wko θk k n * phaseVec θk n) +
        (∑ n : Fin N, risCoeffB2 sys wko θk k n * phaseVec θk n) := by
    simp only [risCoeffB, add_mul, Finset.sum_add_distrib]
  rw [fblRate_def, hb, Complex.add_re]
  unfold risCoeffA risCoeffC
  linarith

/-- Aggregated constant $\tilde{a}^{(\kappa)} = \sum_{k=1}^K \gamma_k^{(\kappa)}
\tilde{a}_k^{(\kappa)}$ from `(27)`. -/
noncomputable def risTotalConst {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ k : Fin K, iterWeight sys wk θk k * risCoeffA sys wko θk k

/-- Aggregated linear vector $\tilde{b}^{(\kappa)}(n) = \sum_{k=1}^K \gamma_k^{(\kappa)}
\tilde{b}_k^{(\kappa)}(n)$ from `(27)`. -/
noncomputable def risTotalLinear {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (n : Fin N) : ℂ :=
  ∑ k : Fin K, ((iterWeight sys wk θk k : ℝ) : ℂ) * risCoeffB sys wko θk k n

/-- Aggregated Hermitian matrix $\hat{\Psi}_p^{(\kappa)} = \sum_{k=1}^K \gamma_k^{(\kappa)}
\tilde{c}_k^{(\kappa)} \Psi_{p,k}^{(\kappa)} \in \mathbb{C}^{N \times N}$ from `(27)`
(`TVT_final_21_07_22.tex:583`). -/
noncomputable def risPsiHat {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, ((iterWeight sys wk θk k * risCoeffC sys wko θk k : ℝ) : ℂ) •
    risPsiSingle sys wko k

lemma risPsiHat_def {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) :
    risPsiHat sys wk θk wko =
      ∑ k : Fin K, ((iterWeight sys wk θk k * risCoeffC sys wko θk k : ℝ) : ℂ) •
        risPsiSingle sys wko k := by
  unfold risPsiHat; rfl

lemma risPsiHat_posSemidef {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    (risPsiHat sys wk θk wko).PosSemidef := by
  unfold risPsiHat
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hw : 0 ≤ iterWeight sys wk θk k * risCoeffC sys wko θk k :=
    mul_nonneg (le_of_lt (iterWeight_pos hr k)) (risCoeffC_nonneg hσ ha wko θk k)
  have hcw : (0 : ℂ) ≤ ((iterWeight sys wk θk k * risCoeffC sys wko θk k : ℝ) : ℂ) := by
    exact_mod_cast hw
  exact Matrix.PosSemidef.smul (risPsiSingle_posSemidef sys wko k) hcw

lemma risPsiHat_isHermitian {K M N : ℕ} [NeZero K] {sys : RisSystem K M N}
    (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    (risPsiHat sys wk θk wko).IsHermitian :=
  (risPsiHat_posSemidef hσ ha wk wko θk hr).isHermitian

/-- Quadratic trigonometric surrogate RHS of `(27)`. -/
noncomputable def risQuadObj {K M N : ℕ} [NeZero K] (sys : RisSystem K M N)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (wko : Fin K → EuclideanSpace ℂ (Fin M)) (θ : Fin N → ℝ) : ℝ :=
  risTotalConst sys wk θk wko +
    2 * (∑ n : Fin N, risTotalLinear sys wk θk wko n * phaseVec θ n).re -
    (⟪phaseVec θ, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θ)⟫_ℂ).re

private lemma risQuadObj_expand {K M N : ℕ} [NeZero K]
    (sys : RisSystem K M N) (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ) :
    risQuadObj sys wk θk wko θ =
      ∑ k : Fin K, iterWeight sys wk θk k *
        (risCoeffA sys wko θk k +
          2 * (∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θ n).re -
          risCoeffC sys wko θk k *
            (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re) := by
  unfold risQuadObj risTotalConst risTotalLinear risPsiHat
  have hlin :
      (∑ n : Fin N, (∑ k : Fin K, ((iterWeight sys wk θk k : ℝ) : ℂ) *
        risCoeffB sys wko θk k n) * phaseVec θ n).re =
      ∑ k : Fin K, iterWeight sys wk θk k *
        (∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θ n).re := by
    simp only [Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        (∑ n : Fin N, ((iterWeight sys wk θk k : ℝ) : ℂ) * risCoeffB sys wko θk k n *
          phaseVec θ n) =
        ((iterWeight sys wk θk k : ℝ) : ℂ) *
          ∑ n : Fin N, risCoeffB sys wko θk k n * phaseVec θ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hre : ∑ n : Fin N, (((iterWeight sys wk θk k : ℝ) : ℂ) * risCoeffB sys wko θk k n *
        phaseVec θ n).re =
        (∑ n : Fin N, ((iterWeight sys wk θk k : ℝ) : ℂ) * risCoeffB sys wko θk k n *
          phaseVec θ n).re := (Complex.re_sum _ _).symm
    rw [hre, hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  have hquad :
      (⟪phaseVec θ, (∑ k : Fin K, ((iterWeight sys wk θk k * risCoeffC sys wko θk k : ℝ) : ℂ) •
        risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re =
      ∑ k : Fin K, iterWeight sys wk θk k * (risCoeffC sys wko θk k *
        (⟪phaseVec θ, (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ)⟫_ℂ).re) := by
    simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvec : (((iterWeight sys wk θk k * risCoeffC sys wko θk k : ℝ) : ℂ) •
        risPsiSingle sys wko k).toEuclideanLin (phaseVec θ) =
        ((iterWeight sys wk θk k * risCoeffC sys wko θk k : ℝ) : ℂ) •
          (risPsiSingle sys wko k).toEuclideanLin (phaseVec θ) := by
      ext m
      simp [Matrix.toEuclideanLin]
    rw [hvec, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_assoc]
  rw [hlin, hquad]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_add]
  ring_nf

/-- Global majorization `(27)`: $\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)},
\boldsymbol{\theta}) \ge \text{RHS of `(27)`}$. -/
theorem weightedSumFblRate_ge_risQuad {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hv : ∀ k : Fin K, 0 < dispersion sys wko θk k) :
    weightedSumFblRate sys wk θk wko θ ≥ risQuadObj sys wk θk wko θ := by
  rw [risQuadObj_expand, weightedSumFblRate_def, ge_iff_le]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (fblRate_ge_risQuadLower hσ ha wko θk θ (hv k)) (le_of_lt (iterWeight_pos hr k))

/-- Tightness of `(27)` at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$. -/
theorem weightedSumFblRate_eq_risQuad_self {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hv : ∀ k : Fin K, 0 < dispersion sys wko θk k) :
    weightedSumFblRate sys wk θk wko θk = risQuadObj sys wk θk wko θk := by
  rw [risQuadObj_expand, weightedSumFblRate_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fblRate_eq_risQuadLower_self hσ wko θk (hv k)]

end PhaseSurrogate

section PhaseUpdateOptimality

/-- Complex linear coefficient multiplying $e^{\jmath \theta_n}$ in the trigonometric minorant
$\hat{f}_p^{(\kappa)}(\boldsymbol{\theta})$ from `(28)`:
$z_n^{(\kappa)} = \tilde{b}^{(\kappa)}(n) - \sum_{m=1}^N e^{-\jmath \theta_m^{(\kappa)}}
\hat{\Psi}_p^{(\kappa)}(m, n) + \lambda_{\max}(\hat{\Psi}_p^{(\kappa)})
e^{-\jmath \theta_n^{(\kappa)}}$. -/
noncomputable def risLinearCoeff {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (n : Fin N) : ℂ :=
  risTotalLinear sys wk θk wko n -
    (∑ m : Fin N, star (phaseVec θk m) * risPsiHat sys wk θk wko m n) +
    ((risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue : ℂ) * star (phaseVec θk n)

/-- Trigonometric linear surrogate $\hat{f}_p^{(\kappa)}(\boldsymbol{\theta})$ from equation `(28)`
(`TVT_final_21_07_22.tex:588-591`). -/
noncomputable def risLinearSurrogate {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (θ : Fin N → ℝ) : ℝ :=
  risTotalConst sys wk θk wko +
    2 * (∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θ n).re +
    (⟪phaseVec θk, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θk)⟫_ℂ).re -
    2 * (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue * (N : ℝ)

lemma risLinearSurrogate_def {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (θ : Fin N → ℝ) :
    risLinearSurrogate hσ ha wk wko θk hr θ =
      risTotalConst sys wk θk wko +
        2 * (∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θ n).re +
        (⟪phaseVec θk, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θk)⟫_ℂ).re -
        2 * (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue * (N : ℝ) := by
  unfold risLinearSurrogate; rfl

private lemma inner_phaseVec_hermitian_expand {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (θk θ : Fin N → ℝ) :
    (⟪phaseVec θk, H.toEuclideanLin (phaseVec θ)⟫_ℂ).re =
      (∑ n : Fin N, (∑ m : Fin N, star (phaseVec θk m) * H m n) * phaseVec θ n).re := by
  have h1 : ⟪phaseVec θk, H.toEuclideanLin (phaseVec θ)⟫_ℂ =
      ∑ n : Fin N, (∑ m : Fin N, star (phaseVec θk m) * H m n) * phaseVec θ n := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    change (H m n * phaseVec θ n) * star (phaseVec θk m) =
      star (phaseVec θk m) * H m n * phaseVec θ n
    ring
  rw [h1]

private lemma re_inner_phaseVec_self {N : ℕ} (θk θ : Fin N → ℝ) :
    (⟪phaseVec θk, phaseVec θ⟫_ℂ).re = (∑ n : Fin N, star (phaseVec θk n) * phaseVec θ n).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ by
    change phaseVec θ n * star (phaseVec θk n) = star (phaseVec θk n) * phaseVec θ n
    ring

private lemma re_inner_sub_le_maxEigenvalue_expand {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (u v : EuclideanSpace ℂ (Fin N)) :
    (⟪u - v, H.toEuclideanLin (u - v)⟫_ℂ).re =
      (⟪u, H.toEuclideanLin u⟫_ℂ).re - 2 * (⟪v, H.toEuclideanLin u⟫_ℂ).re +
        (⟪v, H.toEuclideanLin v⟫_ℂ).re := by
  have hsymm : (⟪u, H.toEuclideanLin v⟫_ℂ).re = (⟪v, H.toEuclideanLin u⟫_ℂ).re := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    rw [← hT u v, ← inner_conj_symm (H.toEuclideanLin u) v, Complex.conj_re]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re,
    Complex.sub_re, hsymm]
  ring

/-- Eigenvalue majorization `(28)`:
$\text{RHS of `(27)`} \ge \hat{f}_p^{(\kappa)}(\boldsymbol{\theta})$. -/
theorem risQuad_ge_risLinear {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    risQuadObj sys wk θk wko θ ≥ risLinearSurrogate hσ ha wk wko θk hr θ := by
  have heig : (⟪phaseVec θ - phaseVec θk,
      (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θ - phaseVec θk)⟫_ℂ).re ≤
      (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue *
        ‖phaseVec θ - phaseVec θk‖ ^ 2 :=
    (risPsiHat_isHermitian hσ ha wk wko θk hr).re_inner_le_maxEigenvalue_mul_norm_sq
      (phaseVec θ - phaseVec θk)
  have hnorm_sq : ‖phaseVec θ - phaseVec θk‖ ^ 2 =
      2 * (N : ℝ) - 2 * (⟪phaseVec θk, phaseVec θ⟫_ℂ).re := by
    have hinner := norm_sub_sq (𝕜 := ℂ) (phaseVec θ) (phaseVec θk)
    have hs1 : ‖phaseVec θ‖ ^ 2 = (N : ℝ) := norm_sq_phaseVec θ
    have hs2 : ‖phaseVec θk‖ ^ 2 = (N : ℝ) := norm_sq_phaseVec θk
    have hconj : RCLike.re ⟪phaseVec θ, phaseVec θk⟫_ℂ = (⟪phaseVec θk, phaseVec θ⟫_ℂ).re := by
      change (⟪phaseVec θ, phaseVec θk⟫_ℂ).re = _
      rw [← inner_conj_symm (phaseVec θ) (phaseVec θk), Complex.conj_re]
    rw [hs1, hs2, hconj] at hinner
    linarith
  have hquad_exp := re_inner_sub_le_maxEigenvalue_expand (risPsiHat sys wk θk wko)
    (risPsiHat_isHermitian hσ ha wk wko θk hr) (phaseVec θ) (phaseVec θk)
  have hbound :
      (⟪phaseVec θ, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θ)⟫_ℂ).re ≤
        2 * (⟪phaseVec θk, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θ)⟫_ℂ).re -
          (⟪phaseVec θk, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θk)⟫_ℂ).re +
          2 * (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue * (N : ℝ) -
          2 * (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue *
            (⟪phaseVec θk, phaseVec θ⟫_ℂ).re := by
    rw [hnorm_sq] at heig
    linarith
  have hlin_split :
      (∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θ n).re =
        (∑ n : Fin N, risTotalLinear sys wk θk wko n * phaseVec θ n).re -
          (⟪phaseVec θk, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θ)⟫_ℂ).re +
          (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue *
            (⟪phaseVec θk, phaseVec θ⟫_ℂ).re := by
    have hsum :
        ∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θ n =
          (∑ n : Fin N, risTotalLinear sys wk θk wko n * phaseVec θ n) -
            (∑ n : Fin N,
              (∑ m : Fin N, star (phaseVec θk m) * risPsiHat sys wk θk wko m n) * phaseVec θ n) +
            (((risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue : ℂ) *
              ∑ n : Fin N, star (phaseVec θk n) * phaseVec θ n) := by
      simp only [risLinearCoeff, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum, Complex.add_re, Complex.sub_re,
      ← inner_phaseVec_hermitian_expand (risPsiHat sys wk θk wko) θk θ,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← re_inner_phaseVec_self θk θ]
  unfold risQuadObj risLinearSurrogate
  rw [hlin_split]
  change _ ≤ _
  ring_nf at hbound ⊢
  linarith [hbound]

/-- Tightness of `(28)` at $\boldsymbol{\theta} = \boldsymbol{\theta}^{(\kappa)}$. -/
theorem risQuad_eq_risLinear_self {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    risQuadObj sys wk θk wko θk = risLinearSurrogate hσ ha wk wko θk hr θk := by
  have hself : (⟪phaseVec θk, phaseVec θk⟫_ℂ).re = (N : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    exact norm_sq_phaseVec θk
  have hlin_split :
      (∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θk n).re =
        (∑ n : Fin N, risTotalLinear sys wk θk wko n * phaseVec θk n).re -
          (⟪phaseVec θk, (risPsiHat sys wk θk wko).toEuclideanLin (phaseVec θk)⟫_ℂ).re +
          (risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue * (N : ℝ) := by
    have hsum :
        ∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θk n =
          (∑ n : Fin N, risTotalLinear sys wk θk wko n * phaseVec θk n) -
            (∑ n : Fin N,
              (∑ m : Fin N, star (phaseVec θk m) * risPsiHat sys wk θk wko m n) *
                phaseVec θk n) +
            (((risPsiHat_isHermitian hσ ha wk wko θk hr).maxEigenvalue : ℂ) *
              ∑ n : Fin N, star (phaseVec θk n) * phaseVec θk n) := by
      simp only [risLinearCoeff, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum, Complex.add_re, Complex.sub_re,
      ← inner_phaseVec_hermitian_expand (risPsiHat sys wk θk wko) θk θk,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← re_inner_phaseVec_self θk θk, hself]
  unfold risQuadObj risLinearSurrogate
  rw [hlin_split]
  ring

/-- Normalized non-negative phase angle $\angle z \in [0, 2\pi)$ matching the paper's notation
(`TVT_final_21_07_22.tex:338`), obtained by shifting `Complex.arg z ∈ (-π, π]` by $2\pi$ when
`Complex.arg z < 0`. -/
noncomputable def risAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

lemma risAngle_mem_Ico (z : ℂ) : risAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  unfold risAngle
  split_ifs with h
  · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
  · have hlt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hneg : Complex.arg z < 0 := lt_of_not_ge h
    exact ⟨by linarith, by linarith⟩

/-- Closed-form PRE phase update `(30)`:
$\theta_n^{(\kappa+1)} = 2\pi - \angle z_n^{(\kappa)}$. -/
noncomputable def phaseUpdate {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (n : Fin N) : ℝ :=
  2 * Real.pi - risAngle (risLinearCoeff hσ ha wk wko θk hr n)

lemma exp_phaseUpdate_mul_coeff (z : ℂ) :
    z * Complex.exp (Complex.I * ((2 * Real.pi - risAngle z : ℝ) : ℂ)) = ((‖z‖ : ℝ) : ℂ) := by
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi - risAngle z : ℝ) : ℂ)) =
      Complex.exp (-(Complex.arg z * Complex.I)) := by
    have hdiff : ∃ k : ℤ, Complex.I * ((2 * Real.pi - risAngle z : ℝ) : ℂ) =
        -(Complex.arg z * Complex.I) + k * (2 * Real.pi * Complex.I) := by
      unfold risAngle
      split_ifs with h
      · refine ⟨1, ?_⟩
        push_cast
        ring
      · refine ⟨0, ?_⟩
        push_cast
        ring
    obtain ⟨k, hk⟩ := hdiff
    rw [hk, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  have hnorm := Complex.norm_mul_exp_arg_mul_I z
  calc
    z * Complex.exp (-(Complex.arg z * Complex.I))
        = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.arg z * Complex.I) *
            Complex.exp (-(Complex.arg z * Complex.I)) := by rw [hnorm]
    _ = ((‖z‖ : ℝ) : ℂ) * (Complex.exp (Complex.arg z * Complex.I) *
          Complex.exp (-(Complex.arg z * Complex.I))) := mul_assoc _ _ _
    _ = ((‖z‖ : ℝ) : ℂ) *
          Complex.exp (Complex.arg z * Complex.I + -(Complex.arg z * Complex.I)) := by
          rw [← Complex.exp_add]
    _ = ((‖z‖ : ℝ) : ℂ) := by simp

lemma re_coeff_mul_phaseVec_le_norm (z : ℂ) (φ : ℝ) :
    (z * Complex.exp (Complex.I * (φ : ℂ))).re ≤ ‖z‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  have h1 : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I φ
  rw [h1, mul_one]

/-- Optimality of `phaseUpdate` for the trigonometric linear maximization `(29)`–`(30)`. -/
theorem risLinear_le_phaseUpdate {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θ : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) :
    risLinearSurrogate hσ ha wk wko θk hr θ ≤
      risLinearSurrogate hσ ha wk wko θk hr (phaseUpdate hσ ha wk wko θk hr) := by
  unfold risLinearSurrogate
  have hsum :
      (∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n * phaseVec θ n).re ≤
        (∑ n : Fin N, risLinearCoeff hσ ha wk wko θk hr n *
          phaseVec (phaseUpdate hσ ha wk wko θk hr) n).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hopt : (risLinearCoeff hσ ha wk wko θk hr n *
        phaseVec (phaseUpdate hσ ha wk wko θk hr) n).re =
        ‖risLinearCoeff hσ ha wk wko θk hr n‖ := by
      rw [phaseVec_apply]
      unfold phaseUpdate
      rw [exp_phaseUpdate_mul_coeff, Complex.ofReal_re]
    rw [hopt, phaseVec_apply]
    exact re_coeff_mul_phaseVec_le_norm _ _
  linarith

/-- Strict improvement of `phaseUpdate` over $\boldsymbol{\theta}^{(\kappa)}$ whenever
$\sum_n \Re(z_n^{(\kappa)} e^{\jmath \theta_n^{(\kappa)}}) < \sum_n |z_n^{(\kappa)}|$ (in
particular whenever $e^{\jmath \boldsymbol{\theta}^{(\kappa+1)}} \neq
e^{\jmath \boldsymbol{\theta}^{(\kappa)}}$ and all $z_n^{(\kappa)} \neq 0$). -/
theorem risLinear_lt_phaseUpdate_of_ne {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hne : ∃ n₀ : Fin N,
      risLinearCoeff hσ ha wk wko θk hr n₀ ≠ 0 ∧
        phaseVec (phaseUpdate hσ ha wk wko θk hr) n₀ ≠ phaseVec θk n₀) :
    risLinearSurrogate hσ ha wk wko θk hr θk <
      risLinearSurrogate hσ ha wk wko θk hr (phaseUpdate hσ ha wk wko θk hr) := by
  obtain ⟨n₀, hz0, hphase⟩ := hne
  have hle : ∀ n : Fin N,
      (risLinearCoeff hσ ha wk wko θk hr n * phaseVec θk n).re ≤
        (risLinearCoeff hσ ha wk wko θk hr n *
          phaseVec (phaseUpdate hσ ha wk wko θk hr) n).re := by
    intro n
    rw [phaseVec_apply]
    have hopt : (risLinearCoeff hσ ha wk wko θk hr n *
        phaseVec (phaseUpdate hσ ha wk wko θk hr) n).re =
        ‖risLinearCoeff hσ ha wk wko θk hr n‖ := by
      rw [phaseVec_apply]
      unfold phaseUpdate
      rw [exp_phaseUpdate_mul_coeff, Complex.ofReal_re]
    rw [hopt]
    exact re_coeff_mul_phaseVec_le_norm _ _
  have hlt :
      (risLinearCoeff hσ ha wk wko θk hr n₀ * phaseVec θk n₀).re <
        (risLinearCoeff hσ ha wk wko θk hr n₀ *
          phaseVec (phaseUpdate hσ ha wk wko θk hr) n₀).re := by
    set z := risLinearCoeff hσ ha wk wko θk hr n₀
    set u := phaseVec θk n₀
    set w := phaseVec (phaseUpdate hσ ha wk wko θk hr) n₀
    have hzw_eq : z * w = ((‖z‖ : ℝ) : ℂ) := by
      change z * phaseVec (phaseUpdate hσ ha wk wko θk hr) n₀ = ((‖z‖ : ℝ) : ℂ)
      rw [phaseVec_apply]
      unfold phaseUpdate
      exact exp_phaseUpdate_mul_coeff z
    have hopt : (z * w).re = ‖z‖ := by rw [hzw_eq, Complex.ofReal_re]
    have hnorm_u : ‖u‖ = 1 := norm_phaseVec_entry θk n₀
    rw [hopt]
    refine lt_of_le_of_ne (re_coeff_mul_phaseVec_le_norm z (θk n₀)) ?_
    intro heq
    have him0 : (z * u).im = 0 := by
      have hnsq : ‖z * u‖ ^ 2 = (z * u).re ^ 2 + (z * u).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hnu : ‖z * u‖ = ‖z‖ := by rw [norm_mul, hnorm_u, mul_one]
      rw [hnu, heq] at hnsq
      nlinarith [sq_nonneg (z * u).im]
    have hzu_eq : z * u = ((‖z‖ : ℝ) : ℂ) := by
      apply Complex.ext
      · exact heq
      · simp [him0]
    have hmul_eq : z * w = z * u := hzw_eq.trans hzu_eq.symm
    exact hphase (mul_left_cancel₀ hz0 hmul_eq)
  unfold risLinearSurrogate
  simp only [Complex.re_sum]
  have hsum_lt :
      ∑ n : Fin N, (risLinearCoeff hσ ha wk wko θk hr n * phaseVec θk n).re <
        ∑ n : Fin N, (risLinearCoeff hσ ha wk wko θk hr n *
          phaseVec (phaseUpdate hσ ha wk wko θk hr) n).re :=
    Finset.sum_lt_sum (fun n _ ↦ hle n) ⟨n₀, Finset.mem_univ n₀, hlt⟩
  linarith

/-- Phase-shift iteration monotonicity `(22)`:
$\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa+1)}) \ge
\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa)})$. -/
theorem phase_step_nondecreasing {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hv : ∀ k : Fin K, 0 < dispersion sys wko θk k) :
    weightedSumFblRate sys wk θk wko θk ≤
      weightedSumFblRate sys wk θk wko (phaseUpdate hσ ha wk wko θk hr) := by
  have h1 := weightedSumFblRate_eq_risQuad_self hσ wk wko θk hv
  have h2 := risQuad_eq_risLinear_self hσ ha wk wko θk hr
  have h3 := risLinear_le_phaseUpdate hσ ha wk wko θk θk hr
  have h4 := risQuad_ge_risLinear hσ ha wk wko θk (phaseUpdate hσ ha wk wko θk hr) hr
  have h5 := weightedSumFblRate_ge_risQuad hσ ha wk wko θk
    (phaseUpdate hσ ha wk wko θk hr) hr hv
  linarith

/-- Strict phase-shift ascent `(22)`:
$\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa+1)}) >
\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa)})$. -/
theorem phase_step_strict_ascent {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hv : ∀ k : Fin K, 0 < dispersion sys wko θk k)
    (hne : ∃ n₀ : Fin N,
      risLinearCoeff hσ ha wk wko θk hr n₀ ≠ 0 ∧
        phaseVec (phaseUpdate hσ ha wk wko θk hr) n₀ ≠ phaseVec θk n₀) :
    weightedSumFblRate sys wk θk wko θk <
      weightedSumFblRate sys wk θk wko (phaseUpdate hσ ha wk wko θk hr) := by
  have h1 := weightedSumFblRate_eq_risQuad_self hσ wk wko θk hv
  have h2 := risQuad_eq_risLinear_self hσ ha wk wko θk hr
  have h3 := risLinear_lt_phaseUpdate_of_ne hσ ha wk wko θk hr hne
  have h4 := risQuad_ge_risLinear hσ ha wk wko θk (phaseUpdate hσ ha wk wko θk hr) hr
  have h5 := weightedSumFblRate_ge_risQuad hσ ha wk wko θk
    (phaseUpdate hσ ha wk wko θk hr) hr hv
  linarith

end PhaseUpdateOptimality

section AlgorithmAndGmAscent

/-- Combined single iteration step of Algorithm 1: given $(\mathbf{w}^{(\kappa)},
\boldsymbol{\theta}^{(\kappa)})$ and beamforming regularization parameter $\mu \ge 0$, first
update $\mathbf{w}^{(\kappa+1)}$ via `(20)`, then update
$\boldsymbol{\theta}^{(\kappa+1)}$ via `(30)`. -/
noncomputable def algStep {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (μ : ℝ) :
    (Fin K → EuclideanSpace ℂ (Fin M)) × (Fin N → ℝ) :=
  let wko := bfUpdate sys wk θk μ
  (wko, phaseUpdate hσ ha wk wko θk hr)

lemma algStep_fst {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (μ : ℝ) :
    (algStep hσ ha wk θk hr μ).1 = bfUpdate sys wk θk μ := by
  unfold algStep; rfl

lemma algStep_snd {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k) (μ : ℝ) :
    (algStep hσ ha wk θk hr μ).2 = phaseUpdate hσ ha wk (bfUpdate sys wk θk μ) θk hr := by
  unfold algStep; rfl

/-- Relative-change stopping predicate $|\hat{f}(\mathbf{w}^{(\kappa+1)},
\boldsymbol{\theta}^{(\kappa+1)}) - \hat{f}(\mathbf{w}^{(\kappa)},
\boldsymbol{\theta}^{(\kappa)})| / \hat{f}(\mathbf{w}^{(\kappa)},
\boldsymbol{\theta}^{(\kappa)}) \le \nu_t$ from Algorithm 1 (`\label{alg1}`, line 2). -/
noncomputable def algStopCondition {K M N : ℕ} (sys : RisSystem K M N)
    (wk wko : Fin K → EuclideanSpace ℂ (Fin M)) (θk θko : Fin N → ℝ) (νt : ℝ) : Prop :=
  |gmRate sys wko θko - gmRate sys wk θk| / gmRate sys wk θk ≤ νt

/-- Beamforming update `(20)` preserves transmit sum-power feasibility
$\sum_{k=1}^K \|\mathbf{w}_k^{(\kappa+1)}\|^2 \le P$ whenever $\mu = 0$ achieves power
$\le P$ or bisection achieves equality $= P$. -/
theorem bfUpdate_isBeamformerFeasible {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N} (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ) (μ : ℝ)
    (hpow : ∑ k : Fin K, ‖bfUpdate sys wk θk μ k‖ ^ 2 ≤ sys.P) :
    IsBeamformerFeasible sys (bfUpdate sys wk θk μ) := by
  rw [isBeamformerFeasible_iff]
  exact hpow

/-- Full alternating iteration monotonicity for the adaptive weighted sum $\hat{f}^{(\kappa)}$
combining `(10)` and `(22)`:
$\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa+1)}, \boldsymbol{\theta}^{(\kappa+1)}) \ge
\hat{f}^{(\kappa)}(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)})$. -/
theorem algStep_weightedSum_nondecreasing {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hvk : ∀ k : Fin K, 0 < dispersion sys wk θk k)
    (hfeas_wk : IsBeamformerFeasible sys wk)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (hcomp : μ = 0 ∨ ∑ k : Fin K, ‖bfUpdate sys wk θk μ k‖ ^ 2 = sys.P)
    (hvko : ∀ k : Fin K, 0 < dispersion sys (bfUpdate sys wk θk μ) θk k) :
    weightedSumFblRate sys wk θk wk θk ≤
      weightedSumFblRate sys wk θk (algStep hσ ha wk θk hr μ).1
        (algStep hσ ha wk θk hr μ).2 := by
  have h1 := beamforming_step_nondecreasing hσ ha wk θk hr hvk hfeas_wk hμ_nonneg hpos hcomp
  have h2 := phase_step_nondecreasing hσ ha wk (bfUpdate sys wk θk μ) θk hr hvko
  rw [algStep_fst, algStep_snd]
  exact h1.trans h2

/-- Full alternating strict ascent for $\hat{f}^{(\kappa)}$ when either the beamforming
update moves strictly ($\mathbf{w}^{(\kappa+1)} \neq \mathbf{w}^{(\kappa)}$) or the
phase-shift update moves strictly on an active coordinate. -/
theorem algStep_weightedSum_strict_ascent {K M N : ℕ} [NeZero K] [NeZero N]
    {sys : RisSystem K M N} (hσ : 0 < sys.σ) (ha : 0 ≤ sys.a)
    (wk : Fin K → EuclideanSpace ℂ (Fin M)) (θk : Fin N → ℝ)
    (hr : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hvk : ∀ k : Fin K, 0 < dispersion sys wk θk k)
    (hfeas_wk : IsBeamformerFeasible sys wk)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ)
    (hpos : (bfMatrixPsi sys wk θk + (μ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef)
    (hcomp : μ = 0 ∨ ∑ k : Fin K, ‖bfUpdate sys wk θk μ k‖ ^ 2 = sys.P)
    (hvko : ∀ k : Fin K, 0 < dispersion sys (bfUpdate sys wk θk μ) θk k)
    (hmove : bfUpdate sys wk θk μ ≠ wk ∨
      ∃ n₀ : Fin N,
        risLinearCoeff hσ ha wk (bfUpdate sys wk θk μ) θk hr n₀ ≠ 0 ∧
          phaseVec (phaseUpdate hσ ha wk (bfUpdate sys wk θk μ) θk hr) n₀ ≠ phaseVec θk n₀) :
    weightedSumFblRate sys wk θk wk θk <
      weightedSumFblRate sys wk θk (algStep hσ ha wk θk hr μ).1
        (algStep hσ ha wk θk hr μ).2 := by
  rw [algStep_fst, algStep_snd]
  rcases hmove with hw_ne | hθ_ne
  · have h1 := beamforming_step_strict_ascent hσ ha wk θk hr hvk hfeas_wk hμ_nonneg hpos hcomp
      hw_ne
    have h2 := phase_step_nondecreasing hσ ha wk (bfUpdate sys wk θk μ) θk hr hvko
    exact lt_of_lt_of_le h1 h2
  · have h1 := beamforming_step_nondecreasing hσ ha wk θk hr hvk hfeas_wk hμ_nonneg hpos hcomp
    have h2 := phase_step_strict_ascent hσ ha wk (bfUpdate sys wk θk μ) θk hr hvko hθ_ne
    exact lt_of_le_of_lt h1 h2

/-- Harmonic-ratio criterion for GM-rate monotonicity: if $\hat{r}_k(\mathbf{w}',
\boldsymbol{\theta}') > 0$ for all $k$ and $\sum_{k=1}^K \hat{r}_k(\mathbf{w}^{(\kappa)},
\boldsymbol{\theta}^{(\kappa)}) / \hat{r}_k(\mathbf{w}', \boldsymbol{\theta}') \le K$,
then $\hat{f}(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)}) \le \hat{f}(\mathbf{w}',
\boldsymbol{\theta}')$. -/
theorem gmRate_ge_of_harmSum_le {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N}
    {wk w' : Fin K → EuclideanSpace ℂ (Fin M)} {θk θ' : Fin N → ℝ}
    (hrk : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hr' : ∀ k : Fin K, 0 < fblRate sys w' θ' k)
    (hharm : ∑ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k ≤ (K : ℝ)) :
    gmRate sys wk θk ≤ gmRate sys w' θ' := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hw_pos : (0 : ℝ) < ∑ _ ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by
    simp [Nat.pos_of_ne_zero (NeZero.ne K)]
  have hratio_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      0 ≤ fblRate sys wk θk k / fblRate sys w' θ' k := fun k _ ↦
    le_of_lt (div_pos (hrk k) (hr' k))
  have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin K ↦ (1 : ℝ))
    (fun k ↦ fblRate sys wk θk k / fblRate sys w' θ' k) (fun _ _ ↦ zero_le_one) hw_pos
    hratio_nonneg
  have hcard : ∑ _ ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) = (K : ℝ) := by simp
  rw [hcard] at hamgm
  have harith_le : (∑ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k) / (K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    exact hharm
  have hprod_le :
      (∏ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k) ^ ((1 : ℝ) / (K : ℝ)) ≤ 1 := by
    have h1 :
        (∏ k : Fin K, (fblRate sys wk θk k / fblRate sys w' θ' k) ^ (1 : ℝ)) ^
          (K : ℝ)⁻¹ ≤
        (∑ k : Fin K, 1 * (fblRate sys wk θk k / fblRate sys w' θ' k)) / (K : ℝ) := hamgm
    simp only [Real.rpow_one, one_mul, ← one_div] at h1
    exact h1.trans harith_le
  have hprod_div :
      (∏ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k) =
        (∏ k : Fin K, fblRate sys wk θk k) / (∏ k : Fin K, fblRate sys w' θ' k) :=
    Finset.prod_div_distrib (f := fun k ↦ fblRate sys wk θk k) (g := fun k ↦ fblRate sys w' θ' k)
  have hp_k : 0 < ∏ k : Fin K, fblRate sys wk θk k :=
    Finset.prod_pos fun k _ ↦ hrk k
  have hp' : 0 < ∏ k : Fin K, fblRate sys w' θ' k :=
    Finset.prod_pos fun k _ ↦ hr' k
  rw [hprod_div, Real.div_rpow (le_of_lt hp_k) (le_of_lt hp')] at hprod_le
  have hden_pos : 0 < (∏ k : Fin K, fblRate sys w' θ' k) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.rpow_pos_of_pos hp' _
  rw [div_le_one hden_pos] at hprod_le
  rw [gmRate_def, gmRate_def]
  exact hprod_le

/-- Strict geometric-mean rate ascent under strict harmonic-ratio bound
$\sum_{k=1}^K \hat{r}_k(\mathbf{w}^{(\kappa)}, \boldsymbol{\theta}^{(\kappa)}) /
\hat{r}_k(\mathbf{w}', \boldsymbol{\theta}') < K$, e.g. when every user's rate improves or a
strict local ascent step aligns with the log-concave GM gradient. -/
theorem gmRate_lt_of_harmSum_lt {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N}
    {wk w' : Fin K → EuclideanSpace ℂ (Fin M)} {θk θ' : Fin N → ℝ}
    (hrk : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hr' : ∀ k : Fin K, 0 < fblRate sys w' θ' k)
    (hharm : ∑ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k < (K : ℝ)) :
    gmRate sys wk θk < gmRate sys w' θ' := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hw_pos : (0 : ℝ) < ∑ _ ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by
    simp [Nat.pos_of_ne_zero (NeZero.ne K)]
  have hratio_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      0 ≤ fblRate sys wk θk k / fblRate sys w' θ' k := fun k _ ↦
    le_of_lt (div_pos (hrk k) (hr' k))
  have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin K ↦ (1 : ℝ))
    (fun k ↦ fblRate sys wk θk k / fblRate sys w' θ' k) (fun _ _ ↦ zero_le_one) hw_pos
    hratio_nonneg
  have hcard : ∑ _ ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) = (K : ℝ) := by simp
  rw [hcard] at hamgm
  have harith_lt : (∑ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k) / (K : ℝ) < 1 := by
    rw [div_lt_one hKpos]
    exact hharm
  have hprod_lt :
      (∏ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k) ^ ((1 : ℝ) / (K : ℝ)) < 1 := by
    have h1 :
        (∏ k : Fin K, (fblRate sys wk θk k / fblRate sys w' θ' k) ^ (1 : ℝ)) ^
          (K : ℝ)⁻¹ ≤
        (∑ k : Fin K, 1 * (fblRate sys wk θk k / fblRate sys w' θ' k)) / (K : ℝ) := hamgm
    simp only [Real.rpow_one, one_mul, ← one_div] at h1
    exact lt_of_le_of_lt h1 harith_lt
  have hprod_div :
      (∏ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k) =
        (∏ k : Fin K, fblRate sys wk θk k) / (∏ k : Fin K, fblRate sys w' θ' k) :=
    Finset.prod_div_distrib (f := fun k ↦ fblRate sys wk θk k) (g := fun k ↦ fblRate sys w' θ' k)
  have hp_k : 0 < ∏ k : Fin K, fblRate sys wk θk k :=
    Finset.prod_pos fun k _ ↦ hrk k
  have hp' : 0 < ∏ k : Fin K, fblRate sys w' θ' k :=
    Finset.prod_pos fun k _ ↦ hr' k
  rw [hprod_div, Real.div_rpow (le_of_lt hp_k) (le_of_lt hp')] at hprod_lt
  have hden_pos : 0 < (∏ k : Fin K, fblRate sys w' θ' k) ^ ((1 : ℝ) / (K : ℝ)) :=
    Real.rpow_pos_of_pos hp' _
  rw [div_lt_one hden_pos] at hprod_lt
  rw [gmRate_def, gmRate_def]
  exact hprod_lt

/-- Componentwise improvement preserves strict GM-rate ascent whenever every user achieves at least
as much rate and at least one user strictly improves. -/
theorem gmRate_lt_of_forall_le_exists_lt {K M N : ℕ} [NeZero K]
    {sys : RisSystem K M N}
    {wk w' : Fin K → EuclideanSpace ℂ (Fin M)} {θk θ' : Fin N → ℝ}
    (hrk : ∀ k : Fin K, 0 < fblRate sys wk θk k)
    (hle : ∀ k : Fin K, fblRate sys wk θk k ≤ fblRate sys w' θ' k)
    (hlt : ∃ k₀ : Fin K, fblRate sys wk θk k₀ < fblRate sys w' θ' k₀) :
    gmRate sys wk θk < gmRate sys w' θ' := by
  have hr' : ∀ k : Fin K, 0 < fblRate sys w' θ' k := fun k ↦ lt_of_lt_of_le (hrk k) (hle k)
  obtain ⟨k₀, hk₀⟩ := hlt
  have hterm_le : ∀ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k ≤ 1 := fun k ↦
    (div_le_one (hr' k)).mpr (hle k)
  have hterm_lt : fblRate sys wk θk k₀ / fblRate sys w' θ' k₀ < 1 :=
    (div_lt_one (hr' k₀)).mpr hk₀
  have hsum : ∑ k : Fin K, fblRate sys wk θk k / fblRate sys w' θ' k <
      ∑ _ : Fin K, (1 : ℝ) :=
    Finset.sum_lt_sum (fun k _ ↦ hterm_le k) ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum
  exact gmRate_lt_of_harmSum_lt hrk hr' hsum

end AlgorithmAndGmAscent

end Papers.arxiv_2207_11444

end
