module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Kariminezhad, Soheil Gherekhloo,
Aydin Sezgin, "Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization", arXiv:2205.08263 (v1), https://arxiv.org/abs/2205.08263.
Original paper copyright (c) 2022 Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2205_08263.Asymptotics
public import Papers.arxiv_2205_08263.Optimization
import Mathlib.Tactic.FinCases

/-!
# Contact-less Material Probing: Sensor Amplification, Material Characterization, and Benchmark

Formalization of Section VI Problem (43) (`\eqref{A5}`), Lemma 4, and
Appendix D (`\label{App_4}`, Eqs. (44)–(45), (55)–(59)), Section VII (`\label{Sec:MaterialChar}`,
Algorithm 3 `\label{alg:MaterialCharacterization}`), and Section VIII (`\label{Sec:NumRes}`,
Eq. (46)) of Ali Kariminezhad, Soheil Gherekhloo, and Aydin Sezgin, *Contact-less Material Probing
with Distributed Sensors: Joint Sensing and Communication Optimization* (`arXiv:2205.08263v1`) in
`namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Problem (43) (`\eqref{A5}`), Lemma 4, and Appendix D**:
  `mrcSlotGain`, `asymptoticMrcSnr`, `asymptoticMrcSnrFactor`, `asymptoticMrcSnr_eq_mul_factor`,
  `isMaxOn_asymptoticMrcSnr_of_isMaxOn_factor`, `asymptoticMrcSnr_eq_mrcPower_ratio`,
  `asymptoticMrcSnr_eq_objectSnr`, `logSnrPartialDeriv1` (Eq. (44)), `logSnrPartialDeriv2`
  (Eq. (45)), `logSnrDerivNumerator` (Eq. (55)), `appendixDZeta` (Eq. (56)),
  `hasDerivAt_log_asymptoticMrcSnr`, `hasDerivAt_appendixDZeta_of_ne`,
  `hasDerivAt_appendixDZeta_self`, `appendixDZeta_self_deriv_eq_zero_of_fin_one`,
  `appendixDZeta_self_deriv_neg`, `appendixDStationaryProfile` (Eq. (58)),
  `appendixDZeta_eq_complete_square`, `appendixDZeta_stationaryProfile_eq`,
  `appendixDZeta_stationaryProfile_neg`, `exists_heterogeneous_mrcSnr_gt_at_alphaMax`,
  `asymptoticMrcSnr_le_const_alphaMax_of_uniform_f_norm`, `asymptoticMrcSnr_fin_one_le_alphaMax`,
  `asymptoticMrcSnr_smul_strictMonoOn`, `logSnrPartialDeriv1_pos_of_appendixDZeta_nonneg`,
  `logSnrPartialDeriv1_pos_of_two_mul_alpha_norm_sq_le_one`,
  `asymptoticMrcSnr_linearIncidentPower_eq_sum_linear`,
  `asymptoticMrcSnr_paperIncidentPower_eq_sum_linear`.
- **Material Characterization (Section VII, Algorithm 3 `\label{alg:MaterialCharacterization}`)**:
  `postProcessedSecondMoment`, `postProcessedSecondMoment_eq_re_rxTotalCov`,
  `estimateSecondMoment`, `estimateSecondMoment_postProcessedSecondMoment`,
  `estimateSecondMoment_of_isZeroForcingCombiner`, `abs_estimateSecondMoment_sub_le`.
- **Numerical Benchmark and Joint Non-Vacuity (Section VIII, Eq. (46))**:
  `numResAzimuth`, `numResElevation`, `numResNearClutterDist`, `numResFarClutterDist`,
  `numResNearPathLoss`, `numResFarPathLoss`, `numResNearSteeringVec`, `numResFarSteeringVec`,
  `numResAlphaMax`, `numResNoiseVar`, `numRes_benchmark_verification`,
  `intended_domain_joint_nonvacuity`.

## Source correspondence

- Section VI Problem (43) (`\eqref{A5}`), Lemma 4, Appendix D (`\label{App_4}`,
  Eqs. (44)–(45), (55)–(59)), LP reduction (line 493): `mrcSlotGain`, `asymptoticMrcSnr`,
  `asymptoticMrcSnrFactor`, `isMaxOn_asymptoticMrcSnr_of_isMaxOn_factor`, `logSnrPartialDeriv1`,
  `logSnrPartialDeriv2`, `logSnrDerivNumerator`, `appendixDZeta`, `hasDerivAt_log_asymptoticMrcSnr`,
  `hasDerivAt_appendixDZeta_of_ne`, `hasDerivAt_appendixDZeta_self`, `appendixDStationaryProfile`,
  `appendixDZeta_stationaryProfile_eq`, `exists_heterogeneous_mrcSnr_gt_at_alphaMax`,
  `asymptoticMrcSnr_le_const_alphaMax_of_uniform_f_norm`, `asymptoticMrcSnr_smul_strictMonoOn`,
  `asymptoticMrcSnr_linearIncidentPower_eq_sum_linear`,
  `asymptoticMrcSnr_paperIncidentPower_eq_sum_linear`.
- Section VII, Algorithm 3:
  `postProcessedSecondMoment`, `postProcessedSecondMoment_eq_re_rxTotalCov`, `estimateSecondMoment`,
  `estimateSecondMoment_postProcessedSecondMoment`, `estimateSecondMoment_of_isZeroForcingCombiner`,
  `abs_estimateSecondMoment_sub_le`.
- Section VIII, Eq. (46): `numResAzimuth`, `numResElevation`,
  `numResNearClutterDist`, `numResFarClutterDist`, `numResNearPathLoss`, `numResFarPathLoss`,
  `numResNearSteeringVec`, `numResFarSteeringVec`, `numResAlphaMax`, `numResNoiseVar`,
  `numRes_benchmark_verification`, `intended_domain_joint_nonvacuity`.

## Formalization notes

In Section VI (Lemma 4) and Appendix D (`\label{App_4}`, lines 578–594), the
paper claims $\mathrm{SNR}_j(\boldsymbol{\alpha})$ in Problem (43) (`\eqref{A5}`) is coordinatewise
strictly increasing in every $\alpha_k > 0$ and maximized at $\alpha_k = \alpha_{\max}$ for all $k$.
Appendix D contains two algebraic errors:
1. Line 593 claims $\frac{\partial \zeta_k(\boldsymbol{\alpha})}{\partial \alpha_k} = 0$, whereas
   the exact partial derivative is $-b_{j k} \|\mathbf{f}_k\|_2^2 \sum_{l \neq k} \alpha_l b_{j l}$
   (`hasDerivAt_appendixDZeta_self`), which vanishes for $K = 1$
   (`appendixDZeta_self_deriv_eq_zero_of_fin_one`) but is strictly negative for $K \ge 2$ with
   positive gains/amplifications and $\mathbf{f}_k \neq 0$ (`appendixDZeta_self_deriv_neg`).
2. Line 594 evaluates Eq. (56) at the stationary point Eq. (58) as $0$, whereas the exact minimum is
   $-\frac{1}{4} b_{j k} \alpha_k^2 \|\mathbf{f}_k\|_2^4 \sum_{l \neq k} b_{j l} /
   \|\mathbf{f}_l\|_2^2 < 0$ (`appendixDZeta_stationaryProfile_eq`,
   `appendixDZeta_stationaryProfile_neg`).

Under heterogeneous $\|\mathbf{f}_k\|_2$, `exists_heterogeneous_mrcSnr_gt_at_alphaMax` exhibits a
$K = 2, R = 1$ witness ($g_j = ![1, 2]$, $\|\mathbf{f}_0\|_2 = 2, \|\mathbf{f}_1\|_2 = 1$,
$\alpha_{\max} = 2$, $\sigma^2 = 1/2$, $\delta_j = Q_j = 1$) where at $\boldsymbol{\alpha}_{\max} =
![2, 2]$ the numerator Eq. (55) is $-320 < 0$ and Eq. (44) is $-5/24 < 0$, while
$\boldsymbol{\alpha} = ![1, 2]$ achieves strictly larger `objectSnr` ($72/11 > 16/3$). Repaired
optimality holds for uniform active-slot $\|\mathbf{f}_k\|_2$
(`asymptoticMrcSnr_le_const_alphaMax_of_uniform_f_norm`), $K = 1$, positive rays
(`asymptoticMrcSnr_smul_strictMonoOn`), and $2 \alpha_k \|\mathbf{f}_k\|_2^2 \le 1$, while the LP
reduction in $\mathbf{p}$ (line 493) remains unconditionally valid for any maximizer
$\boldsymbol{\alpha}^\star$ (`isMaxOn_asymptoticMrcSnr_of_isMaxOn_factor`,
`asymptoticMrcSnr_linearIncidentPower_eq_sum_linear`).
-/

public section

namespace Papers.arxiv_2205_08263

open Matrix Filter Function
open scoped ComplexOrder Topology InnerProductSpace

/-! ### Section VI & Appendix D: Problem (43) and Sensor Amplification Analysis (Lemma 4) -/

/-- Effective per-slot channel gain $b_{j k} = |g_{j k}|^2 \|\mathbf{f}_k\|_2^2$ for object $j$ and
sensor $k$ (Appendix D, line 578 of `arXiv:2205.08263v1`). -/
noncomputable def mrcSlotGain {K R : ℕ}
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (k : Fin K) : ℝ :=
  ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2

/-- Definitional expansion of `mrcSlotGain`. -/
theorem mrcSlotGain_def {K R : ℕ}
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (k : Fin K) :
    mrcSlotGain g_j f k = ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2 := by rfl

/-- Nonnegativity of `mrcSlotGain`. -/
theorem mrcSlotGain_nonneg {K R : ℕ}
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (k : Fin K) :
    0 ≤ mrcSlotGain g_j f k := by
  rw [mrcSlotGain_def]; positivity

/-- Strict positivity of `mrcSlotGain` when $g_{j k} \neq 0$ and $\mathbf{f}_k \neq 0$. -/
theorem mrcSlotGain_pos {K R : ℕ}
    {g_j : Fin K → ℂ} {f : Fin K → EuclideanSpace ℂ (Fin R)} {k : Fin K}
    (hg : g_j k ≠ 0) (hf : f k ≠ 0) : 0 < mrcSlotGain g_j f k := by
  rw [mrcSlotGain_def]
  have : 0 < ‖g_j k‖ := norm_pos_iff.mpr hg
  have : 0 < ‖f k‖ := norm_pos_iff.mpr hf
  positivity

/-- Per-object MRC signal-to-noise ratio
$\mathrm{SNR}_j(\boldsymbol{\alpha}) = \frac{\Sigma_{j_{\mathrm{des}}}}
{\Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}} =
\frac{\delta_j Q_j (\sum_{k=1}^K \alpha_k b_{j k})^2}
{\sigma^2 (\sum_{k=1}^K \alpha_k^2 b_{j k} \|\mathbf{f}_k\|_2^2 + \sum_{k=1}^K \alpha_k b_{j k})}$
optimized in Problem (43) (`\eqref{A5}`) and analyzed in Appendix D under the
equal noise variance assumption $\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2 = \sigma^2$ (Section V-A
line 319 and Appendix D line 578 of `arXiv:2205.08263v1`). -/
noncomputable def asymptoticMrcSnr {K R : ℕ}
    (δ_j Q_j σ_sq : ℝ) (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) : ℝ :=
  δ_j * Q_j * (∑ k : Fin K, α k * b_j k) ^ 2 /
    (σ_sq * (∑ k : Fin K, α k ^ 2 * b_j k * ‖f k‖ ^ 2 + ∑ k : Fin K, α k * b_j k))

/-- Definitional expansion of `asymptoticMrcSnr`. -/
theorem asymptoticMrcSnr_def {K R : ℕ}
    (δ_j Q_j σ_sq : ℝ) (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) :
    asymptoticMrcSnr δ_j Q_j σ_sq b_j f α =
      δ_j * Q_j * (∑ k : Fin K, α k * b_j k) ^ 2 /
        (σ_sq * (∑ k : Fin K, α k ^ 2 * b_j k * ‖f k‖ ^ 2 + ∑ k : Fin K, α k * b_j k)) := by rfl

/-- Transmit-power-independent amplification gain factor
$\frac{(\sum_{k=1}^K \alpha_k b_{j k})^2}
{\sigma^2 (\sum_{k=1}^K \alpha_k^2 b_{j k} \|\mathbf{f}_k\|_2^2 + \sum_{k=1}^K \alpha_k b_{j k})}$
factoring out of `asymptoticMrcSnr` in Problem (43) (`\eqref{A5}`, Section VI line 493 of
`arXiv:2205.08263v1`). -/
noncomputable def asymptoticMrcSnrFactor {K R : ℕ}
    (σ_sq : ℝ) (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, α k * b_j k) ^ 2 /
    (σ_sq * (∑ k : Fin K, α k ^ 2 * b_j k * ‖f k‖ ^ 2 + ∑ k : Fin K, α k * b_j k))

/-- Definitional expansion of `asymptoticMrcSnrFactor`. -/
theorem asymptoticMrcSnrFactor_def {K R : ℕ}
    (σ_sq : ℝ) (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) :
    asymptoticMrcSnrFactor σ_sq b_j f α =
      (∑ k : Fin K, α k * b_j k) ^ 2 /
        (σ_sq * (∑ k : Fin K, α k ^ 2 * b_j k * ‖f k‖ ^ 2 + ∑ k : Fin K, α k * b_j k)) := by rfl

/-- Multiplicative separation of `asymptoticMrcSnr` into the incident power–moment product
$\delta_j Q_j$ and the amplification-only factor `asymptoticMrcSnrFactor`. -/
theorem asymptoticMrcSnr_eq_mul_factor {K R : ℕ}
    (δ_j Q_j σ_sq : ℝ) (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) :
    asymptoticMrcSnr δ_j Q_j σ_sq b_j f α =
      δ_j * Q_j * asymptoticMrcSnrFactor σ_sq b_j f α := by
  rw [asymptoticMrcSnr_def, asymptoticMrcSnrFactor_def, mul_div_assoc]

/-- **Decoupling of Problem (43) from Transmit Power $\mathbf{p}$** (Section VI, line 493 of
`arXiv:2205.08263v1`): any sensor amplification profile $\boldsymbol{\alpha}^\star$ maximizing
`asymptoticMrcSnrFactor σ_sq b_j f` over a constraint set $S$ simultaneously maximizes
`asymptoticMrcSnr δ_j Q_j σ_sq b_j f` over $S$ for all $\delta_j \ge 0$ and $Q_j \ge 0$,
independently of the transmit power allocation $\mathbf{p}$. -/
theorem isMaxOn_asymptoticMrcSnr_of_isMaxOn_factor {K R : ℕ}
    {σ_sq : ℝ} {b_j : Fin K → ℝ} {f : Fin K → EuclideanSpace ℂ (Fin R)}
    {S : Set (Fin K → ℝ)} {α_star : Fin K → ℝ}
    (hmax : IsMaxOn (asymptoticMrcSnrFactor σ_sq b_j f) S α_star)
    {δ_j Q_j : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j) :
    IsMaxOn (asymptoticMrcSnr δ_j Q_j σ_sq b_j f) S α_star := by
  intro α hα
  change asymptoticMrcSnr δ_j Q_j σ_sq b_j f α ≤ asymptoticMrcSnr δ_j Q_j σ_sq b_j f α_star
  rw [asymptoticMrcSnr_eq_mul_factor, asymptoticMrcSnr_eq_mul_factor]
  exact mul_le_mul_of_nonneg_left (hmax hα) (mul_nonneg hδ hQ)

/-- When $b_{j k} = |g_{j k}|^2 \|\mathbf{f}_k\|_2^2$ and $\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2
= \sigma^2$, `asymptoticMrcSnr` coincides with the Problem (43) (`\eqref{A5}`) objective ratio
$\frac{\Sigma_{j_{\mathrm{des}}}}{\Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}}$. -/
theorem asymptoticMrcSnr_eq_mrcPower_ratio {K R : ℕ}
    (δ_j Q_j σ_sq : ℝ) (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) :
    asymptoticMrcSnr δ_j Q_j σ_sq (mrcSlotGain g_j f) f α =
      mrcDesiredPower δ_j Q_j α g_j f /
        (mrcSensorNoisePower α (fun _ ↦ σ_sq) g_j f + mrcFcNoisePower σ_sq α g_j f) := by
  rw [asymptoticMrcSnr_def, mrcDesiredPower_def, mrcSensorNoisePower_def, mrcFcNoisePower_def]
  simp only [mrcSlotGain_def]
  congr 1
  · congr 2; refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Under $\alpha_k \ge 0$ and equal noise variances $\sigma_{n_k}^2 = \sigma_{\mathrm{fc}}^2 =
\sigma^2$, `asymptoticMrcSnr` coincides with `objectSnr` evaluated at `mrcCombiner`. -/
theorem asymptoticMrcSnr_eq_objectSnr {K R : ℕ}
    (δ_j Q_j σ_sq : ℝ) (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) :
    asymptoticMrcSnr δ_j Q_j σ_sq (mrcSlotGain g_j f) f α =
      objectSnr δ_j Q_j (vmaciChannelVec α g_j f) α (fun _ ↦ σ_sq) f σ_sq
        (mrcCombiner α g_j f) := by
  rw [asymptoticMrcSnr_eq_mrcPower_ratio, objectSnr_def,
    desiredSignalVar_mrcCombiner_eq _ _ hα, sensorNoiseVar_mrcCombiner_eq hα,
    fcNoiseVar_mrcCombiner_eq _ hα]

/-- First partial derivative expression
$\frac{\partial \ln(\mathrm{SNR}_j)}{\partial \alpha_k} =
\frac{2 b_{j k}}{\sum_{l=1}^K \alpha_l b_{j l}} -
\frac{2 \alpha_k b_{j k} \|\mathbf{f}_k\|_2^2 + b_{j k}}
{\sum_{l=1}^K \alpha_l^2 b_{j l} \|\mathbf{f}_l\|_2^2 + \sum_{l=1}^K \alpha_l b_{j l}}$
of Eq. (44) (`\eqref{Derive1}`) in `arXiv:2205.08263v1` (with the typographic subscript $b_{k j}$
written consistently as $b_{j k}$ as in Eq. (55)). -/
noncomputable def logSnrPartialDeriv1 {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) : ℝ :=
  2 * b_j k / (∑ l : Fin K, α l * b_j l) -
    (2 * α k * b_j k * ‖f k‖ ^ 2 + b_j k) /
      (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l)

/-- Definitional expansion of `logSnrPartialDeriv1`. -/
theorem logSnrPartialDeriv1_def {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    logSnrPartialDeriv1 b_j f α k =
      2 * b_j k / (∑ l : Fin K, α l * b_j l) -
        (2 * α k * b_j k * ‖f k‖ ^ 2 + b_j k) /
          (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l) := by rfl

/-- Combined common-denominator logarithmic partial derivative expression of Eq. (45)
(`\eqref{Derive2}`) in `arXiv:2205.08263v1`. -/
noncomputable def logSnrPartialDeriv2 {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) : ℝ :=
  (2 * b_j k * (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l) -
      (2 * α k * b_j k * ‖f k‖ ^ 2 + b_j k) * ∑ l : Fin K, α l * b_j l) /
    ((∑ l : Fin K, α l * b_j l) *
      (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l))

/-- Definitional expansion of `logSnrPartialDeriv2`. -/
theorem logSnrPartialDeriv2_def {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    logSnrPartialDeriv2 b_j f α k =
      (2 * b_j k * (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l) -
          (2 * α k * b_j k * ‖f k‖ ^ 2 + b_j k) * ∑ l : Fin K, α l * b_j l) /
        ((∑ l : Fin K, α l * b_j l) *
          (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l)) := by rfl

/-- Expanded numerator
$2 b_{j k} \sum_{l=1}^K \alpha_l^2 b_{j l} \|\mathbf{f}_l\|_2^2 +
(b_{j k} - 2 \alpha_k b_{j k} \|\mathbf{f}_k\|_2^2) \sum_{l=1}^K \alpha_l b_{j l}$
of Eq. (45), displayed in Eq. (55) (`\eqref{Prove0}`) in Appendix D of `arXiv:2205.08263v1`. -/
noncomputable def logSnrDerivNumerator {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) : ℝ :=
  2 * b_j k * (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2) +
    (b_j k - 2 * α k * b_j k * ‖f k‖ ^ 2) * ∑ l : Fin K, α l * b_j l

/-- Definitional expansion of `logSnrDerivNumerator`. -/
theorem logSnrDerivNumerator_def {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    logSnrDerivNumerator b_j f α k =
      2 * b_j k * (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2) +
        (b_j k - 2 * α k * b_j k * ‖f k‖ ^ 2) * ∑ l : Fin K, α l * b_j l := by rfl

/-- Auxiliary quadratic form
$\zeta_k(\boldsymbol{\alpha}) = b_{j k} \sum_{l=1}^K \alpha_l^2 b_{j l} \|\mathbf{f}_l\|_2^2 -
\alpha_k b_{j k} \|\mathbf{f}_k\|_2^2 \sum_{l=1}^K \alpha_l b_{j l}$
defined in Eq. (56) (`\eqref{Prove1}`) in Appendix D of `arXiv:2205.08263v1`. -/
noncomputable def appendixDZeta {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) : ℝ :=
  b_j k * (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2) -
    α k * b_j k * ‖f k‖ ^ 2 * ∑ l : Fin K, α l * b_j l

/-- Definitional expansion of `appendixDZeta`. -/
theorem appendixDZeta_def {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    appendixDZeta b_j f α k =
      b_j k * (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2) -
        α k * b_j k * ‖f k‖ ^ 2 * ∑ l : Fin K, α l * b_j l := by rfl

/-- Equivalence between Eq. (44) (`\eqref{Derive1}`) and Eq. (45) (`\eqref{Derive2}`) whenever both
denominators are nonzero. -/
theorem logSnrPartialDeriv1_eq_logSnrPartialDeriv2 {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K)
    (hS₁ : ∑ l : Fin K, α l * b_j l ≠ 0)
    (hS₂ : ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l ≠ 0) :
    logSnrPartialDeriv1 b_j f α k = logSnrPartialDeriv2 b_j f α k := by
  rw [logSnrPartialDeriv1_def, logSnrPartialDeriv2_def, div_sub_div _ _ hS₁ hS₂]; ring

/-- The numerator of Eq. (45) (`\eqref{Derive2}`) simplifies identically to `logSnrDerivNumerator`
(Eq. (55), `\eqref{Prove0}`). -/
theorem logSnrPartialDeriv2_eq_div_logSnrDerivNumerator {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    logSnrPartialDeriv2 b_j f α k =
      logSnrDerivNumerator b_j f α k /
        ((∑ l : Fin K, α l * b_j l) *
          (∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l)) := by
  rw [logSnrPartialDeriv2_def, logSnrDerivNumerator_def]; congr 1; ring

/-- Decomposition of Eq. (55) (`\eqref{Prove0}`) into $2 \zeta_k(\boldsymbol{\alpha}) +
b_{j k} \sum_{l=1}^K \alpha_l b_{j l}$ (Appendix D, lines 581–585). -/
theorem logSnrDerivNumerator_eq_two_mul_appendixDZeta_add {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    logSnrDerivNumerator b_j f α k =
      2 * appendixDZeta b_j f α k + b_j k * ∑ l : Fin K, α l * b_j l := by
  rw [logSnrDerivNumerator_def, appendixDZeta_def]; ring

/-- Strict lower bound `2 * appendixDZeta b_j f α k < logSnrDerivNumerator b_j f α k` whenever
$b_{j k} > 0$ and $\sum_{l=1}^K \alpha_l b_{j l} > 0$ (Appendix D, line 583). -/
theorem two_mul_appendixDZeta_lt_logSnrDerivNumerator {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K)
    (hb : 0 < b_j k) (hsum : 0 < ∑ l : Fin K, α l * b_j l) :
    2 * appendixDZeta b_j f α k < logSnrDerivNumerator b_j f α k := by
  rw [logSnrDerivNumerator_eq_two_mul_appendixDZeta_add]; linarith [mul_pos hb hsum]

private theorem hasDerivAt_sum_update_linear {K : ℕ}
    (b_j α : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    HasDerivAt (fun x ↦ ∑ l : Fin K, Function.update α k x l * b_j l) (b_j k) t := by
  have hfun : (fun x ↦ ∑ l : Fin K, Function.update α k x l * b_j l) =
      fun x ↦ x * b_j k + ∑ l ∈ Finset.univ.erase k, α l * b_j l := by
    ext x; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hfun]
  simpa using ((hasDerivAt_id t).mul_const (b_j k)).add_const
    (∑ l ∈ Finset.univ.erase k, α l * b_j l)

private theorem hasDerivAt_sum_update_sq {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    HasDerivAt (fun x ↦ ∑ l : Fin K, Function.update α k x l ^ 2 * b_j l * ‖f l‖ ^ 2)
      (2 * t * b_j k * ‖f k‖ ^ 2) t := by
  have hfun : (fun x ↦ ∑ l : Fin K, Function.update α k x l ^ 2 * b_j l * ‖f l‖ ^ 2) =
      fun x ↦ x ^ 2 * (b_j k * ‖f k‖ ^ 2) +
        ∑ l ∈ Finset.univ.erase k, α l ^ 2 * b_j l * ‖f l‖ ^ 2 := by
    ext x; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self, mul_assoc]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hfun]
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  exact ((hsq.mul_const (b_j k * ‖f k‖ ^ 2)).add_const _).congr_deriv (by ring)

/-- **Exact Logarithmic Partial Derivative of the MRC SNR** (Eq. (44), `\eqref{Derive1}` in
Section VI and Appendix D of `arXiv:2205.08263v1`): along the $k$th sensor amplification coordinate
$t \mapsto \ln(\mathrm{asymptoticMrcSnr}\ \delta_j\ Q_j\ \sigma^2\ b_j\ f\
(\mathrm{update}\ \alpha\ k\ t))$, the derivative at $t = \alpha_k$ equals
`logSnrPartialDeriv1 b_j f α k`. -/
theorem hasDerivAt_log_asymptoticMrcSnr {K R : ℕ}
    {δ_j Q_j σ_sq : ℝ} (hδQ : δ_j * Q_j ≠ 0) (hσ : σ_sq ≠ 0)
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K)
    (hS₁ : ∑ l : Fin K, α l * b_j l ≠ 0)
    (hS₂ : ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l ≠ 0) :
    HasDerivAt
      (fun t ↦ Real.log (asymptoticMrcSnr δ_j Q_j σ_sq b_j f (Function.update α k t)))
      (logSnrPartialDeriv1 b_j f α k) (α k) := by
  let S₁ : ℝ → ℝ := fun t ↦ ∑ l : Fin K, Function.update α k t l * b_j l
  let S₂ : ℝ → ℝ :=
    fun t ↦ (∑ l : Fin K, Function.update α k t l ^ 2 * b_j l * ‖f l‖ ^ 2) + S₁ t
  have hS₁_at : S₁ (α k) = ∑ l : Fin K, α l * b_j l := by simp [S₁, Function.update_eq_self]
  have hS₂_at :
      S₂ (α k) = ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l := by
    simp [S₂, S₁, Function.update_eq_self]
  have hdS₁ : HasDerivAt S₁ (b_j k) (α k) := hasDerivAt_sum_update_linear b_j α k (α k)
  have hdS₂ : HasDerivAt S₂ (2 * α k * b_j k * ‖f k‖ ^ 2 + b_j k) (α k) :=
    (hasDerivAt_sum_update_sq b_j f α k (α k)).add hdS₁
  have hd_num : HasDerivAt (fun t ↦ δ_j * Q_j * S₁ t ^ 2)
      (δ_j * Q_j * (2 * S₁ (α k) * b_j k)) (α k) := by
    simpa [pow_one] using (hdS₁.pow 2).const_mul (δ_j * Q_j)
  have hd_den := hdS₂.const_mul σ_sq
  have hS₁_ne : S₁ (α k) ≠ 0 := by rwa [hS₁_at]
  have hS₂_ne : S₂ (α k) ≠ 0 := by rwa [hS₂_at]
  have hnum_ne : δ_j * Q_j * S₁ (α k) ^ 2 ≠ 0 := mul_ne_zero hδQ (pow_ne_zero 2 hS₁_ne)
  have hden_ne : σ_sq * S₂ (α k) ≠ 0 := mul_ne_zero hσ hS₂_ne
  have hδ : δ_j ≠ 0 := left_ne_zero_of_mul hδQ
  have hQ : Q_j ≠ 0 := right_ne_zero_of_mul hδQ
  refine ((hd_num.div hd_den hden_ne).log (div_ne_zero hnum_ne hden_ne)).congr_deriv ?_
  rw [Pi.div_apply, logSnrPartialDeriv1_def, ← hS₂_at, ← hS₁_at]
  field_simp [hδ, hQ, hσ, hS₁_ne, hS₂_ne]

/-- In Eq. (56) (`\eqref{Prove1}`), the $l = k$ summand of $\zeta_k(\boldsymbol{\alpha})$ cancels
identically, so $\zeta_k(\boldsymbol{\alpha})$ is a sum over $l \neq k$ of the individual quadratic
terms $b_{j k} (\alpha_l^2 b_{j l} \|\mathbf{f}_l\|_2^2 - \alpha_k \|\mathbf{f}_k\|_2^2 \alpha_l
b_{j l})$. -/
theorem appendixDZeta_eq_sum_erase {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K) :
    appendixDZeta b_j f α k =
      b_j k * ∑ l ∈ Finset.univ.erase k,
        (α l ^ 2 * b_j l * ‖f l‖ ^ 2 - α k * ‖f k‖ ^ 2 * (α l * b_j l)) := by
  rw [appendixDZeta_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun l ↦ α l * b_j l) (Finset.mem_univ k)]
  have hsub :
      b_j k * (α k ^ 2 * b_j k * ‖f k‖ ^ 2 +
          ∑ l ∈ Finset.univ.erase k, α l ^ 2 * b_j l * ‖f l‖ ^ 2) -
        α k * b_j k * ‖f k‖ ^ 2 * (α k * b_j k + ∑ l ∈ Finset.univ.erase k, α l * b_j l) =
      b_j k * (∑ l ∈ Finset.univ.erase k, α l ^ 2 * b_j l * ‖f l‖ ^ 2 -
        α k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l) := by ring
  rw [hsub, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Partial derivative of $\zeta_k(\boldsymbol{\alpha})$ with respect to $\alpha_l$ for $l \neq k$:
$\frac{\partial \zeta_k(\boldsymbol{\alpha})}{\partial \alpha_l} =
2 b_{j k} t b_{j l} \|\mathbf{f}_l\|_2^2 - b_{j k} \alpha_k b_{j l} \|\mathbf{f}_k\|_2^2$
(Eq. (57) in Appendix D of `arXiv:2205.08263v1`). -/
theorem hasDerivAt_appendixDZeta_of_ne {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) {k l : Fin K} (hkl : l ≠ k) (t : ℝ) :
    HasDerivAt (fun x ↦ appendixDZeta b_j f (Function.update α l x) k)
      (2 * b_j k * t * b_j l * ‖f l‖ ^ 2 - b_j k * α k * b_j l * ‖f k‖ ^ 2) t := by
  have hfun : (fun x ↦ appendixDZeta b_j f (Function.update α l x) k) =
      fun x ↦ b_j k * (∑ m : Fin K, Function.update α l x m ^ 2 * b_j m * ‖f m‖ ^ 2) -
        α k * b_j k * ‖f k‖ ^ 2 * ∑ m : Fin K, Function.update α l x m * b_j m := by
    ext x; simp [appendixDZeta_def, Function.update_of_ne hkl.symm]
  rw [hfun]
  have hd₁ := (hasDerivAt_sum_update_sq b_j f α l t).const_mul (b_j k)
  have hd₂ := (hasDerivAt_sum_update_linear b_j α l t).const_mul (α k * b_j k * ‖f k‖ ^ 2)
  exact (hd₁.sub hd₂).congr_deriv (by ring)

/-- **Exact Self-Coordinate Partial Derivative of $\zeta_k(\boldsymbol{\alpha})$** (correcting
Appendix D, line 593 of `arXiv:2205.08263v1`, which claims
$\frac{\partial \zeta_k(\boldsymbol{\alpha})}{\partial \alpha_k} = 0$):
$\frac{\partial \zeta_k(\boldsymbol{\alpha})}{\partial \alpha_k} =
-b_{j k} \|\mathbf{f}_k\|_2^2 \sum_{l \neq k} \alpha_l b_{j l}$. -/
theorem hasDerivAt_appendixDZeta_self {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun x ↦ appendixDZeta b_j f (Function.update α k x) k)
      (-(b_j k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l)) (α k) := by
  have hfun : (fun x ↦ appendixDZeta b_j f (Function.update α k x) k) =
      fun x ↦ (b_j k * ∑ l ∈ Finset.univ.erase k, α l ^ 2 * b_j l * ‖f l‖ ^ 2) -
        x * (b_j k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l) := by
    ext x
    rw [appendixDZeta_eq_sum_erase, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ by
        rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hl)]; ring
  rw [hfun]
  have hd : HasDerivAt
      (fun x : ℝ ↦ x * (b_j k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l))
      (b_j k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l) (α k) := by
    simpa using (hasDerivAt_id (α k)).mul_const
      (b_j k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l)
  exact (hd.const_sub _).congr_deriv (by ring)

/-- For a single sensor ($K = 1$), the self-coordinate partial derivative
$\frac{\partial \zeta_k(\boldsymbol{\alpha})}{\partial \alpha_k}$ vanishes identically. -/
theorem appendixDZeta_self_deriv_eq_zero_of_fin_one {R : ℕ}
    (b_j : Fin 1 → ℝ) (f : Fin 1 → EuclideanSpace ℂ (Fin R))
    (α : Fin 1 → ℝ) (k : Fin 1) :
    deriv (fun x ↦ appendixDZeta b_j f (Function.update α k x) k) (α k) = 0 := by
  rw [(hasDerivAt_appendixDZeta_self b_j f α k).deriv]; simp [Fin.eq_zero k]

/-- Whenever $K \ge 2$ with strictly positive slot gains $b_{j l} > 0$, strictly positive
amplifications $\alpha_l > 0$, and $\mathbf{f}_k \neq 0$, the self-coordinate partial derivative
$\frac{\partial \zeta_k(\boldsymbol{\alpha})}{\partial \alpha_k}$ is strictly negative (refuting
the claim $\frac{\partial \zeta(\boldsymbol{\alpha})}{\partial \alpha_k} = 0$ on line 593 of
`arXiv:2205.08263v1`). -/
theorem appendixDZeta_self_deriv_neg {K R : ℕ} (hK : 2 ≤ K)
    {b_j : Fin K → ℝ} (hb : ∀ l, 0 < b_j l) {f : Fin K → EuclideanSpace ℂ (Fin R)}
    {α : Fin K → ℝ} (hα : ∀ l, 0 < α l) {k : Fin K} (hfk : f k ≠ 0) :
    deriv (fun x ↦ appendixDZeta b_j f (Function.update α k x) k) (α k) < 0 := by
  rw [(hasDerivAt_appendixDZeta_self b_j f α k).deriv]
  have hne : (Finset.univ.erase k : Finset (Fin K)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hsum : 0 < ∑ l ∈ Finset.univ.erase k, α l * b_j l :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hα l) (hb l)) hne
  have hbk : 0 < b_j k := hb k
  have hfk_pos : 0 < ‖f k‖ := norm_pos_iff.mpr hfk
  linarith [show 0 < b_j k * ‖f k‖ ^ 2 * ∑ l ∈ Finset.univ.erase k, α l * b_j l by positivity]

/-- Stationary point characterization for $\frac{\partial \zeta_k}{\partial \alpha_l} = 0$
($l \neq k$, Eq. (58), `\eqref{Prove2}` of `arXiv:2205.08263v1`): when $b_{j k}, b_{j l} \neq 0$ and
$\mathbf{f}_l \neq 0$, the partial derivative vanishes if and only if
$t = \frac{\alpha_k \|\mathbf{f}_k\|_2^2}{2 \|\mathbf{f}_l\|_2^2}$. -/
theorem appendixDZeta_deriv_eq_zero_iff {K R : ℕ}
    {b_j : Fin K → ℝ} {f : Fin K → EuclideanSpace ℂ (Fin R)}
    {k l : Fin K} (hbk : b_j k ≠ 0) (hbl : b_j l ≠ 0) (hfl : f l ≠ 0) (α_k t : ℝ) :
    2 * b_j k * t * b_j l * ‖f l‖ ^ 2 - b_j k * α_k * b_j l * ‖f k‖ ^ 2 = 0 ↔
      t = α_k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2) := by
  have hfl_sq : ‖f l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hfl)
  have hfac : 2 * b_j k * t * b_j l * ‖f l‖ ^ 2 - b_j k * α_k * b_j l * ‖f k‖ ^ 2 =
      b_j k * b_j l * (t * (2 * ‖f l‖ ^ 2) - α_k * ‖f k‖ ^ 2) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, eq_div_iff (mul_ne_zero two_ne_zero hfl_sq)]
  tauto

/-- Stationary amplification profile $\boldsymbol{\alpha}^\star(k)$ of Eq. (58) (`\eqref{Prove2}`)
in Appendix D, setting
$\alpha_l^\star = \frac{\alpha_k \|\mathbf{f}_k\|_2^2}{2 \|\mathbf{f}_l\|_2^2}$
for all $l \neq k$ and keeping $\alpha_k$ at slot $k$. -/
noncomputable def appendixDStationaryProfile {K R : ℕ}
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (k : Fin K) (α_k : ℝ) (l : Fin K) : ℝ :=
  if l = k then α_k else α_k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2)

/-- Definitional expansion of `appendixDStationaryProfile`. -/
theorem appendixDStationaryProfile_def {K R : ℕ}
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (k : Fin K) (α_k : ℝ) (l : Fin K) :
    appendixDStationaryProfile f k α_k l =
      if l = k then α_k else α_k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2) := by rfl

/-- Completing-the-square identity for $\zeta_k(\boldsymbol{\alpha})$ with respect to all
coordinates $l \neq k$:
$\zeta_k(\boldsymbol{\alpha}) = b_{j k} \sum_{l \neq k} b_{j l} \|\mathbf{f}_l\|_2^2
\left(\alpha_l - \frac{\alpha_k \|\mathbf{f}_k\|_2^2}{2 \|\mathbf{f}_l\|_2^2}\right)^2 -
\frac{1}{4} b_{j k} \alpha_k^2 \|\mathbf{f}_k\|_2^4
\sum_{l \neq k} \frac{b_{j l}}{\|\mathbf{f}_l\|_2^2}$. -/
theorem appendixDZeta_eq_complete_square {K R : ℕ}
    (b_j : Fin K → ℝ) {f : Fin K → EuclideanSpace ℂ (Fin R)}
    (α : Fin K → ℝ) (k : Fin K) (hf : ∀ l ≠ k, f l ≠ 0) :
    appendixDZeta b_j f α k =
      b_j k * (∑ l ∈ Finset.univ.erase k,
          b_j l * ‖f l‖ ^ 2 * (α l - α k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2)) ^ 2) -
        (1 / 4 : ℝ) * b_j k * α k ^ 2 * ‖f k‖ ^ 4 *
          ∑ l ∈ Finset.univ.erase k, b_j l / ‖f l‖ ^ 2 := by
  rw [appendixDZeta_eq_sum_erase]
  have hterm : ∀ l ∈ Finset.univ.erase k,
      α l ^ 2 * b_j l * ‖f l‖ ^ 2 - α k * ‖f k‖ ^ 2 * (α l * b_j l) =
        b_j l * ‖f l‖ ^ 2 * (α l - α k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2)) ^ 2 -
          (1 / 4 : ℝ) * α k ^ 2 * ‖f k‖ ^ 4 * (b_j l / ‖f l‖ ^ 2) := by
    intro l hl
    have hfl : ‖f l‖ ≠ 0 := norm_ne_zero_iff.mpr (hf l (Finset.ne_of_mem_erase hl))
    field_simp [hfl]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]; ring

/-- **Exact Stationary Minimum Value of $\zeta_k$** (correcting line 594 of `arXiv:2205.08263v1`):
evaluating Eq. (56) (`\eqref{Prove1}`) at the stationary point Eq. (58) (`\eqref{Prove2}`) yields
$\zeta_k(\boldsymbol{\alpha}^\star) = -\frac{1}{4} b_{j k} \alpha_k^2 \|\mathbf{f}_k\|_2^4
\sum_{l \neq k} \frac{b_{j l}}{\|\mathbf{f}_l\|_2^2}$. -/
theorem appendixDZeta_stationaryProfile_eq {K R : ℕ}
    (b_j : Fin K → ℝ) {f : Fin K → EuclideanSpace ℂ (Fin R)}
    (k : Fin K) (α_k : ℝ) (hf : ∀ l ≠ k, f l ≠ 0) :
    appendixDZeta b_j f (appendixDStationaryProfile f k α_k) k =
      -(1 / 4 : ℝ) * b_j k * α_k ^ 2 * ‖f k‖ ^ 4 *
        ∑ l ∈ Finset.univ.erase k, b_j l / ‖f l‖ ^ 2 := by
  rw [appendixDZeta_eq_complete_square b_j _ k hf]
  have hself : appendixDStationaryProfile f k α_k k = α_k := by
    simp [appendixDStationaryProfile_def]
  have hsum_zero :
      (∑ l ∈ Finset.univ.erase k, b_j l * ‖f l‖ ^ 2 *
        (appendixDStationaryProfile f k α_k l -
          appendixDStationaryProfile f k α_k k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      simp [appendixDStationaryProfile_def, Finset.ne_of_mem_erase hl]
  rw [hsum_zero, hself]; ring

/-- For fixed $\alpha_k$, `appendixDStationaryProfile f k (α k)` globally minimizes `appendixDZeta`
over all $\alpha_l$ ($l \neq k$) whenever $b_{j l} \ge 0$ and $\mathbf{f}_l \neq 0$. -/
theorem appendixDZeta_stationaryProfile_le {K R : ℕ}
    {b_j : Fin K → ℝ} (hb : ∀ l, 0 ≤ b_j l) {f : Fin K → EuclideanSpace ℂ (Fin R)}
    (α : Fin K → ℝ) (k : Fin K) (hf : ∀ l ≠ k, f l ≠ 0) :
    appendixDZeta b_j f (appendixDStationaryProfile f k (α k)) k ≤
      appendixDZeta b_j f α k := by
  rw [appendixDZeta_stationaryProfile_eq b_j k (α k) hf,
    appendixDZeta_eq_complete_square b_j α k hf]
  have hnonneg : 0 ≤ b_j k * ∑ l ∈ Finset.univ.erase k,
      b_j l * ‖f l‖ ^ 2 * (α l - α k * ‖f k‖ ^ 2 / (2 * ‖f l‖ ^ 2)) ^ 2 :=
    mul_nonneg (hb k) (Finset.sum_nonneg fun l _ ↦ by have := hb l; positivity)
  linarith

/-- Whenever $K \ge 2$ and there exists an active sensor $l \neq k$ with $b_{j l} > 0$, if
$b_{j k} > 0$, $\alpha_k \neq 0$, and $\mathbf{f}_k \neq 0$, the minimum value
$\zeta_k(\boldsymbol{\alpha}^\star)$ is strictly negative (rather than $0$ as claimed on line 594 of
`arXiv:2205.08263v1`). -/
theorem appendixDZeta_stationaryProfile_neg {K R : ℕ}
    {b_j : Fin K → ℝ} (hb : ∀ l, 0 ≤ b_j l) {f : Fin K → EuclideanSpace ℂ (Fin R)}
    {k : Fin K} {α_k : ℝ} (hbk : 0 < b_j k) (hαk : α_k ≠ 0) (hfk : f k ≠ 0)
    (hf : ∀ l ≠ k, f l ≠ 0) {l₀ : Fin K} (hl₀ : l₀ ≠ k) (hbl₀ : 0 < b_j l₀) :
    appendixDZeta b_j f (appendixDStationaryProfile f k α_k) k < 0 := by
  rw [appendixDZeta_stationaryProfile_eq b_j k α_k hf]
  have hfl₀ : 0 < ‖f l₀‖ := norm_pos_iff.mpr (hf l₀ hl₀)
  have hsum_pos : 0 < ∑ l ∈ Finset.univ.erase k, b_j l / ‖f l‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hl₀, Finset.mem_univ l₀⟩)]
    refine add_pos_of_pos_of_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ ↦ by have := hb l; positivity)
  have hfk_pos : 0 < ‖f k‖ := norm_pos_iff.mpr hfk
  have hαk_sq : 0 < α_k ^ 2 := sq_pos_of_ne_zero hαk
  have hprod_pos : 0 < (1 / 4 : ℝ) * b_j k * α_k ^ 2 * ‖f k‖ ^ 4 *
      ∑ l ∈ Finset.univ.erase k, b_j l / ‖f l‖ ^ 2 := by positivity
  linarith

/-- **Concrete Discrepancy Witness for Lemma 4 / Appendix D**:
on a genuine $K = 2$-sensor, $R = 1$-antenna system with positive parameters $\delta_j = 1$,
$Q_j = 1$, $\sigma^2 = 1/2$, $\alpha_{\max} = 2$, $g_j = ![1, 2]$, and heterogeneous sensor-to-FC
channel norms $\|\mathbf{f}_0\|_2 = 2, \|\mathbf{f}_1\|_2 = 1$ (so $b_{j, 0} = b_{j, 1} = 4$),
the logarithmic derivative numerator Eq. (55) at the upper corner $\boldsymbol{\alpha}_{\max} =
![2, 2]$ for sensor $k = 0$ is $-320 < 0$ ($\frac{\partial \ln(\mathrm{SNR}_j)}{\partial \alpha_0}
= -5/24 < 0$), and the positive amplification profile $\boldsymbol{\alpha} = ![1, 2] \in
(0, \alpha_{\max}]^2$ achieves strictly larger MRC `objectSnr` ($72/11$) than the upper-corner
profile $\boldsymbol{\alpha}_{\max} = ![2, 2]$ ($16/3$). -/
theorem exists_heterogeneous_mrcSnr_gt_at_alphaMax :
    let δ_j : ℝ := 1
    let Q_j : ℝ := 1
    let σ_sq : ℝ := 1 / 2
    let α_max : ℝ := 2
    let g_j : Fin 2 → ℂ := ![1, 2]
    let f : Fin 2 → EuclideanSpace ℂ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ 2), WithLp.toLp 2 (fun _ ↦ 1)]
    let α_opt : Fin 2 → ℝ := ![1, 2]
    let α_corner : Fin 2 → ℝ := fun _ ↦ α_max
    (∀ k : Fin 2, 0 < α_opt k ∧ α_opt k ≤ α_max) ∧
      logSnrDerivNumerator (mrcSlotGain g_j f) f α_corner 0 = -320 ∧
      logSnrDerivNumerator (mrcSlotGain g_j f) f α_corner 0 < 0 ∧
      logSnrPartialDeriv1 (mrcSlotGain g_j f) f α_corner 0 = -5 / 24 ∧
      logSnrPartialDeriv1 (mrcSlotGain g_j f) f α_corner 0 < 0 ∧
      objectSnr δ_j Q_j (vmaciChannelVec α_corner g_j f) α_corner (fun _ ↦ σ_sq) f σ_sq
          (mrcCombiner α_corner g_j f) = 16 / 3 ∧
      objectSnr δ_j Q_j (vmaciChannelVec α_opt g_j f) α_opt (fun _ ↦ σ_sq) f σ_sq
          (mrcCombiner α_opt g_j f) = 72 / 11 ∧
      objectSnr δ_j Q_j (vmaciChannelVec α_corner g_j f) α_corner (fun _ ↦ σ_sq) f σ_sq
          (mrcCombiner α_corner g_j f) <
        objectSnr δ_j Q_j (vmaciChannelVec α_opt g_j f) α_opt (fun _ ↦ σ_sq) f σ_sq
          (mrcCombiner α_opt g_j f) := by
  intro δ_j Q_j σ_sq α_max g_j f α_opt α_corner
  have hf0 : ‖f 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [f]; norm_num
  have hf1 : ‖f 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [f]
  have hg0 : ‖g_j 0‖ ^ 2 = 1 := by simp [g_j]
  have hg1 : ‖g_j 1‖ ^ 2 = 4 := by simp [g_j]; norm_num
  have hb0 : mrcSlotGain g_j f 0 = 4 := by rw [mrcSlotGain_def, hg0, hf0]; norm_num
  have hb1 : mrcSlotGain g_j f 1 = 4 := by rw [mrcSlotGain_def, hg1, hf1]; norm_num
  have hnum : logSnrDerivNumerator (mrcSlotGain g_j f) f α_corner 0 = -320 := by
    rw [logSnrDerivNumerator_def, Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1, hf0, hf1]
    simp [α_corner, α_max]; norm_num
  have hderiv : logSnrPartialDeriv1 (mrcSlotGain g_j f) f α_corner 0 = -5 / 24 := by
    rw [logSnrPartialDeriv1_def, Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1, hf0, hf1]
    simp [α_corner, α_max]; norm_num
  have hα_corner : ∀ k : Fin 2, 0 ≤ α_corner k := fun _ ↦ by norm_num [α_corner, α_max]
  have hα_opt : ∀ k : Fin 2, 0 ≤ α_opt k := fun k ↦ by fin_cases k <;> norm_num [α_opt]
  have hsnr_corner :
      objectSnr δ_j Q_j (vmaciChannelVec α_corner g_j f) α_corner (fun _ ↦ σ_sq) f σ_sq
          (mrcCombiner α_corner g_j f) = 16 / 3 := by
    rw [← asymptoticMrcSnr_eq_objectSnr δ_j Q_j σ_sq g_j f hα_corner, asymptoticMrcSnr_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1, hf0, hf1]
    simp [α_corner, α_max, δ_j, Q_j, σ_sq]; norm_num
  have hsnr_opt :
      objectSnr δ_j Q_j (vmaciChannelVec α_opt g_j f) α_opt (fun _ ↦ σ_sq) f σ_sq
          (mrcCombiner α_opt g_j f) = 72 / 11 := by
    rw [← asymptoticMrcSnr_eq_objectSnr δ_j Q_j σ_sq g_j f hα_opt, asymptoticMrcSnr_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1, hf0, hf1]
    simp [α_opt, δ_j, Q_j, σ_sq]; norm_num
  refine ⟨?_, hnum, by linarith, hderiv, by linarith, hsnr_corner, hsnr_opt, by linarith⟩
  intro k; fin_cases k <;> simp [α_opt, α_max]

/-- **Repaired Lemma 4 (Uniform Sensor-to-FC Channel Norms)** (`\label{Lemma_4}`, Section VI of
`arXiv:2205.08263v1`): Whenever all active sensors ($b_{j k} \neq 0$) have equal sensor-to-FC
channel norm $\|\mathbf{f}_k\|_2^2 = c$, the Problem (43) (`\eqref{A5}`) objective
`asymptoticMrcSnr` is globally maximized over the box $[0, \alpha_{\max}]^K$ when all constraints
hold with equality, $\alpha_k = \alpha_{\max}$ for all $k$. -/
theorem asymptoticMrcSnr_le_const_alphaMax_of_uniform_f_norm {K R : ℕ}
    {δ_j Q_j σ_sq : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j) (hσ : 0 < σ_sq)
    {b_j : Fin K → ℝ} (hb : ∀ k, 0 ≤ b_j k) (f : Fin K → EuclideanSpace ℂ (Fin R))
    {c : ℝ} (hc_nonneg : 0 ≤ c) (hunif : ∀ k, b_j k ≠ 0 → ‖f k‖ ^ 2 = c)
    {α : Fin K → ℝ} {α_max : ℝ} (hα_nonneg : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ α_max)
    (hα_max : 0 < α_max) :
    asymptoticMrcSnr δ_j Q_j σ_sq b_j f α ≤
      asymptoticMrcSnr δ_j Q_j σ_sq b_j f (fun _ ↦ α_max) := by
  set S₁ : ℝ := ∑ k : Fin K, α k * b_j k
  set S₂ : ℝ := ∑ k : Fin K, α k ^ 2 * b_j k
  set B : ℝ := ∑ k : Fin K, b_j k
  have h_f_sum (γ : Fin K → ℝ) :
      (∑ k : Fin K, γ k ^ 2 * b_j k * ‖f k‖ ^ 2) = c * ∑ k : Fin K, γ k ^ 2 * b_j k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hbk : b_j k = 0
    · simp [hbk]
    · rw [hunif k hbk]; ring
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα_nonneg k) (hb k)
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hb k)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hb k
  by_cases hS₁_zero : S₁ = 0
  · have h_lhs_zero : asymptoticMrcSnr δ_j Q_j σ_sq b_j f α = 0 := by
      rw [asymptoticMrcSnr_def]; change δ_j * Q_j * S₁ ^ 2 / _ = 0; simp [hS₁_zero]
    rw [h_lhs_zero, asymptoticMrcSnr_def]
    refine div_nonneg (by positivity) (mul_nonneg hσ.le ?_)
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ by have := hb k; positivity)
      (Finset.sum_nonneg fun k _ ↦ by have := hb k; positivity)
  · have hS₁_pos : 0 < S₁ := lt_of_le_of_ne hS₁_nonneg (Ne.symm hS₁_zero)
    have hS₁_le_B : S₁ ≤ α_max * B := by
      dsimp [S₁, B]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hα_le k) (hb k)
    have hB_pos : 0 < B := by
      by_contra hB_le
      have hB0 : B = 0 := le_antisymm (not_lt.mp hB_le) hB_nonneg
      rw [hB0, mul_zero] at hS₁_le_B; linarith
    have hcs : S₁ ^ 2 ≤ B * S₂ := by
      have h_sqrt := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ Real.sqrt (b_j k)) (fun k ↦ α k * Real.sqrt (b_j k))
      have h1 : (∑ k : Fin K, Real.sqrt (b_j k) * (α k * Real.sqrt (b_j k))) = S₁ := by
        dsimp [S₁]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc
          Real.sqrt (b_j k) * (α k * Real.sqrt (b_j k))
            = α k * (Real.sqrt (b_j k) * Real.sqrt (b_j k)) := by ring
          _ = α k * b_j k := by rw [Real.mul_self_sqrt (hb k)]
      have h2 : (∑ k : Fin K, Real.sqrt (b_j k) ^ 2) = B := by
        dsimp [B]; refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hb k)
      have h3 : (∑ k : Fin K, (α k * Real.sqrt (b_j k)) ^ 2) = S₂ := by
        dsimp [S₂]; refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hb k)]
      rwa [h1, h2, h3] at h_sqrt
    rw [asymptoticMrcSnr_def, asymptoticMrcSnr_def, h_f_sum α, h_f_sum (fun _ ↦ α_max)]
    have h_max_S₁ : (∑ k : Fin K, α_max * b_j k) = α_max * B := by dsimp [B]; rw [Finset.mul_sum]
    have h_max_S₂ : (∑ k : Fin K, α_max ^ 2 * b_j k) = α_max ^ 2 * B := by
      dsimp [B]; rw [Finset.mul_sum]
    change δ_j * Q_j * S₁ ^ 2 / (σ_sq * (c * S₂ + S₁)) ≤ _
    rw [h_max_S₁, h_max_S₂]
    have hden₁ : 0 < σ_sq * (c * S₂ + S₁) := by positivity
    have hden₂ : 0 < σ_sq * (c * (α_max ^ 2 * B) + α_max * B) := by positivity
    rw [div_le_div_iff₀ hden₁ hden₂]
    have hkey : S₁ ^ 2 * (c * (α_max ^ 2 * B) + α_max * B) ≤
        (α_max * B) ^ 2 * (c * S₂ + S₁) := by
      have hpart1 : c * α_max ^ 2 * B * S₁ ^ 2 ≤ c * α_max ^ 2 * B * (B * S₂) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have hpart2 : α_max * B * S₁ * S₁ ≤ α_max * B * S₁ * (α_max * B) :=
        mul_le_mul_of_nonneg_left hS₁_le_B (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ δ_j * Q_j * σ_sq)
    linarith

/-- For a single sensor ($K = 1$), `asymptoticMrcSnr` is unconditionally maximized on
$[0, \alpha_{\max}]$ at $\alpha_0 = \alpha_{\max}$. -/
theorem asymptoticMrcSnr_fin_one_le_alphaMax {R : ℕ}
    {δ_j Q_j σ_sq : ℝ} (hδ : 0 ≤ δ_j) (hQ : 0 ≤ Q_j) (hσ : 0 < σ_sq)
    {b_j : Fin 1 → ℝ} (hb : ∀ k, 0 ≤ b_j k) (f : Fin 1 → EuclideanSpace ℂ (Fin R))
    {α : Fin 1 → ℝ} {α_max : ℝ} (hα_nonneg : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ α_max)
    (hα_max : 0 < α_max) :
    asymptoticMrcSnr δ_j Q_j σ_sq b_j f α ≤
      asymptoticMrcSnr δ_j Q_j σ_sq b_j f (fun _ ↦ α_max) :=
  asymptoticMrcSnr_le_const_alphaMax_of_uniform_f_norm hδ hQ hσ hb f (sq_nonneg ‖f 0‖)
    (fun k _ ↦ by fin_cases k; rfl) hα_nonneg hα_le hα_max

/-- **Repaired Lemma 4 (Strict Monotonicity Along Any Positive Amplification Ray)**: For any base
amplification profile $\boldsymbol{\alpha}_0$ with $\sum_{k=1}^K \alpha_{0, k} b_{j k} > 0$ and
$\sum_{k=1}^K \alpha_{0, k}^2 b_{j k} \|\mathbf{f}_k\|_2^2 \ge 0$ (in particular the uniform
amplification profile $\alpha_k = t$), the ray function
$t \mapsto \mathrm{asymptoticMrcSnr}\ \delta_j\ Q_j\ \sigma^2\ b_j\ f\
(t \cdot \boldsymbol{\alpha}_0)$ is strictly increasing on $(0, \infty)$ whenever
$\delta_j > 0, Q_j > 0,$ and $\sigma^2 > 0$. -/
theorem asymptoticMrcSnr_smul_strictMonoOn {K R : ℕ}
    {δ_j Q_j σ_sq : ℝ} (hδ : 0 < δ_j) (hQ : 0 < Q_j) (hσ : 0 < σ_sq)
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) {α₀ : Fin K → ℝ}
    (hS₁ : 0 < ∑ k : Fin K, α₀ k * b_j k)
    (hS₂ : 0 ≤ ∑ k : Fin K, α₀ k ^ 2 * b_j k * ‖f k‖ ^ 2) :
    StrictMonoOn (fun t : ℝ ↦ asymptoticMrcSnr δ_j Q_j σ_sq b_j f (fun k ↦ t * α₀ k))
      (Set.Ioi (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Ioi] at ht₁ ht₂
  set S₁ : ℝ := ∑ k : Fin K, α₀ k * b_j k
  set S₂ : ℝ := ∑ k : Fin K, α₀ k ^ 2 * b_j k * ‖f k‖ ^ 2
  have h_eval (t : ℝ) : asymptoticMrcSnr δ_j Q_j σ_sq b_j f (fun k ↦ t * α₀ k) =
      δ_j * Q_j * (t * S₁) ^ 2 / (σ_sq * (t ^ 2 * S₂ + t * S₁)) := by
    rw [asymptoticMrcSnr_def]; congr 2
    · congr 1; dsimp [S₁]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    · congr 1
      · dsimp [S₂]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      · dsimp [S₁]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only
  rw [h_eval t₁, h_eval t₂]
  have hden₁ : 0 < σ_sq * (t₁ ^ 2 * S₂ + t₁ * S₁) := by positivity
  have hden₂ : 0 < σ_sq * (t₂ ^ 2 * S₂ + t₂ * S₁) := by positivity
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have hdiff :
      δ_j * Q_j * (t₂ * S₁) ^ 2 * (σ_sq * (t₁ ^ 2 * S₂ + t₁ * S₁)) -
          δ_j * Q_j * (t₁ * S₁) ^ 2 * (σ_sq * (t₂ ^ 2 * S₂ + t₂ * S₁)) =
        δ_j * Q_j * σ_sq * S₁ ^ 3 * t₁ * t₂ * (t₂ - t₁) := by ring
  have hpos : 0 < δ_j * Q_j * σ_sq * S₁ ^ 3 * t₁ * t₂ * (t₂ - t₁) := by
    have : 0 < t₂ - t₁ := sub_pos.mpr hlt; positivity
  linarith

/-- **Repaired Lemma 4 (Coordinatewise Derivative Positivity Under $\zeta_k(\boldsymbol{\alpha})
\ge 0$)**: Whenever $b_{j k} > 0$, $\sum_{l=1}^K \alpha_l b_{j l} > 0$,
$\sum_{l=1}^K \alpha_l^2 b_{j l} \|\mathbf{f}_l\|_2^2 \ge 0$, and
$\zeta_k(\boldsymbol{\alpha}) \ge 0$, the logarithmic partial derivative
$\frac{\partial \ln(\mathrm{SNR}_j)}{\partial \alpha_k}$ is strictly positive. -/
theorem logSnrPartialDeriv1_pos_of_appendixDZeta_nonneg {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K)
    (hbk : 0 < b_j k) (hS₁ : 0 < ∑ l : Fin K, α l * b_j l)
    (hS₂ : 0 ≤ ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2)
    (hζ : 0 ≤ appendixDZeta b_j f α k) :
    0 < logSnrPartialDeriv1 b_j f α k := by
  have hden : 0 < ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l := by
    linarith
  rw [logSnrPartialDeriv1_eq_logSnrPartialDeriv2 b_j f α k hS₁.ne' hden.ne',
    logSnrPartialDeriv2_eq_div_logSnrDerivNumerator]
  have hnum : 0 < logSnrDerivNumerator b_j f α k := by
    have hlt := two_mul_appendixDZeta_lt_logSnrDerivNumerator b_j f α k hbk hS₁; linarith
  exact div_pos hnum (mul_pos hS₁ hden)

/-- In particular, whenever $2 \alpha_k \|\mathbf{f}_k\|_2^2 \le 1$, $b_{j k} > 0$,
$\sum_{l=1}^K \alpha_l b_{j l} > 0$, and
$\sum_{l=1}^K \alpha_l^2 b_{j l} \|\mathbf{f}_l\|_2^2 > 0$, the coordinate partial derivative
$\frac{\partial \ln(\mathrm{SNR}_j)}{\partial \alpha_k}$ in Eq. (44) (`\eqref{Derive1}`) is strictly
positive. -/
theorem logSnrPartialDeriv1_pos_of_two_mul_alpha_norm_sq_le_one {K R : ℕ}
    (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (k : Fin K)
    (hbk : 0 < b_j k) (hS₁ : 0 < ∑ l : Fin K, α l * b_j l)
    (hS₂ : 0 < ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2)
    (hsmall : 2 * α k * ‖f k‖ ^ 2 ≤ 1) :
    0 < logSnrPartialDeriv1 b_j f α k := by
  have hden : 0 < ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 + ∑ l : Fin K, α l * b_j l := by
    linarith
  rw [logSnrPartialDeriv1_eq_logSnrPartialDeriv2 b_j f α k hS₁.ne' hden.ne',
    logSnrPartialDeriv2_eq_div_logSnrDerivNumerator]
  have hfactor : b_j k - 2 * α k * b_j k * ‖f k‖ ^ 2 = b_j k * (1 - 2 * α k * ‖f k‖ ^ 2) := by
    ring
  have hnum : 0 < logSnrDerivNumerator b_j f α k := by
    rw [logSnrDerivNumerator_def, hfactor]
    have h1 : 0 < 2 * b_j k * ∑ l : Fin K, α l ^ 2 * b_j l * ‖f l‖ ^ 2 := by positivity
    have h2 : 0 ≤ b_j k * (1 - 2 * α k * ‖f k‖ ^ 2) * ∑ l : Fin K, α l * b_j l :=
      mul_nonneg (mul_nonneg hbk.le (by linarith)) hS₁.le
    linarith
  exact div_pos hnum (mul_pos hS₁ hden)

/-- **Unconditional Linear Programming Reduction for Any Fixed Amplification Profile
$\boldsymbol{\alpha}$** (Section VI, line 493 of `arXiv:2205.08263v1`): for any fixed sensor
amplification vector $\boldsymbol{\alpha}$ (in particular any maximizer $\boldsymbol{\alpha}^\star$
of `asymptoticMrcSnrFactor`, even under heterogeneous channel norms), the per-object asymptotic
MRC SNR under `linearIncidentPower G p j` is a linear function of the transmit powers
$p_1, \dots, p_{N^t}$. -/
theorem asymptoticMrcSnr_linearIncidentPower_eq_sum_linear {K R N N_t : ℕ}
    (G : Fin N → Fin N_t → ℝ) (Q_j σ_sq : ℝ) (b_j : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ)
    (p : Fin N_t → ℝ) (j : Fin N) :
    asymptoticMrcSnr (linearIncidentPower G p j) Q_j σ_sq b_j f α =
      ∑ i : Fin N_t, (Q_j * asymptoticMrcSnrFactor σ_sq b_j f α * G j i) * p i := by
  rw [asymptoticMrcSnr_eq_mul_factor, linearIncidentPower_apply, mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Linear Programming Reduction at Uniform Maximum Sensor Amplification** (Section VI, line 493
of `arXiv:2205.08263v1`): With $\alpha_k = \alpha_{\max}$ fixed, the per-object achievable SNR
$\digamma_j(\mathbf{p}) = \mathrm{asymptoticMrcSnr}\ (\delta_j(\mathbf{p}))\ Q_j\ \sigma^2\ b_j\ f\
(\mathrm{fun}\ \_\ \mapsto \alpha_{\max})$ is a linear combination of the transmit powers
$p_1, \dots, p_{N^t}$. -/
theorem asymptoticMrcSnr_paperIncidentPower_eq_sum_linear {M M' K R N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (Q_j σ_sq : ℝ) (b_j : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (α_max : ℝ) (p : Fin N_t → ℝ) (j : Fin (N_t + N_c)) :
    let c_α : ℝ :=
      Q_j * (∑ k : Fin K, α_max * b_j k) ^ 2 /
        (σ_sq * (∑ k : Fin K, α_max ^ 2 * b_j k * ‖f k‖ ^ 2 + ∑ k : Fin K, α_max * b_j k))
    asymptoticMrcSnr (paperIncidentPower ν a p j) Q_j σ_sq b_j f (fun _ ↦ α_max) =
      ∑ i : Fin N_t, (c_α * paperPowerGain ν a j i) * p i := by
  intro c_α
  rw [paperIncidentPower_eq_linearIncidentPower,
    asymptoticMrcSnr_linearIncidentPower_eq_sum_linear]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [asymptoticMrcSnrFactor_def, ← mul_div_assoc]

/-! ### Section VII: Material Characterization and Second-Order Moment Estimation (Algorithm 3) -/

/-- Total post-processed output second moment
$\mathbb{E}\{|z_j|^2\} = \Sigma_{j_{\mathrm{des}}}(Q_j) + \Sigma_{j_{\mathrm{int}}}(Q) +
\Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}$ for object $j$ (Eqs. (13) and (15)–(18),
used in Step 5 of Algorithm 3, `\label{alg:MaterialCharacterization}` of `arXiv:2205.08263v1`). -/
noncomputable def postProcessedSecondMoment {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) : ℝ :=
  desiredSignalVar (δ j) (Q j) (w j) v_j +
    (interferenceVar δ Q w j v_j + sensorNoiseVar α σ_sq_s f v_j + fcNoiseVar σ_fc_sq v_j)

/-- Definitional expansion of `postProcessedSecondMoment`. -/
theorem postProcessedSecondMoment_def {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j =
      desiredSignalVar (δ j) (Q j) (w j) v_j +
        (interferenceVar δ Q w j v_j + sensorNoiseVar α σ_sq_s f v_j +
          fcNoiseVar σ_fc_sq v_j) := by rfl

/-- The post-processed output second moment $\mathbb{E}\{|z_j|^2\}$ equals the quadratic form
$\mathrm{Re}(\mathbf{v}_j^H \mathbf{R}_y \mathbf{v}_j)$ of the total received covariance matrix
`rxTotalCov`. -/
theorem postProcessedSecondMoment_eq_re_rxTotalCov {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R)) :
    postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j =
      (star v_j.ofLp ⬝ᵥ (rxTotalCov δ Q w α σ_sq_s f σ_fc_sq).mulVec v_j.ofLp).re :=
  (re_dotProduct_star_rxTotalCov_mulVec δ Q w α σ_sq_s f σ_fc_sq j v_j).symm

/-- Moment-matching second-order moment estimator for $Q_j^{(q)} = \mathbb{E}\{|l_j|^2\}$ from the
post-processed observation $z_j$ in Eq. (13) (`\eqref{fusionCenter2}`) (Step 5 of Algorithm 3,
Section VII, lines 495–507 of `arXiv:2205.08263v1`). -/
noncomputable def estimateSecondMoment {K R N : ℕ}
    (δ Q_prev : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    (observedSecondMoment : ℝ) : ℝ :=
  (observedSecondMoment -
      (interferenceVar δ Q_prev w j v_j + sensorNoiseVar α σ_sq_s f v_j +
        fcNoiseVar σ_fc_sq v_j)) /
    (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2)

/-- Definitional expansion of `estimateSecondMoment`. -/
theorem estimateSecondMoment_def {K R N : ℕ}
    (δ Q_prev : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) (v_j : EuclideanSpace ℂ (Fin K × Fin R))
    (observedSecondMoment : ℝ) :
    estimateSecondMoment δ Q_prev w α σ_sq_s f σ_fc_sq j v_j observedSecondMoment =
      (observedSecondMoment -
          (interferenceVar δ Q_prev w j v_j + sensorNoiseVar α σ_sq_s f v_j +
            fcNoiseVar σ_fc_sq v_j)) /
        (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) := by rfl

/-- Fixed-point consistency of `estimateSecondMoment` (Algorithm 3, line 503): when the interfering
second moments match $Q$ and $\delta_j |\langle \mathbf{v}_j, \mathbf{w}_j\rangle|^2 \neq 0$,
`estimateSecondMoment` recovers the exact true second-order moment $Q_j$. -/
theorem estimateSecondMoment_postProcessedSecondMoment {K R N : ℕ}
    (δ Q : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) {j : Fin N} {v_j : EuclideanSpace ℂ (Fin K × Fin R)}
    (hδ : δ j ≠ 0) (hproj : ⟪v_j, w j⟫_ℂ ≠ 0) :
    estimateSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j
        (postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j) = Q j := by
  rw [estimateSecondMoment_def, postProcessedSecondMoment_def, add_sub_cancel_right,
    desiredSignalVar_def]
  have hgain : δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2 ≠ 0 :=
    mul_ne_zero hδ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hproj))
  calc
    δ j * Q j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2 / (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2)
      = Q j * (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) / (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) := by ring
    _ = Q j := mul_div_cancel_right₀ (Q j) hgain

/-- When `v_j` is a zero-forcing combiner (`IsZeroForcingCombiner w j v_j`, which holds both for
Zero-Forcing receivers and for MRC at zero coherence $\mu(\mathbf{W}) = 0$), `estimateSecondMoment`
recovers the exact second-order moment $Q_j$ in a single step from ANY initialization $Q^{(0)}$
(such as the Algorithm 3 initialization $Q^{(0)}_i = 1$, line 499). -/
theorem estimateSecondMoment_of_isZeroForcingCombiner {K R N : ℕ}
    (δ Q Q_prev : Fin N → ℝ) {w : Fin N → EuclideanSpace ℂ (Fin K × Fin R)}
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) {j : Fin N} {v_j : EuclideanSpace ℂ (Fin K × Fin R)}
    (hzf : IsZeroForcingCombiner w j v_j)
    (hδ : δ j ≠ 0) (hproj : ⟪v_j, w j⟫_ℂ ≠ 0) :
    estimateSecondMoment δ Q_prev w α σ_sq_s f σ_fc_sq j v_j
        (postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j) = Q j := by
  rw [estimateSecondMoment_def, postProcessedSecondMoment_def,
    interferenceVar_eq_zero_of_isZeroForcingCombiner δ Q_prev hzf,
    interferenceVar_eq_zero_of_isZeroForcingCombiner δ Q hzf,
    add_sub_cancel_right, desiredSignalVar_def]
  have hgain : δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2 ≠ 0 :=
    mul_ne_zero hδ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hproj))
  calc
    δ j * Q j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2 / (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2)
      = Q j * (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) / (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) := by ring
    _ = Q j := mul_div_cancel_right₀ (Q j) hgain

/-- **Estimation Quality Governed by Post-Processing Interference** (Section VII, line 495 of
`arXiv:2205.08263v1`): the second-order moment estimation error at iteration $q$ of Algorithm 3 is
bounded by the post-processing interference leakage divided by the desired signal power gain
$\delta_j |\langle \mathbf{v}_j, \mathbf{w}_j\rangle|^2$. -/
theorem abs_estimateSecondMoment_sub_le {K R N : ℕ}
    {δ : Fin N → ℝ} (hδ_nonneg : ∀ i, 0 ≤ δ i)
    (Q Q_prev : Fin N → ℝ) (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (α σ_sq_s : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) {j : Fin N} {v_j : EuclideanSpace ℂ (Fin K × Fin R)}
    (hδ : 0 < δ j) (hproj : ⟪v_j, w j⟫_ℂ ≠ 0) :
    |estimateSecondMoment δ Q_prev w α σ_sq_s f σ_fc_sq j v_j
        (postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j) - Q j| ≤
      (∑ i ∈ Finset.univ.erase j, δ i * |Q i - Q_prev i| * ‖⟪v_j, w i⟫_ℂ‖ ^ 2) /
        (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) := by
  have hnorm_pos : 0 < ‖⟪v_j, w j⟫_ℂ‖ := norm_pos_iff.mpr hproj
  have hden_pos : 0 < δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2 := by positivity
  have hdiff :
      estimateSecondMoment δ Q_prev w α σ_sq_s f σ_fc_sq j v_j
          (postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq j v_j) - Q j =
        (interferenceVar δ Q w j v_j - interferenceVar δ Q_prev w j v_j) /
          (δ j * ‖⟪v_j, w j⟫_ℂ‖ ^ 2) := by
    rw [← estimateSecondMoment_postProcessedSecondMoment δ Q w α σ_sq_s f σ_fc_sq hδ.ne' hproj,
      estimateSecondMoment_def, estimateSecondMoment_def, postProcessedSecondMoment_def, ← sub_div]
    congr 1; ring
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [interferenceVar_def, interferenceVar_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsub :
      δ i * Q i * ‖⟪v_j, w i⟫_ℂ‖ ^ 2 - δ i * Q_prev i * ‖⟪v_j, w i⟫_ℂ‖ ^ 2 =
        δ i * (Q i - Q_prev i) * ‖⟪v_j, w i⟫_ℂ‖ ^ 2 := by ring
  rw [hsub, abs_mul, abs_mul, abs_of_nonneg (hδ_nonneg i), abs_sq]

/-! ### Section VIII: Numerical Results Benchmark Configuration and Verification (Eq. (46)) -/

/-- Azimuth angles $\boldsymbol{\theta} = [20, 45, 70]$ of the two target objects and one clutter
object in the Section VIII simulation benchmark (Eq. (46) of `arXiv:2205.08263v1`). -/
@[expose] def numResAzimuth : Fin (2 + 1) → ℝ := ![20, 45, 70]

/-- Elevation angles $\boldsymbol{\phi} = [40, 30, 85]$ of the two target objects and one clutter
object in the Section VIII simulation benchmark (Eq. (46) of `arXiv:2205.08263v1`). -/
@[expose] def numResElevation : Fin (2 + 1) → ℝ := ![40, 30, 85]

/-- Object distances $[r_1, r_2, r_3] = [1, 1, 0.5]$ in the near-clutter configuration of
Section VIII (line 521 of `arXiv:2205.08263v1`). -/
@[expose] noncomputable def numResNearClutterDist : Fin (2 + 1) → ℝ := ![1, 1, 1 / 2]

/-- Object distances $[r_1, r_2, r_3] = [1, 1, 2]$ in the far-clutter configuration of Section VIII
(line 521 of `arXiv:2205.08263v1`). -/
@[expose] def numResFarClutterDist : Fin (2 + 1) → ℝ := ![1, 1, 2]

/-- Free-space ($\gamma = 2$) path-loss profile $\nu_i = r_i^{-2}$ for the near-clutter benchmark
configuration of Section VIII. -/
@[expose] noncomputable def numResNearPathLoss (i : Fin (2 + 1)) : ℝ :=
  pathLoss (numResNearClutterDist i) 2

/-- Free-space ($\gamma = 2$) path-loss profile $\nu_i = r_i^{-2}$ for the far-clutter benchmark
configuration of Section VIII. -/
@[expose] noncomputable def numResFarPathLoss (i : Fin (2 + 1)) : ℝ :=
  pathLoss (numResFarClutterDist i) 2

/-- $2 \times 2$ uniform planar antenna array ($M = 2, M' = 2$, $4$ transmit antennas) steering
vectors for the Section VIII near-clutter benchmark configuration (lines 517–521, Eq. (46)). -/
@[expose] noncomputable def numResNearSteeringVec (i : Fin (2 + 1)) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  planarSteeringVec (numResNearPathLoss i) (numResAzimuth i) (numResElevation i)

/-- $2 \times 2$ uniform planar antenna array ($M = 2, M' = 2$, $4$ transmit antennas) steering
vectors for the Section VIII far-clutter benchmark configuration (lines 517–521, Eq. (46)). -/
@[expose] noncomputable def numResFarSteeringVec (i : Fin (2 + 1)) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  planarSteeringVec (numResFarPathLoss i) (numResAzimuth i) (numResElevation i)

/-- Sensor amplification factor $\alpha_{\max} = 2$ used in Section VIII (line 521 of
`arXiv:2205.08263v1`). -/
@[expose] def numResAlphaMax : ℝ := 2

/-- Sensor and fusion-center noise variance $\sigma_{\mathrm{fc}}^2 = \sigma_{n_k}^2 = 0.5$ used in
Section VIII (line 521 of `arXiv:2205.08263v1`). -/
@[expose] noncomputable def numResNoiseVar : ℝ := 1 / 2

/-- **Joint Intended-Domain Benchmark Verification Theorem** (Section VIII,
lines 517–521, Eq. (46) of `arXiv:2205.08263v1`): on the paper's two-target, single-clutter
($N^t = 2, N^c = 1$), $2 \times 2$ planar transmit array ($M = M' = 2$), $R = 10$-antenna fusion
center configuration with $\alpha_k = 2$, $\sigma_{\mathrm{fc}}^2 = \sigma_{n_k}^2 = 0.5$, and
initial reflection second moments $Q^{(0)}_i = 1$:
1. The near- and far-clutter path losses evaluate to $\nu_1 = \nu_2 = 1$,
   $\nu_{3,\mathrm{near}} = 4$, and $\nu_{3,\mathrm{far}} = 1/4$.
2. The planar steering vector squared norms equal $\|\mathbf{a}_1\|_2^2 = \|\mathbf{a}_2\|_2^2 = 4$,
   $\|\mathbf{a}_{3,\mathrm{near}}\|_2^2 = 16$, and $\|\mathbf{a}_{3,\mathrm{far}}\|_2^2 = 1$.
3. Both MRT transmit beamforming vectors have unit $\ell_2$-norm $\|\mathbf{u}_j\|_2 = 1$.
4. `totalNoiseCov`, `intPlusNoiseCov`, and `rxTotalCov` are strictly positive definite.
5. The MMSE receiver dominates both MRC and ZF in SINR across every target $j \in \mathcal{N}^t$. -/
theorem numRes_benchmark_verification {K : ℕ}
    (g : Fin (2 + 1) → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin 10))
    {p : Fin 2 → ℝ} (hp : ∀ j, 0 ≤ p j) :
    let α : Fin K → ℝ := fun _ ↦ numResAlphaMax
    let σ_sq_s : Fin K → ℝ := fun _ ↦ numResNoiseVar
    let Q : Fin (2 + 1) → ℝ := fun _ ↦ 1
    let δ_near : Fin (2 + 1) → ℝ :=
      paperIncidentPower numResNearPathLoss numResNearSteeringVec p
    let w : Fin (2 + 1) → EuclideanSpace ℂ (Fin K × Fin 10) :=
      fun i ↦ vmaciChannelVec α (g i) f
    (numResNearPathLoss 0 = 1 ∧ numResNearPathLoss 1 = 1 ∧
      numResNearPathLoss 2 = 4 ∧ numResFarPathLoss 2 = 1 / 4) ∧
    (‖numResNearSteeringVec 0‖ ^ 2 = 4 ∧ ‖numResNearSteeringVec 1‖ ^ 2 = 4 ∧
      ‖numResNearSteeringVec 2‖ ^ 2 = 16 ∧ ‖numResFarSteeringVec 2‖ ^ 2 = 1) ∧
    (∀ j : Fin 2, ‖mrtBeamVec (numResNearSteeringVec (Fin.castAdd 1 j))‖ = 1 ∧
      ‖mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 j))‖ = 1) ∧
    ((totalNoiseCov α σ_sq_s f numResNoiseVar).PosDef ∧
      (∀ i : Fin (2 + 1), (intPlusNoiseCov δ_near Q w α σ_sq_s f numResNoiseVar i).PosDef) ∧
      (rxTotalCov δ_near Q w α σ_sq_s f numResNoiseVar).PosDef) ∧
    (∀ j : Fin 2,
      let j' : Fin (2 + 1) := Fin.castAdd 1 j
      objectSinr δ_near Q w α σ_sq_s f numResNoiseVar j' (mrcCombiner α (g j') f) ≤
        objectSinr δ_near Q w α σ_sq_s f numResNoiseVar j'
          (mmseCombiner δ_near Q w α σ_sq_s f numResNoiseVar j') ∧
      objectSinr δ_near Q w α σ_sq_s f numResNoiseVar j' (zfCombinerVec w j') ≤
        objectSinr δ_near Q w α σ_sq_s f numResNoiseVar j'
          (mmseCombiner δ_near Q w α σ_sq_s f numResNoiseVar j')) := by
  intro α σ_sq_s Q δ_near w
  have hν0_near : numResNearPathLoss 0 = 1 := by simp [numResNearPathLoss, numResNearClutterDist]
  have hν1_near : numResNearPathLoss 1 = 1 := by simp [numResNearPathLoss, numResNearClutterDist]
  have hν2_near : numResNearPathLoss 2 = 4 := by
    change pathLoss (1 / 2 : ℝ) 2 = 4; rw [pathLoss_def]; norm_num
  have hν0_far : numResFarPathLoss 0 = 1 := by simp [numResFarPathLoss, numResFarClutterDist]
  have hν1_far : numResFarPathLoss 1 = 1 := by simp [numResFarPathLoss, numResFarClutterDist]
  have hν2_far : numResFarPathLoss 2 = 1 / 4 := by
    change pathLoss (2 : ℝ) 2 = 1 / 4; rw [pathLoss_def]; norm_num
  have hν_near_nonneg : ∀ i : Fin (2 + 1), 0 ≤ numResNearPathLoss i := by
    intro i; refine pathLoss_nonneg ?_ 2; fin_cases i <;> norm_num [numResNearClutterDist]
  have hδ_near : ∀ i : Fin (2 + 1), 0 ≤ δ_near i :=
    fun i ↦ paperIncidentPower_nonneg numResNearPathLoss numResNearSteeringVec p
      (hν_near_nonneg i) hp
  have hQ : ∀ i : Fin (2 + 1), 0 ≤ Q i := fun _ ↦ zero_le_one
  have hα : ∀ k : Fin K, 0 ≤ α k := fun _ ↦ by norm_num [α, numResAlphaMax]
  have hσ : ∀ k : Fin K, 0 ≤ σ_sq_s k := fun _ ↦ by norm_num [σ_sq_s, numResNoiseVar]
  have hfc : 0 < numResNoiseVar := by norm_num [numResNoiseVar]
  refine ⟨⟨hν0_near, hν1_near, hν2_near, hν2_far⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [numResNearSteeringVec, norm_sq_planarSteeringVec (by linarith), hν0_near]; norm_num
    · rw [numResNearSteeringVec, norm_sq_planarSteeringVec (by linarith), hν1_near]; norm_num
    · rw [numResNearSteeringVec, norm_sq_planarSteeringVec (by linarith), hν2_near]; norm_num
    · rw [numResFarSteeringVec, norm_sq_planarSteeringVec (by linarith), hν2_far]; norm_num
  · intro j; fin_cases j
    · exact ⟨norm_mrtBeamVec (planarSteeringVec_ne_zero zero_lt_two zero_lt_two
        (by change 0 < numResNearPathLoss 0; linarith) _ _),
        norm_mrtBeamVec (planarSteeringVec_ne_zero zero_lt_two zero_lt_two
          (by change 0 < numResFarPathLoss 0; linarith) _ _)⟩
    · exact ⟨norm_mrtBeamVec (planarSteeringVec_ne_zero zero_lt_two zero_lt_two
        (by change 0 < numResNearPathLoss 1; linarith) _ _),
        norm_mrtBeamVec (planarSteeringVec_ne_zero zero_lt_two zero_lt_two
          (by change 0 < numResFarPathLoss 1; linarith) _ _)⟩
  · exact ⟨totalNoiseCov_posDef hα hσ hfc f,
      fun i ↦ intPlusNoiseCov_posDef hδ_near hQ w hα hσ f hfc i,
      rxTotalCov_posDef hδ_near hQ w hα hσ f hfc⟩
  · intro j
    exact ⟨objectSinr_mrcCombiner_le_mmseCombiner hδ_near hQ w hα hσ _ f hfc _,
      objectSinr_zfCombinerVec_le_mmseCombiner hδ_near hQ w hα hσ f hfc _⟩

/-- **Full Intended-Domain Joint Non-Vacuity Theorem** (Sections II–VIII, Eq. (46) of
`arXiv:2205.08263v1`): instantiating the Section VIII far-clutter system ($N^t = 2, N^c = 1$,
$M = M' = 2$, $R = 10$, $K = 2$, distances $[1, 1, 2]$, $\alpha_{\max} = 2$, $\sigma^2 = 1/2$,
$Q_i = 1$) with all-nonzero channels $g = ![![1, 1], ![1, -1], ![1, i]]$, orthonormal
$\mathbf{f}_0 = \mathbf{e}_0, \mathbf{f}_1 = \mathbf{e}_1 \in \mathbb{C}^{10}$,
$p = [1, 1]$, $\alpha = [2, 2]$, $P_{\max} = 2$, and $\psi = [1, 1]$, we prove jointly:
1. `IsMrcJointFeasible` holds on `paperPowerGain numResFarPathLoss numResFarSteeringVec`.
2. `totalNoiseCov`, `intPlusNoiseCov`, and `rxTotalCov` are strictly positive definite.
3. The MMSE receiver dominates both MRC and ZF in SINR for both targets $j \in \mathcal{N}^t$.
4. `estimateSecondMoment` using `mrcCombiner` recovers $Q_j = 1$ from
   `postProcessedSecondMoment`. -/
theorem intended_domain_joint_nonvacuity :
    let g : Fin (2 + 1) → Fin 2 → ℂ := ![![1, 1], ![1, -1], ![1, Complex.I]]
    let f : Fin 2 → EuclideanSpace ℂ (Fin 10) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let p : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![2, 2]
    let σ_sq_s : Fin 2 → ℝ := fun _ ↦ numResNoiseVar
    let Q : Fin (2 + 1) → ℝ := fun _ ↦ 1
    let ψ : Fin 2 → ℝ := ![1, 1]
    let P_max : ℝ := 2
    let G : Fin (2 + 1) → Fin 2 → ℝ := paperPowerGain numResFarPathLoss numResFarSteeringVec
    let δ : Fin (2 + 1) → ℝ := linearIncidentPower G p
    let w : Fin (2 + 1) → EuclideanSpace ℂ (Fin 2 × Fin 10) :=
      fun i ↦ vmaciChannelVec α (g i) f
    IsMrcJointFeasible G Q ψ σ_sq_s g f numResNoiseVar P_max numResAlphaMax p α ∧
    ((totalNoiseCov α σ_sq_s f numResNoiseVar).PosDef ∧
      (∀ i : Fin (2 + 1), (intPlusNoiseCov δ Q w α σ_sq_s f numResNoiseVar i).PosDef) ∧
      (rxTotalCov δ Q w α σ_sq_s f numResNoiseVar).PosDef) ∧
    (∀ j : Fin 2,
      let j' : Fin (2 + 1) := Fin.castAdd 1 j
      objectSinr δ Q w α σ_sq_s f numResNoiseVar j' (mrcCombiner α (g j') f) ≤
        objectSinr δ Q w α σ_sq_s f numResNoiseVar j'
          (mmseCombiner δ Q w α σ_sq_s f numResNoiseVar j') ∧
      objectSinr δ Q w α σ_sq_s f numResNoiseVar j' (zfCombinerVec w j') ≤
        objectSinr δ Q w α σ_sq_s f numResNoiseVar j'
          (mmseCombiner δ Q w α σ_sq_s f numResNoiseVar j')) ∧
    (∀ j : Fin 2,
      let j' : Fin (2 + 1) := Fin.castAdd 1 j
      estimateSecondMoment δ Q w α σ_sq_s f numResNoiseVar j' (mrcCombiner α (g j') f)
          (postProcessedSecondMoment δ Q w α σ_sq_s f numResNoiseVar j'
            (mrcCombiner α (g j') f)) = 1) := by
  intro g f p α σ_sq_s Q ψ P_max G δ w
  have hν0 : numResFarPathLoss 0 = 1 := by simp [numResFarPathLoss, numResFarClutterDist]
  have hν1 : numResFarPathLoss 1 = 1 := by simp [numResFarPathLoss, numResFarClutterDist]
  have hν2 : numResFarPathLoss 2 = 1 / 4 := by
    change pathLoss (2 : ℝ) 2 = 1 / 4; rw [pathLoss_def]; norm_num
  have hν_nonneg : ∀ i : Fin (2 + 1), 0 ≤ numResFarPathLoss i := by
    intro i; refine pathLoss_nonneg ?_ 2; fin_cases i <;> norm_num [numResFarClutterDist]
  have hp_pos : ∀ m : Fin 2, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
  have hp_nonneg : ∀ m : Fin 2, 0 ≤ p m := fun m ↦ (hp_pos m).le
  have hα_pos : ∀ k : Fin 2, 0 < α k := fun k ↦ by fin_cases k <;> norm_num [α]
  have hα_nonneg : ∀ k : Fin 2, 0 ≤ α k := fun k ↦ (hα_pos k).le
  have hσ_nonneg : ∀ k : Fin 2, 0 ≤ σ_sq_s k := fun _ ↦ by norm_num [σ_sq_s, numResNoiseVar]
  have hfc : 0 < numResNoiseVar := by norm_num [numResNoiseVar]
  have hQ_nonneg : ∀ i : Fin (2 + 1), 0 ≤ Q i := fun _ ↦ zero_le_one
  have hδ_eq : δ = paperIncidentPower numResFarPathLoss numResFarSteeringVec p :=
    (paperIncidentPower_eq_linearIncidentPower numResFarPathLoss numResFarSteeringVec p).symm
  have hδ_nonneg : ∀ i : Fin (2 + 1), 0 ≤ δ i := fun i ↦ by
    rw [hδ_eq]; exact paperIncidentPower_nonneg _ _ p (hν_nonneg i) hp_nonneg
  have ha2_norm : ‖numResFarSteeringVec 2‖ ^ 2 = 1 := by
    rw [numResFarSteeringVec, norm_sq_planarSteeringVec (by linarith), hν2]; norm_num
  have hu_norm : ∀ i : Fin 2, ‖mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 i))‖ = 1 := by
    intro i; fin_cases i
    · exact norm_mrtBeamVec (planarSteeringVec_ne_zero zero_lt_two zero_lt_two
        (by change 0 < numResFarPathLoss 0; linarith) _ _)
    · exact norm_mrtBeamVec (planarSteeringVec_ne_zero zero_lt_two zero_lt_two
        (by change 0 < numResFarPathLoss 1; linarith) _ _)
  have hδ_target_ge : ∀ j : Fin 2, 4 ≤ δ (Fin.castAdd 1 j) := by
    intro j; rw [hδ_eq, paperIncidentPower_castAdd]
    have hνj : numResFarPathLoss (Fin.castAdd 1 j) = 1 := by fin_cases j <;> assumption
    have hpj : p j = 1 := by fin_cases j <;> simp [p]
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j,
        p i * ‖⟪numResFarSteeringVec (Fin.castAdd 1 j),
          mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 i))⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nonneg i) (sq_nonneg _)
    rw [hνj, hpj]; push_cast; linarith
  have hδ2_le : δ 2 ≤ 1 / 2 := by
    have h2 : (2 : Fin (2 + 1)) = Fin.natAdd 2 0 := rfl
    rw [h2, hδ_eq, paperIncidentPower_natAdd]
    change numResFarPathLoss 2 * ∑ i : Fin 2, p i * ‖⟪numResFarSteeringVec 2,
      mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 i))⟫_ℂ‖ ^ 2 ≤ 1 / 2
    have hterm_le (i : Fin 2) : p i * ‖⟪numResFarSteeringVec 2,
        mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 i))⟫_ℂ‖ ^ 2 ≤ 1 := by
      have hcs : ‖⟪numResFarSteeringVec 2,
          mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 i))⟫_ℂ‖ ^ 2 ≤
          (‖numResFarSteeringVec 2‖ *
            ‖mrtBeamVec (numResFarSteeringVec (Fin.castAdd 1 i))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      rw [hu_norm i, mul_pow, ha2_norm] at hcs
      have hpi : p i = 1 := by fin_cases i <;> simp [p]
      rw [hpi, one_mul]; linarith
    rw [Fin.sum_univ_two, hν2]; linarith [hterm_le 0, hterm_le 1]
  have hf_norm : ∀ k : Fin 2, ‖f k‖ = 1 := by
    intro k; fin_cases k <;> simp [f, EuclideanSpace.single, PiLp.norm_single]
  have hg_norm : ∀ (i : Fin (2 + 1)) (k : Fin 2), ‖g i k‖ ^ 2 = 1 := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [g]
  have hnorm_sub_I : ‖(2 : ℂ) - 2 * Complex.I‖ ^ 2 = 8 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hnorm_add_I : ‖(2 : ℂ) + 2 * Complex.I‖ ^ 2 = 8 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMrcJointFeasible_def]
    refine ⟨hp_pos, hα_pos, ?_, by rw [Fin.sum_univ_two]; norm_num [p, P_max],
      fun k ↦ by fin_cases k <;> norm_num [α, numResAlphaMax]⟩
    intro j
    rw [mrcSinr_def, mrcDesiredPower_def, mrcSensorNoisePower_def, mrcFcNoisePower_def,
      mrcInterferencePower_def]
    have hdes : δ (Fin.castAdd 1 j) * Q (Fin.castAdd 1 j) *
        (∑ k : Fin 2, α k * ‖g (Fin.castAdd 1 j) k‖ ^ 2 * ‖f k‖ ^ 2) ^ 2 =
        16 * δ (Fin.castAdd 1 j) := by
      rw [Fin.sum_univ_two, hg_norm, hg_norm, hf_norm 0, hf_norm 1]; simp [Q, α]; ring
    have hns : (∑ k : Fin 2,
        σ_sq_s k * α k ^ 2 * ‖g (Fin.castAdd 1 j) k‖ ^ 2 * ‖f k‖ ^ 4) = 4 := by
      rw [Fin.sum_univ_two, hg_norm, hg_norm, hf_norm 0, hf_norm 1]
      simp [σ_sq_s, α, numResNoiseVar]; norm_num
    have hnfc : numResNoiseVar *
        ∑ k : Fin 2, α k * ‖g (Fin.castAdd 1 j) k‖ ^ 2 * ‖f k‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_two, hg_norm, hg_norm, hf_norm 0, hf_norm 1]
      simp [α, numResNoiseVar]; norm_num
    have hint_eq : (∑ i ∈ Finset.univ.erase (Fin.castAdd 1 j), δ i * Q i *
        ‖∑ k : Fin 2, (α k : ℂ) * g (Fin.castAdd 1 j) k * star (g i k) *
          (‖f k‖ ^ 2 : ℂ)‖ ^ 2) = 8 * δ 2 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      fin_cases j
      · change δ 0 * Q 0 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 0 k * star (g 0 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 +
          δ 1 * Q 1 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 0 k * star (g 1 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 +
          δ 2 * Q 2 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 0 k * star (g 2 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 -
          δ 0 * Q 0 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 0 k * star (g 0 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 = 8 * δ 2
        have h01 : (∑ k : Fin 2, (α k : ℂ) * g 0 k * star (g 1 k) * (‖f k‖ ^ 2 : ℂ)) = 0 := by
          rw [Fin.sum_univ_two, hf_norm 0, hf_norm 1]; simp [α, g]
        have h02 : (∑ k : Fin 2, (α k : ℂ) * g 0 k * star (g 2 k) * (‖f k‖ ^ 2 : ℂ)) =
            2 - 2 * Complex.I := by
          rw [Fin.sum_univ_two, hf_norm 0, hf_norm 1]; simp [α, g]; ring
        rw [h01, h02, norm_zero, hnorm_sub_I]; simp [Q]; ring
      · change δ 0 * Q 0 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 1 k * star (g 0 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 +
          δ 1 * Q 1 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 1 k * star (g 1 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 +
          δ 2 * Q 2 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 1 k * star (g 2 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 -
          δ 1 * Q 1 *
            ‖∑ k : Fin 2, (α k : ℂ) * g 1 k * star (g 1 k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 = 8 * δ 2
        have h10 : (∑ k : Fin 2, (α k : ℂ) * g 1 k * star (g 0 k) * (‖f k‖ ^ 2 : ℂ)) = 0 := by
          rw [Fin.sum_univ_two, hf_norm 0, hf_norm 1]; simp [α, g]
        have h12 : (∑ k : Fin 2, (α k : ℂ) * g 1 k * star (g 2 k) * (‖f k‖ ^ 2 : ℂ)) =
            2 + 2 * Complex.I := by
          rw [Fin.sum_univ_two, hf_norm 0, hf_norm 1]; simp [α, g]
        rw [h10, h12, norm_zero, hnorm_add_I]; simp [Q]; ring
    change ψ j ≤ (δ (Fin.castAdd 1 j) * Q (Fin.castAdd 1 j) *
        (∑ k : Fin 2, α k * ‖g (Fin.castAdd 1 j) k‖ ^ 2 * ‖f k‖ ^ 2) ^ 2) /
      ((∑ i ∈ Finset.univ.erase (Fin.castAdd 1 j), δ i * Q i *
          ‖∑ k : Fin 2, (α k : ℂ) * g (Fin.castAdd 1 j) k * star (g i k) *
            (‖f k‖ ^ 2 : ℂ)‖ ^ 2) +
        (∑ k : Fin 2, σ_sq_s k * α k ^ 2 * ‖g (Fin.castAdd 1 j) k‖ ^ 2 * ‖f k‖ ^ 4) +
        numResNoiseVar * ∑ k : Fin 2, α k * ‖g (Fin.castAdd 1 j) k‖ ^ 2 * ‖f k‖ ^ 2)
    rw [hdes, hns, hnfc, hint_eq]
    have hψj : ψ j = 1 := by fin_cases j <;> simp [ψ]
    rw [hψj, le_div_iff₀ (by linarith [hδ_nonneg 2])]; linarith [hδ_target_ge j, hδ2_le]
  · exact ⟨totalNoiseCov_posDef hα_nonneg hσ_nonneg hfc f,
      fun i ↦ intPlusNoiseCov_posDef hδ_nonneg hQ_nonneg w hα_nonneg hσ_nonneg f hfc i,
      rxTotalCov_posDef hδ_nonneg hQ_nonneg w hα_nonneg hσ_nonneg f hfc⟩
  · intro j
    exact ⟨objectSinr_mrcCombiner_le_mmseCombiner hδ_nonneg hQ_nonneg w hα_nonneg hσ_nonneg _
        f hfc _,
      objectSinr_zfCombinerVec_le_mmseCombiner hδ_nonneg hQ_nonneg w hα_nonneg hσ_nonneg
        f hfc _⟩
  · intro j; dsimp only
    have hδj_ne : δ (Fin.castAdd 1 j) ≠ 0 := by linarith [hδ_target_ge j]
    have hproj_ne : ⟪mrcCombiner α (g (Fin.castAdd 1 j)) f, w (Fin.castAdd 1 j)⟫_ℂ ≠ 0 := by
      rw [mrcCombiner_def]; change ⟪w (Fin.castAdd 1 j), w (Fin.castAdd 1 j)⟫_ℂ ≠ 0
      have hwnorm : ‖w (Fin.castAdd 1 j)‖ ^ 2 = 4 := by
        dsimp [w]; rw [norm_sq_vmaciChannelVec hα_nonneg, Fin.sum_univ_two, hg_norm, hg_norm,
          hf_norm 0, hf_norm 1]; norm_num [α]
      refine inner_self_ne_zero.mpr fun h ↦ ?_
      rw [h, norm_zero] at hwnorm; norm_num at hwnorm
    exact estimateSecondMoment_postProcessedSecondMoment δ Q w α σ_sq_s f numResNoiseVar
      hδj_ne hproj_ne

end Papers.arxiv_2205_08263
