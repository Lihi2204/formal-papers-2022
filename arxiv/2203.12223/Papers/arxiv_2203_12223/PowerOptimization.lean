module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_12223.ObjectiveTransform
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transmit Power Optimization, Active Element Scaling, and Numerical Setup

This file formalizes Section III-D, Remark 1 (Section III-C2), and Section IV of Jinsong Hu,
Xiaoqiang Shi, Youjia Chen, Tiesong Zhao, and Feng Shu, *"Hybrid Relay-Reflecting Intelligent
Surface-Aided Covert Communications"*, arXiv:2203.12223 (v2), under standard Lean axioms.

## Main declarations

* `hasDerivAt_klDivergenceD01`, `deriv_klDivergenceD01`, `deriv_klDivergenceD01_pos`,
  `continuousOn_klDivergenceD01`, `strictMonoOn_klDivergenceD01`, and
  `monotoneOn_klDivergenceD01`: derivative, continuity, and monotonicity of the Kullback-Leibler
  divergence $\mathcal{D}_{01}(L, \gamma_w)$ with respect to Willie's SINR $\gamma_w$.
* `willieKLDivergenceDeriv`, `hasDerivAt_willieKLDivergence`, `deriv_willieKLDivergence`,
  `willieKLDivergenceDeriv_fin_one`, `deriv_willieKLDivergence_fin_one`,
  `willieKLDivergenceDeriv_pos`, `deriv_willieKLDivergence_pos`,
  `monotoneOn_willieKLDivergence`, and `strictMonoOn_willieKLDivergence`: derivative and strict
  monotonicity of $\mathcal{D}_{01}$ with respect to Alice's transmit power $P_a$, together with
  the single-antenna specialization $N_w = 1$.
* `existsUnique_klDivergenceD01_eq`, `existsUnique_willieKLDivergence_eq_two_mul_sq`,
  `covertPowerThreshold`, `optimalTransmitPower`, `relayPowerMaxTransmitPower`,
  `optimalTransmitPowerWithRelayBudget`, `willieKLDivergence_covertPowerThreshold`,
  `willieKLDivergence_le_two_mul_sq_iff`, `isFeasibleP1_iff_le_optimalTransmitPower`,
  `isFeasibleP1WithRelayBudget_iff_le_optimalTransmitPower`,
  `isFeasibleP1WithRelayBudget_optimalTransmitPower`, `le_apply_optimalTransmitPower_of_monotoneOn`,
  `bobCovertRate_monotoneOn`, `bobCovertRate_le_optimalTransmitPower`,
  `bobCovertRate_le_optimalTransmitPowerWithRelayBudget`, `bobCovertRate_fin_one_monotoneOn`, and
  `bobCovertRate_le_optimalTransmitPower_fin_one`: unique solution $P_a^*$ to
  $\mathcal{D}_{01}(P_a^*) = 2\epsilon^2$, feasibility equivalences for `IsFeasibleP1` and
  `IsFeasibleP1WithRelayBudget`, and optimality of the closed-form transmit power for fixed HR-RIS
  coefficients $(\mathbb{Q}, \beta, \mu)$ and general multi-antenna Bob covert rate.
* `errata_eq28_matrix_deriv_counterexample` and
  `errata_line388_threshold_exceeds_budget_counterexample`: counterexamples showing Eq. (28)
  omits determinant bars for $N_w \ge 2$ and line 388's $P_a^*$ can exceed $P_a^{\mathrm{max}}$
  (line 390 and `(P1)`/`(P2)`/`(P3)` discrepancy notes appear in `CoordinateSweep.lean`).
* `equalShareBetaNorm`, `equalShareBetaNorm_strictAntiOn`, `equalShareBetaNorm_lt_one_iff`,
  `exists_activeCount_equalShareBetaNorm_lt_one`, `relayTransmitPower_psiMatrix_equalShareBetaNorm`,
  `remark1_passive_outperforms_active_of_limited_budget`, and
  `remark1_smaller_activeCount_outperforms_larger`: decrease of equal-share active relay
  amplitude $|\beta_n|$ in the active element count $K$ and covert-rate degradation under a
  limited relay power budget $P_r^{\mathrm{max}}$ (Remark 1).
* `pathLoss`, `aliceCoord`, `hrrisCoord`, `bobCoord`, `willieCoord`, `nodeDist`, `alphaAR`,
  `alphaRB`, `alphaAB`, `alphaAW`, `alphaRW`, and link-distance positivity lemmas:
  distance-dependent path-loss model and 2D node geometry for the numerical evaluation.

## Source correspondence

* Section III-D, lines 376–390, Corollary 1 and Equation (28): `hasDerivAt_klDivergenceD01`,
  `deriv_klDivergenceD01`, `strictMonoOn_klDivergenceD01`, `willieKLDivergenceDeriv`,
  `hasDerivAt_willieKLDivergence`, `deriv_willieKLDivergence`, `willieKLDivergenceDeriv_fin_one`,
  `deriv_willieKLDivergence_fin_one`, `willieKLDivergenceDeriv_pos`,
  `deriv_willieKLDivergence_pos`, `monotoneOn_willieKLDivergence`,
  `strictMonoOn_willieKLDivergence`, `existsUnique_willieKLDivergence_eq_two_mul_sq`,
  `covertPowerThreshold`, `optimalTransmitPower`, `relayPowerMaxTransmitPower`,
  `optimalTransmitPowerWithRelayBudget`, `isFeasibleP1_iff_le_optimalTransmitPower`,
  `isFeasibleP1WithRelayBudget_iff_le_optimalTransmitPower`,
  `isFeasibleP1WithRelayBudget_optimalTransmitPower`, `le_apply_optimalTransmitPower_of_monotoneOn`,
  `bobCovertRate_monotoneOn`, `bobCovertRate_le_optimalTransmitPower`,
  `bobCovertRate_le_optimalTransmitPowerWithRelayBudget`,
  `bobCovertRate_le_optimalTransmitPower_fin_one`.
* Section III-C2, lines 373–375, Remark 1: `equalShareBetaNorm`, `equalShareBetaNorm_strictAntiOn`,
  `equalShareBetaNorm_lt_one_iff`, `exists_activeCount_equalShareBetaNorm_lt_one`,
  `relayTransmitPower_psiMatrix_equalShareBetaNorm`,
  `remark1_passive_outperforms_active_of_limited_budget`,
  `remark1_smaller_activeCount_outperforms_larger`.
* Section IV, lines 391–403: `pathLoss`, `pathLoss_pos`, `pathLoss_one`,
  `pathLoss_strictMono_dist`, `pathLoss_strictMono_exp`, `aliceCoord`, `hrrisCoord`, `bobCoord`,
  `willieCoord`, `nodeDist`, `alphaAR`, `alphaRB`, `alphaAB`, `alphaAW`, `alphaRW`, and distance
  positivity theorems.

## Formalization notes

* Equation (28), line 384 omits determinant bars on $\mathbf{U}_w$ and
  $\mathbf{M} = \mathbf{I}_{N_w} + \mathbf{H}_{rw}\mathbf{\Psi}\mathbf{\Psi}^H\mathbf{H}_{rw}^H$,
  writing matrix expressions rather than the real scalar derivative
  $L P_a |\mathbf{U}_w|^2 / (\sigma_w^2 |\mathbf{M}| + P_a |\mathbf{U}_w|)^2$ obtained by
  differentiating $\mathcal{D}_{01}$ with $\gamma_w = |\mathbf{U}_w| P_a / (|\mathbf{M}|
  \sigma_w^2)$; for a single-antenna warden ($N_w = 1$), the $1 \times 1$ matrix entries coincide
  with the determinants (`willieKLDivergenceDeriv_fin_one`), whereas for $N_w \ge 2$ the literal
  matrix entries and trace differ from $\frac{\partial \mathcal{D}_{01}}{\partial P_a}$
  (`errata_eq28_matrix_deriv_counterexample`). Strict positivity (`> 0`) in Equation (28) also
  requires $L > 0$, $P_a > 0$, and $|\mathbf{U}_w| > 0$.
* Section III-D, lines 388–390 states that solving $\mathcal{D}_{01} = 2\epsilon^2$ gives the
  optimal power $P_a^*$ and claims it is globally optimal because $P_a$ does not affect the
  optimization of $\mathbf{\Theta}$; however $P_a^*$ can exceed $P_a^{\mathrm{max}}$
  (`errata_line388_threshold_exceeds_budget_counterexample`), while the omitted
  $P_r \le P_r^{\mathrm{max}}$ constraint in `(P1)`/`(P2)` and line 390's coupling/global
  optimality failures are formalized in `CoordinateSweep.lean`. -/

@[expose] public section

namespace Papers.arxiv_2203_12223

open Matrix Complex
open scoped Matrix ComplexOrder

variable {N N_a N_b N_w : ℕ}

/-! ### Calculus and Monotonicity of $\mathcal{D}_{01}$ in $\gamma_w$ -/

/-- Derivative of $\mathcal{D}_{01}(L, \gamma_w) = L (\ln(1 + \gamma_w) - \gamma_w /
(1 + \gamma_w))$ with respect to $\gamma_w > -1$. -/
theorem hasDerivAt_klDivergenceD01 {L γ_w : ℝ} (hγ : -1 < γ_w) :
    HasDerivAt (klDivergenceD01 L) (L * (γ_w / (1 + γ_w) ^ 2)) γ_w := by
  have hfn : klDivergenceD01 L = fun x ↦ L * (Real.log (1 + x) - x / (1 + x)) := by
    funext x; rw [klDivergenceD01_def]
  rw [hfn]
  have h1 : 0 < 1 + γ_w := by linarith
  have hne : 1 + γ_w ≠ 0 := h1.ne'
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 γ_w := (hasDerivAt_id γ_w).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + γ_w)) γ_w := by
    simpa using hadd.log hne
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 + x))
      ((1 * (1 + γ_w) - γ_w * 1) / (1 + γ_w) ^ 2) γ_w :=
    (hasDerivAt_id γ_w).div hadd hne
  have hcomb := (hlog.sub hdiv).const_mul L
  convert hcomb using 1
  field_simp [hne]
  ring

/-- `deriv` formula for $\mathcal{D}_{01}(L, \gamma_w)$ at any $\gamma_w > -1$. -/
theorem deriv_klDivergenceD01 {L γ_w : ℝ} (hγ : -1 < γ_w) :
    deriv (klDivergenceD01 L) γ_w = L * (γ_w / (1 + γ_w) ^ 2) :=
  (hasDerivAt_klDivergenceD01 hγ).deriv

/-- Strict positivity of $\frac{\partial \mathcal{D}_{01}}{\partial \gamma_w}$ for $L > 0$ and
$\gamma_w > 0$. -/
theorem deriv_klDivergenceD01_pos {L γ_w : ℝ} (hL : 0 < L) (hγ : 0 < γ_w) :
    0 < deriv (klDivergenceD01 L) γ_w := by
  rw [deriv_klDivergenceD01 (by linarith)]; positivity

/-- Continuity of $\mathcal{D}_{01}(L, \cdot)$ on $(-1, \infty)$. -/
theorem continuousOn_klDivergenceD01_Ioi (L : ℝ) :
    ContinuousOn (klDivergenceD01 L) (Set.Ioi (-1)) := by
  have hfn : klDivergenceD01 L = fun x ↦ L * (Real.log (1 + x) - x / (1 + x)) := by
    funext x; rw [klDivergenceD01_def]
  rw [hfn]
  have hadd : ContinuousOn (fun x : ℝ ↦ 1 + x) (Set.Ioi (-1)) :=
    continuousOn_const.add continuousOn_id
  have hne : ∀ x ∈ Set.Ioi (-1 : ℝ), (1 : ℝ) + x ≠ 0 := fun x (hx : -1 < x) ↦ by linarith
  exact continuousOn_const.mul ((hadd.log hne).sub (continuousOn_id.div hadd hne))

/-- Continuity of $\mathcal{D}_{01}(L, \cdot)$ on $[0, \infty)$. -/
theorem continuousOn_klDivergenceD01 (L : ℝ) :
    ContinuousOn (klDivergenceD01 L) (Set.Ici 0) :=
  (continuousOn_klDivergenceD01_Ioi L).mono fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx

/-- Strict monotonicity of $\mathcal{D}_{01}(L, \cdot)$ on $[0, \infty)$ for $L > 0$. -/
theorem strictMonoOn_klDivergenceD01 {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (klDivergenceD01 L) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_klDivergenceD01 L) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_klDivergenceD01_pos hL hx

/-- Monotonicity of $\mathcal{D}_{01}(L, \cdot)$ on $[0, \infty)$ for $L \ge 0$. -/
theorem monotoneOn_klDivergenceD01 {L : ℝ} (hL : 0 ≤ L) :
    MonotoneOn (klDivergenceD01 L) (Set.Ici 0) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · intro x _ y _ _; simp [klDivergenceD01_zero_left]
  · exact (strictMonoOn_klDivergenceD01 hL_pos).monotoneOn

/-! ### Derivative and Monotonicity of $\mathcal{D}_{01}$ with Respect to $P_a$ -/

/-- Explicit scalar formula for the partial derivative
$\frac{\partial \mathcal{D}_{01}}{\partial P_a} =
L \frac{P_a |\mathbf{U}_w|^2}{(\sigma_w^2 |\mathbf{M}| + P_a |\mathbf{U}_w|)^2}$. -/
noncomputable def willieKLDivergenceDeriv (L P_a σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : ℝ :=
  L * (P_a * (willieSignalCov H_rw Θ H_ar H_aw).det.re ^ 2 /
    (σ_w_sq * (willieNoiseCov H_rw Ψ).det.re +
      P_a * (willieSignalCov H_rw Θ H_ar H_aw).det.re) ^ 2)

theorem willieKLDivergenceDeriv_def (L P_a σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieKLDivergenceDeriv L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      L * (P_a * (willieSignalCov H_rw Θ H_ar H_aw).det.re ^ 2 /
        (σ_w_sq * (willieNoiseCov H_rw Ψ).det.re +
          P_a * (willieSignalCov H_rw Θ H_ar H_aw).det.re) ^ 2) := rfl

@[simp] theorem willieKLDivergenceDeriv_zero_power (L σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieKLDivergenceDeriv L 0 σ_w_sq H_rw Θ Ψ H_ar H_aw = 0 := by
  simp [willieKLDivergenceDeriv]

@[simp] theorem willieKLDivergenceDeriv_zero_left (P_a σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieKLDivergenceDeriv 0 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw = 0 := by
  simp [willieKLDivergenceDeriv]

private theorem hasDerivAt_willieSINR (σ_w_sq P_a : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    HasDerivAt (fun x ↦ willieSINR x σ_w_sq H_rw Θ Ψ H_ar H_aw)
      ((willieSignalCov H_rw Θ H_ar H_aw).det.re /
        ((willieNoiseCov H_rw Ψ).det.re * σ_w_sq)) P_a := by
  have hfn : (fun x ↦ willieSINR x σ_w_sq H_rw Θ Ψ H_ar H_aw) =
      fun x ↦ ((willieSignalCov H_rw Θ H_ar H_aw).det.re /
        ((willieNoiseCov H_rw Ψ).det.re * σ_w_sq)) * x := by
    funext x; rw [willieSINR_def]; ring
  rw [hfn]
  simpa using (hasDerivAt_id P_a).const_mul _

/-- Derivative of Willie's KL divergence $\mathcal{D}_{01}$ with respect to Alice's transmit
power $P_a \ge 0$ when $\sigma_w^2 > 0$. -/
theorem hasDerivAt_willieKLDivergence {L P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    HasDerivAt (fun x ↦ willieKLDivergence L x σ_w_sq H_rw Θ Ψ H_ar H_aw)
      (willieKLDivergenceDeriv L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a := by
  have hfn : (fun x ↦ willieKLDivergence L x σ_w_sq H_rw Θ Ψ H_ar H_aw) =
      fun x ↦ klDivergenceD01 L (willieSINR x σ_w_sq H_rw Θ Ψ H_ar H_aw) := by
    funext x; rw [willieKLDivergence_def]
  rw [hfn]
  have hγ_nonneg : 0 ≤ willieSINR P_a σ_w_sq H_rw Θ Ψ H_ar H_aw :=
    willieSINR_nonneg hPa hσ H_rw Θ Ψ H_ar H_aw
  have hcomp := (hasDerivAt_klDivergenceD01 (L := L) (by linarith)).comp P_a
    (hasDerivAt_willieSINR σ_w_sq P_a H_rw Θ Ψ H_ar H_aw)
  refine hcomp.congr_deriv ?_
  rw [willieKLDivergenceDeriv_def, willieSINR_def]
  set u := (willieSignalCov H_rw Θ H_ar H_aw).det.re
  set m := (willieNoiseCov H_rw Ψ).det.re
  have hu : 0 ≤ u := re_det_willieSignalCov_nonneg H_rw Θ H_ar H_aw
  have hm : 0 < m := re_det_willieNoiseCov_pos H_rw Ψ
  have hmσ : m * σ_w_sq ≠ 0 := (mul_pos hm hσ).ne'
  have hden : σ_w_sq * m + P_a * u ≠ 0 := by positivity
  field_simp [hmσ, hden]

/-- `deriv` formula for Willie's KL divergence $\mathcal{D}_{01}$ with respect to $P_a \ge 0$ when
$\sigma_w^2 > 0$. -/
theorem deriv_willieKLDivergence {L P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    deriv (fun x ↦ willieKLDivergence L x σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a =
      willieKLDivergenceDeriv L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw :=
  (hasDerivAt_willieKLDivergence hPa hσ H_rw Θ Ψ H_ar H_aw).deriv

/-- Single-antenna warden ($N_w = 1$) specialization of the derivative formula for
$\frac{\partial \mathcal{D}_{01}}{\partial P_a}$. -/
theorem willieKLDivergenceDeriv_fin_one (L P_a σ_w_sq : ℝ)
    (H_rw : Matrix (Fin 1) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin 1) (Fin N_a) ℂ) :
    willieKLDivergenceDeriv L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      L * (P_a * ((willieSignalCov H_rw Θ H_ar H_aw *
        (willieSignalCov H_rw Θ H_ar H_aw)ᴴ) 0 0).re /
        (σ_w_sq * (((1 : Matrix (Fin 1) (Fin 1) ℂ) + H_rw * Ψ * Ψᴴ * H_rwᴴ) 0 0).re +
          P_a * (willieSignalCov H_rw Θ H_ar H_aw 0 0).re) ^ 2) := by
  let U := willieSignalCov H_rw Θ H_ar H_aw
  have hU_herm : U.IsHermitian := isHermitian_willieSignalCov H_rw Θ H_ar H_aw
  have hU_conj : (Uᴴ) 0 0 = U 0 0 := by simpa using congrArg (fun M ↦ M 0 0) hU_herm.eq
  have hU_im : (U 0 0).im = 0 := by
    have hconj_im : (star (U 0 0)).im = (U 0 0).im := congrArg Complex.im hU_conj
    simp only [RCLike.star_def, Complex.conj_im] at hconj_im
    linarith
  have hUU : ((U * Uᴴ) 0 0).re = (U 0 0).re ^ 2 := by
    change ((∑ j : Fin 1, U 0 j * Uᴴ j 0)).re = (U 0 0).re ^ 2
    rw [Fin.sum_univ_one, hU_conj, Complex.mul_re, hU_im]
    ring
  have hU_det : U.det.re = (U 0 0).re := by rw [Matrix.det_fin_one]
  have hM_det : (willieNoiseCov H_rw Ψ).det.re =
      (((1 : Matrix (Fin 1) (Fin 1) ℂ) + H_rw * Ψ * Ψᴴ * H_rwᴴ) 0 0).re := by
    rw [willieNoiseCov_eq, Matrix.det_fin_one]
  rw [willieKLDivergenceDeriv_def, hM_det]
  change L * (P_a * U.det.re ^ 2 /
      (σ_w_sq * (((1 : Matrix (Fin 1) (Fin 1) ℂ) + H_rw * Ψ * Ψᴴ * H_rwᴴ) 0 0).re +
        P_a * U.det.re) ^ 2) =
    L * (P_a * ((U * Uᴴ) 0 0).re /
      (σ_w_sq * (((1 : Matrix (Fin 1) (Fin 1) ℂ) + H_rw * Ψ * Ψᴴ * H_rwᴴ) 0 0).re +
        P_a * (U 0 0).re) ^ 2)
  rw [hU_det, hUU]

/-- Single-antenna warden ($N_w = 1$) `deriv` specialization of $\frac{\partial
\mathcal{D}_{01}}{\partial P_a}$ for $P_a \ge 0$ and $\sigma_w^2 > 0$. -/
theorem deriv_willieKLDivergence_fin_one {L P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin 1) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin 1) (Fin N_a) ℂ) :
    deriv (fun x ↦ willieKLDivergence L x σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a =
      L * (P_a * ((willieSignalCov H_rw Θ H_ar H_aw *
        (willieSignalCov H_rw Θ H_ar H_aw)ᴴ) 0 0).re /
        (σ_w_sq * (((1 : Matrix (Fin 1) (Fin 1) ℂ) + H_rw * Ψ * Ψᴴ * H_rwᴴ) 0 0).re +
          P_a * (willieSignalCov H_rw Θ H_ar H_aw 0 0).re) ^ 2) := by
  rw [deriv_willieKLDivergence hPa hσ, willieKLDivergenceDeriv_fin_one]

/-- Strict positivity of `willieKLDivergenceDeriv` when $L > 0$, $P_a > 0$, $\sigma_w^2 > 0$, and
$|\mathbf{U}_w| > 0$. -/
theorem willieKLDivergenceDeriv_pos {L P_a σ_w_sq : ℝ} (hL : 0 < L) (hPa : 0 < P_a)
    (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) :
    0 < willieKLDivergenceDeriv L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw := by
  rw [willieKLDivergenceDeriv_def]
  have hm : 0 < (willieNoiseCov H_rw Ψ).det.re := re_det_willieNoiseCov_pos H_rw Ψ
  positivity

/-- Strict positivity of $\frac{\partial \mathcal{D}_{01}}{\partial P_a}$ when $L > 0$,
$P_a > 0$, $\sigma_w^2 > 0$, and $|\mathbf{U}_w| > 0$. -/
theorem deriv_willieKLDivergence_pos {L P_a σ_w_sq : ℝ} (hL : 0 < L) (hPa : 0 < P_a)
    (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) :
    0 < deriv (fun x ↦ willieKLDivergence L x σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a := by
  rw [deriv_willieKLDivergence hPa.le hσ]
  exact willieKLDivergenceDeriv_pos hL hPa hσ H_rw Θ Ψ H_ar H_aw hU

/-- Counterexample showing that for a multi-antenna warden ($N_w = 2$), under integer blocklength
$L > 0$ and all Section II standing hypotheses, the literal matrix expression
$L P_a \mathbf{U}_w \mathbf{U}_w^H (\sigma_w^2 \mathbf{M} + P_a \mathbf{U}_w)^{-2}$ in
Equation (28) (line 384) differs in both its trace and diagonal entries from the real scalar
derivative $\frac{\partial \mathcal{D}_{01}}{\partial P_a}$. -/
theorem errata_eq28_matrix_deriv_counterexample :
    ∃ (Q : Finset (Fin 2)) (P_a σ_w_sq : ℝ) (L : ℕ) (H_rw : Matrix (Fin 2) (Fin 2) ℂ)
      (H_ar : Matrix (Fin 2) (Fin 2) ℂ) (H_aw : Matrix (Fin 2) (Fin 2) ℂ)
      (β : Fin 2 → ℂ) (μ : Fin 2 → ℝ),
      1 ≤ activeCount Q ∧ activeCount Q ≤ 2 ∧
      0 < P_a ∧ 0 < σ_w_sq ∧ 0 < (L : ℝ) ∧ HasUnitPassiveModulus Q β ∧
      (∀ i : Fin 2, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      let Θ := thetaMatrix Q β μ; let Ψ := psiMatrix Q β μ
      let U_w := willieSignalCov H_rw Θ H_ar H_aw; let M := willieNoiseCov H_rw Ψ
      let derivMat : Matrix (Fin 2) (Fin 2) ℂ :=
        (((L : ℝ) * P_a : ℝ) : ℂ) • (U_w * U_wᴴ * (((σ_w_sq : ℂ) • M + (P_a : ℂ) • U_w) ^ 2)⁻¹)
      0 < U_w.det.re ∧
      (derivMat 0 0).re ≠
        deriv (fun x ↦ willieKLDivergence (L : ℝ) x σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a ∧
      derivMat.trace.re ≠
        deriv (fun x ↦ willieKLDivergence (L : ℝ) x σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a := by
  let d_rw : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let d_aw : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 2
  let H_rw : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d_rw
  let H_ar : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H_aw : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d_aw
  let β0 : Fin 2 → ℂ := fun _ ↦ 1; let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  have hH_rw : H_rw ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rw, d_rw] at this
  have hH_aw : H_aw ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_aw, d_aw] at this
  refine ⟨{0}, 1, 1, 1, H_rw, H_ar, H_aw, β0, μ0,
    by simp [activeCount_def], by simp [activeCount_def],
    zero_lt_one, zero_lt_one, by norm_num,
    hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one),
    fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩, hH_rw, one_ne_zero, hH_aw, ?_⟩
  dsimp only
  simp only [Nat.cast_one]
  have hΘ : thetaMatrix ({0} : Finset (Fin 2)) β0 μ0 = 1 := by
    rw [thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [β0, μ0])
  have hΨ : psiMatrix ({0} : Finset (Fin 2)) β0 μ0 = Matrix.diagonal d_rw := by
    rw [psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [β0, μ0, d_rw])
  have hU_eq : willieSignalCov H_rw (thetaMatrix ({0} : Finset (Fin 2)) β0 μ0) H_ar H_aw =
      Matrix.diagonal (fun _ : Fin 2 ↦ (4 : ℂ)) := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ]
    have heff : H_rw * 1 * H_ar + H_aw = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H_rw, H_ar, H_aw, d_rw, d_aw]; norm_num
    rw [heff, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ ↦ by norm_num)
  have hM_eq : willieNoiseCov H_rw (psiMatrix ({0} : Finset (Fin 2)) β0 μ0) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1) := by
    rw [willieNoiseCov_def, hΨ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_rw, d_rw]; norm_num
  have hU_det : (willieSignalCov H_rw (thetaMatrix ({0} : Finset (Fin 2)) β0 μ0) H_ar H_aw).det.re =
      16 := by
    rw [hU_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hM_det : (willieNoiseCov H_rw (psiMatrix ({0} : Finset (Fin 2)) β0 μ0)).det.re = 2 := by
    rw [hM_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hderiv : deriv (fun x ↦ willieKLDivergence 1 x 1 H_rw
      (thetaMatrix ({0} : Finset (Fin 2)) β0 μ0) (psiMatrix ({0} : Finset (Fin 2)) β0 μ0)
      H_ar H_aw) 1 = 64 / 81 := by
    rw [deriv_willieKLDivergence zero_le_one zero_lt_one, willieKLDivergenceDeriv_def,
      hU_det, hM_det]
    norm_num
  let U0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ : Fin 2 ↦ (4 : ℂ))
  let M0 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℂ) else 1)
  have hmat : ((1 * 1 : ℝ) : ℂ) • (U0 * U0ᴴ * (((1 : ℂ) • M0 + (1 : ℂ) • U0) ^ 2)⁻¹) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (16 : ℂ) / 36 else 16 / 25) := by
    have hsum : (1 : ℂ) • M0 + (1 : ℂ) • U0 =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (6 : ℂ) else 5) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M0, U0] <;> norm_num
    have hsq : (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (6 : ℂ) else 5)) ^ 2 =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (36 : ℂ) else 25) := by
      rw [sq, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> norm_num)
    have hinv : (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (36 : ℂ) else 25))⁻¹ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (36 : ℂ)⁻¹ else 25⁻¹) := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsum, hsq, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U0] <;> norm_num
  rw [hU_eq, hM_eq]
  change 0 < (U0.det).re ∧
    ((((1 * 1 : ℝ) : ℂ) • (U0 * U0ᴴ * (((1 : ℂ) • M0 + (1 : ℂ) • U0) ^ 2)⁻¹)) 0 0).re ≠ _ ∧
    ((((1 * 1 : ℝ) : ℂ) • (U0 * U0ᴴ * (((1 : ℂ) • M0 + (1 : ℂ) • U0) ^ 2)⁻¹)).trace).re ≠ _
  rw [hmat, hderiv]
  refine ⟨by simp [U0]; norm_num, ?_, ?_⟩
  · simp; norm_num
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

/-- Monotonicity of Willie's KL divergence $\mathcal{D}_{01}$ in $P_a \in [0, \infty)$ for
$L \ge 0$ and $\sigma_w^2 > 0$. -/
theorem monotoneOn_willieKLDivergence {L σ_w_sq : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    MonotoneOn (fun P_a ↦ willieKLDivergence L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [willieKLDivergence_def, willieKLDivergence_def]
  refine monotoneOn_klDivergenceD01 hL (willieSINR_nonneg hx hσ H_rw Θ Ψ H_ar H_aw)
    (willieSINR_nonneg hy hσ H_rw Θ Ψ H_ar H_aw) ?_
  rw [willieSINR_def, willieSINR_def]
  have hu : 0 ≤ (willieSignalCov H_rw Θ H_ar H_aw).det.re :=
    re_det_willieSignalCov_nonneg H_rw Θ H_ar H_aw
  have hm : 0 < (willieNoiseCov H_rw Ψ).det.re := re_det_willieNoiseCov_pos H_rw Ψ
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hu) (mul_pos hm hσ).le

/-- Strict monotonicity of Willie's KL divergence $\mathcal{D}_{01}$ in $P_a \in [0, \infty)$ for
$L > 0$, $\sigma_w^2 > 0$, and $|\mathbf{U}_w| > 0$. -/
theorem strictMonoOn_willieKLDivergence {L σ_w_sq : ℝ} (hL : 0 < L) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) :
    StrictMonoOn (fun P_a ↦ willieKLDivergence L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [willieKLDivergence_def, willieKLDivergence_def]
  refine strictMonoOn_klDivergenceD01 hL (willieSINR_nonneg hx hσ H_rw Θ Ψ H_ar H_aw)
    (willieSINR_nonneg hy hσ H_rw Θ Ψ H_ar H_aw) ?_
  rw [willieSINR_def, willieSINR_def]
  have hm : 0 < (willieNoiseCov H_rw Ψ).det.re := re_det_willieNoiseCov_pos H_rw Ψ
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hU) (mul_pos hm hσ)

/-! ### Optimal Alice Transmit Power $P_a^*$ Solving $\mathcal{D}_{01}(P_a^*) = 2\epsilon^2$ -/

/-- For any $L > 0$ and any target value $t \ge 0$, there exists a unique SINR
$\gamma^* \ge 0$ solving $\mathcal{D}_{01}(L, \gamma^*) = t$. -/
theorem existsUnique_klDivergenceD01_eq {L target : ℝ} (hL : 0 < L) (ht : 0 ≤ target) :
    ∃! γ_star : ℝ, 0 ≤ γ_star ∧ klDivergenceD01 L γ_star = target := by
  let B : ℝ := Real.exp (target / L + 1)
  have hB_pos : 0 < B := Real.exp_pos _
  have h1B : B < 1 + B := lt_one_add B
  have hlog : target / L + 1 < Real.log (1 + B) := by
    rw [← Real.log_exp (target / L + 1)]
    exact Real.log_lt_log hB_pos h1B
  have hfrac : B / (1 + B) < 1 := (div_lt_one (by linarith)).mpr h1B
  have hdiff : target / L < Real.log (1 + B) - B / (1 + B) := by linarith
  have hB_ge : target ≤ klDivergenceD01 L B := by
    rw [klDivergenceD01_def]
    have hmul : target < L * (Real.log (1 + B) - B / (1 + B)) := by
      calc target = L * (target / L) := (mul_div_cancel₀ target hL.ne').symm
        _ < L * (Real.log (1 + B) - B / (1 + B)) := mul_lt_mul_of_pos_left hdiff hL
    exact hmul.le
  have hmem : target ∈ Set.Icc (klDivergenceD01 L 0) (klDivergenceD01 L B) := by
    rw [klDivergenceD01_zero]; exact ⟨ht, hB_ge⟩
  have hcont : ContinuousOn (klDivergenceD01 L) (Set.Icc 0 B) :=
    (continuousOn_klDivergenceD01 L).mono Set.Icc_subset_Ici_self
  obtain ⟨γ_star, hγ_mem, hγ_eq⟩ := intermediate_value_Icc hB_pos.le hcont hmem
  refine ⟨γ_star, ⟨hγ_mem.1, hγ_eq⟩, ?_⟩
  rintro γ ⟨hγ0, hγ⟩
  exact (strictMonoOn_klDivergenceD01 hL).injOn hγ0 hγ_mem.1 (hγ.trans hγ_eq.symm)

/-- For $L > 0$, $\sigma_w^2 > 0$, and $|\mathbf{U}_w| > 0$, there exists a unique nonnegative
transmit power $P_a^*$ solving $\mathcal{D}_{01}(P_a^*) = 2\epsilon^2$. -/
theorem existsUnique_willieKLDivergence_eq_two_mul_sq {L σ_w_sq : ℝ} (hL : 0 < L)
    (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) (ε : ℝ) :
    ∃! P_a_star : ℝ, 0 ≤ P_a_star ∧
      willieKLDivergence L P_a_star σ_w_sq H_rw Θ Ψ H_ar H_aw = 2 * ε ^ 2 := by
  have ht : 0 ≤ 2 * ε ^ 2 := by positivity
  obtain ⟨γ_star, ⟨hγ0, hγ_eq⟩, -⟩ := existsUnique_klDivergenceD01_eq hL ht
  set u := (willieSignalCov H_rw Θ H_ar H_aw).det.re
  set m := (willieNoiseCov H_rw Ψ).det.re
  have hm : 0 < m := re_det_willieNoiseCov_pos H_rw Ψ
  let P_a_star : ℝ := γ_star * (m * σ_w_sq) / u
  have hPa_nonneg : 0 ≤ P_a_star := div_nonneg (mul_nonneg hγ0 (mul_pos hm hσ).le) hU.le
  have hSINR : willieSINR P_a_star σ_w_sq H_rw Θ Ψ H_ar H_aw = γ_star := by
    rw [willieSINR_def]
    change u * (γ_star * (m * σ_w_sq) / u) / (m * σ_w_sq) = γ_star
    have hmσ : m * σ_w_sq ≠ 0 := (mul_pos hm hσ).ne'
    field_simp [hU.ne', hmσ]
  have hKL : willieKLDivergence L P_a_star σ_w_sq H_rw Θ Ψ H_ar H_aw = 2 * ε ^ 2 := by
    rw [willieKLDivergence_def, hSINR, hγ_eq]
  refine ⟨P_a_star, ⟨hPa_nonneg, hKL⟩, ?_⟩
  rintro P ⟨hP0, hP_eq⟩
  exact (strictMonoOn_willieKLDivergence hL hσ H_rw Θ Ψ H_ar H_aw hU).injOn hP0 hPa_nonneg
    (hP_eq.trans hKL.symm)

/-- When $\epsilon \neq 0$, any nonnegative solution to $\mathcal{D}_{01}(P_a^*) = 2\epsilon^2$
is strictly positive. -/
theorem pos_of_willieKLDivergence_eq_two_mul_sq {L P_a_star σ_w_sq ε : ℝ} (hε : ε ≠ 0)
    (hPa : 0 ≤ P_a_star) (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hEq : willieKLDivergence L P_a_star σ_w_sq H_rw Θ Ψ H_ar H_aw = 2 * ε ^ 2) :
    0 < P_a_star := by
  refine lt_of_le_of_ne hPa ?_
  intro h0
  rw [← h0, willieKLDivergence_zero_power] at hEq
  have hpos : (0 : ℝ) < 2 * ε ^ 2 := by positivity
  linarith

/-- Covert power threshold $P_a^*$ solving $\mathcal{D}_{01}(P_a^*) = 2\epsilon^2$ when $L > 0$,
$\sigma_w^2 > 0$, and $|\mathbf{U}_w| > 0$ (and $0$ otherwise). -/
noncomputable def covertPowerThreshold (L ε σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : ℝ :=
  if h : 0 < L ∧ 0 < σ_w_sq ∧ 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re then
    Classical.choose (existsUnique_willieKLDivergence_eq_two_mul_sq h.1 h.2.1 H_rw Θ Ψ H_ar H_aw
      h.2.2 ε).exists
  else 0

theorem covertPowerThreshold_def (L ε σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw =
      if h : 0 < L ∧ 0 < σ_w_sq ∧ 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re then
        Classical.choose (existsUnique_willieKLDivergence_eq_two_mul_sq h.1 h.2.1 H_rw Θ Ψ H_ar H_aw
          h.2.2 ε).exists
      else 0 := rfl

/-- The covert power threshold $P_a^*$ is always nonnegative. -/
theorem covertPowerThreshold_nonneg (L ε σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    0 ≤ covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw := by
  rw [covertPowerThreshold_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_willieKLDivergence_eq_two_mul_sq h.1 h.2.1
      H_rw Θ Ψ H_ar H_aw h.2.2 ε).exists).1
  · exact le_rfl

/-- The covert power threshold $P_a^*$ satisfies $\mathcal{D}_{01}(P_a^*) = 2\epsilon^2$. -/
theorem willieKLDivergence_covertPowerThreshold {L σ_w_sq : ℝ} (hL : 0 < L) (hσ : 0 < σ_w_sq)
    (ε : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) :
    willieKLDivergence L (covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw)
      σ_w_sq H_rw Θ Ψ H_ar H_aw = 2 * ε ^ 2 := by
  rw [covertPowerThreshold_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_willieKLDivergence_eq_two_mul_sq h.1 h.2.1
      H_rw Θ Ψ H_ar H_aw h.2.2 ε).exists).2
  · exact absurd ⟨hL, hσ, hU⟩ h

/-- When $\epsilon \neq 0$, the covert power threshold $P_a^*$ is strictly positive. -/
theorem covertPowerThreshold_pos {L σ_w_sq ε : ℝ} (hL : 0 < L) (hσ : 0 < σ_w_sq)
    (hε : ε ≠ 0) (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) :
    0 < covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw :=
  pos_of_willieKLDivergence_eq_two_mul_sq hε
    (covertPowerThreshold_nonneg L ε σ_w_sq H_rw Θ Ψ H_ar H_aw)
    H_rw Θ Ψ H_ar H_aw (willieKLDivergence_covertPowerThreshold hL hσ ε H_rw Θ Ψ H_ar H_aw hU)

/-- Uniqueness characterization of `covertPowerThreshold`: any $P_a \ge 0$ solving
$\mathcal{D}_{01}(P_a) = 2\epsilon^2$ equals $P_a^*$. -/
theorem eq_covertPowerThreshold_of_willieKLDivergence_eq {L P_a σ_w_sq ε : ℝ} (hL : 0 < L)
    (hσ : 0 < σ_w_sq) (hPa : 0 ≤ P_a) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re)
    (hEq : willieKLDivergence L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw = 2 * ε ^ 2) :
    P_a = covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw :=
  (strictMonoOn_willieKLDivergence hL hσ H_rw Θ Ψ H_ar H_aw hU).injOn hPa
    (covertPowerThreshold_nonneg L ε σ_w_sq H_rw Θ Ψ H_ar H_aw)
    (hEq.trans (willieKLDivergence_covertPowerThreshold hL hσ ε H_rw Θ Ψ H_ar H_aw hU).symm)

/-- For $P_a \ge 0$, the covertness constraint $\mathcal{D}_{01}(P_a) \le 2\epsilon^2$ holds if
and only if $P_a \le P_a^*$. -/
theorem willieKLDivergence_le_two_mul_sq_iff {L P_a σ_w_sq ε : ℝ} (hL : 0 < L)
    (hσ : 0 < σ_w_sq) (hPa : 0 ≤ P_a) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (hU : 0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re) :
    willieKLDivergence L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw ≤ 2 * ε ^ 2 ↔
      P_a ≤ covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw := by
  have hstar_eq := willieKLDivergence_covertPowerThreshold hL hσ ε H_rw Θ Ψ H_ar H_aw hU
  have hstar_nonneg := covertPowerThreshold_nonneg L ε σ_w_sq H_rw Θ Ψ H_ar H_aw
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    have hstrict := strictMonoOn_willieKLDivergence hL hσ H_rw Θ Ψ H_ar H_aw hU hstar_nonneg hPa hlt
    linarith
  · have hmono := monotoneOn_willieKLDivergence hL.le hσ H_rw Θ Ψ H_ar H_aw hPa hstar_nonneg hle
    linarith

/-- Optimal feasible transmit power $\min(P_a^*, P_a^{\mathrm{max}})$ of Alice under both the
covertness constraint $\mathcal{D}_{01} \le 2\epsilon^2$ and the power budget
$P_a \le P_a^{\mathrm{max}}$. -/
noncomputable def optimalTransmitPower (P_a_max L ε σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : ℝ :=
  min (covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a_max

theorem optimalTransmitPower_def (P_a_max L ε σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    optimalTransmitPower P_a_max L ε σ_w_sq H_rw Θ Ψ H_ar H_aw =
      min (covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw) P_a_max := rfl

/-- When $P_a^* \le P_a^{\mathrm{max}}$, the optimal transmit power coincides with $P_a^*$. -/
theorem optimalTransmitPower_eq_covertPowerThreshold {P_a_max L ε σ_w_sq : ℝ}
    {H_rw : Matrix (Fin N_w) (Fin N) ℂ} {Θ Ψ : Matrix (Fin N) (Fin N) ℂ}
    {H_ar : Matrix (Fin N) (Fin N_a) ℂ} {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ}
    (hle : covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw ≤ P_a_max) :
    optimalTransmitPower P_a_max L ε σ_w_sq H_rw Θ Ψ H_ar H_aw =
      covertPowerThreshold L ε σ_w_sq H_rw Θ Ψ H_ar H_aw :=
  min_eq_left hle

/-- Equivalence of feasibility for Problem (P1) with passive unit-modulus and
$0 \le P_a \le \min(P_a^*, P_a^{\mathrm{max}})$. -/
theorem isFeasibleP1_iff_le_optimalTransmitPower (Q : Finset (Fin N)) (ε P_a_max : ℝ)
    {L σ_w_sq : ℝ} (hL : 0 < L) (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) (P_a : ℝ) :
    IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a ↔
      HasUnitPassiveModulus Q β ∧ 0 ≤ P_a ∧
        P_a ≤ optimalTransmitPower P_a_max L ε σ_w_sq H_rw (thetaMatrix Q β μ)
          (psiMatrix Q β μ) H_ar H_aw := by
  rw [isFeasibleP1_iff, optimalTransmitPower_def, le_min_iff]
  constructor
  · rintro ⟨hD, hβ, h0, hmax⟩
    have hPstar := (willieKLDivergence_le_two_mul_sq_iff hL hσ h0 H_rw (thetaMatrix Q β μ)
      (psiMatrix Q β μ) H_ar H_aw hU).mp hD
    exact ⟨hβ, h0, hPstar, hmax⟩
  · rintro ⟨hβ, h0, hPstar, hmax⟩
    have hD := (willieKLDivergence_le_two_mul_sq_iff hL hσ h0 H_rw (thetaMatrix Q β μ)
      (psiMatrix Q β μ) H_ar H_aw hU).mpr hPstar
    exact ⟨hD, hβ, h0, hmax⟩

/-- The optimal transmit power $\min(P_a^*, P_a^{\mathrm{max}})$ is feasible whenever
$P_a^{\mathrm{max}} \ge 0$ and the passive unit-modulus constraint holds. -/
theorem isFeasibleP1_optimalTransmitPower (Q : Finset (Fin N)) (ε : ℝ) {P_a_max L σ_w_sq : ℝ}
    (hPmax : 0 ≤ P_a_max) (hL : 0 < L) (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    {β : Fin N → ℂ} (hβ : HasUnitPassiveModulus Q β) (μ : Fin N → ℝ)
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) :
    IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ
      (optimalTransmitPower P_a_max L ε σ_w_sq H_rw (thetaMatrix Q β μ)
        (psiMatrix Q β μ) H_ar H_aw) := by
  rw [isFeasibleP1_iff_le_optimalTransmitPower Q ε P_a_max hL hσ H_rw H_ar H_aw β μ hU]
  refine ⟨hβ, ?_, le_rfl⟩
  rw [optimalTransmitPower_def, le_min_iff]
  exact ⟨covertPowerThreshold_nonneg L ε σ_w_sq H_rw (thetaMatrix Q β μ)
    (psiMatrix Q β μ) H_ar H_aw, hPmax⟩

/-- For any objective $g(P_a)$ monotone on $[0, \infty)$, `optimalTransmitPower` maximizes $g$
over all feasible $P_a$ for fixed $(\mathbb{Q}, \beta, \mu)$. -/
theorem le_apply_optimalTransmitPower_of_monotoneOn {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ici 0)) {Q : Finset (Fin N)} {ε P_a_max L σ_w_sq : ℝ}
    (hL : 0 < L) (hσ : 0 < σ_w_sq) {H_rw : Matrix (Fin N_w) (Fin N) ℂ}
    {H_ar : Matrix (Fin N) (Fin N_a) ℂ} {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ}
    {β : Fin N → ℂ} {μ : Fin N → ℝ}
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) {P_a : ℝ}
    (hfeas : IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a) :
    g P_a ≤ g (optimalTransmitPower P_a_max L ε σ_w_sq H_rw (thetaMatrix Q β μ)
      (psiMatrix Q β μ) H_ar H_aw) := by
  rw [isFeasibleP1_iff_le_optimalTransmitPower Q ε P_a_max hL hσ H_rw H_ar H_aw β μ hU] at hfeas
  rcases hfeas with ⟨_, h0, hle⟩
  exact hg h0 (le_trans h0 hle) hle

/-- For any number of receiver antennas $N_b$ and $\sigma_b^2 > 0$, Bob's covert rate
$f(\mathbf{\Theta}, P_a)$ is monotone nondecreasing in $P_a \in [0, \infty)$. -/
theorem bobCovertRate_monotoneOn {σ_b_sq : ℝ} (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    MonotoneOn (fun P_a ↦ bobCovertRate P_a σ_b_sq H_rb Θ Ψ H_ar H_ab) (Set.Ici 0) := by
  let R := bobNoiseCov H_rb Ψ
  let H_eff := effectiveBobChannel H_rb Θ H_ar H_ab
  let U := bobSignalCov H_rb Θ H_ar H_ab
  have hR_posDef : R.PosDef := posDef_bobNoiseCov H_rb Ψ
  have hR_det_pos : 0 < R.det.re := re_det_bobNoiseCov_pos H_rb Ψ
  let M : ℝ → Matrix (Fin N_b) (Fin N_b) ℂ :=
    fun P ↦ R + ((P / σ_b_sq : ℝ) : ℂ) • U
  have hM_posDef : ∀ P : ℝ, 0 ≤ P → (M P).PosDef := fun P hP ↦ by
    have hU_psd : (((P / σ_b_sq : ℝ) : ℂ) • U).PosSemidef :=
      (posSemidef_bobSignalCov H_rb Θ H_ar H_ab).smul (by exact_mod_cast div_nonneg hP hσ.le)
    rw [show M P = 1 + ((H_rb * Ψ) * (H_rb * Ψ)ᴴ + ((P / σ_b_sq : ℝ) : ℂ) • U) by
      change R + _ = _; dsimp only [R]; rw [bobNoiseCov_def, add_assoc]]
    exact posDef_one_add_posSemidef ((Matrix.posSemidef_self_mul_conjTranspose _).add hU_psd)
  have hM_det_pos : ∀ P : ℝ, 0 ≤ P → 0 < (M P).det.re := fun P hP ↦ by
    rw [re_det_isHermitian_eq_prod_eigenvalues (hM_posDef P hP).isHermitian]
    exact Finset.prod_pos fun i _ ↦ (hM_posDef P hP).eigenvalues_pos i
  have hdet_eq : ∀ P : ℝ, 0 ≤ P →
      (1 + bobOmegaMatrix P σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re = (M P).det.re / R.det.re := by
    intro P hP
    have hmul_mat : (1 + bobOmegaMatrix P σ_b_sq H_rb Θ Ψ H_ar H_ab) * R = M P := by
      rw [add_mul, one_mul, bobOmegaMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_det_bobNoiseCov H_rb Ψ), Matrix.mul_one]
    have hmul := congrArg Matrix.det hmul_mat
    rw [Matrix.det_mul, det_isHermitian_eq_ofReal_re (hM_posDef P hP).isHermitian,
      det_bobNoiseCov_eq_ofReal_re] at hmul
    have hq : (1 + bobOmegaMatrix P σ_b_sq H_rb Θ Ψ H_ar H_ab).det =
        (((M P).det.re / R.det.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hR_det_pos.ne') hmul
    rw [hq, Complex.ofReal_re]
  intro P₁ hP₁ P₂ hP₂ hle
  dsimp only
  set c : ℝ := (P₂ - P₁) / σ_b_sq
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hle) hσ.le
  have hM₂ : M P₂ = M P₁ + (c : ℂ) • (H_eff * H_effᴴ) := by
    change R + ((P₂ / σ_b_sq : ℝ) : ℂ) • U =
      R + ((P₁ / σ_b_sq : ℝ) : ℂ) • U + ((c : ℝ) : ℂ) • U
    rw [add_assoc, ← add_smul, ← Complex.ofReal_add]
    congr 2; exact congrArg Complex.ofReal (by simp only [c]; ring)
  have hM₁_unit : IsUnit (M P₁).det := (Matrix.isUnit_iff_isUnit_det _).mp (hM_posDef P₁ hP₁).isUnit
  have hfac : M P₂ = M P₁ * (1 + ((c : ℂ) • ((M P₁)⁻¹ * H_eff)) * H_effᴴ) := by
    rw [hM₂, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hM₁_unit]
  have hcomm : (1 + ((c : ℂ) • ((M P₁)⁻¹ * H_eff)) * H_effᴴ).det =
      (1 + (c : ℂ) • (H_effᴴ * (M P₁)⁻¹ * H_eff)).det := by
    rw [Matrix.det_one_add_mul_comm, Matrix.mul_smul, Matrix.mul_assoc]
  have hpsd : ((c : ℂ) • (H_effᴴ * (M P₁)⁻¹ * H_eff)).PosSemidef := by
    have h1 : (H_effᴴ * (M P₁)⁻¹ * H_effᴴᴴ).PosSemidef :=
      (hM_posDef P₁ hP₁).inv.posSemidef.mul_mul_conjTranspose_same H_effᴴ
    rw [Matrix.conjTranspose_conjTranspose] at h1
    exact h1.smul (by exact_mod_cast hc)
  have hge1 : 1 ≤ (1 + (c : ℂ) • (H_effᴴ * (M P₁)⁻¹ * H_eff)).det.re :=
    one_le_re_det_one_add_posSemidef hpsd
  have hM_mul := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hcomm, det_isHermitian_eq_ofReal_re (hM_posDef P₂ hP₂).isHermitian,
    det_isHermitian_eq_ofReal_re (hM_posDef P₁ hP₁).isHermitian,
    det_one_add_posSemidef_eq_ofReal_re hpsd, ← Complex.ofReal_mul] at hM_mul
  have hM_re : (M P₂).det.re = (M P₁).det.re * (1 + (c : ℂ) • (H_effᴴ * (M P₁)⁻¹ * H_eff)).det.re :=
    Complex.ofReal_injective hM_mul
  have hM_le : (M P₁).det.re ≤ (M P₂).det.re := by
    rw [hM_re]
    exact le_mul_of_one_le_right (hM_det_pos P₁ hP₁).le hge1
  rw [bobCovertRate_def, bobCovertRate_def, hdet_eq P₁ hP₁, hdet_eq P₂ hP₂]
  exact Real.logb_le_logb_of_le one_lt_two (div_pos (hM_det_pos P₁ hP₁) hR_det_pos)
    (div_le_div_of_nonneg_right hM_le hR_det_pos.le)

/-- For any legitimate receiver antenna count $N_b$ and fixed reflection vector
$(\mathbb{Q}, \beta, \mu)$, `optimalTransmitPower` maximizes Bob's covert rate over all
feasible $P_a$. -/
theorem bobCovertRate_le_optimalTransmitPower {Q : Finset (Fin N)}
    {ε P_a_max L σ_b_sq σ_w_sq : ℝ} (hL : 0 < L) (hσb : 0 < σ_b_sq) (hσw : 0 < σ_w_sq)
    {H_rb : Matrix (Fin N_b) (Fin N) ℂ} {H_rw : Matrix (Fin N_w) (Fin N) ℂ}
    {H_ar : Matrix (Fin N) (Fin N_a) ℂ} {H_ab : Matrix (Fin N_b) (Fin N_a) ℂ}
    {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ} {β : Fin N → ℂ} {μ : Fin N → ℝ}
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) {P_a : ℝ}
    (hfeas : IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a) :
    bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab ≤
      bobCovertRate
        (optimalTransmitPower P_a_max L ε σ_w_sq H_rw (thetaMatrix Q β μ)
          (psiMatrix Q β μ) H_ar H_aw)
        σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab :=
  le_apply_optimalTransmitPower_of_monotoneOn
    (bobCovertRate_monotoneOn hσb H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab)
    hL hσw hU hfeas

/-- For a single-antenna legitimate receiver ($N_b = 1$) and $\sigma_b^2 > 0$, Bob's covert rate
$f(\mathbf{\Theta}, P_a)$ is monotone nondecreasing in $P_a \in [0, \infty)$. -/
theorem bobCovertRate_fin_one_monotoneOn {σ_b_sq : ℝ} (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin 1) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin 1) (Fin N_a) ℂ) :
    MonotoneOn (fun P_a ↦ bobCovertRate P_a σ_b_sq H_rb Θ Ψ H_ar H_ab) (Set.Ici 0) := by
  let U := bobSignalCov H_rb Θ H_ar H_ab
  let R := bobNoiseCov H_rb Ψ
  let u : ℝ := (U 0 0).re
  let r : ℝ := (R 0 0).re
  have hU_nonneg : 0 ≤ u := by
    simpa [u, Matrix.det_fin_one] using re_det_bobSignalCov_nonneg H_rb Θ H_ar H_ab
  have hR_pos : 0 < r := by
    simpa [r, Matrix.det_fin_one] using re_det_bobNoiseCov_pos H_rb Ψ
  have hU_eq : U 0 0 = (u : ℂ) := Complex.ext rfl <| Complex.conj_eq_iff_im.mp
    (by simpa using congrArg (fun M ↦ M 0 0) (isHermitian_bobSignalCov H_rb Θ H_ar H_ab).eq)
  have hR_eq : R 0 0 = (r : ℂ) := Complex.ext rfl <| Complex.conj_eq_iff_im.mp
    (by simpa using congrArg (fun M ↦ M 0 0) (isHermitian_bobNoiseCov H_rb Ψ).eq)
  have hR_mul_inv : R 0 0 * R⁻¹ 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using
      congrArg (fun M ↦ M 0 0) (Matrix.mul_nonsing_inv R (isUnit_det_bobNoiseCov H_rb Ψ))
  have hR_ne : R 0 0 ≠ 0 := by rw [hR_eq]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hRinv_eq : R⁻¹ 0 0 = ((r⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    calc R⁻¹ 0 0 = (R 0 0)⁻¹ * (R 0 0 * R⁻¹ 0 0) := by
          rw [← mul_assoc, inv_mul_cancel₀ hR_ne, one_mul]
      _ = (r : ℂ)⁻¹ := by rw [hR_mul_inv, mul_one, hR_eq]
  have harg : ∀ P_a : ℝ,
      (1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re =
        1 + (P_a / σ_b_sq) * (u / r) := by
    intro P_a
    rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, bobOmegaMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_one]
    change (1 + ((P_a / σ_b_sq : ℝ) : ℂ) * (U 0 0 * R⁻¹ 0 0)).re = _
    rw [hU_eq, hRinv_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  intro P₁ hP₁ P₂ _ hle
  dsimp only
  rw [bobCovertRate_def, bobCovertRate_def, harg P₁, harg P₂]
  have hcoeff : 0 ≤ u / r := div_nonneg hU_nonneg hR_pos.le
  have harg₁ : 0 < 1 + (P₁ / σ_b_sq) * (u / r) := by
    have : 0 ≤ (P₁ / σ_b_sq) * (u / r) := mul_nonneg (div_nonneg hP₁ hσ.le) hcoeff
    linarith
  exact Real.logb_le_logb_of_le one_lt_two harg₁ (by gcongr)

/-- For a single-antenna legitimate receiver ($N_b = 1$) and fixed reflection vector $(\mathbb{Q},
\beta, \mu)$, `optimalTransmitPower` maximizes Bob's covert rate over all feasible $P_a$. -/
theorem bobCovertRate_le_optimalTransmitPower_fin_one {Q : Finset (Fin N)}
    {ε P_a_max L σ_b_sq σ_w_sq : ℝ} (hL : 0 < L) (hσb : 0 < σ_b_sq) (hσw : 0 < σ_w_sq)
    {H_rb : Matrix (Fin 1) (Fin N) ℂ} {H_rw : Matrix (Fin N_w) (Fin N) ℂ}
    {H_ar : Matrix (Fin N) (Fin N_a) ℂ} {H_ab : Matrix (Fin 1) (Fin N_a) ℂ}
    {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ} {β : Fin N → ℂ} {μ : Fin N → ℝ}
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) {P_a : ℝ}
    (hfeas : IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a) :
    bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab ≤
      bobCovertRate
        (optimalTransmitPower P_a_max L ε σ_w_sq H_rw (thetaMatrix Q β μ)
          (psiMatrix Q β μ) H_ar H_aw)
        σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab :=
  le_apply_optimalTransmitPower_of_monotoneOn
    (bobCovertRate_fin_one_monotoneOn hσb H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab)
    hL hσw hU hfeas

/-! ### Active Element Count $K$ and Equal-Share Amplitude Attenuation -/

/-- Equal-power-share active relay amplitude
$|\beta_n| = \sqrt{P_r^{\mathrm{max}} / (K p_n)}$ for $K$ active elements and per-element
unit-gain power $p_n = \sigma_b^2 + P_a \|\mathbf{b}_n\|^2$. -/
noncomputable def equalShareBetaNorm (P_r_max p_n : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (P_r_max / ((K : ℝ) * p_n))

theorem equalShareBetaNorm_def (P_r_max p_n : ℝ) (K : ℕ) :
    equalShareBetaNorm P_r_max p_n K = Real.sqrt (P_r_max / ((K : ℝ) * p_n)) := rfl

theorem equalShareBetaNorm_nonneg (P_r_max p_n : ℝ) (K : ℕ) :
    0 ≤ equalShareBetaNorm P_r_max p_n K := Real.sqrt_nonneg _

/-- Under fixed $P_r^{\mathrm{max}} > 0$ and $p_n > 0$, `equalShareBetaNorm` is strictly
decreasing in the active element count $K \ge 1$. -/
theorem equalShareBetaNorm_strictAntiOn {P_r_max p_n : ℝ} (hP : 0 < P_r_max) (hp : 0 < p_n) :
    StrictAntiOn (equalShareBetaNorm P_r_max p_n) (Set.Ici (1 : ℕ)) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  rw [equalShareBetaNorm_def, equalShareBetaNorm_def]
  have hK₁_pos : (0 : ℝ) < K₁ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK₁)
  have hK_lt : (K₁ : ℝ) < (K₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hden₁ : 0 < (K₁ : ℝ) * p_n := mul_pos hK₁_pos hp
  have hden_lt : (K₁ : ℝ) * p_n < (K₂ : ℝ) * p_n := mul_lt_mul_of_pos_right hK_lt hp
  exact Real.sqrt_lt_sqrt (div_nonneg hP.le (hden₁.trans hden_lt).le)
    (div_lt_div_of_pos_left hP hden₁ hden_lt)

/-- Strict monotonicity variant of `equalShareBetaNorm_strictAntiOn` for $1 \le K_1 < K_2$. -/
theorem equalShareBetaNorm_lt_of_lt {P_r_max p_n : ℝ} (hP : 0 < P_r_max) (hp : 0 < p_n)
    {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hlt : K₁ < K₂) :
    equalShareBetaNorm P_r_max p_n K₂ < equalShareBetaNorm P_r_max p_n K₁ :=
  equalShareBetaNorm_strictAntiOn hP hp hK₁ (le_trans hK₁ hlt.le) hlt

/-- For $P_r^{\mathrm{max}} \ge 0$, $p_n > 0$, and $K \ge 1$, the equal-share active amplitude
satisfies $|\beta_n| < 1$ if and only if $P_r^{\mathrm{max}} < K p_n$. -/
theorem equalShareBetaNorm_lt_one_iff {P_r_max p_n : ℝ} (hP : 0 ≤ P_r_max) (hp : 0 < p_n)
    {K : ℕ} (hK : 1 ≤ K) :
    equalShareBetaNorm P_r_max p_n K < 1 ↔ P_r_max < (K : ℝ) * p_n := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hden : 0 < (K : ℝ) * p_n := mul_pos hK_pos hp
  rw [equalShareBetaNorm_def, ← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (div_nonneg hP hden.le),
    div_lt_one hden]

/-- For any fixed power budget $P_r^{\mathrm{max}} \ge 0$ and per-element unit-gain power
$p_n > 0$, there exists an active element count $K \ge 1$ causing $|\beta_n| < 1$. -/
theorem exists_activeCount_equalShareBetaNorm_lt_one {P_r_max p_n : ℝ} (hP : 0 ≤ P_r_max)
    (hp : 0 < p_n) : ∃ K : ℕ, 1 ≤ K ∧ equalShareBetaNorm P_r_max p_n K < 1 := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (P_r_max / p_n)
  refine ⟨K₀ + 1, Nat.le_add_left 1 K₀, ?_⟩
  rw [equalShareBetaNorm_lt_one_iff hP hp (Nat.le_add_left 1 K₀)]
  have hlt : P_r_max / p_n < ((K₀ + 1 : ℕ) : ℝ) := by
    have : (K₀ : ℝ) < ((K₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self K₀
    linarith
  exact (div_lt_iff₀ hp).mp hlt

/-- When all active elements in $Q \neq \emptyset$ use the equal-share amplitude
`equalShareBetaNorm`, the total active relay transmit power equals the power budget
$P_r^{\mathrm{max}}$. -/
theorem relayTransmitPower_psiMatrix_equalShareBetaNorm {P_r_max P_a σ_b_sq : ℝ}
    (hPr : 0 ≤ P_r_max) (hPa : 0 ≤ P_a) (hσ : 0 < σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) {Q : Finset (Fin N)} (hQ : Q.Nonempty)
    {β : Fin N → ℂ} (μ : Fin N → ℝ)
    (hβ : ∀ n ∈ Q, ‖β n‖ =
      equalShareBetaNorm P_r_max (σ_b_sq + P_a * ∑ i : Fin N_b, ‖H_rb i n‖ ^ 2)
        (activeCount Q)) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) = P_r_max := by
  rw [relayTransmitPower_psiMatrix_eq_sum]
  have hK_pos : (0 : ℝ) < activeCount Q := by
    rw [activeCount_def]
    exact Nat.cast_pos.mpr hQ.card_pos
  have hterm : ∀ n ∈ Q,
      ‖β n‖ ^ 2 * (P_a * bobVecNormSq H_rb n + σ_b_sq) =
        P_r_max / (activeCount Q : ℝ) := by
    intro n hn
    have hp_pos : 0 < σ_b_sq + P_a * bobVecNormSq H_rb n :=
      add_pos_of_pos_of_nonneg hσ (mul_nonneg hPa (bobVecNormSq_nonneg H_rb n))
    have hβn : ‖β n‖ =
        equalShareBetaNorm P_r_max (σ_b_sq + P_a * bobVecNormSq H_rb n) (activeCount Q) := by
      simpa [bobVecNormSq_def] using hβ n hn
    rw [hβn, equalShareBetaNorm_def, Real.sq_sqrt (div_nonneg hPr (mul_pos hK_pos hp_pos).le),
      add_comm (P_a * bobVecNormSq H_rb n) σ_b_sq]
    field_simp [hK_pos.ne', hp_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← activeCount_def Q]
  exact mul_div_cancel₀ P_r_max hK_pos.ne'

/-! ### Path-Loss Model and 2D Node Geometry -/

/-- Distance-dependent path-loss model $\chi(d) = \chi_0 (d / 1\,\mathrm{m})^{\alpha}$. -/
noncomputable def pathLoss (χ_0 d α : ℝ) : ℝ := χ_0 * d ^ α

theorem pathLoss_def (χ_0 d α : ℝ) : pathLoss χ_0 d α = χ_0 * d ^ α := rfl

/-- Positivity of the path loss $\chi(d)$ when $\chi_0 > 0$ and $d > 0$. -/
theorem pathLoss_pos {χ_0 d : ℝ} (hχ : 0 < χ_0) (hd : 0 < d) (α : ℝ) : 0 < pathLoss χ_0 d α :=
  mul_pos hχ (Real.rpow_pos_of_pos hd α)

/-- Path loss at the 1-meter reference distance equals $\chi_0$. -/
@[simp] theorem pathLoss_one (χ_0 α : ℝ) : pathLoss χ_0 1 α = χ_0 := by simp [pathLoss]

/-- Strict monotonicity of the path loss $\chi(d)$ in the distance $d \ge 0$ for $\chi_0 > 0$
and $\alpha > 0$. -/
theorem pathLoss_strictMono_dist {χ_0 α : ℝ} (hχ : 0 < χ_0) (hα : 0 < α) :
    StrictMonoOn (fun d ↦ pathLoss χ_0 d α) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ _ hlt
  dsimp only
  rw [pathLoss_def, pathLoss_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hd₁ hlt hα) hχ

/-- Strict monotonicity of the path loss $\chi(d)$ in the path-loss exponent $\alpha$ for
$\chi_0 > 0$ and $d > 1$. -/
theorem pathLoss_strictMono_exp {χ_0 d : ℝ} (hχ : 0 < χ_0) (hd : 1 < d) :
    StrictMono (fun α ↦ pathLoss χ_0 d α) := by
  intro α₁ α₂ hlt
  dsimp only
  rw [pathLoss_def, pathLoss_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hd hlt) hχ

/-- 2D coordinate of Alice at $(0\,\mathrm{m}, 0\,\mathrm{m})$. -/
def aliceCoord : ℝ × ℝ := (0, 0)

/-- 2D coordinate of the HR-RIS at $(51\,\mathrm{m}, 0\,\mathrm{m})$. -/
def hrrisCoord : ℝ × ℝ := (51, 0)

/-- 2D coordinate of Bob at $(50\,\mathrm{m}, 2\,\mathrm{m})$. -/
def bobCoord : ℝ × ℝ := (50, 2)

/-- 2D coordinate of Willie at $(30\,\mathrm{m}, 5\,\mathrm{m})$. -/
def willieCoord : ℝ × ℝ := (30, 5)

/-- Euclidean distance between two 2D node positions. -/
noncomputable def nodeDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem nodeDist_def (p q : ℝ × ℝ) :
    nodeDist p q = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := rfl

theorem nodeDist_nonneg (p q : ℝ × ℝ) : 0 ≤ nodeDist p q := Real.sqrt_nonneg _

@[simp] theorem nodeDist_self (p : ℝ × ℝ) : nodeDist p p = 0 := by simp [nodeDist]

theorem nodeDist_comm (p q : ℝ × ℝ) : nodeDist p q = nodeDist q p := by
  rw [nodeDist_def, nodeDist_def]; congr 1; ring

/-- Path-loss exponent $\alpha_{ar} = 2.2$ for the Alice-to-HR-RIS link. -/
def alphaAR : ℝ := 2.2

/-- Path-loss exponent $\alpha_{rb} = 2.8$ for the HR-RIS-to-Bob link. -/
def alphaRB : ℝ := 2.8

/-- Path-loss exponent $\alpha_{ab} = 4.2$ for the Alice-to-Bob direct link. -/
def alphaAB : ℝ := 4.2

/-- Path-loss exponent $\alpha_{aw} = 4.2$ for the Alice-to-Willie direct link. -/
def alphaAW : ℝ := 4.2

/-- Path-loss exponent $\alpha_{rw} = 2.8$ for the HR-RIS-to-Willie link. -/
def alphaRW : ℝ := 2.8

/-- Exact distance between Alice and the HR-RIS is $51\,\mathrm{m}$. -/
theorem nodeDist_alice_hrris : nodeDist aliceCoord hrrisCoord = 51 := by
  rw [nodeDist_def, aliceCoord, hrrisCoord]
  have hsq : ((0 : ℝ) - 51) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 51 ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Strict positivity of the Alice-to-HR-RIS distance. -/
theorem nodeDist_alice_hrris_pos : 0 < nodeDist aliceCoord hrrisCoord := by
  rw [nodeDist_alice_hrris]; norm_num

/-- Strict positivity of the HR-RIS-to-Bob distance. -/
theorem nodeDist_hrris_bob_pos : 0 < nodeDist hrrisCoord bobCoord := by
  rw [nodeDist_def, hrrisCoord, bobCoord]; positivity

/-- Strict positivity of the Alice-to-Bob direct distance. -/
theorem nodeDist_alice_bob_pos : 0 < nodeDist aliceCoord bobCoord := by
  rw [nodeDist_def, aliceCoord, bobCoord]; positivity

/-- Strict positivity of the Alice-to-Willie direct distance. -/
theorem nodeDist_alice_willie_pos : 0 < nodeDist aliceCoord willieCoord := by
  rw [nodeDist_def, aliceCoord, willieCoord]; positivity

/-- Strict positivity of the HR-RIS-to-Willie distance. -/
theorem nodeDist_hrris_willie_pos : 0 < nodeDist hrrisCoord willieCoord := by
  rw [nodeDist_def, hrrisCoord, willieCoord]; positivity

/-- The HR-RIS-to-Bob distance exceeds the 1-meter reference distance. -/
theorem one_lt_nodeDist_hrris_bob : 1 < nodeDist hrrisCoord bobCoord := by
  rw [nodeDist_def, hrrisCoord, bobCoord, Real.lt_sqrt (by norm_num)]; norm_num

/-! ### Relay-Budget Power Optimization, Section III-D / `(P1)`–`(P2)` Notes, and Remark 1 -/

/-- Active relay transmit power written explicitly as an affine function of Alice's transmit power
$P_a$: $P_r = P_a \sum_{n \in \mathbb{Q}} |\beta_n|^2 \|\mathbf{b}_n\|^2 + \sigma_b^2
\sum_{n \in \mathbb{Q}} |\beta_n|^2$. -/
theorem relayTransmitPower_psiMatrix_eq_linear (Q : Finset (Fin N)) (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) =
      P_a * (∑ n ∈ Q, ‖β n‖ ^ 2 * bobVecNormSq H_rb n) + σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2 := by
  rw [relayTransmitPower_psiMatrix_eq_sum]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun n _ ↦ by ring)
    (Finset.sum_congr rfl fun n _ ↦ by ring)

/-- Upper bound on $P_a$ imposed jointly by $P_a \le P_a^{\mathrm{max}}$ and the active relay
power budget $P_r \le P_r^{\mathrm{max}}$ when $\sum_{n \in \mathbb{Q}} |\beta_n|^2
\|\mathbf{b}_n\|^2 > 0$. -/
noncomputable def relayPowerMaxTransmitPower (Q : Finset (Fin N)) (P_a_max P_r_max σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) : ℝ :=
  let gain := ∑ n ∈ Q, ‖β n‖ ^ 2 * bobVecNormSq H_rb n
  let idle := σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2
  if 0 < gain then min P_a_max ((P_r_max - idle) / gain) else P_a_max

theorem relayPowerMaxTransmitPower_def (Q : Finset (Fin N)) (P_a_max P_r_max σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) :
    relayPowerMaxTransmitPower Q P_a_max P_r_max σ_b_sq H_rb β =
      if 0 < ∑ n ∈ Q, ‖β n‖ ^ 2 * bobVecNormSq H_rb n then
        min P_a_max
          ((P_r_max - σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2) / (∑ n ∈ Q, ‖β n‖ ^ 2 * bobVecNormSq H_rb n))
      else P_a_max := rfl

/-- Optimal feasible transmit power of Alice for fixed $(\mathbb{Q}, \beta, \mu)$ under the
covertness constraint $\mathcal{D}_{01} \le 2\epsilon^2$, $P_a \le P_a^{\mathrm{max}}$, and the
relay power budget $P_r \le P_r^{\mathrm{max}}$. -/
noncomputable def optimalTransmitPowerWithRelayBudget (Q : Finset (Fin N))
    (P_a_max P_r_max L ε σ_b_sq σ_w_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) : ℝ :=
  min (covertPowerThreshold L ε σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw)
    (relayPowerMaxTransmitPower Q P_a_max P_r_max σ_b_sq H_rb β)

theorem optimalTransmitPowerWithRelayBudget_def (Q : Finset (Fin N))
    (P_a_max P_r_max L ε σ_b_sq σ_w_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ =
      min (covertPowerThreshold L ε σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw)
        (relayPowerMaxTransmitPower Q P_a_max P_r_max σ_b_sq H_rb β) := rfl

/-- Exact feasibility characterization for Problem $\mathrm{(P1)}$ augmented with the active relay
power budget $P_r \le P_r^{\mathrm{max}}$ (`IsFeasibleP1WithRelayBudget`). -/
theorem isFeasibleP1WithRelayBudget_iff_le_optimalTransmitPower (Q : Finset (Fin N))
    (ε P_a_max P_r_max : ℝ) {L σ_w_sq : ℝ} (σ_b_sq : ℝ) (hL : 0 < L) (hσw : 0 < σ_w_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) (P_a : ℝ) :
    IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ P_a ↔
      HasUnitPassiveModulus Q β ∧
        σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2 ≤ P_r_max ∧
        0 ≤ P_a ∧
        P_a ≤ optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw
          H_ar H_aw β μ := by
  set gain : ℝ := ∑ n ∈ Q, ‖β n‖ ^ 2 * bobVecNormSq H_rb n
  set idle : ℝ := σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2
  have hgain_nonneg : 0 ≤ gain :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (bobVecNormSq_nonneg H_rb n)
  rw [isFeasibleP1WithRelayBudget_iff,
    isFeasibleP1_iff_le_optimalTransmitPower Q ε P_a_max hL hσw H_rw H_ar H_aw β μ hU,
    optimalTransmitPower_def, relayTransmitPower_psiMatrix_eq_linear,
    optimalTransmitPowerWithRelayBudget_def, relayPowerMaxTransmitPower_def]
  change (HasUnitPassiveModulus Q β ∧ 0 ≤ P_a ∧
        P_a ≤ min (covertPowerThreshold L ε σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ)
          H_ar H_aw) P_a_max) ∧
      P_a * gain + idle ≤ P_r_max ↔
    HasUnitPassiveModulus Q β ∧ idle ≤ P_r_max ∧ 0 ≤ P_a ∧
      P_a ≤ min (covertPowerThreshold L ε σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ)
        H_ar H_aw) (if 0 < gain then min P_a_max ((P_r_max - idle) / gain) else P_a_max)
  constructor
  · rintro ⟨⟨hβ, h0, hle⟩, hPr⟩
    rw [le_min_iff] at hle
    have hpg : 0 ≤ P_a * gain := mul_nonneg h0 hgain_nonneg
    have hidle : idle ≤ P_r_max := by linarith
    refine ⟨hβ, hidle, h0, le_min hle.1 ?_⟩
    split_ifs with hg
    · exact le_min hle.2 ((le_div_iff₀ hg).mpr (by linarith))
    · exact hle.2
  · rintro ⟨hβ, hidle, h0, hle⟩
    rw [le_min_iff] at hle
    by_cases hg : 0 < gain
    · simp only [hg, ↓reduceIte, le_min_iff] at hle
      refine ⟨⟨hβ, h0, le_min hle.1 hle.2.1⟩, ?_⟩
      have hmul : P_a * gain ≤ P_r_max - idle := (le_div_iff₀ hg).mp hle.2.2
      linarith
    · simp only [hg, ↓reduceIte] at hle
      have hgain0 : gain = 0 := le_antisymm (not_lt.mp hg) hgain_nonneg
      refine ⟨⟨hβ, h0, le_min hle.1 hle.2⟩, ?_⟩
      rw [hgain0, mul_zero, zero_add]
      exact hidle

/-- `optimalTransmitPowerWithRelayBudget` is feasible for `IsFeasibleP1WithRelayBudget` whenever
$P_a^{\mathrm{max}} \ge 0$ and the active relay idle noise power satisfies
$\sigma_b^2 \sum_{n \in \mathbb{Q}} |\beta_n|^2 \le P_r^{\mathrm{max}}$. -/
theorem isFeasibleP1WithRelayBudget_optimalTransmitPower (Q : Finset (Fin N)) (ε : ℝ)
    {P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ} (hPmax : 0 ≤ P_a_max) (hL : 0 < L) (hσw : 0 < σ_w_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    {β : Fin N → ℂ} (hβ : HasUnitPassiveModulus Q β)
    (hidle : σ_b_sq * ∑ n ∈ Q, ‖β n‖ ^ 2 ≤ P_r_max) (μ : Fin N → ℝ)
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) :
    IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ
      (optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ) := by
  rw [isFeasibleP1WithRelayBudget_iff_le_optimalTransmitPower Q ε P_a_max P_r_max σ_b_sq hL hσw
    H_rb H_rw H_ar H_aw β μ hU]
  refine ⟨hβ, hidle, ?_, le_rfl⟩
  rw [optimalTransmitPowerWithRelayBudget_def, relayPowerMaxTransmitPower_def, le_min_iff]
  refine ⟨covertPowerThreshold_nonneg _ _ _ _ _ _ _ _, ?_⟩
  split_ifs with hg
  · exact le_min hPmax (div_nonneg (sub_nonneg.mpr hidle) hg.le)
  · exact hPmax

/-- For any legitimate receiver antenna count $N_b$ and fixed $(\mathbb{Q}, \beta, \mu)$,
`optimalTransmitPowerWithRelayBudget` maximizes Bob's covert rate over all `P_a` satisfying
`IsFeasibleP1WithRelayBudget`. -/
theorem bobCovertRate_le_optimalTransmitPowerWithRelayBudget {Q : Finset (Fin N)}
    {ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ} (hL : 0 < L) (hσb : 0 < σ_b_sq) (hσw : 0 < σ_w_sq)
    {H_rb : Matrix (Fin N_b) (Fin N) ℂ} {H_rw : Matrix (Fin N_w) (Fin N) ℂ}
    {H_ar : Matrix (Fin N) (Fin N_a) ℂ} {H_ab : Matrix (Fin N_b) (Fin N_a) ℂ}
    {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ} {β : Fin N → ℂ} {μ : Fin N → ℝ}
    (hU : 0 < (willieSignalCov H_rw (thetaMatrix Q β μ) H_ar H_aw).det.re) {P_a : ℝ}
    (hfeas : IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
      β μ P_a) :
    bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab ≤
      bobCovertRate
        (optimalTransmitPowerWithRelayBudget Q P_a_max P_r_max L ε σ_b_sq σ_w_sq H_rb H_rw
          H_ar H_aw β μ)
        σ_b_sq H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab := by
  rw [isFeasibleP1WithRelayBudget_iff_le_optimalTransmitPower Q ε P_a_max P_r_max σ_b_sq hL hσw
    H_rb H_rw H_ar H_aw β μ hU] at hfeas
  rcases hfeas with ⟨_, _, h0, hle⟩
  exact bobCovertRate_monotoneOn hσb H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab
    h0 (le_trans h0 hle) hle

/-- Counterexample showing that under integer blocklength $L > 0$ and all Section II standing
hypotheses, $P_a^*$ solving $\mathcal{D}_{01} = 2\epsilon^2$ (line 388) can strictly exceed
Alice's maximum transmit power budget $P_a^{\mathrm{max}}$, so $P_a^*$ itself can fail to satisfy
`IsFeasibleP1` and `IsFeasibleP1WithRelayBudget` even when $P_a^{\mathrm{max}}$ is feasible. -/
theorem errata_line388_threshold_exceeds_budget_counterexample :
    ∃ (Q : Finset (Fin 1)) (ε P_a_max P_r_max σ_b_sq σ_w_sq : ℝ) (L : ℕ)
      (H_rb H_rw H_ar H_aw : Matrix (Fin 1) (Fin 1) ℂ) (β : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
      activeCount Q = 1 ∧ 0 < ε ∧ 0 < P_a_max ∧ 0 < P_r_max ∧ 0 < (L : ℝ) ∧
      0 < σ_b_sq ∧ 0 < σ_w_sq ∧ σ_b_sq = σ_w_sq ∧ HasUnitPassiveModulus Q β ∧
      (∀ i : Fin 1, μ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
      H_rb ≠ 0 ∧ H_rw ≠ 0 ∧ H_ar ≠ 0 ∧ H_aw ≠ 0 ∧
      let Θ := thetaMatrix Q β μ; let Ψ := psiMatrix Q β μ
      let P_a_star := covertPowerThreshold (L : ℝ) ε σ_w_sq H_rw Θ Ψ H_ar H_aw
      0 < (willieSignalCov H_rw Θ H_ar H_aw).det.re ∧
      P_a_max < P_a_star ∧
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ P_a_max ∧
      ¬ IsFeasibleP1 Q ε P_a_max (L : ℝ) σ_w_sq H_rw H_ar H_aw β μ P_a_star ∧
      ¬ IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max (L : ℝ) σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw
        β μ P_a_star := by
  let H1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  let β0 : Fin 1 → ℂ := fun _ ↦ 1; let μ0 : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨Finset.univ, 1 / 2, 1 / 10, 2, 1, 1, 1, H1, H1, H1, H1, β0, μ0,
    by simp [activeCount_def], by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
    zero_lt_one, rfl, hasUnitPassiveModulus_univ _, fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
    one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, ?_⟩
  dsimp only
  simp only [Nat.cast_one]
  set Θ := thetaMatrix Finset.univ β0 μ0; set Ψ := psiMatrix Finset.univ β0 μ0
  have hΘ : Θ = 1 := by
    rw [show Θ = thetaMatrix Finset.univ β0 μ0 from rfl, thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  have hΨ : Ψ = 1 := by
    rw [show Ψ = psiMatrix Finset.univ β0 μ0 from rfl, psiMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [β0, μ0])
  have hUw_eq : willieSignalCov H1 Θ H1 H1 = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [willieSignalCov_def, effectiveWillieChannel_def, hΘ]
    ext i j; fin_cases i; fin_cases j; simp [H1, Matrix.mul_apply]; norm_num
  have hM_eq : willieNoiseCov H1 Ψ = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [willieNoiseCov_def, hΨ]
    ext i j; fin_cases i; fin_cases j; simp [H1]; norm_num
  have hUw_det : (willieSignalCov H1 Θ H1 H1).det.re = 4 := by
    rw [hUw_eq, Matrix.det_fin_one]; norm_num
  have hM_det : (willieNoiseCov H1 Ψ).det.re = 2 := by
    rw [hM_eq, Matrix.det_fin_one]; norm_num
  have hUw_pos : 0 < (willieSignalCov H1 Θ H1 H1).det.re := by rw [hUw_det]; norm_num
  have hKL_lt : willieKLDivergence 1 (1 / 10) 1 H1 Θ Ψ H1 H1 < 2 * (1 / 2 : ℝ) ^ 2 := by
    rw [willieKLDivergence_def, klDivergenceD01_def, willieSINR_def, hUw_det, hM_det]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
    norm_num at hlog ⊢; linarith
  have hstar_eq := willieKLDivergence_covertPowerThreshold zero_lt_one zero_lt_one (1 / 2 : ℝ)
    H1 Θ Ψ H1 H1 hUw_pos
  have hlt_star : (1 / 10 : ℝ) < covertPowerThreshold 1 (1 / 2) 1 H1 Θ Ψ H1 H1 := by
    by_contra! hle
    have hmono := monotoneOn_willieKLDivergence zero_le_one zero_lt_one H1 Θ Ψ H1 H1
      (covertPowerThreshold_nonneg _ _ _ _ _ _ _ _) (by norm_num) hle
    linarith
  have hPr : relayTransmitPower (1 / 10) 1 H1 Ψ ≤ 2 := by
    rw [show Ψ = psiMatrix Finset.univ β0 μ0 from rfl, relayTransmitPower_psiMatrix_eq_sum]
    simp [bobVecNormSq_def, H1, β0]; norm_num
  have hfeas : IsFeasibleP1WithRelayBudget Finset.univ (1 / 2) (1 / 10) 2 1 1 1 H1 H1 H1 H1
      β0 μ0 (1 / 10) :=
    ⟨⟨hKL_lt.le, hasUnitPassiveModulus_univ _, by norm_num, le_rfl⟩, hPr⟩
  have hnot : ¬ IsFeasibleP1 Finset.univ (1 / 2) (1 / 10) 1 1 H1 H1 H1 β0 μ0
      (covertPowerThreshold 1 (1 / 2) 1 H1 Θ Ψ H1 H1) := fun h ↦ by
    rw [isFeasibleP1_iff] at h; linarith [h.2.2.2]
  exact ⟨hUw_pos, hlt_star, hfeas, hnot, fun h ↦ hnot h.1⟩

/-- Remark 1 (limited relay budget): under a small active relay power budget $P_r^{\mathrm{max}}$,
splitting the budget forces $|\beta_n| < 1$ and active noise amplifies $\mathbf{R}$, so pure
passive reflection ($\mathbb{Q}_{\mathrm{pas}} = \emptyset$) can strictly outperform hybrid
active-passive operation ($\mathbb{Q}_{\mathrm{act}} \neq \emptyset$) in Bob's covert rate. -/
theorem remark1_passive_outperforms_active_of_limited_budget :
    ∃ (Q_act Q_pas : Finset (Fin 1)) (P_a σ_b_sq P_r_max : ℝ)
      (H_rb H_ar H_ab : Matrix (Fin 1) (Fin 1) ℂ) (β_act β_pas : Fin 1 → ℂ) (μ : Fin 1 → ℝ),
      activeCount Q_act = 1 ∧ activeCount Q_pas = 0 ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ 0 < P_r_max ∧ H_rb ≠ 0 ∧ H_ar ≠ 0 ∧
      HasUnitPassiveModulus Q_act β_act ∧ HasUnitPassiveModulus Q_pas β_pas ∧
      (∀ n ∈ Q_act, ‖β_act n‖ = equalShareBetaNorm P_r_max
        (σ_b_sq + P_a * bobVecNormSq H_rb n) (activeCount Q_act)) ∧
      (∀ n ∈ Q_act, ‖β_act n‖ < 1) ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q_act β_act μ) ≤ P_r_max ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q_pas β_pas μ) ≤ P_r_max ∧
      bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q_act β_act μ) (psiMatrix Q_act β_act μ)
          H_ar H_ab <
        bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q_pas β_pas μ) (psiMatrix Q_pas β_pas μ)
          H_ar H_ab := by
  let Q_act : Finset (Fin 1) := {0}
  let Q_pas : Finset (Fin 1) := ∅
  let β_act : Fin 1 → ℂ := fun _ ↦ ((1 / 2 : ℝ) : ℂ)
  let β_pas : Fin 1 → ℂ := fun _ ↦ 1
  let μ0 : Fin 1 → ℝ := fun _ ↦ 0
  have hβ_act_eq : ∀ n ∈ Q_act, ‖β_act n‖ = equalShareBetaNorm (1 / 2)
      (1 + 1 * bobVecNormSq (1 : Matrix (Fin 1) (Fin 1) ℂ) n) (activeCount Q_act) := by
    intro n hn
    have h0 : n = 0 := Finset.mem_singleton.mp hn
    subst h0
    have hbv : bobVecNormSq (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = 1 := by simp [bobVecNormSq_def]
    have hac : activeCount Q_act = 1 := by simp [activeCount_def, Q_act]
    rw [hbv, hac, equalShareBetaNorm_def]
    have hsq : (1 / 2 : ℝ) / ((1 : ℕ) * (1 + 1 * 1)) = (1 / 2) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num [β_act]
  have hβ_lt : ∀ n ∈ Q_act, ‖β_act n‖ < 1 := fun _ _ ↦ by norm_num [β_act]
  have hPr_act : relayTransmitPower 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (psiMatrix Q_act β_act μ0) ≤ 1 / 2 := by
    rw [relayTransmitPower_psiMatrix_eq_sum]
    simp [Q_act, bobVecNormSq_def, β_act]; norm_num
  have hPr_pas : relayTransmitPower 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (psiMatrix Q_pas β_pas μ0) ≤ 1 / 2 := by
    rw [relayTransmitPower_psiMatrix_eq_sum]; simp [Q_pas]
  have hΘ_act : thetaMatrix Q_act β_act μ0 = Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := by
    rw [thetaMatrix_def]; ext i j; fin_cases i; fin_cases j; simp [Q_act, β_act, μ0]
  have hΨ_act : psiMatrix Q_act β_act μ0 = Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := by
    rw [psiMatrix_def]; ext i j; fin_cases i; fin_cases j; simp [Q_act, β_act, μ0]
  have hR_act : bobNoiseCov (1 : Matrix (Fin 1) (Fin 1) ℂ) (psiMatrix Q_act β_act μ0) =
      Matrix.of fun _ _ ↦ (5 / 4 : ℂ) := by
    rw [bobNoiseCov_def, hΨ_act]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]; norm_num
  have hRinv_act : (bobNoiseCov (1 : Matrix (Fin 1) (Fin 1) ℂ) (psiMatrix Q_act β_act μ0))⁻¹ =
      Matrix.of fun _ _ ↦ (4 / 5 : ℂ) := by
    apply Matrix.inv_eq_left_inv; rw [hR_act]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hUb_act : bobSignalCov (1 : Matrix (Fin 1) (Fin 1) ℂ) (thetaMatrix Q_act β_act μ0)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.of fun _ _ ↦ (1 / 4 : ℂ) := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ_act]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]; norm_num
  have hrate_act : bobCovertRate 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (thetaMatrix Q_act β_act μ0)
      (psiMatrix Q_act β_act μ0) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = Real.logb 2 (6 / 5) := by
    rw [bobCovertRate_def, bobOmegaMatrix_def, hUb_act, hRinv_act, div_one, Complex.ofReal_one,
      one_smul, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one]
    congr 1; norm_num
  have hΘ_pas : thetaMatrix Q_pas β_pas μ0 = 1 := by
    rw [thetaMatrix_def, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i; simp [Q_pas, β_pas, μ0])
  have hΨ_pas : psiMatrix Q_pas β_pas μ0 = 0 := by
    rw [psiMatrix_def]; ext i j; fin_cases i; fin_cases j; simp [Q_pas]
  have hUb_pas : bobSignalCov (1 : Matrix (Fin 1) (Fin 1) ℂ) (thetaMatrix Q_pas β_pas μ0)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ_pas]; simp
  have hR_pas : bobNoiseCov (1 : Matrix (Fin 1) (Fin 1) ℂ) (psiMatrix Q_pas β_pas μ0) = 1 := by
    rw [bobNoiseCov_def, hΨ_pas]; simp
  have hrate_pas : bobCovertRate 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (thetaMatrix Q_pas β_pas μ0)
      (psiMatrix Q_pas β_pas μ0) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = Real.logb 2 2 := by
    rw [bobCovertRate_def, bobOmegaMatrix_def, hUb_pas, hR_pas, div_one, Complex.ofReal_one,
      one_smul, inv_one, Matrix.mul_one, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq]
    congr 1; norm_num
  refine ⟨Q_act, Q_pas, 1, 1, 1 / 2, 1, 1, 0, β_act, β_pas, μ0,
    by simp [activeCount_def, Q_act], by simp [activeCount_def, Q_pas],
    zero_lt_one, zero_lt_one, by norm_num, one_ne_zero, one_ne_zero,
    fun i hi ↦ by fin_cases i; simp [Q_act] at hi,
    hasUnitPassiveModulus_of_norm_eq_one _ (fun _ ↦ norm_one),
    hβ_act_eq, hβ_lt, hPr_act, hPr_pas, ?_⟩
  rw [hrate_act, hrate_pas]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

/-- Remark 1 (strict monotonicity in active count under limited budget): for fixed channel matrices
and a tight active relay power budget $P_r^{\mathrm{max}}$, equal-power sharing across a larger
active subset ($K_2 = 2 > 1 = K_1$) forces strictly smaller relay amplification
($|\beta^{(2)}| < |\beta^{(1)}| < 1$) and yields a strictly lower Bob covert rate than a smaller
active subset ($K_1 = 1$). -/
theorem remark1_smaller_activeCount_outperforms_larger :
    ∃ (Q₁ Q₂ : Finset (Fin 2)) (P_a σ_b_sq P_r_max : ℝ)
      (H_rb : Matrix (Fin 1) (Fin 2) ℂ) (H_ar : Matrix (Fin 2) (Fin 1) ℂ)
      (H_ab : Matrix (Fin 1) (Fin 1) ℂ) (β₁ β₂ : Fin 2 → ℂ) (μ : Fin 2 → ℝ),
      activeCount Q₁ = 1 ∧ activeCount Q₂ = 2 ∧ activeCount Q₁ < activeCount Q₂ ∧
      0 < P_a ∧ 0 < σ_b_sq ∧ 0 < P_r_max ∧ H_rb ≠ 0 ∧ H_ar ≠ 0 ∧
      HasUnitPassiveModulus Q₁ β₁ ∧ HasUnitPassiveModulus Q₂ β₂ ∧
      (∀ n ∈ Q₁, ‖β₁ n‖ = equalShareBetaNorm P_r_max
        (σ_b_sq + P_a * bobVecNormSq H_rb n) (activeCount Q₁)) ∧
      (∀ n ∈ Q₂, ‖β₂ n‖ = equalShareBetaNorm P_r_max
        (σ_b_sq + P_a * bobVecNormSq H_rb n) (activeCount Q₂)) ∧
      (∀ n₁ ∈ Q₁, ∀ n₂ ∈ Q₂, ‖β₂ n₂‖ < ‖β₁ n₁‖ ∧ ‖β₁ n₁‖ < 1) ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q₁ β₁ μ) ≤ P_r_max ∧
      relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q₂ β₂ μ) ≤ P_r_max ∧
      bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q₂ β₂ μ) (psiMatrix Q₂ β₂ μ) H_ar H_ab <
        bobCovertRate P_a σ_b_sq H_rb (thetaMatrix Q₁ β₁ μ) (psiMatrix Q₁ β₁ μ) H_ar H_ab := by
  let Q₁ : Finset (Fin 2) := {0}
  let Q₂ : Finset (Fin 2) := Finset.univ
  let H_rb : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let H_ar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let H_ab : Matrix (Fin 1) (Fin 1) ℂ := 0
  let r : ℝ := Real.sqrt (1 / 8)
  let β₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then ((1 / 2 : ℝ) : ℂ) else 1
  let β₂ : Fin 2 → ℂ := fun _ ↦ (r : ℂ)
  let μ0 : Fin 2 → ℝ := fun _ ↦ 0
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r * r = 1 / 8 := Real.mul_self_sqrt (by norm_num)
  have hrc_sq : (r : ℂ) * (r : ℂ) = ((1 / 8 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hr_sq]
  have hH_rb : H_rb ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_rb] at this
  have hH_ar : H_ar ≠ 0 := fun h ↦ by
    have := congrArg (fun M ↦ M 0 0) h; simp [H_ar] at this
  have hbv : ∀ n : Fin 2, bobVecNormSq H_rb n = 1 := fun _ ↦ by
    simp [bobVecNormSq_def, H_rb]
  have hβ₁_eq : ∀ n ∈ Q₁, ‖β₁ n‖ = equalShareBetaNorm (1 / 2)
      (1 + 1 * bobVecNormSq H_rb n) (activeCount Q₁) := fun n hn ↦ by
    have h0 : n = 0 := Finset.mem_singleton.mp hn
    subst h0
    rw [hbv 0, show activeCount Q₁ = 1 by simp [activeCount_def, Q₁], equalShareBetaNorm_def]
    have hsq : (1 / 2 : ℝ) / ((1 : ℕ) * (1 + 1 * 1)) = (1 / 2) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num [β₁]
  have hβ₂_eq : ∀ n ∈ Q₂, ‖β₂ n‖ = equalShareBetaNorm (1 / 2)
      (1 + 1 * bobVecNormSq H_rb n) (activeCount Q₂) := fun n _ ↦ by
    rw [hbv n, show activeCount Q₂ = 2 by simp [activeCount_def, Q₂], equalShareBetaNorm_def]
    have h18 : (1 / 2 : ℝ) / ((2 : ℕ) * (1 + 1 * 1)) = 1 / 8 := by norm_num
    rw [h18, show ‖β₂ n‖ = r by simp [β₂, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]]
  have hcomp : ∀ n₁ ∈ Q₁, ∀ n₂ ∈ Q₂, ‖β₂ n₂‖ < ‖β₁ n₁‖ ∧ ‖β₁ n₁‖ < 1 := fun n₁ hn₁ n₂ _ ↦ by
    have h0 : n₁ = 0 := Finset.mem_singleton.mp hn₁
    subst h0
    have hn₂ : ‖β₂ n₂‖ = r := by simp [β₂, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
    have hn₁ : ‖β₁ 0‖ = 1 / 2 := by norm_num [β₁]
    rw [hn₂, hn₁]
    refine ⟨?_, by norm_num⟩
    have hlt : r < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt14 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hPr₁ : relayTransmitPower 1 1 H_rb (psiMatrix Q₁ β₁ μ0) ≤ 1 / 2 := by
    rw [relayTransmitPower_psiMatrix_eq_sum]; simp [Q₁, hbv, β₁]; norm_num
  have hPr₂ : relayTransmitPower 1 1 H_rb (psiMatrix Q₂ β₂ μ0) ≤ 1 / 2 := by
    rw [relayTransmitPower_psiMatrix_eq_sum]
    have hnorm2 : ∀ n : Fin 2, ‖β₂ n‖ ^ 2 = 1 / 8 := fun n ↦ by
      rw [show ‖β₂ n‖ = r by simp [β₂, Complex.norm_real, Real.norm_of_nonneg hr_nonneg], sq, hr_sq]
    simp [Q₂, hbv, hnorm2]; norm_num
  have hΘ₁ : thetaMatrix Q₁ β₁ μ0 =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℂ) else 1) := by
    rw [thetaMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q₁, β₁, μ0])
  have hΨ₁ : psiMatrix Q₁ β₁ μ0 =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℂ) else 0) := by
    rw [psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by fin_cases i <;> simp [Q₁, β₁, μ0])
  have hR₁ : bobNoiseCov H_rb (psiMatrix Q₁ β₁ μ0) = Matrix.of fun _ _ ↦ (5 / 4 : ℂ) := by
    rw [bobNoiseCov_def, hΨ₁]; ext i j; fin_cases i; fin_cases j
    simp [H_rb, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hR₁_inv : (bobNoiseCov H_rb (psiMatrix Q₁ β₁ μ0))⁻¹ = Matrix.of fun _ _ ↦ (4 / 5 : ℂ) := by
    apply Matrix.inv_eq_left_inv; rw [hR₁]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hUb₁ : bobSignalCov H_rb (thetaMatrix Q₁ β₁ μ0) H_ar H_ab =
      Matrix.of fun _ _ ↦ (9 / 4 : ℂ) := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ₁]; ext i j; fin_cases i; fin_cases j
    simp [H_rb, H_ar, H_ab, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrate₁ : bobCovertRate 1 1 H_rb (thetaMatrix Q₁ β₁ μ0) (psiMatrix Q₁ β₁ μ0) H_ar H_ab =
      Real.logb 2 (14 / 5) := by
    rw [bobCovertRate_def, bobOmegaMatrix_def, hUb₁, hR₁_inv, div_one, Complex.ofReal_one,
      one_smul, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one]
    congr 1; norm_num
  have hΘ₂ : thetaMatrix Q₂ β₂ μ0 = Matrix.diagonal (fun _ : Fin 2 ↦ (r : ℂ)) := by
    rw [thetaMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      simp [Q₂, β₂, μ0, Complex.norm_real, Real.norm_of_nonneg hr_nonneg])
  have hΨ₂ : psiMatrix Q₂ β₂ μ0 = Matrix.diagonal (fun _ : Fin 2 ↦ (r : ℂ)) := by
    rw [psiMatrix_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      simp [Q₂, β₂, μ0, Complex.norm_real, Real.norm_of_nonneg hr_nonneg])
  have hR₂ : bobNoiseCov H_rb (psiMatrix Q₂ β₂ μ0) = Matrix.of fun _ _ ↦ (5 / 4 : ℂ) := by
    rw [bobNoiseCov_def, hΨ₂]; ext i j; fin_cases i; fin_cases j
    simp [H_rb, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, hrc_sq]; norm_num
  have hR₂_inv : (bobNoiseCov H_rb (psiMatrix Q₂ β₂ μ0))⁻¹ = Matrix.of fun _ _ ↦ (4 / 5 : ℂ) := by
    apply Matrix.inv_eq_left_inv; rw [hR₂]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hUb₂ : bobSignalCov H_rb (thetaMatrix Q₂ β₂ μ0) H_ar H_ab =
      Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := by
    rw [bobSignalCov_def, effectiveBobChannel_def, hΘ₂]; ext i j; fin_cases i; fin_cases j
    suffices ((r : ℂ) + (r : ℂ)) * ((r : ℂ) + (r : ℂ)) = (1 / 2 : ℂ) by
      simpa [H_rb, H_ar, H_ab, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] using this
    calc ((r : ℂ) + (r : ℂ)) * ((r : ℂ) + (r : ℂ))
        = 4 * ((r : ℂ) * (r : ℂ)) := by ring
      _ = (1 / 2 : ℂ) := by rw [hrc_sq]; norm_num
  have hrate₂ : bobCovertRate 1 1 H_rb (thetaMatrix Q₂ β₂ μ0) (psiMatrix Q₂ β₂ μ0) H_ar H_ab =
      Real.logb 2 (7 / 5) := by
    rw [bobCovertRate_def, bobOmegaMatrix_def, hUb₂, hR₂_inv, div_one, Complex.ofReal_one,
      one_smul, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one]
    congr 1; norm_num
  refine ⟨Q₁, Q₂, 1, 1, 1 / 2, H_rb, H_ar, H_ab, β₁, β₂, μ0,
    by simp [activeCount_def, Q₁], by simp [activeCount_def, Q₂],
    by simp [activeCount_def, Q₁, Q₂], zero_lt_one, zero_lt_one, by norm_num, hH_rb, hH_ar,
    fun i hi ↦ by
      fin_cases i
      · simp [Q₁] at hi
      · change ‖β₁ 1‖ = 1; norm_num [β₁],
    fun _ hi ↦ by simp [Q₂] at hi,
    hβ₁_eq, hβ₂_eq, hcomp, hPr₁, hPr₂, ?_⟩
  rw [hrate₂, hrate₁]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

end Papers.arxiv_2203_12223
