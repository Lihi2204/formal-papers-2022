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

public import Mathlib.Analysis.Convex.Function
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.LaplaceTransforms
public import Papers.arxiv_2204_01900.HarvestedPower
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Ergodic Spectral Efficiency Bounds and High-SNR Asymptotic Rate Analysis

This module formalizes the ergodic spectral efficiency (ergodic rate) upper bounds for the
cell-center full-duplex relay device $D_1$ and cell-edge device $D_2$, the high-SNR asymptotic
ergodic rate limit for $D_2$ as $P_t \to \infty$ under non-linear RF energy harvesting saturation,
an explicit counterexample to the sign typo in the printed Device 1 ergodic rate bound, and joint
intended-domain non-vacuity on the benchmark simulation parameters.

## Main declarations

* `Papers.arxiv_2204_01900.log2`, `Papers.arxiv_2204_01900.ergodicRateD1`,
  `Papers.arxiv_2204_01900.ergodicRateD2`: base-2 logarithm, concavity of $u \mapsto \log_2(1+u)$
  on $[0, \infty)$ (`concaveOn_log2_one_add`), probability-space Jensen upper bound
  (`integral_log2_one_add_le`), and ergodic rate functionals for $D_1$ and $D_2$.
* `Papers.arxiv_2204_01900.integral_inv_add_expMeasure_scale`,
  `Papers.arxiv_2204_01900.ergodicRateD1UpperBound`,
  `Papers.arxiv_2204_01900.ergodicRateD1_le`,
  `Papers.arxiv_2204_01900.ergodicRateD1_no_si_le`,
  `Papers.arxiv_2204_01900.ergodicRateD1_system_le`: Stieltjes--Laplace expectation of
  $(I_{\mathrm{SI}} + \sigma^2)^{-1}$, repaired Jensen upper bound on the ergodic rate of $D_1$,
  ideal zero-self-interference specialization, and end-to-end system corollary.
* `Papers.arxiv_2204_01900.ergodicRateD1SourceBound`,
  `Papers.arxiv_2204_01900.erratum_theo_ERD1_source_not_upper_bound`: verbatim printed right-hand
  side of Eq. (32) and an explicit product probability space counterexample showing that
  the printed negative exponent makes the expression strictly smaller than `ergodicRateD1`.
* `Papers.arxiv_2204_01900.expectation_sinrD2S_eq`,
  `Papers.arxiv_2204_01900.ergodicRateD2UpperBound`,
  `Papers.arxiv_2204_01900.ergodicRateD2_le`,
  `Papers.arxiv_2204_01900.ergodicRateD2_no_relay_le`,
  `Papers.arxiv_2204_01900.ergodicRateD2_system_le`: exact $\Gamma(-1, \cdot)$ expectation of the
  direct RIS-cascade SINR at $D_2$, Jensen upper bound on the combined MRC ergodic rate of $D_2$,
  non-cooperative zero-relay-power specialization, and end-to-end system corollary.
* `Papers.arxiv_2204_01900.asymptoticErgodicRateD2`,
  `Papers.arxiv_2204_01900.expectation_asymptoticErgodicRateD2_eq`,
  `Papers.arxiv_2204_01900.tendsto_ergodicRateD2_atTop`: closed-form high-SNR ergodic rate of
  $D_2$ and genuine dominated-convergence limit $\lim_{P_t \to \infty} R_2(P_t) = R_2^\infty$.
* `Papers.arxiv_2204_01900.joint_nonvacuity_ergodicRate_tableI`: joint intended-domain
  instantiation on the benchmark simulation parameters over an explicit five-factor product
  probability space.

## Source correspondence

* `arXiv:2204.01900v1`, Section IV-C, Theorem 3 and Eq. (32) (Device 1 ergodic rate bound).
* `arXiv:2204.01900v1`, Section IV-D, Theorem 4 (Eq. (34), Device 2 ergodic rate bound) and
  Corollary 1 (Eq. (36), high-SNR asymptotic ergodic rate of $D_2$).
-/

public section

namespace Papers.arxiv_2204_01900

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Topology

/-! ### Binary Logarithm, Concavity, and Ergodic Rate Functionals -/

/-- Base-2 logarithm $\log_2(x) = \frac{\ln x}{\ln 2}$. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

theorem log2_def (x : ℝ) : log2 x = Real.log x / Real.log 2 := by
  rfl

@[simp, grind =]
theorem log2_one : log2 1 = 0 := by
  simp [log2_def]

/-- Nonnegativity of `log2 x` for $x \ge 1$. -/
theorem log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x := by
  rw [log2_def]
  exact div_nonneg (Real.log_nonneg hx) (Real.log_pos one_lt_two).le

/-- Monotonicity of `log2` on $(0, \infty)$. -/
theorem log2_monoOn : MonotoneOn log2 (Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  rw [log2_def, log2_def]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

private lemma log2_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    log2 (1 + x) ≤ x / Real.log 2 := by
  rw [log2_def]
  have hpos : 0 < 1 + x := by linarith
  have hlog : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le

/-- Concavity of the Shannon spectral-efficiency map $u \mapsto \log_2(1 + u)$ on $[0, \infty)$. -/
theorem concaveOn_log2_one_add :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ log2 (1 + u)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx1 : (1 + x : ℝ) ∈ Ioi (0 : ℝ) := by
    change 0 < 1 + x
    have hx0 : 0 ≤ x := hx
    linarith
  have hy1 : (1 + y : ℝ) ∈ Ioi (0 : ℝ) := by
    change 0 < 1 + y
    have hy0 : 0 ≤ y := hy
    linarith
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  have hcomb : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
    linear_combination hab
  rw [hcomb] at hlog
  rw [log2_def, log2_def, log2_def]
  have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  calc
    a * (Real.log (1 + x) / Real.log 2) + b * (Real.log (1 + y) / Real.log 2)
      = (a * Real.log (1 + x) + b * Real.log (1 + y)) / Real.log 2 := by ring
    _ ≤ Real.log (1 + (a * x + b * y)) / Real.log 2 := hdiv

/-- Integrability of $\omega \mapsto \log_2(1 + S(\omega))$ whenever $S$ is integrable and almost
everywhere nonnegative. -/
theorem integrable_log2_one_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ}
    (hS : Integrable S P) (hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω) :
    Integrable (fun ω ↦ log2 (1 + S ω)) P := by
  have hmeas_fn : Measurable fun u : ℝ ↦ log2 (1 + u) := by
    simp only [log2_def]
    fun_prop
  refine (hS.div_const (Real.log 2)).mono'
    (hmeas_fn.comp_aemeasurable hS.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hS_nn] with ω hω
  rw [Real.norm_of_nonneg (log2_nonneg (by linarith))]
  exact log2_one_add_le hω

/-- Probability-space Jensen inequality for Shannon spectral efficiency: if $S$ is integrable and
almost everywhere nonnegative under a probability measure $P$, then
$\mathbb{E}[\log_2(1 + S)] \le \log_2(1 + \mathbb{E}[S])$. -/
theorem integral_log2_one_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : Integrable S P) (hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω) :
    ∫ ω, log2 (1 + S ω) ∂P ≤ log2 (1 + ∫ ω, S ω ∂P) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ log2 (1 + u)) (Ici (0 : ℝ)) := by
    intro u (hu : 0 ≤ u)
    have hne : (1 : ℝ) + u ≠ 0 := by linarith
    have hc : ContinuousAt (fun v : ℝ ↦ Real.log (1 + v) / Real.log 2) u :=
      (((continuous_const.add continuous_id).continuousAt.log hne).div_const _)
    exact (hc.congr (Eventually.of_forall fun v ↦ (log2_def (1 + v)).symm)).continuousWithinAt
  exact concaveOn_log2_one_add.le_map_integral hcont isClosed_Ici hS_nn hS
    (integrable_log2_one_add hS hS_nn)

/-- Ergodic spectral efficiency $\mathbb{E}[\log_2(1 + \mathrm{SINR}_{D_1}^{x_1})]$ of the
cell-center full-duplex relay device $D_1$. -/
noncomputable def ergodicRateD1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h1Sq isi : Ω → ℝ) (Pt ρ α1 σSq : ℝ) : ℝ :=
  ∫ ω, log2 (1 + sinrD1x1 (h1Sq ω) (isi ω) Pt ρ α1 σSq) ∂P

theorem ergodicRateD1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h1Sq isi : Ω → ℝ) (Pt ρ α1 σSq : ℝ) :
    ergodicRateD1 P h1Sq isi Pt ρ α1 σSq =
      ∫ ω, log2 (1 + sinrD1x1 (h1Sq ω) (isi ω) Pt ρ α1 σSq) ∂P := by
  rfl

/-- Ergodic spectral efficiency $\mathbb{E}[\log_2(1 + \mathrm{SINR}_{D_2}^{x_2})]$ of the
cell-edge device $D_2$ under maximum-ratio combining. -/
noncomputable def ergodicRateD2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h2Sq ph h12Sq : Ω → ℝ) (Pt α1 α2 σSq : ℝ) : ℝ :=
  ∫ ω, log2 (1 + sinrD2 (h2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq) ∂P

theorem ergodicRateD2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h2Sq ph h12Sq : Ω → ℝ) (Pt α1 α2 σSq : ℝ) :
    ergodicRateD2 P h2Sq ph h12Sq Pt α1 α2 σSq =
      ∫ ω, log2 (1 + sinrD2 (h2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq) ∂P := by
  rfl

/-! ### Section IV-C: Device 1 Ergodic Rate Upper Bound and Source Discrepancy Counterexample -/

private lemma ae_pos_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a r : ℝ} {X : Ω → ℝ} (hX : HasLaw X (ProbabilityTheory.gammaMeasure a r) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  rw [ae_iff, hX.measure_eq (p := fun x : ℝ ↦ ¬ 0 < x) measurableSet_Ioi.compl]
  exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure a r)

private lemma integrable_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {X : Ω → ℝ}
    (hX : HasLaw X (ProbabilityTheory.gammaMeasure a r) P) : Integrable X P := by
  refine hX.integrable ?_
  change Integrable (fun x : ℝ ↦ x) _
  simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1

private lemma integrable_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} (hr : 0 < r) {X : Ω → ℝ}
    (hX : HasLaw X (ProbabilityTheory.expMeasure r) P) : Integrable X P := by
  refine hX.integrable ?_
  change Integrable (fun x : ℝ ↦ x) _
  simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1

private lemma integrable_inv_add_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μSI σSq : ℝ} (hμSI : 0 < μSI) (hσ : 0 < σSq) {isi : Ω → ℝ}
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure μSI⁻¹) P) :
    Integrable (fun ω ↦ 1 / (isi ω + σSq)) P := by
  have hr : 0 < μSI⁻¹ := inv_pos.mpr hμSI
  have hg_int : Integrable (fun x : ℝ ↦ 1 / (x + σSq)) (ProbabilityTheory.expMeasure μSI⁻¹) := by
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr]
    refine IntegrableOn.congr_fun
      ((Real.integrableOn_exp_neg_mul_div_add_Ioi hr hσ).const_mul μSI⁻¹)
      (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    ring
  exact hisi.integrable_comp hg_int

/-- Exact expectation $\mathbb{E}[(I_{\mathrm{SI}} + \sigma^2)^{-1}] =
-\frac{e^{\sigma^2 / \mu_{\mathrm{SI}}} \mathrm{Ei}(-\sigma^2 / \mu_{\mathrm{SI}})}
{\mu_{\mathrm{SI}}}$ when $I_{\mathrm{SI}}$ has scale-$\mu_{\mathrm{SI}}$ Exponential law
`expMeasure μSI⁻¹` (Gradshteyn & Ryzhik 3.352.4). -/
theorem integral_inv_add_expMeasure_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μSI σSq : ℝ} (hμSI : 0 < μSI) (hσ : 0 < σSq) {isi : Ω → ℝ}
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure μSI⁻¹) P) :
    ∫ ω, 1 / (isi ω + σSq) ∂P =
      -Real.exp (σSq / μSI) * Real.cauchyExpIntegral (-(σSq / μSI)) / μSI := by
  have hr : 0 < μSI⁻¹ := inv_pos.mpr hμSI
  have hcomp :=
    hisi.integral_comp (f := fun x : ℝ ↦ 1 / (x + σSq))
      (Measurable.aestronglyMeasurable (by fun_prop))
  change ∫ ω, 1 / (isi ω + σSq) ∂P = _ at hcomp
  rw [hcomp, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr :
      (∫ x in Ioi (0 : ℝ), (μSI⁻¹ * Real.exp (-(μSI⁻¹ * x))) • (1 / (x + σSq))) =
        ∫ x in Ioi (0 : ℝ), μSI⁻¹ * (Real.exp (-(μSI⁻¹ * x)) / (x + σSq)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [smul_eq_mul]
      ring
  rw [hcongr, integral_const_mul,
    Real.integral_Ioi_exp_neg_mul_div_add_eq_cauchyExpIntegral hr hσ]
  have hdiv : σSq * μSI⁻¹ = σSq / μSI := div_eq_mul_inv σSq μSI |>.symm
  rw [hdiv]
  ring

/-- Repaired closed-form Jensen upper bound on the ergodic spectral efficiency of $D_1$,
incorporating the positive exponential factor $e^{\sigma^2 / (\omega k_{P_H}\theta_{P_H})}$ from
the Stieltjes--Laplace derivation (`\label{eq:ERD1}`). -/
noncomputable def ergodicRateD1UpperBound
    (βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH : ℝ) : ℝ :=
  log2 (1 - βss * βs1 * k1 * θ1 * (1 - ρ) * Pt * α1 *
    Real.exp (σSq / (ωSI * kPH * θPH)) *
    Real.cauchyExpIntegral (-(σSq / (ωSI * kPH * θPH))) / (ωSI * kPH * θPH))

theorem ergodicRateD1UpperBound_def (βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH : ℝ) :
    ergodicRateD1UpperBound βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH =
      log2 (1 - βss * βs1 * k1 * θ1 * (1 - ρ) * Pt * α1 *
        Real.exp (σSq / (ωSI * kPH * θPH)) *
        Real.cauchyExpIntegral (-(σSq / (ωSI * kPH * θPH))) / (ωSI * kPH * θPH)) := by
  rfl

/-- Device 1 ergodic spectral efficiency upper bound (`\label{eq:ERD1}`): for independent
small-scale cascaded gain $X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1)$ and residual
self-interference power
$I_{\mathrm{SI}} \sim \mathrm{Exponential}((\omega k_{P_H}\theta_{P_H})^{-1})$,
`ergodicRateD1` is bounded above by `ergodicRateD1UpperBound`. -/
theorem ergodicRateD1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k1 θ1 βss βs1 ρ Pt α1 σSq ωSI kPH θPH : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1)
    (hβss : 0 ≤ βss) (hβs1 : 0 ≤ βs1) (hρ : ρ ≤ 1) (hPt : 0 ≤ Pt) (hα1 : 0 ≤ α1)
    (hσ : 0 < σSq) (hω : 0 < ωSI) (hkPH : 0 < kPH) (hθPH : 0 < θPH) {X1Sq isi : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure (ωSI * kPH * θPH)⁻¹) P)
    (hind : IndepFun X1Sq isi P) :
    ergodicRateD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 σSq ≤
      ergodicRateD1UpperBound βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH := by
  have hμSI : 0 < ωSI * kPH * θPH := by positivity
  let c := βss * βs1 * (1 - ρ) * Pt * α1
  let S : Ω → ℝ := fun ω ↦ sinrD1x1 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 σSq
  have hS_eq : S = fun ω ↦ (c * X1Sq ω) * (1 / (isi ω + σSq)) := by
    ext ω
    simp only [S, c, sinrD1x1_def]
    ring
  have hX1_int : Integrable X1Sq P := integrable_of_hasLaw_gammaMeasure hk1 (inv_pos.mpr hθ1) hX1
  have hisi_int : Integrable (fun ω ↦ 1 / (isi ω + σSq)) P :=
    integrable_inv_add_of_hasLaw_expMeasure hμSI hσ hisi
  have hind_prod : IndepFun (fun ω ↦ c * X1Sq ω) (fun ω ↦ 1 / (isi ω + σSq)) P :=
    hind.comp (φ := fun x : ℝ ↦ c * x) (ψ := fun y : ℝ ↦ 1 / (y + σSq))
      (by fun_prop) (by fun_prop)
  have hS_int : Integrable S P := by
    rw [hS_eq]
    exact hind_prod.integrable_mul (hX1_int.const_mul c) hisi_int
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω := by
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hX1,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hisi] with ω h1 h2
    exact sinrD1x1_nonneg (by positivity) h2.le hPt hρ hα1 hσ.le
  rw [ergodicRateD1_def, ergodicRateD1UpperBound_def]
  refine (integral_log2_one_add_le hS_int hS_nn).trans_eq ?_
  congr 1
  rw [hS_eq, hind_prod.integral_fun_mul_eq_mul_integral
    (hX1_int.const_mul c).aestronglyMeasurable hisi_int.aestronglyMeasurable,
    integral_const_mul, hX1.integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hk1 (inv_pos.mpr hθ1),
    integral_inv_add_expMeasure_scale hμSI hσ hisi, div_inv_eq_mul]
  simp only [c]
  ring

/-- Ideal zero-self-interference specialization of the Device 1 ergodic spectral efficiency upper
bound: when $I_{\mathrm{SI}} = 0$ almost everywhere (corresponding to $\rho = 0$ or $\omega = 0$),
$\mathbb{E}[\log_2(1 + \mathrm{SINR}_{D_1}^{x_1})] \le
\log_2\!\left(1 + \frac{\beta_{ss}\beta_{s1} k_1 \theta_1 (1 - \rho) P_t \alpha_1}
{\sigma^2}\right)$. -/
theorem ergodicRateD1_no_si_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k1 θ1 βss βs1 ρ Pt α1 σSq : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1)
    (hβss : 0 ≤ βss) (hβs1 : 0 ≤ βs1) (hρ : ρ ≤ 1) (hPt : 0 ≤ Pt) (hα1 : 0 ≤ α1)
    (hσ : 0 < σSq) {X1Sq isi : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : isi =ᵐ[P] 0) :
    ergodicRateD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 σSq ≤
      log2 (1 + βss * βs1 * k1 * θ1 * (1 - ρ) * Pt * α1 / σSq) := by
  let S0 : Ω → ℝ := fun ω ↦ (βss * βs1 * (1 - ρ) * Pt * α1 / σSq) * X1Sq ω
  have hX1_int : Integrable X1Sq P := integrable_of_hasLaw_gammaMeasure hk1 (inv_pos.mpr hθ1) hX1
  have hS0_int : Integrable S0 P := hX1_int.const_mul _
  have hS0_nn : ∀ᵐ ω ∂P, 0 ≤ S0 ω := by
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hX1] with ω hω
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
    dsimp [S0]
    positivity
  have hcongr :
      (fun ω ↦ log2 (1 + sinrD1x1 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 σSq)) =ᵐ[P]
        fun ω ↦ log2 (1 + S0 ω) := by
    filter_upwards [hisi] with ω hω0
    have h0 : isi ω = 0 := hω0
    have hsinr : sinrD1x1 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 σSq = S0 ω := by
      simp only [S0, sinrD1x1_def, h0, zero_add]
      ring
    rw [hsinr]
  rw [ergodicRateD1_def, integral_congr_ae hcongr]
  refine (integral_log2_one_add_le hS0_int hS0_nn).trans_eq ?_
  congr 1
  dsimp [S0]
  rw [integral_const_mul, hX1.integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hk1 (inv_pos.mpr hθ1), div_inv_eq_mul]
  ring

/-- End-to-end system corollary for the Device 1 ergodic rate upper bound, wiring Nakagami-$m$
cascade parameters (`nakagamiMean`, `gammaShapeX1`, `gammaScaleX1`, `k1Param`, `theta1Param`) and
moment-matched non-linear EH parameters (`zetaParam`, `harvestedPowerShape`,
`harvestedPowerScale`) into `ergodicRateD1_le`. -/
theorem ergodicRateD1_system_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) {mss ms1 Pth a b ρ Pt α1 βss βs1 ωSI σSq : ℝ}
    (hmss : 0 < mss) (hms1 : 0 < ms1) (hPth : 0 < Pth) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hPt : 0 < Pt) (hα1 : 0 ≤ α1) (hβss : 0 < βss) (hβs1 : 0 < βs1) (hω : 0 < ωSI)
    (hσ : 0 < σSq)
    (hsmall :
      0 < 1 + Real.exp (a * b) *
        (1 - 2 * zetaParam a Pt ρ βss βs1
          (theta1Param
            (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
            (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))
    {X1Sq isi : Ω → ℝ}
    (hX1 :
      HasLaw X1Sq
        (ProbabilityTheory.gammaMeasure
          (k1Param
            (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
            (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
          (theta1Param
            (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
            (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))⁻¹) P)
    (hisi :
      HasLaw isi
        (ProbabilityTheory.expMeasure
          (ωSI *
            harvestedPowerShape
              (k1Param
                (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
                (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
              a b
              (zetaParam a Pt ρ βss βs1
                (theta1Param
                  (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
                  (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))) *
            harvestedPowerScale Pth
              (k1Param
                (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
                (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
              a b
              (zetaParam a Pt ρ βss βs1
                (theta1Param
                  (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
                  (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))⁻¹) P)
    (hind : IndepFun X1Sq isi P) :
    let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam a Pt ρ βss βs1 θ1
    let kPH := harvestedPowerShape k1 a b ζ
    let θPH := harvestedPowerScale Pth k1 a b ζ
    ergodicRateD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 σSq ≤
      ergodicRateD1UpperBound βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH := by
  intro kX1 θX1 k1 θ1 ζ kPH θPH
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos hN hmss hms1
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos hmss hms1
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ : 0 < ζ := zetaParam_pos ha hPt hρ0 hβss hβs1 hθ1
  have hkPH : 0 < kPH := harvestedPowerShape_pos hk1 hζ hsmall
  have hθPH : 0 < θPH := harvestedPowerScale_pos hPth hk1 hζ hsmall
  exact ergodicRateD1_le hk1 hθ1 hβss.le hβs1.le hρ1 hPt.le hα1 hσ hω hkPH hθPH hX1 hisi hind

/-- Verbatim printed expression from `\label{eq:ERD1}` (`main_v2b.tex`, line 451), containing the
negative exponent $-\frac{\sigma^2}{\omega k_{P_H}\theta_{P_H}}$ in the exponential factor. -/
noncomputable def ergodicRateD1SourceBound
    (βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH : ℝ) : ℝ :=
  log2 (1 - βss * βs1 * k1 * θ1 * (1 - ρ) * Pt * α1 *
    Real.exp (-σSq / (ωSI * kPH * θPH)) *
    Real.cauchyExpIntegral (-(σSq / (ωSI * kPH * θPH))) / (ωSI * kPH * θPH))

theorem ergodicRateD1SourceBound_def (βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH : ℝ) :
    ergodicRateD1SourceBound βss βs1 k1 θ1 ρ Pt α1 σSq ωSI kPH θPH =
      log2 (1 - βss * βs1 * k1 * θ1 * (1 - ρ) * Pt * α1 *
        Real.exp (-σSq / (ωSI * kPH * θPH)) *
        Real.cauchyExpIntegral (-(σSq / (ωSI * kPH * θPH))) / (ωSI * kPH * θPH)) := by
  rfl

/-- Explicit product-space counterexample refuting the printed negative-exponent formula
`ergodicRateD1SourceBound` (`\label{eq:ERD1}`, `main_v2b.tex` line 451) as an upper bound: on
$P = \mathrm{Gamma}(1, 1) \otimes \mathrm{Exponential}(1)$ with strictly positive physical
parameters ($k_1 = \theta_1 = \beta_{ss} = \beta_{s1} = \omega = k_{P_H} = \theta_{P_H} = 1$,
$\rho = 1/5$, $P_t = 5$, $\alpha_1 = 1/5$, $\sigma^2 = 2$), all standing hypotheses hold while
`ergodicRateD1SourceBound < ergodicRateD1`. -/
theorem erratum_theo_ERD1_source_not_upper_bound :
    let μ1 := ProbabilityTheory.gammaMeasure 1 (1 : ℝ)⁻¹
    let μ2 := ProbabilityTheory.expMeasure ((1 : ℝ) * 1 * 1)⁻¹
    let P := μ1.prod μ2
    let X1Sq : ℝ × ℝ → ℝ := Prod.fst
    let isi : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      HasLaw X1Sq μ1 P ∧
      HasLaw isi μ2 P ∧
      IndepFun X1Sq isi P ∧
      ergodicRateD1SourceBound 1 1 1 1 (1 / 5) 5 (1 / 5) 2 1 1 1 <
        ergodicRateD1 P (fun z ↦ 1 * 1 * X1Sq z) isi 5 (1 / 5) (1 / 5) 2 := by
  intro μ1 μ2 P X1Sq isi
  let _ : IsProbabilityMeasure μ1 :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
  let _ : IsProbabilityMeasure μ2 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hlaw1 : HasLaw X1Sq μ1 P := MeasureTheory.measurePreserving_fst.hasLaw
  have hlaw2 : HasLaw isi μ2 P := MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun X1Sq isi P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hlaw1 hlaw2).mpr HasLaw.id
  refine ⟨hprobP, hlaw1, hlaw2, hind, ?_⟩
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp1_lt3 : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  -- Step 1: Upper-bound the printed source formula by `(1 / 40) / Real.log 2`.
  have hsrc_lt :
      ergodicRateD1SourceBound 1 1 1 1 (1 / 5) 5 (1 / 5) 2 1 1 1 < (1 / 40) / Real.log 2 := by
    rw [ergodicRateD1SourceBound_def]
    have hsimp :
        1 - (1 : ℝ) * 1 * 1 * 1 * (1 - 1 / 5) * 5 * (1 / 5) *
            Real.exp (-2 / (1 * 1 * 1)) *
            Real.cauchyExpIntegral (-(2 / (1 * 1 * 1))) / (1 * 1 * 1) =
          1 + (4 / 5) * Real.exp (-2) * Real.expIntegralE1 2 := by
      have harg1 : (-2 : ℝ) / (1 * 1 * 1) = -2 := by norm_num
      have harg2 : -((2 : ℝ) / (1 * 1 * 1)) = -(2 : ℝ) := by norm_num
      rw [harg1, harg2, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by norm_num)]
      ring
    rw [hsimp]
    have hu_nn : 0 ≤ (4 / 5 : ℝ) * Real.exp (-2) * Real.expIntegralE1 2 :=
      mul_nonneg (by positivity) (Real.expIntegralE1_pos (by norm_num)).le
    have he1_le : Real.expIntegralE1 2 ≤ Real.exp (-2) / 2 :=
      Real.expIntegralE1_le_exp_neg_div (by norm_num)
    have hprod_le : (4 / 5 : ℝ) * Real.exp (-2) * Real.expIntegralE1 2 ≤ (2 / 5) * Real.exp (-4) :=
      calc
        (4 / 5 : ℝ) * Real.exp (-2) * Real.expIntegralE1 2
          ≤ (4 / 5) * Real.exp (-2) * (Real.exp (-2) / 2) :=
            mul_le_mul_of_nonneg_left he1_le (by positivity)
        _ = (2 / 5) * (Real.exp (-2) * Real.exp (-2)) := by ring
        _ = (2 / 5) * Real.exp (-4) := by
            rw [← Real.exp_add]
            norm_num
    have hexp4_gt16 : (16 : ℝ) < Real.exp 4 := by
      have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ hexp1_gt2 (by norm_num) (by decide)
      have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hexp_neg4 : Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) hexp4_gt16
    have hu_lt : (4 / 5 : ℝ) * Real.exp (-2) * Real.expIntegralE1 2 < 1 / 40 := by
      linarith
    exact (log2_one_add_le hu_nn).trans_lt ((div_lt_div_iff_of_pos_right hln2).mpr hu_lt)
  -- Step 2: Lower-bound the true ergodic rate on `Ioi 1 ×ˢ Ioc 0 1` by `(2 / 57) / Real.log 2`.
  let f : ℝ × ℝ → ℝ := fun z ↦ log2 (1 + sinrD1x1 (1 * 1 * X1Sq z) (isi z) 5 (1 / 5) (1 / 5) 2)
  have hS_int : Integrable (fun z ↦ sinrD1x1 (1 * 1 * X1Sq z) (isi z) 5 (1 / 5) (1 / 5) 2) P := by
    have hX1_int : Integrable X1Sq P :=
      integrable_of_hasLaw_gammaMeasure zero_lt_one (by norm_num) hlaw1
    have hisi_int : Integrable (fun z ↦ 1 / (isi z + 2)) P :=
      integrable_inv_add_of_hasLaw_expMeasure (μSI := 1 * 1 * 1) (by norm_num) (by norm_num) hlaw2
    have hind_c : IndepFun (fun z ↦ (4 / 5 : ℝ) * X1Sq z) (fun z ↦ 1 / (isi z + 2)) P :=
      hind.comp (φ := fun x : ℝ ↦ (4 / 5 : ℝ) * x) (ψ := fun y : ℝ ↦ 1 / (y + 2))
        (by fun_prop) (by fun_prop)
    have heq :
        (fun z ↦ sinrD1x1 (1 * 1 * X1Sq z) (isi z) 5 (1 / 5) (1 / 5) 2) =
          fun z ↦ ((4 / 5 : ℝ) * X1Sq z) * (1 / (isi z + 2)) := by
      ext z
      simp only [sinrD1x1_def]
      ring
    rw [heq]
    exact hind_c.integrable_mul (hX1_int.const_mul _) hisi_int
  have hS_nn : ∀ᵐ z ∂P, 0 ≤ sinrD1x1 (1 * 1 * X1Sq z) (isi z) 5 (1 / 5) (1 / 5) 2 := by
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hlaw1,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw2] with z hz1 hz2
    exact sinrD1x1_nonneg (by positivity) hz2.le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hf_int : Integrable f P := integrable_log2_one_add hS_int hS_nn
  have hf_nn : 0 ≤ᵐ[P] f := by
    filter_upwards [hS_nn] with z hz
    exact log2_nonneg (by linarith)
  let A : Set (ℝ × ℝ) := Ioi (1 : ℝ) ×ˢ Ioc (0 : ℝ) 1
  have hA_meas : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioc
  have hset_le : ∫ z in A, f z ∂P ≤ ∫ z, f z ∂P :=
    setIntegral_le_integral hf_int hf_nn
  have hconst_le : ∫ _ in A, log2 (19 / 15) ∂P ≤ ∫ z in A, f z ∂P := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_lt_top P A |>.ne))
      hf_int.integrableOn hA_meas fun z hz ↦ ?_
    have hz1 : 1 < z.1 := hz.1
    have hz2_0 : 0 < z.2 := hz.2.1
    have hz2_1 : z.2 ≤ 1 := hz.2.2
    have hsinr_ge : (4 / 15 : ℝ) ≤ sinrD1x1 (1 * 1 * X1Sq z) (isi z) 5 (1 / 5) (1 / 5) 2 := by
      simp only [X1Sq, isi, sinrD1x1_def]
      rw [le_div_iff₀ (by linarith)]
      linarith
    dsimp only [f]
    exact log2_monoOn (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr (by linarith)) (by linarith)
  have hP_A : P.real A = Real.exp (-1) * (1 - Real.exp (-1)) := by
    rw [MeasureTheory.measureReal_prod_prod]
    have hm1 : μ1.real (Ioi (1 : ℝ)) = Real.exp (-1) := by
      change (ProbabilityTheory.gammaMeasure 1 (1 : ℝ)⁻¹).real (Ioi (1 : ℝ)) = Real.exp (-1)
      rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure zero_lt_one (by norm_num), inv_one,
        one_mul, ← Real.regularizedUpperGamma_eq_one_sub zero_lt_one,
        Real.regularizedUpperGamma_one_left zero_le_one]
    have hm2 : μ2.real (Ioc (0 : ℝ) 1) = 1 - Real.exp (-1) := by
      have hdiff : Ioc (0 : ℝ) 1 = Ioi (0 : ℝ) \ Ioi (1 : ℝ) := by
        ext y
        simp only [mem_Ioc, Set.mem_sdiff, mem_Ioi, not_lt]
      have hfin : (ProbabilityTheory.expMeasure (1 : ℝ)) (Ioi (0 : ℝ)) ≠ ⊤ := by
        let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
          ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
        exact measure_ne_top _ _
      have hr2 : ((1 : ℝ) * 1 * 1)⁻¹ = (1 : ℝ) := by norm_num
      change (ProbabilityTheory.expMeasure ((1 : ℝ) * 1 * 1)⁻¹).real (Ioc (0 : ℝ) 1) = _
      rw [hr2, hdiff,
        measureReal_sdiff (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi hfin,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 0,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 1,
        ite_eq_left le_rfl, ite_eq_left zero_le_one]
      norm_num
    rw [hm1, hm2]
  have hPA_gt : (1 / 6 : ℝ) < P.real A := by
    rw [hP_A, Real.exp_neg]
    have hinv_gt : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_lt3
    have hinv_lt : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hexp1_gt2
    nlinarith
  have hlog_ge : (4 / 19 : ℝ) / Real.log 2 ≤ log2 (19 / 15) := by
    rw [log2_def]
    refine div_le_div_of_nonneg_right ?_ hln2.le
    have hbound := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 19)
    have hinv_log : Real.log (15 / 19 : ℝ) = -Real.log (19 / 15) := by
      rw [show (15 / 19 : ℝ) = (19 / 15 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have her_gt : (2 / 57 : ℝ) / Real.log 2 < ergodicRateD1 P (fun z ↦ 1 * 1 * X1Sq z) isi 5
      (1 / 5) (1 / 5) 2 := by
    rw [ergodicRateD1_def]
    have hconst_eq : ∫ _ in A, log2 (19 / 15) ∂P = P.real A * log2 (19 / 15) := by
      rw [setIntegral_const, smul_eq_mul]
    have hpos_log : 0 < (4 / 19 : ℝ) / Real.log 2 := div_pos (by norm_num) hln2
    calc
      (2 / 57 : ℝ) / Real.log 2
        = (1 / 6 : ℝ) * ((4 / 19 : ℝ) / Real.log 2) := by ring
      _ < P.real A * ((4 / 19 : ℝ) / Real.log 2) := mul_lt_mul_of_pos_right hPA_gt hpos_log
      _ ≤ P.real A * log2 (19 / 15) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ = ∫ _ in A, log2 (19 / 15) ∂P := hconst_eq.symm
      _ ≤ ∫ z, f z ∂P := hconst_le.trans hset_le
  have hcmp : (1 / 40 : ℝ) / Real.log 2 < (2 / 57 : ℝ) / Real.log 2 :=
    (div_lt_div_iff_of_pos_right hln2).mpr (by norm_num)
  exact hsrc_lt.trans (hcmp.trans her_gt)

/-! ### Section IV-D: Device 2 Ergodic Rate Upper Bound -/

private lemma integrable_sinrD2S_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {βss βs2 Pt α1 σSq : ℝ} (hβss : 0 < βss)
    (hβs2 : 0 < βs2) (hPt : 0 < Pt) (hα1 : 0 < α1) (hσ : 0 < σSq) (α2 : ℝ) {X2Sq : Ω → ℝ}
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P) :
    Integrable (fun ω ↦ sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq) P := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  let β := σSq / (βss * βs2 * Pt * α1)
  have hβ : 0 < β := by positivity
  have hg_int :
      Integrable (fun x : ℝ ↦ sinrD2S (βss * βs2 * x) Pt α1 α2 σSq)
        (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) := by
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr]
    have hbase : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-((N : ℝ)⁻¹ * x)) / (x + β)) (Ioi 0) := by
      have h := Real.integrableOn_rpow_mul_exp_neg_mul_div_add_Ioi zero_lt_two hr hβ
      have h1 : ((2 : ℝ) - 1) = 1 := by norm_num
      rw [h1] at h
      simpa [Real.rpow_one] using h
    refine IntegrableOn.congr_fun (hbase.const_mul (α2 / (α1 * (N : ℝ))))
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, sinrD2S_def, β]
    have hc_pos : 0 < βss * βs2 * Pt * α1 := by positivity
    have hc_ne : βss * βs2 * Pt * α1 ≠ 0 := hc_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hα1_ne : α1 ≠ 0 := hα1.ne'
    have hden1 : βss * βs2 * x * Pt * α1 + σSq ≠ 0 := by positivity
    have hden2 : x + σSq / (βss * βs2 * Pt * α1) ≠ 0 := (add_pos hx hβ).ne'
    field_simp
  exact hX2.integrable_comp hg_int

/-- Exact expectation of the direct RIS-cascade SINR at $D_2$ under $X_2^2 \sim
\mathrm{Exponential}(N^{-1})$ (Gradshteyn & Ryzhik 3.383.10):
$\mathbb{E}[\mathrm{SINR}_{D_2,S}^{x_2}] =
\frac{\alpha_2 \sigma^2 e^{\sigma^2 / (N\beta_{ss}\beta_{s2} P_t \alpha_1)}}
{N \beta_{ss}\beta_{s2} P_t \alpha_1^2}
\Gamma\!\left(-1, \frac{\sigma^2}{N\beta_{ss}\beta_{s2} P_t \alpha_1}\right)$. -/
theorem expectation_sinrD2S_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (hN : 1 ≤ N) {βss βs2 Pt α1 σSq : ℝ} (hβss : 0 < βss) (hβs2 : 0 < βs2) (hPt : 0 < Pt)
    (hα1 : 0 < α1) (α2 : ℝ) (hσ : 0 < σSq) {X2Sq : Ω → ℝ}
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P) :
    ∫ ω, sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq ∂P =
      (α2 * σSq * Real.exp (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) /
        ((N : ℝ) * βss * βs2 * Pt * α1 ^ 2)) *
        Real.upperIncompleteGamma (-1) (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  let β := σSq / (βss * βs2 * Pt * α1)
  have hβ : 0 < β := by positivity
  have hmeas :
      AEStronglyMeasurable (fun x : ℝ ↦ sinrD2S (βss * βs2 * x) Pt α1 α2 σSq)
        (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [sinrD2S_def]
    fun_prop
  have hcomp := hX2.integral_comp hmeas
  change ∫ ω, sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq ∂P = _ at hcomp
  rw [hcomp, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr :
      (∫ x in Ioi (0 : ℝ),
        ((N : ℝ)⁻¹ * Real.exp (-((N : ℝ)⁻¹ * x))) • sinrD2S (βss * βs2 * x) Pt α1 α2 σSq) =
        ∫ x in Ioi (0 : ℝ),
          (α2 / (α1 * (N : ℝ))) * (x * Real.exp (-((N : ℝ)⁻¹ * x)) / (x + β)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [smul_eq_mul, sinrD2S_def, β]
    have hc_pos : 0 < βss * βs2 * Pt * α1 := by positivity
    have hc_ne : βss * βs2 * Pt * α1 ≠ 0 := hc_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hα1_ne : α1 ≠ 0 := hα1.ne'
    have hden1 : βss * βs2 * x * Pt * α1 + σSq ≠ 0 := by positivity
    have hden2 : x + σSq / (βss * βs2 * Pt * α1) ≠ 0 := (add_pos hx hβ).ne'
    field_simp
  rw [hcongr, integral_const_mul, Real.integral_Ioi_mul_exp_neg_mul_div_add hr hβ]
  have harg : β * (N : ℝ)⁻¹ = σSq / ((N : ℝ) * βss * βs2 * Pt * α1) := by
    simp only [β]
    field_simp [hN_pos.ne', hβss.ne', hβs2.ne', hPt.ne', hα1.ne']
  rw [harg]
  simp only [β]
  field_simp [hN_pos.ne', hβss.ne', hβs2.ne', hPt.ne', hα1.ne']

/-- Closed-form Jensen upper bound on the ergodic spectral efficiency of the cell-edge device $D_2$
under MRC (`\label{eq:ERD2}`). -/
noncomputable def ergodicRateD2UpperBound
    (N : ℕ) (βss βs2 Pt α1 α2 σSq kPH θPH β12 : ℝ) : ℝ :=
  log2 (1 +
    (α2 * σSq * Real.exp (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) /
      ((N : ℝ) * βss * βs2 * Pt * α1 ^ 2)) *
      Real.upperIncompleteGamma (-1) (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) +
    kPH * θPH * β12 / σSq)

theorem ergodicRateD2UpperBound_def (N : ℕ) (βss βs2 Pt α1 α2 σSq kPH θPH β12 : ℝ) :
    ergodicRateD2UpperBound N βss βs2 Pt α1 α2 σSq kPH θPH β12 =
      log2 (1 +
        (α2 * σSq * Real.exp (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) /
          ((N : ℝ) * βss * βs2 * Pt * α1 ^ 2)) *
          Real.upperIncompleteGamma (-1) (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) +
        kPH * θPH * β12 / σSq) := by
  rfl

/-- Device 2 ergodic spectral efficiency upper bound (`\label{t:R2}`, `\label{eq:ERD2}`): for
$X_2^2 \sim \mathrm{Exponential}(N^{-1})$ and independent cooperative-link variables
$P_H \sim \mathrm{Gamma}(k_{P_H}, \theta_{P_H})$ and $|h_{12}|^2 \sim
\mathrm{Exponential}(\beta_{12}^{-1})$, `ergodicRateD2` is bounded above by
`ergodicRateD2UpperBound`. -/
theorem ergodicRateD2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {βss βs2 Pt α1 α2 σSq kPH θPH β12 : ℝ} (hβss : 0 < βss)
    (hβs2 : 0 < βs2) (hPt : 0 < Pt) (hα1 : 0 < α1) (hα2 : 0 ≤ α2) (hσ : 0 < σSq)
    (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hβ12 : 0 < β12) {X2Sq ph h12Sq : Ω → ℝ}
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hph : HasLaw ph (ProbabilityTheory.gammaMeasure kPH θPH⁻¹) P)
    (hh12 : HasLaw h12Sq (ProbabilityTheory.expMeasure β12⁻¹) P)
    (hind : IndepFun ph h12Sq P) :
    ergodicRateD2 P (fun ω ↦ βss * βs2 * X2Sq ω) ph h12Sq Pt α1 α2 σSq ≤
      ergodicRateD2UpperBound N βss βs2 Pt α1 α2 σSq kPH θPH β12 := by
  let S1 : Ω → ℝ := fun ω ↦ sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq
  let S2 : Ω → ℝ := fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq
  let S : Ω → ℝ := fun ω ↦ sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq
  have hS_eq : S = fun ω ↦ S1 ω + S2 ω := by
    ext ω
    exact sinrD2_def _ _ _ _ _ _ _
  have hS1_int : Integrable S1 P :=
    integrable_sinrD2S_of_hasLaw_expMeasure hN hβss hβs2 hPt hα1 hσ α2 hX2
  have hph_int : Integrable ph P :=
    integrable_of_hasLaw_gammaMeasure hkPH (inv_pos.mpr hθPH) hph
  have hh12_int : Integrable h12Sq P :=
    integrable_of_hasLaw_expMeasure (inv_pos.mpr hβ12) hh12
  have hprod_int : Integrable (fun ω ↦ ph ω * h12Sq ω) P :=
    hind.integrable_mul hph_int hh12_int
  have hS2_eq : S2 = fun ω ↦ (ph ω * h12Sq ω) / σSq := by
    ext ω
    exact snrD2D1_def _ _ _
  have hS2_int : Integrable S2 P := by
    rw [hS2_eq]
    exact hprod_int.div_const σSq
  have hS_int : Integrable S P := by
    rw [hS_eq]
    exact hS1_int.add hS2_int
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX2,
      ae_pos_of_hasLaw_gammaMeasure hph,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hh12] with ω hx2 hp hh
    exact sinrD2_nonneg (by positivity) hp.le hh.le hPt.le hα1.le hα2 hσ.le
  rw [ergodicRateD2_def, ergodicRateD2UpperBound_def]
  refine (integral_log2_one_add_le hS_int hS_nn).trans_eq ?_
  congr 1
  rw [hS_eq, integral_add hS1_int hS2_int,
    expectation_sinrD2S_eq hN hβss hβs2 hPt hα1 α2 hσ hX2,
    hS2_eq, integral_div σSq,
    hind.integral_fun_mul_eq_mul_integral hph_int.aestronglyMeasurable
      hh12_int.aestronglyMeasurable,
    hph.integral_eq, hh12.integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hkPH (inv_pos.mpr hθPH),
    TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hβ12),
    div_inv_eq_mul, inv_inv]
  ring

/-- Non-cooperative zero-relay-power specialization of the Device 2 ergodic spectral efficiency
upper bound: when $P_H = 0$ almost everywhere (corresponding to $\rho = 0$),
$\mathbb{E}[\log_2(1 + \mathrm{SINR}_{D_2}^{x_2})] \le
\log_2\!\left(1 + \frac{\alpha_2 \sigma^2 e^{\sigma^2 / (N\beta_{ss}\beta_{s2} P_t \alpha_1)}}
{N \beta_{ss}\beta_{s2} P_t \alpha_1^2}
\Gamma\!\left(-1, \frac{\sigma^2}{N\beta_{ss}\beta_{s2} P_t \alpha_1}\right)\right)$. -/
theorem ergodicRateD2_no_relay_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) {βss βs2 Pt α1 α2 σSq : ℝ}
    (hβss : 0 < βss) (hβs2 : 0 < βs2) (hPt : 0 < Pt) (hα1 : 0 < α1) (hα2 : 0 ≤ α2)
    (hσ : 0 < σSq) {X2Sq ph : Ω → ℝ} (h12Sq : Ω → ℝ)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hph : ph =ᵐ[P] 0) :
    ergodicRateD2 P (fun ω ↦ βss * βs2 * X2Sq ω) ph h12Sq Pt α1 α2 σSq ≤
      log2 (1 +
        (α2 * σSq * Real.exp (σSq / ((N : ℝ) * βss * βs2 * Pt * α1)) /
          ((N : ℝ) * βss * βs2 * Pt * α1 ^ 2)) *
          Real.upperIncompleteGamma (-1) (σSq / ((N : ℝ) * βss * βs2 * Pt * α1))) := by
  let S1 : Ω → ℝ := fun ω ↦ sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq
  have hS1_int : Integrable S1 P :=
    integrable_sinrD2S_of_hasLaw_expMeasure hN hβss hβs2 hPt hα1 hσ α2 hX2
  have hS1_nn : ∀ᵐ ω ∂P, 0 ≤ S1 ω := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX2] with ω hx2
    exact sinrD2S_nonneg (by positivity) hPt.le hα1.le hα2 hσ.le
  have hcongr :
      (fun ω ↦ log2 (1 + sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq)) =ᵐ[P]
        fun ω ↦ log2 (1 + S1 ω) := by
    filter_upwards [hph] with ω hω0
    have h0 : ph ω = 0 := hω0
    simp only [S1, h0, sinrD2_zero_ph]
  rw [ergodicRateD2_def, integral_congr_ae hcongr]
  refine (integral_log2_one_add_le hS1_int hS1_nn).trans_eq ?_
  dsimp only [S1]
  rw [expectation_sinrD2S_eq hN hβss hβs2 hPt hα1 α2 hσ hX2]

/-- End-to-end system corollary for the Device 2 ergodic rate upper bound, wiring Nakagami-$m$
cascade parameters (`nakagamiMean`, `gammaShapeX1`, `gammaScaleX1`, `k1Param`, `theta1Param`) and
moment-matched non-linear EH parameters (`zetaParam`, `harvestedPowerShape`,
`harvestedPowerScale`) into `ergodicRateD2_le`. -/
theorem ergodicRateD2_system_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    {mss ms1 Pth a b ρ Pt α1 α2 βss βs1 βs2 β12 σSq : ℝ} (hmss : 0 < mss) (hms1 : 0 < ms1)
    (hPth : 0 < Pth) (ha : 0 < a) (hρ : 0 < ρ) (hPt : 0 < Pt) (hα1 : 0 < α1) (hα2 : 0 ≤ α2)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hβs2 : 0 < βs2) (hβ12 : 0 < β12) (hσ : 0 < σSq)
    (hsmall :
      0 < 1 + Real.exp (a * b) *
        (1 - 2 * zetaParam a Pt ρ βss βs1
          (theta1Param
            (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
            (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))
    {X2Sq ph h12Sq : Ω → ℝ}
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hph :
      HasLaw ph
        (ProbabilityTheory.gammaMeasure
          (harvestedPowerShape
            (k1Param
              (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
              (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
            a b
            (zetaParam a Pt ρ βss βs1
              (theta1Param
                (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
                (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))
          (harvestedPowerScale Pth
            (k1Param
              (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
              (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
            a b
            (zetaParam a Pt ρ βss βs1
              (theta1Param
                (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
                (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))⁻¹) P)
    (hh12 : HasLaw h12Sq (ProbabilityTheory.expMeasure β12⁻¹) P)
    (hind : IndepFun ph h12Sq P) :
    let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam a Pt ρ βss βs1 θ1
    let kPH := harvestedPowerShape k1 a b ζ
    let θPH := harvestedPowerScale Pth k1 a b ζ
    ergodicRateD2 P (fun ω ↦ βss * βs2 * X2Sq ω) ph h12Sq Pt α1 α2 σSq ≤
      ergodicRateD2UpperBound N βss βs2 Pt α1 α2 σSq kPH θPH β12 := by
  intro kX1 θX1 k1 θ1 ζ kPH θPH
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos hN hmss hms1
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos hmss hms1
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ : 0 < ζ := zetaParam_pos ha hPt hρ hβss hβs1 hθ1
  have hkPH : 0 < kPH := harvestedPowerShape_pos hk1 hζ hsmall
  have hθPH : 0 < θPH := harvestedPowerScale_pos hPth hk1 hζ hsmall
  exact ergodicRateD2_le hN hβss hβs2 hPt hα1 hα2 hσ hkPH hθPH hβ12 hX2 hph hh12 hind

/-! ### Section IV-D: High-SNR Asymptotic Ergodic Rate of Device 2 -/

/-- Closed-form high-SNR asymptotic ergodic spectral efficiency $R_2^\infty$ of $D_2$ as
$P_t \to \infty$ (`\label{eq:R2assym}`): equal to $\log_2(1 + \alpha_2/\alpha_1)$ when $\rho = 0$
(non-cooperative NOMA) and
$\log_2(1 + \alpha_2/\alpha_1) - \frac{e^{\sigma^2(1 + \alpha_2/\alpha_1)/(P_{th}\beta_{12})}
\mathrm{Ei}(-\sigma^2(1 + \alpha_2/\alpha_1)/(P_{th}\beta_{12}))}{\ln 2}$ when $\rho \ne 0$. -/
noncomputable def asymptoticErgodicRateD2 (ρ α1 α2 σSq Pth β12 : ℝ) : ℝ :=
  if ρ = 0 then
    log2 (1 + α2 / α1)
  else
    log2 (1 + α2 / α1) -
      Real.exp (σSq * (1 + α2 / α1) / (Pth * β12)) *
        Real.cauchyExpIntegral (-(σSq * (1 + α2 / α1) / (Pth * β12))) / Real.log 2

theorem asymptoticErgodicRateD2_def (ρ α1 α2 σSq Pth β12 : ℝ) :
    asymptoticErgodicRateD2 ρ α1 α2 σSq Pth β12 =
      if ρ = 0 then
        log2 (1 + α2 / α1)
      else
        log2 (1 + α2 / α1) -
          Real.exp (σSq * (1 + α2 / α1) / (Pth * β12)) *
            Real.cauchyExpIntegral (-(σSq * (1 + α2 / α1) / (Pth * β12))) / Real.log 2 := by
  rfl

@[simp, grind =]
theorem asymptoticErgodicRateD2_zero (α1 α2 σSq Pth β12 : ℝ) :
    asymptoticErgodicRateD2 0 α1 α2 σSq Pth β12 = log2 (1 + α2 / α1) := by
  simp [asymptoticErgodicRateD2_def]

/-- Evaluation of `asymptoticErgodicRateD2` in the cooperative regime $\rho \ne 0$. -/
theorem asymptoticErgodicRateD2_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (α1 α2 σSq Pth β12 : ℝ) :
    asymptoticErgodicRateD2 ρ α1 α2 σSq Pth β12 =
      log2 (1 + α2 / α1) -
        Real.exp (σSq * (1 + α2 / α1) / (Pth * β12)) *
          Real.cauchyExpIntegral (-(σSq * (1 + α2 / α1) / (Pth * β12))) / Real.log 2 := by
  rw [asymptoticErgodicRateD2_def, ite_eq_right hρ]

/-- Closed-form logarithmic--Laplace expectation of the saturated cooperative spectral efficiency
$\log_2(1 + \alpha_2/\alpha_1 + P_{th}|h_{12}|^2 / \sigma^2)$ when $\rho \ne 0$ and
$|h_{12}|^2 \sim \mathrm{Exponential}(\beta_{12}^{-1})$ (`\label{eq:R2assym}`). -/
theorem expectation_asymptoticErgodicRateD2_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ α1 α2 σSq Pth β12 : ℝ} (hρ : ρ ≠ 0) (hα1 : 0 < α1) (hα2 : 0 ≤ α2) (hσ : 0 < σSq)
    (hPth : 0 < Pth) (hβ12 : 0 < β12) {h12Sq : Ω → ℝ}
    (hh12 : HasLaw h12Sq (ProbabilityTheory.expMeasure β12⁻¹) P) :
    ∫ ω, log2 (1 + α2 / α1 + Pth * h12Sq ω / σSq) ∂P =
      asymptoticErgodicRateD2 ρ α1 α2 σSq Pth β12 := by
  let A := 1 + α2 / α1
  let B := Pth / σSq
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hr : 0 < β12⁻¹ := inv_pos.mpr hβ12
  have hmeas :
      AEStronglyMeasurable (fun x : ℝ ↦ log2 (1 + α2 / α1 + Pth * x / σSq))
        (ProbabilityTheory.expMeasure β12⁻¹) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [log2_def]
    fun_prop
  have hcomp := hh12.integral_comp hmeas
  change ∫ ω, log2 (1 + α2 / α1 + Pth * h12Sq ω / σSq) ∂P = _ at hcomp
  rw [hcomp, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr :
      (∫ x in Ioi (0 : ℝ),
        (β12⁻¹ * Real.exp (-(β12⁻¹ * x))) • log2 (1 + α2 / α1 + Pth * x / σSq)) =
        ∫ x in Ioi (0 : ℝ),
          (β12⁻¹ / Real.log 2) * (Real.log (A + B * x) * Real.exp (-(β12⁻¹ * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul, log2_def, A, B]
    have hlin : 1 + α2 / α1 + Pth * x / σSq = 1 + α2 / α1 + Pth / σSq * x := by ring
    rw [hlin]
    ring
  rw [hcongr, integral_const_mul,
    Real.integral_Ioi_log_add_mul_exp_neg_mul_eq_cauchyExpIntegral hA hB hr,
    asymptoticErgodicRateD2_of_ne_zero hρ, log2_def]
  have harg : A * β12⁻¹ / B = σSq * (1 + α2 / α1) / (Pth * β12) := by
    simp only [A, B]
    field_simp [hPth.ne', hσ.ne', hβ12.ne']
  rw [harg]
  have hln2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [A]
  field_simp [hβ12.ne', hln2_ne]

/-- High-SNR asymptotic limit of the Device 2 ergodic spectral efficiency (`\label{eq:R2assym}`):
on any probability space $(\Omega, P)$ with almost everywhere positive faded channel gains
$|h_1|^2, |h_2|^2 > 0$ and cooperative D2D gain $|h_{12}|^2 \sim
\mathrm{Exponential}(\beta_{12}^{-1})$, as $P_t \to \infty$ under the non-linear RF energy
harvesting law `harvestedPower Pth a b ρ (Pt * h1Sq ω)`, `ergodicRateD2` converges to
`asymptoticErgodicRateD2`. -/
theorem tendsto_ergodicRateD2_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pth a ρ α1 α2 σSq β12 : ℝ} (hPth : 0 < Pth) (ha : 0 < a) (b : ℝ)
    (hρ : 0 ≤ ρ) (hα1 : 0 < α1) (hα2 : 0 < α2) (hσ : 0 < σSq) (hβ12 : 0 < β12)
    {h1Sq h2Sq h12Sq : Ω → ℝ} (hh1_meas : AEMeasurable h1Sq P) (hh2_meas : AEMeasurable h2Sq P)
    (hh1_pos : ∀ᵐ ω ∂P, 0 < h1Sq ω) (hh2_pos : ∀ᵐ ω ∂P, 0 < h2Sq ω)
    (hh12 : HasLaw h12Sq (ProbabilityTheory.expMeasure β12⁻¹) P) :
    Tendsto
      (fun Pt : ℝ ↦
        ergodicRateD2 P h2Sq (fun ω ↦ harvestedPower Pth a b ρ (Pt * h1Sq ω)) h12Sq Pt α1 α2 σSq)
      atTop (𝓝 (asymptoticErgodicRateD2 ρ α1 α2 σSq Pth β12)) := by
  simp only [ergodicRateD2_def]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · -- Non-cooperative regime `ρ = 0`: `harvestedPower = 0` and SINR converges to `α2 / α1`.
    simp only [harvestedPower_rho_zero, sinrD2_zero_ph, asymptoticErgodicRateD2_zero]
    have hconst_int : (∫ _ : Ω, log2 (1 + α2 / α1) ∂P) = log2 (1 + α2 / α1) := by simp
    rw [← hconst_int]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : Ω ↦ log2 (1 + α2 / α1)) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Pt _
      have hG : Measurable fun x : ℝ ↦ log2 (1 + sinrD2S x Pt α1 α2 σSq) := by
        simp only [log2_def, sinrD2S_def]
        fun_prop
      exact (hG.comp_aemeasurable hh2_meas).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Pt hPt
      filter_upwards [hh2_pos] with ω hh2
      have hsinr_nn : 0 ≤ sinrD2S (h2Sq ω) Pt α1 α2 σSq :=
        sinrD2S_nonneg hh2.le hPt hα1.le hα2.le hσ.le
      have hsinr_lt : sinrD2S (h2Sq ω) Pt α1 α2 σSq < α2 / α1 :=
        sinrD2S_lt_div hh2.le hPt hα1 hα2 hσ
      rw [Real.norm_of_nonneg (log2_nonneg (by linarith))]
      exact log2_monoOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by positivity)) (by linarith)
    · filter_upwards [hh2_pos] with ω hh2
      have ht_sinr := tendsto_sinrD2S_atTop hh2 hα1 α2 σSq
      have hc_log : ContinuousAt (fun u : ℝ ↦ log2 (1 + u)) (α2 / α1) := by
        have hne : (1 : ℝ) + α2 / α1 ≠ 0 := (by positivity : (0 : ℝ) < 1 + α2 / α1).ne'
        have hc : ContinuousAt (fun u : ℝ ↦ Real.log (1 + u) / Real.log 2) (α2 / α1) :=
          (((continuous_const.add continuous_id).continuousAt.log hne).div_const _)
        exact hc.congr (Eventually.of_forall fun u ↦ (log2_def (1 + u)).symm)
      exact hc_log.tendsto.comp ht_sinr
  · -- Cooperative regime `ρ > 0`: `harvestedPower → Pth` and dominated convergence applies.
    rw [← expectation_asymptoticErgodicRateD2_eq hρ_pos.ne' hα1 hα2.le hσ hPth hβ12 hh12]
    let bound : Ω → ℝ := fun ω ↦ (α2 / α1 + Pth * h12Sq ω / σSq) / Real.log 2
    have hh12_int : Integrable h12Sq P :=
      integrable_of_hasLaw_expMeasure (inv_pos.mpr hβ12) hh12
    have hbound_int : Integrable bound P := by
      have heq : bound = fun ω ↦ (α2 / α1) / Real.log 2 + (Pth / (σSq * Real.log 2)) * h12Sq ω := by
        ext ω
        dsimp [bound]
        ring
      rw [heq]
      exact (integrable_const _).add (hh12_int.const_mul _)
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Pt _
      let G : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
        log2 (1 + sinrD2 p.1.2 (harvestedPower Pth a b ρ (Pt * p.1.1)) p.2 Pt α1 α2 σSq)
      have hG_meas : Measurable G := by
        simp only [G, log2_def, sinrD2_def, sinrD2S_def, snrD2D1_def, harvestedPower_def,
          ehLogistic_def]
        fun_prop
      have htuple : AEMeasurable (fun ω ↦ ((h1Sq ω, h2Sq ω), h12Sq ω)) P :=
        (hh1_meas.prodMk hh2_meas).prodMk hh12.aemeasurable
      exact (hG_meas.comp_aemeasurable htuple).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Pt hPt
      filter_upwards [hh1_pos, hh2_pos,
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hh12] with ω hh1 hh2 hh12_p
      have hph_nn : 0 ≤ harvestedPower Pth a b ρ (Pt * h1Sq ω) :=
        harvestedPower_nonneg hPth.le ha.le hρ_pos.le (mul_nonneg hPt hh1.le) b
      have hph_lt : harvestedPower Pth a b ρ (Pt * h1Sq ω) < Pth :=
        harvestedPower_lt_threshold hPth a b ρ (Pt * h1Sq ω)
      have hsinr_nn :
          0 ≤ sinrD2 (h2Sq ω) (harvestedPower Pth a b ρ (Pt * h1Sq ω)) (h12Sq ω) Pt α1 α2 σSq :=
        sinrD2_nonneg hh2.le hph_nn hh12_p.le hPt hα1.le hα2.le hσ.le
      have hsinr_le :
          sinrD2 (h2Sq ω) (harvestedPower Pth a b ρ (Pt * h1Sq ω)) (h12Sq ω) Pt α1 α2 σSq ≤
            α2 / α1 + Pth * h12Sq ω / σSq := by
        rw [sinrD2_def, snrD2D1_def]
        have h1_lt : sinrD2S (h2Sq ω) Pt α1 α2 σSq < α2 / α1 :=
          sinrD2S_lt_div hh2.le hPt hα1 hα2 hσ
        have h2_le : harvestedPower Pth a b ρ (Pt * h1Sq ω) * h12Sq ω / σSq ≤
            Pth * h12Sq ω / σSq :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hph_lt.le hh12_p.le) hσ.le
        linarith
      rw [Real.norm_of_nonneg (log2_nonneg (by linarith))]
      have hmono :
          log2 (1 + sinrD2 (h2Sq ω) (harvestedPower Pth a b ρ (Pt * h1Sq ω)) (h12Sq ω)
              Pt α1 α2 σSq) ≤
            log2 (1 + (α2 / α1 + Pth * h12Sq ω / σSq)) :=
        log2_monoOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by positivity)) (by linarith)
      exact hmono.trans (log2_one_add_le (by positivity))
    · filter_upwards [hh1_pos, hh2_pos,
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hh12] with ω hh1 hh2 hh12_p
      have ht_s : Tendsto (fun Pt : ℝ ↦ sinrD2S (h2Sq ω) Pt α1 α2 σSq) atTop (𝓝 (α2 / α1)) :=
        tendsto_sinrD2S_atTop hh2 hα1 α2 σSq
      have ht_hp : Tendsto (fun Pt : ℝ ↦ harvestedPower Pth a b ρ (Pt * h1Sq ω)) atTop (𝓝 Pth) :=
        tendsto_harvestedPower_atTop ha hρ_pos hh1 Pth b
      have ht_c :
          Tendsto
            (fun Pt : ℝ ↦ snrD2D1 (harvestedPower Pth a b ρ (Pt * h1Sq ω)) (h12Sq ω) σSq)
            atTop (𝓝 (Pth * h12Sq ω / σSq)) := by
        simpa only [snrD2D1_def] using (ht_hp.mul_const (h12Sq ω)).div_const σSq
      have ht_sum :
          Tendsto
            (fun Pt : ℝ ↦
              1 + sinrD2 (h2Sq ω) (harvestedPower Pth a b ρ (Pt * h1Sq ω)) (h12Sq ω) Pt α1 α2 σSq)
            atTop (𝓝 (1 + α2 / α1 + Pth * h12Sq ω / σSq)) :=
        ((tendsto_const_nhds.add ht_s).add ht_c).congr fun Pt ↦ by
          rw [sinrD2_def]
          ring
      have hlim_ne : 1 + α2 / α1 + Pth * h12Sq ω / σSq ≠ 0 :=
        (by positivity : 0 < 1 + α2 / α1 + Pth * h12Sq ω / σSq).ne'
      have hc_log : ContinuousAt log2 (1 + α2 / α1 + Pth * h12Sq ω / σSq) := by
        have hc :
            ContinuousAt (fun u : ℝ ↦ Real.log u / Real.log 2)
              (1 + α2 / α1 + Pth * h12Sq ω / σSq) :=
          (Real.continuousAt_log hlim_ne).div_const _
        exact hc.congr (Eventually.of_forall fun u ↦ (log2_def u).symm)
      exact hc_log.tendsto.comp ht_sum

/-! ### Joint Intended-Domain Non-Vacuity on Benchmark Parameters -/

private lemma tableI_nakagamiMean_sq_prod_er :
    nakagamiMean (7 / 2 : ℝ) 1 ^ 2 * nakagamiMean (2 : ℝ) 1 ^ 2 = 144 / 175 := by
  have hG_half_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2]
    norm_num
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hG72 : Real.Gamma (7 / 2 : ℝ) = (15 / 8 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG52]
    ring
  rw [nakagamiMean_def, nakagamiMean_def,
    show (7 / 2 : ℝ) + 1 / 2 = 4 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    hG4, hG72, hG52, hG2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  field_simp
  norm_num

/-- Joint intended-domain non-vacuity on the benchmark simulation parameters ($N = 30$,
$m_{ss} = 7/2$, $m_{s1} = 2$, $P_{th} = 24/1000$, $a = 150$, $b = 14/1000$, $\rho = 1/5$,
$P_t = 1$, $\alpha_1 = 1/5$, $\alpha_2 = 4/5$, $\beta_{ss} = \beta_{s1} = 10^{-3}$,
$\beta_{s2} = 10^{-4}$, $\beta_{12} = 1/32$, $\omega = 10^{-3}$, $\sigma^2 = 10^{-9}$) over an
explicit five-factor product probability space on
$(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times (\mathbb{R} \times \mathbb{R}))$:
all positivity, small-$\zeta$, moment-matching, law, and independence hypotheses hold
simultaneously, together with the Device 1 and Device 2 ergodic rate bounds and the high-SNR
asymptotic ergodic rate limit. -/
theorem joint_nonvacuity_ergodicRate_tableI :
    let μss := nakagamiMean (7 / 2 : ℝ) 1
    let μs1 := nakagamiMean (2 : ℝ) 1
    let kX1 := gammaShapeX1 30 μss μs1
    let θX1 := gammaScaleX1 μss μs1
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam 150 1 (1 / 5) (1 / 1000) (1 / 1000) θ1
    let kPH := harvestedPowerShape k1 150 (14 / 1000) ζ
    let θPH := harvestedPowerScale (24 / 1000) k1 150 (14 / 1000) ζ
    let μ1 := ProbabilityTheory.gammaMeasure k1 θ1⁻¹
    let μ2 := ProbabilityTheory.expMeasure (30 : ℝ)⁻¹
    let μ3 := ProbabilityTheory.expMeasure ((1 / 1000 : ℝ) * kPH * θPH)⁻¹
    let μ4 := ProbabilityTheory.gammaMeasure kPH θPH⁻¹
    let μ5 := ProbabilityTheory.expMeasure (1 / 32 : ℝ)⁻¹
    let P := (μ1.prod μ2).prod (μ3.prod (μ4.prod μ5))
    let X1Sq : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.1.1
    let X2Sq : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.1.2
    let isi : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.2.1
    let ph : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.2.2.1
    let h12Sq : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ := fun ω ↦ ω.2.2.2
    0 < k1 ∧ 0 < θ1 ∧ 0 < ζ ∧
      0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - 2 * ζ) ∧
      0 < kPH ∧ 0 < θPH ∧
      IsProbabilityMeasure P ∧
      HasLaw X1Sq μ1 P ∧ HasLaw X2Sq μ2 P ∧ HasLaw isi μ3 P ∧
      HasLaw ph μ4 P ∧ HasLaw h12Sq μ5 P ∧
      IndepFun X1Sq isi P ∧ IndepFun ph h12Sq P ∧
      (∫ x, x ∂μ4 =
        ∫ x, surrogateHarvestedPower (24 / 1000) 150 (14 / 1000)
          (1 * (1 / 5) * (1 / 1000) * (1 / 1000)) x ∂μ1) ∧
      ergodicRateD1 P (fun ω ↦ (1 / 1000) * (1 / 1000) * X1Sq ω) isi 1 (1 / 5) (1 / 5)
          (1 / 1000000000) ≤
        ergodicRateD1UpperBound (1 / 1000) (1 / 1000) k1 θ1 (1 / 5) 1 (1 / 5) (1 / 1000000000)
          (1 / 1000) kPH θPH ∧
      ergodicRateD2 P (fun ω ↦ (1 / 1000) * (1 / 10000) * X2Sq ω) ph h12Sq 1 (1 / 5) (4 / 5)
          (1 / 1000000000) ≤
        ergodicRateD2UpperBound 30 (1 / 1000) (1 / 10000) 1 (1 / 5) (4 / 5) (1 / 1000000000)
          kPH θPH (1 / 32) ∧
      Tendsto
        (fun Pt : ℝ ↦
          ergodicRateD2 P (fun ω ↦ (1 / 1000) * (1 / 10000) * X2Sq ω)
            (fun ω ↦ harvestedPower (24 / 1000) 150 (14 / 1000) (1 / 5)
              (Pt * ((1 / 1000) * (1 / 1000) * X1Sq ω)))
            h12Sq Pt (1 / 5) (4 / 5) (1 / 1000000000))
        atTop
        (𝓝 (asymptoticErgodicRateD2 (1 / 5) (1 / 5) (4 / 5) (1 / 1000000000) (24 / 1000)
          (1 / 32))) := by
  intro μss μs1 kX1 θX1 k1 θ1 ζ kPH θPH μ1 μ2 μ3 μ4 μ5 P X1Sq X2Sq isi ph h12Sq
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos (by decide) (by norm_num) (by norm_num)
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos (by norm_num) (by norm_num)
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ : 0 < ζ :=
    zetaParam_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ1
  have h2ζ_lt1 : 2 * ζ < 1 := by
    have hp : μss ^ 2 * μs1 ^ 2 = 144 / 175 := tableI_nakagamiMean_sq_prod_er
    have hkX1_val : kX1 = 4320 / 31 := by
      simp only [kX1, gammaShapeX1_def, hp]
      norm_num
    have hθX1_sq : θX1 ^ 2 = 961 / 25200 := by
      simp only [θX1, gammaScaleX1_def]
      rw [div_pow, mul_pow, hp]
      norm_num
    have hθ1_val : θ1 = 90241 / 4200 := by
      change theta1Param kX1 θX1 = 90241 / 4200
      rw [theta1Param_eq hkX1 hθX1, hθX1_sq, hkX1_val]
      norm_num
    simp only [ζ, zetaParam_def, hθ1_val]
    norm_num
  have hsmall : 0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - 2 * ζ) := by
    have hsub : 0 < 1 - 2 * ζ := sub_pos.mpr h2ζ_lt1
    positivity
  have hkPH : 0 < kPH := harvestedPowerShape_pos hk1 hζ hsmall
  have hθPH : 0 < θPH := harvestedPowerScale_pos (by norm_num) hk1 hζ hsmall
  have hμSI_pos : 0 < (1 / 1000 : ℝ) * kPH * θPH := by positivity
  let _ : IsProbabilityMeasure μ1 :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure μ2 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure μ3 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hμSI_pos)
  let _ : IsProbabilityMeasure μ4 :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hkPH (inv_pos.mpr hθPH)
  let _ : IsProbabilityMeasure μ5 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hp12 : HasLaw Prod.fst (μ1.prod μ2) P := MeasureTheory.measurePreserving_fst.hasLaw
  have hp345 : HasLaw Prod.snd (μ3.prod (μ4.prod μ5)) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hp45 : HasLaw (fun ω : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) ↦ ω.2.2) (μ4.prod μ5) P :=
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hp345
  have hlaw1 : HasLaw X1Sq μ1 P := MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hp12
  have hlaw2 : HasLaw X2Sq μ2 P := MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hp12
  have hlaw3 : HasLaw isi μ3 P := MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hp345
  have hlaw4 : HasLaw ph μ4 P := MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hp45
  have hlaw5 : HasLaw h12Sq μ5 P := MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hp45
  have hind_top : IndepFun Prod.fst Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hp12 hp345).mpr HasLaw.id
  have hind13 : IndepFun X1Sq isi P := hind_top.comp measurable_fst measurable_fst
  have hind45 : IndepFun ph h12Sq P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hlaw4 hlaw5).mpr hp45
  have hmom := (lemma_harvestedPower_moment_match (Pth := 24 / 1000) (b := 14 / 1000)
    (by norm_num) hk1 hθ1 hζ hsmall).2.1
  have her1 :
      ergodicRateD1 P (fun ω ↦ (1 / 1000) * (1 / 1000) * X1Sq ω) isi 1 (1 / 5) (1 / 5)
          (1 / 1000000000) ≤
        ergodicRateD1UpperBound (1 / 1000) (1 / 1000) k1 θ1 (1 / 5) 1 (1 / 5) (1 / 1000000000)
          (1 / 1000) kPH θPH :=
    ergodicRateD1_system_le (N := 30) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsmall hlaw1 hlaw3 hind13
  have her2 :
      ergodicRateD2 P (fun ω ↦ (1 / 1000) * (1 / 10000) * X2Sq ω) ph h12Sq 1 (1 / 5) (4 / 5)
          (1 / 1000000000) ≤
        ergodicRateD2UpperBound 30 (1 / 1000) (1 / 10000) 1 (1 / 5) (4 / 5) (1 / 1000000000)
          kPH θPH (1 / 32) :=
    ergodicRateD2_system_le (N := 30) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsmall hlaw2 hlaw4
      hlaw5 hind45
  have hh1_meas : AEMeasurable (fun ω ↦ (1 / 1000 : ℝ) * (1 / 1000) * X1Sq ω) P :=
    hlaw1.aemeasurable.const_mul _
  have hh2_meas : AEMeasurable (fun ω ↦ (1 / 1000 : ℝ) * (1 / 10000) * X2Sq ω) P :=
    hlaw2.aemeasurable.const_mul _
  have hh1_pos : ∀ᵐ ω ∂P, 0 < (1 / 1000 : ℝ) * (1 / 1000) * X1Sq ω := by
    filter_upwards [ae_pos_of_hasLaw_gammaMeasure hlaw1] with ω hω
    positivity
  have hh2_pos : ∀ᵐ ω ∂P, 0 < (1 / 1000 : ℝ) * (1 / 10000) * X2Sq ω := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw2] with ω hω
    positivity
  have hasym :
      Tendsto
        (fun Pt : ℝ ↦
          ergodicRateD2 P (fun ω ↦ (1 / 1000) * (1 / 10000) * X2Sq ω)
            (fun ω ↦ harvestedPower (24 / 1000) 150 (14 / 1000) (1 / 5)
              (Pt * ((1 / 1000) * (1 / 1000) * X1Sq ω)))
            h12Sq Pt (1 / 5) (4 / 5) (1 / 1000000000))
        atTop
        (𝓝 (asymptoticErgodicRateD2 (1 / 5) (1 / 5) (4 / 5) (1 / 1000000000) (24 / 1000)
          (1 / 32))) :=
    tendsto_ergodicRateD2_atTop (Pth := 24 / 1000) (a := 150)
      (by norm_num) (by norm_num) (14 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hh1_meas hh2_meas hh1_pos hh2_pos hlaw5
  exact ⟨hk1, hθ1, hζ, hsmall, hkPH, hθPH, hprobP, hlaw1, hlaw2, hlaw3, hlaw4, hlaw5, hind13,
    hind45, hmom, her1, her2, hasym⟩

end Papers.arxiv_2204_01900
