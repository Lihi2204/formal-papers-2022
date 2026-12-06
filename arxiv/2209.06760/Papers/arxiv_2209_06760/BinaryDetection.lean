module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Binary Bayesian Mode Detection and Hellinger Affinity Bounds (`arXiv:2209.06760v1`)

This module formalizes the binary Bayesian hypothesis testing framework, maximum a posteriori (MAP)
mode detection rule, and Hellinger-affinity risk upper bounds for active fault detection in
inverter-based power grids (`arXiv:2209.06760v1`, `Body.tex` lines 251–254 and 290–333).

## Main declarations

* `Papers.arxiv_2209_06760.binaryModeJointMeasure`,
  `Papers.arxiv_2209_06760.isProbabilityMeasure_binaryModeJointMeasure`,
  `Papers.arxiv_2209_06760.integral_binaryModeJointMeasure`: joint probability measure on
  `Bool × Y` encoding prior mode weights `(ph, pf)` on fault-free (`true`) and faulty (`false`)
  modes together with observation laws `(μh, μf)`, and its Bochner integral decomposition.
* `Papers.arxiv_2209_06760.detectionObjective`,
  `Papers.arxiv_2209_06760.detectionObjective_eq_add_integral`: expected detection objective
  $J_d = \mathbb{E}[\sigma(\hat{\kappa})]$ and its prior-weighted integral decomposition.
* `Papers.arxiv_2209_06760.bayesModePosterior`, `Papers.arxiv_2209_06760.mapModeDetector`,
  `Papers.arxiv_2209_06760.measurable_mapModeDetector`,
  `Papers.arxiv_2209_06760.bayesModePosterior_le_mapModeDetector`: Bayesian mode posterior
  probability and maximum a posteriori (MAP) mode detector maximizing posterior probability.
* `Papers.arxiv_2209_06760.detectionObjective_mapModeDetector_eq_integral_min`,
  `Papers.arxiv_2209_06760.detectionObjective_mapModeDetector_le`,
  `Papers.arxiv_2209_06760.detectionObjective_mapModeDetector_le_hellingerAffinity`,
  `Papers.arxiv_2209_06760.detectionObjective_mapModeDetector_le_mul_hellingerAffinity`: exact
  minimum density integral representation of MAP zero-one risk, Bayes optimality among measurable
  detectors, Hellinger-affinity upper bound $\sqrt{p_h p_f}\, H_{1/2}(\mu_h \Vert \mu_f)$ for
  unit-bounded mode losses, and scaled upper bound for general nonnegative diagonal-zero losses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_06760

/-! ### Binary Bayesian Mode Detection and Hellinger Upper Bounds -/

section BinaryModeDetection

/-- Joint measure on `Bool × Y` for binary mode detection (`true` = fault-free mode `h`,
`false` = faulty mode `f`) with prior weights `ph, pf` and conditional observation measures
`μh, μf`. -/
noncomputable def binaryModeJointMeasure {Y : Type*} [MeasurableSpace Y]
    (ph pf : ℝ) (μh μf : Measure Y) : Measure (Bool × Y) :=
  ENNReal.ofReal ph • (Measure.dirac true).prod μh +
    ENNReal.ofReal pf • (Measure.dirac false).prod μf

/-- Definitional unfolding of `binaryModeJointMeasure`. -/
theorem binaryModeJointMeasure_def {Y : Type*} [MeasurableSpace Y]
    (ph pf : ℝ) (μh μf : Measure Y) :
    binaryModeJointMeasure ph pf μh μf =
      ENNReal.ofReal ph • (Measure.dirac true).prod μh +
        ENNReal.ofReal pf • (Measure.dirac false).prod μf := by rfl

/-- When `0 ≤ ph`, `0 ≤ pf`, `ph + pf = 1`, and `μh, μf` are probability measures,
`binaryModeJointMeasure ph pf μh μf` is a probability measure on `Bool × Y`. -/
theorem isProbabilityMeasure_binaryModeJointMeasure {Y : Type*} [MeasurableSpace Y]
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    (μh μf : Measure Y) [IsProbabilityMeasure μh] [IsProbabilityMeasure μf] :
    IsProbabilityMeasure (binaryModeJointMeasure ph pf μh μf) :=
  ⟨by simp [binaryModeJointMeasure_def, ← ENNReal.ofReal_add hph hpf, hsum]⟩

/-- Sufficient condition for integrability with respect to `binaryModeJointMeasure`: slicewise
integrability of `y ↦ g (true, y)` under `μh` and `y ↦ g (false, y)` under `μf`. -/
theorem integrable_binaryModeJointMeasure {Y : Type*} [MeasurableSpace Y]
    (ph pf : ℝ) {μh μf : Measure Y} [SFinite μh] [SFinite μf] {g : Bool × Y → ℝ}
    (hgh : Integrable (fun y ↦ g (true, y)) μh)
    (hgf : Integrable (fun y ↦ g (false, y)) μf) :
    Integrable g (binaryModeJointMeasure ph pf μh μf) := by
  rw [binaryModeJointMeasure_def, Measure.dirac_prod, Measure.dirac_prod]
  have hh : Integrable g (μh.map (Prod.mk true)) :=
    (measurableEmbedding_prodMk_left true).integrable_map_iff.mpr hgh
  have hf : Integrable g (μf.map (Prod.mk false)) :=
    (measurableEmbedding_prodMk_left false).integrable_map_iff.mpr hgf
  exact integrable_add_measure.mpr
    ⟨hh.smul_measure ENNReal.ofReal_ne_top, hf.smul_measure ENNReal.ofReal_ne_top⟩

/-- Bochner integral decomposition over `binaryModeJointMeasure` into weighted mode-conditional
expectations. -/
theorem integral_binaryModeJointMeasure {Y : Type*} [MeasurableSpace Y]
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) {μh μf : Measure Y} [SFinite μh] [SFinite μf]
    {g : Bool × Y → ℝ} (hg : Integrable g (binaryModeJointMeasure ph pf μh μf)) :
    ∫ ω, g ω ∂binaryModeJointMeasure ph pf μh μf =
      ph * ∫ y, g (true, y) ∂μh + pf * ∫ y, g (false, y) ∂μf := by
  rw [binaryModeJointMeasure_def] at hg ⊢
  obtain ⟨hgh, hgf⟩ := integrable_add_measure.mp hg
  rw [integral_add_measure hgh hgf, integral_smul_measure, integral_smul_measure,
    Measure.dirac_prod, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left true).integral_map,
    (measurableEmbedding_prodMk_left false).integral_map,
    ENNReal.toReal_ofReal hph, ENNReal.toReal_ofReal hpf, smul_eq_mul, smul_eq_mul]

private lemma le_zeroOneModeLoss_of_isUnitBoundedModeLoss {loss : Bool → Bool → ℝ}
    (hLoss : IsUnitBoundedModeLoss loss) (κ κHat : Bool) :
    loss κ κHat ≤ zeroOneModeLoss κ κHat := by
  rw [isUnitBoundedModeLoss_iff] at hLoss
  by_cases h : κHat = κ
  · subst h; simp [hLoss.1]
  · rw [zeroOneModeLoss_of_ne h]; exact (hLoss.2 κ κHat).2

private lemma le_max_mul_zeroOneModeLoss {loss : Bool → Bool → ℝ}
    (hDiag : ∀ b, loss b b = 0) (κ κHat : Bool) :
    loss κ κHat ≤ max (loss true false) (loss false true) * zeroOneModeLoss κ κHat := by
  cases κ <;> cases κHat <;> simp [hDiag]

/-- Expected mode-detection objective $J_d = \mathbb{E}[\mathrm{loss}(\kappa, \hat{\kappa}(y))]$
under `binaryModeJointMeasure ph pf μh μf`. -/
noncomputable def detectionObjective {Y : Type*} [MeasurableSpace Y]
    (ph pf : ℝ) (μh μf : Measure Y) (loss : Bool → Bool → ℝ) (κHat : Y → Bool) : ℝ :=
  ∫ ω, loss ω.1 (κHat ω.2) ∂binaryModeJointMeasure ph pf μh μf

/-- Definitional unfolding of `detectionObjective`. -/
theorem detectionObjective_def {Y : Type*} [MeasurableSpace Y]
    (ph pf : ℝ) (μh μf : Measure Y) (loss : Bool → Bool → ℝ) (κHat : Y → Bool) :
    detectionObjective ph pf μh μf loss κHat =
      ∫ ω, loss ω.1 (κHat ω.2) ∂binaryModeJointMeasure ph pf μh μf := by
  rfl

private lemma measurable_loss_comp {Y : Type*} [MeasurableSpace Y]
    (loss : Bool → Bool → ℝ) (b : Bool) {κHat : Y → Bool} (hκ : Measurable κHat) :
    Measurable (fun y ↦ loss b (κHat y)) := by
  have heq : (fun y ↦ loss b (κHat y)) =
      fun y ↦ if κHat y = true then loss b true else loss b false := by
    ext y; cases κHat y <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun hκ measurable_const) measurable_const measurable_const

private lemma norm_loss_le_max (loss : Bool → Bool → ℝ) (b c : Bool) :
    ‖loss b c‖ ≤ max ‖loss b true‖ ‖loss b false‖ := by
  cases c
  · exact le_max_right _ _
  · exact le_max_left _ _

private lemma integrable_loss_comp_of_isFiniteMeasure {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] (loss : Bool → Bool → ℝ) (b : Bool)
    {κHat : Y → Bool} (hκ : Measurable κHat) :
    Integrable (fun y ↦ loss b (κHat y)) μ :=
  Integrable.of_bound (measurable_loss_comp loss b hκ).aestronglyMeasurable
    (max ‖loss b true‖ ‖loss b false‖) (.of_forall fun y ↦ norm_loss_le_max loss b (κHat y))

/-- Decomposition of `detectionObjective` into prior-weighted conditional risk integrals for any
measurable detector `κHat` on finite mode-conditional measures. -/
theorem detectionObjective_eq_add_integral {Y : Type*} [MeasurableSpace Y]
    {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    (μh μf : Measure Y) [IsFiniteMeasure μh] [IsFiniteMeasure μf]
    (loss : Bool → Bool → ℝ) {κHat : Y → Bool} (hκ : Measurable κHat) :
    detectionObjective ph pf μh μf loss κHat =
      ph * ∫ y, loss true (κHat y) ∂μh + pf * ∫ y, loss false (κHat y) ∂μf := by
  rw [detectionObjective_def]
  exact integral_binaryModeJointMeasure hph hpf
    (integrable_binaryModeJointMeasure ph pf
      (integrable_loss_comp_of_isFiniteMeasure loss true hκ)
      (integrable_loss_comp_of_isFiniteMeasure loss false hκ))

/-- Bayesian posterior probability $p(i \mid y)$ of mode `i : Bool` given observation `y : Y`,
prior weights `ph, pf`, and mode densities `fh, ff`, defaulting to the prior when the marginal
density vanishes. -/
noncomputable def bayesModePosterior {Y : Type*} (ph pf : ℝ) (fh ff : Y → ℝ)
    (i : Bool) (y : Y) : ℝ :=
  let wh := ph * fh y
  let wf := pf * ff y
  if wh + wf = 0 then (if i then ph else pf) else (if i then wh else wf) / (wh + wf)

/-- Definitional unfolding of `bayesModePosterior`. -/
theorem bayesModePosterior_def {Y : Type*} (ph pf : ℝ) (fh ff : Y → ℝ) (i : Bool) (y : Y) :
    bayesModePosterior ph pf fh ff i y =
      (let wh := ph * fh y
       let wf := pf * ff y
       if wh + wf = 0 then (if i then ph else pf) else (if i then wh else wf) / (wh + wf)) := by
  rfl

/-- Evaluation of `bayesModePosterior` when the marginal density `ph * fh y + pf * ff y` is
strictly positive. -/
theorem bayesModePosterior_of_pos {Y : Type*} {ph pf : ℝ} {fh ff : Y → ℝ} (i : Bool) {y : Y}
    (hpos : 0 < ph * fh y + pf * ff y) :
    bayesModePosterior ph pf fh ff i y =
      (if i then ph * fh y else pf * ff y) / (ph * fh y + pf * ff y) := by
  rw [bayesModePosterior_def]
  dsimp only
  rw [ite_eq_right hpos.ne']

/-- The Bayesian mode posteriors of `true` and `false` sum to `1` whenever `ph + pf = 1`. -/
theorem bayesModePosterior_true_add_false {Y : Type*} {ph pf : ℝ} (hsum : ph + pf = 1)
    (fh ff : Y → ℝ) (y : Y) :
    bayesModePosterior ph pf fh ff true y + bayesModePosterior ph pf fh ff false y = 1 := by
  by_cases h0 : ph * fh y + pf * ff y = 0
  · simp [bayesModePosterior_def, h0, hsum]
  · simp only [bayesModePosterior_def, h0, ↓reduceIte, Bool.false_eq_true]
    rw [← add_div, div_self h0]

/-- Maximum a posteriori (MAP) binary mode detector, returning `true` (fault-free mode `h`) when
`pf * ff y ≤ ph * fh y` and `false` (faulty mode `f`) otherwise. -/
noncomputable def mapModeDetector {Y : Type*} (ph pf : ℝ) (fh ff : Y → ℝ) (y : Y) : Bool := by
  classical
  exact decide (pf * ff y ≤ ph * fh y)

/-- Definitional unfolding of `mapModeDetector`. -/
theorem mapModeDetector_def {Y : Type*} (ph pf : ℝ) (fh ff : Y → ℝ) (y : Y) :
    mapModeDetector ph pf fh ff y =
      (by classical exact decide (pf * ff y ≤ ph * fh y)) := by
  rfl

/-- `mapModeDetector` selects `true` if and only if `pf * ff y ≤ ph * fh y`. -/
@[simp, grind =]
theorem mapModeDetector_eq_true_iff {Y : Type*} {ph pf : ℝ} {fh ff : Y → ℝ} {y : Y} :
    mapModeDetector ph pf fh ff y = true ↔ pf * ff y ≤ ph * fh y := by
  classical
  simp [mapModeDetector_def]

/-- `mapModeDetector` selects `false` if and only if `ph * fh y < pf * ff y`. -/
@[simp, grind =]
theorem mapModeDetector_eq_false_iff {Y : Type*} {ph pf : ℝ} {fh ff : Y → ℝ} {y : Y} :
    mapModeDetector ph pf fh ff y = false ↔ ph * fh y < pf * ff y := by
  classical
  simp [mapModeDetector_def]

/-- Measurability of `mapModeDetector` when the mode densities `fh` and `ff` are measurable. -/
@[fun_prop]
theorem measurable_mapModeDetector {Y : Type*} [MeasurableSpace Y]
    (ph pf : ℝ) {fh ff : Y → ℝ} (hfh : Measurable fh) (hff : Measurable ff) :
    Measurable (mapModeDetector ph pf fh ff) := by
  classical
  have heq : mapModeDetector ph pf fh ff =
      fun y ↦ if y ∈ {z | pf * ff z ≤ ph * fh z} then true else false := by
    ext y
    by_cases h : pf * ff y ≤ ph * fh y <;> simp [mapModeDetector_def, h]
  rw [heq]
  exact Measurable.ite (measurableSet_le (measurable_const.mul hff) (measurable_const.mul hfh))
    measurable_const measurable_const

/-- Whenever `0 < ph * fh y + pf * ff y`, `mapModeDetector` maximizes `bayesModePosterior` over
`i : Bool`. -/
theorem bayesModePosterior_le_mapModeDetector_of_pos {Y : Type*} {ph pf : ℝ} {fh ff : Y → ℝ}
    (i : Bool) {y : Y} (hpos : 0 < ph * fh y + pf * ff y) :
    bayesModePosterior ph pf fh ff i y ≤
      bayesModePosterior ph pf fh ff (mapModeDetector ph pf fh ff y) y := by
  rw [bayesModePosterior_of_pos i hpos, bayesModePosterior_of_pos _ hpos]
  by_cases h : pf * ff y ≤ ph * fh y
  · rw [mapModeDetector_eq_true_iff.mpr h]
    cases i
    · exact div_le_div_of_nonneg_right h hpos.le
    · exact le_rfl
  · have hlt : ph * fh y < pf * ff y := not_le.mp h
    rw [mapModeDetector_eq_false_iff.mpr hlt]
    cases i
    · exact le_rfl
    · exact div_le_div_of_nonneg_right hlt.le hpos.le

/-- Pointwise posterior optimality of `mapModeDetector` ($\arg\max_{i \in \{h, f\}} p(i \mid y)$):
whenever `0 ≤ ph`, `0 ≤ pf`, `ph + pf = 1`, `0 ≤ fh y`, and `0 ≤ ff y`, `mapModeDetector`
maximizes `bayesModePosterior` over `i : Bool` provided either `pf ≤ ph` (breaking zero-density
ties consistently with `≤`) or `0 < ph * fh y + pf * ff y`. -/
theorem bayesModePosterior_le_mapModeDetector {Y : Type*} {ph pf : ℝ} {fh ff : Y → ℝ}
    (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    (i : Bool) {y : Y} (hfh : 0 ≤ fh y) (hff : 0 ≤ ff y)
    (htie : pf ≤ ph ∨ 0 < ph * fh y + pf * ff y) :
    bayesModePosterior ph pf fh ff i y ≤
      bayesModePosterior ph pf fh ff (mapModeDetector ph pf fh ff y) y := by
  have h1 : bayesModePosterior ph pf fh ff true y +
      bayesModePosterior ph pf fh ff false y = 1 :=
    bayesModePosterior_true_add_false hsum fh ff y
  have hnn : 0 ≤ ph * fh y + pf * ff y := add_nonneg (mul_nonneg hph hfh) (mul_nonneg hpf hff)
  rcases hnn.eq_or_lt with h0 | hpos
  · have h0' : ph * fh y + pf * ff y = 0 := h0.symm
    have hp : pf ≤ ph := htie.resolve_right (by linarith)
    have hwh0 : ph * fh y = 0 := by linarith [mul_nonneg hph hfh, mul_nonneg hpf hff]
    have hwf0 : pf * ff y = 0 := by linarith [mul_nonneg hph hfh, mul_nonneg hpf hff]
    have hmap : mapModeDetector ph pf fh ff y = true :=
      mapModeDetector_eq_true_iff.mpr (by linarith)
    rw [hmap]
    cases i
    · simp only [bayesModePosterior_def, h0', ↓reduceIte, Bool.false_eq_true]
      linarith [h1]
    · exact le_rfl
  · linarith [bayesModePosterior_le_mapModeDetector_of_pos i hpos, h1]

/-- Pointwise posterior optimality of `mapModeDetector` when both mode densities are strictly
positive at `y` (such as nondegenerate multivariate Gaussian densities). -/
theorem bayesModePosterior_le_mapModeDetector_of_density_pos {Y : Type*} {ph pf : ℝ}
    {fh ff : Y → ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf) (hsum : ph + pf = 1)
    (i : Bool) {y : Y} (hfh : 0 < fh y) (hff : 0 < ff y) :
    bayesModePosterior ph pf fh ff i y ≤
      bayesModePosterior ph pf fh ff (mapModeDetector ph pf fh ff y) y := by
  refine bayesModePosterior_le_mapModeDetector hph hpf hsum i hfh.le hff.le (Or.inr ?_)
  rcases hph.eq_or_lt with rfl | hph_pos
  · have hpf1 : pf = 1 := by linarith
    subst hpf1; positivity
  · exact add_pos_of_pos_of_nonneg (mul_pos hph_pos hfh) (mul_nonneg hpf hff.le)

private lemma integrable_of_isFiniteMeasure_withDensity {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} {f : Y → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    {μ : Measure Y} [IsFiniteMeasure μ] (hμ : μ = ξ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    Integrable f ξ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hlt : (ξ.withDensity (fun y ↦ ENNReal.ofReal (f y))) Set.univ < ⊤ :=
    hμ ▸ measure_lt_top μ Set.univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hlt
  refine (lintegral_congr fun y ↦ ?_).trans_lt hlt
  exact Real.eNorm_eq_ofReal (hf_nn y)

private lemma integrable_weighted_loss {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} {p : ℝ} (hp : 0 ≤ p) {f : Y → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f ξ)
    (loss : Bool → Bool → ℝ) (b : Bool) {κHat : Y → Bool} (hκ : Measurable κHat) :
    Integrable (fun y ↦ p * (f y * loss b (κHat y))) ξ := by
  refine ((hf_int.mul_const (max ‖loss b true‖ ‖loss b false‖)).const_mul p).mono'
    ((measurable_const.mul (hf_meas.mul (measurable_loss_comp loss b hκ))).aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (hf_nn y)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_loss_le_max loss b (κHat y)) (hf_nn y)) hp

private lemma detectionObjective_eq_integral_withDensity {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {fh ff : Y → ℝ} (hfh_meas : Measurable fh) (hff_meas : Measurable ff)
    (hfh_nn : ∀ y, 0 ≤ fh y) (hff_nn : ∀ y, 0 ≤ ff y)
    {μh μf : Measure Y} [IsFiniteMeasure μh] [IsFiniteMeasure μf]
    (hμh : μh = ξ.withDensity (fun y ↦ ENNReal.ofReal (fh y)))
    (hμf : μf = ξ.withDensity (fun y ↦ ENNReal.ofReal (ff y)))
    (loss : Bool → Bool → ℝ) {κHat : Y → Bool} (hκ : Measurable κHat) :
    detectionObjective ph pf μh μf loss κHat =
      ∫ y, (ph * (fh y * loss true (κHat y)) + pf * (ff y * loss false (κHat y))) ∂ξ := by
  have hfh_int : Integrable fh ξ :=
    integrable_of_isFiniteMeasure_withDensity hfh_meas hfh_nn hμh
  have hff_int : Integrable ff ξ :=
    integrable_of_isFiniteMeasure_withDensity hff_meas hff_nn hμf
  have hint_h := integrable_weighted_loss hph hfh_meas hfh_nn hfh_int loss true hκ
  have hint_f := integrable_weighted_loss hpf hff_meas hff_nn hff_int loss false hκ
  rw [detectionObjective_eq_add_integral hph hpf μh μf loss hκ]
  have h_eq_h : ∫ y, loss true (κHat y) ∂μh = ∫ y, fh y * loss true (κHat y) ∂ξ := by
    rw [hμh, integral_withDensity_eq_integral_toReal_smul hfh_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp [ENNReal.toReal_ofReal (hfh_nn y), smul_eq_mul])
  have h_eq_f : ∫ y, loss false (κHat y) ∂μf = ∫ y, ff y * loss false (κHat y) ∂ξ := by
    rw [hμf, integral_withDensity_eq_integral_toReal_smul hff_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp [ENNReal.toReal_ofReal (hff_nn y), smul_eq_mul])
  rw [h_eq_h, h_eq_f, ← integral_const_mul, ← integral_const_mul, ← integral_add hint_h hint_f]

private lemma mapModeDetector_pointwise_zeroOneRisk {Y : Type*}
    (ph pf : ℝ) (fh ff : Y → ℝ) (y : Y) :
    ph * (fh y * zeroOneModeLoss true (mapModeDetector ph pf fh ff y)) +
        pf * (ff y * zeroOneModeLoss false (mapModeDetector ph pf fh ff y)) =
      min (ph * fh y) (pf * ff y) := by
  by_cases h : pf * ff y ≤ ph * fh y
  · rw [mapModeDetector_eq_true_iff.mpr h, min_eq_right h]
    simp
  · have hlt : ph * fh y < pf * ff y := not_le.mp h
    rw [mapModeDetector_eq_false_iff.mpr hlt, min_eq_left hlt.le]
    simp

/-- Exact Bayes risk of `mapModeDetector` under `zeroOneModeLoss`: the expected misclassification
probability equals $\int \min(p_h f_h(y), p_f f_f(y)) \, d\xi(y)$. -/
theorem detectionObjective_mapModeDetector_eq_integral_min {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {fh ff : Y → ℝ} (hfh_meas : Measurable fh) (hff_meas : Measurable ff)
    (hfh_nn : ∀ y, 0 ≤ fh y) (hff_nn : ∀ y, 0 ≤ ff y)
    {μh μf : Measure Y} [IsFiniteMeasure μh] [IsFiniteMeasure μf]
    (hμh : μh = ξ.withDensity (fun y ↦ ENNReal.ofReal (fh y)))
    (hμf : μf = ξ.withDensity (fun y ↦ ENNReal.ofReal (ff y))) :
    detectionObjective ph pf μh μf zeroOneModeLoss (mapModeDetector ph pf fh ff) =
      ∫ y, min (ph * fh y) (pf * ff y) ∂ξ := by
  rw [detectionObjective_eq_integral_withDensity hph hpf hfh_meas hff_meas hfh_nn hff_nn hμh hμf
    zeroOneModeLoss (measurable_mapModeDetector ph pf hfh_meas hff_meas)]
  exact integral_congr_ae (.of_forall (mapModeDetector_pointwise_zeroOneRisk ph pf fh ff))

/-- Bayes optimality of `mapModeDetector`: among all measurable binary detectors `κHat : Y → Bool`,
`mapModeDetector` minimizes `detectionObjective` under `zeroOneModeLoss`. -/
theorem detectionObjective_mapModeDetector_le {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {fh ff : Y → ℝ} (hfh_meas : Measurable fh) (hff_meas : Measurable ff)
    (hfh_nn : ∀ y, 0 ≤ fh y) (hff_nn : ∀ y, 0 ≤ ff y)
    {μh μf : Measure Y} [IsFiniteMeasure μh] [IsFiniteMeasure μf]
    (hμh : μh = ξ.withDensity (fun y ↦ ENNReal.ofReal (fh y)))
    (hμf : μf = ξ.withDensity (fun y ↦ ENNReal.ofReal (ff y)))
    {κHat : Y → Bool} (hκ : Measurable κHat) :
    detectionObjective ph pf μh μf zeroOneModeLoss (mapModeDetector ph pf fh ff) ≤
      detectionObjective ph pf μh μf zeroOneModeLoss κHat := by
  have hfh_int : Integrable fh ξ :=
    integrable_of_isFiniteMeasure_withDensity hfh_meas hfh_nn hμh
  have hff_int : Integrable ff ξ :=
    integrable_of_isFiniteMeasure_withDensity hff_meas hff_nn hμf
  rw [detectionObjective_mapModeDetector_eq_integral_min hph hpf hfh_meas hff_meas hfh_nn hff_nn
      hμh hμf,
    detectionObjective_eq_integral_withDensity hph hpf hfh_meas hff_meas hfh_nn hff_nn hμh hμf
      zeroOneModeLoss hκ]
  have hint_min : Integrable (fun y ↦ min (ph * fh y) (pf * ff y)) ξ :=
    (hfh_int.const_mul ph).inf (hff_int.const_mul pf)
  have hint_rhs :=
    (integrable_weighted_loss hph hfh_meas hfh_nn hfh_int zeroOneModeLoss true hκ).add
      (integrable_weighted_loss hpf hff_meas hff_nn hff_int zeroOneModeLoss false hκ)
  refine integral_mono hint_min hint_rhs fun y ↦ ?_
  cases κHat y <;> simp

private lemma min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hmin_nn : 0 ≤ min a b := le_min ha hb
  have hsq : (min a b) ^ 2 ≤ a * b := by
    rw [sq]
    exact mul_le_mul (min_le_left a b) (min_le_right a b) hmin_nn ha
  calc min a b = Real.sqrt ((min a b) ^ 2) := (Real.sqrt_sq hmin_nn).symm
    _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hsq

/-- General Bhattacharyya / Hellinger-affinity upper bound on MAP mode-detection risk: for any
`loss` satisfying `IsUnitBoundedModeLoss loss`,
`detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff) ≤
  √(ph * pf) * hellingerAffinity μh μf`. -/
theorem detectionObjective_mapModeDetector_le_hellingerAffinity {Y : Type*} [MeasurableSpace Y]
    {ξ : Measure Y} [SigmaFinite ξ] {ph pf : ℝ} (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {fh ff : Y → ℝ} (hfh_meas : Measurable fh) (hff_meas : Measurable ff)
    (hfh_nn : ∀ y, 0 ≤ fh y) (hff_nn : ∀ y, 0 ≤ ff y)
    {μh μf : Measure Y} [IsFiniteMeasure μh] [IsFiniteMeasure μf]
    (hμh : μh = ξ.withDensity (fun y ↦ ENNReal.ofReal (fh y)))
    (hμf : μf = ξ.withDensity (fun y ↦ ENNReal.ofReal (ff y)))
    {loss : Bool → Bool → ℝ} (hLoss : IsUnitBoundedModeLoss loss) :
    detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff) ≤
      Real.sqrt (ph * pf) * InformationTheory.hellingerAffinity μh μf := by
  have hκ : Measurable (mapModeDetector ph pf fh ff) :=
    measurable_mapModeDetector ph pf hfh_meas hff_meas
  have hfh_int : Integrable fh ξ :=
    integrable_of_isFiniteMeasure_withDensity hfh_meas hfh_nn hμh
  have hff_int : Integrable ff ξ :=
    integrable_of_isFiniteMeasure_withDensity hff_meas hff_nn hμf
  have hle_zeroOne : detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff) ≤
      detectionObjective ph pf μh μf zeroOneModeLoss (mapModeDetector ph pf fh ff) := by
    rw [detectionObjective_eq_add_integral hph hpf μh μf loss hκ,
      detectionObjective_eq_add_integral hph hpf μh μf zeroOneModeLoss hκ]
    refine add_le_add
      (mul_le_mul_of_nonneg_left
        (integral_mono (integrable_loss_comp_of_isFiniteMeasure loss true hκ)
          (integrable_loss_comp_of_isFiniteMeasure zeroOneModeLoss true hκ)
          fun y ↦ le_zeroOneModeLoss_of_isUnitBoundedModeLoss hLoss true _) hph)
      (mul_le_mul_of_nonneg_left
        (integral_mono (integrable_loss_comp_of_isFiniteMeasure loss false hκ)
          (integrable_loss_comp_of_isFiniteMeasure zeroOneModeLoss false hκ)
          fun y ↦ le_zeroOneModeLoss_of_isUnitBoundedModeLoss hLoss false _) hpf)
  have hint_sqrt : Integrable (fun y ↦ Real.sqrt (fh y * ff y)) ξ := by
    refine ((hfh_int.add hff_int).div_const 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (fh y) - Real.sqrt (ff y)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hfh_nn y), Real.sq_sqrt (hff_nn y),
      Real.sqrt_mul (hfh_nn y) (ff y)]
  have haff : InformationTheory.hellingerAffinity μh μf =
      ∫ y, Real.sqrt (fh y * ff y) ∂ξ := by
    have hμh_ac : μh ≪ ξ := hμh ▸ withDensity_absolutelyContinuous ξ _
    have hμf_ac : μf ≪ ξ := hμf ▸ withDensity_absolutelyContinuous ξ _
    rw [InformationTheory.hellingerAffinity_eq_integral_of_ac hμh_ac hμf_ac]
    have hrn_h : μh.rnDeriv ξ =ᵐ[ξ] fun y ↦ ENNReal.ofReal (fh y) :=
      hμh ▸ Measure.rnDeriv_withDensity ξ hfh_meas.ennreal_ofReal
    have hrn_f : μf.rnDeriv ξ =ᵐ[ξ] fun y ↦ ENNReal.ofReal (ff y) :=
      hμf ▸ Measure.rnDeriv_withDensity ξ hff_meas.ennreal_ofReal
    refine integral_congr_ae ?_
    filter_upwards [hrn_h, hrn_f] with y hyh hyf
    rw [hyh, hyf, ENNReal.toReal_ofReal (hfh_nn y), ENNReal.toReal_ofReal (hff_nn y)]
  refine hle_zeroOne.trans ?_
  rw [detectionObjective_mapModeDetector_eq_integral_min hph hpf hfh_meas hff_meas hfh_nn hff_nn
      hμh hμf,
    haff, ← integral_const_mul]
  refine integral_mono ((hfh_int.const_mul ph).inf (hff_int.const_mul pf))
    (hint_sqrt.const_mul (Real.sqrt (ph * pf))) fun y ↦ ?_
  calc min (ph * fh y) (pf * ff y)
      ≤ Real.sqrt ((ph * fh y) * (pf * ff y)) :=
        min_le_sqrt_mul (mul_nonneg hph (hfh_nn y)) (mul_nonneg hpf (hff_nn y))
    _ = Real.sqrt ((ph * pf) * (fh y * ff y)) := by ring_nf
    _ = Real.sqrt (ph * pf) * Real.sqrt (fh y * ff y) :=
        Real.sqrt_mul (mul_nonneg hph hpf) (fh y * ff y)

/-- General scaled Bhattacharyya / Hellinger-affinity upper bound on MAP mode-detection risk for
any nonnegative loss vanishing on correct mode identification (`Body.tex:294`):
`detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff) ≤
  max (loss true false) (loss false true) * √(ph * pf) * hellingerAffinity μh μf`. -/
theorem detectionObjective_mapModeDetector_le_mul_hellingerAffinity {Y : Type*}
    [MeasurableSpace Y] {ξ : Measure Y} [SigmaFinite ξ] {ph pf : ℝ}
    (hph : 0 ≤ ph) (hpf : 0 ≤ pf)
    {fh ff : Y → ℝ} (hfh_meas : Measurable fh) (hff_meas : Measurable ff)
    (hfh_nn : ∀ y, 0 ≤ fh y) (hff_nn : ∀ y, 0 ≤ ff y)
    {μh μf : Measure Y} [IsFiniteMeasure μh] [IsFiniteMeasure μf]
    (hμh : μh = ξ.withDensity (fun y ↦ ENNReal.ofReal (fh y)))
    (hμf : μf = ξ.withDensity (fun y ↦ ENNReal.ofReal (ff y)))
    {loss : Bool → Bool → ℝ} (hDiag : ∀ b, loss b b = 0)
    (hNonneg : ∀ b₁ b₂, 0 ≤ loss b₁ b₂) :
    detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff) ≤
      max (loss true false) (loss false true) * Real.sqrt (ph * pf) *
        InformationTheory.hellingerAffinity μh μf := by
  set M : ℝ := max (loss true false) (loss false true)
  have hM : 0 ≤ M := le_max_of_le_left (hNonneg true false)
  have hκ : Measurable (mapModeDetector ph pf fh ff) :=
    measurable_mapModeDetector ph pf hfh_meas hff_meas
  have hle_mul : detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff) ≤
      M * detectionObjective ph pf μh μf zeroOneModeLoss (mapModeDetector ph pf fh ff) := by
    rw [detectionObjective_eq_add_integral hph hpf μh μf loss hκ,
      detectionObjective_eq_add_integral hph hpf μh μf zeroOneModeLoss hκ]
    have hint_h : ∫ y, loss true (mapModeDetector ph pf fh ff y) ∂μh ≤
        M * ∫ y, zeroOneModeLoss true (mapModeDetector ph pf fh ff y) ∂μh := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_loss_comp_of_isFiniteMeasure loss true hκ)
        ((integrable_loss_comp_of_isFiniteMeasure zeroOneModeLoss true hκ).const_mul M)
        fun y ↦ le_max_mul_zeroOneModeLoss hDiag true _
    have hint_f : ∫ y, loss false (mapModeDetector ph pf fh ff y) ∂μf ≤
        M * ∫ y, zeroOneModeLoss false (mapModeDetector ph pf fh ff y) ∂μf := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_loss_comp_of_isFiniteMeasure loss false hκ)
        ((integrable_loss_comp_of_isFiniteMeasure zeroOneModeLoss false hκ).const_mul M)
        fun y ↦ le_max_mul_zeroOneModeLoss hDiag false _
    calc ph * ∫ y, loss true (mapModeDetector ph pf fh ff y) ∂μh +
          pf * ∫ y, loss false (mapModeDetector ph pf fh ff y) ∂μf
        ≤ ph * (M * ∫ y, zeroOneModeLoss true (mapModeDetector ph pf fh ff y) ∂μh) +
            pf * (M * ∫ y, zeroOneModeLoss false (mapModeDetector ph pf fh ff y) ∂μf) :=
          add_le_add (mul_le_mul_of_nonneg_left hint_h hph) (mul_le_mul_of_nonneg_left hint_f hpf)
      _ = M * (ph * ∫ y, zeroOneModeLoss true (mapModeDetector ph pf fh ff y) ∂μh +
            pf * ∫ y, zeroOneModeLoss false (mapModeDetector ph pf fh ff y) ∂μf) := by ring
  have hunit : detectionObjective ph pf μh μf zeroOneModeLoss (mapModeDetector ph pf fh ff) ≤
      Real.sqrt (ph * pf) * InformationTheory.hellingerAffinity μh μf :=
    detectionObjective_mapModeDetector_le_hellingerAffinity hph hpf hfh_meas hff_meas hfh_nn hff_nn
      hμh hμf isUnitBoundedModeLoss_zeroOneModeLoss
  calc detectionObjective ph pf μh μf loss (mapModeDetector ph pf fh ff)
      ≤ M * detectionObjective ph pf μh μf zeroOneModeLoss (mapModeDetector ph pf fh ff) := hle_mul
    _ ≤ M * (Real.sqrt (ph * pf) * InformationTheory.hellingerAffinity μh μf) :=
        mul_le_mul_of_nonneg_left hunit hM
    _ = M * Real.sqrt (ph * pf) * InformationTheory.hellingerAffinity μh μf :=
      (mul_assoc _ _ _).symm

end BinaryModeDetection

attribute [nolint defsWithUnderscore]
  binaryModeJointMeasure detectionObjective bayesModePosterior mapModeDetector

end Papers.arxiv_2209_06760
