module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.HazardAging
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2210_13159.ProbabilityPrelim

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.LogNormal.Hazard

/-!
# Independent Restart Processes and Usefulness of Restarts for Long-Tailed Distributions

Formalization of Section 3.3 of Lorenz and Wörz (2022) under standard Lean axioms: restart
runtime expectations on `Measure.infinitePi`, the quantile criterion, the interval inverse
function theorem, tail limits of `R(p, X)`, hazard-rate long-tailedness, and the main theorem.

## Source correspondence
`main.tex`: `\label{def:RestartsUseful}`,
`\label{theo:sufficient}`, `\label{lem:exp_infinite_restart}`, `\label{thm:IfThm}`,
`\label{def:hazard_rate}`, `\label{lem:appendixlemma}`, `\label{theo:long_tail_restarts}`.

## Formalization notes
None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_13159

/-- Expected runtime of restarting at cutoff $t$ in $[0, \infty]$ via `lintegral`. -/
def restartedExpectedRuntime (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (min x t) ∂μ) / ENNReal.ofReal (cdf μ t)
/-- Definitional expansion of `restartedExpectedRuntime`. -/
lemma restartedExpectedRuntime_def (μ : Measure ℝ) : restartedExpectedRuntime μ =
    fun t ↦ (∫⁻ x, ENNReal.ofReal (min x t) ∂μ) / ENNReal.ofReal (cdf μ t) := by
  ext t; rw [restartedExpectedRuntime]
/-- Pointwise evaluation of `restartedExpectedRuntime`. -/
@[simp] lemma restartedExpectedRuntime_apply (μ : Measure ℝ) (t : ℝ) :
    restartedExpectedRuntime μ t = (∫⁻ x, ENNReal.ofReal (min x t) ∂μ) /
      ENNReal.ofReal (cdf μ t) := by rw [restartedExpectedRuntime_def]
/-- Explicit i.i.d. restarted-trial runtime on $\mathbb{N} \to \mathbb{R}$. -/
def restartedRuntime (t : ℝ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if ∀ j < k, t < ω j then ENNReal.ofReal (min (ω k) t) else 0
/-- Definitional expansion of `restartedRuntime`. -/
lemma restartedRuntime_def (t : ℝ) : restartedRuntime t =
    fun ω ↦ ∑' k : ℕ, if ∀ j < k, t < ω j then ENNReal.ofReal (min (ω k) t) else 0 := by
  ext ω; rw [restartedRuntime]
/-- Pointwise evaluation of `restartedRuntime`. -/
@[simp] lemma restartedRuntime_apply (t : ℝ) (ω : ℕ → ℝ) : restartedRuntime t ω =
    ∑' k : ℕ, if ∀ j < k, t < ω j then ENNReal.ofReal (min (ω k) t) else 0 := by
  rw [restartedRuntime_def]
/-- Expected total runtime of `restartedRuntime t` under `Measure.infinitePi (fun _ ↦ μ)` equals
`restartedExpectedRuntime μ t`. -/
theorem lintegral_restartedRuntime_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} :
    ∫⁻ ω, restartedRuntime t ω ∂(Measure.infinitePi fun _ ↦ μ) =
      restartedExpectedRuntime μ t := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ μ
  change ∫⁻ ω, restartedRuntime t ω ∂P = restartedExpectedRuntime μ t
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) P :=
    iIndepFun_infinitePi (P := fun _ ↦ μ) (fun _ ↦ measurable_id)
  let factor (k j : ℕ) (x : ℝ) : ℝ≥0∞ :=
    if j < k then (Set.Ioi t).indicator 1 x else ENNReal.ofReal (min x t)
  have hfac_meas (k j : ℕ) : Measurable (factor k j) := by
    dsimp only [factor]; split_ifs
    · exact measurable_const.indicator measurableSet_Ioi
    · exact ((continuous_id.min continuous_const).measurable).ennreal_ofReal
  have hF_eq (k : ℕ) (ω : ℕ → ℝ) :
      (if ∀ j < k, t < ω j then ENNReal.ofReal (min (ω k) t) else 0) =
        ∏ j ∈ Finset.range (k + 1), factor k j (ω j) := by
    rw [Finset.prod_range_succ,
      show factor k k (ω k) = ENNReal.ofReal (min (ω k) t) from by simp [factor]]
    by_cases h : ∀ j < k, t < ω j
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Finset.prod_eq_one fun j hj ↦ ?_, one_mul]
      simp [factor, Finset.mem_range.mp hj,
        Set.indicator_of_mem (Set.mem_Ioi.mpr (h j (Finset.mem_range.mp hj)))]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h]; push Not at h; obtain ⟨j₀, hj₀, hle⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj₀) ?_, zero_mul]
      simp [factor, hj₀, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hle))]
  rw [funext (restartedRuntime_apply t), lintegral_tsum fun k ↦ by
    simp_rw [hF_eq]
    exact (Finset.measurable_prod _ fun j _ ↦
      (hfac_meas k j).comp (measurable_pi_apply j)).aemeasurable]
  have hterm (k : ℕ) :
      (∫⁻ ω, (if ∀ j < k, t < ω j then ENNReal.ofReal (min (ω k) t) else 0) ∂P) =
        (μ (Set.Ioi t)) ^ k * ∫⁻ x, ENNReal.ofReal (min x t) ∂μ := by
    simp_rw [hF_eq]
    have hX : iIndepFun (fun j (ω : ℕ → ℝ) ↦ factor k j (ω j)) P :=
      hind.comp (factor k) (hfac_meas k)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (k + 1)) _ hX
      fun j ↦ (hfac_meas k j).comp (measurable_pi_apply j), Finset.prod_range_succ,
      Finset.prod_congr rfl fun j hj ↦ ?_, Finset.prod_const, Finset.card_range]
    · congr 1
      refine (lintegral_congr fun (ω : ℕ → ℝ) ↦
        show factor k k (ω k) = ENNReal.ofReal (min (ω k) t) from by
          simp only [factor, lt_self_iff_false, ↓reduceIte]).trans ?_
      exact (lintegral_map (f := fun x ↦ ENNReal.ofReal (min x t))
        ((continuous_id.min continuous_const).measurable).ennreal_ofReal
        (measurable_pi_apply k)).symm.trans (by rw [Measure.infinitePi_map_eval])
    · refine (lintegral_congr fun (ω : ℕ → ℝ) ↦
        show factor k j (ω j) = (Set.Ioi t).indicator 1 (ω j) from by
          simp only [factor, Finset.mem_range.mp hj, ↓reduceIte]).trans ?_
      exact (lintegral_map (f := (Set.Ioi t).indicator 1)
        (measurable_const.indicator measurableSet_Ioi) (measurable_pi_apply j)).symm.trans
        (by rw [Measure.infinitePi_map_eval, lintegral_indicator_one measurableSet_Ioi])
  simp_rw [hterm]; rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ← prob_compl_eq_one_sub measurableSet_Ioi, compl_Ioi,
    ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, ← cdf_eq_real, mul_comm,
    ← div_eq_mul_inv, restartedExpectedRuntime_apply]

private lemma ae_pos_of_measure_Iic_zero {μ : Measure ℝ} (h0 : μ (Set.Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; convert h0 using 2; ext x; simp

/-- For $t \ge 0$, `restartedExpectedRuntime` equals `ENNReal.ofReal (rmst μ t) / ...`. -/
theorem restartedExpectedRuntime_eq_ofReal_rmst_div (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    restartedExpectedRuntime μ t = ENNReal.ofReal (rmst μ t) / ENNReal.ofReal (cdf μ t) := by
  have h0' : μ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h0
  rw [restartedExpectedRuntime_apply, rmst_eq_integral_min h0' ht,
    ofReal_integral_eq_lintegral_ofReal (integrable_min_const_of_measure_Iio_eq_zero h0' t)
      ((ae_pos_of_measure_Iic_zero h0).mono fun _ hx ↦ le_min hx.le ht)]
/-- Restarts are useful for $\mu$ iff some $t > 0$ with $F_\mu(t) > 0$ beats $\mathbb{E}[X]$. -/
def RestartsUseful (μ : Measure ℝ) : Prop :=
  ∃ t > 0, 0 < cdf μ t ∧ restartedExpectedRuntime μ t < ∫⁻ x, ENNReal.ofReal x ∂μ
/-- Definitional expansion of `RestartsUseful`. -/
lemma restartsUseful_def (μ : Measure ℝ) : RestartsUseful μ =
    (∃ t > 0, 0 < cdf μ t ∧ restartedExpectedRuntime μ t < ∫⁻ x, ENNReal.ofReal x ∂μ) := by
  rw [RestartsUseful]
/-- Characterization of `RestartsUseful`. -/
@[simp, grind =] lemma restartsUseful_iff (μ : Measure ℝ) : RestartsUseful μ ↔
    ∃ t > 0, 0 < cdf μ t ∧ restartedExpectedRuntime μ t < ∫⁻ x, ENNReal.ofReal x ∂μ := by
  rw [restartsUseful_def]
/-- A probability measure carried by $(0, \infty)$ with finite mean has strictly positive mean. -/
lemma integral_id_pos_of_measure_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hint : Integrable id μ) : 0 < ∫ x, x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_pos_of_measure_Iic_zero h0).mono fun _ h ↦ h.le) hint,
    show Function.support (fun x : ℝ ↦ x) = ({0} : Set ℝ)ᶜ from by ext x; simp,
    prob_compl_eq_one_sub (measurableSet_singleton 0),
    measure_mono_null (Set.singleton_subset_iff.mpr le_rfl) h0]; simp
/-- Real-valued characterization of `RestartsUseful` under finite mean. -/
theorem restartsUseful_iff_real {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iic 0) = 0)
    (hint : Integrable id μ) :
    RestartsUseful μ ↔ ∃ t > 0, 0 < cdf μ t ∧ (∫ x, min x t ∂μ) / cdf μ t < ∫ x, x ∂μ := by
  have hE_enn : ∫⁻ x, ENNReal.ofReal x ∂μ = ENNReal.ofReal (∫ x, x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      ((ae_pos_of_measure_Iic_zero h0).mono fun _ h ↦ h.le)).symm
  rw [restartsUseful_iff]
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ and_congr_right fun hcdf ↦ ?_
  have hmin_enn : ∫⁻ x, ENNReal.ofReal (min x t) ∂μ = ENNReal.ofReal (∫ x, min x t ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_min_const_of_measure_Iio_eq_zero
      (measure_mono_null Set.Iio_subset_Iic_self h0) t)
      ((ae_pos_of_measure_Iic_zero h0).mono fun _ hx ↦ le_min hx.le ht.le)).symm
  rw [restartedExpectedRuntime_apply, hmin_enn, hE_enn, ← ENNReal.ofReal_div_of_pos hcdf,
    ENNReal.ofReal_lt_ofReal_iff (integral_id_pos_of_measure_Iic_zero h0 hint)]
/-- `rmst`-based characterization of `RestartsUseful` under finite mean. -/
theorem restartsUseful_iff_rmst {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iic 0) = 0)
    (hint : Integrable id μ) :
    RestartsUseful μ ↔ ∃ t > 0, 0 < cdf μ t ∧ rmst μ t / cdf μ t < ∫ x, x ∂μ := by
  rw [restartsUseful_iff_real h0 hint]
  exact exists_congr fun t ↦ and_congr_right fun ht ↦ and_congr_right fun _ ↦ by
    rw [rmst_eq_integral_min (measure_mono_null Set.Iio_subset_Iic_self h0) ht.le]
/-- Infinite-mean probability laws unconditionally satisfy `RestartsUseful`. -/
theorem restartsUseful_of_lintegral_eq_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (htop : ∫⁻ x, ENNReal.ofReal x ∂μ = ⊤) : RestartsUseful μ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hcdf_pos : 0 < cdf μ (max T 1) := lt_trans (by norm_num) (hT _ (le_max_left T 1))
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), hcdf_pos, ?_⟩
  have hnum_le : (∫⁻ x, ENNReal.ofReal (min x (max T 1)) ∂μ) ≤ ENNReal.ofReal (max T 1) :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
      (by simp [measure_univ])
  rw [restartedExpectedRuntime_apply, htop]
  exact ENNReal.div_lt_top (lt_of_le_of_lt hnum_le ENNReal.ofReal_lt_top).ne
    (ENNReal.ofReal_pos.mpr hcdf_pos).ne'

/-- Quantile restart score $R(p, \mu)$ of $\mu$ at quantile $p$. -/
def restartScore (p : ℝ) (μ : Measure ℝ) : ℝ :=
  ((1 - p) * μ.quantile p + ∫ u in Set.Ioo 0 p, μ.quantile u) / (∫ x, x ∂μ)
/-- Definitional expansion of `restartScore`. -/
lemma restartScore_def (p : ℝ) : restartScore p =
    fun μ ↦ ((1 - p) * μ.quantile p + ∫ u in Set.Ioo 0 p, μ.quantile u) / (∫ x, x ∂μ) := by
  ext μ; rw [restartScore]
/-- Pointwise evaluation of `restartScore`. -/
@[simp] lemma restartScore_apply (p : ℝ) (μ : Measure ℝ) : restartScore p μ =
    ((1 - p) * μ.quantile p + ∫ u in Set.Ioo 0 p, μ.quantile u) / (∫ x, x ∂μ) := by
  rw [restartScore_def]
/-- Truncated expectation in terms of quantiles. -/
theorem integral_min_quantile_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hint : Integrable id μ) :
    ∫ x, min x (μ.quantile p) ∂μ = (1 - p) * μ.quantile p + ∫ u in Set.Ioo 0 p, μ.quantile u := by
  have hmeas : Measurable μ.quantile := Measure.measurable_quantile μ
  have hmap (q : ℝ) : ∫ x, min x q ∂μ = ∫ u in Set.Ioo (0 : ℝ) 1, min (μ.quantile u) q := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
    exact integral_map hmeas.aemeasurable
      (continuous_id.min continuous_const).aestronglyMeasurable
  have hmin_int : IntegrableOn (fun u ↦ min (μ.quantile u) (μ.quantile p)) (Set.Ioo (0 : ℝ) 1) :=
    (((Measure.integrableOn_quantile_iff μ).mpr hint).norm.add
      (integrableOn_const (C := |μ.quantile p|) (by simp))).mono'
      ((hmeas.min measurable_const).aestronglyMeasurable) (ae_of_all _ fun u ↦ by
        rw [Pi.add_apply, Real.norm_eq_abs]
        rcases le_total (μ.quantile u) (μ.quantile p) with h | h
        · rw [min_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)
        · rw [min_eq_right h]; exact le_add_of_nonneg_left (norm_nonneg _))
  rw [hmap, ← Set.Ioo_union_Ico_eq_Ioo hp.1 hp.2.le,
    setIntegral_union ((Set.disjoint_left (s := Set.Ioo 0 p) (t := Set.Ico p 1)).mpr
      fun _ h1 h2 ↦ h1.2.not_ge h2.1) measurableSet_Ico
      (hmin_int.mono_set (Set.Ioo_subset_Ioo_right hp.2.le))
      (hmin_int.mono_set (Set.Ico_subset_Ioo_left hp.1)),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
      min_eq_left (Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans hp.2⟩ hp hu.2.le)),
    setIntegral_congr_fun measurableSet_Ico (fun u hu ↦
      min_eq_right (Measure.monotoneOn_quantile μ hp ⟨hp.1.trans_le hu.1, hu.2⟩ hu.1)),
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), add_comm]
/-- Quantile criterion (`theo:sufficient`): under finite mean and continuous CDF on $(0, \infty)$,
restarts are useful iff $\exists p \in (0, 1),\, R(p, \mu) < p$. -/
theorem restartsUseful_iff_exists_restartScore_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (hint : Integrable id μ) :
    RestartsUseful μ ↔ ∃ p ∈ Set.Ioo (0 : ℝ) 1, restartScore p μ < p := by
  have h0' : μ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h0
  have hE : 0 < ∫ x, x ∂μ := integral_id_pos_of_measure_Iic_zero h0 hint
  rw [restartsUseful_iff_real h0 hint]; constructor
  · rintro ⟨t, _, hcdf, hlt⟩
    have hp1 : cdf μ t < 1 := lt_of_le_of_ne (cdf_le_one μ t) fun heq ↦ by
      have hae : ∀ᵐ x ∂μ, min x t = x := ae_iff.mpr <| measure_mono_null
        (fun x hx ↦ Set.mem_Ioi.mpr (by simpa using hx)) <| by
          rw [← measureReal_eq_zero_iff (h := measure_ne_top μ _),
            Measure.measureReal_Ioi_eq_one_sub_cdf, heq, sub_self]
      rw [integral_congr_ae hae, heq, div_one] at hlt; exact hlt.false
    refine ⟨cdf μ t, ⟨hcdf, hp1⟩, ?_⟩
    have hmin_le : ∫ x, min x (μ.quantile (cdf μ t)) ∂μ ≤ ∫ x, min x t ∂μ :=
      integral_mono (integrable_min_const_of_measure_Iio_eq_zero h0' _)
        (integrable_min_const_of_measure_Iio_eq_zero h0' _) fun x ↦
          min_le_min_left x ((Measure.quantile_le_iff μ hcdf hp1).mpr le_rfl)
    rw [restartScore_apply, ← integral_min_quantile_eq ⟨hcdf, hp1⟩ hint, div_lt_iff₀ hE, mul_comm]
    exact hmin_le.trans_lt ((div_lt_iff₀ hcdf).mp hlt)
  · rintro ⟨p, hp, hscore⟩
    have hcdf0 : cdf μ 0 = 0 := by simp [cdf_eq_real, measureReal_def, h0]
    have hcdf_q : cdf μ (μ.quantile p) = p := Measure.cdf_quantile μ hcont hp.1 hp.2
    refine ⟨μ.quantile p, (Measure.lt_quantile_iff μ hp.1 hp.2).mpr (hcdf0.symm ▸ hp.1),
      hcdf_q.symm ▸ hp.1, ?_⟩
    rw [hcdf_q, div_lt_iff₀ hp.1, integral_min_quantile_eq hp hint]
    rw [restartScore_apply, div_lt_iff₀ hE] at hscore; linarith

/-- The continuous image of an interval (`OrdConnected` set) in $\mathbb{R}$ is an interval. -/
theorem ordConnected_image_of_continuousOn {I : Set ℝ} {φ : ℝ → ℝ} (hI : I.OrdConnected)
    (hφc : ContinuousOn φ I) : (φ '' I).OrdConnected :=
  (hI.isPreconnected.image φ hφc).ordConnected
/-- On `φ '' I`, `Function.invFunOn φ I` is strictly increasing when `φ` is strictly monotone. -/
theorem strictMonoOn_invFunOn_of_strictMonoOn {I : Set ℝ} {φ : ℝ → ℝ} (hφm : StrictMonoOn φ I) :
    StrictMonoOn (Function.invFunOn φ I) (φ '' I) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
  rw [hφm.injOn.leftInvOn_invFunOn hx₁, hφm.injOn.leftInvOn_invFunOn hx₂]
  by_contra hle; push Not at hle; exact hlt.not_ge (hφm.monotoneOn hx₂ hx₁ hle)
/-- On `φ '' I`, `Function.invFunOn φ I` is continuous when `I` is an interval and `φ` is
strictly increasing. -/
theorem continuousOn_invFunOn_of_strictMonoOn {I : Set ℝ} {φ : ℝ → ℝ} (hI : I.OrdConnected)
    (hφm : StrictMonoOn φ I) : ContinuousOn (Function.invFunOn φ I) (φ '' I) := by
  rintro _ ⟨x₀, hx₀, rfl⟩
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  have hlo : ∃ δ₁ > 0, ∀ x ∈ I, φ x₀ - δ₁ < φ x → x₀ - ε < x := by
    by_cases hex : ∃ u ∈ I, u < x₀
    · obtain ⟨u, huI, hux⟩ := hex
      have hx₁ : max u (x₀ - ε / 2) ∈ I :=
        hI.out huI hx₀ ⟨le_max_left _ _, max_le hux.le (by linarith)⟩
      refine ⟨φ x₀ - φ (max u (x₀ - ε / 2)),
        sub_pos.mpr (hφm hx₁ hx₀ (max_lt hux (by linarith))), fun x hxI hlt ↦ ?_⟩
      linarith [le_max_right u (x₀ - ε / 2),
        lt_of_not_ge fun hle ↦ hlt.not_ge (by linarith [hφm.monotoneOn hxI hx₁ hle])]
    · push Not at hex; exact ⟨1, one_pos, fun x hxI _ ↦ by linarith [hex x hxI]⟩
  have hhi : ∃ δ₂ > 0, ∀ x ∈ I, φ x < φ x₀ + δ₂ → x < x₀ + ε := by
    by_cases hex : ∃ v ∈ I, x₀ < v
    · obtain ⟨v, hvI, hxv⟩ := hex
      have hx₂ : min v (x₀ + ε / 2) ∈ I :=
        hI.out hx₀ hvI ⟨le_min hxv.le (by linarith), min_le_left _ _⟩
      refine ⟨φ (min v (x₀ + ε / 2)) - φ x₀,
        sub_pos.mpr (hφm hx₀ hx₂ (lt_min hxv (by linarith))), fun x hxI hlt ↦ ?_⟩
      linarith [min_le_right v (x₀ + ε / 2),
        lt_of_not_ge fun hle ↦ hlt.not_ge (by linarith [hφm.monotoneOn hx₂ hxI hle])]
    · push Not at hex; exact ⟨1, one_pos, fun x hxI _ ↦ by linarith [hex x hxI]⟩
  obtain ⟨δ₁, hδ₁, hlo'⟩ := hlo; obtain ⟨δ₂, hδ₂, hhi'⟩ := hhi
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro _ ⟨x, hxI, rfl⟩ hy_dist
  rw [Real.dist_eq] at hy_dist ⊢
  rw [hφm.injOn.leftInvOn_invFunOn hxI, hφm.injOn.leftInvOn_invFunOn hx₀]
  have hmin := abs_lt.mp hy_dist
  exact abs_lt.mpr ⟨by linarith [hlo' x hxI (by linarith [min_le_left δ₁ δ₂])],
    by linarith [hhi' x hxI (by linarith [min_le_right δ₁ δ₂])]⟩
/-- Within-interval derivative of an inverse function on an interval (`thm:IfThm` endpoint form).
-/
theorem hasDerivWithinAt_invOn_of_strictMonoOn {I : Set ℝ} {φ ψ : ℝ → ℝ} {a d : ℝ}
    (hI : I.OrdConnected) (hφm : StrictMonoOn φ I) (hinv : Set.LeftInvOn ψ φ I)
    (ha : a ∈ I) (hφd : HasDerivWithinAt φ d I a) (hd : d ≠ 0) :
    HasDerivWithinAt ψ d⁻¹ (φ '' I) (φ a) := by
  have hψc : ContinuousOn ψ (φ '' I) := (continuousOn_invFunOn_of_strictMonoOn hI hφm).congr
    (by rintro _ ⟨x, hx, rfl⟩; rw [hinv hx, hφm.injOn.leftInvOn_invFunOn hx])
  have hslope_φ : Tendsto (fun x ↦ (x - a) / (φ x - φ a)) (𝓝[I \ {a}] a) (𝓝 d⁻¹) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hφd).inv₀ hd).congr'
      (eventually_nhdsWithin_of_forall fun x _ ↦ by simp only [slope_def_field, inv_div])
  have hψ_tend : Tendsto ψ (𝓝[φ '' I \ {φ a}] (φ a)) (𝓝[I \ {a}] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (hψc (φ a) ⟨a, ha, rfl⟩).mono_left
        (nhdsWithin_mono (φ a) (Set.sdiff_subset (s := φ '' I) (t := {φ a})))
      rwa [hinv ha] at hc
    · filter_upwards [self_mem_nhdsWithin] with y ⟨⟨x, hxI, hxy⟩, hne⟩
      rw [← hxy, hinv hxI]; exact ⟨hxI, fun h ↦ hne (hxy ▸ congrArg φ h)⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]; refine (hslope_φ.comp hψ_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y ⟨⟨x, hxI, hxy⟩, _⟩
  simp only [Function.comp_apply, slope_def_field, ← hxy, hinv hxI, hinv ha, div_eq_mul_inv]
/-- Interior inverse function theorem on an interval (`thm:IfThm`). -/
theorem hasDerivAt_invOn_of_strictMonoOn {I : Set ℝ} {φ ψ : ℝ → ℝ} {a d : ℝ}
    (hI : I.OrdConnected) (hφc : ContinuousOn φ I) (hφm : StrictMonoOn φ I)
    (hinv : Set.LeftInvOn ψ φ I) (ha : a ∈ interior I) (hφd : HasDerivAt φ d a) (hd : d ≠ 0) :
    HasDerivAt ψ d⁻¹ (φ a) := by
  obtain ⟨u, v, ha', huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ha)
  have hIcc : Icc ((u + a) / 2) ((a + v) / 2) ⊆ I :=
    fun x hx ↦ huv ⟨by linarith [ha'.1, hx.1], by linarith [ha'.2, hx.2]⟩
  have hnhds : φ '' I ∈ 𝓝 (φ a) := mem_of_superset
    (Ioo_mem_nhds (hφm (hIcc ⟨le_rfl, by linarith [ha'.1, ha'.2]⟩) (interior_subset ha)
      (by linarith [ha'.1])) (hφm (interior_subset ha)
      (hIcc ⟨by linarith [ha'.1, ha'.2], le_rfl⟩) (by linarith [ha'.2]))) fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (by linarith [ha'.1, ha'.2])
        (hφc.mono hIcc) hy
      exact ⟨x, hIcc (Ioo_subset_Icc_self hx), rfl⟩
  exact (hasDerivWithinAt_invOn_of_strictMonoOn hI hφm hinv (interior_subset ha)
    hφd.hasDerivWithinAt hd).hasDerivAt hnhds

private lemma eq_withDensity_indicator {μ : Measure ℝ} {f : ℝ → ℝ}
    (h0 : μ (Set.Iic 0) = 0) (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) :
    μ = volume.withDensity fun t ↦ ENNReal.ofReal ((Set.Ioi 0).indicator f t) := by
  ext s hs
  rw [withDensity_apply _ hs, ← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))),
    measure_mono_null (fun t (ht : t ∈ s \ Set.Ioi 0) ↦ not_lt.mp ht.2) h0, add_zero,
    ← lintegral_inter_add_sdiff _ _ (measurableSet_Ioi (a := (0 : ℝ))),
    setLIntegral_eq_zero (hs.diff measurableSet_Ioi) (fun t ht ↦ by simp [ht.2]), add_zero, hμ,
    withDensity_apply _ (hs.inter measurableSet_Ioi)]
  exact (setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht ↦ by simp [ht.2]).symm
private lemma measurable_indicator_Ioi_of_continuousOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) : Measurable ((Set.Ioi 0).indicator f) :=
  (show (Set.Ioi 0).indicator f = (Set.Ioi 0).piecewise f (fun _ ↦ 0) from by
    ext t; simp [Set.piecewise, Set.indicator]).symm ▸
    ContinuousOn.measurable_piecewise hf_cont continuousOn_const measurableSet_Ioi
private lemma nonneg_indicator_Ioi {f : ℝ → ℝ} (hf_nn : ∀ t > 0, 0 ≤ f t) (t : ℝ) :
    0 ≤ (Set.Ioi 0).indicator f t := by by_cases ht : 0 < t <;> simp [ht, hf_nn]
/-- If $X$ has finite mean and density $f$ continuous on $(0, \infty)$ such that
$\lim_{t \to \infty} t^2 f(t) = L$, then $L = 0$. -/
theorem tendsto_sq_mul_density_eq_zero_of_integrable {μ : Measure ℝ} {f : ℝ → ℝ} {L : ℝ}
    (h0 : μ (Set.Iic 0) = 0) (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hint : Integrable id μ) (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hlim : Tendsto (fun t ↦ t ^ 2 * f t) atTop (𝓝 L)) :
    L = 0 := by
  let f₀ := (Set.Ioi 0).indicator f
  have hint_prod : Integrable (fun t : ℝ ↦ t * f₀ t) volume := by
    rw [eq_withDensity_indicator h0 hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_indicator_Ioi_of_continuousOn hf_cont).aemeasurable
      (ae_of_all _ (nonneg_indicator_Ioi hf_nn))] at hint
    exact hint.congr (ae_of_all _ fun t ↦ by simp [f₀, smul_eq_mul, mul_comm])
  have hL_nn : 0 ≤ L := ge_of_tendsto hlim <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
    mul_nonneg (sq_nonneg t) (hf_nn t ht)
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
  let T : ℝ := max T₀ 1; have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right T₀ 1)
  let Ival : ℝ := ∫ t in Set.Ioi T, t * f₀ t
  obtain ⟨b, hbT, hblog⟩ : ∃ b : ℝ, T < b ∧ Ival < (L / 2) * (Real.log b - Real.log T) := by
    obtain ⟨B, hB⟩ := eventually_atTop.mp (((tendsto_const_mul_atTop_of_pos (half_pos hL_pos)).mpr
      (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds)).eventually_gt_atTop Ival)
    exact ⟨max B (T + 1), by linarith [le_max_right B (T + 1)], hB _ (le_max_left B (T + 1))⟩
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ (L / 2) * t⁻¹) volume T b :=
    (intervalIntegrable_inv_iff.mpr (Or.inr fun h0' ↦ by
      rw [Set.uIcc_of_le hbT.le] at h0'; linarith [hT_pos, h0'.1])).const_mul (L / 2)
  have hmono_int : (L / 2) * (Real.log b - Real.log T) ≤ Ival := by
    rw [show (L / 2) * (Real.log b - Real.log T) = ∫ t in T..b, (L / 2) * t⁻¹ from by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hT_pos (hT_pos.trans hbT),
          Real.log_div (hT_pos.trans hbT).ne' hT_pos.ne'], intervalIntegral.integral_of_le hbT.le]
    refine (setIntegral_mono_on hinv_int.1 hint_prod.integrableOn measurableSet_Ioc
      fun t ht ↦ ?_).trans (setIntegral_mono_set hint_prod.integrableOn (ae_of_all _ fun t ↦ by
        by_cases ht : 0 < t
        · exact mul_nonneg ht.le (nonneg_indicator_Ioi hf_nn t)
        · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp ht)
            (le_of_eq (Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht) f)))
      (Eventually.of_forall fun _ ht ↦ ht.1))
    have ht_pos : 0 < t := hT_pos.trans ht.1
    rw [show f₀ t = f t from Set.indicator_of_mem ht_pos _, ← div_eq_mul_inv, div_le_iff₀ ht_pos]
    nlinarith [hT₀ t ((le_max_left T₀ 1).trans ht.1.le), show t * f t * t = t ^ 2 * f t by ring]
  linarith
private lemma tendsto_setIntegral_Ioi_zero {μ : Measure ℝ} (hint : Integrable id μ) :
    Tendsto (fun M : ℝ ↦ ∫ x in Set.Ioi M, x ∂μ) atTop (𝓝 0) := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖x‖)
    (Eventually.of_forall fun M ↦ hint.1.indicator measurableSet_Ioi)
    (Eventually.of_forall fun M ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Set.Ioi M <;> simp [hx]) hint.norm
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <|
      (eventually_gt_atTop x).mono fun M hM ↦ (Set.indicator_of_notMem (not_lt.mpr hM.le) _).symm)
/-- Tail limit of the quantile restart score (`lem:exp_infinite_restart`): under finite mean,
$\lim_{p \to 1^-} R(p, \mu) = 1$. -/
theorem tendsto_restartScore_nhdsLT_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) (hint : Integrable id μ) :
    Tendsto (fun p ↦ restartScore p μ) (𝓝[<] 1) (𝓝 1) := by
  have hq_int : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hint
  have hint_part : Tendsto (fun p ↦ ∫ u in Set.Ioo 0 p, μ.quantile u) (𝓝[<] 1)
      (𝓝 (∫ x, x ∂μ)) := by
    rw [← Measure.setIntegral_quantile_eq_integral μ]
    refine (tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖μ.quantile u‖)
      (Eventually.of_forall fun p ↦ hq_int.1.indicator measurableSet_Ioo)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ Set.Ioo 0 p <;> simp [hu]) hq_int.norm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ tendsto_const_nhds.congr' <|
        Filter.Eventually.mono (Ioo_mem_nhdsLT hu.2) fun p hp ↦
          (Set.indicator_of_mem (s := Set.Ioo 0 p) ⟨hu.1, hp.1⟩ _).symm)).congr' ?_
    exact Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun p hp ↦ by
      dsimp only; rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right hp.2.le)]
  have htail_part : Tendsto (fun p ↦ (1 - p) * μ.quantile p) (𝓝[<] 1) (𝓝 0) := by
    have hnonneg : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 ≤ (1 - p) * μ.quantile p :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun p hp ↦ mul_nonneg
        (sub_nonneg.mpr hp.2.le) ((Measure.lt_quantile_iff μ hp.1 hp.2).mpr
          ((by simp [cdf_eq_real, measureReal_def, h0] : cdf μ 0 = 0).symm ▸ hp.1)).le
    by_cases hinf : ∀ x : ℝ, cdf μ x < 1
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_setIntegral_Ioi_zero hint).comp (EReal.tendsto_coe_nhds_top_iff.mp
          (Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one μ hinf))) hnonneg ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
      rw [show (1 - p) * μ.quantile p = ∫ _ in Set.Ioi (μ.quantile p), μ.quantile p ∂μ from by
        rw [setIntegral_const, smul_eq_mul, Measure.real, ← measureReal_def,
          Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.cdf_quantile μ hcont hp.1 hp.2]]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
        measurableSet_Ioi fun x hx ↦ (Set.mem_Ioi.mp hx).le
    · push Not at hinf; obtain ⟨c, hc⟩ := hinf
      have hclim : Tendsto (fun p : ℝ ↦ (1 - p) * c) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds)).mul_const c
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hclim hnonneg <|
        Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun p hp ↦ mul_le_mul_of_nonneg_left
          ((Measure.quantile_le_iff μ hp.1 hp.2).mpr
            (hp.2.le.trans (le_antisymm (cdf_le_one μ c) hc).symm.le)) (sub_nonneg.mpr hp.2.le)
  have hnum := htail_part.add hint_part; rw [zero_add] at hnum
  have hdiv := hnum.div_const (∫ x, x ∂μ)
  rw [div_self (integral_id_pos_of_measure_Iic_zero h0 hint).ne'] at hdiv
  exact hdiv.congr fun p ↦ (restartScore_apply p μ).symm

private lemma hasDerivAt_cdf_of_indicator {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (h0 : μ (Set.Iic 0) = 0) (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hf_nn : ∀ u > 0, 0 ≤ f u) (hf_cont : ContinuousOn f (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf μ) (f t) t := by
  simpa [ht] using TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
    (eq_withDensity_indicator h0 hμ)
    (measurable_indicator_Ioi_of_continuousOn hf_cont).aemeasurable
    (ae_of_all _ (nonneg_indicator_Ioi hf_nn)) ((hf_cont.continuousAt (Ioi_mem_nhds ht)).congr
      ((eventually_gt_nhds ht).mono fun u hu ↦ (Set.indicator_of_mem hu _).symm))
/-- For a probability law on $(0, \infty)$ with continuous density $f$, the hazard rate at $t > 0$
with $S_\mu(t) > 0$ equals $f(t) / S_\mu(t)$. -/
theorem hazardRate_eq_pdf_div_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (h0 : μ (Set.Iic 0) = 0) (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hf_nn : ∀ u > 0, 0 ≤ f u) (hf_cont : ContinuousOn f (Set.Ioi 0)) {t : ℝ} (ht : 0 < t)
    (hSt : 0 < survivalFun μ t) : hazardRate μ t = f t / survivalFun μ t :=
  hazardRate_eq_div_of_hasDerivAt (hasDerivAt_cdf_of_indicator h0 hμ hf_nn hf_cont ht) hSt
/-- Characterization of long-tailedness via vanishing hazard rate (`lem:appendixlemma`). -/
theorem isLongTailed_iff_tendsto_hazardRate_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (h0 : μ (Set.Iic 0) = 0)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hL : ∃ L, Tendsto (hazardRate μ) atTop (𝓝 L)) :
    IsLongTailed (cdf μ) ↔ Tendsto (hazardRate μ) atTop (𝓝 0) := by
  have hS_all (t : ℝ) : 0 < survivalFun μ t := (le_or_gt t 0).elim
    (fun ht ↦ (survivalFun_eq_one_of_measure_Iic_eq_zero h0 ▸ zero_lt_one).trans_le
      (antitone_survivalFun μ ht)) (hS t)
  have hac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (cdf μ) a b :=
    TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
      (eq_withDensity_indicator h0 hμ)
      (measurable_indicator_Ioi_of_continuousOn hf_cont).aemeasurable
      (ae_of_all _ (nonneg_indicator_Ioi hf_nn))
  have hratio : ∀ x > 0, ∀ y > 0, (1 - cdf μ (x + y)) / (1 - cdf μ x) =
      Real.exp (-∫ t in x..(x + y), hazardRate μ t) := fun x hx y hy ↦ by
    have hderiv : ∀ᵐ t, t ∈ Set.uIoc x (x + y) →
        HasDerivAt (cdf μ) (survivalFun μ t * hazardRate μ t) t := ae_of_all _ fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith : x ≤ x + y)] at ht
      have ht_pos : 0 < t := hx.trans ht.1
      rw [hazardRate_eq_pdf_div_survivalFun h0 hμ hf_nn hf_cont ht_pos (hS_all t),
        mul_div_cancel₀ _ (hS_all t).ne']
      exact hasDerivAt_cdf_of_indicator h0 hμ hf_nn hf_cont ht_pos
    have hrec := survivalFun_eq_mul_exp_neg_integral (hac x (x + y)) (fun t _ ↦ hS_all t) hderiv
    rw [intervalIntegral.integral_congr fun t _ ↦ mul_div_cancel_left₀ _ (hS_all t).ne'] at hrec
    rw [← survivalFun_def, ← survivalFun_def, hrec, mul_div_cancel_left₀ _ (hS_all x).ne']
  obtain ⟨L, hL⟩ := hL
  have hint_limit : ∀ y > (0 : ℝ),
      Tendsto (fun x ↦ ∫ t in x..(x + y), hazardRate μ t) atTop (𝓝 (y * L)) := fun y hy ↦ by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hL (ε / (2 * y)) (by positivity))
    filter_upwards [eventually_ge_atTop (max T 1)] with x hx
    have hII := intervalIntegrable_hazardRate (hac x (x + y)) fun t _ ↦ hS_all t
    have hbd (t : ℝ) (ht : t ∈ Set.Icc x (x + y)) : |hazardRate μ t - L| < ε / (2 * y) :=
      Real.dist_eq (hazardRate μ t) L ▸ hT t ((le_max_left T 1).trans (hx.trans ht.1))
    have hlo := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (c := L - ε / (2 * y))) hII fun t ht ↦ by
        linarith [(abs_lt.mp (hbd t ht)).1]
    have hhi := intervalIntegral.integral_mono_on (by linarith) hII
      (intervalIntegrable_const (c := L + ε / (2 * y))) fun t ht ↦ by
        linarith [(abs_lt.mp (hbd t ht)).2]
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hlo hhi
    have hyε : y * (ε / (2 * y)) = ε / 2 := by field_simp [hy.ne']
    rw [Real.dist_eq, abs_lt]; constructor <;>
      [linarith [show y * (L - ε / (2 * y)) = y * L - ε / 2 by rw [mul_sub, hyε]];
       linarith [show y * (L + ε / (2 * y)) = y * L + ε / 2 by rw [mul_add, hyε]]]
  have hlim_ratio : ∀ y > (0 : ℝ),
      Tendsto (fun x ↦ (1 - cdf μ (x + y)) / (1 - cdf μ x)) atTop (𝓝 (Real.exp (-(y * L)))) :=
    fun y hy ↦ ((Real.continuous_exp.tendsto _).comp (hint_limit y hy).neg).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (hratio x hx y hy).symm)
  constructor
  · intro hlong
    have heq : Real.exp (-(1 * L)) = 1 := tendsto_nhds_unique (hlim_ratio 1 one_pos)
      ((isLongTailed_iff_pos_add.mp hlong).2.2 1 one_pos)
    rw [one_mul, Real.exp_eq_one_iff, neg_eq_zero] at heq; rwa [heq] at hL
  · intro h0_lim; have hL0 : L = 0 := tendsto_nhds_unique hL h0_lim
    refine isLongTailed_iff_pos_add.mpr ⟨isCdf_cdf μ, hasInfiniteRightEndpoint_iff.mpr
      (fun x ↦ by rw [← sub_pos, ← survivalFun_def]; exact hS_all x),
      fun y hy ↦ by simpa [hL0] using hlim_ratio y hy⟩
/-- Sharp hazard-rate form of the main long-tail restart theorem (`theo:long_tail_restarts`). -/
theorem restartsUseful_of_isLongTailed_of_tendsto_hazardRate {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (h0 : μ (Set.Iic 0) = 0)
    (hlong : IsLongTailed (cdf μ))
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hcase : ∫⁻ x, ENNReal.ofReal x ∂μ = ⊤ ∨ ∃ L_r, Tendsto (hazardRate μ) atTop (𝓝 L_r)) :
    RestartsUseful μ := by
  by_cases htop : ∫⁻ x, ENNReal.ofReal x ∂μ = ⊤
  · exact restartsUseful_of_lintegral_eq_top htop
  · have hint : Integrable id μ := (lintegral_ofReal_ne_top_iff_integrable
      aestronglyMeasurable_id ((ae_pos_of_measure_Iic_zero h0).mono fun _ h ↦ h.le)).mp htop
    have hS (t : ℝ) : 0 < survivalFun μ t := by
      rw [survivalFun_def]; exact (isLongTailed_iff_pos_add.mp hlong).2.1.one_sub_pos t
    have hr0 : Tendsto (hazardRate μ) atTop (𝓝 0) := (isLongTailed_iff_tendsto_hazardRate_zero
      h0 hμ hf_nn hf_cont (fun t _ ↦ hS t) (hcase.resolve_left htop)).mp hlong
    have : NullSingletonClass μ := by rw [eq_withDensity_indicator h0 hμ]; infer_instance
    have hS_cont : Continuous (survivalFun μ) := continuous_survivalFun_of_noAtoms μ
    let E : ℝ := ∫ x, x ∂μ; let h : ℝ → ℝ := fun t ↦ rmst μ t - cdf μ t * E
    have h_deriv : ∀ t > 0, HasDerivAt h (survivalFun μ t * (1 - E * hazardRate μ t)) t := by
      intro t ht
      have hrmst_deriv : HasDerivAt (rmst μ) (survivalFun μ t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 t)
          hS_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hS_cont.continuousAt).congr_of_eventuallyEq <| (eventually_gt_nhds ht).mono
            fun s hs ↦ by rw [rmst_def, ← intervalIntegral.integral_of_le hs.le]
      refine (hrmst_deriv.sub
        ((hasDerivAt_cdf_of_indicator h0 hμ hf_nn hf_cont ht).mul_const E)).congr_deriv ?_
      rw [hazardRate_eq_pdf_div_survivalFun h0 hμ hf_nn hf_cont ht (hS t), mul_sub, mul_one,
        mul_left_comm, mul_div_cancel₀ _ (hS t).ne']; ring
    have hfactor : Tendsto (fun t ↦ 1 - E * hazardRate μ t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr0.const_mul E)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hfactor.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let T : ℝ := max (max T₀ T₁) 1
    have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
    have hT_cdf : 0 < cdf μ T :=
      lt_trans (by norm_num) (hT₁ T ((le_max_right T₀ T₁).trans (le_max_left _ _)))
    have h_strictMono : StrictMonoOn h (Set.Ici T) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici T)
        (fun t ht ↦ (h_deriv t (hT_pos.trans_le ht)).continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht; rw [(h_deriv t (hT_pos.trans ht)).deriv]
      exact mul_pos (hS t) (hT₀ t ((le_max_left T₀ T₁).trans ((le_max_left _ _).trans ht.le)))
    have h_lim : Tendsto h atTop (𝓝 0) := by simpa [h, E] using (tendsto_rmst_atTop
      (measure_mono_null Set.Iio_subset_Iic_self h0) hint).sub ((tendsto_cdf_atTop μ).mul_const E)
    have hT_neg : h T < 0 := (h_strictMono (by simp : T ∈ Set.Ici T)
      (by simp : T + 1 ∈ Set.Ici T) (lt_add_one T)).trans_le (ge_of_tendsto h_lim <|
        (eventually_ge_atTop (T + 1)).mono fun t ht ↦ h_strictMono.monotoneOn
          (by simp : T + 1 ∈ Set.Ici T) (by simp; linarith) ht)
    rw [restartsUseful_iff_rmst h0 hint]
    exact ⟨T, hT_pos, hT_cdf,
      (div_lt_iff₀ hT_cdf).mpr (by rw [mul_comm]; exact sub_neg.mp hT_neg)⟩
/-- Main restart usefulness theorem for long-tailed runtime laws (`theo:long_tail_restarts`). -/
theorem restartsUseful_of_isLongTailed {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (h0 : μ (Set.Iic 0) = 0) (hlong : IsLongTailed (cdf μ))
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hcase : ∫⁻ x, ENNReal.ofReal x ∂μ = ⊤ ∨
      ((∃ L_r, Tendsto (hazardRate μ) atTop (𝓝 L_r)) ∧
        (∃ L_f, Tendsto (fun t ↦ t ^ 2 * f t) atTop (𝓝 L_f)))) : RestartsUseful μ :=
  restartsUseful_of_isLongTailed_of_tendsto_hazardRate h0 hlong hμ hf_nn hf_cont
    (hcase.elim Or.inl fun h ↦ Or.inr h.1)
/-- Corollary of `theo:long_tail_restarts` under `WeakConjecture`. -/
theorem restartsUseful_of_weakConjecture {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (h0 : μ (Set.Iic 0) = 0) (hw : WeakConjecture μ)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf_nn : ∀ t > 0, 0 ≤ f t) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hcase : ∫⁻ x, ENNReal.ofReal x ∂μ = ⊤ ∨
      ((∃ L_r, Tendsto (hazardRate μ) atTop (𝓝 L_r)) ∧
        (∃ L_f, Tendsto (fun t ↦ t ^ 2 * f t) atTop (𝓝 L_f)))) : RestartsUseful μ :=
  restartsUseful_of_isLongTailed h0 ((weakConjecture_iff μ).mp hw) hμ hf_nn hf_cont hcase

private lemma logNormalMeasure_withDensity_eq :
    TauCeti.Probability.logNormalMeasure 0 1 =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal 0 1 t) := by
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity 0 one_ne_zero,
    funext (TauCeti.Probability.logNormalPDF_eq_ofReal 0 1)]
private lemma continuousOn_logNormalPDFReal :
    ContinuousOn (TauCeti.Probability.logNormalPDFReal 0 1) (Set.Ioi 0) :=
  ContinuousOn.congr (f := fun t ↦ (t * Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
    Real.exp (-(Real.log t - 0) ^ 2 / (2 * (1 : ℝ≥0)))) (fun t ht ↦
      ContinuousAt.continuousWithinAt (by
        have ht_pos : 0 < t := ht; fun_prop (disch := positivity)))
    (fun t ht ↦ TauCeti.Probability.logNormalPDFReal_of_pos ht 0 1)
/-- Tail density limit $t^2 f(t) \to 0$ as $t \to \infty$ for the standard lognormal law. -/
theorem tendsto_sq_mul_logNormalPDFReal_atTop :
    Tendsto (fun t : ℝ ↦ t ^ 2 * TauCeti.Probability.logNormalPDFReal 0 1 t) atTop (𝓝 0) := by
  have hquad : Tendsto (fun u : ℝ ↦ Real.exp (u - u ^ 2 / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    simp_rw [show ∀ u : ℝ, u - u ^ 2 / 2 = (-u) * (u / 2 - 1) from fun u ↦ by ring]
    exact tendsto_neg_atTop_atBot.atBot_mul_atTop₀
      ((tendsto_id.atTop_div_const two_pos).atTop_add tendsto_const_nhds)
  have hcomp : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (Real.log t - Real.log t ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using (hquad.comp Real.tendsto_log_atTop).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine hcomp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_); dsimp only
  rw [TauCeti.Probability.logNormalPDFReal_of_pos ht, NNReal.coe_one, mul_one, mul_one, sub_zero,
    Real.exp_sub, div_eq_mul_inv, Real.exp_log ht,
    show -Real.log t ^ 2 / 2 = -(Real.log t ^ 2 / 2) by ring, Real.exp_neg]
  field_simp [ht.ne']
/-- Vanishing tail hazard rate $r(t) \to 0$ as $t \to \infty$ for the standard lognormal law. -/
theorem tendsto_hazardRate_logNormalMeasure_atTop :
    Tendsto (hazardRate (TauCeti.Probability.logNormalMeasure 0 1)) atTop (𝓝 0) := by
  let μ := TauCeti.Probability.logNormalMeasure 0 1
  have hhr_eq : ∀ t > 0, hazardRate μ t = (t * millsRatio (Real.log t))⁻¹ := fun t ht ↦ by
    rw [hazardRate_eq_pdf_div_survivalFun (TauCeti.Probability.logNormalMeasure_Iic_zero 0 1)
      logNormalMeasure_withDensity_eq
      (fun u _ ↦ TauCeti.Probability.logNormalPDFReal_nonneg 0 1 u) continuousOn_logNormalPDFReal
      ht (survivalFun_pos_iff_cdf_lt_one.mpr
        (TauCeti.Probability.cdf_logNormalMeasure_lt_one 0 one_ne_zero t)),
      TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal ht,
      show survivalFun μ t = gaussianQ (Real.log t) from by
        rw [survivalFun_def, gaussianQ_eq_one_sub_cdf,
          TauCeti.Probability.cdf_logNormalMeasure_eq 0 one_ne_zero t,
          ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt,
          TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (Real.log t)],
      gaussianQ_eq_millsRatio_mul_gaussianPDFReal (Real.log t)]
    field_simp [(gaussianPDFReal_pos 0 1 (Real.log t) one_ne_zero).ne']
  have hbound_lim : Tendsto (fun t : ℝ ↦ 2 / Real.sqrt t + t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).add tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun t ↦ hazardRate_nonneg μ t) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := zero_lt_one.trans ht1; have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlog_le : Real.log t ≤ 2 * Real.sqrt t := by
    have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [← Real.sq_sqrt ht_pos.le, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hsqrt_t]
  have hmills_gt : (Real.log t + 1)⁻¹ < millsRatio (Real.log t) := by
    have hrad_lt : Real.sqrt (Real.log t ^ 2 + 4) < Real.log t + 2 :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    have hle : (Real.log t + 1)⁻¹ ≤ 2 / (Real.sqrt (Real.log t ^ 2 + 4) + Real.log t) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hle.trans_lt (two_div_sqrt_add_lt_millsRatio (Real.log t))
  have hinv_m : (millsRatio (Real.log t))⁻¹ ≤ 2 * Real.sqrt t + 1 :=
    ((inv_anti₀ (by positivity) hmills_gt.le).trans_eq (inv_inv _)).trans (by linarith)
  rw [hhr_eq t ht_pos, mul_inv, mul_comm t⁻¹]
  refine (mul_le_mul_of_nonneg_right hinv_m (by positivity)).trans_eq ?_
  rw [add_mul, one_mul, mul_assoc, ← div_eq_mul_inv,
    (div_eq_iff ht_pos.ne').mpr ((eq_inv_mul_iff_mul_eq₀ hsqrt_t.ne').mpr
      (Real.mul_self_sqrt ht_pos.le)), ← div_eq_mul_inv]
/-- Instantiation of `theo:long_tail_restarts` on `TauCeti.Probability.logNormalMeasure 0 1`. -/
theorem restartsUseful_logNormalMeasure_zero_one :
    RestartsUseful (TauCeti.Probability.logNormalMeasure 0 1) :=
  restartsUseful_of_isLongTailed (TauCeti.Probability.logNormalMeasure_Iic_zero 0 1)
    (logNormal_isLongTailed 0 one_ne_zero) logNormalMeasure_withDensity_eq
    (fun t _ ↦ TauCeti.Probability.logNormalPDFReal_nonneg 0 1 t) continuousOn_logNormalPDFReal
    (Or.inr ⟨⟨0, tendsto_hazardRate_logNormalMeasure_atTop⟩,
      ⟨0, tendsto_sq_mul_logNormalPDFReal_atTop⟩⟩)
/-- Non-vacuity witness: there exists a genuine positive probability law that is long-tailed,
satisfies `WeakConjecture`, and for which restarts are useful. -/
theorem exists_isLongTailed_and_restartsUseful :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧
      IsLongTailed (cdf μ) ∧ WeakConjecture μ ∧ RestartsUseful μ :=
  ⟨TauCeti.Probability.logNormalMeasure 0 1, inferInstance,
    TauCeti.Probability.logNormalMeasure_Iic_zero 0 1, logNormal_isLongTailed 0 one_ne_zero,
    weakConjecture_of_logNormal 0 one_ne_zero, restartsUseful_logNormalMeasure_zero_one⟩
end Papers.arxiv_2210_13159
