module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudarshan Adiga, Ravi Tandon, "Unsupervised
   Change Detection using DRE-CUSUM", arXiv:2201.11678 (v1), https://arxiv.org/abs/2201.11678.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11678.Defs
public import Mathlib.MeasureTheory.Function.L2Space
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Probability.Independence.InfinitePi

/-!
# Plug-In DRE-CUSUM, Multiple Change-Point Generalizations, and DRE Objectives

This module formalizes the plug-in DRE-CUSUM perturbation and pure-split characterization,
the multiple change-point expected log-likelihood ratio drift identity and symmetric-split failure
mode, and the population density-ratio estimation theory for KLIEP and LSIF.

## Main declarations

* `Papers.arxiv_2201_11678.dreCusumStat_eq_drCusumStat`,
  `Papers.arxiv_2201_11678.dreCusumEstimator_eq_drCusumEstimator`,
  `Papers.arxiv_2201_11678.abs_dreCusumStat_sub_drCusumStat_le`,
  `Papers.arxiv_2201_11678.leftSplitMeasure_eq_and_rightSplitMeasure_eq_iff`: exact oracle
  recovery, cumulative log-error perturbation bound, and pure-component characterization at
  $T_{\mathrm{split}} = T^*$.
* `Papers.arxiv_2201_11678.HasMultipleChangePoints`,
  `Papers.arxiv_2201_11678.segmentExpectedDrift`,
  `Papers.arxiv_2201_11678.integral_llr_eq_segmentExpectedDrift`,
  `Papers.arxiv_2201_11678.HasMultipleChangePoints.integral_llr_eq_segmentExpectedDrift`:
  multiple change-point model and three-measure expected log-ratio identity.
* `Papers.arxiv_2201_11678.segmentExpectedDrift_eq_zero_of_eq`,
  `Papers.arxiv_2201_11678.mcpLeftSplitMeasure`, `Papers.arxiv_2201_11678.mcpRightSplitMeasure`,
  `Papers.arxiv_2201_11678.exists_threeSegment_bernoulli_failure_and_recovery`: equal-mixture
  zero-drift failure mode and three-segment Bernoulli witness.
* `Papers.arxiv_2201_11678.kliepEstimatedMeasure`, `Papers.arxiv_2201_11678.kliepObjective`,
  `Papers.arxiv_2201_11678.isProbabilityMeasure_kliepEstimatedMeasure`,
  `Papers.arxiv_2201_11678.toReal_klDiv_kliepEstimatedMeasure`,
  `Papers.arxiv_2201_11678.kliepObjective_le_kliepObjective_rnDeriv`: KLIEP identity and
  variational optimality.
* `Papers.arxiv_2201_11678.lsifPaperObjective`, `Papers.arxiv_2201_11678.lsifTrueObjective`,
  `Papers.arxiv_2201_11678.exists_counterexample_lsifPaperObjective`,
  `Papers.arxiv_2201_11678.lsifTrueObjective_eq_sq_dist_sub`,
  `Papers.arxiv_2201_11678.lsifTrueObjective_rnDeriv_le`: literal and repaired LSIF objectives,
  Bernoulli counterexample, and $L^2(P_{\mathrm{right}})$ squared-error identity and optimality.

## Source correspondence

* Source: `arXiv:2201.11678v1` (`main.tex`).
* Section II.A (`main.tex:298-365`): DRE-CUSUM statistic, estimator, and split verification.
* Section II.B (`main.tex:369-464`): multiple change-point drift (`main.tex:405`) and failure mode
  (`main.tex:455-460`, Figures 2 and 4).
* Appendix C (`main.tex:941-991`): KLIEP (`main.tex:946-969`) and LSIF (`main.tex:971-975`).
-/

public section

namespace Papers.arxiv_2201_11678

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section PlugInDRECusum

variable {Ω α : Type*} [MeasurableSpace α]

/-- Exact recovery of `drCusumStat` by `dreCusumStat` at
$\hat{w} = (dP_{\mathrm{left}} / dP_{\mathrm{right}})$. -/
theorem dreCusumStat_eq_drCusumStat (P₁ P₂ : Measure α) (X : ℕ → Ω → α)
    (n Tstar Tsplit t : ℕ) (ω : Ω) :
    dreCusumStat (fun x ↦ ((leftSplitMeasure P₁ P₂ Tstar Tsplit).rnDeriv
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x).toReal) X t ω =
      drCusumStat P₁ P₂ X n Tstar Tsplit t ω := by
  rw [dreCusumStat_def, drCusumStat_def]
  exact Finset.sum_congr rfl fun j _ ↦ (congrFun (llr_def
    (leftSplitMeasure P₁ P₂ Tstar Tsplit) (rightSplitMeasure P₁ P₂ n Tstar Tsplit)) (X j ω)).symm

/-- Exact recovery of `drCusumEstimator` by `dreCusumEstimator` at
$\hat{w} = (dP_{\mathrm{left}} / dP_{\mathrm{right}})$. -/
theorem dreCusumEstimator_eq_drCusumEstimator (P₁ P₂ : Measure α) (X : ℕ → Ω → α)
    (n Tstar Tsplit : ℕ) (ω : Ω) :
    dreCusumEstimator (fun x ↦ ((leftSplitMeasure P₁ P₂ Tstar Tsplit).rnDeriv
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) x).toReal) X n ω =
      drCusumEstimator P₁ P₂ X n Tstar Tsplit ω := by
  rw [dreCusumEstimator_def, drCusumEstimator_def]
  congr 2 with t ω'; exact dreCusumStat_eq_drCusumStat P₁ P₂ X n Tstar Tsplit t ω'

/-- Cumulative perturbation bound between `dreCusumStat` and `drCusumStat` under uniform pointwise
log-ratio error $\varepsilon$ on $\{1, \dots, t\}$. -/
theorem abs_dreCusumStat_sub_drCusumStat_le {what : α → ℝ} {P₁ P₂ : Measure α}
    {X : ℕ → Ω → α} {n Tstar Tsplit t : ℕ} {ω : Ω} {ε : ℝ}
    (hε : ∀ j ∈ Finset.Icc 1 t, |Real.log (what (X j ω)) - llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
      (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω)| ≤ ε) :
    |dreCusumStat what X t ω - drCusumStat P₁ P₂ X n Tstar Tsplit t ω| ≤ (t : ℝ) * ε := by
  rw [dreCusumStat_def, drCusumStat_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hε).trans (by simp))

/-- Pure-component characterization for $P_1 \ne P_2$ ($1 \le T^* < n$):
`(leftSplitMeasure, rightSplitMeasure) = (P₁, P₂)` iff $T_{\mathrm{split}} = T^*$. -/
theorem leftSplitMeasure_eq_and_rightSplitMeasure_eq_iff {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hne : P₁ ≠ P₂)
    {n Tstar Tsplit : ℕ} (hpos : 1 ≤ Tstar) (hlt : Tstar < n) :
    (leftSplitMeasure P₁ P₂ Tstar Tsplit = P₁ ∧
      rightSplitMeasure P₁ P₂ n Tstar Tsplit = P₂) ↔ Tsplit = Tstar := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy Tsplit Tstar with hlt_s | rfl | hgt_s
    · rw [rightSplitMeasure_of_le P₁ P₂ n hlt_s.le] at hr
      have ha_lt : splitAlpha₁ n Tstar Tsplit < 1 := by
        rw [splitAlpha₁_def, div_lt_one (sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hlt_s hlt)))]
        linarith [Nat.cast_lt (α := ℝ).mpr hlt_s]
      have ha_pos := splitAlpha₁_pos hlt_s.le hlt
      exact absurd hr (parametricMixture_ne_right hne (by linarith) (by linarith))
    · rfl
    · rw [leftSplitMeasure_of_ge P₁ P₂ hpos hgt_s.le] at hl
      have ha_lt : splitAlpha₂ Tstar Tsplit < 1 := by
        rw [splitAlpha₂_def, div_lt_one (Nat.cast_pos.mpr (by omega))]; exact Nat.cast_lt.mpr hgt_s
      exact absurd hl (parametricMixture_ne_left hne (splitAlpha₂_pos hpos hgt_s.le).le ha_lt)
  · rw [h]; exact ⟨leftSplitMeasure_self P₁ P₂ Tstar, rightSplitMeasure_self P₁ P₂ hlt⟩

end PlugInDRECusum

section SegmentDrift

variable {α : Type*} [MeasurableSpace α]

/-- Segment expected log-ratio drift $\Delta = D_{\mathrm{KL}}(P_{\mathrm{seg}} \Vert
P_{\mathrm{right}}) - D_{\mathrm{KL}}(P_{\mathrm{seg}} \Vert P_{\mathrm{left}})$. -/
noncomputable def segmentExpectedDrift (P_seg P_left P_right : Measure α) : ℝ :=
  (klDiv P_seg P_right).toReal - (klDiv P_seg P_left).toReal

/-- Definitional formula for `segmentExpectedDrift`. -/
lemma segmentExpectedDrift_def (P_seg P_left P_right : Measure α) :
    segmentExpectedDrift P_seg P_left P_right =
      (klDiv P_seg P_right).toReal - (klDiv P_seg P_left).toReal := by rfl

private lemma llr_ae_eq_sub_llr {P_seg P_left P_right : Measure α}
    [SigmaFinite P_seg] [SigmaFinite P_left] [SigmaFinite P_right]
    (hac_left : P_seg ≪ P_left) (hac_right : P_seg ≪ P_right) :
    llr P_left P_right =ᵐ[P_seg] fun x ↦ llr P_seg P_right x - llr P_seg P_left x := by
  filter_upwards [hac_right.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := P_right) hac_left),
    Measure.rnDeriv_pos hac_left, hac_left.ae_le (Measure.rnDeriv_lt_top P_seg P_left),
    Measure.rnDeriv_pos hac_right, hac_right.ae_le (Measure.rnDeriv_lt_top P_left P_right)] with
    x hmul hpos_sl hlt_sl hpos_sr hlt_lr
  simp only [Pi.mul_apply] at hmul
  have hne_lr : P_left.rnDeriv P_right x ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul; exact hpos_sr.ne hmul
  have hlog : Real.log (P_seg.rnDeriv P_right x).toReal =
      Real.log (P_seg.rnDeriv P_left x).toReal + Real.log (P_left.rnDeriv P_right x).toReal := by
    rw [← hmul, ENNReal.toReal_mul, Real.log_mul
      (ENNReal.toReal_ne_zero.mpr ⟨hpos_sl.ne', hlt_sl.ne⟩)
      (ENNReal.toReal_ne_zero.mpr ⟨hne_lr, hlt_lr.ne⟩)]
  rw [congrFun (llr_def P_left P_right) x, congrFun (llr_def P_seg P_right) x,
    congrFun (llr_def P_seg P_left) x]; linarith

/-- Three-measure expected log-likelihood ratio identity:
$\int \log \frac{dP_{\mathrm{left}}}{dP_{\mathrm{right}}}\,dP_{\mathrm{seg}} =
D_{\mathrm{KL}}(P_{\mathrm{seg}} \Vert P_{\mathrm{right}}) -
D_{\mathrm{KL}}(P_{\mathrm{seg}} \Vert P_{\mathrm{left}})$. -/
theorem integral_llr_eq_segmentExpectedDrift {P_seg P_left P_right : Measure α}
    [IsProbabilityMeasure P_seg] [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right]
    (hkl_left : klDiv P_seg P_left ≠ ∞) (hkl_right : klDiv P_seg P_right ≠ ∞) :
    ∫ x, llr P_left P_right x ∂P_seg = segmentExpectedDrift P_seg P_left P_right := by
  obtain ⟨hac_left, hint_left⟩ := klDiv_ne_top_iff.mp hkl_left
  obtain ⟨hac_right, hint_right⟩ := klDiv_ne_top_iff.mp hkl_right
  rw [integral_congr_ae (llr_ae_eq_sub_llr hac_left hac_right), integral_sub hint_right hint_left,
    ← toReal_klDiv_of_measure_eq hac_right (by simp),
    ← toReal_klDiv_of_measure_eq hac_left (by simp), segmentExpectedDrift_def]

end SegmentDrift

section MultipleChangePoints

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Piecewise stationary mutually independent process on $[T_0, T_K)$ with strictly increasing
boundaries $T_0 < \dots < T_K$ and segment laws $P_0, \dots, P_{K - 1}$. -/
structure HasMultipleChangePoints (X : ℕ → Ω → α) {K : ℕ} (P : Fin K → Measure α)
    (T : Fin (K + 1) → ℕ) (μ : Measure Ω) : Prop where
  /-- The sample space measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The segment boundary sequence $T_0 < T_1 < \dots < T_K$ is strictly increasing. -/
  strictMono_changePoints : StrictMono T
  /-- Each observation $X_t$ in $[T_0, T_K)$ is measurable. -/
  measurable_obs : ∀ t ∈ Finset.Ico (T 0) (T (Fin.last K)), Measurable (X t)
  /-- Observations across $[T_0, T_K)$ are mutually independent under $\mu$. -/
  indep_obs : iIndepFun (fun i : Finset.Ico (T 0) (T (Fin.last K)) ↦ X i.1) μ
  /-- Observations in segment $j$ ($T_j \le t < T_{j + 1}$) have marginal law $P_j$. -/
  map_eq_segment : ∀ j : Fin K, ∀ t ∈ Finset.Ico (T j.castSucc) (T j.succ),
    Measure.map (X t) μ = P j

/-- Characterization of `HasMultipleChangePoints` as the conjunction of its fields. -/
lemma hasMultipleChangePoints_iff (X : ℕ → Ω → α) {K : ℕ} (P : Fin K → Measure α)
    (T : Fin (K + 1) → ℕ) (μ : Measure Ω) :
    HasMultipleChangePoints X P T μ ↔ IsProbabilityMeasure μ ∧ StrictMono T ∧
      (∀ t ∈ Finset.Ico (T 0) (T (Fin.last K)), Measurable (X t)) ∧
      iIndepFun (fun i : Finset.Ico (T 0) (T (Fin.last K)) ↦ X i.1) μ ∧
      (∀ j : Fin K, ∀ t ∈ Finset.Ico (T j.castSucc) (T j.succ), Measure.map (X t) μ = P j) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma measurable_segment_of_mcp {X : ℕ → Ω → α} {K : ℕ} {P : Fin K → Measure α}
    {T : Fin (K + 1) → ℕ} {μ : Measure Ω} (h : HasMultipleChangePoints X P T μ)
    {j : Fin K} {t : ℕ} (ht : t ∈ Finset.Ico (T j.castSucc) (T j.succ)) : Measurable (X t) :=
  h.measurable_obs t (Finset.mem_Ico.mpr
    ⟨(h.strictMono_changePoints.monotone (Fin.zero_le _)).trans (Finset.mem_Ico.mp ht).1,
      (Finset.mem_Ico.mp ht).2.trans_le (h.strictMono_changePoints.monotone (Fin.le_last _))⟩)

private lemma isProbabilityMeasure_segment_of_mcp {X : ℕ → Ω → α} {K : ℕ} {P : Fin K → Measure α}
    {T : Fin (K + 1) → ℕ} {μ : Measure Ω} (h : HasMultipleChangePoints X P T μ) (j : Fin K) :
    IsProbabilityMeasure (P j) := by
  have := h.isProbabilityMeasure
  have hmem := Finset.mem_Ico.mpr ⟨le_rfl, h.strictMono_changePoints j.castSucc_lt_succ⟩
  rw [← h.map_eq_segment j (T j.castSucc) hmem]
  exact ⟨by rw [Measure.map_apply (measurable_segment_of_mcp h hmem) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Expected log-likelihood ratio at any time $t \in [T_j, T_{j + 1})$ equals $\Delta_j$. -/
theorem HasMultipleChangePoints.integral_llr_eq_segmentExpectedDrift
    {X : ℕ → Ω → α} {K : ℕ} {P : Fin K → Measure α} {T : Fin (K + 1) → ℕ} {μ : Measure Ω}
    (h : HasMultipleChangePoints X P T μ) {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right]
    {j : Fin K} (hkl_left : klDiv (P j) P_left ≠ ∞) (hkl_right : klDiv (P j) P_right ≠ ∞)
    {t : ℕ} (ht : t ∈ Finset.Ico (T j.castSucc) (T j.succ)) :
    ∫ ω, llr P_left P_right (X t ω) ∂μ =
      Papers.arxiv_2201_11678.segmentExpectedDrift (P j) P_left P_right := by
  have := isProbabilityMeasure_segment_of_mcp h j
  rw [← integral_map (measurable_segment_of_mcp h ht).aemeasurable
    (measurable_llr P_left P_right).aestronglyMeasurable, h.map_eq_segment j t ht]
  exact Papers.arxiv_2201_11678.integral_llr_eq_segmentExpectedDrift hkl_left hkl_right

/-- Expected log-ratio increments on segments $j$ and $j'$ differ iff $\Delta_j \ne \Delta_{j'}$. -/
theorem HasMultipleChangePoints.integral_llr_ne_iff_segmentExpectedDrift_ne
    {X : ℕ → Ω → α} {K : ℕ} {P : Fin K → Measure α} {T : Fin (K + 1) → ℕ} {μ : Measure Ω}
    (h : HasMultipleChangePoints X P T μ) {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right] {j j' : Fin K}
    (hkl_l : klDiv (P j) P_left ≠ ∞) (hkl_r : klDiv (P j) P_right ≠ ∞)
    (hkl_l' : klDiv (P j') P_left ≠ ∞) (hkl_r' : klDiv (P j') P_right ≠ ∞)
    {t t' : ℕ} (ht : t ∈ Finset.Ico (T j.castSucc) (T j.succ))
    (ht' : t' ∈ Finset.Ico (T j'.castSucc) (T j'.succ)) :
    (∫ ω, llr P_left P_right (X t ω) ∂μ) ≠ (∫ ω, llr P_left P_right (X t' ω) ∂μ) ↔
      Papers.arxiv_2201_11678.segmentExpectedDrift (P j) P_left P_right ≠
        Papers.arxiv_2201_11678.segmentExpectedDrift (P j') P_left P_right := by
  rw [h.integral_llr_eq_segmentExpectedDrift hkl_l hkl_r ht,
    h.integral_llr_eq_segmentExpectedDrift hkl_l' hkl_r' ht']

end MultipleChangePoints

section FailureMode

variable {α : Type*} [MeasurableSpace α]

private lemma klDiv_right_parametricMixture_le_mul {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    klDiv P₂ (parametricMixture P₁ P₂ lam) ≤ ENNReal.ofReal lam * klDiv P₂ P₁ := by
  have hab : Real.toNNReal lam + Real.toNNReal (1 - lam) = 1 := by
    ext; simp [Real.coe_toNNReal lam h0, Real.coe_toNNReal (1 - lam) (sub_nonneg.mpr h1)]
  rw [parametricMixture_eq_nnreal_smul]
  exact (klDiv_smul_add_smul_right_le hab).trans_eq (by rw [klDiv_self, mul_zero, add_zero]; rfl)

private lemma hasMultipleChangePoints_infinitePi {K : ℕ} (P : Fin K → Measure α)
    {T : Fin (K + 1) → ℕ} (hT : StrictMono T) (ν : ℕ → Measure α)
    [∀ t, IsProbabilityMeasure (ν t)]
    (hν : ∀ j : Fin K, ∀ t ∈ Finset.Ico (T j.castSucc) (T j.succ), ν t = P j) :
    HasMultipleChangePoints (fun t (ω : ℕ → α) ↦ ω t) P T (Measure.infinitePi ν) where
  isProbabilityMeasure := inferInstance
  strictMono_changePoints := hT
  measurable_obs := fun t _ ↦ measurable_pi_apply t
  indep_obs := (iIndepFun_infinitePi (P := ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp
    Subtype.val_injective
  map_eq_segment := fun j t ht ↦ by rw [Measure.infinitePi_map_eval, hν j t ht]

/-- Equal-mixture failure mode: when $P_{\mathrm{left}} = P_{\mathrm{right}}$, $\Delta_j = 0$. -/
theorem segmentExpectedDrift_eq_zero_of_eq (P_seg : Measure α) {P_left P_right : Measure α}
    (h : P_left = P_right) : segmentExpectedDrift P_seg P_left P_right = 0 := by
  rw [segmentExpectedDrift_def, h, sub_self]

/-- Left empirical split mixture measure on $[T_0, T_{\mathrm{split}})$ for a $K$-segment model. -/
noncomputable def mcpLeftSplitMeasure {K : ℕ} (P : Fin K → Measure α)
    (T : Fin (K + 1) → ℕ) (Tsplit : ℕ) : Measure α :=
  ∑ j : Fin K, ENNReal.ofReal
    (((Finset.Ico (T j.castSucc) (T j.succ) ∩ Finset.Ico (T 0) Tsplit).card : ℝ) /
      ((Finset.Ico (T 0) Tsplit).card : ℝ)) • P j

/-- Definitional formula for `mcpLeftSplitMeasure`. -/
lemma mcpLeftSplitMeasure_def {K : ℕ} (P : Fin K → Measure α) (T : Fin (K + 1) → ℕ) (Tsplit : ℕ) :
    mcpLeftSplitMeasure P T Tsplit = ∑ j : Fin K, ENNReal.ofReal
      (((Finset.Ico (T j.castSucc) (T j.succ) ∩ Finset.Ico (T 0) Tsplit).card : ℝ) /
        ((Finset.Ico (T 0) Tsplit).card : ℝ)) • P j := by rfl

/-- Right empirical split mixture measure on $[T_{\mathrm{split}}, T_K)$ for a $K$-segment model. -/
noncomputable def mcpRightSplitMeasure {K : ℕ} (P : Fin K → Measure α)
    (T : Fin (K + 1) → ℕ) (Tsplit : ℕ) : Measure α :=
  ∑ j : Fin K, ENNReal.ofReal
    (((Finset.Ico (T j.castSucc) (T j.succ) ∩ Finset.Ico Tsplit (T (Fin.last K))).card : ℝ) /
      ((Finset.Ico Tsplit (T (Fin.last K))).card : ℝ)) • P j

/-- Definitional formula for `mcpRightSplitMeasure`. -/
lemma mcpRightSplitMeasure_def {K : ℕ} (P : Fin K → Measure α) (T : Fin (K + 1) → ℕ) (Tsplit : ℕ) :
    mcpRightSplitMeasure P T Tsplit = ∑ j : Fin K, ENNReal.ofReal
      (((Finset.Ico (T j.castSucc) (T j.succ) ∩ Finset.Ico Tsplit (T (Fin.last K))).card : ℝ) /
        ((Finset.Ico Tsplit (T (Fin.last K))).card : ℝ)) • P j := by rfl

private lemma mcpSplit_three_eval (P₁ P₂ : Measure α) (s : Finset ℕ) :
    (∑ j : Fin 3, ENNReal.ofReal
      (((Finset.Ico ((![1, 3, 5, 7] : Fin 4 → ℕ) j.castSucc)
          ((![1, 3, 5, 7] : Fin 4 → ℕ) j.succ) ∩ s).card : ℝ) / (s.card : ℝ)) •
        (![P₁, P₂, P₁] : Fin 3 → Measure α) j) =
      ENNReal.ofReal (((Finset.Ico 1 3 ∩ s).card : ℝ) / (s.card : ℝ)) • P₁ +
        ENNReal.ofReal (((Finset.Ico 3 5 ∩ s).card : ℝ) / (s.card : ℝ)) • P₂ +
        ENNReal.ofReal (((Finset.Ico 5 7 ∩ s).card : ℝ) / (s.card : ℝ)) • P₁ := by
  rw [Fin.sum_univ_three]; rfl

private lemma mcpSplit_three_midpoint_eq (P₁ P₂ : Measure α) :
    mcpLeftSplitMeasure ![P₁, P₂, P₁] ![1, 3, 5, 7] 4 = parametricMixture P₁ P₂ (2 / 3) ∧
    mcpRightSplitMeasure ![P₁, P₂, P₁] ![1, 3, 5, 7] 4 = parametricMixture P₁ P₂ (2 / 3) := by
  have hsub : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [mcpLeftSplitMeasure_def, show (![1, 3, 5, 7] : Fin 4 → ℕ) 0 = 1 by rfl,
      mcpSplit_three_eval, show (Finset.Ico 1 3 ∩ Finset.Ico 1 4).card = 2 by decide,
      show (Finset.Ico 3 5 ∩ Finset.Ico 1 4).card = 1 by decide,
      show (Finset.Ico 5 7 ∩ Finset.Ico 1 4).card = 0 by decide,
      show (Finset.Ico 1 4).card = 3 by decide, parametricMixture_def, hsub]; simp
  · rw [mcpRightSplitMeasure_def, show (![1, 3, 5, 7] : Fin 4 → ℕ) (Fin.last 3) = 7 by rfl,
      mcpSplit_three_eval, show (Finset.Ico 1 3 ∩ Finset.Ico 4 7).card = 0 by decide,
      show (Finset.Ico 3 5 ∩ Finset.Ico 4 7).card = 1 by decide,
      show (Finset.Ico 5 7 ∩ Finset.Ico 4 7).card = 2 by decide,
      show (Finset.Ico 4 7).card = 3 by decide, parametricMixture_def, add_comm, hsub]; simp

private lemma mcpSplit_three_asymmetric_eq (P₁ P₂ : Measure α) :
    mcpLeftSplitMeasure ![P₁, P₂, P₁] ![1, 3, 5, 7] 3 = P₁ ∧
    mcpRightSplitMeasure ![P₁, P₂, P₁] ![1, 3, 5, 7] 3 = parametricMixture P₁ P₂ (1 / 2) := by
  have h24 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [mcpLeftSplitMeasure_def, show (![1, 3, 5, 7] : Fin 4 → ℕ) 0 = 1 by rfl,
      mcpSplit_three_eval, show (Finset.Ico 1 3 ∩ Finset.Ico 1 3).card = 2 by decide,
      show (Finset.Ico 3 5 ∩ Finset.Ico 1 3).card = 0 by decide,
      show (Finset.Ico 5 7 ∩ Finset.Ico 1 3).card = 0 by decide,
      show (Finset.Ico 1 3).card = 2 by decide]; simp
  · rw [mcpRightSplitMeasure_def, show (![1, 3, 5, 7] : Fin 4 → ℕ) (Fin.last 3) = 7 by rfl,
      mcpSplit_three_eval, show (Finset.Ico 1 3 ∩ Finset.Ico 3 7).card = 0 by decide,
      show (Finset.Ico 3 5 ∩ Finset.Ico 3 7).card = 2 by decide,
      show (Finset.Ico 5 7 ∩ Finset.Ico 3 7).card = 2 by decide,
      show (Finset.Ico 3 7).card = 4 by decide, parametricMixture_def, add_comm, h12]; simp [h24]

/-- Genuine three-segment Bernoulli change-point witness: on $(P_1, P_2, P_1)$ with boundaries
$T = (1, 3, 5, 7)$, midpoint splitting at $T_{\mathrm{split}} = 4$ yields $P_{\mathrm{left}} =
P_{\mathrm{right}}$ and zero drift everywhere, whereas asymmetric splitting at
$T_{\mathrm{split}} = 3$ yields $\Delta_0 > 0$, $\Delta_1 < 0$, $\Delta_2 > 0$, hence
$\Delta_0 \ne \Delta_1$ and $\Delta_1 \ne \Delta_2$. -/
theorem exists_threeSegment_bernoulli_failure_and_recovery :
    ∃ (P₁ P₂ : Measure Bool) (μ : Measure (ℕ → Bool)),
      let P : Fin 3 → Measure Bool := ![P₁, P₂, P₁]
      let T : Fin 4 → ℕ := ![1, 3, 5, 7]
      let Pl := mcpLeftSplitMeasure P T 3
      let Pr := mcpRightSplitMeasure P T 3
      P₁ ≠ P₂ ∧ HasMultipleChangePoints (fun t ω ↦ ω t) P T μ ∧
      mcpLeftSplitMeasure P T 4 = mcpRightSplitMeasure P T 4 ∧
      (∀ j : Fin 3,
        segmentExpectedDrift (P j) (mcpLeftSplitMeasure P T 4) (mcpRightSplitMeasure P T 4) = 0) ∧
      Pl = P₁ ∧ Pr = parametricMixture P₁ P₂ (1 / 2) ∧
      0 < segmentExpectedDrift (P 0) Pl Pr ∧ segmentExpectedDrift (P 1) Pl Pr < 0 ∧
      0 < segmentExpectedDrift (P 2) Pl Pr ∧
      segmentExpectedDrift (P 0) Pl Pr ≠ segmentExpectedDrift (P 1) Pl Pr ∧
      segmentExpectedDrift (P 1) Pl Pr ≠ segmentExpectedDrift (P 2) Pl Pr := by
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let P₁ := bernoulliMeasure true false p; let P₂ := bernoulliMeasure true false q
  let ν : ℕ → Measure Bool := fun t ↦ if t ∈ Finset.Ico 3 5 then P₂ else P₁
  have : ∀ t, IsProbabilityMeasure (ν t) := fun t ↦ by dsimp [ν]; split_ifs <;> infer_instance
  refine ⟨P₁, P₂, Measure.infinitePi ν, ?_⟩; dsimp only
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hkl : binaryKL p q = 0 := by
      rw [binaryKL_def, show bernoulliMeasure true false p = P₁ by rfl,
        show bernoulliMeasure true false q = P₂ by rfl, h, klDiv_self]
    have hval := congrArg Subtype.val (binaryKL_eq_zero_iff.mp hkl); norm_num [p, q] at hval
  have hkl₁₂ : klDiv P₁ P₂ ≠ ∞ := (binaryKL_def p q).symm ▸
    binaryKL_ne_top_of_pos_of_lt_one p (by norm_num [q]) (by norm_num [q])
  have hkl₂₁ : klDiv P₂ P₁ ≠ ∞ := (binaryKL_def q p).symm ▸
    binaryKL_ne_top_of_pos_of_lt_one q (by norm_num [p]) (by norm_num [p])
  have hν_seg : ∀ j : Fin 3, ∀ t ∈ Finset.Ico ((![1, 3, 5, 7] : Fin 4 → ℕ) j.castSucc)
      ((![1, 3, 5, 7] : Fin 4 → ℕ) j.succ), ν t = (![P₁, P₂, P₁] : Fin 3 → Measure Bool) j := by
    intro j t ht; fin_cases j
    · change t ∈ Finset.Ico 1 3 at ht
      exact ite_eq_right (by simp only [Finset.mem_Ico] at ht ⊢; omega)
    · change t ∈ Finset.Ico 3 5 at ht; exact ite_eq_left ht
    · change t ∈ Finset.Ico 5 7 at ht
      exact ite_eq_right (by simp only [Finset.mem_Ico] at ht ⊢; omega)
  have hmid := mcpSplit_three_midpoint_eq P₁ P₂; have heq4 := hmid.1.trans hmid.2.symm
  have hasym := mcpSplit_three_asymmetric_eq P₁ P₂
  have := isProbabilityMeasure_parametricMixture P₁ P₂ (lam := 1 / 2) (by norm_num) (by norm_num)
  have hΔ₀ : 0 < segmentExpectedDrift P₁ P₁ (parametricMixture P₁ P₂ (1 / 2)) := by
    rw [segmentExpectedDrift_def, klDiv_self, ENNReal.toReal_zero, sub_zero]
    exact ENNReal.toReal_pos
      ((klDiv_eq_zero_iff (μ := P₁) (ν := parametricMixture P₁ P₂ (1 / 2))).not.mpr
        (parametricMixture_ne_left hne (by norm_num) (by norm_num)).symm)
      (klDiv_parametricMixture_right_first_ne_top hkl₁₂ (by norm_num) (by norm_num))
  have hΔ₁ : segmentExpectedDrift P₂ P₁ (parametricMixture P₁ P₂ (1 / 2)) < 0 := by
    rw [segmentExpectedDrift_def]
    have htr := (ENNReal.toReal_le_toReal
      (klDiv_parametricMixture_right_second_ne_top hkl₂₁ (by norm_num) (by norm_num))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl₂₁)).mpr
      (klDiv_right_parametricMixture_le_mul (P₁ := P₁) (P₂ := P₂) (lam := 1 / 2)
        (by norm_num) (by norm_num))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith [ENNReal.toReal_pos ((klDiv_eq_zero_iff (μ := P₂) (ν := P₁)).not.mpr hne.symm) hkl₂₁]
  have hp0 : (![P₁, P₂, P₁] : Fin 3 → Measure Bool) 0 = P₁ := by rfl
  have hp1 : (![P₁, P₂, P₁] : Fin 3 → Measure Bool) 1 = P₂ := by rfl
  have hp2 : (![P₁, P₂, P₁] : Fin 3 → Measure Bool) 2 = P₁ := by rfl
  refine ⟨hne, hasMultipleChangePoints_infinitePi ![P₁, P₂, P₁] (by decide) ν hν_seg, heq4,
    fun j ↦ segmentExpectedDrift_eq_zero_of_eq _ heq4, hasym.1, hasym.2, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hp0, hasym.1, hasym.2]
  · rwa [hp1, hasym.1, hasym.2]
  · rwa [hp2, hasym.1, hasym.2]
  · rw [hp0, hp1, hasym.1, hasym.2]; linarith
  · rw [hp1, hp2, hasym.1, hasym.2]; linarith

end FailureMode

section KLIEP

variable {α : Type*} [MeasurableSpace α]

/-- Estimated left measure $\hat{P}_{\mathrm{left}} =
P_{\mathrm{right}}.\mathrm{withDensity}(\hat{w})$ for a density-ratio model $\hat{w}$. -/
noncomputable def kliepEstimatedMeasure (P_right : Measure α) (what : α → ℝ) : Measure α :=
  P_right.withDensity (fun x ↦ ENNReal.ofReal (what x))

/-- Definitional formula for `kliepEstimatedMeasure`. -/
lemma kliepEstimatedMeasure_def (P_right : Measure α) (what : α → ℝ) :
    kliepEstimatedMeasure P_right what =
      P_right.withDensity (fun x ↦ ENNReal.ofReal (what x)) := by rfl

/-- Population KLIEP Lagrangian objective
$\int \log \hat{w}\,dP_{\mathrm{left}} - \lambda\bigl(\int \hat{w}\,dP_{\mathrm{right}} - 1\bigr)$.
-/
noncomputable def kliepObjective (P_left P_right : Measure α) (lam : ℝ) (what : α → ℝ) : ℝ :=
  (∫ x, Real.log (what x) ∂P_left) - lam * ((∫ x, what x ∂P_right) - 1)

/-- Definitional formula for `kliepObjective`. -/
lemma kliepObjective_def (P_left P_right : Measure α) (lam : ℝ) (what : α → ℝ) :
    kliepObjective P_left P_right lam what =
      (∫ x, Real.log (what x) ∂P_left) - lam * ((∫ x, what x ∂P_right) - 1) := by rfl

/-- Under $\hat{w} \ge 0$ $P_{\mathrm{right}}$-a.e., integrability, and $\int \hat{w}\,
dP_{\mathrm{right}} = 1$, `kliepEstimatedMeasure P_right what` is a probability measure. -/
theorem isProbabilityMeasure_kliepEstimatedMeasure {P_right : Measure α} {what : α → ℝ}
    (hnonneg : 0 ≤ᵐ[P_right] what) (hint : Integrable what P_right)
    (hnorm : ∫ x, what x ∂P_right = 1) :
    IsProbabilityMeasure (kliepEstimatedMeasure P_right what) where
  measure_univ := by
    rw [kliepEstimatedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hnorm, ENNReal.ofReal_one]

/-- Population KLIEP Kullback-Leibler decomposition:
$D_{\mathrm{KL}}(P_{\mathrm{left}} \Vert \hat{P}_{\mathrm{left}}) =
D_{\mathrm{KL}}(P_{\mathrm{left}} \Vert P_{\mathrm{right}}) -
\int \log \hat{w}\,dP_{\mathrm{left}}$. -/
theorem toReal_klDiv_kliepEstimatedMeasure {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right]
    (hkl : klDiv P_left P_right ≠ ∞) {what : α → ℝ}
    (hpos : ∀ᵐ x ∂P_right, 0 < what x) (hint_w : Integrable what P_right)
    (hnorm : ∫ x, what x ∂P_right = 1)
    (hint_log : Integrable (fun x ↦ Real.log (what x)) P_left) :
    (klDiv P_left (kliepEstimatedMeasure P_right what)).toReal =
      (klDiv P_left P_right).toReal - ∫ x, Real.log (what x) ∂P_left := by
  obtain ⟨hac, hint_llr⟩ := klDiv_ne_top_iff.mp hkl
  let f : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (what x)
  have hf_aem : AEMeasurable f P_right := hint_w.aemeasurable.ennreal_ofReal
  have hf_ne0 : ∀ᵐ x ∂P_right, f x ≠ 0 := hpos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne'
  have hf_top : ∀ᵐ x ∂P_right, f x ≠ ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  have := isProbabilityMeasure_kliepEstimatedMeasure (hpos.mono fun _ hx ↦ hx.le) hint_w hnorm
  have hac_hat : P_left ≪ kliepEstimatedMeasure P_right what :=
    hac.trans (withDensity_absolutelyContinuous' hf_aem hf_ne0)
  have hllr_ae : llr P_left (kliepEstimatedMeasure P_right what) =ᵐ[P_left]
      fun x ↦ llr P_left P_right x - Real.log (what x) := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity_right P_left P_right
      hf_aem hf_ne0 hf_top), hac.ae_le hpos, Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top P_left P_right)] with x hrn hwx hrn_pos hrn_lt
    rw [congrFun (llr_def P_left (kliepEstimatedMeasure P_right what)) x,
      kliepEstimatedMeasure_def, hrn, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hwx.le, Real.log_mul (inv_ne_zero hwx.ne')
        (ENNReal.toReal_ne_zero.mpr ⟨hrn_pos.ne', hrn_lt.ne⟩),
      Real.log_inv, congrFun (llr_def P_left P_right) x]; ring
  rw [toReal_klDiv_of_measure_eq hac_hat (by simp), integral_congr_ae hllr_ae,
    integral_sub hint_llr hint_log, ← toReal_klDiv_of_measure_eq hac (by simp)]

/-- Variational upper bound $\int \log \hat{w}\,dP_{\mathrm{left}} \le
D_{\mathrm{KL}}(P_{\mathrm{left}} \Vert P_{\mathrm{right}})$ for normalized positive $\hat{w}$. -/
theorem integral_log_le_toReal_klDiv_of_kliep {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right]
    (hkl : klDiv P_left P_right ≠ ∞) {what : α → ℝ}
    (hpos : ∀ᵐ x ∂P_right, 0 < what x) (hint_w : Integrable what P_right)
    (hnorm : ∫ x, what x ∂P_right = 1)
    (hint_log : Integrable (fun x ↦ Real.log (what x)) P_left) :
    ∫ x, Real.log (what x) ∂P_left ≤ (klDiv P_left P_right).toReal := by
  linarith [toReal_klDiv_kliepEstimatedMeasure hkl hpos hint_w hnorm hint_log,
    ENNReal.toReal_nonneg (a := klDiv P_left (kliepEstimatedMeasure P_right what))]

/-- At $\hat{w}^* = (dP_{\mathrm{left}} / dP_{\mathrm{right}})$, `kliepObjective` equals
$D_{\mathrm{KL}}(P_{\mathrm{left}} \Vert P_{\mathrm{right}})$ for every $\lambda$. -/
theorem kliepObjective_rnDeriv_eq_toReal_klDiv {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right]
    (hkl : klDiv P_left P_right ≠ ∞) (lam : ℝ) :
    kliepObjective P_left P_right lam (fun x ↦ (P_left.rnDeriv P_right x).toReal) =
      (klDiv P_left P_right).toReal := by
  have hac := (klDiv_ne_top_iff.mp hkl).1
  rw [kliepObjective_def, Measure.integral_toReal_rnDeriv hac, probReal_univ, sub_self, mul_zero,
    sub_zero, ← llr_def, ← toReal_klDiv_of_measure_eq hac (by simp)]

/-- Population KLIEP variational optimality: $(dP_{\mathrm{left}} / dP_{\mathrm{right}})$ maximizes
`kliepObjective` over all normalized positive estimators $\hat{w}$. -/
theorem kliepObjective_le_kliepObjective_rnDeriv {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right]
    (hkl : klDiv P_left P_right ≠ ∞) (lam : ℝ) {what : α → ℝ}
    (hpos : ∀ᵐ x ∂P_right, 0 < what x) (hint_w : Integrable what P_right)
    (hnorm : ∫ x, what x ∂P_right = 1)
    (hint_log : Integrable (fun x ↦ Real.log (what x)) P_left) :
    kliepObjective P_left P_right lam what ≤
      kliepObjective P_left P_right lam (fun x ↦ (P_left.rnDeriv P_right x).toReal) := by
  rw [kliepObjective_rnDeriv_eq_toReal_klDiv hkl lam, kliepObjective_def, hnorm, sub_self,
    mul_zero, sub_zero]
  exact integral_log_le_toReal_klDiv_of_kliep hkl hpos hint_w hnorm hint_log

end KLIEP

section LSIF

variable {α : Type*} [MeasurableSpace α]

/-- Transposed LSIF population objective $\int \hat{w}^2\,dP_{\mathrm{left}} -
2 \int \hat{w}\,dP_{\mathrm{right}}$ as written literally in the source text. -/
noncomputable def lsifPaperObjective (P_left P_right : Measure α) (what : α → ℝ) : ℝ :=
  (∫ x, (what x) ^ 2 ∂P_left) - 2 * ∫ x, what x ∂P_right

/-- Definitional formula for `lsifPaperObjective`. -/
lemma lsifPaperObjective_def (P_left P_right : Measure α) (what : α → ℝ) :
    lsifPaperObjective P_left P_right what =
      (∫ x, (what x) ^ 2 ∂P_left) - 2 * ∫ x, what x ∂P_right := by rfl

/-- Repaired Kanamori-Hido-Sugiyama LSIF population objective
$\int \hat{w}^2\,dP_{\mathrm{right}} - 2 \int \hat{w}\,dP_{\mathrm{left}}$. -/
noncomputable def lsifTrueObjective (P_left P_right : Measure α) (what : α → ℝ) : ℝ :=
  (∫ x, (what x) ^ 2 ∂P_right) - 2 * ∫ x, what x ∂P_left

/-- Definitional formula for `lsifTrueObjective`. -/
lemma lsifTrueObjective_def (P_left P_right : Measure α) (what : α → ℝ) :
    lsifTrueObjective P_left P_right what =
      (∫ x, (what x) ^ 2 ∂P_right) - 2 * ∫ x, what x ∂P_left := by rfl

/-- Sharp repaired LSIF $L^2(P_{\mathrm{right}})$ squared-error identity:
$\int (\hat{w} - dP_{\mathrm{left}} / dP_{\mathrm{right}})^2\,dP_{\mathrm{right}} =
\mathrm{lsifTrueObjective}(P_{\mathrm{left}}, P_{\mathrm{right}}, \hat{w}) +
\int (dP_{\mathrm{left}} / dP_{\mathrm{right}})^2\,dP_{\mathrm{right}}$. -/
theorem lsifTrueObjective_eq_sq_dist_sub {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right] (hac : P_left ≪ P_right)
    (hrn : MemLp (fun x ↦ (P_left.rnDeriv P_right x).toReal) 2 P_right)
    {what : α → ℝ} (hw : MemLp what 2 P_right) :
    ∫ x, (what x - (P_left.rnDeriv P_right x).toReal) ^ 2 ∂P_right =
      lsifTrueObjective P_left P_right what +
        ∫ x, ((P_left.rnDeriv P_right x).toReal) ^ 2 ∂P_right := by
  let w₀ : α → ℝ := fun x ↦ (P_left.rnDeriv P_right x).toReal
  have hw_sq := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  have hw₀_sq : Integrable (fun x ↦ (w₀ x) ^ 2) P_right :=
    (memLp_two_iff_integrable_sq hrn.aestronglyMeasurable).mp hrn
  have hmul : Integrable (fun x ↦ w₀ x * what x) P_right := by
    refine (((hw₀_sq.add hw_sq).div_const 2).mono'
      (hrn.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_nonneg (|w₀ x| - |what x|), sq_abs (w₀ x), sq_abs (what x)]
  have hsub_int : Integrable (fun x ↦ (what x) ^ 2 - 2 * (w₀ x * what x)) P_right :=
    hw_sq.sub (hmul.const_mul 2)
  have hexpand : (fun x ↦ (what x - (P_left.rnDeriv P_right x).toReal) ^ 2) =
      fun x ↦ ((what x) ^ 2 - 2 * (w₀ x * what x)) + (w₀ x) ^ 2 := by ext x; dsimp [w₀]; ring
  rw [hexpand, integral_add hsub_int hw₀_sq, integral_sub hw_sq (hmul.const_mul 2),
    integral_const_mul, show (fun x ↦ w₀ x * what x) =
      fun x ↦ (P_left.rnDeriv P_right x).toReal * what x by rfl,
    integral_toReal_rnDeriv_mul hac, ← lsifTrueObjective_def]

/-- Repaired LSIF variational optimality: $(dP_{\mathrm{left}} / dP_{\mathrm{right}})$ minimizes
`lsifTrueObjective` over all $\hat{w} \in L^2(P_{\mathrm{right}})$. -/
theorem lsifTrueObjective_rnDeriv_le {P_left P_right : Measure α}
    [IsProbabilityMeasure P_left] [IsProbabilityMeasure P_right] (hac : P_left ≪ P_right)
    (hrn : MemLp (fun x ↦ (P_left.rnDeriv P_right x).toReal) 2 P_right)
    {what : α → ℝ} (hw : MemLp what 2 P_right) :
    lsifTrueObjective P_left P_right (fun x ↦ (P_left.rnDeriv P_right x).toReal) ≤
      lsifTrueObjective P_left P_right what := by
  have h_self := lsifTrueObjective_eq_sq_dist_sub hac hrn hrn
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    at h_self
  have h_nonneg : 0 ≤ ∫ x, (what x - (P_left.rnDeriv P_right x).toReal) ^ 2 ∂P_right :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [lsifTrueObjective_eq_sq_dist_sub hac hrn hw]

private lemma absolutelyContinuous_bernoulli_bool (p q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
  (klDiv_ne_top_iff.mp (binaryKL_def p q ▸ binaryKL_ne_top_of_pos_of_lt_one p hq0 hq1)).1

private lemma toReal_rnDeriv_singleton_of_ac [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {x : α} (hνx : ν.real {x} ≠ 0) :
    (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
  have hset := Measure.setIntegral_toReal_rnDeriv' hμν (measurableSet_singleton x)
  have hcongr : EqOn (fun y ↦ (μ.rnDeriv ν y).toReal) (fun _ ↦ (μ.rnDeriv ν x).toReal) {x} :=
    fun _ hy ↦ by rw [mem_singleton_iff.mp hy]
  rw [setIntegral_congr_fun (measurableSet_singleton x) hcongr, setIntegral_const,
    smul_eq_mul] at hset
  exact eq_div_of_mul_eq hνx (by linarith)

/-- Genuine Bernoulli counterexample to `lsifPaperObjective`: on $P_{\mathrm{left}} =
\mathrm{Ber}(1/4)$ and $P_{\mathrm{right}} = \mathrm{Ber}(3/4)$ on `Bool`, `lsifPaperObjective`
strictly prefers $dP_{\mathrm{right}} / dP_{\mathrm{left}}$ over $dP_{\mathrm{left}} /
dP_{\mathrm{right}}$. -/
theorem exists_counterexample_lsifPaperObjective :
    ∃ P_left P_right : Measure Bool,
      IsProbabilityMeasure P_left ∧ IsProbabilityMeasure P_right ∧
      P_left ≠ P_right ∧ P_left ≪ P_right ∧ P_right ≪ P_left ∧
      lsifPaperObjective P_left P_right (fun x ↦ (P_right.rnDeriv P_left x).toReal) <
        lsifPaperObjective P_left P_right (fun x ↦ (P_left.rnDeriv P_right x).toReal) := by
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let P_left := bernoulliMeasure true false p; let P_right := bernoulliMeasure true false q
  have hac_lr := absolutelyContinuous_bernoulli_bool p q (by norm_num [q]) (by norm_num [q])
  have hac_rl := absolutelyContinuous_bernoulli_bool q p (by norm_num [p]) (by norm_num [p])
  have hl_t : P_left.real {true} = 1 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hl_f : P_left.real {false} = 3 / 4 := by
    rw [show P_left = _ by rfl,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
    norm_num [p]
  have hr_t : P_right.real {true} = 3 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hr_f : P_right.real {false} = 1 / 4 := by
    rw [show P_right = _ by rfl,
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
    norm_num [q]
  refine ⟨P_left, P_right, inferInstance, inferInstance, fun h ↦ ?_, hac_lr, hac_rl, ?_⟩
  · linarith [congrArg (fun μ : Measure Bool ↦ μ.real {true}) h]
  · have h_tt : (P_left.rnDeriv P_right true).toReal = 1 / 3 := by
      rw [toReal_rnDeriv_singleton_of_ac hac_lr (by linarith), hl_t, hr_t]; norm_num
    have h_tf : (P_left.rnDeriv P_right false).toReal = 3 := by
      rw [toReal_rnDeriv_singleton_of_ac hac_lr (by linarith), hl_f, hr_f]; norm_num
    have h_it : (P_right.rnDeriv P_left true).toReal = 3 := by
      rw [toReal_rnDeriv_singleton_of_ac hac_rl (by linarith), hr_t, hl_t]; norm_num
    have h_if : (P_right.rnDeriv P_left false).toReal = 1 / 3 := by
      rw [toReal_rnDeriv_singleton_of_ac hac_rl (by linarith), hr_f, hl_f]; norm_num
    rw [lsifPaperObjective_def, lsifPaperObjective_def]
    simp only [P_left, P_right, integral_bernoulliMeasure, smul_eq_mul, h_tt, h_tf, h_it, h_if]
    norm_num [p, q]

end LSIF

end Papers.arxiv_2201_11678
