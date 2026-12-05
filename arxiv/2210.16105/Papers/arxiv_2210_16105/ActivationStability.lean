module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.Formulation

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Bernstein

/-!
# Activation Pattern Stability Under Gaussian Initialization (`AsyncDrop`)

This module formalizes under standard Lean axioms the Gaussian filter projection laws, the
activation pattern change event $A_{ir}^{(j)}$, the Gaussian strip anti-concentration estimate, and
Lemma D.1 bounding $|P_{ij}^\perp|$ across all samples and patches in Appendix D.1 of
arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.hasLaw_inner_filterInitMeasure` and
  `Papers.arxiv_2210_16105.hasLaw_inner_div_filterInitMeasure`: Gaussian distribution laws of
  linear projections $\mathbf{w}_0 \mapsto \langle \mathbf{v}, \mathbf{w}_0 \rangle$ and their
  standardized projections under `filterInitMeasure`.
* `Papers.arxiv_2210_16105.hasLaw_eval_weightInitMeasure`,
  `Papers.arxiv_2210_16105.integral_eval_weightInitMeasure`,
  `Papers.arxiv_2210_16105.integrable_eval_weightInitMeasure`, and
  `Papers.arxiv_2210_16105.iIndepFun_eval_comp_weightInitMeasure`: coordinate projection laws and
  independence for `weightInitMeasure`.
* `Papers.arxiv_2210_16105.actChangeEvent`, `Papers.arxiv_2210_16105.actStableSet`, and
  `Papers.arxiv_2210_16105.actFlipSet`: activation indicator change event $A_{ir}^{(j)}$ within
  Euclidean radius $R$ of initialization $\mathbf{w}_{r,0}$, together with the stable filter set
  $P_{ij}$ and flip filter set $P_{ij}^\perp$.
* `Papers.arxiv_2210_16105.measureReal_actChangeEvent_le`: Gaussian strip anti-concentration bound
  $\mathbb{P}(A_{ir}^{(j)}) \le \frac{2R}{\kappa\sqrt{2\pi}}$.
* `Papers.arxiv_2210_16105.prob_card_actFlipSet_gt_le`,
  `Papers.arxiv_2210_16105.prob_forall_card_actFlipSet_le`, and
  `Papers.arxiv_2210_16105.prob_forall_card_actFlipSet_le_of_width`: Bernstein high-probability
  bound $|P_{ij}^\perp| \le 3 m \kappa^{-1} R$ across all $i \in [n]$ and $j \in [p]$.

## Source correspondence

* Appendix D.1 (`AsyncDrop.tex`, lines 1084–1120): activation pattern change event
  $A_{ir}^{(j)}$, partition $P_{ij}, P_{ij}^\perp$, and Lemma D.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2210_16105

noncomputable section

private lemma norm_innerSL_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖innerSL ℝ v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · exact (innerSL ℝ v).opNorm_le_bound (norm_nonneg v) fun x ↦ by
      simpa [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v x
  · by_cases hv : v = 0
    · simp [hv]
    · have hle := (innerSL ℝ v).le_opNorm v
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
        sq] at hle
      exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hle

/-- Pushforward law of the linear functional $\mathbf{w}_0 \mapsto \langle \mathbf{v}, \mathbf{w}_0
\rangle$ under `filterInitMeasure d κ`: it follows $\mathcal{N}(0, \kappa^2 \|\mathbf{v}\|^2)$. -/
theorem hasLaw_inner_filterInitMeasure {d : ℕ} (κ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪v, w₀⟫)
      (gaussianReal 0 ⟨κ ^ 2 * ‖v‖ ^ 2, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖v‖)⟩)
      (filterInitMeasure d κ) := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (κ • v)
  have hmeas : Measurable (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪v, w₀⟫) :=
    (Continuous.inner continuous_const continuous_id).measurable
  have hmap_lin : (filterInitMeasure d κ).map (fun w₀ ↦ ⟪v, w₀⟫) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map L := by
    rw [filterInitMeasure_def, Measure.map_map hmeas (by fun_prop)]
    congr 1
    funext w
    simp [L, innerSL_apply_apply, real_inner_smul_right]
  have hgauss := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) L
  have hmean : (stdGaussian (EuclideanSpace ℝ (Fin d)))[L] = 0 := integral_strongDual_stdGaussian L
  have hvar : Var[L; stdGaussian (EuclideanSpace ℝ (Fin d))] = κ ^ 2 * ‖v‖ ^ 2 := by
    rw [variance_dual_stdGaussian L, norm_innerSL_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hmean, hvar] at hgauss
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [hmap_lin, hgauss]
  exact congrArg (gaussianReal 0)
    (Subtype.ext (by simp [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg κ) (sq_nonneg ‖v‖))]))

/-- Standardized inner product $\kappa^{-1} \langle \mathbf{u}, \mathbf{w}_0 \rangle$ has
standard normal law $\mathcal{N}(0, 1)$ when $\kappa \ne 0$ and $\|\mathbf{u}\| = 1$. -/
theorem hasLaw_inner_div_filterInitMeasure {d : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasLaw (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪u, w₀⟫ / κ) (gaussianReal 0 1)
      (filterInitMeasure d κ) := by
  have h := gaussianReal_div_const (hasLaw_inner_filterInitMeasure κ u) κ
  refine ⟨h.aemeasurable, h.map_eq.trans ?_⟩
  congr 1
  · exact zero_div κ
  · have hnum : (⟨κ ^ 2 * ‖u‖ ^ 2, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖u‖)⟩ : ℝ≥0) =
        ⟨κ ^ 2, sq_nonneg κ⟩ := Subtype.ext (by simp [hu])
    have hden : (⟨κ ^ 2, sq_nonneg κ⟩ : ℝ≥0) ≠ 0 := fun h0 ↦
      pow_ne_zero 2 hκ (congrArg NNReal.toReal h0)
    rw [hnum]
    exact div_self hden

private lemma gaussianReal_Icc_le {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩).real (Set.Icc (-R) R) ≤
      2 * R / (κ * Real.sqrt (2 * Real.pi)) := by
  set v : ℝ≥0 := ⟨κ ^ 2, sq_nonneg κ⟩
  have hv : v ≠ 0 := by
    intro h
    have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h
    have hsq : κ ^ 2 = 0 := hcoe
    exact hκ.ne' (sq_eq_zero_iff.mp hsq)
  have hcoe_v : (v : ℝ) = κ ^ 2 := rfl
  have hind : (gaussianReal 0 v).real (Set.Icc (-R) R) =
      ∫ t, (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t ∂(gaussianReal 0 v) := by
    simp [integral_indicator measurableSet_Icc, smul_eq_mul]
  rw [hind, integral_gaussianReal_eq_integral_smul hv]
  have hbound : ∀ t : ℝ, gaussianPDFReal 0 v t •
      (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t ≤
      (κ * Real.sqrt (2 * Real.pi))⁻¹ * (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, mul_one]
      rw [gaussianPDFReal_def]
      simp only [sub_zero, hcoe_v]
      have hsq : Real.sqrt (2 * Real.pi * κ ^ 2) = κ * Real.sqrt (2 * Real.pi) := by
        rw [Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le), Real.sqrt_sq hκ.le, mul_comm]
      have hexp : Real.exp (-(t ^ 2) / (2 * κ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
      rw [hsq]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hexp
    · simp [Set.indicator_of_notMem ht]
  have hint1 : Integrable (fun t ↦ gaussianPDFReal 0 v t •
      (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t) := by
    rw [← integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Icc
  have hint2 : Integrable (fun t ↦ (κ * Real.sqrt (2 * Real.pi))⁻¹ *
      (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t) :=
    ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc).const_mul _
  calc
    ∫ t, gaussianPDFReal 0 v t • (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t
      ≤ ∫ t, (κ * Real.sqrt (2 * Real.pi))⁻¹ *
          (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t := integral_mono hint1 hint2 hbound
    _ = (κ * Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t, (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) t := integral_const_mul _ _
    _ = (κ * Real.sqrt (2 * Real.pi))⁻¹ * (volume.real (Set.Icc (-R) R)) := by
          simp [integral_indicator measurableSet_Icc, smul_eq_mul]
    _ = 2 * R / (κ * Real.sqrt (2 * Real.pi)) := by
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring

/-- Activation pattern change event $A_{ir}^{(j)}$: there exists a filter $\mathbf{w}$ within
radius $R$ of $\mathbf{w}_0$ that switches the half-space activation indicator
$\mathbb{I}\{\mathbf{x}; \mathbf{w}\} \ne \mathbb{I}\{\mathbf{x}; \mathbf{w}_0\}$. -/
def actChangeEvent {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin d), ‖w - w₀‖ ≤ R ∧ actInd x w ≠ actInd x w₀
theorem actChangeEvent_def {d : ℕ} (x w₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    actChangeEvent x R w₀ ↔
      ∃ w : EuclideanSpace ℝ (Fin d), ‖w - w₀‖ ≤ R ∧ actInd x w ≠ actInd x w₀ := Iff.rfl

/-- Exact half-space characterization of `actChangeEvent`: $\mathbf{x} \ne 0$, $R \ge 0$, and the
signed projection $\langle \mathbf{x}, \mathbf{w}_0 \rangle$ lies in the boundary strip
$[-R\|\mathbf{x}\|, R\|\mathbf{x}\|)$ around $0$. -/
theorem actChangeEvent_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    actChangeEvent x R w₀ ↔
      0 ≤ R ∧ x ≠ 0 ∧ ((0 ≤ ⟪x, w₀⟫ ∧ ⟪x, w₀⟫ < R * ‖x‖) ∨
        (⟪x, w₀⟫ < 0 ∧ -(R * ‖x‖) ≤ ⟪x, w₀⟫)) := by
  constructor
  · rintro ⟨w, hw, hne⟩
    have hR : 0 ≤ R := (norm_nonneg (w - w₀)).trans hw
    have hx : x ≠ 0 := by
      intro hx0
      apply hne
      simp [hx0, actInd_def]
    refine ⟨hR, hx, ?_⟩
    by_cases h0 : 0 ≤ ⟪x, w₀⟫
    · left
      refine ⟨h0, ?_⟩
      have hwlt : ⟪x, w⟫ < 0 := by
        by_contra hge
        push Not at hge
        exact hne (by rw [actInd_of_nonneg hge, actInd_of_nonneg h0])
      calc
        ⟪x, w₀⟫ < ⟪x, w₀⟫ - ⟪x, w⟫ := by linarith
        _ = ⟪x, w₀ - w⟫ := (inner_sub_right x w₀ w).symm
        _ ≤ ‖x‖ * ‖w₀ - w‖ := real_inner_le_norm x (w₀ - w)
        _ ≤ ‖x‖ * R := by
            gcongr
            simpa only [norm_sub_rev] using hw
        _ = R * ‖x‖ := mul_comm _ _
    · right
      have h0' : ⟪x, w₀⟫ < 0 := lt_of_not_ge h0
      refine ⟨h0', ?_⟩
      have hwge : 0 ≤ ⟪x, w⟫ := by
        by_contra hlt
        push Not at hlt
        exact hne (by rw [actInd_of_neg hlt, actInd_of_neg h0'])
      have hle : -⟪x, w₀⟫ ≤ R * ‖x‖ := calc
        -⟪x, w₀⟫ ≤ ⟪x, w⟫ - ⟪x, w₀⟫ := by linarith
        _ = ⟪x, w - w₀⟫ := (inner_sub_right x w w₀).symm
        _ ≤ ‖x‖ * ‖w - w₀‖ := real_inner_le_norm x (w - w₀)
        _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg x)
        _ = R * ‖x‖ := mul_comm _ _
      linarith
  · rintro ⟨hR, hx, hstrip⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcalc : (R / ‖x‖) * ‖x‖ ^ 2 = R * ‖x‖ := by field_simp [hxpos.ne']
    rcases hstrip with ⟨h0, hlt⟩ | ⟨h0, hge⟩
    · refine ⟨w₀ - (R / ‖x‖) • x, ?_, ?_⟩
      · rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hR hxpos.le),
          div_mul_cancel₀ _ hxpos.ne']
      · have hwlt : ⟪x, w₀ - (R / ‖x‖) • x⟫ < 0 := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hcalc]
          linarith
        rw [actInd_of_neg hwlt, actInd_of_nonneg h0]
        norm_num
    · refine ⟨w₀ + (R / ‖x‖) • x, ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR hxpos.le),
          div_mul_cancel₀ _ hxpos.ne']
      · have hwge : 0 ≤ ⟪x, w₀ + (R / ‖x‖) • x⟫ := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hcalc]
          linarith
        rw [actInd_of_nonneg hwge, actInd_of_neg h0]
        norm_num

theorem measurableSet_actChangeEvent {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    MeasurableSet {w₀ : EuclideanSpace ℝ (Fin d) | actChangeEvent x R w₀} := by
  have heq : {w₀ : EuclideanSpace ℝ (Fin d) | actChangeEvent x R w₀} =
      if 0 ≤ R ∧ x ≠ 0 then
        ({w₀ | 0 ≤ ⟪x, w₀⟫} ∩ {w₀ | ⟪x, w₀⟫ < R * ‖x‖}) ∪
          ({w₀ | ⟪x, w₀⟫ < 0} ∩ {w₀ | -(R * ‖x‖) ≤ ⟪x, w₀⟫})
      else ∅ := by
    ext w₀
    simp only [Set.mem_ofPred_eq, actChangeEvent_iff]
    split_ifs with h
    · simp [h, Set.mem_union, Set.mem_inter_iff]
    · simp only [Set.mem_empty_iff_false, iff_false]
      intro h'
      exact h ⟨h'.1, h'.2.1⟩
  rw [heq]
  split_ifs
  · have hm : Measurable (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪x, w₀⟫) :=
      (Continuous.inner continuous_const continuous_id).measurable
    exact ((measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm measurable_const)).union
      ((measurableSet_lt hm measurable_const).inter
        (measurableSet_le measurable_const hm))
  · exact MeasurableSet.empty

theorem actInd_eq_of_not_actChangeEvent {d : ℕ} {x w₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (h : ¬ actChangeEvent x R w₀) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w - w₀‖ ≤ R) :
    actInd x w = actInd x w₀ := by
  by_contra hne
  exact h ⟨w, hw, hne⟩

/-- Gaussian strip anti-concentration bound: for $\kappa > 0$, $R \ge 0$, and any vector
$\mathbf{x} \in \mathbb{R}^d$,
$\mathbb{P}_{\mathbf{w}_0 \sim \mathcal{N}(0, \kappa^2 I_d)}(A_{\mathbf{x}, R}(\mathbf{w}_0))
\le \frac{2R}{\kappa\sqrt{2\pi}}$. -/
theorem measureReal_actChangeEvent_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    (filterInitMeasure d κ).real {w₀ | actChangeEvent x R w₀} ≤
      2 * R / (κ * Real.sqrt (2 * Real.pi)) := by
  by_cases hx : x = 0
  · have hempty : {w₀ : EuclideanSpace ℝ (Fin d) | actChangeEvent x R w₀} = ∅ := by
      ext w₀
      simp [actChangeEvent_iff, hx]
    rw [hempty, measureReal_empty]
    positivity
  · set u : EuclideanSpace ℝ (Fin d) := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hsub : {w₀ : EuclideanSpace ℝ (Fin d) | actChangeEvent x R w₀} ⊆
        {w₀ | ⟪u, w₀⟫ ∈ Set.Icc (-R) R} := by
      intro w₀ hw₀
      rw [Set.mem_ofPred_eq, actChangeEvent_iff] at hw₀
      have hinner : ⟪u, w₀⟫ = ‖x‖⁻¹ * ⟪x, w₀⟫ := by simp [u, real_inner_smul_left]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, hinner]
      rcases hw₀.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · have : 0 ≤ ‖x‖⁻¹ * ⟪x, w₀⟫ := mul_nonneg (inv_nonneg.mpr hxpos.le) h1
          linarith
        · calc
            ‖x‖⁻¹ * ⟪x, w₀⟫ ≤ ‖x‖⁻¹ * (R * ‖x‖) :=
              mul_le_mul_of_nonneg_left h2.le (inv_nonneg.mpr hxpos.le)
            _ = R := by field_simp [hxpos.ne']
      · constructor
        · calc
            -R = ‖x‖⁻¹ * (-(R * ‖x‖)) := by field_simp [hxpos.ne']
            _ ≤ ‖x‖⁻¹ * ⟪x, w₀⟫ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hxpos.le)
        · have : ‖x‖⁻¹ * ⟪x, w₀⟫ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hxpos.le) h1.le
          linarith
    have hlaw := hasLaw_inner_filterInitMeasure (d := d) κ u
    have hlaw' : HasLaw (fun w₀ : EuclideanSpace ℝ (Fin d) ↦ ⟪u, w₀⟫)
        (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩) (filterInitMeasure d κ) := by
      simpa [hu] using hlaw
    calc
      (filterInitMeasure d κ).real {w₀ | actChangeEvent x R w₀}
        ≤ (filterInitMeasure d κ).real {w₀ | ⟪u, w₀⟫ ∈ Set.Icc (-R) R} :=
          measureReal_mono hsub
      _ = (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩).real (Set.Icc (-R) R) :=
          hlaw'.measureReal_eq (p := (· ∈ Set.Icc (-R) R)) measurableSet_Icc
      _ ≤ 2 * R / (κ * Real.sqrt (2 * Real.pi)) := gaussianReal_Icc_le hκ hR

/-- Stable filter index set
$P_{\mathbf{x}, R} = \{r \in [m] : \neg A_{\mathbf{x}, R}(\mathbf{w}_{0,r})\}$. -/
def actStableSet {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun r ↦ ¬ actChangeEvent x R (W₀ r)

/-- Flip filter index set
$P_{\mathbf{x}, R}^\perp = \{r \in [m] : A_{\mathbf{x}, R}(\mathbf{w}_{0,r})\}$. -/
def actFlipSet {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun r ↦ actChangeEvent x R (W₀ r)

@[simp] theorem mem_actStableSet {m d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} {r : Fin m} :
    r ∈ actStableSet x R W₀ ↔ ¬ actChangeEvent x R (W₀ r) := by
  classical
  simp [actStableSet]

@[simp] theorem mem_actFlipSet {m d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {W₀ : Fin m → EuclideanSpace ℝ (Fin d)} {r : Fin m} :
    r ∈ actFlipSet x R W₀ ↔ actChangeEvent x R (W₀ r) := by
  classical
  simp [actFlipSet]

theorem actStableSet_disjoint_actFlipSet {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Disjoint (actStableSet x R W₀) (actFlipSet x R W₀) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  exact (mem_actStableSet.mp hr1) (mem_actFlipSet.mp hr2)

theorem actStableSet_union_actFlipSet {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    actStableSet x R W₀ ∪ actFlipSet x R W₀ = Finset.univ := by
  ext r
  simp [mem_actStableSet, mem_actFlipSet, em']

theorem actFlipSet_sdiff_eq {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Finset.univ \ actStableSet x R W₀ = actFlipSet x R W₀ := by
  ext r
  simp [mem_actStableSet, mem_actFlipSet]

theorem card_actFlipSet_cast {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ((actFlipSet x R W₀).card : ℝ) =
      ∑ r : Fin m, (by classical exact if actChangeEvent x R (W₀ r) then (1 : ℝ) else 0) := by
  classical
  rw [actFlipSet, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

theorem hasLaw_eval_weightInitMeasure (m d : ℕ) (κ : ℝ) (r : Fin m) :
    HasLaw (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦ W₀ r)
      (filterInitMeasure d κ) (weightInitMeasure m d κ) :=
  ⟨(measurable_pi_apply r).aemeasurable, by
    rw [weightInitMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin m ↦ filterInitMeasure d κ) r).map_eq⟩

theorem integral_eval_weightInitMeasure {m d : ℕ} (κ : ℝ) (r : Fin m)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g (filterInitMeasure d κ)) :
    ∫ W₀, g (W₀ r) ∂(weightInitMeasure m d κ) = ∫ w₀, g w₀ ∂(filterInitMeasure d κ) :=
  (hasLaw_eval_weightInitMeasure m d κ r).integral_comp hg

theorem integrable_eval_weightInitMeasure {m d : ℕ} (κ : ℝ) (r : Fin m)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g (filterInitMeasure d κ)) :
    Integrable (fun W₀ ↦ g (W₀ r)) (weightInitMeasure m d κ) :=
  (hasLaw_eval_weightInitMeasure m d κ r).integrable_fun_comp hg

theorem iIndepFun_eval_comp_weightInitMeasure {m d : ℕ} (κ : ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ r, Measurable (g r)) :
    iIndepFun (fun r (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) ↦ g r (W₀ r))
      (weightInitMeasure m d κ) := by
  rw [weightInitMeasure_def]
  exact (iIndepFun_pi (X := fun _ : Fin m ↦ (id : EuclideanSpace ℝ (Fin d) → _))
    fun _ ↦ aemeasurable_id).comp g hg

/-- Single-patch Bernstein tail bound for $|P_{ij}^\perp|$: for any $\kappa > 0$ and $R \ge 0$,
$\mathbb{P}(|P_{\mathbf{x},R}^\perp| > 3 m \kappa^{-1} R) \le \exp(-m \kappa^{-1} R)$. -/
theorem prob_card_actFlipSet_gt_le {m d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    (weightInitMeasure m d κ).real
        {W₀ | 3 * (m : ℝ) * κ⁻¹ * R < ((actFlipSet x R W₀).card : ℝ)} ≤
      Real.exp (-(m : ℝ) * κ⁻¹ * R) := by
  rcases hR.eq_or_lt with rfl | hRpos
  · have hempty : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        3 * (m : ℝ) * κ⁻¹ * 0 < ((actFlipSet x 0 W₀).card : ℝ)} = ∅ := by
      ext W₀
      simp only [Set.mem_ofPred_eq, mul_zero, Set.mem_empty_iff_false, iff_false, not_lt]
      have hcard : actFlipSet x 0 W₀ = ∅ := by
        ext r
        simp only [mem_actFlipSet, Finset.notMem_empty, iff_false]
        rintro ⟨w, hw, hne⟩
        exact hne (by rw [sub_eq_zero.mp (norm_le_zero_iff.mp hw)])
      rw [hcard, Finset.card_empty, Nat.cast_zero]
    rw [hempty, measureReal_empty]
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hempty : {W₀ : Fin 0 → EuclideanSpace ℝ (Fin d) |
        3 * ((0 : ℕ) : ℝ) * κ⁻¹ * R < ((actFlipSet x R W₀).card : ℝ)} = ∅ := by
      ext W₀
      simp [Finset.eq_empty_of_isEmpty (actFlipSet x R W₀)]
    rw [hempty, measureReal_empty]
    positivity
  classical
  set S : Set (EuclideanSpace ℝ (Fin d)) := {w₀ | actChangeEvent x R w₀}
  have hS_meas : MeasurableSet S := measurableSet_actChangeEvent x R
  have hS_ind : Measurable (S.indicator (fun _ ↦ (1 : ℝ))) :=
    (measurable_indicator_const_iff 1).mpr hS_meas
  set p : ℝ := (filterInitMeasure d κ).real S
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_le_one : p ≤ 1 := measureReal_le_one
  have hp_bound : p ≤ 2 * R / (κ * Real.sqrt (2 * Real.pi)) :=
    measureReal_actChangeEvent_le x hκ hRpos.le
  have hS_sub : Measurable (fun w₀ ↦ S.indicator (fun _ ↦ (1 : ℝ)) w₀ - p) := hS_ind.sub_const p
  set Y : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun r W₀ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (W₀ r) - p
  have hindep : iIndepFun Y (weightInitMeasure m d κ) :=
    iIndepFun_eval_comp_weightInitMeasure κ (g := fun _ w₀ ↦ S.indicator (fun _ ↦ (1 : ℝ)) w₀ - p)
      fun _ ↦ hS_sub
  have hY_memLp : ∀ r ∈ Finset.univ, MemLp (Y r) 2 (weightInitMeasure m d κ) := fun r _ ↦
    MemLp.of_bound (hS_sub.comp (measurable_pi_apply r)).aestronglyMeasurable 1
      (ae_of_all _ fun W₀ ↦ by
        by_cases hmem : W₀ r ∈ S
        · simp only [Y, Set.indicator_of_mem hmem, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [Y, Set.indicator_of_notMem hmem, zero_sub, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg hp_nonneg]
          exact hp_le_one)
  have hY_mean : ∀ r ∈ Finset.univ, (weightInitMeasure m d κ)[Y r] = 0 := fun r _ ↦ by
    have hint : ∫ W₀, S.indicator (fun _ ↦ (1 : ℝ)) (W₀ r) ∂(weightInitMeasure m d κ) = p := by
      rw [integral_eval_weightInitMeasure κ r hS_ind.aestronglyMeasurable]
      simp [p, integral_indicator hS_meas, smul_eq_mul]
    have hi_ind : Integrable (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (W₀ r)) (weightInitMeasure m d κ) :=
      Integrable.of_bound (hS_ind.comp (measurable_pi_apply r)).aestronglyMeasurable 1
        (ae_of_all _ fun W₀ ↦ by by_cases h : W₀ r ∈ S <;> simp [h])
    dsimp only [Y]
    rw [integral_sub hi_ind (integrable_const p), integral_const, smul_eq_mul, probReal_univ,
      one_mul, hint, sub_self]
  have hY_le_one : ∀ r ∈ Finset.univ, ∀ᵐ W₀ ∂(weightInitMeasure m d κ), Y r W₀ ≤ (1 : ℝ) :=
    fun r _ ↦ ae_of_all _ fun W₀ ↦ by
      by_cases hmem : W₀ r ∈ S <;> [simp [Y, hmem]; simp [Y, hmem]] <;> linarith
  have hY_sq : ∀ r : Fin m,
      ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ) ≤ 2 * R / (κ * Real.sqrt (2 * Real.pi)) := by
    intro r
    have hLHS : ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ) =
        ∫ w₀, (S.indicator (fun _ ↦ (1 : ℝ)) w₀ - p) ^ 2 ∂filterInitMeasure d κ :=
      integral_eval_weightInitMeasure κ r (hS_sub.pow_const 2).aestronglyMeasurable
    have hvar_le : ∫ w₀, (S.indicator (fun _ ↦ (1 : ℝ)) w₀ - p) ^ 2 ∂filterInitMeasure d κ ≤ p := by
      have hi1 : Integrable (fun w₀ ↦ (S.indicator (fun _ ↦ (1 : ℝ)) w₀) ^ 2)
          (filterInitMeasure d κ) :=
        Integrable.of_bound (hS_ind.pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ fun w₀ ↦ by by_cases h : w₀ ∈ S <;> simp [h])
      have hi2 : Integrable (fun w₀ ↦ S.indicator (fun _ ↦ (1 : ℝ)) w₀) (filterInitMeasure d κ) :=
        Integrable.of_bound hS_ind.aestronglyMeasurable 1
          (ae_of_all _ fun w₀ ↦ by by_cases h : w₀ ∈ S <;> simp [h])
      have hint1 : ∫ w₀, (S.indicator (fun _ ↦ (1 : ℝ)) w₀) ^ 2 ∂filterInitMeasure d κ = p := by
        have hpow : (fun w₀ ↦ (S.indicator (fun _ ↦ (1 : ℝ)) w₀) ^ 2) =
            S.indicator (fun _ ↦ (1 : ℝ)) := by funext w₀; by_cases h : w₀ ∈ S <;> simp [h]
        rw [hpow]; simp [p, integral_indicator hS_meas, smul_eq_mul]
      have hint2 : ∫ w₀, S.indicator (fun _ ↦ (1 : ℝ)) w₀ ∂filterInitMeasure d κ = p := by
        simp [p, integral_indicator hS_meas, smul_eq_mul]
      calc
        ∫ w₀, (S.indicator (fun _ ↦ (1 : ℝ)) w₀ - p) ^ 2 ∂filterInitMeasure d κ
          = ∫ w₀, ((S.indicator (fun _ ↦ (1 : ℝ)) w₀ ^ 2 -
              2 * p * S.indicator (fun _ ↦ (1 : ℝ)) w₀) + p ^ 2) ∂filterInitMeasure d κ :=
              integral_congr_ae (ae_of_all _ fun w₀ ↦ by ring)
        _ = (∫ w₀, (S.indicator (fun _ ↦ (1 : ℝ)) w₀ ^ 2 -
              2 * p * S.indicator (fun _ ↦ (1 : ℝ)) w₀) ∂filterInitMeasure d κ) +
              ∫ _w₀, p ^ 2 ∂filterInitMeasure d κ :=
              integral_add (hi1.sub (hi2.const_mul (2 * p))) (integrable_const (p ^ 2))
        _ = ((∫ w₀, S.indicator (fun _ ↦ (1 : ℝ)) w₀ ^ 2 ∂filterInitMeasure d κ) -
              ∫ w₀, 2 * p * S.indicator (fun _ ↦ (1 : ℝ)) w₀ ∂filterInitMeasure d κ) +
              p ^ 2 := by
              rw [integral_sub hi1 (hi2.const_mul (2 * p)), integral_const, smul_eq_mul,
                probReal_univ, one_mul]
        _ = (p - 2 * p * p) + p ^ 2 := by rw [integral_const_mul, hint1, hint2]
        _ ≤ p := by nlinarith [sq_nonneg p]
    rw [hLHS]; exact hvar_le.trans hp_bound
  set c : ℝ := 2 / Real.sqrt (2 * Real.pi)
  have hsqrt_gt : (2.4 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_three]
  have hc_lt : c < 0.85 := by dsimp [c]; rw [div_lt_iff₀ (by positivity)]; linarith
  set eps : ℝ := (m : ℝ) * (3 - c) * κ⁻¹ * R
  have h3c_nonneg : 0 ≤ 3 - c := by linarith
  have heps_nonneg : 0 ≤ eps := by dsimp [eps]; positivity
  have hbern := hindep.measureReal_sum_ge_le_of_ae_le (s := Finset.univ) (b := 1) (ε := eps)
    hY_memLp hY_mean hY_le_one heps_nonneg
  have hsub : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        3 * (m : ℝ) * κ⁻¹ * R < ((actFlipSet x R W₀).card : ℝ)} ⊆
      {W₀ | eps ≤ ∑ r : Fin m, Y r W₀} := by
    intro W₀ hW₀
    simp only [Set.mem_ofPred_eq] at hW₀ ⊢
    rw [card_actFlipSet_cast] at hW₀
    have hsum_eq : ∑ r : Fin m, Y r W₀ =
        (∑ r : Fin m, S.indicator (fun _ ↦ (1 : ℝ)) (W₀ r)) - (m : ℝ) * p := by
      simp [Y, Finset.sum_sub_distrib]
    have hind_eq : (∑ r : Fin m, S.indicator (fun _ ↦ (1 : ℝ)) (W₀ r)) =
        ∑ r : Fin m, if actChangeEvent x R (W₀ r) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hmem : W₀ r ∈ S
      · have hev : actChangeEvent x R (W₀ r) := hmem; simp [hmem, hev]
      · have hev : ¬ actChangeEvent x R (W₀ r) := hmem; simp [hmem, hev]
    rw [hsum_eq, hind_eq]
    have hmp : (m : ℝ) * p ≤ (m : ℝ) * c * κ⁻¹ * R := calc
      (m : ℝ) * p ≤ (m : ℝ) * (2 * R / (κ * Real.sqrt (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left hp_bound (Nat.cast_nonneg m)
      _ = (m : ℝ) * c * κ⁻¹ * R := by dsimp [c]; ring
    linarith [show eps = 3 * (m : ℝ) * κ⁻¹ * R - (m : ℝ) * c * κ⁻¹ * R by dsimp [eps]; ring]
  have hv_le : ∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ) ≤
      (m : ℝ) * c * κ⁻¹ * R := calc
    ∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ)
      ≤ ∑ _r : Fin m, (2 * R / (κ * Real.sqrt (2 * Real.pi))) :=
        Finset.sum_le_sum fun r _ ↦ hY_sq r
    _ = (m : ℝ) * c * κ⁻¹ * R := by simp [c]; ring
  have hden_le : 2 * ((∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ)) + 1 * eps / 3) ≤
      (m : ℝ) * κ⁻¹ * R * (2 + 4 * c / 3) := by
    have heq : 2 * ((m : ℝ) * c * κ⁻¹ * R + 1 * eps / 3) =
        (m : ℝ) * κ⁻¹ * R * (2 + 4 * c / 3) := by dsimp [eps]; ring
    linarith
  have hc_nonneg : 0 ≤ c := by positivity
  have hmkr : 0 < (m : ℝ) * κ⁻¹ * R := by positivity
  have hnum_ge : (m : ℝ) * κ⁻¹ * R * (2 + 4 * c / 3) ≤ eps ^ 2 / ((m : ℝ) * κ⁻¹ * R) := by
    rw [le_div_iff₀ hmkr]
    have h3c_ge : (2.15 : ℝ) ≤ 3 - c := by linarith
    have h3c_sq : (2.15 : ℝ) ^ 2 ≤ (3 - c) ^ 2 := pow_le_pow_left₀ (by norm_num) h3c_ge 2
    have hcoef : 2 + 4 * c / 3 ≤ (3 - c) ^ 2 := by linarith
    calc
      (m : ℝ) * κ⁻¹ * R * (2 + 4 * c / 3) * ((m : ℝ) * κ⁻¹ * R)
        = ((m : ℝ) * κ⁻¹ * R) ^ 2 * (2 + 4 * c / 3) := by ring
      _ ≤ ((m : ℝ) * κ⁻¹ * R) ^ 2 * (3 - c) ^ 2 :=
          mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
      _ = eps ^ 2 := by dsimp [eps]; ring
  have hexp_le : -eps ^ 2 /
      (2 * ((∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ)) + 1 * eps / 3)) ≤
      -(m : ℝ) * κ⁻¹ * R := by
    have hv_nn : 0 ≤ ∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ) :=
      Finset.sum_nonneg fun r _ ↦ integral_nonneg fun W₀ ↦ sq_nonneg _
    have h3c_pos : 0 < 3 - c := by linarith
    have heps_pos : 0 < eps := by dsimp [eps]; positivity
    have hden_pos : 0 < 2 * ((∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ)) +
        1 * eps / 3) := by linarith
    rw [neg_div, neg_le_iff_add_nonneg]
    have h1 : (m : ℝ) * κ⁻¹ * R ≤
        eps ^ 2 / (2 * ((∑ r : Fin m, ∫ W₀, (Y r W₀) ^ 2 ∂(weightInitMeasure m d κ)) +
          1 * eps / 3)) := by
      rw [le_div_iff₀ hden_pos]
      have h2 := mul_le_mul_of_nonneg_left hden_le hmkr.le
      have h3 : (m : ℝ) * κ⁻¹ * R * ((m : ℝ) * κ⁻¹ * R * (2 + 4 * c / 3)) ≤ eps ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnum_ge hmkr.le
        rwa [mul_div_cancel₀ _ hmkr.ne'] at this
      linarith
    linarith [show -(m : ℝ) * κ⁻¹ * R = -((m : ℝ) * κ⁻¹ * R) by ring]
  exact (measureReal_mono hsub).trans (hbern.trans (Real.exp_le_exp.mpr hexp_le))

/-- **Lemma D.1 (uniform activation flip bound)**: with probability at least
$1 - n p \exp(-m \kappa^{-1} R)$ over Gaussian initialization $\mathbf{W}_0$, every sample
$i \in [n]$ and patch $j \in [p]$ satisfies $|P_{ij}^\perp| \le 3 m \kappa^{-1} R$. -/
theorem prob_forall_card_actFlipSet_le {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    1 - (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) ≤
      (weightInitMeasure m d κ).real
        {W₀ | ∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} := by
  set B : Fin n × Fin p → Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ {W₀ | 3 * (m : ℝ) * κ⁻¹ * R < ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)}
  have hcompl : {W₀ | ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} =
      (⋃ q : Fin n × Fin p, B q)ᶜ := by
    ext W₀
    simp [B, Prod.forall]
  have hmeas_B : ∀ q : Fin n × Fin p, MeasurableSet (B q) := fun q ↦ by
    have hfun_eq : (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
          ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)) =
        fun W₀ ↦ ∑ r : Fin m, ({w₀ | actChangeEvent (X q.1 q.2) R w₀}.indicator
          (fun _ ↦ (1 : ℝ)) (W₀ r)) := by
      funext W₀
      rw [card_actFlipSet_cast]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : actChangeEvent (X q.1 q.2) R (W₀ r) <;> simp [h]
    have hmeas_card : Measurable (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)) := by
      rw [hfun_eq]
      exact Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_indicator_const_iff 1).mpr
          (measurableSet_actChangeEvent (X q.1 q.2) R)).comp (measurable_pi_apply r)
    exact measurableSet_lt measurable_const hmeas_card
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.iUnion hmeas_B)]
  have hunion : (weightInitMeasure m d κ).real (⋃ q : Fin n × Fin p, B q) ≤
      ∑ q : Fin n × Fin p, (weightInitMeasure m d κ).real (B q) :=
    measureReal_iUnion_fintype_le B
  have hsum_le : ∑ q : Fin n × Fin p, (weightInitMeasure m d κ).real (B q) ≤
      (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) := calc
    ∑ q : Fin n × Fin p, (weightInitMeasure m d κ).real (B q)
      ≤ ∑ _q : Fin n × Fin p, Real.exp (-(m : ℝ) * κ⁻¹ * R) :=
        Finset.sum_le_sum fun q _ ↦ prob_card_actFlipSet_gt_le (X q.1 q.2) hκ hR
    _ = (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) := by
        simp [Fintype.card_prod]
  linarith

/-- Width-threshold corollary of Lemma D.1: when $m \ge \kappa R^{-1} \log(n p / \delta)$,
the event $\forall i, j,\; |P_{ij}^\perp| \le 3 m \kappa^{-1} R$ holds with probability at least
$1 - \delta$. -/
theorem prob_forall_card_actFlipSet_le_of_width {n m p d : ℕ} (hn : 0 < n) (hp : 0 < p)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) {κ R δ : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) (hδ : 0 < δ)
    (hm : κ * R⁻¹ * Real.log ((n * p : ℝ) / δ) ≤ m) :
    1 - δ ≤ (weightInitMeasure m d κ).real
      {W₀ | ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} := by
  have hnp : (0 : ℝ) < n * p := by positivity
  have hlog : Real.log ((n * p : ℝ) / δ) ≤ (m : ℝ) * κ⁻¹ * R := by
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg (inv_nonneg.mpr hκ.le) hR.le)
    have hcalc : κ * R⁻¹ * Real.log ((n * p : ℝ) / δ) * (κ⁻¹ * R) =
        Real.log ((n * p : ℝ) / δ) := by field_simp [hκ.ne', hR.ne']
    linarith
  have hexp : (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) ≤ δ := by
    have h1 : (n * p : ℝ) / δ ≤ Real.exp ((m : ℝ) * κ⁻¹ * R) := by
      rw [← Real.exp_log (div_pos hnp hδ)]
      exact Real.exp_le_exp.mpr hlog
    rw [div_le_iff₀ hδ] at h1
    have h2 : Real.exp (-(m : ℝ) * κ⁻¹ * R) = (Real.exp ((m : ℝ) * κ⁻¹ * R))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [mul_comm δ (Real.exp ((m : ℝ) * κ⁻¹ * R))]
  exact (sub_le_sub_left hexp 1).trans (prob_forall_card_actFlipSet_le X hκ hR.le)

end

end Papers.arxiv_2210_16105
