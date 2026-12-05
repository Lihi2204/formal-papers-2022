module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v1,
   https://arxiv.org/abs/2204.11266. Copyright © 2022 Alexander Fominyh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2204_11266.Basic

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Reduction of Discontinuous Systems with Sliding Modes

Formalization of Sections 2 and 3 of Alexander Fominyh, *"On differential inclusions arising from
some discontinuous systems"* (compiled manuscript title: *"A method for solving discontinuous
systems with sliding modes"*, `arXiv:2204.11266v1`) under standard Lean axioms.

## Main declarations

* **Trajectory reconstruction**: `trajectory`, `trajectory_def`, `trajectory_zero`,
  `trajectory_sub_trajectory`, `trajectory_apply_eq`, `trajectory_eq_toSobolevH1On`,
  `lipschitzWith_trajectory`, `continuous_trajectory`, `continuousOn_trajectory`,
  `isContOnInterval_trajectory`, `hasDerivWithinAt_right_trajectory`,
  `hasDerivWithinAt_left_trajectory`, `eq_trajectory_of_piecewiseContOn`.
* **Filippov differential inclusion and support function**: `rowVec`, `rowVec_def`, `rowVec_apply`,
  `inner_rowVec_eq_sum`, `filippovRadius`, `filippovRadius_def`, `filippovRadius_lt`,
  `filippovRadius_ge`, `filippovRadius_nonneg`, `lipschitzWith_filippovRadius`,
  `continuous_filippovRadius`, `filippovCoord`, `filippovCoord_def`, `mem_filippovCoord_iff`,
  `filippovField`, `filippovField_def`, `mem_filippovField_iff`, `isMarchaudMap_filippovField`,
  `supportFun1D_filippovCoord`, `mem_filippovCoord_iff_forall_unit_mul_le`,
  `mem_filippovCoord_iff_forall_sphere_mul_le`.
* **Pointwise inclusion residuals**: `ellCoord`, `ellCoord_def`, `ellCoord_eq_sub_supportFun1D`,
  `hCoord`, `hCoord_def`, `hCoord_nonneg`, `hCoord_eq_sSup_unit`, `hCoord_eq_sSup_sphere`,
  `infDist_filippovCoord_eq_hCoord`, `hCoord_eq_zero_iff`, `lipschitzWith_hCoord`,
  `continuous_hCoord`, `hVec`, `hVec_def`, `hVec_apply`, `hNormSq`, `hNormSq_def`, `norm_sq_hVec`,
  `hNormSq_nonneg`, `hNormSq_eq_zero_iff`, `hVec_eq_zero_iff`, `lipschitzOnWith_hNormSq_bounded`,
  `continuous_hNormSq`.
* **Variational functionals and boundary-value equivalence**: `phiFunctional`,
  `phiFunctional_def`, `omegaSet`, `mem_omegaSet_iff`, `phiFunctional_nonneg`,
  `phiFunctional_eq_zero_iff`, `phiFunctional_eq_zero_iff_supportFun1D`, `phiFunctional_pos_iff`,
  `phiFunctional_pos_iff_notMem_omegaSet`, `chiFunctional`, `chiFunctional_def`,
  `chiFunctional_eq_sum_trajectory`, `chiFunctional_nonneg`, `chiFunctional_eq_zero_iff`,
  `omegaFunctional`, `omegaFunctional_def`, `omegaFunctional_nonneg`,
  `omegaFunctional_eq_zero_iff`, `totalFunctional`, `totalFunctional_def`,
  `totalFunctional_nonneg`, `totalFunctional_eq_zero_iff`, `IsProblem1Sol`, `isProblem1Sol_iff`,
  `IsProblem1Sol.isNonautDiffInclusionSolOn`, `exists_piecewiseContOn_of_isProblem1Sol`,
  `totalFunctional_eq_zero_iff_isProblem1Sol`, `isGlobalMin_totalFunctional_iff_eq_zero`,
  `isGlobalMin_totalFunctional_iff_isProblem1Sol`,
  `exists_isProblem1Sol_and_totalFunctional_eq_zero`.
* **Isolated-zeros regularity on $[0, T]$**: `HasIsolatedZerosOn`, `hasIsolatedZerosOn_def`,
  `hasIsolatedZerosOn_iff`, `HasIsolatedZerosOn.countable_coord_zeroSet`,
  `HasIsolatedZerosOn.countable_zeroSet`, `HasIsolatedZerosOn.ae_ne_zero`,
  `HasIsolatedZerosOn.finite_zeroSet`.

## Source correspondence

* Section 1 (`arXiv:2204.11266v1`): right-hand and left-hand derivative conventions on $[0, T]$
  (`hasDerivWithinAt_right_trajectory`, `hasDerivWithinAt_left_trajectory`).
* Section 2 (`arXiv:2204.11266v1`): Filippov sliding-mode differential inclusion `(8)`, `(9)`,
  `(2.10)` (`filippovCoord`, `filippovField`, `isMarchaudMap_filippovField`) and Problem 1
  (`IsProblem1Sol`, `IsProblem1Sol.isNonautDiffInclusionSolOn`).
* Section 3 (`arXiv:2204.11266v1`): support function formula `supportFun1D_filippovCoord`,
  unit-sphere inclusion characterization (`mem_filippovCoord_iff_forall_unit_mul_le`,
  `mem_filippovCoord_iff_forall_sphere_mul_le`), trajectory reconstruction `(3.11'')`
  (`trajectory`), residuals `(3.12)` (`ellCoord`, `hCoord`, `hVec`, `hNormSq`), Remark 4
  point-to-set distance (`infDist_filippovCoord_eq_hCoord`), functional $\varphi$ and set
  $\Omega$ (`(3.13)`, `(3.133)`: `phiFunctional`, `omegaSet`, `phiFunctional_eq_zero_iff`,
  `phiFunctional_pos_iff`), endpoint functional $\chi$ (`(3.14)`: `chiFunctional`), sliding
  surface functional $\omega$ (`(3.14')`: `omegaFunctional`), total functional $I = \varphi +
  \chi + \omega$ (`(3.15)`: `totalFunctional`), and global-minimum equivalence
  (`totalFunctional_eq_zero_iff_isProblem1Sol`, `isGlobalMin_totalFunctional_iff_eq_zero`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### Private Measure-Theoretic and Analytic Helpers -/

section PrivateHelpers

private lemma piecewiseContOn_aestronglyMeasurable {n : ℕ} {T : ℝ} (z : PiecewiseContOn n T) :
    AEStronglyMeasurable z volume := by
  obtain ⟨D, hD⟩ := z.exists_finset_continuousOn
  have h_ae : (Set.Icc 0 T \ (D : Set ℝ)) =ᵐ[volume] Set.Icc 0 T := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, measure_mono_null (fun t ht ↦ by simp_all)
      (D.finite_toSet.countable.measure_zero volume)⟩
    have hemp : (Set.Icc 0 T \ (D : Set ℝ)) \ Set.Icc 0 T = ∅ := by
      ext t; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun ht ↦ ht.1
    simp [hemp]
  have hz_icc : AEStronglyMeasurable z (volume.restrict (Set.Icc 0 T)) := by
    rw [← Measure.restrict_congr_set h_ae]
    exact hD.aestronglyMeasurable (measurableSet_Icc.diff D.finite_toSet.measurableSet)
  have hind : Set.indicator (Set.Icc 0 T) z = z := by
    funext t; by_cases ht : t ∈ Set.Icc 0 T
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]; exact (z.eq_zero_of_notMem t ht).symm
  rw [← hind]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hz_icc

private lemma piecewiseContOn_intervalIntegrable_all {n : ℕ} {T : ℝ}
    (z : PiecewiseContOn n T) (a b : ℝ) : IntervalIntegrable z volume a b := by
  obtain ⟨C, hC⟩ := z.exists_norm_le
  have hz_meas := piecewiseContOn_aestronglyMeasurable z
  exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hz_meas.restrict C
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t _ ↦ hC t)),
    IntegrableOn.of_bound measure_Ioc_lt_top hz_meas.restrict C
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t _ ↦ hC t))⟩

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma eq_zero_on_Icc_of_integral_eq_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (hf_int : IntervalIntegrable f volume 0 T)
    (hf_right : ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt f (Set.Ico t T) t)
    (hf_left : ContinuousWithinAt f (Set.Ioc 0 T) T)
    (hf_zero : ∫ t in (0 : ℝ)..T, f t = 0) :
    ∀ t ∈ Set.Icc 0 T, f t = 0 := by
  have hae : f =ᵐ[volume.restrict (Set.Icc 0 T)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le ?_ hf_int).mp hf_zero
    exact ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht ↦ hf_nn t (Set.Ioc_subset_Icc_self ht)
  have hex_zero : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Icc 0 T → ∃ τ ∈ Set.Ioo a b, f τ = 0 := by
    intro a b hab hsub; by_contra hnone; push Not at hnone
    have hle := measure_mono (s := Set.Ioo a b) (t := {t | f t ≠ 0})
      (μ := volume.restrict (Set.Icc 0 T)) fun τ hτ ↦ hnone τ hτ
    have hae0 : (volume.restrict (Set.Icc 0 T)) {t | f t ≠ 0} = 0 := ae_iff.mp hae
    rw [hae0, nonpos_iff_eq_zero, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hsub] at hle
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hle
  intro t ht; by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hf_nn t ht) (Ne.symm hne)
  rcases eq_or_lt_of_le ht.2 with htT | htlt
  · rw [htT] at hne hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf_left (f T) hpos
    obtain ⟨τ, hτ, hfτ⟩ := hex_zero (max 0 (T - δ)) T (max_lt hT (sub_lt_self T hδ))
      (fun τ hτ ↦ ⟨(le_max_left 0 _).trans hτ.1.le, hτ.2.le⟩)
    have hlt := hball ⟨lt_of_le_of_lt (le_max_left 0 _) hτ.1, hτ.2.le⟩
      (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [le_max_right 0 (T - δ), hτ.1]⟩)
    rw [hfτ, dist_zero_left, Real.norm_eq_abs, abs_of_pos hpos] at hlt
    exact lt_irrefl _ hlt
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hf_right t ⟨ht.1, htlt⟩) (f t) hpos
    obtain ⟨τ, hτ, hfτ⟩ := hex_zero t (min T (t + δ)) (lt_min htlt (lt_add_of_pos_right t hδ))
      (fun τ hτ ↦ ⟨ht.1.trans hτ.1.le, hτ.2.le.trans (min_le_left T _)⟩)
    have hlt := hball ⟨hτ.1.le, lt_of_lt_of_le hτ.2 (min_le_left T _)⟩
      (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2, min_le_right T (t + δ)], by linarith [hτ.1]⟩)
    rw [hfτ, dist_zero_left, Real.norm_eq_abs, abs_of_pos hpos] at hlt
    exact lt_irrefl _ hlt

end PrivateHelpers

/-! ### Trajectory Reconstruction on $[0, T]$ -/

section TrajectoryReconstruction

/-- Reconstructed state trajectory $x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ from initial state
$x_0 \in \mathbb{R}^n$ and derivative $z : \mathbb{R} \to \mathbb{R}^n$. -/
noncomputable def trajectory {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x₀ + ∫ τ in (0 : ℝ)..t, z τ

/-- Definitional unfolding of `trajectory`. -/
theorem trajectory_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    trajectory x₀ z t = x₀ + ∫ τ in (0 : ℝ)..t, z τ := rfl

/-- Initial condition `trajectory x₀ z 0 = x₀`. -/
@[simp]
theorem trajectory_zero {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin n)) : trajectory x₀ z 0 = x₀ := by
  simp [trajectory_def]

/-- Increment formula `trajectory x₀ z t₂ - trajectory x₀ z t₁ = ∫ τ in t₁..t₂, z τ` for
$z \in P_n[0, T]$. -/
theorem trajectory_sub_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) (t₁ t₂ : ℝ) :
    trajectory x₀ z t₂ - trajectory x₀ z t₁ = ∫ τ in t₁..t₂, z τ := by
  simp only [trajectory_def, add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left
    (piecewiseContOn_intervalIntegrable_all z 0 t₂)
    (piecewiseContOn_intervalIntegrable_all z 0 t₁)

/-- Coordinatewise evaluation `trajectory x₀ z t j = x₀ j + ∫ τ in 0..t, z τ j` for
$z \in P_n[0, T]$. -/
theorem trajectory_apply_eq {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) (t : ℝ) (j : Fin n) :
    trajectory x₀ z t j = x₀ j + ∫ τ in (0 : ℝ)..t, z τ j := by
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have h := congrArg π (trajectory_def x₀ z t)
  rw [map_add, ← π.intervalIntegral_comp_comm (piecewiseContOn_intervalIntegrable_all z 0 t)] at h
  exact h

/-- Agreement on $[0, T]$ between `trajectory x₀ z` and `z.toSobolevH1On x₀`. -/
theorem trajectory_eq_toSobolevH1On {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    trajectory x₀ z t = z.toSobolevH1On x₀ t := by
  rw [z.toSobolevH1On_apply x₀ ht, trajectory_def]

/-- Global Lipschitz continuity of `trajectory x₀ z` when $z \in P_n[0, T]$. -/
theorem lipschitzWith_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) : ∃ K : ℝ≥0, LipschitzWith K (trajectory x₀ z) := by
  obtain ⟨C, hC⟩ := z.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg (z 0)).trans (hC 0)
  refine ⟨⟨C, hC0⟩, LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
  rw [dist_eq_norm, trajectory_sub_trajectory, Real.dist_eq]
  calc ‖∫ τ in t₂..t₁, z τ‖
      ≤ C * |t₁ - t₂| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hC τ
    _ = ↑(⟨C, hC0⟩ : ℝ≥0) * |t₁ - t₂| := rfl

/-- Global continuity of `trajectory x₀ z` when $z \in P_n[0, T]$. -/
theorem continuous_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) : Continuous (trajectory x₀ z) :=
  let ⟨_, hlip⟩ := lipschitzWith_trajectory x₀ z
  hlip.continuous

/-- Continuity of `trajectory x₀ z` on $[0, T]$ when $z \in P_n[0, T]$. -/
theorem continuousOn_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) : ContinuousOn (trajectory x₀ z) (Set.Icc 0 T) :=
  (continuous_trajectory x₀ z).continuousOn

/-- Membership of `trajectory x₀ z` in $C_n[0, T]$ when $z \in P_n[0, T]$. -/
theorem isContOnInterval_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) : IsContOnInterval T (trajectory x₀ z) :=
  (isContOnInterval_iff T _).mpr (continuousOn_trajectory x₀ z)

/-- Right-hand differentiability of `trajectory x₀ z` at every $t \in [0, T)$ with derivative
$z(t)$. -/
theorem hasDerivWithinAt_right_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (trajectory x₀ z) (z t) (Set.Ico t T) t := by
  have hz_ioi : ContinuousWithinAt z (Set.Ioi t) t := by
    have hsub : Set.Ioi t ∩ Set.Iio T ⊆ Set.Ico t T := fun τ hτ ↦ ⟨hτ.1.le, hτ.2⟩
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))).mp
      ((z.continuousWithinAt_right t ht).mono hsub)
  have hint := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici t)
    (piecewiseContOn_intervalIntegrable_all z 0 t)
    (piecewiseContOn_aestronglyMeasurable z).stronglyMeasurableAtFilter hz_ioi
  exact (hint.const_add x₀).mono Set.Ico_subset_Ici_self

/-- Left-hand differentiability of `trajectory x₀ z` at $T$ ($0 < T$) with derivative $z(T)$. -/
theorem hasDerivWithinAt_left_trajectory {n : ℕ} {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (z : PiecewiseContOn n T) (hT : 0 < T) :
    HasDerivWithinAt (trajectory x₀ z) (z T) (Set.Ioc 0 T) T := by
  have hz_iic : ContinuousWithinAt z (Set.Iic T) T := by
    have hsub : Set.Iic T ∩ Set.Ioi 0 ⊆ Set.Ioc 0 T := fun τ hτ ↦ ⟨hτ.2, hτ.1⟩
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Ioi_mem_nhds hT))).mp
      (z.continuousWithinAt_left.mono hsub)
  have hint := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic T)
    (piecewiseContOn_intervalIntegrable_all z 0 T)
    (piecewiseContOn_aestronglyMeasurable z).stronglyMeasurableAtFilter hz_iic
  exact (hint.const_add x₀).mono Set.Ioc_subset_Iic_self

/-- Integral recovery of any continuous curve $x$ on $[0, T]$ having right-hand derivative
$z \in P_n[0, T]$ on $[0, T)$. -/
theorem eq_trajectory_of_piecewiseContOn {n : ℕ} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ContinuousOn x (Set.Icc 0 T)) (z : PiecewiseContOn n T)
    (hz : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (z t) (Set.Ico t T) t) :
    ∀ t ∈ Set.Icc 0 T, x t = trajectory (x 0) z t := by
  refine eq_of_has_deriv_right_eq (f' := fun t ↦ z t) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hx
    (continuousOn_trajectory (x 0) z) (trajectory_zero (x 0) z).symm
  · have hmem : Set.Ico t T ∈ 𝓝[Set.Ici t] t := by
      rw [show Set.Ico t T = Set.Ici t ∩ Set.Iio T by ext τ; simp]
      exact inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2)
    exact (hz t ht).mono_of_mem_nhdsWithin hmem
  · have hmem : Set.Ico t T ∈ 𝓝[Set.Ici t] t := by
      rw [show Set.Ico t T = Set.Ici t ∩ Set.Iio T by ext τ; simp]
      exact inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2)
    exact (hasDerivWithinAt_right_trajectory (x 0) z ht).mono_of_mem_nhdsWithin hmem

end TrajectoryReconstruction

/-! ### Filippov Set-Valued Right-Hand Side and Support Function -/

section FilippovFieldAndSupport

/-- $i$-th row of an $n \times n$ real matrix $A$ viewed as a vector $A_i \in \mathbb{R}^n$. -/
def rowVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ A i j)

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowVec A i = WithLp.toLp 2 (fun j ↦ A i j) := rfl

/-- Coordinate evaluation of `rowVec`. -/
@[simp]
theorem rowVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowVec A i j = A i j := rfl

/-- Matrix-vector row inner product $\langle A_i, x \rangle = \sum_{j=1}^n A_{ij} x_j$. -/
theorem inner_rowVec_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowVec A i) x = ∑ j : Fin n, A i j * x j := by
  simp only [PiLp.inner_apply, rowVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Coordinatewise Filippov radius $r_i(x) = \overline{a}_i |x|$ for $i < m$ and $r_i(x) = 0$
for $m \le i$. -/
noncomputable def filippovRadius {n m : ℕ} (hm : m ≤ n) (aBar : Fin m → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (i : ℕ) < m then
    aBar ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h (Nat.min_eq_left hm).symm)
      (Nat.min_le_left m n)⟩ * l1Norm x
  else 0

/-- Definitional unfolding of `filippovRadius`. -/
theorem filippovRadius_def {n m : ℕ} (hm : m ≤ n) (aBar : Fin m → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    filippovRadius hm aBar i x = if h : (i : ℕ) < m then aBar ⟨i, h⟩ * l1Norm x else 0 := rfl

/-- Evaluation of `filippovRadius` on switched coordinates $i < m$. -/
theorem filippovRadius_lt {n m : ℕ} (hm : m ≤ n) (aBar : Fin m → ℝ) {i : Fin n}
    (hi : (i : ℕ) < m) (x : EuclideanSpace ℝ (Fin n)) :
    filippovRadius hm aBar i x = aBar ⟨i, hi⟩ * l1Norm x := by
  rw [filippovRadius_def, dite_eq_left hi]

/-- Vanishing of `filippovRadius` on unswitched coordinates $m \le i$. -/
theorem filippovRadius_ge {n m : ℕ} (hm : m ≤ n) (aBar : Fin m → ℝ) {i : Fin n}
    (hi : m ≤ (i : ℕ)) (x : EuclideanSpace ℝ (Fin n)) :
    filippovRadius hm aBar i x = 0 := by
  rw [filippovRadius_def, dite_eq_right (not_lt.mpr hi)]

/-- Nonnegativity of `filippovRadius` when $\overline{a}_k \ge 0$ for all $k$. -/
theorem filippovRadius_nonneg {n m : ℕ} (hm : m ≤ n) {aBar : Fin m → ℝ}
    (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ filippovRadius hm aBar i x := by
  rw [filippovRadius_def]
  split_ifs with h
  · exact mul_nonneg (haBar ⟨i, h⟩) (l1Norm_nonneg x)
  · exact le_rfl

/-- Global Lipschitz continuity of `filippovRadius hm aBar i` in $x \in \mathbb{R}^n$. -/
theorem lipschitzWith_filippovRadius {n m : ℕ} (hm : m ≤ n) (aBar : Fin m → ℝ) (i : Fin n) :
    LipschitzWith
      ⟨(if h : (i : ℕ) < m then |aBar ⟨i, h⟩| else 0) * Real.sqrt n,
        mul_nonneg (by split_ifs <;> positivity) (Real.sqrt_nonneg n)⟩
      (filippovRadius hm aBar i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change |filippovRadius hm aBar i x - filippovRadius hm aBar i y| ≤
    ((if h : (i : ℕ) < m then |aBar ⟨i, h⟩| else 0) * Real.sqrt n) * dist x y
  rw [filippovRadius_def, filippovRadius_def]
  split_ifs with h
  · rw [← mul_sub, abs_mul]
    have hl1 := lipschitzWith_l1Norm.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hl1
    calc |aBar ⟨i, h⟩| * |l1Norm x - l1Norm y|
        ≤ |aBar ⟨i, h⟩| * (Real.sqrt n * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)
      _ = (|aBar ⟨i, h⟩| * Real.sqrt n) * dist x y := by rw [dist_eq_norm]; ring
  · simp

/-- Continuity of `filippovRadius hm aBar i` in $x \in \mathbb{R}^n$. -/
theorem continuous_filippovRadius {n m : ℕ} (hm : m ≤ n) (aBar : Fin m → ℝ) (i : Fin n) :
    Continuous (filippovRadius hm aBar i) :=
  (lipschitzWith_filippovRadius hm aBar i).continuous

/-- Coordinatewise Filippov interval
$F_i(x) = [\langle A_i, x \rangle - r_i(x), \langle A_i, x \rangle + r_i(x)]$. -/
noncomputable def filippovCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  Set.Icc (inner ℝ (rowVec A i) x - filippovRadius hm aBar i x)
    (inner ℝ (rowVec A i) x + filippovRadius hm aBar i x)

/-- Definitional unfolding of `filippovCoord`. -/
theorem filippovCoord_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    filippovCoord hm A aBar i x =
      Set.Icc (inner ℝ (rowVec A i) x - filippovRadius hm aBar i x)
        (inner ℝ (rowVec A i) x + filippovRadius hm aBar i x) := rfl

/-- Membership characterization for `filippovCoord`. -/
@[simp, grind =]
theorem mem_filippovCoord_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (v : ℝ) :
    v ∈ filippovCoord hm A aBar i x ↔
      inner ℝ (rowVec A i) x - filippovRadius hm aBar i x ≤ v ∧
      v ≤ inner ℝ (rowVec A i) x + filippovRadius hm aBar i x := Iff.rfl

/-- Set-valued Filippov sliding-mode right-hand side
$F(x) = \{v \in \mathbb{R}^n \mid \forall i,\; v_i \in F_i(x)\}$. -/
noncomputable def filippovField {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ i : Fin n, v i ∈ filippovCoord hm A aBar i x}

/-- Definitional unfolding of `filippovField`. -/
theorem filippovField_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    filippovField hm A aBar x = {v | ∀ i : Fin n, v i ∈ filippovCoord hm A aBar i x} := rfl

/-- Membership characterization for `filippovField`. -/
@[simp, grind =]
theorem mem_filippovField_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ filippovField hm A aBar x ↔ ∀ i : Fin n, v i ∈ filippovCoord hm A aBar i x := Iff.rfl

/-- The Filippov sliding-mode right-hand side `filippovField` is a Marchaud map on
$\mathbb{R}^n$ whenever $\overline{a}_k \ge 0$ for all $k$. -/
theorem isMarchaudMap_filippovField {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) :
    ODE.IsMarchaudMap (filippovField hm A aBar) := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun x ↦ ⟨WithLp.toLp 2 (fun i ↦ inner ℝ (rowVec A i) x), fun i ↦ ?_⟩,
    fun x u hu v hv a b ha hb hab i ↦ convex_Icc _ _ (hu i) (hv i) ha hb hab, ?_, ?_⟩
  · have hr := filippovRadius_nonneg hm haBar i x; exact ⟨by linarith, by linarith⟩
  · rw [ODE.hasClosedGraphSetValued_iff]
    have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.2 ∈ filippovField hm A aBar p.1} = ⋂ i : Fin n,
          ({p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
              inner ℝ (rowVec A i) p.1 - filippovRadius hm aBar i p.1 ≤ p.2 i} ∩
            {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
              p.2 i ≤ inner ℝ (rowVec A i) p.1 + filippovRadius hm aBar i p.1}) := by
      ext p; simp [mem_filippovField_iff, mem_filippovCoord_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        inner ℝ (rowVec A i) p.1) := continuous_const.inner continuous_fst
    have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        filippovRadius hm aBar i p.1) := (continuous_filippovRadius hm aBar i).comp continuous_fst
    have hc3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.2 i) := (EuclideanSpace.proj i).continuous.comp continuous_snd
    exact (isClosed_le (hc1.sub hc2) hc3).inter (isClosed_le hc3 (hc1.add hc2))
  · rw [ODE.isLocallyBoundedSetValued_iff]
    intro x
    let R : ℝ := ‖x‖ + 1
    let M : ℝ := Real.sqrt (∑ i : Fin n, (‖rowVec A i‖ * R +
      (if h : (i : ℕ) < m then aBar ⟨i, h⟩ else 0) * (Real.sqrt n * R)) ^ 2)
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, M, fun y hy v hv ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hy; linarith [norm_sub_norm_le y x]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvi := (mem_filippovField_iff hm A aBar y v).mp hv i
    rw [mem_filippovCoord_iff] at hvi
    have hr_nn : 0 ≤ filippovRadius hm aBar i y := filippovRadius_nonneg hm haBar i y
    have habs_v : |v i| ≤ |inner ℝ (rowVec A i) y| + filippovRadius hm aBar i y := by
      rcases abs_cases (inner ℝ (rowVec A i) y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hinner : |inner ℝ (rowVec A i) y| ≤ ‖rowVec A i‖ * R :=
      (abs_real_inner_le_norm (rowVec A i) y).trans
        (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _))
    have hrad : filippovRadius hm aBar i y ≤
        (if h : (i : ℕ) < m then aBar ⟨i, h⟩ else 0) * (Real.sqrt n * R) := by
      rw [filippovRadius_def]; split_ifs with h
      · exact mul_le_mul_of_nonneg_left ((l1Norm_le_sqrt_mul_norm y).trans
          (mul_le_mul_of_nonneg_left hy_norm (Real.sqrt_nonneg n))) (haBar ⟨i, h⟩)
      · rw [zero_mul]
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2

/-- Closed-form 1D support function
$c(F_i(x), \psi) = \psi \langle A_i, x \rangle + r_i(x) |\psi|$ of `filippovCoord` when
$\overline{a}_k \ge 0$. -/
theorem supportFun1D_filippovCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (ψ : ℝ) :
    supportFun1D (filippovCoord hm A aBar i x) ψ =
      ψ * inner ℝ (rowVec A i) x + filippovRadius hm aBar i x * |ψ| := by
  have hle : inner ℝ (rowVec A i) x - filippovRadius hm aBar i x ≤
      inner ℝ (rowVec A i) x + filippovRadius hm aBar i x := by
    linarith [filippovRadius_nonneg hm haBar i x]
  rw [filippovCoord_def, supportFun1D_Icc hle ψ]; ring

/-- Characterization of coordinatewise inclusion $v \in F_i(x)$ via unit directions $|\psi| = 1$. -/
theorem mem_filippovCoord_iff_forall_unit_mul_le {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ) :
    v ∈ filippovCoord hm A aBar i x ↔
      ∀ ψ : ℝ, |ψ| = 1 → v * ψ ≤ supportFun1D (filippovCoord hm A aBar i x) ψ := by
  have hle : inner ℝ (rowVec A i) x - filippovRadius hm aBar i x ≤
      inner ℝ (rowVec A i) x + filippovRadius hm aBar i x := by
    linarith [filippovRadius_nonneg hm haBar i x]
  exact mem_Icc_iff_forall_unit_mul_le_supportFun1D hle

/-- Characterization of coordinatewise inclusion $v \in F_i(x)$ via the unit sphere $S_1$. -/
theorem mem_filippovCoord_iff_forall_sphere_mul_le {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ) :
    v ∈ filippovCoord hm A aBar i x ↔
      ∀ ψ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        v * ψ 0 ≤ supportFun1D (filippovCoord hm A aBar i x) (ψ 0) := by
  rw [mem_filippovCoord_iff_forall_unit_mul_le hm A haBar]
  refine ⟨fun h ψ hψ ↦ h (ψ 0) (mem_sphere_fin_one_iff.mp hψ), fun h ψ hψ ↦ ?_⟩
  exact h (WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ)) (mem_sphere_fin_one_iff.mpr hψ)

end FilippovFieldAndSupport

/-! ### Pointwise Inclusion Residuals $\ell_i$, $h_i$, and $h^2$ -/

section Residuals

/-- Coordinatewise support excess
$\ell_i(\psi, x, z) = z_i \psi - (\psi \langle A_i, x \rangle + r_i(x) |\psi|)$. -/
noncomputable def ellCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (ψ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  z i * ψ - (ψ * inner ℝ (rowVec A i) x + filippovRadius hm aBar i x * |ψ|)

/-- Definitional unfolding of `ellCoord`. -/
theorem ellCoord_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (ψ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    ellCoord hm A aBar i ψ x z =
      z i * ψ - (ψ * inner ℝ (rowVec A i) x + filippovRadius hm aBar i x * |ψ|) := rfl

/-- Expression of `ellCoord` in terms of `supportFun1D (filippovCoord hm A aBar i x)` when
$\overline{a}_k \ge 0$. -/
theorem ellCoord_eq_sub_supportFun1D {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n) (ψ : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    ellCoord hm A aBar i ψ x z = z i * ψ - supportFun1D (filippovCoord hm A aBar i x) ψ := by
  rw [ellCoord_def, supportFun1D_filippovCoord hm A haBar i x ψ]

/-- Coordinatewise nonnegative residual
$h_i(x, z) = \max\{0, |z_i - \langle A_i, x \rangle| - r_i(x)\}$. -/
noncomputable def hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (|z i - inner ℝ (rowVec A i) x| - filippovRadius hm aBar i x)

/-- Definitional unfolding of `hCoord`. -/
theorem hCoord_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoord hm A aBar i x z =
      max 0 (|z i - inner ℝ (rowVec A i) x| - filippovRadius hm aBar i x) := rfl

/-- Nonnegativity of `hCoord`. -/
theorem hCoord_nonneg {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hCoord hm A aBar i x z :=
  le_max_left 0 _

/-- Variational supremum identity $h_i(x, z) = \sup_{|\psi| = 1} \max\{0, \ell_i(\psi, x, z)\}$.
-/
theorem hCoord_eq_sSup_unit {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoord hm A aBar i x z =
      sSup ((fun ψ : ℝ ↦ max 0 (ellCoord hm A aBar i ψ x z)) '' {ψ : ℝ | |ψ| = 1}) := by
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨?_, ?_⟩
  · rcases le_total 0 (z i - inner ℝ (rowVec A i) x) with hu | hu
    · refine ⟨1, by simp, ?_⟩
      simp only [ellCoord_def, abs_one, mul_one, hCoord_def, abs_of_nonneg hu]; ring_nf
    · refine ⟨-1, by simp, ?_⟩
      simp only [ellCoord_def, abs_neg, abs_one, mul_one, hCoord_def, abs_of_nonpos hu]; ring_nf
  · rintro _ ⟨ψ, hψ, rfl⟩
    have hψ1 : |ψ| = 1 := hψ
    simp only [hCoord_def, ellCoord_def, hψ1, mul_one]
    have hmul : z i * ψ - ψ * inner ℝ (rowVec A i) x ≤ |z i - inner ℝ (rowVec A i) x| := by
      calc z i * ψ - ψ * inner ℝ (rowVec A i) x
          = (z i - inner ℝ (rowVec A i) x) * ψ := by ring
        _ ≤ |(z i - inner ℝ (rowVec A i) x) * ψ| := le_abs_self _
        _ = |z i - inner ℝ (rowVec A i) x| := by rw [abs_mul, hψ1, mul_one]
    exact max_le_max_left 0 (by linarith [hmul])

/-- Unit-sphere supremum identity over $S_1 \subset \mathbb{R}^1$ for `hCoord`. -/
theorem hCoord_eq_sSup_sphere {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoord hm A aBar i x z =
      sSup ((fun ψ : EuclideanSpace ℝ (Fin 1) ↦ max 0 (ellCoord hm A aBar i (ψ 0) x z)) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  rw [hCoord_eq_sSup_unit hm A aBar i x z]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_sphere_fin_one_iff]
  exact ⟨fun ⟨ψ, hψ, hy⟩ ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ψ), hψ, hy⟩,
    fun ⟨ψ, hψ, hy⟩ ↦ ⟨ψ 0, hψ, hy⟩⟩

/-- Geometric distance identity $\mathrm{dist}(z_i, F_i(x)) = h_i(x, z)$ when
$\overline{a}_k \ge 0$. -/
theorem infDist_filippovCoord_eq_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist (z i) (filippovCoord hm A aBar i x) = hCoord hm A aBar i x z := by
  set c : ℝ := inner ℝ (rowVec A i) x
  set r : ℝ := filippovRadius hm aBar i x
  have hr : 0 ≤ r := filippovRadius_nonneg hm haBar i x
  rw [hCoord_def, filippovCoord_def]
  change Metric.infDist (z i) (Set.Icc (c - r) (c + r)) = max 0 (|z i - c| - r)
  rcases lt_or_ge (z i) (c - r) with hlt | hge
  · have hmem : c - r ∈ Set.Icc (c - r) (c + r) := Set.left_mem_Icc.mpr (by linarith)
    have hle : Metric.infDist (z i) (Set.Icc (c - r) (c + r)) ≤ (c - r) - z i := by
      have h0 := Metric.infDist_le_dist_of_mem (x := z i) hmem
      rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at h0
    have hge_dist : (c - r) - z i ≤ Metric.infDist (z i) (Set.Icc (c - r) (c + r)) :=
      (Metric.le_infDist ⟨c - r, hmem⟩).mpr fun w hw ↦ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (lt_of_lt_of_le hlt hw.1)), neg_sub]
        exact sub_le_sub_right hw.1 (z i)
    have habs : |z i - c| = c - z i :=
      (abs_of_neg (sub_neg.mpr (lt_of_lt_of_le hlt (sub_le_self c hr)))).trans (neg_sub _ _)
    rw [le_antisymm hle hge_dist, habs, show c - z i - r = (c - r) - z i by ring,
      max_eq_right (sub_pos.mpr hlt).le]
  · rcases le_or_gt (z i) (c + r) with hle | hgt
    · have hmem : z i ∈ Set.Icc (c - r) (c + r) := ⟨hge, hle⟩
      rw [Metric.infDist_zero_of_mem hmem]
      exact (max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))).symm
    · have hmem : c + r ∈ Set.Icc (c - r) (c + r) := Set.right_mem_Icc.mpr (by linarith)
      have hle : Metric.infDist (z i) (Set.Icc (c - r) (c + r)) ≤ z i - (c + r) := by
        have h0 := Metric.infDist_le_dist_of_mem (x := z i) hmem
        rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at h0
      have hge_dist : z i - (c + r) ≤ Metric.infDist (z i) (Set.Icc (c - r) (c + r)) :=
        (Metric.le_infDist ⟨c + r, hmem⟩).mpr fun w hw ↦ by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hw.2 hgt))]
          exact sub_le_sub_left hw.2 (z i)
      have habs : |z i - c| = z i - c :=
        abs_of_pos (sub_pos.mpr (lt_of_le_of_lt (le_add_of_nonneg_right hr) hgt))
      rw [le_antisymm hle hge_dist, habs, show z i - c - r = z i - (c + r) by ring,
        max_eq_right (sub_pos.mpr hgt).le]

/-- Zero characterization `hCoord hm A aBar i x z = 0 ↔ z i ∈ filippovCoord hm A aBar i x`
when $\overline{a}_k \ge 0$. -/
theorem hCoord_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    hCoord hm A aBar i x z = 0 ↔ z i ∈ filippovCoord hm A aBar i x := by
  have hne : (filippovCoord hm A aBar i x).Nonempty :=
    ⟨inner ℝ (rowVec A i) x, by
      have hr := filippovRadius_nonneg hm haBar i x; exact ⟨by linarith, by linarith⟩⟩
  rw [← infDist_filippovCoord_eq_hCoord hm A haBar i x z, filippovCoord_def]
  exact (isClosed_Icc.mem_iff_infDist_zero (by simpa [filippovCoord_def] using hne)).symm

private lemma hCoord_eq_zero_iff_raw {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoord hm A aBar i x z = 0 ↔ z i ∈ filippovCoord hm A aBar i x := by
  rw [hCoord_def, mem_filippovCoord_iff, max_eq_left_iff, sub_nonpos, abs_le]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- Global Lipschitz continuity of `(x, z) ↦ hCoord hm A aBar i x z` on $\mathbb{R}^n \times
\mathbb{R}^n$. -/
theorem lipschitzWith_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        hCoord hm A aBar i p.1 p.2) := by
  let Kr : ℝ≥0 := ⟨(if h : (i : ℕ) < m then |aBar ⟨i, h⟩| else 0) * Real.sqrt n,
    mul_nonneg (by split_ifs <;> positivity) (Real.sqrt_nonneg n)⟩
  have hKr : LipschitzWith Kr (filippovRadius hm aBar i) := lipschitzWith_filippovRadius hm aBar i
  refine ⟨1 + ‖rowVec A i‖₊ + Kr, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Real.dist_eq, hCoord_def, hCoord_def]
  have habs_diff :
      |(|p.2 i - inner ℝ (rowVec A i) p.1| - |q.2 i - inner ℝ (rowVec A i) q.1|)| ≤
        |p.2 i - q.2 i| + |inner ℝ (rowVec A i) (p.1 - q.1)| := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have htri := abs_sub_abs_le_abs_sub
        (p.2 i - inner ℝ (rowVec A i) p.1) (q.2 i - inner ℝ (rowVec A i) q.1)
      rw [show (p.2 i - inner ℝ (rowVec A i) p.1) - (q.2 i - inner ℝ (rowVec A i) q.1) =
        (p.2 i - q.2 i) - inner ℝ (rowVec A i) (p.1 - q.1) by rw [inner_sub_right]; ring] at htri
      exact htri.trans (abs_sub _ _)
    · have htri := abs_sub_abs_le_abs_sub
        (q.2 i - inner ℝ (rowVec A i) q.1) (p.2 i - inner ℝ (rowVec A i) p.1)
      rw [show (q.2 i - inner ℝ (rowVec A i) q.1) - (p.2 i - inner ℝ (rowVec A i) p.1) =
        -(p.2 i - q.2 i) + inner ℝ (rowVec A i) (p.1 - q.1) by rw [inner_sub_right]; ring] at htri
      have htri2 := htri.trans (abs_add_le _ _)
      rwa [abs_neg] at htri2
  have hz_le : |p.2 i - q.2 i| ≤ dist p q := by
    have hp2 : |(p.2 - q.2) i| ≤ ‖p.2 - q.2‖ := PiLp.norm_apply_le (p.2 - q.2) i
    rw [PiLp.sub_apply] at hp2; exact hp2.trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  have hinn_le : |inner ℝ (rowVec A i) (p.1 - q.1)| ≤ ‖rowVec A i‖ * dist p q :=
    (abs_real_inner_le_norm (rowVec A i) (p.1 - q.1)).trans
      (mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) (dist p.2 q.2)) (norm_nonneg _))
  have hrad_le : |filippovRadius hm aBar i p.1 - filippovRadius hm aBar i q.1| ≤
      (Kr : ℝ) * dist p q := by
    have hr := hKr.dist_le_mul p.1 q.1; rw [Real.dist_eq] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) (dist p.2 q.2)) Kr.2)
  have hsub_diff :
      |(|p.2 i - inner ℝ (rowVec A i) p.1| - filippovRadius hm aBar i p.1) -
        (|q.2 i - inner ℝ (rowVec A i) q.1| - filippovRadius hm aBar i q.1)| ≤
        ((1 + ‖rowVec A i‖₊ + Kr : ℝ≥0) : ℝ) * dist p q := by
    rw [show (|p.2 i - inner ℝ (rowVec A i) p.1| - filippovRadius hm aBar i p.1) -
        (|q.2 i - inner ℝ (rowVec A i) q.1| - filippovRadius hm aBar i q.1) =
      (|p.2 i - inner ℝ (rowVec A i) p.1| - |q.2 i - inner ℝ (rowVec A i) q.1|) -
        (filippovRadius hm aBar i p.1 - filippovRadius hm aBar i q.1) by ring]
    calc |(|p.2 i - inner ℝ (rowVec A i) p.1| - |q.2 i - inner ℝ (rowVec A i) q.1|) -
          (filippovRadius hm aBar i p.1 - filippovRadius hm aBar i q.1)|
        ≤ |(|p.2 i - inner ℝ (rowVec A i) p.1| - |q.2 i - inner ℝ (rowVec A i) q.1|)| +
            |filippovRadius hm aBar i p.1 - filippovRadius hm aBar i q.1| := abs_sub _ _
      _ ≤ (dist p q + ‖rowVec A i‖ * dist p q) + (Kr : ℝ) * dist p q :=
            add_le_add (habs_diff.trans (add_le_add hz_le hinn_le)) hrad_le
      _ = ((1 + ‖rowVec A i‖₊ + Kr : ℝ≥0) : ℝ) * dist p q := by
            simp only [NNReal.coe_add, NNReal.coe_one, coe_nnNorm]; ring
  exact (abs_max_zero_sub_max_zero_le _ _).trans hsub_diff

/-- Continuity of `(x, z) ↦ hCoord hm A aBar i x z` on $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem continuous_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hCoord hm A aBar i p.1 p.2) :=
  let ⟨_, hlip⟩ := lipschitzWith_hCoord hm A aBar i
  hlip.continuous

/-- Residual vector $h(x, z) = (h_1(x, z), \dots, h_n(x, z))' \in \mathbb{R}^n$. -/
noncomputable def hVec {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ hCoord hm A aBar i x z)

/-- Definitional unfolding of `hVec`. -/
theorem hVec_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    hVec hm A aBar x z = WithLp.toLp 2 (fun i ↦ hCoord hm A aBar i x z) := rfl

/-- Coordinate evaluation of `hVec`. -/
@[simp]
theorem hVec_apply {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hVec hm A aBar x z i = hCoord hm A aBar i x z := rfl

/-- Squared Euclidean residual $h^2(x, z) = \sum_{i=1}^n h_i(x, z)^2$. -/
noncomputable def hNormSq {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, hCoord hm A aBar i x z ^ 2

/-- Definitional unfolding of `hNormSq`. -/
theorem hNormSq_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    hNormSq hm A aBar x z = ∑ i : Fin n, hCoord hm A aBar i x z ^ 2 := rfl

/-- Identification `‖hVec hm A aBar x z‖ ^ 2 = hNormSq hm A aBar x z`. -/
theorem norm_sq_hVec {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    ‖hVec hm A aBar x z‖ ^ 2 = hNormSq hm A aBar x z := by
  rw [EuclideanSpace.norm_sq_eq]; simp [hNormSq_def, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `hNormSq`. -/
theorem hNormSq_nonneg {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hNormSq hm A aBar x z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero characterization `hNormSq hm A aBar x z = 0 ↔ z ∈ filippovField hm A aBar x`. -/
theorem hNormSq_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    hNormSq hm A aBar x z = 0 ↔ z ∈ filippovField hm A aBar x := by
  rw [hNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    mem_filippovField_iff]
  simp [hCoord_eq_zero_iff_raw]

/-- Zero characterization `hVec hm A aBar x z = 0 ↔ z ∈ filippovField hm A aBar x`. -/
theorem hVec_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    hVec hm A aBar x z = 0 ↔ z ∈ filippovField hm A aBar x := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖hVec hm A aBar x z‖), norm_sq_hVec,
    hNormSq_eq_zero_iff]

/-- Lipschitz continuity of `(x, z) ↦ hNormSq hm A aBar x z` on any bounded subset $S \subset
\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem lipschitzOnWith_hNormSq_bounded {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hS : Bornology.IsBounded S) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        hNormSq hm A aBar p.1 p.2) S := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  choose Ki hKi using fun i : Fin n ↦ lipschitzWith_hCoord hm A aBar i
  let Mi : Fin n → ℝ := fun i ↦ (Ki i : ℝ) * max R 0 + hCoord hm A aBar i 0 0
  have hMi_nn : ∀ i, 0 ≤ Mi i := fun i ↦
    add_nonneg (mul_nonneg (NNReal.coe_nonneg (Ki i)) (le_max_right R 0))
      (hCoord_nonneg hm A aBar i 0 0)
  have hbound : ∀ i, ∀ p ∈ S, hCoord hm A aBar i p.1 p.2 ≤ Mi i := by
    intro i p hp
    have hdist := (hKi i).dist_le_mul p 0
    change |hCoord hm A aBar i p.1 p.2 - hCoord hm A aBar i 0 0| ≤ (Ki i : ℝ) * dist p 0 at hdist
    rw [dist_zero_right, abs_sub_le_iff] at hdist
    have hmul : (Ki i : ℝ) * ‖p‖ ≤ (Ki i : ℝ) * max R 0 :=
      mul_le_mul_of_nonneg_left ((hR p hp).trans (le_max_left R 0)) (NNReal.coe_nonneg (Ki i))
    linarith [hdist.1]
  let KiSq : Fin n → ℝ≥0 := fun i ↦
    ⟨2 * Mi i * (Ki i : ℝ),
      mul_nonneg (mul_nonneg zero_le_two (hMi_nn i)) (NNReal.coe_nonneg (Ki i))⟩
  let K : ℝ≥0 := ∑ i : Fin n, KiSq i
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_⟩
  rw [Real.dist_eq, hNormSq_def, hNormSq_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      |hCoord hm A aBar i p.1 p.2 ^ 2 - hCoord hm A aBar i q.1 q.2 ^ 2| ≤
        (KiSq i : ℝ) * dist p q := by
    intro i
    have hsum_le : |hCoord hm A aBar i p.1 p.2 + hCoord hm A aBar i q.1 q.2| ≤ 2 * Mi i := by
      rw [abs_of_nonneg (add_nonneg (hCoord_nonneg _ _ _ _ _ _) (hCoord_nonneg _ _ _ _ _ _))]
      linarith [hbound i p hp, hbound i q hq]
    have hdiff_le : |hCoord hm A aBar i p.1 p.2 - hCoord hm A aBar i q.1 q.2| ≤
        (Ki i : ℝ) * dist p q := by
      simpa [Real.dist_eq] using (hKi i).dist_le_mul p q
    calc |hCoord hm A aBar i p.1 p.2 ^ 2 - hCoord hm A aBar i q.1 q.2 ^ 2|
        = |hCoord hm A aBar i p.1 p.2 + hCoord hm A aBar i q.1 q.2| *
            |hCoord hm A aBar i p.1 p.2 - hCoord hm A aBar i q.1 q.2| := by rw [← abs_mul]; ring_nf
      _ ≤ (2 * Mi i) * ((Ki i : ℝ) * dist p q) :=
          mul_le_mul hsum_le hdiff_le (abs_nonneg _) (mul_nonneg zero_le_two (hMi_nn i))
      _ = (KiSq i : ℝ) * dist p q := by change _ = (2 * Mi i * (Ki i : ℝ)) * dist p q; ring
  calc |∑ i : Fin n, (hCoord hm A aBar i p.1 p.2 ^ 2 - hCoord hm A aBar i q.1 q.2 ^ 2)|
      ≤ ∑ i : Fin n, |hCoord hm A aBar i p.1 p.2 ^ 2 - hCoord hm A aBar i q.1 q.2 ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (KiSq i : ℝ) * dist p q := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (K : ℝ) * dist p q := by rw [← Finset.sum_mul, ← NNReal.coe_sum]

/-- Continuity of `(x, z) ↦ hNormSq hm A aBar x z` on $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem continuous_hNormSq {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hNormSq hm A aBar p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p
  obtain ⟨_, hlip⟩ :=
    lipschitzOnWith_hNormSq_bounded hm A aBar (Metric.isBounded_ball (x := p) (r := 1))
  exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds p zero_lt_one)

end Residuals

/-! ### Variational Functionals $\varphi, \chi, \omega, I$ and Problem 1 Equivalence -/

section VariationalFunctionals

private lemma intervalIntegrable_comp_trajectory {n : ℕ} {T : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ F (trajectory x₀ z t, z t)) volume a b := by
  have hmeas : AEStronglyMeasurable (fun t ↦ F (trajectory x₀ z t, z t)) volume :=
    hF.comp_aestronglyMeasurable
      ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk
        (piecewiseContOn_aestronglyMeasurable z))
  obtain ⟨Cx, hCx⟩ := (isCompact_uIcc.image (continuous_trajectory x₀ z)).isBounded.exists_norm_le
  obtain ⟨Cz, hCz⟩ := z.exists_norm_le
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 (max Cx 0)).prod
    (isCompact_closedBall 0 (max Cz 0)) |>.image hF).isBounded.exists_norm_le
  have hbdd : ∀ t ∈ Set.uIcc a b, ‖F (trajectory x₀ z t, z t)‖ ≤ M := fun t ht ↦
    hM _ ⟨(trajectory x₀ z t, z t), ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hCx _ ⟨t, ht, rfl⟩).trans (le_max_left Cx 0), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hCz t).trans (le_max_left Cz 0)⟩, rfl⟩
  exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict M
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦
          hbdd t (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc ht))),
    IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict M
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦
          hbdd t (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc' ht)))⟩

/-- Differential inclusion penalty functional
$\varphi(z) = \frac{1}{2} \int_0^T h^2(x(t), z(t))\,dt$. -/
noncomputable def phiFunctional {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, hNormSq hm A aBar (trajectory x₀ z t) (z t)

/-- Definitional unfolding of `phiFunctional`. -/
theorem phiFunctional_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    phiFunctional hm A aBar x₀ T z =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, hNormSq hm A aBar (trajectory x₀ z t) (z t) := rfl

/-- Zero set $\Omega = \{z \in P_n[0, T] \mid \varphi(z) = 0\}$ of admissible differential inclusion
derivatives. -/
def omegaSet {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) : Set (PiecewiseContOn n T) :=
  {z | phiFunctional hm A aBar x₀ T z = 0}

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =]
theorem mem_omegaSet_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    z ∈ omegaSet hm A aBar x₀ T ↔ phiFunctional hm A aBar x₀ T z = 0 := Iff.rfl

/-- Nonnegativity of `phiFunctional` on $[0, T]$ ($0 \le T$). -/
theorem phiFunctional_nonneg {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    (z : PiecewiseContOn n T) : 0 ≤ phiFunctional hm A aBar x₀ T z :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT fun t _ ↦ hNormSq_nonneg hm A aBar _ _)

/-- Exact vanishing characterization of `phiFunctional` on $[0, T]$ ($0 < T$):
$\varphi(z) = 0 \iff \forall t \in [0, T],\; z(t) \in F(x(t))$. -/
theorem phiFunctional_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T)
    (z : PiecewiseContOn n T) :
    phiFunctional hm A aBar x₀ T z = 0 ↔
      ∀ t ∈ Set.Icc 0 T, z t ∈ filippovField hm A aBar (trajectory x₀ z t) := by
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ hNormSq hm A aBar p.1 p.2
  change (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, F (trajectory x₀ z t, z t) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (by norm_num)]
  have hf_cont : Continuous F := continuous_hNormSq hm A aBar
  have hf_int : IntervalIntegrable (fun t ↦ F (trajectory x₀ z t, z t)) volume 0 T :=
    intervalIntegrable_comp_trajectory x₀ z hf_cont 0 T
  have hx_cont := continuous_trajectory x₀ z
  constructor
  · intro hint t ht
    have hzero := eq_zero_on_Icc_of_integral_eq_zero hT
      (fun τ _ ↦ hNormSq_nonneg hm A aBar _ _) hf_int
      (fun τ hτ ↦ hf_cont.continuousAt.comp_continuousWithinAt
        (hx_cont.continuousAt.continuousWithinAt.prodMk (z.continuousWithinAt_right τ hτ)))
      (hf_cont.continuousAt.comp_continuousWithinAt
        (hx_cont.continuousAt.continuousWithinAt.prodMk z.continuousWithinAt_left))
      hint t ht
    exact (hNormSq_eq_zero_iff hm A aBar (trajectory x₀ z t) (z t)).mp hzero
  · intro hmem
    have hzero : ∀ t ∈ Set.Icc 0 T, F (trajectory x₀ z t, z t) = 0 :=
      fun t ht ↦ (hNormSq_eq_zero_iff hm A aBar (trajectory x₀ z t) (z t)).mpr (hmem t ht)
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → F (trajectory x₀ z t, z t) = 0 := by
      rw [Set.uIoc_of_le hT.le]
      exact Eventually.of_forall fun t ht ↦ hzero t (Set.Ioc_subset_Icc_self ht)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Support-function form of `phiFunctional_eq_zero_iff` when $\overline{a}_k \ge 0$ and
$0 < T$. -/
theorem phiFunctional_eq_zero_iff_supportFun1D {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T) (z : PiecewiseContOn n T) :
    phiFunctional hm A aBar x₀ T z = 0 ↔
      ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, ∀ ψ : ℝ, |ψ| = 1 →
        z t i * ψ ≤ supportFun1D (filippovCoord hm A aBar i (trajectory x₀ z t)) ψ := by
  rw [phiFunctional_eq_zero_iff hm A aBar x₀ hT z]
  refine ⟨fun h t ht i ψ hψ ↦
      (mem_filippovCoord_iff_forall_unit_mul_le hm A haBar i _ _).mp
        ((mem_filippovField_iff hm A aBar _ _).mp (h t ht) i) ψ hψ,
    fun h t ht ↦ (mem_filippovField_iff hm A aBar _ _).mpr fun i ↦
      (mem_filippovCoord_iff_forall_unit_mul_le hm A haBar i _ _).mpr (h t ht i)⟩

/-- Strict positivity characterization of `phiFunctional` when $z \notin \Omega$ ($0 < T$). -/
theorem phiFunctional_pos_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T)
    (z : PiecewiseContOn n T) :
    0 < phiFunctional hm A aBar x₀ T z ↔
      ¬ (∀ t ∈ Set.Icc 0 T, z t ∈ filippovField hm A aBar (trajectory x₀ z t)) := by
  rw [← phiFunctional_eq_zero_iff hm A aBar x₀ hT z]
  have hnn := phiFunctional_nonneg hm A aBar x₀ hT.le z
  exact ⟨fun hpos heq ↦ lt_irrefl 0 (heq ▸ hpos), fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- Strict positivity characterization `0 < phiFunctional ... ↔ z ∉ omegaSet ...` when
$0 < T$. -/
theorem phiFunctional_pos_iff_notMem_omegaSet {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {T : ℝ} (hT : 0 < T) (z : PiecewiseContOn n T) :
    0 < phiFunctional hm A aBar x₀ T z ↔ z ∉ omegaSet hm A aBar x₀ T := by
  rw [mem_omegaSet_iff]
  have hnn := phiFunctional_nonneg hm A aBar x₀ hT.le z
  exact ⟨fun hpos heq ↦ lt_irrefl 0 (heq ▸ hpos), fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- Right-endpoint boundary penalty functional
$\chi(z) = \frac{1}{2} \sum_{j \in J} \left(x_{0,j} + \int_0^T z_j(t)\,dt - x_{T,j}\right)^2$.
-/
noncomputable def chiFunctional {n : ℕ} (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) ^ 2

/-- Definitional unfolding of `chiFunctional`. -/
theorem chiFunctional_def {n : ℕ} (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    chiFunctional x₀ xT J T z =
      (1 / 2 : ℝ) * ∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..T, z t j) - xT j) ^ 2 := rfl

/-- Expression of `chiFunctional` in terms of `trajectory x₀ z T`. -/
theorem chiFunctional_eq_sum_trajectory {n : ℕ} (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    chiFunctional x₀ xT J T z = (1 / 2 : ℝ) * ∑ j ∈ J, (trajectory x₀ z T j - xT j) ^ 2 := by
  rw [chiFunctional_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [trajectory_apply_eq]

/-- Nonnegativity of `chiFunctional`. -/
theorem chiFunctional_nonneg {n : ℕ} (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    0 ≤ chiFunctional x₀ xT J T z :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact vanishing characterization of `chiFunctional`:
$\chi(z) = 0 \iff \forall j \in J,\; x_j(T) = x_{T,j}$. -/
theorem chiFunctional_eq_zero_iff {n : ℕ} (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) (T : ℝ) (z : PiecewiseContOn n T) :
    chiFunctional x₀ xT J T z = 0 ↔ ∀ j ∈ J, trajectory x₀ z T j = xT j := by
  rw [chiFunctional_eq_sum_trajectory, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Discontinuity-surface penalty functional
$\omega(z, c) = \frac{1}{2} \int_0^T \|s(x(t), c)\|^2\,dt$. -/
noncomputable def omegaFunctional {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖s (trajectory x₀ z t) c‖ ^ 2

/-- Definitional unfolding of `omegaFunctional`. -/
theorem omegaFunctional_def {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    omegaFunctional x₀ s T z c =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖s (trajectory x₀ z t) c‖ ^ 2 := rfl

/-- Nonnegativity of `omegaFunctional` on $[0, T]$ ($0 \le T$). -/
theorem omegaFunctional_nonneg {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 ≤ T) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    0 ≤ omegaFunctional x₀ s T z c :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-- Exact vanishing characterization of `omegaFunctional` on $[0, T]$ ($0 < T$) when
$x \mapsto s(x, c)$ is continuous:
$\omega(z, c) = 0 \iff \forall t \in [0, T],\; s(x(t), c) = 0$. -/
theorem omegaFunctional_eq_zero_iff {n m l : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 < T) {c : EuclideanSpace ℝ (Fin l)}
    (hs : Continuous (fun x ↦ s x c)) (z : PiecewiseContOn n T) :
    omegaFunctional x₀ s T z c = 0 ↔ ∀ t ∈ Set.Icc 0 T, s (trajectory x₀ z t) c = 0 := by
  rw [omegaFunctional_def, mul_eq_zero, or_iff_right (by norm_num)]
  let f : ℝ → ℝ := fun t ↦ ‖s (trajectory x₀ z t) c‖ ^ 2
  have hf_cont : Continuous f := (hs.comp (continuous_trajectory x₀ z)).norm.pow 2
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hf_cont.intervalIntegrable 0 T),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  constructor
  · intro hae t ht
    have heq := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae hf_cont.continuousOn continuousOn_const
    have hft : ‖s (trajectory x₀ z t) c‖ ^ 2 = 0 := heq ht
    simpa [sq_eq_zero_iff, norm_eq_zero] using hft
  · intro hs0
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
    change ‖s (trajectory x₀ z t) c‖ ^ 2 = (0 : ℝ); rw [hs0 t ht]; simp

/-- Total variational functional $I(z, c) = \varphi(z) + \chi(z) + \omega(z, c)$ on
$P_n[0, T] \times \mathbb{R}^\ell$. -/
noncomputable def totalFunctional {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) : ℝ :=
  phiFunctional hm A aBar x₀ T z + chiFunctional x₀ xT J T z + omegaFunctional x₀ s T z c

/-- Definitional unfolding of `totalFunctional`. -/
theorem totalFunctional_def {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    totalFunctional hm A aBar x₀ xT J s T z c =
      phiFunctional hm A aBar x₀ T z + chiFunctional x₀ xT J T z +
        omegaFunctional x₀ s T z c := rfl

/-- Nonnegativity of `totalFunctional` on $[0, T]$ ($0 \le T$). -/
theorem totalFunctional_nonneg {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 ≤ T) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    0 ≤ totalFunctional hm A aBar x₀ xT J s T z c :=
  add_nonneg
    (add_nonneg (phiFunctional_nonneg hm A aBar x₀ hT z) (chiFunctional_nonneg x₀ xT J T z))
    (omegaFunctional_nonneg x₀ s hT z c)

/-- Decomposition of $I(z, c) = 0$ into $\varphi(z) = 0 \land \chi(z) = 0 \land \omega(z, c) = 0$
when $0 \le T$. -/
theorem totalFunctional_eq_zero_iff {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 ≤ T) (z : PiecewiseContOn n T) (c : EuclideanSpace ℝ (Fin l)) :
    totalFunctional hm A aBar x₀ xT J s T z c = 0 ↔
      phiFunctional hm A aBar x₀ T z = 0 ∧
      chiFunctional x₀ xT J T z = 0 ∧
      omegaFunctional x₀ s T z c = 0 := by
  have h1 := phiFunctional_nonneg hm A aBar x₀ hT z
  have h2 := chiFunctional_nonneg x₀ xT J T z
  have h3 := omegaFunctional_nonneg x₀ s hT z c
  rw [totalFunctional_def, add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2, and_assoc]

/-- Solution predicate for the sliding-mode boundary-value differential inclusion problem on
$[0, T]$: $x \in C_n[0, T]$, $x(0) = x_0$, $x_j(T) = x_{T,j}$ for $j \in J$, $s(x(t), c) = 0$ on
$[0, T]$, and $x$ admits a piecewise continuous derivative $z \in P_n[0, T]$ (right-hand on
$[0, T)$, left-hand at $T$) satisfying $z(t) \in F(x(t))$ on $[0, T]$. -/
def IsProblem1Sol {n m l : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin l)) : Prop :=
  IsContOnInterval T x ∧ x 0 = x₀ ∧ (∀ j ∈ J, x T j = xT j) ∧
  (∀ t ∈ Set.Icc 0 T, s (x t) c = 0) ∧
  ∃ z : PiecewiseContOn n T,
    (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (z t) (Set.Ico t T) t) ∧
    HasDerivWithinAt x (z T) (Set.Ioc 0 T) T ∧
    ∀ t ∈ Set.Icc 0 T, z t ∈ filippovField hm A aBar (x t)

/-- Characterization of `IsProblem1Sol`. -/
@[simp, grind =]
theorem isProblem1Sol_iff {n m l : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin l)) :
    IsProblem1Sol hm A aBar x₀ xT J s T x c ↔
      IsContOnInterval T x ∧ x 0 = x₀ ∧ (∀ j ∈ J, x T j = xT j) ∧
      (∀ t ∈ Set.Icc 0 T, s (x t) c = 0) ∧
      ∃ z : PiecewiseContOn n T,
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (z t) (Set.Ico t T) t) ∧
        HasDerivWithinAt x (z T) (Set.Ioc 0 T) T ∧
        ∀ t ∈ Set.Icc 0 T, z t ∈ filippovField hm A aBar (x t) :=
  Iff.rfl

/-- Every solution `(x, c)` of `IsProblem1Sol` yields a finite-horizon Bochner-integral solution
`ODE.IsNonautDiffInclusionSolOn` of $\dot{x}(t) \in F(x(t))$ on $[0, T]$. -/
theorem IsProblem1Sol.isNonautDiffInclusionSolOn {n m l : ℕ} {hm : m ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {aBar : Fin m → ℝ}
    {x₀ xT : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin n)}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin l)}
    (hsol : IsProblem1Sol hm A aBar x₀ xT J s T x c) :
    ODE.IsNonautDiffInclusionSolOn (fun _ y ↦ filippovField hm A aBar y) 0 T x := by
  obtain ⟨hx_cont, _, _, _, z, hz_right, _, hz_mem⟩ := hsol
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  refine ⟨z, z.intervalIntegrable, fun t ht ↦ ?_,
    ae_restrict_of_forall_mem measurableSet_Icc hz_mem⟩
  rw [eq_trajectory_of_piecewiseContOn ((isContOnInterval_iff T x).mp hx_cont) z hz_right t ht,
    trajectory_def]

/-- Recovery of a piecewise continuous derivative $z \in P_n[0, T]$ with $I(z, c) = 0$ from any
solution `(x, c)` of `IsProblem1Sol` ($0 < T$). -/
theorem exists_piecewiseContOn_of_isProblem1Sol {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 < T) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin l)} (hs : Continuous (fun y ↦ s y c))
    (hsol : IsProblem1Sol hm A aBar x₀ xT J s T x c) :
    ∃ z : PiecewiseContOn n T,
      (∀ t ∈ Set.Icc 0 T, x t = trajectory x₀ z t) ∧
      totalFunctional hm A aBar x₀ xT J s T z c = 0 := by
  obtain ⟨hx_cont, hx0, hxT, hxs, z, hz_right, _, hz_mem⟩ := hsol
  have hx_eq : ∀ t ∈ Set.Icc 0 T, x t = trajectory x₀ z t := fun t ht ↦ by
    have h :=
      eq_trajectory_of_piecewiseContOn ((isContOnInterval_iff T x).mp hx_cont) z hz_right t ht
    rwa [hx0] at h
  refine ⟨z, hx_eq, (totalFunctional_eq_zero_iff hm A aBar x₀ xT J s hT.le z c).mpr ⟨?_, ?_, ?_⟩⟩
  · refine (phiFunctional_eq_zero_iff hm A aBar x₀ hT z).mpr fun t ht ↦ ?_
    rw [← hx_eq t ht]; exact hz_mem t ht
  · refine (chiFunctional_eq_zero_iff x₀ xT J T z).mpr fun j hj ↦ ?_
    rw [← hx_eq T ⟨hT.le, le_rfl⟩]; exact hxT j hj
  · refine (omegaFunctional_eq_zero_iff x₀ s hT hs z).mpr fun t ht ↦ ?_
    rw [← hx_eq t ht]; exact hxs t ht

/-- Fundamental variational equivalence: $I(z, c) = 0 \iff (\mathrm{trajectory}(x_0, z), c)$ is a
solution of the sliding-mode boundary-value problem ($0 < T$). -/
theorem totalFunctional_eq_zero_iff_isProblem1Sol {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 < T) {c : EuclideanSpace ℝ (Fin l)}
    (hs : Continuous (fun x ↦ s x c)) (z : PiecewiseContOn n T) :
    totalFunctional hm A aBar x₀ xT J s T z c = 0 ↔
      IsProblem1Sol hm A aBar x₀ xT J s T (trajectory x₀ z) c := by
  constructor
  · intro hI
    obtain ⟨hphi, hchi, homega⟩ :=
      (totalFunctional_eq_zero_iff hm A aBar x₀ xT J s hT.le z c).mp hI
    refine ⟨isContOnInterval_trajectory x₀ z, trajectory_zero x₀ z,
      (chiFunctional_eq_zero_iff x₀ xT J T z).mp hchi,
      (omegaFunctional_eq_zero_iff x₀ s hT hs z).mp homega,
      z, fun t ht ↦ hasDerivWithinAt_right_trajectory x₀ z ht,
      hasDerivWithinAt_left_trajectory x₀ z hT,
      (phiFunctional_eq_zero_iff hm A aBar x₀ hT z).mp hphi⟩
  · rintro ⟨_, _, hJ, hs0, z', hz'_right, hz'_left, hz'_mem⟩
    have hz_eq : ∀ t ∈ Set.Icc 0 T, z t = z' t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with htT | hlt
      · rw [htT]
        have hu : UniqueDiffWithinAt ℝ (Set.Ioc 0 T) T := by
          rw [show Set.Ioc 0 T = Set.Iic T ∩ Set.Ioi 0 by
            ext τ; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
            exact and_comm]
          exact (uniqueDiffWithinAt_Iic T).inter (Ioi_mem_nhds hT)
        exact ((hasDerivWithinAt_left_trajectory x₀ z hT).derivWithin hu).symm.trans
          (hz'_left.derivWithin hu)
      · have ht_ico : t ∈ Set.Ico 0 T := ⟨ht.1, hlt⟩
        have hu : UniqueDiffWithinAt ℝ (Set.Ico t T) t := by
          rw [show Set.Ico t T = Set.Ici t ∩ Set.Iio T by ext τ; simp]
          exact (uniqueDiffWithinAt_Ici t).inter (Iio_mem_nhds hlt)
        exact ((hasDerivWithinAt_right_trajectory x₀ z ht_ico).derivWithin hu).symm.trans
          ((hz'_right t ht_ico).derivWithin hu)
    refine (totalFunctional_eq_zero_iff hm A aBar x₀ xT J s hT.le z c).mpr ⟨?_, ?_, ?_⟩
    · refine (phiFunctional_eq_zero_iff hm A aBar x₀ hT z).mpr fun t ht ↦ ?_
      rw [hz_eq t ht]; exact hz'_mem t ht
    · exact (chiFunctional_eq_zero_iff x₀ xT J T z).mpr hJ
    · exact (omegaFunctional_eq_zero_iff x₀ s hT hs z).mpr hs0

/-- Global minimum characterization: when the sliding-mode boundary-value problem admits a
solution ($0 < T$), a pair $(z^*, c^*)$ globally minimizes $I$ on $P_n[0, T] \times \mathbb{R}^\ell$
if and only if $I(z^*, c^*) = 0$. -/
theorem isGlobalMin_totalFunctional_iff_eq_zero {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 < T) (hs : ∀ c, Continuous (fun x ↦ s x c))
    (hex : ∃ x c, IsProblem1Sol hm A aBar x₀ xT J s T x c)
    (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l)) :
    (∀ z c, totalFunctional hm A aBar x₀ xT J s T zStar cStar ≤
      totalFunctional hm A aBar x₀ xT J s T z c) ↔
      totalFunctional hm A aBar x₀ xT J s T zStar cStar = 0 := by
  constructor
  · intro hmin
    obtain ⟨_, c₁, hsol₁⟩ := hex
    obtain ⟨z₁, _, hz₁⟩ :=
      exists_piecewiseContOn_of_isProblem1Sol hm A aBar x₀ xT J s hT (hs c₁) hsol₁
    have hle : totalFunctional hm A aBar x₀ xT J s T zStar cStar ≤ 0 := hz₁ ▸ hmin z₁ c₁
    exact le_antisymm hle (totalFunctional_nonneg hm A aBar x₀ xT J s hT.le zStar cStar)
  · intro hzero z c; rw [hzero]; exact totalFunctional_nonneg hm A aBar x₀ xT J s hT.le z c

/-- Equivalence between global minimizers $(z^*, c^*)$ of $I$ and solutions
$(\mathrm{trajectory}(x_0, z^*), c^*)$ of the sliding-mode boundary-value problem ($0 < T$). -/
theorem isGlobalMin_totalFunctional_iff_isProblem1Sol {n m l : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 < T) (hs : ∀ c, Continuous (fun x ↦ s x c))
    (hex : ∃ x c, IsProblem1Sol hm A aBar x₀ xT J s T x c)
    (zStar : PiecewiseContOn n T) (cStar : EuclideanSpace ℝ (Fin l)) :
    (∀ z c, totalFunctional hm A aBar x₀ xT J s T zStar cStar ≤
      totalFunctional hm A aBar x₀ xT J s T z c) ↔
      IsProblem1Sol hm A aBar x₀ xT J s T (trajectory x₀ zStar) cStar := by
  rw [isGlobalMin_totalFunctional_iff_eq_zero hm A aBar x₀ xT J s hT hs hex zStar cStar,
    totalFunctional_eq_zero_iff_isProblem1Sol hm A aBar x₀ xT J s hT (hs cStar) zStar]

/-- Non-vacuity witness on a concrete 2D sliding-mode system ($m = 1 < n = 2$, $\ell = 1$,
$T = 1$, $s((x_0, x_1), c) = x_0 - c$): exhibits a solution $(z^*, c^*)$ with $I(z^*, c^*) = 0$
and an off-surface parameter $c_1$ with $I(z^*, c_1) > 0$. -/
theorem exists_isProblem1Sol_and_totalFunctional_eq_zero :
    ∃ (hm : 1 ≤ 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (aBar : Fin 1 → ℝ)
      (x₀ xT : EuclideanSpace ℝ (Fin 2)) (J : Finset (Fin 2))
      (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (zStar : PiecewiseContOn 2 1) (cStar c₁ : EuclideanSpace ℝ (Fin 1)),
      (∀ k, 0 ≤ aBar k) ∧
      IsProblem1Sol hm A aBar x₀ xT J s 1 (trajectory x₀ zStar) cStar ∧
      totalFunctional hm A aBar x₀ xT J s 1 zStar cStar = 0 ∧
      0 < totalFunctional hm A aBar x₀ xT J s 1 zStar c₁ := by
  let hm : 1 ≤ 2 := by decide
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let aBar : Fin 1 → ℝ := fun _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let J : Finset (Fin 2) := Finset.univ
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x c ↦ WithLp.toLp 2 (fun _ ↦ x 0 - c 0)
  let zStar : PiecewiseContOn 2 1 := 0
  let cStar : EuclideanSpace ℝ (Fin 1) := 0
  let c₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have htraj : ∀ t : ℝ, trajectory x₀ zStar t = x₀ := fun t ↦ by simp [trajectory_def, zStar]
  have hs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ s x cStar) := by fun_prop
  have hsol : IsProblem1Sol hm A aBar x₀ x₀ J s 1 (trajectory x₀ zStar) cStar := by
    refine ⟨isContOnInterval_trajectory x₀ zStar, trajectory_zero x₀ zStar,
      fun j _ ↦ by rw [htraj 1], fun t _ ↦ ?_,
      zStar, fun t ht ↦ hasDerivWithinAt_right_trajectory x₀ zStar ht,
      hasDerivWithinAt_left_trajectory x₀ zStar zero_lt_one, fun t _ ↦ ?_⟩
    · ext _; simp [s, htraj t, x₀, cStar]
    · rw [htraj t, mem_filippovField_iff]
      intro i; rw [mem_filippovCoord_iff]
      have hr : 0 ≤ filippovRadius hm aBar i x₀ :=
        filippovRadius_nonneg hm (fun _ ↦ zero_le_one) i x₀
      simp only [zStar, PiecewiseContOn.zero_apply, PiLp.zero_apply, A, rowVec_def]
      have hinn : inner ℝ (WithLp.toLp 2 (fun j : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) i j))
          x₀ = 0 := by simp [PiLp.inner_apply]
      rw [hinn]; exact ⟨by linarith, by linarith⟩
  have hI0 : totalFunctional hm A aBar x₀ x₀ J s 1 zStar cStar = 0 :=
    (totalFunctional_eq_zero_iff_isProblem1Sol hm A aBar x₀ x₀ J s zero_lt_one hs_cont zStar).mpr
      hsol
  have hI1 : 0 < totalFunctional hm A aBar x₀ x₀ J s 1 zStar c₁ := by
    have h1 := phiFunctional_nonneg hm A aBar x₀ zero_le_one zStar
    have h2 := chiFunctional_nonneg x₀ x₀ J 1 zStar
    have h3 : omegaFunctional x₀ s 1 zStar c₁ = 1 / 2 := by
      rw [omegaFunctional_def]
      have hcongr : ∫ t in (0 : ℝ)..1, ‖s (trajectory x₀ zStar t) c₁‖ ^ 2 =
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [htraj t, EuclideanSpace.norm_sq_eq]; simp [s, x₀, c₁]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_one]
    rw [totalFunctional_def]; linarith
  exact ⟨hm, A, aBar, x₀, x₀, J, s, zStar, cStar, c₁, fun _ ↦ zero_le_one, hsol, hI0, hI1⟩

end VariationalFunctionals

/-! ### Isolated-Zeros Regularity on $[0, T]$ -/

section IsolatedZeros

/-- Predicate stating that every coordinate trajectory $x_i(t)$, $i = 1, \dots, n$, vanishes only
at isolated time moments of the interval $[0, T]$. -/
def HasIsolatedZerosOn {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ t ∈ Set.Icc 0 T, x t i = 0 →
    ∃ δ > 0, ∀ τ ∈ Set.Icc 0 T, τ ≠ t → |τ - t| < δ → x τ i ≠ 0

/-- Definitional unfolding of `HasIsolatedZerosOn`. -/
theorem hasIsolatedZerosOn_def {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    HasIsolatedZerosOn T x =
      (∀ i : Fin n, ∀ t ∈ Set.Icc 0 T, x t i = 0 →
        ∃ δ > 0, ∀ τ ∈ Set.Icc 0 T, τ ≠ t → |τ - t| < δ → x τ i ≠ 0) := rfl

/-- Characterization of `HasIsolatedZerosOn`. -/
@[simp, grind =]
theorem hasIsolatedZerosOn_iff {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    HasIsolatedZerosOn T x ↔
      ∀ i : Fin n, ∀ t ∈ Set.Icc 0 T, x t i = 0 →
        ∃ δ > 0, ∀ τ ∈ Set.Icc 0 T, τ ≠ t → |τ - t| < δ → x τ i ≠ 0 := Iff.rfl

private lemma zeroSet_eq_iUnion {n : ℕ} (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    {t ∈ Set.Icc 0 T | ∃ i : Fin n, x t i = 0} =
      ⋃ i : Fin n, {t ∈ Set.Icc 0 T | x t i = 0} := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨ht, i, hi⟩ ↦ ⟨i, ht, hi⟩, fun ⟨i, ht, hi⟩ ↦ ⟨ht, i, hi⟩⟩

/-- For each coordinate `i : Fin n`, the zero set `{t ∈ Set.Icc 0 T | x t i = 0}` is countable
under `HasIsolatedZerosOn T x`. -/
theorem HasIsolatedZerosOn.countable_coord_zeroSet {n : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : HasIsolatedZerosOn T x) (i : Fin n) :
    {t ∈ Set.Icc 0 T | x t i = 0}.Countable := by
  refine ODE.countable_of_forall_exists_Ioo_disjoint fun t ht ↦ ?_
  obtain ⟨δ, hδ, hne⟩ := hx i t ht.1 ht.2
  refine ⟨δ, hδ, ?_⟩
  ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hτ_ioo hτ_icc ↦ hne τ hτ_icc hτ_ioo.1.ne'
    (abs_lt.mpr ⟨by linarith [hτ_ioo.1], by linarith [hτ_ioo.2]⟩)

/-- Under `HasIsolatedZerosOn T x`, the set of times `t ∈ [0, T]` where at least one coordinate
trajectory vanishes is countable. -/
theorem HasIsolatedZerosOn.countable_zeroSet {n : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : HasIsolatedZerosOn T x) :
    {t ∈ Set.Icc 0 T | ∃ i : Fin n, x t i = 0}.Countable := by
  rw [zeroSet_eq_iUnion]; exact Set.countable_iUnion hx.countable_coord_zeroSet

/-- Under `HasIsolatedZerosOn T x`, every coordinate $x_i(t)$ is nonzero almost everywhere on
$[0, T]$. -/
theorem HasIsolatedZerosOn.ae_ne_zero {n : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : HasIsolatedZerosOn T x) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → ∀ i : Fin n, x t i ≠ 0 := by
  rw [ae_iff]
  have heq : {t : ℝ | ¬ (t ∈ Set.Icc 0 T → ∀ i : Fin n, x t i ≠ 0)} =
      {t ∈ Set.Icc 0 T | ∃ i : Fin n, x t i = 0} := by
    ext t; simp only [Set.mem_ofPred_eq, not_imp, not_forall, not_not]
  rw [heq]; exact hx.countable_zeroSet.measure_zero volume

/-- If `x` is continuous on `[0, T]` and satisfies `HasIsolatedZerosOn T x`, then the set of
times `t ∈ [0, T]` where some coordinate vanishes is finite. -/
theorem HasIsolatedZerosOn.finite_zeroSet {n : ℕ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : HasIsolatedZerosOn T x)
    (hx_cont : ContinuousOn x (Set.Icc 0 T)) :
    {t ∈ Set.Icc 0 T | ∃ i : Fin n, x t i = 0}.Finite := by
  rw [zeroSet_eq_iUnion]; refine Set.finite_iUnion fun i ↦ ?_
  let Z : Set ℝ := {t ∈ Set.Icc 0 T | x t i = 0}
  have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (((EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) (fun _ ht ↦ ht.1)
  have hcov : ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧ (t ∈ Z → Metric.ball t δ ∩ Z ⊆ {t}) := by
    intro t; by_cases ht : t ∈ Z
    · obtain ⟨δ, hδ, hne⟩ := hx i t ht.1 ht.2
      refine ⟨δ, hδ, fun _ τ ⟨hτ_ball, hτ_Z⟩ ↦ ?_⟩
      by_contra hτ_ne; rw [Metric.mem_ball, Real.dist_eq] at hτ_ball
      exact hne τ hτ_Z.1 hτ_ne hτ_ball hτ_Z.2
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (ht h)⟩
  choose δ hδ_pos hδ_sub using hcov
  obtain ⟨F, hs_mem, hF⟩ := hZ_comp.elim_nhds_subcover (fun t ↦ Metric.ball t (δ t))
    (fun t _ ↦ Metric.ball_mem_nhds t (hδ_pos t))
  refine (F.finite_toSet).subset fun t ht ↦ ?_
  obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hF ht)
  rw [Set.mem_singleton_iff.mp (hδ_sub s (hs_mem s hsF) ⟨hts, ht⟩)]; exact hsF

end IsolatedZeros

end Papers.arxiv_2204_11266
