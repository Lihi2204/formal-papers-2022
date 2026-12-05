module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.ClassicalRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

/-!
# Interior Spatial $C^2$ Nutrient Regularity and $C^3$ Cell Density Regularity

Parametric `intervalIntegral` $C^2$ regularity and uniform derivative bounds under integrable
$O(s^{-1/2})$ second-derivative bounds, nutrient $v$ spatial $C^2$ regularity and bounds on
$[0, T] \times \mathbb{R}$, and interior spatial $C^3$ regularity with uniform third-derivative
bounds for $u_\varepsilon$ on $[t_0, T] \subset (0, \infty)$ for global classical solutions
(`Papers.arxiv_2209_00100.IsDiffSol`) of the system of Jabin and Perthame (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.intervalIntegral_contDiff_two_and_bounds`: parametric
  `intervalIntegral` spatial $C^2$ regularity, uniform $C^1$/$C^2$ bounds, and interchange of
  $\partial_{xx}$ with time integration on $[0, T]$.
- `Papers.arxiv_2209_00100.nutrient_contDiff_two_and_bounds`: nutrient $v$ spatial $C^2$
  regularity and uniform $C^0$/$C^1$/$C^2$ derivative bounds on $[0, T] \times \mathbb{R}$.
- `Papers.arxiv_2209_00100.isDiffSol_u_interior_contDiff_three`: interior spatial $C^3$
  regularity and uniform third-derivative bounds for $u_\varepsilon(t, \cdot)$ on $[t_0, T]$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `\eqref{eq:full}`, `\eqref{assumption1}` —
  `Papers.arxiv_2209_00100.intervalIntegral_contDiff_two_and_bounds`,
  `Papers.arxiv_2209_00100.nutrient_contDiff_two_and_bounds`.
- `\eqref{eq:full}`, `\label{lm:bdphieps}` —
  `Papers.arxiv_2209_00100.isDiffSol_u_interior_contDiff_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

private lemma holderWith_half_of_holderWith_one {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hL : HolderWith L 1 g) (hbd : ∀ y, ‖g y‖ ≤ M) :
    HolderWith (L + (2 * M).toNNReal) (1 / 2 : ℝ≥0) g := by
  have hlip : LipschitzWith L g := holderWith_one.mp hL
  intro x y
  rw [edist_dist, edist_dist]
  set a : ℝ := dist x y
  have ha : 0 ≤ a := dist_nonneg
  have hdist1 : dist (g x) (g y) ≤ (L : ℝ) * a := hlip.dist_le_mul x y
  have hdist2 : dist (g x) (g y) ≤ 2 * M := by
    rw [dist_eq_norm]
    exact (norm_sub_le (g x) (g y)).trans (by linarith [hbd x, hbd y])
  have hbound : dist (g x) (g y) ≤ ((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ) := by
    rcases le_total a 1 with ha1 | ha1
    · have ha_sq : a ≤ a ^ (1 / 2 : ℝ) := by
        have hrp : a ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ha ha1 (by norm_num)
        calc a = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add' ha (by norm_num)]; norm_num
          _ ≤ 1 * a ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg ha _)
          _ = a ^ (1 / 2 : ℝ) := one_mul _
      calc dist (g x) (g y) ≤ (L : ℝ) * a := hdist1
        _ ≤ (L : ℝ) * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left ha_sq L.coe_nonneg
        _ ≤ ((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ha _)
    · have ha_ge : (1 : ℝ) ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
      calc dist (g x) (g y) ≤ 2 * M := hdist2
        _ = 2 * M * 1 := (mul_one _).symm
        _ ≤ 2 * M * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left ha_ge (by positivity)
        _ ≤ ((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg]) (Real.rpow_nonneg ha _)
  have hcoe : ((L + (2 * M).toNNReal : ℝ≥0) : ℝ) = (L : ℝ) + 2 * M := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  have hrhs : (↑(L + (2 * M).toNNReal) : ℝ≥0∞) *
      ENNReal.ofReal a ^ ((1 / 2 : ℝ≥0) : ℝ) =
      ENNReal.ofReal (((L : ℝ) + 2 * M) * a ^ (1 / 2 : ℝ)) := by
    have hp : ENNReal.ofReal (a ^ (1 / 2 : ℝ)) =
        ENNReal.ofReal a ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      simpa using (ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
    rw [← hp, ← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul (by positivity)]
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Spatial $C^2$ regularity, uniform first/second derivative bounds, and interchange of spatial
derivatives with time-interval integration for a continuous family `w : ℝ → ℝ → ℝ` satisfying
an integrable $O(s^{-1/2})$ second-derivative bound on `(0, T]`. -/
lemma intervalIntegral_contDiff_two_and_bounds {T M B₂a B₂b : ℝ} (hT : 0 < T)
    (hM : 0 ≤ M) (hB₂a : 0 ≤ B₂a) (hB₂b : 0 ≤ B₂b)
    {w : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ))
    (hw_cd : ∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (w s))
    (hw_d1 : ∀ s ∈ Ioc 0 T, ∀ y, |deriv (w s) y| ≤ M)
    (hw_d2 : ∀ s ∈ Ioc 0 T, ∀ y, |deriv (deriv (w s)) y| ≤ B₂a * s ^ (-1 / 2 : ℝ) + B₂b) :
    (∀ s ∈ Icc 0 T, ContDiff ℝ 2 (fun y ↦ ∫ τ in (0 : ℝ)..s, w τ y)) ∧
    (∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ s ∈ Icc 0 T, ∀ y,
      |deriv (fun z ↦ ∫ τ in (0 : ℝ)..s, w τ z) y| ≤ D₁ ∧
      |deriv (deriv (fun z ↦ ∫ τ in (0 : ℝ)..s, w τ z)) y| ≤ D₂) ∧
    (∀ s ∈ Ioc 0 T, ∀ y,
      deriv (deriv (fun z ↦ ∫ τ in (0 : ℝ)..s, w τ z)) y =
        ∫ τ in (0 : ℝ)..s, deriv (deriv (w τ)) y ∧
      IntervalIntegrable (fun τ ↦ deriv (deriv (w τ)) y) volume 0 s) := by
  have hw_slice : ∀ y, ContinuousOn (fun τ ↦ w τ y) (Icc 0 T) := fun y ↦
    hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ y⟩
  have hw_int : ∀ s ∈ Icc 0 T, ∀ y, IntervalIntegrable (fun τ ↦ w τ y) volume 0 s := fun s hs y ↦
    ((hw_slice y).mono
      (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hd1_meas_vol : ∀ y, AEStronglyMeasurable
      (fun τ ↦ if τ ∈ Ioc 0 T then deriv (w τ) y else 0) volume := by
    intro y
    let q : ℕ → ℝ → ℝ := fun n τ ↦
      if τ ∈ Ioc 0 T then ((n : ℝ) + 1) * (w τ (y + ((n : ℝ) + 1)⁻¹) - w τ y) else 0
    have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) volume := fun n ↦ by
      have hm : AEStronglyMeasurable
          (fun τ ↦ ((n : ℝ) + 1) * (w τ (y + ((n : ℝ) + 1)⁻¹) - w τ y))
          (volume.restrict (Ioc 0 T)) :=
        (((hw_slice (y + ((n : ℝ) + 1)⁻¹)).sub (hw_slice y)).const_mul
          ((n : ℝ) + 1)).aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hm).congr
        (ae_of_all _ fun τ ↦ ?_)
      dsimp only [q]
      rw [Set.indicator_apply]
    refine aestronglyMeasurable_of_tendsto_ae atTop hq_meas (ae_of_all _ fun τ ↦ ?_)
    dsimp only [q]
    split_ifs with hτ
    · have hd := ((hw_cd τ hτ).differentiable (by norm_num) y).hasDerivAt
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp htend
      refine hslope.congr fun n ↦ ?_
      simp [mul_comm]
    · exact tendsto_const_nhds
  have hd2_meas_vol : ∀ y, AEStronglyMeasurable
      (fun τ ↦ if τ ∈ Ioc 0 T then deriv (deriv (w τ)) y else 0) volume := by
    intro y
    let q : ℕ → ℝ → ℝ := fun n τ ↦
      if τ ∈ Ioc 0 T then
        ((n : ℝ) + 1) * (deriv (w τ) (y + ((n : ℝ) + 1)⁻¹) - deriv (w τ) y) else 0
    have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) volume := fun n ↦ by
      have hdiff := ((hd1_meas_vol (y + ((n : ℝ) + 1)⁻¹)).sub (hd1_meas_vol y)).const_mul
        ((n : ℝ) + 1)
      refine hdiff.congr (ae_of_all _ fun τ ↦ ?_)
      dsimp only [q, Pi.mul_apply, Pi.sub_apply]
      by_cases hτ : τ ∈ Ioc 0 T
      · simp [hτ]
      · simp [hτ]
    refine aestronglyMeasurable_of_tendsto_ae atTop hq_meas (ae_of_all _ fun τ ↦ ?_)
    dsimp only [q]
    split_ifs with hτ
    · have hcd1 : ContDiff ℝ 1 (deriv (w τ)) :=
        (contDiff_succ_iff_deriv (n := 1)).mp (hw_cd τ hτ) |>.2.2
      have hd := (hcd1.differentiable one_ne_zero y).hasDerivAt
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp htend
      refine hslope.congr fun n ↦ ?_
      simp [mul_comm]
    · exact tendsto_const_nhds
  have hd1_meas : ∀ s ∈ Ioc 0 T, ∀ y,
      AEStronglyMeasurable (fun τ ↦ deriv (w τ) y) (volume.restrict (Ι 0 s)) := by
    intro s hs y
    rw [uIoc_of_le hs.1.le]
    refine (hd1_meas_vol y).restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simp [show τ ∈ Ioc 0 T from ⟨hτ.1, hτ.2.trans hs.2⟩]
  have hd2_meas : ∀ s ∈ Ioc 0 T, ∀ y,
      AEStronglyMeasurable (fun τ ↦ deriv (deriv (w τ)) y) (volume.restrict (Ι 0 s)) := by
    intro s hs y
    rw [uIoc_of_le hs.1.le]
    refine (hd2_meas_vol y).restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simp [show τ ∈ Ioc 0 T from ⟨hτ.1, hτ.2.trans hs.2⟩]
  have hd1_eq : ∀ s ∈ Ioc 0 T, ∀ y,
      HasDerivAt (fun z ↦ ∫ τ in (0 : ℝ)..s, w τ z) (∫ τ in (0 : ℝ)..s, deriv (w τ) y) y := by
    intro s hs y
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z τ ↦ w τ z) (F' := fun z τ ↦ deriv (w τ) z) (s := univ) univ_mem
      (Eventually.of_forall fun z ↦ by
        rw [uIoc_of_le hs.1.le]
        exact (hw_int s (Ioc_subset_Icc_self hs) z).1.aestronglyMeasurable)
      (hw_int s (Ioc_subset_Icc_self hs) y) (hd1_meas s hs y) ?_
      (intervalIntegrable_const (c := M)) ?_).2
    · rw [uIoc_of_le hs.1.le]
      filter_upwards with τ hτ z _
      rw [Real.norm_eq_abs]
      exact hw_d1 τ ⟨hτ.1, hτ.2.trans hs.2⟩ z
    · rw [uIoc_of_le hs.1.le]
      filter_upwards with τ hτ z _
      exact ((hw_cd τ ⟨hτ.1, hτ.2.trans hs.2⟩).differentiable (by norm_num) z).hasDerivAt
  let b₂ : ℝ → ℝ := fun τ ↦ B₂a * τ ^ (-1 / 2 : ℝ) + B₂b
  have hb₂_int_T : IntervalIntegrable b₂ volume 0 T :=
    ((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2)
      (by norm_num)).const_mul B₂a).add (intervalIntegrable_const (c := B₂b))
  have hb₂_int : ∀ s ∈ Icc 0 T, IntervalIntegrable b₂ volume 0 s := fun s hs ↦
    hb₂_int_T.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hs.2)
  have hd1_int : ∀ s ∈ Ioc 0 T, ∀ y, IntervalIntegrable (fun τ ↦ deriv (w τ) y) volume 0 s :=
    fun s hs y ↦ (intervalIntegrable_const (c := M)).mono_fun' (hd1_meas s hs y) <| by
      rw [uIoc_of_le hs.1.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs]
      exact hw_d1 τ ⟨hτ.1, hτ.2.trans hs.2⟩ y
  have hd2_int : ∀ s ∈ Ioc 0 T, ∀ y,
      IntervalIntegrable (fun τ ↦ deriv (deriv (w τ)) y) volume 0 s :=
    fun s hs y ↦ (hb₂_int s (Ioc_subset_Icc_self hs)).mono_fun' (hd2_meas s hs y) <| by
      rw [uIoc_of_le hs.1.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs]
      exact hw_d2 τ ⟨hτ.1, hτ.2.trans hs.2⟩ y
  have hd2_eq : ∀ s ∈ Ioc 0 T, ∀ y,
      HasDerivAt (fun z ↦ deriv (fun u' ↦ ∫ τ in (0 : ℝ)..s, w τ u') z)
        (∫ τ in (0 : ℝ)..s, deriv (deriv (w τ)) y) y := by
    intro s hs y
    have hfun : (fun z ↦ deriv (fun u' ↦ ∫ τ in (0 : ℝ)..s, w τ u') z) =
        fun z ↦ ∫ τ in (0 : ℝ)..s, deriv (w τ) z := funext fun z ↦ (hd1_eq s hs z).deriv
    rw [hfun]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z τ ↦ deriv (w τ) z) (F' := fun z τ ↦ deriv (deriv (w τ)) z) (s := univ)
      univ_mem (Eventually.of_forall fun z ↦ hd1_meas s hs z) (hd1_int s hs y)
      (hd2_meas s hs y) ?_ (hb₂_int s (Ioc_subset_Icc_self hs)) ?_).2
    · rw [uIoc_of_le hs.1.le]
      filter_upwards with τ hτ z _
      rw [Real.norm_eq_abs]
      exact hw_d2 τ ⟨hτ.1, hτ.2.trans hs.2⟩ z
    · rw [uIoc_of_le hs.1.le]
      filter_upwards with τ hτ z _
      have hcd1 : ContDiff ℝ 1 (deriv (w τ)) :=
        (contDiff_succ_iff_deriv (n := 1)).mp (hw_cd τ ⟨hτ.1, hτ.2.trans hs.2⟩) |>.2.2
      exact (hcd1.differentiable one_ne_zero z).hasDerivAt
  refine ⟨fun s hs ↦ ?_, ⟨M * T, ∫ τ in (0 : ℝ)..T, b₂ τ, mul_nonneg hM hT.le, ?_,
      fun s hs y ↦ ?_⟩, fun s hs y ↦ ⟨(hd2_eq s hs y).deriv, hd2_int s hs y⟩⟩
  · rcases hs.1.eq_or_lt with rfl | hspos
    · simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)))
    · have hs_oc : s ∈ Ioc 0 T := ⟨hspos, hs.2⟩
      have hd2_cont : Continuous (fun y ↦ ∫ τ in (0 : ℝ)..s, deriv (deriv (w τ)) y) := by
        have heq_int : ∀ y, (∫ τ in (0 : ℝ)..s, deriv (deriv (w τ)) y) =
            ∫ τ in (0 : ℝ)..s, (if τ ∈ Ioc 0 T then deriv (deriv (w τ)) y else 0) := by
          intro y
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hs.1]
          filter_upwards with τ hτ_ioc
          exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨hτ_ioc.1, hτ_ioc.2.trans hs.2⟩).elim).symm
        simp_rw [heq_int]
        refine intervalIntegral.continuous_of_dominated_interval
          (fun y ↦ (hd2_meas_vol y).restrict) (fun y ↦ ?_) (hb₂_int s hs) ?_
        · filter_upwards with τ hτ
          rw [uIoc_of_le hs.1] at hτ
          have hτT : τ ∈ Ioc 0 T := ⟨hτ.1, hτ.2.trans hs.2⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hτT).elim), Real.norm_eq_abs]
          exact hw_d2 τ hτT y
        · filter_upwards with τ hτ
          rw [uIoc_of_le hs.1] at hτ
          have hτT : τ ∈ Ioc 0 T := ⟨hτ.1, hτ.2.trans hs.2⟩
          have hcd1 : ContDiff ℝ 1 (deriv (w τ)) :=
            (contDiff_succ_iff_deriv (n := 1)).mp (hw_cd τ hτT) |>.2.2
          have hfun : (fun x ↦ if τ ∈ Ioc 0 T then deriv (deriv (w τ)) x else 0) =
              deriv (deriv (w τ)) := funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ (h hτT).elim
          rw [hfun]
          exact hcd1.continuous_deriv le_rfl
      have hcd1 : ContDiff ℝ 1 (deriv fun z ↦ ∫ τ in (0 : ℝ)..s, w τ z) := by
        rw [contDiff_one_iff_deriv]
        refine ⟨fun y ↦ (hd2_eq s hs_oc y).differentiableAt, ?_⟩
        have heq : deriv (deriv fun z ↦ ∫ τ in (0 : ℝ)..s, w τ z) =
            fun y ↦ ∫ τ in (0 : ℝ)..s, deriv (deriv (w τ)) y :=
          funext fun y ↦ (hd2_eq s hs_oc y).deriv
        rwa [heq]
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
      exact ⟨fun y ↦ (hd1_eq s hs_oc y).differentiableAt, by norm_num, hcd1⟩
  · exact intervalIntegral.integral_nonneg hT.le fun τ hτ ↦
      add_nonneg (mul_nonneg hB₂a (Real.rpow_nonneg hτ.1 _)) hB₂b
  · rcases hs.1.eq_or_lt with rfl | hspos
    · simp only [intervalIntegral.integral_same]
      have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
      rw [h0]
      exact ⟨by simp [mul_nonneg hM hT.le], by
        simpa using intervalIntegral.integral_nonneg hT.le fun τ hτ ↦
          add_nonneg (mul_nonneg hB₂a (Real.rpow_nonneg hτ.1 _)) hB₂b⟩
    · have hs_oc : s ∈ Ioc 0 T := ⟨hspos, hs.2⟩
      rw [(hd1_eq s hs_oc y).deriv, (hd2_eq s hs_oc y).deriv]
      refine ⟨?_, ?_⟩
      · rw [← Real.norm_eq_abs]
        have hconst : ∀ τ ∈ Ι (0 : ℝ) s, ‖deriv (w τ) y‖ ≤ M := fun τ hτ ↦ by
          rw [uIoc_of_le hs.1] at hτ
          rw [Real.norm_eq_abs]
          exact hw_d1 τ ⟨hτ.1, hτ.2.trans hs.2⟩ y
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hconst).trans ?_
        rw [sub_zero, abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_left hs.2 hM
      · rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le (g :=
          b₂) hs.1 ?_ (hb₂_int s hs)).trans ?_
        · filter_upwards with τ hτ
          rw [Real.norm_eq_abs]; exact hw_d2 τ ⟨hτ.1, hτ.2.trans hs.2⟩ y
        · rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hT.le]
          exact setIntegral_mono_set hb₂_int_T.1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
              add_nonneg (mul_nonneg hB₂a (Real.rpow_nonneg hτ.1.le _)) hB₂b)
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right hs.2 hx)

private lemma exists_slab_duhamel_repr {T ε μ Mu Mv : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    {Lu : ℝ≥0} (hu₀_lip : LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    {Lv : ℝ≥0} (hv₀_lip : LipschitzWith Lv v₀) :
    let R := ε * T
    let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
    let K := (Mv + |μ|) / ε ^ 2 + 1
    ∃ (ũ : ℝ → ℝ → ℝ) (Lip_u Lip_F : ℝ≥0),
      StronglyMeasurable (Function.uncurry ũ) ∧
      ContinuousOn (Function.uncurry ũ) (Icc 0 R ×ˢ univ) ∧
      (∀ x, ũ 0 x = u₀ x) ∧
      (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ ũ r x ∧ ũ r x ≤ U_max) ∧
      (∀ r ∈ Icc 0 R, LipschitzWith Lip_u (ũ r)) ∧
      (∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s)) ∧
      (∀ r ∈ Ioc 0 R, ∀ x, ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) ∧
      (∀ r ∈ Ioo 0 R, ∀ x, DifferentiableAt ℝ (fun s ↦ ũ s x) r ∧ ContDiffAt ℝ 2 (ũ r) x ∧
        deriv (fun s ↦ ũ s x) r - deriv (deriv (ũ r)) x =
          ε⁻¹ ^ 2 * ũ r x * (v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..r, ũ r' x)) - μ)) ∧
      (∀ s ∈ Icc 0 T, ∀ x, u s x = ũ (ε * s) x) := by
  intro R U_max K
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hR : 0 < R := mul_pos hε hT
  have hU0 : 0 ≤ U_max := add_nonneg (mul_nonneg hMu0 (Real.exp_pos _).le) zero_le_one
  have hKpos : 0 < K := add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg hMv0 (abs_nonneg μ))
    (sq_nonneg ε)) zero_lt_one
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  have hMF0 : 0 ≤ M_F := by positivity
  obtain ⟨ũ, hũ_sm, hũ_bd0, hũ_0, hũ_fix⟩ := exists_slab_duhamel_limit hT hε hu₀_cd.continuous
    hu₀_nn hu₀_le hv₀_cd.continuous hv₀_nn hv₀_le
  obtain ⟨Lip_u, Lip_F, hũ_lip, hF_lip, hũ_cont⟩ := slab_duhamel_lipschitz hT hε hu₀_cd.continuous
    hu₀_nn hu₀_le hu₀_lip hv₀_cd.continuous hv₀_nn hv₀_le hv₀_lip hũ_sm hũ_0 hũ_fix
  obtain ⟨hũ_bd, hũ_pde⟩ := slab_duhamel_pde_unclamped hT hε hu₀_nn hu₀_le
    hv₀_cd.continuous hv₀_nn hv₀_le hũ_sm hũ_cont hũ_0 hũ_bd0 hF_lip hũ_fix
  let u_T : ℝ → ℝ → ℝ := fun s x ↦ ũ (ε * s) x
  let v_T : ℝ → ℝ → ℝ := fun s x ↦ v₀ x * Real.exp (-∫ τ in (0 : ℝ)..s, u_T τ x)
  have hu_T_cont : ContinuousOn (Function.uncurry u_T) (Icc 0 T ×ˢ univ) :=
    hũ_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      fun ⟨s, x⟩ ⟨hs, _⟩ ↦ ⟨⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩,
        mem_univ x⟩
  have hu_T_slice : ∀ x, ContinuousOn (fun τ ↦ u_T τ x) (Icc 0 T) := fun x ↦
    hu_T_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, mem_univ x⟩
  have hu_T_int : ∀ x {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
      IntervalIntegrable (fun τ ↦ u_T τ x) volume a b := fun x {a b} ha hb ↦
    ((hu_T_slice x).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hv_T_cont : ContinuousOn (Function.uncurry v_T) (Icc 0 T ×ˢ univ) := by
    have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.1, u_T τ p.2)
        (Icc 0 T ×ˢ univ) := by
      rw [Metric.continuousOn_iff]
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ δ hδ
      set D : ℝ := U_max + T * (Lip_u : ℝ) + 1
      have hD : 0 < D := by positivity
      refine ⟨δ / D, div_pos hδ hD, fun ⟨s, x⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
      have h1 : |(∫ τ in (0 : ℝ)..s, u_T τ x) - (∫ τ in (0 : ℝ)..t₀, u_T τ x)| ≤
          U_max * |s - t₀| := by
        rw [intervalIntegral.integral_interval_sub_left
          (hu_T_int x ⟨le_rfl, hT.le⟩ hs) (hu_T_int x ⟨le_rfl, hT.le⟩ ht₀), ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
        have hτ' : τ ∈ Icc 0 T := uIcc_subset_Icc ht₀ hs (uIoc_subset_uIcc hτ)
        have hετ : ε * τ ∈ Icc 0 R :=
          ⟨mul_nonneg hε.le hτ'.1, mul_le_mul_of_nonneg_left hτ'.2 hε.le⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hũ_bd _ hετ x).1]
        exact (hũ_bd _ hετ x).2
      have h2 : |(∫ τ in (0 : ℝ)..t₀, u_T τ x) - (∫ τ in (0 : ℝ)..t₀, u_T τ x₀)| ≤
          T * (Lip_u : ℝ) * |x - x₀| := by
        rw [← intervalIntegral.integral_sub (hu_T_int x ⟨le_rfl, hT.le⟩ ht₀)
          (hu_T_int x₀ ⟨le_rfl, hT.le⟩ ht₀), ← Real.norm_eq_abs]
        have hmono : (∫ τ in (0 : ℝ)..t₀, ‖u_T τ x - u_T τ x₀‖) ≤
            ∫ _ in (0 : ℝ)..t₀, (Lip_u : ℝ) * |x - x₀| := by
          refine intervalIntegral.integral_mono_on ht₀.1
            ((hu_T_int x ⟨le_rfl, hT.le⟩ ht₀).sub (hu_T_int x₀ ⟨le_rfl, hT.le⟩ ht₀)).norm
            intervalIntegrable_const fun τ hτ ↦ ?_
          have hετ : ε * τ ∈ Icc 0 R :=
            ⟨mul_nonneg hε.le hτ.1, mul_le_mul_of_nonneg_left (hτ.2.trans ht₀.2) hε.le⟩
          rw [Real.norm_eq_abs]
          simpa [Real.dist_eq, u_T] using (hũ_lip (ε * τ) hετ).dist_le_mul x x₀
        refine (intervalIntegral.norm_integral_le_integral_norm ht₀.1).trans (hmono.trans ?_)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        calc t₀ * ((Lip_u : ℝ) * |x - x₀|) ≤ T * ((Lip_u : ℝ) * |x - x₀|) :=
              mul_le_mul_of_nonneg_right ht₀.2 (by positivity)
          _ = T * (Lip_u : ℝ) * |x - x₀| := by ring
      have ht_d : |s - t₀| < δ / D := (le_max_left _ _).trans_lt hdist
      have hx_d : |x - x₀| < δ / D := (le_max_right _ _).trans_lt hdist
      rw [Real.dist_eq]
      dsimp only
      calc |(∫ τ in (0 : ℝ)..s, u_T τ x) - (∫ τ in (0 : ℝ)..t₀, u_T τ x₀)|
          ≤ |(∫ τ in (0 : ℝ)..s, u_T τ x) - (∫ τ in (0 : ℝ)..t₀, u_T τ x)| +
              |(∫ τ in (0 : ℝ)..t₀, u_T τ x) - (∫ τ in (0 : ℝ)..t₀, u_T τ x₀)| := abs_sub_le _ _ _
        _ ≤ U_max * |s - t₀| + T * (Lip_u : ℝ) * |x - x₀| := add_le_add h1 h2
        _ ≤ U_max * (δ / D) + T * (Lip_u : ℝ) * (δ / D) :=
            add_le_add (mul_le_mul_of_nonneg_left ht_d.le (by positivity))
              (mul_le_mul_of_nonneg_left hx_d.le (by positivity))
        _ < D * (δ / D) := by have h0 : 0 < δ / D := div_pos hδ hD; dsimp only [D]; nlinarith
        _ = δ := mul_div_cancel₀ δ hD.ne'
    exact (hv₀_cd.continuous.comp continuous_snd).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E :=
      ℝ) 2 (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨Cd₂, hCd₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ) (α := 1) zero_lt_one
  have hu_T_cd2 : ∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (u_T s) := fun s hs ↦ by
    have hεs : ε * s ∈ Ioc 0 R := ⟨mul_pos hε hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
    have hF_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
      hv₀_cd.continuous hũ_sm
    have hF_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), ∀ᵐ z,
        ‖clampedForcing ε μ K U_max v₀ ũ r' z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun z ↦
        (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ
          ⟨hr'.1.le, hr'.2.le.trans hεs.2⟩ z).2.2
    have hF_lip_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)),
        HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ r') :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
        hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs.2⟩
    have hcd_cp : ContDiff ℝ 2 (heatCauchyPotential u₀ (ε * s)) := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hεs.1]
      exact (contDiff_heatKernel_convolution hεs.1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn z)]; exact hu₀_le z)).of_le (by simp)
    have hcd_duh := contDiff_heatDuhamelPotential_of_holderWith hF_sm hF_ae hF_lip_ae
      zero_lt_one hεs.1
    have hslice : u_T s = Real.exp (-K * (ε * s)) •
        (heatCauchyPotential u₀ (ε * s) +
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) :=
      funext (hũ_fix (ε * s) hεs)
    rw [hslice]
    exact contDiff_const.smul (hcd_cp.add hcd_duh)
  have hu_T_d1 : ∀ s ∈ Ioc 0 T, ∀ y, |deriv (u_T s) y| ≤ (Lip_u : ℝ) := fun s hs y ↦ by
    have hεs : ε * s ∈ Icc 0 R :=
      ⟨mul_nonneg hε.le hs.1.le, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
    rw [← Real.norm_eq_abs, ← fderiv_apply_one_eq_deriv]
    have h1 := (fderiv ℝ (u_T s) y).le_opNorm (1 : ℝ)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at h1
    exact h1.trans (norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (hũ_lip (ε * s) hεs))
  set B₂a : ℝ := (Lu : ℝ) * C₂ * ε ^ (-1 / 2 : ℝ)
  set B₂b : ℝ := max Cd₂ 0 * (Lip_F : ℝ) * R ^ (1 / 2 : ℝ)
  have hu_T_d2 : ∀ s ∈ Ioc 0 T, ∀ y, |deriv (deriv (u_T s)) y| ≤
      B₂a * s ^ (-1 / 2 : ℝ) + B₂b := by
    intro s hs y
    have hεs : ε * s ∈ Ioc 0 R := ⟨mul_pos hε hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
    have hexp1 : Real.exp (-K * (ε * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hεs.1.le)
    have hF_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
      hv₀_cd.continuous hũ_sm
    have hF_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), ∀ᵐ z,
        ‖clampedForcing ε μ K U_max v₀ ũ r' z‖ ≤ M_F :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun z ↦
        (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ
          ⟨hr'.1.le, hr'.2.le.trans hεs.2⟩ z).2.2
    have hF_lip_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)),
        HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ r') :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
        hF_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs.2⟩
    have hcd_cp : ContDiff ℝ 2 (heatCauchyPotential u₀ (ε * s)) := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hεs.1]
      exact (contDiff_heatKernel_convolution hεs.1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn z)]; exact hu₀_le z)).of_le (by simp)
    have hcd_duh := contDiff_heatDuhamelPotential_of_holderWith hF_sm hF_ae hF_lip_ae
      zero_lt_one hεs.1
    have hslice : u_T s = Real.exp (-K * (ε * s)) •
        (heatCauchyPotential u₀ (ε * s) +
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) :=
      funext (hũ_fix (ε * s) hεs)
    have hsum_cd : ContDiffAt ℝ (2 : ℕ)
        (heatCauchyPotential u₀ (ε * s) +
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) y :=
      hcd_cp.contDiffAt.add hcd_duh.contDiffAt
    have h2 : |deriv (deriv (u_T s)) y| ≤ Real.exp (-K * (ε * s)) *
        ‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * s)) y +
          iteratedFDeriv ℝ 2
            (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) y‖ := by
      rw [← Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_succ',
        iteratedDeriv_eq_iteratedFDeriv]
      have hle : ‖iteratedFDeriv ℝ 2 (u_T s) y (fun _ ↦ 1)‖ ≤
          ‖iteratedFDeriv ℝ 2 (u_T s) y‖ := by
        simpa using (iteratedFDeriv ℝ 2 (u_T s) y).le_opNorm (fun _ : Fin 2 ↦ 1)
      refine hle.trans_eq ?_
      rw [hslice, iteratedFDeriv_const_smul_apply hsum_cd,
        iteratedFDeriv_add_apply hcd_cp.contDiffAt hcd_duh.contDiffAt, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hb_cp : ‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * s)) y‖ ≤
        B₂a * s ^ (-1 / 2 : ℝ) := by
      rw [heatCauchyPotential_eq_convolution_fun u₀ hεs.1]
      have h1 := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := ℝ) (F := ℝ)
        hεs.1 (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn z)]; exact hu₀_le z)
        hu₀_lip.holderWith two_ne_zero y
      have h2' := mul_le_mul_of_nonneg_left (hC₂ (ε * s) hεs.1) Lu.coe_nonneg
      have hexp : ((1 : ℝ) - (2 : ℕ)) / 2 = -1 / 2 := by norm_num
      rw [hexp, Real.mul_rpow hε.le hs.1.le] at h2'
      calc ‖iteratedFDeriv ℝ 2 (heatKernel (ε * s) ⋆ u₀) y‖
          ≤ (Lu : ℝ) * (C₂ * (ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ))) := h1.trans h2'
        _ = B₂a * s ^ (-1 / 2 : ℝ) := by dsimp only [B₂a]; ring
    have hb_duh : ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential
          (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) y‖ ≤ B₂b := by
      have h1 := hCd₂ hF_sm hF_ae hF_lip_ae hεs.1 y
      have h2' := Real.rpow_le_rpow hεs.1.le hεs.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hCd₂' : Cd₂ * (Lip_F : ℝ) * (ε * s) ^ (((1 : ℝ≥0) : ℝ) / 2) ≤ B₂b := by
        simp only [NNReal.coe_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) Lip_F.coe_nonneg)
          h2' (Real.rpow_nonneg hεs.1.le _) (by positivity)
      exact h1.trans hCd₂'
    calc |deriv (deriv (u_T s)) y|
        ≤ Real.exp (-K * (ε * s)) *
            ‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * s)) y +
              iteratedFDeriv ℝ 2
                (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) y‖ := h2
      _ ≤ 1 * (‖iteratedFDeriv ℝ 2 (heatCauchyPotential u₀ (ε * s)) y‖ +
            ‖iteratedFDeriv ℝ 2
              (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) (ε * s)) y‖) :=
          mul_le_mul hexp1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ B₂a * s ^ (-1 / 2 : ℝ) + B₂b := by linarith
  obtain ⟨hI_cd, _⟩ := intervalIntegral_contDiff_two_and_bounds hT Lip_u.coe_nonneg
    (by positivity) (by positivity) hu_T_cont hu_T_cd2 hu_T_d1 hu_T_d2
  have hsol_on : IsDiffSolOn T ε μ u₀ v₀ u_T v_T := by
    refine ⟨hu_T_cont, hv_T_cont, fun x ↦ ⟨by simp [u_T, hũ_0], by simp [v_T]⟩,
      ⟨max U_max Mv, fun s hs x ↦ ?_⟩, fun s hs x ↦ ?_⟩
    · have hεs : ε * s ∈ Icc 0 R := ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
      have hu_abs : |u_T s x| ≤ U_max := by
        rw [abs_of_nonneg (hũ_bd _ hεs x).1]; exact (hũ_bd _ hεs x).2
      have hv_nn : 0 ≤ v_T s x := mul_nonneg (hv₀_nn x) (Real.exp_pos _).le
      have hv_le : v_T s x ≤ Mv := by
        have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, u_T τ x :=
          intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
            (hũ_bd _ ⟨mul_nonneg hε.le hτ.1,
              mul_le_mul_of_nonneg_left (hτ.2.trans hs.2) hε.le⟩ x).1
        exact (mul_le_of_le_one_right (hv₀_nn x) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr hint_nn))).trans (hv₀_le x)
      exact ⟨hu_abs.trans (le_max_left _ _), (by rw [abs_of_nonneg hv_nn]; exact hv_le : |v_T s x| ≤
        Mv).trans (le_max_right _ _)⟩
    · have hεs : ε * s ∈ Ioo 0 R := ⟨mul_pos hε hs.1, mul_lt_mul_of_pos_left hs.2 hε⟩
      obtain ⟨hdu_tilde, hcd_tilde, hpde_tilde⟩ := hũ_pde (ε * s) hεs x
      have hdu : HasDerivAt (fun τ ↦ u_T τ x) (ε * deriv (fun r ↦ ũ r x) (ε * s)) s := by
        have hc := hdu_tilde.hasDerivAt.comp s ((hasDerivAt_id s).const_mul ε)
        simpa [Function.comp_def, u_T, mul_comm, mul_one] using hc
      have hI_deriv : HasDerivAt (fun τ ↦ ∫ r' in (0 : ℝ)..τ, u_T r' x) (u_T s x) s := by
        have hu_at : ContinuousAt (fun τ ↦ u_T τ x) s :=
          (hu_T_slice x).continuousAt (Icc_mem_nhds hs.1 hs.2)
        exact intervalIntegral.integral_hasDerivAt_right
          (hu_T_int x ⟨le_rfl, hT.le⟩ ⟨hs.1.le, hs.2.le⟩)
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (((hu_T_slice x).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
            (Ioo_mem_nhds hs.1 hs.2)) hu_at
      have hdv : HasDerivAt (fun τ ↦ v_T τ x) (-(u_T s x * v_T s x)) s := by
        have hd := (hI_deriv.neg.exp).const_mul (v₀ x)
        refine hd.congr_deriv ?_; dsimp only [v_T]; simp only [Pi.neg_apply]; ring
      have hv_cd : ContDiffAt ℝ 2 (v_T s) x :=
        (hv₀_cd.mul (hI_cd s (Ioo_subset_Icc_self hs)).neg.exp).contDiffAt
      refine ⟨hdu.differentiableAt, hcd_tilde, hdv.differentiableAt, hv_cd, ?_, hdv.deriv⟩
      have hv_eq : v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * s), ũ r' x)) = v_T s x := by
        have hch : (∫ τ in (0 : ℝ)..s, u_T τ x) = ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * s), ũ r' x := by
          simpa [u_T, smul_eq_mul, mul_zero] using
            intervalIntegral.integral_comp_mul_left (fun r' ↦ ũ r' x) hε.ne' (a := (0 : ℝ)) (b := s)
        simp only [v_T, hch]
      rw [hdu.deriv]
      calc ε * deriv (fun r ↦ ũ r x) (ε * s) - ε * deriv (deriv (ũ (ε * s))) x
          = ε * (deriv (fun r ↦ ũ r x) (ε * s) - deriv (deriv (ũ (ε * s))) x) := by ring
        _ = ε * (ε⁻¹ ^ 2 * ũ (ε * s) x *
              (v₀ x * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..(ε * s), ũ r' x)) - μ)) := by
            rw [hpde_tilde]
        _ = ε⁻¹ * u_T s x * (v_T s x - μ) := by rw [hv_eq]; dsimp only [u_T]; field_simp [hε.ne']
  exact ⟨ũ, Lip_u, Lip_F, hũ_sm, hũ_cont, hũ_0, hũ_bd, hũ_lip, hF_lip, hũ_fix, hũ_pde,
    fun s hs x ↦ (eq_of_isDiffSolOn hT hε (h.isDiffSolOn hT) hsol_on s hs x).1⟩

/-- Spatial $C^2$ regularity and uniform derivative bounds for the nutrient `v` on `[0, T] × ℝ`. -/
lemma nutrient_contDiff_two_and_bounds {T ε μ Mu Mv Mv1 Mv2 : ℝ}
    (hT : 0 < T) (hε : 0 < ε) {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀)
    (hv₀_d1_bd : ∀ x, |deriv v₀ x| ≤ Mv1)
    (hv₀_d2_bd : ∀ x, |deriv (deriv v₀) x| ≤ Mv2) :
    ∃ Bv0 Bv1 Bv2 : ℝ, 0 ≤ Bv0 ∧ 0 ≤ Bv1 ∧ 0 ≤ Bv2 ∧
      ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (v s) ∧ ∀ y,
        |v s y| ≤ Bv0 ∧ |deriv (v s) y| ≤ Bv1 ∧ |deriv (deriv (v s)) y| ≤ Bv2 := by
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hMv1 : 0 ≤ Mv1 := (abs_nonneg _).trans (hv₀_d1_bd 0)
  have hMv2 : 0 ≤ Mv2 := (abs_nonneg _).trans (hv₀_d2_bd 0)
  obtain ⟨hu_cd, _, _, _, hu_bds⟩ :=
    h.interior_regular hε hu₀_cd hu₀_nn hu₀_le hu₀_lip hv₀_cd hv₀_nn hv₀_le hv₀_lip
  obtain ⟨M, hM0, hM⟩ := hu_bds T hT
  obtain ⟨hI_cd, ⟨D₁, D₂, hD₁, hD₂, hI_bd⟩, -⟩ :=
    intervalIntegral_contDiff_two_and_bounds hT hM0 hM0 hM0
    (h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    (fun s hs ↦ hu_cd s hs.1.le)
    (fun s hs y ↦ (hM s hs y).1)
    (fun s hs y ↦ (hM s hs y).2.1.trans_eq (by ring))
  refine ⟨Mv, Mv1 + Mv * D₁, Mv2 + 2 * Mv1 * D₁ + Mv * (D₁ ^ 2 + D₂),
    hMv0, by positivity, by positivity, fun s hs ↦ ?_⟩
  have hv_eq : v s = fun y ↦ v₀ y * Real.exp (-∫ τ in (0 : ℝ)..s, u τ y) :=
    funext fun y ↦ h.v_eq_mul_exp_neg_integral hs.1 y
  refine ⟨hv_eq ▸ hv₀_cd.mul (hI_cd s hs).neg.exp, fun y ↦ ?_⟩
  let I : ℝ → ℝ := fun z ↦ ∫ τ in (0 : ℝ)..s, u τ z
  have hI_nn : 0 ≤ I y := intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
    h.nonneg_u hε hu₀_nn τ hτ.1 y
  have hexp_pos : 0 < Real.exp (-I y) := Real.exp_pos _
  have hexp_le1 : Real.exp (-I y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hI_nn)
  have hI_cd1 : ContDiff ℝ 1 I := (hI_cd s hs).of_le (by norm_num)
  have hI_d1_cd : ContDiff ℝ 1 (deriv I) := (contDiff_succ_iff_deriv.mp (hI_cd s hs)).2.2
  have hv₀_cd1 : ContDiff ℝ 1 v₀ := hv₀_cd.of_le (by norm_num)
  have hv₀_d1_cd : ContDiff ℝ 1 (deriv v₀) := (contDiff_succ_iff_deriv.mp hv₀_cd).2.2
  have hd_exp : HasDerivAt (fun z ↦ Real.exp (-I z)) (-Real.exp (-I y) * deriv I y) y := by
    have hd := ((hI_cd1.differentiable one_ne_zero y).hasDerivAt.neg).exp
    refine hd.congr_deriv ?_; simp only [Pi.neg_apply]; ring
  have hdv1 : HasDerivAt (v s)
      (deriv v₀ y * Real.exp (-I y) - v₀ y * Real.exp (-I y) * deriv I y) y := by
    rw [hv_eq]
    have hd := ((hv₀_cd1.differentiable one_ne_zero y).hasDerivAt).mul hd_exp
    refine hd.congr_deriv ?_; ring
  have hdv1_fun : deriv (v s) = fun z ↦
      deriv v₀ z * Real.exp (-I z) - v₀ z * Real.exp (-I z) * deriv I z := by
    ext z
    have hI_nn_z : 0 ≤ I z := intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦
      h.nonneg_u hε hu₀_nn τ hτ.1 z
    have hd_exp_z : HasDerivAt (fun w ↦ Real.exp (-I w)) (-Real.exp (-I z) * deriv I z) z := by
      have hd := ((hI_cd1.differentiable one_ne_zero z).hasDerivAt.neg).exp
      refine hd.congr_deriv ?_; simp only [Pi.neg_apply]; ring
    rw [hv_eq]
    have hd := ((hv₀_cd1.differentiable one_ne_zero z).hasDerivAt).mul hd_exp_z
    exact (hd.congr_deriv (by ring)).deriv
  have hdv2 : HasDerivAt (deriv (v s))
      (deriv (deriv v₀) y * Real.exp (-I y) - 2 * deriv v₀ y * Real.exp (-I y) * deriv I y +
        v₀ y * Real.exp (-I y) * (deriv I y ^ 2 - deriv (deriv I) y)) y := by
    rw [hdv1_fun]
    have ht1 := ((hv₀_d1_cd.differentiable one_ne_zero y).hasDerivAt).mul hd_exp
    have ht2 := (((hv₀_cd1.differentiable one_ne_zero y).hasDerivAt).mul hd_exp).mul
      ((hI_d1_cd.differentiable one_ne_zero y).hasDerivAt)
    refine (ht1.sub ht2).congr_deriv ?_; dsimp only [Pi.mul_apply]; ring
  have hv_y : v s y = v₀ y * Real.exp (-I y) := congr_fun hv_eq y
  have hv_nn : 0 ≤ v s y := hv_y ▸ mul_nonneg (hv₀_nn y) hexp_pos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg hv_nn, hv_y]
    exact (mul_le_of_le_one_right (hv₀_nn y) hexp_le1).trans (hv₀_le y)
  · rw [hdv1.deriv]
    have h1 : |deriv v₀ y * Real.exp (-I y)| ≤ Mv1 := by
      rw [abs_mul, abs_of_pos hexp_pos]
      exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le1).trans (hv₀_d1_bd y)
    have h2 : |v₀ y * Real.exp (-I y) * deriv I y| ≤ Mv * D₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hv₀_nn y), abs_of_pos hexp_pos]
      exact mul_le_mul ((mul_le_of_le_one_right (hv₀_nn y) hexp_le1).trans (hv₀_le y))
        (hI_bd s hs y).1 (abs_nonneg _) hMv0
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · rw [hdv2.deriv]
    have h1 : |deriv (deriv v₀) y * Real.exp (-I y)| ≤ Mv2 := by
      rw [abs_mul, abs_of_pos hexp_pos]
      exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le1).trans (hv₀_d2_bd y)
    have h2 : |2 * deriv v₀ y * Real.exp (-I y) * deriv I y| ≤ 2 * Mv1 * D₁ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hexp_pos]
      have h2a : 2 * |deriv v₀ y| * Real.exp (-I y) ≤ 2 * Mv1 :=
        (mul_le_of_le_one_right (by positivity) hexp_le1).trans
          (mul_le_mul_of_nonneg_left (hv₀_d1_bd y) (by norm_num))
      exact mul_le_mul h2a (hI_bd s hs y).1 (abs_nonneg _) (by positivity)
    have h3 : |v₀ y * Real.exp (-I y) * (deriv I y ^ 2 - deriv (deriv I) y)| ≤
        Mv * (D₁ ^ 2 + D₂) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hv₀_nn y), abs_of_pos hexp_pos]
      have hsq : |deriv I y ^ 2 - deriv (deriv I) y| ≤ D₁ ^ 2 + D₂ := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hI_bd s hs y).2)
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hI_bd s hs y).1 2
      exact mul_le_mul ((mul_le_of_le_one_right (hv₀_nn y) hexp_le1).trans (hv₀_le y))
        hsq (abs_nonneg _) hMv0
    calc |deriv (deriv v₀) y * Real.exp (-I y) - 2 * deriv v₀ y * Real.exp (-I y) * deriv I y +
            v₀ y * Real.exp (-I y) * (deriv I y ^ 2 - deriv (deriv I) y)|
        ≤ |deriv (deriv v₀) y * Real.exp (-I y) - 2 * deriv v₀ y * Real.exp (-I y) * deriv I y| +
            |v₀ y * Real.exp (-I y) * (deriv I y ^ 2 - deriv (deriv I) y)| := abs_add_le _ _
      _ ≤ |deriv (deriv v₀) y * Real.exp (-I y)| +
            |2 * deriv v₀ y * Real.exp (-I y) * deriv I y| +
            |v₀ y * Real.exp (-I y) * (deriv I y ^ 2 - deriv (deriv I) y)| := by
          linarith [abs_sub (deriv (deriv v₀) y * Real.exp (-I y))
            (2 * deriv v₀ y * Real.exp (-I y) * deriv I y)]
      _ ≤ Mv2 + 2 * Mv1 * D₁ + Mv * (D₁ ^ 2 + D₂) := by linarith

private lemma lipschitzWith_mul_of_bd {L₁ L₂ : ℝ≥0} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {f g : ℝ → ℝ} (hfL : LipschitzWith L₁ f) (hfB : ∀ y, |f y| ≤ B₁)
    (hgL : LipschitzWith L₂ g) (hgB : ∀ y, |g y| ≤ B₂) :
    LipschitzWith (L₁ * B₂.toNNReal + B₁.toNNReal * L₂) (fun y ↦ f y * g y) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ hB₁, Real.coe_toNNReal _ hB₂]
  have hsplit : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [hsplit]
  have h1 : |(f x - f y) * g x| ≤ (L₁ : ℝ) * |x - y| * B₂ := by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.dist_eq] using hfL.dist_le_mul x y) (hgB x)
      (abs_nonneg _) (by positivity)
  have h2 : |f y * (g x - g y)| ≤ B₁ * ((L₂ : ℝ) * |x - y|) := by
    rw [abs_mul]
    exact mul_le_mul (hfB y) (by simpa [Real.dist_eq] using hgL.dist_le_mul x y)
      (abs_nonneg _) hB₁
  calc |(f x - f y) * g x + f y * (g x - g y)|
      ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ ≤ (L₁ : ℝ) * |x - y| * B₂ + B₁ * ((L₂ : ℝ) * |x - y|) := add_le_add h1 h2
    _ = ((L₁ : ℝ) * B₂ + B₁ * (L₂ : ℝ)) * |x - y| := by ring

private lemma slab_duhamel_contDiff_three_and_bound {T ε μ Mu Mv Mv1 Mv2 r₀ : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hr₀ : 0 < r₀) (hr₀R : r₀ < ε * T)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀)
    (hv₀_d1_bd : ∀ x, |deriv v₀ x| ≤ Mv1) (hv₀_d2_bd : ∀ x, |deriv (deriv v₀) x| ≤ Mv2) :
    let R := ε * T
    let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
    let K := (Mv + |μ|) / ε ^ 2 + 1
    ∃ (ũ : ℝ → ℝ → ℝ) (Lip_u Lip_F : ℝ≥0) (M₃ : ℝ),
      0 ≤ M₃ ∧
      StronglyMeasurable (Function.uncurry ũ) ∧
      ContinuousOn (Function.uncurry ũ) (Icc 0 R ×ˢ univ) ∧
      (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ ũ r x ∧ ũ r x ≤ U_max) ∧
      (∀ r ∈ Icc 0 R, LipschitzWith Lip_u (ũ r)) ∧
      (∀ s ∈ Icc 0 R, HolderWith Lip_F 1 (clampedForcing ε μ K U_max v₀ ũ s)) ∧
      (∀ r ∈ Ioc 0 R, ∀ x, ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) ∧
      (∀ s ∈ Icc 0 T, ∀ x, u s x = ũ (ε * s) x) ∧
      (∀ s ∈ Icc r₀ R, ContDiff ℝ 3 (ũ s) ∧ ∀ y, |iteratedDeriv 3 (ũ s) y| ≤ M₃) := by
  intro R U_max K
  obtain ⟨Lu, hLu⟩ := hu₀_lip
  obtain ⟨Lv, hLv⟩ := hv₀_lip
  obtain ⟨ũ, Lip_u, Lip_F, hũ_sm, hũ_cont, _, hũ_bd, hũ_lip, hF_lip, hũ_fix, _, hu_eq⟩ :=
    exists_slab_duhamel_repr hT hε h hu₀_cd hu₀_nn hu₀_le hLu hv₀_cd hv₀_nn hv₀_le hLv
  obtain ⟨Bv0, Bv1, Bv2, hBv0, hBv1, hBv2, hv_reg⟩ := nutrient_contDiff_two_and_bounds hT hε h
    hu₀_cd hu₀_nn hu₀_le ⟨Lu, hLu⟩ hv₀_cd hv₀_nn hv₀_le ⟨Lv, hLv⟩ hv₀_d1_bd hv₀_d2_bd
  obtain ⟨_, _, _, _, hu_bds⟩ := h.interior_regular hε hu₀_cd hu₀_nn hu₀_le ⟨Lu, hLu⟩
    hv₀_cd hv₀_nn hv₀_le ⟨Lv, hLv⟩
  obtain ⟨M, hM0, hM⟩ := hu_bds T hT
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hR : 0 < R := mul_pos hε hT
  have hU0 : 0 ≤ U_max := add_nonneg (mul_nonneg hMu0 (Real.exp_pos _).le) zero_le_one
  have hKpos : 0 < K := add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg hMv0 (abs_nonneg μ))
    (sq_nonneg ε)) zero_lt_one
  set F : ℝ → ℝ → ℝ := clampedForcing ε μ K U_max v₀ ũ
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  have hMF0 : 0 ≤ M_F := by positivity
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_clampedForcing hv₀_cd.continuous hũ_sm
  have hF_bd : ∀ s ∈ Icc 0 R, ∀ y, ‖F s y‖ ≤ M_F := fun s hs y ↦
    (clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le ũ hs y).2.2
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  set r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hr₁_lt : r₁ < r₀ := half_lt_self hr₀
  have hr₁R : r₁ < R := hr₁_lt.trans hr₀R
  have hF_formula : ∀ τ ∈ Icc r₁ R, ∀ y,
      F τ y = Real.exp (K * τ) * (ε⁻¹ ^ 2 * (v (τ / ε) y - μ) + K) * u (τ / ε) y := by
    intro τ hτ y
    have hτ_div : τ / ε ∈ Icc 0 T :=
      ⟨div_nonneg (hr₁.le.trans hτ.1) hε.le, (div_le_iff₀ hε).mpr (by linarith [hτ.2])⟩
    have hu_eq' : ũ τ y = u (τ / ε) y := by
      have := hu_eq (τ / ε) hτ_div y
      rw [mul_div_cancel₀ τ hε.ne'] at this
      exact this.symm
    have hcl_u : clamp0 U_max (ũ τ y) = ũ τ y :=
      clamp0_eq_self (hũ_bd τ ⟨hr₁.le.trans hτ.1, hτ.2⟩ y).1
        (hũ_bd τ ⟨hr₁.le.trans hτ.1, hτ.2⟩ y).2
    have hcl_v : clampedNutrient ε U_max v₀ ũ τ y = v (τ / ε) y := by
      rw [clampedNutrient_def, h.v_eq_mul_exp_neg_integral hτ_div.1 y]
      congr 2
      have hcongr : (∫ r' in (0 : ℝ)..τ, clamp0 U_max (ũ r' y)) = ∫ r' in (0 : ℝ)..τ, ũ r' y := by
        refine intervalIntegral.integral_congr fun r' hr' ↦ ?_
        rw [uIcc_of_le (hr₁.le.trans hτ.1)] at hr'
        exact clamp0_eq_self (hũ_bd r' ⟨hr'.1, hr'.2.trans hτ.2⟩ y).1
          (hũ_bd r' ⟨hr'.1, hr'.2.trans hτ.2⟩ y).2
      rw [hcongr]
      have hch : (∫ ρ in (0 : ℝ)..(τ / ε), u ρ y) = ε⁻¹ * ∫ r' in (0 : ℝ)..τ, ũ r' y := by
        have hcongr_u : (∫ ρ in (0 : ℝ)..(τ / ε), u ρ y) =
            ∫ ρ in (0 : ℝ)..(τ / ε), ũ (ε * ρ) y := by
          refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
          rw [uIcc_of_le hτ_div.1] at hρ
          exact hu_eq ρ ⟨hρ.1, hρ.2.trans hτ_div.2⟩ y
        rw [hcongr_u]
        have := intervalIntegral.integral_comp_mul_left (fun r' ↦ ũ r' y) hε.ne'
          (a := (0 : ℝ)) (b := τ / ε)
        simpa [smul_eq_mul, mul_zero, mul_div_cancel₀ τ hε.ne'] using this
      rw [hch]
    dsimp only [F]
    rw [clampedForcing_of_nonneg ε μ K U_max v₀ ũ (hr₁.le.trans hτ.1), hcl_v, hcl_u, hu_eq']
  set Mu2 : ℝ := M * ((r₁ / ε) ^ (-1 / 2 : ℝ) + 1)
  have hMu2 : 0 ≤ Mu2 := by positivity
  set C_coef0 : ℝ := ε⁻¹ ^ 2 * (Bv0 + |μ|) + K
  set C_coef1 : ℝ := ε⁻¹ ^ 2 * Bv1
  set C_coef2 : ℝ := ε⁻¹ ^ 2 * Bv2
  set M_F1 : ℝ := Real.exp (K * R) * (C_coef1 * U_max + C_coef0 * M)
  set M_F2 : ℝ := Real.exp (K * R) * (C_coef2 * U_max + 2 * C_coef1 * M + C_coef0 * Mu2)
  have hMF1 : 0 ≤ M_F1 := by positivity
  have hMF2 : 0 ≤ M_F2 := by positivity
  have hF_d12 : ∀ τ ∈ Icc r₁ R, ∀ y,
      |deriv (F τ) y| ≤ M_F1 ∧ |deriv (deriv (F τ)) y| ≤ M_F2 := by
    intro τ hτ y
    have hτ_div : τ / ε ∈ Ioc 0 T :=
      ⟨div_pos (hr₁.trans_le hτ.1) hε, (div_le_iff₀ hε).mpr (by linarith [hτ.2])⟩
    have hτ_cc : τ / ε ∈ Icc 0 T := Ioc_subset_Icc_self hτ_div
    have hu_eq' : ũ τ y = u (τ / ε) y := by
      have := hu_eq (τ / ε) hτ_cc y
      rw [mul_div_cancel₀ τ hε.ne'] at this
      exact this.symm
    have hu0 : |u (τ / ε) y| ≤ U_max := by
      rw [← hu_eq', abs_of_nonneg (hũ_bd τ ⟨hr₁.le.trans hτ.1, hτ.2⟩ y).1]
      exact (hũ_bd τ ⟨hr₁.le.trans hτ.1, hτ.2⟩ y).2
    have hu1 : |deriv (u (τ / ε)) y| ≤ M := (hM (τ / ε) hτ_div y).1
    have hu2 : |deriv (deriv (u (τ / ε))) y| ≤ Mu2 := by
      refine (hM (τ / ε) hτ_div y).2.1.trans ?_
      have hrp : (τ / ε) ^ (-1 / 2 : ℝ) ≤ (r₁ / ε) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hr₁ hε)
          (div_le_div_of_nonneg_right hτ.1 hε.le) (by norm_num)
      dsimp only [Mu2]; nlinarith
    have hv0 : |v (τ / ε) y| ≤ Bv0 := ((hv_reg (τ / ε) hτ_cc).2 y).1
    have hv1 : |deriv (v (τ / ε)) y| ≤ Bv1 := ((hv_reg (τ / ε) hτ_cc).2 y).2.1
    have hv2 : |deriv (deriv (v (τ / ε))) y| ≤ Bv2 := ((hv_reg (τ / ε) hτ_cc).2 y).2.2
    have hu_cd2 : ContDiff ℝ 2 (u (τ / ε)) :=
      (h.interior_regular hε hu₀_cd hu₀_nn hu₀_le ⟨Lu, hLu⟩ hv₀_cd hv₀_nn hv₀_le ⟨Lv, hLv⟩).1
        (τ / ε) hτ_cc.1
    have hv_cd2 : ContDiff ℝ 2 (v (τ / ε)) := (hv_reg (τ / ε) hτ_cc).1
    have hF_fun : F τ = fun z ↦ Real.exp (K * τ) *
        (ε⁻¹ ^ 2 * (v (τ / ε) z - μ) + K) * u (τ / ε) z :=
      funext (hF_formula τ hτ)
    let A : ℝ → ℝ := fun z ↦ ε⁻¹ ^ 2 * (v (τ / ε) z - μ) + K
    have hA0 : ∀ z, |A z| ≤ C_coef0 := fun z ↦ by
      have hv0' := ((hv_reg (τ / ε) hτ_cc).2 z).1
      dsimp only [A, C_coef0]
      calc |ε⁻¹ ^ 2 * (v (τ / ε) z - μ) + K|
          ≤ |ε⁻¹ ^ 2 * (v (τ / ε) z - μ)| + |K| := abs_add_le _ _
        _ ≤ ε⁻¹ ^ 2 * (Bv0 + |μ|) + K := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hKpos]
            have hvμ : |v (τ / ε) z - μ| ≤ Bv0 + |μ| := by
              have h1 := abs_sub_le (v (τ / ε) z) 0 μ
              rw [sub_zero, zero_sub, abs_neg] at h1
              linarith [h1, hv0']
            linarith [mul_le_mul_of_nonneg_left hvμ (sq_nonneg ε⁻¹)]
    have hdA : ∀ z, HasDerivAt A (ε⁻¹ ^ 2 * deriv (v (τ / ε)) z) z := fun z ↦ by
      have hd := (((hv_cd2.differentiable (by norm_num) z).hasDerivAt.sub_const μ).const_mul
        (ε⁻¹ ^ 2)).add_const K
      refine hd.congr_deriv ?_; ring
    have hdA_fun : deriv A = fun z ↦ ε⁻¹ ^ 2 * deriv (v (τ / ε)) z :=
      funext fun z ↦ (hdA z).deriv
    have hddA : HasDerivAt (deriv A) (ε⁻¹ ^ 2 * deriv (deriv (v (τ / ε))) y) y := by
      rw [hdA_fun]
      have hv_d1 : ContDiff ℝ 1 (deriv (v (τ / ε))) :=
        (contDiff_succ_iff_deriv (n := 1)).mp hv_cd2 |>.2.2
      exact (hv_d1.differentiable one_ne_zero y).hasDerivAt.const_mul (ε⁻¹ ^ 2)
    have hdF1 : ∀ z, HasDerivAt (F τ) (Real.exp (K * τ) *
        (deriv A z * u (τ / ε) z + A z * deriv (u (τ / ε)) z)) z := fun z ↦ by
      have hF_fun' : F τ = fun y ↦ Real.exp (K * τ) * (A y * u (τ / ε) y) := by
        rw [hF_fun]
        ext y
        dsimp [A]
        ring
      rw [hF_fun']
      have hA_diff := (hdA z).congr_deriv (hdA z).deriv.symm
      have hd := (hA_diff.mul ((hu_cd2.differentiable (by norm_num) z).hasDerivAt)).const_mul
        (Real.exp (K * τ))
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hdF1_fun : deriv (F τ) = fun z ↦ Real.exp (K * τ) *
        (deriv A z * u (τ / ε) z + A z * deriv (u (τ / ε)) z) :=
      funext fun z ↦ (hdF1 z).deriv
    have hdF2 : HasDerivAt (deriv (F τ)) (Real.exp (K * τ) *
        ((deriv (deriv A) y * u (τ / ε) y + deriv A y * deriv (u (τ / ε)) y) +
          (deriv A y * deriv (u (τ / ε)) y + A y * deriv (deriv (u (τ / ε))) y))) y := by
      rw [hdF1_fun]
      have hu_d1 : ContDiff ℝ 1 (deriv (u (τ / ε))) :=
        (contDiff_succ_iff_deriv (n := 1)).mp hu_cd2 |>.2.2
      have hA_d1 : ContDiff ℝ 1 (deriv A) := by
        rw [hdA_fun]; exact contDiff_const.mul ((contDiff_succ_iff_deriv (n := 1)).mp hv_cd2 |>.2.2)
      have hA_diff : HasDerivAt A (deriv A y) y := (hdA y).congr_deriv (hdA y).deriv.symm
      have ht1 := (hA_d1.differentiable one_ne_zero y).hasDerivAt.mul
        (hu_cd2.differentiable (by norm_num) y).hasDerivAt
      have ht2 := hA_diff.mul (hu_d1.differentiable one_ne_zero y).hasDerivAt
      exact ((ht1.add ht2).const_mul (Real.exp (K * τ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hexp_le : Real.exp (K * τ) ≤ Real.exp (K * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hKpos.le)
    have hdA_y : |deriv A y| ≤ C_coef1 := by
      rw [(hdA y).deriv, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hv1 (sq_nonneg _)
    have hddA_y : |deriv (deriv A) y| ≤ C_coef2 := by
      rw [hddA.deriv, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [(hdF1 y).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum : |deriv A y * u (τ / ε) y + A y * deriv (u (τ / ε)) y| ≤
          C_coef1 * U_max + C_coef0 * M := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul hdA_y hu0 (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul (hA0 y) hu1 (abs_nonneg _) (by positivity)
      exact mul_le_mul hexp_le hsum (abs_nonneg _) (Real.exp_pos _).le
    · rw [hdF2.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsum : |(deriv (deriv A) y * u (τ / ε) y + deriv A y * deriv (u (τ / ε)) y) +
          (deriv A y * deriv (u (τ / ε)) y + A y * deriv (deriv (u (τ / ε))) y)| ≤
          C_coef2 * U_max + 2 * C_coef1 * M + C_coef0 * Mu2 := by
        have h1 : |deriv (deriv A) y * u (τ / ε) y| ≤ C_coef2 * U_max := by
          rw [abs_mul]; exact mul_le_mul hddA_y hu0 (abs_nonneg _) (by positivity)
        have h2 : |deriv A y * deriv (u (τ / ε)) y| ≤ C_coef1 * M := by
          rw [abs_mul]; exact mul_le_mul hdA_y hu1 (abs_nonneg _) (by positivity)
        have h3 : |A y * deriv (deriv (u (τ / ε))) y| ≤ C_coef0 * Mu2 := by
          rw [abs_mul]; exact mul_le_mul (hA0 y) hu2 (abs_nonneg _) (by positivity)
        linarith [abs_add_le (deriv (deriv A) y * u (τ / ε) y + deriv A y * deriv (u (τ / ε)) y)
          (deriv A y * deriv (u (τ / ε)) y + A y * deriv (deriv (u (τ / ε))) y),
          abs_add_le (deriv (deriv A) y * u (τ / ε) y) (deriv A y * deriv (u (τ / ε)) y),
          abs_add_le (deriv A y * deriv (u (τ / ε)) y) (A y * deriv (deriv (u (τ / ε))) y)]
      exact mul_le_mul hexp_le hsum (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨Ck0, hCk0⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 0
  obtain ⟨Ck1, hCk1⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1
  obtain ⟨Ck2, hCk2⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2
  obtain ⟨Ck3, hCk3⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 3
  obtain ⟨Cd₂, hCd₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ) (α := 1) zero_lt_one
  set B_cp3 : ℝ := max Ck3 0 * r₀ ^ (-(3 : ℝ) / 2) * Mu
  set B_a3 : ℝ := max Ck3 0 * r₁ ^ (-(3 : ℝ) / 2) * M_F * r₁
  set B_b3 : ℝ := max Cd₂ 0 * M_F2 * R ^ (1 / 2 : ℝ)
  refine ⟨ũ, Lip_u, Lip_F, B_cp3 + B_a3 + B_b3, by positivity,
    hũ_sm, hũ_cont, hũ_bd, hũ_lip, hF_lip, hũ_fix, hu_eq, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hr₀.trans_le hs.1
  have hs_r₁ : r₁ < s := hr₁_lt.trans_le hs.1
  have hs_sub_r₁ : 0 < s - r₁ := sub_pos.mpr hs_r₁
  have hcd_cp : ContDiff ℝ 3 (heatCauchyPotential u₀ s) := by
    rw [heatCauchyPotential_eq_convolution_fun u₀ hs_pos]
    exact (contDiff_heatKernel_convolution hs_pos (ae_of_all _ hu₀_norm)).of_le (by simp)
  have hbd_cp : ∀ y, ‖iteratedFDeriv ℝ 3 (heatCauchyPotential u₀ s) y‖ ≤ B_cp3 := fun y ↦ by
    rw [heatCauchyPotential_eq_convolution_fun u₀ hs_pos]
    have h1 := norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) hs_pos
      (ae_of_all _ hu₀_norm) 3 y
    have h2 : (∫ z : ℝ, ‖iteratedFDeriv ℝ 3 (heatKernel s : ℝ → ℝ) z‖) ≤
        max Ck3 0 * r₀ ^ (-(3 : ℝ) / 2) := by
      refine (hCk3 s hs_pos).trans ?_
      have hrp : s ^ (-(3 : ℝ) / 2) ≤ r₀ ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hr₀ hs.1 (by norm_num)
      exact mul_le_mul (le_max_left _ _) hrp (Real.rpow_nonneg hs_pos.le _) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hMu0)
  let I_A : ℝ → ℝ := fun y ↦ ∫ τ in (0 : ℝ)..r₁, (heatKernel (s - τ) ⋆ F τ) y
  let bound_A : ℕ → ℝ → ℝ := fun k _ ↦
    (if k = 0 then max Ck0 0 * r₁ ^ (-(0 : ℝ) / 2)
     else if k = 1 then max Ck1 0 * r₁ ^ (-(1 : ℝ) / 2)
     else if k = 2 then max Ck2 0 * r₁ ^ (-(2 : ℝ) / 2)
     else max Ck3 0 * r₁ ^ (-(3 : ℝ) / 2)) * M_F
  have hA_cd_slice : ∀ᵐ τ ∂volume.restrict (Ι 0 r₁), ContDiff ℝ 3 (fun y ↦ (heatKernel (s -
    τ) ⋆ F τ) y) := by
    rw [uIoc_of_le hr₁.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hsτ : 0 < s - τ := by linarith [hτ.2, hs.1, hr₁_lt]
    exact (contDiff_heatKernel_convolution hsτ
      (ae_of_all _ (hF_bd τ ⟨hτ.1.le, hτ.2.trans (hr₁R.le)⟩))).of_le (by simp)
  have hA_meas : ∀ k ≤ 3, ∀ y,
      AEStronglyMeasurable (fun τ ↦ iteratedFDeriv ℝ k (heatKernel (s - τ) ⋆ F τ) y)
        (volume.restrict (Ι 0 r₁)) := by
    intro k _ y
    obtain ⟨Φ, hΦ_sm, hΦ_eq⟩ := exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution
      (E := ℝ) (F := ℝ) hF_sm k y
    rw [uIoc_of_le hr₁.le]
    refine (hΦ_sm.comp_measurable
        (measurable_id.prodMk ((measurable_const (a := s)).sub measurable_id)))
      |>.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hsτ : 0 < s - τ := by linarith [hτ.2, hs.1, hr₁_lt]
    exact hΦ_eq τ (s - τ) M_F hsτ (ae_of_all _ (hF_bd τ ⟨hτ.1.le, hτ.2.trans hr₁R.le⟩))
  have hA_hub : ∀ k ≤ 3, ∀ᵐ τ ∂volume.restrict (Ι 0 r₁), ∀ y,
      ‖iteratedFDeriv ℝ k (heatKernel (s - τ) ⋆ F τ) y‖ ≤ bound_A k τ := by
    intro k hk
    rw [uIoc_of_le hr₁.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ y
    have hsτ : r₁ ≤ s - τ := by dsimp only [r₁] at *; linarith [hτ.2, hs.1]
    have hsτ_pos : 0 < s - τ := hr₁.trans_le hsτ
    have h1 := norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) hsτ_pos
      (ae_of_all _ (hF_bd τ ⟨hτ.1.le, hτ.2.trans hr₁R.le⟩)) k y
    have hck : (∫ z : ℝ, ‖iteratedFDeriv ℝ k (heatKernel (s - τ) : ℝ → ℝ) z‖) * M_F ≤
        bound_A k τ := by
      refine mul_le_mul_of_nonneg_right ?_ hMF0
      interval_cases k
      · simp only [↓reduceIte]
        have h2 := (hCk0 (s - τ) hsτ_pos).trans (mul_le_mul (le_max_left Ck0 0)
          (Real.rpow_le_rpow_of_nonpos (z := -(↑(0 : ℕ) : ℝ) / 2) hr₁ hsτ (by norm_num))
          (Real.rpow_nonneg hsτ_pos.le _) (by positivity))
        simpa using h2
      · simp only [one_ne_zero, ↓reduceIte]
        have h2 := (hCk1 (s - τ) hsτ_pos).trans (mul_le_mul (le_max_left Ck1 0)
          (Real.rpow_le_rpow_of_nonpos (z := -(↑(1 : ℕ) : ℝ) / 2) hr₁ hsτ (by norm_num))
          (Real.rpow_nonneg hsτ_pos.le _) (by positivity))
        simpa using h2
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        have h2 := (hCk2 (s - τ) hsτ_pos).trans (mul_le_mul (le_max_left Ck2 0)
          (Real.rpow_le_rpow_of_nonpos (z := -(2 : ℝ) / 2) hr₁ hsτ (by norm_num))
          (Real.rpow_nonneg hsτ_pos.le _) (by positivity))
        simpa using h2
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
        have h2 := (hCk3 (s - τ) hsτ_pos).trans (mul_le_mul (le_max_left Ck3 0)
          (Real.rpow_le_rpow_of_nonpos (z := -(3 : ℝ) / 2) hr₁ hsτ (by norm_num))
          (Real.rpow_nonneg hsτ_pos.le _) (by positivity))
        simpa using h2
    exact h1.trans hck
  have hcd_A : ContDiff ℝ 3 I_A := contDiff_intervalIntegral hA_cd_slice hA_meas
    (fun k _ ↦ intervalIntegrable_const) hA_hub
  have hbd_A : ∀ y, ‖iteratedFDeriv ℝ 3 I_A y‖ ≤ B_a3 := fun y ↦ by
    rw [iteratedFDeriv_intervalIntegral hA_cd_slice hA_meas (fun k _ ↦ intervalIntegrable_const)
      hA_hub le_rfl]
    dsimp only
    have hconst : ∀ τ ∈ Ι (0 : ℝ) r₁,
        ‖iteratedFDeriv ℝ 3 (fun z ↦ (heatKernel (s - τ) ⋆ F τ) z) y‖ ≤
          max Ck3 0 * r₁ ^ (-(3 : ℝ) / 2) * M_F := fun τ hτ ↦ by
      rw [uIoc_of_le hr₁.le] at hτ
      have hsτ : r₁ ≤ s - τ := by dsimp only [r₁] at *; linarith [hτ.2, hs.1]
      have hsτ_pos : 0 < s - τ := hr₁.trans_le hsτ
      have h1 := norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) hsτ_pos
        (ae_of_all _ (hF_bd τ ⟨hτ.1.le, hτ.2.trans hr₁R.le⟩)) 3 y
      have h2 : (∫ z : ℝ, ‖iteratedFDeriv ℝ 3 (heatKernel (s - τ) : ℝ → ℝ) z‖) ≤
          max Ck3 0 * r₁ ^ (-(3 : ℝ) / 2) := by
        have h2' := (hCk3 (s - τ) hsτ_pos).trans (mul_le_mul (le_max_left Ck3 0)
          (Real.rpow_le_rpow_of_nonpos hr₁ hsτ (by norm_num))
          (Real.rpow_nonneg hsτ_pos.le _) (by positivity))
        simpa using h2'
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hMF0)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hconst).trans_eq ?_
    rw [sub_zero, abs_of_pos hr₁]
  let F₁ : ℝ → ℝ → ℝ := fun σ y ↦ F (r₁ + σ) y
  let dF₁ : ℝ → ℝ → ℝ := fun σ y ↦ if σ ∈ Icc 0 (R - r₁) then deriv (F₁ σ) y else 0
  have hdF₁_eq : ∀ σ ∈ Icc 0 (R - r₁), dF₁ σ = deriv (F₁ σ) := fun σ hσ ↦
    funext fun y ↦ ite_eq_left_iff.mpr fun hc ↦ (hc hσ).elim
  have hF₁_cd2 : ∀ σ ∈ Icc 0 (R - r₁), ContDiff ℝ 2 (F₁ σ) := by
    intro σ hσ
    have hτ : r₁ + σ ∈ Icc r₁ R := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hτ_div : (r₁ + σ) / ε ∈ Ioc 0 T :=
      ⟨div_pos (hr₁.trans_le hτ.1) hε, (div_le_iff₀ hε).mpr (by linarith [hτ.2])⟩
    have hfun : F₁ σ = fun z ↦ Real.exp (K * (r₁ + σ)) *
        (ε⁻¹ ^ 2 * (v ((r₁ + σ) / ε) z - μ) + K) * u ((r₁ + σ) / ε) z :=
      funext (hF_formula (r₁ + σ) hτ)
    rw [hfun]
    have hu_cd2 := (h.interior_regular hε hu₀_cd hu₀_nn hu₀_le ⟨Lu, hLu⟩
      hv₀_cd hv₀_nn hv₀_le ⟨Lv, hLv⟩).1 ((r₁ + σ) / ε) hτ_div.1.le
    have hv_cd2 := (hv_reg ((r₁ + σ) / ε) (Ioc_subset_Icc_self hτ_div)).1
    exact (contDiff_const.mul ((contDiff_const.mul (hv_cd2.sub contDiff_const)).add
      contDiff_const)).mul hu_cd2
  have hF₁_sm : StronglyMeasurable (Function.uncurry F₁) :=
    hF_sm.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hF₁_bd : ∀ σ ∈ Icc 0 (R - r₁), ∀ y, ‖F₁ σ y‖ ≤ M_F := fun σ hσ y ↦
    hF_bd (r₁ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y
  have hdF₁_bd : ∀ σ ∈ Icc 0 (R - r₁), ∀ y, ‖dF₁ σ y‖ ≤ M_F1 := fun σ hσ y ↦ by
    rw [hdF₁_eq σ hσ, Real.norm_eq_abs]
    exact (hF_d12 (r₁ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y).1
  have hdF₁_lip : ∀ σ ∈ Icc 0 (R - r₁), HolderWith M_F2.toNNReal 1 (dF₁ σ) := by
    intro σ hσ
    rw [hdF₁_eq σ hσ]
    have hτ : r₁ + σ ∈ Icc r₁ R := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hd1_cd1 : ContDiff ℝ 1 (deriv (F₁ σ)) :=
      (contDiff_succ_iff_deriv (n := 1)).mp (hF₁_cd2 σ hσ) |>.2.2
    refine (lipschitzWith_of_nnNorm_deriv_le (hd1_cd1.differentiable one_ne_zero)
      fun y ↦ ?_).holderWith
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hMF2]
    exact (hF_d12 (r₁ + σ) hτ y).2
  have hdF₁_sm : StronglyMeasurable (Function.uncurry dF₁) := by
    let q : ℕ → ℝ × ℝ → ℝ := fun n p ↦
      if p.1 ∈ Icc 0 (R - r₁) then
        ((n : ℝ) + 1) * (F₁ p.1 (p.2 + ((n : ℝ) + 1)⁻¹) - F₁ p.1 p.2)
      else 0
    have hq_sm : ∀ n : ℕ, StronglyMeasurable (q n) := fun n ↦
      (((hF₁_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub
        hF₁_sm).const_mul ((n : ℝ) + 1)).ite
        (measurableSet_Icc.preimage measurable_fst) stronglyMeasurable_const
    refine stronglyMeasurable_of_tendsto atTop hq_sm (tendsto_pi_nhds.mpr fun ⟨σ, y⟩ ↦ ?_)
    by_cases hσ : σ ∈ Icc 0 (R - r₁)
    · have hd := ((hF₁_cd2 σ hσ).differentiable (by norm_num) y).hasDerivAt
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp htend
      rw [Function.uncurry_apply_pair, hdF₁_eq σ hσ]
      refine hslope.congr fun n ↦ ?_
      dsimp only [q, Function.comp_def, smul_eq_mul]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hσ).elim, inv_inv]
    · simp only [q, Function.uncurry_apply_pair, dF₁, hσ, ↓reduceIte]
      exact tendsto_const_nhds
  set τ_s : ℝ := s - r₁
  have hτ_s_le : τ_s ≤ R - r₁ := sub_le_sub_right hs.2 r₁
  have hF_ae : ∀ᵐ σ ∂volume.restrict (Ioo 0 s), ∀ᵐ y, ‖F σ y‖ ≤ M_F :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦ ae_of_all _ fun y ↦
      hF_bd σ ⟨hσ.1.le, hσ.2.le.trans hs.2⟩ y
  have hF₁_ae : ∀ᵐ σ ∂volume.restrict (Ioo 0 τ_s), ∀ᵐ y, ‖F₁ σ y‖ ≤ M_F :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦ ae_of_all _ fun y ↦
      hF₁_bd σ ⟨hσ.1.le, hσ.2.le.trans hτ_s_le⟩ y
  have hdF₁_ae : ∀ᵐ σ ∂volume.restrict (Ioo 0 τ_s), ∀ᵐ y, ‖dF₁ σ y‖ ≤ M_F1 :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦ ae_of_all _ fun y ↦
      hdF₁_bd σ ⟨hσ.1.le, hσ.2.le.trans hτ_s_le⟩ y
  have hdF₁_lip_ae : ∀ᵐ σ ∂volume.restrict (Ioo 0 τ_s), HolderWith M_F2.toNNReal 1 (dF₁ σ) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦
      hdF₁_lip σ ⟨hσ.1.le, hσ.2.le.trans hτ_s_le⟩
  have hduh_split : heatDuhamelPotential F s = I_A + heatDuhamelPotential F₁ τ_s := by
    ext y
    rw [Pi.add_apply, heatDuhamelPotential_def, heatDuhamelPotential_def]
    have hint_all := intervalIntegrable_heatKernel_convolution hF_sm hF_ae hs_pos y
    have hint_A : IntervalIntegrable (fun τ ↦ (heatKernel (s - τ) ⋆ F τ) y) volume 0 r₁ :=
      hint_all.mono_set (by
        rw [uIcc_of_le hr₁.le, uIcc_of_le hs_pos.le]; exact Icc_subset_Icc_right hs_r₁.le)
    have hint_B : IntervalIntegrable (fun τ ↦ (heatKernel (s - τ) ⋆ F τ) y) volume r₁ s :=
      hint_all.mono_set (by
        rw [uIcc_of_le hs_r₁.le, uIcc_of_le hs_pos.le]; exact Icc_subset_Icc_left hr₁.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_A hint_B]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun τ ↦ (heatKernel (s - τ) ⋆ F τ) y) r₁ (a := (0 : ℝ)) (b := τ_s)
    simp only [zero_add, show τ_s + r₁ = s by dsimp only [τ_s]; ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hsub : s - (σ + r₁) = τ_s - σ := by dsimp only [τ_s]; ring
    have hadd : σ + r₁ = r₁ + σ := add_comm σ r₁
    dsimp only [F₁]
    rw [hsub, hadd]
  have hd_duh₁ : deriv (heatDuhamelPotential F₁ τ_s) = heatDuhamelPotential dF₁ τ_s := by
    ext y
    rw [← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDeriv_heatDuhamelPotential hF₁_sm hF₁_ae hs_sub_r₁ (k := 1) le_rfl]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ 1)
    have hint1 := intervalIntegrable_iteratedFDeriv_heatKernel_convolution hF₁_sm hF₁_ae
      hs_sub_r₁ (k := 1) le_rfl y
    change L (∫ σ in (0 : ℝ)..τ_s, iteratedFDeriv ℝ 1 (heatKernel (τ_s - σ) ⋆ F₁ σ) y) = _
    rw [← L.intervalIntegral_comp_comm hint1, heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ σ : ℝ, σ ≠ τ_s := by simp [ae_iff]
    filter_upwards [hne] with σ hσ_ne hσ_mem
    rw [uIoc_of_le hs_sub_r₁.le] at hσ_mem
    have hσ_lt : σ < τ_s := lt_of_le_of_ne hσ_mem.2 hσ_ne
    have hτ_pos : 0 < τ_s - σ := sub_pos.mpr hσ_lt
    have hσ_cc : σ ∈ Icc 0 (R - r₁) := ⟨hσ_mem.1.le, hσ_mem.2.trans hτ_s_le⟩
    have hF₁_cd1 : ContDiff ℝ 1 (F₁ σ) := (hF₁_cd2 σ hσ_cc).of_le one_le_two
    have hF₁_fd_bd : ∀ z, ‖fderiv ℝ (F₁ σ) z‖ ≤ M_F1 := fun z ↦
      ContinuousLinearMap.opNorm_le_bound _ hMF1 fun v ↦ by
        nth_rw 1 [← mul_one v, ← smul_eq_mul v 1]
        rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hF_d12 (r₁ + σ) ⟨by linarith [hσ_cc.1], by linarith [hσ_cc.2]⟩ z).1 (abs_nonneg v)
    change (iteratedFDeriv ℝ 1 (heatKernel (τ_s - σ) ⋆ F₁ σ) y) (fun _ ↦ 1) =
      (heatKernel (τ_s - σ) ⋆ dF₁ σ) y
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one,
      ← heatCauchyPotential_eq_convolution_fun (F₁ σ) hτ_pos,
      ← fderiv_apply_one_eq_deriv, fderiv_heatCauchyPotential hF₁_cd1 hF₁_fd_bd,
      heatCauchyPotential_def, ← heatCauchyPotential_eq_convolution_fun (dF₁ σ) hτ_pos,
      heatCauchyPotential_def]
    have hint_cp : Integrable (fun z : ℝ ↦
        heatKernel (1 : ℝ) z • fderiv ℝ (F₁ σ) (y - Real.sqrt (τ_s - σ) • z)) :=
      integrable_heatKernel_one_smul_sub_smul_of_norm_le
        (hF₁_cd1.continuous_fderiv one_ne_zero) hF₁_fd_bd y _
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ z : ℝ, heatKernel (1 : ℝ) z • fderiv ℝ (F₁ σ) (y - Real.sqrt (τ_s - σ) • z)) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hint_cp]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv,
      dF₁, ite_eq_left_iff.mpr fun h ↦ (h hσ_cc).elim]
  have hcd_duh1_deriv : ContDiff ℝ 2 (deriv (heatDuhamelPotential F₁ τ_s)) := by
    rw [hd_duh₁]
    exact contDiff_heatDuhamelPotential_of_holderWith hdF₁_sm hdF₁_ae hdF₁_lip_ae
      zero_lt_one hs_sub_r₁
  have hcd_duh1 : ContDiff ℝ 3 (heatDuhamelPotential F₁ τ_s) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨(contDiff_heatDuhamelPotential hF₁_sm hF₁_ae hs_sub_r₁).differentiable one_ne_zero,
      by norm_num, hcd_duh1_deriv⟩
  have hbd_duh1 : ∀ y, |iteratedDeriv 3 (heatDuhamelPotential F₁ τ_s) y| ≤ B_b3 := fun y ↦ by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ', hd_duh₁,
      iteratedDeriv_eq_iteratedFDeriv]
    have hle : |iteratedFDeriv ℝ 2 (heatDuhamelPotential dF₁ τ_s) y (fun _ ↦ 1)| ≤
        ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential dF₁ τ_s) y‖ := by
      rw [← Real.norm_eq_abs]
      simpa using (iteratedFDeriv ℝ 2 (heatDuhamelPotential dF₁ τ_s) y).le_opNorm
        (fun _ : Fin 2 ↦ 1)
    have hCd := hCd₂ hdF₁_sm hdF₁_ae hdF₁_lip_ae hs_sub_r₁ y
    have hrp : τ_s ^ (((1 : ℝ≥0) : ℝ) / 2) ≤ R ^ (1 / 2 : ℝ) := by
      simp only [NNReal.coe_one]
      exact Real.rpow_le_rpow hs_sub_r₁.le (by linarith [hs.2, hr₁]) (by norm_num)
    have hbd : Cd₂ * (M_F2.toNNReal : ℝ) * τ_s ^ (((1 : ℝ≥0) : ℝ) / 2) ≤ B_b3 := by
      rw [Real.coe_toNNReal _ hMF2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hMF2) hrp
        (Real.rpow_nonneg hs_sub_r₁.le _) (by positivity)
    exact hle.trans (hCd.trans hbd)
  have hũ_eq_s : ũ s = Real.exp (-K * s) •
      (heatCauchyPotential u₀ s + I_A + heatDuhamelPotential F₁ τ_s) := by
    ext y
    have h1 := hũ_fix s ⟨hs_pos, hs.2⟩ y
    change ũ s y =
      Real.exp (-K * s) * (heatCauchyPotential u₀ s y + heatDuhamelPotential F s y) at h1
    rw [hduh_split] at h1
    simpa [Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_assoc] using h1
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [hũ_eq_s]
    exact contDiff_const.smul ((hcd_cp.add hcd_A).add hcd_duh1)
  · have hcp_at : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (heatCauchyPotential u₀ s) y := by
      simpa using hcd_cp.contDiffAt (x := y)
    have hA_at : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) I_A y := by
      simpa using hcd_A.contDiffAt (x := y)
    have hduh_at : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (heatDuhamelPotential F₁ τ_s) y := by
      simpa using hcd_duh1.contDiffAt (x := y)
    have hsum1_at : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (heatCauchyPotential u₀ s + I_A) y :=
      hcp_at.add hA_at
    rw [hũ_eq_s, iteratedDeriv_const_smul_field,
      iteratedDeriv_add hsum1_at hduh_at,
      iteratedDeriv_add hcp_at hA_at, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-K * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hs_pos.le)
    have hcp3 : |iteratedDeriv 3 (heatCauchyPotential u₀ s) y| ≤ B_cp3 := by
      rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
      have hle : ‖iteratedFDeriv ℝ 3 (heatCauchyPotential u₀ s) y (fun _ ↦ 1)‖ ≤
          ‖iteratedFDeriv ℝ 3 (heatCauchyPotential u₀ s) y‖ := by
        simpa using (iteratedFDeriv ℝ 3 (heatCauchyPotential u₀ s) y).le_opNorm
          (fun _ : Fin 3 ↦ 1)
      exact hle.trans (hbd_cp y)
    have hA3 : |iteratedDeriv 3 I_A y| ≤ B_a3 := by
      rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
      have hle : ‖iteratedFDeriv ℝ 3 I_A y (fun _ ↦ 1)‖ ≤ ‖iteratedFDeriv ℝ 3 I_A y‖ := by
        simpa using (iteratedFDeriv ℝ 3 I_A y).le_opNorm (fun _ : Fin 3 ↦ 1)
      exact hle.trans (hbd_A y)
    calc Real.exp (-K * s) * |iteratedDeriv 3 (heatCauchyPotential u₀ s) y +
            iteratedDeriv 3 I_A y + iteratedDeriv 3 (heatDuhamelPotential F₁ τ_s) y|
        ≤ 1 * (|iteratedDeriv 3 (heatCauchyPotential u₀ s) y + iteratedDeriv 3 I_A y| +
            |iteratedDeriv 3 (heatDuhamelPotential F₁ τ_s) y|) :=
          mul_le_mul hexp1 (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ B_cp3 + B_a3 + B_b3 := by
          linarith [abs_add_le (iteratedDeriv 3 (heatCauchyPotential u₀ s) y)
            (iteratedDeriv 3 I_A y), hcp3, hA3, hbd_duh1 y]

/-- **Interior $C^3$ spatial regularity and uniform third-derivative bounds**:
for any global classical solution `(u, v)` of `IsDiffSol ε μ u₀ v₀ u v` arising from $C^2$ bounded
globally Lipschitz non-negative initial data with bounded first and second derivatives of `v₀`,
and any compact interior time interval `[t₀, T]` (`0 < t₀ < T`), `u t` is spatially `C³` for all
`t ∈ [t₀, T]` with a uniform bound on `|∂ₓ³ u(t, y)|`. -/
theorem isDiffSol_u_interior_contDiff_three {ε μ Mu Mv Mv1 Mv2 t₀ T : ℝ}
    (hε : 0 < ε) (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀)
    (hv₀_d1_bd : ∀ x, |deriv v₀ x| ≤ Mv1) (hv₀_d2_bd : ∀ x, |deriv (deriv v₀) x| ≤ Mv2) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ t ∈ Icc t₀ T,
      ContDiff ℝ 3 (u t) ∧ ∀ y, |deriv (deriv (deriv (u t))) y| ≤ M₃ := by
  have hT : 0 < T := ht₀.trans ht₀T
  have hr₀ : 0 < ε * t₀ := mul_pos hε ht₀
  have hr₀R : ε * t₀ < ε * T := mul_lt_mul_of_pos_left ht₀T hε
  obtain ⟨ũ, _, _, M₃, hM₃0, _, _, _, _, _, _, hu_eq, hũ_cd3⟩ :=
    slab_duhamel_contDiff_three_and_bound hT hε hr₀ hr₀R h
      hu₀_cd hu₀_nn hu₀_le hu₀_lip hv₀_cd hv₀_nn hv₀_le hv₀_lip hv₀_d1_bd hv₀_d2_bd
  refine ⟨M₃, hM₃0, fun t ht ↦ ?_⟩
  have ht0T : t ∈ Icc 0 T := ⟨ht₀.le.trans ht.1, ht.2⟩
  have hu_t : u t = ũ (ε * t) := funext (hu_eq t ht0T)
  have hεt : ε * t ∈ Icc (ε * t₀) (ε * T) :=
    ⟨mul_le_mul_of_nonneg_left ht.1 hε.le, mul_le_mul_of_nonneg_left ht.2 hε.le⟩
  obtain ⟨hcd3, hbd3⟩ := hũ_cd3 (ε * t) hεt
  refine ⟨hu_t ▸ hcd3, fun y ↦ ?_⟩
  have h3 : deriv (deriv (deriv (ũ (ε * t)))) y = iteratedDeriv 3 (ũ (ε * t)) y := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ',
      show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ', iteratedDeriv_one]
  rw [hu_t, h3]
  exact hbd3 y

end

end Papers.arxiv_2209_00100
