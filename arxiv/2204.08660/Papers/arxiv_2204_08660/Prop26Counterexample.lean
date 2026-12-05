module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08660.FiniteVolumeDerivatives
public import Papers.arxiv_2204_08660.TreeLocalization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Counterexample to the Literal `L = 0, m = 1, ℓ = 1` Case of Proposition 2.6

Explicit genuine-carrier counterexample refuting the literal `L = 0, m = 1, ℓ = 1` boundary case
of Proposition 2.6 of `arXiv:2204.08660` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08660.not_exists_bound_deriv_expectedFiniteGreen_diff_zero`: on
  `SimpleGraph.regularTree (K + 1)` (`K ≥ 1`), there exist `lam > 0`, a compactly supported `C^1`
  density `g`, `μ = densityMeasure g`, and localization parameters `(a, b, s, C_s, ξ_s)` satisfying
  `AndersonLocalizationHypothesis` with `m = 1, p = 1`, such that the difference of first
  derivatives `deriv_1 - deriv_0` is unbounded on `{z : ℂ | z.re ∈ [a, b] ∧ 0 < z.im}`.
* `Papers.arxiv_2204_08660.not_prop26_literal_at_zero`: corollary showing there is no
  `C_tilde > 0` satisfying the literal Proposition 2.6 inequality at `L = 0, m = 1, ℓ = 1`.

## Source correspondence

* Section 2 of `main.tex`, Proposition 2.6.

## Formalization Notes

* Proposition 2.6 requires $L \ge 1$ (or additional smoothness beyond
  $g \in C^1_c(\mathbb{R})$ at `L = 0`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Explicit `C^1_c` Counterexample Density -/

section CounterexampleDensity

private noncomputable def psi0 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 / 2 then (-Real.log t)⁻¹ else (-Real.log (1 / 2))⁻¹

private lemma psi0_nonneg (t : ℝ) : 0 ≤ psi0 t := by
  dsimp only [psi0]
  split_ifs with h1 h2
  · exact le_rfl
  · exact inv_nonneg.mpr (neg_pos.mpr (Real.log_neg (lt_of_not_ge h1) (by linarith))).le
  · exact inv_nonneg.mpr (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))).le

private lemma psi0_pos {t : ℝ} (ht : 0 < t) : 0 < psi0 t := by
  dsimp only [psi0]
  split_ifs with h1 h2
  · exact absurd ht (not_lt_of_ge h1)
  · exact inv_pos.mpr (neg_pos.mpr (Real.log_neg ht (by linarith)))
  · exact inv_pos.mpr (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)))

private lemma psi0_eq_inv_neg_log {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    psi0 t = (-Real.log t)⁻¹ := by
  dsimp only [psi0]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd ht0 (not_lt_of_ge h),
    ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]

private lemma psi0_eq_min_on_Ioi {t : ℝ} (ht : 0 < t) :
    psi0 t = (-Real.log (min t (1 / 2)))⁻¹ := by
  dsimp only [psi0]
  split_ifs with h1 h2
  · exact absurd ht (not_lt_of_ge h1)
  · rw [min_eq_left h2]
  · rw [min_eq_right (le_of_not_ge h2)]

private lemma psi0_mono : Monotone psi0 := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [show psi0 x = 0 by simp [psi0, hx]]
    exact psi0_nonneg y
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hy0 : 0 < y := hx0.trans_le hxy
    rw [psi0_eq_min_on_Ioi hx0, psi0_eq_min_on_Ioi hy0]
    have hlog2 : Real.log (min y (1 / 2)) < 0 :=
      Real.log_neg (lt_min hy0 (by norm_num)) ((min_le_right y (1 / 2)).trans_lt (by norm_num))
    exact inv_anti₀ (neg_pos.mpr hlog2)
      (neg_le_neg (Real.log_le_log (lt_min hx0 (by norm_num)) (min_le_min hxy le_rfl)))

private lemma continuous_psi0 : Continuous psi0 := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht0 | rfl | ht0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht0] with t ht
    simp [psi0, ht.le]
  · rw [ContinuousAt, show psi0 0 = 0 by simp [psi0]]
    nth_rw 1 [← nhdsLE_sup_nhdsGT 0]
    rw [tendsto_sup]
    constructor
    · refine (tendsto_const_nhds (x := (0 : ℝ)) :
        Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≤] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≤ 0 := ht
      simp [psi0, ht']
    · have hinv : Tendsto (fun t : ℝ ↦ (-Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)
      refine hinv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      exact (psi0_eq_inv_neg_log ht.1 ht.2.le).symm
  · have hcont : ContinuousAt (fun t : ℝ ↦ (-Real.log (min t (1 / 2)))⁻¹) t₀ := by
      have hm_pos : 0 < min t₀ (1 / 2) := lt_min ht0 (by norm_num)
      have hm_lt1 : min t₀ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hlog_ne : -Real.log (min t₀ (1 / 2)) ≠ 0 :=
        (neg_pos.mpr (Real.log_neg hm_pos hm_lt1)).ne'
      have hmin : ContinuousAt (fun t : ℝ ↦ min t (1 / 2)) t₀ :=
        continuousAt_id.min continuousAt_const
      have hcomp : ContinuousAt (fun t : ℝ ↦ Real.log (min t (1 / 2))) t₀ :=
        ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ min t (1 / 2))
          (Real.continuousAt_log hm_pos.ne') hmin
      exact hcomp.neg.inv₀ hlog_ne
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact (psi0_eq_min_on_Ioi ht).symm

private noncomputable def fAntideriv (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, psi0 u

private lemma hasDerivAt_fAntideriv (t : ℝ) : HasDerivAt fAntideriv (psi0 t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_psi0.intervalIntegrable 0 t)
    continuous_psi0.aestronglyMeasurable.stronglyMeasurableAtFilter continuous_psi0.continuousAt

private lemma contDiff_one_fAntideriv : ContDiff ℝ 1 fAntideriv := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_fAntideriv t).differentiableAt, ?_⟩
  have heq : deriv fAntideriv = psi0 := funext fun t ↦ (hasDerivAt_fAntideriv t).deriv
  rw [heq]
  exact continuous_psi0

private lemma fAntideriv_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : fAntideriv t = 0 := by
  dsimp only [fAntideriv]
  have hzero : EqOn psi0 0 (Set.uIcc 0 t) := fun u hu ↦ by
    rw [Set.uIcc_of_ge ht] at hu
    simp [psi0, hu.2]
  rw [intervalIntegral.integral_congr hzero]
  simp

private lemma fAntideriv_pos {t : ℝ} (ht : 0 < t) : 0 < fAntideriv t := by
  dsimp only [fAntideriv]
  have hi1 : IntervalIntegrable psi0 volume 0 (t / 2) :=
    continuous_psi0.intervalIntegrable 0 (t / 2)
  have hi2 : IntervalIntegrable psi0 volume (t / 2) t :=
    continuous_psi0.intervalIntegrable (t / 2) t
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..(t / 2), psi0 u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ psi0_nonneg u
  have h2_le : ∫ _u in (t / 2)..t, psi0 (t / 2) ≤ ∫ u in (t / 2)..t, psi0 u :=
    intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _) hi2
      fun u hu ↦ psi0_mono hu.1
  have h2_pos : 0 < ∫ _u in (t / 2)..t, psi0 (t / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (by linarith) (psi0_pos (by linarith))
  linarith

private lemma fAntideriv_nonneg (t : ℝ) : 0 ≤ fAntideriv t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [fAntideriv_eq_zero_of_nonpos ht]
  · exact (fAntideriv_pos ht).le

private noncomputable def bCut (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 8 * t)

private lemma bCut_nonneg (t : ℝ) : 0 ≤ bCut t :=
  Real.smoothTransition.nonneg _

private lemma bCut_le_one (t : ℝ) : bCut t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma bCut_eq_one {t : ℝ} (ht : t ≤ 1 / 8) : bCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma bCut_eq_zero {t : ℝ} (ht : 1 / 4 ≤ t) : bCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma contDiff_infty_bCut : ContDiff ℝ ∞ bCut :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma contDiff_one_deriv_bCut : ContDiff ℝ 1 (deriv bCut) := by
  have h : ContDiff ℝ ∞ (deriv^[1] bCut) := contDiff_infty_bCut.iterate_deriv 1
  rw [Function.iterate_one] at h
  exact h.of_le (mod_cast le_top)

private noncomputable def rawDensity (t : ℝ) : ℝ :=
  fAntideriv t * bCut t

private noncomputable def counterexampleDensity : ℝ → ℝ :=
  normalizedDensity rawDensity

private lemma rawDensity_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) (1 / 4)) :
    rawDensity t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h1 | h2
  · simp [rawDensity, fAntideriv_eq_zero_of_nonpos h1.le]
  · simp [rawDensity, bCut_eq_zero h2.le]

private lemma hasCompactSupport_rawDensity : HasCompactSupport rawDensity :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by
    by_contra hnot
    exact ht (rawDensity_eq_zero_of_notMem hnot)

private lemma contDiff_one_rawDensity : ContDiff ℝ 1 rawDensity :=
  contDiff_one_fAntideriv.mul (contDiff_infty_bCut.of_le (mod_cast le_top))

private lemma integral_rawDensity_pos : 0 < ∫ t : ℝ, rawDensity t := by
  refine contDiff_one_rawDensity.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_rawDensity (fun t ↦ mul_nonneg (fAntideriv_nonneg t) (bCut_nonneg t))
    (x := 1 / 16) ?_
  rw [rawDensity, bCut_eq_one (by norm_num), mul_one]
  exact (fAntideriv_pos (by norm_num)).ne'

private lemma counterexampleDensity_eq (t : ℝ) :
    counterexampleDensity t = (∫ u : ℝ, rawDensity u)⁻¹ * rawDensity t := by
  rw [counterexampleDensity, normalizedDensity_def, div_eq_mul_inv, mul_comm]

private lemma contDiff_one_counterexampleDensity : ContDiff ℝ 1 counterexampleDensity := by
  have hfn : counterexampleDensity = fun t ↦ (∫ u : ℝ, rawDensity u)⁻¹ * rawDensity t :=
    funext counterexampleDensity_eq
  rw [hfn]
  exact contDiff_const.mul contDiff_one_rawDensity

private lemma tsupport_counterexampleDensity_subset :
    tsupport counterexampleDensity ⊆ Set.Icc (0 : ℝ) (1 / 4) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hnot
  apply Function.mem_support.mp ht
  rw [counterexampleDensity_eq, rawDensity_eq_zero_of_notMem hnot, mul_zero]

private lemma hasCompactSupport_counterexampleDensity : HasCompactSupport counterexampleDensity :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans tsupport_counterexampleDensity_subset)

private lemma counterexampleDensity_nonneg (t : ℝ) : 0 ≤ counterexampleDensity t := by
  rw [counterexampleDensity_eq]
  exact mul_nonneg (inv_nonneg.mpr integral_rawDensity_pos.le)
    (mul_nonneg (fAntideriv_nonneg t) (bCut_nonneg t))

private lemma integral_counterexampleDensity_eq_one :
    ∫ t : ℝ, counterexampleDensity t = 1 := by
  have hfn : counterexampleDensity = fun t ↦ (∫ u : ℝ, rawDensity u)⁻¹ * rawDensity t :=
    funext counterexampleDensity_eq
  rw [hfn, integral_const_mul, inv_mul_cancel₀ integral_rawDensity_pos.ne']

private lemma hasDerivAt_rawDensity (t : ℝ) :
    HasDerivAt rawDensity (psi0 t * bCut t + fAntideriv t * deriv bCut t) t := by
  have hb : HasDerivAt bCut (deriv bCut t) t :=
    (contDiff_infty_bCut.differentiable (by simp) t).hasDerivAt
  exact (hasDerivAt_fAntideriv t).mul hb

private lemma deriv_counterexampleDensity_eq (t : ℝ) :
    deriv counterexampleDensity t =
      (∫ u : ℝ, rawDensity u)⁻¹ * (psi0 t * bCut t + fAntideriv t * deriv bCut t) := by
  have hfn : counterexampleDensity = fun s ↦ (∫ u : ℝ, rawDensity u)⁻¹ * rawDensity s :=
    funext counterexampleDensity_eq
  rw [hfn]
  exact ((hasDerivAt_rawDensity t).const_mul _).deriv

private lemma deriv_counterexampleDensity_eq_of_Ioc {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) :
    deriv counterexampleDensity t = (∫ u : ℝ, rawDensity u)⁻¹ * (-Real.log t)⁻¹ := by
  rw [deriv_counterexampleDensity_eq t, psi0_eq_inv_neg_log ht0 (by linarith), bCut_eq_one ht1]
  have hmax : IsLocalMax bCut (1 / 8) :=
    Filter.Eventually.of_forall fun s ↦ (bCut_le_one s).trans_eq (bCut_eq_one le_rfl).symm
  rcases lt_or_eq_of_le ht1 with hlt | rfl
  · have hb0 : deriv bCut t = 0 := by
      have hcongr : bCut =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ bCut_eq_one hs.le
      rw [hcongr.deriv_eq, deriv_const]
    rw [hb0, mul_one, mul_zero, add_zero]
  · rw [hmax.deriv_eq_zero, mul_one, mul_zero, add_zero]

private lemma deriv_counterexampleDensity_nonneg_of_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) :
    0 ≤ deriv counterexampleDensity t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [deriv_counterexampleDensity_eq 0]
    simp [psi0, fAntideriv_eq_zero_of_nonpos le_rfl]
  · rw [deriv_counterexampleDensity_eq_of_Ioc hpos ht1]
    exact mul_nonneg (inv_nonneg.mpr integral_rawDensity_pos.le)
      (inv_nonneg.mpr (neg_pos.mpr (Real.log_neg hpos (by linarith))).le)

private lemma deriv_counterexampleDensity_eq_zero_of_notMem {t : ℝ}
    (ht : t ∉ Set.Ioo (0 : ℝ) (1 / 4)) :
    deriv counterexampleDensity t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rw [deriv_counterexampleDensity_eq t]
  rcases ht with h1 | h2
  · have hp : psi0 t = 0 := by simp [psi0, h1]
    rw [hp, fAntideriv_eq_zero_of_nonpos h1, zero_mul, zero_mul, add_zero, mul_zero]
  · have hb : bCut t = 0 := bCut_eq_zero h2
    have hdb : deriv bCut t = 0 := by
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · have hcongr : bCut =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun s hs ↦ bCut_eq_zero hs.le
        rw [hcongr.deriv_eq, deriv_const]
      · have hmin : IsLocalMin bCut (1 / 4) :=
          Filter.Eventually.of_forall fun s ↦ (bCut_eq_zero le_rfl).le.trans (bCut_nonneg s)
        exact hmin.deriv_eq_zero
    rw [hb, hdb, mul_zero, mul_zero, add_zero, mul_zero]

private lemma contDiff_one_cutoff_mul_deriv {q₀ : ℝ} (hq0 : 0 < q₀) :
    let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t / q₀ - 1)
    ContDiff ℝ 1 (fun t ↦ χ t * deriv counterexampleDensity t) := by
  intro χ
  have hχ_smooth : ContDiff ℝ 1 χ :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp
      (((contDiff_const.mul contDiff_id).div_const q₀).sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (q₀ / 4) with hq | hq
  · have hev : (fun s ↦ χ s * deriv counterexampleDensity s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hq] with s hs
      have hs' : s < q₀ / 4 := hs
      have hle : 4 * s / q₀ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hq0]; linarith
      simp [χ, Real.smoothTransition.zero_of_nonpos hle]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · rcases lt_or_ge t (1 / 2) with ht12 | ht12
    · have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) hq
      let F_loc : ℝ → ℝ := fun s ↦
        (∫ u : ℝ, rawDensity u)⁻¹ * ((-Real.log s)⁻¹ * bCut s + fAntideriv s * deriv bCut s)
      have hF_loc : ContDiffAt ℝ 1 F_loc t := by
        have hlog_ne : -Real.log t ≠ 0 :=
          (neg_pos.mpr (Real.log_neg ht_pos (ht12.trans (by norm_num)))).ne'
        have hinv : ContDiffAt ℝ 1 (fun s ↦ (-Real.log s)⁻¹) t :=
          (contDiffAt_id.log ht_pos.ne').neg.inv hlog_ne
        have hbc : ContDiffAt ℝ 1 bCut t :=
          (contDiff_infty_bCut.of_le (mod_cast le_top)).contDiffAt
        exact contDiffAt_const.mul
          ((hinv.mul hbc).add (contDiff_one_fAntideriv.contDiffAt.mul
            contDiff_one_deriv_bCut.contDiffAt))
      have hderiv_at : ContDiffAt ℝ 1 (deriv counterexampleDensity) t := by
        refine hF_loc.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht_pos ht12] with s hs
        rw [deriv_counterexampleDensity_eq s, psi0_eq_inv_neg_log hs.1 hs.2.le]
      exact (hχ_smooth.contDiffAt).mul hderiv_at
    · have ht14 : (1 / 4 : ℝ) < t := by linarith
      have hev : (fun s ↦ χ s * deriv counterexampleDensity s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht14] with s hs
        have hs' : 1 / 4 < s := hs
        have h0 : deriv counterexampleDensity s = 0 :=
          deriv_counterexampleDensity_eq_zero_of_notMem fun h ↦ by linarith [h.2]
        simp [h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev

end CounterexampleDensity

/-! ### Level-0 Green's Function and Logarithmic Divergence -/

section LevelZeroDivergence

private lemma finiteGreenOfTuple_levelZero {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (x : ↥(ballVertices G origin 0) → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let v₀ : ↥(ballVertices G origin 0) := ⟨origin, self_mem_ballVertices G origin 0⟩
    ⟪delta B origin, (ballInclusion G origin 0).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam 0 x) z
          (ballRestriction G origin 0 (delta B origin)))⟫_ℂ =
      ((lam : ℂ) * (x v₀ : ℂ) - z)⁻¹ := by
  intro v₀
  let A := finiteAndersonOpOfTuple G hd origin lam 0 x
  have hres : z ∈ resolventSet ℂ A :=
    mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam 0 x) hz
  let c : ℂ := (lam : ℂ) * (x v₀ : ℂ) - z
  have hc_ne : c ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    rw [Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_sub,
      Complex.zero_im, neg_eq_zero] at him
    exact hz him
  have hsub : (A - z • 1) (c⁻¹ • deltaBall G origin 0 v₀) = deltaBall G origin 0 v₀ := by
    ext m
    have hm_val : m.1 = origin := by simpa [ballVertices_zero] using m.2
    have hm_eq : m = v₀ := Subtype.ext hm_val
    rw [hm_eq]
    simp only [A, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteAndersonOpOfTuple_def, add_apply,
      lp.coeFn_add, Pi.add_apply, finiteLaplacian_apply, finitePotentialOpOfTuple_apply,
      deltaBall_apply, ↓reduceIte, mul_one]
    have hlap0 : (∑ x ∈ G.neighborFinset v₀.1,
        if h : x ∈ ballVertices G origin 0 then
          c⁻¹ * if ⟨x, h⟩ = v₀ then 1 else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hk0 : k ∈ ballVertices G origin 0
      · have hk_eq : k = v₀.1 := by simpa [ballVertices_zero] using hk0
        exact absurd (hk_eq ▸ (G.mem_neighborFinset v₀.1 k).mp hk) (G.loopless.irrefl v₀.1)
      · simp only [hk0, ↓reduceDIte]
    rw [hlap0, zero_add]
    have hcalc : (lam : ℂ) * ((x v₀ : ℂ) * c⁻¹) - z * c⁻¹ = c * c⁻¹ := by dsimp [c]; ring
    rw [hcalc, mul_inv_cancel₀ hc_ne]
  have hgreen_vec : greenOp A z (deltaBall G origin 0 v₀) = c⁻¹ • deltaBall G origin 0 v₀ := by
    calc greenOp A z (deltaBall G origin 0 v₀)
        = greenOp A z ((A - z • 1) (c⁻¹ • deltaBall G origin 0 v₀)) := by rw [hsub]
      _ = c⁻¹ • deltaBall G origin 0 v₀ := greenOp_apply_sub_smul hres _
  have hr : ballRestriction G origin 0 (delta B origin) = deltaBall G origin 0 v₀ := by
    rw [← ballInclusion_deltaBall G origin 0 v₀, ballRestriction_ballInclusion]
  have hinner : ⟪delta B origin, (ballInclusion G origin 0).toContinuousLinearMap
      (greenOp A z (deltaBall G origin 0 v₀))⟫_ℂ =
      ⟪deltaBall G origin 0 v₀, greenOp A z (deltaBall G origin 0 v₀)⟫_ℂ := by
    rw [← ballInclusion_deltaBall G origin 0 v₀, LinearIsometry.coe_toContinuousLinearMap]
    exact (ballInclusion G origin 0).inner_map_map _ _
  rw [hr, hinner, hgreen_vec, inner_smul_right, inner_deltaBall_left, deltaBall_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]

private lemma inv_real_sub_mul_I_eq (r ε : ℝ) :
    ((r : ℂ) - (ε : ℂ) * I)⁻¹ =
      (((r / (r ^ 2 + ε ^ 2) : ℝ) : ℂ) + (((ε / (r ^ 2 + ε ^ 2) : ℝ) : ℂ) * I)) := by
  by_cases h0 : r ^ 2 + ε ^ 2 = 0
  · have hr0 : r = 0 := by nlinarith
    have hε0 : ε = 0 := by nlinarith
    simp [hr0, hε0]
  · have hC : ((r ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    apply inv_eq_of_mul_eq_one_right
    calc ((r : ℂ) - (ε : ℂ) * I) *
          (((r / (r ^ 2 + ε ^ 2) : ℝ) : ℂ) + (((ε / (r ^ 2 + ε ^ 2) : ℝ) : ℂ) * I))
        = (((r : ℂ) - (ε : ℂ) * I) * ((r : ℂ) + (ε : ℂ) * I)) / ((r ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
      _ = ((r : ℂ) ^ 2 - ((ε : ℂ) * I) ^ 2) / ((r ^ 2 + ε ^ 2 : ℝ) : ℂ) := by ring
      _ = ((r ^ 2 + ε ^ 2 : ℝ) : ℂ) / ((r ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
          rw [mul_pow, Complex.I_sq]; push_cast; ring
      _ = 1 := div_self hC

private lemma re_iteratedDeriv_levelZero_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = densityMeasure counterexampleDensity) {ε : ℝ} (hε : 0 < ε) :
    (iteratedDeriv 1 (expectedFiniteGreen G hd origin lam μ 0) ((ε : ℂ) * I)).re =
      ∫ t : ℝ, (t / ((lam * t) ^ 2 + ε ^ 2)) * deriv counterexampleDensity t := by
  have hz : 0 < ((ε : ℂ) * I).im := by simpa using hε
  rw [iteratedDeriv_expectedFiniteGreen_eq G hd origin hlam contDiff_one_counterexampleDensity
    hasCompactSupport_counterexampleDensity counterexampleDensity_nonneg hμ 0 le_rfl hz]
  let ι₀ := ↥(ballVertices G origin 0)
  let v₀ : ι₀ := ⟨origin, self_mem_ballVertices G origin 0⟩
  let _ : Unique ι₀ :=
    ⟨⟨v₀⟩, fun v ↦ Subtype.ext (Finset.mem_singleton.mp (ballVertices_zero G origin ▸ v.2))⟩
  have hmp : MeasurePreserving (MeasurableEquiv.piUnique fun _ : ι₀ ↦ ℝ)
      (Measure.pi fun _ : ι₀ ↦ (volume : Measure ℝ)) volume :=
    measurePreserving_piUnique fun _ : ι₀ ↦ (volume : Measure ℝ)
  have hcnt : siteDerivCount (default : Fin 1 → ι₀) default = 1 := by
    rw [siteDerivCount_def]
    simp
  have hsum_eq : ∑ α : Fin 1 → ι₀,
      ∫ x : ι₀ → ℝ,
        ⟪delta B origin, (ballInclusion G origin 0).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam 0 x) ((ε : ℂ) * I)
            (ballRestriction G origin 0 (delta B origin)))⟫_ℂ *
          ∏ v : ι₀, ((iteratedDeriv (siteDerivCount α v) counterexampleDensity (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
      ∫ t : ℝ, ((lam : ℂ) * (t : ℂ) - (ε : ℂ) * I)⁻¹ *
        ((deriv counterexampleDensity t : ℝ) : ℂ) := by
    rw [Fintype.sum_unique]
    have hcomp := (hmp.symm.integral_comp' (g := fun x : ι₀ → ℝ ↦
      ⟪delta B origin, (ballInclusion G origin 0).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam 0 x) ((ε : ℂ) * I)
          (ballRestriction G origin 0 (delta B origin)))⟫_ℂ *
        ∏ v : ι₀, ((iteratedDeriv (siteDerivCount (default : Fin 1 → ι₀) v)
          counterexampleDensity (x v) : ℝ) : ℂ))).symm
    rw [hcomp]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have hsymm_eq : ∀ v : ι₀, (MeasurableEquiv.piUnique (fun _ : ι₀ ↦ ℝ)).symm t v = t :=
      fun _ ↦ rfl
    rw [Fintype.prod_unique, hcnt, iteratedDeriv_one,
      finiteGreenOfTuple_levelZero G hd origin lam _ hz.ne', hsymm_eq v₀, hsymm_eq default]
  rw [pow_one, hsum_eq]
  have hlam_inv : (lam : ℂ)⁻¹ = ((lam⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hlam_inv, Complex.re_ofReal_mul]
  have hint : Integrable (fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) - (ε : ℂ) * I)⁻¹ *
      ((deriv counterexampleDensity t : ℝ) : ℂ)) volume := by
    have hne : ∀ t : ℝ, (lam : ℂ) * (t : ℂ) - (ε : ℂ) * I ≠ 0 := fun t h ↦ by
      have him := congrArg Complex.im h
      rw [Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_sub,
        Complex.zero_im, neg_eq_zero] at him
      simp [hε.ne'] at him
    have hc : Continuous fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) - (ε : ℂ) * I)⁻¹ *
        ((deriv counterexampleDensity t : ℝ) : ℂ) :=
      (Continuous.inv₀ ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)
        hne).mul (Complex.continuous_ofReal.comp
          contDiff_one_counterexampleDensity.continuous_deriv_one)
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_counterexampleDensity.deriv.comp_left Complex.ofReal_zero).mul_left
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  simp only [Complex.reCLM_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have hre : (((lam : ℂ) * (t : ℂ) - (ε : ℂ) * I)⁻¹ *
      ((deriv counterexampleDensity t : ℝ) : ℂ)).re =
      ((lam * t) / ((lam * t) ^ 2 + ε ^ 2)) * deriv counterexampleDensity t := by
    rw [← Complex.ofReal_mul, inv_real_sub_mul_I_eq (lam * t) ε]
    rw [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]

private lemma re_iteratedDeriv_levelZero_lower_bound {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = densityMeasure counterexampleDensity) :
    ∃ c₁ M_tail : ℝ, 0 < c₁ ∧ 0 ≤ M_tail ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ min 1 (lam / 16) →
        c₁ * (Real.log (-Real.log (ε / lam)) - Real.log (-Real.log (1 / 8))) - M_tail ≤
          (iteratedDeriv 1 (expectedFiniteGreen G hd origin lam μ 0) ((ε : ℂ) * I)).re := by
  let c₀ : ℝ := (∫ u : ℝ, rawDensity u)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr integral_rawDensity_pos
  obtain ⟨M_d, hMd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)).exists_bound_of_continuousOn
    contDiff_one_counterexampleDensity.continuous_deriv_one.continuousOn
  let M_g' : ℝ := max M_d 0
  have hMg'_nn : 0 ≤ M_g' := le_max_right _ _
  have hdg'_le : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), |deriv counterexampleDensity t| ≤ M_g' :=
    fun t ht ↦ (Real.norm_eq_abs _ ▸ hMd t ht).trans (le_max_left _ _)
  let c₁ : ℝ := c₀ / (2 * lam ^ 2)
  let M_tail : ℝ := 2 * M_g' / lam ^ 2
  refine ⟨c₁, M_tail, by positivity, by positivity, fun {ε} hε hε_le ↦ ?_⟩
  rw [re_iteratedDeriv_levelZero_eq G hd origin hlam hμ hε]
  let f : ℝ → ℝ := fun t ↦ (t / ((lam * t) ^ 2 + ε ^ 2)) * deriv counterexampleDensity t
  have hf_cont : Continuous f :=
    (continuous_id.div (((continuous_const.mul continuous_id).pow 2).add continuous_const)
      fun t ↦ (by positivity : 0 < (lam * t) ^ 2 + ε ^ 2).ne').mul
      contDiff_one_counterexampleDensity.continuous_deriv_one
  have hzero : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (1 / 4) → f t = 0 := fun t ht ↦ by
    have hd0 : deriv counterexampleDensity t = 0 :=
      deriv_counterexampleDensity_eq_zero_of_notMem fun h ↦ ht ⟨h.1.le, h.2.le⟩
    simp [f, hd0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hi018 : IntervalIntegrable f volume 0 (1 / 8) := hf_cont.intervalIntegrable _ _
  have hi1814 : IntervalIntegrable f volume (1 / 8) (1 / 4) := hf_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi018 hi1814]
  have htail : -M_tail ≤ ∫ t in (1 / 8 : ℝ)..(1 / 4), f t := by
    have hpt : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), -(16 * M_g' / lam ^ 2) ≤ f t := fun t ht ↦ by
      have hden : lam ^ 2 / 64 ≤ (lam * t) ^ 2 + ε ^ 2 := by
        calc lam ^ 2 / 64 = (lam * (1 / 8)) ^ 2 := by ring
          _ ≤ (lam * t) ^ 2 := sq_le_sq' (by nlinarith [ht.1]) (by nlinarith [ht.1])
          _ ≤ (lam * t) ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hratio : t / ((lam * t) ^ 2 + ε ^ 2) ≤ 16 / lam ^ 2 := by
        calc t / ((lam * t) ^ 2 + ε ^ 2) ≤ (1 / 4) / (lam ^ 2 / 64) :=
              div_le_div₀ (by linarith [ht.1]) ht.2 (by positivity) hden
          _ = 16 / lam ^ 2 := by ring
      have hdg_ge : -M_g' ≤ deriv counterexampleDensity t :=
        (abs_le.mp (hdg'_le t ⟨by linarith [ht.1], ht.2⟩)).1
      calc -(16 * M_g' / lam ^ 2) = (16 / lam ^ 2) * (-M_g') := by ring
        _ ≤ (t / ((lam * t) ^ 2 + ε ^ 2)) * (-M_g') :=
            mul_le_mul_of_nonpos_right hratio (neg_nonpos.mpr hMg'_nn)
        _ ≤ f t :=
            mul_le_mul_of_nonneg_left hdg_ge (div_nonneg (by linarith [ht.1]) (by positivity))
    have hm := intervalIntegral.integral_mono_on (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
      (continuous_const.intervalIntegrable _ _) hi1814 hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith [show ((1 / 4 : ℝ) - 1 / 8) * -(16 * M_g' / lam ^ 2) = -M_tail by
      dsimp [M_tail]; ring]
  have hε_lam : ε / lam ≤ 1 / 16 := (div_le_iff₀ hlam).mpr (by
    have h1 := hε_le.trans (min_le_right _ _)
    linarith)
  have hi0e : IntervalIntegrable f volume 0 (ε / lam) := hf_cont.intervalIntegrable _ _
  have hie18 : IntervalIntegrable f volume (ε / lam) (1 / 8) := hf_cont.intervalIntegrable _ _
  have hsplit0 : ∫ t in (0 : ℝ)..(1 / 8), f t =
      (∫ t in (0 : ℝ)..(ε / lam), f t) + ∫ t in (ε / lam)..(1 / 8), f t :=
    (intervalIntegral.integral_add_adjacent_intervals hi0e hie18).symm
  have h0e_nn : 0 ≤ ∫ t in (0 : ℝ)..(ε / lam), f t :=
    intervalIntegral.integral_nonneg (by positivity) fun t ht ↦
      mul_nonneg (div_nonneg ht.1 (by positivity))
        (deriv_counterexampleDensity_nonneg_of_Icc ht.1 (ht.2.trans (by linarith)))
  let g_rec : ℝ → ℝ := fun t ↦ c₁ * (t * (-Real.log t))⁻¹
  have hlog_cont : ContinuousOn Real.log (Set.Icc (ε / lam) (1 / 8)) :=
    Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le (by positivity) ht.1).ne'
  have hg_cont : ContinuousOn g_rec (Set.Icc (ε / lam) (1 / 8)) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.mul hlog_cont.neg)
      fun t ht ↦ ?_)
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    exact mul_ne_zero ht0.ne' (neg_pos.mpr (Real.log_neg ht0 (ht.2.trans_lt (by norm_num)))).ne'
  have hpt_low : ∀ t ∈ Set.Icc (ε / lam) (1 / 8), g_rec t ≤ f t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have hε_le_t : ε ≤ lam * t := (div_le_iff₀ hlam).mp ht.1 |>.trans_eq (mul_comm _ _)
    have hden_le : (lam * t) ^ 2 + ε ^ 2 ≤ 2 * (lam * t) ^ 2 := by nlinarith
    have hratio : t / (2 * (lam * t) ^ 2) ≤ t / ((lam * t) ^ 2 + ε ^ 2) :=
      div_le_div_of_nonneg_left ht0.le (by positivity) hden_le
    have hcalc : g_rec t = (t / (2 * (lam * t) ^ 2)) * deriv counterexampleDensity t := by
      rw [deriv_counterexampleDensity_eq_of_Ioc ht0 ht.2]
      dsimp only [g_rec, c₁, c₀]
      have hlt : Real.log t ≠ 0 := (Real.log_neg ht0 (ht.2.trans_lt (by norm_num))).ne
      field_simp [ht0.ne', hlam.ne', hlt, integral_rawDensity_pos.ne']
    rw [hcalc]
    exact mul_le_mul_of_nonneg_right hratio (deriv_counterexampleDensity_nonneg_of_Icc ht0.le ht.2)
  have hftc : ∫ t in (ε / lam)..(1 / 8), g_rec t =
      c₁ * (Real.log (-Real.log (ε / lam)) - Real.log (-Real.log (1 / 8))) := by
    have hderiv : ∀ t ∈ Set.uIcc (ε / lam) (1 / 8),
        HasDerivAt (fun s ↦ -(c₁ * Real.log (-Real.log s))) (g_rec t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have hlog : Real.log t < 0 := Real.log_neg ht0 (ht.2.trans_lt (by norm_num))
      have hd1 : HasDerivAt (fun s ↦ -Real.log s) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
      have hd3 := ((hd1.log (neg_pos.mpr hlog).ne').const_mul c₁).neg
      refine hd3.congr_deriv ?_
      dsimp only [g_rec]
      field_simp [ht0.ne', (neg_pos.mpr hlog).ne']
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    rw [hval]
    ring
  have hle_rec : ∫ t in (ε / lam)..(1 / 8), g_rec t ≤ ∫ t in (ε / lam)..(1 / 8), f t :=
    intervalIntegral.integral_mono_on (by linarith)
      ((hg_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable) hie18 hpt_low
  linarith

end LevelZeroDivergence

/-! ### Level-1 Uniform Bound on the Imaginary Axis -/

section LevelOneBound

private lemma mem_ballVertices_one_iff {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin w : B) :
    w ∈ ballVertices G origin 1 ↔ w = origin ∨ G.Adj origin w := by
  rw [ballVertices_succ, ballVertices_zero, Finset.mem_union, Finset.mem_singleton,
    Finset.singleton_biUnion, SimpleGraph.mem_neighborFinset]

private lemma adj_ballVertices_one_eq_origin {B : Type*} {G : SimpleGraph B} [DecidableEq B]
    [G.LocallyFinite] (htree : G.IsTree) (origin : B) {v k : B}
    (hv : v ∈ ballVertices G origin 1) (hv_ne : v ≠ origin)
    (hvk : G.Adj v k) (hk : k ∈ ballVertices G origin 1) : k = origin := by
  have hov : G.Adj origin v := ((mem_ballVertices_one_iff G origin v).mp hv).resolve_left hv_ne
  rcases (mem_ballVertices_one_iff G origin k).mp hk with rfl | hok
  · rfl
  · exfalso
    let hp1 : G.Path origin k := ⟨SimpleGraph.Walk.cons hok .nil, by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hok.ne]⟩⟩
    let hp2 : G.Path origin k := ⟨SimpleGraph.Walk.cons hov (SimpleGraph.Walk.cons hvk .nil), by
      rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [hvk.ne]⟩, ?_⟩
      simp [hov.ne, hok.ne]⟩
    let _ : Subsingleton (G.Path origin k) :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp htree.isAcyclic) origin k
    have heq := congrArg (fun p : G.Path origin k ↦ p.1.length) (Subsingleton.elim hp1 hp2)
    have h1 : hp1.1.length = 1 := rfl
    have h2 : hp2.1.length = 2 := rfl
    omega

private lemma finiteGreenOfTuple_levelOne_zero_at_origin {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (htree : G.IsTree) (origin : B) (lam : ℝ)
    (x₀ : ↥(ballVertices G origin 1) → ℝ) (hx₀ : x₀ ⟨origin, self_mem_ballVertices G origin 1⟩ = 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    let ι₁ := ↥(ballVertices G origin 1)
    let v₀ : ι₁ := ⟨origin, self_mem_ballVertices G origin 1⟩
    let ι' := {v : ι₁ // v ≠ v₀}
    (⟪delta B origin, (ballInclusion G origin 1).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam 1 x₀) z
          (ballRestriction G origin 1 (delta B origin)))⟫_ℂ)⁻¹ =
      -z - ∑ v : ι', ((lam : ℂ) * (x₀ v.1 : ℂ) - z)⁻¹ := by
  intro ι₁ v₀ ι'
  let A := finiteAndersonOpOfTuple G hd origin lam 1 x₀
  have hres : z ∈ resolventSet ℂ A :=
    mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam 1 x₀) hz
  have hden_ne : ∀ v : ι₁, (lam : ℂ) * (x₀ v : ℂ) - z ≠ 0 := fun v h ↦ by
    have him := congrArg Complex.im h
    rw [Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_sub,
      Complex.zero_im, neg_eq_zero] at him
    exact hz him
  let φ_fun : ι₁ → ℂ := fun w ↦ if w = v₀ then 1 else -(((lam : ℂ) * (x₀ w : ℂ) - z)⁻¹)
  let φ : L2Ball G origin 1 := ⟨φ_fun, memℓp_gen (hasSum_fintype _).summable⟩
  let a : ℂ := -z - ∑ v : ι', ((lam : ℂ) * (x₀ v.1 : ℂ) - z)⁻¹
  let hnb_eqv : {k : B // k ∈ G.neighborFinset origin} ≃ ι' :=
    { toFun := fun k ↦
        ⟨⟨k.1, (mem_ballVertices_one_iff G origin k.1).mpr
          (Or.inr ((G.mem_neighborFinset origin k.1).mp k.2))⟩,
          fun h ↦ by
            have hko : k.1 = origin := congrArg Subtype.val h
            have hadj : G.Adj origin k.1 := (G.mem_neighborFinset origin k.1).mp k.2
            rw [hko] at hadj
            exact G.loopless.irrefl origin hadj⟩
      invFun := fun v ↦ ⟨v.1.1, by
        rw [SimpleGraph.mem_neighborFinset]
        exact ((mem_ballVertices_one_iff G origin v.1.1).mp v.1.2).resolve_left
          (fun h ↦ v.2 (Subtype.ext h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hAφ : (A - z • 1) φ = a • deltaBall G origin 1 v₀ := by
    ext m
    have hm_lhs : (A - z • 1) φ m =
        (∑ k ∈ G.neighborFinset m.1,
          if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0) +
          ((lam : ℂ) * (x₀ m : ℂ) - z) * φ_fun m := by
      simp only [A, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteAndersonOpOfTuple_def, add_apply,
        lp.coeFn_add, Pi.add_apply, finiteLaplacian_apply, finitePotentialOpOfTuple_apply]
      have hsum_c : (∑ k ∈ G.neighborFinset m.1,
          if h : k ∈ ballVertices G origin 1 then (φ : ι₁ → ℂ) ⟨k, h⟩ else 0) =
          ∑ k ∈ G.neighborFinset m.1,
            if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
      have hm_c : (φ : ι₁ → ℂ) m = φ_fun m := rfl
      rw [hsum_c, hm_c]
      ring
    rw [hm_lhs]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, deltaBall_apply]
    by_cases hm : m = v₀
    · rw [hm]
      have hnb_sum : (∑ k ∈ G.neighborFinset origin,
          if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0) =
          -∑ v : ι', ((lam : ℂ) * (x₀ v.1 : ℂ) - z)⁻¹ := by
        have h1 : (∑ k ∈ G.neighborFinset origin,
            if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0) =
            ∑ k : {k : B // k ∈ G.neighborFinset origin}, φ_fun (hnb_eqv k).1 := by
          rw [← Finset.sum_coe_sort (G.neighborFinset origin)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk1 : k.1 ∈ ballVertices G origin 1 :=
            (mem_ballVertices_one_iff G origin k.1).mpr
              (Or.inr ((G.mem_neighborFinset origin k.1).mp k.2))
          simp only [hk1, ↓reduceDIte]
          exact congrArg φ_fun (Subtype.ext rfl)
        rw [h1, Fintype.sum_equiv hnb_eqv _ (fun v : ι' ↦ -(((lam : ℂ) * (x₀ v.1 : ℂ) - z)⁻¹))
          fun k ↦ by simp [φ_fun, (hnb_eqv k).2]]
        rw [Finset.sum_neg_distrib]
      have hv0_eq : v₀.1 = origin := rfl
      rw [hv0_eq, hnb_sum, hx₀]
      simp [φ_fun, a]
      ring
    · have hm_ne : m.1 ≠ origin := fun h ↦ hm (Subtype.ext h)
      have hm_adj : G.Adj origin m.1 :=
        ((mem_ballVertices_one_iff G origin m.1).mp m.2).resolve_left hm_ne
      have horig_nb : origin ∈ G.neighborFinset m.1 :=
        (G.mem_neighborFinset m.1 origin).mpr hm_adj.symm
      have hnb_sum : (∑ k ∈ G.neighborFinset m.1,
          if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0) = 1 := by
        have hsplit := Finset.add_sum_erase (G.neighborFinset m.1)
          (fun k ↦ if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0) horig_nb
        have hrest : ∑ k ∈ (G.neighborFinset m.1).erase origin,
            (if h : k ∈ ballVertices G origin 1 then φ_fun ⟨k, h⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk_ne : k ≠ origin := (Finset.mem_erase.mp hk).1
          have hk_nb : G.Adj m.1 k :=
            (G.mem_neighborFinset m.1 k).mp (Finset.mem_erase.mp hk).2
          split_ifs with hk1
          · exact absurd (adj_ballVertices_one_eq_origin htree origin m.2 hm_ne hk_nb hk1) hk_ne
          · rfl
        rw [← hsplit, hrest, add_zero]
        have horig1 : origin ∈ ballVertices G origin 1 := self_mem_ballVertices G origin 1
        simp [horig1, φ_fun, v₀]
      rw [hnb_sum]
      simp [φ_fun, hm, mul_inv_cancel₀ (hden_ne m)]
  have hsol : φ = a • greenOp A z (deltaBall G origin 1 v₀) := by
    calc φ = greenOp A z ((A - z • 1) φ) := (greenOp_apply_sub_smul hres φ).symm
      _ = a • greenOp A z (deltaBall G origin 1 v₀) := by rw [hAφ, map_smul]
  have heval := congrArg (fun u : L2Ball G origin 1 ↦ u v₀) hsol
  have hφ0 : φ v₀ = 1 := by simp [φ, φ_fun]
  have hr : ballRestriction G origin 1 (delta B origin) = deltaBall G origin 1 v₀ := by
    rw [← ballInclusion_deltaBall G origin 1 v₀, ballRestriction_ballInclusion]
  have hinner : ⟪delta B origin, (ballInclusion G origin 1).toContinuousLinearMap
      (greenOp A z (deltaBall G origin 1 v₀))⟫_ℂ = greenOp A z (deltaBall G origin 1 v₀) v₀ := by
    rw [← ballInclusion_deltaBall G origin 1 v₀, LinearIsometry.coe_toContinuousLinearMap,
      (ballInclusion G origin 1).inner_map_map, inner_deltaBall_left]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at heval
  rw [hr, hinner]
  rw [hφ0] at heval
  exact inv_eq_of_mul_eq_one_left heval.symm

private noncomputable def extendZeroOrigin {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (y : {v : ↥(ballVertices G origin 1) //
      v ≠ ⟨origin, self_mem_ballVertices G origin 1⟩} → ℝ) :
    ↥(ballVertices G origin 1) → ℝ :=
  fun w ↦ if hw : w = ⟨origin, self_mem_ballVertices G origin 1⟩ then 0 else y ⟨w, hw⟩

private lemma levelOne_origin_inner_bound {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hK : 1 ≤ K) (hd : G.IsRegularOfDegree (K + 1)) (htree : G.IsTree)
    (origin : B) {lam : ℝ} (hlam : 0 < lam) :
    let ι₁ := ↥(ballVertices G origin 1)
    let v₀ : ι₁ := ⟨origin, self_mem_ballVertices G origin 1⟩
    let ι' := {v : ι₁ // v ≠ v₀}
    ∃ M₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (y : ι' → ℝ), (∀ v : ι', y v ∈ Set.Icc (0 : ℝ) (1 / 4)) →
        ‖∫ t : ℝ, ((lam : ℂ) * (t : ℂ) +
          (⟪delta B origin, (ballInclusion G origin 1).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam 1 (extendZeroOrigin G origin y))
              ((ε : ℂ) * I) (ballRestriction G origin 1 (delta B origin)))⟫_ℂ)⁻¹)⁻¹ *
          ((deriv counterexampleDensity t : ℝ) : ℂ)‖ ≤ M₀ := by
  intro ι₁ v₀ ι'
  have hne_ι' : Nonempty ι' := by
    have hdeg : 0 < (G.neighborFinset origin).card := by
      rw [G.card_neighborFinset_eq_degree, hd origin]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg
    have hu1 : u ∈ ballVertices G origin 1 :=
      (mem_ballVertices_one_iff G origin u).mpr (Or.inr ((G.mem_neighborFinset origin u).mp hu))
    exact ⟨⟨⟨u, hu1⟩, fun h ↦ by
      have huo : u = origin := congrArg Subtype.val h
      have hadj : G.Adj origin u := (G.mem_neighborFinset origin u).mp hu
      rw [huo] at hadj
      exact G.loopless.irrefl origin hadj⟩⟩
  let I_abs : ℝ := ∫ t : ℝ, |deriv counterexampleDensity t|
  have hI_abs_nn : 0 ≤ I_abs := integral_nonneg fun _ ↦ abs_nonneg _
  let p₀ : ℝ := 4 / (lam ^ 2 + 1)
  have hp₀_pos : 0 < p₀ := by positivity
  let q₀ : ℝ := min (p₀ / 2) (1 / 8)
  have hq₀_pos : 0 < q₀ := lt_min (half_pos hp₀_pos) (by norm_num)
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t / q₀ - 1)
  have hχ_cont : Continuous χ :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous.comp
      (((continuous_const.mul continuous_id).div_const q₀).sub continuous_const)
  have hχ_c1 : ContDiff ℝ 1 (fun t ↦ χ t * deriv counterexampleDensity t) :=
    contDiff_one_cutoff_mul_deriv hq₀_pos
  have hχ_supp : HasCompactSupport (fun t ↦ χ t * deriv counterexampleDensity t) :=
    hasCompactSupport_counterexampleDensity.deriv.mul_left
  obtain ⟨M_χ, hMχ_pos, hχ_bound⟩ := norm_cauchySmoothIntegral_le hχ_c1 hχ_supp hlam
  let M₀ : ℝ := (lam ^ 2 + 1) * I_abs + (2 / (lam * p₀)) * I_abs + M_χ + 1
  refine ⟨M₀, by positivity, fun {ε} hε hε1 y hy_mem ↦ ?_⟩
  let x₀ := extendZeroOrigin G origin y
  let a_y : ℂ := (⟪delta B origin, (ballInclusion G origin 1).toContinuousLinearMap
    (greenOp (finiteAndersonOpOfTuple G hd origin lam 1 x₀) ((ε : ℂ) * I)
      (ballRestriction G origin 1 (delta B origin)))⟫_ℂ)⁻¹
  change ‖∫ t : ℝ, ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
    ((deriv counterexampleDensity t : ℝ) : ℂ)‖ ≤ M₀
  have hz : ((ε : ℂ) * I).im ≠ 0 := by simpa using hε.ne'
  have hx₀0 : x₀ v₀ = 0 := by simp [x₀, extendZeroOrigin, v₀]
  have ha_eq : a_y = -((ε : ℂ) * I) - ∑ v : ι', ((lam : ℂ) * (y v : ℂ) - (ε : ℂ) * I)⁻¹ := by
    have h := finiteGreenOfTuple_levelOne_zero_at_origin G hd htree origin lam x₀ hx₀0 hz
    dsimp only [a_y]
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [x₀, extendZeroOrigin, v.2]
  have ha_im_eq : -a_y.im = ε + ∑ v : ι', ε / ((lam * y v) ^ 2 + ε ^ 2) := by
    rw [ha_eq]
    simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, Complex.im_sum]
    have hterm : ∀ v : ι', (((lam : ℂ) * (y v : ℂ) - (ε : ℂ) * I)⁻¹).im =
        ε / ((lam * y v) ^ 2 + ε ^ 2) := fun v ↦ by
      rw [← Complex.ofReal_mul, inv_real_sub_mul_I_eq (lam * y v) ε]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    simp_rw [hterm]
    ring
  have ha_re_eq : -a_y.re = ∑ v : ι', (lam * y v) / ((lam * y v) ^ 2 + ε ^ 2) := by
    rw [ha_eq]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      neg_zero, zero_sub, Complex.re_sum, neg_neg]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Complex.ofReal_mul, inv_real_sub_mul_I_eq (lam * y v) ε]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have ha_im_lt : a_y.im < 0 := by
    have hsum_nn : 0 ≤ ∑ v : ι', ε / ((lam * y v) ^ 2 + ε ^ 2) :=
      Finset.sum_nonneg fun v _ ↦ div_nonneg hε.le (by positivity)
    linarith
  have hne_lin : ∀ t : ℝ, (lam : ℂ) * (t : ℂ) + a_y ≠ 0 := fun t h ↦ by
    have him := congrArg Complex.im h
    rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add, Complex.zero_im] at him
    linarith
  have hint_abs : Integrable (fun t : ℝ ↦ |deriv counterexampleDensity t|) volume :=
    contDiff_one_counterexampleDensity.continuous_deriv_one.abs.integrable_of_hasCompactSupport
      (hasCompactSupport_counterexampleDensity.deriv.comp_left abs_zero)
  by_cases hsmall : ∃ v : ι', y v < ε
  · obtain ⟨v, hv⟩ := hsmall
    have hterm_ge : (lam ^ 2 + 1)⁻¹ ≤ ε / ((lam * y v) ^ 2 + ε ^ 2) := by
      have hv0 : 0 ≤ y v := (hy_mem v).1
      have hy_sq : y v ^ 2 ≤ ε ^ 2 := by nlinarith
      have hsq : (lam * y v) ^ 2 + ε ^ 2 ≤ (lam ^ 2 + 1) * ε ^ 2 := by
        calc (lam * y v) ^ 2 + ε ^ 2 = lam ^ 2 * y v ^ 2 + ε ^ 2 := by ring
          _ ≤ lam ^ 2 * ε ^ 2 + ε ^ 2 := by gcongr
          _ = (lam ^ 2 + 1) * ε ^ 2 := by ring
      have h1 : ε / ((lam ^ 2 + 1) * ε ^ 2) ≤ ε / ((lam * y v) ^ 2 + ε ^ 2) :=
        div_le_div_of_nonneg_left hε.le (by positivity) hsq
      have h2 : ε / ((lam ^ 2 + 1) * ε ^ 2) = ((lam ^ 2 + 1) * ε)⁻¹ := by
        field_simp [hε.ne']
      have h3 : (lam ^ 2 + 1)⁻¹ ≤ ((lam ^ 2 + 1) * ε)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith : (lam ^ 2 + 1) * ε ≤ lam ^ 2 + 1)
      exact h3.trans (h2 ▸ h1)
    have hother_nn : 0 ≤ ∑ w ∈ Finset.univ.erase v, ε / ((lam * y w) ^ 2 + ε ^ 2) :=
      Finset.sum_nonneg fun w _ ↦ div_nonneg hε.le (by positivity)
    have hsplit_s := Finset.add_sum_erase Finset.univ
      (fun w : ι' ↦ ε / ((lam * y w) ^ 2 + ε ^ 2)) (Finset.mem_univ v)
    have him_ge : (lam ^ 2 + 1)⁻¹ ≤ -a_y.im := by linarith
    have hpt_le : ∀ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
        ((deriv counterexampleDensity t : ℝ) : ℂ)‖ ≤
        (lam ^ 2 + 1) * |deriv counterexampleDensity t| := fun t ↦ by
      have hnorm_ge : (lam ^ 2 + 1)⁻¹ ≤ ‖(lam : ℂ) * (t : ℂ) + a_y‖ := by
        calc (lam ^ 2 + 1)⁻¹ ≤ -a_y.im := him_ge
          _ = |((lam : ℂ) * (t : ℂ) + a_y).im| := by
              rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add,
                abs_of_neg ha_im_lt]
          _ ≤ ‖(lam : ℂ) * (t : ℂ) + a_y‖ := Complex.abs_im_le_norm _
      have hinv : ‖((lam : ℂ) * (t : ℂ) + a_y)⁻¹‖ ≤ lam ^ 2 + 1 := by
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) hnorm_ge).trans_eq (inv_inv _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
    have hint_lhs : Integrable (fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
        ((deriv counterexampleDensity t : ℝ) : ℂ)) volume :=
      ((Continuous.inv₀ ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
        hne_lin).mul (Complex.continuous_ofReal.comp
          contDiff_one_counterexampleDensity.continuous_deriv_one)).integrable_of_hasCompactSupport
        (hasCompactSupport_counterexampleDensity.deriv.comp_left Complex.ofReal_zero).mul_left
    calc ‖∫ t : ℝ, ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
          ((deriv counterexampleDensity t : ℝ) : ℂ)‖
        ≤ ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
            ((deriv counterexampleDensity t : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (lam ^ 2 + 1) * |deriv counterexampleDensity t| :=
          integral_mono hint_lhs.norm (hint_abs.const_mul _) hpt_le
      _ = (lam ^ 2 + 1) * I_abs := integral_const_mul _ _
      _ ≤ M₀ := by dsimp [M₀]; linarith [show 0 ≤ (2 / (lam * p₀)) * I_abs by positivity]
  · push Not at hsmall
    let v' : ι' := Classical.arbitrary ι'
    have hv'_ge : ε ≤ y v' := hsmall v'
    have hv'_le : y v' ≤ 1 / 4 := (hy_mem v').2
    have hv'_pos : 0 < y v' := hε.trans_le hv'_ge
    have hterm_ge : lam * p₀ ≤ (lam * y v') / ((lam * y v') ^ 2 + ε ^ 2) := by
      have hsq : (lam * y v') ^ 2 + ε ^ 2 ≤ (lam ^ 2 + 1) * (y v') ^ 2 := by nlinarith
      have h1 : (lam * y v') / ((lam ^ 2 + 1) * (y v') ^ 2) ≤
          (lam * y v') / ((lam * y v') ^ 2 + ε ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hlam.le hv'_pos.le) (by positivity) hsq
      have h2 : (lam * y v') / ((lam ^ 2 + 1) * (y v') ^ 2) = lam / ((lam ^ 2 + 1) * y v') := by
        field_simp [hv'_pos.ne']
      have h3 : lam * p₀ ≤ lam / ((lam ^ 2 + 1) * y v') := by
        have hden : (lam ^ 2 + 1) * y v' ≤ (lam ^ 2 + 1) / 4 := by
          calc (lam ^ 2 + 1) * y v' ≤ (lam ^ 2 + 1) * (1 / 4) := by gcongr
            _ = (lam ^ 2 + 1) / 4 := by ring
        calc lam * p₀ = lam / ((lam ^ 2 + 1) / 4) := by
              dsimp [p₀]; field_simp [(by positivity : lam ^ 2 + 1 ≠ 0)]
          _ ≤ lam / ((lam ^ 2 + 1) * y v') :=
              div_le_div_of_nonneg_left hlam.le (by positivity) hden
      exact h3.trans (h2 ▸ h1)
    have hother_nn : 0 ≤ ∑ w ∈ Finset.univ.erase v',
        (lam * y w) / ((lam * y w) ^ 2 + ε ^ 2) :=
      Finset.sum_nonneg fun w _ ↦ div_nonneg (mul_nonneg hlam.le (hy_mem w).1) (by positivity)
    have hsplit_s := Finset.add_sum_erase Finset.univ
      (fun w : ι' ↦ (lam * y w) / ((lam * y w) ^ 2 + ε ^ 2)) (Finset.mem_univ v')
    have hre_ge : lam * p₀ ≤ -a_y.re := by linarith
    let f₁ : ℝ → ℂ := fun t ↦ ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
      (((1 - χ t) * deriv counterexampleDensity t : ℝ) : ℂ)
    let f₂ : ℝ → ℂ := fun t ↦ ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
      ((χ t * deriv counterexampleDensity t : ℝ) : ℂ)
    have hinv_cont : Continuous fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ :=
      Continuous.inv₀ ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
        hne_lin
    have hf₁_int : Integrable f₁ volume :=
      (hinv_cont.mul (Complex.continuous_ofReal.comp
        ((continuous_const.sub hχ_cont).mul
          contDiff_one_counterexampleDensity.continuous_deriv_one))).integrable_of_hasCompactSupport
        ((hasCompactSupport_counterexampleDensity.deriv.mul_left).comp_left
          Complex.ofReal_zero).mul_left
    have hf₂_int : Integrable f₂ volume :=
      Continuous.integrable_of_hasCompactSupport
        (hinv_cont.mul (Complex.continuous_ofReal.comp hχ_c1.continuous))
        ((hχ_supp.comp_left Complex.ofReal_zero).mul_left)
    have hsplit_fn : (fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) + a_y)⁻¹ *
        ((deriv counterexampleDensity t : ℝ) : ℂ)) = fun t ↦ f₁ t + f₂ t := by
      ext t; dsimp only [f₁, f₂]; push_cast; ring
    rw [hsplit_fn, integral_add hf₁_int hf₂_int]
    have hf₁_bound : ‖∫ t : ℝ, f₁ t‖ ≤ (2 / (lam * p₀)) * I_abs := by
      have hpt₁ : ∀ t : ℝ,
          ‖f₁ t‖ ≤ (2 / (lam * p₀)) * |deriv counterexampleDensity t| := fun t ↦ by
        dsimp only [f₁]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        by_cases ht : t < q₀ / 2
        · have hre_neg : ((lam : ℂ) * (t : ℂ) + a_y).re ≤ -(lam * p₀ / 2) := by
            rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
            have htp : t ≤ p₀ / 2 :=
              ht.le.trans ((half_le_self hq₀_pos.le).trans (min_le_left _ _))
            have hlt : lam * t ≤ lam * (p₀ / 2) := mul_le_mul_of_nonneg_left htp hlam.le
            linarith
          have hnorm_ge : lam * p₀ / 2 ≤ ‖(lam : ℂ) * (t : ℂ) + a_y‖ := by
            calc lam * p₀ / 2 ≤ -((lam : ℂ) * (t : ℂ) + a_y).re := by linarith
              _ ≤ |((lam : ℂ) * (t : ℂ) + a_y).re| := neg_le_abs _
              _ ≤ ‖(lam : ℂ) * (t : ℂ) + a_y‖ := Complex.abs_re_le_norm _
          have hinv_le : ‖((lam : ℂ) * (t : ℂ) + a_y)⁻¹‖ ≤ 2 / (lam * p₀) := by
            rw [norm_inv]
            exact (inv_anti₀ (by positivity) hnorm_ge).trans_eq (by ring)
          have h1χ_le : |1 - χ t| ≤ 1 := by
            have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
            have h1 : χ t ≤ 1 := Real.smoothTransition.le_one _
            rw [abs_of_nonneg (by linarith)]; linarith
          calc ‖((lam : ℂ) * (t : ℂ) + a_y)⁻¹‖ * (|1 - χ t| * |deriv counterexampleDensity t|)
              ≤ (2 / (lam * p₀)) * (1 * |deriv counterexampleDensity t|) :=
                mul_le_mul hinv_le (mul_le_mul_of_nonneg_right h1χ_le (abs_nonneg _))
                  (by positivity) (by positivity)
            _ = (2 / (lam * p₀)) * |deriv counterexampleDensity t| := by ring
        · have hge : 1 ≤ 4 * t / q₀ - 1 := by
            have h1 : q₀ / 2 ≤ t := le_of_not_gt ht
            rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hq₀_pos]
            linarith
          simp only [show χ t = 1 from Real.smoothTransition.one_of_one_le hge, sub_self, abs_zero,
            zero_mul, mul_zero]
          positivity
      calc ‖∫ t : ℝ, f₁ t‖ ≤ ∫ t : ℝ, ‖f₁ t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (2 / (lam * p₀)) * |deriv counterexampleDensity t| :=
            integral_mono hf₁_int.norm (hint_abs.const_mul _) hpt₁
        _ = (2 / (lam * p₀)) * I_abs := integral_const_mul _ _
    have hf₂_bound : ‖∫ t : ℝ, f₂ t‖ ≤ M_χ := by
      simpa only [f₂, cauchySmoothIntegral_def] using hχ_bound a_y ha_im_lt
    calc ‖(∫ t : ℝ, f₁ t) + ∫ t : ℝ, f₂ t‖
        ≤ ‖∫ t : ℝ, f₁ t‖ + ‖∫ t : ℝ, f₂ t‖ := norm_add_le _ _
      _ ≤ (2 / (lam * p₀)) * I_abs + M_χ := add_le_add hf₁_bound hf₂_bound
      _ ≤ M₀ := by dsimp [M₀]; linarith [show 0 ≤ (lam ^ 2 + 1) * I_abs by positivity]

private lemma norm_iteratedDeriv_levelOne_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hK : 1 ≤ K) (hd : G.IsRegularOfDegree (K + 1)) (htree : G.IsTree)
    (origin : B) {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = densityMeasure counterexampleDensity) :
    ∃ M₁ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ‖iteratedDeriv 1 (expectedFiniteGreen G hd origin lam μ 1) ((ε : ℂ) * I)‖ ≤ M₁ := by
  let ι₁ := ↥(ballVertices G origin 1)
  let v₀ : ι₁ := ⟨origin, self_mem_ballVertices G origin 1⟩
  let ι' := {v : ι₁ // v ≠ v₀}
  let e_homeo := Homeomorph.piSplitAt (ι := ι₁) v₀ (fun _ : ι₁ ↦ ℝ)
  let e_eqv := Equiv.piSplitAt v₀ (fun _ : ι₁ ↦ ℝ)
  let e : (ι₁ → ℝ) ≃ᵐ ℝ × (ι' → ℝ) :=
    { toEquiv := e_eqv
      measurable_toFun := e_homeo.continuous.measurable
      measurable_invFun := e_homeo.symm.continuous.measurable }
  have he_symm_v₀ : ∀ q : ℝ × (ι' → ℝ), e.symm q v₀ = q.1 := fun q ↦ by
    change e_eqv.symm q v₀ = q.1; simp [e_eqv]
  have he_symm_ne : ∀ (q : ℝ × (ι' → ℝ)) (v : ι₁) (hv : v ≠ v₀),
      e.symm q v = q.2 ⟨v, hv⟩ := fun q v hv ↦ by
    change e_eqv.symm q v = q.2 ⟨v, hv⟩; simp [e_eqv, hv]
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι₁ ↦ (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ (volume : Measure ℝ))) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι₁ ↦ (volume : Measure ℝ)) v₀
  obtain ⟨M_c, _, hc_bound⟩ := norm_cauchySmoothIntegral_le
    contDiff_one_counterexampleDensity hasCompactSupport_counterexampleDensity hlam
  obtain ⟨M₀, _, h₀_bound⟩ := levelOne_origin_inner_bound G hK hd htree origin hlam
  let I_max : ℝ := max 1 (∫ t : ℝ, |deriv counterexampleDensity t|)
  have hI_fac : ∀ k ≤ 1, ∫ t : ℝ, |iteratedDeriv k counterexampleDensity t| ≤ I_max :=
    fun k hk ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simp_rw [iteratedDeriv_zero, abs_of_nonneg (counterexampleDensity_nonneg _)]
        rw [integral_counterexampleDensity_eq_one]
        exact le_max_left _ _
      · rw [iteratedDeriv_one]; exact le_max_right _ _
  let M_term : ℝ := max M_c M₀ * I_max ^ Fintype.card ι'
  let M₁ : ℝ := lam⁻¹ * ((Fintype.card ι₁ : ℝ) * M_term) + 1
  refine ⟨M₁, by positivity, fun {ε} hε hε1 ↦ ?_⟩
  have hz : 0 < ((ε : ℂ) * I).im := by simpa using hε
  rw [iteratedDeriv_expectedFiniteGreen_eq G hd origin hlam contDiff_one_counterexampleDensity
    hasCompactSupport_counterexampleDensity counterexampleDensity_nonneg hμ 1 le_rfl hz,
    pow_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  let G_fn : (ι₁ → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin 1).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam 1 x) ((ε : ℂ) * I)
        (ballRestriction G origin 1 (delta B origin)))⟫_ℂ
  have hterm_le : ∀ α : Fin 1 → ι₁,
      ‖∫ x : ι₁ → ℝ, G_fn x *
          ∏ v : ι₁, ((iteratedDeriv (siteDerivCount α v) counterexampleDensity (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)‖ ≤ M_term := fun α ↦ by
    let w₀ : (ι₁ → ℝ) → ℂ := fun x ↦
      G_fn x * ∏ v : ι₁,
        ((iteratedDeriv (siteDerivCount α v) counterexampleDensity (x v) : ℝ) : ℂ)
    have hfac_int : ∀ v : ι₁, Integrable (fun t : ℝ ↦
        iteratedDeriv (siteDerivCount α v) counterexampleDensity t) volume := fun v ↦
      (contDiff_one_counterexampleDensity.continuous_iteratedDeriv _
        (by exact_mod_cast siteDerivCount_le α v)).integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv hasCompactSupport_counterexampleDensity _)
    have hw₀_int : Integrable w₀ (Measure.pi fun _ ↦ volume) :=
      (integrable_density_prod _ hfac_int).bdd_mul
        ((continuous_finiteGreen_ofTuple G hd origin lam 1 hz.ne' origin
          origin).measurable.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam 1 x hz.ne')
    have he_int : Integrable (fun q : ℝ × (ι' → ℝ) ↦ w₀ (e.symm q))
        ((volume : Measure ℝ).prod (Measure.pi fun _ ↦ volume)) :=
      hmp.symm.integrable_comp_of_integrable hw₀_int
    let inner_fn : (ι' → ℝ) → ℂ := fun y ↦
      ∫ t : ℝ, G_fn (e.symm (t, y)) *
        ((iteratedDeriv (siteDerivCount α v₀) counterexampleDensity t : ℝ) : ℂ)
    have hfiber : ∀ y : ι' → ℝ, (∫ t : ℝ, w₀ (e.symm (t, y))) =
        inner_fn y * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v) : ℝ) : ℂ) := fun y ↦ by
      have hprod_sub : ∀ t : ℝ,
          ∏ v : ι₁, ((iteratedDeriv (siteDerivCount α v) counterexampleDensity
            (e.symm (t, y) v) : ℝ) : ℂ) =
            ((iteratedDeriv (siteDerivCount α v₀) counterexampleDensity t : ℝ) : ℂ) *
              ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
                counterexampleDensity (y v) : ℝ) : ℂ) := fun t ↦ by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), he_symm_v₀ (t, y)]
        congr 1
        rw [← Finset.prod_coe_sort (Finset.univ.erase v₀)]
        refine Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun v ↦
            Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
          _ _ fun v ↦ ?_
        rw [he_symm_ne (t, y) v.1 (Finset.mem_erase.mp v.2).1]
        rfl
      have hfn : (fun t : ℝ ↦ w₀ (e.symm (t, y))) =
          fun t ↦ (G_fn (e.symm (t, y)) *
            ((iteratedDeriv (siteDerivCount α v₀) counterexampleDensity t : ℝ) : ℂ)) *
            ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
              counterexampleDensity (y v) : ℝ) : ℂ) := by
        ext t; dsimp only [w₀]; rw [hprod_sub t, mul_assoc]
      rw [hfn, integral_mul_const]
    have hsplit_eq : ∫ x : ι₁ → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume) =
        ∫ y : ι' → ℝ, inner_fn y * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v) : ℝ) : ℂ) ∂(Measure.pi fun _ ↦ volume) := by
      rw [(hmp.symm.integral_comp' (g := w₀)).symm, integral_prod_symm _ he_int]
      exact integral_congr_ae (ae_of_all _ hfiber)
    have houter_int : Integrable (fun y : ι' → ℝ ↦
        inner_fn y * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v) : ℝ) : ℂ)) (Measure.pi fun _ ↦ volume) :=
      he_int.integral_prod_right.congr (ae_of_all _ hfiber)
    have hG_split : ∀ (y : ι' → ℝ) (t : ℝ),
        G_fn (e.symm (t, y)) =
          ((lam : ℂ) * (t : ℂ) + (G_fn (extendZeroOrigin G origin y))⁻¹)⁻¹ := fun y t ↦ by
      let ω_t : B → ℝ := fun b ↦
        if hb : b ∈ ballVertices G origin 1 then e.symm (t, y) ⟨b, hb⟩ else 0
      have hω_t : (ballVertices G origin 1).restrict ω_t = e.symm (t, y) := by
        ext ⟨b, hb⟩; simp [ω_t, hb]
      have hω_0 : (ballVertices G origin 1).restrict (Function.update ω_t origin 0) =
          extendZeroOrigin G origin y := by
        ext ⟨b, hb⟩
        change Function.update ω_t origin 0 b = extendZeroOrigin G origin y ⟨b, hb⟩
        by_cases hbo : b = origin
        · have hv : (⟨b, hb⟩ : ι₁) = v₀ := Subtype.ext hbo
          have hl : Function.update ω_t origin 0 b = 0 := by rw [hbo, Function.update_self]
          have hr : extendZeroOrigin G origin y ⟨b, hb⟩ = 0 := by
            rw [hv]; simp [extendZeroOrigin, v₀]
          rw [hl, hr]
        · have hne : (⟨b, hb⟩ : ι₁) ≠ v₀ := fun h ↦ hbo (congrArg Subtype.val h)
          rw [Function.update_of_ne hbo]
          simp only [ω_t, hb, ↓reduceDIte, extendZeroOrigin, v₀, hne]
          exact he_symm_ne (t, y) ⟨b, hb⟩ hne
      have hup := finiteGreen_update_origin_eq G hd origin lam 1 ω_t t hz
      have hω_t' : Function.update ω_t origin t = ω_t := by
        ext b
        by_cases hbo : b = origin
        · rw [hbo, Function.update_self]
          simp only [ω_t, self_mem_ballVertices, ↓reduceDIte]
          exact (he_symm_v₀ (t, y)).symm
        · rw [Function.update_of_ne hbo]
      rw [hω_t'] at hup
      have hg1 := finiteGreen_eq_ofTuple G hd origin lam 1 ω_t ((ε : ℂ) * I) origin origin
      have hg0 := finiteGreen_eq_ofTuple G hd origin lam 1
        (Function.update ω_t origin 0) ((ε : ℂ) * I) origin origin
      rw [hω_t] at hg1
      rw [hω_0] at hg0
      dsimp only [G_fn]
      rw [← hg1, hup, hg0]
    have ha_im : ∀ y : ι' → ℝ, ((G_fn (extendZeroOrigin G origin y))⁻¹).im < 0 := fun y ↦ by
      let ω₀ : B → ℝ := fun b ↦
        if hb : b ∈ ballVertices G origin 1 then extendZeroOrigin G origin y ⟨b, hb⟩ else 0
      have hω₀ : (ballVertices G origin 1).restrict ω₀ = extendZeroOrigin G origin y := by
        ext ⟨b, hb⟩; simp [ω₀, hb]
      have him := im_inv_finiteGreen_diag_lt_zero G hd origin lam 1 ω₀
        (self_mem_ballVertices G origin 1) hz
      have hg := finiteGreen_eq_ofTuple G hd origin lam 1 ω₀ ((ε : ℂ) * I) origin origin
      rw [hω₀] at hg
      dsimp only [G_fn]
      rwa [← hg]
    have hpt_outer : ∀ y : ι' → ℝ,
        ‖inner_fn y * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v) : ℝ) : ℂ)‖ ≤
          max M_c M₀ * ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1)
            counterexampleDensity (y v)| := fun y ↦ by
      have hprod_norm : ‖∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v) : ℝ) : ℂ)‖ =
          ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1) counterexampleDensity (y v)| := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun v _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, hprod_norm]
      by_cases hα : α 0 = v₀
      · have hcnt0 : siteDerivCount α v₀ = 1 := by
          rw [siteDerivCount_def]
          have heq : (Finset.univ.filter fun i : Fin 1 ↦ α i = v₀) = Finset.univ := by
            ext i; simp [Subsingleton.elim i 0, hα]
          rw [heq, Finset.card_univ, Fintype.card_fin]
        have hcnt_ne : ∀ v : ι', siteDerivCount α v.1 = 0 := fun v ↦ by
          rw [siteDerivCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          rw [Subsingleton.elim i 0, hα] at hi
          exact v.2 hi.symm
        by_cases hy_mem : ∀ v : ι', y v ∈ Set.Icc (0 : ℝ) (1 / 4)
        · have hinner_le : ‖inner_fn y‖ ≤ M₀ := by
            dsimp only [inner_fn]
            simp_rw [hcnt0, iteratedDeriv_one, hG_split y]
            exact h₀_bound hε hε1 y hy_mem
          exact mul_le_mul_of_nonneg_right (hinner_le.trans (le_max_right _ _))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        · push Not at hy_mem
          obtain ⟨v_out, hv_out⟩ := hy_mem
          have hg0 : counterexampleDensity (y v_out) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hv_out (tsupport_counterexampleDensity_subset hm)
          have hprod0 : ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1)
              counterexampleDensity (y v)| = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ v_out)
              (by rw [hcnt_ne v_out, iteratedDeriv_zero, hg0, abs_zero])
          rw [hprod0, mul_zero, mul_zero]
      · have hcnt0 : siteDerivCount α v₀ = 0 := by
          rw [siteDerivCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          rw [Subsingleton.elim i 0] at hi
          exact hα hi
        have hinner_le : ‖inner_fn y‖ ≤ M_c := by
          dsimp only [inner_fn]
          simp_rw [hcnt0, iteratedDeriv_zero, hG_split y]
          simpa only [cauchySmoothIntegral_def] using hc_bound _ (ha_im y)
        exact mul_le_mul_of_nonneg_right (hinner_le.trans (le_max_left _ _))
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hint_rhs : Integrable (fun y : ι' → ℝ ↦
        max M_c M₀ * ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v)|) (Measure.pi fun _ ↦ volume) :=
      (Integrable.fintype_prod fun v : ι' ↦ (hfac_int v.1).abs).const_mul _
    have hprod_bound : ∫ y : ι' → ℝ, ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1)
          counterexampleDensity (y v)| ∂(Measure.pi fun _ ↦ volume) ≤
        I_max ^ Fintype.card ι' := by
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
        (fun v : ι' ↦ fun t : ℝ ↦ |iteratedDeriv (siteDerivCount α v.1) counterexampleDensity t|)
        (μ := fun _ : ι' ↦ (volume : Measure ℝ))]
      calc ∏ v : ι', ∫ t : ℝ, |iteratedDeriv (siteDerivCount α v.1) counterexampleDensity t|
          ≤ ∏ _v : ι', I_max := Finset.prod_le_prod₀
            (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
            fun v _ ↦ hI_fac _ (siteDerivCount_le α v.1)
        _ = I_max ^ Fintype.card ι' := by simp
    change ‖∫ x : ι₁ → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume)‖ ≤ M_term
    rw [hsplit_eq]
    calc ‖∫ y : ι' → ℝ, inner_fn y * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
            counterexampleDensity (y v) : ℝ) : ℂ) ∂(Measure.pi fun _ ↦ volume)‖
        ≤ ∫ y : ι' → ℝ, ‖inner_fn y * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1)
            counterexampleDensity (y v) : ℝ) : ℂ)‖ ∂(Measure.pi fun _ ↦ volume) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ι' → ℝ, max M_c M₀ * ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1)
            counterexampleDensity (y v)| ∂(Measure.pi fun _ ↦ volume) :=
          integral_mono houter_int.norm hint_rhs hpt_outer
      _ = max M_c M₀ * ∫ y : ι' → ℝ, ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1)
            counterexampleDensity (y v)| ∂(Measure.pi fun _ ↦ volume) :=
          integral_const_mul _ _
      _ ≤ M_term := mul_le_mul_of_nonneg_left hprod_bound (by positivity)
  have hcard_fn : Fintype.card (Fin 1 → ι₁) = Fintype.card ι₁ := by simp
  calc lam⁻¹ * ‖∑ α : Fin 1 → ι₁, ∫ x : ι₁ → ℝ, G_fn x *
        ∏ v : ι₁, ((iteratedDeriv (siteDerivCount α v) counterexampleDensity (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)‖
      ≤ lam⁻¹ * ∑ α : Fin 1 → ι₁, ‖∫ x : ι₁ → ℝ, G_fn x *
          ∏ v : ι₁, ((iteratedDeriv (siteDerivCount α v) counterexampleDensity (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hlam.le)
    _ ≤ lam⁻¹ * ∑ _α : Fin 1 → ι₁, M_term :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hterm_le α) (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ * ((Fintype.card ι₁ : ℝ) * M_term) := by simp [hcard_fn]
    _ ≤ M₁ := by dsimp [M₁]; linarith

end LevelOneBound

/-! ### Counterexample Theorems Refuting Literal Proposition 2.6 at `L = 0, m = 1, ℓ = 1` -/

section CounterexampleTheorems

/-- **Counterexample to the literal `L = 0, m = 1, ℓ = 1` case of Proposition 2.6.**
On `SimpleGraph.regularTree (K + 1)` (`K ≥ 1`), there exist `lam > 0`, a compactly supported `C^1`
probability density `g`, `μ = densityMeasure g`, and localization parameters `(a, b, s, C_s, ξ_s)`
satisfying `AndersonLocalizationHypothesis` with `m = 1, p = 1`, such that the difference of
first derivatives at `L = 1` and `L = 0` is unbounded on `{z : ℂ | z.re ∈ [a, b] ∧ 0 < z.im}`. -/
theorem not_exists_bound_deriv_expectedFiniteGreen_diff_zero {K : ℕ} (hK : 1 ≤ K) :
    ∃ (lam : ℝ) (g : ℝ → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (a b s C_s ξ_s : ℝ), 0 < lam ∧ a < b ∧
      AndersonLocalizationHypothesis (SimpleGraph.regularTree (K + 1))
        (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1)) lam
        μ g 1 1 a b s C_s ξ_s ∧
      ¬ ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
        ‖iteratedDeriv 1 (expectedFiniteGreen (SimpleGraph.regularTree (K + 1))
            (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1))
            lam μ 1) z -
          iteratedDeriv 1 (expectedFiniteGreen (SimpleGraph.regularTree (K + 1))
            (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1))
            lam μ 0) z‖ ≤ M := by
  let G := SimpleGraph.regularTree (K + 1)
  let root := SimpleGraph.reducedTreeRoot (K + 1)
  let hB := isBetheLattice_regularTree hK
  let ξ_s : ℝ := 2 * Real.log ((K : ℝ) + 1) * 4 + 1
  have hξ : 2 * Real.log ((K : ℝ) + 1) * (3 + ((1 : ℕ) : ℝ)) < ξ_s := by
    dsimp [ξ_s]; norm_num
  have _ : IsProbabilityMeasure (densityMeasure counterexampleDensity) :=
    isProbabilityMeasure_densityMeasure
      (contDiff_one_counterexampleDensity.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_counterexampleDensity)
      counterexampleDensity_nonneg integral_counterexampleDensity_eq_one
  obtain ⟨lam₀, _, hHyp_ge⟩ := andersonLocalizationHypothesis_of_high_disorder G hB
    contDiff_one_counterexampleDensity hasCompactSupport_counterexampleDensity
    counterexampleDensity_nonneg integral_counterexampleDensity_eq_one
    le_rfl le_rfl (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hξ
  let lam : ℝ := max lam₀ 1
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hHyp := hHyp_ge lam (le_max_left _ _)
  refine ⟨lam, counterexampleDensity, densityMeasure counterexampleDensity, inferInstance,
    -1, 1, 1 / 2, 1, ξ_s, hlam, by norm_num, hHyp, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨M₁, _, h1_bound⟩ := norm_iteratedDeriv_levelOne_le G hK hB.isRegular hB.isTree
    root hlam rfl
  obtain ⟨c₁, M_tail, hc₁_pos, _, h0_bound⟩ :=
    re_iteratedDeriv_levelZero_lower_bound G hB.isRegular root hlam rfl
  let T : ℝ := max 1 ((M + M₁ + M_tail + 1) / c₁ + Real.log (-Real.log (1 / 8)))
  let ε : ℝ := min (min 1 (lam / 16)) (lam * Real.exp (-Real.exp T))
  have hε_pos : 0 < ε := lt_min (lt_min zero_lt_one (by positivity))
    (mul_pos hlam (Real.exp_pos _))
  have hε_le_min : ε ≤ min 1 (lam / 16) := min_le_left _ _
  have hε_div_le : ε / lam ≤ Real.exp (-Real.exp T) :=
    (div_le_iff₀ hlam).mpr ((min_le_right _ _).trans_eq (mul_comm _ _))
  have hlog1 : Real.exp T ≤ -Real.log (ε / lam) := by
    have hle := Real.log_le_log (div_pos hε_pos hlam) hε_div_le
    rw [Real.log_exp] at hle
    linarith
  have hlog2 : T ≤ Real.log (-Real.log (ε / lam)) := by
    have hle := Real.log_le_log (Real.exp_pos T) hlog1
    rwa [Real.log_exp] at hle
  have h0_lower : M + M₁ + 1 ≤
      (iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
        lam (densityMeasure counterexampleDensity) 0) ((ε : ℂ) * I)).re := by
    have hb := h0_bound hε_pos hε_le_min
    have hT : (M + M₁ + M_tail + 1) / c₁ + Real.log (-Real.log (1 / 8)) ≤ T := le_max_right _ _
    have h1 : M + M₁ + 1 ≤ c₁ * (T - Real.log (-Real.log (1 / 8))) - M_tail := by
      have hsub : (M + M₁ + M_tail + 1) / c₁ ≤ T - Real.log (-Real.log (1 / 8)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hc₁_pos.le
      rw [mul_div_cancel₀ _ hc₁_pos.ne'] at hmul
      linarith
    have h2 : c₁ * (T - Real.log (-Real.log (1 / 8))) - M_tail ≤
        c₁ * (Real.log (-Real.log (ε / lam)) - Real.log (-Real.log (1 / 8))) - M_tail := by
      gcongr
    linarith
  have hz_re : ((ε : ℂ) * I).re ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_self]
    norm_num
  have hdiff_le := hM ((ε : ℂ) * I) hz_re (by simpa using hε_pos)
  have h1_le := h1_bound hε_pos (hε_le_min.trans (min_le_left _ _))
  have h0_norm : ‖iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
        lam (densityMeasure counterexampleDensity) 0) ((ε : ℂ) * I)‖ ≤ M + M₁ := by
    have htri := norm_sub_le
      (iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
        lam (densityMeasure counterexampleDensity) 1) ((ε : ℂ) * I))
      (iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
        lam (densityMeasure counterexampleDensity) 1) ((ε : ℂ) * I) -
        iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
        lam (densityMeasure counterexampleDensity) 0) ((ε : ℂ) * I))
    simp only [sub_sub_cancel] at htri
    linarith
  have hre_le : (iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
      lam (densityMeasure counterexampleDensity) 0) ((ε : ℂ) * I)).re ≤
      ‖iteratedDeriv 1 (expectedFiniteGreen G hB.isRegular root
        lam (densityMeasure counterexampleDensity) 0) ((ε : ℂ) * I)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith

/-- **Refutation of the literal Proposition 2.6 inequality at `L = 0, m = 1, ℓ = 1`.**
There exists an explicit `AndersonLocalizationHypothesis` instance (`m = 1, p = 1`) on
`SimpleGraph.regularTree (K + 1)` for which no `C_tilde > 0` satisfies the literal Proposition 2.6
bound at `L = 0, ℓ = 1`. -/
theorem not_prop26_literal_at_zero {K : ℕ} (hK : 1 ≤ K) :
    ∃ (lam : ℝ) (g : ℝ → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (a b s C_s ξ_s : ℝ), 0 < lam ∧ a < b ∧
      AndersonLocalizationHypothesis (SimpleGraph.regularTree (K + 1))
        (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1)) lam
        μ g 1 1 a b s C_s ξ_s ∧
      ¬ ∃ C_tilde : ℝ, 0 < C_tilde ∧ ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
        ‖iteratedDeriv 1 (expectedFiniteGreen (SimpleGraph.regularTree (K + 1))
            (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1))
            lam μ 1) z -
          iteratedDeriv 1 (expectedFiniteGreen (SimpleGraph.regularTree (K + 1))
            (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1))
            lam μ 0) z‖ ≤
          C_tilde * Real.exp (-((0 + 1 : ℝ) *
            (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (0 + 1 : ℝ)) *
              ((2 * 0 + 3 : ℝ) + ((0 + 2 : ℝ) * ((1 : ℝ) + 1)))))) := by
  obtain ⟨lam, g, μ, hμ, a, b, s, C_s, ξ_s, hlam, hab, hHyp, hnot⟩ :=
    not_exists_bound_deriv_expectedFiniteGreen_diff_zero hK
  refine ⟨lam, g, μ, hμ, a, b, s, C_s, ξ_s, hlam, hab, hHyp, ?_⟩
  rintro ⟨C_tilde, _, hbound⟩
  exact hnot ⟨_, hbound⟩

end CounterexampleTheorems

end Papers.arxiv_2204_08660
