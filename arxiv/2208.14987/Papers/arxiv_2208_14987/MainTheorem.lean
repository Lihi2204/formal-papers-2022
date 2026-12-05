module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14987.SlopeMalliavin
public import Papers.arxiv_2208_14987.SteinWasserstein
public import Papers.arxiv_2208_14987.TwoPointLemmas

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Theorems: KPZ Variance Slope, Two-Point Correlation, and Wasserstein Bound

Formalization of **Theorem 1** (`\label{Main}`, lines `225–232` and Section `2` proof lines
`330–382`), the second-derivative endpoint density identity (line `207`), the cross-correlation
Fubini symmetry identity (lines `222–223`), and the two-dimensional Stein–Malliavin integration
by parts identity (line `372`) from `arXiv:2208.14987v1` (*On the two-point function of the
one-dimensional KPZ equation* by Sergio I. López and Leandro P. R. Pimentel).

## Main declarations

* `hasDerivWithinAt_kpzVarianceAux_of_nonneg`, `hasDerivWithinAt_kpzVarianceAux_of_nonpos`,
  `hasDerivAt_kpzVarianceAux_of_pos`, `hasDerivAt_kpzVarianceAux_of_neg`,
  `hasDerivAt_kpzVarianceAux_of_ne_zero`: one-sided and two-sided derivatives of the auxiliary
  endpoint functional $G_t(x)$ (`kpzVarianceAux`). At $x = 0$, $G_t$ has right derivative
  $\mathbb{P}_{0,t}[Y \le 0] = 1/2$ and left derivative $\mathbb{P}_{0,t}[Y \le 0] - 1 = -1/2$,
  which cancel the corner of $-\sigma^2 |x|$ in $g_t(x)$.
* `hasDerivAt_kpzScaling`, `deriv_kpzScaling`: **Theorem 1(1)** (`\label{Main}`, line `228`),
  proving $g'_t(y) = \sigma^2 (2\mathbb{P}_{0,t}[Y \le y] - 1)$ for all $y \in \mathbb{R}$.
* `hasDerivAt_deriv_kpzScaling`, `annealedDensity_eq_deriv_deriv_kpzScaling_div`: second
  derivative identity $\mathbf{E}[p_{0,t}(y)] = g''_t(y) / (2\sigma^2)$ at continuity points of
  the annealed endpoint density (line `207`).
* `integral_kpzSlope_mul_kpzSlope_zero`, `integral_mul_crossCorrelation_eq`: **Theorem 1(2)**
  (`\label{Main}`, line `229`) and cross-correlation Fubini symmetry (lines `222–223`).
* `integral_steinTwoDimOp_slope_eq`, `wassersteinEDist_slopeJointLaw_slopeProductLaw_le`,
  `wassersteinEDist_slopeJointLaw_slopeProductLaw_le_deriv_deriv_kpzScaling`:
  Stein–Malliavin integration by parts identity (line `372`), **Theorem 1(3)** (`\label{Main}`,
  line `230`) bounding $W_1(\theta_t, \eta_t)$, and the line-`211` second-derivative integral form
  in terms of $g''_t(x - y) / 2$.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Introduction, line `207`: `hasDerivAt_deriv_kpzScaling`,
    `annealedDensity_eq_deriv_deriv_kpzScaling_div`.
  - Introduction, line `211`:
    `wassersteinEDist_slopeJointLaw_slopeProductLaw_le_deriv_deriv_kpzScaling`.
  - Introduction, lines `222–223`: `integral_mul_crossCorrelation_eq`.
  - Theorem `1(1)` (`\label{Main}`, line `228`): `hasDerivAt_kpzScaling`, `deriv_kpzScaling`.
  - Theorem `1(2)` (`\label{Main}`, line `229`): `integral_kpzSlope_mul_kpzSlope_zero`.
  - Theorem `1(3)` (`\label{Main}`, line `230`): `integral_steinTwoDimOp_slope_eq`,
    `wassersteinEDist_slopeJointLaw_slopeProductLaw_le`.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Derivative of the Auxiliary Endpoint Functional and Theorem 1(1) -/

section VarianceDerivative

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

private lemma continuous_annealedMeasure_Iic [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun u : ℝ ↦ (annealedMeasure P Z W σ 0 t (Set.Iic u)).toReal) := by
  let μ : Measure ℝ := annealedMeasure P Z W σ 0 t
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  have := noAtoms_annealedMeasure P Z W σ 0 t
  let F : ℝ → ℝ := fun u ↦ (μ (Set.Iic u)).toReal
  have hF_mono : Monotone F := fun _ _ hab ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
  rw [continuous_iff_continuousAt]; intro u₀
  have hright : ContinuousWithinAt F (Set.Ici u₀) u₀ := by
    let s : ℕ → Set ℝ := fun n ↦ Set.Iic (u₀ + 1 / (n + 1 : ℝ))
    have hinter : (⋂ n : ℕ, s n) = Set.Iic u₀ := by
      ext y; simp only [Set.mem_iInter, Set.mem_Iic, s]
      refine ⟨fun hy ↦ ge_of_tendsto'
        (by simpa using (tendsto_const_nhds (x := u₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        hy, fun hy n ↦ hy.trans (le_add_of_nonneg_right (by positivity))⟩
    have hm := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun _ _ hij ↦ Set.Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top μ _⟩
    rw [hinter] at hm
    have hlim := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hm
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨N, hN⟩
    have hN' := hN N le_rfl
    have hnn : (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := by positivity
    dsimp [F, s] at hN' ⊢
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF_mono (by linarith)))] at hN'
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun u (hu : u₀ ≤ u) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF_mono hu))]
    rw [Real.dist_eq] at hdist
    linarith [hF_mono (by linarith [(abs_lt.mp hdist).2] : u ≤ u₀ + 1 / (N + 1 : ℝ))]
  have hleft : ContinuousWithinAt F (Set.Iic u₀) u₀ := by
    let s : ℕ → Set ℝ := fun n ↦ Set.Iic (u₀ - 1 / (n + 1 : ℝ))
    have hunion : (⋃ n : ℕ, s n) = Set.Iio u₀ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio, s]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self u₀ (by positivity)), fun hy ↦ ?_⟩
      rcases exists_nat_one_div_lt (sub_pos.mpr hy) with ⟨n, hn⟩; exact ⟨n, by linarith⟩
    have hIio : μ (Set.Iio u₀) = μ (Set.Iic u₀) := by
      rw [← Set.Iio_union_right, measure_union (by simp) (measurableSet_singleton u₀),
        measure_singleton, add_zero]
    have hm := tendsto_measure_iUnion_atTop (μ := μ) (s := s)
      (fun _ _ hij ↦ Set.Iic_subset_Iic.mpr (by gcongr))
    rw [hunion, hIio] at hm
    have hlim := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hm
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨N, hN⟩
    have hN' := hN N le_rfl
    have hnn : (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := by positivity
    dsimp [F, s] at hN' ⊢
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hF_mono (by linarith)))] at hN'
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun u (hu : u ≤ u₀) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hF_mono hu))]
    rw [Real.dist_eq] at hdist
    linarith [hF_mono (by linarith [(abs_lt.mp hdist).1] : u₀ - 1 / (N + 1 : ℝ) ≤ u)]
  have huniv := hleft.union hright
  rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at huniv

private lemma kpzVarianceAux_eq_intervalIntegral_of_nonneg [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    kpzVarianceAux P Z W σ t x =
      ∫ u in (0 : ℝ)..x, (annealedMeasure P Z W σ 0 t (Set.Iic u)).toReal := by
  let μ : Measure ℝ := annealedMeasure P Z W σ 0 t
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  have hcont_g : Continuous (fun y : ℝ ↦ max 0 (min x (x + y))) :=
    continuous_const.max (continuous_const.min (continuous_const.add continuous_id))
  have hrefl : kpzVarianceAux P Z W σ t x = ∫ y : ℝ, max 0 (min x (x - y)) ∂μ := by
    rw [kpzVarianceAux_of_nonneg P Z W σ t hx, annealedExpectation_def]
    conv_lhs => rw [← annealedMeasure_map_neg hZ ht,
      integral_map measurable_neg.aemeasurable hcont_g.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sub_eq_add_neg])
  have hpt : ∀ y : ℝ, max 0 (min x (x - y)) =
      ∫ u in Set.Ioc (0 : ℝ) x, (Set.Iic u).indicator (1 : ℝ → ℝ) y := fun y ↦ by
    have hind : (fun u : ℝ ↦ (Set.Iic u).indicator (1 : ℝ → ℝ) y) =
        (Set.Ici y).indicator (1 : ℝ → ℝ) := by
      ext u; by_cases hyu : y ≤ u <;> simp [hyu]
    rw [hind, integral_indicator measurableSet_Ici]; simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply measurableSet_Ici, Set.inter_comm]
    have hvol_eq : volume (Set.Ioc (0 : ℝ) x ∩ Set.Ici y) = volume (Set.Ioc (max 0 y) x) := by
      have hset : Set.Ioc (0 : ℝ) x ∩ Set.Ioi y = Set.Ioc (max 0 y) x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]; tauto
      rw [← hset, ← Set.Ioi_union_left, Set.inter_union_distrib_left]
      have hnull : volume (Set.Ioc (0 : ℝ) x ∩ {y}) = 0 :=
        measure_mono_null Set.inter_subset_right (measure_singleton (μ := volume) y)
      exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hvol_eq, Real.volume_Ioc, ENNReal.toReal_ofReal']
    rcases le_total y 0 with hy0 | hy0
    · rw [max_eq_left hy0, sub_zero, max_eq_left hx, min_eq_left (by linarith), max_eq_right hx]
    · rcases le_total y x with hyx | hyx
      · rw [max_eq_right hy0, max_eq_left (sub_nonneg.mpr hyx),
          min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr hyx)]
      · rw [max_eq_right hy0, max_eq_right (sub_nonpos.mpr hyx),
          min_eq_right (by linarith), max_eq_left (sub_nonpos.mpr hyx)]
  have : Fact (volume (Set.Ioc (0 : ℝ) x) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hint_prod : Integrable (Function.uncurry fun y u : ℝ ↦
      (Set.Iic u).indicator (1 : ℝ → ℝ) y) (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) x))) := by
    have hm : Measurable (Function.uncurry fun y u : ℝ ↦
        (Set.Iic u).indicator (1 : ℝ → ℝ) y) := by
      rw [show (Function.uncurry fun y u : ℝ ↦ (Set.Iic u).indicator (1 : ℝ → ℝ) y) =
          ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator 1) from by ext ⟨y, u⟩; simp [Set.indicator]]
      exact measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp [Function.uncurry]; by_cases hp : p.1 ∈ Set.Iic p.2 <;> simp [hp]
  rw [hrefl, intervalIntegral.integral_of_le hx]; simp_rw [hpt]
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  rw [integral_indicator measurableSet_Iic]; simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]

private lemma kpzVarianceAux_eq_intervalIntegral_of_nonpos [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≤ 0) :
    kpzVarianceAux P Z W σ t x =
      ∫ u in (0 : ℝ)..(-x), (annealedMeasure P Z W σ 0 t (Set.Iic u)).toReal := by
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  have hx_neg : 0 ≤ -x := neg_nonneg.mpr hx
  have hcont_g : Continuous (fun y : ℝ ↦ max 0 (min (-x) (-x + y))) :=
    continuous_const.max (continuous_const.min (continuous_const.add continuous_id))
  have hpt : (fun y : ℝ ↦ -min 0 (max x (x + y))) =
      fun y : ℝ ↦ max 0 (min (-x) (-x - y)) := by
    ext y; rcases le_total (x + y) 0 with hxy | hxy
    · rcases le_total x (x + y) with h1 | h1
      · rw [max_eq_right h1, min_eq_right hxy, min_eq_right (by linarith),
          max_eq_right (by linarith)]; ring
      · rw [max_eq_left h1, min_eq_right hx, min_eq_left (by linarith), max_eq_right hx_neg]
    · rw [max_eq_right (hx.trans hxy), min_eq_left hxy, neg_zero,
        min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [kpzVarianceAux_of_nonpos P Z W σ t hx, hpt,
    ← kpzVarianceAux_eq_intervalIntegral_of_nonneg hZ ht hx_neg,
    kpzVarianceAux_of_nonneg P Z W σ t hx_neg, annealedExpectation_def, annealedExpectation_def]
  conv_rhs => rw [← annealedMeasure_map_neg hZ ht,
    integral_map measurable_neg.aemeasurable hcont_g.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sub_eq_add_neg])

/-- Right-sided derivative of `kpzVarianceAux P Z W σ t` on `[0, ∞)` (lines `334–344`). -/
theorem hasDerivWithinAt_kpzVarianceAux_of_nonneg [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (kpzVarianceAux P Z W σ t)
      ((annealedMeasure P Z W σ 0 t (Set.Iic x)).toReal) (Set.Ici 0) x := by
  have hF := continuous_annealedMeasure_Iic hZ ht
  exact ((intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 x)
    (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).hasDerivWithinAt).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun _ hs ↦
      kpzVarianceAux_eq_intervalIntegral_of_nonneg hZ ht hs)
    (kpzVarianceAux_eq_intervalIntegral_of_nonneg hZ ht hx)

/-- Left-sided derivative of `kpzVarianceAux P Z W σ t` on `(-∞, 0]` (lines `339–348`). -/
theorem hasDerivWithinAt_kpzVarianceAux_of_nonpos [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≤ 0) :
    HasDerivWithinAt (kpzVarianceAux P Z W σ t)
      ((annealedMeasure P Z W σ 0 t (Set.Iic x)).toReal - 1) (Set.Iic 0) x := by
  let μ : Measure ℝ := annealedMeasure P Z W σ 0 t
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  have hF := continuous_annealedMeasure_Iic hZ ht
  have hftc : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(-s), (μ (Set.Iic u)).toReal)
      (-(μ (Set.Iic (-x))).toReal) x :=
    ((intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 (-x))
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).comp x
      (hasDerivAt_neg x)).congr_deriv (by ring)
  have hsym : -(μ (Set.Iic (-x))).toReal = (μ (Set.Iic x)).toReal - 1 := by
    have h1 : μ (Set.Iic (-x)) = μ (Set.Ioi x) := by
      simpa using (annealedMeasure_Ioi_neg_eq_Iic hZ ht (-x)).symm
    have htot : (μ (Set.Iic x)).toReal + (μ (Set.Ioi x)).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        ← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, measure_univ, ENNReal.toReal_one]
    rw [h1]; linarith
  rw [← hsym]
  exact hftc.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun _ hs ↦
      kpzVarianceAux_eq_intervalIntegral_of_nonpos hZ ht hs)
    (kpzVarianceAux_eq_intervalIntegral_of_nonpos hZ ht hx)

/-- Two-sided derivative of `kpzVarianceAux P Z W σ t` for `0 < x`. -/
theorem hasDerivAt_kpzVarianceAux_of_pos [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kpzVarianceAux P Z W σ t)
      ((annealedMeasure P Z W σ 0 t (Set.Iic x)).toReal) x :=
  (hasDerivWithinAt_kpzVarianceAux_of_nonneg hZ ht hx.le).hasDerivAt (Ici_mem_nhds hx)

/-- Two-sided derivative of `kpzVarianceAux P Z W σ t` for `x < 0`. -/
theorem hasDerivAt_kpzVarianceAux_of_neg [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x < 0) :
    HasDerivAt (kpzVarianceAux P Z W σ t)
      ((annealedMeasure P Z W σ 0 t (Set.Iic x)).toReal - 1) x :=
  (hasDerivWithinAt_kpzVarianceAux_of_nonpos hZ ht hx.le).hasDerivAt (Iic_mem_nhds hx)

/-- Unified two-sided derivative of `kpzVarianceAux P Z W σ t` for `x ≠ 0`. -/
theorem hasDerivAt_kpzVarianceAux_of_ne_zero [IsProbabilityMeasure P]
    (hZ : IsSheGreenKernel I P τ Z W σ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (kpzVarianceAux P Z W σ t)
      (if 0 < x then (annealedMeasure P Z W σ 0 t (Set.Iic x)).toReal
       else (annealedMeasure P Z W σ 0 t (Set.Iic x)).toReal - 1) x := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · simp only [not_lt.mpr hx_neg.le, ↓reduceIte]
    exact hasDerivAt_kpzVarianceAux_of_neg hZ ht hx_neg
  · simp only [hx_pos, ↓reduceIte]
    exact hasDerivAt_kpzVarianceAux_of_pos hZ ht hx_pos

/-- **Theorem 1(1)** (`\label{Main}`, line `228`): for $t > 0$ and all $y \in \mathbb{R}$,
`kpzScaling P Z W σ t` has derivative $\sigma^2 (2 \mathbb{P}_{0,t}[Y \le y] - 1)$ at $y$. -/
theorem hasDerivAt_kpzScaling
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (kpzScaling P Z W σ t)
      (σ ^ 2 * (2 * (annealedMeasure P Z W σ 0 t (Set.Iic y)).toReal - 1)) y := by
  have := hτ.isonormal.isProbabilityMeasure
  rw [funext (variance_kpzHeight_eq hτ hZ ht)]
  rcases lt_trichotomy 0 y with hy | rfl | hy
  · have habs : HasDerivAt (abs : ℝ → ℝ) 1 y :=
      (hasDerivAt_id y).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hy) fun _ hs ↦ abs_of_pos hs)
    exact (((hasDerivAt_const y (kpzScaling P Z W σ t 0)).sub (habs.const_mul (σ ^ 2))).add
      ((hasDerivAt_kpzVarianceAux_of_pos hZ ht hy).const_mul (2 * σ ^ 2))).congr_deriv (by ring)
  · have habs_pos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ hs ↦ abs_of_nonneg hs) abs_zero
    have habs_neg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic 0) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ hs ↦ abs_of_nonpos hs) (by simp)
    have hd_pos : HasDerivWithinAt
        (fun x : ℝ ↦ kpzScaling P Z W σ t 0 - σ ^ 2 * |x| +
          2 * σ ^ 2 * kpzVarianceAux P Z W σ t x)
        (σ ^ 2 * (2 * (annealedMeasure P Z W σ 0 t (Set.Iic 0)).toReal - 1)) (Set.Ici 0) 0 :=
      (((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (kpzScaling P Z W σ t 0)).sub
        (habs_pos.const_mul (σ ^ 2))).add
        ((hasDerivWithinAt_kpzVarianceAux_of_nonneg hZ ht le_rfl).const_mul
          (2 * σ ^ 2))).congr_deriv (by ring)
    have hd_neg : HasDerivWithinAt
        (fun x : ℝ ↦ kpzScaling P Z W σ t 0 - σ ^ 2 * |x| +
          2 * σ ^ 2 * kpzVarianceAux P Z W σ t x)
        (σ ^ 2 * (2 * (annealedMeasure P Z W σ 0 t (Set.Iic 0)).toReal - 1)) (Set.Iic 0) 0 :=
      (((hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (kpzScaling P Z W σ t 0)).sub
        (habs_neg.const_mul (σ ^ 2))).add
        ((hasDerivWithinAt_kpzVarianceAux_of_nonpos hZ ht le_rfl).const_mul
          (2 * σ ^ 2))).congr_deriv (by ring)
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hd_neg.union hd_pos
  · have habs : HasDerivAt (abs : ℝ → ℝ) (-1) y :=
      (hasDerivAt_neg y).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hy) fun _ hs ↦ abs_of_neg hs)
    exact (((hasDerivAt_const y (kpzScaling P Z W σ t 0)).sub (habs.const_mul (σ ^ 2))).add
      ((hasDerivAt_kpzVarianceAux_of_neg hZ ht hy).const_mul (2 * σ ^ 2))).congr_deriv (by ring)

/-- **Theorem 1(1)** (`\label{Main}`, line `228`): derivative value
$g'_t(y) = \sigma^2 (2 \mathbb{P}_{0,t}[Y \le y] - 1)$. -/
theorem deriv_kpzScaling
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    deriv (kpzScaling P Z W σ t) y =
      σ ^ 2 * (2 * (annealedMeasure P Z W σ 0 t (Set.Iic y)).toReal - 1) :=
  (hasDerivAt_kpzScaling hτ hZ ht y).deriv

/-- Second-derivative formula (line `207`): at every continuity point $y$ of the annealed
polymer endpoint density $\mathbf{E}[p_{0,t}(y)]$, $g'_t$ has derivative
$2\sigma^2 \mathbf{E}[p_{0,t}(y)]$ at $y$. -/
theorem hasDerivAt_deriv_kpzScaling
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) {y : ℝ}
    (hcont : ContinuousAt (annealedDensity P Z W σ 0 t) y) :
    HasDerivAt (deriv (kpzScaling P Z W σ t))
      (2 * σ ^ 2 * annealedDensity P Z W σ 0 t y) y := by
  have := hτ.isonormal.isProbabilityMeasure
  let μ : Measure ℝ := annealedMeasure P Z W σ 0 t
  have := isProbabilityMeasure_annealedMeasure hZ ht 0
  let p : ℝ → ℝ := annealedDensity P Z W σ 0 t
  have hp_int : Integrable p volume := integrable_annealedDensity hZ ht 0
  have hp_nn : ∀ z : ℝ, 0 ≤ p z := annealedDensity_nonneg hZ ht 0
  have hcdf_eq : ∀ᶠ u : ℝ in 𝓝 y,
      (μ (Set.Iic u)).toReal = (μ (Set.Iic (y - 1))).toReal + ∫ z in (y - 1)..u, p z := by
    filter_upwards [Ioi_mem_nhds (sub_one_lt y)] with u (hu : y - 1 < u)
    have hsplit : Set.Iic u = Set.Iic (y - 1) ∪ Set.Ioc (y - 1) u :=
      (Set.Iic_union_Ioc_eq_Iic hu.le).symm
    rw [hsplit, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      intervalIntegral.integral_of_le hu.le, show μ = annealedMeasure P Z W σ 0 t from rfl,
      annealedMeasure_def, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (Eventually.of_forall hp_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun z _ ↦ hp_nn z)]
  have hcdf_deriv : HasDerivAt
      (fun u : ℝ ↦ (μ (Set.Iic u)).toReal) (p y) y :=
    ((intervalIntegral.integral_hasDerivAt_right hp_int.intervalIntegrable
      hp_int.1.stronglyMeasurableAtFilter hcont).const_add
      (μ (Set.Iic (y - 1))).toReal).congr_of_eventuallyEq hcdf_eq
  rw [funext (deriv_kpzScaling hτ hZ ht)]
  exact (((hcdf_deriv.const_mul 2).sub_const 1).const_mul (σ ^ 2)).congr_deriv (by dsimp [p]; ring)

/-- Annealed polymer endpoint density identity
$\mathbf{E}[p_{0,t}(y)] = g''_t(y) / (2\sigma^2)$ (line `207`). -/
theorem annealedDensity_eq_deriv_deriv_kpzScaling_div
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) {y : ℝ}
    (hcont : ContinuousAt (annealedDensity P Z W σ 0 t) y) :
    annealedDensity P Z W σ 0 t y =
      deriv (deriv (kpzScaling P Z W σ t)) y / (2 * σ ^ 2) := by
  have hσ : σ ≠ 0 := hZ.sigma_pos.ne'
  rw [(hasDerivAt_deriv_kpzScaling hτ hZ ht hcont).deriv]; field_simp [hσ]

end VarianceDerivative

/-! ### 2. Theorem 1(2) and Cross-Correlation Fubini Symmetry -/

section TwoPointCovariance

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

private lemma aemeasurable_uncurry_quenchedExpectation_inner
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (Function.uncurry fun z ω ↦
      quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω)
      (volume.prod P) := by
  let g : ℕ → ℝ → Ω → ℝ := fun n z ω ↦
    ((n + 1 : ℝ) / σ) * (kpzHeight Z W σ t z (τ ((1 / (n + 1 : ℝ)) • h) ω) -
      kpzHeight Z W σ t z ω)
  have hlim : Tendsto (fun n (p : ℝ × Ω) ↦ g n p.1 p.2) atTop
      (𝓝 (Function.uncurry fun z ω ↦
        quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω)) := by
    rw [tendsto_pi_nhds]; rintro ⟨z, ω⟩; dsimp [g, Function.uncurry]
    have hd := hasDerivAt_kpzHeight_shift hZ ht z ω h 0
    rw [zero_smul, quenchedExpectation_shift_zero hZ ht] at hd
    have hmul := (tendsto_const_nhds (x := (1 / σ))).mul ((hd.tendsto_slope_zero).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ (div_pos zero_lt_one (Nat.cast_add_one_pos n)).ne')))
    rw [one_div, inv_mul_cancel_left₀ hZ.sigma_pos.ne'] at hmul
    refine hmul.congr fun n ↦ ?_
    simp only [Function.comp_apply, zero_smul, zero_add, smul_eq_mul, kpzHeight_shift_zero hZ ht]
    field_simp
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
    (Eventually.of_forall fun p ↦ tendsto_pi_nhds.mp hlim p)
  exact aemeasurable_uncurry_of_tendsto_nhdsLT
    (fun z ↦ ((aestronglyMeasurable_shift_comp hτ
      (hZ.memLp_log_partition ht z).aestronglyMeasurable _).sub
      (hZ.memLp_log_partition ht z).aestronglyMeasurable).const_mul _)
    (fun z ω ↦ (((hZ.height_continuous ht _).tendsto z).sub
      ((hZ.height_continuous ht _).tendsto z) |>.const_mul _).mono_left nhdsWithin_le_nhds)

private lemma exists_hasDerivAt_kpzSlope_shift
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₂ : ℝ → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    ∃ (G' : ℝ → Ω → ℝ) (B : Ω → ℝ),
      AEStronglyMeasurable (G' 0) P ∧ Integrable B P ∧
      (∀ (ω : Ω) (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) 1 → ‖G' ε ω‖ ≤ B ω) ∧
      (∀ (ω : Ω) (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) 1 →
        HasDerivAt (fun r : ℝ ↦ kpzSlope Z W σ t φ₂ (τ (r • h) ω)) (G' ε ω) ε) ∧
      (∀ ω : Ω, G' 0 ω = inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) h) := by
  have := hτ.isonormal.isProbabilityMeasure
  rcases exists_support_bounds_contDiff_one hφ₂ hc₂ with
    ⟨R, M_φ, hR_pos, hM_φ_nonneg, _, _, hd_out, hM_φ_bound⟩
  rcases hZ.memLp_sup_quenched_exp_on_Icc ht (-R) R (|σ| * ‖h‖ + 1) with ⟨B₁, hB₁_mem, hB₁⟩
  rcases hZ.memLp_sup_quenched_exp_on_Icc ht (-R) R (|σ| * ‖h‖) with ⟨B₂, hB₂_mem, hB₂⟩
  let B₁' : Ω → ℝ := fun ω ↦ max (B₁ ω) 0
  let B₂' : Ω → ℝ := fun ω ↦ max (B₂ ω) 1
  have hB₁'_mem : MemLp B₁' 2 P :=
    hB₁_mem.norm.mono' (hB₁_mem.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hB₂'_mem : MemLp B₂' 2 P :=
    (hB₂_mem.norm.add (memLp_const (1 : ℝ))).mono'
      (hB₂_mem.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _)), Pi.add_apply,
          Real.norm_eq_abs]
        exact max_le (by linarith [le_abs_self (B₂ ω)]) (by linarith [abs_nonneg (B₂ ω)]))
  let G' : ℝ → Ω → ℝ := fun ε ω ↦ -σ * ∫ z : ℝ, deriv φ₂ z *
    quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω)
  let B : Ω → ℝ := fun ω ↦
    |σ| * (M_φ * (‖h‖ * (1 + Real.exp (2 * |σ| * ‖h‖) * B₁' ω * B₂' ω)) * (2 * R))
  have hq_bound : ∀ (ω : Ω) {ε : ℝ} (hε : |ε| < 1) {z : ℝ} (hz : z ∈ Set.Icc (-R) R),
      |quenchedExpectation Z W σ z t
        (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω)| ≤
        ‖h‖ * (1 + Real.exp (2 * |σ| * ‖h‖) * B₁' ω * B₂' ω) := by
    intro ω ε hε z hz
    have hq := quenchedExpectation_abs_shift_le hZ ht ω h hε
      (lt_of_lt_of_le zero_lt_one (le_max_right (B₂ ω) 1))
      ((hB₁ z hz ω).trans (le_max_left (B₁ ω) 0)) ((hB₂ z hz ω).trans (le_max_left (B₂ ω) 1))
    have hdom : Integrable (fun y : ℝ ↦
        ‖h‖ * (quenchedDensity Z W σ z t y (τ (ε • h) ω) +
          |y| * quenchedDensity Z W σ z t y (τ (ε • h) ω))) volume :=
      (((integrable_exp_mul_quenchedDensity hZ ht z 0 (τ (ε • h) ω)).congr
          (Eventually.of_forall fun _ ↦ by simp)).add
        (integrable_abs_mul_quenchedDensity hZ ht z (τ (ε • h) ω))).const_mul ‖h‖
    have hbound_y : ∀ y : ℝ,
        |inner ℝ (signedIndicatorLp y) h * quenchedDensity Z W σ z t y (τ (ε • h) ω)| ≤
          ‖h‖ * (quenchedDensity Z W σ z t y (τ (ε • h) ω) +
            |y| * quenchedDensity Z W σ z t y (τ (ε • h) ω)) := fun y ↦ by
      rw [abs_mul, abs_of_nonneg (quenchedDensity_nonneg hZ ht z y _)]
      calc |inner ℝ (signedIndicatorLp y) h| * quenchedDensity Z W σ z t y (τ (ε • h) ω)
          ≤ ((1 + |y|) * ‖h‖) * quenchedDensity Z W σ z t y (τ (ε • h) ω) :=
            mul_le_mul_of_nonneg_right (abs_inner_signedIndicatorLp_le y h)
              (quenchedDensity_nonneg hZ ht z y _)
        _ = ‖h‖ * (quenchedDensity Z W σ z t y (τ (ε • h) ω) +
              |y| * quenchedDensity Z W σ z t y (τ (ε • h) ω)) := by ring
    have hq_abs : |quenchedExpectation Z W σ z t
        (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω)| ≤
        ‖h‖ * (1 + quenchedExpectation Z W σ z t (fun y ↦ |y|) (τ (ε • h) ω)) := by
      rw [quenchedExpectation_def, quenchedExpectation_def,
        ← integral_quenchedDensity_eq_one hZ ht z (τ (ε • h) ω),
        ← integral_add ((integrable_exp_mul_quenchedDensity hZ ht z 0 (τ (ε • h) ω)).congr
            (Eventually.of_forall fun _ ↦ by simp))
          (integrable_abs_mul_quenchedDensity hZ ht z (τ (ε • h) ω)), ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono
        (hdom.mono' (((continuous_inner_signedIndicatorLp h).measurable.mul
          (measurable_quenchedDensity hZ ht z (τ (ε • h) ω))).aestronglyMeasurable.norm)
          (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hbound_y y))
        hdom hbound_y)
    exact hq_abs.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  refine ⟨G', B, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : G' 0 = fun ω ↦ -σ * ∫ z : ℝ, deriv φ₂ z *
        quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω :=
      funext fun ω ↦ by
        dsimp [G']; rw [zero_smul]
        exact congrArg (-σ * ·) (integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [quenchedExpectation_shift_zero hZ ht]))
    rw [heq]
    have hprod_meas : AEStronglyMeasurable (Function.uncurry fun z ω ↦
        deriv φ₂ z * quenchedExpectation Z W σ z t
          (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω) (volume.prod P) :=
      ((hφ₂.continuous_deriv le_rfl).measurable.comp measurable_fst).aestronglyMeasurable.mul
        (aemeasurable_uncurry_quenchedExpectation_inner hτ hZ ht h)
    exact ((Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
      MeasurableEquiv.prodComm.measurableEmbedding).mpr
      hprod_meas).integral_prod_right'.const_mul (-σ)
  · exact (((((integrable_const (1 : ℝ)).add
      ((hB₁'_mem.integrable_mul hB₂'_mem).const_mul (Real.exp (2 * |σ| * ‖h‖)))).const_mul
      ‖h‖).const_mul M_φ).const_mul (2 * R) |>.const_mul |σ|).congr
      (Eventually.of_forall fun ω ↦ by dsimp [B]; ring)
  · intro ω ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    rw [Real.norm_eq_abs]; dsimp [G', B]; rw [abs_mul, abs_neg]
    have hslice : AEStronglyMeasurable (fun z : ℝ ↦ deriv φ₂ z *
        quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (ε • h) ω))
        volume :=
      ((hφ₂.continuous_deriv le_rfl).measurable.mul
        (measurable_quenchedExpectation_inner_right hZ ht h (τ (ε • h) ω))).aestronglyMeasurable
    refine mul_le_mul_of_nonneg_left (abs_integral_le_of_Icc_bound hR_pos.le hslice
      (fun z hz ↦ by simp [hd_out z hz]) (fun z hz ↦ ?_)) (abs_nonneg σ)
    rw [abs_mul]; exact mul_le_mul (hM_φ_bound z) (hq_bound ω hε hz) (abs_nonneg _) hM_φ_nonneg
  · intro ω ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.mem_nhds_iff.mp (Metric.ball_mem_nhds ε (sub_pos.mpr hε))
    let F' : ℝ → ℝ → ℝ := fun r z ↦ deriv φ₂ z *
      (σ * quenchedExpectation Z W σ z t (fun y ↦ inner ℝ (signedIndicatorLp y) h) (τ (r • h) ω))
    have hF'_meas : AEStronglyMeasurable (F' ε) volume :=
      ((hφ₂.continuous_deriv le_rfl).measurable.mul (measurable_const.mul
        (measurable_quenchedExpectation_inner_right hZ ht h (τ (ε • h) ω)))).aestronglyMeasurable
    set K : ℝ := M_φ * (|σ| * (‖h‖ * (1 + Real.exp (2 * |σ| * ‖h‖) * B₁' ω * B₂' ω)))
    have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
      (Metric.ball_mem_nhds ε hδ_pos)
      (Eventually.of_forall fun r ↦ ((hφ₂.continuous_deriv le_rfl).mul
        (hZ.height_continuous ht _)).aestronglyMeasurable)
      (((hφ₂.continuous_deriv le_rfl).mul (hZ.height_continuous ht
        _)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun z hz ↦ by
          simp [hd_out z hz]))
      hF'_meas
      (Eventually.of_forall fun z r hr ↦ by
        have hr_dist : |r - ε| < 1 - |ε| := by simpa [Real.dist_eq] using hδ_sub hr
        have hr_ball : |r| < 1 := by linarith [abs_sub_abs_le_abs_sub r ε]
        by_cases hz : z ∈ Set.Icc (-R) R
        · simp only [hz, Set.indicator_of_mem, Real.norm_eq_abs]
          dsimp [F', K]; rw [abs_mul, abs_mul]
          exact mul_le_mul (hM_φ_bound z)
            (mul_le_mul_of_nonneg_left (hq_bound ω hr_ball hz) (abs_nonneg σ))
            (by positivity) hM_φ_nonneg
        · simp [hz, F', hd_out z hz])
      ((integrableOn_const (μ := volume) (C := K)
        (hs := (measure_Icc_lt_top (μ := volume)).ne)).integrable_indicator
        (s := Set.Icc (-R) R) measurableSet_Icc)
      (Eventually.of_forall fun z r _ ↦
        (hasDerivAt_kpzHeight_shift hZ ht z ω h r).const_mul (deriv φ₂ z))).2
    refine hint_deriv.neg.congr_deriv ?_
    dsimp [G', F']; rw [← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  · intro ω
    dsimp [G']
    rw [zero_smul, inner_malliavinDeriv_kpzSlope_eq hZ ht hφ₂ hc₂ (ae_eq_refl (⇑h)) ω]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [quenchedExpectation_shift_zero hZ ht]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [inner_signedIndicatorLp_eq, primitiveZero_def]
    exact congrArg (· * quenchedDensity Z W σ z t y ω)
      (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

/-- **Theorem 1(2)** (`\label{Main}`, line `229`): for $t > 0$ and
$\phi_1, \phi_2 \in C_c^1(\mathbb{R})$,
$\mathbf{E}[X_t(\phi_2) X_0(\phi_1)] = \sigma^2 \mathbb{E}_{0,t}[(\phi_2 \star \phi_1)(Y)]$. -/
theorem integral_kpzSlope_mul_kpzSlope_zero
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂) :
    (∫ ω, kpzSlope Z W σ t φ₂ ω * kpzSlope Z W σ 0 φ₁ ω ∂P) =
      σ ^ 2 * annealedExpectation P Z W σ 0 t (crossCorrelation φ₂ φ₁) := by
  have := hτ.isonormal.isProbabilityMeasure
  obtain ⟨φ₁_lp, hφ₁_lp⟩ : ∃ φ₁_lp : Lp ℝ 2 (volume : Measure ℝ), ⇑φ₁_lp =ᵐ[volume] φ₁ :=
    ⟨((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).toLp φ₁,
      ((hφ₁.continuous.memLp_of_hasCompactSupport hc₁) : MemLp φ₁ 2 volume).coeFn_toLp⟩
  obtain ⟨G', B, hG'_meas, hB_int, h_bound, h_diff, h_eq⟩ :=
    exists_hasDerivAt_kpzSlope_shift hτ hZ ht hφ₂ hc₂ φ₁_lp
  have hmul_ae : (fun ω ↦ kpzSlope Z W σ t φ₂ ω * kpzSlope Z W σ 0 φ₁ ω) =ᵐ[P]
      fun ω ↦ σ * (kpzSlope Z W σ t φ₂ ω * I φ₁_lp ω) := by
    filter_upwards [kpzSlope_zero_ae_eq_isonormal hτ hZ hφ₁ hc₁ hφ₁_lp] with ω hω
    rw [hω]; ring
  rw [integral_congr_ae hmul_ae, integral_const_mul,
    integral_mul_isonormal_eq_integral_inner_malliavinDeriv hτ
      (memLp_kpzSlope hZ ht hφ₂ hc₂).aestronglyMeasurable
      (memLp_kpzSlope hZ ht hφ₂ hc₂) φ₁_lp
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hG'_meas
      (Eventually.of_forall h_bound) hB_int
      (Eventually.of_forall h_diff) (Eventually.of_forall fun ω ↦ (h_eq ω).symm),
    integral_inner_malliavinDeriv_kpzSlope_eq hτ hZ ht hφ₁ hc₁ hφ₂ hc₂ hφ₁_lp,
    ← mul_assoc, ← sq]

/-- Cross-correlation symmetry Fubini identity (lines `222–223`): for compactly supported
continuous $\phi_1, \phi_2 : \mathbb{R} \to \mathbb{R}$ and continuous symmetric
$f : \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} (\phi_2 \star \phi_1)(u) f(u)\,\mathrm{d}u =
\int_{\mathbb{R}^2} \phi_2(x) \phi_1(y) f(x - y)\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem integral_mul_crossCorrelation_eq
    {φ₁ φ₂ f : ℝ → ℝ}
    (hφ₁ : Continuous φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : Continuous φ₂) (hc₂ : HasCompactSupport φ₂)
    (hf : Continuous f) (hf_symm : ∀ u : ℝ, f (-u) = f u) :
    (∫ u : ℝ, crossCorrelation φ₂ φ₁ u * f u) =
      ∫ p : ℝ × ℝ, φ₂ p.1 * φ₁ p.2 * f (p.1 - p.2) := by
  rcases hc₁.isCompact.isBounded.subset_ball 0 with ⟨r₁, hr₁⟩
  rcases hc₂.isCompact.isBounded.subset_ball 0 with ⟨r₂, hr₂⟩
  set R₁ : ℝ := max r₁ 1
  set R₂ : ℝ := max r₂ 1
  have hφ₁_out : ∀ y ∉ Set.Icc (-R₁) R₁, φ₁ y = 0 := fun y hy ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hts ↦ hy ?_
    have hdist := hr₁ hts
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hdist
    exact ⟨by linarith [le_max_left r₁ 1], by linarith [le_max_left r₁ 1]⟩
  have hφ₂_out : ∀ z ∉ Set.Icc (-R₂) R₂, φ₂ z = 0 := fun z hz ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hts ↦ hz ?_
    have hdist := hr₂ hts
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hdist
    exact ⟨by linarith [le_max_left r₂ 1], by linarith [le_max_left r₂ 1]⟩
  have hint_zy : Integrable (fun p : ℝ × ℝ ↦ φ₂ p.1 * φ₁ p.2 * f (p.1 - p.2))
      (volume.prod volume) := by
    refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        φ₂ p.1 * φ₁ p.2 * f (p.1 - p.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro
        ((isCompact_Icc (a := -R₂) (b := R₂)).prod (isCompact_Icc (a := -R₁) (b := R₁)))
        fun p hp ↦ ?_)
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with h1 | h2
    · simp [hφ₂_out p.1 h1]
    · simp [hφ₁_out p.2 h2]
  have hint_uz : Integrable (Function.uncurry fun u z : ℝ ↦ φ₂ z * φ₁ (z + u) * f u)
      (volume.prod volume) := by
    have hcont_uz : Continuous (Function.uncurry fun u z : ℝ ↦ φ₂ z * φ₁ (z + u) * f u) :=
      Continuous.mul
        (Continuous.mul (hφ₂.comp continuous_snd) (hφ₁.comp (continuous_snd.add continuous_fst)))
        (hf.comp continuous_fst)
    refine hcont_uz.integrable_of_hasCompactSupport
      (HasCompactSupport.intro
        ((isCompact_Icc (a := -(R₁ + R₂)) (b := R₁ + R₂)).prod
          (isCompact_Icc (a := -R₂) (b := R₂)))
        fun p hp ↦ ?_)
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with hu | hz
    · by_cases hz' : p.2 ∈ Set.Icc (-R₂) R₂
      · have hzu : p.2 + p.1 ∉ Set.Icc (-R₁) R₁ := fun hm ↦ hu ⟨by linarith [hz'.2, hm.1],
          by linarith [hz'.1, hm.2]⟩
        simp [Function.uncurry, hφ₁_out (p.2 + p.1) hzu]
      · simp [Function.uncurry, hφ₂_out p.2 hz']
    · simp [Function.uncurry, hφ₂_out p.2 hz]
  have hpush : (fun u : ℝ ↦ crossCorrelation φ₂ φ₁ u * f u) =
      fun u ↦ ∫ z : ℝ, φ₂ z * φ₁ (z + u) * f u := funext fun u ↦ by
    rw [crossCorrelation_def, ← integral_mul_const]
  have hrhs : (∫ p : ℝ × ℝ, φ₂ p.1 * φ₁ p.2 * f (p.1 - p.2)) =
      ∫ z : ℝ, ∫ y : ℝ, φ₂ z * φ₁ y * f (z - y) :=
    integral_prod (fun p : ℝ × ℝ ↦ φ₂ p.1 * φ₁ p.2 * f (p.1 - p.2)) hint_zy
  rw [hpush, integral_integral_swap hint_uz, hrhs]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun u : ℝ ↦ φ₂ z * φ₁ (z + u) * f u) (-z)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [← sub_eq_add_neg, add_sub_cancel]
  rw [← hf_symm (y - z), neg_sub]

end TwoPointCovariance

/-! ### 3. Stein–Malliavin Integration by Parts and Theorem 1(3) -/

section WassersteinBound

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

private lemma deriv_fst_eq_fderiv {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    (a b : ℝ) : deriv (fun u : ℝ ↦ f u b) a = fderiv ℝ (Function.uncurry f) (a, b) (1, 0) := by
  have h := ((hf (a, b)).hasFDerivAt.comp a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).hasDerivAt.deriv
  simpa [Function.comp_def] using h

private lemma deriv_snd_eq_fderiv {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    (a b : ℝ) : deriv (fun y : ℝ ↦ f a y) b = fderiv ℝ (Function.uncurry f) (a, b) (0, 1) := by
  have h := ((hf (a, b)).hasFDerivAt.comp b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).hasDerivAt.deriv
  simpa [Function.comp_def] using h

private lemma hasDerivAt_uncurry_comp {f : ℝ → ℝ → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    {u v : ℝ → ℝ} {u' v' r₀ : ℝ} (hu : HasDerivAt u u' r₀) (hv : HasDerivAt v v' r₀) :
    HasDerivAt (fun r ↦ f (u r) (v r))
      (deriv (fun x ↦ f x (v r₀)) (u r₀) * u' + deriv (fun y ↦ f (u r₀) y) (v r₀) * v') r₀ := by
  have hpair : (u', v') = u' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine (((hf (u r₀, v r₀)).hasFDerivAt.comp r₀ (hu.prodMk hv)).hasDerivAt).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← deriv_fst_eq_fderiv hf, ← deriv_snd_eq_fderiv hf]
  ring

/-- Stein–Malliavin integration by parts identity (line `372`): for $f \in C^1(\mathbb{R}^2)$ with
uniformly bounded value and first partial derivatives,
$\mathbf{E}[\mathcal{N} f(X_0(\phi_1), X_t(\phi_2))] =
-\sigma \mathbf{E}[\partial_{x_2} f(X_0(\phi_1), X_t(\phi_2))
\langle D X_t(\phi_2), \phi_1 \rangle]$. -/
theorem integral_steinTwoDimOp_slope_eq
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁)
    {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {C₀ C₁ C₂ : ℝ}
    (hf0 : ∀ x₁ x₂ : ℝ, |f x₁ x₂| ≤ C₀)
    (hf1 : ∀ x₁ x₂ : ℝ, |deriv (fun u : ℝ ↦ f u x₂) x₁| ≤ C₁)
    (hf2 : ∀ x₁ x₂ : ℝ, |deriv (fun y : ℝ ↦ f x₁ y) x₂| ≤ C₂) :
    (∫ ω, steinTwoDimOp (σ * ‖φ₁_lp‖) f
      (kpzSlope Z W σ 0 φ₁ ω) (kpzSlope Z W σ t φ₂ ω) ∂P) =
      -σ * ∫ ω, deriv (fun y ↦ f (kpzSlope Z W σ 0 φ₁ ω) y)
        (kpzSlope Z W σ t φ₂ ω) *
        inner ℝ (malliavinDeriv τ (kpzSlope Z W σ t φ₂) ω) φ₁_lp ∂P := by
  have := hτ.isonormal.isProbabilityMeasure
  let X₁ : Ω → ℝ := kpzSlope Z W σ 0 φ₁
  let Y₁ : Ω → ℝ := I φ₁_lp
  let X₂ : Ω → ℝ := kpzSlope Z W σ t φ₂
  have hf_diff := hf.differentiable one_ne_zero
  have hX₁_ae : X₁ =ᵐ[P] fun ω ↦ σ * Y₁ ω := kpzSlope_zero_ae_eq_isonormal hτ hZ hφ₁ hc₁ hφ₁_lp
  have hX₂_mem : MemLp X₂ 2 P := memLp_kpzSlope hZ ht hφ₂ hc₂
  obtain ⟨G₂', B₂, hG₂'_meas, hB₂_int, h_bound₂, h_diff₂, h_eq₂⟩ :=
    exists_hasDerivAt_kpzSlope_shift hτ hZ ht hφ₂ hc₂ φ₁_lp
  let Z_obs : Ω → ℝ := fun ω ↦ f (σ * Y₁ ω) (X₂ ω)
  have hXY_meas : AEStronglyMeasurable (fun ω ↦ (σ * Y₁ ω, X₂ ω)) P :=
    ((hτ.isonormal.measurable φ₁_lp).const_mul σ).aestronglyMeasurable.prodMk
      hX₂_mem.aestronglyMeasurable
  have hZ_mem : MemLp Z_obs 2 P :=
    MemLp.of_bound (hf.continuous.comp_aestronglyMeasurable hXY_meas) (max C₀ 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hf0 _ _).trans (le_max_left C₀ 0))
  have hp1_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun u ↦ f u p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun u ↦ f u p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry f) p (1, 0) from
      funext fun p ↦ deriv_fst_eq_fderiv hf_diff p.1 p.2]
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hp2_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f p.1 y) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f p.1 y) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1) from
      funext fun p ↦ deriv_snd_eq_fderiv hf_diff p.1 p.2]
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  let F' : ℝ → Ω → ℝ := fun ε ω ↦
    deriv (fun u ↦ f u (X₂ (τ (ε • φ₁_lp) ω))) (σ * Y₁ (τ (ε • φ₁_lp) ω)) * (σ * ‖φ₁_lp‖ ^ 2) +
    deriv (fun y ↦ f (σ * Y₁ (τ (ε • φ₁_lp) ω)) y) (X₂ (τ (ε • φ₁_lp) ω)) * G₂' ε ω
  have hY₁_shift : ∀ (k : Lp ℝ 2 (volume : Measure ℝ)) (r : ℝ) (ω : Ω),
      HasDerivAt (fun s : ℝ ↦ σ * Y₁ (τ (s • k) ω)) (σ * inner ℝ φ₁_lp k) r := fun k r ω ↦ by
    rw [show (fun s : ℝ ↦ σ * Y₁ (τ (s • k) ω)) =
        fun s ↦ σ * Y₁ ω + (σ * inner ℝ φ₁_lp k) * s from funext fun s ↦ by
          dsimp [Y₁]; rw [hτ.shift_isonormal (s • k) φ₁_lp ω, inner_smul_right]; ring]
    simpa using ((hasDerivAt_id r).const_mul (σ * inner ℝ φ₁_lp k)).const_add (σ * Y₁ ω)
  have h0_pt : ∀ (k : Lp ℝ 2 (volume : Measure ℝ)) (ω : Ω),
      σ * Y₁ (τ ((0 : ℝ) • k) ω) = σ * Y₁ ω ∧ X₂ (τ ((0 : ℝ) • k) ω) = X₂ ω := fun k ω ↦
    ⟨by dsimp [Y₁]; rw [zero_smul, hτ.shift_isonormal]; simp,
     by dsimp [X₂]; simp only [kpzSlope_def, zero_smul, kpzHeight_shift_zero hZ ht]⟩
  have hF'_meas : AEStronglyMeasurable (F' 0) P := by
    have heq : F' 0 = fun ω ↦
        deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) * (σ * ‖φ₁_lp‖ ^ 2) +
        deriv (fun y ↦ f (σ * Y₁ ω) y) (X₂ ω) * G₂' 0 ω := funext fun ω ↦ by
      dsimp [F']; rw [(h0_pt φ₁_lp ω).1, (h0_pt φ₁_lp ω).2]
    rw [heq]
    exact ((hp1_cont.comp_aestronglyMeasurable hXY_meas).mul_const _).add
      ((hp2_cont.comp_aestronglyMeasurable hXY_meas).mul hG₂'_meas)
  have h_diff_Z : ∀ (ω : Ω) (ε : ℝ), ε ∈ Metric.ball (0 : ℝ) 1 →
      HasDerivAt (fun r : ℝ ↦ Z_obs (τ (r • φ₁_lp) ω)) (F' ε ω) ε := fun ω ε hε ↦ by
    have hd1 := hY₁_shift φ₁_lp ε ω
    rw [real_inner_self_eq_norm_sq] at hd1
    exact hasDerivAt_uncurry_comp hf_diff hd1 (h_diff₂ ω ε hε)
  have h_eq_Z : ∀ ω : Ω, inner ℝ (malliavinDeriv τ Z_obs ω) φ₁_lp = F' 0 ω := fun ω ↦ by
    have hlin : ∃ L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ,
        ∀ k : Lp ℝ 2 (volume : Measure ℝ), L k = malliavinDirDeriv τ Z_obs k ω := by
      refine ⟨(deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) * σ) •
          InnerProductSpace.toDual ℝ _ φ₁_lp +
        (deriv (fun y ↦ f (σ * Y₁ ω) y) (X₂ ω)) •
          InnerProductSpace.toDual ℝ _ (malliavinDeriv τ X₂ ω), fun k ↦ ?_⟩
      obtain ⟨Gk', _, _, _, _, hdk, heqk⟩ :=
        exists_hasDerivAt_kpzSlope_shift hτ hZ ht hφ₂ hc₂ k
      have hd0 := hasDerivAt_uncurry_comp hf_diff (hY₁_shift k 0 ω)
        (hdk ω 0 (Metric.mem_ball_self zero_lt_one))
      rw [show kpzSlope Z W σ t φ₂ (τ ((0 : ℝ) • k) ω) = X₂ ω from (h0_pt k ω).2,
        (h0_pt k ω).1, heqk ω] at hd0
      rw [malliavinDirDeriv_def, hd0.deriv]
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]; ring
    rw [inner_malliavinDeriv_eq_malliavinDirDeriv hlin φ₁_lp, malliavinDirDeriv_def,
      (h_diff_Z ω 0 (Metric.mem_ball_self zero_lt_one)).deriv]
  have hibp := integral_mul_isonormal_eq_integral_inner_malliavinDeriv hτ
    (hf.continuous.comp_aestronglyMeasurable hXY_meas) hZ_mem φ₁_lp
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (bound := fun ω ↦ max C₁ 0 * (|σ| * ‖φ₁_lp‖ ^ 2) + max C₂ 0 * B₂ ω) hF'_meas
    (Eventually.of_forall fun ω ε hε ↦ by
      rw [Real.norm_eq_abs]; dsimp [F']
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖φ₁_lp‖)]
        exact mul_le_mul_of_nonneg_right ((hf1 _ _).trans (le_max_left C₁ 0)) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul ((hf2 _ _).trans (le_max_left C₂ 0))
          (h_bound₂ ω ε hε) (abs_nonneg _) (le_max_right C₂ 0))
    ((integrable_const _).add (hB₂_int.const_mul _))
    (Eventually.of_forall h_diff_Z) (Eventually.of_forall h_eq_Z)
  have hF'0_int : (∫ ω,
      inner ℝ (malliavinDeriv τ (fun x ↦ Function.uncurry f (σ * Y₁ x, X₂ x)) ω) φ₁_lp ∂P) =
      ∫ ω, (deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) * (σ * ‖φ₁_lp‖ ^ 2) +
       deriv (fun y ↦ f (σ * Y₁ ω) y) (X₂ ω) *
         inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [show (fun x ↦ Function.uncurry f (σ * Y₁ x, X₂ x)) = Z_obs from rfl, h_eq_Z ω]
      dsimp [F']; rw [(h0_pt φ₁_lp ω).1, (h0_pt φ₁_lp ω).2, h_eq₂ ω])
  rw [hF'0_int] at hibp
  have hint1 : Integrable (fun ω ↦
      deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) * (σ * ‖φ₁_lp‖ ^ 2)) P :=
    (Integrable.of_bound (hp1_cont.comp_aestronglyMeasurable hXY_meas) (max C₁ 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hf1 _ _).trans (le_max_left C₁ 0))).mul_const _
  have hint2 : Integrable (fun ω ↦
      deriv (fun y ↦ f (σ * Y₁ ω) y) (X₂ ω) * inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp) P := by
    refine (hB₂_int.const_mul (max C₂ 0)).mono'
      ((hp2_cont.comp_aestronglyMeasurable hXY_meas).mul
        (hG₂'_meas.congr (Eventually.of_forall h_eq₂)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb2 := h_bound₂ ω 0 (Metric.mem_ball_self zero_lt_one)
    rw [h_eq₂ ω, Real.norm_eq_abs] at hb2
    exact mul_le_mul ((hf2 _ _).trans (le_max_left C₂ 0)) hb2 (abs_nonneg _) (le_max_right C₂ 0)
  rw [integral_add hint1 hint2] at hibp
  have hlhs_ae : (fun ω ↦ steinTwoDimOp (σ * ‖φ₁_lp‖) f (X₁ ω) (X₂ ω)) =ᵐ[P]
      fun ω ↦ (σ * ‖φ₁_lp‖) ^ 2 * deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) -
        σ * (Z_obs ω * Y₁ ω) := by
    filter_upwards [hX₁_ae] with ω hω; dsimp [Z_obs]; rw [hω]; ring
  have hrhs_ae : (fun ω ↦ deriv (fun y ↦ f (X₁ ω) y) (X₂ ω) *
        inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp) =ᵐ[P]
      fun ω ↦ deriv (fun y ↦ f (σ * Y₁ ω) y) (X₂ ω) *
        inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp := by
    filter_upwards [hX₁_ae] with ω hω; rw [hω]
  have hint_zy : Integrable (fun ω ↦ Z_obs ω * Y₁ ω) P :=
    MemLp.integrable_mul (p := 2) (q := 2) hZ_mem
      (hτ.isonormal.memLp φ₁_lp ENNReal.ofNat_ne_top)
  rw [integral_congr_ae hlhs_ae,
    integral_sub ((hint1.const_mul σ).congr (Eventually.of_forall fun _ ↦ by ring))
      (hint_zy.const_mul σ),
    integral_const_mul (r := σ)]
  dsimp only [Z_obs, Y₁]
  dsimp only [Function.uncurry] at hibp
  rw [hibp, integral_congr_ae hrhs_ae]
  have hrel : (∫ ω, (σ * ‖φ₁_lp‖) ^ 2 * deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) ∂P) =
      σ * ∫ ω, deriv (fun u ↦ f u (X₂ ω)) (σ * Y₁ ω) * (σ * ‖φ₁_lp‖ ^ 2) ∂P := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith

private lemma hasFDerivAt_of_continuous_partials_local {g g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hd₁ : ∀ a b : ℝ, HasDerivAt (fun x ↦ g (x, b)) (g₁ (a, b)) a)
    (hd₂ : ∀ a b : ℝ, HasDerivAt (fun y ↦ g (a, y)) (g₂ (a, b)) b) (p : ℝ × ℝ) :
    HasFDerivAt g
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hmvt : ∀ (f f' : ℝ → ℝ) (c x₀ d r : ℝ), (∀ u, HasDerivAt f (f' u) u) →
      (∀ u, |u - x₀| ≤ |d| → |f' u - c| ≤ r) → |f (x₀ + d) - f x₀ - c * d| ≤ r * |d| := by
    intro f f' c x₀ d r hd hb
    have h := (convex_closedBall x₀ |d|).norm_image_sub_le_of_norm_deriv_le (x := x₀) (y := x₀ + d)
      (fun u _ ↦ ((hd u).sub (hasDerivAt_mul_const c)).differentiableAt)
      (fun u hu ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq] at hu
        rw [((hd u).sub (hasDerivAt_mul_const c)).deriv, Real.norm_eq_abs]; exact hb u hu)
      (Metric.mem_closedBall_self (abs_nonneg d)) (by simp [Metric.mem_closedBall])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at h
    convert h using 2; simp only [Pi.sub_apply]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousAt_iff.mp (hg₁.continuousAt (x := p)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.continuousAt_iff.mp (hg₂.continuousAt (x := p)) (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hb₁ := hmvt _ _ (g₁ p) p.1 h.1 (ε / 2) (fun u ↦ hd₁ u (p.2 + h.2)) fun u hu ↦ by
    rw [← Real.dist_eq]; refine (h₁ ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact ⟨hu.trans_lt ((norm_fst_le h).trans_lt (hh.trans_le (min_le_left _ _))),
      (norm_snd_le h).trans_lt (hh.trans_le (min_le_left _ _))⟩
  have hb₂ := hmvt _ _ (g₂ p) p.2 h.2 (ε / 2) (fun v ↦ hd₂ p.1 v) fun v hu ↦ by
    rw [← Real.dist_eq]; refine (h₂ ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact ⟨hδ₂, hu.trans_lt ((norm_snd_le h).trans_lt (hh.trans_le (min_le_right _ _)))⟩
  rw [Real.norm_eq_abs, add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul]
  have hh₁ : |h.1| ≤ ‖h‖ := Real.norm_eq_abs h.1 ▸ norm_fst_le h
  have hh₂ : |h.2| ≤ ‖h‖ := Real.norm_eq_abs h.2 ▸ norm_snd_le h
  have htri := abs_add_le (g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1)
    (g (p.1, p.2 + h.2) - g (p.1, p.2) - g₂ p * h.2)
  have hp_add : p + h = (p.1 + h.1, p.2 + h.2) := Prod.ext rfl rfl
  have hsub : g (p.1 + h.1, p.2 + h.2) - g p - (g₁ p * h.1 + g₂ p * h.2) =
      (g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1) +
        (g (p.1, p.2 + h.2) - g (p.1, p.2) - g₂ p * h.2) := by ring
  rw [hp_add, hsub]; nlinarith [half_pos hε]

private lemma linear_bound_of_partials_le_one {ℓ : ℝ → ℝ → ℝ}
    (hℓ_diff : Differentiable ℝ (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u : ℝ ↦ ℓ u x₂) x₁| ≤ 1)
    (hd2 : ∀ x₁ x₂ : ℝ, |deriv (fun y : ℝ ↦ ℓ x₁ y) x₂| ≤ 1)
    (y₀ : ℝ) : ∃ A B : ℝ, ∀ w y : ℝ, |y - y₀| < 1 → |ℓ w y| ≤ A + B * |w| :=
  ⟨|ℓ 0 0| + |y₀| + 1, 1, fun w y hy ↦ by
    have hux : Differentiable ℝ (fun u : ℝ ↦ ℓ u y) :=
      hℓ_diff.comp (differentiable_id.prodMk (differentiable_const y))
    have hys : Differentiable ℝ (fun s : ℝ ↦ ℓ 0 s) :=
      hℓ_diff.comp ((differentiable_const 0).prodMk differentiable_id)
    have h1 := (convex_Icc (min w 0) (max w 0)).norm_image_sub_le_of_norm_deriv_le
      (f := fun u ↦ ℓ u y) (fun u _ ↦ hux u)
      (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hd1 u y)
      (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
      (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
    have h2 := (convex_Icc (min y 0) (max y 0)).norm_image_sub_le_of_norm_deriv_le
      (f := fun s ↦ ℓ 0 s) (fun s _ ↦ hys s)
      (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hd2 0 s)
      (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
      (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
    simp only [Real.norm_eq_abs, sub_zero] at h1 h2
    linarith [abs_sub_abs_le_abs_sub (ℓ w y) (ℓ 0 y), abs_sub_abs_le_abs_sub (ℓ 0 y) (ℓ 0 0),
      abs_sub_abs_le_abs_sub y y₀]⟩

private lemma continuous_gaussianReal_integral_of_linear {Φ : ℝ → ℝ → ℝ}
    (hΦ : Continuous (Function.uncurry Φ))
    (hbound : ∀ y₀ : ℝ, ∃ A B : ℝ, ∀ w y : ℝ, |y - y₀| < 1 → |Φ w y| ≤ A + B * |w|) :
    Continuous (fun y : ℝ ↦ ∫ w, Φ w y ∂gaussianReal 0 1) := by
  have habs_int : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  obtain ⟨A, B, hAB⟩ := hbound y₀
  refine continuousAt_of_dominated
    (Eventually.of_forall fun y ↦
      (hΦ.comp (continuous_id.prodMk (continuous_const (y := y)))).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy ↦
      ae_of_all _ fun w ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        rw [Real.norm_eq_abs]; exact hAB w y hy)
    ((integrable_const A).add (habs_int.const_mul B))
    (ae_of_all _ fun w ↦ (hΦ.comp (continuous_const.prodMk continuous_id)).continuousAt)

private lemma continuous_normalSteinSol_param {σ₁ : ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : Continuous (Function.uncurry Φ))
    (hbound : ∀ y₀ : ℝ, ∃ A B : ℝ, ∀ w y : ℝ, |y - y₀| < 1 → |Φ w y| ≤ A + B * |w|) :
    Continuous (fun p : ℝ × ℝ ↦ normalSteinSol (fun z ↦ Φ (σ₁ * z) p.2) (p.1 / σ₁)) := by
  have hΦ_scaled : Continuous (Function.uncurry fun w y ↦ Φ (σ₁ * w) y) :=
    hΦ.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hb_scaled : ∀ y₀ : ℝ, ∃ A B : ℝ, ∀ w y : ℝ, |y - y₀| < 1 → |Φ (σ₁ * w) y| ≤ A + B * |w| :=
    fun y₀ ↦ by
      obtain ⟨A, B, hAB⟩ := hbound y₀
      exact ⟨A, B * |σ₁|, fun w y hy ↦ (hAB _ y hy).trans_eq (by rw [abs_mul]; ring)⟩
  have hmean_cont := continuous_gaussianReal_integral_of_linear hΦ_scaled hb_scaled
  have habs_int : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) volume :=
    (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)).congr
      (ae_of_all _ fun _ ↦ by ring_nf)
  have hexp_u_int : Integrable (fun u : ℝ ↦ |u| * Real.exp (-(u ^ 2 / 2))) volume :=
    (integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by positivity)).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
        have hu1 : |u| ≤ u ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (|u| - 2), sq_abs u]
        calc |u| * Real.exp (-(u ^ 2 / 2))
            ≤ Real.exp (u ^ 2 / 4) * Real.exp (-(u ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right (hu1.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
          _ = Real.exp (-(1 / 4) * u ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring)
  have heq : (fun p : ℝ × ℝ ↦ normalSteinSol (fun z ↦ Φ (σ₁ * z) p.2) (p.1 / σ₁)) =
      fun p : ℝ × ℝ ↦ Real.exp ((p.1 / σ₁) ^ 2 / 2) *
        ∫ u : ℝ, (Set.Iic (p.1 / σ₁)).indicator
          (fun u ↦ (Φ (σ₁ * u) p.2 - ∫ w, Φ (σ₁ * w) p.2 ∂gaussianReal 0 1) *
            Real.exp (-(u ^ 2 / 2))) u := by
    ext p; rw [normalSteinSol_apply, integral_indicator measurableSet_Iic]
  rw [heq]
  refine (Real.continuous_exp.comp (((continuous_fst.div_const σ₁).pow 2).div_const 2)).mul ?_
  rw [continuous_iff_continuousAt]; intro p₀
  obtain ⟨A, B, hAB⟩ := hb_scaled p₀.2
  set M : ℝ := |A| + |B| * ∫ w, |w| ∂gaussianReal 0 1
  have hdiff_le : ∀ u y : ℝ, |y - p₀.2| < 1 →
      |Φ (σ₁ * u) y - ∫ w, Φ (σ₁ * w) y ∂gaussianReal 0 1| ≤ (|A| + M) + |B| * |u| :=
    fun u y hy ↦ by
    have hdom : Integrable (fun w ↦ |A| + |B| * |w|) (gaussianReal 0 1) :=
      (integrable_const |A|).add (habs_int.const_mul |B|)
    have hbw : ∀ w : ℝ, |Φ (σ₁ * w) y| ≤ |A| + |B| * |w| := fun w ↦
      (hAB w y hy).trans (add_le_add (le_abs_self A)
        (mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg w)))
    have hm : |∫ w, Φ (σ₁ * w) y ∂gaussianReal 0 1| ≤ M :=
      (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono (hdom.mono'
            ((hΦ_scaled.comp (continuous_id.prodMk
              (continuous_const (y := y)))).aestronglyMeasurable.norm)
            (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs, abs_norm]; exact hbw w))
          hdom hbw).trans_eq (by
            rw [integral_add (integrable_const |A|) (habs_int.const_mul |B|),
              integral_const_mul, integral_const, probReal_univ, one_smul]))
    linarith [abs_sub (Φ (σ₁ * u) y) (∫ w, Φ (σ₁ * w) y ∂gaussianReal 0 1), hbw u]
  refine continuousAt_of_dominated
    (Eventually.of_forall fun p ↦ ((((hΦ_scaled.comp (continuous_id.prodMk
      (continuous_const (y := p.2)))).sub continuous_const).mul
      (by fun_prop)).aestronglyMeasurable).indicator measurableSet_Iic)
    (Filter.mem_of_superset ((isOpen_lt ((continuous_snd.sub continuous_const).norm)
      continuous_const).mem_nhds (show ‖p₀.2 - p₀.2‖ < 1 by simp))
      fun p hp ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; by_cases hu : u ∈ Set.Iic (p.1 / σ₁)
        · simp only [hu, Set.indicator_of_mem, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_right (hdiff_le u p.2 (by simpa [Real.norm_eq_abs] using hp))
            (Real.exp_pos _).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
        · simp only [hu, not_false_eq_true, Set.indicator_of_notMem, abs_zero]
          exact add_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
            (mul_nonneg (by positivity) (by positivity)))
    ((hexp_int.const_mul (|A| + M)).add (hexp_u_int.const_mul |B|)) ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (p₀.1 / σ₁))] with u (hu : u ≠ p₀.1 / σ₁)
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : (fun x : ℝ × ℝ ↦ (Set.Iic (x.1 / σ₁)).indicator
          (fun u ↦ (Φ (σ₁ * u) x.2 - ∫ w, Φ (σ₁ * w) x.2 ∂gaussianReal 0 1) *
            Real.exp (-(u ^ 2 / 2))) u) =ᶠ[𝓝 p₀]
        fun x : ℝ × ℝ ↦ (Φ (σ₁ * u) x.2 - ∫ w, Φ (σ₁ * w) x.2 ∂gaussianReal 0 1) *
          Real.exp (-(u ^ 2 / 2)) :=
      Filter.Eventually.mono ((isOpen_lt continuous_const
        (continuous_fst.div_const σ₁)).mem_nhds hlt) fun p hp ↦
        Set.indicator_of_mem (Set.mem_Iic.mpr (le_of_lt hp)) _
    have h0 := hev.self_of_nhds
    dsimp only at h0
    rw [ContinuousAt, h0]
    exact (((hΦ_scaled.comp (continuous_const.prodMk continuous_snd)).sub
      (hmean_cont.comp continuous_snd)).mul continuous_const).continuousAt.tendsto.congr' hev.symm
  · have hev : (fun x : ℝ × ℝ ↦ (Set.Iic (x.1 / σ₁)).indicator
          (fun u ↦ (Φ (σ₁ * u) x.2 - ∫ w, Φ (σ₁ * w) x.2 ∂gaussianReal 0 1) *
            Real.exp (-(u ^ 2 / 2))) u) =ᶠ[𝓝 p₀] fun _ : ℝ × ℝ ↦ (0 : ℝ) :=
      Filter.Eventually.mono ((isOpen_lt (continuous_fst.div_const σ₁)
        continuous_const).mem_nhds hgt) fun p hp ↦
        Set.indicator_of_notMem (fun hm ↦ not_le.mpr hp (Set.mem_Iic.mp hm)) _
    have h0 := hev.self_of_nhds
    dsimp only at h0
    rw [ContinuousAt, h0]
    exact continuousAt_const.tendsto.congr' hev.symm

private lemma contDiff_one_steinTwoDimSol {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u : ℝ ↦ ℓ u x₂) x₁| ≤ 1)
    (hd2 : ∀ x₁ x₂ : ℝ, |deriv (fun y : ℝ ↦ ℓ x₁ y) x₂| ≤ 1) :
    ContDiff ℝ 1 (Function.uncurry (steinTwoDimSol σ₁ ℓ)) := by
  have hℓ_diff := hℓ.differentiable (by norm_num)
  have hℓ_lin := linear_bound_of_partials_le_one hℓ_diff hd1 hd2
  have hsol_cont : Continuous (Function.uncurry (steinTwoDimSol σ₁ ℓ)) := by
    have heq : Function.uncurry (steinTwoDimSol σ₁ ℓ) =
        fun p : ℝ × ℝ ↦ σ₁⁻¹ * normalSteinSol (fun z ↦ ℓ (σ₁ * z) p.2) (p.1 / σ₁) := by
      ext p; exact steinTwoDimSol_apply σ₁ ℓ p.1 p.2
    rw [heq]; exact continuous_const.mul (continuous_normalSteinSol_param hℓ.continuous hℓ_lin)
  let d2l : ℝ → ℝ → ℝ := fun u y ↦ deriv (fun s ↦ ℓ u s) y
  have hd2_cont : Continuous (Function.uncurry d2l) := by
    rw [show Function.uncurry d2l = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ℓ) p (0, 1) from
      funext fun p ↦ deriv_snd_eq_fderiv hℓ_diff p.1 p.2]
    have hℓ2 : ContDiff ℝ (1 + 1) (Function.uncurry ℓ) := hℓ
    exact (contDiff_succ_iff_fderiv.mp hℓ2).2.2.clm_apply contDiff_const |>.continuous
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ σ₁⁻¹ * normalSteinSol (fun z ↦ d2l (σ₁ * z) p.2) (p.1 / σ₁)
  have hg₂_cont : Continuous g₂ :=
    continuous_const.mul (continuous_normalSteinSol_param hd2_cont fun _ ↦ ⟨1, 0, fun w y _ ↦ by
      simpa using hd2 w y⟩)
  have hmean_scaled_cont : Continuous (fun y : ℝ ↦ ∫ w, ℓ (σ₁ * w) y ∂gaussianReal 0 1) :=
    continuous_gaussianReal_integral_of_linear
      (hℓ.continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      fun y₀ ↦ by
        obtain ⟨A, B, hAB⟩ := hℓ_lin y₀
        exact ⟨A, B * |σ₁|, fun w y hy ↦ (hAB _ y hy).trans_eq (by rw [abs_mul]; ring)⟩
  let g₁ : ℝ × ℝ → ℝ := fun p ↦
    σ₁⁻¹ ^ 2 * ((ℓ p.1 p.2 - ∫ w, ℓ (σ₁ * w) p.2 ∂gaussianReal 0 1) +
      p.1 * steinTwoDimSol σ₁ ℓ p.1 p.2)
  have hlip : ∀ b : ℝ, LipschitzWith σ₁.toNNReal (fun z ↦ ℓ (σ₁ * z) b) := fun b ↦ by
    have hub : Differentiable ℝ (fun u : ℝ ↦ ℓ u b) :=
      hℓ_diff.comp (differentiable_id.prodMk (differentiable_const b))
    have h1 : LipschitzWith 1 (fun u : ℝ ↦ ℓ u b) :=
      lipschitzWith_of_nnNorm_deriv_le (fun u ↦ hub u) fun u ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]; exact hd1 u b
    have h2 : LipschitzWith σ₁.toNNReal (fun z : ℝ ↦ σ₁ * z) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal σ₁ hσ.le, ← mul_sub, abs_mul,
          abs_of_pos hσ]
    simpa [Function.comp_def, one_mul] using h1.comp h2
  have hd₁_all : ∀ a b : ℝ, HasDerivAt (fun x ↦ steinTwoDimSol σ₁ ℓ x b) (g₁ (a, b)) a := by
    intro a b
    have hd_ns :=
      (contDiff_one_normalSteinSol_of_lipschitzWith (hlip b)).differentiable one_ne_zero (a / σ₁)
    have hd_main : HasDerivAt (fun x ↦ steinTwoDimSol σ₁ ℓ x b)
        (σ₁⁻¹ * (deriv (normalSteinSol fun z ↦ ℓ (σ₁ * z) b) (a / σ₁) * σ₁⁻¹)) a := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        ((hasDerivAt_deriv_iff.mpr hd_ns).comp a ((hasDerivAt_id a).mul_const σ₁⁻¹)).const_mul σ₁⁻¹
    have hmap : (gaussianReal 0 1).map (σ₁ * ·) = gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
      · exact mul_zero σ₁
      · exact Subtype.ext (mul_one _)
    have hcont_b : Continuous (fun x : ℝ ↦ ℓ x b) :=
      hℓ.continuous.comp (continuous_id.prodMk (continuous_const (y := b)))
    have him : (∫ z : ℝ, ℓ z b ∂gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) =
        ∫ x : ℝ, ℓ (σ₁ * x) b ∂gaussianReal 0 1 := by
      rw [← hmap, integral_map (measurable_const_mul σ₁).aemeasurable hcont_b.aestronglyMeasurable]
    have hpde := steinTwoDimOp_steinTwoDimSol hσ hℓ hd1 a b
    rw [steinTwoDimOp_apply, hd_main.deriv, him] at hpde
    refine hd_main.congr_deriv ?_
    change σ₁⁻¹ * (deriv (normalSteinSol fun z ↦ ℓ (σ₁ * z) b) (a / σ₁) * σ₁⁻¹) =
      σ₁⁻¹ ^ 2 * ((ℓ a b - ∫ w, ℓ (σ₁ * w) b ∂gaussianReal 0 1) +
        a * steinTwoDimSol σ₁ ℓ a b)
    calc σ₁⁻¹ * (deriv (normalSteinSol fun z ↦ ℓ (σ₁ * z) b) (a / σ₁) * σ₁⁻¹)
        = σ₁⁻¹ ^ 2 * (σ₁ ^ 2 *
            (σ₁⁻¹ * (deriv (normalSteinSol fun z ↦ ℓ (σ₁ * z) b) (a / σ₁) * σ₁⁻¹))) := by
          field_simp [hσ.ne']
      _ = σ₁⁻¹ ^ 2 * ((ℓ a b - ∫ w, ℓ (σ₁ * w) b ∂gaussianReal 0 1) +
            a * steinTwoDimSol σ₁ ℓ a b) := by
          linear_combination σ₁⁻¹ ^ 2 * hpde
  have hg₁_cont : Continuous g₁ :=
    continuous_const.mul ((hℓ.continuous.sub (hmean_scaled_cont.comp continuous_snd)).add
      (continuous_fst.mul hsol_cont))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_of_continuous_partials_local hg₁_cont hg₂_cont hd₁_all
    (fun a b ↦ hasDerivAt_snd_steinTwoDimSol hσ hℓ hd1 hd2 a b) p).differentiableAt, ?_⟩
  rw [show fderiv ℝ (Function.uncurry (steinTwoDimSol σ₁ ℓ)) = _ from funext fun p ↦
    (hasFDerivAt_of_continuous_partials_local hg₁_cont hg₂_cont hd₁_all
      (fun a b ↦ hasDerivAt_snd_steinTwoDimSol hσ hℓ hd1 hd2 a b) p).fderiv]
  exact (hg₁_cont.smul continuous_const).add (hg₂_cont.smul continuous_const)

private lemma continuous_vec2_pair_local : Continuous (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun z w ↦ by
    rw [dist_eq_norm, NNReal.coe_ofNat,
      show !₂[z.1, z.2] - !₂[w.1, w.2] = !₂[z.1 - w.1, z.2 - w.2] by ext i; fin_cases i <;> simp]
    have hnorm : ‖!₂[z.1 - w.1, z.2 - w.2]‖ ≤ |z.1 - w.1| + |z.2 - w.2| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_le_sqrt
        (by nlinarith [abs_nonneg (z.1 - w.1), abs_nonneg (z.2 - w.2),
          sq_abs (z.1 - w.1), sq_abs (z.2 - w.2)])).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : |z.1 - w.1| ≤ dist z w := Real.dist_eq z.1 w.1 ▸ le_max_left _ _
    have h2 : |z.2 - w.2| ≤ dist z w := Real.dist_eq z.2 w.2 ▸ le_max_right _ _
    linarith).continuous

/-- **Theorem 1(3)** (`\label{Main}`, line `230`): for $t > 0$ and
$\phi_1, \phi_2 \in C_c^1(\mathbb{R})$ with $\|\phi_1\|_{L^2(\mathbb{R})} \ne 0$, the
$1$-Wasserstein distance between the joint law $\theta_t$ of $(X_0(\phi_1), X_t(\phi_2))$ and the
product of marginals $\eta_t$ satisfies
$W_1(\theta_t, \eta_t) \le \frac{\sigma}{\|\phi_1\|_{L^2}} \sqrt{\frac{\pi}{2}}\,
\mathbb{E}_{0,t}[(|\phi'_2| \star |\psi_1|)(Y)]$. -/
theorem wassersteinEDist_slopeJointLaw_slopeProductLaw_le
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁)
    (hφ₁_ne : ‖φ₁_lp‖ ≠ 0) :
    TauCeti.wassersteinEDist 1 (slopeJointLaw P Z W σ t φ₁ φ₂)
      (slopeProductLaw P Z W σ t φ₁ φ₂) ≤
      ENNReal.ofReal ((σ / ‖φ₁_lp‖) * Real.sqrt (Real.pi / 2) *
        annealedExpectation P Z W σ 0 t
          (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|))) := by
  have := hτ.isonormal.isProbabilityMeasure
  have := isProbabilityMeasure_slopeJointLaw hτ hZ ht hφ₁ hc₁ hφ₂ hc₂
  have := isProbabilityMeasure_slopeProductLaw hτ hZ ht hφ₁ hc₁ hφ₂ hc₂
  have hmom_j := hasFiniteMoment_slopeJointLaw hτ hZ ht hφ₁ hc₁ hφ₂ hc₂
  have hmom_p := hasFiniteMoment_slopeProductLaw hτ hZ ht hφ₁ hc₁ hφ₂ hc₂
  have hnorm_pos : 0 < ‖φ₁_lp‖ := lt_of_le_of_ne (norm_nonneg _) hφ₁_ne.symm
  set σ₁ : ℝ := σ * ‖φ₁_lp‖
  have hσ₁ : 0 < σ₁ := mul_pos hZ.sigma_pos hnorm_pos
  have hann_nn : 0 ≤ annealedExpectation P Z W σ 0 t
      (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)) := by
    rw [annealedExpectation_def]
    exact integral_nonneg fun y ↦ integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC0 : 0 ≤ (σ / ‖φ₁_lp‖) * Real.sqrt (Real.pi / 2) *
      annealedExpectation P Z W σ 0 t
        (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)) :=
    mul_nonneg (mul_nonneg (div_nonneg hZ.sigma_pos.le (norm_nonneg _)) (Real.sqrt_nonneg _))
      hann_nn
  refine wassersteinEDist_one_le_of_smooth_bound hmom_j hmom_p hC0 fun ℓ hℓ_cd hℓ_lip ↦ ?_
  let ℓ₂ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ ℓ !₂[x₁, x₂]
  obtain ⟨hℓ₂_cd, hd1, hd2⟩ := contDiff_and_partials_le_one_of_lipschitzWith hℓ_cd hℓ_lip
  let f : ℝ → ℝ → ℝ := steinTwoDimSol σ₁ ℓ₂
  have hf_cd : ContDiff ℝ 1 (Function.uncurry f) := contDiff_one_steinTwoDimSol hσ₁ hℓ₂_cd hd1 hd2
  let X₁ : Ω → ℝ := kpzSlope Z W σ 0 φ₁
  let X₂ : Ω → ℝ := kpzSlope Z W σ t φ₂
  have hlaw₁ := hasLaw_kpzSlope_zero hτ hZ hφ₁ hc₁ hφ₁_lp
  have hm₁ : AEMeasurable X₁ P := hlaw₁.aemeasurable
  have hm₂ : AEMeasurable X₂ P := (memLp_kpzSlope hZ ht hφ₂ hc₂).aemeasurable
  have hpair : AEMeasurable (fun ω ↦ !₂[X₁ ω, X₂ ω]) P :=
    continuous_vec2_pair_local.measurable.comp_aemeasurable (hm₁.prodMk hm₂)
  have hP₁ : IsProbabilityMeasure (P.map X₁) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hm₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP₂ : IsProbabilityMeasure (P.map X₂) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hm₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ℓ₂ p.1 p.2) ((P.map X₁).prod (P.map X₂)) := by
    have hp := hmom_p.integrable_of_lipschitzWith hℓ_lip
    rw [slopeProductLaw_def] at hp
    exact (integrable_map_measure hℓ_cd.continuous.aestronglyMeasurable
      continuous_vec2_pair_local.aemeasurable).mp hp
  have hint_j_ω : Integrable (fun ω ↦ ℓ₂ (X₁ ω) (X₂ ω)) P := by
    have hj := hmom_j.integrable_of_lipschitzWith hℓ_lip
    rw [slopeJointLaw_def] at hj
    exact (integrable_map_measure hℓ_cd.continuous.aestronglyMeasurable hpair).mp hj
  have hmean_cont : Continuous (fun x₂ : ℝ ↦ ∫ x₁, ℓ₂ x₁ x₂ ∂(P.map X₁)) := by
    rw [hlaw₁.map_eq]
    have hmap : (gaussianReal 0 1).map (σ₁ * ·) = gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
      · exact mul_zero σ₁
      · exact Subtype.ext (mul_one _)
    have heq_m : (fun x₂ : ℝ ↦ ∫ x₁, ℓ₂ x₁ x₂ ∂(gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)) =
        fun x₂ : ℝ ↦ ∫ w, ℓ₂ (σ₁ * w) x₂ ∂(gaussianReal 0 1) := funext fun x₂ ↦ by
      have him := integral_map (μ := gaussianReal 0 1) (φ := fun x ↦ σ₁ * x)
        (measurable_const_mul σ₁).aemeasurable
        (hℓ₂_cd.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x₂)))).aestronglyMeasurable
      rw [hmap] at him; exact him
    rw [heq_m]
    refine continuous_gaussianReal_integral_of_linear
      (hℓ₂_cd.continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      fun y₀ ↦ by
        obtain ⟨A, B, hAB⟩ :=
          linear_bound_of_partials_le_one (hℓ₂_cd.differentiable (by norm_num)) hd1 hd2 y₀
        exact ⟨A, B * |σ₁|, fun w y hy ↦ (hAB _ y hy).trans_eq (by rw [abs_mul]; ring)⟩
  have hint_m_ω : Integrable (fun ω ↦ ∫ x₁, ℓ₂ x₁ (X₂ ω) ∂(P.map X₁)) P :=
    (integrable_map_measure hmean_cont.aestronglyMeasurable hm₂).mp hint_prod.integral_prod_right
  have hint_θ : (∫ p, ℓ p ∂slopeJointLaw P Z W σ t φ₁ φ₂) = ∫ ω, ℓ₂ (X₁ ω) (X₂ ω) ∂P := by
    rw [slopeJointLaw_def, integral_map hpair hℓ_cd.continuous.aestronglyMeasurable]
  have hint_η : (∫ p, ℓ p ∂slopeProductLaw P Z W σ t φ₁ φ₂) =
      ∫ ω, (∫ x₁, ℓ₂ x₁ (X₂ ω) ∂(P.map X₁)) ∂P := by
    rw [slopeProductLaw_def,
      integral_map continuous_vec2_pair_local.aemeasurable hℓ_cd.continuous.aestronglyMeasurable,
      integral_prod_symm _ hint_prod, integral_map hm₂ hmean_cont.aestronglyMeasurable]
  have hpde_ae : (fun ω ↦ ℓ₂ (X₁ ω) (X₂ ω) - ∫ x₁, ℓ₂ x₁ (X₂ ω) ∂(P.map X₁)) =
      fun ω ↦ steinTwoDimOp σ₁ f (X₁ ω) (X₂ ω) := funext fun ω ↦ by
    rw [hlaw₁.map_eq, ← steinTwoDimOp_steinTwoDimSol hσ₁ hℓ₂_cd hd1 (X₁ ω) (X₂ ω)]
  have hibp := integral_steinTwoDimOp_slope_eq hτ hZ ht hφ₁ hc₁ hφ₂ hc₂ hφ₁_lp hf_cd
    (abs_steinTwoDimSol_le hσ₁ hℓ₂_cd hd1)
    (abs_deriv_fst_steinTwoDimSol_le hσ₁ hℓ₂_cd hd1)
    (abs_deriv_snd_steinTwoDimSol_le hσ₁ hℓ₂_cd hd1 hd2)
  rw [hint_θ, hint_η, ← integral_sub hint_j_ω hint_m_ω, hpde_ae, hibp,
    abs_mul, abs_neg, abs_of_pos hZ.sigma_pos]
  obtain ⟨_, B₂, hG₂'_meas, hB₂_int, h_bound₂, _, h_eq₂⟩ :=
    exists_hasDerivAt_kpzSlope_shift hτ hZ ht hφ₂ hc₂ φ₁_lp
  have hdom_m : Integrable (fun ω ↦
      (σ₁⁻¹ * Real.sqrt (Real.pi / 2)) * |inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp|) P :=
    (hB₂_int.const_mul _).mono'
      ((hG₂'_meas.congr (Eventually.of_forall h_eq₂)).norm.const_mul _)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hσ₁.le) (Real.sqrt_nonneg _))]
        have hb := h_bound₂ ω 0 (Metric.mem_ball_self zero_lt_one)
        rw [h_eq₂ ω, Real.norm_eq_abs] at hb
        exact mul_le_mul_of_nonneg_left hb (by positivity))
  have hmeas_prod : AEStronglyMeasurable (fun ω ↦
      deriv (fun y : ℝ ↦ f (X₁ ω) y) (X₂ ω) * inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp) P := by
    have hp2_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ f p.1 y) p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ f p.1 y) p.2) =
          fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1) from
        funext fun p ↦ deriv_snd_eq_fderiv (hf_cd.differentiable one_ne_zero) p.1 p.2]
      exact (contDiff_one_iff_fderiv.mp hf_cd).2.clm_apply continuous_const
    exact (hp2_cont.comp_aestronglyMeasurable
      ((hlaw₁.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)).aestronglyMeasurable.prodMk
        (memLp_kpzSlope hZ ht hφ₂ hc₂).aestronglyMeasurable)).mul
      (hG₂'_meas.congr (Eventually.of_forall h_eq₂))
  have hle1 : |∫ ω, deriv (fun y : ℝ ↦ f (X₁ ω) y) (X₂ ω) *
        inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp ∂P| ≤
      (σ₁⁻¹ * Real.sqrt (Real.pi / 2)) *
        ∫ ω, |inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp| ∂P := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hdom_m.mono' hmeas_prod.norm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_deriv_snd_steinTwoDimSol_le hσ₁ hℓ₂_cd hd1 hd2 (X₁ ω) (X₂ ω)) (abs_nonneg _)))
      hdom_m fun ω ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_deriv_snd_steinTwoDimSol_le hσ₁ hℓ₂_cd hd1 hd2 (X₁ ω) (X₂ ω)) (abs_nonneg _)
  have hle2 := integral_abs_inner_malliavinDeriv_kpzSlope_le hτ hZ ht hφ₁ hc₁ hφ₂ hc₂ hφ₁_lp
  calc σ * |∫ ω, deriv (fun y : ℝ ↦ f (X₁ ω) y) (X₂ ω) *
        inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp ∂P|
      ≤ σ * ((σ₁⁻¹ * Real.sqrt (Real.pi / 2)) *
          ∫ ω, |inner ℝ (malliavinDeriv τ X₂ ω) φ₁_lp| ∂P) :=
        mul_le_mul_of_nonneg_left hle1 hZ.sigma_pos.le
    _ ≤ σ * ((σ₁⁻¹ * Real.sqrt (Real.pi / 2)) *
          (σ * annealedExpectation P Z W σ 0 t
            (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 (by positivity)) hZ.sigma_pos.le
    _ = (σ / ‖φ₁_lp‖) * Real.sqrt (Real.pi / 2) *
          annealedExpectation P Z W σ 0 t
            (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)) := by
        dsimp [σ₁]; field_simp [hZ.sigma_pos.ne', hφ₁_ne]

/-- Line `211` Wasserstein bound in terms of the second derivative $g''_t$ of the KPZ variance
scaling function: assuming $p_{0,t}(y) = \mathbf{E}[p_{0,t}(y)]$ is continuous in $y$,
$W_1(\theta_t, \eta_t) \le \frac{1}{\sigma \|\phi_1\|_{L^2}} \sqrt{\frac{\pi}{2}}
\int_{\mathbb{R}^2} |\phi'_2(x)|\,|\psi_1(y)|\,\frac{g''_t(x - y)}{2}\,\mathrm{d}x\,
\mathrm{d}y$. -/
theorem wassersteinEDist_slopeJointLaw_slopeProductLaw_le_deriv_deriv_kpzScaling
    (hτ : IsCameronMartinShift I P τ) (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t)
    (hp_cont : Continuous (annealedDensity P Z W σ 0 t))
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 1 φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ 1 φ₂) (hc₂ : HasCompactSupport φ₂)
    {φ₁_lp : Lp ℝ 2 (volume : Measure ℝ)} (hφ₁_lp : ⇑φ₁_lp =ᵐ[volume] φ₁)
    (hφ₁_ne : ‖φ₁_lp‖ ≠ 0) :
    TauCeti.wassersteinEDist 1 (slopeJointLaw P Z W σ t φ₁ φ₂)
      (slopeProductLaw P Z W σ t φ₁ φ₂) ≤
      ENNReal.ofReal ((1 / (σ * ‖φ₁_lp‖)) * Real.sqrt (Real.pi / 2) *
        ∫ p : ℝ × ℝ, |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| *
          (deriv (deriv (kpzScaling P Z W σ t)) (p.1 - p.2) / 2)) := by
  have hσ_ne : σ ≠ 0 := hZ.sigma_pos.ne'
  have hprim_cont : Continuous (primitiveZero φ₁) := by
    rw [show primitiveZero φ₁ = fun x ↦ ∫ u in (0 : ℝ)..x, φ₁ u from
      funext fun x ↦ by rw [primitiveZero_def, integral_signedIndicator_mul_eq_intervalIntegral]]
    exact intervalIntegral.continuous_primitive (fun a b ↦ hφ₁.continuous.intervalIntegrable a b) 0
  have hφ₁_int : Integrable φ₁ volume :=
    hφ₁.continuous.integrable_of_hasCompactSupport hc₁
  set C₁ : ℝ := ∫ u : ℝ, |φ₁ u|
  have hC₁_bound : ∀ y : ℝ, |primitiveZero φ₁ y| ≤ C₁ := fun y ↦ by
    rw [primitiveZero_def]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hφ₁_int.abs.mono'
        (hφ₁.continuous.measurable.mul (measurable_signedIndicator y)).aestronglyMeasurable.norm
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_signedIndicator_le_one y u)))
      hφ₁_int.abs fun u ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_signedIndicator_le_one y u)
  have hdd_eq : ∀ u : ℝ,
      deriv (deriv (kpzScaling P Z W σ t)) u / 2 =
        σ ^ 2 * annealedDensity P Z W σ 0 t u := fun u ↦ by
    have h := annealedDensity_eq_deriv_deriv_kpzScaling_div hτ hZ ht
      (hp_cont.continuousAt (x := u))
    rw [h]; field_simp [hσ_ne]
  have hp_int : Integrable (annealedDensity P Z W σ 0 t) volume :=
    integrable_annealedDensity hZ ht 0
  have hp_nn : ∀ u : ℝ, 0 ≤ annealedDensity P Z W σ 0 t u :=
    annealedDensity_nonneg hZ ht 0
  have hderiv₂_int : Integrable (fun z : ℝ ↦ |deriv φ₂ z|) volume := by
    rcases exists_support_bounds_contDiff_one hφ₂ hc₂ with ⟨R, _, _, _, _, _, hd₂_out, _⟩
    exact (hφ₂.continuous_deriv le_rfl).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun z hz ↦ by
        simp [hd₂_out z hz])
  have hint_prod_uz : Integrable (Function.uncurry fun u z : ℝ ↦
      |deriv φ₂ z| * |primitiveZero φ₁ (z + u)| * annealedDensity P Z W σ 0 t u)
      (volume.prod volume) := by
    have hm : Continuous (Function.uncurry fun u z : ℝ ↦
        |deriv φ₂ z| * |primitiveZero φ₁ (z + u)| * annealedDensity P Z W σ 0 t u) :=
      (((hφ₂.continuous_deriv le_rfl).norm.comp continuous_snd).mul
        (hprim_cont.norm.comp (continuous_snd.add continuous_fst))).mul
        (hp_cont.comp continuous_fst)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
    · refine (hderiv₂_int.const_mul (C₁ * annealedDensity P Z W σ 0 t u)).mono'
        (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.uncurry, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, abs_of_nonneg (hp_nn u)]
      calc |deriv φ₂ z| * |primitiveZero φ₁ (z + u)| * annealedDensity P Z W σ 0 t u
          ≤ |deriv φ₂ z| * C₁ * annealedDensity P Z W σ 0 t u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hC₁_bound _) (abs_nonneg _)) (hp_nn u)
        _ = C₁ * annealedDensity P Z W σ 0 t u * |deriv φ₂ z| := by ring
    · refine (hp_int.const_mul (C₁ * ∫ z : ℝ, |deriv φ₂ z|)).mono'
        hm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hderiv₂_int.const_mul (C₁ * annealedDensity P Z W σ 0 t u))
        (Eventually.of_forall fun z ↦ ?_)).trans_eq ?_
      · dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, abs_of_nonneg (hp_nn u)]
        calc |deriv φ₂ z| * |primitiveZero φ₁ (z + u)| * annealedDensity P Z W σ 0 t u
            ≤ |deriv φ₂ z| * C₁ * annealedDensity P Z W σ 0 t u :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hC₁_bound _) (abs_nonneg _)) (hp_nn u)
          _ = C₁ * annealedDensity P Z W σ 0 t u * |deriv φ₂ z| := by ring
      · rw [integral_const_mul]; ring
  have hp_sub_eq : ∀ x : ℝ, (fun y : ℝ ↦ annealedDensity P Z W σ 0 t (x - y)) =
      fun y : ℝ ↦ annealedDensity P Z W σ 0 t (y - x) := fun x ↦ funext fun y ↦ by
    rw [← annealedDensity_neg_eq hZ ht (y - x), neg_sub]
  have hint_prod_xy : Integrable (fun p : ℝ × ℝ ↦
      |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| * annealedDensity P Z W σ 0 t (p.1 - p.2))
      (volume.prod volume) := by
    have hm : Continuous (fun p : ℝ × ℝ ↦
        |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| * annealedDensity P Z W σ 0 t (p.1 - p.2)) :=
      (((hφ₂.continuous_deriv le_rfl).norm.comp continuous_fst).mul
        (hprim_cont.norm.comp continuous_snd)).mul
        (hp_cont.comp (continuous_fst.sub continuous_snd))
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · refine ((hp_int.comp_sub_right x).congr (Eventually.of_forall fun y ↦
          congrFun (hp_sub_eq x).symm y) |>.const_mul (|deriv φ₂ x| * C₁)).mono'
        (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, abs_of_nonneg (hp_nn _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC₁_bound y) (abs_nonneg _)) (hp_nn _)
    · refine (hderiv₂_int.const_mul (C₁ * ∫ u : ℝ, annealedDensity P Z W σ 0 t u)).mono'
        hm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hp_shift : Integrable (fun y : ℝ ↦ annealedDensity P Z W σ 0 t (x - y)) volume :=
        (hp_int.comp_sub_right x).congr (Eventually.of_forall fun y ↦ congrFun (hp_sub_eq x).symm y)
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hp_shift.const_mul (|deriv φ₂ x| * C₁)) (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
      · dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, abs_of_nonneg (hp_nn _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hC₁_bound y) (abs_nonneg _)) (hp_nn _)
      · rw [integral_const_mul, hp_sub_eq x, integral_sub_right_eq_self]; ring
  have hfubini :
      annealedExpectation P Z W σ 0 t
          (crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun u ↦ |primitiveZero φ₁ u|)) =
        ∫ p : ℝ × ℝ, |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| *
          annealedDensity P Z W σ 0 t (p.1 - p.2) := by
    rw [annealedExpectation_eq_integral_mul hZ ht 0]
    have hpush : (fun u : ℝ ↦
        crossCorrelation (fun z ↦ |deriv φ₂ z|) (fun w ↦ |primitiveZero φ₁ w|) u *
          annealedDensity P Z W σ 0 t u) =
        fun u ↦ ∫ z : ℝ, |deriv φ₂ z| * |primitiveZero φ₁ (z + u)| *
          annealedDensity P Z W σ 0 t u := funext fun u ↦ by
      rw [crossCorrelation_def, ← integral_mul_const]
    have hrhs : (∫ p : ℝ × ℝ, |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| *
          annealedDensity P Z W σ 0 t (p.1 - p.2)) =
        ∫ z : ℝ, ∫ y : ℝ, |deriv φ₂ z| * |primitiveZero φ₁ y| *
          annealedDensity P Z W σ 0 t (z - y) :=
      integral_prod _ hint_prod_xy
    rw [hpush, integral_integral_swap hint_prod_uz, hrhs]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← integral_add_right_eq_self
      (fun u : ℝ ↦ |deriv φ₂ z| * |primitiveZero φ₁ (z + u)| * annealedDensity P Z W σ 0 t u)
      (-z)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [← sub_eq_add_neg, add_sub_cancel]
    rw [← annealedDensity_neg_eq hZ ht (y - z), neg_sub]
  refine (wassersteinEDist_slopeJointLaw_slopeProductLaw_le
    hτ hZ ht hφ₁ hc₁ hφ₂ hc₂ hφ₁_lp hφ₁_ne).trans_eq ?_
  congr 1
  rw [hfubini]
  have heq_int : (∫ p : ℝ × ℝ, |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| *
        (deriv (deriv (kpzScaling P Z W σ t)) (p.1 - p.2) / 2)) =
      σ ^ 2 * ∫ p : ℝ × ℝ, |deriv φ₂ p.1| * |primitiveZero φ₁ p.2| *
        annealedDensity P Z W σ 0 t (p.1 - p.2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only; rw [hdd_eq (p.1 - p.2)]; ring)
  rw [heq_int]
  field_simp [hσ_ne, hφ₁_ne]

end WassersteinBound

end Papers.arxiv_2208_14987
