/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.TaylorExpansion
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Normal Derivative Extension and Odd Division by $x_N$ on $\overline{B}$

This module constructs the closed-ball normal derivative extension `partialLastExt hN v` and the
odd division operator `divLastCoord hN v` ($v(x) / x_N$, extended by $\partial_{x_N} v(x', 0)$
at the equator $\{x_N = 0\}$), proving smooth $C^k$ regularity (`contDiffOn_divLastCoord`),
the pointwise integral formula for derivatives (`multiDerivWithin_divLastCoord_eq_integral`), and
sharp $C^{k+\alpha}$ operator bounds (`abs_multiDerivWithin_divLastCoord_le`,
`holderOnWith_multiDerivWithin_divLastCoord`).

## Main declarations

* `Papers.arxiv_2212_00413.partialLastExt`,
  `Papers.arxiv_2212_00413.partialLastExt_eq_of_mem_ball`,
  `Papers.arxiv_2212_00413.partialLastExt_eq_of_differentiableAt`,
  `Papers.arxiv_2212_00413.partialLastExt_odd_of_even`,
  `Papers.arxiv_2212_00413.partialLastExt_even_of_odd`.
* `Papers.arxiv_2212_00413.divLastCoord`, `Papers.arxiv_2212_00413.shrinkLastCLM`,
  `Papers.arxiv_2212_00413.shrinkLastAvg`, `Papers.arxiv_2212_00413.contDiffOn_shrinkLastAvg`,
  `Papers.arxiv_2212_00413.multiDerivWithin_shrinkLastAvg_eq_integral`,
  `Papers.arxiv_2212_00413.abs_multiDerivWithin_shrinkLastAvg_le`,
  `Papers.arxiv_2212_00413.holderOnWith_multiDerivWithin_shrinkLastAvg`,
  `Papers.arxiv_2212_00413.divLastCoord_eq_integral`,
  `Papers.arxiv_2212_00413.contDiffOn_divLastCoord`,
  `Papers.arxiv_2212_00413.multiDerivWithin_divLastCoord_eq_integral`,
  `Papers.arxiv_2212_00413.abs_multiDerivWithin_divLastCoord_le`,
  `Papers.arxiv_2212_00413.holderOnWith_multiDerivWithin_divLastCoord`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 4.1
,  (reflection and odd division by $x_N$ in
$\overline{B}$: $v \mapsto v / x_N$).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Interval NNReal

variable {N : ℕ}

private lemma eqOn_closedBall_of_ball' {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [T2Space Y] {f g : E → Y} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall x₀ R))
    (hg : ContinuousOn g (Metric.closedBall x₀ R))
    (heq : Set.EqOn f g (Metric.ball x₀ R)) :
    Set.EqOn f g (Metric.closedBall x₀ R) := by
  intro x hx
  have hx' : x ∈ closure (Metric.ball x₀ R) := (closure_ball x₀ hR.ne').symm ▸ hx
  have : (𝓝[Metric.ball x₀ R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
  have h1 : Tendsto f (𝓝[Metric.ball x₀ R] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)
  have h2 : Tendsto g (𝓝[Metric.ball x₀ R] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm))

/-- The closed-ball directional derivative $\partial_{x_N} v$ computed via `fderivWithin` on
`Metric.closedBall 0 1`. -/
def partialLastExt (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderivWithin ℝ v (Metric.closedBall 0 1) x (eLast hN)

theorem partialLastExt_def (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    partialLastExt hN v x = fderivWithin ℝ v (Metric.closedBall 0 1) x (eLast hN) := by rfl

theorem partialLastExt_eq_of_mem_ball (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    partialLastExt hN v x = fderiv ℝ v x (eLast hN) := by
  rw [partialLastExt_def, fderivWithin_congr_set
    (Filter.eventuallyEqSet_univ.mpr (Metric.closedBall_mem_nhds_of_mem hx)),
    fderivWithin_univ]

theorem deriv_add_smul_eLast_eq_fderiv (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hv : DifferentiableAt ℝ v x) :
    deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0 = fderiv ℝ v x (eLast hN) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • eLast hN) (eLast hN) (0 : ℝ) := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (eLast hN)).const_add x
  have hv0 : DifferentiableAt ℝ v (x + (0 : ℝ) • eLast hN) := by simpa using hv
  simpa [Function.comp_def] using (hv0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv

theorem partialLastExt_eq_of_differentiableAt (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1)
    (hv : DifferentiableAt ℝ v x) :
    partialLastExt hN v x = fderiv ℝ v x (eLast hN) := by
  rw [partialLastExt_def, hv.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_closedBall one_pos x hx)]

theorem partialLastExt_eqOn_ball (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.ball 0 1)) :
    ContinuousOn (partialLastExt hN v) (Metric.ball 0 1) := by
  have hc : ContinuousOn (fun x ↦ fderiv ℝ v x (eLast hN)) (Metric.ball 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (eLast hN)).continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  exact hc.congr fun y hy ↦ partialLastExt_eq_of_mem_ball hN hy

theorem partialLastExt_eqOn_closedBall (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.closedBall 0 1)) :
    ContinuousOn (partialLastExt hN v) (Metric.closedBall 0 1) := by
  have hc : ContinuousOn (fun x ↦ fderivWithin ℝ v (Metric.closedBall 0 1) x (eLast hN))
      (Metric.closedBall 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (eLast hN)).continuous.comp_continuousOn
      (hv.continuousOn_fderivWithin (uniqueDiffOn_closedBall one_pos) le_rfl)
  exact hc.congr fun _ _ ↦ (partialLastExt_def hN v _).symm

private lemma fderiv_comp_reflectLast_eLast (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.ball 0 1) :
    fderiv ℝ (v ∘ reflectLast hN) y (eLast hN) =
      -fderiv ℝ v (reflectLast hN y) (eLast hN) := by
  have hyr : reflectLast hN y ∈ Metric.ball 0 1 := (reflectLast_mem_ball_iff hN).mpr hy
  have href_fn : ⇑(reflectLastLIE hN).toContinuousLinearMap = reflectLast hN :=
    funext fun z ↦ reflectLastLIE_apply hN z
  have hv_diff : DifferentiableAt ℝ v ((reflectLastLIE hN).toContinuousLinearMap y) := by
    rw [congrFun href_fn y]
    exact (hv_cd.differentiableOn one_ne_zero _ hyr).differentiableAt (isOpen_ball.mem_nhds hyr)
  have hcomp := (hv_diff.hasFDerivAt.comp y
    (reflectLastLIE hN).toContinuousLinearMap.hasFDerivAt).fderiv
  rw [href_fn] at hcomp
  have href : (reflectLastLIE hN).toContinuousLinearMap (eLast hN) = -eLast hN := by
    rw [← reflectLast_eLast hN]
    exact congrFun href_fn (eLast hN)
  have hfd := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (eLast hN)) hcomp
  dsimp only [ContinuousLinearMap.comp_apply] at hfd
  rw [href, map_neg] at hfd
  exact hfd

theorem partialLastExt_odd_of_even (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_even : ∀ x ∈ Metric.ball 0 1, v (reflectLast hN x) = v x)
    (hv_cont : ContinuousOn (partialLastExt hN v) (Metric.closedBall 0 1)) :
    ∀ x ∈ Metric.closedBall 0 1,
      partialLastExt hN v (reflectLast hN x) = -partialLastExt hN v x := by
  have heq_ball : Set.EqOn (fun y ↦ partialLastExt hN v (reflectLast hN y))
      (fun y ↦ -partialLastExt hN v y) (Metric.ball 0 1) := by
    intro y hy
    have hyr : reflectLast hN y ∈ Metric.ball 0 1 := (reflectLast_mem_ball_iff hN).mpr hy
    dsimp only
    rw [partialLastExt_eq_of_mem_ball hN hyr, partialLastExt_eq_of_mem_ball hN hy]
    have hev : (v ∘ reflectLast hN) =ᶠ[𝓝 y] v :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hv_even z hz
    have hfd := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (eLast hN)) hev.fderiv_eq
    rw [fderiv_comp_reflectLast_eLast hN hv_cd hy] at hfd
    linarith
  have hc1 : ContinuousOn (fun y ↦ partialLastExt hN v (reflectLast hN y))
      (Metric.closedBall 0 1) :=
    hv_cont.comp (continuous_reflectLast hN).continuousOn
      fun y hy ↦ (reflectLast_mem_closedBall_iff hN).mpr hy
  have hc2 : ContinuousOn (fun y ↦ -partialLastExt hN v y) (Metric.closedBall 0 1) :=
    hv_cont.neg
  exact fun x hx ↦ eqOn_closedBall_of_ball' one_pos hc1 hc2 heq_ball hx

theorem partialLastExt_even_of_odd (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_odd : ∀ x ∈ Metric.ball 0 1, v (reflectLast hN x) = -v x)
    (hv_cont : ContinuousOn (partialLastExt hN v) (Metric.closedBall 0 1)) :
    ∀ x ∈ Metric.closedBall 0 1,
      partialLastExt hN v (reflectLast hN x) = partialLastExt hN v x := by
  have heq_ball : Set.EqOn (fun y ↦ partialLastExt hN v (reflectLast hN y))
      (partialLastExt hN v) (Metric.ball 0 1) := by
    intro y hy
    have hyr : reflectLast hN y ∈ Metric.ball 0 1 := (reflectLast_mem_ball_iff hN).mpr hy
    dsimp only
    rw [partialLastExt_eq_of_mem_ball hN hyr, partialLastExt_eq_of_mem_ball hN hy]
    have hev : (v ∘ reflectLast hN) =ᶠ[𝓝 y] (-v) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hv_odd z hz
    have hfd := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (eLast hN))
      (hev.fderiv_eq.trans (fderiv_neg (f := v) (x := y)))
    rw [fderiv_comp_reflectLast_eLast hN hv_cd hy, neg_apply] at hfd
    linarith
  have hc1 : ContinuousOn (fun y ↦ partialLastExt hN v (reflectLast hN y))
      (Metric.closedBall 0 1) :=
    hv_cont.comp (continuous_reflectLast hN).continuousOn
      fun y hy ↦ (reflectLast_mem_closedBall_iff hN).mpr hy
  exact fun x hx ↦ eqOn_closedBall_of_ball' one_pos hc1 hv_cont heq_ball hx

/-- Smooth division by $x_N$ on $\overline{B}$: $v(x)/x_N$ for $x_N \neq 0$, extended by
$\partial_{x_N} v(x)$ on $\{x_N = 0\}$. -/
def divLastCoord (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if lastCoord hN x = 0 then partialLastExt hN v x else v x / lastCoord hN x

theorem divLastCoord_def (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    divLastCoord hN v x =
      if lastCoord hN x = 0 then partialLastExt hN v x else v x / lastCoord hN x := by rfl

/-- Linear contraction sending $(x', x_N)$ to $(x', t x_N)$ as a continuous linear map. -/
def shrinkLastCLM (hN : 1 ≤ N) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
    (1 - t) • (lastCoordCLM hN).smulRight (eLast hN)

theorem shrinkLastCLM_def (hN : 1 ≤ N) (t : ℝ) :
    shrinkLastCLM hN t =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (1 - t) • (lastCoordCLM hN).smulRight (eLast hN) := by rfl

@[simp, grind =]
theorem shrinkLastCLM_apply (hN : 1 ≤ N) (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    shrinkLastCLM hN t x = equatorialJoin (equatorialProj x) (t * lastCoord hN x) := by
  rw [shrinkLastCLM_def, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, lastCoordCLM_apply]
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    equatorialJoin_def]
  change x i - (1 - t) * (lastCoord hN x * (eLast hN) i) =
    (if h : i.1 < N - 1 then (equatorialProj x) ⟨i.1, h⟩ else t * lastCoord hN x)
  by_cases hi : i = lastIdx hN
  · subst hi
    have hl : ¬ (lastIdx hN).1 < N - 1 := by rw [lastIdx_val]; omega
    split_ifs
    rw [eLast_apply_lastIdx, ← lastCoord_def hN x]
    ring
  · have hlt : i.1 < N - 1 := by
      have : i.1 ≠ (lastIdx hN).1 := fun h ↦ hi (Fin.ext h)
      rw [lastIdx_val] at this
      omega
    split_ifs
    rw [eLast_apply_ne hN hi, mul_zero, mul_zero, sub_zero, equatorialProj_def]

theorem shrinkLastCLM_single (hN : 1 ≤ N) (t : ℝ) (i : Fin N) :
    shrinkLastCLM hN t (EuclideanSpace.single i 1) =
      (if i = lastIdx hN then t else 1) • EuclideanSpace.single i 1 := by
  rw [shrinkLastCLM_def, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, lastCoordCLM_apply]
  by_cases hi : i = lastIdx hN
  · subst hi
    rw [lastCoord_single_lastIdx, eLast_def]
    simp only [↓reduceIte, one_smul]
    module
  · rw [lastCoord_single_ne hN hi, zero_smul, smul_zero, sub_zero]
    simp [hi]

private lemma continuous_shrinkLastCLM (hN : 1 ≤ N) :
    Continuous (shrinkLastCLM hN) := by
  have hfun : shrinkLastCLM hN = fun t ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (1 - t) • (lastCoordCLM hN).smulRight (eLast hN) := rfl
  rw [hfun]
  fun_prop

private lemma continuous_shrinkLastCLM_apply (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun t : ℝ ↦ shrinkLastCLM hN t x) :=
  (continuous_shrinkLastCLM hN).clm_apply continuous_const

private theorem shrinkLastCLM_mem_closedBall (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall 0 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shrinkLastCLM hN t x ∈ Metric.closedBall 0 1 := by
  rw [shrinkLastCLM_apply, equatorialJoin_mem_closedBall_iff hN zero_le_one, one_pow]
  have hnorm : ‖equatorialProj x‖ ^ 2 + lastCoord hN x ^ 2 ≤ 1 := by
    rw [← norm_sq_eq_equatorialProj_add_lastCoord hN]
    exact (sq_le_one_iff₀ (norm_nonneg x)).mpr (by simpa [mem_closedBall_zero_iff] using hx)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [sq_nonneg (lastCoord hN x)]

/-- **Fundamental-theorem integral representation of `divLastCoord`** valid on all of
`Metric.closedBall 0 1` including `{x_N = 0}` and `∂B`. -/
theorem divLastCoord_eq_integral (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : ContinuousOn (partialLastExt hN v) (Metric.closedBall 0 1))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    divLastCoord hN v x =
      ∫ t in (0 : ℝ)..1, partialLastExt hN v (shrinkLastCLM hN t x) := by
  rw [divLastCoord_def]
  split_ifs with h0
  · have hconst : ∀ t : ℝ, shrinkLastCLM hN t x = x := fun t ↦ by
      rw [shrinkLastCLM_apply, h0, mul_zero, ← h0, equatorialJoin_equatorialProj_lastCoord]
    simp_rw [hconst]
    simp
  · set a : ℝ := lastCoord hN x
    let φ : ℝ → ℝ := fun t ↦ v (equatorialJoin (equatorialProj x) (t * a))
    have hmaps : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        equatorialJoin (equatorialProj x) (t * a) ∈ Metric.closedBall 0 1 := fun t ht ↦ by
      simpa [shrinkLastCLM_apply] using shrinkLastCLM_mem_closedBall hN hx ht
    have hmaps_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        equatorialJoin (equatorialProj x) (t * a) ∈ Metric.ball 0 1 := fun t ht ↦ by
      rw [equatorialJoin_mem_ball_iff hN zero_lt_one, one_pow]
      have hnorm : ‖equatorialProj x‖ ^ 2 + a ^ 2 ≤ 1 := by
        rw [← norm_sq_eq_equatorialProj_add_lastCoord hN]
        exact (sq_le_one_iff₀ (norm_nonneg x)).mpr (by simpa [mem_closedBall_zero_iff] using hx)
      have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero h0
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      hv_cont.comp (continuous_equatorialJoin.comp (continuous_const.prodMk
        (continuous_id.mul continuous_const))).continuousOn hmaps
    have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ (a * partialLastExt hN v (equatorialJoin (equatorialProj x) (t * a))) t := by
      intro t ht
      have hy : equatorialJoin (equatorialProj x) (t * a) ∈ Metric.ball 0 1 := hmaps_open t ht
      have hv_diff : DifferentiableAt ℝ v (equatorialJoin (equatorialProj x) (t * a)) :=
        (hv_cd.differentiableOn one_ne_zero _ hy).differentiableAt (isOpen_ball.mem_nhds hy)
      have hpair : HasDerivAt (fun s : ℝ ↦ (equatorialProj x, s * a)) (0, a) t :=
        HasDerivAt.prodMk (hasDerivAt_const t (equatorialProj x))
          (by simpa using (hasDerivAt_id t).mul_const a)
      have hline : HasDerivAt (fun s ↦ equatorialJoin (equatorialProj x) (s * a))
          (equatorialJoin (0 : EuclideanSpace ℝ (Fin (N - 1))) a) t := by
        have hcomp := (equatorialJoinCLM (N := N)).hasFDerivAt.comp_hasDerivAt t hpair
        simpa [Function.comp_def, equatorialJoinCLM_apply] using hcomp
      have hfd : HasDerivAt φ
          ((fderiv ℝ v (equatorialJoin (equatorialProj x) (t * a)))
            (equatorialJoin (0 : EuclideanSpace ℝ (Fin (N - 1))) a)) t :=
        hv_diff.hasFDerivAt.comp_hasDerivAt t hline
      have he1 : equatorialJoin (0 : EuclideanSpace ℝ (Fin (N - 1))) (1 : ℝ) = eLast hN := by
        refine PiLp.ext fun i ↦ ?_
        rw [equatorialJoin_def]
        by_cases hi : i = lastIdx hN
        · subst hi
          have hl : ¬ (lastIdx hN).1 < N - 1 := by rw [lastIdx_val]; omega
          change (if h : (lastIdx hN).1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨_, h⟩
            else (1 : ℝ)) = eLast hN (lastIdx hN)
          rw [show (if h : (lastIdx hN).1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨_, h⟩
            else (1 : ℝ)) = (1 : ℝ) from by split_ifs; rfl, eLast_apply_lastIdx]
        · have hlt : i.1 < N - 1 := by
            have : i.1 ≠ (lastIdx hN).1 := fun h ↦ hi (Fin.ext h)
            rw [lastIdx_val] at this; omega
          change (if h : i.1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨i.1, h⟩
            else (1 : ℝ)) = eLast hN i
          rw [show (if h : i.1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨i.1, h⟩
            else (1 : ℝ)) = (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨i.1, hlt⟩ from by
              split_ifs; rfl, eLast_apply_ne hN hi]
          rfl
      have hvec : equatorialJoin (0 : EuclideanSpace ℝ (Fin (N - 1))) a = a • eLast hN := by
        have ha0 : equatorialJoin (a • (0 : EuclideanSpace ℝ (Fin (N - 1)))) (a * 1) =
            equatorialJoin (0 : EuclideanSpace ℝ (Fin (N - 1))) a := by simp
        rw [← ha0, equatorialJoin_smul, he1]
      rw [hvec, map_smul, smul_eq_mul, ← partialLastExt_eq_of_mem_ball hN hy] at hfd
      exact hfd
    have hint_cont : ContinuousOn
        (fun t : ℝ ↦ a * partialLastExt hN v (equatorialJoin (equatorialProj x) (t * a)))
        (Set.Icc 0 1) :=
      continuousOn_const.mul (hv_ext.comp (continuous_equatorialJoin.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const))).continuousOn hmaps)
    have hftc : ∫ t in (0 : ℝ)..1,
        a * partialLastExt hN v (equatorialJoin (equatorialProj x) (t * a)) = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont
        (fun t ht ↦ hφ_deriv t ht)
        (hint_cont.intervalIntegrable_of_Icc zero_le_one)
    have hφ0 : φ 0 = 0 := by
      refine hv_eq _ (hmaps 0 (left_mem_Icc.mpr zero_le_one)) ?_
      simp [lastCoord_equatorialJoin]
    have hφ1 : φ 1 = v x := by
      simp [φ, one_mul, a, equatorialJoin_equatorialProj_lastCoord]
    rw [hφ0, hφ1, sub_zero, intervalIntegral.integral_const_mul, mul_comm] at hftc
    simp_rw [shrinkLastCLM_apply]
    exact (eq_div_of_mul_eq h0 hftc).symm

private lemma integrable_comap_Icc {F : Type*} [NormedAddCommGroup F]
    {φ : ℝ → F} (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    MeasureTheory.Integrable (fun t : Set.Icc (0 : ℝ) 1 ↦ φ t.1)
      (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume) := by
  have h1 : MeasureTheory.Integrable φ
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hφ.integrableOn_compact isCompact_Icc
  rw [← map_comap_subtype_coe measurableSet_Icc] at h1
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff.mp h1

private theorem contDiffOn_shrinkIntegral (hN : 1 ≤ N) (k : ℕ) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.Icc 0 1)) {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ k G (Metric.closedBall 0 1)) :
    ContDiffOn ℝ k (fun x ↦ ∫ t in (0 : ℝ)..1, φ t * G (shrinkLastCLM hN t x))
      (Metric.closedBall 0 1) := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  let W : Set (EuclideanSpace ℝ (Fin N) × ℝ) := S ×ˢ Set.Icc (0 : ℝ) 1
  have hW : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_closedBall one_pos).prod (uniqueDiffOn_Icc zero_lt_one)
  have hΦ : ContDiff ℝ ω (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ shrinkLastCLM hN p.2 p.1) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ shrinkLastCLM hN p.2 p.1) =
        fun p ↦ p.1 - ((1 - p.2) * lastCoordCLM hN p.1) • eLast hN := by
      ext p; simp [shrinkLastCLM, mul_smul]
    rw [hfun]
    exact contDiff_fst.sub (((contDiff_const.sub contDiff_snd).mul
      ((lastCoordCLM hN).contDiff.comp contDiff_fst)).smul contDiff_const)
  have hF : ContDiffOn ℝ ((k : ℕ) : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ G (shrinkLastCLM hN p.2 p.1)) W :=
    (hG.of_le (by simp)).comp ((hΦ.of_le le_top).contDiffOn (s := W)) fun p hp ↦
      shrinkLastCLM_mem_closedBall hN hp.1 hp.2
  have hreg :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).contDiffOn_integral_smul_of_contDiffOn
      (μ := MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
      (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (g := fun t : Set.Icc (0 : ℝ) 1 ↦ φ t.1)
      (integrable_comap_Icc hφ) continuous_subtype_val (uniqueDiffOn_closedBall one_pos) hW hF
      (fun x hx t ↦ ⟨hx, t.2⟩)
  refine hreg.congr fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_subtype_comap measurableSet_Icc]
  rfl

private theorem fderivWithin_shrinkIntegral (hN : 1 ≤ N) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.Icc 0 1)) {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ 1 G (Metric.closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) (i : Fin N) :
    fderivWithin ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, φ t * G (shrinkLastCLM hN t y))
        (Metric.closedBall 0 1) x (EuclideanSpace.single i 1) =
      ∫ t in (0 : ℝ)..1, (φ t * (if i = lastIdx hN then t else 1)) *
        fderivWithin ℝ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x)
          (EuclideanSpace.single i 1) := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  let W : Set (EuclideanSpace ℝ (Fin N) × ℝ) := S ×ˢ Set.Icc (0 : ℝ) 1
  let μ : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  have hW : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_closedBall one_pos).prod (uniqueDiffOn_Icc zero_lt_one)
  have hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ shrinkLastCLM hN p.2 p.1) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ shrinkLastCLM hN p.2 p.1) =
        fun p ↦ p.1 - ((1 - p.2) * lastCoordCLM hN p.1) • eLast hN := by
      ext p; simp [shrinkLastCLM, mul_smul]
    rw [hfun]
    exact contDiff_fst.sub (((contDiff_const.sub contDiff_snd).mul
      ((lastCoordCLM hN).contDiff.comp contDiff_fst)).smul contDiff_const)
  have hF : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ G (shrinkLastCLM hN p.2 p.1)) W :=
    hG.comp (hΦ.contDiffOn (s := W)) fun p hp ↦ shrinkLastCLM_mem_closedBall hN hp.1 hp.2
  have hderiv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
    ).hasFDerivWithinAt_integral_smul_of_contDiffOn (μ := μ)
    (ι := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
    (g := fun t : Set.Icc (0 : ℝ) 1 ↦ φ t.1)
    (integrable_comap_Icc hφ) continuous_subtype_val hW hF (fun y hy t ↦ ⟨hy, t.2⟩) hx
    (uniqueDiffOn_closedBall one_pos x hx)
  have hfun_eq : (fun y ↦ ∫ t in (0 : ℝ)..1, φ t * G (shrinkLastCLM hN t y)) =
      (fun y ↦ ∫ t : Set.Icc (0 : ℝ) 1, φ t.1 • G (shrinkLastCLM hN t.1 y) ∂μ) := by
    funext y
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_subtype_comap measurableSet_Icc]
    rfl
  rw [hfun_eq, hderiv.fderivWithin (uniqueDiffOn_closedBall one_pos x hx)]
  have hcomp_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fderivWithin ℝ (fun y ↦ G (shrinkLastCLM hN t y)) S x =
        (fderivWithin ℝ G S (shrinkLastCLM hN t x)).comp (shrinkLastCLM hN t) := by
    intro t ht
    have hcomp : HasFDerivWithinAt (fun y ↦ G (shrinkLastCLM hN t y))
        ((fderivWithin ℝ G S (shrinkLastCLM hN t x)).comp (shrinkLastCLM hN t)) S x :=
      (hG.differentiableOn one_ne_zero _
        (shrinkLastCLM_mem_closedBall hN hx ht)).hasFDerivWithinAt.comp x
        (shrinkLastCLM hN t).hasFDerivAt.hasFDerivWithinAt
        fun y hy ↦ shrinkLastCLM_mem_closedBall hN hy ht
    exact hcomp.fderivWithin (uniqueDiffOn_closedBall one_pos x hx)
  have hint_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      (φ t.1 • fderivWithin ℝ (fun y ↦ G (shrinkLastCLM hN t.1 y)) S x)
          (EuclideanSpace.single i 1) =
        (φ t.1 * (if i = lastIdx hN then t.1 else 1)) *
          fderivWithin ℝ G S (shrinkLastCLM hN t.1 x) (EuclideanSpace.single i 1) := by
    intro t
    rw [hcomp_t t.1 t.2, smul_apply, ContinuousLinearMap.comp_apply,
      shrinkLastCLM_single hN t.1 i, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hintegrable : MeasureTheory.Integrable
      (fun t : Set.Icc (0 : ℝ) 1 ↦
        φ t.1 • fderivWithin ℝ (fun y ↦ G (shrinkLastCLM hN t.1 y)) S x) μ := by
    have hcont_t : ContinuousOn (fun t : ℝ ↦
        φ t • ((fderivWithin ℝ G S (shrinkLastCLM hN t x)).comp (shrinkLastCLM hN t)))
        (Set.Icc 0 1) := by
      refine hφ.smul ?_
      have hc1 : ContinuousOn (fun t : ℝ ↦ fderivWithin ℝ G S (shrinkLastCLM hN t x))
          (Set.Icc 0 1) :=
        (hG.continuousOn_fderivWithin (uniqueDiffOn_closedBall one_pos) le_rfl).comp
          (continuous_shrinkLastCLM_apply hN x).continuousOn
          fun t ht ↦ shrinkLastCLM_mem_closedBall hN hx ht
      exact hc1.clm_comp (continuous_shrinkLastCLM hN).continuousOn
    exact (integrable_comap_Icc hcont_t).congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [hcomp_t t.1 t.2])
  have hclm_int : (∫ t : Set.Icc (0 : ℝ) 1,
        φ t.1 • fderivWithin ℝ (fun y ↦ G (shrinkLastCLM hN t.1 y)) S x ∂μ)
      (EuclideanSpace.single i 1) =
      ∫ t : Set.Icc (0 : ℝ) 1,
        (φ t.1 • fderivWithin ℝ (fun y ↦ G (shrinkLastCLM hN t.1 y)) S x)
          (EuclideanSpace.single i 1) ∂μ :=
    ContinuousLinearMap.integral_apply hintegrable (EuclideanSpace.single i 1)
  rw [hclm_int]
  simp_rw [hint_eq]
  rw [MeasureTheory.integral_subtype_comap measurableSet_Icc (fun t : ℝ ↦
      (φ t * (if i = lastIdx hN then t else 1)) *
        fderivWithin ℝ G S (shrinkLastCLM hN t x) (EuclideanSpace.single i 1)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Vertical segment average $x \mapsto \int_0^1 G(x', t x_N)\,dt$ on $\overline{B}$. -/
def shrinkLastAvg (hN : 1 ≤ N) (G : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ t in (0 : ℝ)..1, G (shrinkLastCLM hN t x)

theorem shrinkLastAvg_def (hN : 1 ≤ N) (G : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    shrinkLastAvg hN G x = ∫ t in (0 : ℝ)..1, G (shrinkLastCLM hN t x) := by rfl

/-- **Smoothness of `shrinkLastAvg` on $\overline{B}$:** if $G \in C^k(\overline{B})$, then
$x \mapsto \int_0^1 G(x', t x_N)\,dt$ belongs to $C^k(\overline{B})$. -/
theorem contDiffOn_shrinkLastAvg (hN : 1 ≤ N) (k : ℕ) {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ k G (Metric.closedBall 0 1)) :
    ContDiffOn ℝ k (shrinkLastAvg hN G) (Metric.closedBall 0 1) := by
  refine (contDiffOn_shrinkIntegral hN k (fun _ ↦ 1) continuousOn_const hG).congr fun x _ ↦ ?_
  simp only [one_mul, shrinkLastAvg_def]

/-- **Derivative integral formula for `shrinkLastAvg`:** for $|\gamma| \le k$,
$D^\gamma(\text{shrinkLastAvg } G)(x) = \int_0^1 t^{\gamma_N} D^\gamma G(x', t x_N)\,dt$. -/
theorem multiDerivWithin_shrinkLastAvg_eq_integral (hN : 1 ≤ N) (k : ℕ)
    {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ k G (Metric.closedBall 0 1))
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1) x =
      ∫ t in (0 : ℝ)..1, t ^ γ (lastIdx hN) *
        multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x) := by
  have hind : ∀ m : ℕ, m ≤ k → ∀ γ' : Fin N → ℕ, multiOrder γ' = m →
      ∀ x ∈ Metric.closedBall 0 1,
        multiDerivWithin γ' (shrinkLastAvg hN G) (Metric.closedBall 0 1) x =
          ∫ t in (0 : ℝ)..1, t ^ γ' (lastIdx hN) *
            multiDerivWithin γ' G (Metric.closedBall 0 1) (shrinkLastCLM hN t x) := by
    intro m
    induction m with
    | zero =>
      intro _ γ' hγ' x _
      have hγ0 : γ' = 0 := by
        ext i; exact Finset.sum_eq_zero_iff.mp (by simpa [multiOrder_def] using hγ') i
          (Finset.mem_univ i)
      subst hγ0
      simp [shrinkLastAvg_def]
    | succ m ih =>
      intro hm γ' hγ' x hx
      have hex : ∃ i : Fin N, 0 < γ' i := by
        by_contra! h
        have hz : multiOrder γ' = 0 := by
          rw [multiOrder_def]
          exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
        omega
      obtain ⟨i, hi⟩ := hex
      let γ₀ : Fin N → ℕ := Function.update γ' i (γ' i - 1)
      have hsplit : γ' = γ₀ + Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [γ₀]; omega
        · simp [γ₀, hj]
      have hord₀ : multiOrder γ₀ = m := by
        have := congrArg multiOrder hsplit
        rw [multiOrder_add, multiOrder_single, hγ'] at this
        omega
      have havg_cd : ContDiffOn ℝ (multiOrder γ₀ + 1) (shrinkLastAvg hN G)
          (Metric.closedBall 0 1) :=
        (contDiffOn_shrinkLastAvg hN k hG).of_le
          (by exact_mod_cast (by omega : multiOrder γ₀ + 1 ≤ k))
      have hext_cd : ContDiffOn ℝ (multiOrder γ₀ + 1) G (Metric.closedBall 0 1) :=
        hG.of_le (by exact_mod_cast (by omega : multiOrder γ₀ + 1 ≤ k))
      have hG_cd : ContDiffOn ℝ 1
          (multiDerivWithin γ₀ G (Metric.closedBall 0 1)) (Metric.closedBall 0 1) := by
        have h1 : (multiOrder γ₀ : ℕ∞ω) + 1 ≤ k := by
          exact_mod_cast (by omega : multiOrder γ₀ + 1 ≤ k)
        have hcd : ContDiffOn ℝ 1
            (iteratedFDerivWithin ℝ (multiOrder γ₀) G (Metric.closedBall 0 1))
            (Metric.closedBall 0 1) := fun y hy ↦
          (hG y hy).iteratedFDerivWithin_right (uniqueDiffOn_closedBall one_pos)
            (i := multiOrder γ₀) (m := 1) (by rwa [add_comm]) hy
        exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
          (multiIndexTuple γ₀)).contDiff.comp_contDiffOn hcd).congr fun _ _ ↦ by
          rw [multiDerivWithin_def]; rfl
      have hcongr : Set.EqOn
          (multiDerivWithin γ₀ (shrinkLastAvg hN G) (Metric.closedBall 0 1))
          (fun y ↦ ∫ t in (0 : ℝ)..1, t ^ γ₀ (lastIdx hN) *
            multiDerivWithin γ₀ G (Metric.closedBall 0 1) (shrinkLastCLM hN t y))
          (Metric.closedBall 0 1) := fun y hy ↦ ih (by omega) γ₀ hord₀ y hy
      rw [hsplit, multiDerivWithin_closedBall_add_single γ₀ i one_pos havg_cd hx,
        fderivWithin_congr' hcongr hx,
        fderivWithin_shrinkIntegral hN (fun t : ℝ ↦ t ^ γ₀ (lastIdx hN))
          ((continuous_id.pow _).continuousOn) hG_cd hx i]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have ht' : shrinkLastCLM hN t x ∈ Metric.closedBall 0 1 :=
        shrinkLastCLM_mem_closedBall hN hx ht
      rw [← multiDerivWithin_closedBall_add_single γ₀ i one_pos hext_cd ht']
      by_cases hil : i = lastIdx hN
      · subst hil
        simp only [↓reduceIte]
        have hpow : (γ₀ + (Pi.single (lastIdx hN) 1 : Fin N → ℕ)) (lastIdx hN) =
            γ₀ (lastIdx hN) + 1 := by simp
        rw [hpow, pow_succ]
      · have hpow : (γ₀ + (Pi.single i 1 : Fin N → ℕ)) (lastIdx hN) = γ₀ (lastIdx hN) := by
          rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hil), add_zero]
        simp only [hil, ↓reduceIte, mul_one, hpow]
  exact hind (multiOrder γ) hγ γ rfl x hx

theorem abs_multiDerivWithin_shrinkLastAvg_le (hN : 1 ≤ N) (k : ℕ)
    {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ k G (Metric.closedBall 0 1))
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k) {M : ℝ}
    (hbound : ∀ y ∈ Metric.closedBall 0 1,
      |multiDerivWithin γ G (Metric.closedBall 0 1) y| ≤ M)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    |multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1) x| ≤ M := by
  rw [multiDerivWithin_shrinkLastAvg_eq_integral hN k hG hγ hx]
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖t ^ γ (lastIdx hN) *
        multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x)‖ ≤ M := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    have hp : t ^ γ (lastIdx hN) ≤ 1 := pow_le_one₀ ht.1 ht.2
    have hm := hbound _ (shrinkLastCLM_mem_closedBall hN hx ht)
    nlinarith [pow_nonneg ht.1 (γ (lastIdx hN)),
      abs_nonneg (multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x))]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M) fun t ht ↦ hle t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩)
  simpa [Real.norm_eq_abs] using hnorm

theorem holderOnWith_multiDerivWithin_shrinkLastAvg (hN : 1 ≤ N) (k : ℕ) (α : ℝ≥0)
    {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hG : ContDiffOn ℝ k G (Metric.closedBall 0 1))
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k) {K : ℝ≥0}
    (hH : HolderOnWith K α (multiDerivWithin γ G (Metric.closedBall 0 1))
      (Metric.closedBall 0 1)) :
    HolderOnWith K α (multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1))
      (Metric.closedBall 0 1) := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have hdist : dist (multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1) x)
      (multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1) y) ≤
      (K : ℝ) * dist x y ^ (α : ℝ) := by
    rw [Real.dist_eq,
      multiDerivWithin_shrinkLastAvg_eq_integral hN k hG hγ hx,
      multiDerivWithin_shrinkLastAvg_eq_integral hN k hG hγ hy]
    have hcont_f : ContinuousOn (fun t : ℝ ↦ t ^ γ (lastIdx hN) *
        multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x))
        (Set.Icc 0 1) :=
      (continuous_id.pow _).continuousOn.mul
        ((continuousOn_multiDerivWithin γ hγ one_pos hG).comp
          (continuous_shrinkLastCLM_apply hN x).continuousOn
          fun t ht ↦ shrinkLastCLM_mem_closedBall hN hx ht)
    have hcont_g : ContinuousOn (fun t : ℝ ↦ t ^ γ (lastIdx hN) *
        multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t y))
        (Set.Icc 0 1) :=
      (continuous_id.pow _).continuousOn.mul
        ((continuousOn_multiDerivWithin γ hγ one_pos hG).comp
          (continuous_shrinkLastCLM_apply hN y).continuousOn
          fun t ht ↦ shrinkLastCLM_mem_closedBall hN hy ht)
    rw [← intervalIntegral.integral_sub
      (hcont_f.intervalIntegrable_of_Icc zero_le_one)
      (hcont_g.intervalIntegrable_of_Icc zero_le_one)]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖t ^ γ (lastIdx hN) *
            multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x) -
          t ^ γ (lastIdx hN) *
            multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t y)‖ ≤
          (K : ℝ) * dist x y ^ (α : ℝ) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hx' : shrinkLastCLM hN t x ∈ Metric.closedBall 0 1 :=
        shrinkLastCLM_mem_closedBall hN hx ht'
      have hy' : shrinkLastCLM hN t y ∈ Metric.closedBall 0 1 :=
        shrinkLastCLM_mem_closedBall hN hy ht'
      have hpow : t ^ γ (lastIdx hN) ≤ 1 := pow_le_one₀ ht'.1 ht'.2
      have hshrink_dist : dist (shrinkLastCLM hN t x) (shrinkLastCLM hN t y) ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, shrinkLastCLM_apply]
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_equatorialJoin hN,
          norm_sq_eq_equatorialProj_add_lastCoord hN (x - y)]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht'.1, ht'.2]
        have hmul : (t * lastCoord hN (x - y)) ^ 2 ≤ lastCoord hN (x - y) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (lastCoord hN (x - y))]
        linarith
      have hH_pt := hH.dist_le hx' hy'
      have hrpow : dist (shrinkLastCLM hN t x) (shrinkLastCLM hN t y) ^ (α : ℝ) ≤
          dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hshrink_dist α.coe_nonneg
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht'.1 _)]
      calc t ^ γ (lastIdx hN) *
              |multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t x) -
                multiDerivWithin γ G (Metric.closedBall 0 1) (shrinkLastCLM hN t y)|
          ≤ 1 * ((K : ℝ) * dist (shrinkLastCLM hN t x) (shrinkLastCLM hN t y) ^ (α : ℝ)) :=
            mul_le_mul hpow (by simpa [Real.dist_eq] using hH_pt) (abs_nonneg _) zero_le_one
        _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hrpow K.coe_nonneg
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (K : ℝ) * dist x y ^ (α : ℝ)) hle).trans_eq (by simp)
  calc ENNReal.ofReal (dist (multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1) x)
        (multiDerivWithin γ (shrinkLastAvg hN G) (Metric.closedBall 0 1) y))
      ≤ ENNReal.ofReal ((K : ℝ) * dist x y ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hdist
    _ = ↑K * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

/-- **Smoothness of odd division by $x_N$ on $\overline{B}$:** if $v$ vanishes on $\{x_N = 0\}$,
is $C^1$ on $B$, continuous on $\overline{B}$, and $\partial_{x_N} v \in C^k(\overline{B})$,
then $v / x_N \in C^k(\overline{B})$. -/
theorem contDiffOn_divLastCoord (hN : 1 ≤ N) (k : ℕ) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : ContDiffOn ℝ k (partialLastExt hN v) (Metric.closedBall 0 1))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    ContDiffOn ℝ k (divLastCoord hN v) (Metric.closedBall 0 1) :=
  (contDiffOn_shrinkLastAvg hN k hv_ext).congr fun _ hx ↦
    divLastCoord_eq_integral hN hv_cont hv_cd1 hv_ext.continuousOn hv_eq hx

/-- **Derivative integral formula for `divLastCoord`:** for $|\gamma| \le k$,
$D^\gamma(v/x_N)(x) = \int_0^1 t^{\gamma_N} D^\gamma(\partial_{x_N} v)(x', t x_N)\,dt$. -/
theorem multiDerivWithin_divLastCoord_eq_integral (hN : 1 ≤ N) (k : ℕ)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : ContDiffOn ℝ k (partialLastExt hN v) (Metric.closedBall 0 1))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    multiDerivWithin γ (divLastCoord hN v) (Metric.closedBall 0 1) x =
      ∫ t in (0 : ℝ)..1, t ^ γ (lastIdx hN) *
        multiDerivWithin γ (partialLastExt hN v) (Metric.closedBall 0 1)
          (shrinkLastCLM hN t x) := by
  have heq : Set.EqOn (divLastCoord hN v) (shrinkLastAvg hN (partialLastExt hN v))
      (Metric.closedBall 0 1) := fun _ hy ↦
    divLastCoord_eq_integral hN hv_cont hv_cd1 hv_ext.continuousOn hv_eq hy
  rw [multiDerivWithin_congr γ heq hx]
  exact multiDerivWithin_shrinkLastAvg_eq_integral hN k hv_ext hγ hx

theorem abs_multiDerivWithin_divLastCoord_le (hN : 1 ≤ N) (k : ℕ)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : ContDiffOn ℝ k (partialLastExt hN v) (Metric.closedBall 0 1))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k) {M : ℝ}
    (hbound : ∀ y ∈ Metric.closedBall 0 1,
      |multiDerivWithin γ (partialLastExt hN v) (Metric.closedBall 0 1) y| ≤ M)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    |multiDerivWithin γ (divLastCoord hN v) (Metric.closedBall 0 1) x| ≤ M := by
  have heq : Set.EqOn (divLastCoord hN v) (shrinkLastAvg hN (partialLastExt hN v))
      (Metric.closedBall 0 1) := fun _ hy ↦
    divLastCoord_eq_integral hN hv_cont hv_cd1 hv_ext.continuousOn hv_eq hy
  rw [multiDerivWithin_congr γ heq hx]
  exact abs_multiDerivWithin_shrinkLastAvg_le hN k hv_ext hγ hbound hx

theorem holderOnWith_multiDerivWithin_divLastCoord (hN : 1 ≤ N) (k : ℕ) (α : ℝ≥0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : ContDiffOn ℝ k (partialLastExt hN v) (Metric.closedBall 0 1))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {γ : Fin N → ℕ} (hγ : multiOrder γ ≤ k) {K : ℝ≥0}
    (hH : HolderOnWith K α (multiDerivWithin γ (partialLastExt hN v) (Metric.closedBall 0 1))
      (Metric.closedBall 0 1)) :
    HolderOnWith K α (multiDerivWithin γ (divLastCoord hN v) (Metric.closedBall 0 1))
      (Metric.closedBall 0 1) := by
  have heq : Set.EqOn (divLastCoord hN v) (shrinkLastAvg hN (partialLastExt hN v))
      (Metric.closedBall 0 1) := fun _ hy ↦
    divLastCoord_eq_integral hN hv_cont hv_cd1 hv_ext.continuousOn hv_eq hy
  have hHavg := holderOnWith_multiDerivWithin_shrinkLastAvg hN k α hv_ext hγ hH
  intro x hx y hy
  rw [multiDerivWithin_congr γ heq hx, multiDerivWithin_congr γ heq hy]
  exact hHavg x hx y hy

/-- Nontriviality witness for `partialLastExt`: $\partial_{x_N} x_N = 1$ on $\overline{B}$. -/
theorem partialLastExt_heightPotential (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall 0 1) :
    partialLastExt hN (heightPotential hN) x = 1 := by
  rw [partialLastExt_eq_of_differentiableAt hN hx
    (hasFDerivAt_heightPotential hN x).differentiableAt,
    fderiv_heightPotential hN x, lastCoordCLM_apply, lastCoord_eLast hN]

/-- Nontriviality witness for `divLastCoord`: dividing $x_N$ by $x_N$ gives $1$ on all of
$\overline{B}$, including the equator $\{x_N = 0\}$. -/
theorem divLastCoord_heightPotential (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall 0 1) :
    divLastCoord hN (heightPotential hN) x = 1 := by
  rw [divLastCoord_def]
  split_ifs with h0
  · exact partialLastExt_heightPotential hN hx
  · rw [heightPotential_apply, div_self h0]

end Papers.arxiv_2212_00413
