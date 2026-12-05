module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Papers.arxiv_2211_16695.Defs

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frequency-Group Calculus and Uniform-Limit Helpers (`arXiv:2211.16695v1`)

Reusable helpers for `FreqGrid` integrals, extended `(0, ∞)` frequency partitions including the
semi-infinite tail group `Fin.last G`, parametric differentiation under frequency-group integrals,
and uniform-convergence interchange of limits and derivatives.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport
open scoped InnerProductSpace Topology

/-! ### 1. Basic `FreqGrid` integral and Planck group lemmas -/

/-- Strictly increasing group endpoints give `grid.lo g < grid.hi g`. -/
theorem FreqGrid.lo_lt_hi {G : ℕ} (grid : FreqGrid G) (g : Fin G) : grid.lo g < grid.hi g := by
  rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact grid.strictMono g.castSucc_lt_succ

/-- Weak inequality `grid.lo g ≤ grid.hi g`. -/
theorem FreqGrid.lo_le_hi {G : ℕ} (grid : FreqGrid G) (g : Fin G) : grid.lo g ≤ grid.hi g :=
  (grid.lo_lt_hi g).le

/-- Congruence for `FreqGrid.groupInt` on `uIcc (grid.lo g) (grid.hi g)`. -/
theorem FreqGrid.groupInt_congr {G : ℕ} (grid : FreqGrid G) (g : Fin G) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ ν ∈ uIcc (grid.lo g) (grid.hi g), f₁ ν = f₂ ν) :
    grid.groupInt g f₁ = grid.groupInt g f₂ := by
  rw [FreqGrid.groupInt_def, FreqGrid.groupInt_def]; exact intervalIntegral.integral_congr h

/-- Additivity of `FreqGrid.groupInt`. -/
theorem FreqGrid.groupInt_add {G : ℕ} (grid : FreqGrid G) (g : Fin G) {f₁ f₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable f₁ volume (grid.lo g) (grid.hi g))
    (h₂ : IntervalIntegrable f₂ volume (grid.lo g) (grid.hi g)) :
    grid.groupInt g (fun ν ↦ f₁ ν + f₂ ν) = grid.groupInt g f₁ + grid.groupInt g f₂ := by
  simp_rw [FreqGrid.groupInt_def]; exact intervalIntegral.integral_add h₁ h₂

/-- Subtraction linearity of `FreqGrid.groupInt`. -/
theorem FreqGrid.groupInt_sub {G : ℕ} (grid : FreqGrid G) (g : Fin G) {f₁ f₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable f₁ volume (grid.lo g) (grid.hi g))
    (h₂ : IntervalIntegrable f₂ volume (grid.lo g) (grid.hi g)) :
    grid.groupInt g (fun ν ↦ f₁ ν - f₂ ν) = grid.groupInt g f₁ - grid.groupInt g f₂ := by
  simp_rw [FreqGrid.groupInt_def]; exact intervalIntegral.integral_sub h₁ h₂

/-- Left scalar multiplication for `FreqGrid.groupInt`. -/
theorem FreqGrid.groupInt_const_mul {G : ℕ} (grid : FreqGrid G) (g : Fin G) (c : ℝ)
    (f : ℝ → ℝ) : grid.groupInt g (fun ν ↦ c * f ν) = c * grid.groupInt g f := by
  simp_rw [FreqGrid.groupInt_def]; exact intervalIntegral.integral_const_mul c f

/-- Right scalar multiplication for `FreqGrid.groupInt`. -/
theorem FreqGrid.groupInt_mul_const {G : ℕ} (grid : FreqGrid G) (g : Fin G) (c : ℝ)
    (f : ℝ → ℝ) : grid.groupInt g (fun ν ↦ f ν * c) = grid.groupInt g f * c := by
  simp_rw [FreqGrid.groupInt_def]; exact intervalIntegral.integral_mul_const c f

/-- Any `Ioi 0`-integrable function is interval-integrable on every group. -/
theorem FreqGrid.intervalIntegrable_of_integrableOn_Ioi {G : ℕ} (grid : FreqGrid G)
    (g : Fin G) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    IntervalIntegrable f volume (grid.lo g) (grid.hi g) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (grid.lo_le_hi g)]
  exact hf.mono_set fun _ hν ↦ lt_of_le_of_lt (grid.lo_nonneg g) hν.1

/-- Dimensionless Planck distribution is interval-integrable on every frequency group. -/
theorem FreqGrid.intervalIntegrable_dimensionlessPlanck {G : ℕ} (grid : FreqGrid G)
    (g : Fin G) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun ν ↦ dimensionlessPlanck ν T) volume (grid.lo g) (grid.hi g) :=
  grid.intervalIntegrable_of_integrableOn_Ioi g (integrableOn_dimensionlessPlanck hT)

/-- Dimensionless Planck temperature derivative is interval-integrable on every group. -/
theorem FreqGrid.intervalIntegrable_dimensionlessPlanckDerivT {G : ℕ} (grid : FreqGrid G)
    (g : Fin G) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun ν ↦ dimensionlessPlanckDerivT ν T) volume (grid.lo g) (grid.hi g) :=
  grid.intervalIntegrable_of_integrableOn_Ioi g (integrableOn_dimensionlessPlanckDerivT hT)

/-- Positivity of `FreqGrid.groupInt` for strictly positive functions on `(lo g, hi g)`. -/
theorem FreqGrid.groupInt_pos_of_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (grid.lo g) (grid.hi g))
    (hf_pos : ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < f ν) : 0 < grid.groupInt g f := by
  rw [FreqGrid.groupInt_def]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hf_int hf_pos (grid.lo_lt_hi g)

/-- Every group-integrated Planck distribution is strictly positive for `T > 0`. -/
theorem FreqGrid.groupPlanck_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ} (hT : 0 < T) :
    0 < grid.groupPlanck g T := by
  rw [FreqGrid.groupPlanck_def]
  exact grid.groupInt_pos_of_pos g (grid.intervalIntegrable_dimensionlessPlanck g hT)
    fun _ hν ↦ dimensionlessPlanck_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT

/-- Every group-integrated Planck temperature derivative is strictly positive for `T > 0`. -/
theorem FreqGrid.groupPlanckDerivT_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ}
    (hT : 0 < T) : 0 < grid.groupPlanckDerivT g T := by
  rw [FreqGrid.groupPlanckDerivT_def]
  exact grid.groupInt_pos_of_pos g (grid.intervalIntegrable_dimensionlessPlanckDerivT g hT)
    fun _ hν ↦ dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT

private lemma dimensionlessPlanckDerivT_le_nine_mul {ν T T₀ : ℝ}
    (hν : 0 < ν) (hT₀ : 0 < T₀) (hT : T ∈ Metric.ball T₀ (T₀ / 2)) :
    dimensionlessPlanckDerivT ν T ≤ 9 * dimensionlessPlanckDerivT ν (3 * T₀ / 2) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hT
  have hTpos : 0 < T := by linarith
  have hT'pos : 0 < 3 * T₀ / 2 := by positivity
  let a := Real.exp (ν / (3 * T₀ / 2)); let b := Real.exp (ν / T)
  have ha1 : 1 < a := Real.one_lt_exp_iff.mpr (div_pos hν hT'pos)
  have hab : a ≤ b := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hν.le hTpos (by linarith))
  have hb1 : 1 < b := ha1.trans_le hab
  have hexp : b / (b - 1) ^ 2 ≤ a / (a - 1) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb1)) (sq_pos_of_pos (sub_pos.mpr ha1))]
    have hpos := mul_nonneg (sub_nonneg.mpr hab)
      (sub_nonneg.mpr (one_lt_mul_of_lt_of_le ha1 hb1.le).le)
    nlinarith
  have hinv_T : ν ^ 4 / T ^ 2 ≤ 9 * (ν ^ 4 / (3 * T₀ / 2) ^ 2) := by
    rw [div_le_iff₀ (sq_pos_of_pos hTpos)]
    have h1 : (3 * T₀ / 2) ^ 2 ≤ 9 * T ^ 2 := by nlinarith
    calc ν ^ 4 = ν ^ 4 / (3 * T₀ / 2) ^ 2 * (3 * T₀ / 2) ^ 2 := by field_simp [hT'pos.ne']
      _ ≤ ν ^ 4 / (3 * T₀ / 2) ^ 2 * (9 * T ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 9 * (ν ^ 4 / (3 * T₀ / 2) ^ 2) * T ^ 2 := by ring
  rw [dimensionlessPlanckDerivT_def, dimensionlessPlanckDerivT_def]
  have hne_a : a - 1 ≠ 0 := (sub_pos.mpr ha1).ne'
  have hne_b : b - 1 ≠ 0 := (sub_pos.mpr hb1).ne'
  have h1 : 15 / (4 * Real.pi ^ 5) * (ν ^ 4 * b / (T ^ 2 * (b - 1) ^ 2)) =
      15 / (4 * Real.pi ^ 5) * ((ν ^ 4 / T ^ 2) * (b / (b - 1) ^ 2)) := by
    field_simp [hTpos.ne', hne_b, Real.pi_ne_zero]
  have h2 : 9 * (15 / (4 * Real.pi ^ 5) * (ν ^ 4 * a / ((3 * T₀ / 2) ^ 2 * (a - 1) ^ 2))) =
      15 / (4 * Real.pi ^ 5) * ((9 * (ν ^ 4 / (3 * T₀ / 2) ^ 2)) * (a / (a - 1) ^ 2)) := by
    field_simp [hT'pos.ne', hne_a, Real.pi_ne_zero]
  rw [h1, h2]; gcongr

/-- Exact temperature derivative of `T ↦ grid.groupPlanck g T` on `(0, ∞)`. -/
theorem FreqGrid.hasDerivAt_groupPlanck {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ}
    (hT : 0 < T) :
    HasDerivAt (fun τ ↦ grid.groupPlanck g τ) (grid.groupPlanckDerivT g T) T := by
  let μ := volume.restrict (Ioc (grid.lo g) (grid.hi g))
  have hball : Metric.ball T (T / 2) ∈ 𝓝 T := Metric.ball_mem_nhds T (half_pos hT)
  have hτpos : ∀ τ ∈ Metric.ball T (T / 2), 0 < τ := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; linarith
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hball
    (by filter_upwards [hball] with τ hτ
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (grid.lo_le_hi g)).mp
          (grid.intervalIntegrable_dimensionlessPlanck g (hτpos τ hτ))).aestronglyMeasurable)
    (show Integrable (fun ν ↦ dimensionlessPlanck ν T) μ from
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (grid.lo_le_hi g)).mp
        (grid.intervalIntegrable_dimensionlessPlanck g hT))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (grid.lo_le_hi g)).mp
      (grid.intervalIntegrable_dimensionlessPlanckDerivT g hT)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν τ hτ
        have hνp := lt_of_le_of_lt (grid.lo_nonneg g) hν.1
        rw [Real.norm_of_nonneg (dimensionlessPlanckDerivT_pos hνp (hτpos τ hτ)).le]
        exact dimensionlessPlanckDerivT_le_nine_mul hνp hT hτ)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (grid.lo_le_hi g)).mp
      (grid.intervalIntegrable_dimensionlessPlanckDerivT g (by positivity))).const_mul 9)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν τ hτ
        exact hasDerivAt_dimensionlessPlanck_temp (lt_of_le_of_lt (grid.lo_nonneg g) hν.1)
          (hτpos τ hτ))).2
  have heq : (fun τ ↦ ∫ ν, dimensionlessPlanck ν τ ∂μ) = fun τ ↦ grid.groupPlanck g τ :=
    funext fun τ ↦ by rw [FreqGrid.groupPlanck_def, FreqGrid.groupInt_def,
      intervalIntegral.integral_of_le (grid.lo_le_hi g)]
  have heqd : ∫ ν, dimensionlessPlanckDerivT ν T ∂μ = grid.groupPlanckDerivT g T := by
    rw [FreqGrid.groupPlanckDerivT_def, FreqGrid.groupInt_def,
      intervalIntegral.integral_of_le (grid.lo_le_hi g)]
  rwa [heq, heqd] at hres

private lemma continuousAt_dimensionlessPlanckDerivT_temp {ν T₀ : ℝ}
    (hν : 0 < ν) (hT₀ : 0 < T₀) :
    ContinuousAt (fun T : ℝ ↦ dimensionlessPlanckDerivT ν T) T₀ := by
  have hc : ContinuousAt (fun T : ℝ ↦ ν / T) T₀ := continuousAt_const.div continuousAt_id hT₀.ne'
  have hsub : 0 < Real.exp (ν / T₀) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT₀))
  rw [show (fun T : ℝ ↦ dimensionlessPlanckDerivT ν T) = fun T ↦ 15 / (4 * Real.pi ^ 5) *
    (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2)) from
    funext fun T ↦ dimensionlessPlanckDerivT_def ν T]
  exact continuousAt_const.mul
    ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hc)).div
      ((continuousAt_id.pow 2).mul (((Real.continuous_exp.continuousAt.comp hc).sub
        continuousAt_const).pow 2)) (by positivity))

/-- Dominated convergence along a countably generated filter for integrals weighted by
`dimensionlessPlanckDerivT ν (T a)`. -/
theorem tendsto_setIntegral_mul_dimensionlessPlanckDerivT {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ioi (0 : ℝ))
    {W : ι → ℝ → ℝ} {w : ℝ → ℝ} {T : ι → ℝ} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hT : Tendsto T l (𝓝 T₀))
    (hW_meas : ∀ᶠ a in l, AEStronglyMeasurable (fun ν ↦ W a ν) (volume.restrict S))
    (hW_bound : ∃ M : ℝ, ∀ᶠ a in l, ∀ ν ∈ S, ‖W a ν‖ ≤ M)
    (hW_lim : ∀ ν ∈ S, Tendsto (fun a ↦ W a ν) l (𝓝 (w ν))) :
    Tendsto (fun a ↦ ∫ ν in S, W a ν * dimensionlessPlanckDerivT ν (T a)) l
      (𝓝 (∫ ν in S, w ν * dimensionlessPlanckDerivT ν T₀)) := by
  obtain ⟨M, hM⟩ := hW_bound
  have hT_ball := hT.eventually (Metric.ball_mem_nhds T₀ (half_pos hT₀))
  have hTpos : ∀ {t : ℝ}, t ∈ Metric.ball T₀ (T₀ / 2) → 0 < t := fun ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ν ↦ max M 0 * (9 * dimensionlessPlanckDerivT ν (3 * T₀ / 2))) ?_ ?_ ?_ ?_
  · filter_upwards [hW_meas, hT_ball] with a hWa hTa
    exact hWa.mul
      ((integrableOn_dimensionlessPlanckDerivT (hTpos hTa)).mono_set hS).aestronglyMeasurable
  · filter_upwards [hM, hT_ball] with a ha hTa
    filter_upwards [ae_restrict_mem hSm] with ν hν
    have hdp := dimensionlessPlanckDerivT_pos (hS hν) (hTpos hTa)
    rw [norm_mul, Real.norm_of_nonneg hdp.le]
    exact mul_le_mul ((ha ν hν).trans (le_max_left _ _))
      (dimensionlessPlanckDerivT_le_nine_mul (hS hν) hT₀ hTa) hdp.le (le_max_right _ _)
  · exact (((integrableOn_dimensionlessPlanckDerivT (by positivity)).mono_set hS).const_mul
      9).const_mul (max M 0)
  · filter_upwards [ae_restrict_mem hSm] with ν hν
    exact (hW_lim ν hν).mul
      ((continuousAt_dimensionlessPlanckDerivT_temp (hS hν) hT₀).tendsto.comp hT)

/-- Group-integral specialization of `tendsto_setIntegral_mul_dimensionlessPlanckDerivT`. -/
theorem tendsto_groupInt_mul_dimensionlessPlanckDerivT {G : ℕ} (grid : FreqGrid G)
    (g : Fin G) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ι → ℝ → ℝ} {w : ℝ → ℝ} {T : ι → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀) (hT : Tendsto T l (𝓝 T₀))
    (hW_meas : ∀ᶠ a in l, AEStronglyMeasurable (fun ν ↦ W a ν)
      (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∃ M : ℝ, ∀ᶠ a in l, ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), ‖W a ν‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), Tendsto (fun a ↦ W a ν) l (𝓝 (w ν))) :
    Tendsto (fun a ↦ grid.groupInt g (fun ν ↦ W a ν * dimensionlessPlanckDerivT ν (T a))) l
      (𝓝 (grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T₀))) := by
  simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le (grid.lo_le_hi g)]
  exact tendsto_setIntegral_mul_dimensionlessPlanckDerivT measurableSet_Ioc
    (fun _ hν ↦ lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT₀ hT hW_meas hW_bound hW_lim

/-- Summing `grid.groupInt g f` over all groups yields the integral over `[bounds 0, bounds G]`. -/
theorem FreqGrid.sum_groupInt_eq {G : ℕ} (grid : FreqGrid G) {f : ℝ → ℝ}
    (hf : ∀ g : Fin G, IntervalIntegrable f volume (grid.lo g) (grid.hi g)) :
    ∑ g : Fin G, grid.groupInt g f = ∫ ν in grid.bounds 0..grid.bounds (Fin.last G), f ν := by
  have hrec : ∀ (n : ℕ) (hn : n ≤ G),
      (∑ k : Fin n, ∫ ν in grid.bounds ⟨k.1, by omega⟩..grid.bounds ⟨k.1 + 1, by omega⟩, f ν) =
        ∫ ν in grid.bounds 0..grid.bounds ⟨n, by omega⟩, f ν ∧
      IntervalIntegrable f volume (grid.bounds 0) (grid.bounds ⟨n, by omega⟩) := by
    intro n; induction n with
    | zero => intro _; simp [Fin.zero_eta]
    | succ m ih =>
        intro hm
        obtain ⟨ih_sum, ih_int⟩ := ih (by omega)
        have hlast : IntervalIntegrable f volume
            (grid.bounds ⟨m, by omega⟩) (grid.bounds ⟨m + 1, by omega⟩) := by
          have h := hf ⟨m, hm⟩
          rwa [FreqGrid.lo_def, FreqGrid.hi_def] at h
        refine ⟨?_, ih_int.trans hlast⟩
        rw [Fin.sum_univ_castSucc]
        exact (congrArg₂ (· + ·) ih_sum rfl).trans
          (intervalIntegral.integral_add_adjacent_intervals ih_int hlast)
  simp_rw [FreqGrid.groupInt_def, FreqGrid.lo_def, FreqGrid.hi_def]
  exact (hrec G le_rfl).1

/-! ### 2. Extended `(0, ∞)` frequency-group partition (including tail group `Fin.last G`) -/

/-- Extended `(0, ∞)` frequency-group integral: bounded groups `0..G-1` from `grid` together
with the semi-infinite tail group `(grid.bounds (Fin.last G), ∞)` as index `Fin.last G`. -/
noncomputable def extGroupInt {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (f : ℝ → ℝ) : ℝ :=
  Fin.lastCases (∫ ν in Ioi (grid.bounds (Fin.last G)), f ν) (fun i ↦ grid.groupInt i f) g

/-- Unfolding lemma for `extGroupInt` on bounded groups. -/
@[simp] theorem extGroupInt_castSucc {G : ℕ} (grid : FreqGrid G) (i : Fin G) (f : ℝ → ℝ) :
    extGroupInt grid i.castSucc f = grid.groupInt i f := by rw [extGroupInt, Fin.lastCases_castSucc]

/-- Unfolding lemma for `extGroupInt` on the unbounded tail group. -/
@[simp] theorem extGroupInt_last {G : ℕ} (grid : FreqGrid G) (f : ℝ → ℝ) :
    extGroupInt grid (Fin.last G) f = ∫ ν in Ioi (grid.bounds (Fin.last G)), f ν := by
  rw [extGroupInt, Fin.lastCases_last]

/-- Extended group-integrated dimensionless Planck distribution over a `(0, ∞)` partition. -/
noncomputable def extGroupPlanck {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (T : ℝ) : ℝ :=
  extGroupInt grid g (fun ν ↦ dimensionlessPlanck ν T)

/-- Unfolding lemma for `extGroupPlanck`. -/
theorem extGroupPlanck_def {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (T : ℝ) :
    extGroupPlanck grid g T = extGroupInt grid g (fun ν ↦ dimensionlessPlanck ν T) := by
  rw [extGroupPlanck]

/-- Extended group-integrated temperature derivative of the dimensionless Planck function. -/
noncomputable def extGroupPlanckDerivT {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (T : ℝ) :
    ℝ :=
  extGroupInt grid g (fun ν ↦ dimensionlessPlanckDerivT ν T)

/-- Unfolding lemma for `extGroupPlanckDerivT`. -/
theorem extGroupPlanckDerivT_def {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (T : ℝ) :
    extGroupPlanckDerivT grid g T = extGroupInt grid g (fun ν ↦ dimensionlessPlanckDerivT ν T) := by
  rw [extGroupPlanckDerivT]

/-- Partition-of-`(0, ∞)` additivity for `extGroupInt` when `grid.bounds 0 = 0`. -/
theorem sum_extGroupInt_eq_integral_Ioi {G : ℕ} (grid : FreqGrid G) (h0 : grid.bounds 0 = 0)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    ∑ g : Fin (G + 1), extGroupInt grid g f = ∫ ν in Ioi (0 : ℝ), f ν := by
  rw [Fin.sum_univ_castSucc]; simp_rw [extGroupInt_castSucc, extGroupInt_last]
  rw [grid.sum_groupInt_eq (fun g ↦ grid.intervalIntegrable_of_integrableOn_Ioi g hf), h0]
  have hle : 0 ≤ grid.bounds (Fin.last G) := by
    rw [← h0]; exact grid.strictMono.monotone (Fin.zero_le _)
  rw [intervalIntegral.integral_of_le hle, ← setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hle)),
    Ioc_union_Ioi_eq_Ioi hle]

/-- Positivity of `extGroupInt` for functions positive on `(0, ∞)`. -/
theorem extGroupInt_pos_of_pos {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi (0 : ℝ))) (hf_pos : ∀ ν : ℝ, 0 < ν → 0 < f ν) :
    0 < extGroupInt grid g f := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) g
  · rw [extGroupInt_last]
    have hnn := grid.bounds_nonneg.trans (grid.strictMono.monotone (Fin.zero_le (Fin.last G)))
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun ν hν ↦ (hf_pos ν (hnn.trans_lt hν)).le)
      (hf_int.mono_set (Ioi_subset_Ioi hnn))]
    have hvol : 0 < volume (Ioi (grid.bounds (Fin.last G))) := by rw [Real.volume_Ioi]; simp
    exact hvol.trans_le (measure_mono fun ν hν ↦ ⟨(hf_pos ν (hnn.trans_lt hν)).ne', hν⟩)
  · rw [extGroupInt_castSucc]
    exact grid.groupInt_pos_of_pos i (grid.intervalIntegrable_of_integrableOn_Ioi i hf_int)
      fun ν hν ↦ hf_pos ν (lt_of_le_of_lt (grid.lo_nonneg i) hν.1)

/-- Positivity of `extGroupPlanck` for `T > 0`. -/
theorem extGroupPlanck_pos {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) {T : ℝ} (hT : 0 < T) :
    0 < extGroupPlanck grid g T :=
  extGroupInt_pos_of_pos grid g (integrableOn_dimensionlessPlanck hT) fun _ hν ↦
    dimensionlessPlanck_pos hν hT

/-- Positivity of `extGroupPlanckDerivT` for `T > 0`. -/
theorem extGroupPlanckDerivT_pos {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) {T : ℝ}
    (hT : 0 < T) : 0 < extGroupPlanckDerivT grid g T :=
  extGroupInt_pos_of_pos grid g (integrableOn_dimensionlessPlanckDerivT hT) fun _ hν ↦
    dimensionlessPlanckDerivT_pos hν hT

/-- Exact Stefan–Boltzmann group sum identity `4π ∑_g extGroupPlanck grid g T = T^4`. -/
theorem four_pi_sum_extGroupPlanck_eq_pow4 {G : ℕ} (grid : FreqGrid G)
    (h0 : grid.bounds 0 = 0) {T : ℝ} (hT : 0 < T) :
    4 * Real.pi * ∑ g : Fin (G + 1), extGroupPlanck grid g T = T ^ 4 := by
  simp_rw [extGroupPlanck_def]
  rw [sum_extGroupInt_eq_integral_Ioi grid h0 (integrableOn_dimensionlessPlanck hT),
    ← integral_const_mul]
  exact integral_four_pi_mul_dimensionlessPlanck hT

/-- Exact Stefan–Boltzmann derivative sum identity
`4π ∑_g extGroupPlanckDerivT grid g T = 4 T^3`. -/
theorem four_pi_sum_extGroupPlanckDerivT_eq {G : ℕ} (grid : FreqGrid G)
    (h0 : grid.bounds 0 = 0) {T : ℝ} (hT : 0 < T) :
    4 * Real.pi * ∑ g : Fin (G + 1), extGroupPlanckDerivT grid g T = 4 * T ^ 3 := by
  simp_rw [extGroupPlanckDerivT_def]
  rw [sum_extGroupInt_eq_integral_Ioi grid h0 (integrableOn_dimensionlessPlanckDerivT hT),
    ← integral_const_mul]
  exact integral_four_pi_mul_dimensionlessPlanckDerivT hT

/-- Exact temperature derivative of `extGroupPlanck` on `(0, ∞)`. -/
theorem hasDerivAt_extGroupPlanck {G : ℕ} (grid : FreqGrid G) (h0 : grid.bounds 0 = 0)
    (g : Fin (G + 1)) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun τ ↦ extGroupPlanck grid g τ) (extGroupPlanckDerivT grid g T) T := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) g
  · have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ i : Fin G, grid.groupPlanck i τ)
        (∑ i : Fin G, grid.groupPlanckDerivT i T) T :=
      HasDerivAt.fun_sum fun i _ ↦ grid.hasDerivAt_groupPlanck i hT
    have hsub := ((hasDerivAt_pow 4 T).div_const (4 * Real.pi)).sub hsum
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    have hev : (fun τ ↦ τ ^ 4 / (4 * Real.pi) - ∑ i : Fin G, grid.groupPlanck i τ) =ᶠ[𝓝 T]
        fun τ ↦ extGroupPlanck grid (Fin.last G) τ := by
      filter_upwards [isOpen_Ioi.mem_nhds hT] with τ hτ
      have htot := four_pi_sum_extGroupPlanck_eq_pow4 grid h0 hτ
      rw [Fin.sum_univ_castSucc] at htot
      simp_rw [extGroupPlanck_def, extGroupInt_castSucc, ← FreqGrid.groupPlanck_def] at htot
      rw [extGroupPlanck_def]; field_simp [hpi]; linarith
    have hval : 4 * T ^ 3 / (4 * Real.pi) - ∑ i : Fin G, grid.groupPlanckDerivT i T =
        extGroupPlanckDerivT grid (Fin.last G) T := by
      have htot := four_pi_sum_extGroupPlanckDerivT_eq grid h0 hT
      rw [Fin.sum_univ_castSucc] at htot
      simp_rw [extGroupPlanckDerivT_def, extGroupInt_castSucc,
        ← FreqGrid.groupPlanckDerivT_def] at htot
      rw [extGroupPlanckDerivT_def]; field_simp [hpi]; linarith
    exact hval ▸ hsub.congr_of_eventuallyEq hev.symm
  · simp_rw [extGroupPlanck_def, extGroupInt_castSucc, ← FreqGrid.groupPlanck_def,
      extGroupPlanckDerivT_def, extGroupInt_castSucc, ← FreqGrid.groupPlanckDerivT_def]
    exact grid.hasDerivAt_groupPlanck i hT

/-- Domain subset corresponding to group `g : Fin (G + 1)` in the extended `(0, ∞)` partition. -/
def extGroupDom {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) : Set ℝ :=
  Fin.lastCases (Ioi (grid.bounds (Fin.last G))) (fun i ↦ Ioc (grid.lo i) (grid.hi i)) g

/-- Bounded-group domain unfolding for `extGroupDom`. -/
@[simp] theorem extGroupDom_castSucc {G : ℕ} (grid : FreqGrid G) (i : Fin G) :
    extGroupDom grid i.castSucc = Ioc (grid.lo i) (grid.hi i) := by
  rw [extGroupDom, Fin.lastCases_castSucc]

/-- Tail-group domain unfolding for `extGroupDom`. -/
@[simp] theorem extGroupDom_last {G : ℕ} (grid : FreqGrid G) :
    extGroupDom grid (Fin.last G) = Ioi (grid.bounds (Fin.last G)) := by
  rw [extGroupDom, Fin.lastCases_last]

/-- Dominated convergence for `extGroupInt` weighted by `dimensionlessPlanckDerivT`. -/
theorem tendsto_extGroupInt_mul_dimensionlessPlanckDerivT {G : ℕ} (grid : FreqGrid G)
    (g : Fin (G + 1)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ι → ℝ → ℝ} {w : ℝ → ℝ} {T : ι → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀) (hT : Tendsto T l (𝓝 T₀))
    (hW_meas : ∀ᶠ a in l, AEStronglyMeasurable (fun ν ↦ W a ν)
      (volume.restrict (extGroupDom grid g)))
    (hW_bound : ∃ M : ℝ, ∀ᶠ a in l, ∀ ν ∈ extGroupDom grid g, ‖W a ν‖ ≤ M)
    (hW_lim : ∀ ν ∈ extGroupDom grid g, Tendsto (fun a ↦ W a ν) l (𝓝 (w ν))) :
    Tendsto (fun a ↦ extGroupInt grid g (fun ν ↦ W a ν * dimensionlessPlanckDerivT ν (T a))) l
      (𝓝 (extGroupInt grid g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T₀))) := by
  have hm : MeasurableSet (extGroupDom grid g) :=
    Fin.lastCases (by simp) (fun _ ↦ by simp) g
  have hsub : extGroupDom grid g ⊆ Ioi (0 : ℝ) := by
    refine Fin.lastCases (fun ν hν ↦ ?_) (fun i ν hν ↦ ?_) g
    · rw [extGroupDom_last] at hν
      exact (grid.bounds_nonneg.trans (grid.strictMono.monotone (Fin.zero_le _))).trans_lt hν
    · rw [extGroupDom_castSucc] at hν
      exact lt_of_le_of_lt (grid.lo_nonneg i) hν.1
  have heq : ∀ f : ℝ → ℝ, extGroupInt grid g f = ∫ ν in extGroupDom grid g, f ν := fun f ↦
    Fin.lastCases (by simp) (fun i ↦ by
      simp [FreqGrid.groupInt_def, intervalIntegral.integral_of_le (grid.lo_le_hi i)]) g
  simp_rw [heq]
  exact tendsto_setIntegral_mul_dimensionlessPlanckDerivT hm hsub hT₀ hT hW_meas hW_bound hW_lim

/-- Rewrite `extGroupInt` as a set integral over `extGroupDom`. -/
theorem extGroupInt_eq_setIntegral {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (f : ℝ → ℝ) :
    extGroupInt grid g f = ∫ ν in extGroupDom grid g, f ν :=
  Fin.lastCases (by simp) (fun i ↦ by
    simp [FreqGrid.groupInt_def, intervalIntegral.integral_of_le (grid.lo_le_hi i)]) g

/-- Congruence for `extGroupInt` on `extGroupDom grid g`. -/
theorem extGroupInt_congr {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ ν ∈ extGroupDom grid g, f₁ ν = f₂ ν) :
    extGroupInt grid g f₁ = extGroupInt grid g f₂ := by
  rw [extGroupInt_eq_setIntegral, extGroupInt_eq_setIntegral]
  have hm : MeasurableSet (extGroupDom grid g) :=
    Fin.lastCases (by simp) (fun _ ↦ by simp) g
  exact setIntegral_congr_fun hm h

/-- Left scalar multiplication for `extGroupInt`. -/
theorem extGroupInt_const_mul {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1)) (c : ℝ)
    (f : ℝ → ℝ) :
    extGroupInt grid g (fun ν ↦ c * f ν) = c * extGroupInt grid g f := by
  rw [extGroupInt_eq_setIntegral, extGroupInt_eq_setIntegral, integral_const_mul]

/-- Continuity of `T ↦ extGroupPlanckDerivT grid g T` along `T_ε → T₀ > 0`. -/
theorem tendsto_extGroupPlanckDerivT {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1))
    {T_ε : ℝ → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀) (hT : Tendsto T_ε (𝓝[>] 0) (𝓝 T₀)) :
    Tendsto (fun ε ↦ extGroupPlanckDerivT grid g (T_ε ε)) (𝓝[>] 0)
      (𝓝 (extGroupPlanckDerivT grid g T₀)) := by
  simp_rw [extGroupPlanckDerivT_def]
  simpa using tendsto_extGroupInt_mul_dimensionlessPlanckDerivT grid g (W := fun _ _ ↦ (1 : ℝ))
    (w := fun _ ↦ (1 : ℝ)) hT₀ hT (Eventually.of_forall fun _ ↦ aestronglyMeasurable_const)
    ⟨1, Eventually.of_forall fun _ _ _ ↦ by norm_num⟩ (fun _ _ ↦ tendsto_const_nhds)

/-- Extended `(0, ∞)`-partition decomposed total opacity `σ_{t,g}` (`g : Fin (G + 1)`). -/
noncomputable def extDecomposedTotalOpacity {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1))
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) : ℝ :=
  (L_a + L_s)⁻¹ /
    (extGroupInt grid g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
        dimensionlessPlanckDerivT ν T) /
      extGroupPlanckDerivT grid g T)

/-- Unfolding lemma for `extDecomposedTotalOpacity`. -/
theorem extDecomposedTotalOpacity_def {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1))
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    extDecomposedTotalOpacity grid g L_a L_s σ_a σ_s T =
      (L_a + L_s)⁻¹ /
        (extGroupInt grid g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
            dimensionlessPlanckDerivT ν T) /
          extGroupPlanckDerivT grid g T) := by
  rw [extDecomposedTotalOpacity]

/-- Scaling identity for `extDecomposedTotalOpacity` with general `L_a > 0`, `L_s = 1 / ε`. -/
theorem ext_totalOpacity_mul_eq {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1))
    {ε L_a T : ℝ} (hε : 0 < ε) (hL : 0 < L_a) (σ_a σ_s : ℝ → ℝ) :
    (L_a + 1 / ε) * extDecomposedTotalOpacity grid g L_a (1 / ε) σ_a σ_s T =
      1 / (ε * (extGroupInt grid g (fun ν ↦ (1 / (ε * L_a * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) / extGroupPlanckDerivT grid g T)) := by
  have hsum : (L_a + 1 / ε : ℝ) ≠ 0 := by positivity
  rw [extDecomposedTotalOpacity_def, mul_div_assoc', mul_inv_cancel₀ hsum]
  congr 1
  have hcongr : extGroupInt grid g (fun ν ↦ (1 / (L_a * σ_a ν + (1 / ε) * σ_s ν)) *
        dimensionlessPlanckDerivT ν T) =
      ε * extGroupInt grid g (fun ν ↦ (1 / (ε * L_a * σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← extGroupInt_const_mul]
    refine extGroupInt_congr grid g fun ν _ ↦ ?_
    have hε0 : ε ≠ 0 := hε.ne'
    by_cases hσ : ε * L_a * σ_a ν + σ_s ν = 0
    · have h0 : L_a * σ_a ν + (1 / ε) * σ_s ν = 0 :=
        mul_left_cancel₀ hε0 (by
          have : ε * (L_a * σ_a ν + (1 / ε) * σ_s ν) = ε * L_a * σ_a ν + σ_s ν := by
            field_simp [hε0]
          rw [this, hσ, mul_zero])
      rw [hσ, h0, div_zero, zero_mul, mul_zero]
    · field_simp [hε0, hσ]
  rw [hcongr, mul_div_assoc]

/-- Gray-regime scaling identity `(1/ε + 1/ε) * extDecomposedTotalOpacity`. -/
theorem ext_gray_totalOpacity_mul_eq {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1))
    {ε T : ℝ} (hε : 0 < ε) (σ_a σ_s : ℝ → ℝ) :
    (1 / ε + 1 / ε) * extDecomposedTotalOpacity grid g (1 / ε) (1 / ε) σ_a σ_s T =
      1 / (extGroupInt grid g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) / extGroupPlanckDerivT grid g T) := by
  rw [ext_totalOpacity_mul_eq grid g hε (one_div_pos.mpr hε) σ_a σ_s]
  have hcongr : ε * extGroupInt grid g (fun ν ↦
      (1 / (ε * (1 / ε) * σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      extGroupInt grid g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) := by
    rw [← extGroupInt_const_mul]
    refine extGroupInt_congr grid g fun ν _ ↦ ?_
    rw [mul_one_div_cancel hε.ne', one_mul]
    ring
  rw [← mul_div_assoc, hcongr]

/-- Factorization of `ε` from the gray-regime extended group diffusion integral. -/
theorem ext_gray_diffCoeff_eq {G : ℕ} (grid : FreqGrid G) (g : Fin (G + 1))
    (ε T : ℝ) (σ_a σ_s : ℝ → ℝ) :
    extGroupInt grid g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) /
        extGroupPlanckDerivT grid g T =
      ε * (extGroupInt grid g (fun ν ↦ (1 / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) /
        extGroupPlanckDerivT grid g T) := by
  have hcongr : extGroupInt grid g (fun ν ↦ (ε / (σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) =
      ε * extGroupInt grid g (fun ν ↦ (1 / (σ_a ν + σ_s ν)) *
        dimensionlessPlanckDerivT ν T) := by
    rw [← extGroupInt_const_mul]
    exact extGroupInt_congr grid g fun ν _ ↦ by ring
  rw [hcongr, mul_div_assoc]

/-! ### 3. Parametric group-integral regularity and asymptotic limit helpers -/

/-- Differentiating `s ↦ grid.groupInt g (I s)` under the frequency integral. -/
theorem hasDerivAt_groupInt_of_reg {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {I : ℝ → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ I p.1 p.2)
      (Metric.ball t δ ×ˢ Icc (grid.lo g) (grid.hi g)))
    (hdiff : ∀ s ∈ Metric.ball t δ, ∀ ν ∈ Icc (grid.lo g) (grid.hi g),
      DifferentiableAt ℝ (fun u ↦ I u ν) s)
    (hdcont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ I u p.2) p.1)
      (Metric.ball t δ ×ˢ Icc (grid.lo g) (grid.hi g))) :
    HasDerivAt (fun s ↦ grid.groupInt g (I s))
      (grid.groupInt g (fun ν ↦ deriv (fun u ↦ I u ν) t)) t := by
  let S := Ioc (grid.lo g) (grid.hi g); let μ := volume.restrict S
  have hsub : S ⊆ Icc (grid.lo g) (grid.hi g) := Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall t (δ / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hdcont.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) Subset.rfl))
  have hcont_t : ContinuousOn (fun ν ↦ I t ν) (Icc (grid.lo g) (grid.hi g)) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun ν hν ↦ ⟨Metric.mem_ball_self hδ, hν⟩
  have hderiv_t : ContinuousOn (fun ν ↦ deriv (fun u ↦ I u ν) t) S :=
    (hdcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun ν hν ↦ ⟨Metric.mem_ball_self hδ, hν⟩).mono hsub
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Metric.ball_mem_nhds t (half_pos hδ))
    (by filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
        exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
          fun ν hν ↦ ⟨hs, hsub hν⟩).aestronglyMeasurable measurableSet_Ioc)
    (hcont_t.integrableOn_Icc.mono_set hsub)
    (hderiv_t.aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν s hs
        exact (hM (s, ν) ⟨Metric.ball_subset_closedBall hs, hsub hν⟩).trans (le_max_left _ _))
    (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν s hs
        exact (hdiff s (Metric.ball_subset_ball (by linarith) hs) ν (hsub hν)).hasDerivAt)).2
  simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le (grid.lo_le_hi g)]
  exact hres

/-- Spatial directional gradient commutes with `grid.groupInt g`. -/
theorem inner_gradient_groupInt_of_reg {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {I : Space3 → ℝ → ℝ} {x : Space3} {r : ℝ} (hr : 0 < r) (Ω : Sphere3)
    (hcont : ContinuousOn (fun p : Space3 × ℝ ↦ I p.1 p.2)
      (Metric.ball x r ×ˢ Icc (grid.lo g) (grid.hi g)))
    (hdiff : ∀ y ∈ Metric.ball x r, ∀ ν ∈ Icc (grid.lo g) (grid.hi g),
      DifferentiableAt ℝ (fun z ↦ I z ν) y)
    (hdcont : ContinuousOn (fun p : Space3 × ℝ ↦ fderiv ℝ (fun z ↦ I z p.2) p.1)
      (Metric.ball x r ×ˢ Icc (grid.lo g) (grid.hi g))) :
    ⟪Ω.1, gradient (fun y ↦ grid.groupInt g (I y)) x⟫_ℝ =
      grid.groupInt g (fun ν ↦ ⟪Ω.1, gradient (fun y ↦ I y ν) x⟫_ℝ) := by
  let S := Ioc (grid.lo g) (grid.hi g); let μ := volume.restrict S
  have hsub : S ⊆ Icc (grid.lo g) (grid.hi g) := Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hdcont.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) Subset.rfl))
  have hcont_x : ContinuousOn (fun ν ↦ I x ν) (Icc (grid.lo g) (grid.hi g)) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun ν hν ↦ ⟨Metric.mem_ball_self hr, hν⟩
  have hderiv_x : ContinuousOn (fun ν ↦ fderiv ℝ (fun z ↦ I z ν) x)
      (Icc (grid.lo g) (grid.hi g)) :=
    hdcont.comp (continuousOn_const.prodMk continuousOn_id) fun ν hν ↦ ⟨Metric.mem_ball_self hr, hν⟩
  have hfd_int : Integrable (fun ν : ℝ ↦ fderiv ℝ (fun z ↦ I z ν) x) μ :=
    hderiv_x.integrableOn_Icc.mono_set hsub
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F' := fun y ν ↦ fderiv ℝ (fun z ↦ I z ν) y)
    (Metric.ball_mem_nhds x (half_pos hr))
    (by filter_upwards [Metric.ball_mem_nhds x hr] with y hy
        exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
          fun ν hν ↦ ⟨hy, hsub hν⟩).aestronglyMeasurable measurableSet_Ioc)
    (hcont_x.integrableOn_Icc.mono_set hsub)
    hfd_int.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν y hy
        exact (hM (y, ν) ⟨Metric.ball_subset_closedBall hy, hsub hν⟩).trans (le_max_left _ _))
    (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν y hy
        exact (hdiff y (Metric.ball_subset_ball (by linarith) hy) ν (hsub hν)).hasFDerivAt)
  have heq : (fun y ↦ ∫ ν, I y ν ∂μ) = fun y ↦ grid.groupInt g (I y) := funext fun y ↦ by
    rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le (grid.lo_le_hi g)]
  rw [heq] at hres
  have hinner : ∀ (f : Space3 → ℝ), ⟪Ω.1, gradient f x⟫_ℝ = fderiv ℝ f x Ω.1 := fun f ↦ by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have hcomm : (∫ ν : ℝ, fderiv ℝ (fun z ↦ I z ν) x ∂μ) Ω.1 =
      ∫ ν : ℝ, fderiv ℝ (fun z ↦ I z ν) x Ω.1 ∂μ :=
    ((ContinuousLinearMap.apply ℝ ℝ Ω.1).integral_comp_comm hfd_int).symm
  rw [hinner, hres.fderiv, hcomm, FreqGrid.groupInt_def,
    intervalIntegral.integral_of_le (grid.lo_le_hi g)]
  exact setIntegral_congr_fun measurableSet_Ioc fun ν _ ↦ (hinner fun y ↦ I y ν).symm

/-- Chain rule for rescaled time `f (s * a) = g s * c`. -/
theorem deriv_rescaled_time {f g : ℝ → ℝ} (c a : ℝ) (hc : c ≠ 0)
    (hfg : ∀ s, f (s * a) = g s * c) (t : ℝ) :
    deriv g t = c⁻¹ * (a * deriv f (t * a)) := by
  have hfun : g = fun s ↦ c⁻¹ * f (a * s) := funext fun s ↦ by
    rw [mul_comm a s, hfg s]; field_simp [hc]
  rw [hfun, deriv_const_mul_field, mul_comm t a, deriv_comp_mul_left a f t, smul_eq_mul]

/-- Leading-order convergence from bounded difference quotient `(f_ε - f0) / ε → f1`. -/
theorem tendsto_of_expansion {f0 f1 : ℝ} {f_ε : ℝ → ℝ}
    (hf : Tendsto (fun ε ↦ (f_ε ε - f0) / ε) (𝓝[>] 0) (𝓝 f1)) :
    Tendsto f_ε (𝓝[>] 0) (𝓝 f0) := by
  have hmul : Tendsto (fun ε ↦ ε * ((f_ε ε - f0) / ε) + f0) (𝓝[>] 0) (𝓝 (0 * f1 + f0)) :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hf).add tendsto_const_nhds
  simp only [zero_mul, zero_add] at hmul
  refine hmul.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  field_simp [hε.ne']; ring

/-- Elementary limit `c / (a + ε² b) → c / a` as `ε → 0⁺`. -/
theorem tendsto_inv_add_sq (a b c : ℝ) (ha : a ≠ 0) :
    Tendsto (fun ε : ℝ ↦ c / (a + ε ^ 2 * b)) (𝓝[>] 0) (𝓝 (c / a)) := by
  have h : Tendsto (fun ε : ℝ ↦ c / (a + ε ^ 2 * b)) (𝓝[>] 0) (𝓝 (c / (a + 0 ^ 2 * b))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add
      (((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).pow 2).mul tendsto_const_nhds))
      (by simpa using ha)
  simpa using h

/-- Elementary limit `c / (ε a + b) → c / b` as `ε → 0⁺`. -/
theorem tendsto_inv_mul_add (a b c : ℝ) (hb : b ≠ 0) :
    Tendsto (fun ε : ℝ ↦ c / (ε * a + b)) (𝓝[>] 0) (𝓝 (c / b)) := by
  have h : Tendsto (fun ε : ℝ ↦ c / (ε * a + b)) (𝓝[>] 0) (𝓝 (c / (0 * a + b))) :=
    tendsto_const_nhds.div (((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds).add tendsto_const_nhds) (by simpa using hb)
  simpa using h

/-- Pointwise convergence extracted from `TendstoUniformlyOnFilter` at `x`. -/
theorem tendsto_at_of_tendstoUniformlyOnFilter {ι E F : Type*}
    [TopologicalSpace E] [PseudoMetricSpace F] {l : Filter ι} {u : ι → E → F} {v : E → F} {x : E}
    (h : TendstoUniformlyOnFilter u v l (𝓝 x)) : Tendsto (fun a ↦ u a x) l (𝓝 (v x)) := by
  rw [Metric.tendstoUniformlyOnFilter_iff] at h; rw [Metric.tendsto_nhds]
  intro ε hε; exact ((h ε hε).curry.mono fun a ha ↦ ha.self_of_nhds).mono fun _ ha ↦ by
    rwa [dist_comm]

/-- Derivative interchange along uniformly convergent derivative filters in `ℝ → ℝ`. -/
theorem hasDerivAt_and_tendsto_deriv_of_tendstoUniformlyOnFilter {ι : Type*}
    {l : Filter ι} [NeBot l] {f f' : ι → ℝ → ℝ} {g g' : ℝ → ℝ} {t : ℝ}
    (hf' : TendstoUniformlyOnFilter f' g' l (𝓝 t))
    (hf : ∀ᶠ p : ι × ℝ in l ×ˢ 𝓝 t, HasDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hfg : ∀ᶠ s in 𝓝 t, Tendsto (fun a ↦ f a s) l (𝓝 (g s))) :
    HasDerivAt g (g' t) t ∧ Tendsto (fun a ↦ deriv (f a) t) l (𝓝 (deriv g t)) := by
  have hg := hasDerivAt_of_tendstoUniformlyOnFilter hf' hf hfg
  rw [hg.deriv]
  exact ⟨hg, (tendsto_at_of_tendstoUniformlyOnFilter hf').congr'
    (hf.curry.mono fun _ ha ↦ ha.self_of_nhds.deriv.symm)⟩

/-- Fréchet-derivative interchange along uniformly convergent derivative filters on `Space3`. -/
theorem hasFDerivAt_and_tendsto_fderiv_of_tendstoUniformlyOnFilter {ι G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} [NeBot l]
    {f : ι → Space3 → G} {f' : ι → Space3 → Space3 →L[ℝ] G}
    {g : Space3 → G} {g' : Space3 → Space3 →L[ℝ] G} {x : Space3}
    (hf' : TendstoUniformlyOnFilter f' g' l (𝓝 x))
    (hf : ∀ᶠ p : ι × Space3 in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hfg : ∀ᶠ y in 𝓝 x, Tendsto (fun a ↦ f a y) l (𝓝 (g y))) :
    HasFDerivAt g (g' x) x ∧ Tendsto (fun a ↦ fderiv ℝ (f a) x) l (𝓝 (fderiv ℝ g x)) := by
  have hg := hasFDerivAt_of_tendstoUniformlyOnFilter hf' hf hfg
  rw [hg.fderiv]
  exact ⟨hg, (tendsto_at_of_tendstoUniformlyOnFilter hf').congr'
    (hf.curry.mono fun _ ha ↦ ha.self_of_nhds.fderiv.symm)⟩

end Papers.arxiv_2211_16695

end
