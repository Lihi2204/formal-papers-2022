module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Betsakos, Alexander Yu. Solynin,
   "Temperature on rods with Robin boundary conditions", arXiv:2211.15991,
   https://arxiv.org/abs/2211.15991. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15991.Approximation
public import Papers.arxiv_2211_15991.EdgeGap
public import Papers.arxiv_2211_15991.MaxOscInterval
public import Papers.arxiv_2211_15991.SingleInterval

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Non-Vacuity and Multi-Regime Witnesses for the Robin Rod Problem

Concrete intended-domain witnesses demonstrating joint non-vacuity of the Robin rod classes and
boundary value problems, regime separation across transitional Robin parameters, strict
sub-optimality of continuous interior heat sources, repaired left-peak behavior, and explicit
step-function parameter realization for Dimitrios Betsakos and Alexander Yu. Solynin, *Temperature
on rods with Robin boundary conditions* (`arXiv:2211.15991`).

## Main declarations

* `Papers.arxiv_2211_15991.fig1ExtremalSource`,
  `Papers.arxiv_2211_15991.fig1ExtremalSource_def`,
  `Papers.arxiv_2211_15991.fig1ExtremalSource_apply`,
  `Papers.arxiv_2211_15991.fig1Extremal_isHeatSource`,
  `Papers.arxiv_2211_15991.fig1Extremal_isRobinSol`.
* `Papers.arxiv_2211_15991.fig1LinearSource`,
  `Papers.arxiv_2211_15991.fig1LinearSource_def`,
  `Papers.arxiv_2211_15991.fig1LinearSource_apply`,
  `Papers.arxiv_2211_15991.continuous_fig1LinearSource`,
  `Papers.arxiv_2211_15991.fig1LinearSource_mem_Icc`,
  `Papers.arxiv_2211_15991.fig1LinearSource_mem_Ioo`,
  `Papers.arxiv_2211_15991.fig1Linear_isHeatSource`,
  `Papers.arxiv_2211_15991.fig1Linear_isRobinSol`.
* `Papers.arxiv_2211_15991.witness_fig1_extremal`,
  `Papers.arxiv_2211_15991.witness_fig1_nonextremal`,
  `Papers.arxiv_2211_15991.witness_two_regime_boundary_and_interior`,
  `Papers.arxiv_2211_15991.witness_left_peak_regime`,
  `Papers.arxiv_2211_15991.witness_lemma1_both_regimes`,
  `Papers.arxiv_2211_15991.witness_lemma2_both_regimes`,
  `Papers.arxiv_2211_15991.witness_problem1_regimes`,
  `Papers.arxiv_2211_15991.witness_stepParamSet_nonempty`.

## Source correspondence

Corresponds to concrete examples in `BetsakosSolynin2022-11-20.tex`:
- Figure 1 (`lines 298–316`, `m = 1`, `M = 3`, `s = 7 / 5`, `α = 1 / 2`):
  `Papers.arxiv_2211_15991.fig1ExtremalSource`, `Papers.arxiv_2211_15991.fig1LinearSource`,
  `Papers.arxiv_2211_15991.witness_fig1_extremal`,
  `Papers.arxiv_2211_15991.witness_fig1_nonextremal`.
- Problem 1 (`lines 318–343`, `m = 0`, `M = 1`, `s = 1 / 2`, `α_0 = 2 / (√3 π)`):
  `Papers.arxiv_2211_15991.witness_problem1_regimes`.
- Section 2 (`lines 578–630`, `(2.3)`–`(2.5)`):
  `Papers.arxiv_2211_15991.witness_lemma1_both_regimes`.
- Section 3 (`lines 723–794`, `(3.3)`–`(3.5)`):
  `Papers.arxiv_2211_15991.witness_lemma2_both_regimes`.
- Section 4 (`lines 856–956`, `(4.3)`–`(4.5)`, `(4.8)`–`(4.12)`):
  `Papers.arxiv_2211_15991.witness_two_regime_boundary_and_interior`,
  `Papers.arxiv_2211_15991.witness_left_peak_regime`.
- Section 5 (`lines 1073–1093`): `Papers.arxiv_2211_15991.witness_stepParamSet_nonempty`.

## Formalization Notes

None beyond those documented in `SingleInterval`, `EdgeGap`, `MaxOscInterval`, and `Approximation`.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory
open scoped Pointwise

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma pi_div_mem_Ioo {k : ℝ} (hk : 1 < k) : Real.pi / k ∈ Set.Ioo 0 Real.pi :=
  ⟨div_pos Real.pi_pos (by linarith), div_lt_self Real.pi_pos hk⟩

private lemma Icc_zero_pi_eq_heatInterval :
    Set.Icc 0 Real.pi = heatInterval (Real.pi - Real.pi / 2) (Real.pi / 2) := by
  rw [heatInterval_def]; ext y; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma not_ae_eq_of_forall_mem_Icc_ne {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, f x ≠ g x) :
    ¬ (f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g) := by
  intro hfg
  have hae : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), False := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hfg] with x hx heq; exact h x hx heq
  have hzero : volume.restrict (Set.Icc (-Real.pi) Real.pi) Set.univ = 0 := by
    simpa using MeasureTheory.ae_iff.mp hae
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    ENNReal.ofReal_eq_zero] at hzero
  linarith [Real.pi_pos]

private lemma not_ae_eq_set_of_Ioo_subset_sdiff {A B : Set ℝ} {u v : ℝ} (huv : u < v)
    (hsub : Set.Ioo u v ⊆ A \ B) : ¬ (A =ᵐ[volume] B) := by
  intro hAB
  have hzero : volume (Set.Ioo u v) = 0 :=
    measure_mono_null hsub (MeasureTheory.ae_eq_set.mp hAB).1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero; linarith

private lemma not_indicator_ae_eq_of_Ioo_subset {A B : Set ℝ} {u v : ℝ} (huv : u < v)
    (hIcc : Set.Ioo u v ⊆ Set.Icc (-Real.pi) Real.pi) (hsub : Set.Ioo u v ⊆ A \ B) :
    ¬ (A.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      B.indicator 1) := by
  intro hind
  have hsub' : Set.Ioo u v ⊆ {x | A.indicator (1 : ℝ → ℝ) x ≠ B.indicator 1 x} := by
    intro x hx; obtain ⟨hxA, hxB⟩ := hsub hx; simp [hxA, hxB]
  have hnull : volume.restrict (Set.Icc (-Real.pi) Real.pi) (Set.Ioo u v) = 0 :=
    measure_mono_null hsub' (MeasureTheory.ae_iff.mp hind)
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIcc,
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith

private lemma rodOsc_robinSol_const_add_mul_maxOscCenter {α m M s l : ℝ} (hα : 0 < α)
    (hm : 0 ≤ m) (hmM : m < M) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hs : (M - m) * l = Real.pi * (s - m)) :
    let δ := m / (M - m)
    let f : ℝ → ℝ :=
      fun y ↦ m + (M - m) * (heatInterval (maxOscCenter α l δ) l).indicator 1 y
    IsHeatSource m M s f ∧ IsRobinSol α f (robinSol α f) ∧
      rodOsc (robinSol α f) = (M - m) * maxOscTheta α l δ := by
  intro δ f
  have hMm_pos : 0 < M - m := sub_pos.mpr hmM
  have hδ : 0 ≤ δ := div_nonneg hm hMm_pos.le
  have ha := maxOscCenter_mem hα hl hδ
  have ha1 : 0 < maxOscCenter α l δ := (Set.mem_Ioo.mp ha.1).1
  have ha2 : maxOscCenter α l δ ≤ Real.pi - l := Set.mem_Iic.mp ha.2
  have hhs := isHeatSource_const_add_mul_indicator_heatInterval (a := maxOscCenter α l δ)
    hm hmM.le hl.1.le (by linarith [ha1, hl.2]) (by linarith [ha2]) hs
  have hrs := isRobinSol_robinSol hα hhs.intervalIntegrable
  have hsrc : f = (M - m) • bgSource δ (maxOscCenter α l δ) l := by
    ext y; dsimp only [f, δ]; rw [Pi.smul_apply, smul_eq_mul, bgSource_apply]
    field_simp [hMm_pos.ne']
  have hsol : robinSol α f = fun x ↦ (M - m) * bgSol α δ (maxOscCenter α l δ) l x := by
    ext x; rw [hsrc, robinSol_smul, bgSol_def]
  have hosc : rodOsc (robinSol α f) = (M - m) * maxOscTheta α l δ := by
    rw [hsol, rodOsc_const_mul, abs_of_pos hMm_pos, rodOsc_bgSol_maxOscCenter hα hl hδ]
  exact ⟨hhs, hrs, hosc⟩

private lemma isHeatSource_one_add_mul {M s l a : ℝ} (hM : 1 ≤ M) (hl : 0 ≤ l)
    (ha1 : -Real.pi ≤ a - l) (ha2 : a + l ≤ Real.pi) (hs : (M - 1) * l = Real.pi * (s - 1)) :
    IsHeatSource 1 M s (fun y ↦ 1 + (M - 1) * (heatInterval a l).indicator 1 y) :=
  isHeatSource_const_add_mul_indicator_heatInterval (by norm_num) hM hl ha1 ha2 hs

private lemma robinSol_one_add_mul_indicator (α x₀ l k a : ℝ) (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    robinSol α (fun y ↦ 1 + k * (heatInterval a l).indicator 1 y) x₀ =
      1 * unitRodTemp α x₀ + k * spotTempFn α x₀ l a := by
  have hind : IntervalIntegrable ((heatInterval a l).indicator (1 : ℝ → ℝ))
      volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi, heatInterval_def]
    exact (integrableOn_const (hs := by simp [Real.volume_Icc])).indicator measurableSet_Icc
  have hfn : (fun y ↦ 1 + k * (heatInterval a l).indicator 1 y) =
      fun y ↦ (1 : ℝ) * (fun _ ↦ 1) y + k * (heatInterval a l).indicator 1 y := by ext y; ring
  rw [hfn, robinSol_const_mul_add_const_mul α 1 k intervalIntegrable_const hind x₀,
    unitRodTemp_eq_robinSol_one hα hx₀, spotTempFn_def]

private lemma edgeGap_one_add_mul_indicator (α x₀ l M' a : ℝ) (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    robinSol α (fun y ↦ 1 + (M' - 1) * (heatInterval a l).indicator 1 y) x₀ -
      robinSol α (fun y ↦ 1 + (M' - 1) * (heatInterval a l).indicator 1 y) (-Real.pi) =
    1 * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M' - 1) * edgeGapFn α x₀ l a := by
  rw [robinSol_one_add_mul_indicator α x₀ l (M' - 1) a hα hx₀,
    robinSol_one_add_mul_indicator α (-Real.pi) l (M' - 1) a hα ⟨le_rfl, neg_pi_le_pi⟩,
    edgeGapFn_def, spotTempFn_def, spotTempFn_def]; ring

/-! ### Extremal and linear heat-source witnesses for `m = 1`, `M = 3`, `s = 7 / 5` -/

/-- Extremal step heat source for `m = 1`, `M = 3`, `s = 7 / 5`, and `α = 1 / 2`, supported on
the optimal heating interval of half-length `π / 5`. -/
noncomputable def fig1ExtremalSource : ℝ → ℝ :=
  fun y ↦ 1 + 2 * (heatInterval (maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2))
    (Real.pi / 5)).indicator 1 y

/-- Definitional unfolding of `fig1ExtremalSource`. -/
theorem fig1ExtremalSource_def :
    fig1ExtremalSource = fun y ↦ 1 + 2 * (heatInterval
      (maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2)) (Real.pi / 5)).indicator 1 y := rfl

/-- Pointwise evaluation of `fig1ExtremalSource`. -/
@[simp]
theorem fig1ExtremalSource_apply (y : ℝ) :
    fig1ExtremalSource y = 1 + 2 * (heatInterval
      (maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2)) (Real.pi / 5)).indicator 1 y := rfl

/-- `fig1ExtremalSource` belongs to `IsHeatSource 1 3 (7 / 5)`. -/
theorem fig1Extremal_isHeatSource : IsHeatSource 1 3 (7 / 5) fig1ExtremalSource := by
  simpa only [fig1ExtremalSource_def, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
    show (3 : ℝ) - 1 = 2 by norm_num] using
    (rodOsc_robinSol_const_add_mul_maxOscCenter (α := 1 / 2) (m := 1) (M := 3) (s := 7 / 5)
      (l := Real.pi / 5) (by norm_num) (by norm_num) (by norm_num)
      (pi_div_mem_Ioo (by norm_num)) (by ring)).1

/-- `robinSol (1 / 2) fig1ExtremalSource` solves the Robin boundary value problem for
`fig1ExtremalSource`. -/
theorem fig1Extremal_isRobinSol :
    IsRobinSol (1 / 2) fig1ExtremalSource (robinSol (1 / 2) fig1ExtremalSource) :=
  isRobinSol_robinSol (by norm_num) fig1Extremal_isHeatSource.intervalIntegrable

/-- Strictly interior continuous linear heat source `(7 / 5) + (1 / 5) * (x / π)` with
`m = 1`, `M = 3`, and `s = 7 / 5`. -/
noncomputable def fig1LinearSource (x : ℝ) : ℝ := (7 / 5 : ℝ) + (1 / 5 : ℝ) * (x / Real.pi)

/-- Definitional unfolding of `fig1LinearSource`. -/
theorem fig1LinearSource_def (x : ℝ) :
    fig1LinearSource x = (7 / 5 : ℝ) + (1 / 5 : ℝ) * (x / Real.pi) := rfl

/-- Pointwise evaluation of `fig1LinearSource`. -/
@[simp]
theorem fig1LinearSource_apply (x : ℝ) :
    fig1LinearSource x = (7 / 5 : ℝ) + (1 / 5 : ℝ) * (x / Real.pi) := rfl

/-- Continuity of `fig1LinearSource` on `ℝ`. -/
theorem continuous_fig1LinearSource : Continuous fig1LinearSource := by
  change Continuous fun x ↦ (7 / 5 : ℝ) + (1 / 5 : ℝ) * (x / Real.pi); fun_prop

/-- On `[-π, π]`, `fig1LinearSource` lies in `[6 / 5, 8 / 5]`. -/
theorem fig1LinearSource_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    fig1LinearSource x ∈ Set.Icc (6 / 5 : ℝ) (8 / 5) := by
  rw [fig1LinearSource_apply]
  have hlo : -1 ≤ x / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [hx.1])
  have hhi : x / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [hx.2])
  exact ⟨by linarith, by linarith⟩

/-- On `[-π, π]`, `fig1LinearSource` takes values strictly inside `(1, 3)`. -/
theorem fig1LinearSource_mem_Ioo {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    fig1LinearSource x ∈ Set.Ioo (1 : ℝ) 3 := by
  have h := fig1LinearSource_mem_Icc hx; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma integral_fig1LinearSource (x : ℝ) :
    ∫ y in (-Real.pi)..x, fig1LinearSource y =
      (7 / 5 : ℝ) * (x + Real.pi) + (x ^ 2 - Real.pi ^ 2) / (10 * Real.pi) := by
  let F : ℝ → ℝ := fun t ↦ (7 / 5 : ℝ) * t + t ^ 2 / (10 * Real.pi)
  have hd : ∀ t ∈ uIcc (-Real.pi) x, HasDerivAt F (fig1LinearSource t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (7 / 5 : ℝ) * u) (7 / 5) t := by
      simpa using (hasDerivAt_id t).const_mul (7 / 5 : ℝ)
    convert h1.add ((hasDerivAt_pow 2 t).div_const (10 * Real.pi)) using 1
    rw [fig1LinearSource_apply]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_fig1LinearSource.intervalIntegrable _ _)]
  dsimp only [F]; field_simp [Real.pi_ne_zero]; ring

private lemma integral_id_mul_fig1LinearSource :
    ∫ y in (-Real.pi)..Real.pi, y * fig1LinearSource y = 2 * Real.pi ^ 2 / 15 := by
  let M : ℝ → ℝ := fun t ↦ (7 / 10 : ℝ) * t ^ 2 + t ^ 3 / (15 * Real.pi)
  have hd : ∀ t ∈ uIcc (-Real.pi) Real.pi, HasDerivAt M (t * fig1LinearSource t) t := fun t _ ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul (7 / 10 : ℝ)).add
      ((hasDerivAt_pow 3 t).div_const (15 * Real.pi)) using 1
    rw [fig1LinearSource_apply]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul continuous_fig1LinearSource).intervalIntegrable _ _)]
  dsimp only [M]; field_simp [Real.pi_ne_zero]; ring

private lemma double_integral_fig1LinearSource (x : ℝ) :
    ∫ t in (-Real.pi)..x, (∫ y in (-Real.pi)..t, fig1LinearSource y) =
      (7 / 10 : ℝ) * (x + Real.pi) ^ 2 +
        (x ^ 3 / 3 - Real.pi ^ 2 * x - 2 * Real.pi ^ 3 / 3) / (10 * Real.pi) := by
  let G : ℝ → ℝ := fun t ↦
    (7 / 10 : ℝ) * (t + Real.pi) ^ 2 + (t ^ 3 / 3 - Real.pi ^ 2 * t) / (10 * Real.pi)
  let g : ℝ → ℝ := fun t ↦ (7 / 5 : ℝ) * (t + Real.pi) + (t ^ 2 - Real.pi ^ 2) / (10 * Real.pi)
  have hd : ∀ t ∈ uIcc (-Real.pi) x, HasDerivAt G (g t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ u + Real.pi) 1 t := (hasDerivAt_id t).add_const Real.pi
    have h2a : HasDerivAt (fun u : ℝ ↦ Real.pi ^ 2 * u) (Real.pi ^ 2 * 1) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi ^ 2)
    convert ((hlin.pow 2).const_mul (7 / 10 : ℝ)).add
      ((((hasDerivAt_pow 3 t).div_const 3).sub h2a).div_const (10 * Real.pi)) using 1
    dsimp only [g]; field_simp [Real.pi_ne_zero]; ring
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  rw [intervalIntegral.integral_congr fun t _ ↦ integral_fig1LinearSource t,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable _ _)]
  dsimp only [G]; field_simp [Real.pi_ne_zero]; ring

/-- `fig1LinearSource` belongs to `IsHeatSource 1 3 (7 / 5)`. -/
theorem fig1Linear_isHeatSource : IsHeatSource 1 3 (7 / 5) fig1LinearSource := by
  refine isHeatSource_of_ae_bounds_of_nonneg (by norm_num)
    continuous_fig1LinearSource.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦
      ⟨(fig1LinearSource_mem_Ioo hx).1.le, (fig1LinearSource_mem_Ioo hx).2.le⟩) ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le neg_pi_le_pi, integral_fig1LinearSource Real.pi]
  field_simp [Real.pi_ne_zero]; ring

/-- `robinSol (1 / 2) fig1LinearSource` solves the Robin boundary value problem for
`fig1LinearSource`. -/
theorem fig1Linear_isRobinSol :
    IsRobinSol (1 / 2) fig1LinearSource (robinSol (1 / 2) fig1LinearSource) :=
  isRobinSol_robinSol (by norm_num) fig1Linear_isHeatSource.intervalIntegrable

private lemma robinSol_fig1Linear_sub_neg_pi {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    robinSol (1 / 2) fig1LinearSource x - robinSol (1 / 2) fig1LinearSource (-Real.pi) =
      (2 / 3 : ℝ) * Real.pi ^ 2 +
        (Real.pi * (Real.pi + 6) / (30 * (Real.pi + 2))) * (x + Real.pi) -
        (7 / 10 : ℝ) * x ^ 2 - x ^ 3 / (30 * Real.pi) := by
  have hii := fig1Linear_isHeatSource.intervalIntegrable
  rw [robinSol_eq_antideriv (by norm_num) hii hx,
    robinSol_eq_antideriv (by norm_num) hii ⟨le_rfl, neg_pi_le_pi⟩,
    integral_fig1LinearSource Real.pi, integral_id_mul_fig1LinearSource,
    double_integral_fig1LinearSource x, double_integral_fig1LinearSource (-Real.pi),
    robinParam_def]
  have h1 : 1 + (1 / 2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have h2 : Real.pi + 2 ≠ 0 := by positivity [Real.pi_pos]
  field_simp [Real.pi_ne_zero, h1, h2]; ring

/-! ### Extremal, non-extremal, and multi-regime oscillation witnesses -/

/-- Extremal witness for parameters `m = 1`, `M = 3`, `s = 7 / 5`, `α = 1 / 2`:
`(1 + δ) * l < δ * (π - l)` holds so `maxOscAlphaCrit (π / 5) (1 / 2) = 0 < 1 / 2`,
the interior optimal center satisfies `0 < a_g < π - π / 5`, and `fig1ExtremalSource` attains
`(3 - 1) * maxOscTheta (1 / 2) (π / 5) (1 / 2)`. -/
theorem witness_fig1_extremal :
    (0 < (1 / 2 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 7 / 5 ∧ (7 / 5 : ℝ) < 3) ∧
    Real.pi * (7 / 5 - 1) / (3 - 1) = Real.pi / 5 ∧
    (1 : ℝ) / (3 - 1) = 1 / 2 ∧
    (1 + 1 / 2 : ℝ) * (Real.pi / 5) < (1 / 2 : ℝ) * (Real.pi - Real.pi / 5) ∧
    maxOscAlphaCrit (Real.pi / 5) (1 / 2) = 0 ∧
    maxOscAlphaCrit (Real.pi / 5) (1 / 2) < 1 / 2 ∧
    maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2) =
      maxOscCandCenter (1 / 2) (Real.pi / 5) (1 / 2) ∧
    (0 < maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2) ∧
      maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2) < Real.pi - Real.pi / 5) ∧
    IsHeatSource 1 3 (7 / 5) fig1ExtremalSource ∧
    IsRobinSol (1 / 2) fig1ExtremalSource (robinSol (1 / 2) fig1ExtremalSource) ∧
    rodOsc (robinSol (1 / 2) fig1ExtremalSource) =
      (3 - 1) * maxOscTheta (1 / 2) (Real.pi / 5) (1 / 2) ∧
    0 < rodOsc (robinSol (1 / 2) fig1ExtremalSource) := by
  have hl := pi_div_mem_Ioo (k := 5) (by norm_num)
  have hregime : (1 + 1 / 2 : ℝ) * (Real.pi / 5) < (1 / 2 : ℝ) * (Real.pi - Real.pi / 5) := by
    linarith [Real.pi_pos]
  have hcrit0 : maxOscAlphaCrit (Real.pi / 5) (1 / 2) = 0 := maxOscAlphaCrit_of_le hregime.le
  have hcrit_lt : maxOscAlphaCrit (Real.pi / 5) (1 / 2) < 1 / 2 := by rw [hcrit0]; norm_num
  have hcen_eq := maxOscCenter_of_crit_lt (by norm_num) hl (by norm_num) hcrit_lt
  have hcen_pos := (maxOscCenter_mem (α := 1 / 2) (δ := 1 / 2) (by norm_num) hl (by norm_num)).1.1
  have hcen_lt : maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2) < Real.pi - Real.pi / 5 := by
    rw [hcen_eq]; exact maxOscCandCenter_lt_sub_of_le (by norm_num) hl (by norm_num) hregime.le
  have hres := rodOsc_robinSol_const_add_mul_maxOscCenter (α := 1 / 2) (m := 1) (M := 3)
    (s := 7 / 5) (l := Real.pi / 5) (by norm_num) (by norm_num) (by norm_num) hl (by ring)
  have hosc_eq : rodOsc (robinSol (1 / 2) fig1ExtremalSource) =
      (3 - 1) * maxOscTheta (1 / 2) (Real.pi / 5) (1 / 2) := by
    simpa only [fig1ExtremalSource_def, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
      show (3 : ℝ) - 1 = 2 by norm_num] using hres.2.2
  have hosc_pos : 0 < rodOsc (robinSol (1 / 2) fig1ExtremalSource) := by
    rw [hosc_eq]; exact mul_pos (by norm_num) (maxOscTheta_pos (by norm_num) hl (by norm_num))
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by ring, by norm_num, hregime,
    hcrit0, hcrit_lt, hcen_eq, ⟨hcen_pos, hcen_lt⟩, fig1Extremal_isHeatSource,
    fig1Extremal_isRobinSol, hosc_eq, hosc_pos⟩

/-- Non-extremal witness for `m = 1`, `M = 3`, `s = 7 / 5`, `α = 1 / 2`: `fig1LinearSource` is
continuous with values in `[6 / 5, 8 / 5] ⊂ (1, 3)`, satisfies `IsHeatSource 1 3 (7 / 5)` and
`IsRobinSol`, differs from both `fig1ExtremalSource` and its reflection a.e. on `[-π, π]`, and
achieves strictly smaller oscillation than `(3 - 1) * maxOscTheta (1 / 2) (π / 5) (1 / 2)`. -/
theorem witness_fig1_nonextremal :
    Continuous fig1LinearSource ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, fig1LinearSource x ∈ Set.Icc (6 / 5 : ℝ) (8 / 5)) ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, 1 < fig1LinearSource x ∧ fig1LinearSource x < 3) ∧
    IsHeatSource 1 3 (7 / 5) fig1LinearSource ∧
    IsRobinSol (1 / 2) fig1LinearSource (robinSol (1 / 2) fig1LinearSource) ∧
    ¬ (fig1LinearSource =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] fig1ExtremalSource) ∧
    ¬ (fig1LinearSource =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      (fun x ↦ fig1ExtremalSource (-x))) ∧
    rodOsc (robinSol (1 / 2) fig1LinearSource) <
      (3 - 1) * maxOscTheta (1 / 2) (Real.pi / 5) (1 / 2) := by
  have hne_ext : ∀ y : ℝ, fig1ExtremalSource y = 1 ∨ fig1ExtremalSource y = 3 := fun y ↦ by
    rw [fig1ExtremalSource_apply]
    by_cases hy : y ∈ heatInterval (maxOscCenter (1 / 2) (Real.pi / 5) (1 / 2)) (Real.pi / 5)
    · right; rw [Set.indicator_of_mem hy, Pi.one_apply]; norm_num
    · left; rw [Set.indicator_of_notMem hy]; norm_num
  have hne1 : ¬ (fig1LinearSource =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      fig1ExtremalSource) := not_ae_eq_of_forall_mem_Icc_ne fun x hx ↦ by
    have h := fig1LinearSource_mem_Icc hx; rcases hne_ext x with h1 | h3 <;> linarith [h.1, h.2]
  have hne2 : ¬ (fig1LinearSource =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      (fun x ↦ fig1ExtremalSource (-x))) := not_ae_eq_of_forall_mem_Icc_ne fun x hx ↦ by
    have h := fig1LinearSource_mem_Icc hx; rcases hne_ext (-x) with h1 | h3 <;> linarith [h.1, h.2]
  let u := robinSol (1 / 2) fig1LinearSource
  have hii := fig1Linear_isHeatSource.intervalIntegrable
  have hmin_le : ∀ y ∈ Set.Icc (-Real.pi) Real.pi, u (-Real.pi) ≤ u y := fun y hy ↦ by
    have hmin := min_endpoint_le_robinSol (α := 1 / 2) (by norm_num) hii
      (fig1Linear_isHeatSource.ae_nonneg (by norm_num)) hy
    have hdiff_pi : u Real.pi - u (-Real.pi) = 4 * Real.pi ^ 2 / (15 * (Real.pi + 2)) := by
      dsimp only [u]; rw [robinSol_fig1Linear_sub_neg_pi ⟨neg_pi_le_pi, le_rfl⟩]
      have h2 : Real.pi + 2 ≠ 0 := by positivity [Real.pi_pos]
      field_simp [Real.pi_ne_zero, h2]; ring
    have hle_pi : u (-Real.pi) ≤ u Real.pi := by
      linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 / (15 * (Real.pi + 2)) by positivity [Real.pi_pos]]
    rwa [min_eq_left hle_pi] at hmin
  have hosc_ub : rodOsc u ≤ (147 / 200 : ℝ) * Real.pi ^ 2 := by
    rw [rodOsc_le_iff (continuousOn_robinSol (by norm_num) hii)]; intro x hx y hy
    have hsub := robinSol_fig1Linear_sub_neg_pi hx
    let C₁ : ℝ := Real.pi * (Real.pi + 6) / (30 * (Real.pi + 2))
    have hC₁_le : C₁ ≤ Real.pi / 15 := by
      have hpi2 : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      dsimp only [C₁]; rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hcub : -(x ^ 3 / (30 * Real.pi)) ≤ x ^ 2 / 30 := by
      have hnn : 0 ≤ (Real.pi + x) * x ^ 2 / (30 * Real.pi) :=
        div_nonneg (mul_nonneg (by linarith [hx.1]) (sq_nonneg x)) (by positivity [Real.pi_pos])
      have hid : (Real.pi + x) * x ^ 2 / (30 * Real.pi) = x ^ 2 / 30 + x ^ 3 / (30 * Real.pi) := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsq : C₁ * x - (2 / 3 : ℝ) * x ^ 2 ≤ (3 / 8 : ℝ) * C₁ ^ 2 := by
      linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) * (x - (3 / 4 : ℝ) * C₁) ^ 2 by positivity]
    have hC₁_pi : C₁ * Real.pi ≤ Real.pi ^ 2 / 15 := by nlinarith [Real.pi_pos]
    have hsq_le : C₁ ^ 2 ≤ (Real.pi / 15) ^ 2 := by
      rw [sq_le_sq₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])]; exact hC₁_le
    calc u x - u y ≤ u x - u (-Real.pi) := by linarith [hmin_le y hy]
      _ = (2 / 3 : ℝ) * Real.pi ^ 2 + C₁ * Real.pi + (C₁ * x - (2 / 3 : ℝ) * x ^ 2) +
          (-(x ^ 3 / (30 * Real.pi)) - x ^ 2 / 30) := by
          dsimp only [u]; rw [hsub]; dsimp only [C₁]; ring
      _ ≤ (2 / 3 : ℝ) * Real.pi ^ 2 + Real.pi ^ 2 / 15 + (3 / 8 : ℝ) * (Real.pi / 15) ^ 2 := by
        linarith [hcub, hsq, hC₁_pi, hsq_le]
      _ = (147 / 200 : ℝ) * Real.pi ^ 2 := by ring
  have htheta_lb : (43 / 100 : ℝ) * Real.pi ^ 2 < maxOscTheta (1 / 2) (Real.pi / 5) (1 / 2) := by
    rw [maxOscTheta_of_crit_lt (by norm_num) witness_fig1_extremal.2.2.2.2.2.1]
    have hden_pos : 0 < (Real.pi ^ 2 * (1 / 2) + 2 * Real.pi * (Real.pi / 5) -
        (Real.pi / 5) ^ 2) * (1 / 2 : ℝ) ^ 2 +
        2 * (Real.pi * (1 / 2) + Real.pi / 5) * (1 / 2) + 1 / 2 := by
      rw [show Real.pi ^ 2 * (1 / 2) + 2 * Real.pi * (Real.pi / 5) - (Real.pi / 5) ^ 2 =
        (43 / 50 : ℝ) * Real.pi ^ 2 by ring]; positivity [Real.pi_pos]
    have hterm_pos : 0 < (1 / 2 : ℝ) * ((1 + 1 / 2) * (Real.pi / 5) ^ 2 /
        ((Real.pi ^ 2 * (1 / 2) + 2 * Real.pi * (Real.pi / 5) - (Real.pi / 5) ^ 2) *
          (1 / 2 : ℝ) ^ 2 + 2 * (Real.pi * (1 / 2) + Real.pi / 5) * (1 / 2) + 1 / 2)) :=
      mul_pos (by norm_num) (div_pos (by positivity [Real.pi_pos]) hden_pos)
    linarith [show Real.pi * (Real.pi / 5) + Real.pi ^ 2 * (1 / 2) / 2 - (Real.pi / 5) ^ 2 / 2 =
      (43 / 100 : ℝ) * Real.pi ^ 2 by ring]
  have hosc_lt : rodOsc u < (3 - 1) * maxOscTheta (1 / 2) (Real.pi / 5) (1 / 2) := by
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; nlinarith
  exact ⟨continuous_fig1LinearSource, fun _ hx ↦ fig1LinearSource_mem_Icc hx,
    fun _ hx ↦ fig1LinearSource_mem_Ioo hx, fig1Linear_isHeatSource, fig1Linear_isRobinSol,
    hne1, hne2, hosc_lt⟩

private lemma maxOscCandCenter_pi_half_quarter_bounds :
    Real.pi - Real.pi / 2 < maxOscCandCenter (1 / 10) (Real.pi / 2) (1 / 4) ∧
    maxOscCandCenter 2 (Real.pi / 2) (1 / 4) < Real.pi - Real.pi / 2 := by
  have hl := pi_div_mem_Ioo (k := 2) (by norm_num)
  constructor
  · rw [maxOscCandCenter_def, robinParam_def]
    have hD := maxOscCandCenter_denom_pos (α := 1 / 10) (δ := 1 / 4) (by norm_num) hl (by norm_num)
    rw [robinParam_def] at hD
    have h1 : 0 < 1 + (1 / 10 : ℝ) * Real.pi := by positivity [Real.pi_pos]
    rw [lt_div_iff₀ (mul_pos h1 hD)]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hid : (Real.pi - Real.pi / 2) * ((1 + (1 / 10 : ℝ) * Real.pi) * (1 / 4 +
          2 * (Real.pi / 2) * ((1 / 10 : ℝ) / (1 + (1 / 10) * Real.pi)) -
          (Real.pi / 2) ^ 2 * ((1 / 10 : ℝ) / (1 + (1 / 10) * Real.pi)) ^ 2)) =
        Real.pi * (100 * (1 + (1 / 10) * Real.pi) ^ 2 + 40 * Real.pi * (1 + (1 / 10) * Real.pi) -
          Real.pi ^ 2) / (800 * (1 + (1 / 10) * Real.pi)) := by field_simp [h1.ne']; ring
    rw [hid, div_lt_iff₀ (by positivity [Real.pi_pos])]; nlinarith [Real.pi_pos]
  · rw [maxOscCandCenter_def, robinParam_def]
    have hD := maxOscCandCenter_denom_pos (α := 2) (δ := 1 / 4) (by norm_num) hl (by norm_num)
    rw [robinParam_def] at hD
    have h1 : 0 < 1 + (2 : ℝ) * Real.pi := by positivity [Real.pi_pos]
    rw [div_lt_iff₀ (mul_pos h1 hD)]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hid : (Real.pi - Real.pi / 2) * ((1 + (2 : ℝ) * Real.pi) * (1 / 4 +
          2 * (Real.pi / 2) * ((2 : ℝ) / (1 + 2 * Real.pi)) -
          (Real.pi / 2) ^ 2 * ((2 : ℝ) / (1 + 2 * Real.pi)) ^ 2)) =
        Real.pi * ((1 + 2 * Real.pi) ^ 2 + 8 * Real.pi * (1 + 2 * Real.pi) - 4 * Real.pi ^ 2) /
          (8 * (1 + 2 * Real.pi)) := by field_simp [h1.ne']; ring
    rw [hid, lt_div_iff₀ (by positivity [Real.pi_pos])]; nlinarith [Real.pi_pos]

/-- Two-regime boundary vs. interior maximizer witness for parameters `m = 1`, `M = 5`, `s = 3`
(`l = π / 2`, `δ = 1 / 4`, where `δ * (π - l) < (1 + δ) * l` and `0 < α_g`):
`α = 1 / 10 ≤ α_g` yields boundary maximizer `a_g = π / 2`, whereas `α = 2 > α_g` yields
strictly interior maximizer `0 < a_g < π / 2`. -/
theorem witness_two_regime_boundary_and_interior :
    (0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 3 ∧ (3 : ℝ) < 5) ∧
    Real.pi * (3 - 1) / (5 - 1) = Real.pi / 2 ∧
    (1 : ℝ) / (5 - 1) = 1 / 4 ∧
    (1 / 4 : ℝ) * (Real.pi - Real.pi / 2) < (1 + 1 / 4 : ℝ) * (Real.pi / 2) ∧
    0 < maxOscAlphaCrit (Real.pi / 2) (1 / 4) ∧
    (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ maxOscAlphaCrit (Real.pi / 2) (1 / 4)) ∧
    maxOscCenter (1 / 10) (Real.pi / 2) (1 / 4) = Real.pi / 2 ∧
    maxOscAlphaCrit (Real.pi / 2) (1 / 4) < 2 ∧
    (0 < maxOscCenter 2 (Real.pi / 2) (1 / 4) ∧
      maxOscCenter 2 (Real.pi / 2) (1 / 4) < Real.pi / 2) ∧
    (let fBd : ℝ → ℝ := fun y ↦ 1 + 4 * (Set.Icc 0 Real.pi).indicator 1 y;
      IsHeatSource 1 5 3 fBd ∧ IsRobinSol (1 / 10) fBd (robinSol (1 / 10) fBd) ∧
      rodOsc (robinSol (1 / 10) fBd) = (5 - 1) * maxOscTheta (1 / 10) (Real.pi / 2) (1 / 4)) ∧
    (let fIn : ℝ → ℝ := fun y ↦ 1 + 4 * (heatInterval
        (maxOscCenter 2 (Real.pi / 2) (1 / 4)) (Real.pi / 2)).indicator 1 y;
      IsHeatSource 1 5 3 fIn ∧ IsRobinSol 2 fIn (robinSol 2 fIn) ∧
      rodOsc (robinSol 2 fIn) = (5 - 1) * maxOscTheta 2 (Real.pi / 2) (1 / 4)) := by
  have hl := pi_div_mem_Ioo (k := 2) (by norm_num)
  have hregime : (1 / 4 : ℝ) * (Real.pi - Real.pi / 2) < (1 + 1 / 4 : ℝ) * (Real.pi / 2) := by
    linarith [Real.pi_pos]
  have hcrit_eq := maxOscAlphaCrit_of_lt hregime
  obtain ⟨hcand_gt, hcand_lt⟩ := maxOscCandCenter_pi_half_quarter_bounds
  have hle_crit : (1 / 10 : ℝ) ≤ maxOscAlphaCrit (Real.pi / 2) (1 / 4) := by
    rw [hcrit_eq]
    exact ((sub_lt_maxOscCandCenter_iff (by norm_num) hl (by norm_num)).mp hcand_gt).le
  have hcen_bd : maxOscCenter (1 / 10) (Real.pi / 2) (1 / 4) = Real.pi / 2 := by
    rw [maxOscCenter_of_le (by norm_num) hl (by norm_num) hregime hle_crit]; ring
  have hcrit_lt : maxOscAlphaCrit (Real.pi / 2) (1 / 4) < 2 := by
    rw [hcrit_eq]; exact (maxOscCandCenter_lt_sub_iff (by norm_num) hl (by norm_num)).mp hcand_lt
  have hcen_in_lt : maxOscCenter 2 (Real.pi / 2) (1 / 4) < Real.pi / 2 := by
    rw [maxOscCenter_of_crit_lt (by norm_num) hl (by norm_num) hcrit_lt]; linarith [hcand_lt]
  have h_bd_int : Set.Icc 0 Real.pi =
      heatInterval (maxOscCenter (1 / 10) (Real.pi / 2) (1 / 4)) (Real.pi / 2) := by
    rw [Icc_zero_pi_eq_heatInterval, hcen_bd]; ring_nf
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by ring, by norm_num, hregime,
    (maxOscAlphaCrit_pos_iff hl (by norm_num)).mpr hregime, ⟨by norm_num, hle_crit⟩, hcen_bd,
    hcrit_lt, ⟨(maxOscCenter_mem (α := 2) (δ := 1 / 4) (by norm_num) hl (by norm_num)).1.1,
      hcen_in_lt⟩, ?_, ?_⟩
  · simpa only [h_bd_int, show (1 : ℝ) / (5 - 1) = 1 / 4 by norm_num,
      show (5 : ℝ) - 1 = 4 by norm_num] using rodOsc_robinSol_const_add_mul_maxOscCenter
        (α := 1 / 10) (m := 1) (M := 5) (s := 3) (l := Real.pi / 2) (by norm_num) (by norm_num)
        (by norm_num) hl (by ring)
  · simpa only [show (1 : ℝ) / (5 - 1) = 1 / 4 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num]
      using rodOsc_robinSol_const_add_mul_maxOscCenter (α := 2) (m := 1) (M := 5) (s := 3)
        (l := Real.pi / 2) (by norm_num) (by norm_num) (by norm_num) hl (by ring)

/-- Left-peak regime witness for `α = 1`, `δ = 2`, `l = 1 / 2`, `a = π - 1 / 2`:
`l * (1 + δ) < a * (δ + l * c_α)`, so `bgSol` attains its maximum to the left of `I(a, l)`
with oscillation strictly exceeding `maxOscH` while remaining strictly below `maxOscTheta`. -/
theorem witness_left_peak_regime :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 Real.pi ∧
    (Real.pi - 1 / 2) ∈ Set.Icc 0 (Real.pi - 1 / 2) ∧
    (1 + 2 : ℝ) * (1 / 2) ≤ 2 * (Real.pi - 1 / 2) ∧
    maxOscAlphaCrit (1 / 2) 2 = 0 ∧
    (1 / 2 : ℝ) * (1 + 2) < (Real.pi - 1 / 2) * (2 + (1 / 2) * robinParam 1) ∧
    IsMaxOn (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) (Set.Icc (-Real.pi) Real.pi)
      ((1 / 2) * (1 - (Real.pi - 1 / 2) * robinParam 1) / 2) ∧
    maxOscH 1 (Real.pi - 1 / 2) (1 / 2) 2 < rodOsc (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) ∧
    rodOsc (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) < maxOscTheta 1 (1 / 2) 2 ∧
    IsHeatSource 2 3 (2 + 1 / (2 * Real.pi)) (bgSource 2 (Real.pi - 1 / 2) (1 / 2)) ∧
    IsRobinSol 1 (bgSource 2 (Real.pi - 1 / 2) (1 / 2))
      (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hl : (1 / 2 : ℝ) ∈ Set.Ioo 0 Real.pi := ⟨by norm_num, by linarith⟩
  have ha : Real.pi - 1 / 2 ∈ Set.Icc 0 (Real.pi - 1 / 2) := ⟨by linarith, le_rfl⟩
  have hreg : (1 + 2 : ℝ) * (1 / 2) ≤ 2 * (Real.pi - 1 / 2) := by linarith
  have hcrit0 : maxOscAlphaCrit (1 / 2) 2 = 0 := maxOscAlphaCrit_of_le hreg
  have hleft : (1 / 2 : ℝ) * (1 + 2) < (Real.pi - 1 / 2) * (2 + (1 / 2) * robinParam 1) := by
    have hc := robinParam_pos (by norm_num : (0 : ℝ) < 1); nlinarith
  have hlt_theta : rodOsc (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) < maxOscTheta 1 (1 / 2) 2 := by
    have hle := rodOsc_bgSol_le_maxOscTheta (α := 1) (δ := 2) (l := 1 / 2)
      (by norm_num) (by norm_num) hl (Real.pi - 1 / 2) ha
    have hcen_lt : maxOscCenter 1 (1 / 2) 2 < Real.pi - 1 / 2 := by
      rw [maxOscCenter_of_crit_lt (by norm_num) hl (by norm_num) (by rw [hcrit0]; norm_num)]
      exact maxOscCandCenter_lt_sub_of_le (by norm_num) hl (by norm_num) hreg
    exact lt_of_le_of_ne hle fun heq ↦ hcen_lt.ne'
      ((rodOsc_bgSol_eq_maxOscTheta_iff (by norm_num) (by norm_num) hl ha).mp heq)
  have hhs : IsHeatSource 2 3 (2 + 1 / (2 * Real.pi)) (bgSource 2 (Real.pi - 1 / 2) (1 / 2)) := by
    have hs : ((3 : ℝ) - 2) * (1 / 2) = Real.pi * ((2 + 1 / (2 * Real.pi)) - 2) := by
      field_simp [Real.pi_ne_zero]; ring
    have heq : bgSource 2 (Real.pi - 1 / 2) (1 / 2) =
        fun x ↦ 2 + (3 - 2) * (heatInterval (Real.pi - 1 / 2) (1 / 2)).indicator 1 x := by
      ext x; rw [bgSource_apply]; ring
    rw [heq]; exact isHeatSource_const_add_mul_indicator_heatInterval (by norm_num) (by norm_num)
      hl.1.le (by linarith) (by linarith) hs
  have hrs : IsRobinSol 1 (bgSource 2 (Real.pi - 1 / 2) (1 / 2))
      (bgSol 1 2 (Real.pi - 1 / 2) (1 / 2)) := by
    rw [show bgSol 1 2 (Real.pi - 1 / 2) (1 / 2) = robinSol 1 (bgSource 2 (Real.pi - 1 / 2) (1 / 2))
      from funext fun x ↦ bgSol_def 1 2 (Real.pi - 1 / 2) (1 / 2) x]
    exact isRobinSol_robinSol (by norm_num)
      (intervalIntegrable_bgSource 2 (Real.pi - 1 / 2) (1 / 2))
  exact ⟨hl, ha, hreg, hcrit0, hleft,
    bgSol_isMaxOn_of_gt (α := 1) (δ := 2) (a := Real.pi - 1 / 2) (l := 1 / 2) (by norm_num)
      (by norm_num) hl ha hleft,
    maxOscH_lt_rodOsc_bgSol (α := 1) (δ := 2) (a := Real.pi - 1 / 2) (l := 1 / 2) (by norm_num)
      (by norm_num) hl ha hleft,
    hlt_theta, hhs, hrs⟩

/-! ### Spot temperature and edge-gap regime witnesses -/

/-- Interior and boundary regime witnesses for single-interval spot heating:
- interior regime at `α = 2`, `x₀ = π / 4`, `l = π / 2` (`α_m = 0 < 2`, `a_m < π / 2`);
- boundary regime at `α = 1 / 4`, `x₀ = 3π / 4`, `l = π / 2` (`α_m = 2 / π ≥ 1 / 4`,
  `a_m = π / 2`);
together with joint `IsHeatSource 1 3 2` and `IsRobinSol` realizations. -/
theorem witness_lemma1_both_regimes :
    (maxSpotAlphaCrit (Real.pi / 4) (Real.pi / 2) = 0 ∧
      maxSpotAlphaCrit (Real.pi / 4) (Real.pi / 2) < 2 ∧
      maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2) =
        (Real.pi / 4) * (1 - (Real.pi / 2) * robinParam 2) ∧
      maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2) < Real.pi - Real.pi / 2 ∧
      StrictMonoOn (spotTempFn 2 (Real.pi / 4) (Real.pi / 2))
        (Set.Icc (-Real.pi + Real.pi / 2) (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2))) ∧
      StrictAntiOn (spotTempFn 2 (Real.pi / 4) (Real.pi / 2))
        (Set.Icc (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2)) (Real.pi - Real.pi / 2)) ∧
      IsMaxOn (spotTempFn 2 (Real.pi / 4) (Real.pi / 2))
        (Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2))
        (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2)) ∧
      spotTempFn 2 (Real.pi / 4) (Real.pi / 2) (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2)) =
        maxSpotTemp 2 (Real.pi / 4) (Real.pi / 2) ∧
      (let fIn : ℝ → ℝ := fun y ↦ 1 + 2 * (heatInterval
          (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2)) (Real.pi / 2)).indicator 1 y;
        let fAlt : ℝ → ℝ := fun y ↦ 1 + 2 * (heatInterval 0 (Real.pi / 2)).indicator 1 y;
        IsHeatSource 1 3 2 fIn ∧ IsHeatSource 1 3 2 fAlt ∧
        IsRobinSol 2 fIn (robinSol 2 fIn) ∧
        robinSol 2 fIn (Real.pi / 4) =
          1 * unitRodTemp 2 (Real.pi / 4) + (3 - 1) * maxSpotTemp 2 (Real.pi / 4) (Real.pi / 2) ∧
        robinSol 2 fAlt (Real.pi / 4) < robinSol 2 fIn (Real.pi / 4))) ∧
    (maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) = 2 / Real.pi ∧
      (1 / 4 : ℝ) ≤ maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) ∧
      maxSpotCenter (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) = Real.pi - Real.pi / 2 ∧
      StrictMonoOn (spotTempFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))
        (Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2)) ∧
      IsMaxOn (spotTempFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))
        (Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2)) (Real.pi - Real.pi / 2) ∧
      spotTempFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) (Real.pi - Real.pi / 2) =
        maxSpotTemp (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) ∧
      (let fBd : ℝ → ℝ := fun y ↦ 1 + 2 * (Set.Icc 0 Real.pi).indicator 1 y;
        IsHeatSource 1 3 2 fBd ∧ IsRobinSol (1 / 4) fBd (robinSol (1 / 4) fBd) ∧
        robinSol (1 / 4) fBd (3 * Real.pi / 4) =
          1 * unitRodTemp (1 / 4) (3 * Real.pi / 4) +
            (3 - 1) * maxSpotTemp (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))) := by
  have hl := pi_div_mem_Ioo (k := 2) (by norm_num)
  have hx1_ico : Real.pi / 4 ∈ Set.Ico 0 Real.pi :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx1_icc : Real.pi / 4 ∈ Set.Icc 0 Real.pi := Ico_subset_Icc_self hx1_ico
  have hcrit1_0 : maxSpotAlphaCrit (Real.pi / 4) (Real.pi / 2) = 0 := by
    rw [maxSpotAlphaCrit_def]; split_ifs with h <;> [exfalso; rfl]; linarith [Real.pi_pos]
  have hcrit1_lt : maxSpotAlphaCrit (Real.pi / 4) (Real.pi / 2) < 2 := by rw [hcrit1_0]; norm_num
  have hlt1 := (maxSpotAlphaCrit_lt_iff (by norm_num) hl hx1_ico).mp hcrit1_lt
  have hcen1_eq : maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2) =
      (Real.pi / 4) * (1 - (Real.pi / 2) * robinParam 2) := by
    rw [maxSpotCenter_def, min_eq_left hlt1.le]
  have hpart1 := lemma1_part1_gt (α := 2) (x₀ := Real.pi / 4) (l := Real.pi / 2)
    (by norm_num) hl hx1_ico hcrit1_lt
  have hmin_max1 := lemma1_isMinOn_isMaxOn (α := 2) (x₀ := Real.pi / 4) (l := Real.pi / 2)
    (by norm_num) hx1_icc hl
  have hcen1_mem := maxSpotCenter_mem_Icc (α := 2) (by norm_num) hx1_icc hl
  have hcen1_pos : 0 < maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2) := by
    rw [hcen1_eq]; have hc := robinParam_pos (by norm_num : (0 : ℝ) < 2)
    have h1 : 0 < 1 - (Real.pi / 2) * robinParam 2 := by
      linarith [pi_mul_robinParam_lt_one (by norm_num : (0 : ℝ) < 2),
        mul_lt_mul_of_pos_right (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi) hc]
    exact mul_pos (by positivity [Real.pi_pos]) h1
  have hs_132 : ((3 : ℝ) - 1) * (Real.pi / 2) = Real.pi * (2 - 1) := by ring
  let fIn : ℝ → ℝ := fun y ↦ 1 + 2 * (heatInterval
    (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2)) (Real.pi / 2)).indicator 1 y
  let fAlt : ℝ → ℝ := fun y ↦ 1 + 2 * (heatInterval 0 (Real.pi / 2)).indicator 1 y
  have hfIn_hs : IsHeatSource 1 3 2 fIn := by
    simpa only [fIn, show (3 : ℝ) - 1 = 2 by norm_num] using isHeatSource_one_add_mul (M := 3)
      (s := 2) (by norm_num) hl.1.le (by linarith [hcen1_mem.1]) (by linarith [hcen1_mem.2]) hs_132
  have hfAlt_hs : IsHeatSource 1 3 2 fAlt := by
    simpa only [fAlt, show (3 : ℝ) - 1 = 2 by norm_num] using isHeatSource_one_add_mul (M := 3)
      (s := 2) (a := 0) (by norm_num) hl.1.le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hs_132
  have hfIn_val : robinSol 2 fIn (Real.pi / 4) =
      1 * unitRodTemp 2 (Real.pi / 4) + (3 - 1) * maxSpotTemp 2 (Real.pi / 4) (Real.pi / 2) := by
    have h2 : fIn = fun y ↦ 1 + ((3 : ℝ) - 1) * (heatInterval
        (maxSpotCenter 2 (Real.pi / 4) (Real.pi / 2)) (Real.pi / 2)).indicator 1 y := by
      ext y; dsimp only [fIn]; ring
    rw [h2, robinSol_one_add_mul_indicator 2 (Real.pi / 4) (Real.pi / 2) (3 - 1) _ (by norm_num)
      ⟨by linarith [Real.pi_pos], hx1_icc.2⟩, hmin_max1.2.2.2.1]
  have hfAlt_lt : robinSol 2 fAlt (Real.pi / 4) < robinSol 2 fIn (Real.pi / 4) := by
    have h2 : fAlt = fun y ↦ 1 + ((3 : ℝ) - 1) *
        (heatInterval 0 (Real.pi / 2)).indicator 1 y := by ext y; dsimp only [fAlt]; ring
    rw [h2, robinSol_one_add_mul_indicator 2 (Real.pi / 4) (Real.pi / 2) (3 - 1) 0 (by norm_num)
      ⟨by linarith [Real.pi_pos], hx1_icc.2⟩, hfIn_val]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h0_le : spotTempFn 2 (Real.pi / 4) (Real.pi / 2) 0 ≤
        maxSpotTemp 2 (Real.pi / 4) (Real.pi / 2) := by
      rw [← hmin_max1.2.2.2.1]; exact hmin_max1.2.2.1 h0_mem
    have h0_ne : spotTempFn 2 (Real.pi / 4) (Real.pi / 2) 0 ≠
        maxSpotTemp 2 (Real.pi / 4) (Real.pi / 2) := fun heq ↦ by
      have := hmin_max1.2.2.2.2 0 h0_mem heq; linarith
    linarith [lt_of_le_of_ne h0_le h0_ne]
  have hx2_ico : 3 * Real.pi / 4 ∈ Set.Ico 0 Real.pi :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx2_icc : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi := Ico_subset_Icc_self hx2_ico
  have hcrit2_eq : maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) = 2 / Real.pi := by
    rw [maxSpotAlphaCrit_def]; split_ifs with h
    · field_simp [Real.pi_ne_zero]; ring
    · exfalso; apply h; linarith [Real.pi_pos]
  have hcrit2_ge : (1 / 4 : ℝ) ≤ maxSpotAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) := by
    rw [hcrit2_eq, le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have hpart2 := lemma1_part1_le (α := 1 / 4) (x₀ := 3 * Real.pi / 4) (l := Real.pi / 2)
    (by norm_num) hl hx2_ico hcrit2_ge
  have hmin_max2 := lemma1_isMinOn_isMaxOn (α := 1 / 4) (x₀ := 3 * Real.pi / 4) (l := Real.pi / 2)
    (by norm_num) hx2_icc hl
  let fBd : ℝ → ℝ := fun y ↦ 1 + 2 * (Set.Icc 0 Real.pi).indicator 1 y
  have hfBd_hs : IsHeatSource 1 3 2 fBd := by
    simpa only [fBd, Icc_zero_pi_eq_heatInterval, show (3 : ℝ) - 1 = 2 by norm_num] using
      isHeatSource_one_add_mul (M := 3) (s := 2) (by norm_num) hl.1.le
        (by linarith [Real.pi_pos]) (by linarith) hs_132
  have hfBd_val : robinSol (1 / 4) fBd (3 * Real.pi / 4) =
      1 * unitRodTemp (1 / 4) (3 * Real.pi / 4) +
        (3 - 1) * maxSpotTemp (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) := by
    have h2 : fBd = fun y ↦ 1 + ((3 : ℝ) - 1) *
        (heatInterval (Real.pi - Real.pi / 2) (Real.pi / 2)).indicator 1 y := by
      ext y; dsimp only [fBd]; rw [Icc_zero_pi_eq_heatInterval]; ring
    rw [h2, robinSol_one_add_mul_indicator (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) (3 - 1)
      (Real.pi - Real.pi / 2) (by norm_num) ⟨by linarith [Real.pi_pos], hx2_icc.2⟩,
      ← hpart2.2, hmin_max2.2.2.2.1]
  exact ⟨⟨hcrit1_0, hcrit1_lt, hcen1_eq, hcen1_eq ▸ hlt1, hpart1.1, hpart1.2, hmin_max1.2.2.1,
      hmin_max1.2.2.2.1, hfIn_hs, hfAlt_hs,
      isRobinSol_robinSol (by norm_num) hfIn_hs.intervalIntegrable, hfIn_val, hfAlt_lt⟩,
    ⟨hcrit2_eq, hcrit2_ge, hpart2.2, hpart2.1, hpart2.2 ▸ hmin_max2.2.2.1,
      hpart2.2 ▸ hmin_max2.2.2.2.1, hfBd_hs,
      isRobinSol_robinSol (by norm_num) hfBd_hs.intervalIntegrable, hfBd_val⟩⟩

/-- Interior and boundary regime witnesses for the single-interval edge temperature gap:
- interior regime at `α = 2`, `x₀ = 0`, `l = π / 4` (`α_e = 0 < 2`, `a_e < 3π / 4`);
- boundary regime at `α = 1 / 4`, `x₀ = 3π / 4`, `l = π / 2` (`α_e = 6 / π ≥ 1 / 4`,
  `a_e = π / 2`);
together with joint `IsHeatSource` and `IsRobinSol` realizations. -/
theorem witness_lemma2_both_regimes :
    (edgeGapAlphaCrit 0 (Real.pi / 4) = 0 ∧
      edgeGapAlphaCrit 0 (Real.pi / 4) < 2 ∧
      edgeGapCenter 2 0 (Real.pi / 4) =
        0 + Real.pi / 4 - (Real.pi / 4) * robinParam 2 * (Real.pi + 0) ∧
      edgeGapCenter 2 0 (Real.pi / 4) < Real.pi - Real.pi / 4 ∧
      StrictMonoOn (edgeGapFn 2 0 (Real.pi / 4))
        (Set.Icc (-Real.pi + Real.pi / 4) (edgeGapCenter 2 0 (Real.pi / 4))) ∧
      StrictAntiOn (edgeGapFn 2 0 (Real.pi / 4))
        (Set.Icc (edgeGapCenter 2 0 (Real.pi / 4)) (Real.pi - Real.pi / 4)) ∧
      IsMaxOn (edgeGapFn 2 0 (Real.pi / 4))
        (Set.Icc (-Real.pi + Real.pi / 4) (Real.pi - Real.pi / 4))
        (edgeGapCenter 2 0 (Real.pi / 4)) ∧
      edgeGapFn 2 0 (Real.pi / 4) (edgeGapCenter 2 0 (Real.pi / 4)) =
        maxEdgeGap 2 0 (Real.pi / 4) ∧
      (let fIn : ℝ → ℝ := fun y ↦ 1 + 4 * (heatInterval
          (edgeGapCenter 2 0 (Real.pi / 4)) (Real.pi / 4)).indicator 1 y;
        let fAlt : ℝ → ℝ := fun y ↦ 1 + 4 * (heatInterval 0 (Real.pi / 4)).indicator 1 y;
        IsHeatSource 1 5 2 fIn ∧ IsHeatSource 1 5 2 fAlt ∧
        IsRobinSol 2 fIn (robinSol 2 fIn) ∧
        robinSol 2 fIn 0 - robinSol 2 fIn (-Real.pi) =
          1 * (unitRodTemp 2 0 - unitRodTemp 2 (-Real.pi)) +
            (5 - 1) * maxEdgeGap 2 0 (Real.pi / 4) ∧
        robinSol 2 fAlt 0 - robinSol 2 fAlt (-Real.pi) <
          robinSol 2 fIn 0 - robinSol 2 fIn (-Real.pi))) ∧
    (edgeGapAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) = 6 / Real.pi ∧
      (1 / 4 : ℝ) ≤ edgeGapAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) ∧
      edgeGapCenter (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) = Real.pi - Real.pi / 2 ∧
      StrictMonoOn (edgeGapFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))
        (Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2)) ∧
      IsMaxOn (edgeGapFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))
        (Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2)) (Real.pi - Real.pi / 2) ∧
      edgeGapFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) (Real.pi - Real.pi / 2) =
        maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) ∧
      (let fBd : ℝ → ℝ := fun y ↦ 1 + 2 * (Set.Icc 0 Real.pi).indicator 1 y;
        IsHeatSource 1 3 2 fBd ∧ IsRobinSol (1 / 4) fBd (robinSol (1 / 4) fBd) ∧
        robinSol (1 / 4) fBd (3 * Real.pi / 4) - robinSol (1 / 4) fBd (-Real.pi) =
          1 * (unitRodTemp (1 / 4) (3 * Real.pi / 4) - unitRodTemp (1 / 4) (-Real.pi)) +
            (3 - 1) * maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))) := by
  have hl1 := pi_div_mem_Ioo (k := 4) (by norm_num)
  have hx1_ico : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hx1_ioc : (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hx1_icc : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hx1_ioc
  have hcrit1_0 : edgeGapAlphaCrit 0 (Real.pi / 4) = 0 :=
    edgeGapAlphaCrit_eq_zero_of_le (by linarith [Real.pi_pos])
  have hcrit1_lt : edgeGapAlphaCrit 0 (Real.pi / 4) < 2 := by rw [hcrit1_0]; norm_num
  have hlt1 := (edgeGapAlphaCrit_lt_iff (by norm_num) hl1 hx1_ico).mp hcrit1_lt
  have hcen1_eq : edgeGapCenter 2 0 (Real.pi / 4) =
      0 + Real.pi / 4 - (Real.pi / 4) * robinParam 2 * (Real.pi + 0) := by
    rw [edgeGapCenter_def, min_eq_left hlt1.le]
  have hmono1 := strictMonoOn_edgeGapFn_left (α := 2) (x₀ := 0) (l := Real.pi / 4)
    (by norm_num) hl1 hx1_ioc
  have hanti1 := strictAntiOn_edgeGapFn_right (α := 2) (x₀ := 0) (l := Real.pi / 4)
    (by norm_num) hl1 hx1_ioc hlt1
  have hmax1 := isMaxOn_edgeGapFn (α := 2) (x₀ := 0) (l := Real.pi / 4) (by norm_num) hl1 hx1_icc
  have heval1 := edgeGapFn_edgeGapCenter_eq_maxEdgeGap (α := 2) (x₀ := 0) (l := Real.pi / 4)
    (by norm_num) hl1 hx1_icc
  have hcen1_mem := edgeGapCenter_mem_Icc (α := 2) (by norm_num) hl1 hx1_icc
  have hcen1_pos : 0 < edgeGapCenter 2 0 (Real.pi / 4) := by
    rw [hcen1_eq]; have h1 := one_sub_pi_mul_robinParam_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [Real.pi_pos]
  have hs_152 : ((5 : ℝ) - 1) * (Real.pi / 4) = Real.pi * (2 - 1) := by ring
  let fIn : ℝ → ℝ := fun y ↦ 1 + 4 * (heatInterval
    (edgeGapCenter 2 0 (Real.pi / 4)) (Real.pi / 4)).indicator 1 y
  let fAlt : ℝ → ℝ := fun y ↦ 1 + 4 * (heatInterval 0 (Real.pi / 4)).indicator 1 y
  have hfIn_hs : IsHeatSource 1 5 2 fIn := by
    simpa only [fIn, show (5 : ℝ) - 1 = 4 by norm_num] using isHeatSource_one_add_mul (M := 5)
      (s := 2) (by norm_num) hl1.1.le (by linarith [hcen1_mem.1]) (by linarith [hcen1_mem.2]) hs_152
  have hfAlt_hs : IsHeatSource 1 5 2 fAlt := by
    simpa only [fAlt, show (5 : ℝ) - 1 = 4 by norm_num] using isHeatSource_one_add_mul (M := 5)
      (s := 2) (a := 0) (by norm_num) hl1.1.le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hs_152
  have hfIn_val : robinSol 2 fIn 0 - robinSol 2 fIn (-Real.pi) =
      1 * (unitRodTemp 2 0 - unitRodTemp 2 (-Real.pi)) +
        (5 - 1) * maxEdgeGap 2 0 (Real.pi / 4) := by
    have h4 : fIn = fun y ↦ 1 + ((5 : ℝ) - 1) * (heatInterval
        (edgeGapCenter 2 0 (Real.pi / 4)) (Real.pi / 4)).indicator 1 y := by
      ext y; dsimp only [fIn]; ring
    rw [h4, edgeGap_one_add_mul_indicator 2 0 (Real.pi / 4) 5 _ (by norm_num) hx1_icc, heval1]
  have hfAlt_lt : robinSol 2 fAlt 0 - robinSol 2 fAlt (-Real.pi) <
      robinSol 2 fIn 0 - robinSol 2 fIn (-Real.pi) := by
    have h4 : fAlt = fun y ↦ 1 + ((5 : ℝ) - 1) *
        (heatInterval 0 (Real.pi / 4)).indicator 1 y := by ext y; dsimp only [fAlt]; ring
    have h0_eval : robinSol 2 fAlt 0 - robinSol 2 fAlt (-Real.pi) =
        1 * (unitRodTemp 2 0 - unitRodTemp 2 (-Real.pi)) +
          (5 - 1) * edgeGapFn 2 0 (Real.pi / 4) 0 := by
      rw [h4, edgeGap_one_add_mul_indicator 2 0 (Real.pi / 4) 5 0 (by norm_num) hx1_icc]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi + Real.pi / 4) (Real.pi - Real.pi / 4) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt_gap := edgeGapFn_lt_maxEdgeGap_of_ne (α := 2) (by norm_num) hl1 hx1_ioc h0_mem
      hcen1_pos.ne
    rw [h0_eval, hfIn_val]; linarith
  have hl2 := pi_div_mem_Ioo (k := 2) (by norm_num)
  have hx2_ico : 3 * Real.pi / 4 ∈ Set.Ico (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx2_ioc : 3 * Real.pi / 4 ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx2_icc : 3 * Real.pi / 4 ∈ Set.Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hx2_ioc
  have hcrit2_eq : edgeGapAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) = 6 / Real.pi := by
    rw [edgeGapAlphaCrit_def]; split_ifs with h
    · field_simp [Real.pi_ne_zero]; ring
    · exfalso; apply h; linarith [Real.pi_pos]
  have hcrit2_ge : (1 / 4 : ℝ) ≤ edgeGapAlphaCrit (3 * Real.pi / 4) (Real.pi / 2) := by
    rw [hcrit2_eq, le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have hle2 := (edgeGapAlphaCrit_le_iff (by norm_num) hl2 hx2_ico).mp hcrit2_ge
  have hcen2 : edgeGapCenter (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) = Real.pi - Real.pi / 2 :=
    (edgeGapCenter_eq_pi_sub_iff _ _ _).mpr hle2
  have hmono2 := strictMonoOn_edgeGapFn_of_le (by norm_num) hl2 hx2_ioc hle2
  have hmax2 : IsMaxOn (edgeGapFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2))
      (Set.Icc (-Real.pi + Real.pi / 2) (Real.pi - Real.pi / 2)) (Real.pi - Real.pi / 2) := by
    have hmax := isMaxOn_edgeGapFn (α := 1 / 4) (by norm_num) hl2 hx2_icc; rwa [hcen2] at hmax
  have heval2 : edgeGapFn (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) (Real.pi - Real.pi / 2) =
      maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) := by
    rw [← hcen2]; exact edgeGapFn_edgeGapCenter_eq_maxEdgeGap (α := 1 / 4) (by norm_num) hl2 hx2_icc
  let fBd : ℝ → ℝ := fun y ↦ 1 + 2 * (Set.Icc 0 Real.pi).indicator 1 y
  have hs_132 : ((3 : ℝ) - 1) * (Real.pi / 2) = Real.pi * (2 - 1) := by ring
  have hfBd_hs : IsHeatSource 1 3 2 fBd := by
    simpa only [fBd, Icc_zero_pi_eq_heatInterval, show (3 : ℝ) - 1 = 2 by norm_num] using
      isHeatSource_one_add_mul (M := 3) (s := 2) (by norm_num) hl2.1.le
        (by linarith [Real.pi_pos]) (by linarith) hs_132
  have hfBd_val : robinSol (1 / 4) fBd (3 * Real.pi / 4) - robinSol (1 / 4) fBd (-Real.pi) =
      1 * (unitRodTemp (1 / 4) (3 * Real.pi / 4) - unitRodTemp (1 / 4) (-Real.pi)) +
        (3 - 1) * maxEdgeGap (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) := by
    have h2 : fBd = fun y ↦ 1 + ((3 : ℝ) - 1) *
        (heatInterval (Real.pi - Real.pi / 2) (Real.pi / 2)).indicator 1 y := by
      ext y; dsimp only [fBd]; rw [Icc_zero_pi_eq_heatInterval]; ring
    rw [h2, edgeGap_one_add_mul_indicator (1 / 4) (3 * Real.pi / 4) (Real.pi / 2) 3
      (Real.pi - Real.pi / 2) (by norm_num) hx2_icc, heval2]
  exact ⟨⟨hcrit1_0, hcrit1_lt, hcen1_eq, hcen1_eq ▸ hlt1, hmono1, hanti1, hmax1, heval1, hfIn_hs,
      hfAlt_hs, isRobinSol_robinSol (by norm_num) hfIn_hs.intervalIntegrable, hfIn_val,
      hfAlt_lt⟩,
    ⟨hcrit2_eq, hcrit2_ge, hcen2, hmono2, hmax2, heval2, hfBd_hs,
      isRobinSol_robinSol (by norm_num) hfBd_hs.intervalIntegrable, hfBd_val⟩⟩

/-! ### Indicator heating and step-approximation witnesses -/

/-- Two-regime witness for the indicator heating problem (`m = 0`, `M = 1`, `s = 1 / 2`,
`l = π / 2`, `δ = 0`), with transitional threshold `α_g(π / 2, 0) = 2 / (√3 π)`:
- for `α = 1 / 4 < α_g`, the optimal interval is `E^* = [0, π]` (`a_g = π / 2`);
- for `α = 2 > α_g`, `0 < a_g < π / 2`, and the symmetric interval `E = [-π / 2, π / 2]` has
  measure `π`, defines an admissible heat source in `IsHeatSource 0 1 (1 / 2)`, differs a.e.
  from both `E^*` and `-E^*`, and produces strictly smaller oscillation. -/
theorem witness_problem1_regimes :
    maxOscAlphaCrit (Real.pi / 2) 0 = 2 / (Real.sqrt 3 * Real.pi) ∧
    (1 / 4 : ℝ) < maxOscAlphaCrit (Real.pi / 2) 0 ∧
    maxOscCenter (1 / 4) (Real.pi / 2) 0 = Real.pi / 2 ∧
    heatInterval (maxOscCenter (1 / 4) (Real.pi / 2) 0) (Real.pi / 2) = Set.Icc 0 Real.pi ∧
    IsHeatSource 0 1 (1 / 2) ((Set.Icc 0 Real.pi).indicator 1) ∧
    IsRobinSol (1 / 4) ((Set.Icc 0 Real.pi).indicator 1)
      (robinSol (1 / 4) ((Set.Icc 0 Real.pi).indicator 1)) ∧
    rodOsc (robinSol (1 / 4) ((Set.Icc 0 Real.pi).indicator 1)) =
      maxOscTheta (1 / 4) (Real.pi / 2) 0 ∧
    maxOscAlphaCrit (Real.pi / 2) 0 < 2 ∧
    (0 < maxOscCenter 2 (Real.pi / 2) 0 ∧ maxOscCenter 2 (Real.pi / 2) 0 < Real.pi / 2) ∧
    (let E : Set ℝ := Set.Icc (-Real.pi / 2) (Real.pi / 2);
      let EStar : Set ℝ := heatInterval (maxOscCenter 2 (Real.pi / 2) 0) (Real.pi / 2);
      E ⊆ Set.Icc (-Real.pi) Real.pi ∧
      volume.real E = Real.pi ∧
      IsHeatSource 0 1 (1 / 2) (E.indicator 1) ∧
      IsRobinSol 2 (E.indicator 1) (robinSol 2 (E.indicator 1)) ∧
      IsHeatSource 0 1 (1 / 2) (EStar.indicator 1) ∧
      IsRobinSol 2 (EStar.indicator 1) (robinSol 2 (EStar.indicator 1)) ∧
      ¬ (E =ᵐ[volume] EStar) ∧
      ¬ (E =ᵐ[volume] -EStar) ∧
      ¬ (E.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
        EStar.indicator 1) ∧
      ¬ (E.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
        (-EStar).indicator 1) ∧
      rodOsc (robinSol 2 (E.indicator 1)) < rodOsc (robinSol 2 (EStar.indicator 1)) ∧
      rodOsc (robinSol 2 (EStar.indicator 1)) = maxOscTheta 2 (Real.pi / 2) 0) := by
  have hl := pi_div_mem_Ioo (k := 2) (by norm_num)
  have hlt_0 : (0 : ℝ) * (Real.pi - Real.pi / 2) < (1 + 0) * (Real.pi / 2) := by
    linarith [Real.pi_pos]
  have hcrit_eq : maxOscAlphaCrit (Real.pi / 2) 0 = 2 / (Real.sqrt 3 * Real.pi) := by
    rw [maxOscAlphaCrit_of_lt hlt_0, maxOscAlphaRoot_def]
    have hrad : (1 + 0 : ℝ) * (Real.pi ^ 2 * 0 + 9 * Real.pi ^ 2 - 16 * Real.pi * (Real.pi / 2) +
        8 * (Real.pi / 2) ^ 2) = 3 * Real.pi ^ 2 := by ring
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
    have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [Real.pi_ne_zero, hsqrt3]; nlinarith [hsq3]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h14_lt : (1 / 4 : ℝ) < maxOscAlphaCrit (Real.pi / 2) 0 := by
    rw [hcrit_eq, lt_div_iff₀ (mul_pos hsqrt3_pos Real.pi_pos)]
    have hsq_lt : (Real.sqrt 3 * Real.pi) ^ 2 < 8 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [Real.pi_lt_four, Real.pi_pos]
    linarith [(abs_lt_of_sq_lt_sq' hsq_lt (by norm_num)).2]
  have hcen14 : maxOscCenter (1 / 4) (Real.pi / 2) 0 = Real.pi / 2 := by
    rw [maxOscCenter_of_le (by norm_num) hl (by norm_num) hlt_0 h14_lt.le]; ring
  have hint14 : heatInterval (maxOscCenter (1 / 4) (Real.pi / 2) 0) (Real.pi / 2) =
      Set.Icc 0 Real.pi := by rw [hcen14, Icc_zero_pi_eq_heatInterval]; ring_nf
  have hres14 := rodOsc_robinSol_const_add_mul_maxOscCenter (α := 1 / 4) (m := 0) (M := 1)
    (s := 1 / 2) (l := Real.pi / 2) (by norm_num) le_rfl (by norm_num) hl (by ring)
  simp only [sub_zero, zero_div, zero_add, one_mul, hint14] at hres14
  have hcrit_lt_2 : maxOscAlphaCrit (Real.pi / 2) 0 < 2 := by
    rw [hcrit_eq, div_lt_iff₀ (mul_pos hsqrt3_pos Real.pi_pos)]
    have h1_lt_sqrt3 : 1 < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hcen2_pos := (maxOscCenter_mem (α := 2) (δ := 0) (by norm_num) hl (by norm_num)).1.1
  have hcen2_lt : maxOscCenter 2 (Real.pi / 2) 0 < Real.pi / 2 := by
    rw [maxOscCenter_of_crit_lt (by norm_num) hl (by norm_num) hcrit_lt_2]
    have hlt := (maxOscCandCenter_lt_sub_iff (α := 2) (l := Real.pi / 2) (δ := 0) (by norm_num) hl
      (by norm_num)).mpr ((maxOscAlphaCrit_of_lt hlt_0).symm ▸ hcrit_lt_2)
    linarith
  let a := maxOscCenter 2 (Real.pi / 2) 0
  let E : Set ℝ := Set.Icc (-Real.pi / 2) (Real.pi / 2)
  let EStar : Set ℝ := heatInterval a (Real.pi / 2)
  have hE_eq : E = heatInterval 0 (Real.pi / 2) := by
    rw [heatInterval_def]; ext y; simp only [E, zero_sub, zero_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hE_sub : E ⊆ Set.Icc (-Real.pi) Real.pi :=
    Set.Icc_subset_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hE_vol : volume.real E = Real.pi := by
    dsimp only [E]; rw [Real.volume_real_Icc, max_eq_left (by linarith [Real.pi_pos])]; ring
  have hE_hs : IsHeatSource 0 1 (1 / 2) (E.indicator 1) := by
    rw [hE_eq]; simpa only [zero_add, sub_zero, one_mul] using
      isHeatSource_const_add_mul_indicator_heatInterval (m := 0) (M := 1) (s := 1 / 2)
        (a := 0) (l := Real.pi / 2) le_rfl (by norm_num) hl.1.le
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by ring)
  have hres2 := rodOsc_robinSol_const_add_mul_maxOscCenter (α := 2) (m := 0) (M := 1)
    (s := 1 / 2) (l := Real.pi / 2) (by norm_num) le_rfl (by norm_num) hl (by ring)
  simp only [sub_zero, zero_div, zero_add, one_mul] at hres2
  have hIoo_sub1 : Set.Ioo (-Real.pi / 2) (a - Real.pi / 2) ⊆ E \ EStar := fun x hx ↦ by
    refine ⟨⟨hx.1.le, (hx.2.trans (by linarith [hcen2_lt])).le⟩, ?_⟩
    dsimp only [EStar]; rw [heatInterval_def, Set.mem_Icc, not_and_or]; left; exact not_le.mpr hx.2
  have hIoo_Icc1 : Set.Ioo (-Real.pi / 2) (a - Real.pi / 2) ⊆ Set.Icc (-Real.pi) Real.pi :=
    Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith [Real.pi_pos])
      (by linarith [hcen2_lt, Real.pi_pos]))
  have hnegEStar : -EStar = heatInterval (-a) (Real.pi / 2) := by
    dsimp only [EStar]; rw [← Set.neg_preimage, heatInterval_neg]
  have hIoo_sub2 : Set.Ioo (-a + Real.pi / 2) (Real.pi / 2) ⊆ E \ (-EStar) := fun x hx ↦ by
    refine ⟨⟨(lt_trans (by linarith [hcen2_lt, Real.pi_pos]) hx.1).le, hx.2.le⟩, ?_⟩
    rw [hnegEStar, heatInterval_def, Set.mem_Icc, not_and_or]; right; exact not_le.mpr hx.1
  have hIoo_Icc2 : Set.Ioo (-a + Real.pi / 2) (Real.pi / 2) ⊆ Set.Icc (-Real.pi) Real.pi :=
    Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith [hcen2_lt, Real.pi_pos])
      (by linarith [Real.pi_pos]))
  have hlt1_iv : -Real.pi / 2 < a - Real.pi / 2 := by linarith [hcen2_pos]
  have hlt2_iv : -a + Real.pi / 2 < Real.pi / 2 := by linarith [hcen2_pos]
  have hosc_lt : rodOsc (robinSol 2 (E.indicator 1)) < rodOsc (robinSol 2 (EStar.indicator 1)) := by
    have hbg : robinSol 2 (E.indicator 1) = bgSol 2 0 0 (Real.pi / 2) := by
      ext x; rw [bgSol_def]; congr 2; ext y; rw [hE_eq, bgSource_apply, zero_add]
    rw [hres2.2.2, hbg]
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi - Real.pi / 2) :=
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hle := rodOsc_bgSol_le_maxOscTheta (α := 2) (δ := 0) (l := Real.pi / 2)
      (by norm_num) (by norm_num) hl 0 h0_mem
    exact lt_of_le_of_ne hle fun heq ↦ hcen2_pos.ne
      ((rodOsc_bgSol_eq_maxOscTheta_iff (by norm_num) (by norm_num) hl h0_mem).mp heq)
  exact ⟨hcrit_eq, h14_lt, hcen14, hint14, hres14.1, hres14.2.1, hres14.2.2, hcrit_lt_2,
    ⟨hcen2_pos, hcen2_lt⟩, hE_sub, hE_vol, hE_hs,
    isRobinSol_robinSol (by norm_num) hE_hs.intervalIntegrable, hres2.1, hres2.2.1,
    not_ae_eq_set_of_Ioo_subset_sdiff hlt1_iv hIoo_sub1,
    not_ae_eq_set_of_Ioo_subset_sdiff hlt2_iv hIoo_sub2,
    not_indicator_ae_eq_of_Ioo_subset hlt1_iv hIoo_Icc1 hIoo_sub1,
    not_indicator_ae_eq_of_Ioo_subset hlt2_iv hIoo_Icc2 hIoo_sub2,
    hosc_lt, hres2.2.2⟩

/-- Explicit witness realizing `stepApprox_mem_stepParamSet` at `n = 2` on `fig1LinearSource`:
gives both the realized equal-partition point `(t, c) ∈ StepParamSet 2 1 3 (7 / 5)` with exact
coordinates `(![0, π], ![3 / 10, 1 / 2])` and verifies `IsHeatSource 1 3 (7 / 5)` and
`IsRobinSol (1 / 2)` for the resulting `stepSource`. -/
theorem witness_stepParamSet_nonempty :
    let t : Fin 2 → ℝ := fun k ↦ -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / 2
    let c : Fin 2 → ℝ := fun k ↦ stepApproxCoeff fig1LinearSource 2 k - 1
    (t, c) ∈ StepParamSet 2 1 3 (7 / 5) ∧
    stepSource 1 t c =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      stepApproxFn fig1LinearSource 2 ∧
    (t 0 = 0 ∧ t 1 = Real.pi ∧ c 0 = 3 / 10 ∧ c 1 = 1 / 2) ∧
    (![(0 : ℝ), Real.pi], ![(3 / 10 : ℝ), 1 / 2]) ∈ StepParamSet 2 1 3 (7 / 5) ∧
    IsHeatSource 1 3 (7 / 5) (stepSource 1 ![(0 : ℝ), Real.pi] ![(3 / 10 : ℝ), 1 / 2]) ∧
    IsRobinSol (1 / 2) (stepSource 1 ![(0 : ℝ), Real.pi] ![(3 / 10 : ℝ), 1 / 2])
      (robinSol (1 / 2) (stepSource 1 ![(0 : ℝ), Real.pi] ![(3 / 10 : ℝ), 1 / 2])) := by
  intro t c
  obtain ⟨hmem, hae⟩ := stepApprox_mem_stepParamSet (n := 2) (by decide) (by norm_num)
    fig1Linear_isHeatSource
  have ht0 : t 0 = 0 := by dsimp only [t]; norm_num
  have ht1 : t 1 = Real.pi := by dsimp only [t]; norm_num; ring
  have hepi0 : equalPartInterval 2 0 = Set.Icc (-Real.pi) 0 := by
    rw [equalPartInterval_def]; norm_num
  have hepi1 : equalPartInterval 2 1 = Set.Icc 0 Real.pi := by
    rw [equalPartInterval_def]; norm_num; ext x
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hc0_avg : stepApproxCoeff fig1LinearSource 2 0 = 13 / 10 := by
    rw [stepApproxCoeff_def, MeasureTheory.setAverage_eq, smul_eq_mul,
      volume_real_equalPartInterval 2 0, hepi0, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_fig1LinearSource 0]
    field_simp [Real.pi_ne_zero]; ring
  have hc1_avg : stepApproxCoeff fig1LinearSource 2 1 = 3 / 2 := by
    rw [stepApproxCoeff_def, MeasureTheory.setAverage_eq, smul_eq_mul,
      volume_real_equalPartInterval 2 1, hepi1, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_interval_sub_left
        (continuous_fig1LinearSource.intervalIntegrable (-Real.pi) Real.pi)
        (continuous_fig1LinearSource.intervalIntegrable (-Real.pi) 0),
      integral_fig1LinearSource Real.pi, integral_fig1LinearSource 0]
    field_simp [Real.pi_ne_zero]; ring
  have hc0 : c 0 = 3 / 10 := by dsimp only [c]; rw [hc0_avg]; norm_num
  have hc1 : c 1 = 1 / 2 := by dsimp only [c]; rw [hc1_avg]; norm_num
  have ht_eq : t = ![(0 : ℝ), Real.pi] := by ext k; fin_cases k <;> [exact ht0; exact ht1]
  have hc_eq : c = ![(3 / 10 : ℝ), 1 / 2] := by ext k; fin_cases k <;> [exact hc0; exact hc1]
  have hmem_tc : (t, c) ∈ StepParamSet 2 1 3 (7 / 5) := by simpa [t, c] using hmem
  have hae_tc : stepSource 1 t c =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      stepApproxFn fig1LinearSource 2 := by simpa [t, c] using hae
  have hmem' : (![(0 : ℝ), Real.pi], ![(3 / 10 : ℝ), 1 / 2]) ∈ StepParamSet 2 1 3 (7 / 5) := by
    simpa only [← ht_eq, ← hc_eq] using hmem_tc
  have hhs' := stepSource_mem_isHeatSource (n := 2) (m := 1) (M := 3) (s := 7 / 5)
    (by decide) (by norm_num) hmem'
  exact ⟨hmem_tc, hae_tc, ⟨ht0, ht1, hc0, hc1⟩, hmem', hhs',
    isRobinSol_robinSol (by norm_num : (0 : ℝ) < 1 / 2) hhs'.intervalIntegrable⟩

end Papers.arxiv_2211_15991
