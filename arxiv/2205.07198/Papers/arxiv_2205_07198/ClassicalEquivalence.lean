module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.DuhamelCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Equivalence of Classical and Integral Wave Solutions

Defines classical `C^2(ℝ × [0, T])` solutions of the 1D semilinear wave equation (`IVP_combined`),
continuous and `C^1(ℝ × [0, T])` solutions of the coupled d'Alembert integral system (`system`),
proves Proposition `prop:system` (every `C^1` integral solution yields a classical `C^2` PDE
solution), upgrades integral solutions with continuous spatial derivatives to `C^1` integral
solutions, and proves the converse d'Alembert representation (`classicalSol_to_integralSystem`).

## Main declarations

- `Papers.arxiv_2205_07198.partialX`, `partialT`, `partialXX`, `partialTT`: coordinate partial
  derivatives on `ℝ × [0, T]`.
- `Papers.arxiv_2205_07198.IsClassicalWaveSol`: classical `C^2(ℝ × [0, T])` solution predicate
  for `u_{tt} - u_{xx} = A |u_t|^p + B |u|^q`.
- `Papers.arxiv_2205_07198.IsIntegralWaveSol`, `IsC1IntegralWaveSol`: continuous and `C^1`
  solution predicates for the coupled integral system.
- `Papers.arxiv_2205_07198.contDiffOn_one_of_partials`, `partials_of_contDiffOn`: `C^1`
  characterization on `ℝ × [0, T]` via coordinate partial derivatives.
- `Papers.arxiv_2205_07198.isC1IntegralWaveSol_of_spatial_partials`: upgrades an integral
  solution with continuous spatial derivatives `(u_x, w_x)` to `IsC1IntegralWaveSol`.
- `Papers.arxiv_2205_07198.prop_system`: Proposition `prop:system` (`C^1` integral solutions
  satisfy `w = u_t` and `u` is a classical `C^2` solution).
- `Papers.arxiv_2205_07198.classicalSol_to_integralSystem`: every classical `C^2` solution yields
  a `C^1` (and continuous) solution `(u, u_t)` of the coupled integral system.
- `Papers.arxiv_2205_07198.integralSol_inLightConeOn`, `classicalSol_inLightConeOn`: finite
  speed of propagation (`support_sol`, lightcone support for integral and classical solutions).

## Source correspondence

- Proposition `prop:system` (lines 367–388) and equations `(2.2)`, `(2.4)`–`(2.8)` in
  `MST_arXiv3.tex` (`arXiv:2205.07198v3`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-- Spatial derivative `∂_x u(x, t)` on `ℝ × ℝ`. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u (y, t)) x

/-- Time derivative `∂_t u(x, t)` within `[0, T]` on `ℝ × [0, T]`. -/
noncomputable def partialT (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun s ↦ u (x, s)) (Icc (0 : ℝ) T) t

/-- Second spatial derivative `∂_x^2 u(x, t)` on `ℝ × ℝ`. -/
noncomputable def partialXX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ partialX u y t) x

/-- Second time derivative `∂_t^2 u(x, t)` within `[0, T]` on `ℝ × [0, T]`. -/
noncomputable def partialTT (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun s ↦ partialT T u x s) (Icc (0 : ℝ) T) t

/-- Classical `C^2(ℝ × [0, T])` solution of the Cauchy problem
`u_{tt} - u_{xx} = A |u_t|^p + B |u|^q`, `u(x, 0) = ε f(x)`, `u_t(x, 0) = ε g(x)`. -/
def IsClassicalWaveSol (A B p q : ℝ) (f g : ℝ → ℝ) (ε T : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) T) ∧
  (∀ x t, t ∈ Icc (0 : ℝ) T →
    partialTT T u x t - partialXX u x t = A * |partialT T u x t| ^ p + B * |u (x, t)| ^ q) ∧
  (∀ x, u (x, 0) = ε * f x) ∧
  (∀ x, partialT T u x 0 = ε * g x)

theorem isClassicalWaveSol_def (A B p q : ℝ) (f g : ℝ → ℝ) (ε T : ℝ) (u : ℝ × ℝ → ℝ) :
    IsClassicalWaveSol A B p q f g ε T u ↔
      ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        partialTT T u x t - partialXX u x t = A * |partialT T u x t| ^ p + B * |u (x, t)| ^ q) ∧
      (∀ x, u (x, 0) = ε * f x) ∧
      (∀ x, partialT T u x 0 = ε * g x) := Iff.rfl

@[simp]
theorem isClassicalWaveSol_iff {A B p q : ℝ} {f g : ℝ → ℝ} {ε T : ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalWaveSol A B p q f g ε T u ↔
      ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        partialTT T u x t - partialXX u x t = A * |partialT T u x t| ^ p + B * |u (x, t)| ^ q) ∧
      (∀ x, u (x, 0) = ε * f x) ∧
      (∀ x, partialT T u x 0 = ε * g x) := Iff.rfl

/-- Continuous solution `(u, w)` on `ℝ × [0, T]` of the coupled d'Alembert integral system
`u = ε u⁰ + L(A |w|^p + B |u|^q)`, `w = ε u⁰_t + L'(A |w|^p + B |u|^q)`. -/
def IsIntegralWaveSol (A B p q : ℝ) (f g : ℝ → ℝ) (ε T : ℝ) (u w : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T) ∧
  ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T) ∧
  (∀ x t, t ∈ Icc (0 : ℝ) T →
    u (x, t) = ε * freeWave f g x t +
      duhamelOp (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) ∧
  (∀ x t, t ∈ Icc (0 : ℝ) T →
    w (x, t) = ε * freeWaveDt f g x t +
      duhamelDt (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t)

theorem isIntegralWaveSol_def (A B p q : ℝ) (f g : ℝ → ℝ) (ε T : ℝ) (u w : ℝ × ℝ → ℝ) :
    IsIntegralWaveSol A B p q f g ε T u w ↔
      ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T) ∧
      ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        u (x, t) = ε * freeWave f g x t +
          duhamelOp (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        w (x, t) = ε * freeWaveDt f g x t +
          duhamelDt (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) := Iff.rfl

@[simp]
theorem isIntegralWaveSol_iff {A B p q : ℝ} {f g : ℝ → ℝ} {ε T : ℝ} {u w : ℝ × ℝ → ℝ} :
    IsIntegralWaveSol A B p q f g ε T u w ↔
      ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T) ∧
      ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        u (x, t) = ε * freeWave f g x t +
          duhamelOp (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        w (x, t) = ε * freeWaveDt f g x t +
          duhamelDt (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) := Iff.rfl

/-- `C^1(ℝ × [0, T])` solution `(u, w)` of the coupled d'Alembert integral system. -/
def IsC1IntegralWaveSol (A B p q : ℝ) (f g : ℝ → ℝ) (ε T : ℝ) (u w : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T) ∧
  ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) T) ∧
  (∀ x t, t ∈ Icc (0 : ℝ) T →
    u (x, t) = ε * freeWave f g x t +
      duhamelOp (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) ∧
  (∀ x t, t ∈ Icc (0 : ℝ) T →
    w (x, t) = ε * freeWaveDt f g x t +
      duhamelDt (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t)

theorem isC1IntegralWaveSol_def (A B p q : ℝ) (f g : ℝ → ℝ) (ε T : ℝ) (u w : ℝ × ℝ → ℝ) :
    IsC1IntegralWaveSol A B p q f g ε T u w ↔
      ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T) ∧
      ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        u (x, t) = ε * freeWave f g x t +
          duhamelOp (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        w (x, t) = ε * freeWaveDt f g x t +
          duhamelDt (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) := Iff.rfl

@[simp]
theorem isC1IntegralWaveSol_iff {A B p q : ℝ} {f g : ℝ → ℝ} {ε T : ℝ} {u w : ℝ × ℝ → ℝ} :
    IsC1IntegralWaveSol A B p q f g ε T u w ↔
      ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T) ∧
      ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) T) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        u (x, t) = ε * freeWave f g x t +
          duhamelOp (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        w (x, t) = ε * freeWaveDt f g x t +
          duhamelDt (fun r ↦ A * |w r| ^ p + B * |u r| ^ q) x t) := Iff.rfl

@[simp]
theorem partialX_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun y ↦ u (y, t)) x := by
  unfold partialX; rfl

@[simp]
theorem partialT_apply (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT T u x t = derivWithin (fun s ↦ u (x, s)) (Icc (0 : ℝ) T) t := by
  unfold partialT; rfl

@[simp]
theorem partialXX_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (fun y ↦ partialX u y t) x := by
  unfold partialXX; rfl

@[simp]
theorem partialTT_apply (T : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialTT T u x t = derivWithin (fun s ↦ partialT T u x s) (Icc (0 : ℝ) T) t := by
  unfold partialTT; rfl

theorem isC1IntegralWaveSol_to_isIntegralWaveSol {A B p q : ℝ} {f g : ℝ → ℝ} {ε T : ℝ}
    {u w : ℝ × ℝ → ℝ} (hsol : IsC1IntegralWaveSol A B p q f g ε T u w) :
    IsIntegralWaveSol A B p q f g ε T u w :=
  ⟨hsol.1.continuousOn, hsol.2.1.continuousOn, hsol.2.2.1, hsol.2.2.2⟩

/-! ### Reconstructing `ContDiffOn ℝ 1` and `ContDiffOn ℝ 2` from Partial Derivatives -/

private lemma hasFDerivWithinAt_of_partials {T : ℝ} {u ux ut : ℝ × ℝ → ℝ}
    (hux_cont : ContinuousOn ux (univ ×ˢ Icc (0 : ℝ) T))
    (hdx : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ u (y, t)) (ux (x, t)) x)
    (hdt : ∀ x t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun s ↦ u (x, s)) (ut (x, t)) (Icc (0 : ℝ) T) t)
    (x t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasFDerivWithinAt u
      (ux (x, t) • ContinuousLinearMap.fst ℝ ℝ ℝ + ut (x, t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (univ ×ˢ Icc (0 : ℝ) T) (x, t) := by
  set L := ux (x, t) • ContinuousLinearMap.fst ℝ ℝ ℝ + ut (x, t) • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hux_at : ContinuousWithinAt ux (univ ×ˢ Icc (0 : ℝ) T) (x, t) :=
    hux_cont (x, t) ⟨trivial, ht⟩
  rw [Metric.continuousWithinAt_iff] at hux_at
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hux_at (ε / 3) (by linarith)
  have ht_deriv := hdt x t ht
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds] at ht_deriv
  have ht_deriv_eps := ht_deriv (ε / 3) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht_deriv_eps
  obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ := ht_deriv_eps
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨y, s⟩ hdist ⟨_, hs⟩
  by_cases hys : (y, s) = (x, t)
  · simp [hys, hε]
  · have hnorm_pos : 0 < ‖(y, s) - (x, t)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hys)
    have hdist1 : dist (y, s) (x, t) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist2 : dist (y, s) (x, t) < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hs_dist : dist s t < δ₂ := lt_of_le_of_lt (le_max_right _ _) hdist2
    have hx_mvt : ‖u (y, s) - u (x, s) - ux (x, t) * (y - x)‖ ≤ (ε / 3) * |y - x| := by
      have hg_deriv : ∀ z ∈ uIcc x y,
          HasDerivWithinAt (fun w ↦ u (w, s) - ux (x, t) * w)
            (ux (z, s) - ux (x, t)) (uIcc x y) z := by
        intro z _
        have hd := (hdx z s hs).sub ((hasDerivAt_id z).const_mul (ux (x, t)))
        exact ((hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).hasDerivWithinAt
      have hg_bound : ∀ z ∈ uIcc x y, ‖ux (z, s) - ux (x, t)‖ ≤ ε / 3 := by
        intro z hz
        have hz_dist : dist z x ≤ dist y x := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total x y with hxy | hyx
          · rw [uIcc_of_le hxy] at hz
            rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]
            linarith [hz.2]
          · rw [uIcc_of_ge hyx] at hz
            rw [abs_sub_comm z x, abs_sub_comm y x,
              abs_of_nonneg (by linarith [hz.2]), abs_of_nonneg (by linarith)]
            linarith [hz.1]
        have hzs_dist : dist (z, s) (x, t) < δ₁ := by
          refine max_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hdist1)
          exact lt_of_le_of_lt hz_dist (lt_of_le_of_lt (le_max_left _ _) hdist1)
        have hzs_mem : (z, s) ∈ univ ×ˢ Icc (0 : ℝ) T := ⟨trivial, hs⟩
        exact le_of_lt (by simpa [Real.dist_eq] using hδ₁_bound hzs_mem hzs_dist)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w ↦ u (w, s) - ux (x, t) * w)
        (f' := fun z ↦ ux (z, s) - ux (x, t))
        hg_deriv hg_bound (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
      convert hmvt using 1
      congr 1; ring
    have ht_err : ‖u (x, s) - u (x, t) - ut (x, t) * (s - t)‖ ≤ (ε / 3) * |s - t| := by
      by_cases hst : s = t
      · simp [hst]
      · have hslope := hδ₂_bound hs_dist ⟨hs, hst⟩
        rw [slope_def_field, Real.dist_eq] at hslope
        have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
        have hmul := mul_lt_mul_of_pos_right hslope (abs_pos.mpr hne)
        have hrew : |(u (x, s) - u (x, t)) / (s - t) - ut (x, t)| * |s - t| =
            |u (x, s) - u (x, t) - ut (x, t) * (s - t)| := by
          rw [← abs_mul]
          congr 1
          field_simp [hne]
        rw [hrew] at hmul
        simpa [Real.norm_eq_abs] using le_of_lt hmul
    have hL_eq : L ((y, s) - (x, t)) = ux (x, t) * (y - x) + ut (x, t) * (s - t) := by
      simp [L]
    have hsplit : u (y, s) - u (x, t) - L ((y, s) - (x, t)) =
        (u (y, s) - u (x, s) - ux (x, t) * (y - x)) +
          (u (x, s) - u (x, t) - ut (x, t) * (s - t)) := by
      rw [hL_eq]; ring
    have hy_le : |y - x| ≤ ‖(y, s) - (x, t)‖ := le_max_left _ _
    have hs_le : |s - t| ≤ ‖(y, s) - (x, t)‖ := le_max_right _ _
    simp only [Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    calc ‖(y, s) - (x, t)‖⁻¹ * ‖u (y, s) - u (x, t) - L ((y, s) - (x, t))‖
        ≤ ‖(y, s) - (x, t)‖⁻¹ *
            (‖u (y, s) - u (x, s) - ux (x, t) * (y - x)‖ +
              ‖u (x, s) - u (x, t) - ut (x, t) * (s - t)‖) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (le_of_lt hnorm_pos))
      _ ≤ ‖(y, s) - (x, t)‖⁻¹ * ((ε / 3) * |y - x| + (ε / 3) * |s - t|) :=
          mul_le_mul_of_nonneg_left (add_le_add hx_mvt ht_err) (inv_nonneg.mpr (le_of_lt hnorm_pos))
      _ ≤ ‖(y, s) - (x, t)‖⁻¹ * ((ε / 3) * ‖(y, s) - (x, t)‖ + (ε / 3) * ‖(y, s) - (x, t)‖) := by
          gcongr
      _ = 2 / 3 * ε := by
          have : (ε / 3) * ‖(y, s) - (x, t)‖ + (ε / 3) * ‖(y, s) - (x, t)‖ =
              ‖(y, s) - (x, t)‖ * (2 / 3 * ε) := by ring
          rw [this, inv_mul_cancel_left₀ (ne_of_gt hnorm_pos)]
      _ < ε := by linarith

/-- Continuous coordinate partial derivatives `(ux, ut)` on `ℝ × [0, T]` (`T > 0`) yield
`ContDiffOn ℝ 1 u (univ ×ˢ Icc 0 T)` together with the explicit Fréchet derivative formula. -/
theorem contDiffOn_one_of_partials {T : ℝ} (hT : 0 < T) {u ux ut : ℝ × ℝ → ℝ}
    (hux_cont : ContinuousOn ux (univ ×ˢ Icc (0 : ℝ) T))
    (hut_cont : ContinuousOn ut (univ ×ˢ Icc (0 : ℝ) T))
    (hdx : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ u (y, t)) (ux (x, t)) x)
    (hdt : ∀ x t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun s ↦ u (x, s)) (ut (x, t)) (Icc (0 : ℝ) T) t) :
    ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T, fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) p =
        ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + ut p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hudiff : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) T) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hfderiv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T, fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) p =
      ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + ut p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (hasFDerivWithinAt_of_partials hux_cont hdx hdt x t ht).fderivWithin
      (hudiff _ ⟨trivial, ht⟩)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hudiff]
  refine ⟨⟨?_, fun h ↦ absurd h (by decide), contDiffOn_zero.mpr ?_⟩, hfderiv⟩
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (hasFDerivWithinAt_of_partials hux_cont hdx hdt x t ht).differentiableWithinAt
  · refine ContinuousOn.congr ?_ hfderiv
    exact (hux_cont.smul continuousOn_const).add (hut_cont.smul continuousOn_const)

private lemma partialX_eq_fderivWithin {T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T)) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun y ↦ u (y, t)) (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t) (1, 0)) x ∧
      partialX u x t = fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t) (1, 0) := by
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t))
      (univ ×ˢ Icc (0 : ℝ) T) (x, t) :=
    (hu.differentiableOn one_ne_zero (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) (1, 0) univ x :=
    (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t)).hasDerivWithinAt
  have hdx : HasDerivAt (fun y ↦ u (y, t))
      (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t) (1, 0)) x :=
    (hasDerivWithinAt_univ.mp
      (hd.comp (t := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) T) x hpath
        (fun y _ ↦ ⟨trivial, ht⟩)).hasDerivWithinAt).congr_deriv (by simp)
  refine ⟨hdx, ?_⟩
  rw [partialX_apply]; exact hdx.deriv

private lemma partialT_eq_fderivWithin {T : ℝ} (hT : 0 < T) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T)) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ u (x, s))
      (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t) (0, 1)) (Icc (0 : ℝ) T) t ∧
      partialT T u x t = fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t) (0, 1) := by
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t))
      (univ ×ˢ Icc (0 : ℝ) T) (x, t) :=
    (hu.differentiableOn one_ne_zero (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) (0, 1) (Icc (0 : ℝ) T) t :=
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)).hasDerivWithinAt
  have hdt : HasDerivWithinAt (fun s ↦ u (x, s))
      (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) (x, t) (0, 1)) (Icc (0 : ℝ) T) t :=
    (hd.comp t hpath (fun s hs ↦ ⟨trivial, hs⟩)).hasDerivWithinAt.congr_deriv (by simp)
  refine ⟨hdt, ?_⟩
  rw [partialT_apply]; exact hdt.derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Extracts continuous coordinate partial derivatives `(partialX u, partialT T u)` from
`ContDiffOn ℝ 1 u (univ ×ˢ Icc 0 T)`. -/
theorem partials_of_contDiffOn {T : ℝ} (hT : 0 < T) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T)) :
    ContinuousOn (fun p ↦ partialX u p.1 p.2) (univ ×ˢ Icc (0 : ℝ) T) ∧
    ContinuousOn (fun p ↦ partialT T u p.1 p.2) (univ ×ˢ Icc (0 : ℝ) T) ∧
    (∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ u (y, t)) (partialX u x t) x) ∧
    (∀ x t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun s ↦ u (x, s)) (partialT T u x t) (Icc (0 : ℝ) T) t) := by
  have hudiff : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) T) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hf_cont : ContinuousOn (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T)) (univ ×ˢ Icc (0 : ℝ) T) :=
    hu.continuousOn_fderivWithin hudiff le_rfl
  have hpx : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T,
      partialX u p.1 p.2 = fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) p (1, 0) :=
    fun p hp ↦ (partialX_eq_fderivWithin hu hp.2).2
  have hpt : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T,
      partialT T u p.1 p.2 = fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) p (0, 1) :=
    fun p hp ↦ (partialT_eq_fderivWithin hT hu hp.2).2
  refine ⟨ContinuousOn.congr (hf_cont.clm_apply continuousOn_const) hpx,
    ContinuousOn.congr (hf_cont.clm_apply continuousOn_const) hpt, ?_, ?_⟩
  · intro x t ht; rw [(partialX_eq_fderivWithin hu ht).2]; exact (partialX_eq_fderivWithin hu ht).1
  · intro x t ht
    rw [(partialT_eq_fderivWithin hT hu ht).2]; exact (partialT_eq_fderivWithin hT hu ht).1

/-- Upgrades a continuous solution `(u, w)` of `system` having continuous spatial derivatives
`(ux, wx)` on `ℝ × [0, T]` to a `C^1(ℝ × [0, T])` integral solution `IsC1IntegralWaveSol`. -/
theorem isC1IntegralWaveSol_of_spatial_partials {A B p q ε T : ℝ} {f g : ℝ → ℝ}
    {u w ux wx : ℝ × ℝ → ℝ} (hp : 1 < p) (hq : 1 < q) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsol : IsIntegralWaveSol A B p q f g ε T u w)
    (hux_cont : ContinuousOn ux (univ ×ˢ Icc (0 : ℝ) T))
    (hwx_cont : ContinuousOn wx (univ ×ˢ Icc (0 : ℝ) T))
    (hux_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ u (y, t)) (ux (x, t)) x)
    (hwx_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ w (y, t)) (wx (x, t)) x) :
    IsC1IntegralWaveSol A B p q f g ε T u w := by
  rcases hsol with ⟨hu_cont, hw_cont, hu_eq, hw_eq⟩
  set v : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  set vx : ℝ × ℝ → ℝ := fun r ↦
    A * p * signedPow p (w r) * wx r + B * q * signedPow q (u r) * ux r
  set vx₀ : ℝ × ℝ → ℝ := fun r ↦ vx (r.1, clampTime T r.2)
  have hclamp_mem : ∀ r : ℝ × ℝ, (r.1, clampTime T r.2) ∈ univ ×ˢ Icc (0 : ℝ) T :=
    fun r ↦ ⟨trivial, clampTime_mem_Icc (le_of_lt hT) r.2⟩
  have hclamp_cont : Continuous fun r : ℝ × ℝ ↦ (r.1, clampTime T r.2) :=
    continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd)
  have hv_cont_on : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuousOn_const.mul (hw_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith))).add
      (continuousOn_const.mul (hu_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)))
  have hv₀_cont : Continuous v₀ := hv_cont_on.comp_continuous hclamp_cont hclamp_mem
  have hvx_cont_on : ContinuousOn vx (univ ×ˢ Icc (0 : ℝ) T) :=
    ((continuousOn_const.mul ((continuous_signedPow hp).comp_continuousOn hw_cont)).mul
      hwx_cont).add
      ((continuousOn_const.mul ((continuous_signedPow hq).comp_continuousOn hu_cont)).mul
        hux_cont)
  have hvx₀_cont : Continuous vx₀ := hvx_cont_on.comp_continuous hclamp_cont hclamp_mem
  have hv₀_deriv_x : ∀ y s, HasDerivAt (fun z ↦ v₀ (z, s)) (vx₀ (y, s)) y := by
    intro y s
    have hs_mem : clampTime T s ∈ Icc (0 : ℝ) T := clampTime_mem_Icc (le_of_lt hT) s
    have hp_y := ((hasDerivAt_abs_rpow hp (w (y, clampTime T s))).comp y
      (hwx_deriv y (clampTime T s) hs_mem)).const_mul A
    have hq_y := ((hasDerivAt_abs_rpow hq (u (y, clampTime T s))).comp y
      (hux_deriv y (clampTime T s) hs_mem)).const_mul B
    exact (hp_y.add hq_y).congr_deriv (by dsimp only [vx₀, vx]; ring)
  have hu_c1 : ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T) := by
    refine (contDiffOn_one_of_partials hT hux_cont hw_cont hux_deriv fun x t ht ↦ ?_).1
    have hsum : HasDerivWithinAt (fun s ↦ u (x, s))
        (ε * freeWaveDt f g x t + duhamelDt v₀ x t) (Icc (0 : ℝ) T) t := by
      refine (((hasDerivAt_freeWave_t hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelOp_t hv₀_cont x t)).hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · simp only [Pi.add_apply, v₀]; rw [hu_eq x s hs, duhamelOp_clampTime v x hs]
      · simp only [Pi.add_apply, v₀]; rw [hu_eq x t ht, duhamelOp_clampTime v x ht]
    refine hsum.congr_deriv ?_
    dsimp only [v₀]; rw [duhamelDt_clampTime v x ht, hw_eq x t ht]
  have hw_c1 : ContDiffOn ℝ 1 w (univ ×ˢ Icc (0 : ℝ) T) := by
    set wt : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDtt f g r.1 r.2 + (v₀ r + duhamelDx vx₀ r.1 r.2)
    have hf2 : Continuous (deriv (deriv f)) :=
      ((contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv le_rfl
    have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
    have hfree_dtt_cont : Continuous fun r : ℝ × ℝ ↦ freeWaveDtt f g r.1 r.2 := by
      simp only [freeWaveDtt_apply]
      exact continuous_const.mul
        ((((hf2.comp (continuous_fst.add continuous_snd)).add
          (hf2.comp (continuous_fst.sub continuous_snd))).add
          (hg1.comp (continuous_fst.add continuous_snd))).sub
          (hg1.comp (continuous_fst.sub continuous_snd)))
    have hwt_cont : ContinuousOn wt (univ ×ˢ Icc (0 : ℝ) T) :=
      ((continuous_const.mul hfree_dtt_cont).add
        (hv₀_cont.add (continuous_duhamelDx hvx₀_cont))).continuousOn
    refine (contDiffOn_one_of_partials hT hwx_cont hwt_cont hwx_deriv fun x t ht ↦ ?_).1
    refine (((hasDerivAt_freeWaveDt_t hf hg x t).const_mul ε).add
      (hasDerivAt_duhamelDt_t hv₀_cont hvx₀_cont hv₀_deriv_x x t)).hasDerivWithinAt.congr
        (fun s hs ↦ ?_) ?_
    · simp only [Pi.add_apply, v₀]; rw [hw_eq x s hs, duhamelDt_clampTime v x hs]
    · simp only [Pi.add_apply, v₀]; rw [hw_eq x t ht, duhamelDt_clampTime v x ht]
  exact ⟨hu_c1, hw_c1, hu_eq, hw_eq⟩

/-! ### Proposition `prop:system` and Classical d'Alembert Representation -/

/-- **Proposition `prop:system`** (line 367 in `arXiv:2205.07198v3`):
If `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` and `(u, w)` is a `C^1` solution of the coupled integral system
`system` on `ℝ × [0, T]` (`T > 0`), then `w = u_t` on `ℝ × [0, T]` and `u` is a classical `C^2`
solution of `IVP_combined` on `ℝ × [0, T]`. -/
theorem prop_system {A B p q ε T : ℝ} {f g : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsol : IsC1IntegralWaveSol A B p q f g ε T u w) :
    (∀ x t, t ∈ Icc (0 : ℝ) T → w (x, t) = partialT T u x t) ∧
      IsClassicalWaveSol A B p q f g ε T u := by
  rcases hsol with ⟨hu_c1, hw_c1, hu_eq, hw_eq⟩
  obtain ⟨hux_cont, hut_cont, hux_deriv, hut_deriv⟩ := partials_of_contDiffOn hT hu_c1
  obtain ⟨hwx_cont, _, hwx_deriv, _⟩ := partials_of_contDiffOn hT hw_c1
  set v : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  set vx : ℝ × ℝ → ℝ := fun r ↦
    A * p * signedPow p (w r) * partialX w r.1 r.2 +
      B * q * signedPow q (u r) * partialX u r.1 r.2
  set vx₀ : ℝ × ℝ → ℝ := fun r ↦ vx (r.1, clampTime T r.2)
  have hclamp_mem : ∀ r : ℝ × ℝ, (r.1, clampTime T r.2) ∈ univ ×ˢ Icc (0 : ℝ) T :=
    fun r ↦ ⟨trivial, clampTime_mem_Icc (le_of_lt hT) r.2⟩
  have hclamp_cont : Continuous fun r : ℝ × ℝ ↦ (r.1, clampTime T r.2) :=
    continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd)
  have hv_cont_on : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuousOn_const.mul (hw_c1.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith))).add
      (continuousOn_const.mul (hu_c1.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)))
  have hv₀_cont : Continuous v₀ := hv_cont_on.comp_continuous hclamp_cont hclamp_mem
  have hvx_cont_on : ContinuousOn vx (univ ×ˢ Icc (0 : ℝ) T) :=
    ((continuousOn_const.mul ((continuous_signedPow hp).comp_continuousOn hw_c1.continuousOn)).mul
      hwx_cont).add
      ((continuousOn_const.mul ((continuous_signedPow hq).comp_continuousOn hu_c1.continuousOn)).mul
        hux_cont)
  have hvx₀_cont : Continuous vx₀ := hvx_cont_on.comp_continuous hclamp_cont hclamp_mem
  have hv₀_deriv_x : ∀ y s, HasDerivAt (fun z ↦ v₀ (z, s)) (vx₀ (y, s)) y := by
    intro y s
    have hs_mem : clampTime T s ∈ Icc (0 : ℝ) T := clampTime_mem_Icc (le_of_lt hT) s
    have hp_y := ((hasDerivAt_abs_rpow hp (w (y, clampTime T s))).comp y
      (hwx_deriv y (clampTime T s) hs_mem)).const_mul A
    have hq_y := ((hasDerivAt_abs_rpow hq (u (y, clampTime T s))).comp y
      (hux_deriv y (clampTime T s) hs_mem)).const_mul B
    refine (hp_y.add hq_y).congr_deriv ?_
    dsimp only [vx₀, vx]; ring
  have hu_t_eq_w : ∀ x t, t ∈ Icc (0 : ℝ) T → partialT T u x t = w (x, t) := by
    intro x t ht
    have hsum : HasDerivWithinAt (fun s ↦ u (x, s))
        (ε * freeWaveDt f g x t + duhamelDt v₀ x t) (Icc (0 : ℝ) T) t := by
      refine (((hasDerivAt_freeWave_t hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelOp_t hv₀_cont x t)).hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · simp only [Pi.add_apply, v₀]; rw [hu_eq x s hs, duhamelOp_clampTime v x hs]
      · simp only [Pi.add_apply, v₀]; rw [hu_eq x t ht, duhamelOp_clampTime v x ht]
    rw [partialT_apply, hsum.derivWithin (uniqueDiffOn_Icc hT t ht)]
    dsimp only [v₀]
    rw [duhamelDt_clampTime v x ht, hw_eq x t ht]
  have hu_x_eq : ∀ x t, t ∈ Icc (0 : ℝ) T →
      partialX u x t = ε * freeWaveDx f g x t + duhamelDx v x t := by
    intro x t ht
    have hsum : HasDerivAt (fun y ↦ u (y, t)) (ε * freeWaveDx f g x t + duhamelDx v₀ x t) x := by
      refine (((hasDerivAt_freeWave_x hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelOp_x hv₀_cont x t)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.add_apply, v₀]; rw [hu_eq y t ht, duhamelOp_clampTime v y ht]
    rw [partialX_apply, hsum.deriv]
    dsimp only [v₀]
    rw [duhamelDx_clampTime v x ht]
  have hu_xx_eq : ∀ x t, t ∈ Icc (0 : ℝ) T →
      partialXX u x t = ε * freeWaveDtt f g x t + duhamelDx vx x t := by
    intro x t ht
    have hsum : HasDerivAt (fun y ↦ partialX u y t)
        (ε * freeWaveDtt f g x t + duhamelDx vx₀ x t) x := by
      refine (((hasDerivAt_freeWaveDx_x hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelDx_x hv₀_cont hvx₀_cont hv₀_deriv_x x t)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.add_apply, v₀]; rw [hu_x_eq y t ht, duhamelDx_clampTime v y ht]
    rw [partialXX_apply, hsum.deriv]
    dsimp only [vx₀]
    rw [duhamelDx_clampTime vx x ht]
  have hw_t_eq : ∀ x t, t ∈ Icc (0 : ℝ) T →
      partialT T w x t = ε * freeWaveDtt f g x t + v (x, t) + duhamelDx vx x t := by
    intro x t ht
    have hsum : HasDerivWithinAt (fun s ↦ w (x, s))
        (ε * freeWaveDtt f g x t + (v₀ (x, t) + duhamelDx vx₀ x t)) (Icc (0 : ℝ) T) t := by
      refine (((hasDerivAt_freeWaveDt_t hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelDt_t hv₀_cont hvx₀_cont hv₀_deriv_x x t)).hasDerivWithinAt.congr
          (fun s hs ↦ ?_) ?_
      · simp only [Pi.add_apply, v₀]; rw [hw_eq x s hs, duhamelDt_clampTime v x hs]
      · simp only [Pi.add_apply, v₀]; rw [hw_eq x t ht, duhamelDt_clampTime v x ht]
    rw [partialT_apply, hsum.derivWithin (uniqueDiffOn_Icc hT t ht)]
    dsimp only [v₀, vx₀]
    rw [duhamelDx_clampTime vx x ht, clampTime_of_mem_Icc ht]
    ring
  have hu_tt_eq : ∀ x t, t ∈ Icc (0 : ℝ) T →
      partialTT T u x t = ε * freeWaveDtt f g x t + v (x, t) + duhamelDx vx x t := by
    intro x t ht
    have hcongr : EqOn (fun s ↦ partialT T u x s) (fun s ↦ w (x, s)) (Icc (0 : ℝ) T) :=
      fun s hs ↦ hu_t_eq_w x s hs
    rw [partialTT_apply, derivWithin_congr hcongr (hu_t_eq_w x t ht), ← partialT_apply,
      hw_t_eq x t ht]
  have hux_c1 : ContDiffOn ℝ 1 (fun r ↦ partialX u r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) := by
    set uxx : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDtt f g r.1 r.2 + duhamelDx vx₀ r.1 r.2
    set uxt : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDtx f g r.1 r.2 + duhamelDt vx₀ r.1 r.2
    have hf2 : Continuous (deriv (deriv f)) :=
      ((contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv le_rfl
    have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
    have hfree_dtt_cont : Continuous fun r : ℝ × ℝ ↦ freeWaveDtt f g r.1 r.2 := by
      simp only [freeWaveDtt_apply]
      exact continuous_const.mul
        ((((hf2.comp (continuous_fst.add continuous_snd)).add
          (hf2.comp (continuous_fst.sub continuous_snd))).add
          (hg1.comp (continuous_fst.add continuous_snd))).sub
          (hg1.comp (continuous_fst.sub continuous_snd)))
    have hfree_dtx_cont : Continuous fun r : ℝ × ℝ ↦ freeWaveDtx f g r.1 r.2 := by
      simp only [freeWaveDtx_apply]
      exact continuous_const.mul
        ((((hf2.comp (continuous_fst.add continuous_snd)).sub
          (hf2.comp (continuous_fst.sub continuous_snd))).add
          (hg1.comp (continuous_fst.add continuous_snd))).add
          (hg1.comp (continuous_fst.sub continuous_snd)))
    have huxx_cont : ContinuousOn uxx (univ ×ˢ Icc (0 : ℝ) T) :=
      ((continuous_const.mul hfree_dtt_cont).add (continuous_duhamelDx hvx₀_cont)).continuousOn
    have huxt_cont : ContinuousOn uxt (univ ×ˢ Icc (0 : ℝ) T) :=
      ((continuous_const.mul hfree_dtx_cont).add (continuous_duhamelDt hvx₀_cont)).continuousOn
    refine (contDiffOn_one_of_partials hT huxx_cont huxt_cont (fun x t ht ↦ ?_)
      (fun x t ht ↦ ?_)).1
    · have hsum : HasDerivAt (fun y ↦ partialX u y t)
          (ε * freeWaveDtt f g x t + duhamelDx vx₀ x t) x := by
        refine (((hasDerivAt_freeWaveDx_x hf hg x t).const_mul ε).add
          (hasDerivAt_duhamelDx_x hv₀_cont hvx₀_cont hv₀_deriv_x x t)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [Pi.add_apply, v₀]; rw [hu_x_eq y t ht, duhamelDx_clampTime v y ht]
      exact hsum
    · have hsum := ((hasDerivAt_freeWaveDx_t hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelDx_t hv₀_cont hvx₀_cont hv₀_deriv_x x t)
      refine hsum.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · simp only [Pi.add_apply, v₀]; rw [hu_x_eq x s hs, duhamelDx_clampTime v x hs]
      · simp only [Pi.add_apply, v₀]; rw [hu_x_eq x t ht, duhamelDx_clampTime v x ht]
  have hut_c1 : ContDiffOn ℝ 1 (fun r ↦ partialT T u r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    hw_c1.congr fun r hr ↦ hu_t_eq_w r.1 r.2 hr.2
  have hu_c2 : ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) T) := by
    have hudiff : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) T) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hudiff]
    refine ⟨hu_c1.differentiableOn one_ne_zero, fun h ↦ absurd h (by decide), ?_⟩
    obtain ⟨_, hfderiv_eq⟩ := contDiffOn_one_of_partials hT hux_cont hut_cont hux_deriv hut_deriv
    refine ContDiffOn.congr ?_ hfderiv_eq
    exact (hux_c1.smul contDiffOn_const).add (hut_c1.smul contDiffOn_const)
  refine ⟨fun x t ht ↦ (hu_t_eq_w x t ht).symm, hu_c2, ?_, ?_, ?_⟩
  · intro x t ht
    rw [hu_tt_eq x t ht, hu_xx_eq x t ht, hu_t_eq_w x t ht]
    dsimp only [v]; ring
  · intro x
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_of_lt hT⟩
    rw [hu_eq x 0 h0, freeWave_zero_time, duhamelOp_zero_time]; ring
  · intro x
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_of_lt hT⟩
    rw [hu_t_eq_w x 0 h0, hw_eq x 0 h0, freeWaveDt_zero_time, duhamelDt_zero_time]; ring

/-! ### Converse: Every Classical `C^2` Solution Solves the Integral System -/

/-- **Section 2 d'Alembert Equivalence** (equations `(2.4)`–`(2.6)` in `arXiv:2205.07198v3`):
Every classical `C^2` solution `u` of `IVP_combined` on `ℝ × [0, T]` (`T > 0`) yields a `C^1`
(and hence continuous) solution `(u, fun r ↦ partialT T u r.1 r.2)` of `system`. -/
theorem classicalSol_to_integralSystem {A B p q ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsol : IsClassicalWaveSol A B p q f g ε T u) :
    IsC1IntegralWaveSol A B p q f g ε T u (fun r ↦ partialT T u r.1 r.2) := by
  rcases hsol with ⟨hu_c2, hpde, hu0, hut0⟩
  have hudiff : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) T) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hu_c1 : ContDiffOn ℝ 1 u (univ ×ˢ Icc (0 : ℝ) T) := hu_c2.of_le (by norm_num)
  obtain ⟨hux_cont, hut_cont, hux_deriv, hut_deriv⟩ := partials_of_contDiffOn hT hu_c1
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T))
      (univ ×ˢ Icc (0 : ℝ) T) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hudiff] at hu_c2
    exact hu_c2.2.2
  have hcongr1 : EqOn (fun r ↦ partialX u r.1 r.2)
      (fun r ↦ fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) r (1, 0)) (univ ×ˢ Icc (0 : ℝ) T) :=
    fun p hp ↦ (partialX_eq_fderivWithin hu_c1 hp.2).2
  have hcongr2 : EqOn (fun r ↦ partialT T u r.1 r.2)
      (fun r ↦ fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) T) r (0, 1)) (univ ×ˢ Icc (0 : ℝ) T) :=
    fun p hp ↦ (partialT_eq_fderivWithin hT hu_c1 hp.2).2
  set ux_fn : ℝ × ℝ → ℝ := fun r ↦ partialX u r.1 r.2
  set ut_fn : ℝ × ℝ → ℝ := fun r ↦ partialT T u r.1 r.2
  have hux_c1 : ContDiffOn ℝ 1 ux_fn (univ ×ˢ Icc (0 : ℝ) T) :=
    (hfderiv_c1.clm_apply contDiffOn_const).congr hcongr1
  have hut_c1 : ContDiffOn ℝ 1 ut_fn (univ ×ˢ Icc (0 : ℝ) T) :=
    (hfderiv_c1.clm_apply contDiffOn_const).congr hcongr2
  obtain ⟨huxx_cont, huxt_cont, huxx_deriv, huxt_deriv⟩ := partials_of_contDiffOn hT hux_c1
  obtain ⟨hutx_cont, hutt_cont, hutx_deriv, hutt_deriv⟩ := partials_of_contDiffOn hT hut_c1
  have hmixed : ∀ x t, t ∈ Icc (0 : ℝ) T → partialX ut_fn x t = partialT T ux_fn x t := by
    intro x t ht
    have hcl : (x, t) ∈ closure (interior ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) T)) := by
      rw [interior_prod_eq, interior_univ, interior_Icc, closure_prod_eq, closure_univ,
        closure_Ioo (ne_of_lt hT)]
      exact ⟨trivial, ht⟩
    have hsymm := (hu_c2 (x, t) ⟨trivial, ht⟩).isSymmSndFDerivWithinAt
      (by simp) hudiff hcl ⟨trivial, ht⟩
    rw [(partialT_eq_fderivWithin hT hux_c1 ht).2, (partialX_eq_fderivWithin hut_c1 ht).2,
      fderivWithin_congr hcongr1 (hcongr1 ⟨trivial, ht⟩),
      fderivWithin_congr hcongr2 (hcongr2 ⟨trivial, ht⟩)]
    set S : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) T
    have hd2 := (hfderiv_c1.differentiableOn one_ne_zero (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
    have hev1 : fderivWithin ℝ (fun r ↦ fderivWithin ℝ u S r (1, 0)) S (x, t) =
        (fderivWithin ℝ (fderivWithin ℝ u S) S (x, t)).flip (1, 0) := by
      simpa using (hd2.clm_apply (hasFDerivWithinAt_const (1, 0) (x, t) S)).fderivWithin
        (hudiff _ ⟨trivial, ht⟩)
    have hev2 : fderivWithin ℝ (fun r ↦ fderivWithin ℝ u S r (0, 1)) S (x, t) =
        (fderivWithin ℝ (fderivWithin ℝ u S) S (x, t)).flip (0, 1) := by
      simpa using (hd2.clm_apply (hasFDerivWithinAt_const (0, 1) (x, t) S)).fderivWithin
        (hudiff _ ⟨trivial, ht⟩)
    rw [hev1, hev2]
    exact hsymm (1, 0) (0, 1)
  set v : ℝ × ℝ → ℝ := fun r ↦ A * |partialT T u r.1 r.2| ^ p + B * |u r| ^ q
  set wp : ℝ × ℝ → ℝ := fun r ↦ partialT T u r.1 r.2 + partialX u r.1 r.2
  set wm : ℝ × ℝ → ℝ := fun r ↦ partialT T u r.1 r.2 - partialX u r.1 r.2
  have hchar_deriv : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ (x t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt
        (fun r ↦ partialT T u (x + σ * (t - r)) r + σ * partialX u (x + σ * (t - r)) r)
        (v (x + σ * (t - s), s)) (Icc (0 : ℝ) t) s := by
    intro σ hσ x t ht s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hft := hasFDerivWithinAt_of_partials (u := ut_fn)
      (ut := fun r ↦ partialT T ut_fn r.1 r.2) hutx_cont hutx_deriv hutt_deriv
      (x + σ * (t - s)) s hsT
    have hfx := (hasFDerivWithinAt_of_partials (u := ux_fn)
      (ut := fun r ↦ partialT T ux_fn r.1 r.2) huxx_cont huxx_deriv huxt_deriv
      (x + σ * (t - s)) s hsT).const_smul σ
    have hsum : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ ut_fn q + σ * ux_fn q) _
        ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) T) (x + σ * (t - s), s) := hft.add hfx
    have hpath : HasFDerivWithinAt (fun r : ℝ ↦ (x + σ * (t - r), r))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (-σ)).prod (1 : ℝ →L[ℝ] ℝ)) (Icc (0 : ℝ) t) s := by
      have h1 : HasDerivWithinAt (fun r : ℝ ↦ x + σ * (t - r)) (-σ) (Icc (0 : ℝ) t) s := by
        simpa using
          (((hasDerivWithinAt_id s (Icc (0 : ℝ) t)).const_sub t).const_mul σ).const_add x
      exact h1.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_id s (Icc (0 : ℝ) t))
    have hcomp := (HasFDerivWithinAt.comp (g := fun q : ℝ × ℝ ↦ ut_fn q + σ * ux_fn q)
      (f := fun r : ℝ ↦ (x + σ * (t - r), r)) (t := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) T)
      s hsum hpath
      (fun r (hr : r ∈ Icc 0 t) ↦ ⟨trivial, hr.1, le_trans hr.2 ht.2⟩)).hasDerivWithinAt
    refine hcomp.congr_deriv ?_
    have hpde_at := hpde (x + σ * (t - s)) s hsT
    have hmix_at := hmixed (x + σ * (t - s)) s hsT
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    dsimp only [ut_fn, ux_fn, v] at hmix_at ⊢
    have htt_eq : partialT T (fun r : ℝ × ℝ ↦ partialT T u r.1 r.2) (x + σ * (t - s)) s =
        partialTT T u (x + σ * (t - s)) s := rfl
    have hxx_eq : partialX (fun r : ℝ × ℝ ↦ partialX u r.1 r.2) (x + σ * (t - s)) s =
        partialXX u (x + σ * (t - s)) s := rfl
    rw [hmix_at, htt_eq, hxx_eq]
    linear_combination hpde_at - partialXX u (x + σ * (t - s)) s * hσ
  have hv_cont_on : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuousOn_const.mul (hut_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith))).add
      (continuousOn_const.mul (hu_c1.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)))
  have hw_eq : ∀ x t, t ∈ Icc (0 : ℝ) T →
      partialT T u x t = ε * freeWaveDt f g x t + duhamelDt v x t := by
    intro x t ht
    have hv_plus_int : IntervalIntegrable (fun s ↦ v (x + t - s, s)) volume 0 t := by
      refine (hv_cont_on.comp (t := univ ×ˢ Icc (0 : ℝ) T)
        ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
        (fun s (hs : s ∈ Icc 0 t) ↦ ⟨trivial, hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable_of_Icc
        ht.1
    have hv_minus_int : IntervalIntegrable (fun s ↦ v (x - t + s, s)) volume 0 t := by
      refine (hv_cont_on.comp (t := univ ×ˢ Icc (0 : ℝ) T)
        ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
        (fun s (hs : s ∈ Icc 0 t) ↦ ⟨trivial, hs.1, le_trans hs.2 ht.2⟩)).intervalIntegrable_of_Icc
        ht.1
    have hftc_p := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun r : ℝ ↦ ut_fn (x + t - r, r) + ux_fn (x + t - r, r)) ht.1
      ((hut_cont.add hux_cont).comp (t := univ ×ˢ Icc (0 : ℝ) T)
        ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
        (fun s (hs : s ∈ Icc 0 t) ↦ ⟨trivial, hs.1, le_trans hs.2 ht.2⟩))
      (fun s hs ↦ by
        have h := (hchar_deriv 1 (by norm_num) x t ht s
          (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hs.2) fun r hr ↦
            ⟨le_of_lt (lt_trans hs.1 hr.1), le_of_lt hr.2⟩)
        have h' := h.congr_of_eventuallyEq
          (f₁ := fun r : ℝ ↦ ut_fn (x + t - r, r) + ux_fn (x + t - r, r))
          (Filter.Eventually.of_forall fun r ↦ by dsimp only [ut_fn, ux_fn]; ring_nf)
          (by dsimp only [ut_fn, ux_fn]; ring_nf)
        have heq_arg : x + 1 * (t - s) = x + t - s := by ring
        exact h'.congr_deriv (by rw [heq_arg])) hv_plus_int
    have hftc_m := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun r : ℝ ↦ ut_fn (x - t + r, r) - ux_fn (x - t + r, r)) ht.1
      ((hut_cont.sub hux_cont).comp (t := univ ×ˢ Icc (0 : ℝ) T)
        ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
        (fun s (hs : s ∈ Icc 0 t) ↦ ⟨trivial, hs.1, le_trans hs.2 ht.2⟩))
      (fun s hs ↦ by
        have h := (hchar_deriv (-1) (by norm_num) x t ht s
          (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hs.2) fun r hr ↦
            ⟨le_of_lt (lt_trans hs.1 hr.1), le_of_lt hr.2⟩)
        have h' := h.congr_of_eventuallyEq
          (f₁ := fun r : ℝ ↦ ut_fn (x - t + r, r) - ux_fn (x - t + r, r))
          (Filter.Eventually.of_forall fun r ↦ by dsimp only [ut_fn, ux_fn]; ring_nf)
          (by dsimp only [ut_fn, ux_fn]; ring_nf)
        have heq_arg : x + (-1) * (t - s) = x - t + s := by ring
        exact h'.congr_deriv (by rw [heq_arg])) hv_minus_int
    have hux0 : ∀ y : ℝ, partialX u y 0 = ε * deriv f y := by
      intro y
      have hdf : HasDerivAt f (deriv f y) y := (hf.differentiable two_ne_zero y).hasDerivAt
      have hd : HasDerivAt (fun z ↦ u (z, 0)) (ε * deriv f y) y :=
        (hdf.const_mul ε).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ hu0 z)
      rw [partialX_apply, hd.deriv]
    have h1' : x + t - t = x := by ring
    have h2' : x + t - 0 = x + t := by ring
    have h3' : x - t + t = x := by ring
    have h4' : x - t + 0 = x - t := by ring
    rw [h1', h2'] at hftc_p
    rw [h3', h4'] at hftc_m
    have hsum : wp (x, t) + wm (x, t) =
        (wp (x + t, 0) + wm (x - t, 0)) +
          ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s)) := by
      rw [intervalIntegral.integral_add hv_plus_int hv_minus_int, hftc_p, hftc_m]; ring
    have hwp_wm : wp (x, t) + wm (x, t) = 2 * partialT T u x t := by simp only [wp, wm]; ring
    have hinit : wp (x + t, 0) + wm (x - t, 0) = 2 * (ε * freeWaveDt f g x t) := by
      simp only [wp, wm, hut0, hux0, freeWaveDt_apply]; ring
    rw [duhamelDt_apply]; linarith
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hv₀_cont : Continuous v₀ :=
    hv_cont_on.comp_continuous
      (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
      (fun r ↦ ⟨trivial, clampTime_mem_Icc (le_of_lt hT) r.2⟩)
  have hu_eq : ∀ x t, t ∈ Icc (0 : ℝ) T →
      u (x, t) = ε * freeWave f g x t + duhamelOp v x t := by
    intro x t ht
    set diff : ℝ → ℝ := fun s ↦ u (x, s) - (ε * freeWave f g x s + duhamelOp v₀ x s)
    have hdiff_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt diff 0 (Icc (0 : ℝ) t) s := by
      intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hd1 : HasDerivWithinAt (fun r ↦ u (x, r)) (partialT T u x s) (Icc (0 : ℝ) t) s :=
        (hut_deriv x s hsT).mono (Icc_subset_Icc_right ht.2)
      have hd2 : HasDerivWithinAt (fun r ↦ ε * freeWave f g x r + duhamelOp v₀ x r)
          (ε * freeWaveDt f g x s + duhamelDt v₀ x s) (Icc (0 : ℝ) t) s :=
        (((hasDerivAt_freeWave_t hf hg x s).const_mul ε).add
          (hasDerivAt_duhamelOp_t hv₀_cont x s)).hasDerivWithinAt
      convert hd1.sub hd2 using 1
      rw [hw_eq x s hsT, duhamelDt_clampTime v x hsT, sub_self]
    have hconst : diff t - diff 0 = 0 := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (fun s hs ↦ (hdiff_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hdiff_deriv s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hs.2) fun r hr ↦
            ⟨le_of_lt (lt_trans hs.1 hr.1), le_of_lt hr.2⟩))
        intervalIntegrable_const
      simpa using hint.symm
    have hdiff0 : diff 0 = 0 := by
      simp only [diff, hu0, freeWave_zero_time, duhamelOp_zero_time]; ring
    rw [hdiff0, sub_zero, sub_eq_zero] at hconst
    rwa [duhamelOp_clampTime v x ht] at hconst
  exact ⟨hu_c1, hut_c1, hu_eq, hw_eq⟩

/-! ### Lightcone Support Propagation for Solutions (`support_sol`) -/

private lemma abs_rpow_le_mul_abs {p M z : ℝ} (hp : 1 < p) (hz : |z| ≤ M) :
    |z| ^ p ≤ M ^ (p - 1) * |z| := by
  by_cases h0 : z = 0
  · subst h0
    rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
  · have hpos : 0 < |z| := abs_pos.mpr h0
    have hmul := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg z) hz (by linarith : 0 ≤ p - 1)) (abs_nonneg z)
    have hadd : |z| ^ (p - 1) * |z| = |z| ^ p := by
      have hp_eq : p = (p - 1) + 1 := by ring
      conv_rhs => rw [hp_eq, Real.rpow_add hpos, Real.rpow_one]
    linarith

/-- **Finite speed of propagation for integral solutions**: any continuous solution `(u, w)` of
`system` on `ℝ × [0, T]` with initial data supported in `{|x| ≤ R}` satisfies `InLightConeOn R T u`
and `InLightConeOn R T w`. -/
theorem integralSol_inLightConeOn {A B p q ε T R : ℝ} {f g : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T) (hR : 0 ≤ R)
    (hsupp : HasInitialSupport f g R) (hsol : IsIntegralWaveSol A B p q f g ε T u w) :
    InLightConeOn R T u ∧ InLightConeOn R T w := by
  rcases hsol with ⟨hu_cont, hw_cont, hu_eq, hw_eq⟩
  set v : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hv_cont_on : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuousOn_const.mul (hw_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith))).add
      (continuousOn_const.mul (hu_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)))
  have hv₀_cont : Continuous v₀ :=
    hv_cont_on.comp_continuous
      (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
      fun r ↦ ⟨trivial, clampTime_mem_Icc (le_of_lt hT) r.2⟩
  have hpoint : ∀ x₀ t₀, t₀ ∈ Icc (0 : ℝ) T → t₀ + R < |x₀| →
      u (x₀, t₀) = 0 ∧ w (x₀, t₀) = 0 := by
    intro x₀ t₀ ht₀ hgt₀
    set K : Set (ℝ × ℝ) :=
      (Icc (x₀ - t₀) (x₀ + t₀) ×ˢ Icc (0 : ℝ) t₀) ∩ {r : ℝ × ℝ | |r.1 - x₀| ≤ t₀ - r.2}
    have hK_closed : IsClosed {r : ℝ × ℝ | |r.1 - x₀| ≤ t₀ - r.2} :=
      isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const))
        (continuous_const.sub continuous_snd)
    have hK_cpt : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hK_closed
    have hK_ne : K.Nonempty :=
      ⟨(x₀, t₀), ⟨⟨by linarith [ht₀.1], by linarith [ht₀.1]⟩, ⟨ht₀.1, le_rfl⟩⟩, by simp⟩
    have hK_sub : K ⊆ univ ×ˢ Icc (0 : ℝ) T :=
      fun r hr ↦ ⟨trivial, hr.1.2.1, le_trans hr.1.2.2 ht₀.2⟩
    have hsum_cont : ContinuousOn (fun r ↦ |u r| + |w r|) K :=
      (hu_cont.abs.add hw_cont.abs).mono hK_sub
    obtain ⟨p₀, _, hp₀_max⟩ := hK_cpt.exists_isMaxOn hK_ne hsum_cont
    set M₀ : ℝ := max 1 (|u p₀| + |w p₀|)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hbd : ∀ r ∈ K, |u r| + |w r| ≤ M₀ := fun r hr ↦
      le_trans (hp₀_max hr) (le_max_right 1 _)
    set L_lip : ℝ := |A| * M₀ ^ (p - 1) + |B| * M₀ ^ (q - 1)
    set C : ℝ := (t₀ + 1) * L_lip
    have hL_nn : 0 ≤ L_lip := by positivity
    have hC_nn : 0 ≤ C := mul_nonneg (by linarith [ht₀.1]) hL_nn
    have hcone_mem : ∀ y s, s ∈ Icc (0 : ℝ) t₀ → |y - x₀| ≤ t₀ - s → (y, s) ∈ K := by
      intro y s hs hy
      have hy1 : x₀ - t₀ ≤ y := by linarith [neg_abs_le (y - x₀), hs.1]
      have hy2 : y ≤ x₀ + t₀ := by linarith [le_abs_self (y - x₀), hs.1]
      exact ⟨⟨⟨hy1, hy2⟩, hs⟩, hy⟩
    have hfree_zero : ∀ y s, s ∈ Icc (0 : ℝ) t₀ → |y - x₀| ≤ t₀ - s →
        freeWave f g y s = 0 ∧ freeWaveDt f g y s = 0 := by
      intro y s hs hy
      have htri : |x₀| ≤ |y| + |x₀ - y| := by simpa using abs_add_le y (x₀ - y)
      have hsub : |x₀ - y| ≤ t₀ - s := by simpa [abs_sub_comm] using hy
      have hgt : s + R < |y| := by linarith
      exact ⟨inLightCone_iff.mp (freeWave_inLightCone hR hsupp) y s hs.1 hgt,
        inLightCone_iff.mp (freeWaveDt_inLightCone hsupp) y s hs.1 hgt⟩
    have hv₀_le : ∀ z r, r ∈ Icc (0 : ℝ) t₀ → |z - x₀| ≤ t₀ - r →
        |v₀ (z, r)| ≤ L_lip * (|u (z, r)| + |w (z, r)|) := by
      intro z r hr hz
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, le_trans hr.2 ht₀.2⟩
      have hsum_M : |u (z, r)| + |w (z, r)| ≤ M₀ := hbd (z, r) (hcone_mem z r hr hz)
      have hw_M : |w (z, r)| ≤ M₀ := le_trans (by linarith [abs_nonneg (u (z, r))]) hsum_M
      have hu_M : |u (z, r)| ≤ M₀ := le_trans (by linarith [abs_nonneg (w (z, r))]) hsum_M
      dsimp only [v₀, v]
      rw [clampTime_of_mem_Icc hrT]
      calc |A * |w (z, r)| ^ p + B * |u (z, r)| ^ q|
          ≤ |A * |w (z, r)| ^ p| + |B * |u (z, r)| ^ q| := abs_add_le _ _
        _ = |A| * |w (z, r)| ^ p + |B| * |u (z, r)| ^ q := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        _ ≤ |A| * (M₀ ^ (p - 1) * |w (z, r)|) + |B| * (M₀ ^ (q - 1) * |u (z, r)|) :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_rpow_le_mul_abs hp hw_M) (abs_nonneg A))
              (mul_le_mul_of_nonneg_left (abs_rpow_le_mul_abs hq hu_M) (abs_nonneg B))
        _ ≤ L_lip * (|u (z, r)| + |w (z, r)|) := by
            have hA_nn : 0 ≤ |A| * M₀ ^ (p - 1) := by positivity
            have hB_nn : 0 ≤ |B| * M₀ ^ (q - 1) := by positivity
            have h1 : |A| * (M₀ ^ (p - 1) * |w (z, r)|) ≤
                (|A| * M₀ ^ (p - 1)) * (|u (z, r)| + |w (z, r)|) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u (z, r))]) hA_nn
            have h2 : |B| * (M₀ ^ (q - 1) * |u (z, r)|) ≤
                (|B| * M₀ ^ (q - 1)) * (|u (z, r)| + |w (z, r)|) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w (z, r))]) hB_nn
            dsimp only [L_lip]
            linarith
    have hind : ∀ n : ℕ, ∀ y s, s ∈ Icc (0 : ℝ) t₀ → |y - x₀| ≤ t₀ - s →
        |u (y, s)| + |w (y, s)| ≤ M₀ * ((C * s) ^ n / (Nat.factorial n : ℝ)) := by
      intro n
      induction n with
      | zero =>
        intro y s hs hy
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        exact hbd (y, s) (hcone_mem y s hs hy)
      | succ n ih =>
        intro y s hs hy
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht₀.2⟩
        have hfz := hfree_zero y s hs hy
        have hu_op : u (y, s) = duhamelOp v₀ y s := by
          rw [hu_eq y s hsT, hfz.1, mul_zero, zero_add, duhamelOp_clampTime v y hsT]
        have hw_dt : w (y, s) = duhamelDt v₀ y s := by
          rw [hw_eq y s hsT, hfz.2, mul_zero, zero_add, duhamelDt_clampTime v y hsT]
        have hv₀_step : ∀ r ∈ Icc (0 : ℝ) s, ∀ z ∈ Icc (y - s + r) (y + s - r),
            |v₀ (z, r)| ≤ L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) := by
          intro r hr z hz
          have hr₀ : r ∈ Icc (0 : ℝ) t₀ := ⟨hr.1, le_trans hr.2 hs.2⟩
          have hzy : |z - y| ≤ s - r := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have hzx : |z - x₀| ≤ t₀ - r := by
            have htri : |z - x₀| ≤ |z - y| + |y - x₀| := by simpa using abs_add_le (z - y) (y - x₀)
            linarith
          exact le_trans (hv₀_le z r hr₀ hzx)
            (mul_le_mul_of_nonneg_left (ih z r hr₀ hzx) hL_nn)
        have hint_pow : ∫ r in (0 : ℝ)..s, L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) =
            L_lip * M₀ * C ^ n * (s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
          have hrew : (fun r : ℝ ↦ L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ)))) =
              fun r ↦ (L_lip * M₀ * C ^ n / (Nat.factorial n : ℝ)) * r ^ n := by
            ext r; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_succ]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
        have hu_cont_r : Continuous fun r ↦ ∫ z in (y - s + r)..(y + s - r), |v₀ (z, r)| := by
          have hchg : ∀ r, (∫ z in (y - s + r)..(y + s - r), |v₀ (z, r)|) =
              (2 * (s - r)) * ∫ τ in (0 : ℝ)..1,
                |v₀ ((y - s + r) + τ * (2 * (s - r)), r)| := by
            intro r
            by_cases h0 : 2 * (s - r) = 0
            · have hr : s = r := by linarith
              subst hr
              have h1 : y - s + s = y := by ring
              have h2 : y + s - s = y := by ring
              simp [h1, h2]
            · have h2 := intervalIntegral.integral_comp_mul_right
                (fun z ↦ |v₀ ((y - s + r) + z, r)|) h0 (a := 0) (b := 1)
              simp only [zero_mul, one_mul, smul_eq_mul] at h2
              have h3 := intervalIntegral.integral_comp_add_left
                (fun z ↦ |v₀ (z, r)|) (y - s + r) (a := 0) (b := 2 * (s - r))
              have hb : y - s + r + 2 * (s - r) = y + s - r := by ring
              simp only [add_zero, hb] at h3
              rw [← h3, h2, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
          simp_rw [hchg]
          refine ((continuous_const.sub continuous_id).const_mul 2).mul ?_
          have hcomp : Continuous fun q : ℝ × ℝ ↦
              |v₀ ((y - s + q.1) + q.2 * (2 * (s - q.1)), q.1)| :=
            hv₀_cont.abs.comp (Continuous.prodMk (by fun_prop) continuous_fst)
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun r τ ↦ |v₀ ((y - s + r) + τ * (2 * (s - r)), r)|) hcomp 0 1
        have hint_pow_int : IntervalIntegrable
            (fun r ↦ L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ)))) volume 0 s :=
          (Continuous.mul continuous_const
            (Continuous.mul continuous_const
              ((continuous_const.mul continuous_id |>.pow n).div_const _))).intervalIntegrable 0 s
        have hu_est :
            |u (y, s)| ≤
              t₀ * (L_lip * M₀ * C ^ n * (s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))) := by
          rw [hu_op]
          refine le_trans (abs_duhamelOp_le hv₀_cont hs.1) ?_
          rw [duhamelOp_apply]
          have h_inner : ∀ r ∈ Icc (0 : ℝ) s,
              ∫ z in (y - s + r)..(y + s - r), |v₀ (z, r)| ≤
                (2 * t₀) * (L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ)))) := by
            intro r hr
            have hvz : IntervalIntegrable (fun z ↦ |v₀ (z, r)|) volume
                (y - s + r) (y + s - r) :=
              (hv₀_cont.abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
            have hm := intervalIntegral.integral_mono_on (by linarith [hr.2]) hvz
              intervalIntegrable_const fun z hz ↦ hv₀_step r hr z hz
            rw [intervalIntegral.integral_const, smul_eq_mul] at hm
            have hlen : (y + s - r) - (y - s + r) ≤ 2 * t₀ := by linarith [hr.1, hs.2]
            have hbd_nn : 0 ≤ L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) :=
              mul_nonneg hL_nn (mul_nonneg (le_of_lt hM₀_pos)
                (div_nonneg (pow_nonneg (mul_nonneg hC_nn hr.1) n) (Nat.cast_nonneg _)))
            exact le_trans hm (mul_le_mul_of_nonneg_right hlen hbd_nn)
          have h_outer : ∫ r in (0 : ℝ)..s, ∫ z in (y - s + r)..(y + s - r), |v₀ (z, r)| ≤
              (2 * t₀) *
                ∫ r in (0 : ℝ)..s, L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) := by
            calc ∫ r in (0 : ℝ)..s, ∫ z in (y - s + r)..(y + s - r), |v₀ (z, r)|
                ≤ ∫ r in (0 : ℝ)..s,
                    (2 * t₀) * (L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ)))) :=
                  intervalIntegral.integral_mono_on hs.1 (hu_cont_r.intervalIntegrable 0 s)
                    (hint_pow_int.const_mul _) h_inner
              _ = (2 * t₀) *
                    ∫ r in (0 : ℝ)..s, L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) :=
                  intervalIntegral.integral_const_mul _ _
          rw [hint_pow] at h_outer
          have hhalf := mul_le_mul_of_nonneg_left h_outer (by positivity : (0 : ℝ) ≤ 1 / 2)
          linarith
        have hw_est :
            |w (y, s)| ≤ L_lip * M₀ * C ^ n * (s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
          rw [hw_dt]
          refine le_trans (abs_duhamelDt_le hv₀_cont hs.1) ?_
          rw [duhamelDt_apply]
          have hi : IntervalIntegrable
              (fun r ↦ |v₀ (y + s - r, r)| + |v₀ (y - s + r, r)|) volume 0 s :=
            ((hv₀_cont.abs.comp (by fun_prop)).add
              (hv₀_cont.abs.comp (by fun_prop))).intervalIntegrable 0 s
          have h_ing : ∀ r ∈ Icc (0 : ℝ) s,
              |v₀ (y + s - r, r)| + |v₀ (y - s + r, r)| ≤
                2 * (L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ)))) := by
            intro r hr
            have h1 := hv₀_step r hr (y + s - r) ⟨by linarith [hr.2], le_rfl⟩
            have h2 := hv₀_step r hr (y - s + r) ⟨le_rfl, by linarith [hr.2]⟩
            linarith
          have h_outer : ∫ r in (0 : ℝ)..s, (|v₀ (y + s - r, r)| + |v₀ (y - s + r, r)|) ≤
              2 * ∫ r in (0 : ℝ)..s, L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) := by
            calc ∫ r in (0 : ℝ)..s, (|v₀ (y + s - r, r)| + |v₀ (y - s + r, r)|)
                ≤ ∫ r in (0 : ℝ)..s,
                    2 * (L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ)))) :=
                  intervalIntegral.integral_mono_on hs.1 hi (hint_pow_int.const_mul _) h_ing
              _ = 2 * ∫ r in (0 : ℝ)..s, L_lip * (M₀ * ((C * r) ^ n / (Nat.factorial n : ℝ))) :=
                  intervalIntegral.integral_const_mul _ _
          rw [hint_pow] at h_outer
          have hhalf := mul_le_mul_of_nonneg_left h_outer (by positivity : (0 : ℝ) ≤ 1 / 2)
          linarith
        have hsum : |u (y, s)| + |w (y, s)| ≤
            (t₀ + 1) * L_lip * M₀ * C ^ n * (s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
          linarith
        convert hsum using 1
        dsimp only [C]; rw [mul_pow]; ring
    have hlim : Filter.Tendsto (fun n : ℕ ↦ M₀ * ((C * t₀) ^ n / (Nat.factorial n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (C * t₀)).const_mul M₀
    have hzero : |u (x₀, t₀)| + |w (x₀, t₀)| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun n ↦ hind n x₀ t₀ ⟨ht₀.1, le_rfl⟩ (by simp))
    have hu0 : |u (x₀, t₀)| = 0 := by linarith [abs_nonneg (u (x₀, t₀)), abs_nonneg (w (x₀, t₀))]
    have hw0 : |w (x₀, t₀)| = 0 := by linarith [abs_nonneg (u (x₀, t₀)), abs_nonneg (w (x₀, t₀))]
    exact ⟨abs_eq_zero.mp hu0, abs_eq_zero.mp hw0⟩
  refine ⟨?_, ?_⟩
  · rw [inLightConeOn_iff]; intro x t ht hgt; exact (hpoint x t ht hgt).1
  · rw [inLightConeOn_iff]; intro x t ht hgt; exact (hpoint x t ht hgt).2

/-- **Finite speed of propagation (`support_sol`, equation (2.2) in `arXiv:2205.07198v3`)**:
any classical `C^2` solution `u` of `IVP_combined` on `ℝ × [0, T]` with initial data supported in
`{|x| ≤ R}` satisfies `InLightConeOn R T u` and
`InLightConeOn R T (fun r ↦ partialT T u r.1 r.2)`. -/
theorem classicalSol_inLightConeOn {A B p q ε T R : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T) (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasInitialSupport f g R) (hsol : IsClassicalWaveSol A B p q f g ε T u) :
    InLightConeOn R T u ∧ InLightConeOn R T (fun r ↦ partialT T u r.1 r.2) :=
  integralSol_inLightConeOn hp hq hT hR hsupp
    (isC1IntegralWaveSol_to_isIntegralWaveSol
      (classicalSol_to_integralSystem hp hq hT hf hg hsol))

end

end Papers.arxiv_2205_07198
