module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v2), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.DispersionModes
public import Papers.arxiv_2205_01585.ModalFlow
public import Papers.arxiv_2205_01585.SurfaceBasis
public import Papers.arxiv_2205_01585.WeaklyNonlinearModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Galerkin Spectral Projection of the Weakly Nonlinear Water-Wave System

Derives the exact finite-mode and uniformly dominated infinite-series Galerkin spectral ODE
systems by projecting the weakly nonlinear water-wave PDEs onto the orthonormal flat-surface
Kirchhoff–Lamb eigenbasis $\xi_n$ for Panayotaros and Vargas-Magaña, *Water wave problem with
inclined walls* (`arXiv:2205.01585v2`).

## Main declarations

- `Papers.arxiv_2205_01585.partialY_modalSum_restSurface`: vertical normal derivative of a
  finite modal potential along the rest surface $[-B, B] \times \{B\}$.
- `Papers.arxiv_2205_01585.spectral_projection_finite`,
  `Papers.arxiv_2205_01585.spectral_projection_finite_mem`: exact finite-mode Galerkin
  spectral ODE projection.
- `Papers.arxiv_2205_01585.spectral_projection_tsum`: infinite-series Galerkin spectral ODE
  projection under dominated summable derivative bounds.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.7 (,
  , lines 1015--1190).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped NNReal Real InnerProductSpace Topology

/-! ### Galerkin Spectral Projection -/

private lemma cont_surfaceMode (B : ℝ) (n : ℕ) : Continuous (surfaceMode B n) :=
  (contDiff_surfaceMode (k := 0) B n).continuous

private lemma cont_deriv_surfaceMode (B : ℝ) (n : ℕ) : Continuous (deriv (surfaceMode B n)) := by
  rw [show deriv (surfaceMode B n) = fun s ↦ partialX (normalMode B n) (point2 s B) from
    funext fun s ↦ (partialX_normalMode_restSurface B n s).symm]
  exact (contDiff_partialX (n := 1) (contDiff_normalMode B n)).continuous.comp
    (continuous_point2 continuous_id continuous_const)

private lemma cont_secondDeriv_surfaceMode (B : ℝ) (n : ℕ) :
    Continuous (deriv (deriv (surfaceMode B n))) := by
  rw [show deriv (deriv (surfaceMode B n)) = fun s ↦ partialXX (normalMode B n) (point2 s B) from
    funext fun s ↦ (partialXX_normalMode_restSurface B n s).symm,
    show partialXX (normalMode B n) = partialX (partialX (normalMode B n)) from
      funext (partialXX_def _)]
  exact (contDiff_partialX (n := 0) (contDiff_partialX (n := 1)
    (contDiff_normalMode B n))).continuous.comp (continuous_point2 continuous_id continuous_const)

private lemma cont_restSurface_partials {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (B : ℝ) :
    Continuous (fun s ↦ partialX u (point2 s B)) ∧
    Continuous (fun s ↦ partialY u (point2 s B)) ∧
    Continuous (fun s ↦ partialXY u (point2 s B)) ∧
    Continuous (fun s ↦ partialYY u (point2 s B)) := by
  have hc := continuous_point2 continuous_id (continuous_const (y := B))
  refine ⟨(contDiff_partialX (n := 1) hu).continuous.comp hc,
    (contDiff_partialY (n := 1) hu).continuous.comp hc, ?_, ?_⟩
  · rw [show partialXY u = partialX (partialY u) from funext (partialXY_def u)]
    exact (contDiff_partialX (n := 0) (contDiff_partialY (n := 1) hu)).continuous.comp hc
  · rw [show partialYY u = partialY (partialY u) from funext (partialYY_def u)]
    exact (contDiff_partialY (n := 0) (contDiff_partialY (n := 1) hu)).continuous.comp hc

private lemma partialX_modalSum_restSurface (b : ℕ → ℝ) (S : Finset ℕ) (B s : ℝ) :
    partialX (modalPotential b S B) (point2 s B) = ∑ n ∈ S, b n * deriv (surfaceMode B n) s := by
  rw [show modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r from
      funext (modalPotential_def b S B),
    partialX_finset_sum S _ fun n _ ↦
      (contDiff_const.mul (contDiff_normalMode (k := 1) B n)).differentiable one_ne_zero _]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [partialX_const_mul (b n) ((contDiff_normalMode (k := 1) B n).differentiable one_ne_zero _),
      partialX_normalMode_restSurface]

/-- Vertical partial derivative of a finite modal potential `modalPotential b S B` evaluated on
the flat rest surface $[s, B]$ in terms of the squared dispersion frequencies and surface modes. -/
theorem partialY_modalSum_restSurface {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    (b : ℕ → ℝ) (S : Finset ℕ) (s : ℝ) :
    partialY (modalPotential b S B) (point2 s B) =
      ∑ n ∈ S, b n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) := by
  rw [show modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r from
      funext (modalPotential_def b S B),
    partialY_finset_sum S _ fun n _ ↦
      (contDiff_const.mul (contDiff_normalMode (k := 1) B n)).differentiable one_ne_zero _]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [partialY_const_mul (b n) ((contDiff_normalMode (k := 1) B n).differentiable one_ne_zero _),
      partialY_normalMode_restSurface hB hg]

private lemma partialXY_modalSum_restSurface {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    (b : ℕ → ℝ) (S : Finset ℕ) (s : ℝ) :
    partialXY (modalPotential b S B) (point2 s B) =
      ∑ n ∈ S, b n * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s) := by
  rw [show modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r from
      funext (modalPotential_def b S B),
    partialXY_finset_sum S _ fun n _ ↦
      (contDiff_const.mul (contDiff_normalMode (k := 2) B n)).contDiffAt]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [partialXY_const_mul (b n) (contDiff_normalMode (k := 2) B n).contDiffAt,
      partialXY_normalMode_restSurface hB hg]

private lemma partialYY_modalSum_restSurface (b : ℕ → ℝ) (S : Finset ℕ) (B s : ℝ) :
    partialYY (modalPotential b S B) (point2 s B) =
      ∑ n ∈ S, b n * (-deriv (deriv (surfaceMode B n)) s) := by
  rw [show modalPotential b S B = fun r ↦ ∑ n ∈ S, b n * normalMode B n r from
      funext (modalPotential_def b S B),
    partialYY_finset_sum S _ fun n _ ↦
      (contDiff_const.mul (contDiff_normalMode (k := 2) B n)).contDiffAt]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [partialYY_const_mul (b n) (contDiff_normalMode (k := 2) B n).contDiffAt,
      partialYY_normalMode_restSurface]

private lemma uIcc_symm_mem {B s : ℝ} (hB : 0 < B) (hs : s ∈ uIcc (-B) B) : s ∈ Icc (-B) B := by
  rwa [uIcc_of_le (by linarith)] at hs

private lemma integral_modal_coeff_proj {B : ℝ} (hB : 0 < B) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hc0 : m ∉ S → c m = 0) :
    (∫ s in (-B)..B, (∑ n ∈ S, c n * surfaceMode B n s) * surfaceMode B m s) = c m := by
  rw [show (fun s ↦ (∑ n ∈ S, c n * surfaceMode B n s) * surfaceMode B m s) =
      fun s ↦ ∑ n ∈ S, c n * (surfaceMode B n s * surfaceMode B m s) from funext fun s ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring,
    intervalIntegral.integral_finsetSum (f := fun n s ↦ c n * (surfaceMode B n s *
      surfaceMode B m s)) fun n _ ↦ (continuous_const.mul ((cont_surfaceMode B n).mul
        (cont_surfaceMode B m))).intervalIntegrable _ _]
  have hsum : (∑ n ∈ S, ∫ s in (-B)..B, c n * (surfaceMode B n s * surfaceMode B m s)) =
      ∑ n ∈ S, (if n = m then c m else 0) := Finset.sum_congr rfl fun n hn ↦ by
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hnm
    · subst hnm; rw [integral_surfaceMode_mul_self hB hm, mul_one]
    · rw [integral_surfaceMode_mul_eq_zero_of_ne hB (hS n hn) hm hnm, mul_zero]
  rw [hsum]; simp only [Finset.sum_ite_eq']; split_ifs with h
  · rfl
  · exact (hc0 h).symm

private lemma integral_surfaceMode_double_sum (B : ℝ) (S : Finset ℕ) (F G : ℕ → ℝ → ℝ)
    (hF : ∀ n, Continuous (F n)) (hG : ∀ n, Continuous (G n)) (m : ℕ) :
    (∫ s in (-B)..B, (∑ n₁ ∈ S, F n₁ s) * (∑ n₂ ∈ S, G n₂ s) * surfaceMode B m s) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∫ s in (-B)..B, F n₁ s * G n₂ s * surfaceMode B m s := by
  rw [show (fun s ↦ (∑ n₁ ∈ S, F n₁ s) * (∑ n₂ ∈ S, G n₂ s) * surfaceMode B m s) =
      fun s ↦ ∑ n₁ ∈ S, ∑ n₂ ∈ S, F n₁ s * G n₂ s * surfaceMode B m s from funext fun s ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n₁ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul],
    intervalIntegral.integral_finsetSum (f := fun n₁ s ↦
      ∑ n₂ ∈ S, F n₁ s * G n₂ s * surfaceMode B m s) fun n₁ _ ↦
        (continuous_finsetSum S fun n₂ _ ↦
          ((hF n₁).mul (hG n₂)).mul (cont_surfaceMode B m)).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun n₁ _ ↦
    intervalIntegral.integral_finsetSum (f := fun n₂ s ↦ F n₁ s * G n₂ s * surfaceMode B m s)
      fun n₂ _ ↦ (((hF n₁).mul (hG n₂)).mul (cont_surfaceMode B m)).intervalIntegrable _ _

private lemma integral_advection_modalSum {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (S : Finset ℕ)
    (c d : ℕ → ℝ) (m : ℕ) :
    (∫ s in (-B)..B, (partialXY (modalPotential c S B) (point2 s B) *
        partialX (modalPotential d S B) (point2 s B) +
      partialYY (modalPotential c S B) (point2 s B) *
        partialY (modalPotential d S B) (point2 s B)) * surfaceMode B m s) =
      g⁻¹ * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * c n₁ * d n₂ := by
  let f1 : ℕ → ℝ → ℝ := fun n s ↦ c n * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)
  let g1 : ℕ → ℝ → ℝ := fun n s ↦ d n * deriv (surfaceMode B n) s
  let f2 : ℕ → ℝ → ℝ := fun n s ↦ c n * (-deriv (deriv (surfaceMode B n)) s)
  let g2 : ℕ → ℝ → ℝ := fun n s ↦ d n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
  have hf1 : ∀ n, Continuous (f1 n) :=
    fun n ↦ continuous_const.mul (continuous_const.mul (cont_deriv_surfaceMode B n))
  have hg1 : ∀ n, Continuous (g1 n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
  have hf2 : ∀ n, Continuous (f2 n) :=
    fun n ↦ continuous_const.mul (cont_secondDeriv_surfaceMode B n).neg
  have hg2 : ∀ n, Continuous (g2 n) :=
    fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
  have hi1 : IntervalIntegrable
      (fun s ↦ (∑ n₁ ∈ S, f1 n₁ s) * (∑ n₂ ∈ S, g1 n₂ s) * surfaceMode B m s) volume (-B) B :=
    (((continuous_finsetSum S fun n _ ↦ hf1 n).mul
      (continuous_finsetSum S fun n _ ↦ hg1 n)).mul (cont_surfaceMode B m)).intervalIntegrable
      (-B) B
  have hi2 : IntervalIntegrable
      (fun s ↦ (∑ n₁ ∈ S, f2 n₁ s) * (∑ n₂ ∈ S, g2 n₂ s) * surfaceMode B m s) volume (-B) B :=
    (((continuous_finsetSum S fun n _ ↦ hf2 n).mul
      (continuous_finsetSum S fun n _ ↦ hg2 n)).mul (cont_surfaceMode B m)).intervalIntegrable
      (-B) B
  rw [show (fun s ↦ (partialXY (modalPotential c S B) (point2 s B) *
        partialX (modalPotential d S B) (point2 s B) +
      partialYY (modalPotential c S B) (point2 s B) *
        partialY (modalPotential d S B) (point2 s B)) * surfaceMode B m s) = fun s ↦
      (∑ n₁ ∈ S, f1 n₁ s) * (∑ n₂ ∈ S, g1 n₂ s) * surfaceMode B m s +
      (∑ n₁ ∈ S, f2 n₁ s) * (∑ n₂ ∈ S, g2 n₂ s) * surfaceMode B m s from funext fun s ↦ by
        simp only [partialXY_modalSum_restSurface hB hg, partialX_modalSum_restSurface,
          partialYY_modalSum_restSurface, partialY_modalSum_restSurface hB hg]
        dsimp [f1, g1, f2, g2]; ring,
    intervalIntegral.integral_add hi1 hi2,
    integral_surfaceMode_double_sum B S f1 g1 hf1 hg1 m,
    integral_surfaceMode_double_sum B S f2 g2 hf2 hg2 m, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  have hA1 : (∫ s in (-B)..B, f1 n₁ s * g1 n₂ s * surfaceMode B m s) =
      (c n₁ * d n₂ * (g⁻¹ * dispersionFreqSq B g n₁)) * tripleIntegralDeriv B n₁ n₂ m := by
    rw [show (fun s ↦ f1 n₁ s * g1 n₂ s * surfaceMode B m s) = fun s ↦
        (c n₁ * d n₂ * (g⁻¹ * dispersionFreqSq B g n₁)) *
          (deriv (surfaceMode B n₁) s * deriv (surfaceMode B n₂) s * surfaceMode B m s) from
        funext fun _ ↦ by dsimp [f1, g1]; ring,
      intervalIntegral.integral_const_mul, ← tripleIntegralDeriv_def]
  have hA2 : (∫ s in (-B)..B, f2 n₁ s * g2 n₂ s * surfaceMode B m s) =
      (-(c n₁ * d n₂ * (g⁻¹ * dispersionFreqSq B g n₂))) *
        tripleIntegralSecondDeriv B n₁ n₂ m := by
    rw [show (fun s ↦ f2 n₁ s * g2 n₂ s * surfaceMode B m s) = fun s ↦
        (-(c n₁ * d n₂ * (g⁻¹ * dispersionFreqSq B g n₂))) *
          (deriv (deriv (surfaceMode B n₁)) s * surfaceMode B n₂ s * surfaceMode B m s) from
        funext fun _ ↦ by dsimp [f2, g2]; ring,
      intervalIntegral.integral_const_mul, ← tripleIntegralSecondDeriv_def]
  rw [hA1, hA2, interactionA_def]; ring

private lemma integral_sq_grad_modalSum {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (S : Finset ℕ)
    (a : ℕ → ℝ) (m : ℕ) :
    (∫ s in (-B)..B, ‖gradient (modalPotential a S B) (point2 s B)‖ ^ 2 * surfaceMode B m s) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionB B g n₁ n₂ m * a n₁ * a n₂ := by
  let fx : ℕ → ℝ → ℝ := fun n s ↦ a n * deriv (surfaceMode B n) s
  let fy : ℕ → ℝ → ℝ := fun n s ↦ a n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
  have hfx : ∀ n, Continuous (fx n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
  have hfy : ∀ n, Continuous (fy n) :=
    fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
  have hi1 : IntervalIntegrable
      (fun s ↦ (∑ n₁ ∈ S, fx n₁ s) * (∑ n₂ ∈ S, fx n₂ s) * surfaceMode B m s) volume (-B) B :=
    (((continuous_finsetSum S fun n _ ↦ hfx n).mul
      (continuous_finsetSum S fun n _ ↦ hfx n)).mul (cont_surfaceMode B m)).intervalIntegrable
      (-B) B
  have hi2 : IntervalIntegrable
      (fun s ↦ (∑ n₁ ∈ S, fy n₁ s) * (∑ n₂ ∈ S, fy n₂ s) * surfaceMode B m s) volume (-B) B :=
    (((continuous_finsetSum S fun n _ ↦ hfy n).mul
      (continuous_finsetSum S fun n _ ↦ hfy n)).mul (cont_surfaceMode B m)).intervalIntegrable
      (-B) B
  rw [show (fun s ↦ ‖gradient (modalPotential a S B) (point2 s B)‖ ^ 2 * surfaceMode B m s) =
      fun s ↦ (∑ n₁ ∈ S, fx n₁ s) * (∑ n₂ ∈ S, fx n₂ s) * surfaceMode B m s +
        (∑ n₁ ∈ S, fy n₁ s) * (∑ n₂ ∈ S, fy n₂ s) * surfaceMode B m s from funext fun s ↦ by
      rw [norm_sq_gradient, partialX_modalSum_restSurface, partialY_modalSum_restSurface hB hg]
      dsimp [fx, fy]; ring,
    intervalIntegral.integral_add hi1 hi2,
    integral_surfaceMode_double_sum B S fx fx hfx hfx m,
    integral_surfaceMode_double_sum B S fy fy hfy hfy m, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  have hR1 : (∫ s in (-B)..B, fx n₁ s * fx n₂ s * surfaceMode B m s) =
      (a n₁ * a n₂) * tripleIntegralDeriv B n₁ n₂ m := by
    rw [show (fun s ↦ fx n₁ s * fx n₂ s * surfaceMode B m s) = fun s ↦
        (a n₁ * a n₂) * (deriv (surfaceMode B n₁) s * deriv (surfaceMode B n₂) s *
          surfaceMode B m s) from funext fun _ ↦ by dsimp [fx]; ring,
      intervalIntegral.integral_const_mul, ← tripleIntegralDeriv_def]
  have hR2 : (∫ s in (-B)..B, fy n₁ s * fy n₂ s * surfaceMode B m s) =
      (a n₁ * a n₂ * (g⁻¹ ^ 2 * dispersionFreqSq B g n₁ * dispersionFreqSq B g n₂)) *
        tripleIntegral0 B n₁ n₂ m := by
    rw [show (fun s ↦ fy n₁ s * fy n₂ s * surfaceMode B m s) = fun s ↦
        (a n₁ * a n₂ * (g⁻¹ ^ 2 * dispersionFreqSq B g n₁ * dispersionFreqSq B g n₂)) *
          (surfaceMode B n₁ s * surfaceMode B n₂ s * surfaceMode B m s) from
        funext fun _ ↦ by dsimp [fy]; ring,
      intervalIntegral.integral_const_mul, ← tripleIntegral0_def]
  rw [hR1, hR2, interactionB_def]; ring

/-- Exact finite-mode Galerkin spectral projection: for any `m ∈ S`, or any `m ≥ 1` with
vanishing `m`-th mode outside `S`, finite modal expansions solving `SatisfiesWeaklyNonlinearSystem`
satisfy the exact spectral ODEs `spectralRhsB` and `spectralRhsA`. -/
theorem spectral_projection_finite {V ψ : Plane → ℝ → ℝ} {b a : ℕ → ℝ → ℝ} {S : Finset ℕ}
    {B g ε t : ℝ} (hB : 0 < B) (hg : 0 < g) (hS : ∀ n ∈ S, 1 ≤ n)
    (hV : ∀ r τ, V r τ = modalPotential (fun n ↦ b n τ) S B r)
    (hψ : ∀ r τ, ψ r τ = modalPotential (fun n ↦ a n τ) S B r)
    (hb_diff : ∀ n ∈ S, DifferentiableAt ℝ (b n) t)
    (ha_diff : ∀ n ∈ S, DifferentiableAt ℝ (a n) t)
    (hsys : SatisfiesWeaklyNonlinearSystem V ψ B g ε) {m : ℕ} (hm : 1 ≤ m)
    (hm_mem : m ∈ S ∨ (b m t = 0 ∧ a m t = 0 ∧ deriv (b m) t = 0 ∧ deriv (a m) t = 0)) :
    deriv (b m) t = spectralRhsB B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m ∧
      deriv (a m) t = spectralRhsA B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m := by
  have hω_ne : dispersionFreqSq B g m ≠ 0 := (dispersionFreqSq_pos hB hg hm).ne'
  have hV_fun : ∀ τ, (fun r ↦ V r τ) = modalPotential (fun n ↦ b n τ) S B :=
    fun τ ↦ funext fun r ↦ hV r τ
  have hψ_fun : ∀ τ, (fun r ↦ ψ r τ) = modalPotential (fun n ↦ a n τ) S B :=
    fun τ ↦ funext fun r ↦ hψ r τ
  obtain ⟨_, _, hEq1, hEq2⟩ := (satisfiesWeaklyNonlinearSystem_def V ψ B g ε).mp hsys
  obtain ⟨hcVx, hcVy, hcVxy, hcVyy⟩ :=
    cont_restSurface_partials (hV_fun t ▸ contDiff_modalPotential _ S B) B
  obtain ⟨hcψx, hcψy, hcψxy, hcψyy⟩ :=
    cont_restSurface_partials (hψ_fun t ▸ contDiff_modalPotential _ S B) B
  have hdtV : ∀ s, deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t =
      ∑ n ∈ S, deriv (b n) t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) := fun s ↦ by
    rw [show (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) = ∑ n ∈ S, fun τ ↦
        b n τ * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) from funext fun τ ↦ by
        simp only [Finset.sum_apply, hV_fun τ, partialY_modalSum_restSurface hB hg],
      (HasDerivAt.sum fun n hn ↦ (hb_diff n hn).hasDerivAt.mul_const _).deriv]
  have hdtψ : ∀ s, deriv (fun τ ↦ ψ (point2 s B) τ) t =
      ∑ n ∈ S, deriv (a n) t * surfaceMode B n s := fun s ↦ by
    rw [show (fun τ ↦ ψ (point2 s B) τ) = ∑ n ∈ S, fun τ ↦ a n τ * surfaceMode B n s from
        funext fun τ ↦ by simp only [Finset.sum_apply, hψ, modalPotential_def, ← surfaceMode_def],
      (HasDerivAt.sum fun n hn ↦ (ha_diff n hn).hasDerivAt.mul_const _).deriv]
  have hLHS1 : (∫ s in (-B)..B,
      deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t * surfaceMode B m s) =
      deriv (b m) t * (g⁻¹ * dispersionFreqSq B g m) := by
    rw [show (fun s ↦ deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t *
          surfaceMode B m s) = fun s ↦ (∑ n ∈ S, (deriv (b n) t *
          (g⁻¹ * dispersionFreqSq B g n)) * surfaceMode B n s) * surfaceMode B m s from
        funext fun s ↦ by rw [hdtV s]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring]
    exact integral_modal_coeff_proj hB S hS _ hm fun h ↦
      by rcases hm_mem with h1 | ⟨_, _, h2, _⟩; exacts [absurd h1 h, by rw [h2, zero_mul]]
  have hRHS1 : (∫ s in (-B)..B, weaklyNonlinearEq1Rhs V ψ B ε s t * surfaceMode B m s) =
      a m t * (g⁻¹ * dispersionFreqSq B g m) +
        g⁻¹ * ε * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * a n₁ t * b n₂ t := by
    have hI1 : (∫ s in (-B)..B, partialY (fun r ↦ ψ r t) (point2 s B) * surfaceMode B m s) =
        a m t * (g⁻¹ * dispersionFreqSq B g m) := by
      rw [show (fun s ↦ partialY (fun r ↦ ψ r t) (point2 s B) * surfaceMode B m s) =
          fun s ↦ (∑ n ∈ S, (a n t * (g⁻¹ * dispersionFreqSq B g n)) *
            surfaceMode B n s) * surfaceMode B m s from funext fun s ↦ by
          simp only [hψ_fun t, partialY_modalSum_restSurface hB hg]
          congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring]
      exact integral_modal_coeff_proj hB S hS _ hm fun h ↦
        by rcases hm_mem with h1 | ⟨_, h2, _, _⟩; exacts [absurd h1 h, by rw [h2, zero_mul]]
    have hi2 : IntervalIntegrable (fun s ↦ (partialXY (modalPotential (fun n ↦ a n t) S B)
        (point2 s B) * partialX (modalPotential (fun n ↦ b n t) S B) (point2 s B) +
      partialYY (modalPotential (fun n ↦ a n t) S B) (point2 s B) *
        partialY (modalPotential (fun n ↦ b n t) S B) (point2 s B)) *
        surfaceMode B m s) volume (-B) B := by
      rw [← hψ_fun t, ← hV_fun t]
      exact (((hcψxy.mul hcVx).add (hcψyy.mul hcVy)).mul (cont_surfaceMode B m)).intervalIntegrable
        (-B) B
    have hi1 : IntervalIntegrable
        (fun s ↦ partialY (fun r ↦ ψ r t) (point2 s B) * surfaceMode B m s) volume (-B) B :=
      (show Continuous (fun s ↦ partialY (fun r ↦ ψ r t) (point2 s B) * surfaceMode B m s) from
        hcψy.mul (cont_surfaceMode B m)).intervalIntegrable (-B) B
    rw [show (fun s ↦ weaklyNonlinearEq1Rhs V ψ B ε s t * surfaceMode B m s) = fun s ↦
        partialY (fun r ↦ ψ r t) (point2 s B) * surfaceMode B m s +
        ε * ((partialXY (modalPotential (fun n ↦ a n t) S B) (point2 s B) *
            partialX (modalPotential (fun n ↦ b n t) S B) (point2 s B) +
          partialYY (modalPotential (fun n ↦ a n t) S B) (point2 s B) *
            partialY (modalPotential (fun n ↦ b n t) S B) (point2 s B)) *
          surfaceMode B m s) from funext fun s ↦ by
            rw [weaklyNonlinearEq1Rhs_def, ← hψ_fun t, ← hV_fun t]; ring,
      intervalIntegral.integral_add hi1 (hi2.const_mul ε),
      intervalIntegral.integral_const_mul, hI1, integral_advection_modalSum hB hg]
    ring
  have hspec1 : deriv (b m) t = spectralRhsB B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m := by
    have hEq := hLHS1.symm.trans ((intervalIntegral.integral_congr fun s hs ↦ by
      rw [hEq1 t s (uIcc_symm_mem hB hs)]).trans hRHS1)
    have hmul := congrArg (fun z ↦ g * (dispersionFreqSq B g m)⁻¹ * z) hEq
    rw [spectralRhsB_def]; field_simp [hg.ne', hω_ne] at hmul ⊢; linarith
  have hLHS2 : (∫ s in (-B)..B, deriv (fun τ ↦ ψ (point2 s B) τ) t * surfaceMode B m s) =
      deriv (a m) t := by
    rw [show (fun s ↦ deriv (fun τ ↦ ψ (point2 s B) τ) t * surfaceMode B m s) =
        fun s ↦ (∑ n ∈ S, deriv (a n) t * surfaceMode B n s) * surfaceMode B m s from
        funext fun s ↦ hdtψ s ▸ rfl]
    exact integral_modal_coeff_proj hB S hS _ hm fun h ↦
      by rcases hm_mem with h1 | ⟨_, _, _, h2⟩; exacts [absurd h1 h, h2]
  have hRHS2 : (∫ s in (-B)..B, weaklyNonlinearEq2Rhs V ψ B g ε s t * surfaceMode B m s) =
      spectralRhsA B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m := by
    let p1 := fun s ↦ -g * partialY (fun r ↦ V r t) (point2 s B) * surfaceMode B m s
    let p2 := fun s ↦ g * (partialXY (modalPotential (fun n ↦ b n t) S B) (point2 s B) *
        partialX (modalPotential (fun n ↦ b n t) S B) (point2 s B) +
      partialYY (modalPotential (fun n ↦ b n t) S B) (point2 s B) *
        partialY (modalPotential (fun n ↦ b n t) S B) (point2 s B)) * surfaceMode B m s
    let p3 := fun s ↦ ‖gradient (modalPotential (fun n ↦ a n t) S B) (point2 s B)‖ ^ 2 *
      surfaceMode B m s
    have hp1_eq : (∫ s in (-B)..B, p1 s) = -dispersionFreqSq B g m * b m t := by
      rw [show p1 = fun s ↦ (∑ n ∈ S, (-b n t * dispersionFreqSq B g n) *
            surfaceMode B n s) * surfaceMode B m s from funext fun s ↦ by
          simp only [p1, hV_fun t, partialY_modalSum_restSurface hB hg, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hg.ne']]
      rw [integral_modal_coeff_proj hB S hS _ hm fun h ↦ by
        rcases hm_mem with h1 | ⟨h2, _, _, _⟩
        exacts [absurd h1 h, by rw [h2, neg_zero, zero_mul]]]
      ring
    have hp2_int : IntervalIntegrable p2 volume (-B) B := by
      have hp2' : p2 = fun s ↦ g * (partialXY (fun r ↦ V r t) (point2 s B) *
            partialX (fun r ↦ V r t) (point2 s B) +
          partialYY (fun r ↦ V r t) (point2 s B) *
            partialY (fun r ↦ V r t) (point2 s B)) * surfaceMode B m s := by
        ext s; rw [hV_fun t]
      rw [hp2']
      exact ((continuous_const.mul ((hcVxy.mul hcVx).add (hcVyy.mul hcVy))).mul
        (cont_surfaceMode B m)).intervalIntegrable _ _
    have hp3_int : IntervalIntegrable p3 volume (-B) B := by
      rw [show p3 = fun s ↦ (partialX (fun r ↦ ψ r t) (point2 s B) ^ 2 +
          partialY (fun r ↦ ψ r t) (point2 s B) ^ 2) * surfaceMode B m s from
        funext fun s ↦ by dsimp [p3]; rw [← hψ_fun t, norm_sq_gradient]]
      exact (((hcψx.pow 2).add (hcψy.pow 2)).mul (cont_surfaceMode B m)).intervalIntegrable _ _
    have hp2_eq : (∫ s in (-B)..B, p2 s) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * b n₁ t * b n₂ t := by
      rw [show p2 = fun s ↦ g * ((partialXY (modalPotential (fun n ↦ b n t) S B) (point2 s B) *
            partialX (modalPotential (fun n ↦ b n t) S B) (point2 s B) +
          partialYY (modalPotential (fun n ↦ b n t) S B) (point2 s B) *
            partialY (modalPotential (fun n ↦ b n t) S B) (point2 s B)) *
          surfaceMode B m s) from funext fun _ ↦ by dsimp only [p2]; ring,
        intervalIntegral.integral_const_mul, integral_advection_modalSum hB hg]
      field_simp [hg.ne']
    have hp1_int : IntervalIntegrable p1 volume (-B) B :=
      ((continuous_const.mul hcVy).mul (cont_surfaceMode B m)).intervalIntegrable _ _
    rw [show (fun s ↦ weaklyNonlinearEq2Rhs V ψ B g ε s t * surfaceMode B m s) =
        fun s ↦ (p1 s + ε * p2 s) - (ε / 2) * p3 s from funext fun s ↦ by
          rw [weaklyNonlinearEq2Rhs_def]; dsimp only [p1, p2, p3]
          rw [← hV_fun t, ← hψ_fun t]; ring,
      intervalIntegral.integral_sub (hp1_int.add (hp2_int.const_mul ε)) (hp3_int.const_mul (ε / 2)),
      intervalIntegral.integral_add hp1_int (hp2_int.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hp1_eq, hp2_eq, integral_sq_grad_modalSum hB hg S _ m, spectralRhsA_def]
  exact ⟨hspec1, hLHS2.symm.trans ((intervalIntegral.integral_congr fun s hs ↦ by
    rw [hEq2 t s (uIcc_symm_mem hB hs)]).trans hRHS2)⟩

/-- Finite-mode Galerkin spectral ODE projection for any active mode `m ∈ S`. -/
theorem spectral_projection_finite_mem {V ψ : Plane → ℝ → ℝ} {b a : ℕ → ℝ → ℝ} {S : Finset ℕ}
    {B g ε t : ℝ} (hB : 0 < B) (hg : 0 < g) (hS : ∀ n ∈ S, 1 ≤ n)
    (hV : ∀ r τ, V r τ = modalPotential (fun n ↦ b n τ) S B r)
    (hψ : ∀ r τ, ψ r τ = modalPotential (fun n ↦ a n τ) S B r)
    (hb_diff : ∀ n ∈ S, DifferentiableAt ℝ (b n) t)
    (ha_diff : ∀ n ∈ S, DifferentiableAt ℝ (a n) t)
    (hsys : SatisfiesWeaklyNonlinearSystem V ψ B g ε) {m : ℕ} (hm : m ∈ S) :
    deriv (b m) t = spectralRhsB B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m ∧
      deriv (a m) t = spectralRhsA B g ε S (fun n ↦ b n t) (fun n ↦ a n t) m :=
  spectral_projection_finite hB hg hS hV hψ hb_diff ha_diff hsys (hS m hm) (Or.inl hm)

private lemma continuousOn_tsum_Icc {B : ℝ} {f : ℕ → ℝ → ℝ} {uf : ℕ → ℝ}
    (huf : Summable uf) (hf_cont : ∀ n, Continuous (f n))
    (hf_bd : ∀ n, ∀ s ∈ Icc (-B) B, |f n s| ≤ uf n) :
    ContinuousOn (fun s ↦ ∑' n : ℕ, f n s) (Icc (-B) B) :=
  continuousOn_tsum (fun n ↦ (hf_cont n).continuousOn) huf fun n s hs ↦ by
    simpa [Real.norm_eq_abs] using hf_bd n s hs

private lemma intervalIntegrable_tsum_prod_mode {B : ℝ} (hB : 0 < B) {f g : ℕ → ℝ → ℝ}
    {uf ug : ℕ → ℝ} (huf : Summable uf) (hug : Summable ug)
    (hf_c : ∀ n, Continuous (f n)) (hg_c : ∀ n, Continuous (g n))
    (hf_bd : ∀ n, ∀ s ∈ Icc (-B) B, |f n s| ≤ uf n)
    (hg_bd : ∀ n, ∀ s ∈ Icc (-B) B, |g n s| ≤ ug n) (m : ℕ) :
    IntervalIntegrable (fun s ↦ (∑' n₁, f n₁ s) * (∑' n₂, g n₂ s) * surfaceMode B m s)
      volume (-B) B :=
  (((continuousOn_tsum_Icc huf hf_c hf_bd).mul (continuousOn_tsum_Icc hug hg_c hg_bd)).mul
    (cont_surfaceMode B m).continuousOn).intervalIntegrable_of_Icc (by linarith)

private lemma clm_apply_tsum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → F →L[ℝ] ℝ} (hf : Summable f) (v : F) : (∑' n, f n) v = ∑' n, f n v :=
  (hf.hasSum.map (ContinuousLinearMap.apply ℝ ℝ v).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ ℝ v).continuous).tsum_eq.symm

private lemma integral_tsum_surfaceMode_proj {B : ℝ} (hB : 0 < B) {f : ℕ → ℝ → ℝ}
    {uf : ℕ → ℝ} (huf : Summable uf) (hf_cont : ∀ n, Continuous (f n))
    (hf_bd : ∀ n, ∀ s ∈ Icc (-B) B, |f n s| ≤ uf n) {m : ℕ} (hm : 1 ≤ m)
    {c : ℕ → ℝ} (hfeq : ∀ n s, f n s = c n * surfaceMode B n s) :
    (∫ s in (-B)..B, (∑' n : ℕ, f n s) * surfaceMode B m s) = c m := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    (cont_surfaceMode B m).continuousOn
  have hle : -B ≤ B := by linarith
  have hs_sum : HasSum (fun n ↦ ∫ s in (-B)..B, f n s * surfaceMode B m s)
      (∫ s in (-B)..B, (∑' n : ℕ, f n s) * surfaceMode B m s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ uf n * M) (fun n ↦ ((hf_cont n).mul (cont_surfaceMode B m)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun s hs ↦ ?_) (ae_of_all _ fun _ _ ↦ huf.mul_right M)
      intervalIntegrable_const (ae_of_all _ fun s hs ↦ ?_)
    · have hs' := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hs)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_bd n s hs') (by simpa [Real.norm_eq_abs] using hM s hs')
        (abs_nonneg _) (le_trans (abs_nonneg _) (hf_bd n s hs'))
    · have hs' := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hs)
      exact (Summable.of_norm_bounded huf fun n ↦ by
        simpa [Real.norm_eq_abs] using hf_bd n s hs').hasSum.mul_right (surfaceMode B m s)
  have heq_t : (fun n ↦ ∫ s in (-B)..B, f n s * surfaceMode B m s) =
      fun n ↦ if n = m then c m else 0 := by
    ext n
    rw [show (fun s ↦ f n s * surfaceMode B m s) = fun s ↦ c n * (surfaceMode B n s *
      surfaceMode B m s) from funext fun s ↦ by rw [hfeq n s]; ring,
      intervalIntegral.integral_const_mul]
    split_ifs with hnm
    · subst hnm; rw [integral_surfaceMode_mul_self hB hm, mul_one]
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [surfaceMode_def]
      · rw [integral_surfaceMode_mul_eq_zero_of_ne hB (Nat.one_le_iff_ne_zero.mpr hn0) hm hnm,
          mul_zero]
  rw [← hs_sum.tsum_eq, heq_t, tsum_ite_eq]

private lemma integral_tsum_double_surfaceMode_proj_hasSum {B : ℝ} (hB : 0 < B)
    {f g : ℕ → ℝ → ℝ} {uf ug : ℕ → ℝ} (huf : Summable uf) (hug : Summable ug)
    (hf_cont : ∀ n, Continuous (f n)) (hg_cont : ∀ n, Continuous (g n))
    (hf_bd : ∀ n, ∀ s ∈ Icc (-B) B, |f n s| ≤ uf n)
    (hg_bd : ∀ n, ∀ s ∈ Icc (-B) B, |g n s| ≤ ug n) (m : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦ ∫ s in (-B)..B, f p.1 s * g p.2 s * surfaceMode B m s)
      (∫ s in (-B)..B, (∑' n₁ : ℕ, f n₁ s) * (∑' n₂ : ℕ, g n₂ s) * surfaceMode B m s) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    (cont_surfaceMode B m).continuousOn
  have hle : -B ≤ B := by linarith
  have huf_nn : ∀ n, 0 ≤ uf n := fun n ↦ (abs_nonneg (f n 0)).trans (hf_bd n 0 ⟨by linarith, hB.le⟩)
  have hug_nn : ∀ n, 0 ≤ ug n := fun n ↦ (abs_nonneg (g n 0)).trans (hg_bd n 0 ⟨by linarith, hB.le⟩)
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ uf p.1 * ug p.2) :=
    summable_mul_of_summable_norm
      (by simpa only [Real.norm_eq_abs] using huf.congr fun n ↦ (abs_of_nonneg (huf_nn n)).symm)
      (by simpa only [Real.norm_eq_abs] using hug.congr fun n ↦ (abs_of_nonneg (hug_nn n)).symm)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun p _ ↦ uf p.1 * ug p.2 * M)
    (fun p ↦ (((hf_cont p.1).mul (hg_cont p.2)).mul (cont_surfaceMode B m)).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun s hs ↦ ?_) (ae_of_all _ fun _ _ ↦ hprod_sum.mul_right M)
    intervalIntegrable_const (ae_of_all _ fun s hs ↦ ?_)
  · have hs' := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hs)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hf_bd p.1 s hs') (hg_bd p.2 s hs') (abs_nonneg _) (huf_nn p.1))
      (by simpa [Real.norm_eq_abs] using hM s hs') (abs_nonneg _)
      (mul_nonneg (huf_nn p.1) (hug_nn p.2))
  · have hs' := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hs)
    have hsf : Summable (fun n ↦ ‖f n s‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hf_bd n s hs') huf
    have hsg : Summable (fun n ↦ ‖g n s‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hg_bd n s hs') hug
    simpa only [tsum_mul_tsum_of_summable_norm hsf hsg, mul_assoc] using
      (hsf.of_norm.hasSum.mul hsg.of_norm.hasSum
        (summable_mul_of_summable_norm hsf hsg)).mul_right (surfaceMode B m s)

private lemma mem_ball_restSurface {B s : ℝ} (hB : 0 < B) (hs : s ∈ Icc (-B) B) :
    point2 s B ∈ ball (0 : Plane) (2 * B + 1) := by
  rw [mem_ball, dist_zero_right]
  have hsq : ‖point2 s B‖ ^ 2 < (2 * B + 1) ^ 2 := by
    rw [norm_sq_point2]
    have hs2 : s ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hB]; exact abs_le.mpr hs)
    nlinarith
  nlinarith [norm_nonneg (point2 s B)]

private lemma tsum_normalMode_grad {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    {c : ℕ → ℝ} {W : Plane → ℝ} {u0 u1 : ℕ → ℝ}
    (hW : ∀ r, HasSum (fun n ↦ c n * normalMode B n r) (W r))
    (hu0 : Summable u0) (hu1 : Summable u1)
    (hb0 : ∀ n p, p ∈ ball (0 : Plane) (2 * B + 1) → |c n * normalMode B n p| ≤ u0 n)
    (hb1 : ∀ n p, p ∈ ball (0 : Plane) (2 * B + 1) →
      ‖c n • fderiv ℝ (normalMode B n) p‖ ≤ u1 n) :
    (∀ p ∈ ball (0 : Plane) (2 * B + 1),
      partialY W p = ∑' n : ℕ, c n * partialY (normalMode B n) p) ∧
    (∀ s ∈ Icc (-B) B, partialX W (point2 s B) = ∑' n : ℕ, c n * deriv (surfaceMode B n) s) ∧
    (∀ s ∈ Icc (-B) B, partialY W (point2 s B) =
      ∑' n : ℕ, c n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)) ∧
    (∀ n, ∀ s ∈ Icc (-B) B, |c n * deriv (surfaceMode B n) s| ≤ u1 n) ∧
    (∀ n, ∀ s ∈ Icc (-B) B, |c n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)| ≤ u1 n) := by
  let U : Set Plane := ball (0 : Plane) (2 * B + 1)
  have h0U : (0 : Plane) ∈ U := mem_ball_self (by linarith)
  have hW_eq : (fun y ↦ ∑' n : ℕ, (c n • normalMode B n) y) = W :=
    funext fun r ↦ by simp only [Pi.smul_apply, smul_eq_mul]; exact (hW r).tsum_eq
  have hfd1 : ∀ p ∈ U, HasFDerivAt W (∑' n, c n • fderiv ℝ (normalMode B n) p) p := fun p hp ↦ by
    have h := hasFDerivAt_tsum_of_isPreconnected (E := Plane) (F := ℝ) (𝕜 := ℝ)
      hu1 isOpen_ball (convex_ball (0 : Plane) (2 * B + 1)).isPreconnected
      (fun n q _ ↦ (((contDiff_normalMode (k := 1) B n).differentiable
        one_ne_zero q).hasFDerivAt).const_smul (c n))
      hb1 h0U (Summable.of_norm_bounded hu0 fun n ↦ by simpa [Real.norm_eq_abs] using hb0 n 0 h0U)
      hp
    rwa [hW_eq] at h
  have hpY_U : ∀ p ∈ U, partialY W p = ∑' n : ℕ, c n * partialY (normalMode B n) p := fun p hp ↦ by
    rw [partialY_def, (hfd1 p hp).fderiv,
      clm_apply_tsum (Summable.of_norm_bounded hu1 fun n ↦ hb1 n p hp)]
    exact tsum_congr fun n ↦ by simp only [smul_apply, smul_eq_mul, ← partialY_def]
  refine ⟨hpY_U, fun s hs ↦ ?_, fun s hs ↦ ?_, fun n s hs ↦ ?_, fun n s hs ↦ ?_⟩
  · rw [partialX_def, (hfd1 _ (mem_ball_restSurface hB hs)).fderiv,
      clm_apply_tsum (Summable.of_norm_bounded hu1 fun n ↦ hb1 n _ (mem_ball_restSurface hB hs))]
    exact tsum_congr fun n ↦ by
      simp only [smul_apply, smul_eq_mul, ← partialX_def, partialX_normalMode_restSurface]
  · rw [hpY_U _ (mem_ball_restSurface hB hs)]
    exact tsum_congr fun n ↦ by rw [partialY_normalMode_restSurface hB hg]
  · have h := (c n • fderiv ℝ (normalMode B n) (point2 s B)).le_opNorm (EuclideanSpace.single 0 1)
    rw [norm_e0_plane, mul_one, smul_apply, smul_eq_mul, ← partialX_def,
      partialX_normalMode_restSurface, Real.norm_eq_abs] at h
    exact h.trans (hb1 n _ (mem_ball_restSurface hB hs))
  · have h := (c n • fderiv ℝ (normalMode B n) (point2 s B)).le_opNorm (EuclideanSpace.single 1 1)
    rw [norm_e1_plane, mul_one, smul_apply, smul_eq_mul, ← partialY_def,
      partialY_normalMode_restSurface hB hg, Real.norm_eq_abs] at h
    exact h.trans (hb1 n _ (mem_ball_restSurface hB hs))

private lemma tsum_normalMode_secondPartials {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    {c : ℕ → ℝ} {W : Plane → ℝ} {u1 u2 : ℕ → ℝ}
    (hpY_U : ∀ p ∈ ball (0 : Plane) (2 * B + 1),
      partialY W p = ∑' n : ℕ, c n * partialY (normalMode B n) p)
    (hu1 : Summable u1) (hu2 : Summable u2)
    (hb1 : ∀ n p, p ∈ ball (0 : Plane) (2 * B + 1) →
      ‖c n • fderiv ℝ (normalMode B n) p‖ ≤ u1 n)
    (hb2 : ∀ n p, p ∈ ball (0 : Plane) (2 * B + 1) →
      ‖c n • fderiv ℝ (fderiv ℝ (normalMode B n)) p‖ ≤ u2 n) :
    (∀ s ∈ Icc (-B) B, partialXY W (point2 s B) =
      ∑' n : ℕ, c n * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)) ∧
    (∀ s ∈ Icc (-B) B, partialYY W (point2 s B) =
      ∑' n : ℕ, c n * (-deriv (deriv (surfaceMode B n)) s)) ∧
    (∀ n, ∀ s ∈ Icc (-B) B,
      |c n * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)| ≤ u2 n) ∧
    (∀ n, ∀ s ∈ Icc (-B) B, |c n * (-deriv (deriv (surfaceMode B n)) s)| ≤ u2 n) := by
  let U : Set Plane := ball (0 : Plane) (2 * B + 1)
  have h0U : (0 : Plane) ∈ U := mem_ball_self (by linarith)
  let L1 : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)
  have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_iff zero_le_one |>.mpr fun f ↦ by
    calc ‖L1 f‖ ≤ ‖f‖ * ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := f.le_opNorm _
      _ = 1 * ‖f‖ := by rw [norm_e1_plane, mul_one, one_mul]
  have hfd_Y : ∀ n p, fderiv ℝ (partialY (normalMode B n)) p =
      L1.comp (fderiv ℝ (fderiv ℝ (normalMode B n)) p) := fun n p ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (normalMode B n)) p :=
      ((contDiff_normalMode (k := 2) B n).contDiffAt.fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    rw [show partialY (normalMode B n) = L1 ∘ fderiv ℝ (normalMode B n) from
      funext fun q ↦ partialY_def _ q]
    exact (L1.hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  have hderiv_Y_bd : ∀ n p, p ∈ U → ‖c n • fderiv ℝ (partialY (normalMode B n)) p‖ ≤ u2 n :=
    fun n p hp ↦ by
      rw [hfd_Y, ← ContinuousLinearMap.comp_smul]
      calc ‖L1.comp (c n • fderiv ℝ (fderiv ℝ (normalMode B n)) p)‖
          ≤ ‖L1‖ * ‖c n • fderiv ℝ (fderiv ℝ (normalMode B n)) p‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * u2 n := mul_le_mul hL1 (hb2 n p hp) (norm_nonneg _) zero_le_one
        _ = u2 n := one_mul _
  have hfd2 : ∀ s ∈ Icc (-B) B, HasFDerivAt (partialY W)
      (∑' n, c n • fderiv ℝ (partialY (normalMode B n)) (point2 s B)) (point2 s B) :=
    fun s hs ↦ by
      have h := hasFDerivAt_tsum_of_isPreconnected (E := Plane) (F := ℝ) (𝕜 := ℝ)
        hu2 isOpen_ball (convex_ball (0 : Plane) (2 * B + 1)).isPreconnected
        (fun n p _ ↦ (((contDiffAt_partialY (k := 1)
          (contDiff_normalMode (k := 2) B n).contDiffAt).differentiableAt
          one_ne_zero).hasFDerivAt).const_smul (c n))
        hderiv_Y_bd h0U (Summable.of_norm_bounded hu1 fun n ↦ by
          have h1 := (c n • fderiv ℝ (normalMode B n) 0).le_opNorm (EuclideanSpace.single 1 1)
          rw [norm_e1_plane, mul_one] at h1
          simpa [partialY_def, Real.norm_eq_abs, smul_apply, smul_eq_mul] using
            h1.trans (hb1 n 0 h0U)) (mem_ball_restSurface hB hs)
      exact h.congr_of_eventuallyEq (Filter.Eventually.mono
        (isOpen_ball.mem_nhds (mem_ball_restSurface hB hs)) fun p hp ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; exact hpY_U p hp)
  have hbd_dir : ∀ (e : Plane), ‖e‖ = 1 → ∀ n, ∀ s ∈ Icc (-B) B,
      |c n * fderiv ℝ (partialY (normalMode B n)) (point2 s B) e| ≤ u2 n := fun e he n s hs ↦ by
    have h2 := (c n • fderiv ℝ (partialY (normalMode B n)) (point2 s B)).le_opNorm e
    rw [he, mul_one] at h2
    simpa [Real.norm_eq_abs, smul_apply, smul_eq_mul] using
      h2.trans (hderiv_Y_bd n _ (mem_ball_restSurface hB hs))
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun n s hs ↦ ?_, fun n s hs ↦ ?_⟩
  · rw [partialXY_def, partialX_def, (hfd2 s hs).fderiv, clm_apply_tsum
      (Summable.of_norm_bounded hu2 fun n ↦ hderiv_Y_bd n _ (mem_ball_restSurface hB hs))]
    exact tsum_congr fun n ↦ by
      rw [smul_apply, smul_eq_mul, ← partialX_def, ← partialXY_def,
        partialXY_normalMode_restSurface hB hg]
  · rw [partialYY_def, partialY_def, (hfd2 s hs).fderiv, clm_apply_tsum
      (Summable.of_norm_bounded hu2 fun n ↦ hderiv_Y_bd n _ (mem_ball_restSurface hB hs))]
    exact tsum_congr fun n ↦ by
      rw [smul_apply, smul_eq_mul, ← partialY_def, ← partialYY_def,
        partialYY_normalMode_restSurface]
  · have h := hbd_dir (EuclideanSpace.single 0 1) norm_e0_plane n s hs
    rwa [← partialX_def, ← partialXY_def, partialXY_normalMode_restSurface hB hg] at h
  · have h := hbd_dir (EuclideanSpace.single 1 1) norm_e1_plane n s hs
    rwa [← partialY_def, ← partialYY_def, partialYY_normalMode_restSurface] at h

private lemma integral_tsum_advection_proj {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    {c d uc2 ud1 : ℕ → ℝ} (huc2 : Summable uc2) (hud1 : Summable ud1)
    (hc_xy : ∀ n, ∀ s ∈ Icc (-B) B,
      |c n * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)| ≤ uc2 n)
    (hc_yy : ∀ n, ∀ s ∈ Icc (-B) B, |c n * (-deriv (deriv (surfaceMode B n)) s)| ≤ uc2 n)
    (hd_x : ∀ n, ∀ s ∈ Icc (-B) B, |d n * deriv (surfaceMode B n) s| ≤ ud1 n)
    (hd_y : ∀ n, ∀ s ∈ Icc (-B) B,
      |d n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)| ≤ ud1 n) (m : ℕ) :
    (∫ s in (-B)..B,
      ((∑' n₁ : ℕ, c n₁ * (g⁻¹ * dispersionFreqSq B g n₁ * deriv (surfaceMode B n₁) s)) *
          (∑' n₂ : ℕ, d n₂ * deriv (surfaceMode B n₂) s) +
        (∑' n₁ : ℕ, c n₁ * (-deriv (deriv (surfaceMode B n₁)) s)) *
          (∑' n₂ : ℕ, d n₂ * (g⁻¹ * dispersionFreqSq B g n₂ * surfaceMode B n₂ s))) *
        surfaceMode B m s) =
      g⁻¹ * ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionA B g n₁ n₂ m * c n₁ * d n₂ := by
  let f1 := fun n s ↦ c n * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)
  let g1 := fun n s ↦ d n * deriv (surfaceMode B n) s
  let f2 := fun n s ↦ c n * (-deriv (deriv (surfaceMode B n)) s)
  let g2 := fun n s ↦ d n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
  have hf1_c : ∀ n, Continuous (f1 n) :=
    fun n ↦ continuous_const.mul (continuous_const.mul (cont_deriv_surfaceMode B n))
  have hg1_c : ∀ n, Continuous (g1 n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
  have hf2_c : ∀ n, Continuous (f2 n) :=
    fun n ↦ continuous_const.mul (cont_secondDeriv_surfaceMode B n).neg
  have hg2_c : ∀ n, Continuous (g2 n) :=
    fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
  have hs1 := integral_tsum_double_surfaceMode_proj_hasSum hB huc2 hud1 hf1_c hg1_c hc_xy hd_x m
  have hs2 := integral_tsum_double_surfaceMode_proj_hasSum hB huc2 hud1 hf2_c hg2_c hc_yy hd_y m
  rw [show (fun s ↦ ((∑' n₁, f1 n₁ s) * (∑' n₂, g1 n₂ s) +
      (∑' n₁, f2 n₁ s) * (∑' n₂, g2 n₂ s)) * surfaceMode B m s) = fun s ↦
      (∑' n₁, f1 n₁ s) * (∑' n₂, g1 n₂ s) * surfaceMode B m s +
      (∑' n₁, f2 n₁ s) * (∑' n₂, g2 n₂ s) * surfaceMode B m s from funext fun _ ↦ by ring,
    intervalIntegral.integral_add
      (intervalIntegrable_tsum_prod_mode hB huc2 hud1 hf1_c hg1_c hc_xy hd_x m)
      (intervalIntegrable_tsum_prod_mode hB huc2 hud1 hf2_c hg2_c hc_yy hd_y m),
    ← hs1.tsum_eq, ← hs2.tsum_eq, ← Summable.tsum_add hs1.summable hs2.summable]
  have hterm : (fun p : ℕ × ℕ ↦ (∫ s in (-B)..B, f1 p.1 s * g1 p.2 s * surfaceMode B m s) +
      (∫ s in (-B)..B, f2 p.1 s * g2 p.2 s * surfaceMode B m s)) =
      fun p : ℕ × ℕ ↦ g⁻¹ * (interactionA B g p.1 p.2 m * c p.1 * d p.2) := by
    ext ⟨n₁, n₂⟩
    have hA1 : (∫ s in (-B)..B, f1 n₁ s * g1 n₂ s * surfaceMode B m s) =
        g⁻¹ * (dispersionFreqSq B g n₁ * tripleIntegralDeriv B n₁ n₂ m) * c n₁ * d n₂ := by
      rw [show (fun s ↦ f1 n₁ s * g1 n₂ s * surfaceMode B m s) = fun s ↦
          (g⁻¹ * dispersionFreqSq B g n₁ * c n₁ * d n₂) *
            (deriv (surfaceMode B n₁) s * deriv (surfaceMode B n₂) s * surfaceMode B m s) from
          funext fun _ ↦ by dsimp [f1, g1]; ring,
        intervalIntegral.integral_const_mul, ← tripleIntegralDeriv_def]; ring
    have hA2 : (∫ s in (-B)..B, f2 n₁ s * g2 n₂ s * surfaceMode B m s) =
        g⁻¹ * (-(dispersionFreqSq B g n₂ * tripleIntegralSecondDeriv B n₁ n₂ m)) * c n₁ * d n₂ := by
      rw [show (fun s ↦ f2 n₁ s * g2 n₂ s * surfaceMode B m s) = fun s ↦
          (-(g⁻¹ * dispersionFreqSq B g n₂ * c n₁ * d n₂)) *
            (deriv (deriv (surfaceMode B n₁)) s * surfaceMode B n₂ s * surfaceMode B m s) from
          funext fun _ ↦ by dsimp [f2, g2]; ring,
        intervalIntegral.integral_const_mul, ← tripleIntegralSecondDeriv_def]; ring
    rw [hA1, hA2, interactionA_def]; ring
  have hsum_A : Summable fun p : ℕ × ℕ ↦ interactionA B g p.1 p.2 m * c p.1 * d p.2 :=
    ((hs1.summable.add hs2.summable).mul_left g).congr fun ⟨n₁, n₂⟩ ↦ by
      have h := congrArg (g * ·) (congrFun hterm (n₁, n₂))
      dsimp only at h; rw [← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul] at h; exact h
  rw [hterm, tsum_mul_left]; exact congrArg (g⁻¹ * ·) hsum_A.tsum_prod

private lemma integral_tsum_grad_sq_proj {B g : ℝ} (hB : 0 < B) {a ua1 : ℕ → ℝ}
    (hua1 : Summable ua1)
    (ha_x : ∀ n, ∀ s ∈ Icc (-B) B, |a n * deriv (surfaceMode B n) s| ≤ ua1 n)
    (ha_y : ∀ n, ∀ s ∈ Icc (-B) B,
      |a n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)| ≤ ua1 n) (m : ℕ) :
    (∫ s in (-B)..B,
      ((∑' n₁ : ℕ, a n₁ * deriv (surfaceMode B n₁) s) ^ 2 +
        (∑' n₁ : ℕ, a n₁ * (g⁻¹ * dispersionFreqSq B g n₁ * surfaceMode B n₁ s)) ^ 2) *
        surfaceMode B m s) =
      ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionB B g n₁ n₂ m * a n₁ * a n₂ := by
  let fx := fun n s ↦ a n * deriv (surfaceMode B n) s
  let fy := fun n s ↦ a n * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
  have hfx_c : ∀ n, Continuous (fx n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
  have hfy_c : ∀ n, Continuous (fy n) :=
    fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
  have hs1 := integral_tsum_double_surfaceMode_proj_hasSum hB hua1 hua1 hfx_c hfx_c ha_x ha_x m
  have hs2 := integral_tsum_double_surfaceMode_proj_hasSum hB hua1 hua1 hfy_c hfy_c ha_y ha_y m
  rw [show (fun s ↦ ((∑' n₁, fx n₁ s) ^ 2 + (∑' n₁, fy n₁ s) ^ 2) * surfaceMode B m s) =
      fun s ↦ (∑' n₁, fx n₁ s) * (∑' n₂, fx n₂ s) * surfaceMode B m s +
        (∑' n₁, fy n₁ s) * (∑' n₂, fy n₂ s) * surfaceMode B m s from
      funext fun _ ↦ by dsimp [fx, fy]; ring,
    intervalIntegral.integral_add
      (intervalIntegrable_tsum_prod_mode hB hua1 hua1 hfx_c hfx_c ha_x ha_x m)
      (intervalIntegrable_tsum_prod_mode hB hua1 hua1 hfy_c hfy_c ha_y ha_y m),
    ← hs1.tsum_eq, ← hs2.tsum_eq, ← Summable.tsum_add hs1.summable hs2.summable]
  have hterm : (fun p : ℕ × ℕ ↦ (∫ s in (-B)..B, fx p.1 s * fx p.2 s * surfaceMode B m s) +
      (∫ s in (-B)..B, fy p.1 s * fy p.2 s * surfaceMode B m s)) =
      fun p : ℕ × ℕ ↦ interactionB B g p.1 p.2 m * a p.1 * a p.2 := by
    ext ⟨n₁, n₂⟩
    have hB1 : (∫ s in (-B)..B, fx n₁ s * fx n₂ s * surfaceMode B m s) =
        tripleIntegralDeriv B n₁ n₂ m * a n₁ * a n₂ := by
      rw [show (fun s ↦ fx n₁ s * fx n₂ s * surfaceMode B m s) = fun s ↦
          (a n₁ * a n₂) * (deriv (surfaceMode B n₁) s * deriv (surfaceMode B n₂) s *
            surfaceMode B m s) from funext fun _ ↦ by dsimp [fx]; ring,
        intervalIntegral.integral_const_mul, ← tripleIntegralDeriv_def]; ring
    have hB2 : (∫ s in (-B)..B, fy n₁ s * fy n₂ s * surfaceMode B m s) =
        (g⁻¹ ^ 2 * dispersionFreqSq B g n₁ * dispersionFreqSq B g n₂ *
          tripleIntegral0 B n₁ n₂ m) * a n₁ * a n₂ := by
      rw [show (fun s ↦ fy n₁ s * fy n₂ s * surfaceMode B m s) = fun s ↦
          (a n₁ * a n₂ * (g⁻¹ ^ 2 * dispersionFreqSq B g n₁ * dispersionFreqSq B g n₂)) *
            (surfaceMode B n₁ s * surfaceMode B n₂ s * surfaceMode B m s) from
          funext fun _ ↦ by dsimp [fy]; ring,
        intervalIntegral.integral_const_mul, ← tripleIntegral0_def]; ring
    rw [hB1, hB2, interactionB_def]; ring
  rw [hterm]; exact (hterm ▸ (hs1.summable.add hs2.summable)).tsum_prod

/-- Infinite-series Galerkin spectral projection: under uniform dominated summable derivative
bounds on a ball containing the rest surface `[-B, B] × {B}` and an open time interval around `t`,
any infinite modal expansion solving `SatisfiesWeaklyNonlinearSystem` satisfies the infinite
spectral ODEs. -/
theorem spectral_projection_tsum {V ψ : Plane → ℝ → ℝ} {b a b' a' : ℕ → ℝ → ℝ}
    {uV0 uV1 uV2 uΨ0 uΨ1 uΨ2 ub' ua' : ℕ → ℝ} {B g ε t δ : ℝ} (hB : 0 < B) (hg : 0 < g)
    (hδ : 0 < δ)
    (hV : ∀ r τ, HasSum (fun n ↦ b n τ * normalMode B n r) (V r τ))
    (hψ : ∀ r τ, HasSum (fun n ↦ a n τ * normalMode B n r) (ψ r τ))
    (hbdV0 : Summable uV0) (hbdV1 : Summable uV1) (hbdV2 : Summable uV2)
    (hbdΨ0 : Summable uΨ0) (hbdΨ1 : Summable uΨ1) (hbdΨ2 : Summable uΨ2)
    (hVb0 : ∀ τ ∈ Ioo (t - δ) (t + δ), ∀ n p, p ∈ ball 0 (2 * B + 1) →
      |b n τ * normalMode B n p| ≤ uV0 n)
    (hVb1 : ∀ τ ∈ Ioo (t - δ) (t + δ), ∀ n p, p ∈ ball 0 (2 * B + 1) →
      ‖b n τ • fderiv ℝ (normalMode B n) p‖ ≤ uV1 n)
    (hVb2 : ∀ n p, p ∈ ball 0 (2 * B + 1) →
      ‖b n t • fderiv ℝ (fderiv ℝ (normalMode B n)) p‖ ≤ uV2 n)
    (hΨb0 : ∀ n p, p ∈ ball 0 (2 * B + 1) → |a n t * normalMode B n p| ≤ uΨ0 n)
    (hΨb1 : ∀ n p, p ∈ ball 0 (2 * B + 1) →
      ‖a n t • fderiv ℝ (normalMode B n) p‖ ≤ uΨ1 n)
    (hΨb2 : ∀ n p, p ∈ ball 0 (2 * B + 1) →
      ‖a n t • fderiv ℝ (fderiv ℝ (normalMode B n)) p‖ ≤ uΨ2 n)
    (hderiv_b : ∀ n, ∀ τ ∈ Ioo (t - δ) (t + δ), HasDerivAt (b n) (b' n τ) τ)
    (hderiv_a : ∀ n, ∀ τ ∈ Ioo (t - δ) (t + δ), HasDerivAt (a n) (a' n τ) τ)
    (hb'd : Summable ub') (ha'd : Summable ua')
    (hb'_bound : ∀ n, ∀ s ∈ Icc (-B) B, ∀ τ ∈ Ioo (t - δ) (t + δ),
      |b' n τ * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)| ≤ ub' n)
    (ha'_bound : ∀ n, ∀ s ∈ Icc (-B) B, ∀ τ ∈ Ioo (t - δ) (t + δ),
      |a' n τ * surfaceMode B n s| ≤ ua' n)
    (hsys : SatisfiesWeaklyNonlinearSystem V ψ B g ε) {m : ℕ} (hm : 1 ≤ m) :
    b' m t = a m t + ε * (dispersionFreqSq B g m)⁻¹ *
      ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionA B g n₁ n₂ m * a n₁ t * b n₂ t ∧
    a' m t = -dispersionFreqSq B g m * b m t +
      ε * (∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionA B g n₁ n₂ m * b n₁ t * b n₂ t) -
      (ε / 2 : ℝ) * ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionB B g n₁ n₂ m * a n₁ t * a n₂ t := by
  have ht_Ioo : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hVg := fun τ hτ ↦ tsum_normalMode_grad hB hg (fun r ↦ hV r τ) hbdV0 hbdV1
    (hVb0 τ hτ) (hVb1 τ hτ)
  obtain ⟨hVpY_U, hVX, hVY, hbdVx, hbdVy⟩ := hVg t ht_Ioo
  obtain ⟨hVxy, hVyy, hbdVxy, hbdVyy⟩ := tsum_normalMode_secondPartials hB hg hVpY_U hbdV1 hbdV2
    (hVb1 t ht_Ioo) hVb2
  obtain ⟨hψpY_U, hψX, hψY, hbdψx, hbdψy⟩ := tsum_normalMode_grad hB hg (fun r ↦ hψ r t)
    hbdΨ0 hbdΨ1 hΨb0 hΨb1
  obtain ⟨hψxy, hψyy, hbdψxy, hbdψyy⟩ := tsum_normalMode_secondPartials hB hg hψpY_U hbdΨ1 hbdΨ2
    hΨb1 hΨb2
  have hdtV : ∀ s ∈ Icc (-B) B, deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t =
      ∑' n : ℕ, b' n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) := fun s hs ↦ by
    have hev : (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) =ᶠ[𝓝 t]
        fun τ ↦ ∑' n : ℕ, b n τ * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) :=
      Filter.Eventually.mono (Ioo_mem_nhds (by linarith) (by linarith))
        fun τ hτ ↦ (hVg τ hτ).2.2.1 s hs
    have hd := hasDerivAt_tsum_of_isPreconnected hb'd isOpen_Ioo isPreconnected_Ioo
      (fun n τ hτ ↦
        (hderiv_b n τ hτ).mul_const (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s))
      (fun n τ hτ ↦ by simpa [Real.norm_eq_abs] using hb'_bound n s hs τ hτ) ht_Ioo
      (Summable.of_norm_bounded hbdV1 fun n ↦ by simpa [Real.norm_eq_abs] using hbdVy n s hs)
      ht_Ioo
    rw [hev.deriv_eq, hd.deriv]
  have hdtψ : ∀ s ∈ Icc (-B) B, deriv (fun τ ↦ ψ (point2 s B) τ) t =
      ∑' n : ℕ, a' n t * surfaceMode B n s := fun s hs ↦ by
    have heq : (fun τ ↦ ψ (point2 s B) τ) = fun τ ↦ ∑' n : ℕ, a n τ * surfaceMode B n s :=
      funext fun τ ↦ by simp only [(hψ (point2 s B) τ).tsum_eq, surfaceMode_def]
    have hd := hasDerivAt_tsum_of_isPreconnected ha'd isOpen_Ioo isPreconnected_Ioo
      (fun n τ hτ ↦ (hderiv_a n τ hτ).mul_const _)
      (fun n τ hτ ↦ by simpa [Real.norm_eq_abs] using ha'_bound n s hs τ hτ) ht_Ioo
      (Summable.of_norm_bounded hbdΨ0 fun n ↦ by
        simpa [surfaceMode_def, Real.norm_eq_abs] using
          hΨb0 n (point2 s B) (mem_ball_restSurface hB hs)) ht_Ioo
    rw [heq, hd.deriv]
  obtain ⟨_, _, hEq1, hEq2⟩ := (satisfiesWeaklyNonlinearSystem_def V ψ B g ε).mp hsys
  have hω_ne : dispersionFreqSq B g m ≠ 0 := (dispersionFreqSq_pos hB hg hm).ne'
  have hLHS1 : (∫ s in (-B)..B,
      deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t * surfaceMode B m s) =
      b' m t * (g⁻¹ * dispersionFreqSq B g m) := by
    rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hdtV s (uIcc_symm_mem hB hs)]]
    exact integral_tsum_surfaceMode_proj hB hb'd
      (fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n)))
      (fun n s hs ↦ hb'_bound n s hs t ht_Ioo) hm
      (c := fun n ↦ b' n t * (g⁻¹ * dispersionFreqSq B g n)) fun n s ↦ by
        simp only [Pi.mul_apply]; ring
  have hRHS1 : (∫ s in (-B)..B, weaklyNonlinearEq1Rhs V ψ B ε s t * surfaceMode B m s) =
      a m t * (g⁻¹ * dispersionFreqSq B g m) +
        g⁻¹ * ε * ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionA B g n₁ n₂ m * a n₁ t * b n₂ t := by
    let f1 : ℕ → ℝ → ℝ := fun n s ↦ a n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
    let a1 := fun n s ↦ a n t * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)
    let a2 := fun n s ↦ b n t * deriv (surfaceMode B n) s
    let a3 := fun n s ↦ a n t * (-deriv (deriv (surfaceMode B n)) s)
    let a4 := fun n s ↦ b n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
    have hf1_c : ∀ n, Continuous (f1 n) :=
      fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
    have ha1_c : ∀ n, Continuous (a1 n) :=
      fun n ↦ continuous_const.mul (continuous_const.mul (cont_deriv_surfaceMode B n))
    have ha2_c : ∀ n, Continuous (a2 n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
    have ha3_c : ∀ n, Continuous (a3 n) :=
      fun n ↦ continuous_const.mul (cont_secondDeriv_surfaceMode B n).neg
    have ha4_c : ∀ n, Continuous (a4 n) :=
      fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
    have hi1 : IntervalIntegrable (fun s ↦ (∑' n, f1 n s) * surfaceMode B m s) volume (-B) B :=
      ((continuousOn_tsum_Icc hbdΨ1 hf1_c hbdψy).mul
        (cont_surfaceMode B m).continuousOn).intervalIntegrable_of_Icc (by linarith)
    have hi2 := (intervalIntegrable_tsum_prod_mode hB hbdΨ2 hbdV1 ha1_c ha2_c hbdψxy hbdVx m).add
      (intervalIntegrable_tsum_prod_mode hB hbdΨ2 hbdV1 ha3_c ha4_c hbdψyy hbdVy m)
    have hcongr : (∫ s in (-B)..B, weaklyNonlinearEq1Rhs V ψ B ε s t * surfaceMode B m s) =
        ∫ s in (-B)..B, (∑' n, f1 n s) * surfaceMode B m s +
          ε * ((∑' n₁, a1 n₁ s) * (∑' n₂, a2 n₂ s) * surfaceMode B m s +
            (∑' n₁, a3 n₁ s) * (∑' n₂, a4 n₂ s) * surfaceMode B m s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_symm_mem hB hs
      rw [weaklyNonlinearEq1Rhs_def, hψY s hs', hψxy s hs', hVX s hs', hψyy s hs', hVY s hs']
      dsimp only [f1, a1, a2, a3, a4]; ring
    rw [hcongr, intervalIntegral.integral_add hi1 (hi2.const_mul ε),
      intervalIntegral.integral_const_mul,
      integral_tsum_surfaceMode_proj hB hbdΨ1 hf1_c hbdψy hm
        (c := fun n ↦ a n t * (g⁻¹ * dispersionFreqSq B g n)) (fun n s ↦ by dsimp [f1]; ring),
      show (fun s ↦ (∑' n₁, a1 n₁ s) * (∑' n₂, a2 n₂ s) * surfaceMode B m s +
          (∑' n₁, a3 n₁ s) * (∑' n₂, a4 n₂ s) * surfaceMode B m s) = fun s ↦
          ((∑' n₁, a1 n₁ s) * (∑' n₂, a2 n₂ s) +
            (∑' n₁, a3 n₁ s) * (∑' n₂, a4 n₂ s)) * surfaceMode B m s from funext fun _ ↦ by ring,
      integral_tsum_advection_proj hB hg hbdΨ2 hbdV1 hbdψxy hbdψyy hbdVx hbdVy m]
    ring
  have hspec1 : b' m t = a m t + ε * (dispersionFreqSq B g m)⁻¹ *
      ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionA B g n₁ n₂ m * a n₁ t * b n₂ t := by
    have hEq := hLHS1.symm.trans ((intervalIntegral.integral_congr fun s hs ↦ by
      rw [hEq1 t s (uIcc_symm_mem hB hs)]).trans hRHS1)
    have hmul := congrArg (fun z ↦ g * (dispersionFreqSq B g m)⁻¹ * z) hEq
    field_simp [hg.ne', hω_ne] at hmul ⊢; linarith
  have hLHS2 : (∫ s in (-B)..B, deriv (fun τ ↦ ψ (point2 s B) τ) t * surfaceMode B m s) =
      a' m t := by
    rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hdtψ s (uIcc_symm_mem hB hs)]]
    exact integral_tsum_surfaceMode_proj hB ha'd
      (fun n ↦ continuous_const.mul (cont_surfaceMode B n))
      (fun n s hs ↦ ha'_bound n s hs t ht_Ioo) hm fun _ _ ↦ rfl
  have hRHS2 : (∫ s in (-B)..B, weaklyNonlinearEq2Rhs V ψ B g ε s t * surfaceMode B m s) =
      -dispersionFreqSq B g m * b m t +
        ε * (∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionA B g n₁ n₂ m * b n₁ t * b n₂ t) -
        (ε / 2 : ℝ) * ∑' n₁ : ℕ, ∑' n₂ : ℕ, interactionB B g n₁ n₂ m * a n₁ t * a n₂ t := by
    let p1 := fun n s ↦ (-g * b n t) * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
    let v1 := fun n s ↦ b n t * (g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B n) s)
    let v2 := fun n s ↦ b n t * deriv (surfaceMode B n) s
    let v3 := fun n s ↦ b n t * (-deriv (deriv (surfaceMode B n)) s)
    let v4 := fun n s ↦ b n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
    let q1 := fun n s ↦ a n t * deriv (surfaceMode B n) s
    let q2 := fun n s ↦ a n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)
    have hv1_c : ∀ n, Continuous (v1 n) :=
      fun n ↦ continuous_const.mul (continuous_const.mul (cont_deriv_surfaceMode B n))
    have hv2_c : ∀ n, Continuous (v2 n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
    have hv3_c : ∀ n, Continuous (v3 n) :=
      fun n ↦ continuous_const.mul (cont_secondDeriv_surfaceMode B n).neg
    have hv4_c : ∀ n, Continuous (v4 n) :=
      fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
    have hq1_c : ∀ n, Continuous (q1 n) := fun n ↦ continuous_const.mul (cont_deriv_surfaceMode B n)
    have hq2_c : ∀ n, Continuous (q2 n) :=
      fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))
    have hp1_bd : ∀ n, ∀ s ∈ Icc (-B) B, |p1 n s| ≤ |g| * uV1 n := fun n s hs ↦ by
      dsimp [p1]; rw [show -g * b n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s) =
        (-g) * (b n t * (g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s)) by ring,
        abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hbdVy n s hs) (abs_nonneg _)
    have hp1_eq : (∫ s in (-B)..B, (∑' n, p1 n s) * surfaceMode B m s) =
        -dispersionFreqSq B g m * b m t :=
      (integral_tsum_surfaceMode_proj hB (hbdV1.mul_left |g|)
        (fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n)))
        hp1_bd hm (c := fun n ↦ -b n t * dispersionFreqSq B g n)
        fun n s ↦ by dsimp [p1]; field_simp [hg.ne']).trans (by ring)
    have hi1 : IntervalIntegrable (fun s ↦ (∑' n, p1 n s) * surfaceMode B m s) volume (-B) B :=
      ((continuousOn_tsum_Icc (hbdV1.mul_left |g|)
        (fun n ↦ continuous_const.mul (continuous_const.mul (cont_surfaceMode B n))) hp1_bd).mul
        (cont_surfaceMode B m).continuousOn).intervalIntegrable_of_Icc (by linarith)
    have hi2 := (intervalIntegrable_tsum_prod_mode hB hbdV2 hbdV1 hv1_c hv2_c hbdVxy hbdVx m).add
      (intervalIntegrable_tsum_prod_mode hB hbdV2 hbdV1 hv3_c hv4_c hbdVyy hbdVy m)
    have hi3 := (intervalIntegrable_tsum_prod_mode hB hbdΨ1 hbdΨ1 hq1_c hq1_c hbdψx hbdψx m).add
      (intervalIntegrable_tsum_prod_mode hB hbdΨ1 hbdΨ1 hq2_c hq2_c hbdψy hbdψy m)
    have hcongr : (∫ s in (-B)..B, weaklyNonlinearEq2Rhs V ψ B g ε s t * surfaceMode B m s) =
        ∫ s in (-B)..B, (∑' n, p1 n s) * surfaceMode B m s + (ε * g) *
          ((∑' n₁, v1 n₁ s) * (∑' n₂, v2 n₂ s) * surfaceMode B m s +
            (∑' n₁, v3 n₁ s) * (∑' n₂, v4 n₂ s) * surfaceMode B m s) - (ε / 2) *
          ((∑' n₁, q1 n₁ s) * (∑' n₂, q1 n₂ s) * surfaceMode B m s +
            (∑' n₁, q2 n₁ s) * (∑' n₂, q2 n₂ s) * surfaceMode B m s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_symm_mem hB hs
      rw [weaklyNonlinearEq2Rhs_def, norm_sq_gradient, hVY s hs', hVxy s hs', hVX s hs',
        hVyy s hs', hψX s hs', hψY s hs',
        show (-g * ∑' n, v4 n s) = ∑' n, p1 n s by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp [p1, v4]; ring]
      dsimp only [v1, v2, v3, v4, q1, q2]; ring
    rw [hcongr, intervalIntegral.integral_sub (hi1.add (hi2.const_mul (ε * g)))
        (hi3.const_mul (ε / 2)),
      intervalIntegral.integral_add hi1 (hi2.const_mul (ε * g)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hp1_eq,
      show (fun s ↦ (∑' n₁, v1 n₁ s) * (∑' n₂, v2 n₂ s) * surfaceMode B m s +
          (∑' n₁, v3 n₁ s) * (∑' n₂, v4 n₂ s) * surfaceMode B m s) = fun s ↦
          ((∑' n₁, v1 n₁ s) * (∑' n₂, v2 n₂ s) +
            (∑' n₁, v3 n₁ s) * (∑' n₂, v4 n₂ s)) * surfaceMode B m s from
          funext fun _ ↦ by ring,
      integral_tsum_advection_proj hB hg hbdV2 hbdV1 hbdVxy hbdVyy hbdVx hbdVy m,
      show (fun s ↦ (∑' n₁, q1 n₁ s) * (∑' n₂, q1 n₂ s) * surfaceMode B m s +
          (∑' n₁, q2 n₁ s) * (∑' n₂, q2 n₂ s) * surfaceMode B m s) = fun s ↦
          ((∑' n₁, q1 n₁ s) ^ 2 + (∑' n₁, q2 n₁ s) ^ 2) * surfaceMode B m s from
          funext fun _ ↦ by ring,
      integral_tsum_grad_sq_proj hB hbdΨ1 hbdψx hbdψy m]
    field_simp [hg.ne']
  exact ⟨hspec1, hLHS2.symm.trans ((intervalIntegral.integral_congr fun s hs ↦ by
    rw [hEq2 t s (uIcc_symm_mem hB hs)]).trans hRHS2)⟩

end Papers.arxiv_2205_01585
