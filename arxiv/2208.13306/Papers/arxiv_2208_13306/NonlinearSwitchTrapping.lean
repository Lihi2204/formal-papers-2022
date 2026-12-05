module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseGluing
public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Papers.arxiv_2208_13306.BimatrixPhasePortrait
public import Papers.arxiv_2208_13306.OneDimModel
public import Papers.arxiv_2208_13306.SwitchedSaddleLoop

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Switched Trapping, Asymmetric 1D Instantiation, and Concrete Witnesses

Exact nonlinear switched trapping on `(0, 1)²`, `C¹` regularity of `x(t)` versus corner
non-differentiability of `y(t)`, the `(0.51, 0.8)` benchmark trajectory, Section 3.2 asymmetric
1D trapping, and concrete `Matrix (Fin 2) (Fin 2) ℝ` witnesses, proved under standard Lean axioms.

## Main declarations

* `nonlinA`, `nonlinA_def`, `nonlinB₁`, `nonlinB₁_def`, `nonlinB₂`, `nonlinB₂_def`,
  `nonlin_params`, `bimatrixFlow`, `bimatrixFlow_zero`, `continuous_bimatrixFlow`,
  `bimatrixFlow_add`, `bimatrixFlow_mem_Ioo`, `hasDerivAt_bimatrixFlow`,
  `eq_bimatrixFlow_of_mem_Ioo`, `nonlinear_switch_x_contDiff_y_corner`, `nonlinBenchmarkTraj`,
  `nonlinBenchmarkTraj_def`, `nonlinBenchmarkTraj_spec`,
  `exists_periodic_trapped_nonlinear_switch`, `exists_asym_periodic_trapped`,
  `exists_asym_periodic_trapped_from_right`, `exists_asym_periodic_trapped_concrete`,
  `joint_nonvacuity_matrix_witnesses`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306v2`), Sections 3.2
  (`main.tex:410-468`) and 6
  (`main.tex:738-766`, Fig. 7 `\label{nonlinear}`).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

/-! ### 1. Section 6 Nonlinear Benchmark Matrices and Parameters -/

/-- Shared player-1 payoff matrix `A = diag(1, 1)` of the Section 6 nonlinear benchmark. -/
def nonlinA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
theorem nonlinA_def : nonlinA = !![(1 : ℝ), 0; 0, 1] := by rfl

/-- Environment-1 player-2 payoff matrix `B₁ = diag(1, 3)` of the Section 6 benchmark. -/
def nonlinB₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
theorem nonlinB₁_def : nonlinB₁ = !![(1 : ℝ), 0; 0, 3] := by rfl

/-- Environment-2 player-2 payoff matrix `B₂ = diag(3, 1)` of the Section 6 benchmark. -/
def nonlinB₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]
theorem nonlinB₂_def : nonlinB₂ = !![(3 : ℝ), 0; 0, 1] := by rfl

/-- Exact payoff parameters, replicator vector fields, saddle Jacobian entries, and left-right
configuration for `(nonlinA, nonlinB₁)` and `(nonlinA, nonlinB₂)`. -/
theorem nonlin_params (z : ℝ × ℝ) :
    payoffDiffA nonlinA = 2 ∧ payoffThreshA nonlinA = 1 ∧ coexistY nonlinA = 1 / 2 ∧
    payoffDiffB nonlinB₁ = 4 ∧ payoffThreshB nonlinB₁ = 3 ∧ coexistX nonlinB₁ = 3 / 4 ∧
    payoffDiffB nonlinB₂ = 4 ∧ payoffThreshB nonlinB₂ = 1 ∧ coexistX nonlinB₂ = 1 / 4 ∧
    bimatrixReplicatorVec nonlinA nonlinB₁ z =
      (z.1 * (1 - z.1) * (2 * z.2 - 1), z.2 * (1 - z.2) * (4 * z.1 - 3)) ∧
    bimatrixReplicatorVec nonlinA nonlinB₂ z =
      (z.1 * (1 - z.1) * (2 * z.2 - 1), z.2 * (1 - z.2) * (4 * z.1 - 1)) ∧
    saddleAlpha nonlinA nonlinB₁ = 3 / 8 ∧ saddleBeta nonlinA nonlinB₁ = 1 ∧
    saddleAlpha nonlinA nonlinB₂ = 3 / 8 ∧ saddleBeta nonlinA nonlinB₂ = 1 ∧
    IsLeftRightConfig (3 / 4, 1 / 2) (eigSlope (3 / 8) 1)
      (1 / 4, 1 / 2) (eigSlope (3 / 8) 1) := by
  simp only [payoffDiffA_def, payoffThreshA_def, payoffDiffB_def, payoffThreshB_def, coexistX_def,
    coexistY_def, bimatrixReplicatorVec_def, saddleAlpha_apply, saddleBeta_apply,
    isLeftRightConfig_iff, eigSlope_apply, nonlinA_def, nonlinB₁_def, nonlinB₂_def]
  norm_num [sub_self, abs_zero, min_self]

private lemma nonlin_vec₁ (z : ℝ × ℝ) : bimatrixReplicatorVec nonlinA nonlinB₁ z =
    (z.1 * (1 - z.1) * (2 * z.2 - 1), z.2 * (1 - z.2) * (4 * z.1 - 3)) :=
  (nonlin_params z).2.2.2.2.2.2.2.2.2.1
private lemma nonlin_vec₂ (z : ℝ × ℝ) : bimatrixReplicatorVec nonlinA nonlinB₂ z =
    (z.1 * (1 - z.1) * (2 * z.2 - 1), z.2 * (1 - z.2) * (4 * z.1 - 1)) :=
  (nonlin_params z).2.2.2.2.2.2.2.2.2.2.1
private lemma nonlin_y_deriv_ne {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    (bimatrixReplicatorVec nonlinA nonlinB₁ z).2 ≠
    (bimatrixReplicatorVec nonlinA nonlinB₂ z).2 := by
  rw [nonlin_vec₁, nonlin_vec₂]; intro heq
  linarith [sub_eq_zero.mpr heq, mul_pos hz.1 (sub_pos.mpr hz.2)]
private lemma hasDerivAt_shift {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (h : ∀ s, HasDerivAt γ (bimatrixReplicatorVec A B (γ s)) s) (c t : ℝ) :
    HasDerivAt (fun s ↦ γ (s - c)) (bimatrixReplicatorVec A B (γ (t - c))) t := by
  simpa [Function.comp_def] using (h (t - c)).scomp t ((hasDerivAt_id t).sub_const c)
private lemma hd_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).1) v.1 t := h.fst
private lemma hd_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).2) v.2 t := h.snd

/-! ### 2. Global Clamped Bimatrix Flow and `(0, 1)²` Invariance -/

private def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)
private lemma clamp01_mem (u : ℝ) : clamp01 u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma clamp01_eq_self {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp01 u = u := by
  simp [clamp01, min_eq_right hu.2, max_eq_right hu.1]
private lemma abs_clamp01_sub_le (u₁ u₂ : ℝ) : |clamp01 u₁ - clamp01 u₂| ≤ |u₁ - u₂| := by
  simp only [clamp01, min_def, max_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (u₁ - u₂), neg_le_abs (u₁ - u₂)]
private def clampedBimatrixVec (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  bimatrixReplicatorVec A B (clamp01 z.1, clamp01 z.2)
private lemma clamped_eq_of_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    clampedBimatrixVec A B z = bimatrixReplicatorVec A B z := by
  simp [clampedBimatrixVec, clamp01_eq_self ⟨hz.1.1.le, hz.1.2.le⟩,
    clamp01_eq_self ⟨hz.2.1.le, hz.2.2.le⟩]
private lemma continuous_clampedBimatrixVec (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (Function.uncurry fun (_ : ℝ) z ↦ clampedBimatrixVec A B z) := by
  simp only [Function.uncurry_def, clampedBimatrixVec, bimatrixReplicatorVec_def, clamp01]
  fun_prop
private lemma abs_mul_Icc_sub_le {p q f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |p * f - q| ≤ |p| + |q| := (abs_sub _ _).trans <| by
  rw [abs_mul, abs_of_nonneg hf.1]; nlinarith [abs_nonneg p, hf.2]
private lemma abs_coord_lip_aux (p q u₁ u₂ v₁ v₂ : ℝ) :
    |clamp01 u₁ * (1 - clamp01 u₁) * (p * clamp01 v₁ - q) -
      clamp01 u₂ * (1 - clamp01 u₂) * (p * clamp01 v₂ - q)| ≤
      (2 * |p| + |q|) * max |u₁ - u₂| |v₁ - v₂| := by
  set x₁ := clamp01 u₁; set x₂ := clamp01 u₂; set y₁ := clamp01 v₁; set y₂ := clamp01 v₂
  have hx₁ := clamp01_mem u₁; have hx₂ := clamp01_mem u₂; have hy₁ := clamp01_mem v₁
  have h1 : |1 - x₁ - x₂| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx₁.2, hx₂.2], by linarith [hx₁.1, hx₂.1]⟩
  have h3 : |x₂ * (1 - x₂) * p| ≤ |p| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hx₂.1 (sub_nonneg.mpr hx₂.2))]
    exact mul_le_of_le_one_left (abs_nonneg p) (by nlinarith [hx₂.1, hx₂.2])
  set M := max |x₁ - x₂| |y₁ - y₂|; have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have h4 := mul_le_mul (mul_le_mul (le_max_left _ _) h1 (abs_nonneg _) hM)
    (abs_mul_Icc_sub_le (p := p) (q := q) hy₁) (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul (le_max_right _ _) h3 (abs_nonneg _) hM
  rw [show x₁ * (1 - x₁) * (p * y₁ - q) - x₂ * (1 - x₂) * (p * y₂ - q) =
    (x₁ - x₂) * (1 - x₁ - x₂) * (p * y₁ - q) + (y₁ - y₂) * (x₂ * (1 - x₂) * p) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
  exact ((add_le_add h4 h5).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (max_le_max (abs_clamp01_sub_le u₁ u₂) (abs_clamp01_sub_le v₁ v₂)) (by positivity))
private lemma lipschitzWith_clampedBimatrixVec (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    LipschitzWith ⟨2 * |payoffDiffA A| + |payoffThreshA A| + 2 * |payoffDiffB B| +
      |payoffThreshB B|, by positivity⟩ (clampedBimatrixVec A B) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simp only [Prod.dist_eq, Real.dist_eq, clampedBimatrixVec, bimatrixReplicatorVec_fst,
    bimatrixReplicatorVec_snd]
  have h1 := abs_coord_lip_aux (payoffDiffA A) (payoffThreshA A) z₁.1 z₂.1 z₁.2 z₂.2
  have h2 := abs_coord_lip_aux (payoffDiffB B) (payoffThreshB B) z₁.2 z₂.2 z₁.1 z₂.1
  rw [max_comm |z₁.2 - z₂.2| _] at h2
  refine max_le (h1.trans ?_) (h2.trans ?_) <;> exact mul_le_mul_of_nonneg_right (by
    change _ ≤ 2 * |payoffDiffA A| + |payoffThreshA A| + 2 * |payoffDiffB B| + |payoffThreshB B|
    linarith [abs_nonneg (payoffDiffA A), abs_nonneg (payoffThreshA A),
      abs_nonneg (payoffDiffB B), abs_nonneg (payoffThreshB B)])
    (le_max_of_le_left (abs_nonneg _))
private lemma norm_clampedBimatrixVec_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ _ : ℝ, ‖clampedBimatrixVec A B 0‖ ≤ (0 : ℝ) := fun _ ↦ by
  simp [clampedBimatrixVec, bimatrixReplicatorVec_def, clamp01]

/-- Global unique flow `(t, z₀) ↦ bimatrixFlow A B t z₀` of the `[0, 1]²`-clamped planar
bimatrix replicator vector field starting at `z₀` at time `0`. -/
noncomputable def bimatrixFlow (A B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (z₀ : ℝ × ℝ) : ℝ × ℝ :=
  ODE.nonautonomousFlow (fun _ ↦ clampedBimatrixVec A B) (continuous_clampedBimatrixVec A B)
    (fun _ ↦ lipschitzWith_clampedBimatrixVec A B) ⟨0, norm_clampedBimatrixVec_zero A B⟩ 0 t z₀

@[simp, grind =]
theorem bimatrixFlow_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (z₀ : ℝ × ℝ) :
    bimatrixFlow A B 0 z₀ = z₀ := ODE.nonautonomousFlow_self _ _ _ _ 0 z₀

theorem continuous_bimatrixFlow (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ bimatrixFlow A B p.1 p.2 :=
  (ODE.continuous_nonautonomousFlow _ (continuous_clampedBimatrixVec A B)
    (fun _ ↦ lipschitzWith_clampedBimatrixVec A B) ⟨0, norm_clampedBimatrixVec_zero A B⟩).comp
    (((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk continuous_snd)

private lemma hasDerivAt_bimatrixFlow_clamped (A B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (z₀ : ℝ × ℝ) : HasDerivAt (fun s ↦ bimatrixFlow A B s z₀)
      (clampedBimatrixVec A B (bimatrixFlow A B t z₀)) t :=
  ODE.hasDerivAt_nonautonomousFlow _ (continuous_clampedBimatrixVec A B)
    (fun _ ↦ lipschitzWith_clampedBimatrixVec A B) ⟨0, norm_clampedBimatrixVec_zero A B⟩ 0 t z₀
private lemma eq_bimatrixFlow {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ s, HasDerivAt γ (clampedBimatrixVec A B (γ s)) s) (t : ℝ) :
    γ t = bimatrixFlow A B t (γ 0) :=
  ODE.eq_nonautonomousFlow _ (continuous_clampedBimatrixVec A B)
    (fun _ ↦ lipschitzWith_clampedBimatrixVec A B) ⟨0, norm_clampedBimatrixVec_zero A B⟩ hγ 0 t

theorem bimatrixFlow_add (A B : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) (z₀ : ℝ × ℝ) :
    bimatrixFlow A B (s + t) z₀ = bimatrixFlow A B t (bimatrixFlow A B s z₀) := by
  have h := eq_bimatrixFlow (A := A) (B := B) (fun u ↦ by
    simpa [Function.comp_def] using (hasDerivAt_bimatrixFlow_clamped A B (s + u) z₀).scomp u
      ((hasDerivAt_id u).const_add s)) t
  rwa [add_zero] at h

private lemma scalar_pos_fwd {u w : ℝ → ℝ} {M : ℝ} (hw : ∀ s, |w s| ≤ M)
    (hd : ∀ s, HasDerivAt u (clamp01 (u s) * (1 - clamp01 (u s)) * w s) s)
    (hu0 : 0 < u 0) {t : ℝ} (ht : 0 ≤ t) : 0 < u t := by
  by_contra hle; push Not at hle
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  obtain ⟨t₀, ht₀, hut₀⟩ := intermediate_value_Icc' ht hc.continuousOn ⟨hle, hu0.le⟩
  let f s := u (t₀ - s); let f' s := -(clamp01 (f s) * (1 - clamp01 (f s)) * w (t₀ - s))
  have hf := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t₀) (δ := 0) (K := M)
    (ε := 0) (f := f) (f' := f') (hc.comp (continuous_const.sub continuous_id)).continuousOn
    (fun s _ ↦ (((hd (t₀ - s)).scomp s ((hasDerivAt_id s).const_sub t₀)).congr_deriv
      (by ring)).hasDerivWithinAt) (by simp [f, hut₀]) (fun s _ ↦ ?_) t₀ ⟨ht₀.1, le_rfl⟩
  · simp [f, gronwallBound, Real.norm_eq_abs] at hf; linarith [le_abs_self (u 0)]
  have hcm := clamp01_mem (f s)
  have hcu : clamp01 (f s) ≤ ‖f s‖ :=
    max_le (norm_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
  have h1 : clamp01 (f s) * (1 - clamp01 (f s)) ≤ ‖f s‖ := by nlinarith [hcm.1, hcm.2, hcu]
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hcm.1 (sub_nonneg.mpr hcm.2))]
  exact (mul_le_mul h1 (hw (t₀ - s)) (abs_nonneg _) (norm_nonneg _)).trans
    (by rw [mul_comm, add_zero])

private lemma scalar_Ioo_of_clamp {u w : ℝ → ℝ} {M : ℝ} (hw : ∀ s, |w s| ≤ M)
    (hd : ∀ s, HasDerivAt u (clamp01 (u s) * (1 - clamp01 (u s)) * w s) s)
    (hu0 : u 0 ∈ Ioo (0 : ℝ) 1) (t : ℝ) : u t ∈ Ioo (0 : ℝ) 1 := by
  have hall {v z : ℝ → ℝ} (hz : ∀ s, |z s| ≤ M)
      (hv : ∀ s, HasDerivAt v (clamp01 (v s) * (1 - clamp01 (v s)) * z s) s)
      (hv0 : 0 < v 0) : 0 < v t := (le_total 0 t).elim (scalar_pos_fwd hz hv hv0) fun ht ↦ by
    simpa using scalar_pos_fwd (w := fun s ↦ -z (-s)) (fun s ↦ by simpa using hz (-s))
      (fun s ↦ ((hv (-s)).scomp s (hasDerivAt_id s).neg).congr_deriv
        (by simp only [Function.comp_apply]; ring)) (by simpa using hv0) (neg_nonneg.mpr ht)
  have h1 (s : ℝ) : HasDerivAt (fun r ↦ 1 - u r)
      (clamp01 (1 - u s) * (1 - clamp01 (1 - u s)) * (-w s)) s :=
    ((hd s).const_sub (1 : ℝ)).congr_deriv (by
      have hsub : 1 - clamp01 (u s) = clamp01 (1 - u s) := by
        simp only [clamp01, min_def, max_def]; split_ifs <;> linarith
      rw [← hsub, show 1 - (1 - clamp01 (u s)) = clamp01 (u s) by ring]; ring)
  exact ⟨hall hw hd hu0.1, sub_pos.mp (hall (fun s ↦ by simpa using hw s) h1 (sub_pos.mpr hu0.2))⟩

/-- Forward and backward invariance of `(0, 1)²` under `bimatrixFlow A B`. -/
theorem bimatrixFlow_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (t : ℝ) :
    bimatrixFlow A B t z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  let γ s := bimatrixFlow A B s z₀
  have hγ := hasDerivAt_bimatrixFlow_clamped A B; have h0 : γ 0 = z₀ := bimatrixFlow_zero A B z₀
  exact ⟨scalar_Ioo_of_clamp (fun s ↦ abs_mul_Icc_sub_le (clamp01_mem (γ s).2))
      (fun s ↦ by simpa [clampedBimatrixVec, bimatrixReplicatorVec_fst] using hd_fst (hγ s z₀))
      (h0 ▸ hz₀.1) t,
    scalar_Ioo_of_clamp (fun s ↦ abs_mul_Icc_sub_le (clamp01_mem (γ s).1))
      (fun s ↦ by simpa [clampedBimatrixVec, bimatrixReplicatorVec_snd] using hd_snd (hγ s z₀))
      (h0 ▸ hz₀.2) t⟩

/-- For any initial point `z₀ ∈ (0, 1)²`, `t ↦ bimatrixFlow A B t z₀` solves the unclamped
bimatrix replicator ODE globally on `ℝ`. -/
theorem hasDerivAt_bimatrixFlow {A B : Matrix (Fin 2) (Fin 2) ℝ} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun s ↦ bimatrixFlow A B s z₀)
      (bimatrixReplicatorVec A B (bimatrixFlow A B t z₀)) t :=
  clamped_eq_of_Ioo (bimatrixFlow_mem_Ioo hz₀ t) ▸ hasDerivAt_bimatrixFlow_clamped A B t z₀

/-- Any global solution of `bimatrixReplicatorVec A B` staying in `(0, 1)²` coincides with
`bimatrixFlow A B`. -/
theorem eq_bimatrixFlow_of_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (hmem : ∀ t, γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hγ : ∀ t, HasDerivAt γ (bimatrixReplicatorVec A B (γ t)) t) (t : ℝ) :
    γ t = bimatrixFlow A B t (γ 0) :=
  eq_bimatrixFlow (fun s ↦ (clamped_eq_of_Ioo (hmem s)).symm ▸ hγ s) t

/-! ### 3. Switch Regularity (`x ∈ C¹`, Sharp Corner in `y`) and Benchmark Trajectory -/

private lemma seg_deriv {B : Matrix (Fin 2) (Fin 2) ℝ} {γ g : ℝ → ℝ × ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hg : ∀ t, HasDerivAt g (bimatrixReplicatorVec nonlinA B (g t)) t)
    (heq : ∀ s ∈ U, γ s = g s) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt γ (bimatrixReplicatorVec nonlinA B (γ t)) t := by
  rw [heq t ht]; exact (hg t).congr_of_eventuallyEq (Eventually.mono (hU.mem_nhds ht) heq)

private lemma x_deriv_of_vec {B : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt γ (bimatrixReplicatorVec nonlinA B (γ t)) t) : ContinuousAt γ t ∧
    HasDerivAt (fun s ↦ (γ s).1) ((γ t).1 * (1 - (γ t).1) * (2 * (γ t).2 - 1)) t := by
  have hdx := hd_fst hd
  rw [bimatrixReplicatorVec_fst, (nonlin_params (0, 0)).1, (nonlin_params (0, 0)).2.1] at hdx
  exact ⟨hd.continuousAt, hdx⟩
private lemma contDiff_one_x_of_deriv {γ : ℝ → ℝ × ℝ} (hc : Continuous γ)
    (hd : ∀ t, HasDerivAt (fun s ↦ (γ s).1)
      ((γ t).1 * (1 - (γ t).1) * (2 * (γ t).2 - 1)) t) :
    ContDiff ℝ 1 (fun t ↦ (γ t).1) := contDiff_one_iff_deriv.mpr
  ⟨fun t ↦ (hd t).differentiableAt, by
    rw [show deriv (fun t ↦ (γ t).1) = fun t ↦ (γ t).1 * (1 - (γ t).1) * (2 * (γ t).2 - 1)
      from funext fun t ↦ (hd t).deriv]; fun_prop⟩
private theorem bimatrix_switch_corner_local {B_L B_R : Matrix (Fin 2) (Fin 2) ℝ}
    {γL γR γ : ℝ → ℝ × ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hmatch : γL t₀ = γR t₀) (hγ_at : γ t₀ = γR t₀)
    (hL_eq : ∀ s ∈ Ioo (t₀ - δ) t₀, γ s = γL s) (hR_eq : ∀ s ∈ Ico t₀ (t₀ + δ), γ s = γR s)
    (hdL : HasDerivAt γL (bimatrixReplicatorVec nonlinA B_L (γL t₀)) t₀)
    (hdR : HasDerivAt γR (bimatrixReplicatorVec nonlinA B_R (γR t₀)) t₀)
    (hne : (bimatrixReplicatorVec nonlinA B_L (γ t₀)).2 ≠
      (bimatrixReplicatorVec nonlinA B_R (γ t₀)).2) :
    ContinuousAt γ t₀ ∧
    HasDerivAt (fun s ↦ (γ s).1) ((γ t₀).1 * (1 - (γ t₀).1) * (2 * (γ t₀).2 - 1)) t₀ ∧
    HasDerivWithinAt (fun s ↦ (γ s).2) (bimatrixReplicatorVec nonlinA B_L (γ t₀)).2 (Iic t₀) t₀ ∧
    HasDerivWithinAt (fun s ↦ (γ s).2) (bimatrixReplicatorVec nonlinA B_R (γ t₀)).2 (Ici t₀) t₀ ∧
    ¬ DifferentiableAt ℝ (fun s ↦ (γ s).2) t₀ := by
  have h0 := hγ_at.trans hmatch.symm
  have hevL : γ =ᶠ[𝓝[Iic t₀] t₀] γL := eventually_nhdsWithin_iff.mpr <|
    Eventually.mono (Ioi_mem_nhds (sub_lt_self t₀ hδ)) fun s h1 h2 ↦
      (eq_or_lt_of_le h2).elim (fun h ↦ h ▸ h0) fun h ↦ hL_eq s ⟨h1, h⟩
  have hevR : γ =ᶠ[𝓝[Ici t₀] t₀] γR := eventually_nhdsWithin_iff.mpr <|
    Eventually.mono (Iio_mem_nhds (lt_add_of_pos_right t₀ hδ)) fun s h1 h2 ↦ hR_eq s ⟨h2, h1⟩
  have hside {B g S} (hg : γ t₀ = g t₀) (hev : γ =ᶠ[𝓝[S] t₀] g)
      (hd : HasDerivAt g (bimatrixReplicatorVec nonlinA B (g t₀)) t₀) :
      HasDerivWithinAt (fun s ↦ (γ s).1)
        ((γ t₀).1 * (1 - (γ t₀).1) * (2 * (γ t₀).2 - 1)) S t₀ ∧
      HasDerivWithinAt (fun s ↦ (γ s).2) (bimatrixReplicatorVec nonlinA B (γ t₀)).2 S t₀ := by
    have hdw : HasDerivWithinAt γ (bimatrixReplicatorVec nonlinA B (γ t₀)) S t₀ := by
      rw [hg]; exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev hg
    have h1 : HasDerivWithinAt (fun s ↦ (γ s).1)
        (bimatrixReplicatorVec nonlinA B (γ t₀)).1 S t₀ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).hasFDerivWithinAt.comp_hasDerivWithinAt
        t₀ hdw (mapsTo_univ _ _)
    rw [bimatrixReplicatorVec_fst, (nonlin_params (0, 0)).1, (nonlin_params (0, 0)).2.1] at h1
    exact ⟨h1,
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).hasFDerivWithinAt.comp_hasDerivWithinAt
        t₀ hdw (mapsTo_univ _ _)⟩
  obtain ⟨h1L, hsL⟩ := hside h0 hevL hdL; obtain ⟨h1R, hsR⟩ := hside hγ_at hevR hdR
  exact ⟨continuousAt_iff_continuous_left_right.mpr
      ⟨hdL.continuousAt.continuousWithinAt.congr_of_eventuallyEq hevL h0,
       hdR.continuousAt.continuousWithinAt.congr_of_eventuallyEq hevR hγ_at⟩,
    by simpa [Iic_union_Ici] using h1L.union h1R, hsL, hsR, fun hd ↦ hne <|
      (hsL.derivWithin (uniqueDiffWithinAt_Iic t₀)).symm.trans
        ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t₀)).trans
          ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t₀)).symm.trans
            (hsR.derivWithin (uniqueDiffWithinAt_Ici t₀))))⟩

/-- Switching from `(nonlinA, nonlinB₁)` to `(nonlinA, nonlinB₂)` at `T₁` inside `(0, 1)²` keeps
the trajectory in `(0, 1)²` and its first coordinate `x(t)` globally `C¹`, while creating a sharp
corner (strictly distinct left and right derivatives differing by `-2 y(T₁)(1 - y(T₁)) < 0`) in
`y(t)` at `T₁`. -/
theorem nonlinear_switch_x_contDiff_y_corner {γ₁ γ₂ : ℝ → ℝ × ℝ} {T₁ : ℝ}
    (hmem₁ : ∀ s, γ₁ s ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hmem₂ : ∀ s, γ₂ s ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hode₁ : ∀ s, HasDerivAt γ₁ (bimatrixReplicatorVec nonlinA nonlinB₁ (γ₁ s)) s)
    (hode₂ : ∀ s, HasDerivAt γ₂ (bimatrixReplicatorVec nonlinA nonlinB₂ (γ₂ s)) s)
    (hmatch : γ₁ T₁ = γ₂ 0) :
    let γ : ℝ → ℝ × ℝ := fun s ↦ if s < T₁ then γ₁ s else γ₂ (s - T₁)
    (∀ s, γ s ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
    ContDiff ℝ 1 (fun s ↦ (γ s).1) ∧
    HasDerivAt (fun s ↦ (γ s).1) ((γ T₁).1 * (1 - (γ T₁).1) * (2 * (γ T₁).2 - 1)) T₁ ∧
    HasDerivWithinAt (fun s ↦ (γ s).2) ((γ T₁).2 * (1 - (γ T₁).2) * (4 * (γ T₁).1 - 3))
      (Iic T₁) T₁ ∧
    HasDerivWithinAt (fun s ↦ (γ s).2) ((γ T₁).2 * (1 - (γ T₁).2) * (4 * (γ T₁).1 - 1))
      (Ici T₁) T₁ ∧
    ((γ T₁).2 * (1 - (γ T₁).2) * (4 * (γ T₁).1 - 3)) -
      ((γ T₁).2 * (1 - (γ T₁).2) * (4 * (γ T₁).1 - 1)) = -2 * (γ T₁).2 * (1 - (γ T₁).2) ∧
    -2 * (γ T₁).2 * (1 - (γ T₁).2) < 0 ∧
    ¬ DifferentiableAt ℝ (fun s ↦ (γ s).2) T₁ := by
  intro γ; let γR s := γ₂ (s - T₁); have hodeR := hasDerivAt_shift hode₂ T₁
  have hsegL : ∀ s < T₁, γ s = γ₁ s := fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hsegR : ∀ s, T₁ ≤ s → γ s = γR s :=
    fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)
  have hmem_all : ∀ s, γ s ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun s ↦ (lt_or_ge s T₁).elim
    (fun h ↦ (hsegL s h).symm ▸ hmem₁ s) fun h ↦ (hsegR s h).symm ▸ hmem₂ (s - T₁)
  obtain ⟨hcT₁, hd1, h2L, h2R, hnd⟩ := bimatrix_switch_corner_local zero_lt_one
    (by simpa [γR] using hmatch) (hsegR T₁ le_rfl) (fun s hs ↦ hsegL s hs.2)
    (fun s hs ↦ hsegR s hs.1) (hode₁ T₁) (by simpa [γR] using hodeR T₁)
    (nonlin_y_deriv_ne (hmem_all T₁).2)
  have hd_all (s : ℝ) : ContinuousAt γ s ∧ HasDerivAt (fun r ↦ (γ r).1)
      ((γ s).1 * (1 - (γ s).1) * (2 * (γ s).2 - 1)) s :=
    (lt_trichotomy s T₁).elim (fun h ↦ x_deriv_of_vec (seg_deriv isOpen_Iio hode₁ hsegL h))
      fun h ↦ h.elim (fun h ↦ h ▸ ⟨hcT₁, hd1⟩)
        fun h ↦ x_deriv_of_vec (seg_deriv isOpen_Ioi hodeR (fun r hr ↦ hsegR r hr.le) h)
  rw [nonlin_vec₁] at h2L; rw [nonlin_vec₂] at h2R
  exact ⟨hmem_all, contDiff_one_x_of_deriv
    (continuous_iff_continuousAt.mpr fun s ↦ (hd_all s).1) fun s ↦ (hd_all s).2,
    hd1, h2L, h2R, by ring, by nlinarith [(hmem_all T₁).2.1, (hmem_all T₁).2.2], hnd⟩

/-- Explicit four-stage Section 6 benchmark trajectory starting at `(0.51, 0.8)` with switch
durations `6.15`, `8.35`, `4`, `2` (`t₁ = 6.15`, `t₁ + t₂ = 14.5`, `t₁ + t₂ + t₃ = 18.5`). -/
noncomputable def nonlinBenchmarkTraj (t : ℝ) : ℝ × ℝ :=
  let z₀ : ℝ × ℝ := (51 / 100, 8 / 10)
  let z₁ := bimatrixFlow nonlinA nonlinB₁ (615 / 100) z₀
  let z₂ := bimatrixFlow nonlinA nonlinB₂ (835 / 100) z₁
  let z₃ := bimatrixFlow nonlinA nonlinB₁ 4 z₂
  if t < 615 / 100 then bimatrixFlow nonlinA nonlinB₁ t z₀
  else if t < 1450 / 100 then bimatrixFlow nonlinA nonlinB₂ (t - 615 / 100) z₁
  else if t < 1850 / 100 then bimatrixFlow nonlinA nonlinB₁ (t - 1450 / 100) z₂
  else bimatrixFlow nonlinA nonlinB₂ (t - 1850 / 100) z₃

theorem nonlinBenchmarkTraj_def (t : ℝ) : nonlinBenchmarkTraj t =
    let z₀ : ℝ × ℝ := (51 / 100, 8 / 10)
    let z₁ := bimatrixFlow nonlinA nonlinB₁ (615 / 100) z₀
    let z₂ := bimatrixFlow nonlinA nonlinB₂ (835 / 100) z₁
    let z₃ := bimatrixFlow nonlinA nonlinB₁ 4 z₂
    if t < 615 / 100 then bimatrixFlow nonlinA nonlinB₁ t z₀
    else if t < 1450 / 100 then bimatrixFlow nonlinA nonlinB₂ (t - 615 / 100) z₁
    else if t < 1850 / 100 then bimatrixFlow nonlinA nonlinB₁ (t - 1450 / 100) z₂
    else bimatrixFlow nonlinA nonlinB₂ (t - 1850 / 100) z₃ := by rfl

/-- The four-stage benchmark trajectory stays in `(0, 1)²` on all `ℝ`, solves the switched
nonlinear ODEs on all four intervals `(0, 6.15)`, `(6.15, 14.5)`, `(14.5, 18.5)`, `(18.5, 20.5)`,
is globally `C¹` in `x`, and has non-differentiable corners in `y` at `6.15`, `14.5`, `18.5`. -/
theorem nonlinBenchmarkTraj_spec :
    nonlinBenchmarkTraj 0 = (51 / 100, 8 / 10) ∧
    (∀ t, nonlinBenchmarkTraj t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
    ContDiff ℝ 1 (fun t ↦ (nonlinBenchmarkTraj t).1) ∧
    (∀ t ∈ Ioo (0 : ℝ) (615 / 100),
      HasDerivAt nonlinBenchmarkTraj (bimatrixReplicatorVec nonlinA nonlinB₁
        (nonlinBenchmarkTraj t)) t) ∧
    (∀ t ∈ Ioo (615 / 100 : ℝ) (1450 / 100),
      HasDerivAt nonlinBenchmarkTraj (bimatrixReplicatorVec nonlinA nonlinB₂
        (nonlinBenchmarkTraj t)) t) ∧
    (∀ t ∈ Ioo (1450 / 100 : ℝ) (1850 / 100),
      HasDerivAt nonlinBenchmarkTraj (bimatrixReplicatorVec nonlinA nonlinB₁
        (nonlinBenchmarkTraj t)) t) ∧
    (∀ t ∈ Ioo (1850 / 100 : ℝ) (2050 / 100),
      HasDerivAt nonlinBenchmarkTraj (bimatrixReplicatorVec nonlinA nonlinB₂
        (nonlinBenchmarkTraj t)) t) ∧
    ¬ DifferentiableAt ℝ (fun t ↦ (nonlinBenchmarkTraj t).2) (615 / 100) ∧
    ¬ DifferentiableAt ℝ (fun t ↦ (nonlinBenchmarkTraj t).2) (1450 / 100) ∧
    ¬ DifferentiableAt ℝ (fun t ↦ (nonlinBenchmarkTraj t).2) (1850 / 100) := by
  let z₀ : ℝ × ℝ := (51 / 100, 8 / 10); let f := nonlinBenchmarkTraj
  let z₁ := bimatrixFlow nonlinA nonlinB₁ (615 / 100) z₀
  let z₂ := bimatrixFlow nonlinA nonlinB₂ (835 / 100) z₁
  let z₃ := bimatrixFlow nonlinA nonlinB₁ 4 z₂
  let g₁ s := bimatrixFlow nonlinA nonlinB₁ s z₀
  let g₂ s := bimatrixFlow nonlinA nonlinB₂ (s - 615 / 100) z₁
  let g₃ s := bimatrixFlow nonlinA nonlinB₁ (s - 1450 / 100) z₂
  let g₄ s := bimatrixFlow nonlinA nonlinB₂ (s - 1850 / 100) z₃
  have hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by norm_num [z₀]
  have hz₁ := bimatrixFlow_mem_Ioo (A := nonlinA) (B := nonlinB₁) hz₀ (615 / 100)
  have hz₂ := bimatrixFlow_mem_Ioo (A := nonlinA) (B := nonlinB₂) hz₁ (835 / 100)
  have hz₃ := bimatrixFlow_mem_Ioo (A := nonlinA) (B := nonlinB₁) hz₂ 4
  have hsh (B) {z} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (c : ℝ) :=
    hasDerivAt_shift (hasDerivAt_bimatrixFlow (A := nonlinA) (B := B) hz) c
  have hg₁ := hasDerivAt_bimatrixFlow (A := nonlinA) (B := nonlinB₁) hz₀
  have hg₂ := hsh nonlinB₂ hz₁ (615 / 100); have hg₃ := hsh nonlinB₁ hz₂ (1450 / 100)
  have hg₄ := hsh nonlinB₂ hz₃ (1850 / 100)
  have hseg1 {t : ℝ} (ht : t < 615 / 100) : f t = g₁ t :=
    (nonlinBenchmarkTraj_def t).trans (ite_eq_left_iff.mpr fun h ↦ absurd ht h)
  have hseg2 {t : ℝ} (h1 : 615 / 100 ≤ t) (h2 : t < 1450 / 100) : f t = g₂ t := by
    dsimp only [f]; rw [nonlinBenchmarkTraj_def]; split_ifs <;> first | rfl | linarith
  have hseg3 {t : ℝ} (h1 : 1450 / 100 ≤ t) (h2 : t < 1850 / 100) : f t = g₃ t := by
    dsimp only [f]; rw [nonlinBenchmarkTraj_def]; split_ifs <;> first | rfl | linarith
  have hseg4 {t : ℝ} (ht : (1850 / 100 : ℝ) ≤ t) : f t = g₄ t := by
    dsimp only [f]; rw [nonlinBenchmarkTraj_def]; split_ifs <;> first | rfl | linarith
  have hmem (t : ℝ) : f t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    dsimp only [f]; rw [nonlinBenchmarkTraj_def]; split_ifs
    exacts [bimatrixFlow_mem_Ioo hz₀ _, bimatrixFlow_mem_Ioo hz₁ _,
      bimatrixFlow_mem_Ioo hz₂ _, bimatrixFlow_mem_Ioo hz₃ _]
  have hs1 := bimatrix_switch_corner_local zero_lt_one (by simp [g₁, g₂, z₁])
    (hseg2 le_rfl (by norm_num)) (fun _ hs ↦ hseg1 hs.2)
    (fun _ hs ↦ hseg2 hs.1 (by linarith [hs.2])) (hg₁ _) (hg₂ _) (nonlin_y_deriv_ne (hmem _).2)
  have hs2 := bimatrix_switch_corner_local zero_lt_one
    (by simp [g₂, g₃, z₂, show (1450 / 100 : ℝ) - 615 / 100 = 835 / 100 by norm_num])
    (hseg3 le_rfl (by norm_num)) (fun _ hs ↦ hseg2 (by linarith [hs.1]) hs.2)
    (fun _ hs ↦ hseg3 hs.1 (by linarith [hs.2])) (hg₂ _) (hg₃ _)
    (nonlin_y_deriv_ne (hmem _).2).symm
  have hs3 := bimatrix_switch_corner_local zero_lt_one
    (by simp [g₃, g₄, z₃, show (1850 / 100 : ℝ) - 1450 / 100 = 4 by norm_num]) (hseg4 le_rfl)
    (fun _ hs ↦ hseg3 (by linarith [hs.1]) hs.2) (fun _ hs ↦ hseg4 hs.1) (hg₃ _) (hg₄ _)
    (nonlin_y_deriv_ne (hmem _).2)
  have hd1 {t : ℝ} (ht : t < 615 / 100) := seg_deriv isOpen_Iio hg₁ (fun _ ↦ hseg1) ht
  have hd2 t (ht : t ∈ Ioo (615 / 100 : ℝ) (1450 / 100)) :=
    seg_deriv isOpen_Ioo hg₂ (fun _ hs ↦ hseg2 hs.1.le hs.2) ht
  have hd3 t (ht : t ∈ Ioo (1450 / 100 : ℝ) (1850 / 100)) :=
    seg_deriv isOpen_Ioo hg₃ (fun _ hs ↦ hseg3 hs.1.le hs.2) ht
  have hd4 {t : ℝ} (ht : (1850 / 100 : ℝ) < t) :=
    seg_deriv isOpen_Ioi hg₄ (fun _ hs ↦ hseg4 hs.le) ht
  have hd_all (t : ℝ) : ContinuousAt f t ∧
      HasDerivAt (fun s ↦ (f s).1) ((f t).1 * (1 - (f t).1) * (2 * (f t).2 - 1)) t :=
    (lt_trichotomy t (615 / 100)).elim (fun h1 ↦ x_deriv_of_vec (hd1 h1)) (fun h1 ↦ h1.elim
      (fun he ↦ he ▸ ⟨hs1.1, hs1.2.1⟩) fun h1 ↦ (lt_trichotomy t (1450 / 100)).elim
      (fun h2 ↦ x_deriv_of_vec (hd2 t ⟨h1, h2⟩)) (fun h2 ↦ h2.elim
      (fun he ↦ he ▸ ⟨hs2.1, hs2.2.1⟩) fun h2 ↦ (lt_trichotomy t (1850 / 100)).elim
      (fun h3 ↦ x_deriv_of_vec (hd3 t ⟨h2, h3⟩)) (fun h3 ↦ h3.elim
      (fun he ↦ he ▸ ⟨hs3.1, hs3.2.1⟩) fun h3 ↦ x_deriv_of_vec (hd4 h3))))
  refine ⟨by change f 0 = z₀; rw [hseg1 (by norm_num)]; exact bimatrixFlow_zero _ _ _, hmem,
    contDiff_one_x_of_deriv (continuous_iff_continuousAt.mpr fun t ↦ (hd_all t).1)
      fun t ↦ (hd_all t).2,
    fun _ ht ↦ hd1 ht.2, hd2, hd3, fun _ ht ↦ hd4 ht.1, hs1.2.2.2.2, hs2.2.2.2.2, hs3.2.2.2.2⟩

/-! ### 4. Exact Nonlinear Periodic Switched Trapping Theorem -/

private lemma poly_quartic_lt_one_sixteenth {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    r ^ 3 * (1 - r) < 1 / 16 := by
  have hp : 0 < (1 / 2 - r) * (1 / 8 + r / 4 + r ^ 2 * (1 / 2 - r)) := by positivity
  nlinarith
private lemma one_sixteenth_lt_poly_quartic {r : ℝ} (hr0 : 1 / 2 < r) (hr : r ≤ 3 / 4) :
    1 / 16 < r ^ 3 * (1 - r) := by
  have h1 : 0 < r ^ 2 * (3 / 4 - r) + r * (1 - r) / 4 + 1 / 8 := by nlinarith [sq_nonneg r]
  have h2 := mul_pos (sub_pos.mpr hr0) h1; nlinarith
private lemma lt_of_ne_of_lt_zero {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h0 : f 0 < c)
    (hne : ∀ s, f s ≠ c) (s : ℝ) : f s < c := by_contra fun hge ↦ by
  rw [not_lt] at hge
  exact (le_total 0 s).elim
    (fun h ↦ hne _ (intermediate_value_Icc h hf.continuousOn ⟨h0.le, hge⟩).choose_spec.2)
    fun h ↦ hne _ (intermediate_value_Icc' h hf.continuousOn ⟨h0.le, hge⟩).choose_spec.2

/-- **Exact Nonlinear Periodic Switched Trapping (`\eqref{non1}`–`\eqref{non2}`)**:
there exists `τ ∈ (0, 16 / 3]` and a continuous `2 τ`-periodic switched trajectory `γ : ℝ → ℝ × ℝ`
oscillating between `(1 / 2, 3 / 4)` and `(1 / 2, 1 / 4)`, trapped inside
`(3 / 8, 5 / 8) × [1 / 4, 3 / 4] ⊂ (1 / 4, 3 / 4) × (0, 1)`, globally `C¹` in `x(t)`, following
`\eqref{non1}` on `(2k τ, (2k + 1) τ)` and `\eqref{non2}` on `((2k + 1) τ, 2(k + 1) τ)`, with
sharp corners in `y(t)` at every switch `k τ`. -/
theorem exists_periodic_trapped_nonlinear_switch :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 16 / 3 ∧
      ∃ γ : ℝ → ℝ × ℝ,
        γ 0 = (1 / 2, 3 / 4) ∧ γ τ = (1 / 2, 1 / 4) ∧
        Continuous γ ∧ Function.Periodic γ (2 * τ) ∧
        ContDiff ℝ 1 (fun t ↦ (γ t).1) ∧
        (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (2 * τ)) ((k : ℝ) * (2 * τ) + τ),
          periodicSwitch (2 * τ) t = 0 ∧
            HasDerivAt γ (bimatrixReplicatorVec nonlinA nonlinB₁ (γ t)) t) ∧
        (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (2 * τ) + τ) (((k : ℝ) + 1) * (2 * τ)),
          periodicSwitch (2 * τ) t = 1 ∧
            HasDerivAt γ (bimatrixReplicatorVec nonlinA nonlinB₂ (γ t)) t) ∧
        (∀ k : ℤ, ¬ DifferentiableAt ℝ (fun t ↦ (γ t).2) ((k : ℝ) * (2 * τ)) ∧
          ¬ DifferentiableAt ℝ (fun t ↦ (γ t).2) ((k : ℝ) * (2 * τ) + τ)) ∧
        (∀ t : ℝ, (γ t).1 ∈ Ioo (3 / 8 : ℝ) (5 / 8) ∧ (γ t).2 ∈ Icc (1 / 4 : ℝ) (3 / 4)) := by
  have hz₀ : ((1 / 2 : ℝ), 3 / 4) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by norm_num
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ bimatrixFlow nonlinA nonlinB₁ t (1 / 2, 3 / 4)
  let x t := (γ₁ t).1; let y t := (γ₁ t).2
  have hmem₁ : ∀ t, γ₁ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := bimatrixFlow_mem_Ioo hz₀
  have hode₁ : ∀ t, HasDerivAt γ₁ (bimatrixReplicatorVec nonlinA nonlinB₁ (γ₁ t)) t :=
    hasDerivAt_bimatrixFlow hz₀
  have hγ₁0 : γ₁ 0 = (1 / 2, 3 / 4) := bimatrixFlow_zero _ _ _
  have hy0 : y 0 = 3 / 4 := congrArg Prod.snd hγ₁0
  have hcont₁ : Continuous γ₁ := continuous_iff_continuousAt.mpr fun t ↦ (hode₁ t).continuousAt
  have hy_cont : Continuous y := continuous_snd.comp hcont₁
  have hmc (s : ℝ) : x s ^ 3 * (1 - x s) = (1 / 3) * (y s * (1 - y s)) := by
    have hc := motionConst_const_of_hasDerivAt hmem₁ hode₁ s 0; have hp := nonlin_params (γ₁ s)
    have hev (a b : ℝ) : motionConst 2 1 4 3 a b = a ^ 3 * (1 - a) / (b * (1 - b)) := by
      rw [motionConst_apply, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num [Real.rpow_one, Real.rpow_neg_one]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hev, hev, hγ₁0] at hc; norm_num at hc
    exact (div_eq_iff (mul_pos (hmem₁ s).2.1 (sub_pos.mpr (hmem₁ s).2.2)).ne').mp hc
  have hx_lt_five_eighths : ∀ s, x s < 5 / 8 :=
    lt_of_ne_of_lt_zero (continuous_fst.comp hcont₁) (by simp [x, hγ₁0]; norm_num) fun s heq ↦ by
      have h1 := hmc s; rw [heq] at h1; nlinarith [sq_nonneg (y s - 1 / 2)]
  have hy_deriv (s : ℝ) : HasDerivAt y (y s * (1 - y s) * (4 * x s - 3)) s := by
    simpa [y, x, nonlin_vec₁] using hd_snd (hode₁ s)
  have hy_anti : StrictAnti y := strictAnti_of_deriv_neg fun s ↦ by
    rw [(hy_deriv s).deriv]; exact mul_neg_of_pos_of_neg
      (mul_pos (hmem₁ s).2.1 (sub_pos.mpr (hmem₁ s).2.2)) (by linarith [hx_lt_five_eighths s])
  have hx_ge_half {s : ℝ} (hy_s : y s ∈ Icc (1 / 4 : ℝ) (3 / 4)) : 1 / 2 ≤ x s := by
    by_contra hlt; push Not at hlt; have h1 := hmc s
    linarith [poly_quartic_lt_one_sixteenth (hmem₁ s).1.1.le hlt,
      show (3 / 16 : ℝ) ≤ y s * (1 - y s) by nlinarith [hy_s.1, hy_s.2]]
  have hslope {b : ℝ} (hb : 0 < b) (hge : ∀ s ∈ Icc 0 b, 1 / 4 ≤ y s) :
      y b ≤ 3 / 4 - 3 / 32 * b := by
    obtain ⟨c, hc, hsl⟩ :=
      exists_hasDerivAt_eq_slope y _ hb hy_cont.continuousOn fun s _ ↦ hy_deriv s
    have hyc : 1 / 4 ≤ y c ∧ y c ≤ 3 / 4 :=
      ⟨hge c ⟨hc.1.le, hc.2.le⟩, (hy_anti.antitone hc.1.le).trans_eq hy0⟩
    have h1 : y c * (1 - y c) * (4 * x c - 3) ≤ -(3 / 32) := by
      nlinarith [hx_lt_five_eighths c, mul_nonneg (sub_nonneg.mpr hyc.1) (sub_nonneg.mpr hyc.2)]
    rw [hy0, sub_zero] at hsl; linarith [(div_le_iff₀ hb).mp (hsl.symm.le.trans h1)]
  have hy6_lt : y 6 < 1 / 4 := by_contra fun hge ↦ by
    linarith [hslope (by norm_num) fun s hs ↦ (not_lt.mp hge).trans (hy_anti.antitone hs.2)]
  obtain ⟨τ, hτ, hyτ⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 6)
    hy_cont.continuousOn ⟨hy6_lt.le, by linarith⟩
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 fun h ↦ by linarith [h ▸ hyτ]
  have hτ_le : τ ≤ 16 / 3 := by
    linarith [hslope hτ_pos fun s hs ↦ hyτ ▸ hy_anti.antitone hs.2, hyτ]
  have hxτ : x τ = 1 / 2 := le_antisymm (le_of_not_gt fun hgt ↦ by
    have hmcτ := hmc τ; rw [hyτ] at hmcτ
    linarith [one_sixteenth_lt_poly_quartic hgt (by linarith [hx_lt_five_eighths τ])])
    (hx_ge_half ⟨hyτ.ge, by linarith⟩)
  have hy_Icc : ∀ s ∈ Icc 0 τ, y s ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun s hs ↦
    ⟨hyτ ▸ hy_anti.antitone hs.2, (hy_anti.antitone hs.1).trans_eq hy0⟩
  have hx_Ioo : ∀ s ∈ Icc 0 τ, x s ∈ Ioo (3 / 8 : ℝ) (5 / 8) := fun s hs ↦
    ⟨by linarith [hx_ge_half (hy_Icc s hs)], hx_lt_five_eighths s⟩
  let γ₂ s := (1 - x s, 1 - y s)
  have hode₂ (s : ℝ) : HasDerivAt γ₂ (bimatrixReplicatorVec nonlinA nonlinB₂ (γ₂ s)) s := by
    refine ((hd_fst (hode₁ s)).const_sub 1 |>.prodMk ((hy_deriv s).const_sub 1)).congr_deriv ?_
    rw [nonlin_vec₁, nonlin_vec₂]; ext <;> simp only [γ₂, x, y] <;> ring
  have hγ₁τ : γ₁ τ = (1 / 2, 1 / 4) := Prod.ext hxτ hyτ
  have hγ₂0 : γ₂ 0 = (1 / 2, 1 / 4) := by simp [γ₂, x, y, hγ₁0]; norm_num
  have hγ₂τ : γ₂ τ = (1 / 2, 3 / 4) := by simp [γ₂, hxτ, hyτ]; norm_num
  let φ₁ := ODE.glueTwoPiece τ (fun s ↦ (γ₁ s).1) (fun s ↦ (γ₂ (s - τ)).1)
  let φ₂ := ODE.glueTwoPiece τ (fun s ↦ (γ₁ s).2) (fun s ↦ (γ₂ (s - τ)).2)
  let γ t := (ODE.periodicExtendIco (2 * τ) φ₁ t, ODE.periodicExtendIco (2 * τ) φ₂ t)
  have hP : 0 < 2 * τ := by linarith
  have hs₁ := hasDerivAt_shift hode₁; have hs₂ := hasDerivAt_shift hode₂
  have hx₁_d s := (x_deriv_of_vec (hode₁ s)).2; have hx₂_d s := (x_deriv_of_vec (hs₂ τ s)).2
  have hx₂_cont := continuous_iff_continuousAt.mpr fun s ↦ (hs₂ τ s).continuousAt
  have hx₁_c1 := contDiff_one_x_of_deriv hcont₁ hx₁_d
  have hx₂_c1 := contDiff_one_x_of_deriv hx₂_cont hx₂_d
  have hval_x : (γ₁ τ).1 = (γ₂ (τ - τ)).1 := by rw [sub_self, hγ₁τ, hγ₂0]
  have hder_x : deriv (fun s ↦ (γ₁ s).1) τ = deriv (fun s ↦ (γ₂ (s - τ)).1) τ := by
    rw [(hx₁_d τ).deriv, (hx₂_d τ).deriv, sub_self, hγ₁τ, hγ₂0]
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ := ODE.contDiff_one_glueTwoPiece hx₁_c1 hx₂_c1 hval_x hder_x
  have hglue_match (pr : ℝ × ℝ → ℝ) :
      ODE.glueTwoPiece τ (fun s ↦ pr (γ₁ s)) (fun s ↦ pr (γ₂ (s - τ))) 0 =
      ODE.glueTwoPiece τ (fun s ↦ pr (γ₁ s)) (fun s ↦ pr (γ₂ (s - τ))) (2 * τ) := by
    rw [ODE.glueTwoPiece_of_lt hτ_pos, ODE.glueTwoPiece_of_ge (by linarith),
      show 2 * τ - τ = τ by ring, hγ₁0, hγ₂τ]
  have hφ₁_der_match : derivWithin φ₁ (Ici 0) 0 = derivWithin φ₁ (Iic (2 * τ)) (2 * τ) := by
    have hd (t : ℝ) {U : Set ℝ} (hU : UniqueDiffWithinAt ℝ U t) :=
      (hφ₁_c1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin hU
    rw [hd 0 (uniqueDiffWithinAt_Ici 0), hd (2 * τ) (uniqueDiffWithinAt_Iic (2 * τ)),
      ODE.deriv_glueTwoPiece hx₁_c1 hx₂_c1 hval_x hder_x, ODE.glueTwoPiece_of_lt hτ_pos,
      ODE.glueTwoPiece_of_ge (by linarith), (hx₁_d 0).deriv, (hx₂_d (2 * τ)).deriv,
      show 2 * τ - τ = τ by ring, hγ₁0, hγ₂τ]
  have hφ₂_cont : Continuous φ₂ := ODE.continuous_glueTwoPiece hy_cont.continuousOn
    (continuous_snd.comp hx₂_cont).continuousOn (by rw [sub_self, hγ₁τ, hγ₂0])
  have hγ_per : Function.Periodic γ (2 * τ) := fun t ↦ by
    dsimp only [γ]; ext <;> dsimp only <;> exact ODE.periodic_periodicExtendIco hP _ t
  have hγ_shift (k : ℤ) (s : ℝ) : γ s = γ (s - (k : ℝ) * (2 * τ)) := by
    have h := hγ_per.int_mul k (s - (k : ℝ) * (2 * τ)); rwa [sub_add_cancel] at h
  have hγ_first {s : ℝ} (hs : s ∈ Icc 0 τ) : γ s = γ₁ s := by
    simp only [γ, ODE.periodicExtendIco_eq_of_mem_Ico hP _ ⟨hs.1, by linarith [hs.2]⟩]
    ext <;> dsimp only [φ₁, φ₂] <;>
      exact ODE.glueTwoPiece_of_le (by rw [sub_self, hγ₁τ, hγ₂0]) hs.2
  have hγ_second {s : ℝ} (hs : s ∈ Icc τ (2 * τ)) : γ s = γ₂ (s - τ) := by
    have hi : s ∈ Icc 0 (2 * τ) := ⟨by linarith [hs.1], hs.2⟩
    dsimp only [γ]; rw [ODE.periodicExtendIco_eq_of_mem_Icc hP (hglue_match Prod.fst) hi,
      ODE.periodicExtendIco_eq_of_mem_Icc hP (hglue_match Prod.snd) hi]
    ext <;> dsimp only [φ₁, φ₂] <;> exact ODE.glueTwoPiece_of_ge hs.1 _ _
  have hseg_L (k : ℤ) (s : ℝ) (hs : s ∈ Icc ((k : ℝ) * (2 * τ)) ((k : ℝ) * (2 * τ) + τ)) :
      γ s = γ₁ (s - (k : ℝ) * (2 * τ)) :=
    (hγ_shift k s).trans (hγ_first ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hseg_R (k : ℤ) (s : ℝ) (hs : s ∈ Icc ((k : ℝ) * (2 * τ) + τ) (((k : ℝ) + 1) * (2 * τ))) :
      γ s = γ₂ (s - ((k : ℝ) * (2 * τ) + τ)) := (hγ_shift k s).trans
    (by rw [hγ_second ⟨by linarith [hs.1], by linarith [hs.2]⟩, ← sub_add_eq_sub_sub])
  have hnd0 : ¬ DifferentiableAt ℝ (fun t ↦ (γ t).2) 0 := by
    have hγ0 : γ 0 = γ₁ 0 := hγ_first ⟨le_rfl, hτ_pos.le⟩
    exact (bimatrix_switch_corner_local hτ_pos (by rw [sub_neg_eq_add, zero_add, hγ₂τ, hγ₁0])
      hγ0 (fun s hs ↦ by rw [hseg_R (-1) s (by push_cast; exact ⟨by linarith [hs.1],
        by linarith [hs.2]⟩), show ((-1 : ℤ) : ℝ) * (2 * τ) + τ = -τ by push_cast; ring])
      (fun _ hs ↦ hγ_first ⟨hs.1, by linarith [hs.2]⟩) (hs₂ (-τ) 0) (hode₁ 0)
      (nonlin_y_deriv_ne (by rw [hγ0]; exact (hmem₁ 0).2)).symm).2.2.2.2
  have hndτ : ¬ DifferentiableAt ℝ (fun t ↦ (γ t).2) τ := by
    have hγτ : γ τ = γ₂ (τ - τ) := hγ_second ⟨le_rfl, by linarith⟩
    exact (bimatrix_switch_corner_local hτ_pos (by rw [sub_self, hγ₁τ, hγ₂0]) hγτ
      (fun _ hs ↦ hγ_first ⟨by linarith [hs.1], hs.2.le⟩)
      (fun _ hs ↦ hγ_second ⟨hs.1, by linarith [hs.2]⟩) (hode₁ τ) (hs₂ τ τ)
      (nonlin_y_deriv_ne (by rw [hγτ, sub_self, hγ₂0]; norm_num))).2.2.2.2
  have hshift_nd (k : ℤ) (t₀ : ℝ) (hnd : ¬ DifferentiableAt ℝ (fun t ↦ (γ t).2) t₀) :
      ¬ DifferentiableAt ℝ (fun t ↦ (γ t).2) ((k : ℝ) * (2 * τ) + t₀) := fun hd ↦ hnd <| by
    have heq : (fun s ↦ (γ ((k : ℝ) * (2 * τ) + s)).2) = fun s ↦ (γ s).2 :=
      funext fun s ↦ by rw [add_comm]; exact congrArg Prod.snd (hγ_per.int_mul k s)
    rw [← heq]; exact hd.comp t₀ (differentiableAt_id.const_add _)
  refine ⟨τ, hτ_pos, hτ_le, γ, by rw [hγ_first ⟨le_rfl, hτ_pos.le⟩, hγ₁0],
    by rw [hγ_first ⟨hτ_pos.le, le_rfl⟩, hγ₁τ],
    (ODE.continuous_periodicExtendIco hP hφ₁_c1.continuous.continuousOn
      (hglue_match Prod.fst)).prodMk
      (ODE.continuous_periodicExtendIco hP hφ₂_cont.continuousOn (hglue_match Prod.snd)),
    hγ_per, ODE.contDiff_one_periodicExtendIco hP hφ₁_c1.contDiffOn (hglue_match Prod.fst)
      hφ₁_der_match,
    fun k t ht ↦ ⟨periodicSwitch_eq_zero_of_mem_firstHalf hP k ht.1.le (by linarith [ht.2]), ?_⟩,
    fun k t ht ↦ ⟨periodicSwitch_eq_one_of_mem_secondHalf hP k (by linarith [ht.1]) ht.2, ?_⟩,
    fun k ↦ ⟨by simpa using hshift_nd k 0 hnd0, hshift_nd k τ hndτ⟩, fun t ↦ ?_⟩
  · have hev : γ =ᶠ[𝓝 t] fun s ↦ γ₁ (s - (k : ℝ) * (2 * τ)) :=
      Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hseg_L k s ⟨hs.1.le, hs.2.le⟩
    rw [hev.eq_of_nhds]; exact (hs₁ ((k : ℝ) * (2 * τ)) t).congr_of_eventuallyEq hev
  · have hev : γ =ᶠ[𝓝 t] fun s ↦ γ₂ (s - ((k : ℝ) * (2 * τ) + τ)) :=
      Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hseg_R k s ⟨hs.1.le, hs.2.le⟩
    rw [hev.eq_of_nhds]; exact (hs₂ ((k : ℝ) * (2 * τ) + τ) t).congr_of_eventuallyEq hev
  · have hr := ODE.sub_floor_div_mul_mem_Ico hP t; rw [hγ_shift ⌊t / (2 * τ)⌋ t]
    set s := t - (⌊t / (2 * τ)⌋ : ℝ) * (2 * τ)
    rcases le_or_gt s τ with hle | hgt
    · rw [hγ_first ⟨hr.1, hle⟩]; exact ⟨hx_Ioo s ⟨hr.1, hle⟩, hy_Icc s ⟨hr.1, hle⟩⟩
    rw [hγ_second ⟨hgt.le, hr.2.le⟩]
    have hst : s - τ ∈ Icc 0 τ := ⟨sub_nonneg.mpr hgt.le, by linarith [hr.2]⟩
    exact ⟨⟨by linarith [(hx_Ioo _ hst).2], by linarith [(hx_Ioo _ hst).1]⟩,
      ⟨by linarith [(hy_Icc _ hst).2], by linarith [(hy_Icc _ hst).1]⟩⟩

/-! ### 5. Section 3.2 Asymmetric 1D Trapping Instantiation -/

/-- Section 3.2 asymmetric 1D periodic trapping between `1 / 4 + ε` and `2 / 3 - δ` under
switching between `\dot x = x (1 - x) (4 x - 1)` and `\dot x = x (1 - x) (3 x - 2)` with
asymmetric dwell times `asymLeftTime ε δ` and `asymRightTime ε δ`. -/
theorem exists_asym_periodic_trapped {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ε + δ < 5 / 12) :
    let t_l := asymLeftTime ε δ
    let t_r := asymRightTime ε δ
    0 < t_l ∧ 0 < t_r ∧
    ∃ x : ℝ → ℝ,
      x 0 = 1 / 4 + ε ∧
      (∀ k : ℤ, x ((k : ℝ) * (t_l + t_r) + t_l) = 2 / 3 - δ) ∧
      Continuous x ∧ Function.Periodic x (t_l + t_r) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_l + t_r)) ((k : ℝ) * (t_l + t_r) + t_l),
        twoPhaseSwitch t_l t_r t = 0 ∧ HasDerivAt x (oneDimReplicatorVec 4 1 (x t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_l + t_r) + t_l) (((k : ℝ) + 1) * (t_l + t_r)),
        twoPhaseSwitch t_l t_r t = 1 ∧ HasDerivAt x (oneDimReplicatorVec 3 2 (x t)) t) ∧
      (∀ t : ℝ, (1 / 4 + ε ≤ x t ∧ x t ≤ 2 / 3 - δ) ∧ x t ∈ Ioo (1 / 4 : ℝ) (2 / 3)) := by
  intro t_l t_r
  have hL := transitTimeLeft_eq_sub_and_pos (a₁ := 4) (b₁ := 1) (a₂ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε hδ (by linarith)
  have hR := transitTimeRight_eq_sub_and_pos (a₁ := 4) (b₁ := 1) (a₂ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε hδ (by linarith)
  have hm := exists_periodic_trapped_from_left (a₁ := 4) (b₁ := 1) (a₂ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε hδ (by linarith)
  dsimp only at hm; rw [transitTimeLeft_asym] at hL hm; rw [transitTimeRight_asym] at hR hm
  exact ⟨hL.2, hR.2, hm⟩

/-- Section 3.2 asymmetric 1D periodic trapping starting from `x 0 = 2 / 3 - δ` under
`oneDimReplicatorVec 3 2` for time `asymRightTime ε δ`, then switching to `oneDimReplicatorVec 4 1`
for time `asymLeftTime ε δ`. -/
theorem exists_asym_periodic_trapped_from_right {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ε + δ < 5 / 12) :
    let t_l := asymLeftTime ε δ
    let t_r := asymRightTime ε δ
    0 < t_l ∧ 0 < t_r ∧
    ∃ y : ℝ → ℝ,
      y 0 = 2 / 3 - δ ∧
      (∀ k : ℤ, y ((k : ℝ) * (t_r + t_l) + t_r) = 1 / 4 + ε) ∧
      Continuous y ∧ Function.Periodic y (t_r + t_l) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_r + t_l)) ((k : ℝ) * (t_r + t_l) + t_r),
        twoPhaseSwitch t_r t_l t = 0 ∧ HasDerivAt y (oneDimReplicatorVec 3 2 (y t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_r + t_l) + t_r) (((k : ℝ) + 1) * (t_r + t_l)),
        twoPhaseSwitch t_r t_l t = 1 ∧ HasDerivAt y (oneDimReplicatorVec 4 1 (y t)) t) ∧
      (∀ t : ℝ, (1 / 4 + ε ≤ y t ∧ y t ≤ 2 / 3 - δ) ∧ y t ∈ Ioo (1 / 4 : ℝ) (2 / 3)) := by
  intro t_l t_r
  have hL := transitTimeLeft_eq_sub_and_pos (a₁ := 4) (b₁ := 1) (a₂ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε hδ (by linarith)
  have hR := transitTimeRight_eq_sub_and_pos (a₁ := 4) (b₁ := 1) (a₂ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε hδ (by linarith)
  have hm := exists_periodic_trapped_from_right (a₁ := 4) (b₁ := 1) (a₂ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε hδ (by linarith)
  dsimp only at hm; rw [transitTimeLeft_asym] at hL hm; rw [transitTimeRight_asym] at hR hm
  exact ⟨hL.2, hR.2, hm⟩

/-- Concrete Section 3.2 asymmetric trapping instance at `ε = 1 / 12`, `δ = 1 / 6`, with strictly
unequal dwell times `(5 / 3) * Real.log 2 ≠ (1 / 2) * Real.log (27 / 4)` and trapping in
`[1 / 3, 1 / 2] ⊂ (1 / 4, 2 / 3)`. -/
theorem exists_asym_periodic_trapped_concrete :
    let t_l := (5 / 3 : ℝ) * Real.log 2
    let t_r := (1 / 2 : ℝ) * Real.log (27 / 4)
    0 < t_l ∧ 0 < t_r ∧ t_l ≠ t_r ∧
    ∃ x : ℝ → ℝ,
      x 0 = 1 / 3 ∧
      (∀ k : ℤ, x ((k : ℝ) * (t_l + t_r) + t_l) = 1 / 2) ∧
      Continuous x ∧ Function.Periodic x (t_l + t_r) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_l + t_r)) ((k : ℝ) * (t_l + t_r) + t_l),
        twoPhaseSwitch t_l t_r t = 0 ∧ HasDerivAt x (oneDimReplicatorVec 4 1 (x t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_l + t_r) + t_l) (((k : ℝ) + 1) * (t_l + t_r)),
        twoPhaseSwitch t_l t_r t = 1 ∧ HasDerivAt x (oneDimReplicatorVec 3 2 (x t)) t) ∧
      (∀ t : ℝ, (1 / 3 ≤ x t ∧ x t ≤ 1 / 2) ∧ x t ∈ Ioo (1 / 4 : ℝ) (2 / 3)) := by
  have h := exists_asym_periodic_trapped (ε := 1 / 12) (δ := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  have hne := asymLeftTime_ne_asymRightTime_concrete; dsimp only at h
  rw [asymLeftTime_concrete, asymRightTime_concrete] at h hne
  rw [show (1 / 4 + 1 / 12 : ℝ) = 1 / 3 by norm_num,
    show (2 / 3 - 1 / 6 : ℝ) = 1 / 2 by norm_num] at h
  exact ⟨h.1, h.2.1, hne, h.2.2⟩

/-! ### 6. Concrete `Matrix (Fin 2) (Fin 2) ℝ` Joint Non-Vacuity Witnesses -/

/-- Concrete `Matrix (Fin 2) (Fin 2) ℝ` witnesses jointly satisfying all phase-portrait and
two-saddle configuration regimes: coordination saddle, oscillatory center (linearized center and
nonlinear Lyapunov stability), left-right, up-down, shared-manifold, and mixed configurations. -/
theorem joint_nonvacuity_matrix_witnesses :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
     let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
     0 < payoffDiffA A ∧ 0 < payoffDiffB B ∧
       coexistY A ∈ Ioo (0 : ℝ) 1 ∧ coexistX B ∈ Ioo (0 : ℝ) 1 ∧
       ODE.IsLocallyAsymptoticallyStable (bimatrixReplicatorVec A B) (0, 0) ∧
       ODE.IsLocallyAsymptoticallyStable (bimatrixReplicatorVec A B) (1, 1) ∧
       ¬ ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (coexistX B, coexistY A)) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
     let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
     coexistY A ∈ Ioo (0 : ℝ) 1 ∧ coexistX B ∈ Ioo (0 : ℝ) 1 ∧
       payoffDiffA A < 0 ∧ 0 < payoffDiffB B ∧
       ODE.IsLyapunovStable (bimatrixReplicatorVec A B) (coexistX B, coexistY A) ∧
       ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
         HasFDerivAt (bimatrixReplicatorVec A B) (ODE.prodMatrixCLM M)
           (coexistX B, coexistY A) ∧ M.trace = 0 ∧ 0 < M.det) ∧
    (IsLeftRightConfig (coexistX nonlinB₁, coexistY nonlinA)
        (eigSlope (saddleAlpha nonlinA nonlinB₁) (saddleBeta nonlinA nonlinB₁))
        (coexistX nonlinB₂, coexistY nonlinA)
        (eigSlope (saddleAlpha nonlinA nonlinB₂) (saddleBeta nonlinA nonlinB₂))) ∧
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
     let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]
     let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
     IsUpDownConfig (coexistX B, coexistY A₁)
       (eigSlope (saddleAlpha A₁ B) (saddleBeta A₁ B))
       (coexistX B, coexistY A₂)
       (eigSlope (saddleAlpha A₂ B) (saddleBeta A₂ B))) ∧
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
     let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
     let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
     let B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
     IsSharedManifoldConfig (coexistX B₁, coexistY A₁)
       (eigSlope (saddleAlpha A₁ B₁) (saddleBeta A₁ B₁))
       (coexistX B₂, coexistY A₂)
       (eigSlope (saddleAlpha A₂ B₂) (saddleBeta A₂ B₂))) ∧
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 4]
     let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
     let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
     let B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 12]
     IsMixedConfig (coexistX B₁, coexistY A₁)
       (eigSlope (saddleAlpha A₁ B₁) (saddleBeta A₁ B₁))
       (coexistX B₂, coexistY A₂)
       (eigSlope (saddleAlpha A₂ B₂) (saddleBeta A₂ B₂))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hpA, _, hcA, hpB1, _, hcB1, _⟩ := nonlin_params (0, 0)
    have hc := bimatrix_coordination_stability (A := nonlinA) (B := nonlinB₁) (by linarith)
      (by linarith) (by rw [hcA]; norm_num) (by rw [hcB1]; norm_num)
    exact ⟨by rw [← nonlinA_def, hpA]; norm_num, by rw [← nonlinB₁_def, hpB1]; norm_num,
      by rw [← nonlinA_def, hcA]; norm_num, by rw [← nonlinB₁_def, hcB1]; norm_num,
      hc.1, hc.2.1, hc.2.2.2.2⟩
  · intro A B
    have h : coexistY A ∈ Ioo (0 : ℝ) 1 ∧ coexistX B ∈ Ioo (0 : ℝ) 1 ∧
        payoffDiffA A < 0 ∧ 0 < payoffDiffB B := by
      rw [coexistY_def, coexistX_def, payoffDiffA_def, payoffThreshA_def,
        payoffDiffB_def, payoffThreshB_def]; norm_num [A, B]
    have hlin := oscillatory_coexist_linear_center h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, oscillatory_coexist_isLyapunovStable
      h.1 h.2.1 h.2.2.1 h.2.2.2, _, hlin.1, hlin.2.1, hlin.2.2.2.1⟩
  · rcases nonlin_params (0, 0) with ⟨_, _, hcA, _, _, hcB1, _, _, hcB2, _, _, a1, b1, a2, b2, h⟩
    rwa [hcA, hcB1, hcB2, a1, b1, a2, b2]
  all_goals dsimp only; simp only [isUpDownConfig_iff, isSharedManifoldConfig_iff,
    isMixedConfig_iff, eigSlope_apply, saddleAlpha_apply, saddleBeta_apply, coexistX_def,
    coexistY_def, payoffDiffA_def, payoffThreshA_def, payoffDiffB_def, payoffThreshB_def]
  all_goals norm_num [show Real.sqrt 4 = 2 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]

end Papers.arxiv_2208_13306
