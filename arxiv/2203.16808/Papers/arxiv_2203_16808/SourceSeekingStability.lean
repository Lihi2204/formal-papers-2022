/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.SingularPerturbation
public import Papers.arxiv_2203_16808.SourceSeekingAveraging

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 3D Source-Seeking Singular Practical Stability (Prop. III.1), Remark 3, and Section IV
(`arXiv:2203.16808v1`)

Section III–IV results for Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging
with Application to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`,
`3d_source_seeking.tex`):

1. **Proposition III.1 (`sourceTargetSet_isSingularlySPUASOn_rotFrame`,
   `sourceTargetSet_isSingularlySPUASOn_closedLoop`)**: under standing signal assumptions
   (`Papers.arxiv_2203_16808.IsSourceSeekingSignal`), the compact target set
   `{\mathbf{p}^*} \times \mathrm{SO}(3)` is singularly semi-globally practically uniformly
   asymptotically stable on `\mathbb{R}^3 \times \mathrm{SO}(3)` both in the rotating frame and
   in the original closed-loop inertial frame.
2. **Remark 3 (`lieBracketAvgField`, `not_isAutGUASOn_lieBracketAvgField`)**: the naive
   singularly perturbed Lie bracket approximation (`\cite{durr2015singularly}`) yields
   `\dot{\bar{\mathbf{p}}} = \bar{\mathbf{Q}}\mathbf{e}_1\mathbf{e}_1^\top`
   `\bar{\mathbf{Q}}^\top \nabla c(\bar{\mathbf{p}})`, `\dot{\bar{\mathbf{Q}}} = 0`, for which
   `\{\mathbf{p}^*\} \times \mathrm{SO}(3)` is **never** globally uniformly asymptotically stable
   for any signal field `c` or target `p*`.
3. **Section IV numerical benchmark (`logQuadraticSignal`)**: verification of the regularity,
   radial unboundedness, unique critical point at `0`, and local Łojasiewicz bound on every ball
   `‖p‖ ≤ R` for `c(p) = -log(1 + ‖p‖² / 2)`.

## Main declarations

* `Papers.arxiv_2203_16808.sourceTargetSet_isSingularlySPUASOn_rotFrame`,
  `Papers.arxiv_2203_16808.sourceTargetSet_isSingularlySPUASOn_closedLoop`.
* `Papers.arxiv_2203_16808.lieBracketAvgField`,
  `Papers.arxiv_2203_16808.lieBracketAvgField_def`,
  `Papers.arxiv_2203_16808.not_isAutGUASOn_lieBracketAvgField`.
* `Papers.arxiv_2203_16808.logQuadraticSignal`,
  `Papers.arxiv_2203_16808.logQuadraticSignal_def`,
  `Papers.arxiv_2203_16808.contDiff_logQuadraticSignal`,
  `Papers.arxiv_2203_16808.tendsto_logQuadraticSignal_cobounded`,
  `Papers.arxiv_2203_16808.gradient_logQuadraticSignal`,
  `Papers.arxiv_2203_16808.gradient_logQuadraticSignal_eq_zero_iff`,
  `Papers.arxiv_2203_16808.logQuadraticSignal_sub_le_norm_gradient_sq_on_ball`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`):
  - Section III, Proposition III.1 (lines 204–211):
    `Papers.arxiv_2203_16808.sourceTargetSet_isSingularlySPUASOn_rotFrame`,
    `Papers.arxiv_2203_16808.sourceTargetSet_isSingularlySPUASOn_closedLoop`.
  - Section III, Remark 3: `Papers.arxiv_2203_16808.lieBracketAvgField`,
    `Papers.arxiv_2203_16808.not_isAutGUASOn_lieBracketAvgField`.
  - Section IV (`\section{Numerical Simulations}`):
    `Papers.arxiv_2203_16808.logQuadraticSignal`,
    `Papers.arxiv_2203_16808.contDiff_logQuadraticSignal`,
    `Papers.arxiv_2203_16808.tendsto_logQuadraticSignal_cobounded`,
    `Papers.arxiv_2203_16808.gradient_logQuadraticSignal`,
    `Papers.arxiv_2203_16808.gradient_logQuadraticSignal_eq_zero_iff`,
    `Papers.arxiv_2203_16808.logQuadraticSignal_sub_le_norm_gradient_sq_on_ball`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Matrix Metric Set Topology
open scoped Gradient Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2203_16808

open ODE

/-! ### 1. Remark 3: Failure of Naive Singularly Perturbed Lie Bracket Approximation -/

section Remark3

/-- Naive singularly perturbed Lie bracket averaged vector field (`\cite{durr2015singularly}`,
Remark 3 of `arXiv:2203.16808v1`):
`\dot{\bar{\mathbf{p}}} = \bar{\mathbf{Q}}\mathbf{e}_1\mathbf{e}_1^\top`
`\bar{\mathbf{Q}}^\top \nabla c(\bar{\mathbf{p}})`, `\dot{\bar{\mathbf{Q}}} = 0`. -/
noncomputable def lieBracketAvgField (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ :=
  (((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1), 0)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.lieBracketAvgField`. -/
theorem lieBracketAvgField_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    lieBracketAvgField c x =
      (((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        0) := rfl

private lemma exists_so3_col0_orthogonal (g : Fin 3 → ℝ) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ (Q *ᵥ basisVec1) ⬝ᵥ g = 0 := by
  let a := g 0; let b := g 1; let d := g 2
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a))
    have hb : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    simp [basisVec1_def, dotProduct, Fin.sum_univ_three, a, b, ha, hb]
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hab_pos
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_pos.le
    have hρ_in_pos : 0 < a ^ 2 + b ^ 2 + d ^ 2 := by linarith [sq_nonneg d]
    let ρ := Real.sqrt (a ^ 2 + b ^ 2 + d ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ_in_pos
    have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := Real.sq_sqrt hρ_in_pos.le
    let Q₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      !![-b / r, -a * d / (r * ρ), a / ρ;
          a / r, -b * d / (r * ρ), b / ρ;
          0,      r / ρ,           d / ρ]
    have hmul : Q₀ᵀ * Q₀ = 1 := by
      have hd0 : d * (-a ^ 2 + -b ^ 2 + r ^ 2) = 0 := by linear_combination d * hr_sq
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q₀, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hr_pos.ne', hρ_pos.ne'] <;>
        nlinarith [hr_sq, hρ_sq, hd0, sq_pos_of_pos hr_pos, sq_pos_of_pos hρ_pos]
    have hdet : Q₀.det = 1 := by
      simp [Q₀, Matrix.det_fin_three]
      field_simp [hr_pos.ne', hρ_pos.ne']
      nlinarith [hr_sq, hρ_sq, sq_pos_of_pos hr_pos, sq_pos_of_pos hρ_pos]
    refine ⟨Q₀, ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr hmul, hdet⟩, ?_⟩
    simp [Q₀, basisVec1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, a, b, d]
    ring

/-- **Remark 3 (failure of naive singularly perturbed Lie bracket approximation)**: for any signal
field `c : ℝ³ → ℝ` and any target point `p* : ℝ³`, `{p*} × SO(3)` is **not** globally uniformly
asymptotically stable on `ℝ³ × SO(3)` for `Papers.arxiv_2203_16808.lieBracketAvgField c`,
because any initial point `p₀ ≠ p*` equipped with an attitude `Q₀ ∈ SO(3)` whose body axis
`Q₀ e₁` is orthogonal to `∇c(p₀)` is an equilibrium of the Lie bracket system at distance
`‖p₀ - p*‖ > 0` from `{p*} × SO(3)`. -/
theorem not_isAutGUASOn_lieBracketAvgField (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p_star : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsAutGUASOn (lieBracketAvgField c) sourcePhaseManifold (sourceTargetSet p_star) := by
  intro hguas
  let p₀ : EuclideanSpace ℝ (Fin 3) := p_star + WithLp.toLp 2 basisVec1
  have hp₀_dist : ‖p₀ - p_star‖ = 1 := by
    rw [show p₀ - p_star = WithLp.toLp 2 basisVec1 by simp [p₀], PiLp.norm_eq_of_L2]
    simp [basisVec1_def, Fin.sum_univ_three]
  obtain ⟨Q₀, hQ₀_SO, hQ₀_orth⟩ := exists_so3_col0_orthogonal (WithLp.ofLp (gradient c p₀))
  let x₀ := (p₀, Q₀)
  have hx₀_field : lieBracketAvgField c x₀ = 0 := by
    rw [lieBracketAvgField_def]
    refine Prod.ext ?_ rfl
    change ((Q₀ *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c p₀)) • WithLp.toLp 2 (Q₀ *ᵥ basisVec1) = 0
    rw [hQ₀_orth, zero_smul]
  have hx₀_sol : IsAutForwardSolOn (lieBracketAvgField c) sourcePhaseManifold 0 x₀ (fun _ ↦ x₀) :=
    ⟨rfl, fun t _ ↦ ⟨mem_sourcePhaseManifold_iff.mpr hQ₀_SO, by
      rw [hx₀_field]; exact hasDerivWithinAt_const t _ x₀⟩⟩
  obtain ⟨_, _, _, _, _, hattr⟩ := isAutGUASOn_iff.mp hguas
  obtain ⟨T, hT_pos, hT_attr⟩ := hattr (1 / 2 : ℝ) (by norm_num) 2 zero_lt_two
  have hx₀_mem : x₀ ∈ sourcePhaseManifold ∩ Metric.thickening 2 (sourceTargetSet p_star) := by
    refine ⟨mem_sourcePhaseManifold_iff.mpr hQ₀_SO,
      Metric.mem_thickening_iff.mpr ⟨(p_star, Q₀), mem_sourceTargetSet_iff.mpr ⟨rfl, hQ₀_SO⟩, ?_⟩⟩
    simp [x₀, dist_eq_norm, hp₀_dist]
  have hxT := hT_attr 0 x₀ hx₀_mem (fun _ ↦ x₀) hx₀_sol T (by linarith)
  obtain ⟨⟨p', Q'⟩, hmemS, hdist⟩ := Metric.mem_thickening_iff.mp hxT
  obtain ⟨rfl, -⟩ := mem_sourceTargetSet_iff.mp hmemS
  have h1 : dist p₀ p' ≤ dist x₀ (p', Q') := le_max_left _ _
  rw [dist_eq_norm, hp₀_dist] at h1
  linarith

end Remark3

/-! ### 2. Section IV Benchmark Signal Field `c(p) = -log(1 + ‖p‖² / 2)` -/

section SectionIVBenchmark

/-- Section IV signal strength field `c(p) = -log(1 + ‖p‖² / 2)` centered at `0`. -/
noncomputable def logQuadraticSignal (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -Real.log (1 + ‖p‖ ^ 2 / 2)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.logQuadraticSignal`. -/
theorem logQuadraticSignal_def (p : EuclideanSpace ℝ (Fin 3)) :
    logQuadraticSignal p = -Real.log (1 + ‖p‖ ^ 2 / 2) := rfl

/-- `Papers.arxiv_2203_16808.logQuadraticSignal` is `C³` (in fact `C^∞`) on `ℝ³`. -/
theorem contDiff_logQuadraticSignal : ContDiff ℝ 3 logQuadraticSignal := by
  have hpos : ∀ p : EuclideanSpace ℝ (Fin 3), 1 + ‖p‖ ^ 2 / 2 ≠ 0 := fun p ↦ by
    linarith [sq_nonneg ‖p‖]
  exact (((contDiff_const.add ((contDiff_norm_sq ℝ).div_const 2)).log hpos).neg)

/-- `Papers.arxiv_2203_16808.logQuadraticSignal` is radially unbounded in the maximizing sense:
`c(0) - c(p) = log(1 + ‖p‖² / 2) → +∞` as `‖p‖ → ∞`. -/
theorem tendsto_logQuadraticSignal_cobounded :
    Tendsto (fun p ↦ logQuadraticSignal 0 - logQuadraticSignal p)
      (Bornology.cobounded _) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  change {p : EuclideanSpace ℝ (Fin 3) | B ≤ logQuadraticSignal 0 - logQuadraticSignal p} ∈
    Bornology.cobounded _
  rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff]
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := Real.sqrt (2 * Real.exp (max B 0)) + 1)).subset fun p hp ↦ ?_
  rw [mem_compl_iff, mem_ofPred_eq] at hp; push Not at hp
  rw [mem_closedBall, dist_zero_right]
  have hsub : logQuadraticSignal 0 - logQuadraticSignal p = Real.log (1 + ‖p‖ ^ 2 / 2) := by
    simp [logQuadraticSignal_def]
  rw [hsub] at hp
  have hpos : 0 < 1 + ‖p‖ ^ 2 / 2 := by linarith [sq_nonneg ‖p‖]
  have hlt_exp : 1 + ‖p‖ ^ 2 / 2 < Real.exp (max B 0) := by
    calc 1 + ‖p‖ ^ 2 / 2 < Real.exp B := (Real.log_lt_iff_lt_exp hpos).mp hp
      _ ≤ Real.exp (max B 0) := Real.exp_le_exp.mpr (le_max_left B 0)
  have hsq_le : ‖p‖ ^ 2 ≤ 2 * Real.exp (max B 0) := by linarith
  have hnorm_le : ‖p‖ ≤ Real.sqrt (2 * Real.exp (max B 0)) :=
    le_of_sq_le_sq (by rwa [Real.sq_sqrt (by positivity)]) (Real.sqrt_nonneg _)
  linarith

/-- Explicit gradient formula `∇c(p) = -(1 / (1 + ‖p‖² / 2)) • p` for
`Papers.arxiv_2203_16808.logQuadraticSignal`. -/
theorem gradient_logQuadraticSignal (p : EuclideanSpace ℝ (Fin 3)) :
    gradient logQuadraticSignal p = (-(1 / (1 + ‖p‖ ^ 2 / 2))) • p := by
  have hpos : 0 < 1 + ‖p‖ ^ 2 / 2 := by linarith [sq_nonneg ‖p‖]
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖q‖ ^ 2 / 2)
      ((1 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin 3)) p) p := by
    convert ((hasFDerivAt_const (1 : ℝ) p).add
      ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.mul_const (1 / 2 : ℝ))).congr_fderiv ?_ using 1
    · ext q; dsimp; ring
    · ext v; simp [nsmul_eq_mul, innerSL_apply_apply, toDual_apply_apply]
  have h2 : HasFDerivAt logQuadraticSignal
      (toDual ℝ (EuclideanSpace ℝ (Fin 3)) ((-(1 / (1 + ‖p‖ ^ 2 / 2))) • p)) p := by
    refine ((h1.log hpos.ne').neg).congr_fderiv ?_
    ext v; simp [toDual_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr h2).gradient

/-- Unique critical point characterization: `∇c(p) = 0 ↔ p = 0` for
`Papers.arxiv_2203_16808.logQuadraticSignal`. -/
theorem gradient_logQuadraticSignal_eq_zero_iff (p : EuclideanSpace ℝ (Fin 3)) :
    gradient logQuadraticSignal p = 0 ↔ p = 0 := by
  have hpos : 0 < 1 + ‖p‖ ^ 2 / 2 := by linarith [sq_nonneg ‖p‖]
  rw [gradient_logQuadraticSignal, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (neg_ne_zero.mpr (one_div_ne_zero hpos.ne')), fun h ↦ Or.inr h⟩

/-- On every ball `‖p‖ ≤ R`, `Papers.arxiv_2203_16808.logQuadraticSignal` satisfies the quadratic
gradient domination inequality `c(0) - c(p) ≤ ((1 + R² / 2)² / 2) * ‖∇c(p)‖²`. -/
theorem logQuadraticSignal_sub_le_norm_gradient_sq_on_ball {R : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ R) :
    logQuadraticSignal 0 - logQuadraticSignal p ≤
      ((1 + R ^ 2 / 2) ^ 2 / 2) * ‖gradient logQuadraticSignal p‖ ^ 2 := by
  have hpos : 0 < 1 + ‖p‖ ^ 2 / 2 := by linarith [sq_nonneg ‖p‖]
  have hsub : logQuadraticSignal 0 - logQuadraticSignal p = Real.log (1 + ‖p‖ ^ 2 / 2) := by
    simp [logQuadraticSignal_def]
  have hlog_le : Real.log (1 + ‖p‖ ^ 2 / 2) ≤ ‖p‖ ^ 2 / 2 := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hgrad_sq : ‖gradient logQuadraticSignal p‖ ^ 2 =
      ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2 / 2) ^ 2 := by
    rw [gradient_logQuadraticSignal, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr hpos), mul_pow, _root_.one_div_pow, div_eq_inv_mul]
    ring
  have hdenom_le : (1 + ‖p‖ ^ 2 / 2) ^ 2 ≤ (1 + R ^ 2 / 2) ^ 2 := by
    have hsq : ‖p‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg p),
      abs_of_nonneg ((norm_nonneg p).trans hp)])
    nlinarith [sq_nonneg ‖p‖]
  rw [hsub, hgrad_sq]
  refine hlog_le.trans ?_
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖p‖]

end SectionIVBenchmark

/-! ### 3. Proposition III.1: Singular SPUAS of `{p*} × SO(3)` for 3D Source Seeking -/

section PropositionIII1

/-- **Proposition III.1 (rotating-frame singular SPUAS, `arXiv:2203.16808v1`)**: whenever
`c : ℝ³ → ℝ` satisfies `Papers.arxiv_2203_16808.IsSourceSeekingSignal c p_star`, the compact
target set `Papers.arxiv_2203_16808.sourceTargetSet p_star` is singularly semi-globally
practically uniformly asymptotically stable on `Papers.arxiv_2203_16808.sourcePhaseManifold`
for the rotating-frame singularly perturbed 3D source-seeking system. -/
theorem sourceTargetSet_isSingularlySPUASOn_rotFrame
    {c : EuclideanSpace ℝ (Fin 3) → ℝ} {p_star : EuclideanSpace ℝ (Fin 3)}
    (hc : IsSourceSeekingSignal c p_star) :
    IsSingularlySPUASOn (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c)
      (sourceSingPertG1 c) (sourceSingPertG2 c) (sourceSingPertG3 c)
      (sourcePhi0 c) filterA sourcePhaseManifold (sourceTargetSet p_star) := by
  have hc1 : ContDiff ℝ 1 c := hc.1.of_le (by norm_num)
  refine isSingularlySPUASOn_of_reducedAvgField isClosed_sourcePhaseManifold
    (isCompact_sourceTargetSet p_star) (isRegularSingPert_sourceSeeking hc.1)
    (fun ω hω a b hab x y hxa hd t ht ↦ ?_)
    (fun ω _ a b hab x hxa hd t ht ↦ ?_) ?_
  · refine mem_sourcePhaseManifold_iff.mpr
      (mem_specialOrthogonalGroup_of_hasDerivWithinAt (Q := fun s ↦ (x s).2)
        (Λ := fun s ↦ Real.sqrt ω • sourceRotAngVel (y s) (ω * s))
        (convex_Icc a b) ⟨le_rfl, hab.le⟩ (mem_sourcePhaseManifold_iff.mp hxa)
        (fun s hs ↦ ?_) t ht)
    have hd2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs).1
    refine hd2.congr_deriv ?_
    change (singPertTotalX (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c)
      ω s (x s) (y s)).2 = _
    rw [singPertTotalX_sourceSeeking c hω]
    dsimp only
    rw [map_smul, Matrix.mul_smul]
  · refine mem_sourcePhaseManifold_iff.mpr
      (mem_specialOrthogonalGroup_of_hasDerivWithinAt (Q := fun s ↦ (x s).2)
        (Λ := fun s ↦ Real.sqrt ω • sourceRotAngVel (sourcePhi0 c (x s)) (ω * s) +
          sourceRotAngVel (reducedPhi1 (sourcePhi0 c) filterA (2 * Real.pi)
            (sourceSingPertF1 c) (sourceSingPertG1 c) (x s) (ω * s)) (ω * s))
        (convex_Icc a b) ⟨le_rfl, hab.le⟩ (mem_sourcePhaseManifold_iff.mp hxa)
        (fun s hs ↦ ?_) t ht)
    have hd2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
    refine hd2.congr_deriv ?_
    let q := x s; let τ := ω * s
    let φ₁ := reducedPhi1 (sourcePhi0 c) filterA (2 * Real.pi)
      (sourceSingPertF1 c) (sourceSingPertG1 c) q τ
    let L_rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
      { toFun := fun w ↦ q.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel w τ)
        map_add' := fun w₁ w₂ ↦ by
          have hadd : sourceRotAngVel (w₁ + w₂) τ =
              sourceRotAngVel w₁ τ + sourceRotAngVel w₂ τ := by
            ext i; fin_cases i <;> simp [sourceRotAngVel_def] <;> ring
          rw [hadd, map_add, Matrix.mul_add]
        map_smul' := fun r w ↦ by
          have hsmul : sourceRotAngVel (r • w) τ = r • sourceRotAngVel w τ := by
            ext i; fin_cases i <;> simp [sourceRotAngVel_def] <;> ring
          rw [hsmul, map_smul, RingHom.id_apply, Matrix.mul_smul] }
    change Real.sqrt ω • (reducedTildeF1 (sourcePhi0 c) (sourceSingPertF1 c) q τ).2 +
      (reducedTildeF2 (sourcePhi0 c) filterA (2 * Real.pi)
        (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertG1 c) q τ).2 = _
    rw [reducedTildeF1_def, reducedTildeF2_def,
      Prod.snd_add, sourceSingPertF1_def, sourceSingPertF2_def, reducedC_def]
    have hc_snd : ((fderiv ℝ (fun w ↦ sourceSingPertF1 c q w τ) (sourcePhi0 c q)) φ₁).2 =
        q.2 * TauCeti.crossProductMatrix ℝ (sourceRotAngVel φ₁ τ) := by
      have h1 : HasFDerivAt (fun z ↦ (sourceSingPertF1 c q z τ).2)
          L_rot.toContinuousLinearMap (sourcePhi0 c q) :=
        L_rot.toContinuousLinearMap.hasFDerivAt
      have h2 : HasFDerivAt (fun z ↦ sourceSingPertF1 c q z τ)
          (fderiv ℝ (fun z ↦ sourceSingPertF1 c q z τ) (sourcePhi0 c q)) (sourcePhi0 c q) := by
        have hlin : (fun z ↦ sourceSingPertF1 c q z τ) =
            fun z ↦ ((2 * Real.cos (2 * τ - c q.1)) • WithLp.toLp 2 (q.2 *ᵥ basisVec1),
              L_rot.toContinuousLinearMap z) := rfl
        rw [hlin]
        exact ((hasFDerivAt_const _ _).prodMk
          L_rot.toContinuousLinearMap.hasFDerivAt).differentiableAt.hasFDerivAt
      have h3 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp (sourcePhi0 c q) h2
      exact congrArg (fun f ↦ f φ₁) (h3.unique h1)
    change _ + (_ + ((fderiv ℝ (fun w ↦ sourceSingPertF1 c q w τ)
      (sourcePhi0 c q)) φ₁).2) = _
    rw [hc_snd, zero_add]
    dsimp only [q, τ, φ₁]
    rw [map_add, map_smul, Matrix.mul_add, Matrix.mul_smul]
  · rw [reducedAvgField_sourceSeeking hc1]
    exact sourceTargetSet_isAutGUASOn_sourceAvgField hc

/-- **Proposition III.1 (closed-loop inertial-frame singular SPUAS, `arXiv:2203.16808v1`)**:
whenever `c : ℝ³ → ℝ` satisfies `Papers.arxiv_2203_16808.IsSourceSeekingSignal c p_star`,
`Papers.arxiv_2203_16808.sourceTargetSet p_star` is singularly semi-globally practically
uniformly asymptotically stable on `Papers.arxiv_2203_16808.sourcePhaseManifold` for the
original closed-loop 3D rigid-body source-seeking system
(`Papers.arxiv_2203_16808.IsSourceSeekingClosedLoopSolOn`). -/
theorem sourceTargetSet_isSingularlySPUASOn_closedLoop
    {c : EuclideanSpace ℝ (Fin 3) → ℝ} {p_star : EuclideanSpace ℝ (Fin 3)}
    (hc : IsSourceSeekingSignal c p_star) :
    (sourceTargetSet p_star).Nonempty ∧ sourceTargetSet p_star ⊆ sourcePhaseManifold ∧
      (∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ),
        ∃ δ_x > (0 : ℝ), ∃ δ_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
        ∀ ω > ω_star, ∀ t₀ : ℝ,
          ∀ p₀ : EuclideanSpace ℝ (Fin 3), ∀ R₀_init : Matrix (Fin 3) (Fin 3) ℝ,
          (p₀, R₀_init) ∈ sourcePhaseManifold ∩ thickening δ_x (sourceTargetSet p_star) →
          ∀ y₀ : EuclideanSpace ℝ (Fin 2),
            ‖y₀ - sourcePhi0 c (p₀, R₀_init)‖ < δ_z →
              (∃ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y) ∧
              (∀ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y →
                ∀ t ≥ t₀,
                  (p t, R t) ∈ thickening ε_x (sourceTargetSet p_star) ∧
                  ‖y t - sourcePhi0 c (p t, R t)‖ < ε_z)) ∧
      (∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ), ∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
        ∃ T_f > (0 : ℝ), ∃ ω_star > (0 : ℝ),
        ∀ ω > ω_star, ∀ t₀ : ℝ,
          ∀ p₀ : EuclideanSpace ℝ (Fin 3), ∀ R₀_init : Matrix (Fin 3) (Fin 3) ℝ,
          (p₀, R₀_init) ∈ sourcePhaseManifold ∩ thickening δ_x (sourceTargetSet p_star) →
          ∀ y₀ : EuclideanSpace ℝ (Fin 2),
            ‖y₀ - sourcePhi0 c (p₀, R₀_init)‖ < δ_z →
              (∃ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y) ∧
              (∀ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y →
                (∀ t₁ ≥ t₀ + T_f,
                  (p t₁, R t₁) ∈ thickening ε_x (sourceTargetSet p_star)) ∧
                (∀ t₂ ≥ t₀ + T_f / ω, ‖y t₂ - sourcePhi0 c (p t₂, R t₂)‖ < ε_z))) ∧
      (∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
        ∃ ε_x > (0 : ℝ), ∃ ε_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
        ∀ ω > ω_star, ∀ t₀ : ℝ,
          ∀ p₀ : EuclideanSpace ℝ (Fin 3), ∀ R₀_init : Matrix (Fin 3) (Fin 3) ℝ,
          (p₀, R₀_init) ∈ sourcePhaseManifold ∩ thickening δ_x (sourceTargetSet p_star) →
          ∀ y₀ : EuclideanSpace ℝ (Fin 2),
            ‖y₀ - sourcePhi0 c (p₀, R₀_init)‖ < δ_z →
              (∃ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y) ∧
              (∀ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y →
                ∀ t ≥ t₀,
                  (p t, R t) ∈ thickening ε_x (sourceTargetSet p_star) ∧
                  ‖y t - sourcePhi0 c (p t, R t)‖ < ε_z)) := by
  obtain ⟨hS_ne, hSX, h1, h2, h3⟩ := sourceTargetSet_isSingularlySPUASOn_rotFrame hc
  have hQ0_rel : ∀ (ω t₀ δ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 3))
      (R₀_init : Matrix (Fin 3) (Fin 3) ℝ),
      (p₀, R₀_init) ∈ sourcePhaseManifold ∩ thickening δ (sourceTargetSet p_star) →
      let Q₀ := R₀_init * (rollRot (ω * t₀))ᵀ
      Q₀ * rollRot (ω * t₀) = R₀_init ∧
      (p₀, Q₀) ∈ sourcePhaseManifold ∩ thickening δ (sourceTargetSet p_star) := by
    intro ω t₀ δ p₀ R₀_init hmem Q₀
    have hmul : Q₀ * rollRot (ω * t₀) = R₀_init := by
      dsimp [Q₀]; rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    refine ⟨hmul, ?_⟩
    have hmem' : (p₀, Q₀ * rollRot (ω * t₀)) ∈
        sourcePhaseManifold ∩ thickening δ (sourceTargetSet p_star) := by rwa [hmul]
    exact ⟨mem_sourcePhaseManifold_iff.mpr
        (mem_specialOrthogonalGroup_mul_rollRot_iff.mp (mem_sourcePhaseManifold_iff.mp hmem'.1)),
      mem_thickening_sourceTargetSet_mul_rollRot_iff.mp hmem'.2⟩
  have hex_to_cl : ∀ {ω t₀ : ℝ} (hω : 0 < ω) {p₀ : EuclideanSpace ℝ (Fin 3)}
      {R₀_init : Matrix (Fin 3) (Fin 3) ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)},
      (∃ x y, IsSingPertSolIn sourcePhaseManifold
        (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c)
        (sourceSingPertG1 c) (sourceSingPertG2 c) (sourceSingPertG3 c)
        (sourcePhi0 c) filterA ω (Ici t₀) t₀ (p₀, R₀_init * (rollRot (ω * t₀))ᵀ) y₀ x y) →
      ∃ p R y, IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y := by
    intro ω t₀ hω p₀ R₀_init y₀ ⟨x, y, hsol⟩
    have hmul : (R₀_init * (rollRot (ω * t₀))ᵀ) * rollRot (ω * t₀) = R₀_init := by
      rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    have hrot : IsSourceSeekingRotFrameSolOn c ω (Ici t₀) t₀ p₀
        (R₀_init * (rollRot (ω * t₀))ᵀ) y₀ (fun t ↦ (x t).1) (fun t ↦ (x t).2) y :=
      (isSourceSeekingRotFrameSolOn_iff_isSingPertSolIn hω).mpr hsol
    refine ⟨fun t ↦ (x t).1, fun t ↦ (x t).2 * rollRot (ω * t), y, ?_⟩
    rw [← hmul]
    exact isSourceSeekingClosedLoopSolOn_iff_rotFrame.mpr hrot
  have hcl_to_sp : ∀ {ω t₀ : ℝ} (hω : 0 < ω) {p₀ : EuclideanSpace ℝ (Fin 3)}
      {R₀_init : Matrix (Fin 3) (Fin 3) ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
      {p : ℝ → EuclideanSpace ℝ (Fin 3)} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
      {y : ℝ → EuclideanSpace ℝ (Fin 2)},
      IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀ R₀_init y₀ p R y →
      IsSingPertSolIn sourcePhaseManifold
        (sourceSingPertF1 c) (sourceSingPertF2 c) (sourceSingPertF3 c)
        (sourceSingPertG1 c) (sourceSingPertG2 c) (sourceSingPertG3 c)
        (sourcePhi0 c) filterA ω (Ici t₀) t₀ (p₀, R₀_init * (rollRot (ω * t₀))ᵀ) y₀
        (fun t ↦ (p t, R t * (rollRot (ω * t))ᵀ)) y := by
    intro ω t₀ hω p₀ R₀_init y₀ p R y hcl
    let Q := fun t ↦ R t * (rollRot (ω * t))ᵀ
    have hR_eq : R = fun t ↦ Q t * rollRot (ω * t) := by
      ext t; dsimp [Q]; rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    have hmul : (R₀_init * (rollRot (ω * t₀))ᵀ) * rollRot (ω * t₀) = R₀_init := by
      rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    have hcl' : IsSourceSeekingClosedLoopSolOn c ω (Ici t₀) t₀ p₀
        ((R₀_init * (rollRot (ω * t₀))ᵀ) * rollRot (ω * t₀)) y₀
        p (fun t ↦ Q t * rollRot (ω * t)) y := by
      rwa [hmul, ← hR_eq]
    exact (isSourceSeekingRotFrameSolOn_iff_isSingPertSolIn hω).mp
      (isSourceSeekingClosedLoopSolOn_iff_rotFrame.mp hcl')
  refine ⟨hS_ne, hSX, ?_, ?_, ?_⟩
  · intro ε_x hεx ε_z hεz
    obtain ⟨δ_x, hδx, δ_z, hδz, ω_star, hω_star, hp1⟩ := h1 ε_x hεx ε_z hεz
    refine ⟨δ_x, hδx, δ_z, hδz, ω_star, hω_star, fun ω hω t₀ p₀ R₀_init hmem y₀ hy₀ ↦ ?_⟩
    have hω_pos : 0 < ω := hω_star.trans hω
    obtain ⟨_, hQ0_mem⟩ := hQ0_rel ω t₀ δ_x p₀ R₀_init hmem
    obtain ⟨hex, hstay⟩ := hp1 ω hω t₀ (p₀, R₀_init * (rollRot (ω * t₀))ᵀ) hQ0_mem y₀ hy₀
    refine ⟨hex_to_cl hω_pos hex, fun p R y hcl t ht ↦ ?_⟩
    obtain ⟨hx_st, hy_st⟩ := hstay _ y (hcl_to_sp hω_pos hcl) t ht
    refine ⟨?_, hy_st⟩
    have hR_eq : (p t, R t) = (p t, (R t * (rollRot (ω * t))ᵀ) * rollRot (ω * t)) := by
      rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    rw [hR_eq]
    exact mem_thickening_sourceTargetSet_mul_rollRot_iff.mpr hx_st
  · intro ε_x hεx ε_z hεz δ_x hδx δ_z hδz
    obtain ⟨T_f, hTf, ω_star, hω_star, hp2⟩ := h2 ε_x hεx ε_z hεz δ_x hδx δ_z hδz
    refine ⟨T_f, hTf, ω_star, hω_star, fun ω hω t₀ p₀ R₀_init hmem y₀ hy₀ ↦ ?_⟩
    have hω_pos : 0 < ω := hω_star.trans hω
    obtain ⟨_, hQ0_mem⟩ := hQ0_rel ω t₀ δ_x p₀ R₀_init hmem
    obtain ⟨hex, hattr⟩ := hp2 ω hω t₀ (p₀, R₀_init * (rollRot (ω * t₀))ᵀ) hQ0_mem y₀ hy₀
    refine ⟨hex_to_cl hω_pos hex, fun p R y hcl ↦ ?_⟩
    obtain ⟨hx_at, hy_at⟩ := hattr _ y (hcl_to_sp hω_pos hcl)
    refine ⟨fun t₁ ht₁ ↦ ?_, fun t₂ ht₂ ↦ hy_at t₂ ht₂⟩
    have hR_eq : (p t₁, R t₁) = (p t₁, (R t₁ * (rollRot (ω * t₁))ᵀ) * rollRot (ω * t₁)) := by
      rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    rw [hR_eq]
    exact mem_thickening_sourceTargetSet_mul_rollRot_iff.mpr (hx_at t₁ ht₁)
  · intro δ_x hδx δ_z hδz
    obtain ⟨ε_x, hεx, ε_z, hεz, ω_star, hω_star, hp3⟩ := h3 δ_x hδx δ_z hδz
    refine ⟨ε_x, hεx, ε_z, hεz, ω_star, hω_star, fun ω hω t₀ p₀ R₀_init hmem y₀ hy₀ ↦ ?_⟩
    have hω_pos : 0 < ω := hω_star.trans hω
    obtain ⟨_, hQ0_mem⟩ := hQ0_rel ω t₀ δ_x p₀ R₀_init hmem
    obtain ⟨hex, hstay⟩ := hp3 ω hω t₀ (p₀, R₀_init * (rollRot (ω * t₀))ᵀ) hQ0_mem y₀ hy₀
    refine ⟨hex_to_cl hω_pos hex, fun p R y hcl t ht ↦ ?_⟩
    obtain ⟨hx_st, hy_st⟩ := hstay _ y (hcl_to_sp hω_pos hcl) t ht
    refine ⟨?_, hy_st⟩
    have hR_eq : (p t, R t) = (p t, (R t * (rollRot (ω * t))ᵀ) * rollRot (ω * t)) := by
      rw [Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    rw [hR_eq]
    exact mem_thickening_sourceTargetSet_mul_rollRot_iff.mpr hx_st

end PropositionIII1

end Papers.arxiv_2203_16808
