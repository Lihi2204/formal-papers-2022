/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14480.DifferentiableReg

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Numerical Simulation Models for Critical Point Regularization (`arxiv-2207.14480`)

Formalization of the analytical and algebraic properties underlying the numerical toy problems in
Section 5 of Obmann–Haltmeier, *Convergence analysis of critical point
regularization with non-convex regularizers* (`arXiv:2207.14480`):

1. **Quartic double-well scalar potential `quarticDoubleWell ρ β`**: derivative formula,
   differentiability, continuity, quadratic lower bound `(β / 2) * t ^ 2 ≤ quarticDoubleWell ρ β t`,
   relative subdifferentiability bound via `exists_bound_fderiv_mem_relSubdiff_quartic`,
   non-convexity at `(ρ, β) = (2, 1 / 10)`, and three distinct critical points separated by
   Intermediate Value Theorem (`(-2, 0)`, `(0, 1)`, `(19 / 10, 2)`), with strict value increase
   over `-1` on `[19 / 10, 2]`.
2. **Separable Euclidean regularizer `quarticDoubleWellReg N ρ β`**: gradient map
   `quarticDoubleWellGrad N ρ β`, Fréchet differentiability, gradient continuity, relative
   subdifferentiability, non-convexity for `N ≥ 1`, and verification of `CriticalPointRegCond` for
   arbitrary continuous linear forward operators on `EuclideanSpace ℝ (Fin N)`.
3. **Cumulative sum operator `cumsumOp N`**: injectivity, surjectivity, bijectivity, trivial kernel,
   singleton solution set, and full norm convergence of both `φ`-critical and classical inexact
   critical point sequences to `xTrue`.
4. **Inpainting operator `inpaintingOp mask`**: kernel and orthogonal-complement characterizations,
   normality of weak cluster points via `lemma_convergence` (vanishing derivative on masked
   coordinates), a general non-`R`-minimizing stationary-limit witness for any mask with a dropped
   coordinate, and concrete `N = 512` specializations on the Section 5 test signal.

## Main declarations

* `Papers.arxiv_2207_14480.quarticDoubleWellDeriv`,
  `Papers.arxiv_2207_14480.hasDerivAt_quarticDoubleWell`,
  `Papers.arxiv_2207_14480.continuous_quarticDoubleWell`,
  `Papers.arxiv_2207_14480.continuous_quarticDoubleWellDeriv`,
  `Papers.arxiv_2207_14480.quarticDoubleWell_lower_bound`,
  `Papers.arxiv_2207_14480.exists_bound_deriv_mem_relSubdiff_quarticDoubleWell`,
  `Papers.arxiv_2207_14480.quarticDoubleWellScalarBound`,
  `Papers.arxiv_2207_14480.not_convexOn_quarticDoubleWell`,
  `Papers.arxiv_2207_14480.exists_three_critPoints_quarticDoubleWell`.
* `Papers.arxiv_2207_14480.quarticDoubleWellReg`,
  `Papers.arxiv_2207_14480.quarticDoubleWellGrad`,
  `Papers.arxiv_2207_14480.hasFDerivAt_quarticDoubleWellReg`,
  `Papers.arxiv_2207_14480.continuous_quarticDoubleWellGrad`,
  `Papers.arxiv_2207_14480.quarticDoubleWellRegBound`,
  `Papers.arxiv_2207_14480.quarticDoubleWellGrad_mem_relSubdiff`,
  `Papers.arxiv_2207_14480.exists_bound_grad_mem_relSubdiff_quarticDoubleWellReg`,
  `Papers.arxiv_2207_14480.criticalPointRegCond_quarticDoubleWell_of_isRelSubdiff`,
  `Papers.arxiv_2207_14480.criticalPointRegCond_quarticDoubleWell`,
  `Papers.arxiv_2207_14480.not_convexOn_quarticDoubleWellReg`.
* `Papers.arxiv_2207_14480.cumsumOp_injective`,
  `Papers.arxiv_2207_14480.cumsumOp_surjective`,
  `Papers.arxiv_2207_14480.cumsumOp_bijective`,
  `Papers.arxiv_2207_14480.ker_cumsumOp_eq_bot`,
  `Papers.arxiv_2207_14480.solSet_cumsumOp_eq_singleton`,
  `Papers.arxiv_2207_14480.cumsumOp_relCrit_convergence`,
  `Papers.arxiv_2207_14480.cumsumOp_convergence`.
* `Papers.arxiv_2207_14480.mem_ker_inpaintingOp_iff`,
  `Papers.arxiv_2207_14480.orthogonalBilin_ker_inpaintingOp_iff`,
  `Papers.arxiv_2207_14480.inpaintingOp_normality`,
  `Papers.arxiv_2207_14480.inpaintingOp_nonGlobal_limit_witness`,
  `Papers.arxiv_2207_14480.paperSignal512`,
  `Papers.arxiv_2207_14480.inpainting_512_witness`.

## Source correspondence

* `main.tex`: Section 5 (`main.tex:887-945`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Quartic double-well scalar potential -/

section ScalarPotential

/-- Derivative `ψ'_{ρ, β}(t)` of the quartic double-well potential `quarticDoubleWell ρ β`. -/
noncomputable def quarticDoubleWellDeriv (ρ β t : ℝ) : ℝ :=
  2 * (t - ρ) * (t + ρ / 2) ^ 2 + (t - ρ) ^ 2 * (2 * (t + ρ / 2)) + β * t

/-- Definitional unfolding of `Papers.arxiv_2207_14480.quarticDoubleWellDeriv`. -/
theorem quarticDoubleWellDeriv_def (ρ β t : ℝ) :
    quarticDoubleWellDeriv ρ β t =
      2 * (t - ρ) * (t + ρ / 2) ^ 2 + (t - ρ) ^ 2 * (2 * (t + ρ / 2)) + β * t := by
  rw [quarticDoubleWellDeriv]

/-- Pointwise differentiability of `quarticDoubleWell ρ β` with derivative
`quarticDoubleWellDeriv ρ β`. -/
theorem hasDerivAt_quarticDoubleWell (ρ β t : ℝ) :
    HasDerivAt (quarticDoubleWell ρ β) (quarticDoubleWellDeriv ρ β t) t := by
  rw [show quarticDoubleWell ρ β = fun u : ℝ ↦
      (u - ρ) ^ 2 * (u + ρ / 2) ^ 2 + (β / 2) * u ^ 2 from funext (quarticDoubleWell_def ρ β)]
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - ρ) ^ 2) (2 * (t - ρ) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const ρ).pow 2
  have h2 : HasDerivAt (fun u : ℝ ↦ (u + ρ / 2) ^ 2) (2 * (t + ρ / 2) ^ 1 * 1) t :=
    ((hasDerivAt_id t).add_const (ρ / 2)).pow 2
  have hq : HasDerivAt (fun u : ℝ ↦ (β / 2) * u ^ 2) ((β / 2) * (2 * t ^ (2 - 1) * 1)) t :=
    ((hasDerivAt_id t).pow 2).const_mul (β / 2)
  convert (h1.mul h2).add hq using 1
  rw [quarticDoubleWellDeriv_def]
  ring

/-- Continuity of `quarticDoubleWell ρ β` on `ℝ`. -/
theorem continuous_quarticDoubleWell (ρ β : ℝ) : Continuous (quarticDoubleWell ρ β) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_quarticDoubleWell ρ β t).continuousAt

/-- Continuity of `quarticDoubleWellDeriv ρ β` on `ℝ`. -/
theorem continuous_quarticDoubleWellDeriv (ρ β : ℝ) :
    Continuous (quarticDoubleWellDeriv ρ β) := by
  rw [show quarticDoubleWellDeriv ρ β = fun t : ℝ ↦
      2 * (t - ρ) * (t + ρ / 2) ^ 2 + (t - ρ) ^ 2 * (2 * (t + ρ / 2)) + β * t from
    funext (quarticDoubleWellDeriv_def ρ β)]
  fun_prop

/-- Quadratic lower bound `(β / 2) * t ^ 2 ≤ quarticDoubleWell ρ β t` (in particular for
`0 ≤ β`). -/
theorem quarticDoubleWell_lower_bound (ρ β t : ℝ) :
    (β / 2) * t ^ 2 ≤ quarticDoubleWell ρ β t := by
  rw [quarticDoubleWell_def]
  exact le_add_of_nonneg_left (by positivity)

/-- Relative subdifferentiability bound for the scalar quartic double-well potential
`quarticDoubleWell ρ β` when `0 ≤ β`. -/
theorem exists_bound_deriv_mem_relSubdiff_quarticDoubleWell (ρ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ φ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ φ s) ∧
      ∀ t : ℝ, quarticDoubleWellDeriv ρ β t • ContinuousLinearMap.id ℝ ℝ ∈
        relSubdiff (quarticDoubleWell ρ β) φ t := by
  obtain ⟨φ, hφ_nn, hφ_sub⟩ :=
    exists_bound_fderiv_mem_relSubdiff_quartic (-ρ) (ρ / 2) (β / 2) (div_nonneg hβ zero_le_two)
  have heq : (fun u : ℝ ↦ (u + -ρ) ^ 2 * (u + ρ / 2) ^ 2 + (β / 2) * u ^ 2) =
      quarticDoubleWell ρ β := funext fun u ↦ by rw [quarticDoubleWell_def]; ring
  exact ⟨φ, hφ_nn, fun t ↦ by
    have ht := hφ_sub t
    rwa [heq, (hasDerivAt_quarticDoubleWell ρ β t).deriv] at ht⟩

/-- Explicit nonnegative scalar relative-subdifferential bound for `quarticDoubleWell ρ β`. -/
noncomputable def quarticDoubleWellScalarBound (ρ β : ℝ) : ℝ → ℝ := by
  classical
  exact if hβ : 0 ≤ β then
    (exists_bound_deriv_mem_relSubdiff_quarticDoubleWell ρ hβ).choose
  else fun _ ↦ 0

/-- Definitional unfolding of `Papers.arxiv_2207_14480.quarticDoubleWellScalarBound`. -/
theorem quarticDoubleWellScalarBound_def (ρ β : ℝ) :
    quarticDoubleWellScalarBound ρ β = @dite _ (0 ≤ β) (Classical.propDecidable _)
      (fun hβ ↦ (exists_bound_deriv_mem_relSubdiff_quarticDoubleWell ρ hβ).choose)
      (fun _ ↦ fun _ ↦ 0) := by
  unfold quarticDoubleWellScalarBound; rfl

private lemma quarticDoubleWellScalarBound_nonneg (ρ β s : ℝ) :
    0 ≤ quarticDoubleWellScalarBound ρ β s := by
  rw [quarticDoubleWellScalarBound_def]
  split_ifs with hβ
  · exact (exists_bound_deriv_mem_relSubdiff_quarticDoubleWell ρ hβ).choose_spec.1 s
  · exact le_rfl

private lemma quarticDoubleWellDeriv_mem_relSubdiff (ρ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    quarticDoubleWellDeriv ρ β t • ContinuousLinearMap.id ℝ ℝ ∈
      relSubdiff (quarticDoubleWell ρ β) (quarticDoubleWellScalarBound ρ β) t := by
  rw [quarticDoubleWellScalarBound_def, dite_eq_left hβ]
  exact (exists_bound_deriv_mem_relSubdiff_quarticDoubleWell ρ hβ).choose_spec.2 t

/-- Non-convexity of `quarticDoubleWell 2 (1 / 10)` on `ℝ`. -/
theorem not_convexOn_quarticDoubleWell :
    ¬ ConvexOn ℝ Set.univ (quarticDoubleWell 2 (1 / 10)) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, quarticDoubleWell_def] at hmid
  norm_num at hmid

private lemma exists_zero_Ioo_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (ha : f a < 0) (hb : 0 < f b) :
    ∃ t ∈ Set.Ioo a b, f t = 0 := by
  obtain ⟨t, ht_icc, ht_zero⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨t, ⟨lt_of_le_of_ne ht_icc.1 fun h ↦ by subst h; linarith,
    lt_of_le_of_ne ht_icc.2 fun h ↦ by subst h; linarith⟩, ht_zero⟩

private lemma exists_zero_Ioo_of_pos_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (ha : 0 < f a) (hb : f b < 0) :
    ∃ t ∈ Set.Ioo a b, f t = 0 :=
  let ⟨t, ht, h0⟩ := exists_zero_Ioo_of_neg_pos hab hf.neg (neg_lt_zero.mpr ha) (neg_pos.mpr hb)
  ⟨t, ht, neg_eq_zero.mp h0⟩

/-- `quarticDoubleWellDeriv 2 (1 / 10)` vanishes at three distinct points in `(-2, 0)`,
`(0, 1)`, and `(19 / 10, 2)`, and every point of `[19 / 10, 2]` has strictly larger potential
value than `-1`. -/
theorem exists_three_critPoints_quarticDoubleWell :
    ∃ t₁ ∈ Set.Ioo (-2 : ℝ) 0, ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ t₃ ∈ Set.Ioo (19 / 10 : ℝ) 2,
      t₁ ≠ t₂ ∧ t₂ ≠ t₃ ∧ t₁ ≠ t₃ ∧
      quarticDoubleWellDeriv 2 (1 / 10) t₁ = 0 ∧
      quarticDoubleWellDeriv 2 (1 / 10) t₂ = 0 ∧
      quarticDoubleWellDeriv 2 (1 / 10) t₃ = 0 ∧
      ∀ t ∈ Set.Icc (19 / 10 : ℝ) 2,
        quarticDoubleWell 2 (1 / 10) (-1) < quarticDoubleWell 2 (1 / 10) t := by
  have hc := continuous_quarticDoubleWellDeriv 2 (1 / 10)
  have h_0 : 0 < quarticDoubleWellDeriv 2 (1 / 10) 0 := by
    rw [quarticDoubleWellDeriv_def]; norm_num
  obtain ⟨t₁, ht₁, h1⟩ := exists_zero_Ioo_of_neg_pos (a := -2) (b := 0) (by norm_num) hc
    (by rw [quarticDoubleWellDeriv_def]; norm_num) h_0
  obtain ⟨t₂, ht₂, h2⟩ := exists_zero_Ioo_of_pos_neg (a := 0) (b := 1) (by norm_num) hc
    h_0 (by rw [quarticDoubleWellDeriv_def]; norm_num)
  obtain ⟨t₃, ht₃, h3⟩ := exists_zero_Ioo_of_neg_pos (a := 19 / 10) (b := 2) (by norm_num) hc
    (by rw [quarticDoubleWellDeriv_def]; norm_num) (by rw [quarticDoubleWellDeriv_def]; norm_num)
  refine ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, by linarith [ht₁.2, ht₂.1],
    by linarith [ht₂.2, ht₃.1], by linarith [ht₁.2, ht₃.1], h1, h2, h3, fun t ht ↦ ?_⟩
  have hbase : quarticDoubleWell 2 (1 / 10) (-1) = 1 / 20 := by
    rw [quarticDoubleWell_def]; norm_num
  have hlow := quarticDoubleWell_lower_bound 2 (1 / 10) t
  have hsq : (1 / 10 / 2 : ℝ) * (19 / 10) ^ 2 ≤ (1 / 10 / 2) * t ^ 2 := by nlinarith [ht.1]
  linarith

end ScalarPotential

/-! ### 2. Separable regularizer on `EuclideanSpace ℝ (Fin N)` -/

section EuclideanRegularizer

/-- Separable quartic double-well regularizer `R(x) = ∑ i : Fin N, ψ_{ρ, β}(x_i)` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def quarticDoubleWellReg (N : ℕ) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, quarticDoubleWell ρ β (x i)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.quarticDoubleWellReg`. -/
theorem quarticDoubleWellReg_def (N : ℕ) (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    quarticDoubleWellReg N ρ β x = ∑ i : Fin N, quarticDoubleWell ρ β (x i) := by
  rw [quarticDoubleWellReg]

/-- Nonnegativity of `quarticDoubleWellReg N ρ β` when `0 ≤ β`. -/
theorem quarticDoubleWellReg_nonneg (N : ℕ) (ρ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ quarticDoubleWellReg N ρ β x :=
  Finset.sum_nonneg fun i _ ↦ quarticDoubleWell_nonneg hβ (x i)

/-- Quadratic norm lower bound `(β / 2) * ‖x‖ ^ 2 ≤ quarticDoubleWellReg N ρ β x`. -/
theorem quarticDoubleWellReg_lower_bound (N : ℕ) (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (β / 2) * ‖x‖ ^ 2 ≤ quarticDoubleWellReg N ρ β x := by
  rw [quarticDoubleWellReg_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ quarticDoubleWell_lower_bound ρ β (x i)

/-- Coordinatewise gradient `∇R(x)` of `quarticDoubleWellReg N ρ β` in
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def quarticDoubleWellGrad (N : ℕ) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ quarticDoubleWellDeriv ρ β (x i))

/-- Definitional unfolding of `Papers.arxiv_2207_14480.quarticDoubleWellGrad`. -/
theorem quarticDoubleWellGrad_def (N : ℕ) (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    quarticDoubleWellGrad N ρ β x =
      WithLp.toLp 2 (fun i ↦ quarticDoubleWellDeriv ρ β (x i)) := by
  rw [quarticDoubleWellGrad]

/-- Coordinate evaluation of `Papers.arxiv_2207_14480.quarticDoubleWellGrad`. -/
@[simp, grind =]
theorem quarticDoubleWellGrad_apply (N : ℕ) (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    quarticDoubleWellGrad N ρ β x i = quarticDoubleWellDeriv ρ β (x i) := by
  rw [quarticDoubleWellGrad_def]

/-- Fréchet differentiability of `quarticDoubleWellReg N ρ β` with derivative
`InnerProductSpace.toDual ℝ _ (quarticDoubleWellGrad N ρ β x)`. -/
theorem hasFDerivAt_quarticDoubleWellReg (N : ℕ) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (quarticDoubleWellReg N ρ β)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (quarticDoubleWellGrad N ρ β x))
      x := by
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦
      ∑ i ∈ Finset.univ, (quarticDoubleWell ρ β ∘ EuclideanSpace.proj (𝕜 := ℝ) i) u)
      (∑ i ∈ Finset.univ,
        quarticDoubleWellDeriv ρ β (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_quarticDoubleWell ρ β (x i)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [show quarticDoubleWellReg N ρ β = fun u : EuclideanSpace ℝ (Fin N) ↦
      ∑ i ∈ Finset.univ, (quarticDoubleWell ρ β ∘ EuclideanSpace.proj (𝕜 := ℝ) i) u from
    funext fun u ↦ quarticDoubleWellReg_def N ρ β u]
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, quarticDoubleWellGrad_apply, sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Continuity of `quarticDoubleWellGrad N ρ β` on `EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_quarticDoubleWellGrad (N : ℕ) (ρ β : ℝ) :
    Continuous (quarticDoubleWellGrad N ρ β) := by
  rw [show quarticDoubleWellGrad N ρ β = (EuclideanSpace.equiv (Fin N) ℝ).symm ∘
      fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ quarticDoubleWellDeriv ρ β (x i) from
    rfl]
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp <| continuous_pi fun i ↦
    (continuous_quarticDoubleWellDeriv ρ β).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Separable relative-subdifferential bound `φ(u) = ∑ i, quarticDoubleWellScalarBound ρ β (u i)`
for `quarticDoubleWellReg N ρ β`. -/
noncomputable def quarticDoubleWellRegBound (N : ℕ) (ρ β : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, quarticDoubleWellScalarBound ρ β (u i)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.quarticDoubleWellRegBound`. -/
theorem quarticDoubleWellRegBound_def (N : ℕ) (ρ β : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    quarticDoubleWellRegBound N ρ β u =
      ∑ i : Fin N, quarticDoubleWellScalarBound ρ β (u i) := by
  rw [quarticDoubleWellRegBound]

/-- Nonnegativity of `quarticDoubleWellRegBound N ρ β`. -/
theorem quarticDoubleWellRegBound_nonneg (N : ℕ) (ρ β : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) : 0 ≤ quarticDoubleWellRegBound N ρ β u :=
  Finset.sum_nonneg fun i _ ↦ quarticDoubleWellScalarBound_nonneg ρ β (u i)

/-- The gradient `quarticDoubleWellGrad N ρ β x` lies in
`relSubdiff (quarticDoubleWellReg N ρ β) (quarticDoubleWellRegBound N ρ β) x` when `0 ≤ β`. -/
theorem quarticDoubleWellGrad_mem_relSubdiff (N : ℕ) (ρ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin N)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (quarticDoubleWellGrad N ρ β x) ∈
      relSubdiff (quarticDoubleWellReg N ρ β) (quarticDoubleWellRegBound N ρ β) x := by
  rw [mem_relSubdiff_iff]; intro u
  have hcoord (i : Fin N) :
      quarticDoubleWell ρ β (x i) + quarticDoubleWellDeriv ρ β (x i) * (u i - x i) ≤
        quarticDoubleWell ρ β (u i) + quarticDoubleWellScalarBound ρ β (u i) := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
      mem_relSubdiff_iff.mp (quarticDoubleWellDeriv_mem_relSubdiff ρ hβ (x i)) (u i)
  rw [quarticDoubleWellReg_def, quarticDoubleWellReg_def, quarticDoubleWellRegBound_def,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  have hinner : ∑ i : Fin N, ⟪quarticDoubleWellGrad N ρ β x i, (u - x) i⟫_ℝ =
      ∑ i : Fin N, quarticDoubleWellDeriv ρ β (x i) * (u i - x i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, quarticDoubleWellGrad_apply, PiLp.sub_apply]
      ring
  rw [hinner, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hcoord i

/-- Existence of a nonnegative relative-subdifferential bound `φ` for
`quarticDoubleWellReg N ρ β` and `quarticDoubleWellGrad N ρ β` when `0 ≤ β`. -/
theorem exists_bound_grad_mem_relSubdiff_quarticDoubleWellReg (N : ℕ) (ρ : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ, (∀ u, 0 ≤ φ u) ∧
      ∀ x, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N ρ β x) ∈
        relSubdiff (quarticDoubleWellReg N ρ β) φ x :=
  ⟨quarticDoubleWellRegBound N ρ β, quarticDoubleWellRegBound_nonneg N ρ β,
    quarticDoubleWellGrad_mem_relSubdiff N ρ hβ⟩

private lemma tendsto_of_tendsto_toWeakSpace_euclideanSpace {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {xseq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) (xseq n)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) x₀))) :
    Tendsto xseq atTop (𝓝 x₀) := by
  have hcoord (i : Fin N) : Tendsto (fun n ↦ xseq n i - x₀ i) atTop (𝓝 0) := by
    simpa only [EuclideanSpace.coe_proj, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx
        (EuclideanSpace.proj (𝕜 := ℝ) i)).sub_const (x₀ i)
  have hsq : Tendsto (fun n ↦ ‖xseq n - x₀‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ i : Fin N, (xseq n i - x₀ i) ^ 2) atTop
        (𝓝 (∑ _i : Fin N, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ by
        simpa only [sq, mul_zero] using (hcoord i).pow 2
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.congr fun n ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma hasFDerivAt_halfNormSq {N : ℕ}
    (K : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x y' : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖K u - y'‖ ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (K x - y')).comp K) x := by
  refine (((K.hasFDerivAt (x := x)).sub_const y').norm_sq.const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul]
  change (1 / 2 : ℝ) * (2 * ⟪K x - y', K v⟫_ℝ) = ⟪K x - y', K v⟫_ℝ; ring

private lemma halfNormSq_fderiv_wcont {N : ℕ}
    (K : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    ⦃x y' : EuclideanSpace ℝ (Fin N)⦄ ⦃u v : ℕ → EuclideanSpace ℝ (Fin N)⦄
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) x)))
    (hv : Tendsto v atTop (𝓝 y')) :
    Tendsto (fun n ↦ StrongDual.toWeakDual
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (K (u n) - v n)).comp K))
      atTop (𝓝 (StrongDual.toWeakDual
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (K x - y')).comp K))) :=
  (WeakBilin.isEmbedding (B := topDualPairing ℝ (EuclideanSpace ℝ (Fin N)))
    ContinuousLinearMap.coe_injective).tendsto_nhds_iff.mpr <| tendsto_pi_nhds.mpr fun w ↦ by
    change Tendsto (fun n ↦ ⟪K (u n) - v n, K w⟫_ℝ) atTop (𝓝 ⟪K x - y', K w⟫_ℝ)
    simpa only [Function.comp_def] using Filter.Tendsto.inner (𝕜 := ℝ)
      (((K.continuous.tendsto x).comp (tendsto_of_tendsto_toWeakSpace_euclideanSpace hu)).sub hv)
      (tendsto_const_nhds (x := K w))

private lemma quarticDoubleWellGrad_dual_wcont (N : ℕ) (ρ β : ℝ)
    ⦃x : EuclideanSpace ℝ (Fin N)⦄ ⦃u : ℕ → EuclideanSpace ℝ (Fin N)⦄
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) x))) :
    Tendsto (fun n ↦ StrongDual.toWeakDual
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N ρ β (u n)))) atTop
      (𝓝 (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (quarticDoubleWellGrad N ρ β x)))) :=
  (WeakBilin.isEmbedding (B := topDualPairing ℝ (EuclideanSpace ℝ (Fin N)))
    ContinuousLinearMap.coe_injective).tendsto_nhds_iff.mpr <| tendsto_pi_nhds.mpr fun w ↦ by
    change Tendsto (fun n ↦ ⟪quarticDoubleWellGrad N ρ β (u n), w⟫_ℝ) atTop
      (𝓝 ⟪quarticDoubleWellGrad N ρ β x, w⟫_ℝ)
    simpa only [Function.comp_def] using Filter.Tendsto.inner (𝕜 := ℝ)
      (((continuous_quarticDoubleWellGrad N ρ β).tendsto x).comp
        (tendsto_of_tendsto_toWeakSpace_euclideanSpace hu)) (tendsto_const_nhds (x := w))

/-- `CriticalPointRegCond` holds for quadratic data fidelity `(1 / 2) * ‖K x - y‖ ^ 2`,
`quarticDoubleWellReg N ρ β` (`0 < β`), and any valid nonnegative relative-subdifferential
bound `φ`. -/
theorem criticalPointRegCond_quarticDoubleWell_of_isRelSubdiff {N : ℕ}
    (K : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) {β : ℝ} (hβ : 0 < β) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_nn : ∀ u, 0 ≤ φ u) (hφ_sub : IsRelSubdiff (quarticDoubleWellReg N ρ β) φ) :
    CriticalPointRegCond (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
      (fun x y ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2) (quarticDoubleWellReg N ρ β) φ 2 := by
  have hR_cont : Continuous (quarticDoubleWellReg N ρ β) := by
    rw [show quarticDoubleWellReg N ρ β = fun x ↦ ∑ i : Fin N, quarticDoubleWell ρ β (x i) from
      funext (quarticDoubleWellReg_def N ρ β)]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_quarticDoubleWell ρ β).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun x : EuclideanSpace ℝ (Fin N) ↦ (quarticDoubleWellReg N ρ β x : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]; intro x u hu
    exact ((continuous_coe_real_ereal.tendsto _).comp ((hR_cont.tendsto x).comp
      (tendsto_of_tendsto_toWeakSpace_euclideanSpace hu))).liminf_eq.ge
  have hcoerc : ∀ α : ℝ, 0 < α → ∀ yδ : EuclideanSpace ℝ (Fin N),
      TauCeti.IsNormCoercive (fun x ↦ (((1 / 2 : ℝ) * ‖K x - yδ‖ ^ (2 : ℝ) +
        α * quarticDoubleWellReg N ρ β x : ℝ) : EReal)) := by
    intro α hα yδ
    refine TauCeti.isNormCoercive_of_rpow_norm_le (mul_pos hα (half_pos hβ))
      (β := 0) (by norm_num : (1 : ℝ) ≤ 2) fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [Real.rpow_two, sub_zero, mul_assoc]
    have hlow := mul_le_mul_of_nonneg_left (quarticDoubleWellReg_lower_bound N ρ β x) hα.le
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖K x - yδ‖ ^ (2 : ℝ) by positivity]
  have hc := criticalPointRegCond_of_scaledNormPow K
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (quarticDoubleWellReg_nonneg N ρ hβ.le) hφ_nn hR_wlsc hφ_sub
    (fun α hα yδ ↦ by simpa only [ContinuousLinearMap.id_apply] using hcoerc α hα yδ)
  simpa only [ContinuousLinearMap.id_apply, Real.rpow_two] using hc

/-- `CriticalPointRegCond` holds for quadratic data fidelity `(1 / 2) * ‖K x - y‖ ^ 2` and
`quarticDoubleWellReg N ρ β` (`0 < β`) with explicit bound `quarticDoubleWellRegBound N ρ β`. -/
theorem criticalPointRegCond_quarticDoubleWell {N : ℕ}
    (K : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) {β : ℝ} (hβ : 0 < β) :
    CriticalPointRegCond (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
      (fun x y ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2) (quarticDoubleWellReg N ρ β)
      (quarticDoubleWellRegBound N ρ β) 2 :=
  criticalPointRegCond_quarticDoubleWell_of_isRelSubdiff K ρ hβ
    (quarticDoubleWellRegBound_nonneg N ρ β)
    (isRelSubdiff_iff.mpr fun x ↦ ⟨_, quarticDoubleWellGrad_mem_relSubdiff N ρ hβ.le x⟩)

/-- Non-convexity of `quarticDoubleWellReg N 2 (1 / 10)` whenever `0 < N`. -/
theorem not_convexOn_quarticDoubleWellReg {N : ℕ} (hN : 0 < N) :
    ¬ ConvexOn ℝ Set.univ (quarticDoubleWellReg N 2 (1 / 10)) := by
  intro hconv
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ 1
  have hmid := hconv.2 (Set.mem_univ ((-1 : ℝ) • e₀)) (Set.mem_univ ((2 : ℝ) • e₀))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((-1 : ℝ) • e₀) + (1 / 2 : ℝ) • ((2 : ℝ) • e₀) =
      (1 / 2 : ℝ) • e₀ := by
    rw [smul_smul, smul_smul, ← add_smul]; norm_num
  have hval (c : ℝ) : quarticDoubleWellReg N 2 (1 / 10) (c • e₀) =
      quarticDoubleWell 2 (1 / 10) c +
        ∑ _i ∈ Finset.univ.erase i₀, quarticDoubleWell 2 (1 / 10) 0 := by
    rw [quarticDoubleWellReg_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [e₀, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hcomb, hval (1 / 2), hval (-1), hval 2] at hmid; simp only [smul_eq_mul] at hmid
  have hcancel : quarticDoubleWell 2 (1 / 10) (1 / 2) ≤
      (1 / 2 : ℝ) * quarticDoubleWell 2 (1 / 10) (-1) +
        (1 / 2 : ℝ) * quarticDoubleWell 2 (1 / 10) 2 := by linarith
  simp only [quarticDoubleWell_def] at hcancel; norm_num at hcancel

end EuclideanRegularizer

/-! ### 3. Cumulative sum forward operator -/

section CumsumProblem

/-- Injectivity of the discrete cumulative-sum operator `cumsumOp N`. -/
theorem cumsumOp_injective (N : ℕ) : Function.Injective (cumsumOp N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcoord : ∀ k : ℕ, ∀ hk : k < N, x ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin N := ⟨k, hk⟩
      have hxi : cumsumOp N x i = 0 := by rw [hx]; rfl
      rw [cumsumOp_apply] at hxi
      have hsingle : ∑ j : Fin N, (if j ≤ i then x j else 0) = x i :=
        (Finset.sum_eq_single i (fun j _ hj ↦ by
          split_ifs with hle
          · exact ih j.val (Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hj)) j.isLt
          · rfl) (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp)
      rwa [hsingle] at hxi
  ext i; exact hcoord i.val i.isLt

/-- Surjectivity of the discrete cumulative-sum operator `cumsumOp N`. -/
theorem cumsumOp_surjective (N : ℕ) : Function.Surjective (cumsumOp N) := by
  intro y
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i : Fin N ↦
    if h0 : i.val = 0 then y i
    else y i - y ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  refine ⟨x, ?_⟩
  have hpref : ∀ k : ℕ, ∀ hk : k < N,
      ∑ j : Fin N, (if j.val ≤ k then x j else 0) = y ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      have h0 : ∑ j : Fin N, (if j.val ≤ 0 then x j else 0) = x ⟨0, hk⟩ :=
        (Finset.sum_eq_single (⟨0, hk⟩ : Fin N) (fun j _ hj ↦ by
          split_ifs with hle
          · exact absurd (Fin.ext (Nat.le_zero.mp hle)) hj
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      rw [h0]; dsimp only [x]; exact dite_eq_left rfl
    | succ m ih =>
      intro hk; have hm : m < N := Nat.lt_of_succ_lt hk
      have hsplit (j : Fin N) : (if j.val ≤ m + 1 then x j else 0) =
          (if j.val ≤ m then x j else 0) + (if j.val = m + 1 then x j else 0) := by
        by_cases hj1 : j.val ≤ m <;> by_cases hj2 : j.val = m + 1
        · omega
        · simp [hj1, Nat.le_succ_of_le hj1, hj2]
        · simp [hj2]
        · simp [hj1, hj2, show ¬ j.val ≤ m + 1 by omega]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hlast : ∑ j : Fin N, (if j.val = m + 1 then x j else 0) = x ⟨m + 1, hk⟩ :=
        (Finset.sum_eq_single (⟨m + 1, hk⟩ : Fin N) (fun j _ hj ↦ by
          split_ifs with heq
          · exact absurd (Fin.ext heq) hj
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      have hdiff : x ⟨m + 1, hk⟩ = y ⟨m + 1, hk⟩ - y ⟨m, hm⟩ := by
        dsimp only [x]; exact dite_eq_right (Nat.succ_ne_zero m)
      rw [ih hm, hlast, hdiff]; ring
  ext i; rw [cumsumOp_apply]; exact hpref i.val i.isLt

/-- Bijectivity of the discrete cumulative-sum operator `cumsumOp N`. -/
theorem cumsumOp_bijective (N : ℕ) : Function.Bijective (cumsumOp N) :=
  ⟨cumsumOp_injective N, cumsumOp_surjective N⟩

/-- The kernel of `cumsumOp N` is trivial. -/
theorem ker_cumsumOp_eq_bot (N : ℕ) : LinearMap.ker (cumsumOp N).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (cumsumOp_injective N)

/-- For `y = cumsumOp N xTrue`, the quadratic data-fidelity solution set is the singleton
`{xTrue}`. -/
theorem solSet_cumsumOp_eq_singleton (N : ℕ) (xTrue : EuclideanSpace ℝ (Fin N)) :
    solSet (fun x y ↦ (1 / 2 : ℝ) * ‖cumsumOp N x - y‖ ^ 2) (cumsumOp N xTrue) = {xTrue} := by
  ext x
  rw [mem_solSet_iff, Set.mem_singleton_iff, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, (cumsumOp_injective N).eq_iff]

/-- Convergence of `φ`-critical points (`convergence_relCritPoint`) for the `cumsumOp N`
Tikhonov problem with `quarticDoubleWellReg N ρ β` (`0 < β`). -/
theorem cumsumOp_relCrit_convergence (N : ℕ) (ρ : ℝ) {β : ℝ} (hβ : 0 < β)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_sub : IsRelSubdiff (quarticDoubleWellReg N ρ β) φ)
    (xTrue : EuclideanSpace ℝ (Fin N)) {yseq : ℕ → EuclideanSpace ℝ (Fin N)}
    {δ α : ℕ → ℝ} {xseq : ℕ → EuclideanSpace ℝ (Fin N)}
    {zseq : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin N))}
    (hy : ∀ k : ℕ, dist (yseq k) (cumsumOp N xTrue) ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ (2 : ℝ) / α k) atTop (𝓝 0))
    (hz_mem : ∀ k : ℕ, zseq k ∈ relSubdiff
      (fun x ↦ (1 / 2 : ℝ) * ‖cumsumOp N x - yseq k‖ ^ 2 + α k * quarticDoubleWellReg N ρ β x)
      (fun u ↦ α k * φ u) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ, zseq k (xseq k) ≤ 0) :
    Tendsto xseq atTop (𝓝 xTrue) := by
  have hcond := criticalPointRegCond_quarticDoubleWell_of_isRelSubdiff (cumsumOp N) ρ hβ
    hφ_nn hφ_sub
  have hsol_eq := solSet_cumsumOp_eq_singleton N xTrue
  have hweak := (convergence_relCritPoint hcond
    ⟨xTrue, by rw [hsol_eq]; exact Set.mem_singleton xTrue⟩
    hy hδ hα_pos hα_lim hδα hz_mem hz_norm hz_nonpos).2.2 xTrue
    (by rw [hsol_eq]; exact Set.mem_singleton xTrue)
    (fun u hu ↦ by rw [hsol_eq, Set.mem_singleton_iff] at hu; exact hu)
  exact tendsto_of_tendsto_toWeakSpace_euclideanSpace hweak

/-- Full norm convergence (`prop_convergence`) of inexact classical critical points of the
`cumsumOp N` Tikhonov problem with `quarticDoubleWellReg N ρ β` (`0 < β`) to `xTrue`. -/
theorem cumsumOp_convergence (N : ℕ) (ρ : ℝ) {β : ℝ} (hβ : 0 < β)
    (xTrue : EuclideanSpace ℝ (Fin N)) {yseq : ℕ → EuclideanSpace ℝ (Fin N)}
    {δ α : ℕ → ℝ} {xseq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hy : ∀ k : ℕ, dist (yseq k) (cumsumOp N xTrue) ≤ δ k)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ (2 : ℝ) / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦
      ‖fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ‖cumsumOp N u - yseq k‖ ^ 2) (xseq k) +
        α k • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N ρ β (xseq k))‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ,
      (fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ‖cumsumOp N u - yseq k‖ ^ 2) (xseq k) +
        α k • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N ρ β (xseq k))) (xseq k) ≤ 0) :
    Tendsto xseq atTop (𝓝 xTrue) := by
  let S' (x y' : EuclideanSpace ℝ (Fin N)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (cumsumOp N x - y')).comp (cumsumOp N)
  have hS_diff (x y') := hasFDerivAt_halfNormSq (cumsumOp N) x y'
  have hS_fderiv (k : ℕ) : fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ‖cumsumOp N u - yseq k‖ ^ 2)
      (xseq k) = S' (xseq k) (yseq k) := (hS_diff (xseq k) (yseq k)).fderiv
  have hsol_eq := solSet_cumsumOp_eq_singleton N xTrue
  have hprop := prop_convergence (criticalPointRegCond_quarticDoubleWell (cumsumOp N) ρ hβ)
    hS_diff (hasFDerivAt_quarticDoubleWellReg N ρ β) (halfNormSq_fderiv_wcont (cumsumOp N))
    (quarticDoubleWellGrad_dual_wcont N ρ β) (quarticDoubleWellGrad_mem_relSubdiff N ρ hβ.le)
    ⟨xTrue, by rw [hsol_eq]; exact Set.mem_singleton xTrue⟩
  have hweak := (hprop.2.2 hy hα_pos hα_lim hδα (by simpa only [hS_fderiv] using hz_norm)
    (fun k ↦ by simpa only [hS_fderiv] using hz_nonpos k)).2.2 xTrue
    (by rw [hsol_eq]; exact Set.mem_singleton xTrue)
    (fun u hu ↦ by rw [hsol_eq, Set.mem_singleton_iff] at hu; exact hu)
  exact tendsto_of_tendsto_toWeakSpace_euclideanSpace hweak

end CumsumProblem

/-! ### 4. Inpainting problem and `N = 512` witnesses -/

section InpaintingProblem

/-- Kernel characterization of `inpaintingOp mask`: `x ∈ ker (inpaintingOp mask)` iff every
unmasked coordinate vanishes. -/
theorem mem_ker_inpaintingOp_iff {N : ℕ} (mask : Fin N → Bool)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ LinearMap.ker (inpaintingOp mask).toLinearMap ↔
      ∀ i : Fin N, mask i = true → x i = 0 := by
  rw [LinearMap.mem_ker]
  change inpaintingOp mask x = 0 ↔ _
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [inpaintingOp_apply, PiLp.zero_apply]; cases mask i <;> simp

/-- Orthogonal complement characterization of `ker (inpaintingOp mask)`: a functional `r`
annihilates `ker (inpaintingOp mask)` iff `r (e_i) = 0` for every masked index `mask i = false`. -/
theorem orthogonalBilin_ker_inpaintingOp_iff {N : ℕ} (mask : Fin N → Bool)
    (r : StrongDual ℝ (EuclideanSpace ℝ (Fin N))) :
    r ∈ (LinearMap.ker (inpaintingOp mask).toLinearMap).orthogonalBilin
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin N))).flip ↔
      ∀ i : Fin N, mask i = false → r (EuclideanSpace.single i 1) = 0 := by
  rw [Submodule.mem_orthogonalBilin]
  constructor
  · intro hr i hi
    refine hr (EuclideanSpace.single i 1) ((mem_ker_inpaintingOp_iff mask _).mpr fun j hj ↦ ?_)
    have hne : j ≠ i := fun heq ↦ by subst heq; simp [hi] at hj
    simp [hne]
  · intro hr x hx
    change r x = 0
    have hker := (mem_ker_inpaintingOp_iff mask x).mp hx
    have hexp : x = ∑ i : Fin N, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hexp, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    cases hm : mask i
    · rw [hr i hm, mul_zero]
    · rw [hker i hm, zero_mul]

/-- Normality (`lemma_convergence`) for the `inpaintingOp mask` Tikhonov problem with
`quarticDoubleWellReg N ρ β` (`0 < β`): every cluster point `xPlus` belongs to `solSet` and
satisfies `quarticDoubleWellDeriv ρ β (xPlus i) = 0` on every masked coordinate
`mask i = false`. -/
theorem inpaintingOp_normality {N : ℕ} (mask : Fin N → Bool) (ρ : ℝ) {β : ℝ} (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin N)}
    (hsol : (solSet (fun x y' ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask x - y'‖ ^ 2) y).Nonempty)
    {yseq : ℕ → EuclideanSpace ℝ (Fin N)} {δ α : ℕ → ℝ}
    {xseq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hy : ∀ k : ℕ, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ (2 : ℝ) / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦
      ‖fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask u - yseq k‖ ^ 2) (xseq k) +
        α k • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N ρ β (xseq k))‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ,
      (fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask u - yseq k‖ ^ 2) (xseq k) +
        α k • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N ρ β (xseq k))) (xseq k) ≤ 0) :
    (∃ xPlus : EuclideanSpace ℝ (Fin N), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ xseq (σ k)) atTop (𝓝 xPlus)) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : EuclideanSpace ℝ (Fin N)⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) (xseq (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin N)) xPlus)) →
      xPlus ∈ solSet (fun x y' ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask x - y'‖ ^ 2) y ∧
        (-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
            (quarticDoubleWellGrad N ρ β xPlus)) ∈
          (LinearMap.ker (inpaintingOp mask).toLinearMap).orthogonalBilin
            (topDualPairing ℝ (EuclideanSpace ℝ (Fin N))).flip ∧
        (∀ i : Fin N, mask i = false → quarticDoubleWellDeriv ρ β (xPlus i) = 0)) := by
  have hS_pow : (fun x y' : EuclideanSpace ℝ (Fin N) ↦
      (1 / (2 : ℝ)) * ‖inpaintingOp mask x - y'‖ ^ (2 : ℝ)) =
      fun x y' ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask x - y'‖ ^ 2 := by
    ext x y'; simp only [Real.rpow_two]
  have hfn (k : ℕ) : (fun u : EuclideanSpace ℝ (Fin N) ↦
      (1 / (2 : ℝ)) * ‖inpaintingOp mask u - yseq k‖ ^ (2 : ℝ)) =
      fun u ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask u - yseq k‖ ^ 2 :=
    funext fun u ↦ by simp only [Real.rpow_two]
  have hnorm_diff : Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ (2 : ℝ)) :=
    fun v ↦ by simpa only [Real.rpow_two] using (hasStrictFDerivAt_norm_sq v).differentiableAt
  have hlem := lemma_convergence (inpaintingOp mask) hnorm_diff
    (by rw [hS_pow]; exact criticalPointRegCond_quarticDoubleWell (inpaintingOp mask) ρ hβ)
    (quarticDoubleWellGrad_dual_wcont N ρ β) (quarticDoubleWellGrad_mem_relSubdiff N ρ hβ.le)
    (by rw [hS_pow]; exact hsol) hy hα_pos hα_lim hδα
    (by simp_rw [hfn]; exact hz_norm) (fun k ↦ by rw [hfn]; exact hz_nonpos k)
  refine ⟨?_, fun σ xPlus hσ hxPlus ↦ ?_⟩
  · obtain ⟨xPlus, σ, hσ, hweak⟩ := hlem.1
    exact ⟨xPlus, σ, hσ, tendsto_of_tendsto_toWeakSpace_euclideanSpace hweak⟩
  · obtain ⟨hx_sol, -, horth, -⟩ := hlem.2 hσ hxPlus
    rw [hS_pow] at hx_sol
    refine ⟨hx_sol, horth, fun i hi ↦ ?_⟩
    simpa only [neg_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial, quarticDoubleWellGrad_apply,
      neg_eq_zero] using (orthogonalBilin_ker_inpaintingOp_iff mask _).mp horth i hi

private lemma inpaintingOp_replaceMasked_mem_solSet {N : ℕ} (mask : Fin N → Bool)
    (xTrue : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    (WithLp.toLp 2 fun i ↦ if mask i then xTrue i else c) ∈
      solSet (fun x y ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask x - y‖ ^ 2)
        (inpaintingOp mask xTrue) := by
  rw [mem_solSet_iff]
  have hK : inpaintingOp mask (WithLp.toLp 2 fun i ↦ if mask i then xTrue i else c) =
      inpaintingOp mask xTrue := by
    ext i; simp only [inpaintingOp_apply]; cases mask i <;> simp
  rw [hK, sub_self, norm_zero]; norm_num

private lemma inpaintingOp_replaceMasked_lt_of_lt {N : ℕ} (mask : Fin N → Bool)
    (xTrue : EuclideanSpace ℝ (Fin N)) {ρ β a b : ℝ}
    (hab : quarticDoubleWell ρ β a < quarticDoubleWell ρ β b)
    {i₀ : Fin N} (hi₀ : mask i₀ = false) :
    quarticDoubleWellReg N ρ β (WithLp.toLp 2 fun i ↦ if mask i then xTrue i else a) <
      quarticDoubleWellReg N ρ β (WithLp.toLp 2 fun i ↦ if mask i then xTrue i else b) := by
  rw [quarticDoubleWellReg_def, quarticDoubleWellReg_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, by simp [hi₀, hab]⟩
  cases hm : mask i <;> simp [hm, hab.le]

private lemma exists_scalar_tikhonov_minimizer (ρ : ℝ) {β : ℝ} (hβ : 0 < β)
    {α : ℝ} (hα : 0 < α) (η : ℝ) :
    ∃ t : ℝ, (t - η) + α * quarticDoubleWellDeriv ρ β t = 0 ∧
      |t - η| ≤ Real.sqrt (2 * α * quarticDoubleWell ρ β η) := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t - η) ^ 2 + α * quarticDoubleWell ρ β t
  let R₀ : ℝ := Real.sqrt (2 * α * quarticDoubleWell ρ β η) + 1
  have hR₀ : 0 < R₀ := by positivity
  have hη_mem : η ∈ Set.Icc (η - R₀) (η + R₀) := ⟨by linarith, by linarith⟩
  have hg_cont : ContinuousOn g (Set.Icc (η - R₀) (η + R₀)) :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add
      (continuous_const.mul (continuous_quarticDoubleWell ρ β))).continuousOn
  obtain ⟨t, _, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨η, hη_mem⟩ hg_cont
  have hle : g t ≤ g η := ht_min hη_mem
  have hq_nn : 0 ≤ α * quarticDoubleWell ρ β t :=
    mul_nonneg hα.le (quarticDoubleWell_nonneg hβ.le t)
  have hsq_le : (t - η) ^ 2 ≤ 2 * α * quarticDoubleWell ρ β η := by dsimp only [g] at hle; linarith
  have habs : |t - η| ≤ Real.sqrt (2 * α * quarticDoubleWell ρ β η) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
  have ht_ioo : t ∈ Set.Ioo (η - R₀) (η + R₀) := by
    have hlt_R₀ : |t - η| < R₀ := habs.trans_lt (lt_add_one _)
    rw [abs_sub_lt_iff] at hlt_R₀; exact ⟨by linarith, by linarith⟩
  have hloc : IsLocalMin g t :=
    Eventually.mono (isOpen_Ioo.mem_nhds ht_ioo) fun _ hs ↦ ht_min (Set.Ioo_subset_Icc_self hs)
  have hg_deriv : HasDerivAt g ((t - η) + α * quarticDoubleWellDeriv ρ β t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - η) ^ 2)
        ((1 / 2 : ℝ) * (2 * (t - η) ^ 1 * 1)) t :=
      (((hasDerivAt_id t).sub_const η).pow 2).const_mul (1 / 2 : ℝ)
    convert h1.add ((hasDerivAt_quarticDoubleWell ρ β t).const_mul α) using 1
    ring
  exact ⟨t, hloc.hasDerivAt_eq_zero hg_deriv, habs⟩

private lemma exists_inpaintingOp_critSeq_limit {N : ℕ} (mask : Fin N → Bool)
    (ρ : ℝ) {β : ℝ} (hβ : 0 < β) {tCrit : ℝ} (htCrit : quarticDoubleWellDeriv ρ β tCrit = 0)
    (xTrue : EuclideanSpace ℝ (Fin N)) {yseq : ℕ → EuclideanSpace ℝ (Fin N)}
    {δ α : ℕ → ℝ} (hy : ∀ k : ℕ, dist (yseq k) (inpaintingOp mask xTrue) ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0)) :
    let xPlus : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun i ↦ if mask i then xTrue i else tCrit
    ∃ xseq : ℕ → EuclideanSpace ℝ (Fin N),
      (∀ k : ℕ,
        fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask w - yseq k‖ ^ 2) (xseq k) +
          α k • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
            (quarticDoubleWellGrad N ρ β (xseq k)) = 0) ∧
      Tendsto xseq atTop (𝓝 xPlus) := by
  classical
  intro xPlus
  have hexists (k : ℕ) (i : Fin N) := exists_scalar_tikhonov_minimizer ρ hβ (hα_pos k) (yseq k i)
  let xseq : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦
    WithLp.toLp 2 fun i ↦ if mask i then (hexists k i).choose else tCrit
  refine ⟨xseq, fun k ↦ ?_, ?_⟩
  · rw [(hasFDerivAt_halfNormSq (inpaintingOp mask) (xseq k) (yseq k)).fderiv]
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, zero_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, inpaintingOp_apply, PiLp.sub_apply,
      quarticDoubleWellGrad_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    cases hm : mask i
    · have hx_eq : xseq k i = tCrit := by simp [xseq, hm]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, hx_eq, htCrit]; ring
    · have hx_eq : xseq k i = (hexists k i).choose := by simp [xseq, hm]
      simp only [↓reduceIte, hx_eq]
      calc v i * ((hexists k i).choose - yseq k i) +
            α k * (v i * quarticDoubleWellDeriv ρ β (hexists k i).choose)
          = v i * (((hexists k i).choose - yseq k i) +
              α k * quarticDoubleWellDeriv ρ β (hexists k i).choose) := by ring
        _ = 0 := by rw [(hexists k i).choose_spec.1, mul_zero]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcoord (i : Fin N) : Tendsto (fun k ↦ (xseq k i - xPlus i) ^ 2) atTop (𝓝 0) := by
      cases hm : mask i
      · simp [xseq, xPlus, hm]
      · have hyi : Tendsto (fun k ↦ yseq k i) atTop (𝓝 (xTrue i)) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
            have h1 : ‖yseq k i - xTrue i‖ = ‖(yseq k - inpaintingOp mask xTrue) i‖ := by
              simp [inpaintingOp_apply, hm]
            exact h1.trans_le ((PiLp.norm_apply_le _ i).trans
              (by simpa only [dist_eq_norm] using hy k))) hδ)
        have hrad : Tendsto (fun k ↦ Real.sqrt (2 * α k * quarticDoubleWell ρ β (yseq k i)))
            atTop (𝓝 0) := by
          have hprod : Tendsto (fun k ↦ 2 * α k * quarticDoubleWell ρ β (yseq k i))
              atTop (𝓝 0) := by
            simpa only [Function.comp_def, mul_zero, zero_mul] using
              ((tendsto_const_nhds (x := (2 : ℝ))).mul hα_lim).mul
                ((continuous_quarticDoubleWell ρ β).continuousAt.tendsto.comp hyi)
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hprod
        have hbound_lim : Tendsto (fun k ↦ Real.sqrt (2 * α k *
            quarticDoubleWell ρ β (yseq k i)) + ‖yseq k i - xTrue i‖) atTop (𝓝 0) := by
          simpa only [add_zero] using hrad.add (tendsto_iff_norm_sub_tendsto_zero.mp hyi)
        have hdiff : Tendsto (fun k ↦ xseq k i - xPlus i) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim)
          rw [show xseq k i = (hexists k i).choose by simp [xseq, hm],
            show xPlus i = xTrue i by simp [xPlus, hm], Real.norm_eq_abs]
          exact (abs_sub_le _ (yseq k i) _).trans
            (add_le_add (hexists k i).choose_spec.2 (by rw [Real.norm_eq_abs]))
        simpa only [sq, mul_zero] using hdiff.pow 2
    have hsq : Tendsto (fun k ↦ ‖xseq k - xPlus‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ ∑ i : Fin N, (xseq k i - xPlus i) ^ 2) atTop
          (𝓝 (∑ _i : Fin N, (0 : ℝ))) := tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
      simp only [Finset.sum_const_zero] at hsum
      exact hsum.congr fun k ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- For any `N : ℕ`, any mask `mask : Fin N → Bool` with at least one dropped coordinate
`mask i₀ = false`, and any signal `xTrue`, there exists a solution `xPlus ∈ solSet ... y`
satisfying the normality condition `-(toDual (quarticDoubleWellGrad N 2 (1 / 10) xPlus)) ∈
(ker (inpaintingOp mask))^⊥` (and vanishing derivative on every masked coordinate), which is not
`quarticDoubleWellReg N 2 (1 / 10)`-minimizing. -/
theorem inpaintingOp_nonGlobal_limit_witness {N : ℕ} (mask : Fin N → Bool)
    (hmask : ∃ i₀ : Fin N, mask i₀ = false) (xTrue : EuclideanSpace ℝ (Fin N)) :
    ∃ xPlus ∈ solSet (fun x y ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask x - y‖ ^ 2)
        (inpaintingOp mask xTrue),
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (quarticDoubleWellGrad N 2 (1 / 10) xPlus)) ∈
        (LinearMap.ker (inpaintingOp mask).toLinearMap).orthogonalBilin
          (topDualPairing ℝ (EuclideanSpace ℝ (Fin N))).flip ∧
      (∀ i : Fin N, mask i = false → quarticDoubleWellDeriv 2 (1 / 10) (xPlus i) = 0) ∧
      ∃ u ∈ solSet (fun x y ↦ (1 / 2 : ℝ) * ‖inpaintingOp mask x - y‖ ^ 2)
          (inpaintingOp mask xTrue),
        quarticDoubleWellReg N 2 (1 / 10) u < quarticDoubleWellReg N 2 (1 / 10) xPlus := by
  obtain ⟨_, _, _, _, t₃, ht₃_ioo, _, _, _, _, _, ht₃_crit, ht₃_gt⟩ :=
    exists_three_critPoints_quarticDoubleWell
  let xPlus : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ if mask i then xTrue i else t₃
  let u : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ if mask i then xTrue i else -1
  have hmask_zero : ∀ i : Fin N, mask i = false →
      quarticDoubleWellDeriv 2 (1 / 10) (xPlus i) = 0 := fun i hi ↦ by
    have hxi : xPlus i = t₃ := by simp [xPlus, hi]
    rwa [hxi]
  have horth : -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
      (quarticDoubleWellGrad N 2 (1 / 10) xPlus)) ∈
      (LinearMap.ker (inpaintingOp mask).toLinearMap).orthogonalBilin
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin N))).flip := by
    rw [orthogonalBilin_ker_inpaintingOp_iff]
    intro i hi
    simp only [neg_apply, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial, quarticDoubleWellGrad_apply, hmask_zero i hi, neg_zero]
  obtain ⟨i₀, hi₀⟩ := hmask
  exact ⟨xPlus, inpaintingOp_replaceMasked_mem_solSet mask xTrue t₃, horth, hmask_zero, u,
    inpaintingOp_replaceMasked_mem_solSet mask xTrue (-1), inpaintingOp_replaceMasked_lt_of_lt
      mask xTrue (ht₃_gt t₃ (Set.Ioo_subset_Icc_self ht₃_ioo)) hi₀⟩

/-- Discretization of the Section 5 test signal
`f(t) = exp(-t ^ 2) * cos t * (t - 1 / 2) ^ 2 + sin (t ^ 2)` on `[-1, 1]` at `512` equidistant
sample points. -/
noncomputable def paperSignal512 : EuclideanSpace ℝ (Fin 512) :=
  WithLp.toLp 2 fun i : Fin 512 ↦
    let t : ℝ := -1 + 2 * ((i.val : ℝ) / 511)
    Real.exp (-(t ^ 2)) * Real.cos t * (t - 1 / 2) ^ 2 + Real.sin (t ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.paperSignal512`. -/
theorem paperSignal512_def :
    paperSignal512 = WithLp.toLp 2 fun i : Fin 512 ↦
      let t : ℝ := -1 + 2 * ((i.val : ℝ) / 511)
      Real.exp (-(t ^ 2)) * Real.cos t * (t - 1 / 2) ^ 2 + Real.sin (t ^ 2) := by
  rw [paperSignal512]

/-- Coordinate evaluation of `Papers.arxiv_2207_14480.paperSignal512`. -/
@[simp, grind =]
theorem paperSignal512_apply (i : Fin 512) :
    paperSignal512 i =
      let t : ℝ := -1 + 2 * ((i.val : ℝ) / 511)
      Real.exp (-(t ^ 2)) * Real.cos t * (t - 1 / 2) ^ 2 + Real.sin (t ^ 2) := by
  rw [paperSignal512_def]

/-- Concrete `N = 512` inpainting specialization with alternating mask
`mask i = decide (i.val % 2 = 0)`, parameters `(ρ, β) = (2, 1 / 10)`, and noise/regularization
schedule `δ k = α k = 10 ^ (-k)`, simultaneously witnessing `CriticalPointRegCond`, non-convexity
of `quarticDoubleWellReg 512 2 (1 / 10)`, convergence of exact Tikhonov critical points to a
limiting solution `xPlus`, `lemma_convergence` normality, and existence of a strictly lower-energy
feasible solution `u`. -/
theorem inpainting_512_witness :
    let mask : Fin 512 → Bool := fun i ↦ decide (i.val % 2 = 0)
    let K := inpaintingOp mask
    let y := K paperSignal512
    let R := quarticDoubleWellReg 512 2 (1 / 10)
    let φ := quarticDoubleWellRegBound 512 2 (1 / 10)
    let δ : ℕ → ℝ := fun k ↦ (1 / 10 : ℝ) ^ k
    let α : ℕ → ℝ := fun k ↦ (1 / 10 : ℝ) ^ k
    let yseq : ℕ → EuclideanSpace ℝ (Fin 512) :=
      fun k ↦ y + δ k • EuclideanSpace.single (0 : Fin 512) 1
    CriticalPointRegCond (EuclideanSpace ℝ (Fin 512)) (EuclideanSpace ℝ (Fin 512))
      (fun x y' ↦ (1 / 2 : ℝ) * ‖K x - y'‖ ^ 2) R φ 2 ∧
    ¬ ConvexOn ℝ Set.univ R ∧
    ∃ (xseq : ℕ → EuclideanSpace ℝ (Fin 512)) (xPlus u : EuclideanSpace ℝ (Fin 512)),
      (∀ k : ℕ, dist (yseq k) y ≤ δ k) ∧
      (∀ k : ℕ, fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * ‖K w - yseq k‖ ^ 2) (xseq k) +
        α k • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 512))
          (quarticDoubleWellGrad 512 2 (1 / 10) (xseq k)) = 0) ∧
      Tendsto xseq atTop (𝓝 xPlus) ∧
      xPlus ∈ solSet (fun x y' ↦ (1 / 2 : ℝ) * ‖K x - y'‖ ^ 2) y ∧
      -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 512))
          (quarticDoubleWellGrad 512 2 (1 / 10) xPlus)) ∈
        (LinearMap.ker K.toLinearMap).orthogonalBilin
          (topDualPairing ℝ (EuclideanSpace ℝ (Fin 512))).flip ∧
      (∀ i : Fin 512, mask i = false → quarticDoubleWellDeriv 2 (1 / 10) (xPlus i) = 0) ∧
      u ∈ solSet (fun x y' ↦ (1 / 2 : ℝ) * ‖K x - y'‖ ^ 2) y ∧
      R u < R xPlus := by
  intro mask K y R φ δ α yseq
  have hβ : (0 : ℝ) < 1 / 10 := by norm_num
  have hdist (k : ℕ) : dist (yseq k) y ≤ δ k := by
    rw [dist_eq_norm]; dsimp only [yseq]
    rw [add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hα_pos (k : ℕ) : 0 < α k := by positivity
  have hδα : Tendsto (fun k ↦ δ k ^ (2 : ℝ) / α k) atTop (𝓝 0) :=
    hδ.congr' <| Eventually.of_forall fun k ↦ by
      dsimp only [δ, α]; simp only [Real.rpow_two]
      have hne : (1 / 10 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
  obtain ⟨_, _, _, _, t₃, ht₃_ioo, _, _, _, _, _, ht₃_crit, ht₃_gt⟩ :=
    exists_three_critPoints_quarticDoubleWell
  let xPlus : EuclideanSpace ℝ (Fin 512) :=
    WithLp.toLp 2 fun i ↦ if mask i then paperSignal512 i else t₃
  let u : EuclideanSpace ℝ (Fin 512) :=
    WithLp.toLp 2 fun i ↦ if mask i then paperSignal512 i else -1
  obtain ⟨xseq, hxseq_eq, hxseq_lim⟩ := exists_inpaintingOp_critSeq_limit mask 2 hβ ht₃_crit
    paperSignal512 hdist hδ hα_pos hδ
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 512)) (xseq k)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 512)) xPlus)) :=
    ((toWeakSpaceCLM ℝ (EuclideanSpace ℝ (Fin 512))).continuous.tendsto xPlus).comp hxseq_lim
  have hnorm_res := inpaintingOp_normality mask 2 hβ
    ⟨paperSignal512, by rw [mem_solSet_iff, sub_self, norm_zero]; norm_num⟩
    (xseq := xseq) hdist hα_pos hδ hδα
    (by simpa only [hxseq_eq, norm_zero, zero_div] using tendsto_const_nhds (x := (0 : ℝ)))
    (fun k ↦ by rw [hxseq_eq k, zero_apply])
  obtain ⟨hxPlus_sol, horth, hmask_zero⟩ := hnorm_res.2 tendsto_id hweak
  exact ⟨criticalPointRegCond_quarticDoubleWell K 2 hβ,
    not_convexOn_quarticDoubleWellReg (by decide : 0 < 512), xseq, xPlus, u, hdist, hxseq_eq,
    hxseq_lim, hxPlus_sol, horth, hmask_zero,
    inpaintingOp_replaceMasked_mem_solSet mask paperSignal512 (-1),
    inpaintingOp_replaceMasked_lt_of_lt mask paperSignal512
      (ht₃_gt t₃ (Set.Ioo_subset_Icc_self ht₃_ioo)) (by decide : mask 1 = false)⟩

end InpaintingProblem

end Papers.arxiv_2207_14480

end
