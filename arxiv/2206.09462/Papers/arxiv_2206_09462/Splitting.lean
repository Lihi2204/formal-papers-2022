module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Radu Ioan Boț and Dang-Khoa Nguyen, "Fast Krasnosel'skii-Mann algorithm with a convergence rate of
the fixed point iteration of o(1/k)", arXiv:2206.09462 (revised Aug 2023),
https://arxiv.org/abs/2206.09462. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2206_09462.Convergence

import PaperLib.Optimization.FirstOrder.BoundedRegularity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Splitting Applications and Numerical Experiment Models for Fast KM

Sections 4 and 5 of Boț and Nguyen (`arXiv:2206.09462`, revised Aug 2023;
`fastkm20230824.tex`):

- **Corollary 4.1**: application of the Fast KM algorithm to the Davis–Yin
  three-operator splitting operator `davisYinOp A B C γ` (`0 < γ ≤ 2β`, `0 < s ≤ 2 - γ / (2β)`),
  yielding weak convergence to a fixed point `xStar` whose resolvent shadow `resolvent B γ xStar`
  solves `0 ∈ (A + B + C)(x)` together with $o(1 / k)$ velocity and residual rates.
- **Explicit splitting specializations (`fastkm20230824.tex:616-670`)**:
  - Resolvent / proximal point (`B = ofFun 0`, `C = 0`, `γ > 0`, `0 < s ≤ 2`).
  - Forward-backward (`B = ofFun 0`, `0 < γ ≤ 2β`, `0 < s ≤ 2 - γ / (2β)`).
  - Douglas–Rachford (`C = 0`, `γ > 0`, `0 < s ≤ 2`).
- **Section 5.1**: skew-symmetric block matrix operator
  `skewBlockMatrix n M` / `skewBlockCLM n M` on `EuclideanSpace ℝ (Fin (n + n))` (`M ≠ 1`),
  maximal monotonicity, unique fixed point `0` of `resolvent (ofFun (skewBlockCLM n M)) 1`,
  `(1 / 2)`-averagedness, and Fast KM convergence at `s = 2` from `(1_n, 0_n)`.
- **Section 5.2**: convex feasibility problem `nonnegOrthant (2 * n) ∩
  hyperplaneSet u ν`, equality with `zeroSet (opAdd (convexNormalCone ...) (convexNormalCone ...))`,
  Douglas–Rachford operator formula via `Metric.nearestPointProj`, Fast KM convergence at `s = 2`,
  the concrete `n = 1, u = (1, 5)^T, ν = 6` benchmark witness, and an infinite-dimensional
  `lp (fun _ : ℕ ↦ ℝ) 2` witness.

## Main declarations

- `Papers.arxiv_2206_09462.fastKM_davisYin_converges`
- `Papers.arxiv_2206_09462.fastKM_resolvent_converges`,
  `Papers.arxiv_2206_09462.fastKM_forwardBackward_converges`,
  `Papers.arxiv_2206_09462.fastKM_douglasRachford_converges`
- `Papers.arxiv_2206_09462.skewBlockMatrix`,
  `Papers.arxiv_2206_09462.skewBlockMatrix_def`,
  `Papers.arxiv_2206_09462.skewBlockCLM`,
  `Papers.arxiv_2206_09462.skewBlockCLM_def`,
  `Papers.arxiv_2206_09462.skewStartVec`,
  `Papers.arxiv_2206_09462.skewStartVec_def`,
  `Papers.arxiv_2206_09462.skewBlockResolvent`,
  `Papers.arxiv_2206_09462.skewBlockResolvent_def`,
  `Papers.arxiv_2206_09462.isMaximalMonotone_skewBlockCLM`,
  `Papers.arxiv_2206_09462.fixedPoints_resolvent_skewBlockCLM`,
  `Papers.arxiv_2206_09462.isAveragedIoc_resolvent_skewBlockCLM`,
  `Papers.arxiv_2206_09462.fastKM_skewBlock_converges`
- `Papers.arxiv_2206_09462.nonnegOrthant`,
  `Papers.arxiv_2206_09462.nonnegOrthant_def`,
  `Papers.arxiv_2206_09462.hyperplaneSet`,
  `Papers.arxiv_2206_09462.hyperplaneSet_def`,
  `Papers.arxiv_2206_09462.setFeasibilityDROp`,
  `Papers.arxiv_2206_09462.setFeasibilityDROp_def`,
  `Papers.arxiv_2206_09462.l2NonnegCone`,
  `Papers.arxiv_2206_09462.l2NonnegCone_def`,
  `Papers.arxiv_2206_09462.inter_eq_zeroSet_opAdd_convexNormalCone`,
  `Papers.arxiv_2206_09462.douglasRachfordOp_nonnegOrthant_hyperplaneSet`,
  `Papers.arxiv_2206_09462.fastKM_feasibility_dr_converges`,
  `Papers.arxiv_2206_09462.fastKM_feasibility_dr_shadow_converges`,
  `Papers.arxiv_2206_09462.fastKM_feasibility_dr_benchmark_witness`,
  `Papers.arxiv_2206_09462.fastKM_l2_feasibility_dr_witness`

## Source correspondence

- `\label{sec:split}`, `\label{os:T-DY}`:
  `fastKM_davisYin_converges`.
- `\label{coro:fDY}`, `\label{coro:fDY:ii}`:
  `fastKM_davisYin_converges`.
- `fastkm20230824.tex:616-670`: `fastKM_resolvent_converges`,
  `fastKM_forwardBackward_converges`, `fastKM_douglasRachford_converges`.
- `\label{subsec51}` (`fastkm20230824.tex:680-715`): `skewBlockMatrix`, `skewBlockCLM`,
  `skewStartVec`, `skewBlockResolvent`, `isMaximalMonotone_skewBlockCLM`,
  `fixedPoints_resolvent_skewBlockCLM`, `isAveragedIoc_resolvent_skewBlockCLM`,
  `fastKM_skewBlock_converges`.
- `\label{subsec52}`, `\label{intersection}` (`fastkm20230824.tex:777-801, 887`):
  `nonnegOrthant`, `hyperplaneSet`, `setFeasibilityDROp`, `l2NonnegCone`,
  `inter_eq_zeroSet_opAdd_convexNormalCone`, `douglasRachfordOp_nonnegOrthant_hyperplaneSet`,
  `fastKM_feasibility_dr_converges`, `fastKM_feasibility_dr_shadow_converges`,
  `fastKM_feasibility_dr_benchmark_witness`, `fastKM_l2_feasibility_dr_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_09462

open Asymptotics Filter Matrix MonotoneOperator Set Topology
open scoped InnerProductSpace

/-! ### Section 4: Fast Davis–Yin, Forward-Backward, Douglas–Rachford, and Resolvent Splitting -/

section SplittingMethods

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone operators `A, B` on a complete real inner product space `H`, a
`β`-cocoercive operator `C` (`0 < β`), `0 < γ ≤ 2β`, a nonempty zero set
`(zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty`, `α > 2`, and `0 < s ≤ 2 - γ / (2β)`, the
`fastKM` sequence generated by `davisYinOp A B C γ` converges weakly to a unique fixed point
`xStar` whose shadow `resolvent B γ xStar` lies in `zeroSet (opAdd A (opAdd B (ofFun C)))`, and
both velocity and residual decay as `o(1 / k)`. -/
theorem fastKM_davisYin_converges {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {C : H → H} {β γ α s : ℝ} (hC : IsCocoercive β C)
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 2 * β)
    (hzer : (zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 2 - γ / (2 * β)) (x₀ x₁ : H) :
    (∃! xStar : H, xStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
        resolvent B γ xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (davisYinOp A B C γ) α s x₀ x₁ k))
          atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (davisYinOp A B C γ) α s x₀ x₁ k -
            fastKM (davisYinOp A B C γ) α s x₀ x₁ (k - 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (davisYinOp A B C γ) α s x₀ x₁ (k - 1) -
            davisYinOp A B C γ (fastKM (davisYinOp A B C γ) α s x₀ x₁ (k - 1))‖) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ fastKM (davisYinOp A B C γ) α s x₀ x₁ k -
          fastKM (davisYinOp A B C γ) α s x₀ x₁ (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦ fastKM (davisYinOp A B C γ) α s x₀ x₁ (k - 1) -
          davisYinOp A B C γ (fastKM (davisYinOp A B C γ) α s x₀ x₁ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  have havg := isAveragedIoc_davisYinOp hA hB hC hβ hγ0 hγ1
  have hden : 0 < 4 * β - γ := by linarith
  have hs_inv : s ≤ 1 / (2 * β / (4 * β - γ)) := by
    have heq : 1 / (2 * β / (4 * β - γ)) = 2 - γ / (2 * β) := by
      field_simp [hβ.ne', hden.ne']
      ring
    linarith
  have hfix : (Function.fixedPoints (davisYinOp A B C γ)).Nonempty := by
    obtain ⟨z, hz⟩ := hzer
    rw [zeroSet_opAdd_eq_image_fixedPoints_davisYinOp hA hB C hγ0] at hz
    obtain ⟨xStar, hxStar, _⟩ := hz
    exact ⟨xStar, hxStar⟩
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, hxStar_uniq⟩ :=
    fastKM_tendsto_toWeakSpace havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨hrate₁, hrate₂⟩ := fastKM_rate havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨ho₁, ho₂⟩ := fastKM_isLittleO_inv_nat havg hα hs0 hs_inv hfix x₀ x₁
  refine ⟨⟨xStar, ⟨hxStar_mem,
      mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hγ0 hxStar_mem, hxStar_lim⟩,
    fun y ⟨hy_fix, _, hy_lim⟩ ↦ hxStar_uniq y ⟨hy_fix, hy_lim⟩⟩, hrate₁, hrate₂, ho₁, ho₂⟩

/-- Resolvent (proximal point) specialization of Fast KM (`B = ofFun 0`, `C = 0`, `γ > 0`,
`0 < s ≤ 2`): weak convergence of `fastKM (resolvent A γ) α s x₀ x₁` to a unique zero of `A`
with `o(1 / k)` velocity and residual rates. -/
theorem fastKM_resolvent_converges {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ α s : ℝ} (hγ : 0 < γ) (hzer : (zeroSet A).Nonempty)
    (hα : 2 < α) (hs0 : 0 < s) (hs2 : s ≤ 2) (x₀ x₁ : H) :
    (∃! xStar : H, xStar ∈ zeroSet A ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (resolvent A γ) α s x₀ x₁ k))
          atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (resolvent A γ) α s x₀ x₁ k -
            fastKM (resolvent A γ) α s x₀ x₁ (k - 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (resolvent A γ) α s x₀ x₁ (k - 1) -
            resolvent A γ (fastKM (resolvent A γ) α s x₀ x₁ (k - 1))‖) atTop (𝓝 0) ∧
      (fun k : ℕ ↦ fastKM (resolvent A γ) α s x₀ x₁ k -
          fastKM (resolvent A γ) α s x₀ x₁ (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦ fastKM (resolvent A γ) α s x₀ x₁ (k - 1) -
          resolvent A γ (fastKM (resolvent A γ) α s x₀ x₁ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  have havg : IsAveragedIoc (1 / 2) (resolvent A γ) :=
    isAveragedIoc_of_isFirmlyNonexpansive (hA.isFirmlyNonexpansive_resolvent hγ)
  have hs_inv : s ≤ 1 / (1 / 2 : ℝ) := by norm_num; exact hs2
  have hfix : (Function.fixedPoints (resolvent A γ)).Nonempty := by
    rwa [hA.fixedPoints_resolvent hγ]
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, hxStar_uniq⟩ :=
    fastKM_tendsto_toWeakSpace havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨hrate₁, hrate₂⟩ := fastKM_rate havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨ho₁, ho₂⟩ := fastKM_isLittleO_inv_nat havg hα hs0 hs_inv hfix x₀ x₁
  rw [hA.fixedPoints_resolvent hγ] at hxStar_mem
  refine ⟨⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, fun y ⟨hy_zer, hy_lim⟩ ↦ ?_⟩,
    hrate₁, hrate₂, ho₁, ho₂⟩
  exact hxStar_uniq y ⟨by rwa [hA.fixedPoints_resolvent hγ], hy_lim⟩

/-- Forward-backward specialization of Fast KM (`B = ofFun 0`, `0 < γ ≤ 2β`,
`0 < s ≤ 2 - γ / (2β)`): weak convergence of `fastKM (forwardBackwardOp A C γ) α s x₀ x₁`
to a unique zero of `A + ofFun C` with `o(1 / k)` velocity and residual rates. -/
theorem fastKM_forwardBackward_converges {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} {β γ α s : ℝ} (hC : IsCocoercive β C) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 2 * β) (hzer : (zeroSet (opAdd A (ofFun C))).Nonempty)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 2 - γ / (2 * β)) (x₀ x₁ : H) :
    (∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun C)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (forwardBackwardOp A C γ) α s x₀ x₁ k))
          atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (forwardBackwardOp A C γ) α s x₀ x₁ k -
            fastKM (forwardBackwardOp A C γ) α s x₀ x₁ (k - 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (forwardBackwardOp A C γ) α s x₀ x₁ (k - 1) -
            forwardBackwardOp A C γ (fastKM (forwardBackwardOp A C γ) α s x₀ x₁ (k - 1))‖)
          atTop (𝓝 0) ∧
      (fun k : ℕ ↦ fastKM (forwardBackwardOp A C γ) α s x₀ x₁ k -
          fastKM (forwardBackwardOp A C γ) α s x₀ x₁ (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦ fastKM (forwardBackwardOp A C γ) α s x₀ x₁ (k - 1) -
          forwardBackwardOp A C γ (fastKM (forwardBackwardOp A C γ) α s x₀ x₁ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  have havg := isAveragedIoc_forwardBackwardOp hA hC hβ hγ0 hγ1
  have hden : 0 < 4 * β - γ := by linarith
  have hs_inv : s ≤ 1 / (2 * β / (4 * β - γ)) := by
    have heq : 1 / (2 * β / (4 * β - γ)) = 2 - γ / (2 * β) := by
      field_simp [hβ.ne', hden.ne']
      ring
    linarith
  have hfix : (Function.fixedPoints (forwardBackwardOp A C γ)).Nonempty := by
    rwa [← zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp hA C hγ0]
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, hxStar_uniq⟩ :=
    fastKM_tendsto_toWeakSpace havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨hrate₁, hrate₂⟩ := fastKM_rate havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨ho₁, ho₂⟩ := fastKM_isLittleO_inv_nat havg hα hs0 hs_inv hfix x₀ x₁
  rw [← zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp hA C hγ0] at hxStar_mem
  refine ⟨⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, fun y ⟨hy_zer, hy_lim⟩ ↦ ?_⟩,
    hrate₁, hrate₂, ho₁, ho₂⟩
  exact hxStar_uniq y ⟨by rwa [← zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp hA C hγ0], hy_lim⟩

/-- Douglas–Rachford specialization of Fast KM (`C = 0`, `γ > 0`, `0 < s ≤ 2`): weak
convergence of `fastKM (douglasRachfordOp A B γ) α s x₀ x₁` to a unique fixed point `xStar`
whose shadow `resolvent B γ xStar` solves `0 ∈ (A + B)(x)`, with `o(1 / k)` rates. -/
theorem fastKM_douglasRachford_converges {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ α s : ℝ} (hγ : 0 < γ)
    (hzer : (zeroSet (opAdd A B)).Nonempty)
    (hα : 2 < α) (hs0 : 0 < s) (hs2 : s ≤ 2) (x₀ x₁ : H) :
    (∃! xStar : H, xStar ∈ Function.fixedPoints (douglasRachfordOp A B γ) ∧
        resolvent B γ xStar ∈ zeroSet (opAdd A B) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM (douglasRachfordOp A B γ) α s x₀ x₁ k))
          atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (douglasRachfordOp A B γ) α s x₀ x₁ k -
            fastKM (douglasRachfordOp A B γ) α s x₀ x₁ (k - 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (douglasRachfordOp A B γ) α s x₀ x₁ (k - 1) -
            douglasRachfordOp A B γ (fastKM (douglasRachfordOp A B γ) α s x₀ x₁ (k - 1))‖)
          atTop (𝓝 0) ∧
      (fun k : ℕ ↦ fastKM (douglasRachfordOp A B γ) α s x₀ x₁ k -
          fastKM (douglasRachfordOp A B γ) α s x₀ x₁ (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦ fastKM (douglasRachfordOp A B γ) α s x₀ x₁ (k - 1) -
          douglasRachfordOp A B γ (fastKM (douglasRachfordOp A B γ) α s x₀ x₁ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  have havg := isAveragedIoc_douglasRachfordOp hA hB hγ
  have hs_inv : s ≤ 1 / (1 / 2 : ℝ) := by norm_num; exact hs2
  have hfix : (Function.fixedPoints (douglasRachfordOp A B γ)).Nonempty := by
    obtain ⟨z, hz⟩ := hzer
    rw [zeroSet_opAdd_eq_image_fixedPoints_douglasRachfordOp hA hB hγ] at hz
    obtain ⟨xStar, hxStar, _⟩ := hz
    exact ⟨xStar, hxStar⟩
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, hxStar_uniq⟩ :=
    fastKM_tendsto_toWeakSpace havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨hrate₁, hrate₂⟩ := fastKM_rate havg hα hs0 hs_inv hfix x₀ x₁
  obtain ⟨ho₁, ho₂⟩ := fastKM_isLittleO_inv_nat havg hα hs0 hs_inv hfix x₀ x₁
  refine ⟨⟨xStar, ⟨hxStar_mem,
      mem_zeroSet_opAdd_of_isFixedPt_douglasRachfordOp hA hB hγ hxStar_mem, hxStar_lim⟩,
    fun y ⟨hy_fix, _, hy_lim⟩ ↦ hxStar_uniq y ⟨hy_fix, hy_lim⟩⟩, hrate₁, hrate₂, ho₁, ho₂⟩

end SplittingMethods

/-! ### Section 5.1: Skew-Symmetric Proximal Point Model -/

section SkewBlockExperiment

/-- Skew-symmetric `2n × 2n` matrix
$\frac{1}{M - 1}\begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$ used in `\label{subsec51}`. -/
@[expose] noncomputable def skewBlockMatrix (n : ℕ) (M : ℝ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (1 / (M - 1)) • Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0)

/-- Definitional equation for `skewBlockMatrix`. -/
@[simp] theorem skewBlockMatrix_def (n : ℕ) (M : ℝ) :
    skewBlockMatrix n M =
      (1 / (M - 1)) • Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0) := by
  rfl

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin (n + n))` induced by
`skewBlockMatrix n M`. -/
@[expose] noncomputable def skewBlockCLM (n : ℕ) (M : ℝ) :
    EuclideanSpace ℝ (Fin (n + n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
  (skewBlockMatrix n M).toEuclideanLin.toContinuousLinearMap

/-- Definitional equation for `skewBlockCLM`. -/
@[simp] theorem skewBlockCLM_def (n : ℕ) (M : ℝ) :
    skewBlockCLM n M = (skewBlockMatrix n M).toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Initial starting vector `(1_n, 0_n) ∈ EuclideanSpace ℝ (Fin (n + n))` from
`\label{subsec51}`. -/
@[expose] noncomputable def skewStartVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.addCases (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)))

/-- Definitional equation for `skewStartVec`. -/
@[simp] theorem skewStartVec_def (n : ℕ) :
    skewStartVec n = WithLp.toLp 2 (Fin.addCases (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))) := by
  rfl

/-- When `1 ≤ n`, `skewStartVec n` is nonzero. -/
theorem skewStartVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : skewStartVec n ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (n + n)) ↦
    v (Fin.castAdd n ⟨0, hn⟩)) h0
  simp only [skewStartVec_def, PiLp.zero_apply] at hcoord
  rw [Fin.addCases_left] at hcoord
  norm_num at hcoord

private lemma skewBlockMatrix_transpose (n : ℕ) (M : ℝ) :
    (skewBlockMatrix n M)ᵀ = -skewBlockMatrix n M := by
  ext i j
  simp only [skewBlockMatrix_def, Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp [Matrix.one_apply, eq_comm]

private lemma skewBlockMatrix_mul_self (n : ℕ) (M : ℝ) :
    skewBlockMatrix n M * skewBlockMatrix n M =
      (-((1 / (M - 1)) ^ 2)) • (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := by
  rw [skewBlockMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hblocks :
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 *
        Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 =
        -(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.one_mul, zero_add,
      add_zero]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hmul :
      Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0) =
        -(1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply,
      Matrix.one_apply]
    have hs := finSumFinEquiv.symm.sum_comp (fun k : Fin n ⊕ Fin n ↦
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 (finSumFinEquiv.symm i) k *
        Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 k (finSumFinEquiv.symm j))
    change (∑ x : Fin (n + n),
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm x) *
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0
        (finSumFinEquiv.symm x) (finSumFinEquiv.symm j)) = _
    rw [hs]
    have hij := congrArg (fun M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      M' (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) hblocks
    simpa [Matrix.mul_apply, Matrix.one_apply, finSumFinEquiv.symm.apply_eq_iff_eq] using hij
  rw [hmul, smul_neg, ← neg_smul, sq]

/-- Skew-symmetry inner product identity `⟪x, skewBlockCLM n M x⟫_ℝ = 0`. -/
theorem inner_skewBlockCLM_self_eq_zero (n : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin (n + n))) :
    ⟪x, skewBlockCLM n M x⟫_ℝ = 0 := by
  have hadj : ⟪x, (skewBlockMatrix n M).toEuclideanLin x⟫_ℝ =
      ⟪(skewBlockMatrix n M)ᴴ.toEuclideanLin x, x⟫_ℝ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hneg : (skewBlockMatrix n M)ᴴ.toEuclideanLin x =
      -((skewBlockMatrix n M).toEuclideanLin x) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, skewBlockMatrix_transpose, map_neg]
    rfl
  rw [skewBlockCLM_def, LinearMap.coe_toContinuousLinearMap']
  rw [hneg, inner_neg_left, real_inner_comm ((skewBlockMatrix n M).toEuclideanLin x) x] at hadj
  rw [real_inner_comm]
  linarith

/-- `ofFun (skewBlockCLM n M)` is maximally monotone on `EuclideanSpace ℝ (Fin (n + n))`. -/
theorem isMaximalMonotone_skewBlockCLM (n : ℕ) (M : ℝ) :
    IsMaximalMonotone (ofFun (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ skewBlockCLM n M x)) :=
  isMaximalMonotone_ofFun_continuousLinearMap fun x ↦
    le_of_eq (inner_skewBlockCLM_self_eq_zero n M x).symm

/-- For `M ≠ 1`, `skewBlockCLM n M` has trivial kernel `{0}`. -/
theorem skewBlockCLM_eq_zero_iff (n : ℕ) {M : ℝ} (hM : M ≠ 1)
    (x : EuclideanSpace ℝ (Fin (n + n))) :
    skewBlockCLM n M x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have hsq : skewBlockCLM n M (skewBlockCLM n M x) =
      (-((1 / (M - 1)) ^ 2)) • x := by
    have hmul :
        ((skewBlockMatrix n M * skewBlockMatrix n M).toEuclideanLin x) =
          (-((1 / (M - 1)) ^ 2)) • x := by
      rw [skewBlockMatrix_mul_self, map_smul, LinearMap.smul_apply]
      have hid : (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).toEuclideanLin x = x := by
        ext i
        simp [Matrix.toEuclideanLin]
      rw [hid]
    have hcomp :
        (skewBlockMatrix n M).toEuclideanLin ((skewBlockMatrix n M).toEuclideanLin x) =
          (skewBlockMatrix n M * skewBlockMatrix n M).toEuclideanLin x := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [skewBlockCLM_def, LinearMap.coe_toContinuousLinearMap', hcomp, hmul]
  rw [hx, map_zero] at hsq
  have hc : -((1 / (M - 1)) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (one_div_ne_zero (sub_ne_zero.mpr hM)))
  exact (smul_eq_zero.mp hsq.symm).resolve_left hc

/-- For `M ≠ 1`, the resolvent of `skewBlockCLM n M` has `{0}` as its unique fixed point set. -/
theorem fixedPoints_resolvent_skewBlockCLM (n : ℕ) {M : ℝ} (hM : M ≠ 1) :
    Function.fixedPoints (resolvent (ofFun (fun x ↦ skewBlockCLM n M x)) 1) = {0} := by
  rw [(isMaximalMonotone_skewBlockCLM n M).fixedPoints_resolvent zero_lt_one, zeroSet_ofFun]
  ext x
  exact skewBlockCLM_eq_zero_iff n hM x

/-- The resolvent of `skewBlockCLM n M` is `(1 / 2)`-averaged. -/
theorem isAveragedIoc_resolvent_skewBlockCLM (n : ℕ) (M : ℝ) :
    IsAveragedIoc (1 / 2) (resolvent (ofFun (fun x ↦ skewBlockCLM n M x)) 1) :=
  isAveragedIoc_of_isFirmlyNonexpansive
    ((isMaximalMonotone_skewBlockCLM n M).isFirmlyNonexpansive_resolvent zero_lt_one)

/-- Resolvent operator `resolvent (ofFun (skewBlockCLM n M)) 1` for `\label{subsec51}`. -/
@[expose] noncomputable def skewBlockResolvent (n : ℕ) (M : ℝ) :
    EuclideanSpace ℝ (Fin (n + n)) → EuclideanSpace ℝ (Fin (n + n)) :=
  resolvent (ofFun (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ skewBlockCLM n M x)) 1

/-- Definitional equation for `skewBlockResolvent`. -/
@[simp] theorem skewBlockResolvent_def (n : ℕ) (M : ℝ) :
    skewBlockResolvent n M =
      resolvent (ofFun (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ skewBlockCLM n M x)) 1 :=
  rfl

/-- For `M ≠ 1`, `α > 2`, and step size `s = 2`, the `fastKM` iteration applied to
`skewBlockResolvent n M` from `(skewStartVec n, skewStartVec n)` converges weakly to `0` with
`o(1 / k)` velocity and residual rates. -/
theorem fastKM_skewBlock_converges (n : ℕ) {M α : ℝ} (hM : M ≠ 1) (hα : 2 < α) :
    Tendsto
        (fun k ↦ toWeakSpace ℝ _
          (fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) k))
        atTop (𝓝 (toWeakSpace ℝ _ 0)) ∧
      Tendsto
        (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) k -
            fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) (k - 1)‖)
        atTop (𝓝 0) ∧
      Tendsto
        (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) (k - 1) -
            skewBlockResolvent n M
              (fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) (k - 1))‖)
        atTop (𝓝 0) ∧
      (fun k : ℕ ↦
          fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) k -
            fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦
          fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) (k - 1) -
            skewBlockResolvent n M
              (fastKM (skewBlockResolvent n M) α 2 (skewStartVec n) (skewStartVec n) (k - 1)))
        =o[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  have hzer :
      (zeroSet (ofFun (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ skewBlockCLM n M x))).Nonempty :=
    ⟨0, by simp [zeroSet_ofFun]⟩
  obtain ⟨⟨xStar, ⟨hxStar, hxLim⟩, _⟩, hr₁, hr₂, ho₁, ho₂⟩ :=
    fastKM_resolvent_converges (isMaximalMonotone_skewBlockCLM n M) zero_lt_one hzer hα
      (by norm_num) (le_refl 2) (skewStartVec n) (skewStartVec n)
  rw [zeroSet_ofFun, Set.mem_ofPred_eq, skewBlockCLM_eq_zero_iff n hM] at hxStar
  subst hxStar
  exact ⟨hxLim, hr₁, hr₂, ho₁, ho₂⟩

end SkewBlockExperiment

/-! ### Section 5.2: Nonnegative Orthant and Hyperplane Feasibility via Douglas–Rachford -/

section FeasibilityExperiment

/-- Nonnegative orthant $\mathbb{R}_+^m \subseteq \mathbb{R}^m$. -/
@[expose] def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional equation for `nonnegOrthant`. -/
@[simp] theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ x i} :=
  rfl

/-- Hyperplane $H_{u, \nu} = \{x \in H \mid \langle x, u \rangle = \nu\}$. -/
@[expose] def hyperplaneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (ν : ℝ) : Set H :=
  {x | ⟪x, u⟫_ℝ = ν}

/-- Definitional equation for `hyperplaneSet`. -/
@[simp] theorem hyperplaneSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (ν : ℝ) :
    hyperplaneSet u ν = {x : H | ⟪x, u⟫_ℝ = ν} :=
  rfl

/-- `nonnegOrthant m` is nonempty (contains `0`). -/
theorem nonempty_nonnegOrthant (m : ℕ) : (nonnegOrthant m).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `nonnegOrthant m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) := by
  have heq : nonnegOrthant m = ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x i} := by
    ext x
    simp [nonnegOrthant_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)

/-- `nonnegOrthant m` is convex. -/
theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `hyperplaneSet u ν` is closed in any real inner product space `H`. -/
theorem isClosed_hyperplaneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (ν : ℝ) : IsClosed (hyperplaneSet u ν) :=
  isClosed_singleton.preimage (continuous_id.inner continuous_const)

/-- `hyperplaneSet u ν` is convex in any real inner product space `H`. -/
theorem convex_hyperplaneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (ν : ℝ) : Convex ℝ (hyperplaneSet u ν) := by
  intro x hx y hy a b _ _ hab
  simp only [hyperplaneSet_def, Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy, ← add_mul, hab, one_mul]

/-- Whenever `u ≠ 0`, `hyperplaneSet u ν` is nonempty. -/
theorem nonempty_hyperplaneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} (hu : u ≠ 0) (ν : ℝ) : (hyperplaneSet u ν).Nonempty := by
  refine ⟨(ν / ‖u‖ ^ 2) • u, ?_⟩
  simp only [hyperplaneSet_def, Set.mem_ofPred_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  field_simp [hnorm]

/-- Normal-cone zero-set characterization of intersections:
`C₁ ∩ C₂ = zeroSet (opAdd (convexNormalCone C₁) (convexNormalCone C₂))`. -/
theorem inter_eq_zeroSet_opAdd_convexNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (C₁ C₂ : Set H) :
    C₁ ∩ C₂ =
      zeroSet (opAdd (VariationalAnalysis.convexNormalCone C₁)
        (VariationalAnalysis.convexNormalCone C₂)) := by
  ext x
  simp only [Set.mem_inter_iff, mem_zeroSet_iff, mem_opAdd_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    exact ⟨0, ⟨hx₁, fun _ _ ↦ by simp⟩, 0, ⟨hx₂, fun _ _ ↦ by simp⟩, add_zero 0⟩
  · rintro ⟨_, ⟨hx₁, _⟩, _, ⟨hx₂, _⟩, _⟩
    exact ⟨hx₁, hx₂⟩

/-- Douglas–Rachford splitting operator for two subsets `C₁, C₂ ⊆ H`:
`x ↦ P_{C₁}(2 P_{C₂}(x) - x) + x - P_{C₂}(x)`. -/
@[expose] noncomputable def setFeasibilityDROp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (C₁ C₂ : Set H) (x : H) : H :=
  Metric.nearestPointProj C₁ ((2 : ℝ) • Metric.nearestPointProj C₂ x - x) +
    x - Metric.nearestPointProj C₂ x

/-- Definitional equation for `setFeasibilityDROp`. -/
@[simp] theorem setFeasibilityDROp_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (C₁ C₂ : Set H) (x : H) :
    setFeasibilityDROp C₁ C₂ x =
      Metric.nearestPointProj C₁ ((2 : ℝ) • Metric.nearestPointProj C₂ x - x) +
        x - Metric.nearestPointProj C₂ x :=
  rfl

/-- Explicit projection formula for the Douglas–Rachford operator on
`(nonnegOrthant (2 * n), hyperplaneSet u ν)` when `u ≠ 0`. -/
theorem douglasRachfordOp_nonnegOrthant_hyperplaneSet (n : ℕ)
    {u : EuclideanSpace ℝ (Fin (2 * n))} (hu : u ≠ 0) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    douglasRachfordOp (VariationalAnalysis.convexNormalCone (nonnegOrthant (2 * n)))
        (VariationalAnalysis.convexNormalCone (hyperplaneSet u ν)) 1 x =
      setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν) x := by
  rw [douglasRachfordOp_apply,
    resolvent_convexNormalCone_eq_nearestPointProj (nonempty_hyperplaneSet hu ν)
      (isClosed_hyperplaneSet u ν) (convex_hyperplaneSet u ν) zero_lt_one,
    resolvent_convexNormalCone_eq_nearestPointProj (nonempty_nonnegOrthant (2 * n))
      (isClosed_nonnegOrthant (2 * n)) (convex_nonnegOrthant (2 * n)) zero_lt_one,
    setFeasibilityDROp_def]

/-- For `u ≠ 0` with `(nonnegOrthant (2 * n) ∩ hyperplaneSet u ν).Nonempty`, `α > 2`, and
`0 < s ≤ 2`, the `fastKM` iteration on `setFeasibilityDROp (nonnegOrthant (2 * n))
(hyperplaneSet u ν)` converges weakly to a unique fixed point `xStar` whose projection
`Metric.nearestPointProj (hyperplaneSet u ν) xStar` lies in
`nonnegOrthant (2 * n) ∩ hyperplaneSet u ν`, with `o(1 / k)` velocity and residual rates. -/
theorem fastKM_feasibility_dr_converges (n : ℕ) {u : EuclideanSpace ℝ (Fin (2 * n))}
    (hu : u ≠ 0) (ν : ℝ)
    (hne : (nonnegOrthant (2 * n) ∩ hyperplaneSet u ν).Nonempty)
    {α s : ℝ} (hα : 2 < α) (hs0 : 0 < s) (hs2 : s ≤ 2)
    (x₀ x₁ : EuclideanSpace ℝ (Fin (2 * n))) :
    (∃! xStar : EuclideanSpace ℝ (Fin (2 * n)),
        xStar ∈ Function.fixedPoints
            (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν)) ∧
        Metric.nearestPointProj (hyperplaneSet u ν) xStar ∈
          nonnegOrthant (2 * n) ∩ hyperplaneSet u ν ∧
        Tendsto
          (fun k ↦ toWeakSpace ℝ _
            (fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
              α s x₀ x₁ k))
          atTop (𝓝 (toWeakSpace ℝ _ xStar))) ∧
      Tendsto
        (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
              α s x₀ x₁ k -
            fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
              α s x₀ x₁ (k - 1)‖)
        atTop (𝓝 0) ∧
      Tendsto
        (fun k : ℕ ↦ (k : ℝ) *
          ‖fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
              α s x₀ x₁ (k - 1) -
            setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν)
              (fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
                α s x₀ x₁ (k - 1))‖)
        atTop (𝓝 0) ∧
      (fun k : ℕ ↦
          fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
            α s x₀ x₁ k -
          fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
            α s x₀ x₁ (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦
          fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
            α s x₀ x₁ (k - 1) -
          setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν)
            (fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν))
              α s x₀ x₁ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  let A := VariationalAnalysis.convexNormalCone (nonnegOrthant (2 * n))
  let B := VariationalAnalysis.convexNormalCone (hyperplaneSet u ν)
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (nonempty_nonnegOrthant (2 * n))
      (isClosed_nonnegOrthant (2 * n)) (convex_nonnegOrthant (2 * n))
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone (nonempty_hyperplaneSet hu ν)
      (isClosed_hyperplaneSet u ν) (convex_hyperplaneSet u ν)
  have hzer : (zeroSet (opAdd A B)).Nonempty := by
    rwa [← inter_eq_zeroSet_opAdd_convexNormalCone]
  have hT_eq : douglasRachfordOp A B 1 =
      setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν) :=
    funext (douglasRachfordOp_nonnegOrthant_hyperplaneSet n hu ν)
  have hresB_eq : ∀ x, resolvent B 1 x = Metric.nearestPointProj (hyperplaneSet u ν) x :=
    resolvent_convexNormalCone_eq_nearestPointProj (nonempty_hyperplaneSet hu ν)
      (isClosed_hyperplaneSet u ν) (convex_hyperplaneSet u ν) zero_lt_one
  have hconv := fastKM_douglasRachford_converges hA hB zero_lt_one hzer hα hs0 hs2 x₀ x₁
  simpa only [hT_eq, hresB_eq, inter_eq_zeroSet_opAdd_convexNormalCone] using hconv

/-- Douglas–Rachford shadow sequence convergence and feasibility residual decay for
`\label{subsec52}` and `\label{intersection}`: for the unique weak limit `xStar` of
`fastKM (setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν)) α s x₀ x₁`, the
hyperplane projection `Metric.nearestPointProj (hyperplaneSet u ν) (x k)` converges weakly to
the feasible point `Metric.nearestPointProj (hyperplaneSet u ν) xStar ∈
nonnegOrthant (2 * n) ∩ hyperplaneSet u ν`, and the feasibility gap
`‖P_{H_{u,ν}}(x_{k-1}) - P_{ℝ_+^{2n}}(P_{H_{u,ν}}(x_{k-1}))‖` satisfies the termination
criterion `\label{intersection}` at rate `o(1 / k)`. -/
theorem fastKM_feasibility_dr_shadow_converges (n : ℕ) {u : EuclideanSpace ℝ (Fin (2 * n))}
    (hu : u ≠ 0) (ν : ℝ)
    (hne : (nonnegOrthant (2 * n) ∩ hyperplaneSet u ν).Nonempty)
    {α s : ℝ} (hα : 2 < α) (hs0 : 0 < s) (hs2 : s ≤ 2)
    (x₀ x₁ : EuclideanSpace ℝ (Fin (2 * n))) :
    let T := setFeasibilityDROp (nonnegOrthant (2 * n)) (hyperplaneSet u ν)
    let x := fastKM T α s x₀ x₁
    ∃! xStar : EuclideanSpace ℝ (Fin (2 * n)),
      xStar ∈ Function.fixedPoints T ∧
      Metric.nearestPointProj (hyperplaneSet u ν) xStar ∈
        nonnegOrthant (2 * n) ∩ hyperplaneSet u ν ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (x k)) atTop (𝓝 (toWeakSpace ℝ _ xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (Metric.nearestPointProj (hyperplaneSet u ν) (x k)))
        atTop (𝓝 (toWeakSpace ℝ _ (Metric.nearestPointProj (hyperplaneSet u ν) xStar))) ∧
      (fun k : ℕ ↦
        Metric.nearestPointProj (hyperplaneSet u ν) (x (k - 1)) -
          Metric.nearestPointProj (nonnegOrthant (2 * n))
            (Metric.nearestPointProj (hyperplaneSet u ν) (x (k - 1)))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  intro T x
  let C₁ := nonnegOrthant (2 * n)
  let C₂ := hyperplaneSet u ν
  let A := VariationalAnalysis.convexNormalCone C₁
  let B := VariationalAnalysis.convexNormalCone C₂
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (nonempty_nonnegOrthant (2 * n))
      (isClosed_nonnegOrthant (2 * n)) (convex_nonnegOrthant (2 * n))
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone (nonempty_hyperplaneSet hu ν)
      (isClosed_hyperplaneSet u ν) (convex_hyperplaneSet u ν)
  have hresB_eq : ∀ z, resolvent B 1 z = Metric.nearestPointProj C₂ z :=
    resolvent_convexNormalCone_eq_nearestPointProj (nonempty_hyperplaneSet hu ν)
      (isClosed_hyperplaneSet u ν) (convex_hyperplaneSet u ν) zero_lt_one
  have hresA_eq : ∀ z, resolvent A 1 z = Metric.nearestPointProj C₁ z :=
    resolvent_convexNormalCone_eq_nearestPointProj (nonempty_nonnegOrthant (2 * n))
      (isClosed_nonnegOrthant (2 * n)) (convex_nonnegOrthant (2 * n)) zero_lt_one
  obtain ⟨⟨xStar, ⟨hxStar_fix, hxStar_mem, hx_weak⟩, hxStar_uniq⟩, _, _, _, ho_res⟩ :=
    fastKM_feasibility_dr_converges n hu ν hne hα hs0 hs2 x₀ x₁
  have hP2_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ _ (Metric.nearestPointProj C₂ (x k)))
        atTop (𝓝 (toWeakSpace ℝ _ (Metric.nearestPointProj C₂ xStar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_weak ⊢
    intro φ
    have hP2_clm : ∃ f : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ,
        ∀ z, Metric.nearestPointProj C₂ z = z + ((ν - f z) / ‖u‖ ^ 2) • u := by
      refine ⟨innerSL ℝ u, fun z ↦ ?_⟩
      change Metric.nearestPointProj C₂ z = z + ((ν - ⟪u, z⟫_ℝ) / ‖u‖ ^ 2) • u
      let w : EuclideanSpace ℝ (Fin (2 * n)) := z + ((ν - ⟪u, z⟫_ℝ) / ‖u‖ ^ 2) • u
      have hw : w ∈ C₂ := by
        simp only [C₂, w, hyperplaneSet_def, Set.mem_ofPred_eq, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm z u]
        have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
        field_simp [hu2]
        ring
      have horth : ∀ y ∈ C₂, 2 * ⟪z - w, y - w⟫_ℝ ≤ ‖y - w‖ ^ 2 := by
        intro y hy
        simp only [C₂, hyperplaneSet_def, Set.mem_ofPred_eq] at hy
        have hdiff1 : z - w = (-((ν - ⟪u, z⟫_ℝ) / ‖u‖ ^ 2)) • u := by
          dsimp [w]
          module
        have hinner0 : ⟪z - w, y - w⟫_ℝ = 0 := by
          rw [hdiff1, real_inner_smul_left, inner_sub_right]
          have hwy : ⟪u, w⟫_ℝ = ν := by
            have hwu : ⟪w, u⟫_ℝ = ν := hw
            simpa only [real_inner_comm] using hwu
          have huy : ⟪u, y⟫_ℝ = ν := by
            simpa only [real_inner_comm] using hy
          rw [hwy, huy, sub_self, mul_zero]
        rw [hinner0, mul_zero]
        exact sq_nonneg _
      have hw_mem : w ∈ Metric.metricProjSet C₂ z :=
        Metric.mem_metricProjSet_iff_inner_le_norm_sq.mpr ⟨hw, horth⟩
      have hunp : z ∈ Metric.unpSet C₂ := by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_hyperplaneSet hu ν)
          (isClosed_hyperplaneSet u ν) (convex_hyperplaneSet u ν)]
        exact Set.mem_univ z
      exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hw_mem).symm
    obtain ⟨f, hP2_eq⟩ := hP2_clm
    have hcongr : (fun k ↦ φ (Metric.nearestPointProj C₂ (x k))) =
        (fun k ↦ φ (x k) + ((ν - f (x k)) / ‖u‖ ^ 2) * φ u) := by
      funext k
      rw [hP2_eq (x k), map_add, map_smul, smul_eq_mul]
    rw [hcongr, hP2_eq xStar, map_add, map_smul, smul_eq_mul]
    exact (hx_weak φ).add
      (((tendsto_const_nhds.sub (hx_weak f)).div_const (‖u‖ ^ 2)).mul_const (φ u))
  have hshadow_res :
      (fun k : ℕ ↦
        Metric.nearestPointProj C₂ (x (k - 1)) -
          Metric.nearestPointProj C₁ (Metric.nearestPointProj C₂ (x (k - 1)))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    let p₂ : ℕ → EuclideanSpace ℝ (Fin (2 * n)) := fun k ↦ Metric.nearestPointProj C₂ (x (k - 1))
    let q : ℕ → EuclideanSpace ℝ (Fin (2 * n)) := fun k ↦
      Metric.nearestPointProj C₁ ((2 : ℝ) • p₂ k - x (k - 1))
    have hnonexp : ∀ k : ℕ, ‖p₂ k - Metric.nearestPointProj C₁ (p₂ k)‖ ≤
        2 * ‖x (k - 1) - T (x (k - 1))‖ := fun k ↦ by
      have hp₂_res : p₂ k = resolvent B 1 (x (k - 1)) := (hresB_eq (x (k - 1))).symm
      have hq_res : q k = resolvent A 1 ((2 : ℝ) • p₂ k - x (k - 1)) :=
        (hresA_eq ((2 : ℝ) • p₂ k - x (k - 1))).symm
      have hT_eq : T (x (k - 1)) = q k + x (k - 1) - p₂ k := by
        simp only [T, setFeasibilityDROp_def, C₁, C₂, p₂, q]
      have hres_diff : x (k - 1) - T (x (k - 1)) = p₂ k - q k := by
        rw [hT_eq]
        abel
      have hsubA : (2 : ℝ) • p₂ k - x (k - 1) - q k ∈ A (q k) := by
        have hmem := hA.sub_resolvent_mem zero_lt_one ((2 : ℝ) • p₂ k - x (k - 1))
        rw [← hq_res] at hmem
        simpa only [inv_one, one_smul] using hmem
      have hmem_C₁ : q k ∈ C₁ := (VariationalAnalysis.mem_convexNormalCone_iff.mp hsubA).1
      have hproj_q : Metric.nearestPointProj C₁ (q k) = q k :=
        Metric.nearestPointProj_of_mem hmem_C₁
      have hproj_le : ‖Metric.nearestPointProj C₁ (q k) - Metric.nearestPointProj C₁ (p₂ k)‖ ≤
          ‖q k - p₂ k‖ :=
        Metric.norm_nearestPointProj_sub_le (nonempty_nonnegOrthant (2 * n))
          (isClosed_nonnegOrthant (2 * n)) (convex_nonnegOrthant (2 * n)) (q k) (p₂ k)
      calc ‖p₂ k - Metric.nearestPointProj C₁ (p₂ k)‖
          = ‖(p₂ k - q k) + (Metric.nearestPointProj C₁ (q k) -
              Metric.nearestPointProj C₁ (p₂ k))‖ := by
              rw [hproj_q]
              congr 1
              abel
        _ ≤ ‖p₂ k - q k‖ + ‖Metric.nearestPointProj C₁ (q k) -
              Metric.nearestPointProj C₁ (p₂ k)‖ := norm_add_le _ _
        _ ≤ ‖p₂ k - q k‖ + ‖q k - p₂ k‖ := add_le_add_right hproj_le _
        _ = 2 * ‖p₂ k - q k‖ := by
              rw [norm_sub_rev (q k) (p₂ k)]
              ring
        _ = 2 * ‖x (k - 1) - T (x (k - 1))‖ := by rw [hres_diff]
    rw [Asymptotics.isLittleO_iff] at ho_res ⊢
    intro c hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ho_res (half_pos hc))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hk_le : ‖p₂ k - Metric.nearestPointProj C₁ (p₂ k)‖ ≤
        2 * ‖x (k - 1) - T (x (k - 1))‖ := hnonexp k
    have hkN : ‖x (k - 1) - T (x (k - 1))‖ ≤ (c / 2) * ‖(1 : ℝ) / (k : ℝ)‖ := hN k hk
    calc ‖p₂ k - Metric.nearestPointProj C₁ (p₂ k)‖
        ≤ 2 * ‖x (k - 1) - T (x (k - 1))‖ := hk_le
      _ ≤ 2 * ((c / 2) * ‖(1 : ℝ) / (k : ℝ)‖) := mul_le_mul_of_nonneg_left hkN zero_le_two
      _ = c * ‖(1 : ℝ) / (k : ℝ)‖ := by ring
  refine ⟨xStar, ⟨hxStar_fix, hxStar_mem, hx_weak, hP2_weak, hshadow_res⟩,
    fun y ⟨hy_fix, hy_mem, hy_weak, _⟩ ↦ hxStar_uniq y ⟨hy_fix, hy_mem, hy_weak⟩⟩

/-- Concrete paper benchmark witness from `\label{subsec52}` (`n = 1`, `u = (1, 5)^T`, `ν = 6`,
`α = 30`, `s = 2`): verifies `nonnegOrthant 2 ∩ hyperplaneSet u 6` is inhabited (`(1, 1)`) and
both the Fast KM Douglas–Rachford sequence and its hyperplane shadow sequence converge weakly,
with `o(1 / k)` decay of the termination feasibility residual. -/
theorem fastKM_feasibility_dr_benchmark_witness :
    (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin (2 * 1))) ∈
        nonnegOrthant (2 * 1) ∩ hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6 ∧
      (∃! xStar : EuclideanSpace ℝ (Fin (2 * 1)),
        xStar ∈ Function.fixedPoints
            (setFeasibilityDROp (nonnegOrthant (2 * 1))
              (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6)) ∧
        Metric.nearestPointProj (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6) xStar ∈
          nonnegOrthant (2 * 1) ∩ hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6 ∧
        Tendsto
          (fun k ↦ toWeakSpace ℝ _
            (fastKM
              (setFeasibilityDROp (nonnegOrthant (2 * 1))
                (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6))
              30 2 0 0 k))
          atTop (𝓝 (toWeakSpace ℝ _ xStar)) ∧
        Tendsto
          (fun k ↦ toWeakSpace ℝ _
            (Metric.nearestPointProj (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6)
              (fastKM
                (setFeasibilityDROp (nonnegOrthant (2 * 1))
                  (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6))
                30 2 0 0 k)))
          atTop
          (𝓝 (toWeakSpace ℝ _
            (Metric.nearestPointProj (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6) xStar))) ∧
        (fun k : ℕ ↦
          Metric.nearestPointProj (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6)
              (fastKM
                (setFeasibilityDROp (nonnegOrthant (2 * 1))
                  (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6))
                30 2 0 0 (k - 1)) -
            Metric.nearestPointProj (nonnegOrthant (2 * 1))
              (Metric.nearestPointProj (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6)
                (fastKM
                  (setFeasibilityDROp (nonnegOrthant (2 * 1))
                    (hyperplaneSet (WithLp.toLp 2 ![1, 5]) 6))
                  30 2 0 0 (k - 1)))) =o[atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))) := by
  let u : EuclideanSpace ℝ (Fin (2 * 1)) := WithLp.toLp 2 ![1, 5]
  have hu : u ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [u] at h00
  have hmem : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin (2 * 1))) ∈
      nonnegOrthant (2 * 1) ∩ hyperplaneSet u 6 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp only [hyperplaneSet_def, Set.mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, u]
      rw [Fin.sum_univ_two]
      norm_num
  exact ⟨hmem,
    fastKM_feasibility_dr_shadow_converges 1 hu 6 ⟨_, hmem⟩ (α := 30) (by norm_num) (by norm_num)
      (le_refl 2) 0 0⟩

/-- Nonnegative cone `{x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ i : ℕ, 0 ≤ x i}` in $\ell^2(\mathbb{N})$. -/
@[expose] def l2NonnegCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | ∀ i : ℕ, 0 ≤ x i}

/-- Definitional equation for `l2NonnegCone`. -/
@[simp] theorem l2NonnegCone_def :
    l2NonnegCone = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ i : ℕ, 0 ≤ x i} :=
  rfl

/-- Infinite-dimensional Hilbert-space witness on $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`):
Fast KM on the Douglas–Rachford operator for `l2NonnegCone` and the hyperplane
`{x | ⟪x, e₀⟫ = 1}` (`α = 5`, `s = 2`) converges weakly to a fixed point projecting onto their
intersection with `o(1 / k)` residual decay. -/
theorem fastKM_l2_feasibility_dr_witness :
    lp.single 2 0 (1 : ℝ) ∈ l2NonnegCone ∩ hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1 ∧
      (∃! xStar : lp (fun _ : ℕ ↦ ℝ) 2,
        xStar ∈ Function.fixedPoints
            (setFeasibilityDROp l2NonnegCone (hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1)) ∧
        Metric.nearestPointProj (hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1) xStar ∈
          l2NonnegCone ∩ hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1 ∧
        Tendsto
          (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
            (fastKM (setFeasibilityDROp l2NonnegCone (hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1))
              5 2 0 0 k))
          atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xStar))) ∧
      (fun k : ℕ ↦
          fastKM (setFeasibilityDROp l2NonnegCone (hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1))
            5 2 0 0 (k - 1) -
          setFeasibilityDROp l2NonnegCone (hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1)
            (fastKM (setFeasibilityDROp l2NonnegCone (hyperplaneSet (lp.single 2 0 (1 : ℝ)) 1))
              5 2 0 0 (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let u : H := lp.single 2 0 (1 : ℝ)
  let C₂ : Set H := hyperplaneSet u 1
  have hu : u ≠ 0 := by
    intro h0
    have h := congrArg (fun v : H ↦ v 0) h0
    simp only [u, lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h
    norm_num at h
  have hC₁_ne : l2NonnegCone.Nonempty := ⟨0, fun _ ↦ le_rfl⟩
  have hC₁_closed : IsClosed l2NonnegCone := by
    have heq : l2NonnegCone = ⋂ i : ℕ, {x : H | 0 ≤ x i} := by
      ext x
      simp only [l2NonnegCone_def, Set.mem_iInter]
      rfl
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    change ¬ (0 ≤ x i) at hx
    push Not at hx
    refine ⟨-(x i), neg_pos.mpr hx, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hle : |y i - x i| ≤ ‖y - x‖ := by
      have hsub : y i - x i = (y - x) i := (lp.coeFn_sub y x ▸ rfl)
      rw [hsub, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (y - x) i
    have hlt : y i - x i < -x i := (le_abs_self _).trans_lt (hle.trans_lt hy)
    change ¬ (0 ≤ y i)
    push Not
    linarith
  have hC₁_conv : Convex ℝ l2NonnegCone := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hmem : u ∈ l2NonnegCone ∩ C₂ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp [u]
      · simp [u, Pi.single_eq_of_ne hi]
    · change ⟪u, u⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      norm_num
  have hA : IsMaximalMonotone (VariationalAnalysis.convexNormalCone l2NonnegCone) :=
    isMaximalMonotone_convexNormalCone hC₁_ne hC₁_closed hC₁_conv
  have hB : IsMaximalMonotone (VariationalAnalysis.convexNormalCone C₂) :=
    isMaximalMonotone_convexNormalCone (nonempty_hyperplaneSet hu 1)
      (isClosed_hyperplaneSet u 1) (convex_hyperplaneSet u 1)
  have hzer : (zeroSet (opAdd (VariationalAnalysis.convexNormalCone l2NonnegCone)
      (VariationalAnalysis.convexNormalCone C₂))).Nonempty := by
    rw [← inter_eq_zeroSet_opAdd_convexNormalCone]
    exact ⟨u, hmem⟩
  have hT_eq : douglasRachfordOp (VariationalAnalysis.convexNormalCone l2NonnegCone)
        (VariationalAnalysis.convexNormalCone C₂) 1 =
      setFeasibilityDROp l2NonnegCone C₂ :=
    funext fun x ↦ by
      rw [douglasRachfordOp_apply,
        resolvent_convexNormalCone_eq_nearestPointProj (nonempty_hyperplaneSet hu 1)
          (isClosed_hyperplaneSet u 1) (convex_hyperplaneSet u 1) zero_lt_one,
        resolvent_convexNormalCone_eq_nearestPointProj hC₁_ne hC₁_closed hC₁_conv zero_lt_one,
        setFeasibilityDROp_def]
  have hresB_eq : ∀ x, resolvent (VariationalAnalysis.convexNormalCone C₂) 1 x =
      Metric.nearestPointProj C₂ x :=
    resolvent_convexNormalCone_eq_nearestPointProj (nonempty_hyperplaneSet hu 1)
      (isClosed_hyperplaneSet u 1) (convex_hyperplaneSet u 1) zero_lt_one
  obtain ⟨hweak, _, _, _, ho⟩ :=
    fastKM_douglasRachford_converges hA hB zero_lt_one hzer (α := 5) (by norm_num) (by norm_num)
      (le_refl 2) 0 0
  rw [hT_eq] at hweak ho
  simp only [hresB_eq, ← inter_eq_zeroSet_opAdd_convexNormalCone] at hweak
  exact ⟨hmem, hweak, ho⟩

end FeasibilityExperiment

end Papers.arxiv_2206_09462
