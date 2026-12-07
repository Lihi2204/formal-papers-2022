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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Ring.Units
public import Papers.arxiv_2205_01585.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weakly Nonlinear Water-Wave System, Taylor Expansions, and Formal Operator Inverse

Defines the $O(\epsilon)$ weakly nonlinear water-wave PDE systems, establishes $O(\epsilon^2)$
Taylor expansions of the Euler-surface kinematic and dynamic Bernoulli terms, proves the
second-order Banach-space operator inverse identity `(1 + ε • T)⁻¹ - (1 - ε • T) = O(ε²)`, and
bridges the $\epsilon = 0$ weakly nonlinear system to `SatisfiesLinearizedEvolution` for
Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v2`).

## Main declarations

- `Papers.arxiv_2205_01585.weaklyNonlinearEq1Rhs`,
  `Papers.arxiv_2205_01585.weaklyNonlinearEq2Rhs`,
  `Papers.arxiv_2205_01585.SatisfiesWeaklyNonlinearSystem`,
  `Papers.arxiv_2205_01585.SatisfiesHorizWeaklyNonlinearSystem`: weakly nonlinear PDE system
  and horizontal variant.
- `Papers.arxiv_2205_01585.partialX_eulerSurface_isBigO`,
  `Papers.arxiv_2205_01585.partialY_eulerSurface_isBigO`,
  `Papers.arxiv_2205_01585.gradient_scaled_eulerSurface_isBigO`,
  `Papers.arxiv_2205_01585.approx_bernoulli_isBigO`,
  `Papers.arxiv_2205_01585.trunc_approx_bernoulli_isBigO`: $O(\epsilon^2)$ Euler-surface
  expansions.
- `Papers.arxiv_2205_01585.remark_implicit_psi_evol_inverse`,
  `Papers.arxiv_2205_01585.linearMap_advection_comp_approx_inverse`,
  `Papers.arxiv_2205_01585.trunc_approx_bernoulli_advection_isBigO`: formal inverse expansion.
- `Papers.arxiv_2205_01585.satisfiesLinearizedEvolution_of_weaklyNonlinearSystem_zero`: reduction
  to linearized evolution at $\epsilon = 0$.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.6 (,
  , , Remark ,
  lines 839--1014).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set
open scoped NNReal Real InnerProductSpace Topology

/-! ### Weakly Nonlinear Expansion and Formal Inverse -/

/-- Right-hand side of the vertical weakly nonlinear kinematic evolution equation:
$\partial_y \psi([s, B], t) + \epsilon (\partial_{xy}\psi([s, B], t)\,\partial_x V([s, B], t) +
\partial_{yy}\psi([s, B], t)\,\partial_y V([s, B], t))$. -/
def weaklyNonlinearEq1Rhs (V ψ : Plane → ℝ → ℝ) (B ε s t : ℝ) : ℝ :=
  partialY (fun r ↦ ψ r t) (point2 s B) +
    ε * (partialXY (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
      partialYY (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B))

theorem weaklyNonlinearEq1Rhs_def (V ψ : Plane → ℝ → ℝ) (B ε s t : ℝ) :
    weaklyNonlinearEq1Rhs V ψ B ε s t =
      partialY (fun r ↦ ψ r t) (point2 s B) +
        ε * (partialXY (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
          partialYY (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B)) := by
  rfl

/-- Right-hand side of the dynamic Bernoulli weakly nonlinear evolution equation:
$-g\,\partial_y V([s, B], t) + \epsilon (g(\partial_{xy} V\,\partial_x V +
\partial_{yy} V\,\partial_y V) - \frac{1}{2} \|\nabla \psi([s, B], t)\|^2)$. -/
def weaklyNonlinearEq2Rhs (V ψ : Plane → ℝ → ℝ) (B g ε s t : ℝ) : ℝ :=
  -g * partialY (fun r ↦ V r t) (point2 s B) +
    ε * (g * (partialXY (fun r ↦ V r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
        partialYY (fun r ↦ V r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B)) -
      (1 / 2 : ℝ) * ‖gradient (fun r ↦ ψ r t) (point2 s B)‖ ^ 2)

theorem weaklyNonlinearEq2Rhs_def (V ψ : Plane → ℝ → ℝ) (B g ε s t : ℝ) :
    weaklyNonlinearEq2Rhs V ψ B g ε s t =
      -g * partialY (fun r ↦ V r t) (point2 s B) +
        ε * (g * (partialXY (fun r ↦ V r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
            partialYY (fun r ↦ V r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B)) -
          (1 / 2 : ℝ) * ‖gradient (fun r ↦ ψ r t) (point2 s B)‖ ^ 2) := by
  rfl

/-- Weakly nonlinear PDE system for wedge potentials $(V, \psi)$ on the rest surface
$[-B, B] \times \{B\}$. -/
def SatisfiesWeaklyNonlinearSystem (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) : Prop :=
  (∀ t : ℝ, IsWedgePotential (fun r ↦ V r t)) ∧
    (∀ t : ℝ, IsWedgePotential (fun r ↦ ψ r t)) ∧
    (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t =
        weaklyNonlinearEq1Rhs V ψ B ε s t) ∧
    (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (fun τ ↦ ψ (point2 s B) τ) t = weaklyNonlinearEq2Rhs V ψ B g ε s t)

theorem satisfiesWeaklyNonlinearSystem_def (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) :
    SatisfiesWeaklyNonlinearSystem V ψ B g ε ↔
      (∀ t : ℝ, IsWedgePotential (fun r ↦ V r t)) ∧
        (∀ t : ℝ, IsWedgePotential (fun r ↦ ψ r t)) ∧
        (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t =
            weaklyNonlinearEq1Rhs V ψ B ε s t) ∧
        (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (fun τ ↦ ψ (point2 s B) τ) t = weaklyNonlinearEq2Rhs V ψ B g ε s t) := by
  rfl

/-- Horizontal-component variant of the weakly nonlinear PDE system using $\partial_t \partial_x V$
along the rest surface $[-B, B] \times \{B\}$. -/
def SatisfiesHorizWeaklyNonlinearSystem (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) : Prop :=
  (∀ t : ℝ, IsWedgePotential (fun r ↦ V r t)) ∧
    (∀ t : ℝ, IsWedgePotential (fun r ↦ ψ r t)) ∧
    (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (fun τ ↦ partialX (fun r ↦ V r τ) (point2 s B)) t =
        partialX (fun r ↦ ψ r t) (point2 s B) +
          ε * (partialXX (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
            partialYX (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B))) ∧
    (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (fun τ ↦ ψ (point2 s B) τ) t = weaklyNonlinearEq2Rhs V ψ B g ε s t)

theorem satisfiesHorizWeaklyNonlinearSystem_def (V ψ : Plane → ℝ → ℝ) (B g ε : ℝ) :
    SatisfiesHorizWeaklyNonlinearSystem V ψ B g ε ↔
      (∀ t : ℝ, IsWedgePotential (fun r ↦ V r t)) ∧
        (∀ t : ℝ, IsWedgePotential (fun r ↦ ψ r t)) ∧
        (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (fun τ ↦ partialX (fun r ↦ V r τ) (point2 s B)) t =
            partialX (fun r ↦ ψ r t) (point2 s B) +
              ε * (partialXX (fun r ↦ ψ r t) (point2 s B) *
                  partialX (fun r ↦ V r t) (point2 s B) +
                partialYX (fun r ↦ ψ r t) (point2 s B) *
                  partialY (fun r ↦ V r t) (point2 s B))) ∧
        (∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (fun τ ↦ ψ (point2 s B) τ) t = weaklyNonlinearEq2Rhs V ψ B g ε s t) := by
  rfl

/-- Directional derivative identity $\langle \nabla u(p), \nabla (\partial_y v)(p) \rangle =
\partial_{xy} v(p)\,\partial_x u(p) + \partial_{yy} v(p)\,\partial_y u(p)$. -/
theorem inner_gradient_partialY_eq (u v : Plane → ℝ) (p : Plane) :
    ⟪gradient u p, gradient (partialY v) p⟫_ℝ =
      partialXY v p * partialX u p + partialYY v p * partialY u p := by
  rw [gradient_eq_point2 u p, gradient_eq_point2 (partialY v) p, inner_point2, ← partialXY_def,
    ← partialYY_def]; ring

/-- Directional derivative identity $\langle \nabla u(p), \nabla (\partial_x v)(p) \rangle =
\partial_{xx} v(p)\,\partial_x u(p) + \partial_{yx} v(p)\,\partial_y u(p)$. -/
theorem inner_gradient_partialX_eq (u v : Plane → ℝ) (p : Plane) :
    ⟪gradient u p, gradient (partialX v) p⟫_ℝ =
      partialXX v p * partialX u p + partialYX v p * partialY u p := by
  rw [gradient_eq_point2 u p, gradient_eq_point2 (partialX v) p, inner_point2, ← partialXX_def,
    ← partialYX_def]; ring

private lemma eulerSurface_eq_add_smul_gradient (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) :
    eulerSurface ε B V s = point2 s B + ε • gradient V (point2 s B) := by
  rw [eulerSurface_def, gradient_eq_point2, ← point2_smul, ← point2_add]

private lemma taylor_first_order_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : ContDiffAt ℝ 2 F 0) :
    (fun ε : ℝ ↦ F ε - (F 0 + ε • deriv F 0)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have hderiv : ContDiffAt ℝ 1 (deriv F) 0 :=
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hF.fderiv_right (by norm_num))
  obtain ⟨K, U, hU, hLip⟩ := hderiv.exists_lipschitzOnWith
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem hU (hF.eventually (by norm_num)))
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ), Filter.Eventually.mono (ball_mem_nhds 0 hδpos) fun ε hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  let H : ℝ → E := fun τ ↦ F τ - (F 0 + τ • deriv F 0)
  have huIcc_ball : ∀ τ ∈ uIcc 0 ε, τ ∈ ball (0 : ℝ) δ := fun τ hτ ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero]
    rcases le_total 0 ε with h0 | h0
    · rw [uIcc_of_le h0] at hτ
      rw [abs_of_nonneg hτ.1]; rw [abs_of_nonneg h0] at hε; linarith [hτ.2]
    · rw [uIcc_of_ge h0] at hτ
      rw [abs_of_nonpos hτ.2]; rw [abs_of_nonpos h0] at hε; linarith [hτ.1]
  have hHd : ∀ τ ∈ uIcc 0 ε, HasDerivWithinAt H (deriv F τ - deriv F 0) (uIcc 0 ε) τ := by
    intro τ hτ
    have hcd : ContDiffAt ℝ 2 F τ := (hball τ (huIcc_ball τ hτ)).2
    have h1 := ((hcd.differentiableAt (by norm_num)).hasDerivAt.sub
      (((hasDerivAt_id' τ).smul_const (deriv F 0)).const_add (F 0))).hasDerivWithinAt
      (s := uIcc 0 ε)
    simp only [one_smul] at h1
    exact h1.congr (fun _ _ ↦ rfl) rfl
  have hbd : ∀ τ ∈ uIcc 0 ε, ‖deriv F τ - deriv F 0‖ ≤ (K : ℝ) * |ε| := fun τ hτ ↦ by
    have hτ_le : |τ| ≤ |ε| := by
      rcases le_total 0 ε with h0 | h0
      · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
      · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
    calc ‖deriv F τ - deriv F 0‖
        ≤ (K : ℝ) * dist τ 0 := hLip.norm_sub_le (hball τ (huIcc_ball τ hτ)).1 (mem_of_mem_nhds hU)
      _ = (K : ℝ) * |τ| := by rw [Real.dist_eq, sub_zero]
      _ ≤ (K : ℝ) * |ε| := mul_le_mul_of_nonneg_left hτ_le K.2
  have hmvt := (convex_uIcc (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    hHd hbd left_mem_uIcc right_mem_uIcc
  rw [show H 0 = 0 by simp [H], sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  calc ‖H ε‖ ≤ (K : ℝ) * |ε| * |ε| := hmvt
    _ = (K : ℝ) * ε ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma plane_comp_euler_taylor_isBigO {f : Plane → ℝ} {V : Plane → ℝ} {B s : ℝ}
    (hf : ContDiffAt ℝ 2 f (point2 s B)) :
    (fun ε : ℝ ↦ f (eulerSurface ε B V s) -
      (f (point2 s B) + ε * (partialX f (point2 s B) * partialX V (point2 s B) +
        partialY f (point2 s B) * partialY V (point2 s B)))) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  let p : Plane := point2 s B
  let v : Plane := gradient V p
  let F : ℝ → ℝ := fun ε ↦ f (p + ε • v)
  have hF : ContDiffAt ℝ 2 F 0 :=
    (show ContDiffAt ℝ 2 f (p + (0 : ℝ) • v) by simpa [p] using hf).comp 0
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hline : HasDerivAt (fun ε : ℝ ↦ p + ε • v) v 0 := by
    convert (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id' (0 : ℝ)).smul_const v) using 1
    simp
  have hd0 : HasDerivAt F (partialX f p * partialX V p + partialY f p * partialY V p) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
      simpa [p] using (hf.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
    have hval : fderiv ℝ f p v = partialX f p * partialX V p + partialY f p * partialY V p := by
      rw [show v = point2 (partialX V p) (partialY V p) from gradient_eq_point2 V p,
        fderiv_apply_point2]
    rwa [hval] at hcomp
  refine (taylor_first_order_isBigO hF).congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [F, p, v]
  rw [zero_smul, add_zero, smul_eq_mul, hd0.deriv, ← eulerSurface_eq_add_smul_gradient]

/-- Second-order Taylor expansion of $\partial_x \psi(\mathcal{G}_E^\epsilon(s), t)$ as
$\epsilon \to 0$. -/
theorem partialX_eulerSurface_isBigO {V ψ : Plane → ℝ → ℝ} {B s t : ℝ}
    (hψ : ContDiffAt ℝ 3 (fun r ↦ ψ r t) (point2 s B)) :
    (fun ε : ℝ ↦ partialX (fun r ↦ ψ r t) (eulerSurface ε B (fun r ↦ V r t) s) -
      (partialX (fun r ↦ ψ r t) (point2 s B) +
        ε * (partialXX (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
          partialYX (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B))))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  simpa [partialXX_def, partialYX_def] using
    plane_comp_euler_taylor_isBigO (V := fun r ↦ V r t) (contDiffAt_partialX hψ)

/-- Second-order Taylor expansion of $\partial_y \psi(\mathcal{G}_E^\epsilon(s), t)$ as
$\epsilon \to 0$. -/
theorem partialY_eulerSurface_isBigO {V ψ : Plane → ℝ → ℝ} {B s t : ℝ}
    (hψ : ContDiffAt ℝ 3 (fun r ↦ ψ r t) (point2 s B)) :
    (fun ε : ℝ ↦ partialY (fun r ↦ ψ r t) (eulerSurface ε B (fun r ↦ V r t) s) -
      (partialY (fun r ↦ ψ r t) (point2 s B) +
        ε * (partialXY (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
          partialYY (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B))))
      =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  simpa [partialXY_def, partialYY_def] using
    plane_comp_euler_taylor_isBigO (V := fun r ↦ V r t) (contDiffAt_partialY hψ)

/-- Third-order Taylor expansion of the scaled gradient
$\nabla (\epsilon \psi)(\mathcal{G}_E^\epsilon(s), t)$ as $\epsilon \to 0$, binding the
$O(\epsilon^2)$ Hessian advection correction with an $O(\epsilon^3)$ remainder. -/
theorem gradient_scaled_eulerSurface_isBigO {V ψ : Plane → ℝ → ℝ} {B s t : ℝ}
    (hψ : ContDiffAt ℝ 3 (fun r ↦ ψ r t) (point2 s B)) :
    (fun ε : ℝ ↦ gradient (fun r ↦ ε * ψ r t) (eulerSurface ε B (fun r ↦ V r t) s) -
      ε • point2
        (partialX (fun r ↦ ψ r t) (point2 s B) +
          ε * (partialXX (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
            partialYX (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B)))
        (partialY (fun r ↦ ψ r t) (point2 s B) +
          ε * (partialXY (fun r ↦ ψ r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
            partialYY (fun r ↦ ψ r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B))))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  have hpow : (fun ε : ℝ ↦ ε * ε ^ 2) = fun ε ↦ ε ^ 3 := funext fun ε ↦ by ring
  have hx3 := hpow ▸ (isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).mul
    (partialX_eulerSurface_isBigO (V := V) hψ)
  have hy3 := hpow ▸ (isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).mul
    (partialY_eulerSurface_isBigO (V := V) hψ)
  have hev_diff : ∀ᶠ ε in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun r ↦ ψ r t) (eulerSurface ε B (fun r ↦ V r t) s) := by
    have hcont : ContinuousAt (fun ε ↦ eulerSurface ε B (fun r ↦ V r t) s) 0 := by
      rw [funext fun ε ↦ eulerSurface_eq_add_smul_gradient ε B (fun r ↦ V r t) s]
      exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have h0 : eulerSurface 0 B (fun r ↦ V r t) s = point2 s B := by
      rw [eulerSurface_eq_add_smul_gradient, zero_smul, add_zero]
    have hψ2 : ContDiffAt ℝ 2 (fun r ↦ ψ r t) (point2 s B) :=
      hψ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    filter_upwards [hcont.eventually (h0 ▸ hψ2.eventually (by norm_num))] with ε hε
    exact hε.differentiableAt (by norm_num)
  refine EventuallyEq.trans_isBigO ?_ (by
    rw [Asymptotics.isBigO_iff] at hx3 hy3 ⊢
    obtain ⟨Cx, hCx⟩ := hx3; obtain ⟨Cy, hCy⟩ := hy3
    refine ⟨max Cx 0 + max Cy 0, ?_⟩
    filter_upwards [hCx, hCy] with ε hxε hyε
    calc ‖point2 (ε * _) (ε * _)‖
        ≤ |ε * _| + |ε * _| := norm_point2_le _ _
      _ ≤ max Cx 0 * ‖ε ^ 3‖ + max Cy 0 * ‖ε ^ 3‖ :=
          add_le_add (hxε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
            (hyε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      _ = (max Cx 0 + max Cy 0) * ‖ε ^ 3‖ := by ring)
  filter_upwards [hev_diff] with ε hε
  rw [gradient_eq_point2, partialX_const_mul ε hε, partialY_const_mul ε hε, ← point2_smul,
    ← point2_sub]
  congr 1 <;> ring

private lemma contDiffAt_timeDeriv {ψ : Plane → ℝ → ℝ} {p : Plane} {t : ℝ}
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (p, t)) :
    ContDiffAt ℝ 2 (fun q ↦ deriv (fun τ ↦ ψ q τ) t) p := by
  have hcont : ContinuousAt (fun q : Plane ↦ (q, t)) p :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hev : (fun q ↦ deriv (fun τ ↦ ψ q τ) t) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (Function.uncurry ψ) (q, t) (0, 1) := by
    filter_upwards [hcont.eventually (hψ.eventually (by norm_num))] with q hq
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id' t))).deriv
  have hcd : ContDiffAt ℝ 2 (fun q : Plane ↦ fderiv ℝ (Function.uncurry ψ) (q, t) (0, 1)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.contDiffAt.comp (p, t)
      (hψ.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))).comp p
      (contDiff_id.prodMk contDiff_const).contDiffAt
  exact hcd.congr_of_eventuallyEq hev

/-- Second-order Taylor expansion of the dynamic Bernoulli expression along the Euler surface
$\mathcal{G}_E^\epsilon(s)$ as $\epsilon \to 0$. -/
theorem approx_bernoulli_isBigO {V ψ : Plane → ℝ → ℝ} {B g s t : ℝ}
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (point2 s B, t)) :
    (fun ε : ℝ ↦
      (deriv (fun τ ↦ ψ (eulerSurface ε B (fun r ↦ V r t) s) τ) t +
        (1 / 2 : ℝ) * ε * ‖gradient (fun r ↦ ψ r t) (eulerSurface ε B (fun r ↦ V r t) s)‖ ^ 2 +
        g * partialY (fun r ↦ V r t) (point2 s B)) -
      (deriv (fun τ ↦ ψ (point2 s B) τ) t + g * partialY (fun r ↦ V r t) (point2 s B) +
        ε * (⟪gradient (fun q ↦ deriv (fun τ ↦ ψ q τ) t) (point2 s B),
            gradient (fun r ↦ V r t) (point2 s B)⟫_ℝ +
          (1 / 2 : ℝ) * ‖gradient (fun r ↦ ψ r t) (point2 s B)‖ ^ 2))) =O[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
  let p : Plane := point2 s B
  let ψt : Plane → ℝ := fun q ↦ deriv (fun τ ↦ ψ q τ) t
  have htaylor := plane_comp_euler_taylor_isBigO (V := fun r ↦ V r t) (contDiffAt_timeDeriv hψ)
  have hinner : partialX ψt p * partialX (fun r ↦ V r t) p +
      partialY ψt p * partialY (fun r ↦ V r t) p =
      ⟪gradient ψt p, gradient (fun r ↦ V r t) p⟫_ℝ := by
    rw [gradient_eq_point2, gradient_eq_point2, inner_point2]
  rw [hinner] at htaylor
  let N : Plane → ℝ := fun q ↦ ‖gradient (fun r ↦ ψ r t) q‖ ^ 2
  have hψ_slice : ContDiffAt ℝ 3 (fun r ↦ ψ r t) p :=
    hψ.comp p (contDiff_id.prodMk contDiff_const).contDiffAt
  have hN_cd : ContDiffAt ℝ 2 N p := by
    rw [show N = fun q ↦ partialX (fun r ↦ ψ r t) q ^ 2 + partialY (fun r ↦ ψ r t) q ^ 2 from
      funext (norm_sq_gradient _)]
    exact ((contDiffAt_partialX hψ_slice).pow 2).add ((contDiffAt_partialY hψ_slice).pow 2)
  have hN_lip : (fun ε : ℝ ↦ N (eulerSurface ε B (fun r ↦ V r t) s) - N p) =O[𝓝 0] id := by
    obtain ⟨K, U, hU, hLip⟩ := (hN_cd.of_le one_le_two).exists_lipschitzOnWith
    have he : Tendsto (fun ε ↦ eulerSurface ε B (fun r ↦ V r t) s) (𝓝 0) (𝓝 p) := by
      rw [funext fun ε ↦ eulerSurface_eq_add_smul_gradient ε B (fun r ↦ V r t) s]
      have hc : Continuous (fun ε : ℝ ↦ p + ε • gradient (fun r ↦ V r t) p) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hc.tendsto (0 : ℝ)
    rw [Asymptotics.isBigO_iff]
    refine ⟨(K : ℝ) * ‖gradient (fun r ↦ V r t) p‖,
      Filter.Eventually.mono (he.eventually hU) fun ε hεU ↦ ?_⟩
    calc ‖N (eulerSurface ε B (fun r ↦ V r t) s) - N p‖
        ≤ (K : ℝ) * ‖eulerSurface ε B (fun r ↦ V r t) s - p‖ :=
          hLip.norm_sub_le hεU (mem_of_mem_nhds hU)
      _ = (K : ℝ) * (|ε| * ‖gradient (fun r ↦ V r t) p‖) := by
          rw [eulerSurface_eq_add_smul_gradient, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ = (K : ℝ) * ‖gradient (fun r ↦ V r t) p‖ * ‖id ε‖ := by
          rw [Real.norm_eq_abs, id_eq]; ring
  have hN2 : (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε *
      (N (eulerSurface ε B (fun r ↦ V r t) s) - N p)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    have h := ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).const_mul_left (1 / 2 : ℝ)).mul hN_lip
    rwa [show (fun ε : ℝ ↦ ε * id ε) = fun ε ↦ ε ^ 2 from funext fun ε ↦ by simp [sq]] at h
  refine (htaylor.add hN2).congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [ψt, N, p]; ring

/-- Truncated $O(\epsilon^2)$ dynamic Bernoulli expansion obtained after substituting the
linearized relation $\nabla(\partial_t \psi + g\,\partial_y V)([s, B], t) = 0$. -/
theorem trunc_approx_bernoulli_isBigO {V ψ : Plane → ℝ → ℝ} {B g s t : ℝ}
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (point2 s B, t))
    (hlin : gradient (fun q ↦ deriv (fun τ ↦ ψ q τ) t + g * partialY (fun r ↦ V r t) q)
      (point2 s B) = 0)
    (hV_cd : ContDiffAt ℝ 2 (fun r ↦ V r t) (point2 s B)) :
    (fun ε : ℝ ↦
      (deriv (fun τ ↦ ψ (eulerSurface ε B (fun r ↦ V r t) s) τ) t +
        (1 / 2 : ℝ) * ε * ‖gradient (fun r ↦ ψ r t) (eulerSurface ε B (fun r ↦ V r t) s)‖ ^ 2 +
        g * partialY (fun r ↦ V r t) (point2 s B)) -
      (deriv (fun τ ↦ ψ (point2 s B) τ) t + g * partialY (fun r ↦ V r t) (point2 s B) -
        ε * (g * (partialXY (fun r ↦ V r t) (point2 s B) * partialX (fun r ↦ V r t) (point2 s B) +
            partialYY (fun r ↦ V r t) (point2 s B) * partialY (fun r ↦ V r t) (point2 s B)) -
          (1 / 2 : ℝ) * ‖gradient (fun r ↦ ψ r t) (point2 s B)‖ ^ 2))) =O[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
  let p : Plane := point2 s B
  have hψt_diff : DifferentiableAt ℝ (fun q ↦ deriv (fun τ ↦ ψ q τ) t) p :=
    (contDiffAt_timeDeriv hψ).differentiableAt (by norm_num)
  have hVy_diff : DifferentiableAt ℝ (partialY (fun r ↦ V r t)) p :=
    (contDiffAt_partialY (k := 1) hV_cd).differentiableAt one_ne_zero
  have hgrad_sum : gradient (fun q ↦ deriv (fun τ ↦ ψ q τ) t) p +
      g • gradient (partialY (fun r ↦ V r t)) p = 0 := by
    have h0x := congrArg (fun r : Plane ↦ r 0) hlin
    have h0y := congrArg (fun r : Plane ↦ r 1) hlin
    rw [gradient_zero_apply, PiLp.zero_apply, partialX_add hψt_diff (hVy_diff.const_mul g),
      partialX_const_mul g hVy_diff] at h0x
    rw [gradient_one_apply, PiLp.zero_apply, partialY_add hψt_diff (hVy_diff.const_mul g),
      partialY_const_mul g hVy_diff] at h0y
    ext i; fin_cases i <;> simp [h0x, h0y]
  have hgrad_eq : gradient (fun q ↦ deriv (fun τ ↦ ψ q τ) t) p =
      (-g) • gradient (partialY (fun r ↦ V r t)) p := by
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left hgrad_sum
  have hinner_eq : ⟪gradient (fun q ↦ deriv (fun τ ↦ ψ q τ) t) p,
      gradient (fun r ↦ V r t) p⟫_ℝ =
      -g * (partialXY (fun r ↦ V r t) p * partialX (fun r ↦ V r t) p +
        partialYY (fun r ↦ V r t) p * partialY (fun r ↦ V r t) p) := by
    rw [hgrad_eq, inner_smul_left, real_inner_comm, inner_gradient_partialY_eq]
    simp only [starRingEnd_apply, star_trivial]
  refine (approx_bernoulli_isBigO (V := V) (g := g) hψ).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [show p = point2 s B from rfl] at hinner_eq; rw [hinner_eq]; ring

/-- Second-order Neumann-series approximation in a Banach space: for any bounded linear operator
`T : E →L[ℝ] E` on a complete normed space `E`, `(1 + ε • T)⁻¹ - (1 - ε • T) = O(ε²)` as
`ε → 0`. -/
theorem remark_implicit_psi_evol_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) :
    (fun ε : ℝ ↦ Ring.inverse ((1 : E →L[ℝ] E) + ε • T) - (1 - ε • T)) =O[𝓝 0]
      (fun ε ↦ ε ^ 2) := by
  have htend : Tendsto (fun ε : ℝ ↦ ε • T) (𝓝 (0 : ℝ)) (𝓝 (0 : E →L[ℝ] E)) := by
    have hc : Continuous (fun ε : ℝ ↦ ε • T) := continuous_id.smul continuous_const
    simpa using hc.tendsto (0 : ℝ)
  have h1 := (NormedRing.inverse_add_norm_diff_second_order (1 : (E →L[ℝ] E)ˣ)).comp_tendsto htend
  have hnorm : (fun ε : ℝ ↦ ‖ε • T‖ ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖T‖ ^ 2, Filter.Eventually.of_forall fun ε ↦ ?_⟩
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_pow]
    rw [abs_of_nonneg (by positivity)]
    exact le_of_eq (mul_comm _ _)
  refine (h1.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)).trans hnorm
  simp only [Function.comp_def, Units.val_one, inv_one, one_mul, mul_one]; abel

/-- Formal composition identity `(I + ε A) ∘ (I - ε A) = I - ε² A²` for linear operators. -/
theorem linearMap_advection_comp_approx_inverse {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : F →ₗ[ℝ] F) (ε : ℝ) :
    (LinearMap.id + ε • A).comp (LinearMap.id - ε • A) =
      LinearMap.id - (ε ^ 2) • (A.comp A) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [smul_add, smul_smul, ← sq]; abel

/-- Equivalence up to $O(\epsilon^2)$ between the truncated Bernoulli RHS and the first-order
advection-operator inversion applied to the dynamic forcing. -/
theorem trunc_approx_bernoulli_advection_isBigO (V ψ : Plane → ℝ → ℝ) (B g s t : ℝ) :
    let p : Plane := point2 s B
    let adv := fun f : Plane → ℝ ↦ ⟪gradient (fun r ↦ V r t) p, gradient f p⟫_ℝ
    (fun ε : ℝ ↦
      ((-g * partialY (fun r ↦ V r t) p -
          (1 / 2 : ℝ) * ε * ‖gradient (fun r ↦ ψ r t) p‖ ^ 2) -
        ε * (-g * adv (partialY (fun r ↦ V r t)) -
          (1 / 2 : ℝ) * ε * adv (fun q ↦ ‖gradient (fun r ↦ ψ r t) q‖ ^ 2))) -
      weaklyNonlinearEq2Rhs V ψ B g ε s t) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  intro p adv
  rw [Asymptotics.isBigO_iff]
  refine ⟨|(1 / 2 : ℝ) * adv (fun q ↦ ‖gradient (fun r ↦ ψ r t) q‖ ^ 2)|,
    Filter.Eventually.of_forall fun ε ↦ ?_⟩
  have heq : ((-g * partialY (fun r ↦ V r t) p -
        (1 / 2 : ℝ) * ε * ‖gradient (fun r ↦ ψ r t) p‖ ^ 2) -
      ε * (-g * adv (partialY (fun r ↦ V r t)) -
        (1 / 2 : ℝ) * ε * adv (fun q ↦ ‖gradient (fun r ↦ ψ r t) q‖ ^ 2))) -
      weaklyNonlinearEq2Rhs V ψ B g ε s t =
      ((1 / 2 : ℝ) * adv (fun q ↦ ‖gradient (fun r ↦ ψ r t) q‖ ^ 2)) * ε ^ 2 := by
    rw [weaklyNonlinearEq2Rhs_def]; dsimp only [adv]; rw [inner_gradient_partialY_eq]; ring
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- At vanishing nonlinearity ($\epsilon = 0$), a smooth solution of the weakly nonlinear
system satisfies the linearized water-wave evolution equation. -/
theorem satisfiesLinearizedEvolution_of_weaklyNonlinearSystem_zero
    {V ψ : Plane → ℝ → ℝ} {B g : ℝ}
    (hsys : SatisfiesWeaklyNonlinearSystem V ψ B g 0)
    (hdiff : ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      DifferentiableAt ℝ (fun τ ↦ partialY (fun r ↦ V r τ) (point2 s B)) t) :
    SatisfiesLinearizedEvolution ψ B g := by
  obtain ⟨_, hψ, h1, h2⟩ := (satisfiesWeaklyNonlinearSystem_def V ψ B g 0).mp hsys
  refine (satisfiesLinearizedEvolution_def ψ B g).mpr ⟨hψ, fun t s hs ↦ ?_⟩
  have hdt : deriv (fun τ ↦ ψ (point2 s B) τ) =
      fun τ ↦ -g * partialY (fun r ↦ V r τ) (point2 s B) := by
    ext τ
    rw [h2 τ s hs, weaklyNonlinearEq2Rhs_def, zero_mul, add_zero]
  rw [hdt, deriv_const_mul (-g) (hdiff t s hs), h1 t s hs, weaklyNonlinearEq1Rhs_def,
    zero_mul, add_zero]
  ring

end Papers.arxiv_2205_01585
