module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Conserved currents from
   nonlocal constants in relativistic scalar field theories", arXiv:2208.04442 (v1),
   https://arxiv.org/abs/2208.04442. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04442.ConservedCurrents
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Homogeneous Potentials and Dissipative Scalar Field Theories

Formalizes conserved currents for two classes of relativistic scalar field theories:

1. Canonical spacetime-independent Lagrangians `L(φ, ∂φ) = (1/2) ∂_μ φ ∂^μ φ - U(φ)` with
   positively homogeneous potential `U` of scaling-critical degree `k = D Δ_D⁻¹` (`D ≠ 2`),
   yielding the dilatation current `J^μ`, the non-symmetric conserved tensor current `H^{μν}`,
   the repaired distance-from-origin identity for `|φ(x)|` (together with an on-shell
   counterexample to the printed sign), and the `D = 1` Gorni-Zampieri specialization.
2. Exponentially damped dissipative Lagrangians `L_h(x, φ, ∂φ) = exp(h_λ x^λ) L(φ, ∂φ)` with
   degree-`2` homogeneous potential `U`, yielding the nonlocal total divergence identity, the
   conserved current `j^μ` at sharp `C²` regularity, the canonical non-null specialization, and
   the `D = 1` Gorni-Zampieri dissipative first integral.

## Main declarations

* `Papers.arxiv_2208_04442.canonicalLagrangian`,
  `Papers.arxiv_2208_04442.isSpacetimeIndependent_canonicalLagrangian`,
  `Papers.arxiv_2208_04442.eulerLagrangeOp_canonicalLagrangian`,
  `Papers.arxiv_2208_04442.energyMomentumTensorUpper_canonicalLagrangian_symm`
* `Papers.arxiv_2208_04442.homCurrentJ`, `Papers.arxiv_2208_04442.homCurrentH`,
  `Papers.arxiv_2208_04442.homCurrentJ_conserved`,
  `Papers.arxiv_2208_04442.homCurrentH_conserved`,
  `Papers.arxiv_2208_04442.exists_homCurrentH_not_symm`
* `Papers.arxiv_2208_04442.sq_field_eq_homCurrents_trace`,
  `Papers.arxiv_2208_04442.abs_field_eq_sqrt_homCurrents`,
  `Papers.arxiv_2208_04442.field_eq_zero_iff_homCurrents`,
  `Papers.arxiv_2208_04442.exists_dist_printed_sign_counterexample`,
  `Papers.arxiv_2208_04442.abs_field_eq_sqrt_homCurrents_one`
* `Papers.arxiv_2208_04442.dissipativeLagrangian`,
  `Papers.arxiv_2208_04442.eulerLagrangeOp_dissipativeLagrangian`,
  `Papers.arxiv_2208_04442.dissipativeCurrent`,
  `Papers.arxiv_2208_04442.satisfiesTotalDivOn_dissipative`,
  `Papers.arxiv_2208_04442.dissipativeCurrent_conserved`,
  `Papers.arxiv_2208_04442.dissipativeCurrent_conserved_of_nonnull`,
  `Papers.arxiv_2208_04442.dissipativeCurrent_conserved_one`

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`):
  - Subsection `\ref{sec:4}`, Theorem `\ref{teo:hom2}`, equations `\eqref{eq:ref}`,
    `\eqref{eq:homJ}`, `\eqref{eq:homH}`, `\eqref{eq:HD1}`–`\eqref{eq:HD3}`
    (`canonicalLagrangian`, `homCurrentJ`, `homCurrentH`, `homCurrentJ_conserved`,
    `homCurrentH_conserved`, `exists_homCurrentH_not_symm`)
  - Subsection `\ref{sec:4}`, equation `\eqref{eq:DIST}` (repaired;
    `sq_field_eq_homCurrents_trace`, `abs_field_eq_sqrt_homCurrents`,
    `field_eq_zero_iff_homCurrents`, `exists_dist_printed_sign_counterexample`,
    `abs_field_eq_sqrt_homCurrents_one`)
  - Subsection `\ref{sec:6}`, Theorem `\ref{teo:diss}`, equations `\eqref{eq:dissLag}`,
    `\eqref{eq:jjj}`, `\eqref{eq:xxx}` (`dissipativeLagrangian`,
    `eulerLagrangeOp_dissipativeLagrangian`, `dissipativeCurrent`,
    `satisfiesTotalDivOn_dissipative`, `dissipativeCurrent_conserved`,
    `dissipativeCurrent_conserved_of_nonnull`, `dissipativeCurrent_conserved_one`)

## Formalization Notes

* Subsection `\ref{sec:4}`, equation `\eqref{eq:DIST}` in `arXiv:2208.04442v1`: contracting
  `\eqref{eq:homH}` with `\eta_{\mu\nu}` gives
  `2 H^\mu_\mu = D \Delta_D \phi^2 + x^\alpha x_\alpha T^\mu_\mu - 2 x_\mu J^\mu`, so solving
  for `D \Delta_D \phi^2` yields `+ 2 x_\mu J^\mu` rather than `- 2 x_\mu J^\mu`. Both the
  repaired identity (`sq_field_eq_homCurrents_trace`, `abs_field_eq_sqrt_homCurrents`) and an
  on-shell counterexample to the printed sign (`exists_dist_printed_sign_counterexample`) are
  formalized below.
* Subsection `\ref{sec:4}` prose after Theorem `\ref{teo:hom2}` in `arXiv:2208.04442v1`:
  for `D = 1`, `\Delta_1 = (1 - 2) / 2 = -1 / 2` and `\Delta_1^{-1} = -2`, so the critical
  homogeneity degree is `k = 1 * \Delta_1^{-1} = -2` (written in the prose as `\Delta_1 = -2`
  and `k = 1 \cdot \Delta_1 = -2`).
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter Set

namespace Papers.arxiv_2208_04442

section Helpers

variable {D : ℕ}

private theorem divVec_congr_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (h : F =ᶠ[𝓝 x] G) :
    TauCeti.PDE.divVec F x = TauCeti.PDE.divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin D) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin D) ℝ), h.fderiv_eq]

private theorem differentiableAt_lagrangianEval {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hL : DifferentiableAt ℝ L (x, φ x, spacetimeGrad φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (lagrangianEval L φ) x := by
  have harg : DifferentiableAt ℝ (fun y ↦ (y, φ y, spacetimeGrad φ y)) x :=
    differentiableAt_id.prodMk ((hφ.differentiableAt (by simp)).prodMk
      (differentiableAt_spacetimeGrad hφ))
  have heq : lagrangianEval L φ = L ∘ fun y ↦ (y, φ y, spacetimeGrad φ y) := by
    funext y; exact lagrangianEval_def L φ y
  rw [heq]
  exact hL.comp x harg

private theorem contDiff_exp_inner_const_left {n : WithTop ℕ∞}
    (h : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin D) ↦ Real.exp ⟪h, y⟫_ℝ) :=
  Real.contDiff_exp.comp (innerSL ℝ h).contDiff

private theorem partialCoord_inner_const_left (h : EuclideanSpace ℝ (Fin D)) (μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ ⟪h, y⟫_ℝ) x = h μ := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin D) ↦ ⟪h, y⟫_ℝ) = (innerSL ℝ h : _ → _) := by
    funext y; rfl
  rw [partialCoord_def, hfun, (innerSL ℝ h).hasFDerivAt.fderiv]
  change ⟪h, EuclideanSpace.single μ (1 : ℝ)⟫_ℝ = h μ
  rw [inner_eq_sum_mul, Finset.sum_eq_single μ]
  · simp
  · intro ν _ hν; simp [hν]
  · intro hmem; exact (hmem (Finset.mem_univ μ)).elim

private theorem partialCoord_exp_inner_const_left (h : EuclideanSpace ℝ (Fin D)) (μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ Real.exp ⟪h, y⟫_ℝ) x =
      h μ * Real.exp ⟪h, x⟫_ℝ := by
  rw [partialCoord_comp_real μ (Real.differentiableAt_exp (x := ⟪h, x⟫_ℝ))
    (innerSL ℝ h).differentiableAt, Real.deriv_exp, partialCoord_inner_const_left, mul_comm]

end Helpers

/-! ### Canonical Scalar Lagrangian and Homogeneous Potentials -/

section CanonicalLagrangian

variable {D : ℕ}

/-- Canonical spacetime-independent relativistic scalar field Lagrangian
`L(x, u, p) = (1 / 2) η(p, p) - U(u)`. -/
def canonicalLagrangian (U : ℝ → ℝ) : Lagrangian D :=
  fun z ↦ (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 - U z.2.1

theorem canonicalLagrangian_def (U : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D)) :
    canonicalLagrangian U z = (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 - U z.2.1 := by
  rw [canonicalLagrangian]

@[simp]
theorem canonicalLagrangian_apply (U : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin D)) :
    canonicalLagrangian U (x, u, p) = (1 / 2 : ℝ) * minkowskiInner p p - U u := by
  rw [canonicalLagrangian_def]

/-- The canonical scalar field Lagrangian does not depend explicitly on spacetime coordinates. -/
theorem isSpacetimeIndependent_canonicalLagrangian (U : ℝ → ℝ) :
    IsSpacetimeIndependent (canonicalLagrangian (D := D) U) := by
  rw [isSpacetimeIndependent_iff]
  intro x₁ x₂ u p
  simp

/-- Field derivative `δL/δφ = -U'(u)` of the canonical scalar field Lagrangian. -/
theorem lagrangianFieldDeriv_canonicalLagrangian {U : ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin D)) {u : ℝ} (p : EuclideanSpace ℝ (Fin D))
    (hU : DifferentiableAt ℝ U u) :
    lagrangianFieldDeriv (canonicalLagrangian U) x u p = -deriv U u := by
  rw [lagrangianFieldDeriv_def]
  have heq : (fun v : ℝ ↦ canonicalLagrangian U (x, v, p)) =
      fun v ↦ (1 / 2 : ℝ) * minkowskiInner p p - U v := by funext v; simp
  rw [heq, ((hasDerivAt_const u ((1 / 2 : ℝ) * minkowskiInner p p)).fun_sub hU.hasDerivAt).deriv,
    zero_sub]

/-- Gradient derivative `δL/δ(∂_μ φ) = η_{μμ} p_μ` of the canonical scalar field Lagrangian. -/
theorem lagrangianGradDeriv_canonicalLagrangian (U : ℝ → ℝ) (μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianGradDeriv (canonicalLagrangian U) μ x u p = minkowskiSign μ * p μ := by
  rw [lagrangianGradDeriv_def, ← partialCoord_def]
  have heq : (fun q : EuclideanSpace ℝ (Fin D) ↦ canonicalLagrangian U (x, u, q)) =
      fun q ↦ (1 / 2 : ℝ) * minkowskiInner q q - U u := by funext q; simp
  have hmink : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner q q) p :=
    (contDiff_minkowskiInner_self (n := 1)).differentiable (by simp) p
  rw [heq, partialCoord_sub μ (hmink.const_mul _) (differentiableAt_const _),
    partialCoord_const_mul μ _ _ hmink, partialCoord_minkowskiInner_self, partialCoord_const]
  ring

/-- Canonical momentum density `δL/δ(∂φ) = ∂^μ φ` for the canonical scalar field Lagrangian. -/
theorem momentumDensity_canonicalLagrangian (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    momentumDensity (canonicalLagrangian U) φ x = raiseIndex (spacetimeGrad φ x) := by
  ext μ
  simp [lagrangianGradDeriv_canonicalLagrangian]

/-- Smoothness of `canonicalLagrangian U` inherits smoothness of `U`. -/
theorem contDiffAt_canonicalLagrangian {n : WithTop ℕ∞} {U : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} {u : ℝ} {p : EuclideanSpace ℝ (Fin D)}
    (hU : ContDiffAt ℝ n U u) :
    ContDiffAt ℝ n (canonicalLagrangian U) (x, u, p) := by
  have heq : canonicalLagrangian (D := D) U =
      fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 - U z.2.1 := by
    funext z; exact canonicalLagrangian_def U z
  rw [heq]
  have h1 : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
      minkowskiInner z.2.2 z.2.2) (x, u, p) :=
    (contDiff_minkowskiInner_self (n := n)).contDiffAt.comp (x, u, p)
      (contDiffAt_snd.comp (x, u, p) contDiffAt_snd)
  have h2 := hU.comp (x, u, p) (contDiffAt_fst.comp (x, u, p) contDiffAt_snd)
  exact (contDiffAt_const.mul h1).sub h2

/-- Euler-Lagrange operator of the canonical scalar field Lagrangian:
`EL(L, φ) = -(□φ + U'(φ))`. -/
theorem eulerLagrangeOp_canonicalLagrangian {U : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hU : DifferentiableAt ℝ U (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    eulerLagrangeOp (canonicalLagrangian U) φ x = -(dalembertian φ x + deriv U (φ x)) := by
  have hmom : momentumDensity (canonicalLagrangian U) φ =
      fun y ↦ raiseIndex (spacetimeGrad φ y) := by
    funext y; exact momentumDensity_canonicalLagrangian U φ y
  rw [eulerLagrangeOp_def, lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hU,
    hmom, ← dalembertian_eq_divVec_raiseIndex_spacetimeGrad hφ]
  ring

/-- Symmetry `T^{μν} = T^{νμ}` of the contravariant energy-momentum tensor of
`canonicalLagrangian U`. -/
theorem energyMomentumTensorUpper_canonicalLagrangian_symm (U : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) :
    energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν =
      energyMomentumTensorUpper (canonicalLagrangian U) φ x ν μ :=
  energyMomentumTensorUpper_symm_of_grad_proportional
    ⟨1, fun α ↦ by rw [lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply, one_mul]⟩ μ ν

end CanonicalLagrangian

/-! ### Homogeneous Potentials of Scaling-Critical Degree `k = D Δ_D⁻¹` -/

section HomogeneousPotentials

variable {D : ℕ}

/-- Dilatation current `J^μ = Δ_D φ ∂^μ φ + x^α T^μ_α` associated to a canonical scalar Lagrangian
with scaling-critical homogeneous potential. -/
def homCurrentJ (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
    scalingDim D * φ x * (minkowskiSign μ * partialCoord μ φ x) +
      ∑ α : Fin D, x α * energyMomentumTensor (canonicalLagrangian U) φ x μ α

theorem homCurrentJ_def (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    homCurrentJ U φ x = (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
      scalingDim D * φ x * (minkowskiSign μ * partialCoord μ φ x) +
        ∑ α : Fin D, x α * energyMomentumTensor (canonicalLagrangian U) φ x μ α := by
  rw [homCurrentJ]

@[simp]
theorem homCurrentJ_apply (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    homCurrentJ U φ x μ =
      scalingDim D * φ x * (minkowskiSign μ * partialCoord μ φ x) +
        ∑ α : Fin D, x α * energyMomentumTensor (canonicalLagrangian U) φ x μ α := by
  rw [homCurrentJ_def]
  rfl

/-- Second-order tensor current
`H^{μν} = (1 / 2) Δ_D η^{μν} φ^2 + (1 / 2) (x · x) T^{μν} - x^ν J^μ`, viewed as a family of
vector currents `x ↦ (H^{0ν}(x), ..., H^{D-1,ν}(x))` indexed by `ν`. -/
def homCurrentH (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ) (ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
    (1 / 2 : ℝ) * scalingDim D * minkowskiMetric D μ ν * (φ x) ^ 2 +
      (1 / 2 : ℝ) * minkowskiInner x x *
        energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν -
      x ν * homCurrentJ U φ x μ

theorem homCurrentH_def (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ) (ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    homCurrentH U φ ν x = (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
      (1 / 2 : ℝ) * scalingDim D * minkowskiMetric D μ ν * (φ x) ^ 2 +
        (1 / 2 : ℝ) * minkowskiInner x x *
          energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν -
        x ν * homCurrentJ U φ x μ := by
  rw [homCurrentH]

@[simp]
theorem homCurrentH_apply (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ) (ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    homCurrentH U φ ν x μ =
      (1 / 2 : ℝ) * scalingDim D * minkowskiMetric D μ ν * (φ x) ^ 2 +
        (1 / 2 : ℝ) * minkowskiInner x x *
          energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν -
        x ν * homCurrentJ U φ x μ := by
  rw [homCurrentH_def]
  rfl

private theorem differentiableAt_energyMomentumTensor_canonical {U : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hU : ContDiffAt ℝ 2 U (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (μ ν : Fin D) :
    DifferentiableAt ℝ (fun y ↦ energyMomentumTensor (canonicalLagrangian U) φ y μ ν) x := by
  have heq : (fun y ↦ energyMomentumTensor (canonicalLagrangian U) φ y μ ν) =
      fun y ↦ (minkowskiSign μ * partialCoord μ φ y) * partialCoord ν φ y -
        if μ = ν then lagrangianEval (canonicalLagrangian U) φ y else 0 := by
    funext y
    rw [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
  rw [heq]
  have hL : DifferentiableAt ℝ (canonicalLagrangian U) (x, φ x, spacetimeGrad φ x) :=
    (contDiffAt_canonicalLagrangian hU).differentiableAt (by simp)
  have hkin := ((differentiableAt_partialCoord hφ μ).const_mul (minkowskiSign μ)).fun_mul
    (differentiableAt_partialCoord hφ ν)
  refine hkin.fun_sub ?_
  by_cases hμν : μ = ν
  · simp only [hμν, ↓reduceIte]; exact differentiableAt_lagrangianEval hL hφ
  · simp only [hμν, ↓reduceIte]; exact differentiableAt_const (0 : ℝ)

private theorem differentiableAt_energyMomentumTensorUpper_canonical {U : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hU : ContDiffAt ℝ 2 U (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (μ ν : Fin D) :
    DifferentiableAt ℝ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x := by
  have heq : (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) =
      fun y ↦ minkowskiSign ν * energyMomentumTensor (canonicalLagrangian U) φ y μ ν := by
    funext y; exact energyMomentumTensorUpper_def _ _ _ _ _
  rw [heq]
  exact (differentiableAt_energyMomentumTensor_canonical hU hφ μ ν).const_mul _

private theorem differentiableAt_homCurrentJ {U : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hU : ContDiffAt ℝ 2 U (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (homCurrentJ U φ) x := by
  have hpi : DifferentiableAt ℝ (fun y ↦ fun μ : Fin D ↦ homCurrentJ U φ y μ) x := by
    refine differentiableAt_pi.mpr fun μ ↦ ?_
    have heq : (fun y ↦ homCurrentJ U φ y μ) = fun y ↦
        scalingDim D * φ y * (minkowskiSign μ * partialCoord μ φ y) +
          ∑ α : Fin D, y α * energyMomentumTensor (canonicalLagrangian U) φ y μ α := by
      funext y; exact homCurrentJ_apply U φ y μ
    rw [heq]
    have h1 := ((hφ.differentiableAt (by simp)).const_mul (scalingDim D)).fun_mul
      ((differentiableAt_partialCoord hφ μ).const_mul (minkowskiSign μ))
    have h2 := DifferentiableAt.fun_sum (u := Finset.univ) fun α _ ↦
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.fun_mul
        (differentiableAt_energyMomentumTensor_canonical hU hφ μ α)
    exact h1.fun_add h2
  have hcomp : homCurrentJ U φ =
      (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv ∘
        fun y ↦ fun μ : Fin D ↦ homCurrentJ U φ y μ := by
    funext y; ext μ; rfl
  rw [hcomp]
  exact (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x hpi

/-- **Conservation of the Dilatation Current `J^μ`**: in spacetime dimension `D ≠ 2`, if `U` is
positively homogeneous of scaling-critical degree `D Δ_D⁻¹` and `φ` is a `C²` Euler-Lagrange
solution of `canonicalLagrangian U` on `Ω`, then `homCurrentJ U φ` is conserved on `Ω`. -/
theorem homCurrentJ_conserved {U : ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hD : D ≠ 2)
    (hU_hom : IsPosHomogeneous ((D : ℝ) * (scalingDim D)⁻¹) U)
    (hU_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 U (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (canonicalLagrangian U) Ω φ) :
    IsConservedCurrentOn Ω (homCurrentJ U φ) := by
  let L : Lagrangian D := canonicalLagrangian U
  let Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun ε y ↦ Real.exp (ε * scalingDim D) * φ (Real.exp ε • y)
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun y ↦ lagrangianEval L φ y • y
  have hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x) :=
    fun x hx ↦ contDiffAt_canonicalLagrangian (hU_cd x hx)
  have hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x := fun x hx ↦ by
    rw [isPerturbedFieldAt_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun y ↦ by simp [Φ]⟩
    have heq : Function.uncurry Φ = fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦
        Real.exp (z.1 * scalingDim D) * φ (Real.exp z.1 • z.2) := by funext ⟨ε, y⟩; rfl
    rw [heq]
    have h1 : ContDiffAt ℝ 2 (fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦
        Real.exp (z.1 * scalingDim D)) (0, x) :=
      Real.contDiff_exp.contDiffAt.comp (0, x) (contDiffAt_fst.mul contDiffAt_const)
    have harg : ContDiffAt ℝ 2 (fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦
        Real.exp z.1 • z.2) (0, x) :=
      (Real.contDiff_exp.contDiffAt.comp (0, x) contDiffAt_fst).smul contDiffAt_snd
    have hφ0 : ContDiffAt ℝ 2 φ (Real.exp (0 : ℝ) • x) := by simpa using hφ x hx
    exact h1.mul (hφ0.comp (0, x) harg)
  have hvar_at : ∀ y : EuclideanSpace ℝ (Fin D), DifferentiableAt ℝ φ y →
      variationDeriv Φ y = scalingDim D * φ y + ∑ α : Fin D, y α * partialCoord α φ y := by
    intro y hφy
    have h1 : HasDerivAt (fun ε : ℝ ↦ Real.exp (ε * scalingDim D)) (scalingDim D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (scalingDim D)).exp
    have harg : HasDerivAt (fun ε : ℝ ↦ Real.exp ε • y) y 0 := by
      simpa using (Real.hasDerivAt_exp (0 : ℝ)).smul_const y
    have hφ0 : HasFDerivAt φ (fderiv ℝ φ y) (Real.exp (0 : ℝ) • y) := by simpa using hφy.hasFDerivAt
    have h2 : HasDerivAt (fun ε : ℝ ↦ φ (Real.exp ε • y)) (fderiv ℝ φ y y) 0 :=
      hφ0.comp_hasDerivAt (0 : ℝ) harg
    rw [variationDeriv_def, (h1.fun_mul h2).deriv, fderiv_apply_eq_sum_partialCoord]
    simp [smul_eq_mul]
  have hvar_ev : ∀ x ∈ Ω, variationDeriv Φ =ᶠ[𝓝 x]
      fun y ↦ scalingDim D * φ y + ∑ α : Fin D, y α * partialCoord α φ y := fun x hx ↦ by
    filter_upwards [((hφ x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)]
      with y hy
    exact hvar_at y (hy.differentiableAt (by simp))
  have hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x := fun x hx ↦
    (differentiableAt_lagrangianEval ((hL x hx).differentiableAt (by simp)) (hφ x hx)).smul
      differentiableAt_id
  have hcons : IsConservedCurrentOn Ω (noetherNonlocalCurrent L φ Φ ψ) := by
    refine isConservedCurrentOn_of_totalDiv hL hΦ hψ hsol ?_
    rw [satisfiesTotalDivOn_iff]
    intro x hx
    rw [satisfiesTotalDivAt_iff]
    have hLdiff := (hL x hx).differentiableAt (by simp)
    have hUdiff := (hU_cd x hx).differentiableAt (by simp)
    have hφdiff := (hφ x hx).differentiableAt (by simp)
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ α : Fin D, y α * partialCoord α φ y) x :=
      DifferentiableAt.fun_sum fun α _ ↦
        (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.fun_mul
          (differentiableAt_partialCoord (hφ x hx) α)
    have hpc_var : ∀ μ : Fin D,
        partialCoord μ (variationDeriv Φ) x =
          (scalingDim D + 1) * partialCoord μ φ x +
            ∑ α : Fin D, x α * partialCoord α (partialCoord μ φ) x := fun μ ↦ by
      rw [partialCoord_congr_eventuallyEq μ (hvar_ev x hx),
        partialCoord_add μ (hφdiff.const_mul _) hsum_diff,
        partialCoord_const_mul μ _ _ hφdiff, partialCoord_finset_sum]
      · have hterm : ∀ α : Fin D,
            partialCoord μ (fun y ↦ y α * partialCoord α φ y) x =
              (if μ = α then partialCoord α φ x else 0) +
                x α * partialCoord α (partialCoord μ φ) x := fun α ↦ by
          have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y α) x :=
            (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
          rw [partialCoord_mul μ hproj (differentiableAt_partialCoord (hφ x hx) α),
            partialCoord_coord μ α x, partialCoord_comm (hφ x hx) μ α]
          split_ifs <;> ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      · intro α _
        exact (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.fun_mul
          (differentiableAt_partialCoord (hφ x hx) α)
    have hdiv : TauCeti.PDE.divVec ψ x =
        (D : ℝ) * lagrangianEval L φ x +
          ∑ α : Fin D, x α * partialCoord α (lagrangianEval L φ) x := by
      rw [divVec_eq_sum_partialCoord (hψ x hx)]
      have hterm : ∀ α : Fin D,
          partialCoord α (fun y ↦ ψ y α) x =
            lagrangianEval L φ x + x α * partialCoord α (lagrangianEval L φ) x := fun α ↦ by
        have hcomp : (fun y ↦ ψ y α) = fun y ↦ lagrangianEval L φ y * y α := by
          funext y; simp [ψ, PiLp.smul_apply, smul_eq_mul]
        have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y α) x :=
          (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
        rw [hcomp, partialCoord_mul α (differentiableAt_lagrangianEval hLdiff (hφ x hx)) hproj,
          partialCoord_coord_self]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have heuler : scalingDim D * (φ x * deriv U (φ x)) = (D : ℝ) * U (φ x) := by
      rw [mul_deriv_eq_of_isPosHomogeneous hU_hom hUdiff]
      have hΔ : scalingDim D ≠ 0 := scalingDim_ne_zero hD
      field_simp [hΔ]
    have hΔ1 : scalingDim D + 1 = (D : ℝ) / 2 := by rw [scalingDim_def]; ring
    have hLval : lagrangianEval L φ x =
        (1 / 2 : ℝ) * (∑ μ : Fin D, minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) -
          U (φ x) := by
      rw [lagrangianEval_def]; simp [L, minkowskiInner_def]
    rw [lagrangianVariationDeriv_eq_chain hLdiff (hΦ x hx), (hvar_ev x hx).self_of_nhds, hdiv]
    simp_rw [hpc_var, partialCoord_lagrangianEval _ hLdiff (hφ x hx)]
    dsimp only [L]
    simp_rw [lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent
        (isSpacetimeIndependent_canonicalLagrangian U), zero_add,
      lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hUdiff,
      lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
    have hgrad_split :
        (∑ μ : Fin D, (minkowskiSign μ * partialCoord μ φ x) *
          ((scalingDim D + 1) * partialCoord μ φ x +
            ∑ α : Fin D, x α * partialCoord α (partialCoord μ φ) x)) =
        (D : ℝ) * ((1 / 2 : ℝ) *
          ∑ μ : Fin D, minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) +
        ∑ α : Fin D, x α *
          ∑ μ : Fin D, (minkowskiSign μ * partialCoord μ φ x) *
            partialCoord α (partialCoord μ φ) x := by
      have h1 : ∀ μ : Fin D,
          (minkowskiSign μ * partialCoord μ φ x) *
            ((scalingDim D + 1) * partialCoord μ φ x +
              ∑ α : Fin D, x α * partialCoord α (partialCoord μ φ) x) =
          (D : ℝ) * ((1 / 2 : ℝ) * (minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x)) +
          ∑ α : Fin D, x α *
            ((minkowskiSign μ * partialCoord μ φ x) * partialCoord α (partialCoord μ φ) x) :=
        fun μ ↦ by
          rw [mul_add, Finset.mul_sum, hΔ1]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun α _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.mul_sum]
    have hfield_split :
        -deriv U (φ x) * (scalingDim D * φ x + ∑ α : Fin D, x α * partialCoord α φ x) =
          -((D : ℝ) * U (φ x)) +
            ∑ α : Fin D, x α * (-deriv U (φ x) * partialCoord α φ x) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · linarith
      · exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hgrad_split, hfield_split, hLval]
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [isConservedCurrentOn_iff] at hcons ⊢
  intro x hx
  have heq : homCurrentJ U φ =ᶠ[𝓝 x] noetherNonlocalCurrent L φ Φ ψ := by
    filter_upwards [hvar_ev x hx] with y hy
    ext μ
    rw [homCurrentJ_apply, noetherNonlocalCurrent_apply, hy,
      lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
    have hsum :
        (∑ α : Fin D, y α * energyMomentumTensor L φ y μ α) =
          (minkowskiSign μ * partialCoord μ φ y) * (∑ α : Fin D, y α * partialCoord α φ y) -
            lagrangianEval L φ y * y μ := by
      have hterm : ∀ α : Fin D,
          y α * energyMomentumTensor L φ y μ α =
            (minkowskiSign μ * partialCoord μ φ y) * (y α * partialCoord α φ y) -
              if μ = α then lagrangianEval L φ y * y α else 0 := fun α ↦ by
        rw [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    have hψ_mu : ψ y μ = lagrangianEval L φ y * y μ := by simp [ψ, PiLp.smul_apply, smul_eq_mul]
    change scalingDim D * φ y * (minkowskiSign μ * partialCoord μ φ y) +
        ∑ α : Fin D, y α * energyMomentumTensor L φ y μ α =
      (minkowskiSign μ * partialCoord μ φ y) *
          (scalingDim D * φ y + ∑ α : Fin D, y α * partialCoord α φ y) - ψ y μ
    rw [hsum, hψ_mu]
    ring
  rw [divVec_congr_eventuallyEq heq]
  exact hcons x hx

/-- **Conservation of the Tensor Current `H^{μν}`**: under the hypotheses of
`homCurrentJ_conserved`, every column `x ↦ (H^{0ν}(x), ..., H^{D-1,ν}(x))` of `homCurrentH` is a
conserved current on `Ω`. -/
theorem homCurrentH_conserved {U : ℝ → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hD : D ≠ 2)
    (hU_hom : IsPosHomogeneous ((D : ℝ) * (scalingDim D)⁻¹) U)
    (hU_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 U (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (canonicalLagrangian U) Ω φ) :
    ∀ ν : Fin D, IsConservedCurrentOn Ω (homCurrentH U φ ν) := by
  have hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 (canonicalLagrangian U) (x, φ x, spacetimeGrad φ x) :=
    fun x hx ↦ contDiffAt_canonicalLagrangian (hU_cd x hx)
  have hTcons : ∀ ν : Fin D, ∀ x ∈ Ω,
      TauCeti.PDE.divVec (energyMomentumUpperCurrent (canonicalLagrangian U) φ ν) x = 0 :=
    fun ν ↦ (isConservedCurrentOn_iff _ _).mp
      (energyMomentumUpperCurrent_conserved (isSpacetimeIndependent_canonicalLagrangian U)
        hL hφ hsol ν)
  have hJcons := (isConservedCurrentOn_iff _ _).mp
    (homCurrentJ_conserved hD hU_hom hU_cd hφ hsol)
  intro ν
  rw [isConservedCurrentOn_iff]
  intro x hx
  have hφdiff := (hφ x hx).differentiableAt (by simp)
  have hmink : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner y y) x :=
    (contDiff_minkowskiInner_self (n := 1)).differentiable (by simp) x
  have hJdiff := differentiableAt_homCurrentJ (hU_cd x hx) (hφ x hx)
  have hJcomp : ∀ μ : Fin D, DifferentiableAt ℝ (fun y ↦ homCurrentJ U φ y μ) x := fun μ ↦
    (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.comp x hJdiff
  have hTdiff : DifferentiableAt ℝ (energyMomentumUpperCurrent (canonicalLagrangian U) φ ν) x := by
    have hcomp : energyMomentumUpperCurrent (canonicalLagrangian U) φ ν =
        (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv ∘
          fun y ↦ fun μ : Fin D ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν := by
      funext y; ext μ; simp
    rw [hcomp]
    exact (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun μ ↦
        differentiableAt_energyMomentumTensorUpper_canonical (hU_cd x hx) (hφ x hx) μ ν)
  have hHdiff : DifferentiableAt ℝ (homCurrentH U φ ν) x := by
    have hcomp : homCurrentH U φ ν =
        (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv ∘
          fun y ↦ fun μ : Fin D ↦ homCurrentH U φ ν y μ := by funext y; ext μ; rfl
    rw [hcomp]
    refine (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun μ ↦ ?_)
    have heq : (fun y ↦ homCurrentH U φ ν y μ) = fun y ↦
        (1 / 2 : ℝ) * scalingDim D * minkowskiMetric D μ ν * (φ y) ^ 2 +
          (1 / 2 : ℝ) * minkowskiInner y y *
            energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν -
          y ν * homCurrentJ U φ y μ := by funext y; exact homCurrentH_apply U φ ν y μ
    rw [heq]
    exact (((hφdiff.fun_pow 2).const_mul _).fun_add ((hmink.const_mul _).fun_mul
      (differentiableAt_energyMomentumTensorUpper_canonical (hU_cd x hx) (hφ x hx) μ ν))).fun_sub
      ((EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.fun_mul
        (hJcomp μ))
  have hsq : ∀ μ : Fin D,
      partialCoord μ (fun y ↦ (φ y) ^ 2) x = 2 * φ x * partialCoord μ φ x := fun μ ↦ by
    have heq : (fun y ↦ (φ y) ^ 2) = fun y ↦ φ y * φ y := by funext y; ring
    rw [heq, partialCoord_mul μ hφdiff hφdiff]; ring
  have hterm : ∀ μ : Fin D,
      partialCoord μ (fun y ↦ homCurrentH U φ ν y μ) x =
        (if μ = ν then scalingDim D * φ x * (minkowskiSign μ * partialCoord μ φ x) else 0) +
        (x μ * energyMomentumTensor (canonicalLagrangian U) φ x ν μ +
          (1 / 2 : ℝ) * minkowskiInner x x *
            partialCoord μ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x) -
        ((if μ = ν then homCurrentJ U φ x μ else 0) +
          x ν * partialCoord μ (fun y ↦ homCurrentJ U φ y μ) x) := fun μ ↦ by
    have heq : (fun y ↦ homCurrentH U φ ν y μ) = fun y ↦
        (1 / 2 : ℝ) * scalingDim D * minkowskiMetric D μ ν * (φ y) ^ 2 +
          (1 / 2 : ℝ) * minkowskiInner y y *
            energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν -
          y ν * homCurrentJ U φ y μ := by funext y; exact homCurrentH_apply U φ ν y μ
    have hprojν : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν) x :=
      (EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
    have h1 := (hφdiff.fun_pow 2).const_mul ((1 / 2 : ℝ) * scalingDim D * minkowskiMetric D μ ν)
    have h2 := (hmink.const_mul (1 / 2 : ℝ)).fun_mul
      (differentiableAt_energyMomentumTensorUpper_canonical (hU_cd x hx) (hφ x hx) μ ν)
    have h3 := hprojν.fun_mul (hJcomp μ)
    rw [heq, partialCoord_sub μ (h1.fun_add h2) h3, partialCoord_add μ h1 h2,
      partialCoord_const_mul μ _ _ (hφdiff.fun_pow 2), hsq μ,
      partialCoord_mul μ (hmink.const_mul _)
        (differentiableAt_energyMomentumTensorUpper_canonical (hU_cd x hx) (hφ x hx) μ ν),
      partialCoord_const_mul μ _ _ hmink, partialCoord_minkowskiInner_self,
      partialCoord_mul μ hprojν (hJcomp μ),
      partialCoord_coord μ ν x, energyMomentumTensorUpper_canonicalLagrangian_symm U φ x μ ν,
      energyMomentumTensorUpper_def]
    have hsign := minkowskiSign_mul_self μ
    congr 1
    · congr 1
      · simp only [minkowskiMetric_apply]; split_ifs <;> ring
      · calc
          (1 / 2 : ℝ) * (2 * minkowskiSign μ * x μ) *
              (minkowskiSign μ * energyMomentumTensor (canonicalLagrangian U) φ x ν μ) +
            (1 / 2 : ℝ) * minkowskiInner x x *
              partialCoord μ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x
          _ = (minkowskiSign μ * minkowskiSign μ) *
                (x μ * energyMomentumTensor (canonicalLagrangian U) φ x ν μ) +
              (1 / 2 : ℝ) * minkowskiInner x x *
                partialCoord μ
                  (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x := by
            ring
          _ = _ := by rw [hsign, one_mul]
    · split_ifs <;> ring
  have hdivT :
      (∑ μ : Fin D,
        partialCoord μ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x) =
      0 := by
    have h0 := hTcons ν x hx
    rw [divVec_eq_sum_partialCoord hTdiff] at h0
    simpa [energyMomentumUpperCurrent_apply] using h0
  have hdivJ : (∑ μ : Fin D, partialCoord μ (fun y ↦ homCurrentJ U φ y μ) x) = 0 := by
    have h0 := hJcons x hx
    rwa [divVec_eq_sum_partialCoord hJdiff] at h0
  rw [divVec_eq_sum_partialCoord hHdiff]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  rw [hdivT, hdivJ, homCurrentJ_apply]
  ring

private theorem homWaveWitness_facts :
    let U : ℝ → ℝ := fun _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ y 0
    let x : EuclideanSpace ℝ (Fin 4) :=
      EuclideanSpace.single (0 : Fin 4) 1 + EuclideanSpace.single (1 : Fin 4) 1
    IsPosHomogeneous ((4 : ℝ) * (scalingDim 4)⁻¹) U ∧
    (∀ y, ContDiffAt ℝ 2 U (φ y)) ∧
    (∀ y, ContDiffAt ℝ 2 φ y) ∧
    IsEulerLagrangeSolOn (canonicalLagrangian U) Set.univ φ ∧
    minkowskiInner x x = 0 ∧
    homCurrentJ U φ x 0 = 3 / 2 ∧
    homCurrentJ U φ x 1 = -(1 / 2 : ℝ) := by
  intro U φ x
  have hφ_cd : ∀ y, ContDiffAt ℝ 2 φ y := fun y ↦
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt
  have hpc : ∀ (α : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      partialCoord α φ y = if α = 0 then 1 else 0 := fun α y ↦ partialCoord_coord α 0 y
  have hsol : IsEulerLagrangeSolOn (canonicalLagrangian U) Set.univ φ := by
    rw [isEulerLagrangeSolOn_iff]
    intro y _
    rw [eulerLagrangeOp_canonicalLagrangian (differentiableAt_const (0 : ℝ)) (hφ_cd y),
      dalembertian_def]
    have h2 : ∀ α : Fin 4, partialCoord α (partialCoord α φ) y = 0 := fun α ↦ by
      have heq : partialCoord α φ = fun _ ↦ if α = 0 then (1 : ℝ) else 0 := by
        funext z; exact hpc α z
      rw [heq, partialCoord_const]
    simp [h2]
  have hminkx : minkowskiInner x x = 0 := by
    simp [minkowskiInner_def, Fin.sum_univ_four, x, minkowskiSign_def]
  have hLval : lagrangianEval (canonicalLagrangian U) φ x = 1 / 2 := by
    simp [lagrangianEval_def, minkowskiInner_def, minkowskiSign_def, hpc, U]
  have hJ0 : homCurrentJ U φ x 0 = 3 / 2 := by
    simp [homCurrentJ_apply, Fin.sum_univ_four, energyMomentumTensor_def,
      lagrangianGradDeriv_canonicalLagrangian, minkowskiSign_def, hpc, hLval, x, φ]
    norm_num
  have hJ1 : homCurrentJ U φ x 1 = -(1 / 2 : ℝ) := by
    simp [homCurrentJ_apply, energyMomentumTensor_def,
      lagrangianGradDeriv_canonicalLagrangian, minkowskiSign_def, hpc, hLval, x, φ]
  exact ⟨by rw [isPosHomogeneous_iff]; intro _ _ _; simp [U],
    fun _ ↦ contDiffAt_const, hφ_cd, hsol, hminkx, hJ0, hJ1⟩

/-- The conserved tensor current `H^{μν}` is not symmetric in general: there exists a `C²`
on-shell solution in `D = 4` spacetime dimensions with `H^{μν} ≠ H^{νμ}`. -/
theorem exists_homCurrentH_not_symm :
    ∃ (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
      (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4),
      IsPosHomogeneous ((4 : ℝ) * (scalingDim 4)⁻¹) U ∧
      (∀ y, ContDiffAt ℝ 2 U (φ y)) ∧
      (∀ y, ContDiffAt ℝ 2 φ y) ∧
      IsEulerLagrangeSolOn (canonicalLagrangian U) Set.univ φ ∧
      homCurrentH U φ ν x μ ≠ homCurrentH U φ μ x ν := by
  let U : ℝ → ℝ := fun _ ↦ 0
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ y 0
  let x : EuclideanSpace ℝ (Fin 4) :=
    EuclideanSpace.single (0 : Fin 4) 1 + EuclideanSpace.single (1 : Fin 4) 1
  rcases homWaveWitness_facts with ⟨hhom, hU, hφ, hsol, hminkx, hJ0, hJ1⟩
  refine ⟨U, φ, x, 0, 1, hhom, hU, hφ, hsol, ?_⟩
  have hH01 : homCurrentH U φ 1 x 0 = -(3 / 2 : ℝ) := by
    rw [homCurrentH_apply, hminkx, hJ0]
    simp [x]
  have hH10 : homCurrentH U φ 0 x 1 = 1 / 2 := by
    rw [homCurrentH_apply, hminkx, hJ1]
    simp [x]
  rw [hH01, hH10]
  norm_num

/-- **Trace Identity for `|φ(x)|²` in Terms of `H^μ_μ`, `T^μ_μ`, and `J^μ`**: contracting
`H^{μν}` with the Minkowski metric yields
`D Δ_D φ(x)² = 2 H^μ_μ - (x · x) T^μ_μ + 2 x_μ J^μ`. -/
theorem sq_field_eq_homCurrents_trace (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    (D : ℝ) * scalingDim D * (φ x) ^ 2 =
      2 * (∑ μ : Fin D, minkowskiSign μ * homCurrentH U φ μ x μ) -
        minkowskiInner x x *
          (∑ μ : Fin D, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) +
        2 * minkowskiInner x (homCurrentJ U φ x) := by
  have hterm : ∀ μ : Fin D,
      minkowskiSign μ * homCurrentH U φ μ x μ =
        (1 / 2 : ℝ) * scalingDim D * (φ x) ^ 2 +
          (1 / 2 : ℝ) * minkowskiInner x x *
            energyMomentumTensor (canonicalLagrangian U) φ x μ μ -
          minkowskiSign μ * x μ * homCurrentJ U φ x μ := fun μ ↦ by
    simp only [homCurrentH_apply, minkowskiMetric_apply, ↓reduceIte, energyMomentumTensorUpper_def]
    have hsign := minkowskiSign_mul_self μ
    calc
      minkowskiSign μ *
          ((1 / 2 : ℝ) * scalingDim D * minkowskiSign μ * (φ x) ^ 2 +
            (1 / 2 : ℝ) * minkowskiInner x x *
              (minkowskiSign μ * energyMomentumTensor (canonicalLagrangian U) φ x μ μ) -
            x μ * homCurrentJ U φ x μ)
        = (minkowskiSign μ * minkowskiSign μ) * ((1 / 2 : ℝ) * scalingDim D * (φ x) ^ 2) +
          (minkowskiSign μ * minkowskiSign μ) *
            ((1 / 2 : ℝ) * minkowskiInner x x *
              energyMomentumTensor (canonicalLagrangian U) φ x μ μ) -
          minkowskiSign μ * x μ * homCurrentJ U φ x μ := by ring
      _ = _ := by rw [hsign, one_mul, one_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← minkowskiInner_def]
  ring

/-- **Distance-from-Origin Formula for `|φ(x)|`**: for `D ≠ 0` and `D ≠ 2`, the field magnitude
`|φ(x)|` is determined algebraically by the traces of `H`, `T`, and the contraction `x_μ J^μ`. -/
theorem abs_field_eq_sqrt_homCurrents (hD0 : D ≠ 0) (hD2 : D ≠ 2)
    (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    |φ x| =
      Real.sqrt
        ((2 * (∑ μ : Fin D, minkowskiSign μ * homCurrentH U φ μ x μ) -
            minkowskiInner x x *
              (∑ μ : Fin D, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) +
            2 * minkowskiInner x (homCurrentJ U φ x)) /
          ((D : ℝ) * scalingDim D)) := by
  rw [← sq_field_eq_homCurrents_trace U φ x]
  have hne : (D : ℝ) * scalingDim D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hD0) (scalingDim_ne_zero hD2)
  rw [mul_div_cancel_left₀ _ hne, Real.sqrt_sq_eq_abs]

/-- Vanishing criterion for the field at `x`: for `D ≠ 0` and `D ≠ 2`, `φ x = 0` holds if and
only if `2 H^μ_μ - (x · x) T^μ_μ + 2 x_μ J^μ = 0`. -/
theorem field_eq_zero_iff_homCurrents (hD0 : D ≠ 0) (hD2 : D ≠ 2)
    (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    φ x = 0 ↔
      2 * (∑ μ : Fin D, minkowskiSign μ * homCurrentH U φ μ x μ) -
        minkowskiInner x x *
          (∑ μ : Fin D, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) +
        2 * minkowskiInner x (homCurrentJ U φ x) = 0 := by
  rw [← sq_field_eq_homCurrents_trace U φ x]
  have hne : (D : ℝ) * scalingDim D ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hD0) (scalingDim_ne_zero hD2)
  simp [hne]

/-- On-shell counterexample in `D = 4` showing that replacing `+ 2 x_μ J^μ` with `- 2 x_μ J^μ`
in the distance-from-origin formula fails for a smooth Euler-Lagrange solution of a homogeneous
potential of critical degree `4 Δ_4⁻¹ = 4`. -/
theorem exists_dist_printed_sign_counterexample :
    ∃ (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)),
      IsPosHomogeneous ((4 : ℝ) * (scalingDim 4)⁻¹) U ∧
      (∀ y, ContDiffAt ℝ 2 U (φ y)) ∧
      (∀ y, ContDiffAt ℝ 2 φ y) ∧
      IsEulerLagrangeSolOn (canonicalLagrangian U) Set.univ φ ∧
      |φ x| ≠
        Real.sqrt
          ((2 * (∑ μ : Fin 4, minkowskiSign μ * homCurrentH U φ μ x μ) -
              minkowskiInner x x *
                (∑ μ : Fin 4, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) -
              2 * minkowskiInner x (homCurrentJ U φ x)) /
            ((4 : ℝ) * scalingDim 4)) := by
  let U : ℝ → ℝ := fun _ ↦ 0
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ y 0
  let x : EuclideanSpace ℝ (Fin 4) :=
    EuclideanSpace.single (0 : Fin 4) 1 + EuclideanSpace.single (1 : Fin 4) 1
  rcases homWaveWitness_facts with ⟨hhom, hU, hφ, hsol, hminkx, hJ0, hJ1⟩
  refine ⟨U, φ, x, hhom, hU, hφ, hsol, ?_⟩
  have hxJ : minkowskiInner x (homCurrentJ U φ x) = 2 := by
    rw [minkowskiInner_def, Fin.sum_univ_four, hJ0, hJ1]
    simp [x, minkowskiSign_def]
    norm_num
  have hφx : φ x = 1 := by simp [φ, x]
  have htr := sq_field_eq_homCurrents_trace U φ x
  rw [hminkx, hxJ, hφx, scalingDim_four] at htr
  have hHtr : (∑ μ : Fin 4, minkowskiSign μ * homCurrentH U φ μ x μ) = 0 := by
    simp only [Nat.cast_ofNat, mul_one, one_pow, zero_mul, sub_zero] at htr
    linarith
  rw [hHtr, hminkx, hxJ, hφx, scalingDim_four]
  have hrad : (2 * (0 : ℝ) - 0 *
      (∑ μ : Fin 4, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) - 2 * 2) /
      ((4 : ℝ) * 1) = -1 := by ring
  rw [hrad, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
  norm_num

/-- In `D = 1` spacetime dimension, the critical homogeneity degree `1 · Δ_1⁻¹` equals `-2`. -/
theorem homDegree_one : (1 : ℝ) * (scalingDim 1)⁻¹ = -2 := by
  norm_num [scalingDim_one]

/-- One-dimensional specialization of the distance-from-origin formula, recovering the
Gorni-Zampieri inverse-square (`k = -2`) relation with `1 · Δ_1 = -1 / 2`. -/
theorem abs_field_eq_sqrt_homCurrents_one (U : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    |φ x| =
      Real.sqrt
        ((2 * homCurrentH U φ 0 x 0 -
            (x 0) ^ 2 * energyMomentumTensor (canonicalLagrangian U) φ x 0 0 +
            2 * x 0 * homCurrentJ U φ x 0) /
          (-(1 / 2 : ℝ))) := by
  have h := abs_field_eq_sqrt_homCurrents (D := 1) one_ne_zero (by decide) U φ x
  have h0 : minkowskiSign (0 : Fin 1) = 1 := by simp [minkowskiSign_def]
  rw [h]
  congr 1
  simp only [Fin.sum_univ_one, minkowskiInner_def, h0, one_mul, scalingDim_one, Nat.cast_one]
  ring

end HomogeneousPotentials

/-! ### Dissipative Scalar Field Theories -/

section DissipativeTheories

variable {D : ℕ}

/-- Exponentially damped dissipative scalar field Lagrangian
`L_h(x, u, p) = exp(h_λ x^λ) ((1 / 2) η(p, p) - U(u))`. -/
def dissipativeLagrangian (h : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ) : Lagrangian D :=
  fun z ↦ Real.exp ⟪h, z.1⟫_ℝ * canonicalLagrangian U z

theorem dissipativeLagrangian_def (h : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D)) :
    dissipativeLagrangian h U z = Real.exp ⟪h, z.1⟫_ℝ * canonicalLagrangian U z := by
  rw [dissipativeLagrangian]

@[simp]
theorem dissipativeLagrangian_apply (h : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    dissipativeLagrangian h U (x, u, p) =
      Real.exp ⟪h, x⟫_ℝ * ((1 / 2 : ℝ) * minkowskiInner p p - U u) := by
  rw [dissipativeLagrangian_def, canonicalLagrangian_apply]

/-- Field derivative `δL_h/δφ = -exp(h_λ x^λ) U'(u)` of the dissipative Lagrangian. -/
theorem lagrangianFieldDeriv_dissipativeLagrangian (h : EuclideanSpace ℝ (Fin D)) {U : ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin D)) {u : ℝ} (p : EuclideanSpace ℝ (Fin D))
    (hU : DifferentiableAt ℝ U u) :
    lagrangianFieldDeriv (dissipativeLagrangian h U) x u p =
      -Real.exp ⟪h, x⟫_ℝ * deriv U u := by
  rw [lagrangianFieldDeriv_def]
  have heq : (fun v : ℝ ↦ dissipativeLagrangian h U (x, v, p)) =
      fun v ↦ Real.exp ⟪h, x⟫_ℝ * ((1 / 2 : ℝ) * minkowskiInner p p - U v) := by funext v; simp
  rw [heq, (((hasDerivAt_const u ((1 / 2 : ℝ) * minkowskiInner p p)).fun_sub
    hU.hasDerivAt).const_mul (Real.exp ⟪h, x⟫_ℝ)).deriv]
  ring

/-- Gradient derivative `δL_h/δ(∂_μ φ) = exp(h_λ x^λ) η_{μμ} p_μ` of the dissipative Lagrangian. -/
theorem lagrangianGradDeriv_dissipativeLagrangian (h : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianGradDeriv (dissipativeLagrangian h U) μ x u p =
      Real.exp ⟪h, x⟫_ℝ * (minkowskiSign μ * p μ) := by
  rw [lagrangianGradDeriv_def, ← partialCoord_def]
  have heq : (fun q : EuclideanSpace ℝ (Fin D) ↦ dissipativeLagrangian h U (x, u, q)) =
      fun q ↦ Real.exp ⟪h, x⟫_ℝ * canonicalLagrangian U (x, u, q) := by
    funext q; rw [dissipativeLagrangian_def]
  have hcan : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin D) ↦
      canonicalLagrangian U (x, u, q)) p := by
    have heq' : (fun q : EuclideanSpace ℝ (Fin D) ↦ canonicalLagrangian U (x, u, q)) =
        fun q ↦ (1 / 2 : ℝ) * minkowskiInner q q - U u := by funext q; simp
    rw [heq']
    exact (((contDiff_minkowskiInner_self (n := 1)).differentiable (by simp) p).const_mul
      _).fun_sub (differentiableAt_const _)
  rw [heq, partialCoord_const_mul μ _ _ hcan, partialCoord_def, ← lagrangianGradDeriv_def,
    lagrangianGradDeriv_canonicalLagrangian]

/-- Smoothness of `dissipativeLagrangian h U` inherits smoothness of `U`. -/
theorem contDiffAt_dissipativeLagrangian {n : WithTop ℕ∞} (h : EuclideanSpace ℝ (Fin D))
    {U : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin D)} {u : ℝ} {p : EuclideanSpace ℝ (Fin D)}
    (hU : ContDiffAt ℝ n U u) :
    ContDiffAt ℝ n (dissipativeLagrangian h U) (x, u, p) := by
  have heq : dissipativeLagrangian h U =
      fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        Real.exp ⟪h, z.1⟫_ℝ * canonicalLagrangian U z := by
    funext z; exact dissipativeLagrangian_def h U z
  rw [heq]
  exact ((contDiff_exp_inner_const_left h).contDiffAt.comp (x, u, p) contDiffAt_fst).mul
    (contDiffAt_canonicalLagrangian hU)

/-- Euler-Lagrange operator of the dissipative scalar field Lagrangian:
`EL(L_h, φ) = -exp(h_λ x^λ) (□φ + h_μ ∂^μ φ + U'(φ))`. -/
theorem eulerLagrangeOp_dissipativeLagrangian (h : EuclideanSpace ℝ (Fin D)) {U : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hU : DifferentiableAt ℝ U (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    eulerLagrangeOp (dissipativeLagrangian h U) φ x =
      -Real.exp ⟪h, x⟫_ℝ *
        (dalembertian φ x + minkowskiInner h (spacetimeGrad φ x) + deriv U (φ x)) := by
  have hmom_eq : momentumDensity (dissipativeLagrangian h U) φ =
      fun y ↦ Real.exp ⟪h, y⟫_ℝ • raiseIndex (spacetimeGrad φ y) := by
    funext y; ext μ; simp [lagrangianGradDeriv_dissipativeLagrangian]
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp ⟪h, y⟫_ℝ) x :=
    (contDiff_exp_inner_const_left (n := 1) h).differentiable (by simp) x
  have hmom_diff : DifferentiableAt ℝ (momentumDensity (dissipativeLagrangian h U) φ) x := by
    rw [hmom_eq]
    exact hexp_diff.smul
      (differentiable_raiseIndex.differentiableAt.comp x (differentiableAt_spacetimeGrad hφ))
  have hdiv : TauCeti.PDE.divVec (momentumDensity (dissipativeLagrangian h U) φ) x =
      Real.exp ⟪h, x⟫_ℝ * (minkowskiInner h (spacetimeGrad φ x) + dalembertian φ x) := by
    rw [divVec_eq_sum_partialCoord hmom_diff]
    have hterm : ∀ μ : Fin D,
        partialCoord μ (fun y ↦ momentumDensity (dissipativeLagrangian h U) φ y μ) x =
          Real.exp ⟪h, x⟫_ℝ * (minkowskiSign μ * h μ * partialCoord μ φ x) +
          Real.exp ⟪h, x⟫_ℝ * (minkowskiSign μ * partialCoord μ (partialCoord μ φ) x) := fun μ ↦ by
      have hcomp : (fun y ↦ momentumDensity (dissipativeLagrangian h U) φ y μ) =
          fun y ↦ Real.exp ⟪h, y⟫_ℝ * (minkowskiSign μ * partialCoord μ φ y) := by
        funext y; simp [lagrangianGradDeriv_dissipativeLagrangian]
      rw [hcomp, partialCoord_mul μ hexp_diff ((differentiableAt_partialCoord hφ μ).const_mul _),
        partialCoord_exp_inner_const_left,
        partialCoord_const_mul μ _ _ (differentiableAt_partialCoord hφ μ)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← dalembertian_def]
    rw [← mul_add]
    congr 1
    simp [minkowskiInner_def]
  rw [eulerLagrangeOp_def, lagrangianFieldDeriv_dissipativeLagrangian h x (spacetimeGrad φ x) hU,
    hdiv]
  ring

/-- Conserved current for a dissipative scalar field theory with degree-`2` homogeneous potential:
`j^μ = exp(h_λ x^λ) (φ ∂^μ φ + 2 h^{-1}_ν T_L^{μν})`. -/
def dissipativeCurrent (h hInv : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
    Real.exp ⟪h, x⟫_ℝ *
      (φ x * (minkowskiSign μ * partialCoord μ φ x) +
        2 * ∑ ν : Fin D, hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν)

theorem dissipativeCurrent_def (h hInv : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    dissipativeCurrent h hInv U φ x = (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
      Real.exp ⟪h, x⟫_ℝ *
        (φ x * (minkowskiSign μ * partialCoord μ φ x) +
          2 * ∑ ν : Fin D, hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν) := by
  rw [dissipativeCurrent]

@[simp]
theorem dissipativeCurrent_apply (h hInv : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    dissipativeCurrent h hInv U φ x μ =
      Real.exp ⟪h, x⟫_ℝ *
        (φ x * (minkowskiSign μ * partialCoord μ φ x) +
          2 * ∑ ν : Fin D, hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν) := by
  rw [dissipativeCurrent_def]
  rfl

/-- Algebraic identification of `dissipativeCurrent` with the nonlocal Noether current generated
by the mixed perturbation `Φ ε y = φ y + ε (φ y + 2 η(h⁻¹, ∂φ(y)))` and divergence potential
`ψ y = 2 exp(h_λ y^λ) L(φ(y), ∂φ(y)) (raiseIndex h⁻¹)`. -/
theorem noetherNonlocalCurrent_dissipative_eq (h hInv : EuclideanSpace ℝ (Fin D)) (U : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    noetherNonlocalCurrent (dissipativeLagrangian h U) φ
        (internalShiftFamily φ fun y ↦ φ y + 2 * minkowskiInner hInv (spacetimeGrad φ y))
        (fun y ↦
          (2 * Real.exp ⟪h, y⟫_ℝ * lagrangianEval (canonicalLagrangian U) φ y) • raiseIndex hInv) =
      dissipativeCurrent h hInv U φ := by
  funext x
  ext μ
  rw [noetherNonlocalCurrent_apply, dissipativeCurrent_apply, variationDeriv_internalShiftFamily,
    lagrangianGradDeriv_dissipativeLagrangian, spacetimeGrad_apply]
  have hsum :
      (∑ ν : Fin D, hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν) =
        (minkowskiSign μ * partialCoord μ φ x) * minkowskiInner hInv (spacetimeGrad φ x) -
          minkowskiSign μ * hInv μ * lagrangianEval (canonicalLagrangian U) φ x := by
    have hterm : ∀ ν : Fin D,
        hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν =
          (minkowskiSign μ * partialCoord μ φ x) *
              (minkowskiSign ν * hInv ν * partialCoord ν φ x) -
            if μ = ν then minkowskiSign ν * hInv ν * lagrangianEval (canonicalLagrangian U) φ x
            else 0 := fun ν ↦ by
      rw [energyMomentumTensorUpper_def, energyMomentumTensor_def,
        lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
    simp [minkowskiInner_def]
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, raiseIndex_apply]
  ring

/-- **Total Divergence Identity for Dissipative Theories**: for a `C³` field `φ`, a degree-`2`
positively homogeneous `C²` potential `U`, and dual vector `hInv` satisfying `η(h, hInv) = 1`,
the mixed perturbation `Φ ε y = φ y + ε (φ y + 2 η(hInv, ∂φ(y)))` satisfies the total divergence
condition with potential `ψ y = 2 exp(h_λ y^λ) L(φ(y), ∂φ(y)) (raiseIndex hInv)`. -/
theorem satisfiesTotalDivOn_dissipative {h hInv : EuclideanSpace ℝ (Fin D)} {U : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hU_hom : IsPosHomogeneous 2 U)
    (hU_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 U (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 3 φ x)
    (hhInv : minkowskiInner h hInv = 1) :
    SatisfiesTotalDivOn (dissipativeLagrangian h U) Ω
      (internalShiftFamily φ fun y ↦ φ y + 2 * minkowskiInner hInv (spacetimeGrad φ y))
      (fun y ↦
        (2 * Real.exp ⟪h, y⟫_ℝ * lagrangianEval (canonicalLagrangian U) φ y) •
          raiseIndex hInv) := by
  let g : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun y ↦ φ y + 2 * minkowskiInner hInv (spacetimeGrad φ y)
  let Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := internalShiftFamily φ g
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun y ↦ (2 * Real.exp ⟪h, y⟫_ℝ * lagrangianEval (canonicalLagrangian U) φ y) • raiseIndex hInv
  rw [satisfiesTotalDivOn_iff]
  intro x hx
  rw [satisfiesTotalDivAt_iff]
  have hφ2 : ContDiffAt ℝ 2 φ x := (hφ x hx).of_le (by norm_num)
  have hUdiff := (hU_cd x hx).differentiableAt (by simp)
  have hLcan_diff : DifferentiableAt ℝ (canonicalLagrangian U) (x, φ x, spacetimeGrad φ x) :=
    (contDiffAt_canonicalLagrangian (hU_cd x hx)).differentiableAt (by simp)
  have hL_diff : DifferentiableAt ℝ (dissipativeLagrangian h U) (x, φ x, spacetimeGrad φ x) :=
    (contDiffAt_dissipativeLagrangian h (hU_cd x hx)).differentiableAt (by simp)
  have hmink_pt : ∀ y, minkowskiInner hInv (spacetimeGrad φ y) =
      ∑ α : Fin D, minkowskiSign α * hInv α * partialCoord α φ y := fun y ↦ by
    simp [minkowskiInner_def]
  have hg_cd : ContDiffAt ℝ 2 g x := by
    have hmink2 : ContDiffAt ℝ 2 (fun y ↦ minkowskiInner hInv (spacetimeGrad φ y)) x := by
      have heq : (fun y ↦ minkowskiInner hInv (spacetimeGrad φ y)) =
          fun y ↦ ∑ α : Fin D, minkowskiSign α * hInv α * partialCoord α φ y := funext hmink_pt
      rw [heq]
      exact ContDiffAt.sum fun α _ ↦
        contDiffAt_const.mul (contDiffAt_partialCoord (n := 2) (hφ x hx) α)
    exact hφ2.add (contDiffAt_const.mul hmink2)
  have hΦx : IsPerturbedFieldAt φ Φ x := isPerturbedFieldAt_internalShiftFamily hφ2 hg_cd
  have hvar : variationDeriv Φ = g := funext fun y ↦ variationDeriv_internalShiftFamily φ g y
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp ⟪h, y⟫_ℝ) x :=
    (contDiff_exp_inner_const_left (n := 1) h).differentiable (by simp) x
  have hLeval_diff := differentiableAt_lagrangianEval hLcan_diff hφ2
  have hψ_diff : DifferentiableAt ℝ ψ x :=
    ((hexp_diff.const_mul 2).fun_mul hLeval_diff).smul_const (raiseIndex hInv)
  have hpc_g : ∀ μ : Fin D,
      partialCoord μ g x =
        partialCoord μ φ x +
          2 * ∑ α : Fin D, minkowskiSign α * hInv α * partialCoord α (partialCoord μ φ) x :=
    fun μ ↦ by
      have hmink_diff : DifferentiableAt ℝ
          (fun y ↦ ∑ α : Fin D, minkowskiSign α * hInv α * partialCoord α φ y) x :=
        DifferentiableAt.fun_sum fun α _ ↦ (differentiableAt_partialCoord hφ2 α).const_mul _
      dsimp only [g]
      simp_rw [hmink_pt]
      rw [partialCoord_add μ (hφ2.differentiableAt (by simp)) (hmink_diff.const_mul 2),
        partialCoord_const_mul μ 2 _ hmink_diff, partialCoord_finset_sum]
      · congr 2
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [partialCoord_const_mul μ _ _ (differentiableAt_partialCoord hφ2 α),
          partialCoord_comm hφ2 μ α]
      · intro α _; exact (differentiableAt_partialCoord hφ2 α).const_mul _
  have hdiv : TauCeti.PDE.divVec ψ x =
      Real.exp ⟪h, x⟫_ℝ * (2 * lagrangianEval (canonicalLagrangian U) φ x +
        2 * ∑ α : Fin D, minkowskiSign α * hInv α *
          partialCoord α (lagrangianEval (canonicalLagrangian U) φ) x) := by
    rw [divVec_eq_sum_partialCoord hψ_diff]
    have hterm : ∀ α : Fin D,
        partialCoord α (fun y ↦ ψ y α) x =
          2 * Real.exp ⟪h, x⟫_ℝ * lagrangianEval (canonicalLagrangian U) φ x *
              (minkowskiSign α * h α * hInv α) +
            2 * Real.exp ⟪h, x⟫_ℝ * (minkowskiSign α * hInv α *
              partialCoord α (lagrangianEval (canonicalLagrangian U) φ) x) := fun α ↦ by
      have hcomp : (fun y ↦ ψ y α) =
          fun y ↦ (2 * (minkowskiSign α * hInv α)) *
            (Real.exp ⟪h, y⟫_ℝ * lagrangianEval (canonicalLagrangian U) φ y) := by
        funext y; simp only [ψ, PiLp.smul_apply, smul_eq_mul, raiseIndex_apply]; ring
      rw [hcomp, partialCoord_const_mul α _ _ (hexp_diff.fun_mul hLeval_diff),
        partialCoord_mul α hexp_diff hLeval_diff, partialCoord_exp_inner_const_left]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hhInv' : (∑ α : Fin D, minkowskiSign α * h α * hInv α) = 1 := by
      simpa [minkowskiInner_def] using hhInv
    rw [hhInv']
    ring
  have heuler : φ x * deriv U (φ x) = 2 * U (φ x) :=
    mul_deriv_eq_of_isPosHomogeneous hU_hom hUdiff
  have hLval : lagrangianEval (canonicalLagrangian U) φ x =
      (1 / 2 : ℝ) * (∑ μ : Fin D, minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) -
        U (φ x) := by
    rw [lagrangianEval_def]; simp [minkowskiInner_def]
  rw [lagrangianVariationDeriv_eq_chain hL_diff hΦx, hvar, hdiv]
  simp_rw [hpc_g, partialCoord_lagrangianEval _ hLcan_diff hφ2,
    lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent
      (isSpacetimeIndependent_canonicalLagrangian U), zero_add,
    lagrangianFieldDeriv_dissipativeLagrangian h x (spacetimeGrad φ x) hUdiff,
    lagrangianGradDeriv_dissipativeLagrangian,
    lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hUdiff,
    lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
  have hgrad_split :
      (∑ μ : Fin D, Real.exp ⟪h, x⟫_ℝ * (minkowskiSign μ * partialCoord μ φ x) *
        (partialCoord μ φ x +
          2 * ∑ α : Fin D, minkowskiSign α * hInv α * partialCoord α (partialCoord μ φ) x)) =
      Real.exp ⟪h, x⟫_ℝ *
        ((∑ μ : Fin D, minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) +
          2 * ∑ α : Fin D, minkowskiSign α * hInv α *
            ∑ μ : Fin D, (minkowskiSign μ * partialCoord μ φ x) *
              partialCoord α (partialCoord μ φ) x) := by
    have h1 : ∀ μ : Fin D,
        Real.exp ⟪h, x⟫_ℝ * (minkowskiSign μ * partialCoord μ φ x) *
          (partialCoord μ φ x +
            2 * ∑ α : Fin D, minkowskiSign α * hInv α * partialCoord α (partialCoord μ φ) x) =
        Real.exp ⟪h, x⟫_ℝ * (minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) +
        Real.exp ⟪h, x⟫_ℝ * (2 * ∑ α : Fin D, minkowskiSign α * hInv α *
          ((minkowskiSign μ * partialCoord μ φ x) * partialCoord α (partialCoord μ φ) x)) :=
      fun μ ↦ by
        simp only [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← mul_add]
    congr 2
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.mul_sum]
  have hfield_split :
      -Real.exp ⟪h, x⟫_ℝ * deriv U (φ x) * g x =
        Real.exp ⟪h, x⟫_ℝ * (-(2 * U (φ x)) +
          2 * ∑ α : Fin D, minkowskiSign α * hInv α * (-deriv U (φ x) * partialCoord α φ x)) := by
    dsimp only [g]
    rw [minkowskiInner_def]
    simp only [spacetimeGrad_apply, mul_add, Finset.mul_sum]
    congr 1
    · calc
        -Real.exp ⟪h, x⟫_ℝ * deriv U (φ x) * φ x = -Real.exp ⟪h, x⟫_ℝ * (φ x * deriv U (φ x)) := by
          ring
        _ = Real.exp ⟪h, x⟫_ℝ * -(2 * U (φ x)) := by rw [heuler]; ring
    · exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hgrad_split, hfield_split, hLval]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

private theorem sum_partialCoord_energyMomentumTensorUpper_canonical {U : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hU : ContDiffAt ℝ 2 U (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (ν : Fin D) :
    (∑ μ : Fin D,
      partialCoord μ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x) =
      minkowskiSign ν * (dalembertian φ x + deriv U (φ x)) * partialCoord ν φ x := by
  have hLdiff : DifferentiableAt ℝ (canonicalLagrangian U) (x, φ x, spacetimeGrad φ x) :=
    (contDiffAt_canonicalLagrangian hU).differentiableAt (by simp)
  have hUdiff := hU.differentiableAt (by simp)
  have hterm : ∀ μ : Fin D,
      partialCoord μ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x =
        minkowskiSign ν *
          ((minkowskiSign μ * partialCoord μ (partialCoord μ φ) x) * partialCoord ν φ x +
            (minkowskiSign μ * partialCoord μ φ x) * partialCoord ν (partialCoord μ φ) x -
            if μ = ν then partialCoord ν (lagrangianEval (canonicalLagrangian U) φ) x else 0) :=
    fun μ ↦ by
      have heq : (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) =
          fun y ↦ minkowskiSign ν *
            ((minkowskiSign μ * partialCoord μ φ y) * partialCoord ν φ y -
              if μ = ν then lagrangianEval (canonicalLagrangian U) φ y else 0) := by
        funext y
        rw [energyMomentumTensorUpper_def, energyMomentumTensor_def,
          lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
      have hkin := ((differentiableAt_partialCoord hφ μ).const_mul (minkowskiSign μ)).fun_mul
        (differentiableAt_partialCoord hφ ν)
      have hite_diff : DifferentiableAt ℝ
          (fun y ↦ if μ = ν then lagrangianEval (canonicalLagrangian U) φ y else 0) x := by
        by_cases hμν : μ = ν
        · simp only [hμν, ↓reduceIte]; exact differentiableAt_lagrangianEval hLdiff hφ
        · simp only [hμν, ↓reduceIte]; exact differentiableAt_const (0 : ℝ)
      rw [heq, partialCoord_const_mul μ _ _ (hkin.fun_sub hite_diff),
        partialCoord_sub μ hkin hite_diff,
        partialCoord_mul μ ((differentiableAt_partialCoord hφ μ).const_mul _)
          (differentiableAt_partialCoord hφ ν),
        partialCoord_const_mul μ _ _ (differentiableAt_partialCoord hφ μ),
        partialCoord_comm hφ μ ν]
      congr 1
      by_cases hμν : μ = ν
      · subst hμν; simp
      · simp [hμν]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, ← dalembertian_def,
    partialCoord_lagrangianEval ν hLdiff hφ,
    lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent
      (isSpacetimeIndependent_canonicalLagrangian U), zero_add,
    lagrangianFieldDeriv_canonicalLagrangian x (spacetimeGrad φ x) hUdiff,
    lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
  ring

/-- **Conservation of the Dissipative Current (Sharp `C²` Regularity)**: if `U` is positively
homogeneous of degree `2`, `h` and `hInv` satisfy `η(h, hInv) = 1`, and `φ` is a `C²`
Euler-Lagrange solution of `dissipativeLagrangian h U` on `Ω`, then `dissipativeCurrent h hInv U φ`
is conserved on `Ω`. -/
theorem dissipativeCurrent_conserved {h hInv : EuclideanSpace ℝ (Fin D)} {U : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hU_hom : IsPosHomogeneous 2 U)
    (hU_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 U (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hhInv : minkowskiInner h hInv = 1)
    (hsol : IsEulerLagrangeSolOn (dissipativeLagrangian h U) Ω φ) :
    IsConservedCurrentOn Ω (dissipativeCurrent h hInv U φ) := by
  rw [isConservedCurrentOn_iff]
  intro x hx
  have hφdiff := (hφ x hx).differentiableAt (by simp)
  have hUdiff := (hU_cd x hx).differentiableAt (by simp)
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp ⟪h, y⟫_ℝ) x :=
    (contDiff_exp_inner_const_left (n := 1) h).differentiable (by simp) x
  have hTsum_diff : ∀ μ : Fin D, DifferentiableAt ℝ
      (fun y ↦ ∑ ν : Fin D,
        hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x := fun μ ↦
    DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_energyMomentumTensorUpper_canonical
        (hU_cd x hx) (hφ x hx) μ ν).const_mul _
  have hKdiff : ∀ μ : Fin D, DifferentiableAt ℝ
      (fun y ↦ φ y * (minkowskiSign μ * partialCoord μ φ y) +
        2 * ∑ ν : Fin D, hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x :=
    fun μ ↦
      (hφdiff.fun_mul ((differentiableAt_partialCoord (hφ x hx) μ).const_mul _)).fun_add
        ((hTsum_diff μ).const_mul 2)
  have hj_diff : DifferentiableAt ℝ (dissipativeCurrent h hInv U φ) x := by
    have hcomp : dissipativeCurrent h hInv U φ =
        (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv ∘
          fun y ↦ fun μ : Fin D ↦ dissipativeCurrent h hInv U φ y μ := by funext y; ext μ; rfl
    rw [hcomp]
    refine (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun μ ↦ ?_)
    have heq : (fun y ↦ dissipativeCurrent h hInv U φ y μ) = fun y ↦
        Real.exp ⟪h, y⟫_ℝ * (φ y * (minkowskiSign μ * partialCoord μ φ y) +
          2 * ∑ ν : Fin D, hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) := by
      funext y; exact dissipativeCurrent_apply h hInv U φ y μ
    rw [heq]
    exact hexp_diff.fun_mul (hKdiff μ)
  have hel : dalembertian φ x + minkowskiInner h (spacetimeGrad φ x) + deriv U (φ x) = 0 := by
    have h0 := (isEulerLagrangeSolOn_iff _ _ _).mp hsol x hx
    rw [eulerLagrangeOp_dissipativeLagrangian h hUdiff (hφ x hx)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _))
  have heuler : φ x * deriv U (φ x) = 2 * U (φ x) :=
    mul_deriv_eq_of_isPosHomogeneous hU_hom hUdiff
  have hterm : ∀ μ : Fin D,
      partialCoord μ (fun y ↦ dissipativeCurrent h hInv U φ y μ) x =
        Real.exp ⟪h, x⟫_ℝ *
          ((h μ * (φ x * (minkowskiSign μ * partialCoord μ φ x)) +
            2 * (h μ * ∑ ν : Fin D, hInv ν *
              energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν)) +
           ((minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x +
              φ x * (minkowskiSign μ * partialCoord μ (partialCoord μ φ) x)) +
            2 * ∑ ν : Fin D, hInv ν *
              partialCoord μ
                (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x)) :=
    fun μ ↦ by
      have heq : (fun y ↦ dissipativeCurrent h hInv U φ y μ) = fun y ↦
          Real.exp ⟪h, y⟫_ℝ * (φ y * (minkowskiSign μ * partialCoord μ φ y) +
            2 * ∑ ν : Fin D,
              hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) := by
        funext y; exact dissipativeCurrent_apply h hInv U φ y μ
      rw [heq, partialCoord_mul μ hexp_diff (hKdiff μ), partialCoord_exp_inner_const_left,
        partialCoord_add μ
          (hφdiff.fun_mul ((differentiableAt_partialCoord (hφ x hx) μ).const_mul _))
          ((hTsum_diff μ).const_mul 2),
        partialCoord_mul μ hφdiff ((differentiableAt_partialCoord (hφ x hx) μ).const_mul _),
        partialCoord_const_mul μ _ _ (differentiableAt_partialCoord (hφ x hx) μ),
        partialCoord_const_mul μ 2 _ (hTsum_diff μ), partialCoord_finset_sum]
      · simp_rw [partialCoord_const_mul μ _ _
          (differentiableAt_energyMomentumTensorUpper_canonical (hU_cd x hx) (hφ x hx) μ _)]
        ring
      · intro ν _
        exact (differentiableAt_energyMomentumTensorUpper_canonical
          (hU_cd x hx) (hφ x hx) μ ν).const_mul _
  have hsum1 :
      (∑ μ : Fin D, h μ * (φ x * (minkowskiSign μ * partialCoord μ φ x))) =
        φ x * minkowskiInner h (spacetimeGrad φ x) := by
    rw [minkowskiInner_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp only [spacetimeGrad_apply]; ring
  have hsum2 :
      (∑ μ : Fin D, h μ * ∑ ν : Fin D, hInv ν *
          energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν) =
        minkowskiInner h (spacetimeGrad φ x) * minkowskiInner hInv (spacetimeGrad φ x) -
          lagrangianEval (canonicalLagrangian U) φ x := by
    have hexp : ∀ μ ν : Fin D,
        h μ * (hInv ν * energyMomentumTensorUpper (canonicalLagrangian U) φ x μ ν) =
          (minkowskiSign μ * h μ * partialCoord μ φ x) *
              (minkowskiSign ν * hInv ν * partialCoord ν φ x) -
            if μ = ν then
              (minkowskiSign μ * h μ * hInv μ) * lagrangianEval (canonicalLagrangian U) φ x
            else 0 := fun μ ν ↦ by
      rw [energyMomentumTensorUpper_def, energyMomentumTensor_def,
        lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply]
      split_ifs with hμν
      · subst hμν; ring
      · ring
    simp_rw [Finset.mul_sum, hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, ← Finset.sum_mul, ← minkowskiInner_def]
    rw [hhInv, one_mul]
    simp [minkowskiInner_def]
  have hsum3 :
      (∑ μ : Fin D, minkowskiSign μ * partialCoord μ φ x * partialCoord μ φ x) =
        minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) := by
    simp [minkowskiInner_def]
  have hsum4 :
      (∑ μ : Fin D, ∑ ν : Fin D, hInv ν *
          partialCoord μ (fun y ↦ energyMomentumTensorUpper (canonicalLagrangian U) φ y μ ν) x) =
        (dalembertian φ x + deriv U (φ x)) * minkowskiInner hInv (spacetimeGrad φ x) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,
      sum_partialCoord_energyMomentumTensorUpper_canonical (hU_cd x hx) (hφ x hx)]
    rw [minkowskiInner_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp only [spacetimeGrad_apply]; ring
  rw [divVec_eq_sum_partialCoord hj_diff]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, hsum3, ← dalembertian_def, hsum4, lagrangianEval_def,
    canonicalLagrangian_apply]
  have hkey :
      φ x * minkowskiInner h (spacetimeGrad φ x) +
        2 * (minkowskiInner h (spacetimeGrad φ x) * minkowskiInner hInv (spacetimeGrad φ x) -
          ((1 / 2 : ℝ) * minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) - U (φ x))) +
        (minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) + φ x * dalembertian φ x +
          2 * ((dalembertian φ x + deriv U (φ x)) * minkowskiInner hInv (spacetimeGrad φ x))) =
      (φ x + 2 * minkowskiInner hInv (spacetimeGrad φ x)) *
          (dalembertian φ x + minkowskiInner h (spacetimeGrad φ x) + deriv U (φ x)) +
        (2 * U (φ x) - φ x * deriv U (φ x)) := by ring
  rw [hkey, hel, heuler]
  ring

/-- Canonical specialization of `dissipativeCurrent_conserved` for any non-null damping covector
`h` (`η(h, h) ≠ 0`), taking `hInv = η(h, h)⁻¹ • h`. -/
theorem dissipativeCurrent_conserved_of_nonnull {h : EuclideanSpace ℝ (Fin D)} {U : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hh : minkowskiInner h h ≠ 0)
    (hU_hom : IsPosHomogeneous 2 U)
    (hU_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 U (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (dissipativeLagrangian h U) Ω φ) :
    IsConservedCurrentOn Ω (dissipativeCurrent h ((minkowskiInner h h)⁻¹ • h) U φ) := by
  refine dissipativeCurrent_conserved hU_hom hU_cd hφ ?_ hsol
  rw [minkowskiInner_comm, minkowskiInner_smul_left, inv_mul_cancel₀ hh]

/-- One-dimensional specialization of `dissipativeCurrent_conserved`, recovering the Gorni-Zampieri
first integral for a damped mechanical system `q'' + h q' + U'(q) = 0` with `h ≠ 0`. -/
theorem dissipativeCurrent_conserved_one {h : EuclideanSpace ℝ (Fin 1)} {U : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hh : h 0 ≠ 0)
    (hU_hom : IsPosHomogeneous 2 U)
    (hU_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 U (φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (dissipativeLagrangian h U) Ω φ) :
    IsConservedCurrentOn Ω
      (dissipativeCurrent h ((h 0)⁻¹ • EuclideanSpace.single (0 : Fin 1) 1) U φ) := by
  refine dissipativeCurrent_conserved hU_hom hU_cd hφ ?_ hsol
  simp [minkowskiInner_def, minkowskiSign_def, mul_inv_cancel₀ hh]

end DissipativeTheories

end Papers.arxiv_2208_04442
