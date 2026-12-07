module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite-Dimensional Dual Variational Principle for Algebraic Systems

This module formalizes the finite-dimensional optimization and duality framework for generally
nonlinear systems of algebraic equations `A(x) = 0` (`A : E → F`), together with its coordinate
specialization on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin N)`, comparison with the
linear least-squares normal equations, sign-accurate quadratic dual characterizations, and explicit
underdetermined linear and coupled nonlinear witnesses.

Given a primal map `A : E → F`, an auxiliary scalar potential `H : E → ℝ`, and a dual-to-primal
mapping `xH : F → E` solving the primal stationarity equation
`∀ dx, ⟪z, fderiv ℝ A (xH z) dx⟫_ℝ + fderiv ℝ H (xH z) dx = 0`, the envelope identity cancels the
primal derivative contribution in the dual objective
`finDimDualAction A H xH z = ⟪z, A (xH z)⟫_ℝ + H (xH z)`, yielding `∇ S_H(z) = A(x_H(z))`. Hence
every critical point `z₀` of `S_H` produces a primal root `x_H(z₀)` of `A(x) = 0`, and when `y` is
the unique root of `A(x) = 0`, every admissible `(H, xH)` and every dual critical point `z₀`
recovers `x_H(z₀) = y`.

## Main declarations

- `finDimPreAction`, `finDimPreAction_def`, `finDimPreAction_apply`, `finDimPreAction_euclidean`:
  auxiliary pre-action `Ŝ_H(x, z) = ⟪z, A x⟫_ℝ + H x` and its Euclidean coordinate expansion.
- `IsStationaryPrimal`, `isStationaryPrimal_def`, `isStationaryPrimal_iff`,
  `isStationaryPrimal_iff_of_hasFDerivAt`, `hasFDerivAt_finDimPreAction_left`,
  `isStationaryPrimal_iff_fderiv_finDimPreAction`, `isStationaryPrimal_iff_partialDeriv`: primal
  stationarity condition and its Fréchet and Euclidean coordinate equivalences.
- `finDimDualAction`, `finDimDualAction_def`, `finDimDualAction_apply`,
  `finDimDualAction_euclidean`: dual objective `S_H(z) = Ŝ_H(x_H(z), z)` and its Euclidean
  coordinate formula.
- `hasFDerivAt_finDimDualAction`, `hasGradientAt_finDimDualAction`, `gradient_finDimDualAction`,
  `spatialGrad_finDimDualAction`, `partialDeriv_finDimDualAction`: envelope / first-derivative
  identities on real inner product spaces, Hilbert spaces, and Euclidean coordinates.
- `eq_zero_of_fderiv_finDimDualAction_eq_zero`, `eq_zero_of_gradient_finDimDualAction_eq_zero`,
  `eq_zero_of_partialDeriv_finDimDualAction_eq_zero`,
  `eq_unique_of_gradient_finDimDualAction_eq_zero`,
  `existsUnique_of_existsUnique_gradient_finDimDualAction_eq_zero`: critical-point solution
  recovery, uniqueness independence of `(H, xH)`, and selection-criterion uniqueness.
- `range_mul_transpose_eq_range`, `exists_leastSquares_solution`,
  `mulVec_transpose_eq_of_mul_transpose_eq`, `exists_dualLinear_iff_exists_linear`: column-space
  identity `range (Abar * Abarᵀ) = range Abar`, unconditional solvability of the least-squares
  normal equations `(Abarᵀ * Abar) z = Abarᵀ b`, and consistency equivalence for
  `(Abar * Abarᵀ) z = b`.
- `linearPrimalMap`, `isStationaryPrimal_linear_pos_quadratic_iff`,
  `gradient_finDimDualAction_linear_pos_quadratic`,
  `gradient_finDimDualAction_linear_pos_quadratic_eq_zero_iff`,
  `mulVec_eq_of_gradient_finDimDualAction_linear_pos_quadratic_eq_zero`,
  `isStationaryPrimal_linear_neg_quadratic_iff`,
  `gradient_finDimDualAction_linear_neg_quadratic`,
  `gradient_finDimDualAction_linear_neg_quadratic_eq_zero_iff`,
  `mulVec_eq_of_gradient_finDimDualAction_linear_neg_quadratic_eq_zero`,
  `counterexample_finDimDual_quadratic_pos_sign`: sign-accurate dual quadratic characterizations
  for `H(x) = (1/2) ‖x‖²` versus `H(x) = -(1/2) ‖x‖²` and the `1 × 1` counterexample to combining
  `H(x) = (1/2) ‖x‖²` with `(Abar * Abarᵀ) z = +b`.
- `underdeterminedMatrix`, `underdetermined_linear_dual_witness`, `nonlinearSystem`,
  `nonlinearPotential`, `nonlinearPrimalMap`, `nonlinear_two_by_two_dual_witness`: concrete
  non-vacuity witnesses for an underdetermined `1 × 2` linear system and a coupled nonlinear
  `2 × 2` algebraic system on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 2
  (`\label{sec:fin_dim}`, lines 70–120):
  - `\label{eq:alg_sys}` and pre-action / dual objective displays (lines 73–87): `finDimPreAction`,
    `finDimPreAction_euclidean`, `finDimDualAction`, `finDimDualAction_euclidean`.
  - `\label{eq:H_fin_dim}` and global primal stationarity display (lines 89–98):
    `IsStationaryPrimal`, `isStationaryPrimal_iff_fderiv_finDimPreAction`,
    `isStationaryPrimal_iff_partialDeriv`.
  - Envelope derivative identity and critical-point bullets (lines 100–108):
    `hasFDerivAt_finDimDualAction`, `gradient_finDimDualAction`, `partialDeriv_finDimDualAction`,
    `eq_zero_of_gradient_finDimDualAction_eq_zero`,
    `eq_unique_of_gradient_finDimDualAction_eq_zero`,
    `existsUnique_of_existsUnique_gradient_finDimDualAction_eq_zero`.
  - Least-squares comparison and quadratic dual linear system (lines 109–120):
    `exists_leastSquares_solution`, `range_mul_transpose_eq_range`,
    `exists_dualLinear_iff_exists_linear`, `mulVec_transpose_eq_of_mul_transpose_eq`,
    `isStationaryPrimal_linear_pos_quadratic_iff`,
    `gradient_finDimDualAction_linear_pos_quadratic_eq_zero_iff`,
    `isStationaryPrimal_linear_neg_quadratic_iff`,
    `gradient_finDimDualAction_linear_neg_quadratic_eq_zero_iff`,
    `counterexample_finDimDual_quadratic_pos_sign`.

## Formalization Notes

- Sign convention note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v4`, Section 2, lines 113–117): for `A(x) = Abar x - b` with positive quadratic
  potential `H(x) = (1/2) xᵀ x` in `Ŝ_H(x, z) = zᵀ (Abar x - b) + H(x)`, primal stationarity
  `Abarᵀ z + x = 0` yields `x_H(z) = -Abarᵀ z` and dual critical-point equation
  `Abar Abarᵀ z = -b` (whereas `x_H(z) = Abarᵀ z` and `Abar Abarᵀ z = b` arise from the negative
  quadratic `H(x) = -(1/2) xᵀ x`, matching the `-M` sign convention used in Section 4). Both sign
  choices are formalized alongside the `1 × 1` counterexample
  `counterexample_finDimDual_quadratic_pos_sign`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_00079

open InnerProductSpace Matrix
open scoped Gradient Matrix RealInnerProductSpace

/-! ### Auxiliary Pre-Action, Primal Stationarity, and Dual Objective -/

section PreAction

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Auxiliary pre-action `Ŝ_H(x, z) = ⟪z, A x⟫_ℝ + H x` pairing a primal map `A : E → F` with a
dual multiplier `z : F` and an auxiliary scalar potential `H : E → ℝ`. -/
def finDimPreAction (A : E → F) (H : E → ℝ) (x : E) (z : F) : ℝ :=
  ⟪z, A x⟫_ℝ + H x

theorem finDimPreAction_def (A : E → F) (H : E → ℝ) :
    finDimPreAction A H = fun x z ↦ ⟪z, A x⟫_ℝ + H x := by rfl

@[simp, grind =]
theorem finDimPreAction_apply (A : E → F) (H : E → ℝ) (x : E) (z : F) :
    finDimPreAction A H x z = ⟪z, A x⟫_ℝ + H x := by rfl

/-- Evaluating `finDimPreAction A H x z` at `z = 0` yields `H x`. -/
theorem finDimPreAction_zero_right (A : E → F) (H : E → ℝ) (x : E) :
    finDimPreAction A H x 0 = H x := by simp

/-- At any primal root `A x = 0`, the pre-action `finDimPreAction A H x z` reduces to `H x`. -/
theorem finDimPreAction_of_eq_zero {A : E → F} (H : E → ℝ) {x : E} (hx : A x = 0) (z : F) :
    finDimPreAction A H x z = H x := by
  simp [hx]

/-- Dual objective functional `S_H(z) = Ŝ_H(x_H(z), z) = ⟪z, A (x_H z)⟫_ℝ + H (x_H z)` obtained by
substituting a dual-to-primal mapping `xH : F → E` into `finDimPreAction`. -/
def finDimDualAction (A : E → F) (H : E → ℝ) (xH : F → E) (z : F) : ℝ :=
  finDimPreAction A H (xH z) z

theorem finDimDualAction_def (A : E → F) (H : E → ℝ) (xH : F → E) :
    finDimDualAction A H xH = fun z ↦ finDimPreAction A H (xH z) z := by rfl

@[simp, grind =]
theorem finDimDualAction_apply (A : E → F) (H : E → ℝ) (xH : F → E) (z : F) :
    finDimDualAction A H xH z = ⟪z, A (xH z)⟫_ℝ + H (xH z) := by rfl

end PreAction

section EuclideanPreAction

/-- Coordinate expansion `Ŝ_H(x, z) = (∑ α, z α * A x α) + H x` of `finDimPreAction` on finite-
dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin N)`. -/
theorem finDimPreAction_euclidean {n N : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) :
    finDimPreAction A H x z = (∑ α : Fin N, z α * A x α) + H x := by
  simp only [finDimPreAction_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm (A x α) (z α)

/-- Coordinate expansion `S_H(z) = (∑ α, z α * A (x_H z) α) + H (x_H z)` of `finDimDualAction` on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin N)`. -/
theorem finDimDualAction_euclidean {n N : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin N)) :
    finDimDualAction A H xH z = (∑ α : Fin N, z α * A (xH z) α) + H (xH z) :=
  finDimPreAction_euclidean A H (xH z) z

end EuclideanPreAction

section Stationarity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Primal stationarity condition `∀ dx, ⟪z, fderiv ℝ A x dx⟫_ℝ + fderiv ℝ H x dx = 0` at `(z, x)`,
expressing the vanishing of the primal variation of `finDimPreAction A H · z` at `x`. -/
def IsStationaryPrimal (A : E → F) (H : E → ℝ) (z : F) (x : E) : Prop :=
  ∀ dx : E, ⟪z, fderiv ℝ A x dx⟫_ℝ + fderiv ℝ H x dx = 0

theorem isStationaryPrimal_def (A : E → F) (H : E → ℝ) (z : F) (x : E) :
    IsStationaryPrimal A H z x = (∀ dx : E, ⟪z, fderiv ℝ A x dx⟫_ℝ + fderiv ℝ H x dx = 0) := by
  rfl

@[simp, grind =]
theorem isStationaryPrimal_iff {A : E → F} {H : E → ℝ} {z : F} {x : E} :
    IsStationaryPrimal A H z x ↔ ∀ dx : E, ⟪z, fderiv ℝ A x dx⟫_ℝ + fderiv ℝ H x dx = 0 := by
  rfl

/-- Characterization of `IsStationaryPrimal` in terms of explicit Fréchet derivatives `DA` and `DH`
of `A` and `H` at `x`. -/
theorem isStationaryPrimal_iff_of_hasFDerivAt {A : E → F} {H : E → ℝ} {DA : E →L[ℝ] F}
    {DH : E →L[ℝ] ℝ} {z : F} {x : E} (hA : HasFDerivAt A DA x) (hH : HasFDerivAt H DH x) :
    IsStationaryPrimal A H z x ↔ ∀ dx : E, ⟪z, DA dx⟫_ℝ + DH dx = 0 := by
  rw [isStationaryPrimal_iff, hA.fderiv, hH.fderiv]

/-- Fréchet derivative of the auxiliary pre-action `y ↦ finDimPreAction A H y z` with respect to
the primal variable `y` at `x` for fixed dual parameter `z`. -/
theorem hasFDerivAt_finDimPreAction_left {A : E → F} {H : E → ℝ} {DA : E →L[ℝ] F}
    {DH : E →L[ℝ] ℝ} {x : E} (z : F) (hA : HasFDerivAt A DA x) (hH : HasFDerivAt H DH x) :
    HasFDerivAt (fun y ↦ finDimPreAction A H y z) ((innerSL ℝ z).comp DA + DH) x :=
  ((innerSL ℝ z).hasFDerivAt.comp x hA).add hH

/-- When `A` and `H` are differentiable at `x`, `IsStationaryPrimal A H z x` is equivalent to the
vanishing of the primal Fréchet derivative `fderiv ℝ (fun y ↦ finDimPreAction A H y z) x = 0`. -/
theorem isStationaryPrimal_iff_fderiv_finDimPreAction {A : E → F} {H : E → ℝ} {z : F} {x : E}
    (hA : DifferentiableAt ℝ A x) (hH : DifferentiableAt ℝ H x) :
    IsStationaryPrimal A H z x ↔ fderiv ℝ (fun y ↦ finDimPreAction A H y z) x = 0 := by
  rw [(hasFDerivAt_finDimPreAction_left z hA.hasFDerivAt hH.hasFDerivAt).fderiv,
    ContinuousLinearMap.ext_iff]
  simp [isStationaryPrimal_iff]

end Stationarity

section EuclideanStationarity

/-- Coordinate equivalence on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin N)`: when `A`
is differentiable at `x`, `IsStationaryPrimal A H z x` holds if and only if for every primal index
`i : Fin n`, `(∑ α, z α * ∂_{x^i} A_α(x)) + ∂_{x^i} H(x) = 0`. -/
theorem isStationaryPrimal_iff_partialDeriv {n N : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin n)}
    (hA : DifferentiableAt ℝ A x) :
    IsStationaryPrimal A H z x ↔
      ∀ i : Fin n,
        (∑ α : Fin N, z α * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ A y α) x) +
          PaperLib.Analysis.PDE.partialDeriv i H x = 0 := by
  have hcoord : ∀ i : Fin n,
      ⟪z, fderiv ℝ A x (EuclideanSpace.single i 1)⟫_ℝ +
        fderiv ℝ H x (EuclideanSpace.single i 1) =
      (∑ α : Fin N, z α * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ A y α) x) +
        PaperLib.Analysis.PDE.partialDeriv i H x := by
    intro i
    rw [← PaperLib.Analysis.PDE.partialDeriv_apply, ← PaperLib.Analysis.PDE.partialDeriv_apply]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← PaperLib.Analysis.PDE.partialDeriv_proj i α hA, mul_comm]
  constructor
  · intro h i
    rw [← hcoord i]
    exact h (EuclideanSpace.single i 1)
  · intro h dx
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (innerSL ℝ z).comp (fderiv ℝ A x) + fderiv ℝ H x
    change L dx = 0
    have hdx : dx = ∑ i : Fin n, dx i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdx, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hi : L (EuclideanSpace.single i 1) = 0 := by
      change ⟪z, fderiv ℝ A x (EuclideanSpace.single i 1)⟫_ℝ +
        fderiv ℝ H x (EuclideanSpace.single i 1) = 0
      rw [hcoord i]
      exact h i
    rw [hi, mul_zero]

end EuclideanStationarity

/-! ### Envelope Identity and Critical-Point Recovery Theorems -/

section EnvelopeFDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Envelope / first-derivative identity** (`HasFDerivAt` form): if `A`, `H`, and `xH` have
Fréchet derivatives `DA`, `DH`, and `DxH` at `xH z`, `xH z`, and `z`, and `(DA, DH)` satisfies
primal stationarity `∀ dx, ⟪z, DA dx⟫_ℝ + DH dx = 0`, then `finDimDualAction A H xH` has Fréchet
derivative `innerSL ℝ (A (xH z))` at `z`. -/
theorem hasFDerivAt_finDimDualAction {A : E → F} {H : E → ℝ} {xH : F → E}
    {DA : E →L[ℝ] F} {DH : E →L[ℝ] ℝ} {DxH : F →L[ℝ] E} {z : F}
    (hA : HasFDerivAt A DA (xH z)) (hH : HasFDerivAt H DH (xH z))
    (hxH : HasFDerivAt xH DxH z) (hstat : ∀ dx : E, ⟪z, DA dx⟫_ℝ + DH dx = 0) :
    HasFDerivAt (finDimDualAction A H xH) (innerSL ℝ (A (xH z))) z := by
  have hAx : HasFDerivAt (fun w ↦ A (xH w)) (DA.comp DxH) z := hA.comp z hxH
  have hHx : HasFDerivAt (fun w ↦ H (xH w)) (DH.comp DxH) z := hH.comp z hxH
  have hinner : HasFDerivAt (fun w ↦ ⟪w, A (xH w)⟫_ℝ)
      ((fderivInnerCLM ℝ (z, A (xH z))).comp
        ((ContinuousLinearMap.id ℝ F).prod (DA.comp DxH))) z :=
    (hasFDerivAt_id z).inner ℝ hAx
  refine (hinner.add hHx).congr_fderiv ?_
  ext dz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, fderivInnerCLM_apply, innerSL_apply_apply]
  have hcancel := hstat (DxH dz)
  rw [real_inner_comm dz (A (xH z))]
  linarith

/-- Critical-point recovery on any real inner product space: if `fderiv ℝ (finDimDualAction A H xH)
z₀ = 0` and `(A, H, xH)` satisfies primal stationarity and differentiability at `z₀`, then
`A (xH z₀) = 0`. -/
theorem eq_zero_of_fderiv_finDimDualAction_eq_zero {A : E → F} {H : E → ℝ} {xH : F → E} {z₀ : F}
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hstat : IsStationaryPrimal A H z₀ (xH z₀))
    (hcrit : fderiv ℝ (finDimDualAction A H xH) z₀ = 0) :
    A (xH z₀) = 0 := by
  have hfd := (hasFDerivAt_finDimDualAction hA.hasFDerivAt hH.hasFDerivAt
    hxH.hasFDerivAt hstat).fderiv
  rw [hcrit] at hfd
  have h0 : innerSL ℝ (A (xH z₀)) = innerSL ℝ (0 : F) := by
    rw [map_zero]
    exact hfd.symm
  exact innerSL_inj.mp h0

end EnvelopeFDeriv

section EnvelopeGradient

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `HasGradientAt` form of the envelope identity on a real Hilbert space `F`: under primal
stationarity at `xH z`, `finDimDualAction A H xH` has gradient `A (xH z)` at `z`. -/
theorem hasGradientAt_finDimDualAction {A : E → F} {H : E → ℝ} {xH : F → E}
    {DA : E →L[ℝ] F} {DH : E →L[ℝ] ℝ} {DxH : F →L[ℝ] E} {z : F}
    (hA : HasFDerivAt A DA (xH z)) (hH : HasFDerivAt H DH (xH z))
    (hxH : HasFDerivAt xH DxH z) (hstat : ∀ dx : E, ⟪z, DA dx⟫_ℝ + DH dx = 0) :
    HasGradientAt (finDimDualAction A H xH) (A (xH z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_finDimDualAction hA hH hxH hstat

/-- **Dual gradient identity**: on a real Hilbert space `F`, if `A`, `H`, and `xH` are
differentiable at `xH z`, `xH z`, and `z`, and `IsStationaryPrimal A H z (xH z)` holds, then
`gradient (finDimDualAction A H xH) z = A (xH z)`. -/
theorem gradient_finDimDualAction {A : E → F} {H : E → ℝ} {xH : F → E} {z : F}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hstat : IsStationaryPrimal A H z (xH z)) :
    gradient (finDimDualAction A H xH) z = A (xH z) :=
  (hasGradientAt_finDimDualAction hA.hasFDerivAt hH.hasFDerivAt hxH.hasFDerivAt hstat).gradient

/-- **Critical-point solution theorem**: if `z₀` is a critical point of `finDimDualAction A H xH`
(`gradient (finDimDualAction A H xH) z₀ = 0`) and `(A, H, xH)` satisfies differentiability and
`IsStationaryPrimal A H z₀ (xH z₀)`, then `xH z₀` solves `A (xH z₀) = 0`. -/
theorem eq_zero_of_gradient_finDimDualAction_eq_zero {A : E → F} {H : E → ℝ} {xH : F → E} {z₀ : F}
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hstat : IsStationaryPrimal A H z₀ (xH z₀))
    (hcrit : gradient (finDimDualAction A H xH) z₀ = 0) :
    A (xH z₀) = 0 := by
  rwa [gradient_finDimDualAction hA hH hxH hstat] at hcrit

/-- **Potential-independent recovery of a unique primal root**: if `y` is the unique solution of
`A x = 0`, then for every admissible pair `(H, xH)` and every critical point `z₀` of
`finDimDualAction A H xH` satisfying primal stationarity at `z₀`, `xH z₀ = y`. -/
theorem eq_unique_of_gradient_finDimDualAction_eq_zero {A : E → F} {y : E}
    (hy : ∀ x : E, A x = 0 ↔ x = y) (H : E → ℝ) (xH : F → E) {z₀ : F}
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hstat : IsStationaryPrimal A H z₀ (xH z₀))
    (hcrit : gradient (finDimDualAction A H xH) z₀ = 0) :
    xH z₀ = y :=
  (hy (xH z₀)).mp (eq_zero_of_gradient_finDimDualAction_eq_zero hA hH hxH hstat hcrit)

/-- **Selection-criterion theorem**: when `finDimDualAction A H xH` admits a unique critical point
`z₀`, the dual variational principle selects a unique critical point `z₀` whose primal image
`xH z₀` solves `A (xH z₀) = 0`. -/
theorem existsUnique_of_existsUnique_gradient_finDimDualAction_eq_zero {A : E → F} {H : E → ℝ}
    {xH : F → E} (huniq : ∃! z₀ : F, gradient (finDimDualAction A H xH) z₀ = 0)
    (hA : ∀ z : F, DifferentiableAt ℝ A (xH z))
    (hH : ∀ z : F, DifferentiableAt ℝ H (xH z))
    (hxH : ∀ z : F, DifferentiableAt ℝ xH z)
    (hstat : ∀ z : F, IsStationaryPrimal A H z (xH z)) :
    ∃! z₀ : F, gradient (finDimDualAction A H xH) z₀ = 0 ∧ A (xH z₀) = 0 := by
  obtain ⟨z₀, hz₀, honly⟩ := huniq
  refine ⟨z₀, ⟨hz₀, eq_zero_of_gradient_finDimDualAction_eq_zero (hA z₀) (hH z₀) (hxH z₀)
    (hstat z₀) hz₀⟩, ?_⟩
  rintro z ⟨hz, -⟩
  exact honly z hz

end EnvelopeGradient

section EuclideanEnvelope

/-- Euclidean `spatialGrad` form of the dual gradient identity on `EuclideanSpace ℝ (Fin N)`. -/
theorem spatialGrad_finDimDualAction {n N : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin N)}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hstat : IsStationaryPrimal A H z (xH z)) :
    PaperLib.Analysis.PDE.spatialGrad (finDimDualAction A H xH) z = A (xH z) := by
  rw [PaperLib.Analysis.PDE.spatialGrad_eq_gradient, gradient_finDimDualAction hA hH hxH hstat]

/-- Coordinate envelope formula `∂_{z^β} S_H(z) = A_β(x_H(z))` on `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin N)`. -/
theorem partialDeriv_finDimDualAction {n N : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin N)} (β : Fin N)
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hstat : IsStationaryPrimal A H z (xH z)) :
    PaperLib.Analysis.PDE.partialDeriv β (finDimDualAction A H xH) z = A (xH z) β := by
  rw [← PaperLib.Analysis.PDE.spatialGrad_apply, spatialGrad_finDimDualAction hA hH hxH hstat]

/-- Coordinate critical-point recovery: if `∂_{z^β} S_H(z₀) = 0` for all `β : Fin N`, then
`A (xH z₀) = 0`. -/
theorem eq_zero_of_partialDeriv_finDimDualAction_eq_zero {n N : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin N)}
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hstat : IsStationaryPrimal A H z₀ (xH z₀))
    (hcrit : ∀ β : Fin N,
      PaperLib.Analysis.PDE.partialDeriv β (finDimDualAction A H xH) z₀ = 0) :
    A (xH z₀) = 0 := by
  ext β
  rw [← partialDeriv_finDimDualAction β hA hH hxH hstat, hcrit β, PiLp.zero_apply]

end EuclideanEnvelope

/-! ### Linear Systems: Least Squares vs. Quadratic Dual Principle -/

section LinearAlgebra

variable {n N : ℕ}

/-- The column space of `Abar * Abarᵀ` coincides with the column space of `Abar`:
`LinearMap.range (Abar * Abarᵀ).mulVecLin = LinearMap.range Abar.mulVecLin`. -/
theorem range_mul_transpose_eq_range (Abar : Matrix (Fin N) (Fin n) ℝ) :
    LinearMap.range (Abar * Abarᵀ).mulVecLin = LinearMap.range Abar.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨Abarᵀ *ᵥ z, by
      simpa only [Matrix.mulVecLin_apply] using Matrix.mulVec_mulVec z Abar Abarᵀ⟩
  · simpa [Matrix.rank] using Matrix.rank_self_mul_transpose Abar

/-- The least-squares normal equations `(Abarᵀ * Abar) z = Abarᵀ b` always admit a solution `z` for
every matrix `Abar : Matrix (Fin N) (Fin n) ℝ` and right-hand side `b : Fin N → ℝ`, even when
`Abar x = b` is inconsistent. -/
theorem exists_leastSquares_solution (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    ∃ z : Fin n → ℝ, (Abarᵀ * Abar).mulVec z = Abarᵀ.mulVec b := by
  have hrange : LinearMap.range (Abarᵀ * Abar).mulVecLin = LinearMap.range Abarᵀ.mulVecLin := by
    simpa only [Matrix.transpose_transpose] using range_mul_transpose_eq_range Abarᵀ
  have hb : Abarᵀ.mulVec b ∈ LinearMap.range Abarᵀ.mulVecLin := ⟨b, rfl⟩
  rw [← hrange] at hb
  rcases hb with ⟨z, hz⟩
  exact ⟨z, hz⟩

/-- Any solution `z` of the dual linear system `(Abar * Abarᵀ) z = b` produces a primal solution
`x = Abarᵀ z` of `Abar x = b`. -/
theorem mulVec_transpose_eq_of_mul_transpose_eq {Abar : Matrix (Fin N) (Fin n) ℝ}
    {b : Fin N → ℝ} {z : Fin N → ℝ} (hz : (Abar * Abarᵀ).mulVec z = b) :
    Abar.mulVec (Abarᵀ.mulVec z) = b := by
  rwa [Matrix.mulVec_mulVec]

/-- The dual linear system `(Abar * Abarᵀ) z = b` is solvable if and only if the primal linear
system `Abar x = b` is solvable. -/
theorem exists_dualLinear_iff_exists_linear (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    (∃ z : Fin N → ℝ, (Abar * Abarᵀ).mulVec z = b) ↔ ∃ x : Fin n → ℝ, Abar.mulVec x = b := by
  simpa only [LinearMap.mem_range, Matrix.mulVecLin_apply] using
    SetLike.ext_iff.mp (range_mul_transpose_eq_range Abar) b

end LinearAlgebra

section QuadraticDualLinear

variable {n N : ℕ}

/-- Affine-linear primal residual `A(x) = Abar x - b` realized on Euclidean spaces
`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)`. -/
def linearPrimalMap (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (Abar *ᵥ x - b)

theorem linearPrimalMap_def (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    linearPrimalMap Abar b =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm (Abar *ᵥ x - b) := by
  rfl

@[simp, grind =]
theorem linearPrimalMap_apply (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : Fin N) :
    linearPrimalMap Abar b x α = (Abar *ᵥ x) α - b α := by rfl

@[simp]
theorem linearPrimalMap_eq_zero_iff (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearPrimalMap Abar b x = 0 ↔ Abar *ᵥ x = b := by
  rw [linearPrimalMap, ContinuousLinearEquiv.map_eq_zero_iff, sub_eq_zero]

private lemma hasFDerivAt_linearPrimalMap (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (linearPrimalMap Abar b)
      ((Matrix.toEuclideanLin Abar).toContinuousLinearMap) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin Abar).toContinuousLinearMap
  have h : linearPrimalMap Abar b = fun y ↦ L y - (EuclideanSpace.equiv (Fin N) ℝ).symm b := by
    ext y α
    simp [L, linearPrimalMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h]
  exact L.hasFDerivAt.sub_const _

private lemma inner_toEuclideanLin_eq_inner_transpose (Abar : Matrix (Fin N) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) (dx : EuclideanSpace ℝ (Fin n)) :
    ⟪z, Matrix.toEuclideanLin Abar dx⟫_ℝ =
      ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ z), dx⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply]
  rw [dotProduct_comm (Abar *ᵥ dx.ofLp) z.ofLp, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]

/-- For `A(x) = Abar x - b` and positive quadratic potential `H(x) = (1/2) ‖x‖²`, the primal
stationarity equation `IsStationaryPrimal A H z x` holds if and only if
`x = -(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ z)` (`x_H(z) = -Abarᵀ z`). -/
theorem isStationaryPrimal_linear_pos_quadratic_iff (Abar : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPrimal (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z x ↔
      x = -(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ z) := by
  have hH : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) x) x := by
    simpa using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x).hasFDerivAt
  rw [isStationaryPrimal_iff_of_hasFDerivAt (hasFDerivAt_linearPrimalMap Abar b x) hH]
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro dx
    have hdx := h dx
    simp only [LinearMap.coe_toContinuousLinearMap', toDual_apply_apply] at hdx
    rw [inner_toEuclideanLin_eq_inner_transpose] at hdx
    rw [inner_neg_left]
    linarith
  · rintro rfl dx
    simp only [LinearMap.coe_toContinuousLinearMap', toDual_apply_apply,
      inner_toEuclideanLin_eq_inner_transpose, inner_neg_left]
    ring

/-- Gradient of `finDimDualAction` for `A(x) = Abar x - b`, positive quadratic potential
`H(x) = (1/2) ‖x‖²`, and its unique primal stationary map `x_H(z) = -Abarᵀ z`. -/
theorem gradient_finDimDualAction_linear_pos_quadratic (Abar : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    gradient (finDimDualAction (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        -(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w))) z =
      (EuclideanSpace.equiv (Fin N) ℝ).symm (-((Abar * Abarᵀ) *ᵥ z) - b) := by
  let xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ -(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w)
  have hxH : DifferentiableAt ℝ xH z := by
    have hlin : xH = fun w ↦ -((Matrix.toEuclideanLin Abarᵀ).toContinuousLinearMap w) := by
      ext w i
      simp [xH, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin]
    exact ((Matrix.toEuclideanLin Abarᵀ).toContinuousLinearMap.differentiableAt).neg
  have hH : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (xH z) := by
    simpa using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 (xH z)).differentiableAt
  have hstat : IsStationaryPrimal (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z (xH z) :=
    (isStationaryPrimal_linear_pos_quadratic_iff Abar b z (xH z)).mpr rfl
  rw [gradient_finDimDualAction
    (hasFDerivAt_linearPrimalMap Abar b (xH z)).differentiableAt hH hxH hstat]
  ext α
  simp [xH, linearPrimalMap, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- Critical-point equation for `A(x) = Abar x - b` with positive quadratic potential
`H(x) = (1/2) ‖x‖²`: `∇ S_H(z) = 0 ↔ (Abar * Abarᵀ) *ᵥ z = -b`. -/
theorem gradient_finDimDualAction_linear_pos_quadratic_eq_zero_iff
    (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    gradient (finDimDualAction (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        -(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w))) z = 0 ↔
      (Abar * Abarᵀ) *ᵥ z = -b := by
  rw [gradient_finDimDualAction_linear_pos_quadratic, ContinuousLinearEquiv.map_eq_zero_iff,
    sub_eq_zero, neg_eq_iff_eq_neg]

/-- Every critical point `z` of the positive-quadratic dual action satisfies
`Abar *ᵥ (-Abarᵀ *ᵥ z) = b`. -/
theorem mulVec_eq_of_gradient_finDimDualAction_linear_pos_quadratic_eq_zero
    {Abar : Matrix (Fin N) (Fin n) ℝ} {b : Fin N → ℝ} {z : EuclideanSpace ℝ (Fin N)}
    (hz : gradient (finDimDualAction (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        -(EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w))) z = 0) :
    Abar *ᵥ (-(Abarᵀ *ᵥ z)) = b := by
  have hcrit := (gradient_finDimDualAction_linear_pos_quadratic_eq_zero_iff Abar b z).mp hz
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hcrit, neg_neg]

/-- For `A(x) = Abar x - b` and negative quadratic potential `H(x) = -(1/2) ‖x‖²`, the primal
stationarity equation `IsStationaryPrimal A H z x` holds if and only if
`x = (EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ z)` (`x_H(z) = Abarᵀ z`). -/
theorem isStationaryPrimal_linear_neg_quadratic_iff (Abar : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPrimal (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) z x ↔
      x = (EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ z) := by
  have hH : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) (-x)) x := by
    simpa [neg_div] using (TauCeti.hasGradientAt_mul_norm_sq_add (-1 : ℝ) 0 x).hasFDerivAt
  rw [isStationaryPrimal_iff_of_hasFDerivAt (hasFDerivAt_linearPrimalMap Abar b x) hH]
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro dx
    have hdx := h dx
    simp only [LinearMap.coe_toContinuousLinearMap', toDual_apply_apply, inner_neg_left] at hdx
    rw [inner_toEuclideanLin_eq_inner_transpose] at hdx
    linarith
  · rintro rfl dx
    simp only [LinearMap.coe_toContinuousLinearMap', toDual_apply_apply,
      inner_toEuclideanLin_eq_inner_transpose, inner_neg_left]
    ring

/-- Gradient of `finDimDualAction` for `A(x) = Abar x - b`, negative quadratic potential
`H(x) = -(1/2) ‖x‖²`, and its unique primal stationary map `x_H(z) = Abarᵀ z`. -/
theorem gradient_finDimDualAction_linear_neg_quadratic (Abar : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    gradient (finDimDualAction (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w))) z =
      (EuclideanSpace.equiv (Fin N) ℝ).symm ((Abar * Abarᵀ) *ᵥ z - b) := by
  let xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w)
  have hxH : DifferentiableAt ℝ xH z := by
    have hlin : xH = (Matrix.toEuclideanLin Abarᵀ).toContinuousLinearMap := by
      ext w i
      simp [xH, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hlin]
    exact (Matrix.toEuclideanLin Abarᵀ).toContinuousLinearMap.differentiableAt
  have hH : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (xH z) := by
    simpa [neg_div] using
      (TauCeti.hasGradientAt_mul_norm_sq_add (-1 : ℝ) 0 (xH z)).differentiableAt
  have hstat : IsStationaryPrimal (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) z (xH z) :=
    (isStationaryPrimal_linear_neg_quadratic_iff Abar b z (xH z)).mpr rfl
  rw [gradient_finDimDualAction
    (hasFDerivAt_linearPrimalMap Abar b (xH z)).differentiableAt hH hxH hstat]
  ext α
  simp [xH, linearPrimalMap, Matrix.mulVec_mulVec]

/-- Critical-point equation for `A(x) = Abar x - b` with negative quadratic potential
`H(x) = -(1/2) ‖x‖²`: `∇ S_H(z) = 0 ↔ (Abar * Abarᵀ) *ᵥ z = b`. -/
theorem gradient_finDimDualAction_linear_neg_quadratic_eq_zero_iff
    (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    gradient (finDimDualAction (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w))) z = 0 ↔
      (Abar * Abarᵀ) *ᵥ z = b := by
  rw [gradient_finDimDualAction_linear_neg_quadratic, ContinuousLinearEquiv.map_eq_zero_iff,
    sub_eq_zero]

/-- Every critical point `z` of the negative-quadratic dual action satisfies
`Abar *ᵥ (Abarᵀ *ᵥ z) = b`. -/
theorem mulVec_eq_of_gradient_finDimDualAction_linear_neg_quadratic_eq_zero
    {Abar : Matrix (Fin N) (Fin n) ℝ} {b : Fin N → ℝ} {z : EuclideanSpace ℝ (Fin N)}
    (hz : gradient (finDimDualAction (linearPrimalMap Abar b)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Abarᵀ *ᵥ w))) z = 0) :
    Abar *ᵥ (Abarᵀ *ᵥ z) = b :=
  mulVec_transpose_eq_of_mul_transpose_eq
    ((gradient_finDimDualAction_linear_neg_quadratic_eq_zero_iff Abar b z).mp hz)

/-- Counterexample for `n = N = 1`, `Abar = 1`, `b = ![1]`, and positive quadratic potential
`H(x) = (1/2) ‖x‖²`: the unique primal stationary map is `x_H(z) = -Abarᵀ *ᵥ z`, and solving
`(Abar * Abarᵀ) *ᵥ z = b` gives `Abar *ᵥ x_H(z) - b ≠ 0` (and nonzero dual gradient). -/
theorem counterexample_finDimDual_quadratic_pos_sign :
    let Abar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let xH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ -(EuclideanSpace.equiv (Fin 1) ℝ).symm (Abarᵀ *ᵥ z)
    (∀ z x, IsStationaryPrimal (linearPrimalMap Abar b) H z x ↔ x = xH z) ∧
      ∃ z : EuclideanSpace ℝ (Fin 1),
        (Abar * Abarᵀ) *ᵥ z = b ∧
          Abar *ᵥ (xH z) - b ≠ 0 ∧
          gradient (finDimDualAction (linearPrimalMap Abar b) H xH) z ≠ 0 := by
  refine ⟨fun z x ↦ isStationaryPrimal_linear_pos_quadratic_iff 1 ![1] z x, ?_⟩
  refine ⟨WithLp.toLp 2 ![1], ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    simp
  · intro h
    have h0 := congr_fun h 0
    simp at h0
    norm_num at h0
  · rw [ne_eq, gradient_finDimDualAction_linear_pos_quadratic_eq_zero_iff]
    intro h
    have h0 := congr_fun h 0
    simp at h0
    norm_num at h0

end QuadraticDualLinear

/-! ### Non-Vacuity Witnesses: Underdetermined Linear and Coupled Nonlinear Systems -/

section Witnesses

/-- Underdetermined `1 × 2` matrix `Abar = [1, 2]` with `n = 2 > N = 1`. -/
def underdeterminedMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![1, 2]

theorem underdeterminedMatrix_def :
    underdeterminedMatrix = Matrix.of fun _ : Fin 1 ↦ (![1, 2] : Fin 2 → ℝ) := by rfl

@[simp, grind =]
theorem underdeterminedMatrix_apply (i : Fin 1) (j : Fin 2) :
    underdeterminedMatrix i j = (![1, 2] : Fin 2 → ℝ) j := by rfl

/-- Concrete underdetermined linear witness (`n = 2, N = 1`, `Abar = [1, 2]`, `b = ![3]`):
the primal system `Abar x = b` admits distinct solutions `(3, 0) ≠ (1, 1)`, while the
negative-quadratic dual action satisfies `IsStationaryPrimal` for all `z`, admits the unique
critical point `z₀ = (3 / 5)`, and selects the minimum-norm primal root `(3 / 5, 6 / 5)`. -/
theorem underdetermined_linear_dual_witness :
    let b : Fin 1 → ℝ := ![3]
    let A := linearPrimalMap underdeterminedMatrix b
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    let xH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (underdeterminedMatrixᵀ *ᵥ z)
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 5]
    A x₁ = 0 ∧ A x₂ = 0 ∧ x₁ ≠ x₂ ∧
      (∀ z, IsStationaryPrimal A H z (xH z)) ∧
      (∃! z : EuclideanSpace ℝ (Fin 1), gradient (finDimDualAction A H xH) z = 0) ∧
      gradient (finDimDualAction A H xH) z₀ = 0 ∧
      xH z₀ = WithLp.toLp 2 ![3 / 5, 6 / 5] ∧
      A (xH z₀) = 0 := by
  dsimp only
  have hmul : ∀ z : EuclideanSpace ℝ (Fin 1),
      (underdeterminedMatrix * underdeterminedMatrixᵀ) *ᵥ z = fun _ ↦ 5 * z 0 := by
    intro z
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      underdeterminedMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hcrit : gradient (finDimDualAction (linearPrimalMap underdeterminedMatrix ![3])
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (underdeterminedMatrixᵀ *ᵥ z)))
      (WithLp.toLp 2 ![3 / 5]) = 0 := by
    rw [gradient_finDimDualAction_linear_neg_quadratic_eq_zero_iff, hmul]
    ext i
    fin_cases i
    simp
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, hcrit, ?_, ?_⟩
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  · intro z
    exact (isStationaryPrimal_linear_neg_quadratic_iff underdeterminedMatrix ![3] z _).mpr rfl
  · refine ⟨WithLp.toLp 2 ![3 / 5], hcrit, ?_⟩
    intro z hz
    rw [gradient_finDimDualAction_linear_neg_quadratic_eq_zero_iff, hmul] at hz
    have hz0 := congr_fun hz 0
    simp at hz0
    ext i
    fin_cases i
    simp
    linarith
  · ext j
    fin_cases j
    · simp [Matrix.mulVec, dotProduct, EuclideanSpace.equiv]
    · simp [Matrix.mulVec, dotProduct, EuclideanSpace.equiv]
      norm_num
  · rw [linearPrimalMap_eq_zero_iff]
    exact mulVec_eq_of_gradient_finDimDualAction_linear_neg_quadratic_eq_zero hcrit

/-- Coupled nonlinear algebraic system `A : ℝ² → ℝ²` given by
`A(x₀, x₁) = (x₀ + x₁ - 3, (x₀ + x₁)² + (x₀ - x₁) - 8)`, whose unique real solution is `(1, 2)`. -/
def nonlinearSystem (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 1 - 3, (x 0 + x 1) ^ 2 + (x 0 - x 1) - 8]

theorem nonlinearSystem_def :
    nonlinearSystem = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 + x 1 - 3, (x 0 + x 1) ^ 2 + (x 0 - x 1) - 8] := by
  rfl

@[simp, grind =]
theorem nonlinearSystem_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearSystem x 0 = x 0 + x 1 - 3 := by rfl

@[simp, grind =]
theorem nonlinearSystem_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearSystem x 1 = (x 0 + x 1) ^ 2 + (x 0 - x 1) - 8 := by rfl

/-- Smooth polynomial auxiliary potential
`H(x₀, x₁) = -(1/2)(x₀ + x₁)² + (1/4)((x₁ - x₀) - (x₀ + x₁)²)²` on `EuclideanSpace ℝ (Fin 2)`
satisfying `H(0) = 0` and `∇H(0) = 0` while rendering primal stationarity globally solvable by a
polynomial map on all of `ℝ²`. -/
def nonlinearPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 4 : ℝ) * ((x 1 - x 0) - (x 0 + x 1) ^ 2) ^ 2

theorem nonlinearPotential_def :
    nonlinearPotential = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 2 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 4 : ℝ) * ((x 1 - x 0) - (x 0 + x 1) ^ 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem nonlinearPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearPotential x =
      -(1 / 2 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 4 : ℝ) * ((x 1 - x 0) - (x 0 + x 1) ^ 2) ^ 2 := by
  rfl

/-- Explicit polynomial dual-to-primal mapping
`x_H(z₀, z₁) = ((z₀ - z₀² - 2 z₁) / 2, (z₀ + z₀² + 2 z₁) / 2)` solving primal stationarity for
`(nonlinearSystem, nonlinearPotential)` at every `z ∈ ℝ²`. -/
def nonlinearPrimalMap (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z 0 - z 0 ^ 2 - 2 * z 1) / 2, (z 0 + z 0 ^ 2 + 2 * z 1) / 2]

theorem nonlinearPrimalMap_def :
    nonlinearPrimalMap = fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![(z 0 - z 0 ^ 2 - 2 * z 1) / 2, (z 0 + z 0 ^ 2 + 2 * z 1) / 2] := by
  rfl

@[simp, grind =]
theorem nonlinearPrimalMap_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    nonlinearPrimalMap z 0 = (z 0 - z 0 ^ 2 - 2 * z 1) / 2 := by rfl

@[simp, grind =]
theorem nonlinearPrimalMap_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    nonlinearPrimalMap z 1 = (z 0 + z 0 ^ 2 + 2 * z 1) / 2 := by rfl

private lemma partialDeriv_coord_fin2 (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x =
      if j = i then 1 else 0 := by
  have h := PaperLib.Analysis.PDE.partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) i x
  simpa [PiLp.single_apply, eq_comm] using h

private lemma differentiable_nonlinearSystem : Differentiable ℝ nonlinearSystem := by
  rw [differentiable_euclidean]
  intro α
  have h0 : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
  have h1 : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  fin_cases α
  · exact (h0.add h1).sub_const 3
  · exact (((h0.add h1).pow 2).add (h0.sub h1)).sub_const 8

private lemma differentiable_nonlinearPotential : Differentiable ℝ nonlinearPotential := by
  have h0 : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
  have h1 : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  exact (((h0.add h1).pow 2).const_mul (-(1 / 2 : ℝ))).add
    ((((h1.sub h0).sub ((h0.add h1).pow 2)).pow 2).const_mul (1 / 4 : ℝ))

private lemma differentiable_nonlinearPrimalMap : Differentiable ℝ nonlinearPrimalMap := by
  rw [differentiable_euclidean]
  intro j
  have h0 : Differentiable ℝ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
  have h1 : Differentiable ℝ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  fin_cases j
  · change Differentiable ℝ fun z ↦ nonlinearPrimalMap z 0
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ nonlinearPrimalMap z 0) =
        fun z ↦ (1 / 2 : ℝ) * (z 0 - z 0 ^ 2 - 2 * z 1) := by
      ext z; simp [nonlinearPrimalMap]; ring
    rw [hfn]
    exact (((h0.sub (h0.pow 2)).sub (h1.const_mul 2)).const_mul (1 / 2 : ℝ))
  · change Differentiable ℝ fun z ↦ nonlinearPrimalMap z 1
    have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ nonlinearPrimalMap z 1) =
        fun z ↦ (1 / 2 : ℝ) * (z 0 + z 0 ^ 2 + 2 * z 1) := by
      ext z; simp [nonlinearPrimalMap]; ring
    rw [hfn]
    exact (((h0.add (h0.pow 2)).add (h1.const_mul 2)).const_mul (1 / 2 : ℝ))

private lemma isStationaryPrimal_nonlinearSystem (z : EuclideanSpace ℝ (Fin 2)) :
    IsStationaryPrimal nonlinearSystem nonlinearPotential z (nonlinearPrimalMap z) := by
  let x := nonlinearPrimalMap z
  rw [isStationaryPrimal_iff_partialDeriv (differentiable_nonlinearSystem x)]
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hsum : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1) x :=
    h0.fun_add h1
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) x :=
    h0.fun_sub h1
  have hr : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - y 0) x :=
    h1.fun_sub h0
  have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 + y 1) ^ 2) x :=
    hsum.pow 2
  have hw : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - y 0) - (y 0 + y 1) ^ 2) x :=
    hr.fun_sub hsq
  have hwsq : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y 1 - y 0) - (y 0 + y 1) ^ 2) ^ 2) x :=
    hw.pow 2
  intro i
  rw [Fin.sum_univ_two]
  have hpSum : PaperLib.Analysis.PDE.partialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1) x = 1 := by
    rw [PaperLib.Analysis.PDE.partialDeriv_add i h0 h1,
      partialDeriv_coord_fin2, partialDeriv_coord_fin2]
    fin_cases i <;> norm_num
  have hpA0 : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ nonlinearSystem y 0) x = 1 := by
    change PaperLib.Analysis.PDE.partialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 + y 1) - 3) x = 1
    rw [PaperLib.Analysis.PDE.partialDeriv_sub i hsum (differentiableAt_const 3), hpSum,
      PaperLib.Analysis.PDE.partialDeriv_const, sub_zero]
  have hpSq : PaperLib.Analysis.PDE.partialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 + y 1) ^ 2) x = 2 * (x 0 + x 1) := by
    have hmul : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 + y 1) ^ 2) =
        fun y ↦ (y 0 + y 1) * (y 0 + y 1) := by ext y; ring
    rw [hmul, PaperLib.Analysis.PDE.partialDeriv_fun_mul i hsum hsum, hpSum]
    ring
  have hpA1 : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ nonlinearSystem y 1) x =
      2 * (x 0 + x 1) + if i = 0 then 1 else -1 := by
    change PaperLib.Analysis.PDE.partialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y 0 + y 1) ^ 2 + (y 0 - y 1)) - 8) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_sub i (hsq.fun_add hdiff) (differentiableAt_const 8),
      PaperLib.Analysis.PDE.partialDeriv_add i hsq hdiff,
      PaperLib.Analysis.PDE.partialDeriv_sub i h0 h1,
      partialDeriv_coord_fin2, partialDeriv_coord_fin2,
      PaperLib.Analysis.PDE.partialDeriv_const, hpSq]
    fin_cases i <;> norm_num
  have hpW : PaperLib.Analysis.PDE.partialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - y 0) - (y 0 + y 1) ^ 2) x =
      (if i = 0 then -1 else 1) - 2 * (x 0 + x 1) := by
    rw [PaperLib.Analysis.PDE.partialDeriv_sub i hr hsq,
      PaperLib.Analysis.PDE.partialDeriv_sub i h1 h0,
      partialDeriv_coord_fin2, partialDeriv_coord_fin2, hpSq]
    fin_cases i <;> norm_num
  have hpH : PaperLib.Analysis.PDE.partialDeriv i nonlinearPotential x =
      -(x 0 + x 1) + (1 / 2 : ℝ) * ((x 1 - x 0) - (x 0 + x 1) ^ 2) *
        ((if i = 0 then -1 else 1) - 2 * (x 0 + x 1)) := by
    have hwmul : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y 1 - y 0) - (y 0 + y 1) ^ 2) ^ 2) =
        fun y ↦ ((y 1 - y 0) - (y 0 + y 1) ^ 2) * ((y 1 - y 0) - (y 0 + y 1) ^ 2) := by
      ext y; ring
    have hs1 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * (y 0 + y 1) ^ 2) x :=
      (differentiableAt_const (-(1 / 2 : ℝ))).fun_mul hsq
    have hs2 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 4 : ℝ) * ((y 1 - y 0) - (y 0 + y 1) ^ 2) ^ 2) x :=
      (differentiableAt_const (1 / 4 : ℝ)).fun_mul hwsq
    rw [nonlinearPotential_def, PaperLib.Analysis.PDE.partialDeriv_add i hs1 hs2,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul i (differentiableAt_const _) hsq,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul i (differentiableAt_const _) hwsq,
      PaperLib.Analysis.PDE.partialDeriv_const,
      PaperLib.Analysis.PDE.partialDeriv_const, hpSq, hwmul,
      PaperLib.Analysis.PDE.partialDeriv_fun_mul i hw hw, hpW]
    ring
  rw [hpA0, hpA1, hpH]
  have hx0 : x 0 = (z 0 - z 0 ^ 2 - 2 * z 1) / 2 := rfl
  have hx1 : x 1 = (z 0 + z 0 ^ 2 + 2 * z 1) / 2 := rfl
  fin_cases i
  · change z 0 * 1 + z 1 * (2 * (x 0 + x 1) + if (0 : Fin 2) = 0 then 1 else -1) +
      (-(x 0 + x 1) + (1 / 2 : ℝ) * ((x 1 - x 0) - (x 0 + x 1) ^ 2) *
        ((if (0 : Fin 2) = 0 then -1 else 1) - 2 * (x 0 + x 1))) = 0
    simp only [↓reduceIte]
    rw [hx0, hx1]
    ring
  · change z 0 * 1 + z 1 * (2 * (x 0 + x 1) + if (1 : Fin 2) = 0 then 1 else -1) +
      (-(x 0 + x 1) + (1 / 2 : ℝ) * ((x 1 - x 0) - (x 0 + x 1) ^ 2) *
        ((if (1 : Fin 2) = 0 then -1 else 1) - 2 * (x 0 + x 1))) = 0
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [hx0, hx1]
    ring

/-- Concrete coupled nonlinear `2 × 2` witness on `EuclideanSpace ℝ (Fin 2)`:
1. `nonlinearSystem x = 0 ↔ x = (1, 2)` (unique nonlinear primal solution),
2. `IsStationaryPrimal` and differentiability hold globally for all `z ∈ ℝ²`,
3. `gradient (finDimDualAction ...) z = (z 0 - 3, -2 * z 1 - 8)` has the unique critical point
   `z₀ = (3, -4) ≠ 0`, and
4. both `eq_zero_of_gradient_finDimDualAction_eq_zero` and
   `eq_unique_of_gradient_finDimDualAction_eq_zero` apply at `z₀ = (3, -4)` and recover the exact
   nonlinear root `nonlinearPrimalMap (3, -4) = (1, 2)`. -/
theorem nonlinear_two_by_two_dual_witness :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -4]
    (∀ x : EuclideanSpace ℝ (Fin 2), nonlinearSystem x = 0 ↔ x = y) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        IsStationaryPrimal nonlinearSystem nonlinearPotential z (nonlinearPrimalMap z)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        gradient (finDimDualAction nonlinearSystem nonlinearPotential nonlinearPrimalMap) z =
          WithLp.toLp 2 ![z 0 - 3, -2 * z 1 - 8]) ∧
      (∃! z : EuclideanSpace ℝ (Fin 2),
        gradient (finDimDualAction nonlinearSystem nonlinearPotential nonlinearPrimalMap) z = 0) ∧
      nonlinearSystem (nonlinearPrimalMap z₀) = 0 ∧
      nonlinearPrimalMap z₀ = y := by
  dsimp only
  have hroot : ∀ x : EuclideanSpace ℝ (Fin 2),
      nonlinearSystem x = 0 ↔ x = WithLp.toLp 2 ![1, 2] := by
    intro x
    constructor
    · intro hx
      have hx0 : nonlinearSystem x 0 = 0 := by rw [hx]; rfl
      have hx1 : nonlinearSystem x 1 = 0 := by rw [hx]; rfl
      simp only [nonlinearSystem_apply_zero, nonlinearSystem_apply_one] at hx0 hx1
      have hsum : x 0 + x 1 = 3 := by linarith
      rw [hsum] at hx1
      ext j
      fin_cases j
      · simp; linarith
      · simp; linarith
    · rintro rfl
      ext j
      fin_cases j <;> norm_num [nonlinearSystem]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradient (finDimDualAction nonlinearSystem nonlinearPotential nonlinearPrimalMap) z =
        WithLp.toLp 2 ![z 0 - 3, -2 * z 1 - 8] := by
    intro z
    rw [gradient_finDimDualAction
      (differentiable_nonlinearSystem (nonlinearPrimalMap z))
      (differentiable_nonlinearPotential (nonlinearPrimalMap z))
      (differentiable_nonlinearPrimalMap z)
      (isStationaryPrimal_nonlinearSystem z)]
    ext α
    fin_cases α <;>
      · simp [nonlinearSystem, nonlinearPrimalMap]
        ring
  have hcrit : gradient (finDimDualAction nonlinearSystem nonlinearPotential nonlinearPrimalMap)
      (WithLp.toLp 2 ![3, -4]) = 0 := by
    rw [hgrad]
    ext α
    fin_cases α <;> norm_num
  refine ⟨hroot, isStationaryPrimal_nonlinearSystem, hgrad, ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![3, -4], hcrit, ?_⟩
    intro z hz
    rw [hgrad] at hz
    have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    have hz1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz
    simp at hz0 hz1
    ext j
    fin_cases j
    · simp; linarith
    · simp; linarith
  · exact eq_zero_of_gradient_finDimDualAction_eq_zero
      (differentiable_nonlinearSystem (nonlinearPrimalMap (WithLp.toLp 2 ![3, -4])))
      (differentiable_nonlinearPotential (nonlinearPrimalMap (WithLp.toLp 2 ![3, -4])))
      (differentiable_nonlinearPrimalMap (WithLp.toLp 2 ![3, -4]))
      (isStationaryPrimal_nonlinearSystem (WithLp.toLp 2 ![3, -4]))
      hcrit
  · exact eq_unique_of_gradient_finDimDualAction_eq_zero hroot
      nonlinearPotential nonlinearPrimalMap
      (differentiable_nonlinearSystem (nonlinearPrimalMap (WithLp.toLp 2 ![3, -4])))
      (differentiable_nonlinearPotential (nonlinearPrimalMap (WithLp.toLp 2 ![3, -4])))
      (differentiable_nonlinearPrimalMap (WithLp.toLp 2 ![3, -4]))
      (isStationaryPrimal_nonlinearSystem (WithLp.toLp 2 ![3, -4]))
      hcrit

end Witnesses

end Papers.arxiv_2211_00079

end
