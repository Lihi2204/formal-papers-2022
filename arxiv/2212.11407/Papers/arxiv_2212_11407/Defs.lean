module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gustaaf B. Jacobs, Hareshram Natarajan,
Pavel Popov, and David A. Kopriva, "Analysis of an Explicit, High-Order Semi-Lagrangian Nodal
Method", arXiv:2212.11407 (v1), https://arxiv.org/abs/2212.11407. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Characteristic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
import Mathlib.Algebra.Order.Star.Real

/-!
# Explicit High-Order Semi-Lagrangian Nodal Method: Core Definitions and Element Operators

This module formalizes in Lean with standard axioms the continuous conservation-law setup and
element-level semi-Lagrangian operators from Sections 1 and 2 of Gustaaf B. Jacobs, Hareshram
Natarajan, Pavel Popov, and David A. Kopriva, *Analysis of an Explicit, High-Order Semi-Lagrangian
Nodal Method* (`arXiv:2212.11407v1`).

## Main declarations

- **Conservation law & characteristics**: `advectionFlux`, `constAdvectionFlux`,
  `IsConservationLawOn`, `isConservationLawOn_constAdvectionFlux_of_isLinearTransportOn`,
  `isConservationLawOn_constAdvectionFlux_iff`,
  `isConservationLawOn_const_along_characteristic`, `isConservationLawOn_travelingWave`.
- **Element geometry**: `slElemLeftFace`, `slElemRightFace`, `slElemToRef`, `slRefToElem`,
  `slElemRefEquiv`, `slElemToRef_center`, `slElemToRef_mem_Icc_iff`, `strictMono_slRefToElem`,
  `slElemRightFace_uniformGridNode`.
- **Chebyshev–Gauss nodes**: `chebyshevGaussRefNode`, `chebyshevGaussCenteredNode`,
  `chebyshevGaussRefNode_mem_Ioo`, `strictMono_chebyshevGaussRefNode`, `chebyshevGaussRefNode_rev`,
  `chebyshevGaussCenteredNode_one_zero`, `chebyshevGaussCenteredNode_one_one`,
  `chebyshevGaussPrintedNode`, `not_injective_chebyshevGaussPrintedNode_one`.
- **Lagrange advection-projection**: `slLagrangeInterp`, `slAdvectedNodes`, `slAdvectedInterp`,
  `slProjectedNodalValues`, `slAdvectedInterp_eq_comp_sub`,
  `slLagrangeInterp_slProjectedNodalValues`, `slAdvectedInterp_poly_eval`.
- **Interface couplings & CFL step**: `upwindInterfaceValue`, `laxFriedrichsInterfaceValue`,
  `weightedLFInterfaceValue`, `weightedLFInterfaceValue_constAdvectionFlux_upwindWeight`,
  `slCflTimeStep`.
- **Overdetermined $(P + 3)$-point least squares**: `slLeftIdx`, `slInteriorIdx`, `slRightIdx`,
  `sum_fin_slExtended`, `slExtendedNodes`, `slExtendedValues`, `slMonomialEval`, `slPolyOfCoeffs`,
  `slBoundaryFitError`, `IsSLPolyLeastSquares`, `slDesignMatrix`,
  `slDesignMatrix_eq_rectVandermonde`, `slNormalMatrix`, `slMomentVec`,
  `slLeastSquaresCoeffs`, `slLeastSquaresPoly`, `slBoundaryFitError_le_forall_iff`,
  `mulVec_injective_slDesignMatrix`, `posDef_slNormalMatrix`, `isUnit_slNormalMatrix`,
  `existsUnique_slBoundaryFitError_min`, `isSLPolyLeastSquares_slLeastSquaresPoly`,
  `slLeastSquaresPoly_poly_eval`, `slLeastSquaresCoeffs_poly_eval`.

## Source correspondence

- `main.tex` (`arXiv:2212.11407v1`, Sections 1–2):
  - `\label{eq:adv_pde}`, `\label{eq:adv_ode}` (lines 122–135):
    `advectionFlux`, `constAdvectionFlux`, `IsConservationLawOn`,
    `isConservationLawOn_constAdvectionFlux_iff`, `isConservationLawOn_const_along_characteristic`,
    `isConservationLawOn_travelingWave`.
  - Element coordinate bijection $[x_{i-1/2}, x_{i+1/2}] \leftrightarrow [0, 1]$ (lines 191–192,
    223–225): `slElemLeftFace`, `slElemRightFace`, `slElemToRef`, `slRefToElem`, `slElemRefEquiv`,
    `slElemToRef_center`, `slElemToRef_mem_Icc_iff`, `slElemRightFace_uniformGridNode`.
  - `\label{eq:nodalpoints}` (lines 198–202) and `lf_generalspacing_2order.tex` Fig. 3 caption
    (line 202): `chebyshevGaussRefNode`, `chebyshevGaussCenteredNode`,
    `chebyshevGaussCenteredNode_one_zero`, `chebyshevGaussCenteredNode_one_one`,
    `chebyshevGaussPrintedNode`, `not_injective_chebyshevGaussPrintedNode_one`.
  - `\label{eq:SLN_initial_lagr}`, `\label{eq:SLQstar}` (lines 193–221): `slLagrangeInterp`,
    `slAdvectedNodes`, `slAdvectedInterp`, `slProjectedNodalValues`, `slAdvectedInterp_eq_comp_sub`,
    `slLagrangeInterp_slProjectedNodalValues`, `slAdvectedInterp_poly_eval`.
  - `\label{eq:riemann_sol}`, `\label{eq:cfl}` (lines 226–250) and
    `lf_generalspacing_2order.tex` `\label{eq:SL1_LF}` (lines 20–29): `upwindInterfaceValue`,
    `laxFriedrichsInterfaceValue`, `weightedLFInterfaceValue`,
    `weightedLFInterfaceValue_constAdvectionFlux_upwindWeight`, `slCflTimeStep`.
  - `\label{eq:SLL_Qb}` (lines 252–264) and `lf_generalspacing_Norder.tex` `\label{eq:Ckn+1}`
    (lines 90–139): `slExtendedNodes`, `slExtendedValues`, `slMonomialEval`, `slPolyOfCoeffs`,
    `slBoundaryFitError`, `IsSLPolyLeastSquares`, `slDesignMatrix`, `slNormalMatrix`, `slMomentVec`,
    `slLeastSquaresCoeffs`, `slLeastSquaresPoly`, `posDef_slNormalMatrix`,
    `existsUnique_slBoundaryFitError_min`, `isSLPolyLeastSquares_slLeastSquaresPoly`,
    `slLeastSquaresPoly_poly_eval`.

## Formalization Notes

- In `arXiv:2212.11407v1`, Section 2, Eq. (5) (`\label{eq:nodalpoints}`, `main.tex` line 199), the
  $(P + 1)$ Chebyshev–Gauss quadrature nodes on $[0, 1]$ are printed with denominator $P$ rather
  than $P + 1$. At $P = 1$, that literal expression (`chebyshevGaussPrintedNode 1`) evaluates to
  $1/2$ at both $m = 0$ and $m = 1$ (`not_injective_chebyshevGaussPrintedNode_one`). The standard
  $(P + 1)$-point Chebyshev–Gauss formula (`chebyshevGaussRefNode`, denominator $P + 1$) is
  strictly increasing in $(0, 1)$ for every $P$ (`strictMono_chebyshevGaussRefNode`) and reproduces
  the paper's $P = 1$ Chebyshev spacing $\alpha = 1 / (2\sqrt{2})$ in Figure 3
  (`chebyshevGaussCenteredNode_one_zero`, `chebyshevGaussCenteredNode_one_one`).
-/

public section

open scoped Matrix Polynomial

noncomputable section

namespace Papers.arxiv_2212_11407

open NumericalAnalysis

section ConservationLaw

/-- Nonlinear scalar advective flux $f(q) = a(q)\,q$ with state-dependent wave speed `a : ℝ → ℝ`. -/
def advectionFlux (a : ℝ → ℝ) (q : ℝ) : ℝ := a q * q
lemma advectionFlux_def (a : ℝ → ℝ) (q : ℝ) : advectionFlux a q = a q * q := by rfl
@[simp, grind =] lemma advectionFlux_apply (a : ℝ → ℝ) (q : ℝ) :
    advectionFlux a q = a q * q := by rfl
/-- Linear scalar advective flux $f(q) = a\,q$ with constant advection velocity `a : ℝ`. -/
def constAdvectionFlux (a q : ℝ) : ℝ := a * q
lemma constAdvectionFlux_def (a q : ℝ) : constAdvectionFlux a q = a * q := by rfl
@[simp, grind =] lemma constAdvectionFlux_apply (a q : ℝ) : constAdvectionFlux a q = a * q := by rfl
@[simp] lemma advectionFlux_const_eq (a : ℝ) :
    advectionFlux (fun _ ↦ a) = constAdvectionFlux a := by rfl

/-- Classical solution predicate for $\partial_t q + \partial_x f(q) = 0$ on $\mathbb{R} \times I$,
with explicit `DifferentiableAt` guards excluding junk `deriv` values. -/
def IsConservationLawOn (f : ℝ → ℝ) (I : Set ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, ∀ t ∈ I, DifferentiableAt ℝ (q x) t ∧
    DifferentiableAt ℝ (fun y ↦ f (q y t)) x ∧ deriv (q x) t + deriv (fun y ↦ f (q y t)) x = 0
lemma isConservationLawOn_def (f : ℝ → ℝ) (I : Set ℝ) (q : ℝ → ℝ → ℝ) :
    IsConservationLawOn f I q = (∀ x, ∀ t ∈ I, DifferentiableAt ℝ (q x) t ∧
      DifferentiableAt ℝ (fun y ↦ f (q y t)) x ∧
      deriv (q x) t + deriv (fun y ↦ f (q y t)) x = 0) := by rfl
@[simp, grind =] lemma isConservationLawOn_iff (f : ℝ → ℝ) (I : Set ℝ) (q : ℝ → ℝ → ℝ) :
    IsConservationLawOn f I q ↔ ∀ x, ∀ t ∈ I, DifferentiableAt ℝ (q x) t ∧
      DifferentiableAt ℝ (fun y ↦ f (q y t)) x ∧
      deriv (q x) t + deriv (fun y ↦ f (q y t)) x = 0 := by rfl
/-- Monotonicity of `IsConservationLawOn` under restriction `J ⊆ I`. -/
theorem IsConservationLawOn.mono {f : ℝ → ℝ} {I J : Set ℝ} {q : ℝ → ℝ → ℝ}
    (hJI : J ⊆ I) (hq : IsConservationLawOn f I q) : IsConservationLawOn f J q :=
  fun x t ht ↦ hq x t (hJI ht)

/-- Every classical solution of $\partial_t q + a\,\partial_x q = 0$ satisfies
`IsConservationLawOn (constAdvectionFlux a) I q`. -/
theorem isConservationLawOn_constAdvectionFlux_of_isLinearTransportOn {a : ℝ} {I : Set ℝ}
    {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} (hq : IsLinearTransportOn (fun _ ↦ a) I q q₀) :
    IsConservationLawOn (constAdvectionFlux a) I q := by
  intro x t ht; obtain ⟨hx, htime, hpde⟩ := hq.2 x t ht
  have hfx : HasDerivAt (fun y ↦ constAdvectionFlux a (q y t))
      (a * deriv (fun y ↦ q y t) x) x := by
    simpa only [constAdvectionFlux_apply] using hx.hasDerivAt.const_mul a
  exact ⟨htime, hfx.differentiableAt, by rw [hfx.deriv]; exact hpde⟩

/-- For `a ≠ 0`, solving $\partial_t q + \partial_x (a\,q) = 0$ on `I` with `q(·, 0) = q₀` is
equivalent to `IsLinearTransportOn (fun _ ↦ a) I q q₀`. -/
theorem isConservationLawOn_constAdvectionFlux_iff {a : ℝ} (ha : a ≠ 0) (I : Set ℝ)
    (q : ℝ → ℝ → ℝ) (q₀ : ℝ → ℝ) :
    ((∀ x, q x 0 = q₀ x) ∧ IsConservationLawOn (constAdvectionFlux a) I q) ↔
      IsLinearTransportOn (fun _ ↦ a) I q q₀ := by
  refine ⟨fun ⟨hinit, hq⟩ ↦ ⟨hinit, fun x t ht ↦ ?_⟩,
    fun hq ↦ ⟨hq.1, isConservationLawOn_constAdvectionFlux_of_isLinearTransportOn hq⟩⟩
  obtain ⟨htime, hfx, hpde⟩ := hq x t ht
  have hx_deriv : HasDerivAt (fun y ↦ q y t)
      (a⁻¹ * deriv (fun y ↦ constAdvectionFlux a (q y t)) x) x := by
    refine (hfx.hasDerivAt.const_mul a⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y; simp [constAdvectionFlux_apply, inv_mul_cancel_left₀ ha]
  refine ⟨hx_deriv.differentiableAt, htime, ?_⟩
  rw [hx_deriv.deriv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]; exact hpde

/-- Constancy along forward characteristics $x(t) = x_0 + a\,t$ on any convex `I` containing `0`
and `t`. -/
theorem isConservationLawOn_const_along_characteristic {a : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {q : ℝ → ℝ → ℝ} (hq : IsConservationLawOn (constAdvectionFlux a) I q)
    {x₀ t : ℝ} (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I)
    (hdiff : ∀ τ ∈ I, DifferentiableAt ℝ (Function.uncurry q) (x₀ + a * τ, τ)) :
    q (x₀ + a * t) t = q x₀ 0 := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, add_zero]
    have hderiv : ∀ τ ∈ I, HasFDerivWithinAt (q x₀) (0 : ℝ →L[ℝ] ℝ) I τ := fun τ hτ ↦ by
      obtain ⟨htime, _, hpde⟩ := hq x₀ τ hτ
      have hd : HasDerivAt (q x₀) 0 τ :=
        (by simpa [constAdvectionFlux_apply] using hpde : deriv (q x₀) τ = 0) ▸ htime.hasDerivAt
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        hd.hasFDerivAt.hasFDerivWithinAt (s := I)
    have hnorm : ‖q x₀ t - q x₀ 0‖ ≤ 0 * ‖t - 0‖ :=
      hI.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv (fun _ _ ↦ by simp) h0 ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  · have htr : IsLinearTransportOn (fun _ ↦ a) I q (fun x ↦ q x 0) :=
      (isConservationLawOn_constAdvectionFlux_iff ha I q (fun x ↦ q x 0)).mp ⟨fun _ ↦ rfl, hq⟩
    have hX := (isCharacteristicCurve_const a).isCharacteristicCurveOn I
    have hpath : ∀ τ, (x₀ + a * t) + a * (τ - t) = x₀ + a * τ := fun τ ↦ by ring
    have heq := transport_eq_along_characteristic hI htr hX ht h0
      (fun τ hτ ↦ by rw [hpath τ]; exact hdiff τ hτ)
    simpa only [hpath 0, mul_zero, add_zero] using heq

/-- Exact traveling-wave solution $q(x, t) = u_0(x - a\,t)$ for differentiable `u₀ : ℝ → ℝ`. -/
theorem isConservationLawOn_travelingWave (a : ℝ) (I : Set ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : Differentiable ℝ u₀) :
    IsConservationLawOn (constAdvectionFlux a) I (fun x t ↦ u₀ (x - a * t)) :=
  isConservationLawOn_constAdvectionFlux_of_isLinearTransportOn
    (isLinearTransportOn_travellingWave a I hu₀)

end ConservationLaw

section ElementGeometry

/-- Left physical interface $x_{i-1/2} = x_i - \Delta x / 2$ of a spectral element. -/
def slElemLeftFace (xCenter dx : ℝ) : ℝ := xCenter - dx / 2
lemma slElemLeftFace_def (xCenter dx : ℝ) : slElemLeftFace xCenter dx = xCenter - dx / 2 := by rfl
@[simp, grind =] lemma slElemLeftFace_apply (xCenter dx : ℝ) :
    slElemLeftFace xCenter dx = xCenter - dx / 2 := by rfl
/-- Right physical interface $x_{i+1/2} = x_i + \Delta x / 2$ of a spectral element. -/
def slElemRightFace (xCenter dx : ℝ) : ℝ := xCenter + dx / 2
lemma slElemRightFace_def (xCenter dx : ℝ) : slElemRightFace xCenter dx = xCenter + dx / 2 := by rfl
@[simp, grind =] lemma slElemRightFace_apply (xCenter dx : ℝ) :
    slElemRightFace xCenter dx = xCenter + dx / 2 := by rfl
/-- Affine reference coordinate $\xi(x) = (x - (x_i - \Delta x / 2)) / \Delta x$. -/
@[expose] def slElemToRef (xCenter dx x : ℝ) : ℝ := (x - (xCenter - dx / 2)) / dx
lemma slElemToRef_def (xCenter dx x : ℝ) :
    slElemToRef xCenter dx x = (x - (xCenter - dx / 2)) / dx := by rfl
@[simp, grind =] lemma slElemToRef_apply (xCenter dx x : ℝ) :
    slElemToRef xCenter dx x = (x - (xCenter - dx / 2)) / dx := by rfl
/-- Inverse affine map $x(\xi) = x_i - \Delta x / 2 + \xi\,\Delta x$. -/
@[expose] def slRefToElem (xCenter dx xi : ℝ) : ℝ := xCenter - dx / 2 + xi * dx
lemma slRefToElem_def (xCenter dx xi : ℝ) :
    slRefToElem xCenter dx xi = xCenter - dx / 2 + xi * dx := by rfl
@[simp, grind =] lemma slRefToElem_apply (xCenter dx xi : ℝ) :
    slRefToElem xCenter dx xi = xCenter - dx / 2 + xi * dx := by rfl

/-- Bundled coordinate bijection between physical and reference coordinates when `dx ≠ 0`. -/
@[expose] def slElemRefEquiv (xCenter dx : ℝ) (hdx : dx ≠ 0) : ℝ ≃ ℝ where
  toFun := slElemToRef xCenter dx
  invFun := slRefToElem xCenter dx
  left_inv x := by simp only [slElemToRef_apply, slRefToElem_apply]; field_simp; ring
  right_inv xi := by simp only [slElemToRef_apply, slRefToElem_apply]; field_simp; ring
lemma slElemRefEquiv_def (xCenter dx : ℝ) (hdx : dx ≠ 0) :
    slElemRefEquiv xCenter dx hdx =
      { toFun := slElemToRef xCenter dx, invFun := slRefToElem xCenter dx,
        left_inv := (slElemRefEquiv xCenter dx hdx).left_inv,
        right_inv := (slElemRefEquiv xCenter dx hdx).right_inv } := by rfl
@[simp, grind =] lemma slElemRefEquiv_apply (xCenter dx : ℝ) (hdx : dx ≠ 0) (x : ℝ) :
    slElemRefEquiv xCenter dx hdx x = slElemToRef xCenter dx x := by rfl
@[simp, grind =] lemma slElemRefEquiv_symm_apply (xCenter dx : ℝ) (hdx : dx ≠ 0) (xi : ℝ) :
    (slElemRefEquiv xCenter dx hdx).symm xi = slRefToElem xCenter dx xi := by rfl

/-- The distance between the right and left faces of an element of width `dx` equals `dx`. -/
theorem slElemRightFace_sub_slElemLeftFace (xCenter dx : ℝ) :
    slElemRightFace xCenter dx - slElemLeftFace xCenter dx = dx := by
  simp only [slElemRightFace_apply, slElemLeftFace_apply]; ring
/-- The element center $x_i$ maps to $\xi(x_i) = 1 / 2$ for `dx ≠ 0`. -/
theorem slElemToRef_center (xCenter : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    slElemToRef xCenter dx xCenter = 1 / 2 := by simp only [slElemToRef_apply]; field_simp; ring
/-- The left element face maps to the reference coordinate `0`. -/
theorem slElemToRef_leftFace (xCenter dx : ℝ) :
    slElemToRef xCenter dx (slElemLeftFace xCenter dx) = 0 := by simp
/-- For `dx ≠ 0`, the right element face maps to the reference coordinate `1`. -/
theorem slElemToRef_rightFace (xCenter : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    slElemToRef xCenter dx (slElemRightFace xCenter dx) = 1 := by
  simp only [slElemToRef_apply, slElemRightFace_apply]; field_simp; ring
/-- For `0 < dx`, `slElemToRef xCenter dx x ∈ [0, 1]` iff `x` lies between the element faces. -/
theorem slElemToRef_mem_Icc_iff {dx : ℝ} (hdx : 0 < dx) (xCenter x : ℝ) :
    slElemToRef xCenter dx x ∈ Set.Icc 0 1 ↔
      x ∈ Set.Icc (slElemLeftFace xCenter dx) (slElemRightFace xCenter dx) := by
  simp only [Set.mem_Icc, slElemToRef_apply, slElemLeftFace_apply, slElemRightFace_apply,
    le_div_iff₀ hdx, div_le_iff₀ hdx]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
/-- For `0 < dx`, `slRefToElem xCenter dx` is strictly increasing. -/
theorem strictMono_slRefToElem (xCenter : ℝ) {dx : ℝ} (hdx : 0 < dx) :
    StrictMono (slRefToElem xCenter dx) := fun _ _ hab ↦ by
  simp only [slRefToElem_apply]; linarith [mul_lt_mul_of_pos_right hab hdx]
/-- On `uniformGridNode dx`, the right face of cell `i` coincides with the left face of `i + 1`. -/
theorem slElemRightFace_uniformGridNode (dx : ℝ) (i : ℤ) :
    slElemRightFace (uniformGridNode dx i) dx =
      slElemLeftFace (uniformGridNode dx (i + 1)) dx := by
  simp only [slElemRightFace_apply, slElemLeftFace_apply, uniformGridNode_apply, Int.cast_add,
    Int.cast_one]; ring

end ElementGeometry

section ChebyshevGaussNodes

/-- The $(P + 1)$ Chebyshev–Gauss quadrature nodes mapped onto $[0, 1]$:
$\xi_m = \frac{1}{2}\bigl(1 - \cos\bigl(\frac{m + 1/2}{P + 1}\,\pi\bigr)\bigr)$. -/
def chebyshevGaussRefNode (P : ℕ) (m : Fin (P + 1)) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi))
lemma chebyshevGaussRefNode_def (P : ℕ) (m : Fin (P + 1)) :
    chebyshevGaussRefNode P m =
      (1 / 2 : ℝ) * (1 - Real.cos (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi)) := by rfl
/-- Centered local physical offset $(\xi_m - 1/2)\,\Delta x$ of the `m`-th Chebyshev–Gauss node. -/
def chebyshevGaussCenteredNode (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) : ℝ :=
  (chebyshevGaussRefNode P m - 1 / 2) * dx
lemma chebyshevGaussCenteredNode_def (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) :
    chebyshevGaussCenteredNode P dx m = (chebyshevGaussRefNode P m - 1 / 2) * dx := by rfl

private lemma chebyshevGaussAngle_mem_Ioo (P : ℕ) (m : Fin (P + 1)) :
    (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) ∈ Set.Ioo 0 Real.pi := by
  have hden : 0 < (P : ℝ) + 1 := by positivity
  have hm_le : (m : ℝ) ≤ P := Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.2)
  have hfrac_pos : 0 < ((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) := div_pos (by positivity) hden
  have hfrac_lt : ((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) < 1 := (div_lt_one hden).mpr (by linarith)
  exact ⟨mul_pos hfrac_pos Real.pi_pos,
    by simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac_lt Real.pi_pos⟩

/-- Every Chebyshev–Gauss reference node lies strictly inside `(0, 1)`. -/
theorem chebyshevGaussRefNode_mem_Ioo (P : ℕ) (m : Fin (P + 1)) :
    chebyshevGaussRefNode P m ∈ Set.Ioo 0 1 := by
  obtain ⟨h0, hpi⟩ := chebyshevGaussAngle_mem_Ioo P m
  have hmem : (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) ∈ Set.Icc 0 Real.pi := ⟨h0.le, hpi.le⟩
  have hlt1 : Real.cos (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hmem h0
  have hgt_neg1 : -1 < Real.cos (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) := by
    simpa only [Real.cos_pi] using
      Real.strictAntiOn_cos hmem (Set.right_mem_Icc.mpr Real.pi_pos.le) hpi
  rw [Set.mem_Ioo, chebyshevGaussRefNode_def]; constructor <;> linarith

/-- The Chebyshev–Gauss reference nodes `chebyshevGaussRefNode P` are strictly increasing. -/
theorem strictMono_chebyshevGaussRefNode (P : ℕ) : StrictMono (chebyshevGaussRefNode P) := by
  intro m₁ m₂ hm; have hden : 0 < (P : ℝ) + 1 := by positivity
  have hm_real : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hθ : (((m₁ : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) <
      (((m₂ : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hden) Real.pi_pos
  obtain ⟨h0₁, hpi₁⟩ := chebyshevGaussAngle_mem_Ioo P m₁
  obtain ⟨h0₂, hpi₂⟩ := chebyshevGaussAngle_mem_Ioo P m₂
  have hcos := Real.strictAntiOn_cos ⟨h0₁.le, hpi₁.le⟩ ⟨h0₂.le, hpi₂.le⟩ hθ
  simp only [chebyshevGaussRefNode_def]; linarith

/-- The Chebyshev–Gauss reference nodes `chebyshevGaussRefNode P` are pairwise distinct. -/
theorem injective_chebyshevGaussRefNode (P : ℕ) : Function.Injective (chebyshevGaussRefNode P) :=
  (strictMono_chebyshevGaussRefNode P).injective
/-- For `dx ≠ 0`, `chebyshevGaussCenteredNode P dx` is injective. -/
theorem injective_chebyshevGaussCenteredNode {dx : ℝ} (P : ℕ) (hdx : dx ≠ 0) :
    Function.Injective (chebyshevGaussCenteredNode P dx) := fun _ _ h ↦
  injective_chebyshevGaussRefNode P (sub_left_injective (mul_right_cancel₀ hdx h))

/-- Reflection symmetry of Chebyshev–Gauss reference nodes under `Fin.rev`. -/
theorem chebyshevGaussRefNode_rev (P : ℕ) (m : Fin (P + 1)) :
    chebyshevGaussRefNode P m.rev = 1 - chebyshevGaussRefNode P m := by
  have hm_le : (m : ℕ) ≤ P := Nat.lt_succ_iff.mp m.2
  have hrev_val : ((m.rev : ℕ) : ℝ) = (P : ℝ) - (m : ℝ) := by
    have hnat : (m.rev : ℕ) = P - (m : ℕ) := by rw [Fin.val_rev]; omega
    rw [hnat, Nat.cast_sub hm_le]
  have hden : (P : ℝ) + 1 ≠ 0 := by positivity
  have hangle : (((m.rev : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) =
      Real.pi - (((m : ℝ) + 1 / 2) / ((P : ℝ) + 1) * Real.pi) := by
    rw [hrev_val]; field_simp; ring
  rw [chebyshevGaussRefNode_def, chebyshevGaussRefNode_def, hangle, Real.cos_pi_sub]; ring

/-- Antisymmetry of centered Chebyshev–Gauss offsets under `Fin.rev`. -/
theorem chebyshevGaussCenteredNode_rev (P : ℕ) (dx : ℝ) (m : Fin (P + 1)) :
    chebyshevGaussCenteredNode P dx m.rev = -chebyshevGaussCenteredNode P dx m := by
  rw [chebyshevGaussCenteredNode_def, chebyshevGaussCenteredNode_def, chebyshevGaussRefNode_rev]
  ring
@[simp, grind =] theorem chebyshevGaussRefNode_zero : chebyshevGaussRefNode 0 0 = 1 / 2 := by
  rw [chebyshevGaussRefNode_def]
  have hangle : (((0 : Fin 1) : ℝ) + 1 / 2) / ((0 : ℕ) + 1 : ℝ) * Real.pi = Real.pi / 2 := by
    norm_num; ring
  rw [hangle, Real.cos_pi_div_two]; ring
@[simp, grind =] theorem chebyshevGaussCenteredNode_zero (dx : ℝ) :
    chebyshevGaussCenteredNode 0 dx 0 = 0 := by
  rw [chebyshevGaussCenteredNode_def, chebyshevGaussRefNode_zero]; ring

/-- At $P = 1$, the left centered Chebyshev–Gauss node lies at $-\Delta x / (2 \sqrt{2})$. -/
theorem chebyshevGaussCenteredNode_one_zero (dx : ℝ) :
    chebyshevGaussCenteredNode 1 dx 0 = -(1 / (2 * Real.sqrt 2)) * dx := by
  rw [chebyshevGaussCenteredNode_def, chebyshevGaussRefNode_def]
  have hangle : (((0 : Fin 2) : ℝ) + 1 / 2) / ((1 : ℕ) + 1 : ℝ) * Real.pi = Real.pi / 4 := by
    norm_num; ring
  rw [hangle, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hval : (1 / 2 : ℝ) * (1 - Real.sqrt 2 / 2) - 1 / 2 = -(1 / (2 * Real.sqrt 2)) := by
    field_simp [hne]; linarith [hsq]
  rw [hval]

/-- At $P = 1$, the right centered Chebyshev–Gauss node lies at $+\Delta x / (2 \sqrt{2})$. -/
theorem chebyshevGaussCenteredNode_one_one (dx : ℝ) :
    chebyshevGaussCenteredNode 1 dx 1 = (1 / (2 * Real.sqrt 2)) * dx := by
  have hrev : (1 : Fin 2) = (0 : Fin 2).rev := by decide
  rw [hrev, chebyshevGaussCenteredNode_rev, chebyshevGaussCenteredNode_one_zero]; ring

/-- Literal node formula $\frac{1}{2}[1 - \cos(\frac{m + 1/2}{P}\,\pi)]$ printed with denominator
$P$ instead of $P + 1$. -/
def chebyshevGaussPrintedNode (P : ℕ) (m : Fin (P + 1)) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos (((m : ℝ) + 1 / 2) / (P : ℝ) * Real.pi))
lemma chebyshevGaussPrintedNode_def (P : ℕ) (m : Fin (P + 1)) :
    chebyshevGaussPrintedNode P m =
      (1 / 2 : ℝ) * (1 - Real.cos (((m : ℝ) + 1 / 2) / (P : ℝ) * Real.pi)) := by rfl
/-- At $P = 1$ and $m = 0$, `chebyshevGaussPrintedNode 1 0 = 1 / 2`. -/
theorem chebyshevGaussPrintedNode_one_zero : chebyshevGaussPrintedNode 1 0 = 1 / 2 := by
  rw [chebyshevGaussPrintedNode_def]
  have hangle : (((0 : Fin 2) : ℝ) + 1 / 2) / ((1 : ℕ) : ℝ) * Real.pi = Real.pi / 2 := by
    norm_num; ring
  rw [hangle, Real.cos_pi_div_two]; ring
/-- At $P = 1$ and $m = 1$, `chebyshevGaussPrintedNode 1 1 = 1 / 2`. -/
theorem chebyshevGaussPrintedNode_one_one : chebyshevGaussPrintedNode 1 1 = 1 / 2 := by
  rw [chebyshevGaussPrintedNode_def]
  have hangle : (((1 : Fin 2) : ℝ) + 1 / 2) / ((1 : ℕ) : ℝ) * Real.pi =
      Real.pi + Real.pi / 2 := by norm_num; ring
  rw [hangle, Real.cos_add_pi_div_two, Real.sin_pi]; ring
/-- Counterexample to node distinctness for `chebyshevGaussPrintedNode` at $P = 1$. -/
theorem not_injective_chebyshevGaussPrintedNode_one :
    ¬ Function.Injective (chebyshevGaussPrintedNode 1) := fun hinj ↦
  Fin.zero_ne_one (hinj (chebyshevGaussPrintedNode_one_zero.trans
    chebyshevGaussPrintedNode_one_one.symm))

end ChebyshevGaussNodes

section LagrangeAdvection

/-- Degree-$\le P$ nodal Lagrange interpolant $\sum_{m=0}^P Q_m\,h_m(\xi)$. -/
def slLagrangeInterp {P : ℕ} (xi Q : Fin (P + 1) → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ xi Q
lemma slLagrangeInterp_def {P : ℕ} (xi Q : Fin (P + 1) → ℝ) :
    slLagrangeInterp xi Q = Lagrange.interpolate Finset.univ xi Q := by rfl
/-- Expansion of `slLagrangeInterp xi Q` in the nodal Lagrange basis `Lagrange.basis`. -/
theorem slLagrangeInterp_eq_sum_basis {P : ℕ} (xi Q : Fin (P + 1) → ℝ) :
    slLagrangeInterp xi Q =
      ∑ m : Fin (P + 1), Polynomial.C (Q m) * Lagrange.basis Finset.univ xi m :=
  Lagrange.interpolate_apply Finset.univ xi Q
/-- On pairwise distinct nodes `xi`, `slLagrangeInterp xi Q` evaluates to `Q m` at node `xi m`. -/
theorem slLagrangeInterp_eval_node {P : ℕ} {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi)
    (Q : Fin (P + 1) → ℝ) (m : Fin (P + 1)) :
    (slLagrangeInterp xi Q).eval (xi m) = Q m :=
  Lagrange.eval_interpolate_at_node Q hxi.injOn (Finset.mem_univ m)

/-- Characteristic-advected node coordinates $\xi_m^\dagger = \xi_m + \text{shift}$. -/
def slAdvectedNodes {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ) : Fin (P + 1) → ℝ :=
  fun m ↦ xi m + shift
lemma slAdvectedNodes_def {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ) :
    slAdvectedNodes xi shift = fun m ↦ xi m + shift := by rfl
@[simp, grind =] lemma slAdvectedNodes_apply {P : ℕ} (xi : Fin (P + 1) → ℝ) (shift : ℝ)
    (m : Fin (P + 1)) : slAdvectedNodes xi shift m = xi m + shift := by rfl
/-- Lagrange interpolant $\sum_{m=0}^P Q_m\,h_m^\dagger(\xi)$ on `slAdvectedNodes xi shift`. -/
def slAdvectedInterp {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (slAdvectedNodes xi shift) Q
lemma slAdvectedInterp_def {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slAdvectedInterp xi Q shift =
      Lagrange.interpolate Finset.univ (slAdvectedNodes xi shift) Q := by rfl
/-- Projected nodal values $Q_m^\star$ obtained by evaluating `slAdvectedInterp` back at `xi`. -/
def slProjectedNodalValues {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) : Fin (P + 1) → ℝ :=
  fun m ↦ (slAdvectedInterp xi Q shift).eval (xi m)
lemma slProjectedNodalValues_def {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slProjectedNodalValues xi Q shift = fun m ↦ (slAdvectedInterp xi Q shift).eval (xi m) := by rfl
@[simp, grind =] lemma slProjectedNodalValues_apply {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ)
    (m : Fin (P + 1)) :
    slProjectedNodalValues xi Q shift m = (slAdvectedInterp xi Q shift).eval (xi m) := by rfl

/-- Uniform translation preserves pairwise distinctness of nodal coordinates. -/
theorem injective_slAdvectedNodes {P : ℕ} {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi)
    (shift : ℝ) : Function.Injective (slAdvectedNodes xi shift) := fun _ _ h ↦
  hxi (add_right_cancel h)
/-- The Lagrange interpolant `slLagrangeInterp xi Q` has degree `< P + 1`. -/
theorem degree_slLagrangeInterp_lt {P : ℕ} (xi Q : Fin (P + 1) → ℝ) :
    (slLagrangeInterp xi Q).degree < ↑(P + 1) := by
  simpa [slLagrangeInterp_def] using degree_lagrange_interpolate_lt xi Q
/-- The advected Lagrange interpolant `slAdvectedInterp xi Q shift` has degree `< P + 1`. -/
theorem degree_slAdvectedInterp_lt {P : ℕ} (xi Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    (slAdvectedInterp xi Q shift).degree < ↑(P + 1) := by
  simpa [slAdvectedInterp_def] using
    degree_lagrange_interpolate_lt (slAdvectedNodes xi shift) Q

private lemma degree_comp_X_sub_C_lt {n : ℕ} {p : Polynomial ℝ} (hp : p.degree < ↑n) (shift : ℝ) :
    (p.comp (Polynomial.X - Polynomial.C shift)).degree < ↑n := by
  by_cases hp0 : p.comp (Polynomial.X - Polynomial.C shift) = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_sub_C, mul_one]
    have hp_ne : p ≠ 0 := fun h ↦ hp0 (by simp [h])
    rwa [← Polynomial.degree_eq_natDegree hp_ne]

/-- Exact polynomial shift identity: interpolating `Q` on `xi m + shift` equals composing
`slLagrangeInterp xi Q` with `X - C shift`. -/
theorem slAdvectedInterp_eq_comp_sub {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slAdvectedInterp xi Q shift =
      (slLagrangeInterp xi Q).comp (Polynomial.X - Polynomial.C shift) := by
  have hinj : Set.InjOn (slAdvectedNodes xi shift) ↑(Finset.univ : Finset (Fin (P + 1))) :=
    (injective_slAdvectedNodes hxi shift).injOn
  have hdeg : ((slLagrangeInterp xi Q).comp (Polynomial.X - Polynomial.C shift)).degree <
      ↑(Finset.univ : Finset (Fin (P + 1))).card := by
    simpa using degree_comp_X_sub_C_lt (degree_slLagrangeInterp_lt xi Q) shift
  rw [slAdvectedInterp_def, Lagrange.eq_interpolate hinj hdeg]; congr 1; ext m
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    slAdvectedNodes_apply, add_sub_cancel_right]
  exact (slLagrangeInterp_eval_node hxi Q m).symm

/-- Evaluating `slAdvectedInterp xi Q shift` at `x` equals evaluating `slLagrangeInterp xi Q` at
`x - shift`. -/
theorem slAdvectedInterp_eval {P : ℕ} {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi)
    (Q : Fin (P + 1) → ℝ) (shift x : ℝ) :
    (slAdvectedInterp xi Q shift).eval x = (slLagrangeInterp xi Q).eval (x - shift) := by
  rw [slAdvectedInterp_eq_comp_sub hxi, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
/-- Exact Lagrange projection identity: re-interpolating `slProjectedNodalValues xi Q shift` on
`xi` recovers `slAdvectedInterp xi Q shift` identically. -/
theorem slLagrangeInterp_slProjectedNodalValues {P : ℕ} {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (Q : Fin (P + 1) → ℝ) (shift : ℝ) :
    slLagrangeInterp xi (slProjectedNodalValues xi Q shift) = slAdvectedInterp xi Q shift := by
  rw [slLagrangeInterp_def, slProjectedNodalValues_def]
  exact (Lagrange.eq_interpolate hxi.injOn
    (by simpa using degree_slAdvectedInterp_lt xi Q shift)).symm
/-- Exact shifted-polynomial reproduction for any `p : Polynomial ℝ` of degree `< P + 1`. -/
theorem slAdvectedInterp_poly_eval {P : ℕ} {xi : Fin (P + 1) → ℝ} (hxi : Function.Injective xi)
    {p : Polynomial ℝ} (hp : p.degree < ↑(P + 1)) (shift : ℝ) :
    slAdvectedInterp xi (fun m ↦ p.eval (xi m)) shift =
      p.comp (Polynomial.X - Polynomial.C shift) := by
  rw [slAdvectedInterp_eq_comp_sub hxi, slLagrangeInterp_def,
    ← Lagrange.eq_interpolate hxi.injOn (by simpa using hp)]
/-- At $P = 0$, characteristic advection-projection preserves `Q 0` (`Q_0^⋆ = Q_0`). -/
theorem slProjectedNodalValues_zero_order (xi Q : Fin 1 → ℝ) (shift : ℝ) :
    slProjectedNodalValues xi Q shift 0 = Q 0 := by
  have hxi : Function.Injective xi := Function.injective_of_subsingleton xi
  have hdeg : (Polynomial.C (Q 0)).degree < ↑(Finset.univ : Finset (Fin 1)).card :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hconst : slLagrangeInterp xi Q = Polynomial.C (Q 0) := by
    rw [slLagrangeInterp_def, Lagrange.eq_interpolate (f := Polynomial.C (Q 0)) hxi.injOn hdeg]
    congr 1; ext m; rw [Subsingleton.elim m 0]; simp
  rw [slProjectedNodalValues_apply, slAdvectedInterp_eval hxi, hconst, Polynomial.eval_C]

end LagrangeAdvection

section InterfaceCoupling

/-- Upwind interface trace selecting `ql` for `0 ≤ a` and `qr` for `a < 0`. -/
def upwindInterfaceValue (a ql qr : ℝ) : ℝ := if 0 ≤ a then ql else qr
lemma upwindInterfaceValue_def (a ql qr : ℝ) :
    upwindInterfaceValue a ql qr = if 0 ≤ a then ql else qr := by rfl
@[simp, grind =] lemma upwindInterfaceValue_of_nonneg {a : ℝ} (ha : 0 ≤ a) (ql qr : ℝ) :
    upwindInterfaceValue a ql qr = ql := by simp [upwindInterfaceValue_def, ha]
@[simp, grind =] lemma upwindInterfaceValue_of_lt {a : ℝ} (ha : a < 0) (ql qr : ℝ) :
    upwindInterfaceValue a ql qr = qr := by simp [upwindInterfaceValue_def, not_le.mpr ha]
@[simp, grind =] lemma upwindInterfaceValue_self (a q : ℝ) :
    upwindInterfaceValue a q q = q := by rw [upwindInterfaceValue_def]; split_ifs <;> rfl

/-- Lax–Friedrichs interface value
$\mathcal{G}(Q^l, Q^r) = \frac{Q^l + Q^r}{2} + \frac{\Delta t}{2 \Delta x}(f(Q^l) - f(Q^r))$. -/
def laxFriedrichsInterfaceValue (f : ℝ → ℝ) (dt dx ql qr : ℝ) : ℝ :=
  (ql + qr) / 2 + (dt / (2 * dx)) * (f ql - f qr)
lemma laxFriedrichsInterfaceValue_def (f : ℝ → ℝ) (dt dx ql qr : ℝ) :
    laxFriedrichsInterfaceValue f dt dx ql qr =
      (ql + qr) / 2 + (dt / (2 * dx)) * (f ql - f qr) := by rfl
@[simp, grind =] lemma laxFriedrichsInterfaceValue_self (f : ℝ → ℝ) (dt dx q : ℝ) :
    laxFriedrichsInterfaceValue f dt dx q q = q := by rw [laxFriedrichsInterfaceValue_def]; ring

/-- Weighted Lax–Friedrichs interface value
$\frac{Q^l + Q^r}{2} + \frac{\omega \Delta t}{2 \Delta x}(f(Q^l) - f(Q^r))$. -/
def weightedLFInterfaceValue (f : ℝ → ℝ) (omega dt dx ql qr : ℝ) : ℝ :=
  (ql + qr) / 2 + (omega * dt / (2 * dx)) * (f ql - f qr)
lemma weightedLFInterfaceValue_def (f : ℝ → ℝ) (omega dt dx ql qr : ℝ) :
    weightedLFInterfaceValue f omega dt dx ql qr =
      (ql + qr) / 2 + (omega * dt / (2 * dx)) * (f ql - f qr) := by rfl
@[simp, grind =] lemma weightedLFInterfaceValue_one (f : ℝ → ℝ) (dt dx ql qr : ℝ) :
    weightedLFInterfaceValue f 1 dt dx ql qr = laxFriedrichsInterfaceValue f dt dx ql qr := by
  rw [weightedLFInterfaceValue_def, laxFriedrichsInterfaceValue_def, one_mul]
@[simp, grind =] lemma weightedLFInterfaceValue_self (f : ℝ → ℝ) (omega dt dx q : ℝ) :
    weightedLFInterfaceValue f omega dt dx q q = q := by rw [weightedLFInterfaceValue_def]; ring

/-- Exact recovery of the left upwind trace `ql` from weighted linear Lax–Friedrichs when
$\omega = \Delta x / (a\,\Delta t)$ (`0 < a`, `dt ≠ 0`, `dx ≠ 0`). -/
theorem weightedLFInterfaceValue_constAdvectionFlux_upwindWeight {a dt dx : ℝ}
    (ha : 0 < a) (hdt : dt ≠ 0) (hdx : dx ≠ 0) (ql qr : ℝ) :
    weightedLFInterfaceValue (constAdvectionFlux a) (dx / (a * dt)) dt dx ql qr = ql := by
  rw [weightedLFInterfaceValue_def, constAdvectionFlux_apply, constAdvectionFlux_apply]
  have ha_ne : a ≠ 0 := ha.ne'; field_simp; ring
/-- For `0 < a`, `dt ≠ 0`, and `dx ≠ 0`, weight $\omega = \Delta x / (a\,\Delta t)$ equates
`weightedLFInterfaceValue (constAdvectionFlux a)` with `upwindInterfaceValue a`. -/
theorem weightedLFInterfaceValue_constAdvectionFlux_eq_upwindInterfaceValue {a dt dx : ℝ}
    (ha : 0 < a) (hdt : dt ≠ 0) (hdx : dx ≠ 0) (ql qr : ℝ) :
    weightedLFInterfaceValue (constAdvectionFlux a) (dx / (a * dt)) dt dx ql qr =
      upwindInterfaceValue a ql qr := by
  rw [weightedLFInterfaceValue_constAdvectionFlux_upwindWeight ha hdt hdx,
    upwindInterfaceValue_of_nonneg ha.le]

/-- Semi-Lagrangian CFL time step $\Delta t = \mathrm{cfl}\,\Delta x_{\min} / a_{\max}$. -/
def slCflTimeStep (cfl dxMin aMax : ℝ) : ℝ := cfl * dxMin / aMax
lemma slCflTimeStep_def (cfl dxMin aMax : ℝ) :
    slCflTimeStep cfl dxMin aMax = cfl * dxMin / aMax := by rfl
@[simp, grind =] lemma slCflTimeStep_apply (cfl dxMin aMax : ℝ) :
    slCflTimeStep cfl dxMin aMax = cfl * dxMin / aMax := by rfl
/-- When `a ≠ 0` and `dx ≠ 0`, the Courant number of `slCflTimeStep cfl dx a` equals `cfl`. -/
theorem courantNumber_slCflTimeStep {a dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (cfl : ℝ) :
    courantNumber a (slCflTimeStep cfl dx a) dx = cfl := by
  simp only [courantNumber_apply, slCflTimeStep_apply]; field_simp

end InterfaceCoupling

section LeastSquaresUpdate

/-- Index `0 : Fin (P + 3)` corresponding to the left element interface constraint. -/
def slLeftIdx (P : ℕ) : Fin (P + 3) := 0
lemma slLeftIdx_def (P : ℕ) : slLeftIdx P = 0 := by rfl
@[simp, grind =] lemma val_slLeftIdx (P : ℕ) : (slLeftIdx P : ℕ) = 0 := by rfl
/-- Interior index `⟨m.1 + 1, _⟩ : Fin (P + 3)` embedding the `m`-th collocation node. -/
def slInteriorIdx {P : ℕ} (m : Fin (P + 1)) : Fin (P + 3) := ⟨m.1 + 1, by omega⟩
lemma slInteriorIdx_def {P : ℕ} (m : Fin (P + 1)) : slInteriorIdx m = ⟨m.1 + 1, by omega⟩ := by rfl
@[simp, grind =] lemma val_slInteriorIdx {P : ℕ} (m : Fin (P + 1)) :
    (slInteriorIdx m : ℕ) = (m : ℕ) + 1 := by rfl
/-- Last index `⟨P + 2, _⟩ : Fin (P + 3)` corresponding to the right element interface. -/
def slRightIdx (P : ℕ) : Fin (P + 3) := ⟨P + 2, by omega⟩
lemma slRightIdx_def (P : ℕ) : slRightIdx P = ⟨P + 2, by omega⟩ := by rfl
@[simp, grind =] lemma val_slRightIdx (P : ℕ) : (slRightIdx P : ℕ) = P + 2 := by rfl
/-- Summation decomposition over `Fin (P + 3)` into left face, interior nodes, and right face. -/
theorem sum_fin_slExtended {M : Type*} [AddCommMonoid M] {P : ℕ} (g : Fin (P + 3) → M) :
    (∑ s : Fin (P + 3), g s) =
      g (slLeftIdx P) + (∑ m : Fin (P + 1), g (slInteriorIdx m)) + g (slRightIdx P) := by
  rw [Fin.sum_univ_castSucc (n := P + 2), Fin.sum_univ_succ (n := P + 1)]; rfl

/-- Extended `(P + 3)`-point coordinate vector `[xLeft, xi 0, ..., xi P, xRight]`. -/
def slExtendedNodes {P : ℕ} (xLeft : ℝ) (xi : Fin (P + 1) → ℝ) (xRight : ℝ)
    (s : Fin (P + 3)) : ℝ :=
  if s.1 = 0 then xLeft else if h : s.1 < P + 2 then xi ⟨s.1 - 1, by omega⟩ else xRight
lemma slExtendedNodes_def {P : ℕ} (xLeft : ℝ) (xi : Fin (P + 1) → ℝ) (xRight : ℝ)
    (s : Fin (P + 3)) : slExtendedNodes xLeft xi xRight s =
      if s.1 = 0 then xLeft
      else if h : s.1 < P + 2 then xi ⟨s.1 - 1, by omega⟩ else xRight := by rfl
@[simp, grind =] lemma slExtendedNodes_left {P : ℕ} (xLeft : ℝ) (xi : Fin (P + 1) → ℝ)
    (xRight : ℝ) : slExtendedNodes xLeft xi xRight (slLeftIdx P) = xLeft := by rfl
@[simp, grind =] lemma slExtendedNodes_interior {P : ℕ} (xLeft : ℝ) (xi : Fin (P + 1) → ℝ)
    (xRight : ℝ) (m : Fin (P + 1)) :
    slExtendedNodes xLeft xi xRight (slInteriorIdx m) = xi m := by
  have hm : (m : ℕ) + 1 < P + 2 := by omega
  simp [slExtendedNodes_def, slInteriorIdx_def, hm]
@[simp, grind =] lemma slExtendedNodes_right {P : ℕ} (xLeft : ℝ) (xi : Fin (P + 1) → ℝ)
    (xRight : ℝ) : slExtendedNodes xLeft xi xRight (slRightIdx P) = xRight := by
  simp [slExtendedNodes_def, slRightIdx_def]

/-- Extended `(P + 3)`-point target value vector
$\mathbf{Q}^b = [Q_{i-1/2}^+, Q_0^\star, \dots, Q_P^\star, Q_{i+1/2}^+]$. -/
def slExtendedValues {P : ℕ} (qLeft : ℝ) (qStar : Fin (P + 1) → ℝ) (qRight : ℝ)
    (s : Fin (P + 3)) : ℝ :=
  if s.1 = 0 then qLeft else if h : s.1 < P + 2 then qStar ⟨s.1 - 1, by omega⟩ else qRight
lemma slExtendedValues_def {P : ℕ} (qLeft : ℝ) (qStar : Fin (P + 1) → ℝ) (qRight : ℝ)
    (s : Fin (P + 3)) : slExtendedValues qLeft qStar qRight s =
      if s.1 = 0 then qLeft
      else if h : s.1 < P + 2 then qStar ⟨s.1 - 1, by omega⟩ else qRight := by rfl
@[simp, grind =] lemma slExtendedValues_left {P : ℕ} (qLeft : ℝ) (qStar : Fin (P + 1) → ℝ)
    (qRight : ℝ) : slExtendedValues qLeft qStar qRight (slLeftIdx P) = qLeft := by rfl
@[simp, grind =] lemma slExtendedValues_interior {P : ℕ} (qLeft : ℝ) (qStar : Fin (P + 1) → ℝ)
    (qRight : ℝ) (m : Fin (P + 1)) :
    slExtendedValues qLeft qStar qRight (slInteriorIdx m) = qStar m := by
  have hm : (m : ℕ) + 1 < P + 2 := by omega
  simp [slExtendedValues_def, slInteriorIdx_def, hm]
@[simp, grind =] lemma slExtendedValues_right {P : ℕ} (qLeft : ℝ) (qStar : Fin (P + 1) → ℝ)
    (qRight : ℝ) : slExtendedValues qLeft qStar qRight (slRightIdx P) = qRight := by
  simp [slExtendedValues_def, slRightIdx_def]

/-- Evaluation $\sum_{m=0}^P c_m\,x^m$ of a degree-$\le P$ polynomial in monomial form. -/
def slMonomialEval {P : ℕ} (c : Fin (P + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (P + 1), c m * x ^ (m : ℕ)
lemma slMonomialEval_def {P : ℕ} (c : Fin (P + 1) → ℝ) (x : ℝ) :
    slMonomialEval c x = ∑ m : Fin (P + 1), c m * x ^ (m : ℕ) := by rfl
@[simp, grind =] lemma slMonomialEval_zero {P : ℕ} (x : ℝ) :
    slMonomialEval (0 : Fin (P + 1) → ℝ) x = 0 := by simp [slMonomialEval_def]
@[simp, grind =] lemma slMonomialEval_add {P : ℕ} (c d : Fin (P + 1) → ℝ) (x : ℝ) :
    slMonomialEval (c + d) x = slMonomialEval c x + slMonomialEval d x := by
  simp [slMonomialEval_def, add_mul, Finset.sum_add_distrib]
@[simp, grind =] lemma slMonomialEval_sub {P : ℕ} (c d : Fin (P + 1) → ℝ) (x : ℝ) :
    slMonomialEval (c - d) x = slMonomialEval c x - slMonomialEval d x := by
  simp [slMonomialEval_def, sub_mul, Finset.sum_sub_distrib]
@[simp, grind =] lemma slMonomialEval_smul {P : ℕ} (r : ℝ) (c : Fin (P + 1) → ℝ) (x : ℝ) :
    slMonomialEval (r • c) x = r * slMonomialEval c x := by
  simp [slMonomialEval_def, mul_assoc, Finset.mul_sum]

/-- Polynomial $\sum_{m=0}^P c_m\,X^m \in \mathbb{R}[X]$ constructed from `c : Fin (P + 1) → ℝ`. -/
def slPolyOfCoeffs {P : ℕ} (c : Fin (P + 1) → ℝ) : Polynomial ℝ :=
  ∑ m : Fin (P + 1), Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)
lemma slPolyOfCoeffs_def {P : ℕ} (c : Fin (P + 1) → ℝ) :
    slPolyOfCoeffs c = ∑ m : Fin (P + 1), Polynomial.C (c m) * Polynomial.X ^ (m : ℕ) := by rfl
@[simp, grind =] lemma eval_slPolyOfCoeffs {P : ℕ} (c : Fin (P + 1) → ℝ) (x : ℝ) :
    (slPolyOfCoeffs c).eval x = slMonomialEval c x := by
  simp [slPolyOfCoeffs_def, slMonomialEval_def, Polynomial.eval_finsetSum]
@[simp, grind =] lemma coeff_slPolyOfCoeffs {P : ℕ} (c : Fin (P + 1) → ℝ) (m : Fin (P + 1)) :
    (slPolyOfCoeffs c).coeff (m : ℕ) = c m := by
  rw [slPolyOfCoeffs_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single m]
  · simp
  · exact fun j _ hjm ↦ by simp [show ¬((m : ℕ) = (j : ℕ)) from fun h ↦ hjm (Fin.ext h.symm)]
  · exact fun hm ↦ absurd (Finset.mem_univ m) hm

private lemma coeff_slPolyOfCoeffs_of_ge {P : ℕ} (c : Fin (P + 1) → ℝ) {k : ℕ} (hk : P + 1 ≤ k) :
    (slPolyOfCoeffs c).coeff k = 0 := by
  rw [slPolyOfCoeffs_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [show ¬(k = (m : ℕ)) by omega]
/-- Every polynomial `slPolyOfCoeffs c` has degree strictly less than `P + 1`. -/
theorem degree_slPolyOfCoeffs_lt {P : ℕ} (c : Fin (P + 1) → ℝ) :
    (slPolyOfCoeffs c).degree < ↑(P + 1) := by
  rw [slPolyOfCoeffs_def]; refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (P + 1))]
  exact fun m _ ↦ lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (m : ℕ) (c m))
    (WithBot.coe_lt_coe.mpr m.2)
/-- Reconstructing `slPolyOfCoeffs` from the first `P + 1` coefficients of `p` (`p.degree < P + 1`)
recovers `p`. -/
theorem slPolyOfCoeffs_coeff {P : ℕ} {p : Polynomial ℝ} (hp : p.degree < ↑(P + 1)) :
    slPolyOfCoeffs (fun m : Fin (P + 1) ↦ p.coeff (m : ℕ)) = p := by
  ext k; by_cases hk : k < P + 1
  · exact coeff_slPolyOfCoeffs (fun m : Fin (P + 1) ↦ p.coeff (m : ℕ)) ⟨k, hk⟩
  · have hge : P + 1 ≤ k := Nat.le_of_not_lt hk
    rw [coeff_slPolyOfCoeffs_of_ge _ hge,
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr hge))]

/-- Squared $\ell^2$ residual $\sum_{s=0}^{P+2} (q^b_s - \sum_{m=0}^P c_m\,(x^b_s)^m)^2$. -/
def slBoundaryFitError {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (c : Fin (P + 1) → ℝ) : ℝ :=
  ∑ s : Fin (P + 3), (qb s - slMonomialEval c (xb s)) ^ 2
lemma slBoundaryFitError_def {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (c : Fin (P + 1) → ℝ) :
    slBoundaryFitError xb qb c = ∑ s : Fin (P + 3), (qb s - slMonomialEval c (xb s)) ^ 2 := by rfl
/-- Nonnegativity of `slBoundaryFitError`. -/
theorem slBoundaryFitError_nonneg {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (c : Fin (P + 1) → ℝ) :
    0 ≤ slBoundaryFitError xb qb c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Polynomial least-squares optimality predicate over polynomials of degree `< P + 1`. -/
def IsSLPolyLeastSquares {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (p : Polynomial ℝ) : Prop :=
  p.degree < ↑(P + 1) ∧ ∀ q : Polynomial ℝ, q.degree < ↑(P + 1) →
    (∑ s : Fin (P + 3), (qb s - p.eval (xb s)) ^ 2) ≤
      ∑ s : Fin (P + 3), (qb s - q.eval (xb s)) ^ 2
lemma isSLPolyLeastSquares_def {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (p : Polynomial ℝ) :
    IsSLPolyLeastSquares xb qb p = (p.degree < ↑(P + 1) ∧ ∀ q : Polynomial ℝ, q.degree < ↑(P + 1) →
      (∑ s : Fin (P + 3), (qb s - p.eval (xb s)) ^ 2) ≤
        ∑ s : Fin (P + 3), (qb s - q.eval (xb s)) ^ 2) := by rfl
@[simp, grind =] lemma isSLPolyLeastSquares_iff {P : ℕ} (xb qb : Fin (P + 3) → ℝ)
    (p : Polynomial ℝ) : IsSLPolyLeastSquares xb qb p ↔
      p.degree < ↑(P + 1) ∧ ∀ q : Polynomial ℝ, q.degree < ↑(P + 1) →
        (∑ s : Fin (P + 3), (qb s - p.eval (xb s)) ^ 2) ≤
          ∑ s : Fin (P + 3), (qb s - q.eval (xb s)) ^ 2 := by rfl

/-- Rectangular `(P + 3) × (P + 1)` Vandermonde design matrix $V_{s, m} = (x^b_s)^m$. -/
def slDesignMatrix {P : ℕ} (xb : Fin (P + 3) → ℝ) : Matrix (Fin (P + 3)) (Fin (P + 1)) ℝ :=
  Matrix.of fun (s : Fin (P + 3)) (m : Fin (P + 1)) ↦ xb s ^ (m : ℕ)
lemma slDesignMatrix_def {P : ℕ} (xb : Fin (P + 3) → ℝ) :
    slDesignMatrix xb = Matrix.of fun (s : Fin (P + 3)) (m : Fin (P + 1)) ↦ xb s ^ (m : ℕ) := by rfl
@[simp, grind =] lemma slDesignMatrix_apply {P : ℕ} (xb : Fin (P + 3) → ℝ) (s : Fin (P + 3))
    (m : Fin (P + 1)) : slDesignMatrix xb s m = xb s ^ (m : ℕ) := by rfl
/-- Canonical bridge identifying `slDesignMatrix xb` with `Matrix.rectVandermonde xb 1 (P + 1)`. -/
theorem slDesignMatrix_eq_rectVandermonde {P : ℕ} (xb : Fin (P + 3) → ℝ) :
    slDesignMatrix xb = Matrix.rectVandermonde xb 1 (P + 1) := by
  ext s m; simp [Matrix.rectVandermonde_apply]

/-- Applying `slDesignMatrix xb` to `c` evaluates `slMonomialEval c` at each node `xb s`. -/
theorem slDesignMatrix_mulVec_apply {P : ℕ} (xb : Fin (P + 3) → ℝ) (c : Fin (P + 1) → ℝ)
    (s : Fin (P + 3)) : (slDesignMatrix xb *ᵥ c) s = slMonomialEval c (xb s) := by
  simp only [Matrix.mulVec, dotProduct, slDesignMatrix_apply, slMonomialEval_def, mul_comm]

/-- Symmetric `(P + 1) × (P + 1)` least-squares normal matrix $A = V^{\mathsf{T}} V$. -/
def slNormalMatrix {P : ℕ} (xb : Fin (P + 3) → ℝ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  (slDesignMatrix xb)ᵀ * slDesignMatrix xb
lemma slNormalMatrix_def {P : ℕ} (xb : Fin (P + 3) → ℝ) :
    slNormalMatrix xb = (slDesignMatrix xb)ᵀ * slDesignMatrix xb := by rfl
/-- Entry formula $A_{r, m} = \sum_{s=0}^{P+2} (x^b_s)^{r + m}$ for `slNormalMatrix`. -/
theorem slNormalMatrix_apply {P : ℕ} (xb : Fin (P + 3) → ℝ) (r m : Fin (P + 1)) :
    slNormalMatrix xb r m = ∑ s : Fin (P + 3), xb s ^ ((r : ℕ) + (m : ℕ)) := by
  simp only [slNormalMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, slDesignMatrix_apply,
    ← pow_add]
/-- The `(0, 0)` entry of `slNormalMatrix xb` equals the total point count `P + 3`. -/
theorem slNormalMatrix_zero_zero {P : ℕ} (xb : Fin (P + 3) → ℝ) :
    slNormalMatrix xb 0 0 = (P : ℝ) + 3 := by
  rw [slNormalMatrix_apply]
  simp only [Fin.val_zero, add_zero, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_ofNat]
/-- Real Hermitianness of `slNormalMatrix xb`. -/
theorem isHermitian_slNormalMatrix {P : ℕ} (xb : Fin (P + 3) → ℝ) :
    (slNormalMatrix xb).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, slNormalMatrix_def,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Least-squares moment vector $b = V^{\mathsf{T}} \mathbf{Q}^b \in \mathbb{R}^{P+1}$. -/
def slMomentVec {P : ℕ} (xb qb : Fin (P + 3) → ℝ) : Fin (P + 1) → ℝ :=
  (slDesignMatrix xb)ᵀ *ᵥ qb
lemma slMomentVec_def {P : ℕ} (xb qb : Fin (P + 3) → ℝ) :
    slMomentVec xb qb = (slDesignMatrix xb)ᵀ *ᵥ qb := by rfl
@[simp, grind =] lemma slMomentVec_apply {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (r : Fin (P + 1)) :
    slMomentVec xb qb r = ∑ s : Fin (P + 3), xb s ^ (r : ℕ) * qb s := by
  simp [slMomentVec_def, Matrix.mulVec, dotProduct]
/-- Closed-form least-squares monomial coefficient vector $c = A^{-1} b$. -/
def slLeastSquaresCoeffs {P : ℕ} (xb qb : Fin (P + 3) → ℝ) : Fin (P + 1) → ℝ :=
  (slNormalMatrix xb)⁻¹ *ᵥ slMomentVec xb qb
lemma slLeastSquaresCoeffs_def {P : ℕ} (xb qb : Fin (P + 3) → ℝ) :
    slLeastSquaresCoeffs xb qb = (slNormalMatrix xb)⁻¹ *ᵥ slMomentVec xb qb := by rfl
/-- Updated degree-$\le P$ element polynomial constructed from `slLeastSquaresCoeffs xb qb`. -/
def slLeastSquaresPoly {P : ℕ} (xb qb : Fin (P + 3) → ℝ) : Polynomial ℝ :=
  slPolyOfCoeffs (slLeastSquaresCoeffs xb qb)
lemma slLeastSquaresPoly_def {P : ℕ} (xb qb : Fin (P + 3) → ℝ) :
    slLeastSquaresPoly xb qb = slPolyOfCoeffs (slLeastSquaresCoeffs xb qb) := by rfl
/-- The least-squares update polynomial `slLeastSquaresPoly xb qb` has degree `< P + 1`. -/
theorem degree_slLeastSquaresPoly_lt {P : ℕ} (xb qb : Fin (P + 3) → ℝ) :
    (slLeastSquaresPoly xb qb).degree < ↑(P + 1) :=
  degree_slPolyOfCoeffs_lt (slLeastSquaresCoeffs xb qb)
@[simp, grind =] lemma eval_slLeastSquaresPoly {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (x : ℝ) :
    (slLeastSquaresPoly xb qb).eval x = slMonomialEval (slLeastSquaresCoeffs xb qb) x :=
  eval_slPolyOfCoeffs (slLeastSquaresCoeffs xb qb) x
@[simp, grind =] lemma coeff_slLeastSquaresPoly {P : ℕ} (xb qb : Fin (P + 3) → ℝ)
    (m : Fin (P + 1)) : (slLeastSquaresPoly xb qb).coeff (m : ℕ) = slLeastSquaresCoeffs xb qb m :=
  coeff_slPolyOfCoeffs (slLeastSquaresCoeffs xb qb) m

private lemma dotProduct_slNormalMatrix_mulVec {P : ℕ} (xb : Fin (P + 3) → ℝ)
    (v c : Fin (P + 1) → ℝ) : dotProduct v (slNormalMatrix xb *ᵥ c) =
      ∑ s : Fin (P + 3), (slDesignMatrix xb *ᵥ v) s * (slDesignMatrix xb *ᵥ c) s := by
  rw [slNormalMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl
private lemma dotProduct_slMomentVec {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (v : Fin (P + 1) → ℝ) :
    dotProduct v (slMomentVec xb qb) = ∑ s : Fin (P + 3), (slDesignMatrix xb *ᵥ v) s * qb s := by
  rw [slMomentVec_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl

/-- Exact quadratic expansion of `slBoundaryFitError` around `c` under perturbation `v`. -/
theorem slBoundaryFitError_add {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (c v : Fin (P + 1) → ℝ) :
    slBoundaryFitError xb qb (c + v) = slBoundaryFitError xb qb c +
      2 * dotProduct v (slNormalMatrix xb *ᵥ c - slMomentVec xb qb) +
      ∑ s : Fin (P + 3), ((slDesignMatrix xb *ᵥ v) s) ^ 2 := by
  have hlin : dotProduct v (slNormalMatrix xb *ᵥ c - slMomentVec xb qb) =
      ∑ s : Fin (P + 3), (slDesignMatrix xb *ᵥ v) s * (slMonomialEval c (xb s) - qb s) := by
    rw [dotProduct_sub, dotProduct_slNormalMatrix_mulVec, dotProduct_slMomentVec,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [slDesignMatrix_mulVec_apply xb c s, mul_sub]
  rw [slBoundaryFitError_def, slBoundaryFitError_def, hlin, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [slMonomialEval_add, slDesignMatrix_mulVec_apply]; ring

/-- Variational normal-equation equivalence: `c` globally minimizes `slBoundaryFitError xb qb`
if and only if `slNormalMatrix xb *ᵥ c = slMomentVec xb qb`. -/
theorem slBoundaryFitError_le_forall_iff {P : ℕ} (xb qb : Fin (P + 3) → ℝ) (c : Fin (P + 1) → ℝ) :
    (∀ d : Fin (P + 1) → ℝ, slBoundaryFitError xb qb c ≤ slBoundaryFitError xb qb d) ↔
      slNormalMatrix xb *ᵥ c = slMomentVec xb qb := by
  constructor
  · intro hmin
    let r : Fin (P + 1) → ℝ := slNormalMatrix xb *ᵥ c - slMomentVec xb qb
    let R : ℝ := dotProduct r r
    let S : ℝ := ∑ s : Fin (P + 3), ((slDesignMatrix xb *ᵥ r) s) ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS1_pos : 0 < S + 1 := by linarith
    let t : ℝ := R / (S + 1)
    have hineq := hmin (c + (-t) • r); rw [slBoundaryFitError_add] at hineq
    have hdot : dotProduct ((-t) • r) r = -t * R := by
      simp [dotProduct, R, mul_assoc, Finset.mul_sum]
    have hquad : (∑ s : Fin (P + 3), ((slDesignMatrix xb *ᵥ ((-t) • r)) s) ^ 2) = t ^ 2 * S := by
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, S, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    change slBoundaryFitError xb qb c ≤ slBoundaryFitError xb qb c + 2 * dotProduct ((-t) • r) r +
      ∑ s : Fin (P + 3), ((slDesignMatrix xb *ᵥ ((-t) • r)) s) ^ 2 at hineq
    rw [hdot, hquad] at hineq
    have hcomb : 0 ≤ -2 * t * R + t ^ 2 * S := by linarith
    have hfrac : -2 * t * R + t ^ 2 * S = -(R ^ 2 * (S + 2)) / (S + 1) ^ 2 := by
      dsimp [t]; field_simp [hS1_pos.ne']; ring
    rw [hfrac, le_div_iff₀ (sq_pos_of_pos hS1_pos), zero_mul] at hcomb
    have hR0 : R = 0 := by nlinarith [sq_nonneg R]
    have hr_zero : ∀ m : Fin (P + 1), r m = 0 := fun m ↦ by
      have hsum : ∑ k : Fin (P + 1), (r k) ^ 2 = 0 := by simpa only [R, dotProduct, sq] using hR0
      have hm_le : (r m) ^ 2 ≤ 0 := hsum ▸
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      exact sq_eq_zero_iff.mp (le_antisymm hm_le (sq_nonneg _))
    exact sub_eq_zero.mp (funext hr_zero)
  · intro hnorm d; have h := slBoundaryFitError_add xb qb c (d - c)
    rw [add_sub_cancel, hnorm, sub_self, dotProduct_zero, mul_zero, add_zero] at h
    rw [h]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For injective `xi`, `slDesignMatrix (slExtendedNodes xLeft xi xRight)` has trivial kernel. -/
theorem mulVec_injective_slDesignMatrix {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) :
    Function.Injective (slDesignMatrix (slExtendedNodes xLeft xi xRight)).mulVec := by
  intro c₁ c₂ hc
  have hpoly : slPolyOfCoeffs (c₁ - c₂) = 0 := by
    have hdeg : (slPolyOfCoeffs (c₁ - c₂)).degree <
        ↑(Finset.univ : Finset (Fin (P + 1))).card := by simpa using degree_slPolyOfCoeffs_lt _
    rw [Lagrange.eq_interpolate hxi.injOn hdeg]
    have hval : (fun m : Fin (P + 1) ↦ (slPolyOfCoeffs (c₁ - c₂)).eval (xi m)) = 0 := by
      ext m; have hs := congrFun hc (slInteriorIdx m)
      simp only [slDesignMatrix_mulVec_apply, slExtendedNodes_interior] at hs
      rw [eval_slPolyOfCoeffs, slMonomialEval_sub, hs, sub_self, Pi.zero_apply]
    rw [hval, map_zero]
  ext m; have hm := congrArg (fun p : Polynomial ℝ ↦ p.coeff (m : ℕ)) hpoly
  simp only [coeff_slPolyOfCoeffs, Polynomial.coeff_zero, Pi.sub_apply] at hm
  exact sub_eq_zero.mp hm

/-- Positive definiteness of `slNormalMatrix (slExtendedNodes xLeft xi xRight)` when `xi` is
injective. -/
theorem posDef_slNormalMatrix {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) :
    Matrix.PosDef (slNormalMatrix (slExtendedNodes xLeft xi xRight)) := by
  let xb := slExtendedNodes xLeft xi xRight
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_slNormalMatrix xb, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_slNormalMatrix_mulVec]
  have hAv_ne : slDesignMatrix xb *ᵥ v ≠ 0 := fun h0 ↦
    hv (mulVec_injective_slDesignMatrix xLeft hxi xRight (h0.trans (Matrix.mulVec_zero _).symm))
  have hex : ∃ s : Fin (P + 3), (slDesignMatrix xb *ᵥ v) s ≠ 0 := by
    by_contra hall; push Not at hall; exact hAv_ne (funext hall)
  obtain ⟨s₀, hs₀⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hs₀)
    (Finset.single_le_sum (fun s _ ↦ mul_self_nonneg _) (Finset.mem_univ s₀))

/-- Nonsingularity (`IsUnit`) of `slNormalMatrix (slExtendedNodes xLeft xi xRight)` for injective
`xi`. -/
theorem isUnit_slNormalMatrix {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) :
    IsUnit (slNormalMatrix (slExtendedNodes xLeft xi xRight)) :=
  (posDef_slNormalMatrix xLeft hxi xRight).isUnit
/-- For injective `xi`, `slLeastSquaresCoeffs` solves the normal system. -/
theorem slNormalMatrix_mulVec_slLeastSquaresCoeffs {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) :
    slNormalMatrix (slExtendedNodes xLeft xi xRight) *ᵥ
        slLeastSquaresCoeffs (slExtendedNodes xLeft xi xRight) qb =
      slMomentVec (slExtendedNodes xLeft xi xRight) qb := by
  rw [slLeastSquaresCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_slNormalMatrix xLeft hxi xRight)), Matrix.one_mulVec]
/-- For injective `xi`, `slLeastSquaresCoeffs` globally minimizes `slBoundaryFitError`. -/
theorem slBoundaryFitError_slLeastSquaresCoeffs_le {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) (d : Fin (P + 1) → ℝ) :
    slBoundaryFitError (slExtendedNodes xLeft xi xRight) qb
        (slLeastSquaresCoeffs (slExtendedNodes xLeft xi xRight) qb) ≤
      slBoundaryFitError (slExtendedNodes xLeft xi xRight) qb d :=
  (slBoundaryFitError_le_forall_iff _ qb _).mpr
    (slNormalMatrix_mulVec_slLeastSquaresCoeffs xLeft hxi xRight qb) d
/-- Any global minimizer of `slBoundaryFitError` on `slExtendedNodes xLeft xi xRight` (`xi`
injective) equals `slLeastSquaresCoeffs`. -/
theorem eq_slLeastSquaresCoeffs_of_min {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) {c : Fin (P + 1) → ℝ}
    (hc : ∀ d : Fin (P + 1) → ℝ,
      slBoundaryFitError (slExtendedNodes xLeft xi xRight) qb c ≤
        slBoundaryFitError (slExtendedNodes xLeft xi xRight) qb d) :
    c = slLeastSquaresCoeffs (slExtendedNodes xLeft xi xRight) qb :=
  (posDef_slNormalMatrix xLeft hxi xRight).mulVec_injective <|
    ((slBoundaryFitError_le_forall_iff _ qb c).mp hc).trans
      (slNormalMatrix_mulVec_slLeastSquaresCoeffs xLeft hxi xRight qb).symm
/-- Unique existence of the least-squares monomial coefficient vector minimizing
`slBoundaryFitError` on `slExtendedNodes xLeft xi xRight` when `xi` is injective. -/
theorem existsUnique_slBoundaryFitError_min {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) :
    ∃! c : Fin (P + 1) → ℝ, ∀ d : Fin (P + 1) → ℝ,
      slBoundaryFitError (slExtendedNodes xLeft xi xRight) qb c ≤
        slBoundaryFitError (slExtendedNodes xLeft xi xRight) qb d :=
  ⟨slLeastSquaresCoeffs (slExtendedNodes xLeft xi xRight) qb,
    slBoundaryFitError_slLeastSquaresCoeffs_le xLeft hxi xRight qb,
    fun _ hc ↦ eq_slLeastSquaresCoeffs_of_min xLeft hxi xRight qb hc⟩

/-- For injective `xi`, `slLeastSquaresPoly` satisfies `IsSLPolyLeastSquares`. -/
theorem isSLPolyLeastSquares_slLeastSquaresPoly {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) :
    IsSLPolyLeastSquares (slExtendedNodes xLeft xi xRight) qb
      (slLeastSquaresPoly (slExtendedNodes xLeft xi xRight) qb) := by
  let xb := slExtendedNodes xLeft xi xRight
  refine ⟨degree_slLeastSquaresPoly_lt xb qb, fun q hq ↦ ?_⟩
  let d : Fin (P + 1) → ℝ := fun m ↦ q.coeff (m : ℕ)
  have hq_sum : (∑ s : Fin (P + 3), (qb s - q.eval (xb s)) ^ 2) = slBoundaryFitError xb qb d := by
    rw [← slPolyOfCoeffs_coeff hq]; simp only [eval_slPolyOfCoeffs, slBoundaryFitError_def]; rfl
  have hp_sum : (∑ s : Fin (P + 3), (qb s - (slLeastSquaresPoly xb qb).eval (xb s)) ^ 2) =
      slBoundaryFitError xb qb (slLeastSquaresCoeffs xb qb) := by
    simp only [eval_slLeastSquaresPoly, slBoundaryFitError_def]
  rw [hp_sum, hq_sum]; exact slBoundaryFitError_slLeastSquaresCoeffs_le xLeft hxi xRight qb d
/-- Uniqueness of `IsSLPolyLeastSquares` on `slExtendedNodes xLeft xi xRight` (`xi` injective). -/
theorem eq_slLeastSquaresPoly_of_isSLPolyLeastSquares {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) {p : Polynomial ℝ}
    (hp : IsSLPolyLeastSquares (slExtendedNodes xLeft xi xRight) qb p) :
    p = slLeastSquaresPoly (slExtendedNodes xLeft xi xRight) qb := by
  let xb := slExtendedNodes xLeft xi xRight
  let c : Fin (P + 1) → ℝ := fun m ↦ p.coeff (m : ℕ)
  have hp_eq : slPolyOfCoeffs c = p := slPolyOfCoeffs_coeff hp.1
  have hc_min : ∀ d : Fin (P + 1) → ℝ,
      slBoundaryFitError xb qb c ≤ slBoundaryFitError xb qb d := fun d ↦ by
    have hineq := hp.2 (slPolyOfCoeffs d) (degree_slPolyOfCoeffs_lt d)
    rw [← hp_eq] at hineq; simpa only [eval_slPolyOfCoeffs, slBoundaryFitError_def] using hineq
  rw [← hp_eq, eq_slLeastSquaresCoeffs_of_min xLeft hxi xRight qb hc_min, slLeastSquaresPoly_def]
/-- Unique existence of `p` satisfying `IsSLPolyLeastSquares` when `xi` is injective. -/
theorem existsUnique_isSLPolyLeastSquares {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) (qb : Fin (P + 3) → ℝ) :
    ∃! p : Polynomial ℝ, IsSLPolyLeastSquares (slExtendedNodes xLeft xi xRight) qb p :=
  ⟨slLeastSquaresPoly (slExtendedNodes xLeft xi xRight) qb,
    isSLPolyLeastSquares_slLeastSquaresPoly xLeft hxi xRight qb,
    fun _ hp ↦ eq_slLeastSquaresPoly_of_isSLPolyLeastSquares xLeft hxi xRight qb hp⟩

/-- Exact zero-residual polynomial reproduction: when `qb` samples `p` of degree `< P + 1` on
`slExtendedNodes xLeft xi xRight` (`xi` injective), `slLeastSquaresPoly` recovers `p`. -/
theorem slLeastSquaresPoly_poly_eval {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) {p : Polynomial ℝ} (hp : p.degree < ↑(P + 1)) :
    slLeastSquaresPoly (slExtendedNodes xLeft xi xRight)
        (fun s ↦ p.eval (slExtendedNodes xLeft xi xRight s)) = p := by
  refine (eq_slLeastSquaresPoly_of_isSLPolyLeastSquares xLeft hxi xRight _ ?_).symm
  refine ⟨hp, fun q _ ↦ ?_⟩
  have hzero : (∑ s : Fin (P + 3),
      (p.eval (slExtendedNodes xLeft xi xRight s) -
        p.eval (slExtendedNodes xLeft xi xRight s)) ^ 2) = 0 := by simp
  rw [hzero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Exact zero-residual monomial coefficient recovery for `p` of degree `< P + 1`. -/
theorem slLeastSquaresCoeffs_poly_eval {P : ℕ} (xLeft : ℝ) {xi : Fin (P + 1) → ℝ}
    (hxi : Function.Injective xi) (xRight : ℝ) {p : Polynomial ℝ} (hp : p.degree < ↑(P + 1))
    (m : Fin (P + 1)) :
    slLeastSquaresCoeffs (slExtendedNodes xLeft xi xRight)
        (fun s ↦ p.eval (slExtendedNodes xLeft xi xRight s)) m =
      p.coeff (m : ℕ) := by
  rw [← coeff_slLeastSquaresPoly, slLeastSquaresPoly_poly_eval xLeft hxi xRight hp]

end LeastSquaresUpdate

end Papers.arxiv_2212_11407

end
