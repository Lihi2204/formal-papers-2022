module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GeometricGrid
public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredUniformStencil

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonuniform Staggered-Grid Inconsistency and High-Order Vandermonde Operators (`arXiv:2212.00356`)

Formalizes the spatial finite-difference operators on nonuniform staggered grids for 3D CSEM
modelling:

1. **Conventional 2nd-order staggered inconsistency**: exact quadratic error `(a₂ / 4) * (hR - hL)`
   for `convStaggeredBackwardDiff` and `O(Δx)` truncation error on geometrically stretched grids
   (`convStaggeredBackwardDiff_geomGrid_quad_error`,
   `convStaggeredBackwardDiff_geomGrid_eq_a2_mul_midpoint_offset`).
2. **High-order Vandermonde interpolation and derivative operators**: 1D and 3D tensor-product
   interpolants (`nonuniformInterpOp`, `nonuniformInterpOp3D`) and first-derivative operators
   (`nonuniformFirstDerivOp`), polynomial exactness, coincident-node reduction, uniform odd-square
   staggered weights (`L = 1, 2, 3`), and `O(Δx^{2L})` accuracy.

## Main declarations

* `Papers.arxiv_2212_00356.convStaggeredBackwardDiff`,
  `Papers.arxiv_2212_00356.convStaggeredBackwardDiff_quad_error`,
  `Papers.arxiv_2212_00356.convStaggeredBackwardDiff_uniform_quad_exact`,
  `Papers.arxiv_2212_00356.convStaggeredBackwardDiff_geomGrid_quad_error`,
  `Papers.arxiv_2212_00356.convStaggeredBackwardDiff_geomGrid_eq_a2_mul_midpoint_offset`,
  `Papers.arxiv_2212_00356.convStaggeredBackwardDiff_geomGrid_quad_error_ne_zero`.
* `Papers.arxiv_2212_00356.nonuniformInterpOp`,
  `Papers.arxiv_2212_00356.nonuniformInterpOp3D`,
  `Papers.arxiv_2212_00356.nonuniformInterpOp3D_eq_iterated`,
  `Papers.arxiv_2212_00356.nonuniformInterpOp3D_at_node`,
  `Papers.arxiv_2212_00356.nonuniformInterpOp3D_separable_poly_exact`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp`,
  `Papers.arxiv_2212_00356.nonuniformInterpOp_poly_exact`,
  `Papers.arxiv_2212_00356.nonuniformInterpOp_at_node`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_poly_exact`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_quad_exact`,
  `Papers.arxiv_2212_00356.abs_nonuniformFirstDerivOp_sub_deriv_le`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_uniformStaggered_eq`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_uniformStaggered_one`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_uniformStaggered_two`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_uniformStaggered_three`,
  `Papers.arxiv_2212_00356.nonuniformFirstDerivOp_uniform_symm_order`.

## Source correspondence

Section 2 (Figure 1 midpoint misalignment inconsistency, lines 412–426), Section 2.1
(`\label{eq:amatrix}`–`\label{eq:dbet}`, 3D tensor-product interpolant lines 565–566), and
Appendix A of `HFD_CSEM_NUgrid.tex`
(`arXiv:2212.00356`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_00356

open NumericalAnalysis PaperLib.NumericalAnalysis
open scoped BigOperators Matrix Polynomial

/-! ### 1. Conventional 2nd-Order Staggered-Grid Inconsistency -/

section ConventionalStaggeredInconsistency

/-- Conventional 2-point staggered backward finite-difference approximation
`(f xCurr - f xPrev) / (xCurr - xPrev)` to `f'` on a nonuniform grid. -/
noncomputable def convStaggeredBackwardDiff (xPrev xCurr : ℝ) (f : ℝ → ℝ) : ℝ :=
  (f xCurr - f xPrev) / (xCurr - xPrev)

theorem convStaggeredBackwardDiff_def (xPrev xCurr : ℝ) (f : ℝ → ℝ) :
    convStaggeredBackwardDiff xPrev xCurr f = (f xCurr - f xPrev) / (xCurr - xPrev) := rfl

@[simp]
theorem convStaggeredBackwardDiff_const (xPrev xCurr c : ℝ) :
    convStaggeredBackwardDiff xPrev xCurr (fun _ ↦ c) = 0 := by simp [convStaggeredBackwardDiff_def]

/-- **Exact leading-order inconsistency on a nonuniform staggered grid**: for a quadratic
`f(x) = a₀ + a₁ (x - xNode) + (a₂ / 2) (x - xNode)^2` evaluated at staggered midpoints
`(xPrevNode + xNode) / 2` and `(xNode + xNextNode) / 2` with `hL = xNode - xPrevNode > 0` and
`hR = xNextNode - xNode > 0`, the 2-point derivative incurs exact error `(a₂ / 4) * (hR - hL)`. -/
theorem convStaggeredBackwardDiff_quad_error {xPrevNode xNode xNextNode a₀ a₁ a₂ : ℝ}
    (hhL : 0 < xNode - xPrevNode) (hhR : 0 < xNextNode - xNode) {f : ℝ → ℝ}
    (hf : ∀ x, f x = a₀ + a₁ * (x - xNode) + (a₂ / 2) * (x - xNode) ^ 2) :
    convStaggeredBackwardDiff ((xPrevNode + xNode) / 2) ((xNode + xNextNode) / 2) f - a₁ =
      (a₂ / 4) * ((xNextNode - xNode) - (xNode - xPrevNode)) := by
  have hden : (xNode + xNextNode) / 2 - (xPrevNode + xNode) / 2 ≠ 0 := by linarith
  rw [convStaggeredBackwardDiff_def, hf, hf, sub_eq_iff_eq_add, div_eq_iff hden]; ring

/-- On a uniform grid (`xNode - xPrevNode = xNextNode - xNode`), the quadratic truncation error of
`convStaggeredBackwardDiff` vanishes identically, yielding second-order accuracy. -/
theorem convStaggeredBackwardDiff_uniform_quad_exact {xPrevNode xNode xNextNode a₀ a₁ a₂ : ℝ}
    (hhL : 0 < xNode - xPrevNode) (hunif : xNode - xPrevNode = xNextNode - xNode) {f : ℝ → ℝ}
    (hf : ∀ x, f x = a₀ + a₁ * (x - xNode) + (a₂ / 2) * (x - xNode) ^ 2) :
    convStaggeredBackwardDiff ((xPrevNode + xNode) / 2) ((xNode + xNextNode) / 2) f - a₁ = 0 := by
  rw [convStaggeredBackwardDiff_quad_error hhL (by linarith) hf, hunif, sub_self, mul_zero]

/-- On a geometrically stretched grid (`hL = dx * r^k`, `hR = dx * r^(k+1)`), the quadratic
truncation error of `convStaggeredBackwardDiff` equals `(a₂ / 4) * dx * r^k * (r - 1)`. -/
theorem convStaggeredBackwardDiff_geomGrid_quad_error {x₀ dx r a₀ a₁ a₂ : ℝ}
    (hdx : 0 < dx) (hr : 0 < r) (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = a₀ + a₁ * (x - geomGridNode x₀ dx r (k + 1)) +
      (a₂ / 2) * (x - geomGridNode x₀ dx r (k + 1)) ^ 2) :
    convStaggeredBackwardDiff (geomStaggeredNode x₀ dx r k) (geomStaggeredNode x₀ dx r (k + 1)) f -
        a₁ = (a₂ / 4) * dx * r ^ k * (r - 1) := by
  have hhL : 0 < geomGridNode x₀ dx r (k + 1) - geomGridNode x₀ dx r k := by
    rw [geomGridNode_succ, add_sub_cancel_left]; exact geomGridSpacing_pos hdx hr k
  have hhR : 0 < geomGridNode x₀ dx r (k + 2) - geomGridNode x₀ dx r (k + 1) := by
    rw [geomGridNode_succ, add_sub_cancel_left]; exact geomGridSpacing_pos hdx hr (k + 1)
  rw [geomStaggeredNode_def x₀ dx r k, geomStaggeredNode_def x₀ dx r (k + 1),
    convStaggeredBackwardDiff_quad_error hhL hhR hf, geomGridNode_succ, geomGridNode_succ,
    add_sub_cancel_left, add_sub_cancel_left, geomGridSpacing_def, geomGridSpacing_def, pow_succ]
  ring

/-- The geometric-grid quadratic truncation error equals `a₂` times the midpoint misalignment
between `(x_{k+1/2} + x_{k+3/2}) / 2` and `x_{k+1}`. -/
theorem convStaggeredBackwardDiff_geomGrid_eq_a2_mul_midpoint_offset {x₀ dx r a₀ a₁ a₂ : ℝ}
    (hdx : 0 < dx) (hr : 0 < r) (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = a₀ + a₁ * (x - geomGridNode x₀ dx r (k + 1)) +
      (a₂ / 2) * (x - geomGridNode x₀ dx r (k + 1)) ^ 2) :
    convStaggeredBackwardDiff (geomStaggeredNode x₀ dx r k) (geomStaggeredNode x₀ dx r (k + 1)) f -
        a₁ = a₂ * ((geomStaggeredNode x₀ dx r k + geomStaggeredNode x₀ dx r (k + 1)) / 2 -
      geomGridNode x₀ dx r (k + 1)) := by
  rw [convStaggeredBackwardDiff_geomGrid_quad_error hdx hr k hf,
    midpoint_geomStaggered_sub_geomGridNode]; ring

/-- Whenever `dx > 0`, `r > 0`, `r ≠ 1`, and `a₂ ≠ 0`, the conventional 2-point staggered
derivative has strictly nonzero `O(dx)` truncation error on the geometric grid. -/
theorem convStaggeredBackwardDiff_geomGrid_quad_error_ne_zero {x₀ dx r a₀ a₁ a₂ : ℝ}
    (hdx : 0 < dx) (hr : 0 < r) (hr1 : r ≠ 1) (ha₂ : a₂ ≠ 0) (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = a₀ + a₁ * (x - geomGridNode x₀ dx r (k + 1)) +
      (a₂ / 2) * (x - geomGridNode x₀ dx r (k + 1)) ^ 2) :
    convStaggeredBackwardDiff (geomStaggeredNode x₀ dx r k) (geomStaggeredNode x₀ dx r (k + 1)) f -
        a₁ ≠ 0 := by
  rw [convStaggeredBackwardDiff_geomGrid_quad_error hdx hr k hf]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero ha₂ (by norm_num)) (ne_of_gt hdx))
    (pow_ne_zero k (ne_of_gt hr))) (sub_ne_zero.mpr hr1)

end ConventionalStaggeredInconsistency

/-! ### 2. High-Order Vandermonde Interpolation and Derivative Operators -/

section VandermondeOperators

/-- Nonuniform Vandermonde interpolation operator evaluating `f` at `x₀` from nodal samples on
`x : Fin n → ℝ` via the zeroth row of `(shiftedVandermonde x x₀)⁻¹`. -/
noncomputable def nonuniformInterpOp {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ) (hn : 0 < n) (f : ℝ → ℝ) :
    ℝ :=
  ∑ j : Fin n, vandermondeWeights x x₀ ⟨0, hn⟩ j * f (x j)

theorem nonuniformInterpOp_def {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ) (hn : 0 < n) (f : ℝ → ℝ) :
    nonuniformInterpOp x x₀ hn f = ∑ j : Fin n, vandermondeWeights x x₀ ⟨0, hn⟩ j * f (x j) := rfl

@[simp, grind =] theorem nonuniformInterpOp_zero {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ) (hn : 0 < n) :
    nonuniformInterpOp x x₀ hn (fun _ ↦ 0) = 0 := by simp [nonuniformInterpOp_def]

/-- Nonuniform Vandermonde first-derivative operator approximating `f'(x₀)` from nodal samples on
`x : Fin n → ℝ` via the first row of `(shiftedVandermonde x x₀)⁻¹`. -/
noncomputable def nonuniformFirstDerivOp {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ) (hn : 1 < n)
    (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin n, vandermondeWeights x x₀ ⟨1, hn⟩ j * f (x j)

theorem nonuniformFirstDerivOp_def {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ) (hn : 1 < n) (f : ℝ → ℝ) :
    nonuniformFirstDerivOp x x₀ hn f =
      ∑ j : Fin n, vandermondeWeights x x₀ ⟨1, hn⟩ j * f (x j) := rfl

@[simp, grind =] theorem nonuniformFirstDerivOp_zero {n : ℕ} (x : Fin n → ℝ) (x₀ : ℝ)
    (hn : 1 < n) : nonuniformFirstDerivOp x x₀ hn (fun _ ↦ 0) = 0 := by
  simp [nonuniformFirstDerivOp_def]

/-- Exactness of `nonuniformInterpOp` on every polynomial of degree `< n` over an injective
stencil `x : Fin n → ℝ`. -/
theorem nonuniformInterpOp_poly_exact {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (x₀ : ℝ) (hn : 0 < n) {p : Polynomial ℝ} (hp : p.degree < n) :
    nonuniformInterpOp x x₀ hn (fun t ↦ p.eval t) = p.eval x₀ := by
  have heq := vandermondeWeights_mulVec_eval_eq_hasseDeriv hx x₀ hp ⟨0, hn⟩
  simpa [nonuniformInterpOp_def, Matrix.mulVec, dotProduct, Polynomial.hasseDeriv_zero] using heq

/-- Node coincidence for `nonuniformInterpOp`: when `x₀ = x j₀` is a stencil node on an
injective stencil `x`, interpolation reduces to `f (x j₀)`. -/
theorem nonuniformInterpOp_at_node {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hn : 0 < n) (j₀ : Fin n) (f : ℝ → ℝ) :
    nonuniformInterpOp x (x j₀) hn f = f (x j₀) := by
  rw [nonuniformInterpOp_def]; simp_rw [vandermondeWeights_zero_at_node hx hn j₀]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro _ _ hj; simp [hj]
  · simp

/-- 3D tensor-product nonuniform Vandermonde interpolant constructed from three 1D interpolants
(Section 2.1, `HFD_CSEM_NUgrid.tex` lines 565–566). -/
noncomputable def nonuniformInterpOp3D {nx ny nz : ℕ}
    (xs : Fin nx → ℝ) (ys : Fin ny → ℝ) (zs : Fin nz → ℝ)
    (x₀ y₀ z₀ : ℝ) (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz)
    (f : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin nx, ∑ j : Fin ny, ∑ k : Fin nz,
    vandermondeWeights xs x₀ ⟨0, hnx⟩ i *
    vandermondeWeights ys y₀ ⟨0, hny⟩ j *
    vandermondeWeights zs z₀ ⟨0, hnz⟩ k * f (xs i, ys j, zs k)

theorem nonuniformInterpOp3D_def {nx ny nz : ℕ}
    (xs : Fin nx → ℝ) (ys : Fin ny → ℝ) (zs : Fin nz → ℝ)
    (x₀ y₀ z₀ : ℝ) (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz)
    (f : ℝ × ℝ × ℝ → ℝ) :
    nonuniformInterpOp3D xs ys zs x₀ y₀ z₀ hnx hny hnz f =
      ∑ i : Fin nx, ∑ j : Fin ny, ∑ k : Fin nz,
        vandermondeWeights xs x₀ ⟨0, hnx⟩ i *
        vandermondeWeights ys y₀ ⟨0, hny⟩ j *
        vandermondeWeights zs z₀ ⟨0, hnz⟩ k * f (xs i, ys j, zs k) := rfl

@[simp, grind =]
theorem nonuniformInterpOp3D_zero {nx ny nz : ℕ}
    (xs : Fin nx → ℝ) (ys : Fin ny → ℝ) (zs : Fin nz → ℝ)
    (x₀ y₀ z₀ : ℝ) (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz) :
    nonuniformInterpOp3D xs ys zs x₀ y₀ z₀ hnx hny hnz (fun _ ↦ 0) = 0 := by
  simp [nonuniformInterpOp3D_def]

/-- `nonuniformInterpOp3D` equals the iterated composition of the three 1D Vandermonde
interpolants. -/
theorem nonuniformInterpOp3D_eq_iterated {nx ny nz : ℕ}
    (xs : Fin nx → ℝ) (ys : Fin ny → ℝ) (zs : Fin nz → ℝ)
    (x₀ y₀ z₀ : ℝ) (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz)
    (f : ℝ × ℝ × ℝ → ℝ) :
    nonuniformInterpOp3D xs ys zs x₀ y₀ z₀ hnx hny hnz f =
      nonuniformInterpOp xs x₀ hnx (fun x ↦
        nonuniformInterpOp ys y₀ hny (fun y ↦
          nonuniformInterpOp zs z₀ hnz (fun z ↦ f (x, y, z)))) := by
  simp only [nonuniformInterpOp3D_def, nonuniformInterpOp_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- 3D node coincidence: when `(x₀, y₀, z₀) = (xs i₀, ys j₀, zs k₀)` is a grid node on injective
stencils, `nonuniformInterpOp3D` returns `f (xs i₀, ys j₀, zs k₀)` exactly. -/
theorem nonuniformInterpOp3D_at_node {nx ny nz : ℕ}
    {xs : Fin nx → ℝ} {ys : Fin ny → ℝ} {zs : Fin nz → ℝ}
    (hxs : Function.Injective xs) (hys : Function.Injective ys) (hzs : Function.Injective zs)
    (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz)
    (i₀ : Fin nx) (j₀ : Fin ny) (k₀ : Fin nz) (f : ℝ × ℝ × ℝ → ℝ) :
    nonuniformInterpOp3D xs ys zs (xs i₀) (ys j₀) (zs k₀) hnx hny hnz f =
      f (xs i₀, ys j₀, zs k₀) := by
  rw [nonuniformInterpOp3D_eq_iterated, nonuniformInterpOp_at_node hxs hnx i₀,
    nonuniformInterpOp_at_node hys hny j₀, nonuniformInterpOp_at_node hzs hnz k₀]

/-- Exactness of `nonuniformInterpOp3D` on every separable trivariate polynomial
`p(x) q(y) r(z)` with `deg p < nx`, `deg q < ny`, `deg r < nz`. -/
theorem nonuniformInterpOp3D_separable_poly_exact {nx ny nz : ℕ}
    {xs : Fin nx → ℝ} {ys : Fin ny → ℝ} {zs : Fin nz → ℝ}
    (hxs : Function.Injective xs) (hys : Function.Injective ys) (hzs : Function.Injective zs)
    (x₀ y₀ z₀ : ℝ) (hnx : 0 < nx) (hny : 0 < ny) (hnz : 0 < nz)
    {p q r : Polynomial ℝ} (hp : p.degree < nx) (hq : q.degree < ny) (hr : r.degree < nz) :
    nonuniformInterpOp3D xs ys zs x₀ y₀ z₀ hnx hny hnz
        (fun pt ↦ p.eval pt.1 * q.eval pt.2.1 * r.eval pt.2.2) =
      p.eval x₀ * q.eval y₀ * r.eval z₀ := by
  rw [nonuniformInterpOp3D_eq_iterated]
  have hz : ∀ x y : ℝ,
      nonuniformInterpOp zs z₀ hnz (fun z ↦ p.eval x * q.eval y * r.eval z) =
        p.eval x * q.eval y * r.eval z₀ := fun x y ↦ by
    have hmul : nonuniformInterpOp zs z₀ hnz (fun z ↦ p.eval x * q.eval y * r.eval z) =
        (p.eval x * q.eval y) * nonuniformInterpOp zs z₀ hnz (fun z ↦ r.eval z) := by
      simp only [nonuniformInterpOp_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, nonuniformInterpOp_poly_exact hzs z₀ hnz hr]
  simp_rw [hz]
  have hy : ∀ x : ℝ,
      nonuniformInterpOp ys y₀ hny (fun y ↦ p.eval x * q.eval y * r.eval z₀) =
        p.eval x * q.eval y₀ * r.eval z₀ := fun x ↦ by
    have hmul : nonuniformInterpOp ys y₀ hny (fun y ↦ p.eval x * q.eval y * r.eval z₀) =
        (p.eval x * r.eval z₀) * nonuniformInterpOp ys y₀ hny (fun y ↦ q.eval y) := by
      simp only [nonuniformInterpOp_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, nonuniformInterpOp_poly_exact hys y₀ hny hq]
    ring
  simp_rw [hy]
  have hx : nonuniformInterpOp xs x₀ hnx (fun x ↦ p.eval x * q.eval y₀ * r.eval z₀) =
      (q.eval y₀ * r.eval z₀) * nonuniformInterpOp xs x₀ hnx (fun x ↦ p.eval x) := by
    simp only [nonuniformInterpOp_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hx, nonuniformInterpOp_poly_exact hxs x₀ hnx hp]
  ring

/-- Exactness of `nonuniformFirstDerivOp` on every polynomial of degree `< n` over an injective
stencil `x : Fin n → ℝ` (degree `≤ 2 * L - 1` on `2L` staggered nodes). -/
theorem nonuniformFirstDerivOp_poly_exact {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (x₀ : ℝ) (hn : 1 < n) {p : Polynomial ℝ} (hp : p.degree < n) :
    nonuniformFirstDerivOp x x₀ hn (fun t ↦ p.eval t) = (Polynomial.derivative p).eval x₀ := by
  have heq := vandermondeWeights_mulVec_eval_eq_deriv hx x₀ hp ⟨1, hn⟩
  simpa [nonuniformFirstDerivOp_def, Matrix.mulVec, dotProduct] using heq

/-- Resolution of the 2nd-order staggered-grid quadratic inconsistency: on any injective stencil
with `3 ≤ n` (in particular `2L` nodes for `L ≥ 2`), `nonuniformFirstDerivOp` differentiates
every quadratic polynomial with zero error. -/
theorem nonuniformFirstDerivOp_quad_exact {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hn : 3 ≤ n) (x₀ a₀ a₁ a₂ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t, f t = a₀ + a₁ * (t - x₀) + (a₂ / 2) * (t - x₀) ^ 2) :
    nonuniformFirstDerivOp x x₀ (by omega) f = a₁ := by
  let q : Polynomial ℝ := Polynomial.C a₀ + Polynomial.C a₁ * (Polynomial.X - Polynomial.C x₀) +
    Polynomial.C (a₂ / 2) * (Polynomial.X - Polynomial.C x₀) ^ 2
  have h0 : (Polynomial.C a₀ : ℝ[X]).degree < (3 : ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have h1 : (Polynomial.C a₁ * (Polynomial.X - Polynomial.C x₀) : ℝ[X]).degree < (3 : ℕ) :=
    (Polynomial.degree_mul_le _ _).trans_lt (by
      rw [Polynomial.degree_X_sub_C]
      exact (add_le_add (Polynomial.degree_C_le (a := a₁)) le_rfl).trans_lt
        (by decide : (0 : WithBot ℕ) + 1 < (3 : ℕ)))
  have h2 :
      (Polynomial.C (a₂ / 2) * (Polynomial.X - Polynomial.C x₀) ^ 2 : ℝ[X]).degree < (3 : ℕ) :=
    (Polynomial.degree_mul_le _ _).trans_lt (by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      exact (add_le_add (Polynomial.degree_C_le (a := a₂ / 2)) le_rfl).trans_lt
        (by decide : (0 : WithBot ℕ) + (2 : ℕ) < (3 : ℕ)))
  have hdeg : q.degree < n := lt_of_lt_of_le ((Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt h0 h1)) h2))
    (WithBot.coe_le_coe.mpr hn)
  have hfun : f = fun t ↦ q.eval t := by ext t; rw [hf t]; simp [q]
  have hderiv : (Polynomial.derivative q).eval x₀ = a₁ := by simp [q, pow_two]
  rw [hfun, nonuniformFirstDerivOp_poly_exact hx x₀ (by omega) hdeg, hderiv]

/-- General analytic local truncation error bound for `nonuniformFirstDerivOp` on any injective
`n`-node stencil (`1 < n`) in `[a, b]` for `f ∈ C^n(ℝ)`. -/
theorem abs_nonuniformFirstDerivOp_sub_deriv_le {n : ℕ} (hn : 1 < n)
    {x : Fin n → ℝ} (hx : Function.Injective x) {x₀ a b M : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx_mem : ∀ j : Fin n, x j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv n f t| ≤ M) :
    |nonuniformFirstDerivOp x x₀ hn f - deriv f x₀| ≤
      (M / n.factorial) * ∑ j : Fin n, |vandermondeWeights x x₀ ⟨1, hn⟩ j| * |x j - x₀| ^ n := by
  have hbound := abs_vandermonde_deriv_sub_iteratedDeriv_le (by omega) hx hx₀ hx_mem hf hM ⟨1, hn⟩
  simpa [nonuniformFirstDerivOp_def, iteratedDeriv_one] using hbound

private theorem sum_fin_two_mul_pair {M : Type*} [AddCommMonoid M] (L : ℕ)
    (g : Fin (2 * L) → M) :
    (∑ j : Fin (2 * L), g j) =
      ∑ r : Fin L, (g ⟨L - 1 - r.val, by omega⟩ + g ⟨L + r.val, by omega⟩) := by
  let e : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
    { toFun := Sum.elim (fun r ↦ ⟨L - 1 - r.val, by omega⟩) (fun r ↦ ⟨L + r.val, by omega⟩)
      invFun := fun j ↦ if h : j.val < L then Sum.inl ⟨L - 1 - j.val, by omega⟩
        else Sum.inr ⟨j.val - L, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl r =>
          have hlt : L - 1 - r.val < L := by omega
          simp only [Sum.elim_inl, hlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        | inr r =>
          have hnot : ¬ (L + r.val < L) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ by
        by_cases hj : j.val < L
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
        · simp only [hj, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun s ↦ g (e s)) g (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]; rfl

/-- Equivalence on a uniform `2L`-node staggered grid centered at `x₀`: `nonuniformFirstDerivOp`
reduces directly to the symmetric sum over `staggeredUniformWeights L hL`. -/
theorem nonuniformFirstDerivOp_uniformStaggered_eq {L : ℕ} (hL : 0 < L)
    (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (f : ℝ → ℝ) :
    nonuniformFirstDerivOp (fun j ↦ x₀ + uniformStaggeredNodes L Δx j) x₀ (by omega) f =
      ∑ i : Fin L, (staggeredUniformWeights L hL i / (((2 * i.val + 1 : ℕ) : ℝ) * Δx)) *
        (f (x₀ + uniformStaggeredNodes L Δx ⟨L + i.val, by omega⟩) -
          f (x₀ + uniformStaggeredNodes L Δx ⟨L - 1 - i.val, by omega⟩)) := by
  have hshift : vandermondeWeights (fun j ↦ x₀ + uniformStaggeredNodes L Δx j) x₀ =
      vandermondeWeights (uniformStaggeredNodes L Δx) 0 := by
    simpa [add_comm] using vandermondeWeights_add_const (uniformStaggeredNodes L Δx) 0 x₀
  rw [nonuniformFirstDerivOp_def, hshift, sum_fin_two_mul_pair]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hpos, hneg⟩ := vandermondeWeights_uniformStaggered_eq (K := ℝ) L hL hΔx i
  rw [hpos, hneg]; ring

private lemma uniformStaggered_pos_node_eq (L : ℕ) (x₀ Δx : ℝ) (i : Fin L) :
    x₀ + uniformStaggeredNodes L Δx ⟨L + i.val, by omega⟩ =
      x₀ + (((2 * i.val + 1 : ℕ) : ℝ) * Δx) / 2 := by rw [uniformStaggeredNodes_pos]; ring

private lemma uniformStaggered_neg_node_eq (L : ℕ) (x₀ Δx : ℝ) (i : Fin L) :
    x₀ + uniformStaggeredNodes L Δx ⟨L - 1 - i.val, by omega⟩ =
      x₀ - (((2 * i.val + 1 : ℕ) : ℝ) * Δx) / 2 := by rw [uniformStaggeredNodes_neg]; ring

/-- Recovery of the 2nd-order (`L = 1`) uniform staggered stencil weight `1 / Δx`. -/
theorem nonuniformFirstDerivOp_uniformStaggered_one (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (f : ℝ → ℝ) :
    nonuniformFirstDerivOp (fun j ↦ x₀ + uniformStaggeredNodes 1 Δx j) x₀ (by omega) f =
      (f (x₀ + Δx / 2) - f (x₀ - Δx / 2)) / Δx := by
  rw [nonuniformFirstDerivOp_uniformStaggered_eq (by decide) x₀ hΔx f, Fin.sum_univ_one,
    uniformStaggered_pos_node_eq, uniformStaggered_neg_node_eq, staggeredUniformWeights_one]
  simp only [Fin.val_zero, mul_zero, zero_add, Nat.cast_one, one_mul]; ring

/-- Recovery of the 4th-order (`L = 2`) uniform staggered stencil weights `9 / (8 Δx)` and
`-1 / (24 Δx)`. -/
theorem nonuniformFirstDerivOp_uniformStaggered_two (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (f : ℝ → ℝ) :
    nonuniformFirstDerivOp (fun j ↦ x₀ + uniformStaggeredNodes 2 Δx j) x₀ (by omega) f =
      (9 / (8 * Δx)) * (f (x₀ + Δx / 2) - f (x₀ - Δx / 2)) -
        (1 / (24 * Δx)) * (f (x₀ + 3 * Δx / 2) - f (x₀ - 3 * Δx / 2)) := by
  rw [nonuniformFirstDerivOp_uniformStaggered_eq (by decide) x₀ hΔx f, Fin.sum_univ_two]
  obtain ⟨hb0, hb1⟩ := staggeredUniformWeights_two (K := ℝ)
  simp_rw [uniformStaggered_pos_node_eq, uniformStaggered_neg_node_eq]
  rw [hb0, hb1]; simp only [Fin.val_zero, Fin.val_one]; norm_num; ring

/-- Recovery of the 6th-order (`L = 3`) uniform staggered stencil weights `75 / (64 Δx)`,
`-25 / (384 Δx)`, and `3 / (640 Δx)`. -/
theorem nonuniformFirstDerivOp_uniformStaggered_three (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (f : ℝ → ℝ) :
    nonuniformFirstDerivOp (fun j ↦ x₀ + uniformStaggeredNodes 3 Δx j) x₀ (by omega) f =
      (75 / (64 * Δx)) * (f (x₀ + Δx / 2) - f (x₀ - Δx / 2)) -
        (25 / (384 * Δx)) * (f (x₀ + 3 * Δx / 2) - f (x₀ - 3 * Δx / 2)) +
        (3 / (640 * Δx)) * (f (x₀ + 5 * Δx / 2) - f (x₀ - 5 * Δx / 2)) := by
  rw [nonuniformFirstDerivOp_uniformStaggered_eq (by decide) x₀ hΔx f, Fin.sum_univ_three]
  obtain ⟨hb0, hb1, hb2⟩ := staggeredUniformWeights_three (K := ℝ)
  simp_rw [uniformStaggered_pos_node_eq, uniformStaggered_neg_node_eq]
  rw [hb0, hb1, hb2]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring

private lemma uniformStaggeredNodes_scale (L : ℕ) (Δx : ℝ) (j : Fin (2 * L)) :
    Δx * uniformStaggeredNodes L 1 j = uniformStaggeredNodes L Δx j := by
  rw [uniformStaggeredNodes_apply, uniformStaggeredNodes_apply]; split_ifs <;> ring

/-- **Order `O(Δx^{2L})` superconvergence on a `2L`-node uniform staggered grid**: for `0 < L`,
`0 < Δx`, and `f ∈ C^{2L + 1}(ℝ)` with `|iteratedDeriv (2L + 1) f| ≤ M` on `[a, b]`,
`nonuniformFirstDerivOp` achieves `2L`-th order local truncation accuracy. -/
theorem nonuniformFirstDerivOp_uniform_symm_order {L : ℕ} (hL : 0 < L)
    {x₀ Δx a b M : ℝ} (hΔx : 0 < Δx) (hx₀ : x₀ ∈ Set.Icc a b)
    (hx_mem : ∀ j : Fin (2 * L), x₀ + uniformStaggeredNodes L Δx j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * L + 1) f)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (2 * L + 1) f t| ≤ M) :
    |nonuniformFirstDerivOp (fun j ↦ x₀ + uniformStaggeredNodes L Δx j) x₀ (by omega) f -
        deriv f x₀| ≤
      (M / (2 * L + 1).factorial) *
        (∑ j : Fin (2 * L),
          |vandermondeWeights (uniformStaggeredNodes L 1) 0 ⟨1, by omega⟩ j| *
            |uniformStaggeredNodes L 1 j| ^ (2 * L + 1)) * Δx ^ (2 * L) := by
  have hx_pt : ∀ j : Fin (2 * L),
      x₀ + Δx * uniformStaggeredNodes L 1 j = x₀ + uniformStaggeredNodes L Δx j :=
    fun j ↦ by rw [uniformStaggeredNodes_scale]
  have hsymm := abs_vandermonde_firstDeriv_symm_scaled_le hL
    (uniformStaggeredNodes_injective L one_ne_zero) (uniformStaggeredNodes_rev L 1)
    hΔx hx₀ (fun j ↦ (hx_pt j).symm ▸ hx_mem j) hf hM
  simp_rw [hx_pt] at hsymm; rw [nonuniformFirstDerivOp_def]; exact hsymm

end VandermondeOperators

end Papers.arxiv_2212_00356
