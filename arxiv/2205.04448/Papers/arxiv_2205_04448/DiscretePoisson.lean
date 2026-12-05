/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.GaussRadauProjection
public import Papers.arxiv_2205_04448.ContinuousModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vector DG Space and Exact Spherical Discrete Poisson Solver

This module formalizes §3.1–§3.2 of Zhang, Xing, and Endeve, *Energy conserving and well-balanced
discontinuous Galerkin methods for the Euler–Poisson equations in spherical symmetry*,
`arXiv:2205.04448` (staged 2022-05-09 snapshot; `mnras_body.tex`):
1. **Vector DG space, Gauss–Radau data, and `r^2`-weighted Riesz solver (§3.1)**:
   `IsVectorBrokenPoly`, `evalVectorCell`, `vectorLeftTrace`, `vectorRightTrace`,
   `evalVectorBrokenPoly`, `vectorGaussRadauProj` (`eq:initial`, `eq:ue`), `solveCellRieszRSq`.
2. **Exact spherical discrete Poisson solver (§3.2, `eq:DG-poisson`–`eq:integral-poisson2`,
   `eq:prop-ef-1`, `eq:prop-ef-3`)**: `ValidRadialPoissonBC`, `discreteGravFlux`,
   `discretePotentialDeriv`, `discretePotential`, recursions (`eq:DG-poisson3`, `eq:DG-poisson4`),
   polynomial-plus-`r^{-2}` expansion (`poissonPolyCoeff`, `poissonInvSqCoeff`), continuity,
   piecewise Poisson identity, linearity, and bilinear Green / reciprocity identity.

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* **§3.1**: `IsVectorBrokenPoly`, `evalVectorCell`, `vectorLeftTrace`, `vectorRightTrace`,
  `evalVectorBrokenPoly`, `vectorGaussRadauProj`, `solveCellRieszRSq`, and associated lemmas.
* **§3.2**: `ValidRadialPoissonBC`, `discreteGravFlux`, `discretePotentialDeriv`,
  `discretePotential`, `poissonPolyCoeff`, `poissonInvSqCoeff`,
  `discretePotentialDeriv_eq_poly_zero_cell`, `discretePotentialDeriv_eq_poly_add_inv_sq`,
  `discretePotential_eq_antideriv`, `continuousOn_discretePotentialDeriv`,
  `continuousOn_discretePotential`, `hasDerivAt_discretePotential`,
  `satisfiesSphericalPoisson_discretePotential`, `discretePotential_green_cell`,
  `discretePotential_green_global`, `discretePotential_green_global_zero_bc`.

## Source correspondence

* §3.1 (`eq:initial`) & §3.4.2 (`eq:ue`): `IsVectorBrokenPoly`, `vectorGaussRadauProj`.
* §3.2 (`eq:DG-poisson`–`eq:integral-poisson2`) & §3.5.2 (`eq:prop-ef-1`, `eq:prop-ef-3`):
  `ValidRadialPoissonBC`, `discreteGravFlux`, `discretePotentialDeriv`, `discretePotential`,
  `poissonPolyCoeff`, `poissonInvSqCoeff`, `satisfiesSphericalPoisson_discretePotential`,
  `discretePotential_green_cell`, `discretePotential_green_global`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

private lemma integral_pow_eq (m : ℕ) (a b : ℝ) :
    (∫ τ in a..b, τ ^ m) = (b ^ (m + 1) - a ^ (m + 1)) / ((m : ℝ) + 1) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m : ℝ) + 1)) (τ ^ m) τ :=
    fun τ ↦ by
      convert (hasDerivAt_pow (m + 1) τ).div_const ((m : ℝ) + 1) using 1
      push_cast; field_simp [hm1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    ((continuous_pow m).intervalIntegrable a b)]; ring

private lemma fin_sum_sub {N : ℕ} (W : Fin (N + 1) → ℝ) :
    (∑ j : Fin N, (W j.succ - W j.castSucc)) = W (Fin.last N) - W 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show (∑ j : Fin n, (W j.castSucc.succ - W j.castSucc.castSucc)) =
      ∑ j : Fin n, (W j.succ.castSucc - W j.castSucc.castSucc) from rfl,
      ih (fun k : Fin (n + 1) ↦ W k.castSucc)]
    have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h0, hlast]; ring

/-! ### §3.1 Vector DG broken polynomial space, Gauss–Radau projection, and Riesz solver -/

section VectorDGSpace

/-- Predicate that `uh : Fin 3 → Fin N → ℝ[X]` belongs to `Π_h = (V_h^k)^3`. -/
def IsVectorBrokenPoly {N : ℕ} (k : ℕ) (uh : Fin 3 → Fin N → ℝ[X]) : Prop :=
  ∀ i : Fin 3, IsBrokenPoly k (uh i)
lemma isVectorBrokenPoly_def {N : ℕ} (k : ℕ) (uh : Fin 3 → Fin N → ℝ[X]) :
    IsVectorBrokenPoly k uh = ∀ i : Fin 3, IsBrokenPoly k (uh i) := rfl
@[simp, grind =] lemma isVectorBrokenPoly_iff {N : ℕ} (k : ℕ) (uh : Fin 3 → Fin N → ℝ[X]) :
    IsVectorBrokenPoly k uh ↔ ∀ i : Fin 3, IsBrokenPoly k (uh i) := Iff.rfl

/-- Every component cell polynomial of `uh` in `IsVectorBrokenPoly k` has degree at most `k`. -/
theorem IsVectorBrokenPoly.natDegree_le {N k : ℕ} {uh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) (i : Fin 3) (j : Fin N) : (uh i j).natDegree ≤ k :=
  (huh i).natDegree_le j
/-- Monotonicity of `IsVectorBrokenPoly` in the polynomial degree bound `k₁ ≤ k₂`. -/
theorem IsVectorBrokenPoly.mono {N k₁ k₂ : ℕ} {uh : Fin 3 → Fin N → ℝ[X]} (hk : k₁ ≤ k₂)
    (huh : IsVectorBrokenPoly k₁ uh) : IsVectorBrokenPoly k₂ uh := fun i ↦ (huh i).mono hk
/-- The zero broken polynomial belongs to `IsVectorBrokenPoly k`. -/
theorem IsVectorBrokenPoly.zero {N k : ℕ} : IsVectorBrokenPoly (N := N) k 0 :=
  fun _ ↦ IsBrokenPoly.zero
/-- Closure of `IsVectorBrokenPoly k` under pointwise addition. -/
theorem IsVectorBrokenPoly.add {N k : ℕ} {uh vh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) (hvh : IsVectorBrokenPoly k vh) :
    IsVectorBrokenPoly k (uh + vh) := fun i ↦ (huh i).add (hvh i)
/-- Closure of `IsVectorBrokenPoly k` under pointwise subtraction. -/
theorem IsVectorBrokenPoly.sub {N k : ℕ} {uh vh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) (hvh : IsVectorBrokenPoly k vh) :
    IsVectorBrokenPoly k (uh - vh) := fun i ↦ (huh i).sub (hvh i)
/-- Closure of `IsVectorBrokenPoly k` under negation. -/
theorem IsVectorBrokenPoly.neg {N k : ℕ} {uh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) : IsVectorBrokenPoly k (-uh) := fun i ↦ (huh i).neg
/-- Closure of `IsVectorBrokenPoly k` under scalar multiplication. -/
theorem IsVectorBrokenPoly.smul {N k : ℕ} (c : ℝ) {uh : Fin 3 → Fin N → ℝ[X]}
    (huh : IsVectorBrokenPoly k uh) : IsVectorBrokenPoly k (c • uh) := fun i ↦ (huh i).smul c
/-- Any cellwise constant polynomial family lies in `IsVectorBrokenPoly k`. -/
theorem IsVectorBrokenPoly.const {N : ℕ} (k : ℕ) (c : Fin 3 → Fin N → ℝ) :
    IsVectorBrokenPoly k (fun i j ↦ Polynomial.C (c i j)) := fun i ↦ IsBrokenPoly.const k (c i)

/-- Pointwise evaluation on cell `j` of a vector broken polynomial `uh`. -/
noncomputable def evalVectorCell {N : ℕ} (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (r : ℝ) :
    Fin 3 → ℝ := fun i ↦ (uh i j).eval r
lemma evalVectorCell_def {N : ℕ} (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (r : ℝ) :
    evalVectorCell uh j r = fun i ↦ (uh i j).eval r := rfl
@[simp, grind =] lemma evalVectorCell_apply {N : ℕ} (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N)
    (r : ℝ) (i : Fin 3) : evalVectorCell uh j r i = (uh i j).eval r := rfl

/-- Interior trace `u_h(x_j^+)` at the left endpoint of cell `j`. -/
noncomputable def vectorLeftTrace {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) : Fin 3 → ℝ := fun i ↦ cellLeftTrace x (uh i) j
lemma vectorLeftTrace_def {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) : vectorLeftTrace x uh j = fun i ↦ cellLeftTrace x (uh i) j := rfl
@[simp, grind =] lemma vectorLeftTrace_apply {N : ℕ} (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (i : Fin 3) :
    vectorLeftTrace x uh j i = cellLeftTrace x (uh i) j := rfl

/-- Interior trace `u_h(x_{j+1}^-)` at the right endpoint of cell `j`. -/
noncomputable def vectorRightTrace {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) : Fin 3 → ℝ := fun i ↦ cellRightTrace x (uh i) j
lemma vectorRightTrace_def {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (j : Fin N) : vectorRightTrace x uh j = fun i ↦ cellRightTrace x (uh i) j := rfl
@[simp, grind =] lemma vectorRightTrace_apply {N : ℕ} (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (i : Fin 3) :
    vectorRightTrace x uh j i = cellRightTrace x (uh i) j := rfl

/-- Piecewise evaluation of a vector broken polynomial `uh` on a 1D mesh `x`. -/
noncomputable def evalVectorBrokenPoly {N : ℕ} (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) : Fin 3 → ℝ := fun i ↦ evalBrokenPoly x (uh i) r
lemma evalVectorBrokenPoly_def {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (r : ℝ) : evalVectorBrokenPoly x uh r = fun i ↦ evalBrokenPoly x (uh i) r := rfl
@[simp, grind =] lemma evalVectorBrokenPoly_apply {N : ℕ} (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) (i : Fin 3) :
    evalVectorBrokenPoly x uh r i = evalBrokenPoly x (uh i) r := rfl
/-- On an open mesh cell, piecewise `evalVectorBrokenPoly` agrees with `evalVectorCell`. -/
theorem evalVectorBrokenPoly_eq_evalVectorCell_of_mem_Ioo {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (uh : Fin 3 → Fin N → ℝ[X]) {j : Fin N} {r : ℝ}
    (hr : r ∈ meshOpenCell x j) : evalVectorBrokenPoly x uh r = evalVectorCell uh j r := by
  ext i; exact evalBrokenPoly_eq_eval_of_mem_Ioo hx (uh i) hr

/-- Componentwise left Gauss–Radau projection into the broken vector polynomial space. -/
noncomputable def vectorGaussRadauProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ)
    (U : ℝ → Fin 3 → ℝ) : Fin 3 → Fin N → ℝ[X] :=
  fun i ↦ brokenGaussRadauLeftProj k x (fun r ↦ U r i)
lemma vectorGaussRadauProj_def {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (U : ℝ → Fin 3 → ℝ) :
    vectorGaussRadauProj k x U = fun i ↦ brokenGaussRadauLeftProj k x (fun r ↦ U r i) := rfl
@[simp, grind =] lemma vectorGaussRadauProj_apply {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ)
    (U : ℝ → Fin 3 → ℝ) (i : Fin 3) :
    vectorGaussRadauProj k x U i = brokenGaussRadauLeftProj k x (fun r ↦ U r i) := rfl

/-- Left Gauss–Radau projection maps any vector function `U` into `IsVectorBrokenPoly k`. -/
theorem isVectorBrokenPoly_vectorGaussRadauProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ)
    (U : ℝ → Fin 3 → ℝ) : IsVectorBrokenPoly k (vectorGaussRadauProj k x U) := fun i ↦
  isBrokenPoly_brokenGaussRadauLeftProj k x (fun r ↦ U r i)
/-- Left Gauss–Radau projection interpolates `U` at every cell left endpoint `x j.castSucc`. -/
theorem vectorLeftTrace_vectorGaussRadauProj {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ)
    (U : ℝ → Fin 3 → ℝ) (j : Fin N) :
    vectorLeftTrace x (vectorGaussRadauProj k x U) j = U (x j.castSucc) := by
  ext i; exact cellLeftTrace_brokenGaussRadauLeftProj k x (fun r ↦ U r i) j
/-- For `1 ≤ k`, `vectorGaussRadauProj` preserves cell moments against degree `≤ k - 1`. -/
theorem integral_vectorGaussRadauProj_mul_eq {N k : ℕ} (hk : 1 ≤ k) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {U : ℝ → Fin 3 → ℝ} {j : Fin N} {i : Fin 3}
    (hUi : IntervalIntegrable (fun r ↦ U r i) volume (x j.castSucc) (x j.succ))
    {ψ : ℝ[X]} (hψ : ψ ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ)) :
    (∫ r in x j.castSucc..x j.succ, (vectorGaussRadauProj k x U i j).eval r * ψ.eval r) =
      ∫ r in x j.castSucc..x j.succ, U r i * ψ.eval r :=
  integral_gaussRadauLeftProj_mul_eq hk (hx.lt_succ j) hUi hψ
/-- For `1 ≤ k`, `vectorGaussRadauProj` reproduces component polynomials of degree `≤ k`. -/
theorem vectorGaussRadauProj_poly_eq {N k : ℕ} (hk : 1 ≤ k) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {p : Fin 3 → ℝ[X]} (hp : ∀ i, p i ∈ Polynomial.degreeLE ℝ k) :
    ∀ (j : Fin N) (i : Fin 3),
      vectorGaussRadauProj k x (fun r i' ↦ (p i').eval r) i j = p i := fun j i ↦
  gaussRadauLeftProj_poly_eq hk (hx.lt_succ j) (hp i)
/-- Left Gauss–Radau projection of the zero function vanishes. -/
@[simp, grind =] theorem vectorGaussRadauProj_zero {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) :
    vectorGaussRadauProj k x 0 = 0 := by
  ext i j : 2; exact gaussRadauLeftProj_zero k (x j.castSucc) (x j.succ)
/-- Left Gauss–Radau projection commutes with scalar multiplication. -/
theorem vectorGaussRadauProj_smul {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (c : ℝ)
    (U : ℝ → Fin 3 → ℝ) :
    vectorGaussRadauProj k x (c • U) = c • vectorGaussRadauProj k x U := by
  ext i j : 2; exact gaussRadauLeftProj_smul k (x j.castSucc) (x j.succ) c (fun r ↦ U r i)
/-- Left Gauss–Radau projection commutes with negation. -/
theorem vectorGaussRadauProj_neg {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ) (U : ℝ → Fin 3 → ℝ) :
    vectorGaussRadauProj k x (-U) = -vectorGaussRadauProj k x U := by
  ext i j : 2; exact gaussRadauLeftProj_neg k (x j.castSucc) (x j.succ) (fun r ↦ U r i)
/-- Left Gauss–Radau projection is additive for cellwise interval-integrable functions. -/
theorem vectorGaussRadauProj_add {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ)
    {U V : ℝ → Fin 3 → ℝ}
    (hU : ∀ (j : Fin N) (i : Fin 3),
      IntervalIntegrable (fun r ↦ U r i) volume (x j.castSucc) (x j.succ))
    (hV : ∀ (j : Fin N) (i : Fin 3),
      IntervalIntegrable (fun r ↦ V r i) volume (x j.castSucc) (x j.succ)) :
    vectorGaussRadauProj k x (U + V) =
      vectorGaussRadauProj k x U + vectorGaussRadauProj k x V := by
  ext i j : 2; exact gaussRadauLeftProj_add k (x j.castSucc) (x j.succ) (hU j i) (hV j i)
/-- Left Gauss–Radau projection preserves differences of cellwise integrable functions. -/
theorem vectorGaussRadauProj_sub {N : ℕ} (k : ℕ) (x : Fin (N + 1) → ℝ)
    {U V : ℝ → Fin 3 → ℝ}
    (hU : ∀ (j : Fin N) (i : Fin 3),
      IntervalIntegrable (fun r ↦ U r i) volume (x j.castSucc) (x j.succ))
    (hV : ∀ (j : Fin N) (i : Fin 3),
      IntervalIntegrable (fun r ↦ V r i) volume (x j.castSucc) (x j.succ)) :
    vectorGaussRadauProj k x (U - V) =
      vectorGaussRadauProj k x U - vectorGaussRadauProj k x V := by
  ext i j : 2; exact gaussRadauLeftProj_sub k (x j.castSucc) (x j.succ) (hU j i) (hV j i)
/-- Optimal `O((Δr_j)^{k+1})` pointwise error bound for `vectorGaussRadauProj` (`1 ≤ k`). -/
theorem abs_eval_vectorGaussRadauProj_sub_le {N k : ℕ} (hk : 1 ≤ k) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {j : Fin N} {i : Fin 3} {M : ℝ} {U : ℝ → Fin 3 → ℝ}
    (hU : ContDiffOn ℝ (k + 1) (fun r ↦ U r i) (meshCell x j))
    (hderiv : ∀ τ ∈ meshCell x j,
      |iteratedDerivWithin (k + 1) (fun r ↦ U r i) (meshCell x j) τ| ≤ M)
    {r : ℝ} (hr : r ∈ meshCell x j) :
    |(vectorGaussRadauProj k x U i j).eval r - U r i| ≤
      ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * meshStep x j ^ (k + 1) :=
  abs_eval_brokenGaussRadauLeftProj_sub_le hk hx hU hderiv hr

/-- Spherically `r^2`-weighted cellwise Riesz representation solver on `[a, b]` (`0 ≤ a < b`). -/
noncomputable def solveCellRieszRSq (k : ℕ) (a b : ℝ)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) : ℝ[X] :=
  if h : 0 ≤ a ∧ a < b then
    Classical.choose (existsUnique_degreeLE_integral_mul_r_sq_eq h.1 h.2 k L) else 0
lemma solveCellRieszRSq_def (k : ℕ) (a b : ℝ) (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    solveCellRieszRSq k a b L = if h : 0 ≤ a ∧ a < b then
      Classical.choose (existsUnique_degreeLE_integral_mul_r_sq_eq h.1 h.2 k L) else 0 := rfl
/-- Output polynomial of `solveCellRieszRSq` lies in `Polynomial.degreeLE ℝ k`. -/
theorem solveCellRieszRSq_mem_degreeLE (k : ℕ) (a b : ℝ)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    solveCellRieszRSq k a b L ∈ Polynomial.degreeLE ℝ k := by
  rw [solveCellRieszRSq_def]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_degreeLE_integral_mul_r_sq_eq h.1 h.2 k L)).1.1
  · exact Submodule.zero_mem _
/-- For `0 ≤ a < b`, `solveCellRieszRSq` represents `L` in the `r^2`-weighted inner product. -/
theorem integral_solveCellRieszRSq_mul_r_sq {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ k) :
    (∫ r in a..b, (solveCellRieszRSq k a b L).eval r * q.eval r * r ^ 2) = L ⟨q, hq⟩ := by
  have h : 0 ≤ a ∧ a < b := ⟨ha, hab⟩; rw [solveCellRieszRSq_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_degreeLE_integral_mul_r_sq_eq h.1 h.2 k L)).1.2 q hq
/-- Uniqueness of the `r^2`-weighted Riesz representative on `[a, b]` for `0 ≤ a < b`. -/
theorem eq_solveCellRieszRSq_of_integral_eq {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) {p : ℝ[X]} (hp_deg : p ∈ Polynomial.degreeLE ℝ k)
    (hp_eq : ∀ (q : ℝ[X]) (hq : q ∈ Polynomial.degreeLE ℝ k),
      (∫ r in a..b, p.eval r * q.eval r * r ^ 2) = L ⟨q, hq⟩) : p = solveCellRieszRSq k a b L := by
  have h : 0 ≤ a ∧ a < b := ⟨ha, hab⟩; rw [solveCellRieszRSq_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_degreeLE_integral_mul_r_sq_eq h.1 h.2 k L)).2
    p ⟨hp_deg, hp_eq⟩
/-- The `r^2`-weighted Riesz representative of the zero functional is `0`. -/
@[simp, grind =] theorem solveCellRieszRSq_zero (k : ℕ) (a b : ℝ) :
    solveCellRieszRSq k a b 0 = 0 := by
  by_cases h : 0 ≤ a ∧ a < b
  · exact (eq_solveCellRieszRSq_of_integral_eq h.1 h.2 0 (Submodule.zero_mem _)
      fun q _ ↦ by simp).symm
  · rw [solveCellRieszRSq_def]; split_ifs; rfl
/-- Additivity of `solveCellRieszRSq` in the linear functional `L` for `0 ≤ a < b`. -/
theorem solveCellRieszRSq_add (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (L₁ L₂ : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    solveCellRieszRSq k a b (L₁ + L₂) =
      solveCellRieszRSq k a b L₁ + solveCellRieszRSq k a b L₂ := by
  refine (eq_solveCellRieszRSq_of_integral_eq ha hab (L₁ + L₂)
    (Submodule.add_mem _ (solveCellRieszRSq_mem_degreeLE k a b L₁)
      (solveCellRieszRSq_mem_degreeLE k a b L₂)) fun q hq ↦ ?_).symm
  have hint : ∀ L, IntervalIntegrable
      (fun r ↦ (solveCellRieszRSq k a b L).eval r * q.eval r * r ^ 2) volume a b := fun L ↦
    (((poly_eval_continuous _).mul (poly_eval_continuous q)).mul
      (continuous_pow 2)).intervalIntegrable a b
  have hsum : (∫ r in a..b, (solveCellRieszRSq k a b L₁ + solveCellRieszRSq k a b L₂).eval r *
        q.eval r * r ^ 2) = ∫ r in a..b,
      ((solveCellRieszRSq k a b L₁).eval r * q.eval r * r ^ 2 +
        (solveCellRieszRSq k a b L₂).eval r * q.eval r * r ^ 2) :=
    intervalIntegral.integral_congr fun r _ ↦ by simp only [Polynomial.eval_add]; ring
  rw [hsum, intervalIntegral.integral_add (hint L₁) (hint L₂),
    integral_solveCellRieszRSq_mul_r_sq ha hab L₁ hq,
    integral_solveCellRieszRSq_mul_r_sq ha hab L₂ hq]
  rfl
/-- Scalar homogeneity of `solveCellRieszRSq` in the linear functional `L` for `0 ≤ a < b`. -/
theorem solveCellRieszRSq_smul (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (c : ℝ)
    (L : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ) :
    solveCellRieszRSq k a b (c • L) = c • solveCellRieszRSq k a b L := by
  refine (eq_solveCellRieszRSq_of_integral_eq ha hab (c • L)
    (Submodule.smul_mem _ c (solveCellRieszRSq_mem_degreeLE k a b L)) fun q hq ↦ ?_).symm
  have hsum : (∫ r in a..b, (c • solveCellRieszRSq k a b L).eval r * q.eval r * r ^ 2) =
      ∫ r in a..b, c * ((solveCellRieszRSq k a b L).eval r * q.eval r * r ^ 2) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      simp only [Polynomial.eval_smul, smul_eq_mul]; ring
  rw [hsum, intervalIntegral.integral_const_mul,
    integral_solveCellRieszRSq_mul_r_sq ha hab L hq]
  rfl

end VectorDGSpace

/-! ### §3.2 Exact spherical discrete Poisson solver -/

section DiscretePoisson

/-- Valid inner radial Poisson boundary condition: either `(x 0 = 0 ∧ g0 = 0)` or `0 < x 0`. -/
def ValidRadialPoissonBC {N : ℕ} (x : Fin (N + 1) → ℝ) (g0 : ℝ) : Prop :=
  (x 0 = 0 ∧ g0 = 0) ∨ 0 < x 0
lemma validRadialPoissonBC_def {N : ℕ} (x : Fin (N + 1) → ℝ) (g0 : ℝ) :
    ValidRadialPoissonBC x g0 = ((x 0 = 0 ∧ g0 = 0) ∨ 0 < x 0) := rfl
@[simp, grind =] lemma validRadialPoissonBC_iff {N : ℕ} (x : Fin (N + 1) → ℝ) (g0 : ℝ) :
    ValidRadialPoissonBC x g0 ↔ (x 0 = 0 ∧ g0 = 0) ∨ 0 < x 0 := Iff.rfl

/-- Any valid inner radial Poisson boundary condition satisfies `0 ≤ x 0`. -/
theorem ValidRadialPoissonBC.zero_le {N : ℕ} {x : Fin (N + 1) → ℝ} {g0 : ℝ}
    (hbc : ValidRadialPoissonBC x g0) : 0 ≤ x 0 := by
  rcases hbc with ⟨h0, _⟩ | hpos <;> linarith

/-- On an interval mesh with `ValidRadialPoissonBC`, every mesh vertex `x k` is nonnegative. -/
theorem ValidRadialPoissonBC.vertex_nonneg {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (k : Fin (N + 1)) :
    0 ≤ x k := hbc.zero_le.trans (hx.monotone (Fin.zero_le k))

/-- Discrete gravitational flux `F(r) = x_0^2 g_0 + 4 π G ∫_{x_0}^r ρ_h(τ) τ^2 dτ`. -/
noncomputable def discreteGravFlux {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) : ℝ :=
  (x 0) ^ 2 * g0 + 4 * Real.pi * G * ∫ τ in x 0..r, evalBrokenPoly x ρh τ * τ ^ 2
lemma discreteGravFlux_def {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discreteGravFlux G x g0 ρh r =
      (x 0) ^ 2 * g0 + 4 * Real.pi * G * ∫ τ in x 0..r, evalBrokenPoly x ρh τ * τ ^ 2 := rfl

/-- Discrete radial gravitational acceleration `∂_r Φ_h(r) = F(r) / r^2`, totalized to `0` at
`r = 0`. -/
noncomputable def discretePotentialDeriv {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) : ℝ :=
  if r = 0 then 0 else discreteGravFlux G x g0 ρh r / r ^ 2
lemma discretePotentialDeriv_def {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discretePotentialDeriv G x g0 ρh r =
      if r = 0 then 0 else discreteGravFlux G x g0 ρh r / r ^ 2 := rfl

/-- Discrete gravitational potential `Φ_h(r) = Φ_R - ∫_r^{x_N} ∂_r Φ_h(s) ds`. -/
noncomputable def discretePotential {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) : ℝ :=
  ΦR - ∫ s in r..x (Fin.last N), discretePotentialDeriv G x g0 ρh s
lemma discretePotential_def {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discretePotential G x g0 ΦR ρh r =
      ΦR - ∫ s in r..x (Fin.last N), discretePotentialDeriv G x g0 ρh s := rfl

private lemma intervalIntegrable_evalBrokenPoly_mul_r_sq_prefix {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (ρh : Fin N → ℝ[X]) :
    ∀ k : Fin (N + 1),
      IntervalIntegrable (fun τ ↦ evalBrokenPoly x ρh τ * τ ^ 2) volume (x 0) (x k) := by
  intro k
  induction k using Fin.induction with
  | zero => exact IntervalIntegrable.refl
  | succ j ih =>
    exact ih.trans (intervalIntegrable_evalBrokenPoly_mul hx ρh (continuousOn_id.pow 2))

private lemma intervalIntegrable_evalBrokenPoly_mul_r_sq_sub {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (ρh : Fin N → ℝ[X]) {a b : ℝ}
    (ha : a ∈ Set.Icc (x 0) (x (Fin.last N))) (hb : b ∈ Set.Icc (x 0) (x (Fin.last N))) :
    IntervalIntegrable (fun τ ↦ evalBrokenPoly x ρh τ * τ ^ 2) volume a b := by
  have hfull := intervalIntegrable_evalBrokenPoly_mul_r_sq_prefix hx ρh (Fin.last N)
  refine hfull.mono_set ?_
  rw [uIcc_of_le (hx.monotone (Fin.zero_le _))]
  exact uIcc_subset_Icc ha hb

private lemma continuousOn_Icc_of_cells {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {f : ℝ → ℝ}
    (hf : ∀ j : Fin N, ContinuousOn f (meshCell x j)) :
    ContinuousOn f (Set.Icc (x 0) (x (Fin.last N))) := by
  have hprefix : ∀ k : ℕ, (hk_le : k ≤ N) → 1 ≤ k →
      ContinuousOn f (Set.Icc (x 0) (x ⟨k, Nat.lt_succ_of_le hk_le⟩)) := by
    intro k hk_le hk_pos
    induction k with
    | zero => exact absurd hk_pos (by omega)
    | succ m ih =>
      rcases m with _ | m'
      · exact hf ⟨0, hk_le⟩
      · have hprev := ih (Nat.le_of_succ_le hk_le) (Nat.succ_pos m')
        have hcell := hf ⟨m' + 1, hk_le⟩
        rw [← show Set.Icc (x 0) (x ⟨m' + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hk_le)⟩) ∪
            meshCell x ⟨m' + 1, hk_le⟩ =
            Set.Icc (x 0) (x ⟨m' + 2, Nat.lt_succ_of_le hk_le⟩) by
          rw [meshCell_apply]
          exact Set.Icc_union_Icc_eq_Icc (hx.monotone (Fin.zero_le _)) (hx.le_succ ⟨m' + 1, hk_le⟩)]
        exact hprev.union_of_isClosed hcell isClosed_Icc isClosed_Icc
  exact hprefix N le_rfl hN

/-- Under `ValidRadialPoissonBC`, `r^2 * ∂_r Φ_h(r) = F(r)` for all `r ∈ [x 0, x N]`. -/
theorem mul_sq_discretePotentialDeriv {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ρh : Fin N → ℝ[X])
    {r : ℝ} (hr : r ∈ Set.Icc (x 0) (x (Fin.last N))) :
    r ^ 2 * discretePotentialDeriv G x g0 ρh r = discreteGravFlux G x g0 ρh r := by
  rw [discretePotentialDeriv_def]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rcases hbc with ⟨hx0, hg0⟩ | hx0_pos
    · simp [discreteGravFlux_def, hx0, hg0]
    · linarith [hr.1]
  · rw [ite_eq_right hr0]; field_simp [pow_ne_zero 2 hr0]

/-- Totalized value of `discretePotentialDeriv` at `r = 0` is `0`. -/
@[simp, grind =] theorem discretePotentialDeriv_zero {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ)
    (g0 : ℝ) (ρh : Fin N → ℝ[X]) : discretePotentialDeriv G x g0 ρh 0 = 0 := by
  simp [discretePotentialDeriv_def]

/-- Under `ValidRadialPoissonBC`, `discretePotentialDeriv` equals `g0` at `x 0`. -/
theorem discretePotentialDeriv_left {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) {g0 : ℝ}
    (hbc : ValidRadialPoissonBC x g0) (ρh : Fin N → ℝ[X]) :
    discretePotentialDeriv G x g0 ρh (x 0) = g0 := by
  rw [discretePotentialDeriv_def, discreteGravFlux_def, intervalIntegral.integral_same,
    mul_zero, add_zero]
  rcases hbc with ⟨hx0, hg0⟩ | hx0_pos
  · simp [hx0, hg0]
  · rw [ite_eq_right hx0_pos.ne']; field_simp [pow_ne_zero 2 hx0_pos.ne']

/-- At the outer boundary `x N`, `discretePotential` equals `ΦR`. -/
@[simp, grind =] theorem discretePotential_last {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR : ℝ) (ρh : Fin N → ℝ[X]) :
    discretePotential G x g0 ΦR ρh (x (Fin.last N)) = ΦR := by
  simp [discretePotential_def]

/-- Cellwise recursion for `discreteGravFlux` on `meshCell x j`. -/
theorem discreteGravFlux_cell_rec {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (g0 : ℝ) (ρh : Fin N → ℝ[X]) {j : Fin N} {r : ℝ} (hr : r ∈ meshCell x j) :
    discreteGravFlux G x g0 ρh r =
      discreteGravFlux G x g0 ρh (x j.castSucc) +
        4 * Real.pi * G * ∫ τ in x j.castSucc..r, (ρh j).eval τ * τ ^ 2 := by
  have h1 := intervalIntegrable_evalBrokenPoly_mul_r_sq_sub hx ρh
    (Set.left_mem_Icc.mpr (hx.monotone (Fin.zero_le _)))
    ⟨hx.monotone (Fin.zero_le _), (hx.le_succ j).trans (hx.monotone (Fin.le_last _))⟩
  have h2 := intervalIntegrable_evalBrokenPoly_mul_r_sq_sub hx ρh
    ⟨hx.monotone (Fin.zero_le _), (hx.le_succ j).trans (hx.monotone (Fin.le_last _))⟩
    ⟨(hx.monotone (Fin.zero_le _)).trans hr.1, hr.2.trans (hx.monotone (Fin.le_last _))⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hcell : (∫ τ in x j.castSucc..r, evalBrokenPoly x ρh τ * τ ^ 2) =
      ∫ τ in x j.castSucc..r, (ρh j).eval τ * τ ^ 2 :=
    integral_evalBrokenPoly_mul_eq_of_mem_meshCell hx ρh (fun τ ↦ τ ^ 2) hr
  simp only [discreteGravFlux_def, ← hsplit, hcell]; ring

/-- Cellwise recursion for `discretePotentialDeriv` on `meshCell x j` away from `r = 0`. -/
theorem discretePotentialDeriv_cell_rec {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ρh : Fin N → ℝ[X])
    {j : Fin N} {r : ℝ} (hr : r ∈ meshCell x j) (hr0 : r ≠ 0) :
    discretePotentialDeriv G x g0 ρh r =
      (4 * Real.pi * G / r ^ 2) * (∫ τ in x j.castSucc..r, (ρh j).eval τ * τ ^ 2) +
        ((x j.castSucc) ^ 2 / r ^ 2) *
          discretePotentialDeriv G x g0 ρh (x j.castSucc) := by
  have hj_dom : x j.castSucc ∈ Set.Icc (x 0) (x (Fin.last N)) :=
    ⟨hx.monotone (Fin.zero_le _), (hx.le_succ j).trans (hx.monotone (Fin.le_last _))⟩
  rw [discretePotentialDeriv_def, ite_eq_right hr0,
    discreteGravFlux_cell_rec G hx g0 ρh hr, ← mul_sq_discretePotentialDeriv G hbc ρh hj_dom]
  ring

/-- Exact polynomial expansion coefficients `g_{j,i}` of the discrete radial gravitational
acceleration on cell `j`. -/
noncomputable def poissonPolyCoeff (G : ℝ) (ρp : ℝ[X]) (i : ℕ) : ℝ :=
  if 1 ≤ i then 4 * Real.pi * G * ρp.coeff (i - 1) / ((i : ℝ) + 2) else 0
lemma poissonPolyCoeff_def (G : ℝ) (ρp : ℝ[X]) (i : ℕ) :
    poissonPolyCoeff G ρp i =
      if 1 ≤ i then 4 * Real.pi * G * ρp.coeff (i - 1) / ((i : ℝ) + 2) else 0 := rfl
@[simp, grind =] lemma poissonPolyCoeff_zero (G : ℝ) (ρp : ℝ[X]) :
    poissonPolyCoeff G ρp 0 = 0 := by simp [poissonPolyCoeff_def]
/-- Evaluation of `poissonPolyCoeff G ρp i` for positive polynomial index `1 ≤ i`. -/
lemma poissonPolyCoeff_of_pos (G : ℝ) (ρp : ℝ[X]) {i : ℕ} (hi : 1 ≤ i) :
    poissonPolyCoeff G ρp i = 4 * Real.pi * G * ρp.coeff (i - 1) / ((i : ℝ) + 2) := by
  simp [poissonPolyCoeff_def, hi]

/-- Exact `1 / r^2` coefficient `g_{j,-2}` of the discrete gravitational acceleration on cell `j`.
-/
noncomputable def poissonInvSqCoeff {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (k : ℕ) (j : Fin N) : ℝ :=
  (x j.castSucc) ^ 2 * discretePotentialDeriv G x g0 ρh (x j.castSucc) -
    4 * Real.pi * G *
      ∑ m ∈ Finset.range (k + 1), (ρh j).coeff m * (x j.castSucc) ^ (m + 3) / ((m : ℝ) + 3)
lemma poissonInvSqCoeff_def {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (k : ℕ) (j : Fin N) :
    poissonInvSqCoeff G x g0 ρh k j =
      (x j.castSucc) ^ 2 * discretePotentialDeriv G x g0 ρh (x j.castSucc) -
        4 * Real.pi * G *
          ∑ m ∈ Finset.range (k + 1),
            (ρh j).coeff m * (x j.castSucc) ^ (m + 3) / ((m : ℝ) + 3) := rfl

/-- When `x 0 = 0`, the `r^{-2}` coefficient on the innermost cell vanishes. -/
@[simp, grind =] theorem poissonInvSqCoeff_zero_of_zero {N : ℕ} (hN : 0 < N) (G : ℝ)
    {x : Fin (N + 1) → ℝ} (hx0 : x 0 = 0) (g0 : ℝ) (ρh : Fin N → ℝ[X]) (k : ℕ) :
    poissonInvSqCoeff G x g0 ρh k ⟨0, hN⟩ = 0 := by
  rw [poissonInvSqCoeff_def]
  have hcast : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
  rw [hcast, hx0]; simp

private lemma integral_poly_mul_r_sq_eq_sum {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k)
    (a b : ℝ) :
    (∫ τ in a..b, p.eval τ * τ ^ 2) =
      ∑ m ∈ Finset.range (k + 1),
        p.coeff m * (b ^ (m + 3) - a ^ (m + 3)) / ((m : ℝ) + 3) := by
  have hfun : ∀ τ : ℝ, p.eval τ * τ ^ 2 =
      ∑ m ∈ Finset.range (k + 1), p.coeff m * τ ^ (m + 2) := fun τ ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_eq]; push_cast; ring
  · intro m _; exact (continuous_const.mul (continuous_pow (m + 2))).intervalIntegrable a b

private lemma sum_Icc_succ_shift (k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 (k + 1), f i) = ∑ m ∈ Finset.range (k + 1), f (m + 1) := by
  rw [show Finset.Icc 1 (k + 1) = Finset.image (fun m ↦ m + 1) (Finset.range (k + 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨m, hm, h⟩ ↦ by omega⟩]
  exact Finset.sum_image (fun a _ b _ hab ↦ by omega)

/-- Exact polynomial plus `r^{-2}` expansion of `discretePotentialDeriv` on `meshCell x j`
(`r ≠ 0`). -/
theorem discretePotentialDeriv_eq_poly_add_inv_sq {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) {ρh : Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k ρh) {j : Fin N} {r : ℝ} (hr : r ∈ meshCell x j) (hr0 : r ≠ 0) :
    discretePotentialDeriv G x g0 ρh r =
      (∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh j) i * r ^ i) +
        poissonInvSqCoeff G x g0 ρh k j / r ^ 2 := by
  rw [discretePotentialDeriv_cell_rec G hx hbc ρh hr hr0,
    integral_poly_mul_r_sq_eq_sum (hρ.natDegree_le j), poissonInvSqCoeff_def, sum_Icc_succ_shift]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hpoly_eq :
      (4 * Real.pi * G / r ^ 2) *
          (∑ m ∈ Finset.range (k + 1), (ρh j).coeff m * r ^ (m + 3) / ((m : ℝ) + 3)) =
        ∑ m ∈ Finset.range (k + 1), poissonPolyCoeff G (ρh j) (m + 1) * r ^ (m + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [poissonPolyCoeff_of_pos G (ρh j) (Nat.succ_pos m), Nat.succ_sub_one, Nat.cast_succ,
      show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring, show r ^ (m + 3) = r ^ 2 * r ^ (m + 1) by ring]
    field_simp [hr2]
  simp_rw [mul_sub, sub_div, Finset.sum_sub_distrib]
  rw [← hpoly_eq]; ring

/-- On the innermost cell with `x 0 = 0` and `g0 = 0`, `discretePotentialDeriv` is a polynomial. -/
theorem discretePotentialDeriv_eq_poly_zero_cell {N k : ℕ} (hN : 0 < N) (G : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) {ρh : Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k ρh) {r : ℝ} (hr : r ∈ meshCell x ⟨0, hN⟩) :
    discretePotentialDeriv G x 0 ρh r =
      ∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh ⟨0, hN⟩) i * r ^ i := by
  by_cases hr0 : r = 0
  · subst hr0; rw [discretePotentialDeriv_zero]; symm
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), mul_zero]
  · have hbc : ValidRadialPoissonBC x 0 := Or.inl ⟨hx0, rfl⟩
    rw [discretePotentialDeriv_eq_poly_add_inv_sq G hx hbc hρ hr hr0,
      poissonInvSqCoeff_zero_of_zero hN G hx0 0 ρh k, zero_div, add_zero]

private lemma inv_sq_antideriv_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / s ^ 2) volume a b :=
  have hcont : ContinuousOn (fun s : ℝ ↦ 1 / s ^ 2) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun _ hr ↦
      pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne'
  hcont.intervalIntegrable_of_Icc hab

private lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, (1 : ℝ) / s ^ 2) = 1 / a - 1 / b := by
  have hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / r ^ 2) r := by
    intro r hr; rw [uIcc_of_le hab] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    convert (hasDerivAt_inv hr0).neg using 1
    · ext t; simp [one_div]
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (inv_sq_antideriv_integrable ha hab)]
  ring

private lemma cell_zero_of_left_eq_zero {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) {j : Fin N} (hj0 : x j.castSucc = 0) :
    (j : ℕ) = 0 ∧ x 0 = 0 ∧ g0 = 0 := by
  have hj_val : (j : ℕ) = 0 := by
    by_contra hne
    have hx_lt : x 0 < x j.castSucc :=
      hx (Fin.pos_iff_ne_zero.mpr fun h ↦ hne (congrArg Fin.val h))
    linarith [hbc.zero_le]
  have hx0 : x 0 = 0 := (Fin.ext hj_val : j.castSucc = 0) ▸ hj0
  rcases hbc with ⟨_, hg0⟩ | hx0_pos
  · exact ⟨hj_val, hx0, hg0⟩
  · exact absurd hx0_pos (by linarith [hx0])

/-- Global continuity of `discretePotentialDeriv` on `[x 0, x N]` under `ValidRadialPoissonBC`. -/
theorem continuousOn_discretePotentialDeriv {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) {ρh : Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k ρh) :
    ContinuousOn (discretePotentialDeriv G x g0 ρh) (Set.Icc (x 0) (x (Fin.last N))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show (Fin.last 0 : Fin 1) = 0 from rfl, Set.Icc_self]; exact continuousOn_singleton _ _
  · refine continuousOn_Icc_of_cells hN hx fun j ↦ ?_
    rcases (hbc.vertex_nonneg hx j.castSucc).eq_or_lt with hj0 | hj_pos
    · obtain ⟨hj_val, hx0, hg0⟩ := cell_zero_of_left_eq_zero hx hbc hj0.symm
      subst hg0; have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj_val; subst hj_eq
      exact (continuousOn_finsetSum (Finset.Icc 1 (k + 1)) fun i _ ↦
        continuousOn_const.mul (continuousOn_id.pow i)).congr
        (f := fun r ↦ ∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh ⟨0, hN⟩) i * r ^ i)
        fun r hr ↦ discretePotentialDeriv_eq_poly_zero_cell hN G hx hx0 hρ hr
    · have hsum_cont : ContinuousOn
          (fun r ↦ (∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh j) i * r ^ i) +
            poissonInvSqCoeff G x g0 ρh k j / r ^ 2) (meshCell x j) :=
        (continuousOn_finsetSum (Finset.Icc 1 (k + 1)) fun i _ ↦
          continuousOn_const.mul (continuousOn_id.pow i)).add
          (continuousOn_const.div (continuousOn_id.pow 2) fun _ hr ↦
            pow_ne_zero 2 (lt_of_lt_of_le hj_pos hr.1).ne')
      exact hsum_cont.congr (f := fun r ↦
        (∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh j) i * r ^ i) +
          poissonInvSqCoeff G x g0 ρh k j / r ^ 2) fun r hr ↦
        discretePotentialDeriv_eq_poly_add_inv_sq G hx hbc hρ hr (lt_of_lt_of_le hj_pos hr.1).ne'

/-- Interval integrability of `discretePotentialDeriv` on `[x 0, x N]`. -/
theorem intervalIntegrable_discretePotentialDeriv {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) {ρh : Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k ρh) :
    IntervalIntegrable (discretePotentialDeriv G x g0 ρh) volume (x 0) (x (Fin.last N)) :=
  (continuousOn_discretePotentialDeriv G hx hbc hρ).intervalIntegrable_of_Icc
    (hx.monotone (Fin.zero_le _))

/-- Cellwise right-to-left integral recursion for `discretePotential` on `meshCell x j`. -/
theorem discretePotential_cell_rec {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρh : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρh) {j : Fin N} {r : ℝ} (hr : r ∈ meshCell x j) :
    discretePotential G x g0 ΦR ρh r =
      discretePotential G x g0 ΦR ρh (x j.succ) -
        ∫ s in r..x j.succ, discretePotentialDeriv G x g0 ρh s := by
  have hint := intervalIntegrable_discretePotentialDeriv G hx hbc hρ
  have hx0_r : x 0 ≤ r := (hx.monotone (Fin.zero_le _)).trans hr.1
  have hsucc_last : x j.succ ≤ x (Fin.last N) := hx.monotone (Fin.le_last _)
  have hint1 := hint.mono_set (by
    rw [uIcc_of_le hr.2, uIcc_of_le (hx.monotone (Fin.zero_le _))]
    exact Icc_subset_Icc hx0_r hsucc_last)
  have hint2 := hint.mono_set (by
    rw [uIcc_of_le hsucc_last, uIcc_of_le (hx.monotone (Fin.zero_le _))]
    exact Icc_subset_Icc (hx0_r.trans hr.2) le_rfl)
  simp only [discretePotential_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  ring

/-- Exact cellwise antiderivative representation of `discretePotential` on `meshCell x j`. -/
theorem discretePotential_eq_antideriv {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρh : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρh) {j : Fin N} {r : ℝ} (hr : r ∈ meshCell x j) :
    discretePotential G x g0 ΦR ρh r =
      discretePotential G x g0 ΦR ρh (x j.succ) -
        ((∑ i ∈ Finset.Icc 1 (k + 1),
            poissonPolyCoeff G (ρh j) i *
              ((x j.succ) ^ (i + 1) - r ^ (i + 1)) / ((i : ℝ) + 1)) -
          if x j.castSucc = 0 then 0
          else poissonInvSqCoeff G x g0 ρh k j * (1 / x j.succ - 1 / r)) := by
  rw [discretePotential_cell_rec G hx hbc ΦR hρ hr]; congr 1
  have hpow_int : ∀ i : ℕ, (∫ s in r..x j.succ, poissonPolyCoeff G (ρh j) i * s ^ i) =
      poissonPolyCoeff G (ρh j) i * ((x j.succ) ^ (i + 1) - r ^ (i + 1)) / ((i : ℝ) + 1) :=
    fun i ↦ by rw [intervalIntegral.integral_const_mul, integral_pow_eq]; ring
  rcases (hbc.vertex_nonneg hx j.castSucc).eq_or_lt with hj0 | hj_pos
  · obtain ⟨hj_val, hx0, hg0⟩ := cell_zero_of_left_eq_zero hx hbc hj0.symm
    subst hg0; have hN : 0 < N := j.pos; have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj_val; subst hj_eq
    simp only [show x (⟨0, hN⟩ : Fin N).castSucc = 0 from hx0, ↓reduceIte, sub_zero]
    have hcongr : (∫ s in r..x (⟨0, hN⟩ : Fin N).succ, discretePotentialDeriv G x 0 ρh s) =
        ∫ s in r..x (⟨0, hN⟩ : Fin N).succ,
          ∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh ⟨0, hN⟩) i * s ^ i :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.2] at hs
        exact discretePotentialDeriv_eq_poly_zero_cell hN G hx hx0 hρ ⟨hr.1.trans hs.1, hs.2⟩
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ hpow_int i
    · intro i _; exact (continuous_const.mul (continuous_pow i)).intervalIntegrable _ _
  · have hr_pos : 0 < r := lt_of_lt_of_le hj_pos hr.1
    rw [ite_eq_right hj_pos.ne']
    have hcongr : (∫ s in r..x j.succ, discretePotentialDeriv G x g0 ρh s) =
        ∫ s in r..x j.succ,
          ((∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh j) i * s ^ i) +
            poissonInvSqCoeff G x g0 ρh k j * (1 / s ^ 2)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.2] at hs
        rw [discretePotentialDeriv_eq_poly_add_inv_sq G hx hbc hρ ⟨hr.1.trans hs.1, hs.2⟩
          (lt_of_lt_of_le hr_pos hs.1).ne', mul_one_div]
    have hint_poly : IntervalIntegrable
        (fun s ↦ ∑ i ∈ Finset.Icc 1 (k + 1), poissonPolyCoeff G (ρh j) i * s ^ i)
        volume r (x j.succ) :=
      (continuousOn_finsetSum (Finset.Icc 1 (k + 1)) fun i _ ↦
        continuousOn_const.mul (continuousOn_id.pow i)).intervalIntegrable_of_Icc hr.2
    rw [hcongr, intervalIntegral.integral_add hint_poly
        ((inv_sq_antideriv_integrable hr_pos hr.2).const_mul _),
      intervalIntegral.integral_finsetSum, intervalIntegral.integral_const_mul,
      integral_inv_sq hr_pos hr.2, Finset.sum_congr rfl fun i _ ↦ hpow_int i]
    · ring
    · exact fun i _ ↦ (continuous_const.mul (continuous_pow i)).intervalIntegrable _ _

/-- Global continuity of `discretePotential` on `[x 0, x N]` under `ValidRadialPoissonBC`. -/
theorem continuousOn_discretePotential {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρh : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρh) :
    ContinuousOn (discretePotential G x g0 ΦR ρh) (Set.Icc (x 0) (x (Fin.last N))) := by
  have hint := intervalIntegrable_discretePotentialDeriv G hx hbc hρ
  have hprim : ContinuousOn
      (fun r ↦ ∫ s in x (Fin.last N)..r, discretePotentialDeriv G x g0 ρh s)
      (Set.Icc (x 0) (x (Fin.last N))) := by
    rw [← uIcc_of_le (hx.monotone (Fin.zero_le _))]
    exact intervalIntegral.continuousOn_primitive_interval' hint right_mem_uIcc
  have heq : discretePotential G x g0 ΦR ρh =
      fun r ↦ ΦR + ∫ s in x (Fin.last N)..r, discretePotentialDeriv G x g0 ρh s := by
    ext r; rw [discretePotential_def, intervalIntegral.integral_symm (x (Fin.last N)) r]; ring
  rw [heq]; exact continuousOn_const.add hprim

/-- On `(x 0, x N)`, `discretePotential` has derivative equal to `discretePotentialDeriv`. -/
theorem hasDerivAt_discretePotential {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρh : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρh)
    {r : ℝ} (hr : r ∈ Set.Ioo (x 0) (x (Fin.last N))) :
    HasDerivAt (discretePotential G x g0 ΦR ρh) (discretePotentialDeriv G x g0 ρh r) r := by
  have hint := intervalIntegrable_discretePotentialDeriv G hx hbc hρ
  have hcont_on := continuousOn_discretePotentialDeriv G hx hbc hρ
  have hmeas : StronglyMeasurableAtFilter (discretePotentialDeriv G x g0 ρh) (𝓝 r) volume :=
    (hcont_on.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
  have hint_r := hint.mono_set (by
    rw [uIcc_of_le hr.2.le, uIcc_of_le (hx.monotone (Fin.zero_le _))]
    exact Icc_subset_Icc hr.1.le le_rfl)
  have hleft := intervalIntegral.integral_hasDerivAt_left hint_r hmeas
    (hcont_on.continuousAt (Icc_mem_nhds hr.1 hr.2))
  exact (hleft.const_sub ΦR).congr_deriv (by ring)

/-- On `meshOpenCell x j`, `discreteGravFlux` has derivative `4 π G ρ_{h,j}(r) r^2`. -/
theorem hasDerivAt_discreteGravFlux_openCell {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (g0 : ℝ) (ρh : Fin N → ℝ[X]) {j : Fin N} {r : ℝ}
    (hr : r ∈ meshOpenCell x j) :
    HasDerivAt (discreteGravFlux G x g0 ρh) (4 * Real.pi * G * (ρh j).eval r * r ^ 2) r := by
  have hcell_rec : ∀ᶠ s in 𝓝 r, discreteGravFlux G x g0 ρh s =
      discreteGravFlux G x g0 ρh (x j.castSucc) +
        4 * Real.pi * G * ∫ τ in x j.castSucc..s, (ρh j).eval τ * τ ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact discreteGravFlux_cell_rec G hx g0 ρh (Ioo_subset_Icc_self hs)
  have hpoly_cont : Continuous (fun τ ↦ (ρh j).eval τ * τ ^ 2) :=
    (poly_eval_continuous (ρh j)).mul (continuous_pow 2)
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (hpoly_cont.intervalIntegrable (x j.castSucc) r)
    (hpoly_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hpoly_cont.continuousAt
  refine (((hprim.const_mul (4 * Real.pi * G)).const_add
    (discreteGravFlux G x g0 ρh (x j.castSucc))).congr_of_eventuallyEq hcell_rec).congr_deriv
    (by ring)

/-- `discretePotential` solves the radial Poisson ODE on every open cell `meshOpenCell x j`. -/
theorem satisfiesSphericalPoisson_discretePotential {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρh : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρh) {j : Fin N} {r : ℝ}
    (hr : r ∈ meshOpenCell x j) :
    SatisfiesSphericalPoisson G (fun s ↦ (ρh j).eval s) (discretePotential G x g0 ΦR ρh) r := by
  rw [satisfiesSphericalPoisson_iff]
  have hr_ne : r ≠ 0 := (lt_of_le_of_lt (hbc.vertex_nonneg hx j.castSucc) hr.1).ne'
  have hopen : meshOpenCell x j ⊆ Set.Ioo (x 0) (x (Fin.last N)) := fun s hs ↦
    ⟨lt_of_le_of_lt (hx.monotone (Fin.zero_le _)) hs.1,
      lt_of_lt_of_le hs.2 (hx.monotone (Fin.le_last _))⟩
  have hcongr : (fun s ↦ s ^ 2 * deriv (discretePotential G x g0 ΦR ρh) s) =ᶠ[𝓝 r]
      discreteGravFlux G x g0 ρh := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    have hs_oo := hopen hs
    rw [(hasDerivAt_discretePotential G hx hbc ΦR hρ hs_oo).deriv,
      mul_sq_discretePotentialDeriv G hbc ρh (Ioo_subset_Icc_self hs_oo)]
  rw [hcongr.deriv_eq, (hasDerivAt_discreteGravFlux_openCell G hx g0 ρh hr).deriv]
  field_simp [hr_ne]

/-- `discreteGravFlux` vanishes for zero inner flux `g0 = 0` and zero density `ρh = 0`. -/
@[simp, grind =] theorem discreteGravFlux_zero {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) :
    discreteGravFlux G x 0 (0 : Fin N → ℝ[X]) = 0 := by
  ext r; simp [discreteGravFlux_def, evalBrokenPoly_apply]

/-- Additivity of `discreteGravFlux` in `(g0, ρh)` on `[x 0, x N]`. -/
theorem discreteGravFlux_add {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (g₁ g₂ : ℝ) (ρ₁ ρ₂ : Fin N → ℝ[X]) {r : ℝ}
    (hr : r ∈ Set.Icc (x 0) (x (Fin.last N))) :
    discreteGravFlux G x (g₁ + g₂) (ρ₁ + ρ₂) r =
      discreteGravFlux G x g₁ ρ₁ r + discreteGravFlux G x g₂ ρ₂ r := by
  have hx0_dom : x 0 ∈ Set.Icc (x 0) (x (Fin.last N)) :=
    Set.left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))
  have hsum_eval : ∀ τ : ℝ, evalBrokenPoly x (ρ₁ + ρ₂) τ * τ ^ 2 =
      evalBrokenPoly x ρ₁ τ * τ ^ 2 + evalBrokenPoly x ρ₂ τ * τ ^ 2 := fun τ ↦ by
    simp only [evalBrokenPoly_apply, Pi.add_apply, Polynomial.eval_add, Set.indicator_add]
    rw [Finset.sum_add_distrib]; ring
  simp_rw [discreteGravFlux_def, hsum_eval]
  rw [intervalIntegral.integral_add
    (intervalIntegrable_evalBrokenPoly_mul_r_sq_sub hx ρ₁ hx0_dom hr)
    (intervalIntegrable_evalBrokenPoly_mul_r_sq_sub hx ρ₂ hx0_dom hr)]; ring

/-- Scalar homogeneity of `discreteGravFlux` in `(g0, ρh)`. -/
theorem discreteGravFlux_smul {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (c g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discreteGravFlux G x (c * g0) (c • ρh) r = c * discreteGravFlux G x g0 ρh r := by
  have hsmul_eval : ∀ τ : ℝ, evalBrokenPoly x (c • ρh) τ * τ ^ 2 =
      c * (evalBrokenPoly x ρh τ * τ ^ 2) := fun τ ↦ by
    simp only [evalBrokenPoly_apply, Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul]
    have hsum : (∑ j : Fin N, (meshHalfOpenCell x j).indicator (fun τ ↦ c * (ρh j).eval τ) τ) =
        c * ∑ j : Fin N, (meshHalfOpenCell x j).indicator (fun τ ↦ (ρh j).eval τ) τ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hτ : τ ∈ meshHalfOpenCell x j <;> simp [hτ]
    rw [hsum]; ring
  simp_rw [discreteGravFlux_def, hsmul_eval, intervalIntegral.integral_const_mul]; ring

/-- Additivity of `discretePotentialDeriv` in `ρh` when `g0 = 0` on `[x 0, x N]`. -/
theorem discretePotentialDeriv_add {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (ρ₁ ρ₂ : Fin N → ℝ[X]) {r : ℝ} (hr : r ∈ Set.Icc (x 0) (x (Fin.last N))) :
    discretePotentialDeriv G x 0 (ρ₁ + ρ₂) r =
      discretePotentialDeriv G x 0 ρ₁ r + discretePotentialDeriv G x 0 ρ₂ r := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hadd := discreteGravFlux_add G hx 0 0 ρ₁ ρ₂ hr
    rw [add_zero] at hadd
    simp only [discretePotentialDeriv_def, ite_eq_right hr0, hadd]; ring

/-- Scalar homogeneity of `discretePotentialDeriv` in `(g0, ρh)`. -/
theorem discretePotentialDeriv_smul {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (c g0 : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discretePotentialDeriv G x (c * g0) (c • ρh) r = c * discretePotentialDeriv G x g0 ρh r := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · simp only [discretePotentialDeriv_def, ite_eq_right hr0, discreteGravFlux_smul]; ring

/-- Subtraction linearity of `discretePotentialDeriv` in `ρh` when `g0 = 0` on `[x 0, x N]`. -/
theorem discretePotentialDeriv_sub {N : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (ρ₁ ρ₂ : Fin N → ℝ[X]) {r : ℝ} (hr : r ∈ Set.Icc (x 0) (x (Fin.last N))) :
    discretePotentialDeriv G x 0 (ρ₁ - ρ₂) r =
      discretePotentialDeriv G x 0 ρ₁ r - discretePotentialDeriv G x 0 ρ₂ r := by
  have hneg := discretePotentialDeriv_smul G x (-1) 0 ρ₂ r
  simp only [mul_zero, neg_smul, one_smul, neg_mul, one_mul] at hneg
  rw [sub_eq_add_neg, discretePotentialDeriv_add G hx ρ₁ (-ρ₂) hr, hneg, sub_eq_add_neg]

/-- Affine shift of `discretePotential` by the outer boundary potential `ΦR`. -/
theorem discretePotential_eq_add_zero {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discretePotential G x g0 ΦR ρh r = ΦR + discretePotential G x g0 0 ρh r := by
  simp only [discretePotential_def]; ring

/-- Additivity of `discretePotential` in `ρh` for zero boundary data `(g0, ΦR) = (0, 0)`. -/
theorem discretePotential_add {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (hbc : ValidRadialPoissonBC x 0) {ρ₁ ρ₂ : Fin N → ℝ[X]}
    (hρ₁ : IsBrokenPoly k ρ₁) (hρ₂ : IsBrokenPoly k ρ₂)
    {r : ℝ} (hr : r ∈ Set.Icc (x 0) (x (Fin.last N))) :
    discretePotential G x 0 0 (ρ₁ + ρ₂) r =
      discretePotential G x 0 0 ρ₁ r + discretePotential G x 0 0 ρ₂ r := by
  have hsub : ∀ ρ, IsBrokenPoly k ρ → IntervalIntegrable (discretePotentialDeriv G x 0 ρ)
      volume r (x (Fin.last N)) := fun ρ hρ ↦
    (intervalIntegrable_discretePotentialDeriv G hx hbc hρ).mono_set (by
      rw [uIcc_of_le hr.2, uIcc_of_le (hx.monotone (Fin.zero_le _))]
      exact Icc_subset_Icc hr.1 le_rfl)
  have hcongr : (∫ s in r..x (Fin.last N), discretePotentialDeriv G x 0 (ρ₁ + ρ₂) s) =
      ∫ s in r..x (Fin.last N),
        (discretePotentialDeriv G x 0 ρ₁ s + discretePotentialDeriv G x 0 ρ₂ s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.2] at hs
      exact discretePotentialDeriv_add G hx ρ₁ ρ₂ ⟨hr.1.trans hs.1, hs.2⟩
  simp only [discretePotential_def, hcongr,
    intervalIntegral.integral_add (hsub ρ₁ hρ₁) (hsub ρ₂ hρ₂)]; ring

/-- Scalar homogeneity of `discretePotential` in `ρh` for `(g0, ΦR) = (0, 0)`. -/
theorem discretePotential_smul {N : ℕ} (G : ℝ) (x : Fin (N + 1) → ℝ) (c : ℝ)
    (ρh : Fin N → ℝ[X]) (r : ℝ) :
    discretePotential G x 0 0 (c • ρh) r = c * discretePotential G x 0 0 ρh r := by
  have hcongr : (∫ s in r..x (Fin.last N), discretePotentialDeriv G x 0 (c • ρh) s) =
      ∫ s in r..x (Fin.last N), c * discretePotentialDeriv G x 0 ρh s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simpa using discretePotentialDeriv_smul G x c 0 ρh s
  simp only [discretePotential_def, hcongr, intervalIntegral.integral_const_mul]; ring

/-- Exact cellwise bilinear Green / reciprocity identity for pairs of discrete radial potentials
and densities on cell `j`. -/
theorem discretePotential_green_cell {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g₁ g₂ : ℝ}
    (hbc₁ : ValidRadialPoissonBC x g₁) (hbc₂ : ValidRadialPoissonBC x g₂)
    (ΦR₁ ΦR₂ : ℝ) {ρ₁ ρ₂ : Fin N → ℝ[X]} (hρ₁ : IsBrokenPoly k ρ₁) (hρ₂ : IsBrokenPoly k ρ₂)
    (j : Fin N) :
    let F₁ := discreteGravFlux G x g₁ ρ₁
    let F₂ := discreteGravFlux G x g₂ ρ₂
    let Φ₁ := discretePotential G x g₁ ΦR₁ ρ₁
    let Φ₂ := discretePotential G x g₂ ΦR₂ ρ₂
    4 * Real.pi * G *
        (∫ r in x j.castSucc..x j.succ,
          ((ρ₁ j).eval r * Φ₂ r - (ρ₂ j).eval r * Φ₁ r) * r ^ 2) =
      (F₁ (x j.succ) * Φ₂ (x j.succ) - F₂ (x j.succ) * Φ₁ (x j.succ)) -
        (F₁ (x j.castSucc) * Φ₂ (x j.castSucc) - F₂ (x j.castSucc) * Φ₁ (x j.castSucc)) := by
  intro F₁ F₂ Φ₁ Φ₂
  let W : ℝ → ℝ := fun r ↦ F₁ r * Φ₂ r - F₂ r * Φ₁ r
  let g : ℝ → ℝ := fun r ↦
    4 * Real.pi * G * (((ρ₁ j).eval r * Φ₂ r - (ρ₂ j).eval r * Φ₁ r) * r ^ 2)
  have hcell_sub : meshCell x j ⊆ Set.Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hΦ₁_cont := (continuousOn_discretePotential G hx hbc₁ ΦR₁ hρ₁).mono hcell_sub
  have hΦ₂_cont := (continuousOn_discretePotential G hx hbc₂ ΦR₂ hρ₂).mono hcell_sub
  have hF_cont : ∀ (g0 : ℝ) (ρ : Fin N → ℝ[X]),
      ContinuousOn (discreteGravFlux G x g0 ρ) (meshCell x j) := fun g0 ρ ↦ by
    have hprim : ContinuousOn (fun r ↦ discreteGravFlux G x g0 ρ (x j.castSucc) + 4 * Real.pi * G *
          ∫ τ in x j.castSucc..r, (ρ j).eval τ * τ ^ 2) (meshCell x j) := by
      refine continuousOn_const.add (continuousOn_const.mul ?_)
      rw [meshCell_apply, ← uIcc_of_le (hx.le_succ j)]
      exact intervalIntegral.continuousOn_primitive_interval'
        (((poly_eval_continuous (ρ j)).mul (continuous_pow 2)).intervalIntegrable _ _)
        left_mem_uIcc
    exact hprim.congr (f := fun r ↦ discreteGravFlux G x g0 ρ (x j.castSucc) +
        4 * Real.pi * G * ∫ τ in x j.castSucc..r, (ρ j).eval τ * τ ^ 2)
      fun r hr ↦ discreteGravFlux_cell_rec G hx g0 ρ hr
  have hW_cont : ContinuousOn W (meshCell x j) :=
    ((hF_cont g₁ ρ₁).mul hΦ₂_cont).sub ((hF_cont g₂ ρ₂).mul hΦ₁_cont)
  have hg_int : IntervalIntegrable g volume (x j.castSucc) (x j.succ) :=
    (continuousOn_const.mul ((((poly_eval_continuous (ρ₁ j)).continuousOn.mul hΦ₂_cont).sub
      ((poly_eval_continuous (ρ₂ j)).continuousOn.mul hΦ₁_cont)).mul
      (continuousOn_id.pow 2))).intervalIntegrable_of_Icc (hx.le_succ j)
  have hW_deriv : ∀ r ∈ meshOpenCell x j, HasDerivAt W (g r) r := by
    intro r hr
    have hr_dom : r ∈ Set.Ioo (x 0) (x (Fin.last N)) :=
      ⟨lt_of_le_of_lt (hx.monotone (Fin.zero_le _)) hr.1,
        lt_of_lt_of_le hr.2 (hx.monotone (Fin.le_last _))⟩
    have hr_cc := Ioo_subset_Icc_self hr_dom
    have hmul := ((hasDerivAt_discreteGravFlux_openCell G hx g₁ ρ₁ hr).mul
        (hasDerivAt_discretePotential G hx hbc₂ ΦR₂ hρ₂ hr_dom)).sub
      ((hasDerivAt_discreteGravFlux_openCell G hx g₂ ρ₂ hr).mul
        (hasDerivAt_discretePotential G hx hbc₁ ΦR₁ hρ₁ hr_dom))
    have hcancel : F₁ r * discretePotentialDeriv G x g₂ ρ₂ r -
        F₂ r * discretePotentialDeriv G x g₁ ρ₁ r = 0 := by
      have hm1 := mul_sq_discretePotentialDeriv G hbc₁ ρ₁ hr_cc
      have hm2 := mul_sq_discretePotentialDeriv G hbc₂ ρ₂ hr_cc
      dsimp only [F₁, F₂]; rw [← hm1, ← hm2]; ring
    refine hmul.congr_deriv ?_; dsimp only [g, F₁, F₂]; linarith [hcancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hx.le_succ j)
    hW_cont hW_deriv hg_int
  rw [show 4 * Real.pi * G * (∫ r in x j.castSucc..x j.succ,
      ((ρ₁ j).eval r * Φ₂ r - (ρ₂ j).eval r * Φ₁ r) * r ^ 2) =
    ∫ r in x j.castSucc..x j.succ, g r from (intervalIntegral.integral_const_mul _ _).symm, hftc]

/-- Global bilinear Green / reciprocity identity for `discretePotential` with `x 0 = 0` and
`g0 = 0`. -/
theorem discretePotential_green_global {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (ΦR₁ ΦR₂ : ℝ)
    {ρ₁ ρ₂ : Fin N → ℝ[X]} (hρ₁ : IsBrokenPoly k ρ₁) (hρ₂ : IsBrokenPoly k ρ₂) :
    let F₁ := discreteGravFlux G x 0 ρ₁; let F₂ := discreteGravFlux G x 0 ρ₂
    let Φ₁ := discretePotential G x 0 ΦR₁ ρ₁; let Φ₂ := discretePotential G x 0 ΦR₂ ρ₂
    4 * Real.pi * G * (∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
        ((ρ₁ j).eval r * Φ₂ r - (ρ₂ j).eval r * Φ₁ r) * r ^ 2) =
      F₁ (x (Fin.last N)) * ΦR₂ - F₂ (x (Fin.last N)) * ΦR₁ := by
  intro F₁ F₂ Φ₁ Φ₂; have hbc : ValidRadialPoissonBC x 0 := Or.inl ⟨hx0, rfl⟩
  rw [Finset.mul_sum]
  have hcell : ∀ j : Fin N, 4 * Real.pi * G * (∫ r in x j.castSucc..x j.succ,
      ((ρ₁ j).eval r * Φ₂ r - (ρ₂ j).eval r * Φ₁ r) * r ^ 2) =
      (F₁ (x j.succ) * Φ₂ (x j.succ) - F₂ (x j.succ) * Φ₁ (x j.succ)) -
        (F₁ (x j.castSucc) * Φ₂ (x j.castSucc) - F₂ (x j.castSucc) * Φ₁ (x j.castSucc)) :=
    fun j ↦ discretePotential_green_cell G hx hbc hbc ΦR₁ ΦR₂ hρ₁ hρ₂ j
  simp_rw [hcell]
  let W : Fin (N + 1) → ℝ := fun m ↦ F₁ (x m) * Φ₂ (x m) - F₂ (x m) * Φ₁ (x m)
  change (∑ j : Fin N, (W j.succ - W j.castSucc)) =
    F₁ (x (Fin.last N)) * ΦR₂ - F₂ (x (Fin.last N)) * ΦR₁
  rw [fin_sum_sub W]
  have hW0 : W 0 = 0 := by simp [W, F₁, F₂, discreteGravFlux_def, hx0]
  have hWlast : W (Fin.last N) = F₁ (x (Fin.last N)) * ΦR₂ - F₂ (x (Fin.last N)) * ΦR₁ := by
    simp [W, Φ₁, Φ₂]
  rw [hW0, sub_zero, hWlast]

/-- Symmetry of the `r^2`-weighted potential pairing for `x 0 = 0` and `(g0, ΦR) = (0, 0)`. -/
theorem discretePotential_green_global_zero_bc {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    {ρ₁ ρ₂ : Fin N → ℝ[X]} (hρ₁ : IsBrokenPoly k ρ₁) (hρ₂ : IsBrokenPoly k ρ₂) :
    let Φ₁ := discretePotential G x 0 0 ρ₁; let Φ₂ := discretePotential G x 0 0 ρ₂
    4 * Real.pi * G * (∑ j : Fin N, ∫ r in x j.castSucc..x j.succ,
        ((ρ₁ j).eval r * Φ₂ r - (ρ₂ j).eval r * Φ₁ r) * r ^ 2) = 0 := by
  have hglob := discretePotential_green_global G hx hx0 0 0 hρ₁ hρ₂
  simpa using hglob

end DiscretePoisson

end Papers.arxiv_2205_04448
