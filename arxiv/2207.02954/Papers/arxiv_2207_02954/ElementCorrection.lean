module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Reference Elements, Barycentric Differentiation, and FR Correction Functions

Reference-to-physical affine mappings, barycentric weights and differentiation-matrix identities,
Vandermonde face extrapolation vectors, Radau and $g_2$ flux reconstruction correction
polynomials, and continuous flux polynomial differentiation in operator form.

## Main declarations

* `Papers.«arxiv-2207.02954».elemMap`, `Papers.«arxiv-2207.02954».refCoord`:
  affine coordinate map between `[0, 1]` and an element `[xL, xR]` with inverse and derivative
  identities.
* `Papers.«arxiv-2207.02954».barycentricWeight`,
  `Papers.«arxiv-2207.02954».derivMatrix_offDiag_eq_barycentric`,
  `Papers.«arxiv-2207.02954».derivMatrix_diag_eq_neg_sum`,
  `Papers.«arxiv-2207.02954».deriv_nodalReconstruct_elemMap`:
  barycentric formulas for `Lagrange.derivMatrix` and physical spatial derivatives of nodal
  reconstructions.
* `Papers.«arxiv-2207.02954».vandermondeLeft`,
  `Papers.«arxiv-2207.02954».vandermondeRight`: face extrapolation vectors $V_L, V_R$
  at `ξ = 0` and `ξ = 1`.
* `Papers.«arxiv-2207.02954».IsCorrectionPair`,
  `Papers.«arxiv-2207.02954».radauLeftPoly`,
  `Papers.«arxiv-2207.02954».radauRightPoly`,
  `Papers.«arxiv-2207.02954».g2LeftPoly`,
  `Papers.«arxiv-2207.02954».g2RightPoly`: endpoint conditions, degree `N + 1`, and
  reflection symmetry for Radau (`N ≥ 0`) and $g_2$ (`1 ≤ N`) correction polynomials.
* `Papers.«arxiv-2207.02954».discontFluxPoly`,
  `Papers.«arxiv-2207.02954».continuousFluxPoly`,
  `Papers.«arxiv-2207.02954».corrDerivVec`,
  `Papers.«arxiv-2207.02954».frDiffMatrix`,
  `Papers.«arxiv-2207.02954».continuousFluxPoly_deriv_eq_frDiffMatrix`: continuous flux
  reconstruction and exact differentiation-operator identity, instantiated on Gauss–Legendre and
  Gauss–Lobatto–Legendre nodes.

## Source correspondence

* `paper.tex` (`\label{sec:scl}`, `\label{eq:VlVr}`,
  `\label{sec:rk}`, `\label{sec:reconstruction}`, `\label{eq:fder}`):
  `elemMap`, `refCoord`, `barycentricWeight`, `derivMatrix_offDiag_eq_barycentric`,
  `derivMatrix_diag_eq_neg_sum`, `vandermondeLeft`, `vandermondeRight`, `IsCorrectionPair`,
  `radauLeftPoly`, `radauRightPoly`, `g2LeftPoly`, `g2RightPoly`, `discontFluxPoly`,
  `continuousFluxPoly`, `corrDerivVec`, `frDiffMatrix`,
  `continuousFluxPoly_deriv_eq_frDiffMatrix`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2207_02954

/-! ### 1. Reference-to-Physical Element Coordinate Mapping -/

section ElementMap

/-- Affine map from reference coordinate `ξ ∈ [0, 1]` to physical coordinate in `[xL, xR]`:
`ξ ↦ xL + (xR - xL) * ξ`. -/
def elemMap (xL xR ξ : ℝ) : ℝ :=
  xL + (xR - xL) * ξ

theorem elemMap_def (xL xR ξ : ℝ) : elemMap xL xR ξ = xL + (xR - xL) * ξ := rfl

@[grind =]
theorem elemMap_apply (xL xR ξ : ℝ) : elemMap xL xR ξ = xL + (xR - xL) * ξ := rfl

@[simp]
theorem elemMap_zero (xL xR : ℝ) : elemMap xL xR 0 = xL := by
  simp [elemMap_apply]

@[simp]
theorem elemMap_one (xL xR : ℝ) : elemMap xL xR 1 = xR := by
  simp [elemMap_apply]

/-- Mapping `[0, 1]` into `[xL, xR]` when `xL ≤ xR`. -/
theorem elemMap_mem_Icc {xL xR ξ : ℝ} (hle : xL ≤ xR) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    elemMap xL xR ξ ∈ Set.Icc xL xR := by
  rw [elemMap_apply, Set.mem_Icc]
  exact ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩

/-- Affine map from physical coordinate `x` in `[xL, xR]` to reference coordinate on `[0, 1]`:
`x ↦ (x - xL) / (xR - xL)`. -/
noncomputable def refCoord (xL xR x : ℝ) : ℝ :=
  (x - xL) / (xR - xL)

theorem refCoord_def (xL xR x : ℝ) : refCoord xL xR x = (x - xL) / (xR - xL) := rfl

@[grind =]
theorem refCoord_apply (xL xR x : ℝ) : refCoord xL xR x = (x - xL) / (xR - xL) := rfl

@[simp]
theorem refCoord_left (xL xR : ℝ) : refCoord xL xR xL = 0 := by
  simp [refCoord_apply]

theorem refCoord_right {xL xR : ℝ} (hdx : xR - xL ≠ 0) : refCoord xL xR xR = 1 := by
  rw [refCoord_apply, div_self hdx]

theorem refCoord_elemMap {xL xR ξ : ℝ} (hdx : xR - xL ≠ 0) :
    refCoord xL xR (elemMap xL xR ξ) = ξ := by
  rw [refCoord_apply, elemMap_apply, add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ hdx]

theorem elemMap_refCoord {xL xR x : ℝ} (hdx : xR - xL ≠ 0) :
    elemMap xL xR (refCoord xL xR x) = x := by
  rw [elemMap_apply, refCoord_apply, mul_div_cancel₀ _ hdx]; ring

theorem refCoord_mem_Icc {xL xR x : ℝ} (hlt : xL < xR) (hx : x ∈ Set.Icc xL xR) :
    refCoord xL xR x ∈ Set.Icc (0 : ℝ) 1 := by
  have hdx : 0 < xR - xL := sub_pos.mpr hlt
  rw [refCoord_apply, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hdx.le, (div_le_one hdx).mpr (sub_le_sub_right hx.2 xL)⟩

theorem hasDerivAt_elemMap (xL xR ξ : ℝ) :
    HasDerivAt (elemMap xL xR) (xR - xL) ξ := by
  rw [show elemMap xL xR = fun t ↦ xL + (xR - xL) * t from funext (elemMap_apply xL xR)]
  simpa using ((hasDerivAt_id ξ).const_mul (xR - xL)).const_add xL

theorem hasDerivAt_refCoord (xL xR x : ℝ) :
    HasDerivAt (refCoord xL xR) (xR - xL)⁻¹ x := by
  rw [show refCoord xL xR = fun t ↦ (t - xL) / (xR - xL) from funext (refCoord_apply xL xR)]
  simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const xL).div_const (xR - xL)

end ElementMap

/-! ### 2. Barycentric Weights and Lagrange Differentiation Matrix Identities -/

section BarycentricAndDerivMatrix

/-- Barycentric interpolation weight $W_i = \bigl(\prod_{j \ne i} (\xi_i - \xi_j)\bigr)^{-1}$ for
nodes `ξ : Fin (N + 1) → ℝ`. -/
noncomputable def barycentricWeight {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (ξ i - ξ j))⁻¹

theorem barycentricWeight_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    barycentricWeight ξ = fun i ↦ (∏ j ∈ Finset.univ.erase i, (ξ i - ξ j))⁻¹ := rfl

@[simp, grind =]
theorem barycentricWeight_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    barycentricWeight ξ i = (∏ j ∈ Finset.univ.erase i, (ξ i - ξ j))⁻¹ := rfl

/-- When nodes `ξ` are pairwise distinct, every barycentric weight `barycentricWeight ξ i` is
nonzero. -/
theorem barycentricWeight_ne_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (i : Fin (N + 1)) : barycentricWeight ξ i ≠ 0 := by
  rw [barycentricWeight_apply]
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  exact sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (hξ h).symm)

private lemma deriv_basisDivisor_eval (a b x : ℝ) :
    (Lagrange.basisDivisor a b).derivative.eval x = (a - b)⁻¹ := by
  rw [Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C]

/-- **Barycentric formula for off-diagonal entries of `Lagrange.derivMatrix`**:
for pairwise distinct nodes `ξ : Fin (N + 1) → ℝ` and `i ≠ j`,
$D_{ij} = \frac{W_j}{W_i} \frac{1}{\xi_i - \xi_j}$. -/
theorem derivMatrix_offDiag_eq_barycentric {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) {i j : Fin (N + 1)} (hij : i ≠ j) :
    Lagrange.derivMatrix ξ i j =
      barycentricWeight ξ j / barycentricWeight ξ i * (ξ i - ξ j)⁻¹ := by
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  set s := (Finset.univ.erase j).erase i
  have hs_eq : (Finset.univ.erase i).erase j = s := Finset.erase_right_comm
  have hsplit : Lagrange.basis Finset.univ ξ j =
      Lagrange.basisDivisor (ξ j) (ξ i) * ∏ k ∈ s, Lagrange.basisDivisor (ξ j) (ξ k) := by
    rw [Lagrange.basis, ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
  have hderiv : (Lagrange.basis Finset.univ ξ j).derivative.eval (ξ i) =
      (ξ j - ξ i)⁻¹ * ∏ k ∈ s, (ξ i - ξ k) / (ξ j - ξ k) := by
    rw [hsplit, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Lagrange.eval_basisDivisor_right, zero_mul, add_zero,
      deriv_basisDivisor_eval, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [Lagrange.basisDivisor, div_eq_inv_mul, mul_comm]
  have hwi : (barycentricWeight ξ i)⁻¹ = (ξ i - ξ j) * ∏ k ∈ s, (ξ i - ξ k) := by
    rw [barycentricWeight_apply, inv_inv, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
      hs_eq]
  have hwj : (barycentricWeight ξ j)⁻¹ = (ξ j - ξ i) * ∏ k ∈ s, (ξ j - ξ k) := by
    rw [barycentricWeight_apply, inv_inv, ← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
  have hwi_ne : (barycentricWeight ξ i)⁻¹ ≠ 0 :=
    inv_ne_zero (barycentricWeight_ne_zero hξ i)
  have hwj_ne : (barycentricWeight ξ j)⁻¹ ≠ 0 :=
    inv_ne_zero (barycentricWeight_ne_zero hξ j)
  have hij_ne : ξ i - ξ j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hξ h))
  have hji_ne : ξ j - ξ i ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hξ h).symm)
  have hprod_j_ne : ∏ k ∈ s, (ξ j - ξ k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hwj; exact hwj_ne hwj
  rw [Lagrange.derivMatrix_apply, hderiv, Finset.prod_div_distrib]
  have hpi : ∏ k ∈ s, (ξ i - ξ k) = (barycentricWeight ξ i)⁻¹ / (ξ i - ξ j) := by
    rw [hwi]; field_simp [hij_ne]
  have hpj : ∏ k ∈ s, (ξ j - ξ k) = (barycentricWeight ξ j)⁻¹ / (ξ j - ξ i) := by
    rw [hwj]; field_simp [hji_ne]
  rw [hpi, hpj]
  field_simp [hwi_ne, hwj_ne, hij_ne, hji_ne]

/-- **Negative row-sum diagonal formula for `Lagrange.derivMatrix`**:
$D_{ii} = -\sum_{j \ne i} D_{ij}$ for pairwise distinct nodes `ξ`. -/
theorem derivMatrix_diag_eq_neg_sum {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (i : Fin (N + 1)) :
    Lagrange.derivMatrix ξ i i = -∑ j ∈ Finset.univ.erase i, Lagrange.derivMatrix ξ i j := by
  have hsum := Lagrange.derivMatrix_row_sum_eq_zero hξ i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  linarith

/-- **Physical spatial derivative of a nodal reconstruction at solution points**:
for `xR - xL ≠ 0`, differentiating `x ↦ Lagrange.nodalReconstruct ξ u (refCoord xL xR x)` at
`elemMap xL xR (ξ i)` produces `(xR - xL)⁻¹ • ∑ j, Lagrange.derivMatrix ξ i j • u j`. -/
theorem deriv_nodalReconstruct_elemMap {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {xL xR : ℝ} (hdx : xR - xL ≠ 0) (ξ : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) → E) (i : Fin (N + 1)) :
    deriv (fun x ↦ Lagrange.nodalReconstruct ξ u (refCoord xL xR x))
        (elemMap xL xR (ξ i)) =
      (xR - xL)⁻¹ • ∑ j : Fin (N + 1), Lagrange.derivMatrix ξ i j • u j := by
  have h1 : HasDerivAt (Lagrange.nodalReconstruct ξ u)
      (∑ j : Fin (N + 1), Lagrange.derivMatrix ξ i j • u j)
      (refCoord xL xR (elemMap xL xR (ξ i))) := by
    rw [refCoord_elemMap hdx]
    exact (Lagrange.hasDerivAt_nodalReconstruct ξ u (ξ i)).congr_deriv (by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Lagrange.derivMatrix_apply])
  have hcomp := h1.scomp (elemMap xL xR (ξ i)) (hasDerivAt_refCoord xL xR (elemMap xL xR (ξ i)))
  exact hcomp.deriv

/-- Scalar specialization of `deriv_nodalReconstruct_elemMap` in matrix-vector notation:
`deriv (fun x ↦ Lagrange.nodalReconstruct ξ u (refCoord xL xR x)) (elemMap xL xR (ξ i))` equals
`(xR - xL)⁻¹ * (Lagrange.derivMatrix ξ *ᵥ u) i`. -/
theorem deriv_nodalReconstruct_elemMap_real {N : ℕ} {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (ξ : Fin (N + 1) → ℝ) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    deriv (fun x ↦ Lagrange.nodalReconstruct ξ u (refCoord xL xR x))
        (elemMap xL xR (ξ i)) =
      (xR - xL)⁻¹ * (Lagrange.derivMatrix ξ *ᵥ u) i := by
  simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using
    deriv_nodalReconstruct_elemMap hdx ξ u i

end BarycentricAndDerivMatrix

/-! ### 3. Face Extrapolation (Vandermonde) Vectors -/

section Vandermonde

/-- Left-face Vandermonde extrapolation vector $V_L = [\ell_0(0), \dots, \ell_N(0)]^\top$. -/
noncomputable def vandermondeLeft {N : ℕ} (ξ : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun j ↦ (Lagrange.basis Finset.univ ξ j).eval 0

/-- Right-face Vandermonde extrapolation vector $V_R = [\ell_0(1), \dots, \ell_N(1)]^\top$. -/
noncomputable def vandermondeRight {N : ℕ} (ξ : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun j ↦ (Lagrange.basis Finset.univ ξ j).eval 1

theorem vandermondeLeft_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    vandermondeLeft ξ = fun j ↦ (Lagrange.basis Finset.univ ξ j).eval 0 := rfl

theorem vandermondeRight_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    vandermondeRight ξ = fun j ↦ (Lagrange.basis Finset.univ ξ j).eval 1 := rfl

@[simp, grind =]
theorem vandermondeLeft_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    vandermondeLeft ξ j = (Lagrange.basis Finset.univ ξ j).eval 0 := rfl

@[simp, grind =]
theorem vandermondeRight_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    vandermondeRight ξ j = (Lagrange.basis Finset.univ ξ j).eval 1 := rfl

theorem dotProduct_vandermondeLeft_eq_nodalReconstruct {N : ℕ} (ξ u : Fin (N + 1) → ℝ) :
    vandermondeLeft ξ ⬝ᵥ u = Lagrange.nodalReconstruct ξ u 0 := by
  simp [dotProduct, vandermondeLeft_apply, Lagrange.nodalReconstruct_apply, smul_eq_mul]

theorem dotProduct_vandermondeRight_eq_nodalReconstruct {N : ℕ} (ξ u : Fin (N + 1) → ℝ) :
    vandermondeRight ξ ⬝ᵥ u = Lagrange.nodalReconstruct ξ u 1 := by
  simp [dotProduct, vandermondeRight_apply, Lagrange.nodalReconstruct_apply, smul_eq_mul]

theorem sum_vandermondeLeft_eq_one {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) :
    ∑ j : Fin (N + 1), vandermondeLeft ξ j = 1 := by
  simpa [vandermondeLeft_apply] using Lagrange.nodalReconstruct_const hξ (1 : ℝ) 0

theorem sum_vandermondeRight_eq_one {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) :
    ∑ j : Fin (N + 1), vandermondeRight ξ j = 1 := by
  simpa [vandermondeRight_apply] using Lagrange.nodalReconstruct_const hξ (1 : ℝ) 1

theorem dotProduct_vandermondeLeft_poly {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    vandermondeLeft ξ ⬝ᵥ (fun j ↦ p.eval (ξ j)) = p.eval 0 := by
  rw [dotProduct_vandermondeLeft_eq_nodalReconstruct]
  exact Lagrange.nodalReconstruct_eval_poly hξ hp 0

theorem dotProduct_vandermondeRight_poly {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    vandermondeRight ξ ⬝ᵥ (fun j ↦ p.eval (ξ j)) = p.eval 1 := by
  rw [dotProduct_vandermondeRight_eq_nodalReconstruct]
  exact Lagrange.nodalReconstruct_eval_poly hξ hp 1

end Vandermonde

/-! ### 4. Radau and `g₂` Correction Functions -/

section CorrectionFunctions

/-- Endpoint condition for left/right FR correction polynomials $(g_L, g_R)$ on `[0, 1]`:
$g_L(0) = 1$, $g_L(1) = 0$, $g_R(0) = 0$, and $g_R(1) = 1$. -/
def IsCorrectionPair (gL gR : ℝ[X]) : Prop :=
  gL.eval 0 = 1 ∧ gL.eval 1 = 0 ∧ gR.eval 0 = 0 ∧ gR.eval 1 = 1

theorem isCorrectionPair_def (gL gR : ℝ[X]) :
    IsCorrectionPair gL gR = (gL.eval 0 = 1 ∧ gL.eval 1 = 0 ∧ gR.eval 0 = 0 ∧ gR.eval 1 = 1) := rfl

@[simp, grind =]
theorem isCorrectionPair_iff (gL gR : ℝ[X]) :
    IsCorrectionPair gL gR ↔ (gL.eval 0 = 1 ∧ gL.eval 1 = 0 ∧ gR.eval 0 = 0 ∧ gR.eval 1 = 1) :=
  Iff.rfl

private noncomputable def affineUnitToSymm : ℝ[X] :=
  Polynomial.C (2 : ℝ) * Polynomial.X - 1

private lemma affineUnitToSymm_def :
    affineUnitToSymm = Polynomial.C (2 : ℝ) * Polynomial.X - 1 := rfl

private lemma affineUnitToSymm_natDegree : affineUnitToSymm.natDegree = 1 := by
  rw [affineUnitToSymm_def, show Polynomial.C (2 : ℝ) * Polynomial.X - 1 =
      Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (-1 : ℝ) by simp; ring]
  exact Polynomial.natDegree_linear (by norm_num)

private lemma affineUnitToSymm_leadingCoeff : affineUnitToSymm.leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, affineUnitToSymm_natDegree, affineUnitToSymm_def,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  norm_num

private lemma natDegree_legendre_comp_affineUnitToSymm (k : ℕ) :
    ((Polynomial.legendre k).comp affineUnitToSymm).natDegree = k := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_legendre, affineUnitToSymm_natDegree,
    mul_one]

private lemma leadingCoeff_legendre_comp_affineUnitToSymm (k : ℕ) :
    ((Polynomial.legendre k).comp affineUnitToSymm).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0
    have hev := congrArg (Polynomial.eval 1) h0
    rw [Polynomial.eval_comp, affineUnitToSymm_def, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, Polynomial.legendre_eval_one,
      Polynomial.eval_zero] at hev
    exact one_ne_zero hev)

private lemma affineUnitToSymm_comp_one_sub :
    affineUnitToSymm.comp (1 - Polynomial.X) = -affineUnitToSymm := by
  apply Polynomial.funext; intro t
  simp [affineUnitToSymm_def]; ring

private lemma legendre_comp_affine_one_sub (k : ℕ) :
    ((Polynomial.legendre k).comp affineUnitToSymm).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.legendre k).comp affineUnitToSymm := by
  rw [Polynomial.comp_assoc, affineUnitToSymm_comp_one_sub,
    show -affineUnitToSymm = (-Polynomial.X).comp affineUnitToSymm by simp,
    ← Polynomial.comp_assoc (Polynomial.legendre k) (-Polynomial.X) affineUnitToSymm,
    Polynomial.legendre_comp_neg k, Polynomial.mul_comp, Polynomial.C_comp]

private lemma radau_natDegree_aux {c : ℝ} (hc : c ≠ 0) {p q : ℝ[X]} {N : ℕ}
    (hp : p.natDegree < N + 1) (hq : q.natDegree = N + 1) (hq0 : q ≠ 0) :
    (Polynomial.C c * (p - q)).natDegree = N + 1 := by
  have hp_le : p.natDegree ≤ N := Nat.lt_succ_iff.mp hp
  have hpq_le : (p - q).natDegree ≤ N + 1 :=
    (Polynomial.natDegree_sub_le p q).trans (max_le (Nat.le_succ_of_le hp_le) hq.le)
  have hpq_coeff : (p - q).coeff (N + 1) ≠ 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hp, zero_sub, neg_ne_zero,
      ← hq, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hpq_deg : (p - q).natDegree = N + 1 :=
    le_antisymm hpq_le (Polynomial.le_natDegree_of_ne_zero hpq_coeff)
  rw [Polynomial.natDegree_C_mul hc, hpq_deg]

/-- Left Radau correction polynomial of degree `N + 1` on `[0, 1]`:
$g_L(\xi) = \frac{(-1)^N}{2}[L_N(2\xi - 1) - L_{N+1}(2\xi - 1)]$. -/
noncomputable def radauLeftPoly (N : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ N / 2) *
    ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) -
      (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))

/-- Right Radau correction polynomial of degree `N + 1` on `[0, 1]`:
$g_R(\xi) = \frac{1}{2}[L_N(2\xi - 1) + L_{N+1}(2\xi - 1)]$. -/
noncomputable def radauRightPoly (N : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) *
    ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
      (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))

theorem radauLeftPoly_def (N : ℕ) :
    radauLeftPoly N = Polynomial.C ((-1 : ℝ) ^ N / 2) *
      ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) -
        (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)) := rfl

theorem radauRightPoly_def (N : ℕ) :
    radauRightPoly N = Polynomial.C (1 / 2 : ℝ) *
      ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
        (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)) := rfl

@[grind =]
theorem radauLeftPoly_eval (N : ℕ) (ξ : ℝ) :
    (radauLeftPoly N).eval ξ =
      ((-1 : ℝ) ^ N / 2) *
        ((Polynomial.legendre N).eval (2 * ξ - 1) -
          (Polynomial.legendre (N + 1)).eval (2 * ξ - 1)) := by
  simp [radauLeftPoly_def, Polynomial.eval_comp]

@[grind =]
theorem radauRightPoly_eval (N : ℕ) (ξ : ℝ) :
    (radauRightPoly N).eval ξ =
      (1 / 2 : ℝ) *
        ((Polynomial.legendre N).eval (2 * ξ - 1) +
          (Polynomial.legendre (N + 1)).eval (2 * ξ - 1)) := by
  simp [radauRightPoly_def, Polynomial.eval_comp]

/-- Exact symmetry `radauRightPoly N = (radauLeftPoly N).comp (1 - X)`. -/
theorem radauRightPoly_eq_comp_one_sub (N : ℕ) :
    radauRightPoly N = (radauLeftPoly N).comp (1 - Polynomial.X) := by
  rw [radauLeftPoly_def, radauRightPoly_def, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sub_comp]
  change _ = Polynomial.C ((-1 : ℝ) ^ N / 2) *
    (((Polynomial.legendre N).comp affineUnitToSymm).comp (1 - Polynomial.X) -
      ((Polynomial.legendre (N + 1)).comp affineUnitToSymm).comp (1 - Polynomial.X))
  rw [legendre_comp_affine_one_sub N, legendre_comp_affine_one_sub (N + 1)]
  rw [show Polynomial.C ((-1 : ℝ) ^ (N + 1)) = -Polynomial.C ((-1 : ℝ) ^ N) by
    rw [pow_succ, mul_neg_one, Polynomial.C_neg]]
  have hpow : ((-1 : ℝ) ^ N) * (-1 : ℝ) ^ N = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  calc
    Polynomial.C (1 / 2 : ℝ) *
        ((Polynomial.legendre N).comp affineUnitToSymm +
          (Polynomial.legendre (N + 1)).comp affineUnitToSymm)
        = Polynomial.C ((-1 : ℝ) ^ N / 2 * (-1 : ℝ) ^ N) *
            ((Polynomial.legendre N).comp affineUnitToSymm +
              (Polynomial.legendre (N + 1)).comp affineUnitToSymm) := by
            congr 2; rw [div_mul_eq_mul_div, hpow]
    _ = Polynomial.C ((-1 : ℝ) ^ N / 2) *
          (Polynomial.C ((-1 : ℝ) ^ N) * (Polynomial.legendre N).comp affineUnitToSymm -
            -Polynomial.C ((-1 : ℝ) ^ N) *
              (Polynomial.legendre (N + 1)).comp affineUnitToSymm) := by
          simp only [Polynomial.C_mul]; ring

theorem radauRightPoly_eval_eq_left_one_sub (N : ℕ) (ξ : ℝ) :
    (radauRightPoly N).eval ξ = (radauLeftPoly N).eval (1 - ξ) := by
  rw [radauRightPoly_eq_comp_one_sub, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]

@[simp]
theorem radauLeftPoly_eval_zero (N : ℕ) : (radauLeftPoly N).eval 0 = 1 := by
  rw [radauLeftPoly_eval, mul_zero, zero_sub, Polynomial.legendre_eval_neg_one,
    Polynomial.legendre_eval_neg_one, pow_succ, mul_neg_one]
  have hpow : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  linarith [show (-1 : ℝ) ^ N / 2 * ((-1) ^ N - -(-1) ^ N) = (-1) ^ N * (-1) ^ N by ring]

@[simp]
theorem radauLeftPoly_eval_one (N : ℕ) : (radauLeftPoly N).eval 1 = 0 := by
  rw [radauLeftPoly_eval, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
    Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, sub_self, mul_zero]

@[simp]
theorem radauRightPoly_eval_zero (N : ℕ) : (radauRightPoly N).eval 0 = 0 := by
  rw [radauRightPoly_eval_eq_left_one_sub, sub_zero, radauLeftPoly_eval_one]

@[simp]
theorem radauRightPoly_eval_one (N : ℕ) : (radauRightPoly N).eval 1 = 1 := by
  rw [radauRightPoly_eval_eq_left_one_sub, sub_self, radauLeftPoly_eval_zero]

theorem isCorrectionPair_radau (N : ℕ) :
    IsCorrectionPair (radauLeftPoly N) (radauRightPoly N) :=
  ⟨radauLeftPoly_eval_zero N, radauLeftPoly_eval_one N,
    radauRightPoly_eval_zero N, radauRightPoly_eval_one N⟩

theorem natDegree_radauLeftPoly (N : ℕ) : (radauLeftPoly N).natDegree = N + 1 := by
  rw [radauLeftPoly_def]
  change (Polynomial.C ((-1 : ℝ) ^ N / 2) *
      ((Polynomial.legendre N).comp affineUnitToSymm -
        (Polynomial.legendre (N + 1)).comp affineUnitToSymm)).natDegree = N + 1
  have hhc : (-1 : ℝ) ^ N / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  have hp_lt : ((Polynomial.legendre N).comp affineUnitToSymm).natDegree < N + 1 := by
    rw [natDegree_legendre_comp_affineUnitToSymm]; exact Nat.lt_succ_self N
  have hq0 : (Polynomial.legendre (N + 1)).comp affineUnitToSymm ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_legendre_comp_affineUnitToSymm (N + 1)
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact hlc rfl
  exact radau_natDegree_aux hhc hp_lt (natDegree_legendre_comp_affineUnitToSymm (N + 1)) hq0

theorem natDegree_radauRightPoly (N : ℕ) : (radauRightPoly N).natDegree = N + 1 := by
  rw [radauRightPoly_eq_comp_one_sub, Polynomial.natDegree_comp, natDegree_radauLeftPoly,
    show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 1 by
      simp; ring,
    Polynomial.natDegree_linear (by norm_num), mul_one]

/-- Left $g_2$ correction polynomial of degree `N + 1` on `[0, 1]` (`1 ≤ N`):
$g_L(\xi) = \frac{(-1)^N}{2}\bigl[L_N(2\xi-1) -
  \frac{(N+1)L_{N-1}(2\xi-1) + N L_{N+1}(2\xi-1)}{2N+1}\bigr]$. -/
noncomputable def g2LeftPoly (N : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ N / 2) *
    ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) -
      Polynomial.C ((2 * (N : ℝ) + 1)⁻¹) *
        (Polynomial.C ((N : ℝ) + 1) *
            (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
          Polynomial.C (N : ℝ) *
            (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)))

/-- Right $g_2$ correction polynomial of degree `N + 1` on `[0, 1]` (`1 ≤ N`):
$g_R(\xi) = \frac{1}{2}\bigl[L_N(2\xi-1) +
  \frac{(N+1)L_{N-1}(2\xi-1) + N L_{N+1}(2\xi-1)}{2N+1}\bigr]$. -/
noncomputable def g2RightPoly (N : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) *
    ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
      Polynomial.C ((2 * (N : ℝ) + 1)⁻¹) *
        (Polynomial.C ((N : ℝ) + 1) *
            (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
          Polynomial.C (N : ℝ) *
            (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)))

theorem g2LeftPoly_def (N : ℕ) :
    g2LeftPoly N = Polynomial.C ((-1 : ℝ) ^ N / 2) *
      ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) -
        Polynomial.C ((2 * (N : ℝ) + 1)⁻¹) *
          (Polynomial.C ((N : ℝ) + 1) *
              (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
            Polynomial.C (N : ℝ) *
              (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))) :=
  rfl

theorem g2RightPoly_def (N : ℕ) :
    g2RightPoly N = Polynomial.C (1 / 2 : ℝ) *
      ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
        Polynomial.C ((2 * (N : ℝ) + 1)⁻¹) *
          (Polynomial.C ((N : ℝ) + 1) *
              (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
            Polynomial.C (N : ℝ) *
              (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))) :=
  rfl

@[grind =]
theorem g2LeftPoly_eval (N : ℕ) (ξ : ℝ) :
    (g2LeftPoly N).eval ξ =
      ((-1 : ℝ) ^ N / 2) *
        ((Polynomial.legendre N).eval (2 * ξ - 1) -
          (((N : ℝ) + 1) * (Polynomial.legendre (N - 1)).eval (2 * ξ - 1) +
            (N : ℝ) * (Polynomial.legendre (N + 1)).eval (2 * ξ - 1)) / (2 * (N : ℝ) + 1)) := by
  simp only [g2LeftPoly_def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
  ring

@[grind =]
theorem g2RightPoly_eval (N : ℕ) (ξ : ℝ) :
    (g2RightPoly N).eval ξ =
      (1 / 2 : ℝ) *
        ((Polynomial.legendre N).eval (2 * ξ - 1) +
          (((N : ℝ) + 1) * (Polynomial.legendre (N - 1)).eval (2 * ξ - 1) +
            (N : ℝ) * (Polynomial.legendre (N + 1)).eval (2 * ξ - 1)) / (2 * (N : ℝ) + 1)) := by
  simp only [g2RightPoly_def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- For `1 ≤ N`, `g2RightPoly N = (g2LeftPoly N).comp (1 - X)`. -/
theorem g2RightPoly_eq_comp_one_sub {N : ℕ} (hN : 1 ≤ N) :
    g2RightPoly N = (g2LeftPoly N).comp (1 - Polynomial.X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [g2LeftPoly_def, g2RightPoly_def, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp]
  change _ = Polynomial.C ((-1 : ℝ) ^ (m + 1) / 2) *
    (((Polynomial.legendre (m + 1)).comp affineUnitToSymm).comp (1 - Polynomial.X) -
      Polynomial.C ((2 * ((m + 1 : ℕ) : ℝ) + 1)⁻¹) *
        (Polynomial.C (((m + 1 : ℕ) : ℝ) + 1) *
            ((Polynomial.legendre (m + 1 - 1)).comp affineUnitToSymm).comp (1 - Polynomial.X) +
          Polynomial.C (((m + 1 : ℕ) : ℝ)) *
            ((Polynomial.legendre (m + 1 + 1)).comp affineUnitToSymm).comp (1 - Polynomial.X)))
  rw [show m + 1 - 1 = m by omega, legendre_comp_affine_one_sub m,
    legendre_comp_affine_one_sub (m + 1), legendre_comp_affine_one_sub (m + 2)]
  have h1 : Polynomial.C ((-1 : ℝ) ^ (m + 2)) = -Polynomial.C ((-1 : ℝ) ^ (m + 1)) := by
    rw [pow_succ, mul_neg_one, Polynomial.C_neg]
  have h0 : Polynomial.C ((-1 : ℝ) ^ m) = -Polynomial.C ((-1 : ℝ) ^ (m + 1)) := by
    rw [pow_succ, mul_neg_one, Polynomial.C_neg, neg_neg]
  rw [h0, h1]
  have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  set c := Polynomial.C ((-1 : ℝ) ^ (m + 1))
  calc
    Polynomial.C (1 / 2 : ℝ) *
        ((Polynomial.legendre (m + 1)).comp affineUnitToSymm +
          Polynomial.C ((2 * ((m + 1 : ℕ) : ℝ) + 1)⁻¹) *
            (Polynomial.C (((m + 1 : ℕ) : ℝ) + 1) * (Polynomial.legendre m).comp affineUnitToSymm +
              Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.legendre (m + 2)).comp affineUnitToSymm))
        = Polynomial.C ((-1 : ℝ) ^ (m + 1) / 2 * (-1 : ℝ) ^ (m + 1)) * _ := by
            congr 2; rw [div_mul_eq_mul_div, hpow]
    _ = _ := by
        simp only [Polynomial.C_mul, c]
        ring

theorem g2RightPoly_eval_eq_left_one_sub {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ) :
    (g2RightPoly N).eval ξ = (g2LeftPoly N).eval (1 - ξ) := by
  rw [g2RightPoly_eq_comp_one_sub hN, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]

@[simp]
theorem g2LeftPoly_eval_zero {N : ℕ} (hN : 1 ≤ N) : (g2LeftPoly N).eval 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [g2LeftPoly_eval, show m + 1 - 1 = m by omega]
  have hden : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  simp only [mul_zero, zero_sub, Polynomial.legendre_eval_neg_one]
  have h1 : (-1 : ℝ) ^ m = -(-1 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_neg_one, neg_neg]
  have h2 : (-1 : ℝ) ^ (m + 1 + 1) = -(-1 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_neg_one]
  rw [h1, h2]
  have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hmid :
      (((m + 1 : ℕ) : ℝ) + 1) * -(-1 : ℝ) ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * -(-1 : ℝ) ^ (m + 1) =
        -(2 * ((m + 1 : ℕ) : ℝ) + 1) * (-1 : ℝ) ^ (m + 1) := by ring
  rw [hmid, neg_mul, neg_div, mul_div_cancel_left₀ _ hden, sub_neg_eq_add]
  calc
    (-1 : ℝ) ^ (m + 1) / 2 * ((-1 : ℝ) ^ (m + 1) + (-1 : ℝ) ^ (m + 1))
        = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) := by ring
    _ = 1 := hpow

@[simp]
theorem g2LeftPoly_eval_one {N : ℕ} (hN : 1 ≤ N) : (g2LeftPoly N).eval 1 = 0 := by
  rw [g2LeftPoly_eval]
  have hden : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Polynomial.legendre_eval_one, mul_one]
  field_simp [hden]
  ring

@[simp]
theorem g2RightPoly_eval_zero {N : ℕ} (hN : 1 ≤ N) : (g2RightPoly N).eval 0 = 0 := by
  rw [g2RightPoly_eval_eq_left_one_sub hN, sub_zero, g2LeftPoly_eval_one hN]

@[simp]
theorem g2RightPoly_eval_one {N : ℕ} (hN : 1 ≤ N) : (g2RightPoly N).eval 1 = 1 := by
  rw [g2RightPoly_eval_eq_left_one_sub hN, sub_self, g2LeftPoly_eval_zero hN]

theorem isCorrectionPair_g2 {N : ℕ} (hN : 1 ≤ N) :
    IsCorrectionPair (g2LeftPoly N) (g2RightPoly N) :=
  ⟨g2LeftPoly_eval_zero hN, g2LeftPoly_eval_one hN,
    g2RightPoly_eval_zero hN, g2RightPoly_eval_one hN⟩

theorem natDegree_g2LeftPoly {N : ℕ} (hN : 1 ≤ N) : (g2LeftPoly N).natDegree = N + 1 := by
  rw [g2LeftPoly_def]
  set s := affineUnitToSymm
  set c := (2 * (N : ℝ) + 1)⁻¹
  set p := (Polynomial.legendre N).comp s -
    Polynomial.C c * (Polynomial.C ((N : ℝ) + 1) * (Polynomial.legendre (N - 1)).comp s)
  set q := Polynomial.C (c * (N : ℝ)) * (Polynomial.legendre (N + 1)).comp s
  have hrew : (Polynomial.legendre N).comp s - Polynomial.C c *
        (Polynomial.C ((N : ℝ) + 1) * (Polynomial.legendre (N - 1)).comp s +
          Polynomial.C (N : ℝ) * (Polynomial.legendre (N + 1)).comp s) = p - q := by
    simp only [p, q, Polynomial.C_mul]; ring
  change (Polynomial.C ((-1 : ℝ) ^ N / 2) * ((Polynomial.legendre N).comp s - Polynomial.C c *
    (Polynomial.C ((N : ℝ) + 1) * (Polynomial.legendre (N - 1)).comp s +
      Polynomial.C (N : ℝ) * (Polynomial.legendre (N + 1)).comp s))).natDegree = N + 1
  rw [hrew]
  have hp_lt : p.natDegree < N + 1 := by
    have hd1 : ((Polynomial.legendre N).comp s).natDegree ≤ N :=
      (natDegree_legendre_comp_affineUnitToSymm N).le
    have hd2 : (Polynomial.C c *
        (Polynomial.C ((N : ℝ) + 1) * (Polynomial.legendre (N - 1)).comp s)).natDegree ≤ N := by
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_C_mul_le _ _).trans
          ((natDegree_legendre_comp_affineUnitToSymm (N - 1)).le.trans (by omega)))
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hd1 hd2))
      (Nat.lt_succ_self N)
  have hcN : c * (N : ℝ) ≠ 0 := by
    have : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  have hq0 : q ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr hcN) ?_
    intro h0
    have hlc := leadingCoeff_legendre_comp_affineUnitToSymm (N + 1)
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact hlc rfl
  have hq_deg : q.natDegree = N + 1 := by
    rw [Polynomial.natDegree_C_mul hcN, natDegree_legendre_comp_affineUnitToSymm]
  have hhc : (-1 : ℝ) ^ N / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  exact radau_natDegree_aux hhc hp_lt hq_deg hq0

theorem natDegree_g2RightPoly {N : ℕ} (hN : 1 ≤ N) : (g2RightPoly N).natDegree = N + 1 := by
  rw [g2RightPoly_eq_comp_one_sub hN, Polynomial.natDegree_comp, natDegree_g2LeftPoly hN,
    show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 1 by
      simp; ring,
    Polynomial.natDegree_linear (by norm_num), mul_one]

end CorrectionFunctions

/-! ### 5. Continuous Flux Polynomial and FR Differentiation Matrix `D_1` -/

section ContinuousFluxReconstruction

/-- Discontinuous flux polynomial $F_h^\delta(\xi) = \sum_{j=0}^N F_j \ell_j(\xi)$ on `[0, 1]`. -/
noncomputable def discontFluxPoly {N : ℕ} (ξ F : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (N + 1), Polynomial.C (F j) * Lagrange.basis Finset.univ ξ j

theorem discontFluxPoly_def {N : ℕ} (ξ F : Fin (N + 1) → ℝ) :
    discontFluxPoly ξ F = ∑ j : Fin (N + 1), Polynomial.C (F j) * Lagrange.basis Finset.univ ξ j :=
  rfl

@[simp, grind =]
theorem discontFluxPoly_eval {N : ℕ} (ξ F : Fin (N + 1) → ℝ) (t : ℝ) :
    (discontFluxPoly ξ F).eval t = Lagrange.nodalReconstruct ξ F t := by
  simp [discontFluxPoly_def, Polynomial.eval_finsetSum, Lagrange.nodalReconstruct_apply,
    smul_eq_mul, mul_comm]

theorem discontFluxPoly_eval_zero {N : ℕ} (ξ F : Fin (N + 1) → ℝ) :
    (discontFluxPoly ξ F).eval 0 = vandermondeLeft ξ ⬝ᵥ F := by
  rw [discontFluxPoly_eval, dotProduct_vandermondeLeft_eq_nodalReconstruct]

theorem discontFluxPoly_eval_one {N : ℕ} (ξ F : Fin (N + 1) → ℝ) :
    (discontFluxPoly ξ F).eval 1 = vandermondeRight ξ ⬝ᵥ F := by
  rw [discontFluxPoly_eval, dotProduct_vandermondeRight_eq_nodalReconstruct]

theorem natDegree_discontFluxPoly_le {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (F : Fin (N + 1) → ℝ) : (discontFluxPoly ξ F).natDegree ≤ N := by
  rw [discontFluxPoly_def]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hd := Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
  exact hd.le

/-- Continuous flux reconstruction polynomial:
$F_h(\xi) = [F_L - F_h^\delta(0)] g_L(\xi) + F_h^\delta(\xi) + [F_R - F_h^\delta(1)] g_R(\xi)$. -/
noncomputable def continuousFluxPoly {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) : ℝ[X] :=
  Polynomial.C (fL - (discontFluxPoly ξ F).eval 0) * gL + discontFluxPoly ξ F +
    Polynomial.C (fR - (discontFluxPoly ξ F).eval 1) * gR

theorem continuousFluxPoly_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    continuousFluxPoly ξ gL gR fL fR F =
      Polynomial.C (fL - (discontFluxPoly ξ F).eval 0) * gL + discontFluxPoly ξ F +
        Polynomial.C (fR - (discontFluxPoly ξ F).eval 1) * gR :=
  rfl

@[simp, grind =]
theorem continuousFluxPoly_eval {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) (t : ℝ) :
    (continuousFluxPoly ξ gL gR fL fR F).eval t =
      (fL - vandermondeLeft ξ ⬝ᵥ F) * gL.eval t + Lagrange.nodalReconstruct ξ F t +
        (fR - vandermondeRight ξ ⬝ᵥ F) * gR.eval t := by
  simp only [continuousFluxPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    discontFluxPoly_eval, dotProduct_vandermondeLeft_eq_nodalReconstruct,
    dotProduct_vandermondeRight_eq_nodalReconstruct]

/-- Continuous flux reconstruction attains the left numerical flux `fL` at `ξ = 0`. -/
theorem continuousFluxPoly_eval_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    (continuousFluxPoly ξ gL gR fL fR F).eval 0 = fL := by
  rw [continuousFluxPoly_eval, hg.1, hg.2.2.1,
    dotProduct_vandermondeLeft_eq_nodalReconstruct]
  ring

/-- Continuous flux reconstruction attains the right numerical flux `fR` at `ξ = 1`. -/
theorem continuousFluxPoly_eval_one {N : ℕ} (ξ : Fin (N + 1) → ℝ) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    (continuousFluxPoly ξ gL gR fL fR F).eval 1 = fR := by
  rw [continuousFluxPoly_eval, hg.2.1, hg.2.2.2,
    dotProduct_vandermondeRight_eq_nodalReconstruct]
  ring

/-- The continuous flux polynomial has degree at most `N + 1` whenever `gL` and `gR` do. -/
theorem natDegree_continuousFluxPoly_le {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    {gL gR : ℝ[X]} (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    (continuousFluxPoly ξ gL gR fL fR F).natDegree ≤ N + 1 := by
  rw [continuousFluxPoly_def]
  have h1 : (Polynomial.C (fL - (discontFluxPoly ξ F).eval 0) * gL).natDegree ≤ N + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hgL
  have h2 : (discontFluxPoly ξ F).natDegree ≤ N + 1 :=
    (natDegree_discontFluxPoly_le hξ F).trans (Nat.le_succ N)
  have h3 : (Polynomial.C (fR - (discontFluxPoly ξ F).eval 1) * gR).natDegree ≤ N + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hgR
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) h3)

/-- Nodal derivative vector $b_g = [g'(\xi_0), \dots, g'(\xi_N)]^\top$ of a correction polynomial
`g`. -/
noncomputable def corrDerivVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) (g : ℝ[X]) : Fin (N + 1) → ℝ :=
  fun i ↦ g.derivative.eval (ξ i)

theorem corrDerivVec_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (g : ℝ[X]) :
    corrDerivVec ξ g = fun i ↦ g.derivative.eval (ξ i) := rfl

@[simp, grind =]
theorem corrDerivVec_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (g : ℝ[X]) (i : Fin (N + 1)) :
    corrDerivVec ξ g i = g.derivative.eval (ξ i) := rfl

/-- FR corrected differentiation matrix $D_1 = D - b_L V_L^\top - b_R V_R^\top$. -/
noncomputable def frDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Lagrange.derivMatrix ξ -
    Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) -
    Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ)

theorem frDiffMatrix_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) :
    frDiffMatrix ξ gL gR =
      Lagrange.derivMatrix ξ -
        Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) -
        Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ) := rfl

@[simp, grind =]
theorem frDiffMatrix_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (i j : Fin (N + 1)) :
    frDiffMatrix ξ gL gR i j =
      Lagrange.derivMatrix ξ i j -
        corrDerivVec ξ gL i * vandermondeLeft ξ j -
        corrDerivVec ξ gR i * vandermondeRight ξ j := rfl

private lemma discontFluxPoly_deriv_eval {N : ℕ} (ξ F : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (discontFluxPoly ξ F).derivative.eval (ξ i) = (Lagrange.derivMatrix ξ *ᵥ F) i := by
  rw [discontFluxPoly_def, Polynomial.derivative_sum]
  simp only [Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Matrix.mulVec, dotProduct, Lagrange.derivMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Step-4 vector form of the derivative of `continuousFluxPoly` at solution points:
$\partial_\xi F_h(\xi_i) =
((F_L - V_L^\top F) b_L + D F + (F_R - V_R^\top F) b_R)_i$. -/
theorem continuousFluxPoly_deriv_eq_step4 {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (continuousFluxPoly ξ gL gR fL fR F).derivative.eval (ξ i) =
      ((fL - vandermondeLeft ξ ⬝ᵥ F) • corrDerivVec ξ gL +
        Lagrange.derivMatrix ξ *ᵥ F +
        (fR - vandermondeRight ξ ⬝ᵥ F) • corrDerivVec ξ gR) i := by
  rw [continuousFluxPoly_def, Polynomial.derivative_add, Polynomial.derivative_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    discontFluxPoly_eval_zero, discontFluxPoly_eval_one, discontFluxPoly_deriv_eval,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, corrDerivVec_apply]

/-- **FR differentiation-operator identity**:
$\partial_\xi F_h(\xi_i) = (F_L b_L + D_1 F + F_R b_R)_i$. -/
theorem continuousFluxPoly_deriv_eq_frDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (continuousFluxPoly ξ gL gR fL fR F).derivative.eval (ξ i) =
      (fL • corrDerivVec ξ gL + frDiffMatrix ξ gL gR *ᵥ F + fR • corrDerivVec ξ gR) i := by
  rw [continuousFluxPoly_deriv_eq_step4]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    frDiffMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have hL : (∑ x : Fin (N + 1), vandermondeLeft ξ x * F x) * corrDerivVec ξ gL i =
      ∑ x : Fin (N + 1), corrDerivVec ξ gL i * vandermondeLeft ξ x * F x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (∑ x : Fin (N + 1), vandermondeRight ξ x * F x) * corrDerivVec ξ gR i =
      ∑ x : Fin (N + 1), corrDerivVec ξ gR i * vandermondeRight ξ x * F x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hR]
  ring

end ContinuousFluxReconstruction

/-! ### 6. Concrete Non-Vacuity Witnesses on Gauss–Legendre and GLL Nodes -/

section Witnesses

/-- Non-vacuity witness on 2-point Gauss–Legendre nodes (`N = 1`) with Radau correction:
endpoints satisfy `IsCorrectionPair`, degrees equal `2`, and `frDiffMatrix` agrees with
`(continuousFluxPoly ...).derivative` on generic boundary and nodal fluxes. -/
theorem gl_one_radau_witness :
    let ξ := Quadrature.gaussLegendreUnitNodes 1
    let gL := radauLeftPoly 1
    let gR := radauRightPoly 1
    IsCorrectionPair gL gR ∧ gL.natDegree = 2 ∧ gR.natDegree = 2 ∧
      ∀ fL fR : ℝ, ∀ F : Fin 2 → ℝ, ∀ i : Fin 2,
        (continuousFluxPoly ξ gL gR fL fR F).derivative.eval (ξ i) =
          (fL • corrDerivVec ξ gL + frDiffMatrix ξ gL gR *ᵥ F + fR • corrDerivVec ξ gR) i := by
  refine ⟨isCorrectionPair_radau 1, natDegree_radauLeftPoly 1, natDegree_radauRightPoly 1, ?_⟩
  intro fL fR F i
  exact continuousFluxPoly_deriv_eq_frDiffMatrix _ (radauLeftPoly 1) (radauRightPoly 1) fL fR F i

/-- Non-vacuity witness on 3-point Gauss–Lobatto–Legendre nodes (`N = 2`) with $g_2$ correction:
endpoints satisfy `IsCorrectionPair`, degrees equal `3`, and `continuousFluxPoly` interpolates the
boundary fluxes `fL, fR` at `0` and `1` with degree at most `3`. -/
theorem gll_two_g2_witness (fL fR : ℝ) (F : Fin 3 → ℝ) :
    let ξ := Quadrature.gaussLobattoUnitNodes 2
    let gL := g2LeftPoly 2
    let gR := g2RightPoly 2
    IsCorrectionPair gL gR ∧ gL.natDegree = 3 ∧ gR.natDegree = 3 ∧
      (continuousFluxPoly ξ gL gR fL fR F).eval 0 = fL ∧
      (continuousFluxPoly ξ gL gR fL fR F).eval 1 = fR ∧
      (continuousFluxPoly ξ gL gR fL fR F).natDegree ≤ 3 :=
  ⟨isCorrectionPair_g2 (by omega), natDegree_g2LeftPoly (by omega),
    natDegree_g2RightPoly (by omega),
    continuousFluxPoly_eval_zero _ (isCorrectionPair_g2 (by omega)) fL fR F,
    continuousFluxPoly_eval_one _ (isCorrectionPair_g2 (by omega)) fL fR F,
    natDegree_continuousFluxPoly_le (Quadrature.injective_gaussLobattoUnitNodes 2)
      (natDegree_g2LeftPoly (by omega)).le (natDegree_g2RightPoly (by omega)).le fL fR F⟩

end Witnesses

end Papers.arxiv_2207_02954
