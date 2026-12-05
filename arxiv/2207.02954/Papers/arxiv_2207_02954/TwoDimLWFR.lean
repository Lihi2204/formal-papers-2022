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
public import Papers.arxiv_2207_02954.TimeAverageAndConservation
public import Papers.arxiv_2207_02954.ApproximateLaxWendroff
public import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform

/-!
# Two-Dimensional Tensor-Product Lax–Wendroff Flux Reconstruction Scheme

Cartesian tensor-product Lax–Wendroff flux reconstruction (LWFR) scheme on `[0, 1]^2`: affine
element maps, tensor-product Lagrange interpolation, horizontal and vertical continuous line fluxes,
equivalence of collocation and matrix updates, local and periodic 2D mass conservation, 2D
approximate Lax–Wendroff recursion and linear-flux reductions, and a concrete `N = 1`
Gauss–Legendre + Radau non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2207.02954».twoDimElemMap`, `Papers.«arxiv-2207.02954».twoDimRefCoord`,
  `Papers.«arxiv-2207.02954».tensorNodalReconstruct`,
  `Papers.«arxiv-2207.02954».twoDimContFluxXLine`,
  `Papers.«arxiv-2207.02954».twoDimContFluxYLine`: 2D reference coordinates, tensor-product
  Lagrange interpolation, and horizontal/vertical continuous flux reconstructions.
* `Papers.«arxiv-2207.02954».twoDimLWFRUpdateColloc`,
  `Papers.«arxiv-2207.02954».twoDimLWFRUpdateMatrix`,
  `Papers.«arxiv-2207.02954».twoDimLWFRUpdateColloc_eq_matrix`: collocation and matrix-product
  2D LWFR updates and their exact equivalence.
* `Papers.«arxiv-2207.02954».twoDimCellAvg`,
  `Papers.«arxiv-2207.02954».twoDimLWFRUpdate_conservative`,
  `Papers.«arxiv-2207.02954».twoDimLWFRUpdate_integral_conservative`,
  `Papers.«arxiv-2207.02954».twoDimLWFRUpdate_periodic_totalMass_eq`: 2D cell-average, physical
  double-integral, and periodic multi-cell total-mass conservation.
* `Papers.«arxiv-2207.02954».twoDimALWStepU`,
  `Papers.«arxiv-2207.02954».twoDimALWLinearOp`,
  `Papers.«arxiv-2207.02954».twoDimALWLinearSeq`,
  `Papers.«arxiv-2207.02954».twoDimALWTimeAvgLinear`,
  `Papers.«arxiv-2207.02954».twoDimALWDerivs`,
  `Papers.«arxiv-2207.02954».twoDimALWTimeAvgSol`,
  `Papers.«arxiv-2207.02954».twoDimALWTimeAvgSol_linear`: 2D approximate Lax–Wendroff recursion
  and linear-advection reductions.
* `Papers.«arxiv-2207.02954».twoDim_gl1_radau_witness`: concrete non-vacuity witness on `2 × 2`
  Gauss–Legendre nodes (`N = 1`) with Radau correction.

## Source correspondence

* `paper.tex` (`\label{sec:2d}`, `\label{fig:dofs2d}`,
  `\label{eq:up2d}`): `twoDimElemMap`, `tensorNodalReconstruct`, `twoDimContFluxXLine`,
  `twoDimContFluxYLine`, `twoDimLWFRUpdateColloc`, `twoDimLWFRUpdateMatrix`,
  `twoDimLWFRUpdateColloc_eq_matrix`, `twoDimLWFRUpdate_conservative`,
  `twoDimLWFRUpdate_integral_conservative`, `twoDimLWFRUpdate_periodic_totalMass_eq`,
  `twoDimALWStepU`, `twoDimALWDerivs`, `twoDimALWTimeAvgSol`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2207_02954

/-! ### 1. 2D Reference Element, Tensor-Product Interpolation, and Line-Wise Fluxes -/

/-- 2D affine map from `[0, 1] × [0, 1]` to `[xL, xR] × [yL, yR]`. -/
def twoDimElemMap (xL xR yL yR ξ η : ℝ) : ℝ × ℝ := (elemMap xL xR ξ, elemMap yL yR η)
@[grind =] theorem twoDimElemMap_apply (xL xR yL yR ξ η : ℝ) :
    twoDimElemMap xL xR yL yR ξ η = (elemMap xL xR ξ, elemMap yL yR η) := rfl
/-- Image of `[0, 1] × [0, 1]` under `twoDimElemMap` lies in `[xL, xR] × [yL, yR]`. -/
theorem twoDimElemMap_mem_Icc {xL xR yL yR ξ η : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    twoDimElemMap xL xR yL yR ξ η ∈ Set.Icc xL xR ×ˢ Set.Icc yL yR :=
  ⟨elemMap_mem_Icc hx hξ, elemMap_mem_Icc hy hη⟩

/-- 2D inverse affine map from `[xL, xR] × [yL, yR]` to `[0, 1] × [0, 1]`. -/
noncomputable def twoDimRefCoord (xL xR yL yR x y : ℝ) : ℝ × ℝ :=
  (refCoord xL xR x, refCoord yL yR y)
@[grind =] theorem twoDimRefCoord_apply (xL xR yL yR x y : ℝ) :
    twoDimRefCoord xL xR yL yR x y = (refCoord xL xR x, refCoord yL yR y) := rfl
/-- Left-inverse property of `twoDimRefCoord` on `twoDimElemMap` for nondegenerate cells. -/
theorem twoDimRefCoord_twoDimElemMap {xL xR yL yR ξ η : ℝ} (hdx : xR - xL ≠ 0) (hdy : yR - yL ≠ 0) :
    let p := twoDimElemMap xL xR yL yR ξ η; twoDimRefCoord xL xR yL yR p.1 p.2 = (ξ, η) := by
  simp only [twoDimElemMap_apply, twoDimRefCoord_apply, refCoord_elemMap hdx, refCoord_elemMap hdy]

/-- Tensor-product degree-`N` nodal Lagrange polynomial
$\sum_{i=0}^N \sum_{j=0}^N U_{ij} \ell_i(s) \ell_j(t)$ on `[0, 1] × [0, 1]`. -/
noncomputable def tensorNodalReconstruct {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (s t : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    U i j * (Lagrange.basis Finset.univ ξ i).eval s * (Lagrange.basis Finset.univ ξ j).eval t
@[grind =] theorem tensorNodalReconstruct_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (s t : ℝ) : tensorNodalReconstruct ξ U s t =
      ∑ i, ∑ j, U i j * (Lagrange.basis Finset.univ ξ i).eval s *
        (Lagrange.basis Finset.univ ξ j).eval t := rfl

/-- Along horizontal line $\eta = \xi_j$, `tensorNodalReconstruct` factors into column `j`. -/
theorem tensorNodalReconstruct_rowSlice {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (s : ℝ) (j : Fin (N + 1)) :
    tensorNodalReconstruct ξ F s (ξ j) = Lagrange.nodalReconstruct ξ (fun i ↦ F i j) s := by
  rw [tensorNodalReconstruct_apply, Lagrange.nodalReconstruct_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Lagrange.eval_basis_of_ne hkj]) (by simp),
    Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ j), mul_one, smul_eq_mul, mul_comm]

/-- Along vertical line $\xi = \xi_i$, `tensorNodalReconstruct` factors into row `i`. -/
theorem tensorNodalReconstruct_colSlice {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin (N + 1)) (t : ℝ) :
    tensorNodalReconstruct ξ G (ξ i) t = Lagrange.nodalReconstruct ξ (fun j ↦ G i j) t := by
  rw [tensorNodalReconstruct_apply, Lagrange.nodalReconstruct_apply, Finset.sum_eq_single i
    (fun k _ hki ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Lagrange.eval_basis_of_ne hki]) (by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i), mul_one, smul_eq_mul, mul_comm]

/-- Nodal interpolation property `tensorNodalReconstruct ξ U (ξ i) (ξ j) = U i j`. -/
theorem tensorNodalReconstruct_node {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    tensorNodalReconstruct ξ U (ξ i) (ξ j) = U i j := by
  rw [tensorNodalReconstruct_rowSlice hξ, Lagrange.nodalReconstruct_node hξ]

/-- Along horizontal line `η = ξ j`, multiplying column `k` by `c k` (such as `-y_k` in 2D
rotational advection `f(x, y, u) = -y u`) commutes with `tensorNodalReconstruct` without
interpolation product error. -/
theorem tensorNodalReconstruct_row_mul {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (c : Fin (N + 1) → ℝ) (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (s : ℝ) (j : Fin (N + 1)) :
    tensorNodalReconstruct ξ (Matrix.of fun i k ↦ c k * U i k) s (ξ j) =
      c j * tensorNodalReconstruct ξ U s (ξ j) := by
  rw [tensorNodalReconstruct_rowSlice hξ, tensorNodalReconstruct_rowSlice hξ]
  simp only [Lagrange.nodalReconstruct_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Along vertical line `ξ = ξ i`, multiplying row `i` by `c i` (such as `x_i` in 2D rotational
advection `g(x, y, u) = x u`) commutes with `tensorNodalReconstruct` without interpolation product
error. -/
theorem tensorNodalReconstruct_col_mul {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (c : Fin (N + 1) → ℝ) (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin (N + 1)) (t : ℝ) :
    tensorNodalReconstruct ξ (Matrix.of fun m k ↦ c m * U m k) (ξ i) t =
      c i * tensorNodalReconstruct ξ U (ξ i) t := by
  rw [tensorNodalReconstruct_colSlice hξ, tensorNodalReconstruct_colSlice hξ]
  simp only [Lagrange.nodalReconstruct_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix identity $\partial_\xi F_h^\delta(\xi_i, \xi_j) = (D F)_{ij}$. -/
theorem deriv_x_tensorNodalReconstruct_eq_mul {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    deriv (fun s ↦ tensorNodalReconstruct ξ F s (ξ j)) (ξ i) =
      (Lagrange.derivMatrix ξ * F) i j := by
  rw [show (fun s ↦ tensorNodalReconstruct ξ F s (ξ j)) =
        Lagrange.nodalReconstruct ξ (fun k ↦ F k j) from
      funext fun s ↦ tensorNodalReconstruct_rowSlice hξ F s j,
    Lagrange.deriv_nodalReconstruct_node_eq_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Matrix identity $\partial_\eta G_h^\delta(\xi_i, \xi_j) = (G D^\top)_{ij}$. -/
theorem deriv_y_tensorNodalReconstruct_eq_mul_transpose {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    deriv (fun t ↦ tensorNodalReconstruct ξ G (ξ i) t) (ξ j) =
      (G * (Lagrange.derivMatrix ξ)ᵀ) i j := by
  rw [show (fun t ↦ tensorNodalReconstruct ξ G (ξ i) t) =
        Lagrange.nodalReconstruct ξ (fun k ↦ G i k) from
      funext fun t ↦ tensorNodalReconstruct_colSlice hξ G i t,
    Lagrange.deriv_nodalReconstruct_node_eq_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, mul_comm]

/-- 1D continuous $x$-flux polynomial along horizontal line $\eta = \xi_j$. -/
noncomputable def twoDimContFluxXLine {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (fL fR : Fin (N + 1) → ℝ) (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) :
    ℝ[X] := continuousFluxPoly ξ gL gR (fL j) (fR j) (fun i ↦ F i j)
/-- Expansion of `twoDimContFluxXLine` in terms of `tensorNodalReconstruct`. -/
theorem twoDimContFluxXLine_eval_eq_tensor {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (gL gR : ℝ[X]) (fL fR : Fin (N + 1) → ℝ)
    (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) (s : ℝ) :
    (twoDimContFluxXLine ξ gL gR fL fR F j).eval s =
      (fL j - tensorNodalReconstruct ξ F 0 (ξ j)) * gL.eval s +
        tensorNodalReconstruct ξ F s (ξ j) +
        (fR j - tensorNodalReconstruct ξ F 1 (ξ j)) * gR.eval s := by
  rw [twoDimContFluxXLine, continuousFluxPoly_eval, dotProduct_vandermondeLeft_eq_nodalReconstruct,
    dotProduct_vandermondeRight_eq_nodalReconstruct]; simp_rw [tensorNodalReconstruct_rowSlice hξ]
/-- Left boundary flux value `eval 0 = fL j` for `twoDimContFluxXLine`. -/
theorem twoDimContFluxXLine_eval_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (fL fR : Fin (N + 1) → ℝ)
    (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) :
    (twoDimContFluxXLine ξ gL gR fL fR F j).eval 0 = fL j :=
  continuousFluxPoly_eval_zero ξ hg (fL j) (fR j) _
/-- Right boundary flux value `eval 1 = fR j` for `twoDimContFluxXLine`. -/
theorem twoDimContFluxXLine_eval_one {N : ℕ} (ξ : Fin (N + 1) → ℝ) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (fL fR : Fin (N + 1) → ℝ)
    (F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) :
    (twoDimContFluxXLine ξ gL gR fL fR F j).eval 1 = fR j :=
  continuousFluxPoly_eval_one ξ hg (fL j) (fR j) _

/-- 1D continuous $y$-flux polynomial along vertical line $\xi = \xi_i$. -/
noncomputable def twoDimContFluxYLine {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (gB gT : Fin (N + 1) → ℝ) (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin (N + 1)) :
    ℝ[X] := continuousFluxPoly ξ gL gR (gB i) (gT i) (fun j ↦ G i j)
/-- Expansion of `twoDimContFluxYLine` in terms of `tensorNodalReconstruct`. -/
theorem twoDimContFluxYLine_eval_eq_tensor {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (gL gR : ℝ[X]) (gB gT : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin (N + 1)) (t : ℝ) :
    (twoDimContFluxYLine ξ gL gR gB gT G i).eval t =
      (gB i - tensorNodalReconstruct ξ G (ξ i) 0) * gL.eval t +
        tensorNodalReconstruct ξ G (ξ i) t +
        (gT i - tensorNodalReconstruct ξ G (ξ i) 1) * gR.eval t := by
  rw [twoDimContFluxYLine, continuousFluxPoly_eval, dotProduct_vandermondeLeft_eq_nodalReconstruct,
    dotProduct_vandermondeRight_eq_nodalReconstruct]; simp_rw [tensorNodalReconstruct_colSlice hξ]
/-- Bottom boundary flux value `eval 0 = gB i` for `twoDimContFluxYLine`. -/
theorem twoDimContFluxYLine_eval_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (gB gT : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin (N + 1)) :
    (twoDimContFluxYLine ξ gL gR gB gT G i).eval 0 = gB i :=
  continuousFluxPoly_eval_zero ξ hg (gB i) (gT i) _
/-- Top boundary flux value `eval 1 = gT i` for `twoDimContFluxYLine`. -/
theorem twoDimContFluxYLine_eval_one {N : ℕ} (ξ : Fin (N + 1) → ℝ) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (gB gT : Fin (N + 1) → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin (N + 1)) :
    (twoDimContFluxYLine ξ gL gR gB gT G i).eval 1 = gT i :=
  continuousFluxPoly_eval_one ξ hg (gB i) (gT i) _

/-! ### 2. 2D Collocation Update and Matrix Update Equivalence -/

/-- Single-step 2D LWFR collocation update at nodal points `(ξ i, ξ j)`. -/
noncomputable def twoDimLWFRUpdateColloc {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ U i j - dt *
    ((1 / dx) * (twoDimContFluxXLine ξ gL gR fL fR F j).derivative.eval (ξ i) +
      (1 / dy) * (twoDimContFluxYLine ξ gL gR gB gT G i).derivative.eval (ξ j))
@[grind =] theorem twoDimLWFRUpdateColloc_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ) (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (i j : Fin (N + 1)) : twoDimLWFRUpdateColloc ξ gL gR dx dy dt fL fR gB gT F G U i j =
      U i j - dt * ((1 / dx) * (twoDimContFluxXLine ξ gL gR fL fR F j).derivative.eval (ξ i) +
        (1 / dy) * (twoDimContFluxYLine ξ gL gR gB gT G i).derivative.eval (ξ j)) := rfl

/-- Matrix-product 2D LWFR update $\mathbf{u}_e^n - \frac{\Delta t}{\Delta x}\mathbf{D}_1
\mathbf{F}_e - \frac{\Delta t}{\Delta y}\mathbf{G}_e\mathbf{D}_1^\top - \frac{\Delta t}{\Delta x}
(\mathbf{b}_L\mathbf{f}_L^\top + \mathbf{b}_R\mathbf{f}_R^\top) - \frac{\Delta t}{\Delta y}
(\mathbf{g}_B\mathbf{b}_L^\top + \mathbf{g}_T\mathbf{b}_R^\top)$. -/
noncomputable def twoDimLWFRUpdateMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let D1 := frDiffMatrix ξ gL gR; let bL := corrDerivVec ξ gL; let bR := corrDerivVec ξ gR
  U - (dt / dx) • (D1 * F) - (dt / dy) • (G * D1ᵀ) -
    (dt / dx) • (Matrix.vecMulVec bL fL + Matrix.vecMulVec bR fR) -
    (dt / dy) • (Matrix.vecMulVec gB bL + Matrix.vecMulVec gT bR)
theorem twoDimLWFRUpdateMatrix_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimLWFRUpdateMatrix ξ gL gR dx dy dt fL fR gB gT F G U =
      U - (dt / dx) • (frDiffMatrix ξ gL gR * F) -
        (dt / dy) • (G * (frDiffMatrix ξ gL gR)ᵀ) -
        (dt / dx) • (Matrix.vecMulVec (corrDerivVec ξ gL) fL +
          Matrix.vecMulVec (corrDerivVec ξ gR) fR) -
        (dt / dy) • (Matrix.vecMulVec gB (corrDerivVec ξ gL) +
          Matrix.vecMulVec gT (corrDerivVec ξ gR)) := rfl
@[grind =] theorem twoDimLWFRUpdateMatrix_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    twoDimLWFRUpdateMatrix ξ gL gR dx dy dt fL fR gB gT F G U i j =
      U i j - (dt / dx) * (frDiffMatrix ξ gL gR * F) i j -
        (dt / dy) * (G * (frDiffMatrix ξ gL gR)ᵀ) i j -
        (dt / dx) * (corrDerivVec ξ gL i * fL j + corrDerivVec ξ gR i * fR j) -
        (dt / dy) * (gB i * corrDerivVec ξ gL j + gT i * corrDerivVec ξ gR j) := by
  simp only [twoDimLWFRUpdateMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

/-- **Exact equivalence of 2D collocation and matrix updates**. -/
theorem twoDimLWFRUpdateColloc_eq_matrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimLWFRUpdateColloc ξ gL gR dx dy dt fL fR gB gT F G U =
      twoDimLWFRUpdateMatrix ξ gL gR dx dy dt fL fR gB gT F G U := by
  ext i j
  rw [twoDimLWFRUpdateColloc_apply, twoDimLWFRUpdateMatrix_apply, twoDimContFluxXLine,
    twoDimContFluxYLine, continuousFluxPoly_deriv_eq_frDiffMatrix,
    continuousFluxPoly_deriv_eq_frDiffMatrix]
  have hX : (frDiffMatrix ξ gL gR *ᵥ (fun k ↦ F k j)) i = (frDiffMatrix ξ gL gR * F) i j := rfl
  have hY : (frDiffMatrix ξ gL gR *ᵥ (fun k ↦ G i k)) j = (G * (frDiffMatrix ξ gL gR)ᵀ) i j := by
    rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, mul_comm]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX hY ⊢; rw [hX, hY]; ring

/-! ### 3. 2D Cell-Average, Double-Integral, and Periodic Mesh Conservation -/

/-- Tensor-product quadrature cell average $\sum_{i,j} w_i w_j U_{ij}$ on `[0, 1] × [0, 1]`. -/
def twoDimCellAvg {N : ℕ} (Q : Quadrature.UnitRule (N + 1))
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), Q.weights i * Q.weights j * U i j
@[grind =] theorem twoDimCellAvg_apply {N : ℕ} (Q : Quadrature.UnitRule (N + 1))
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : twoDimCellAvg Q U =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), Q.weights i * Q.weights j * U i j := rfl

/-- Exactness of `twoDimCellAvg Q U` against the reference double integral on `[0, 1] × [0, 1]`. -/
theorem twoDimCellAvg_eq_double_integral {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimCellAvg Q U =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, tensorNodalReconstruct Q.nodes U s t := by
  let p (k : Fin (N + 1) × Fin (N + 1)) : ℝ[X] :=
    Polynomial.C (U k.1 k.2) * Lagrange.basis Finset.univ Q.nodes k.1
  let q (k : Fin (N + 1) × Fin (N + 1)) : ℝ[X] := Lagrange.basis Finset.univ Q.nodes k.2
  have hdegB k : (Lagrange.basis Finset.univ Q.nodes k).natDegree ≤ N := by
    simpa using (Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ k)).le
  have hp k (_ : k ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1)))) : (p k).natDegree ≤ N :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hdegB k.1)
  have hq k (_ : k ∈ (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1)))) : (q k).natDegree ≤ N :=
    hdegB k.2
  have hrew s t : tensorNodalReconstruct Q.nodes U s t =
      ∑ k : Fin (N + 1) × Fin (N + 1), (p k).eval s * (q k).eval t := by
    rw [tensorNodalReconstruct_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [p, q, Polynomial.eval_mul, Polynomial.eval_C]
  have hint := Quadrature.tensorEval_sum_poly_mul_eq_double_integral hQ hQ Finset.univ hp hq
  rw [Quadrature.tensorEval_congr Q Q (fun i j ↦ (hrew _ _).symm),
    Quadrature.tensorEval_apply] at hint
  simp_rw [tensorNodalReconstruct_node hξ] at hint
  rw [← twoDimCellAvg_apply] at hint; rw [hint]; simp_rw [hrew]

/-- Physical 2D cell integral of `tensorNodalReconstruct Q.nodes U` over `[xL, xR] × [yL, yR]`. -/
theorem integral_tensorNodalReconstruct_refCoord {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {xL xR yL yR : ℝ}
    (hdx : xR - xL ≠ 0) (hdy : yR - yL ≠ 0) (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ∫ x in xL..xR, ∫ y in yL..yR,
        tensorNodalReconstruct Q.nodes U (refCoord xL xR x) (refCoord yL yR y) =
      (xR - xL) * (yR - yL) * twoDimCellAvg Q U := by
  rw [Quadrature.double_integral_affine_pullback_eq xL xR yL yR]
  have hpull (a b σ : ℝ) (h : b - a ≠ 0) : refCoord a b (a + σ * (b - a)) = σ := by
    rw [mul_comm σ, ← elemMap_apply, refCoord_elemMap h]
  simp_rw [fun σ ↦ hpull xL xR σ hdx, fun τ ↦ hpull yL yR τ hdy,
    ← twoDimCellAvg_eq_double_integral hQ hξ U]

/-- **Single-cell 2D LWFR quadrature conservation**. -/
theorem twoDimLWFRUpdate_conservative {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    (dx dy dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ) (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimCellAvg Q (twoDimLWFRUpdateColloc Q.nodes gL gR dx dy dt fL fR gB gT F G U) =
      twoDimCellAvg Q U - (dt / dx) * ∑ j : Fin (N + 1), Q.weights j * (fR j - fL j) -
        (dt / dy) * ∑ i : Fin (N + 1), Q.weights i * (gT i - gB i) := by
  have hx j : ∑ i, Q.weights i *
      (twoDimContFluxXLine Q.nodes gL gR fL fR F j).derivative.eval (Q.nodes i) = fR j - fL j :=
    sum_weights_mul_continuousFluxPoly_deriv hQ hξ hg hgL hgR (fL j) (fR j) (fun i ↦ F i j)
  have hy i : ∑ j, Q.weights j *
      (twoDimContFluxYLine Q.nodes gL gR gB gT G i).derivative.eval (Q.nodes j) = gT i - gB i :=
    sum_weights_mul_continuousFluxPoly_deriv hQ hξ hg hgL hgR (gB i) (gT i) (fun j ↦ G i j)
  have hterm i j : Q.weights i * Q.weights j *
        twoDimLWFRUpdateColloc Q.nodes gL gR dx dy dt fL fR gB gT F G U i j =
      Q.weights i * Q.weights j * U i j - (dt / dx) * (Q.weights j * (Q.weights i *
        (twoDimContFluxXLine Q.nodes gL gR fL fR F j).derivative.eval (Q.nodes i))) -
      (dt / dy) * (Q.weights i * (Q.weights j *
        (twoDimContFluxYLine Q.nodes gL gR gB gT G i).derivative.eval (Q.nodes j))) := by
    simp only [twoDimLWFRUpdateColloc_apply]; ring
  rw [twoDimCellAvg_apply]; simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ Q.weights j *
    (Q.weights i * (twoDimContFluxXLine Q.nodes gL gR fL fR F j).derivative.eval (Q.nodes i)))]
  simp_rw [← Finset.mul_sum, hx, hy]; rfl

/-- **Single-cell 2D LWFR physical double-integral conservation** over `[xL, xR] × [yL, yR]`. -/
theorem twoDimLWFRUpdate_integral_conservative {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    {xL xR yL yR : ℝ} (hdx : xR - xL ≠ 0) (hdy : yR - yL ≠ 0) (dt : ℝ)
    (fL fR gB gT : Fin (N + 1) → ℝ) (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ∫ x in xL..xR, ∫ y in yL..yR, tensorNodalReconstruct Q.nodes
        (twoDimLWFRUpdateColloc Q.nodes gL gR (xR - xL) (yR - yL) dt fL fR gB gT F G U)
        (refCoord xL xR x) (refCoord yL yR y) =
      (∫ x in xL..xR, ∫ y in yL..yR,
        tensorNodalReconstruct Q.nodes U (refCoord xL xR x) (refCoord yL yR y)) -
        dt * ((yR - yL) * ∑ j, Q.weights j * (fR j - fL j) +
          (xR - xL) * ∑ i, Q.weights i * (gT i - gB i)) := by
  rw [integral_tensorNodalReconstruct_refCoord hQ hξ hdx hdy,
    integral_tensorNodalReconstruct_refCoord hQ hξ hdx hdy,
    twoDimLWFRUpdate_conservative hQ hξ hg hgL hgR (xR - xL) (yR - yL) dt fL fR gB gT F G U]
  field_simp [hdx, hdy]; ring

private lemma gl_radau_hyps (N : ℕ) : (Quadrature.gaussLegendreUnitRule N).IsExactOfDegree N ∧
    Function.Injective (Quadrature.gaussLegendreUnitRule N).nodes ∧
    IsCorrectionPair (radauLeftPoly N) (radauRightPoly N) ∧
    (radauLeftPoly N).natDegree ≤ N + 1 ∧ (radauRightPoly N).natDegree ≤ N + 1 :=
  ⟨(Quadrature.isExactOfDegree_gaussLegendreUnitRule N).mono (by omega),
   by simpa using Quadrature.injective_gaussLegendreUnitNodes N,
   isCorrectionPair_radau N, (natDegree_radauLeftPoly N).le, (natDegree_radauRightPoly N).le⟩
private lemma gll_g2_hyps {N : ℕ} (hN : 1 ≤ N) :
    (Quadrature.gaussLobattoUnitRule N).IsExactOfDegree N ∧
      Function.Injective (Quadrature.gaussLobattoUnitRule N).nodes ∧
      IsCorrectionPair (g2LeftPoly N) (g2RightPoly N) ∧
      (g2LeftPoly N).natDegree ≤ N + 1 ∧ (g2RightPoly N).natDegree ≤ N + 1 :=
  ⟨(Quadrature.isExactOfDegree_gaussLobattoUnitRule hN).mono (by omega),
   by simpa using Quadrature.injective_gaussLobattoUnitNodes N,
   isCorrectionPair_g2 hN, (natDegree_g2LeftPoly hN).le, (natDegree_g2RightPoly hN).le⟩

/-- Specialization of `twoDimLWFRUpdate_conservative` to Gauss–Legendre + Radau. -/
theorem twoDimLWFRUpdate_conservative_gl_radau {N : ℕ} (dx dy dt : ℝ)
    (fL fR gB gT : Fin (N + 1) → ℝ) (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let Q := Quadrature.gaussLegendreUnitRule N
    twoDimCellAvg Q (twoDimLWFRUpdateColloc Q.nodes
        (radauLeftPoly N) (radauRightPoly N) dx dy dt fL fR gB gT F G U) =
      twoDimCellAvg Q U - (dt / dx) * ∑ j, Q.weights j * (fR j - fL j) -
        (dt / dy) * ∑ i, Q.weights i * (gT i - gB i) :=
  let h := gl_radau_hyps N
  twoDimLWFRUpdate_conservative h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 dx dy dt fL fR gB gT F G U
/-- Specialization of `twoDimLWFRUpdate_integral_conservative` to Gauss–Legendre + Radau. -/
theorem twoDimLWFRUpdate_integral_conservative_gl_radau {N : ℕ} {xL xR yL yR : ℝ}
    (hdx : xR - xL ≠ 0) (hdy : yR - yL ≠ 0) (dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let Q := Quadrature.gaussLegendreUnitRule N
    ∫ x in xL..xR, ∫ y in yL..yR, tensorNodalReconstruct Q.nodes
        (twoDimLWFRUpdateColloc Q.nodes (radauLeftPoly N) (radauRightPoly N)
          (xR - xL) (yR - yL) dt fL fR gB gT F G U) (refCoord xL xR x) (refCoord yL yR y) =
      (∫ x in xL..xR, ∫ y in yL..yR,
        tensorNodalReconstruct Q.nodes U (refCoord xL xR x) (refCoord yL yR y)) -
        dt * ((yR - yL) * ∑ j, Q.weights j * (fR j - fL j) +
          (xR - xL) * ∑ i, Q.weights i * (gT i - gB i)) :=
  let h := gl_radau_hyps N
  twoDimLWFRUpdate_integral_conservative h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    hdx hdy dt fL fR gB gT F G U
/-- Specialization of `twoDimLWFRUpdate_conservative` to GLL + $g_2$ (`1 ≤ N`). -/
theorem twoDimLWFRUpdate_conservative_gll_g2 {N : ℕ} (hN : 1 ≤ N) (dx dy dt : ℝ)
    (fL fR gB gT : Fin (N + 1) → ℝ) (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let Q := Quadrature.gaussLobattoUnitRule N
    twoDimCellAvg Q (twoDimLWFRUpdateColloc Q.nodes
        (g2LeftPoly N) (g2RightPoly N) dx dy dt fL fR gB gT F G U) =
      twoDimCellAvg Q U - (dt / dx) * ∑ j, Q.weights j * (fR j - fL j) -
        (dt / dy) * ∑ i, Q.weights i * (gT i - gB i) :=
  let h := gll_g2_hyps hN
  twoDimLWFRUpdate_conservative h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 dx dy dt fL fR gB gT F G U
/-- Specialization of `twoDimLWFRUpdate_integral_conservative` to GLL + $g_2$ (`1 ≤ N`). -/
theorem twoDimLWFRUpdate_integral_conservative_gll_g2 {N : ℕ} (hN : 1 ≤ N) {xL xR yL yR : ℝ}
    (hdx : xR - xL ≠ 0) (hdy : yR - yL ≠ 0) (dt : ℝ) (fL fR gB gT : Fin (N + 1) → ℝ)
    (F G U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let Q := Quadrature.gaussLobattoUnitRule N
    ∫ x in xL..xR, ∫ y in yL..yR, tensorNodalReconstruct Q.nodes
        (twoDimLWFRUpdateColloc Q.nodes (g2LeftPoly N) (g2RightPoly N)
          (xR - xL) (yR - yL) dt fL fR gB gT F G U) (refCoord xL xR x) (refCoord yL yR y) =
      (∫ x in xL..xR, ∫ y in yL..yR,
        tensorNodalReconstruct Q.nodes U (refCoord xL xR x) (refCoord yL yR y)) -
        dt * ((yR - yL) * ∑ j, Q.weights j * (fR j - fL j) +
          (xR - xL) * ∑ i, Q.weights i * (gT i - gB i)) :=
  let h := gll_g2_hyps hN
  twoDimLWFRUpdate_integral_conservative h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    hdx hdy dt fL fR gB gT F G U

private lemma sum_weighted_periodic_diff {M N : ℕ} [NeZero M] (α : ℝ) (w : Fin (N + 1) → ℝ)
    (φ : Fin M → Fin (N + 1) → ℝ) :
    (∑ e : Fin M, α * ∑ k : Fin (N + 1), w k * (φ (e + 1) k - φ e k)) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  have hshift : ∑ e : Fin M, φ (e + 1) k = ∑ e : Fin M, φ e k :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin M)) _ _ fun _ ↦ rfl
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshift, sub_self, mul_zero]

/-- **2D periodic `(Kx + 1) × (Ky + 1)` mesh total physical mass conservation**. -/
theorem twoDimLWFRUpdate_periodic_totalMass_eq {N Kx Ky : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    {xL xR : Fin (Kx + 1) → ℝ} {yL yR : Fin (Ky + 1) → ℝ}
    (hdx : ∀ ex, xR ex - xL ex ≠ 0) (hdy : ∀ ey, yR ey - yL ey ≠ 0) (dt : ℝ)
    (fFace gFace : Fin (Kx + 1) → Fin (Ky + 1) → Fin (N + 1) → ℝ)
    (F G U : Fin (Kx + 1) → Fin (Ky + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ∑ ex : Fin (Kx + 1), ∑ ey : Fin (Ky + 1),
        ∫ x in xL ex..xR ex, ∫ y in yL ey..yR ey, tensorNodalReconstruct Q.nodes
          (twoDimLWFRUpdateColloc Q.nodes gL gR (xR ex - xL ex) (yR ey - yL ey) dt
            (fFace ex ey) (fFace (ex + 1) ey) (gFace ex ey) (gFace ex (ey + 1))
            (F ex ey) (G ex ey) (U ex ey))
          (refCoord (xL ex) (xR ex) x) (refCoord (yL ey) (yR ey) y) =
      ∑ ex : Fin (Kx + 1), ∑ ey : Fin (Ky + 1),
        ∫ x in xL ex..xR ex, ∫ y in yL ey..yR ey, tensorNodalReconstruct Q.nodes (U ex ey)
          (refCoord (xL ex) (xR ex) x) (refCoord (yL ey) (yR ey) y) := by
  have hcell ex ey := twoDimLWFRUpdate_integral_conservative hQ hξ hg hgL hgR (hdx ex) (hdy ey) dt
    (fFace ex ey) (fFace (ex + 1) ey) (gFace ex ey) (gFace ex (ey + 1))
    (F ex ey) (G ex ey) (U ex ey)
  have hsumX : (∑ ex, ∑ ey, (yR ey - yL ey) *
      ∑ j, Q.weights j * (fFace (ex + 1) ey j - fFace ex ey j)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun ey _ ↦ sum_weighted_periodic_diff _ _ (fun ex ↦ fFace ex ey)
  have hsumY : (∑ ex, ∑ ey, (xR ex - xL ex) *
      ∑ i, Q.weights i * (gFace ex (ey + 1) i - gFace ex ey i)) = 0 :=
    Finset.sum_eq_zero fun ex _ ↦ sum_weighted_periodic_diff _ _ (fun ey ↦ gFace ex ey)
  simp_rw [hcell, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    hsumX, hsumY, add_zero, mul_zero, sub_zero]

/-! ### 4. 2D Approximate Lax–Wendroff (ALW) Recursion and Linear Reduction -/

/-- Single 2D ALW PDE step $-\frac{\Delta t}{\Delta x} \mathbf{D}\mathbf{f}^{(m-1)} -
\frac{\Delta t}{\Delta y} \mathbf{g}^{(m-1)}\mathbf{D}^\top$. -/
noncomputable def twoDimALWStepU {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (dx dy dt : ℝ) (fDeriv gDeriv : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  -((dt / dx) • (D * fDeriv)) - (dt / dy) • (gDeriv * Dᵀ)
@[grind =] theorem twoDimALWStepU_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (dx dy dt : ℝ) (fDeriv gDeriv : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    twoDimALWStepU D dx dy dt fDeriv gDeriv i j =
      -((dt / dx) * (D * fDeriv) i j) - (dt / dy) * (gDeriv * Dᵀ) i j := rfl

/-- Linear 2D advection ALW operator $H(M) = -\sigma_1 (D M) - \sigma_2 (M D^\top)$. -/
noncomputable def twoDimALWLinearOp {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (σ₁ σ₂ : ℝ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := -(σ₁ • (D * M)) - σ₂ • (M * Dᵀ)
theorem twoDimALWLinearOp_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (σ₁ σ₂ : ℝ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWLinearOp D σ₁ σ₂ M = -(σ₁ • (D * M)) - σ₂ • (M * Dᵀ) := rfl
@[grind =] theorem twoDimALWLinearOp_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (σ₁ σ₂ : ℝ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    twoDimALWLinearOp D σ₁ σ₂ M i j = -(σ₁ * (D * M) i j) - σ₂ * (M * Dᵀ) i j := rfl
/-- Reduction of `twoDimALWStepU` on scaled matrices `(a₁ • M, a₂ • M)` to `twoDimALWLinearOp`. -/
theorem twoDimALWStepU_smul {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt a₁ a₂ : ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWStepU D dx dy dt (a₁ • M) (a₂ • M) =
      twoDimALWLinearOp D (a₁ * dt / dx) (a₂ * dt / dy) M := by
  ext i j; simp only [twoDimALWStepU_apply, twoDimALWLinearOp_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring

/-- Recursive 2D linear-advection sequence $\mathbf{u}^{(m)} = H^m(\mathbf{u})$. -/
noncomputable def twoDimALWLinearSeq {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  | 0 => U
  | m + 1 => twoDimALWLinearOp D σ₁ σ₂ (twoDimALWLinearSeq D σ₁ σ₂ U m)
@[simp, grind =] theorem twoDimALWLinearSeq_zero {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : twoDimALWLinearSeq D σ₁ σ₂ U 0 = U := rfl
@[grind =] theorem twoDimALWLinearSeq_succ {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (σ₁ σ₂ : ℝ) (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : ℕ) :
    twoDimALWLinearSeq D σ₁ σ₂ U (m + 1) =
      twoDimALWLinearOp D σ₁ σ₂ (twoDimALWLinearSeq D σ₁ σ₂ U m) := rfl
/-- Iterated-operator characterization of `twoDimALWLinearSeq`. -/
theorem twoDimALWLinearSeq_eq_iterate {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (σ₁ σ₂ : ℝ) (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : ℕ) :
    twoDimALWLinearSeq D σ₁ σ₂ U m = (twoDimALWLinearOp D σ₁ σ₂)^[m] U := by
  induction m with
  | zero => rfl | succ m ih => rw [twoDimALWLinearSeq_succ, ih, Function.iterate_succ_apply']

/-- Linear 2D advection time-averaged matrix $\sum_{m=0}^p \frac{1}{(m+1)!} H^m(\mathbf{u}_e)$. -/
noncomputable def twoDimALWTimeAvgLinear (p : ℕ) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ m ∈ Finset.range (p + 1), (((m + 1).factorial : ℝ)⁻¹) • twoDimALWLinearSeq D σ₁ σ₂ U m
theorem twoDimALWTimeAvgLinear_def (p : ℕ) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWTimeAvgLinear p D σ₁ σ₂ U =
      ∑ m ∈ Finset.range (p + 1),
        (((m + 1).factorial : ℝ)⁻¹) • twoDimALWLinearSeq D σ₁ σ₂ U m := rfl
/-- Iterated-operator form of `twoDimALWTimeAvgLinear`. -/
theorem twoDimALWTimeAvgLinear_eq_iterate (p : ℕ) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWTimeAvgLinear p D σ₁ σ₂ U = ∑ m ∈ Finset.range (p + 1),
      (((m + 1).factorial : ℝ)⁻¹) • (twoDimALWLinearOp D σ₁ σ₂)^[m] U := by
  simp_rw [twoDimALWTimeAvgLinear, twoDimALWLinearSeq_eq_iterate]

/-- Stage-`1` finite-difference flux derivative selector for order `p ≤ 4`. -/
noncomputable def twoDimALWF1 (p : Fin 5) (φ : ℝ → ℝ) (u0 u1 : ℝ) : ℝ :=
  if p.val ≤ 2 then alwF1Order2 φ u0 u1 else alwF1Order4 φ u0 u1
/-- Stage-`2` finite-difference flux derivative selector for order `p ≤ 4`. -/
noncomputable def twoDimALWF2 (p : Fin 5) (φ : ℝ → ℝ) (u0 u1 u2 : ℝ) : ℝ :=
  if p.val ≤ 3 then alwF2Order2 φ u0 u1 u2 else alwF2Order4 φ u0 u1 u2

private lemma twoDimALWF_linear (p : Fin 5) (a u0 u1 u2 u3 u4 : ℝ) :
    twoDimALWF1 p (fun v ↦ a * v) u0 u1 = a * u1 ∧
    twoDimALWF2 p (fun v ↦ a * v) u0 u1 u2 = a * u2 ∧
    alwF3Order2 (fun v ↦ a * v) u0 u1 u2 u3 = a * u3 ∧
    alwF4Order2 (fun v ↦ a * v) u0 u1 u2 u3 u4 = a * u4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [twoDimALWF1, twoDimALWF2, alwF1Order2_def, alwF1Order4_def, alwF2Order2_def,
      alwF2Order4_def, alwF3Order2_def, alwF4Order2_def] <;>
    (try split_ifs) <;> norm_num [Nat.factorial] <;> ring

/-- Coupled 2D ALW state and flux time derivatives `(u^(m), f^(m), g^(m))` for orders `0..4`. -/
noncomputable def twoDimALWDerivs (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt : ℝ) (f g : ℝ → ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : Fin 5) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ ×
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ × Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let f0 := Matrix.of fun i j ↦ f (U i j); let g0 := Matrix.of fun i j ↦ g (U i j)
  let u1 := twoDimALWStepU D dx dy dt f0 g0
  let f1 := Matrix.of fun i j ↦ twoDimALWF1 p f (U i j) (u1 i j)
  let g1 := Matrix.of fun i j ↦ twoDimALWF1 p g (U i j) (u1 i j)
  let u2 := twoDimALWStepU D dx dy dt f1 g1
  let f2 := Matrix.of fun i j ↦ twoDimALWF2 p f (U i j) (u1 i j) (u2 i j)
  let g2 := Matrix.of fun i j ↦ twoDimALWF2 p g (U i j) (u1 i j) (u2 i j)
  let u3 := twoDimALWStepU D dx dy dt f2 g2
  let f3 := Matrix.of fun i j ↦ alwF3Order2 f (U i j) (u1 i j) (u2 i j) (u3 i j)
  let g3 := Matrix.of fun i j ↦ alwF3Order2 g (U i j) (u1 i j) (u2 i j) (u3 i j)
  let u4 := twoDimALWStepU D dx dy dt f3 g3
  let f4 := Matrix.of fun i j ↦ alwF4Order2 f (U i j) (u1 i j) (u2 i j) (u3 i j) (u4 i j)
  let g4 := Matrix.of fun i j ↦ alwF4Order2 g (U i j) (u1 i j) (u2 i j) (u3 i j) (u4 i j)
  match m with
  | 0 => (U, f0, g0) | 1 => (u1, f1, g1) | 2 => (u2, f2, g2)
  | 3 => (u3, f3, g3) | 4 => (u4, f4, g4)

/-- 2D ALW time-averaged solution $\sum_{m=0}^p \frac{u_e^{(m)}}{(m+1)!}$. -/
noncomputable def twoDimALWTimeAvgSol (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt : ℝ) (f g : ℝ → ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ m : Fin (p.val + 1), (((m.val + 1).factorial : ℝ)⁻¹) •
    (twoDimALWDerivs p D dx dy dt f g U ⟨m.val, Nat.lt_of_lt_of_le m.isLt p.isLt⟩).1
/-- 2D ALW time-averaged $x$-flux $\sum_{m=0}^p \frac{f_e^{(m)}}{(m+1)!}$. -/
noncomputable def twoDimALWTimeAvgFluxX (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt : ℝ) (f g : ℝ → ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ m : Fin (p.val + 1), (((m.val + 1).factorial : ℝ)⁻¹) •
    (twoDimALWDerivs p D dx dy dt f g U ⟨m.val, Nat.lt_of_lt_of_le m.isLt p.isLt⟩).2.1
/-- 2D ALW time-averaged $y$-flux $\sum_{m=0}^p \frac{g_e^{(m)}}{(m+1)!}$. -/
noncomputable def twoDimALWTimeAvgFluxY (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt : ℝ) (f g : ℝ → ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ m : Fin (p.val + 1), (((m.val + 1).factorial : ℝ)⁻¹) •
    (twoDimALWDerivs p D dx dy dt f g U ⟨m.val, Nat.lt_of_lt_of_le m.isLt p.isLt⟩).2.2

/-- Exact linear-flux reduction of `twoDimALWDerivs` to `twoDimALWLinearSeq`. -/
theorem twoDimALWDerivs_linear (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt a₁ a₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : Fin 5) :
    let L := twoDimALWLinearSeq D (a₁ * dt / dx) (a₂ * dt / dy) U m.val
    twoDimALWDerivs p D dx dy dt (fun v ↦ a₁ * v) (fun v ↦ a₂ * v) U m = (L, a₁ • L, a₂ • L) := by
  let L := twoDimALWLinearSeq D (a₁ * dt / dx) (a₂ * dt / dy) U
  have hs k : twoDimALWStepU D dx dy dt (a₁ • L k) (a₂ • L k) = L (k + 1) :=
    twoDimALWStepU_smul D dx dy dt a₁ a₂ (L k)
  have h0 (a : ℝ) : (Matrix.of fun i j ↦ a * U i j) = a • L 0 := rfl
  have h1 a : (Matrix.of fun i j ↦ twoDimALWF1 p (fun v ↦ a * v) (U i j) (L 1 i j)) =
      a • L 1 := by ext i j; exact (twoDimALWF_linear p a _ _ 0 0 0).1
  have h2 a : (Matrix.of fun i j ↦ twoDimALWF2 p (fun v ↦ a * v) (U i j) (L 1 i j)
      (L 2 i j)) = a • L 2 := by ext i j; exact (twoDimALWF_linear p a _ _ _ 0 0).2.1
  have h3 a : (Matrix.of fun i j ↦ alwF3Order2 (fun v ↦ a * v) (U i j) (L 1 i j) (L 2 i j)
      (L 3 i j)) = a • L 3 := by ext i j; exact (twoDimALWF_linear p a _ _ _ _ 0).2.2.1
  have h4 a : (Matrix.of fun i j ↦ alwF4Order2 (fun v ↦ a * v) (U i j) (L 1 i j) (L 2 i j)
      (L 3 i j) (L 4 i j)) = a • L 4 := by ext i j; exact (twoDimALWF_linear p a _ _ _ _ _).2.2.2
  fin_cases m <;> dsimp only [twoDimALWDerivs]
  · exact Prod.ext rfl (Prod.ext (h0 a₁) (h0 a₂))
  · rw [h0 a₁, h0 a₂, hs 0, h1 a₁, h1 a₂]
  · rw [h0 a₁, h0 a₂, hs 0, h1 a₁, h1 a₂, hs 1, h2 a₁, h2 a₂]
  · rw [h0 a₁, h0 a₂, hs 0, h1 a₁, h1 a₂, hs 1, h2 a₁, h2 a₂, hs 2, h3 a₁, h3 a₂]
  · rw [h0 a₁, h0 a₂, hs 0, h1 a₁, h1 a₂, hs 1, h2 a₁, h2 a₂, hs 2, h3 a₁, h3 a₂, hs 3,
      h4 a₁, h4 a₂]

/-- **2D linear-advection time-average reduction** to `twoDimALWTimeAvgLinear`. -/
theorem twoDimALWTimeAvgSol_linear (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt a₁ a₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWTimeAvgSol p D dx dy dt (fun v ↦ a₁ * v) (fun v ↦ a₂ * v) U =
      twoDimALWTimeAvgLinear p.val D (a₁ * dt / dx) (a₂ * dt / dy) U := by
  rw [twoDimALWTimeAvgSol, twoDimALWTimeAvgLinear, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [twoDimALWDerivs_linear]
/-- For linear fluxes `(a₁ * u, a₂ * u)`, `twoDimALWTimeAvgFluxX = a₁ • twoDimALWTimeAvgSol`. -/
theorem twoDimALWTimeAvgFluxX_linear (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt a₁ a₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWTimeAvgFluxX p D dx dy dt (fun v ↦ a₁ * v) (fun v ↦ a₂ * v) U =
      a₁ • twoDimALWTimeAvgSol p D dx dy dt (fun v ↦ a₁ * v) (fun v ↦ a₂ * v) U := by
  rw [twoDimALWTimeAvgFluxX, twoDimALWTimeAvgSol, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [twoDimALWDerivs_linear, smul_comm]
/-- For linear fluxes `(a₁ * u, a₂ * u)`, `twoDimALWTimeAvgFluxY = a₂ • twoDimALWTimeAvgSol`. -/
theorem twoDimALWTimeAvgFluxY_linear (p : Fin 5) {N : ℕ}
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (dx dy dt a₁ a₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    twoDimALWTimeAvgFluxY p D dx dy dt (fun v ↦ a₁ * v) (fun v ↦ a₂ * v) U =
      a₂ • twoDimALWTimeAvgSol p D dx dy dt (fun v ↦ a₁ * v) (fun v ↦ a₂ * v) U := by
  rw [twoDimALWTimeAvgFluxY, twoDimALWTimeAvgSol, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [twoDimALWDerivs_linear, smul_comm]

/-! ### 5. Concrete `N = 1` Gauss–Legendre + Radau Non-Vacuity Witness -/

/-- Non-vacuity witness on `2 × 2` Gauss–Legendre nodes (`N = 1`) with Radau correction on
`[0, 2] × [0, 3]` and `dt = 1 / 4`. -/
theorem twoDim_gl1_radau_witness (F G U : Matrix (Fin 2) (Fin 2) ℝ)
    (fFace gFace : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (FMesh GMesh UMesh : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    let Q := Quadrature.gaussLegendreUnitRule 1
    let gL := radauLeftPoly 1; let gR := radauRightPoly 1
    let fL : Fin 2 → ℝ := ![(1 : ℝ), 2]; let fR : Fin 2 → ℝ := ![(3 : ℝ), 5]
    let gB : Fin 2 → ℝ := ![(0 : ℝ), 4]; let gT : Fin 2 → ℝ := ![(2 : ℝ), 7]
    let xL : Fin 2 → ℝ := ![(0 : ℝ), 2]; let xR : Fin 2 → ℝ := ![(2 : ℝ), 5]
    let yL : Fin 2 → ℝ := ![(0 : ℝ), 3]; let yR : Fin 2 → ℝ := ![(3 : ℝ), 7]
    let uNew := twoDimLWFRUpdateColloc Q.nodes gL gR 2 3 (1 / 4) fL fR gB gT F G U
    uNew = twoDimLWFRUpdateMatrix Q.nodes gL gR 2 3 (1 / 4) fL fR gB gT F G U ∧
      (∀ j : Fin 2, (twoDimContFluxXLine Q.nodes gL gR fL fR F j).eval 0 = fL j ∧
        (twoDimContFluxXLine Q.nodes gL gR fL fR F j).eval 1 = fR j) ∧
      twoDimCellAvg Q uNew = twoDimCellAvg Q U - 25 / 48 ∧
      (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..3,
        tensorNodalReconstruct Q.nodes uNew (refCoord 0 2 x) (refCoord 0 3 y)) =
        (∫ x in (0 : ℝ)..2, ∫ y in (0 : ℝ)..3,
          tensorNodalReconstruct Q.nodes U (refCoord 0 2 x) (refCoord 0 3 y)) - 25 / 8 ∧
      (∑ ex : Fin 2, ∑ ey : Fin 2, ∫ x in xL ex..xR ex, ∫ y in yL ey..yR ey,
        tensorNodalReconstruct Q.nodes (twoDimLWFRUpdateColloc Q.nodes gL gR (xR ex - xL ex)
          (yR ey - yL ey) (1 / 4) (fFace ex ey) (fFace (ex + 1) ey) (gFace ex ey)
          (gFace ex (ey + 1)) (FMesh ex ey) (GMesh ex ey) (UMesh ex ey))
          (refCoord (xL ex) (xR ex) x) (refCoord (yL ey) (yR ey) y)) =
        (∑ ex : Fin 2, ∑ ey : Fin 2, ∫ x in xL ex..xR ex, ∫ y in yL ey..yR ey,
          tensorNodalReconstruct Q.nodes (UMesh ex ey)
            (refCoord (xL ex) (xR ex) x) (refCoord (yL ey) (yR ey) y)) ∧
      twoDimALWTimeAvgFluxX 1 (Lagrange.derivMatrix Q.nodes) 2 3 (1 / 4) (fun v ↦ 2 * v)
        (fun v ↦ 3 * v) U = (2 : ℝ) • twoDimALWTimeAvgSol 1 (Lagrange.derivMatrix Q.nodes) 2 3
        (1 / 4) (fun v ↦ 2 * v) (fun v ↦ 3 * v) U := by
  intro Q gL gR fL fR gB gT xL xR yL yR uNew; have ⟨hQ, hξ, hg, hgL, hgR⟩ := gl_radau_hyps 1
  have hw (a b : Fin 2 → ℝ) :
      ∑ k : Fin 2, Q.weights k * (b k - a k) = ((b 0 - a 0) + (b 1 - a 1)) / 2 := by
    rw [Fin.sum_univ_two, Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one]; ring
  have hwX : ∑ j : Fin 2, Q.weights j * (fR j - fL j) = 5 / 2 := by rw [hw]; norm_num [fL, fR]
  have hwY : ∑ i : Fin 2, Q.weights i * (gT i - gB i) = 5 / 2 := by rw [hw]; norm_num [gB, gT]
  refine ⟨twoDimLWFRUpdateColloc_eq_matrix Q.nodes gL gR 2 3 (1 / 4) fL fR gB gT F G U,
    fun j ↦ ⟨twoDimContFluxXLine_eval_zero Q.nodes hg fL fR F j,
      twoDimContFluxXLine_eval_one Q.nodes hg fL fR F j⟩, ?_, ?_, ?_, ?_⟩
  · rw [twoDimLWFRUpdate_conservative hQ hξ hg hgL hgR 2 3 (1 / 4) fL fR gB gT F G U, hwX, hwY]
    ring
  · have hi := twoDimLWFRUpdate_integral_conservative hQ hξ hg hgL hgR
      (by norm_num : (2 : ℝ) - 0 ≠ 0) (by norm_num : (3 : ℝ) - 0 ≠ 0) (1 / 4) fL fR gB gT F G U
    simp only [sub_zero] at hi; rw [hi, hwX, hwY]; ring
  · exact twoDimLWFRUpdate_periodic_totalMass_eq hQ hξ hg hgL hgR
      (fun ex ↦ by fin_cases ex <;> norm_num [xL, xR])
      (fun ey ↦ by fin_cases ey <;> norm_num [yL, yR]) (1 / 4) fFace gFace FMesh GMesh UMesh
  · exact twoDimALWTimeAvgFluxX_linear 1 (Lagrange.derivMatrix Q.nodes) 2 3 (1 / 4) 2 3 U

end Papers.arxiv_2207_02954
