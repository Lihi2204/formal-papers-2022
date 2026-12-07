module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donna Calhoun, Erik Chudzik, Christiane
   Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement",
   arXiv:2205.07572, https://arxiv.org/abs/2205.07572, DOI:
   https://doi.org/10.1007/s10915-023-02106-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Cartesian Grid Active Flux Method (Section 2)

Formalization of Section 2 of Donna Calhoun, Erik Chudzik, and Christiane
Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement" (`arXiv:2205.07572v2`,
CC BY 4.0):

1. **2D Cartesian grid geometry and finite-volume update**:
   Uniform 2D grid cells `[x_{i-1/2}, x_{i+1/2}] × [y_{j-1/2}, y_{j+1/2}]` built on
   `NumericalAnalysis.FiniteVolume.{cellLeftEdge, cellRightEdge, cellCenter, timePoint}`,
   affine reference-cell maps `toRefCoord` and `fromRefCoord` between the physical cell and
   `[-1, 1]^2`, the 2D conservative finite-volume update `fvUpdate2D`, constant-flux and
   constant-state invariance, exact rectangular-box discrete conservation via
   `NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int`, and periodic conservation.
2. **2D Simpson space-time numerical flux**:
   The 9-point space-time Simpson numerical flux `simpsonFlux2D` using `Quadrature.simpsonAvg` in
   space and time, equivalence `simpsonFlux2D_eq_iterated_simpsonAvg` with iterated Simpson
   averages, constant preservation `simpsonFlux2D_const`, and exact space-time integration
   `mul_simpsonFlux2D_bicubic_poly` of arbitrary bicubic polynomials via
   `Quadrature.mul_simpsonAvg_cubic_poly`.
3. **9-DOF cell record and biquadratic reconstruction**:
   The 9-DOF cell state `CellDofs` (4 corners, 4 edge midpoints, 1 cell average), reference
   biquadratic polynomial coefficients `BiquadraticCoeff` and `evalBiquadratic`, exact closed-form
   reference cell average `cellAverageRef_eq`, forward extraction `dofsOfBiquadratic`, explicit
   inverse reconstruction `reconstructBiquadratic`, exact interpolation and average matching
   `dofsOfBiquadratic_reconstructBiquadratic`, exact `Q_2([-1, 1]^2)` reproduction
   `reconstructBiquadratic_dofsOfBiquadratic`, vertical and horizontal inter-cell edge continuity
   (`evalBiquadratic_reconstruct_continuous_vertical`,
   `evalBiquadratic_reconstruct_continuous_horizontal`), global `C^0` continuity
   `continuous_globalReconstruct`, and the 4-DOF-per-cell storage equivalence `GridCellStorage`.

## Main declarations

- Geometry & FV update: `cellRect2D`, `toRefCoord`, `fromRefCoord`, `toRefCoord_fromRefCoord`,
  `fromRefCoord_toRefCoord`, `toRefCoord_mem_Icc_iff`, `fvUpdate2D`, `fvUpdate2D_const_flux`,
  `fvUpdate2D_const`, `sum_Icc_prod_fvUpdate2D`, `sum_Icc_prod_fvUpdate2D_periodic`.
- 2D Simpson flux: `simpsonFlux2D`, `simpsonFlux2D_eq_iterated_simpsonAvg`,
  `simpsonFlux2D_const`, `mul_simpsonAvg_iterated_bicubic_poly`,
  `mul_simpsonFlux2D_bicubic_poly`.
- 9-DOF & biquadratic reconstruction: `CellDofs`, `BiquadraticCoeff`, `evalBiquadratic`,
  `evalBiquadratic_eq`, `cellAverageRef`, `cellAverageRef_eq`, `dofsOfBiquadratic`,
  `reconstructBiquadratic`, `dofsOfBiquadratic_reconstructBiquadratic`,
  `reconstructBiquadratic_dofsOfBiquadratic`,
  `eq_reconstructBiquadratic_of_dofsOfBiquadratic_eq`,
  `evalBiquadratic_reconstruct_continuous_vertical`,
  `evalBiquadratic_reconstruct_continuous_horizontal`, `IsCompatibleCellDofs`,
  `globalReconstructOfDofs`, `continuous_globalReconstructOfDofs`, `GridCellStorage`,
  `GridCellStorage.cellDofs`, `storageOfCellDofs`, `storageOfCellDofs_cellDofs`,
  `gridCellStorageEquivCompatibleDofs`, `globalReconstruct`, `continuous_globalReconstruct`,
  `sampleCellDofs`, `sampleStorage`, `sampleStorage_cellDofs_eq`, `witnessQuadratic`,
  `witnessQuadratic_sample_00`, `evalBiquadratic_reconstruct_witnessQuadratic`.

## Source correspondence

- `af_amr.tex`, Section 2:
  - Cell geometry & Eq. (1): `cellRect2D`, `toRefCoord`, `fromRefCoord`, `fvUpdate2D`,
    `sum_Icc_prod_fvUpdate2D`, `sum_Icc_prod_fvUpdate2D_periodic`.
  - Eq. (2): `simpsonFlux2D`, `simpsonFlux2D_eq_iterated_simpsonAvg`,
    `simpsonFlux2D_const`, `mul_simpsonFlux2D_bicubic_poly`.
  - Figure 1 (`dof.pdf`) & Eq. (3): `CellDofs`, `BiquadraticCoeff`,
    `evalBiquadratic`, `cellAverageRef`, `cellAverageRef_eq`, `dofsOfBiquadratic`,
    `reconstructBiquadratic`, `dofsOfBiquadratic_reconstructBiquadratic`,
    `reconstructBiquadratic_dofsOfBiquadratic`, `evalBiquadratic_reconstruct_continuous_vertical`,
    `evalBiquadratic_reconstruct_continuous_horizontal`, `continuous_globalReconstruct`.
  - 4-DOF-per-cell storage (Section 2): `GridCellStorage`, `GridCellStorage.cellDofs`,
    `gridCellStorageEquivCompatibleDofs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume Quadrature

/-! ### 1. 2D Cartesian Grid Geometry and Finite-Volume Update -/

section GridAndFiniteVolume

/-- The closed 2D Cartesian grid cell
$[x_{i-1/2}, x_{i+1/2}] \times [y_{j-1/2}, y_{j+1/2}] \subset \mathbb{R}^2$
with mesh widths `dx` and `dy`. -/
noncomputable def cellRect2D (dx dy : ℝ) (i j : ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
    Set.Icc (cellLeftEdge dy j) (cellRightEdge dy j)

theorem cellRect2D_def (dx dy : ℝ) (i j : ℤ) :
    cellRect2D dx dy i j =
      Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Set.Icc (cellLeftEdge dy j) (cellRightEdge dy j) := by rfl

@[grind =]
theorem mem_cellRect2D_iff (dx dy : ℝ) (i j : ℤ) (p : ℝ × ℝ) :
    p ∈ cellRect2D dx dy i j ↔
      cellLeftEdge dx i ≤ p.1 ∧ p.1 ≤ cellRightEdge dx i ∧
        cellLeftEdge dy j ≤ p.2 ∧ p.2 ≤ cellRightEdge dy j := by
  rw [cellRect2D_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- For positive mesh widths $\Delta x > 0$ and $\Delta y > 0$, the cell center
$(x_i, y_j)$ lies in the closed grid cell $[x_{i-1/2}, x_{i+1/2}] \times [y_{j-1/2}, y_{j+1/2}]$. -/
theorem cellCenter2D_mem_cellRect2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (i j : ℤ) :
    (cellCenter dx i, cellCenter dy j) ∈ cellRect2D dx dy i j := by
  have hx := cellCenter_mem_Ico hdx i
  have hy := cellCenter_mem_Ico hdy j
  rw [mem_cellRect2D_iff]
  exact ⟨hx.1, hx.2.le, hy.1, hy.2.le⟩

/-- Affine map from physical coordinates $(x, y)$ in cell $(i, j)$ to reference coordinates
$(\xi, \eta) \in [-1, 1]^2$:
$\xi = (x - x_i) / (\Delta x / 2)$, $\eta = (y - y_j) / (\Delta y / 2)$. -/
noncomputable def toRefCoord (dx dy : ℝ) (i j : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - cellCenter dx i) / (dx / 2), (p.2 - cellCenter dy j) / (dy / 2))

/-- Affine map from reference coordinates $(\xi, \eta) \in [-1, 1]^2$ to physical coordinates
in cell $(i, j)$:
$(x, y) = (x_i + (\Delta x / 2)\,\xi,\, y_j + (\Delta y / 2)\,\eta)$. -/
noncomputable def fromRefCoord (dx dy : ℝ) (i j : ℤ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (cellCenter dx i + (dx / 2) * r.1, cellCenter dy j + (dy / 2) * r.2)

theorem toRefCoord_def (dx dy : ℝ) (i j : ℤ) (p : ℝ × ℝ) :
    toRefCoord dx dy i j p =
      ((p.1 - cellCenter dx i) / (dx / 2), (p.2 - cellCenter dy j) / (dy / 2)) := by rfl

theorem fromRefCoord_def (dx dy : ℝ) (i j : ℤ) (r : ℝ × ℝ) :
    fromRefCoord dx dy i j r =
      (cellCenter dx i + (dx / 2) * r.1, cellCenter dy j + (dy / 2) * r.2) := by rfl

/-- Left inverse property of `toRefCoord` and `fromRefCoord` for nonzero mesh widths. -/
@[simp, grind =]
theorem toRefCoord_fromRefCoord {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (i j : ℤ)
    (r : ℝ × ℝ) : toRefCoord dx dy i j (fromRefCoord dx dy i j r) = r := by
  rw [toRefCoord_def, fromRefCoord_def]
  ext <;> dsimp <;> field_simp [hdx, hdy] <;> ring

/-- Right inverse property of `fromRefCoord` and `toRefCoord` for nonzero mesh widths. -/
@[simp, grind =]
theorem fromRefCoord_toRefCoord {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (i j : ℤ)
    (p : ℝ × ℝ) : fromRefCoord dx dy i j (toRefCoord dx dy i j p) = p := by
  rw [fromRefCoord_def, toRefCoord_def]
  ext <;> dsimp <;> field_simp [hdx, hdy] <;> ring

/-- For positive mesh widths $\Delta x > 0$ and $\Delta y > 0$, a physical point lies in cell
$(i, j)$ if and only if its reference coordinates lie in $[-1, 1]^2$. -/
theorem toRefCoord_mem_Icc_iff {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (i j : ℤ)
    (p : ℝ × ℝ) :
    p ∈ cellRect2D dx dy i j ↔
      toRefCoord dx dy i j p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_cellRect2D_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, toRefCoord_def,
    cellLeftEdge_def, cellRightEdge_def, cellLeftEdge_def, cellRightEdge_def,
    cellCenter_def, cellCenter_def]
  have hdx2 : 0 < dx / 2 := half_pos hdx
  have hdy2 : 0 < dy / 2 := half_pos hdy
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ hdx2]; linarith
    · rw [div_le_iff₀ hdx2]; linarith
    · rw [le_div_iff₀ hdy2]; linarith
    · rw [div_le_iff₀ hdy2]; linarith
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rw [le_div_iff₀ hdx2] at hx1
    rw [div_le_iff₀ hdx2] at hx2
    rw [le_div_iff₀ hdy2] at hy1
    rw [div_le_iff₀ hdy2] at hy2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit 2D conservative finite-volume update
$Q_{i,j}^{n+1} = Q_{i,j}^n - \frac{\Delta t}{\Delta x}(F_{i+1/2,j} - F_{i-1/2,j})
- \frac{\Delta t}{\Delta y}(G_{i,j+1/2} - G_{i,j-1/2})$, where `F i j` denotes $F_{i+1/2,j}$
and `G i j` denotes $G_{i,j+1/2}$. -/
noncomputable def fvUpdate2D (dt dx dy : ℝ) (Q F G : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  Q i j - (dt / dx) * (F i j - F (i - 1) j) - (dt / dy) * (G i j - G i (j - 1))

theorem fvUpdate2D_def (dt dx dy : ℝ) (Q F G : ℤ → ℤ → ℝ) (i j : ℤ) :
    fvUpdate2D dt dx dy Q F G i j =
      Q i j - (dt / dx) * (F i j - F (i - 1) j) - (dt / dy) * (G i j - G i (j - 1)) := by rfl

@[simp, grind =]
theorem fvUpdate2D_zero_dt (dx dy : ℝ) (Q F G : ℤ → ℤ → ℝ) (i j : ℤ) :
    fvUpdate2D 0 dx dy Q F G i j = Q i j := by
  simp [fvUpdate2D]

/-- Constant numerical fluxes leave every discrete cell average unchanged under `fvUpdate2D`. -/
@[simp]
theorem fvUpdate2D_const_flux (dt dx dy : ℝ) (Q : ℤ → ℤ → ℝ) (f0 g0 : ℝ) (i j : ℤ) :
    fvUpdate2D dt dx dy Q (fun _ _ ↦ f0) (fun _ _ ↦ g0) i j = Q i j := by
  simp [fvUpdate2D]

/-- A constant discrete state with constant numerical fluxes is preserved by `fvUpdate2D`. -/
theorem fvUpdate2D_const (dt dx dy q0 f0 g0 : ℝ) (i j : ℤ) :
    fvUpdate2D dt dx dy (fun _ _ ↦ q0) (fun _ _ ↦ f0) (fun _ _ ↦ g0) i j = q0 := by
  simp [fvUpdate2D]

/-- Exact rectangular-box discrete conservation law for `fvUpdate2D` over
$[i_-, i_+] \times [j_-, j_+]$ when $i_- \le i_+$ and $j_- \le j_+$. -/
theorem sum_Icc_prod_fvUpdate2D (dt dx dy : ℝ) (Q F G : ℤ → ℤ → ℝ)
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        fvUpdate2D dt dx dy Q F G p.1 p.2 =
      (∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax, Q p.1 p.2) -
        (dt / dx) * ∑ j ∈ Finset.Icc jMin jMax, (F iMax j - F (iMin - 1) j) -
        (dt / dy) * ∑ i ∈ Finset.Icc iMin iMax, (G i jMax - G i (jMin - 1)) := by
  simp_rw [fvUpdate2D_def]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hx :
      ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
          (dt / dx) * (F p.1 p.2 - F (p.1 - 1) p.2) =
        (dt / dx) * ∑ j ∈ Finset.Icc jMin jMax, (F iMax j - F (iMin - 1) j) := by
    rw [Finset.sum_product_right]
    dsimp only
    simp_rw [← Finset.mul_sum, sum_Icc_sub_pred_int _ hi]
  have hy :
      ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
          (dt / dy) * (G p.1 p.2 - G p.1 (p.2 - 1)) =
        (dt / dy) * ∑ i ∈ Finset.Icc iMin iMax, (G i jMax - G i (jMin - 1)) := by
    rw [Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum, sum_Icc_sub_pred_int _ hj]
  rw [hx, hy]

/-- Total discrete mass conservation for `fvUpdate2D` over a periodic rectangular domain
$[i_-, i_+] \times [j_-, j_+]$ where opposite boundary fluxes match. -/
theorem sum_Icc_prod_fvUpdate2D_periodic (dt dx dy : ℝ) (Q F G : ℤ → ℤ → ℝ)
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax)
    (hF : ∀ j ∈ Finset.Icc jMin jMax, F iMax j = F (iMin - 1) j)
    (hG : ∀ i ∈ Finset.Icc iMin iMax, G i jMax = G i (jMin - 1)) :
    ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        fvUpdate2D dt dx dy Q F G p.1 p.2 =
      ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax, Q p.1 p.2 := by
  rw [sum_Icc_prod_fvUpdate2D dt dx dy Q F G hi hj]
  have hFx : ∑ j ∈ Finset.Icc jMin jMax, (F iMax j - F (iMin - 1) j) = 0 :=
    Finset.sum_eq_zero fun j hj' ↦ sub_eq_zero.mpr (hF j hj')
  have hGy : ∑ i ∈ Finset.Icc iMin iMax, (G i jMax - G i (jMin - 1)) = 0 :=
    Finset.sum_eq_zero fun i hi' ↦ sub_eq_zero.mpr (hG i hi')
  rw [hFx, hGy, mul_zero, mul_zero, sub_zero, sub_zero]

end GridAndFiniteVolume

/-! ### 2. 2D Simpson Space-Time Numerical Flux -/

section SimpsonFlux2D

/-- Two-dimensional space-time Simpson numerical flux computed via `Quadrature.simpsonAvg` in
space and time with tensor-product weights $\frac{1}{36}(1, 4, 1; 4, 16, 4; 1, 4, 1)$. -/
noncomputable def simpsonFlux2D {α : Type*} (f : α → ℝ)
    (q00 q10 q20 q01 q11 q21 q02 q12 q22 : α) : ℝ :=
  simpsonAvg (fun t ↦
    if t = 0 then
      simpsonAvg (fun s ↦ if s = 0 then f q00 else if s = 1 / 2 then f q10 else f q20) 0 1
    else if t = 1 / 2 then
      simpsonAvg (fun s ↦ if s = 0 then f q01 else if s = 1 / 2 then f q11 else f q21) 0 1
    else
      simpsonAvg (fun s ↦ if s = 0 then f q02 else if s = 1 / 2 then f q12 else f q22) 0 1) 0 1

/-- Explicit 9-point weighted sum formula for `simpsonFlux2D`. -/
theorem simpsonFlux2D_def {α : Type*} (f : α → ℝ)
    (q00 q10 q20 q01 q11 q21 q02 q12 q22 : α) :
    simpsonFlux2D f q00 q10 q20 q01 q11 q21 q02 q12 q22 =
      (1 / 36 : ℝ) * (f q00 + 4 * f q10 + f q20 + 4 * f q01 + 16 * f q11 + 4 * f q21 +
        f q02 + 4 * f q12 + f q22) := by
  rw [simpsonFlux2D, simpsonAvg_def]
  simp only [simpsonAvg_def]
  norm_num
  ring

/-- Equivalence between `simpsonFlux2D` and iterated application of `Quadrature.simpsonAvg`
in space and time on an arbitrary space-time rectangle `[y0, y1] × [t0, t1]`. -/
theorem simpsonFlux2D_eq_iterated_simpsonAvg {α : Type*} (f : α → ℝ) (q : ℝ → ℝ → α)
    (y0 y1 t0 t1 : ℝ) :
    simpsonFlux2D f
        (q y0 t0) (q ((y0 + y1) / 2) t0) (q y1 t0)
        (q y0 ((t0 + t1) / 2)) (q ((y0 + y1) / 2) ((t0 + t1) / 2)) (q y1 ((t0 + t1) / 2))
        (q y0 t1) (q ((y0 + y1) / 2) t1) (q y1 t1) =
      simpsonAvg (fun t ↦ simpsonAvg (fun y ↦ f (q y t)) y0 y1) t0 t1 := by
  rw [simpsonFlux2D_def, simpsonAvg_def]
  simp only [simpsonAvg_def]
  ring

/-- `simpsonFlux2D` preserves any constant state `q0`. -/
@[simp, grind =]
theorem simpsonFlux2D_const {α : Type*} (f : α → ℝ) (q0 : α) :
    simpsonFlux2D f q0 q0 q0 q0 q0 q0 q0 q0 q0 = f q0 := by
  rw [simpsonFlux2D_def]; ring

private def evalBicubic (c : Fin 4 → Fin 4 → ℝ) (y t : ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ)

private lemma evalBicubic_as_cubic_y (c : Fin 4 → Fin 4 → ℝ) (y t : ℝ) :
    evalBicubic c y t =
      (∑ b : Fin 4, c 0 b * t ^ (b : ℕ)) +
      (∑ b : Fin 4, c 1 b * t ^ (b : ℕ)) * y +
      (∑ b : Fin 4, c 2 b * t ^ (b : ℕ)) * y ^ 2 +
      (∑ b : Fin 4, c 3 b * t ^ (b : ℕ)) * y ^ 3 := by
  simp only [evalBicubic, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    show ((2 : Fin 4) : ℕ) = 2 by rfl, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    pow_zero, pow_one, mul_one]
  ring

private lemma integral_evalBicubic_y (c : Fin 4 → Fin 4 → ℝ) (y0 y1 t : ℝ) :
    (∫ y in y0..y1, evalBicubic c y t) =
      (∑ a : Fin 4, c a 0 * ∫ y in y0..y1, y ^ (a : ℕ)) +
      (∑ a : Fin 4, c a 1 * ∫ y in y0..y1, y ^ (a : ℕ)) * t +
      (∑ a : Fin 4, c a 2 * ∫ y in y0..y1, y ^ (a : ℕ)) * t ^ 2 +
      (∑ a : Fin 4, c a 3 * ∫ y in y0..y1, y ^ (a : ℕ)) * t ^ 3 := by
  have hi : ∀ a : Fin 4, IntervalIntegrable
      (fun y : ℝ ↦ (∑ b : Fin 4, c a b * t ^ (b : ℕ)) * y ^ (a : ℕ))
      MeasureTheory.volume y0 y1 := fun a ↦
    ((by fun_prop : Continuous fun y : ℝ ↦
      (∑ b : Fin 4, c a b * t ^ (b : ℕ)) * y ^ (a : ℕ))).intervalIntegrable y0 y1
  have hrewrite : (fun y : ℝ ↦ evalBicubic c y t) =
      fun y ↦ ∑ a : Fin 4, (∑ b : Fin 4, c a b * t ^ (b : ℕ)) * y ^ (a : ℕ) := by
    ext y
    simp only [evalBicubic, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hrewrite, intervalIntegral.integral_finsetSum (fun a _ ↦ hi a)]
  simp_rw [intervalIntegral.integral_const_mul, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    show ((2 : Fin 4) : ℕ) = 2 by rfl, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    pow_zero, pow_one, mul_one]
  ring

/-- Unnormalized iterated Simpson quadrature exactly integrates any bicubic polynomial
`∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ)` over `[y0, y1] × [t0, t1]`. -/
theorem mul_simpsonAvg_iterated_bicubic_poly (c : Fin 4 → Fin 4 → ℝ) (y0 y1 t0 t1 : ℝ) :
    (y1 - y0) * (t1 - t0) * simpsonAvg (fun t ↦
      simpsonAvg (fun y ↦ ∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ)) y0 y1)
      t0 t1 =
    ∫ t in t0..t1, ∫ y in y0..y1,
      ∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ) := by
  change (y1 - y0) * (t1 - t0) *
      simpsonAvg (fun t ↦ simpsonAvg (fun y ↦ evalBicubic c y t) y0 y1) t0 t1 =
    ∫ t in t0..t1, ∫ y in y0..y1, evalBicubic c y t
  have hy_exact : ∀ t : ℝ, (y1 - y0) * simpsonAvg (fun y ↦ evalBicubic c y t) y0 y1 =
      ∫ y in y0..y1, evalBicubic c y t := by
    intro t
    have hfun : (fun y ↦ evalBicubic c y t) =
        fun y ↦ (∑ b : Fin 4, c 0 b * t ^ (b : ℕ)) +
          (∑ b : Fin 4, c 1 b * t ^ (b : ℕ)) * y +
          (∑ b : Fin 4, c 2 b * t ^ (b : ℕ)) * y ^ 2 +
          (∑ b : Fin 4, c 3 b * t ^ (b : ℕ)) * y ^ 3 := by
      ext y; exact evalBicubic_as_cubic_y c y t
    rw [hfun]
    exact mul_simpsonAvg_cubic_poly y0 y1 _ _ _ _
  have hsmul : (y1 - y0) *
      simpsonAvg (fun t ↦ simpsonAvg (fun y ↦ evalBicubic c y t) y0 y1) t0 t1 =
      simpsonAvg (fun t ↦ ∫ y in y0..y1, evalBicubic c y t) t0 t1 := by
    rw [← simpsonAvg_smul]
    congr 1
    ext t
    exact hy_exact t
  rw [mul_comm (y1 - y0) (t1 - t0), mul_assoc, hsmul]
  have htfun : (fun t ↦ ∫ y in y0..y1, evalBicubic c y t) =
      fun t ↦
        (∑ a : Fin 4, c a 0 * ∫ y in y0..y1, y ^ (a : ℕ)) +
        (∑ a : Fin 4, c a 1 * ∫ y in y0..y1, y ^ (a : ℕ)) * t +
        (∑ a : Fin 4, c a 2 * ∫ y in y0..y1, y ^ (a : ℕ)) * t ^ 2 +
        (∑ a : Fin 4, c a 3 * ∫ y in y0..y1, y ^ (a : ℕ)) * t ^ 3 := by
    ext t; exact integral_evalBicubic_y c y0 y1 t
  rw [htfun]
  exact mul_simpsonAvg_cubic_poly t0 t1 _ _ _ _

/-- **Exactness of 2D Simpson flux on bicubic polynomials**: multiplying `simpsonFlux2D` by
`(y1 - y0) * (t1 - t0)` reproduces the exact double integral of any bicubic polynomial
`∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ)` over `[y0, y1] × [t0, t1]`. -/
theorem mul_simpsonFlux2D_bicubic_poly (c : Fin 4 → Fin 4 → ℝ) (y0 y1 t0 t1 : ℝ) :
    let P : ℝ → ℝ → ℝ := fun y t ↦
      ∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ)
    (y1 - y0) * (t1 - t0) * simpsonFlux2D id
        (P y0 t0) (P ((y0 + y1) / 2) t0) (P y1 t0)
        (P y0 ((t0 + t1) / 2)) (P ((y0 + y1) / 2) ((t0 + t1) / 2)) (P y1 ((t0 + t1) / 2))
        (P y0 t1) (P ((y0 + y1) / 2) t1) (P y1 t1) =
      ∫ t in t0..t1, ∫ y in y0..y1, P y t := by
  intro P
  rw [simpsonFlux2D_eq_iterated_simpsonAvg (f := id) (q := P) y0 y1 t0 t1]
  simpa [id] using mul_simpsonAvg_iterated_bicubic_poly c y0 y1 t0 t1

end SimpsonFlux2D

/-! ### 3. 9-DOF Cell Record and Biquadratic Reconstruction -/

section BiquadraticReconstruction

/-- Nine local degrees of freedom on a 2D Cartesian grid cell $(i, j)$ in reference coordinates
$(\xi, \eta) \in [-1, 1]^2$: four corner point values, four edge-midpoint point values, and the
cell average. -/
@[ext]
structure CellDofs where
  /-- Bottom-left corner value $Q_{i-1/2,j-1/2}$ at $(\xi, \eta) = (-1, -1)$. -/
  qMM : ℝ
  /-- Bottom-right corner value $Q_{i+1/2,j-1/2}$ at $(\xi, \eta) = (+1, -1)$. -/
  qPM : ℝ
  /-- Top-left corner value $Q_{i-1/2,j+1/2}$ at $(\xi, \eta) = (-1, +1)$. -/
  qMP : ℝ
  /-- Top-right corner value $Q_{i+1/2,j+1/2}$ at $(\xi, \eta) = (+1, +1)$. -/
  qPP : ℝ
  /-- Bottom-edge midpoint value $Q_{i,j-1/2}$ at $(\xi, \eta) = (0, -1)$. -/
  qZM : ℝ
  /-- Right-edge midpoint value $Q_{i+1/2,j}$ at $(\xi, \eta) = (+1, 0)$. -/
  qPZ : ℝ
  /-- Top-edge midpoint value $Q_{i,j+1/2}$ at $(\xi, \eta) = (0, +1)$. -/
  qZP : ℝ
  /-- Left-edge midpoint value $Q_{i-1/2,j}$ at $(\xi, \eta) = (-1, 0)$. -/
  qMZ : ℝ
  /-- Cell average value $Q_{i,j}$ over cell $(i, j)$. -/
  qBar : ℝ

/-- Coefficients $c_{ab}$ ($a, b \in \mathrm{Fin}\,3$) of a biquadratic polynomial
$q^{\mathrm{rec}}(\xi, \eta) = \sum_{a=0}^2 \sum_{b=0}^2 c_{ab}\,\xi^a \eta^b$ on the
reference cell $[-1, 1]^2$. -/
@[ext]
structure BiquadraticCoeff where
  /-- Monomial coefficient $c_{ab}$ of $\xi^a \eta^b$. -/
  coeff : Fin 3 → Fin 3 → ℝ

/-- Pointwise extensionality characterization for `BiquadraticCoeff`. -/
theorem BiquadraticCoeff.ext_iff_coeff (c₁ c₂ : BiquadraticCoeff) :
    c₁ = c₂ ↔ ∀ a b : Fin 3, c₁.coeff a b = c₂.coeff a b :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ BiquadraticCoeff.ext (funext fun a ↦ funext fun b ↦ h a b)⟩

/-- Evaluation of a reference biquadratic polynomial
$q^{\mathrm{rec}}(\xi, \eta) = \sum_{a=0}^2 \sum_{b=0}^2 c_{ab}\,\xi^a \eta^b$. -/
@[expose] def evalBiquadratic (c : BiquadraticCoeff) (ξ η : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, c.coeff a b * ξ ^ (a : ℕ) * η ^ (b : ℕ)

theorem evalBiquadratic_def (c : BiquadraticCoeff) (ξ η : ℝ) :
    evalBiquadratic c ξ η =
      ∑ a : Fin 3, ∑ b : Fin 3, c.coeff a b * ξ ^ (a : ℕ) * η ^ (b : ℕ) := by rfl

/-- Explicit nine-term expansion of `evalBiquadratic` matching the monomial basis
$1, \xi, \eta, \xi^2, \xi\eta, \eta^2, \xi^2\eta, \xi\eta^2, \xi^2\eta^2$. -/
theorem evalBiquadratic_eq (c : BiquadraticCoeff) (ξ η : ℝ) :
    evalBiquadratic c ξ η =
      c.coeff 0 0 + c.coeff 1 0 * ξ + c.coeff 0 1 * η +
        c.coeff 2 0 * ξ ^ 2 + c.coeff 1 1 * ξ * η + c.coeff 0 2 * η ^ 2 +
        c.coeff 2 1 * ξ ^ 2 * η + c.coeff 1 2 * ξ * η ^ 2 +
        c.coeff 2 2 * ξ ^ 2 * η ^ 2 := by
  simp only [evalBiquadratic, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    show ((2 : Fin 3) : ℕ) = 2 by rfl, pow_zero, pow_one, mul_one]
  ring

/-- Exact cell average of a reference biquadratic polynomial over $[-1, 1]^2$:
$\frac{1}{4}\int_{-1}^1 \int_{-1}^1 q^{\mathrm{rec}}(\xi, \eta)\,d\eta\,d\xi$. -/
@[expose] noncomputable def cellAverageRef (c : BiquadraticCoeff) : ℝ :=
  (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, evalBiquadratic c ξ η

theorem cellAverageRef_def (c : BiquadraticCoeff) :
    cellAverageRef c =
      (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, evalBiquadratic c ξ η := by rfl

/-- Closed-form formula for the reference cell average of a biquadratic polynomial on $[-1, 1]^2$:
$\frac{1}{4}\int_{-1}^1\int_{-1}^1 q^{\mathrm{rec}}(\xi,\eta)\,d\eta\,d\xi
= c_{00} + \frac{1}{3}c_{20} + \frac{1}{3}c_{02} + \frac{1}{9}c_{22}$. -/
theorem cellAverageRef_eq (c : BiquadraticCoeff) :
    cellAverageRef c =
      c.coeff 0 0 + (1 / 3 : ℝ) * c.coeff 2 0 +
        (1 / 3 : ℝ) * c.coeff 0 2 + (1 / 9 : ℝ) * c.coeff 2 2 := by
  have hIntPow0 : ∫ x in (-1 : ℝ)..1, (x ^ 0 : ℝ) = 2 := by norm_num
  have hIntPow1 : ∫ x in (-1 : ℝ)..1, (x ^ 1 : ℝ) = 0 := by simp
  have hIntPow2 : ∫ x in (-1 : ℝ)..1, (x ^ 2 : ℝ) = 2 / 3 := by
    rw [integral_pow]; norm_num
  have hInner : ∀ ξ : ℝ, (∫ η in (-1 : ℝ)..1, evalBiquadratic c ξ η) =
      2 * (c.coeff 0 0 + c.coeff 1 0 * ξ + c.coeff 2 0 * ξ ^ 2) +
        (2 / 3 : ℝ) * (c.coeff 0 2 + c.coeff 1 2 * ξ + c.coeff 2 2 * ξ ^ 2) := by
    intro ξ
    have hrew : (fun η : ℝ ↦ evalBiquadratic c ξ η) =
        fun η ↦ ∑ b : Fin 3, (∑ a : Fin 3, c.coeff a b * ξ ^ (a : ℕ)) * η ^ (b : ℕ) := by
      ext η
      simp only [evalBiquadratic, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hib : ∀ b : Fin 3, IntervalIntegrable
        (fun η : ℝ ↦ (∑ a : Fin 3, c.coeff a b * ξ ^ (a : ℕ)) * η ^ (b : ℕ))
        MeasureTheory.volume (-1) 1 := fun b ↦
      ((by fun_prop : Continuous fun η : ℝ ↦
        (∑ a : Fin 3, c.coeff a b * ξ ^ (a : ℕ)) * η ^ (b : ℕ))).intervalIntegrable (-1) 1
    rw [hrew, intervalIntegral.integral_finsetSum (fun b _ ↦ hib b)]
    simp_rw [intervalIntegral.integral_const_mul, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      show ((2 : Fin 3) : ℕ) = 2 by rfl, hIntPow0, hIntPow1, hIntPow2, pow_zero, pow_one,
      mul_one]
    ring
  rw [cellAverageRef_def]
  simp_rw [hInner]
  have h1c : Continuous (fun ξ : ℝ ↦ 2 * (c.coeff 0 0 + c.coeff 1 0 * ξ + c.coeff 2 0 * ξ ^ 2)) :=
    by fun_prop
  have h2c : Continuous (fun ξ : ℝ ↦
      (2 / 3 : ℝ) * (c.coeff 0 2 + c.coeff 1 2 * ξ + c.coeff 2 2 * ξ ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_add (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hadd : ∀ a0 a1 a2 : ℝ,
      ∫ ξ in (-1 : ℝ)..1, (a0 + a1 * ξ + a2 * ξ ^ 2) = 2 * a0 + (2 / 3 : ℝ) * a2 := by
    intro a0 a1 a2
    have ha01 : Continuous (fun ξ : ℝ ↦ a0 + a1 * ξ) := by fun_prop
    have ha1 : Continuous (fun ξ : ℝ ↦ a1 * ξ) := by fun_prop
    have ha2 : Continuous (fun ξ : ℝ ↦ a2 * ξ ^ 2) := by fun_prop
    rw [intervalIntegral.integral_add (ha01.intervalIntegrable _ _) (ha2.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (ha1.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [hadd, hadd]
  ring

/-- Forward DOF extraction from a reference biquadratic polynomial `c`: evaluates at the eight
boundary nodes of $[-1, 1]^2$ and computes `cellAverageRef c`. -/
@[expose] noncomputable def dofsOfBiquadratic (c : BiquadraticCoeff) : CellDofs where
  qMM := evalBiquadratic c (-1) (-1)
  qPM := evalBiquadratic c 1 (-1)
  qMP := evalBiquadratic c (-1) 1
  qPP := evalBiquadratic c 1 1
  qZM := evalBiquadratic c 0 (-1)
  qPZ := evalBiquadratic c 1 0
  qZP := evalBiquadratic c 0 1
  qMZ := evalBiquadratic c (-1) 0
  qBar := cellAverageRef c

/-- Explicit biquadratic reconstruction operator `CellDofs → BiquadraticCoeff` matching the
eight boundary point values and the cell average on $[-1, 1]^2$. -/
noncomputable def reconstructBiquadratic (d : CellDofs) : BiquadraticCoeff where
  coeff a b :=
    let aX := (d.qPZ + d.qMZ) / 2
    let aY := (d.qZP + d.qZM) / 2
    let aC := (d.qPP + d.qMP + d.qPM + d.qMM) / 4
    let c00 := (9 / 4 : ℝ) * d.qBar - (1 / 2 : ℝ) * (aX + aY) - (1 / 4 : ℝ) * aC
    match a.val, b.val with
    | 0, 0 => c00
    | 1, 0 => (d.qPZ - d.qMZ) / 2
    | 0, 1 => (d.qZP - d.qZM) / 2
    | 2, 0 => aX - c00
    | 1, 1 => (d.qPP - d.qMP - d.qPM + d.qMM) / 4
    | 0, 2 => aY - c00
    | 2, 1 => (d.qPP + d.qMP - d.qPM - d.qMM) / 4 - (d.qZP - d.qZM) / 2
    | 1, 2 => (d.qPP - d.qMP + d.qPM - d.qMM) / 4 - (d.qPZ - d.qMZ) / 2
    | _, _ => aC - aX - aY + c00

/-- **Exact interpolation and cell-average preservation**: the biquadratic polynomial
reconstructed from `d : CellDofs` interpolates all eight boundary DOFs and has reference cell
average equal to `d.qBar`. -/
@[simp]
theorem dofsOfBiquadratic_reconstructBiquadratic (d : CellDofs) :
    dofsOfBiquadratic (reconstructBiquadratic d) = d := by
  cases d
  ext <;>
    simp only [dofsOfBiquadratic, evalBiquadratic_eq, cellAverageRef_eq,
      reconstructBiquadratic, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    ring

/-- **Exact reproduction of $Q_2([-1, 1]^2)$ and uniqueness of reconstruction**: applying
`reconstructBiquadratic` to the DOFs of any biquadratic polynomial `c` recovers `c`. -/
@[simp]
theorem reconstructBiquadratic_dofsOfBiquadratic (c : BiquadraticCoeff) :
    reconstructBiquadratic (dofsOfBiquadratic c) = c := by
  rw [BiquadraticCoeff.ext_iff_coeff]
  intro a b
  have hm0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have hm1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have hm2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
  fin_cases a <;> fin_cases b <;>
    simp only [reconstructBiquadratic, dofsOfBiquadratic, evalBiquadratic_eq, cellAverageRef_eq,
      hm0, hm1, hm2, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    ring

/-- Uniqueness corollary: if a biquadratic polynomial `c` matches the 9 degrees of freedom `d`,
then `c` equals `reconstructBiquadratic d`. -/
theorem eq_reconstructBiquadratic_of_dofsOfBiquadratic_eq {c : BiquadraticCoeff} {d : CellDofs}
    (h : dofsOfBiquadratic c = d) : c = reconstructBiquadratic d := by
  rw [← h, reconstructBiquadratic_dofsOfBiquadratic]

/-- Along the right edge $\xi = 1$, the reconstructed biquadratic depends solely on the three
right-edge DOFs `qPM`, `qPZ`, `qPP`. -/
theorem evalBiquadratic_reconstruct_right_edge (d : CellDofs) (η : ℝ) :
    evalBiquadratic (reconstructBiquadratic d) 1 η =
      d.qPZ + (d.qPP - d.qPM) / 2 * η + (d.qPP - 2 * d.qPZ + d.qPM) / 2 * η ^ 2 := by
  cases d
  simp only [evalBiquadratic_eq, reconstructBiquadratic, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Along the left edge $\xi = -1$, the reconstructed biquadratic depends solely on the three
left-edge DOFs `qMM`, `qMZ`, `qMP`. -/
theorem evalBiquadratic_reconstruct_left_edge (d : CellDofs) (η : ℝ) :
    evalBiquadratic (reconstructBiquadratic d) (-1) η =
      d.qMZ + (d.qMP - d.qMM) / 2 * η + (d.qMP - 2 * d.qMZ + d.qMM) / 2 * η ^ 2 := by
  cases d
  simp only [evalBiquadratic_eq, reconstructBiquadratic, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Along the top edge $\eta = 1$, the reconstructed biquadratic depends solely on the three
top-edge DOFs `qMP`, `qZP`, `qPP`. -/
theorem evalBiquadratic_reconstruct_top_edge (d : CellDofs) (ξ : ℝ) :
    evalBiquadratic (reconstructBiquadratic d) ξ 1 =
      d.qZP + (d.qPP - d.qMP) / 2 * ξ + (d.qPP - 2 * d.qZP + d.qMP) / 2 * ξ ^ 2 := by
  cases d
  simp only [evalBiquadratic_eq, reconstructBiquadratic, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Along the bottom edge $\eta = -1$, the reconstructed biquadratic depends solely on the three
bottom-edge DOFs `qMM`, `qZM`, `qPM`. -/
theorem evalBiquadratic_reconstruct_bottom_edge (d : CellDofs) (ξ : ℝ) :
    evalBiquadratic (reconstructBiquadratic d) ξ (-1) =
      d.qZM + (d.qPM - d.qMM) / 2 * ξ + (d.qPM - 2 * d.qZM + d.qMM) / 2 * ξ ^ 2 := by
  cases d
  simp only [evalBiquadratic_eq, reconstructBiquadratic, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- **Vertical inter-cell continuity**: if horizontally adjacent cells `dL` and `dR` share the
three point values along their common vertical interface ($\xi = +1$ in `dL`, $\xi = -1$ in
`dR`), then their reconstructed biquadratic polynomials agree pointwise for all
$\eta \in \mathbb{R}$. -/
theorem evalBiquadratic_reconstruct_continuous_vertical (dL dR : CellDofs)
    (hBot : dL.qPM = dR.qMM) (hMid : dL.qPZ = dR.qMZ) (hTop : dL.qPP = dR.qMP) (η : ℝ) :
    evalBiquadratic (reconstructBiquadratic dL) 1 η =
      evalBiquadratic (reconstructBiquadratic dR) (-1) η := by
  rw [evalBiquadratic_reconstruct_right_edge, evalBiquadratic_reconstruct_left_edge,
    hBot, hMid, hTop]

/-- **Horizontal inter-cell continuity**: if vertically adjacent cells `dB` and `dT` share the
three point values along their common horizontal interface ($\eta = +1$ in `dB`, $\eta = -1$ in
`dT`), then their reconstructed biquadratic polynomials agree pointwise for all
$\xi \in \mathbb{R}$. -/
theorem evalBiquadratic_reconstruct_continuous_horizontal (dB dT : CellDofs)
    (hLeft : dB.qMP = dT.qMM) (hMid : dB.qZP = dT.qZM) (hRight : dB.qPP = dT.qPM) (ξ : ℝ) :
    evalBiquadratic (reconstructBiquadratic dB) ξ 1 =
      evalBiquadratic (reconstructBiquadratic dT) ξ (-1) := by
  rw [evalBiquadratic_reconstruct_top_edge, evalBiquadratic_reconstruct_bottom_edge,
    hLeft, hMid, hRight]

/-! #### Global $C^0$ Piecewise Biquadratic Reconstruction and 4-DOF Storage Equivalence -/

/-- Interface compatibility of a 2D array of per-cell 9-DOF records: adjacent cells agree on
all three shared interface point values across every vertical and horizontal cell edge. -/
@[expose] def IsCompatibleCellDofs (d : ℤ → ℤ → CellDofs) : Prop :=
  (∀ i j : ℤ, (d i j).qPM = (d (i + 1) j).qMM ∧
    (d i j).qPZ = (d (i + 1) j).qMZ ∧ (d i j).qPP = (d (i + 1) j).qMP) ∧
  (∀ i j : ℤ, (d i j).qMP = (d i (j + 1)).qMM ∧
    (d i j).qZP = (d i (j + 1)).qZM ∧ (d i j).qPP = (d i (j + 1)).qPM)

/-- Compact 4-DOF-per-cell Active Flux storage associating with each cell $(i, j)$ its cell
average $Q_{i,j}$ together with three boundary point values: left-edge midpoint
$Q_{i-1/2,j}$, bottom-left corner $Q_{i-1/2,j-1/2}$, and bottom-edge midpoint
$Q_{i,j-1/2}$. -/
@[ext]
structure GridCellStorage where
  /-- Cell average value $Q_{i,j}$. -/
  qAvg : ℤ → ℤ → ℝ
  /-- Left-edge midpoint point value $Q_{i-1/2,j}$. -/
  qLeft : ℤ → ℤ → ℝ
  /-- Bottom-left corner point value $Q_{i-1/2,j-1/2}$. -/
  qCorner : ℤ → ℤ → ℝ
  /-- Bottom-edge midpoint point value $Q_{i,j-1/2}$. -/
  qBottom : ℤ → ℤ → ℝ

/-- Recovers the full 9-DOF record `CellDofs` of cell $(i, j)$ from the compact 4-DOF-per-cell
Active Flux grid storage `s`. -/
@[expose] def GridCellStorage.cellDofs (s : GridCellStorage) (i j : ℤ) : CellDofs where
  qMM := s.qCorner i j
  qPM := s.qCorner (i + 1) j
  qMP := s.qCorner i (j + 1)
  qPP := s.qCorner (i + 1) (j + 1)
  qZM := s.qBottom i j
  qPZ := s.qLeft (i + 1) j
  qZP := s.qBottom i (j + 1)
  qMZ := s.qLeft i j
  qBar := s.qAvg i j

/-- Extracts the compact 4-DOF-per-cell storage from a grid of cell DOFs by taking each cell's
average, left midpoint, bottom-left corner, and bottom midpoint. -/
def storageOfCellDofs (d : ℤ → ℤ → CellDofs) : GridCellStorage where
  qAvg i j := (d i j).qBar
  qLeft i j := (d i j).qMZ
  qCorner i j := (d i j).qMM
  qBottom i j := (d i j).qZM

/-- The 9-DOF records recovered from any `GridCellStorage` are automatically interface-compatible.
-/
theorem isCompatibleCellDofs_cellDofs (s : GridCellStorage) :
    IsCompatibleCellDofs s.cellDofs :=
  ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

@[simp]
theorem storageOfCellDofs_cellDofs (s : GridCellStorage) :
    storageOfCellDofs s.cellDofs = s := by
  cases s; ext i j <;> rfl

@[simp]
theorem cellDofs_storageOfCellDofs {d : ℤ → ℤ → CellDofs} (hd : IsCompatibleCellDofs d)
    (i j : ℤ) : (storageOfCellDofs d).cellDofs i j = d i j := by
  rcases hd with ⟨hv, hh⟩
  have h1 := (hv i j).1
  have h2 := (hv i j).2.1
  have h3 := (hv i j).2.2
  have h4 := (hh i j).1
  have h5 := (hh i j).2.1
  have h6 := (hh i j).2.2
  have hPP : (d (i + 1) (j + 1)).qMM = (d i j).qPP := by
    rw [← (hh (i + 1) j).1, h3]
  ext <;> dsimp [GridCellStorage.cellDofs, storageOfCellDofs]
  · exact h1.symm
  · exact h4.symm
  · exact hPP
  · exact h2.symm
  · exact h5.symm

/-- Equivalence between 4-DOF-per-cell storage `GridCellStorage` and interface-compatible arrays
of 9-DOF `CellDofs` records. -/
def gridCellStorageEquivCompatibleDofs :
    GridCellStorage ≃ { d : ℤ → ℤ → CellDofs // IsCompatibleCellDofs d } where
  toFun s := ⟨s.cellDofs, isCompatibleCellDofs_cellDofs s⟩
  invFun d := storageOfCellDofs d.1
  left_inv s := storageOfCellDofs_cellDofs s
  right_inv d := Subtype.ext (funext fun i ↦ funext fun j ↦ cellDofs_storageOfCellDofs d.2 i j)

/-- Global piecewise biquadratic reconstruction $q^n(x, y)$ defined on $\mathbb{R}^2$ from
an array of cell DOFs `d : ℤ → ℤ → CellDofs` and mesh widths `dx, dy`. -/
@[expose] noncomputable def globalReconstructOfDofs (dx dy : ℝ) (d : ℤ → ℤ → CellDofs)
    (p : ℝ × ℝ) : ℝ :=
  let i := cellIndex dx p.1
  let j := cellIndex dy p.2
  let r := toRefCoord dx dy i j p
  evalBiquadratic (reconstructBiquadratic (d i j)) r.1 r.2

/-- Global piecewise biquadratic reconstruction $q^n(x, y)$ from compact 4-DOF-per-cell
Active Flux storage `s : GridCellStorage`. -/
@[expose] noncomputable def globalReconstruct (dx dy : ℝ) (s : GridCellStorage) (p : ℝ × ℝ) : ℝ :=
  globalReconstructOfDofs dx dy s.cellDofs p

private lemma toRefCoord_fst_eq_one {dx : ℝ} (hdx : 0 < dx) (dy : ℝ) (i j : ℤ) (y : ℝ) :
    (toRefCoord dx dy i j (cellRightEdge dx i, y)).1 = 1 := by
  rw [toRefCoord_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdx.ne']
  ring

private lemma toRefCoord_fst_eq_neg_one {dx : ℝ} (hdx : 0 < dx) (dy : ℝ) (i j : ℤ) (y : ℝ) :
    (toRefCoord dx dy (i + 1) j (cellRightEdge dx i, y)).1 = -1 := by
  rw [toRefCoord_def, cellRightEdge_def, cellCenter_def, Int.cast_add, Int.cast_one]
  field_simp [hdx.ne']
  ring

private lemma toRefCoord_snd_eq_one (dx : ℝ) {dy : ℝ} (hdy : 0 < dy) (i j : ℤ) (x : ℝ) :
    (toRefCoord dx dy i j (x, cellRightEdge dy j)).2 = 1 := by
  simp only [toRefCoord_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdy.ne']
  ring

private lemma toRefCoord_snd_eq_neg_one (dx : ℝ) {dy : ℝ} (hdy : 0 < dy) (i j : ℤ) (x : ℝ) :
    (toRefCoord dx dy i (j + 1) (x, cellRightEdge dy j)).2 = -1 := by
  simp only [toRefCoord_def, cellRightEdge_def, cellCenter_def, Int.cast_add, Int.cast_one]
  field_simp [hdy.ne']
  ring

private lemma toRefCoord_snd_shift (dx dy : ℝ) (i₁ i₂ j : ℤ) (p : ℝ × ℝ) :
    (toRefCoord dx dy i₁ j p).2 = (toRefCoord dx dy i₂ j p).2 := by rfl

private lemma toRefCoord_fst_shift (dx dy : ℝ) (i j₁ j₂ : ℤ) (p : ℝ × ℝ) :
    (toRefCoord dx dy i j₁ p).1 = (toRefCoord dx dy i j₂ p).1 := by rfl

private lemma cellIndex_eq_or_succ_of_mem_Icc {dx x : ℝ} (hdx : 0 < dx) {i : ℤ}
    (hx : x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) :
    (cellIndex dx x = i ∧ x < cellRightEdge dx i) ∨
      (cellIndex dx x = i + 1 ∧ x = cellRightEdge dx i) := by
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · refine Or.inl ⟨(eq_cellIndex_of_isCellIndex hdx ?_).symm, hlt⟩
    rw [isCellIndex_iff]
    exact ⟨hx.1, hlt⟩
  · refine Or.inr ⟨(eq_cellIndex_of_isCellIndex hdx ?_).symm, heq⟩
    rw [isCellIndex_iff, heq, cellRightEdge_eq_succ_cellLeftEdge]
    exact ⟨le_rfl, cellLeftEdge_lt_cellRightEdge hdx (i + 1)⟩

/-- On any closed grid cell `cellRect2D dx dy i j`, the global piecewise reconstruction of a
compatible DOF array agrees pointwise with the local biquadratic polynomial of cell `(i, j)`. -/
theorem globalReconstructOfDofs_eq_on_cell {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {d : ℤ → ℤ → CellDofs} (hd : IsCompatibleCellDofs d) {i j : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ cellRect2D dx dy i j) :
    globalReconstructOfDofs dx dy d p =
      evalBiquadratic (reconstructBiquadratic (d i j))
        (toRefCoord dx dy i j p).1 (toRefCoord dx dy i j p).2 := by
  rw [mem_cellRect2D_iff] at hp
  rcases hd with ⟨hv, hh⟩
  rcases cellIndex_eq_or_succ_of_mem_Icc hdx ⟨hp.1, hp.2.1⟩ with ⟨hxIdx, _⟩ | ⟨hxIdx, hxEq⟩
  · rcases cellIndex_eq_or_succ_of_mem_Icc hdy ⟨hp.2.2.1, hp.2.2.2⟩ with
      ⟨hyIdx, _⟩ | ⟨hyIdx, hyEq⟩
    · simp [globalReconstructOfDofs, hxIdx, hyIdx]
    · simp only [globalReconstructOfDofs, hxIdx, hyIdx]
      have hp2 : p = (p.1, cellRightEdge dy j) := Prod.ext rfl hyEq
      rw [hp2, toRefCoord_snd_eq_neg_one dx hdy i j p.1, toRefCoord_snd_eq_one dx hdy i j p.1,
        toRefCoord_fst_shift dx dy i (j + 1) j]
      exact (evalBiquadratic_reconstruct_continuous_horizontal (d i j) (d i (j + 1))
        (hh i j).1 (hh i j).2.1 (hh i j).2.2 _).symm
  · rcases cellIndex_eq_or_succ_of_mem_Icc hdy ⟨hp.2.2.1, hp.2.2.2⟩ with
      ⟨hyIdx, _⟩ | ⟨hyIdx, hyEq⟩
    · simp only [globalReconstructOfDofs, hxIdx, hyIdx]
      have hp1 : p = (cellRightEdge dx i, p.2) := Prod.ext hxEq rfl
      rw [hp1, toRefCoord_fst_eq_neg_one hdx dy i j p.2, toRefCoord_fst_eq_one hdx dy i j p.2,
        toRefCoord_snd_shift dx dy (i + 1) i j]
      exact (evalBiquadratic_reconstruct_continuous_vertical (d i j) (d (i + 1) j)
        (hv i j).1 (hv i j).2.1 (hv i j).2.2 _).symm
    · simp only [globalReconstructOfDofs, hxIdx, hyIdx]
      have hp12 : p = (cellRightEdge dx i, cellRightEdge dy j) := Prod.ext hxEq hyEq
      rw [hp12, toRefCoord_fst_eq_neg_one hdx dy i (j + 1),
        toRefCoord_snd_eq_neg_one dx hdy (i + 1) j,
        toRefCoord_fst_eq_one hdx dy i j, toRefCoord_snd_eq_one dx hdy i j]
      have hMM : evalBiquadratic (reconstructBiquadratic (d (i + 1) (j + 1))) (-1) (-1) =
          (d (i + 1) (j + 1)).qMM := by
        simpa [dofsOfBiquadratic] using
          congrArg CellDofs.qMM (dofsOfBiquadratic_reconstructBiquadratic (d (i + 1) (j + 1)))
      have hPP : evalBiquadratic (reconstructBiquadratic (d i j)) 1 1 = (d i j).qPP := by
        simpa [dofsOfBiquadratic] using
          congrArg CellDofs.qPP (dofsOfBiquadratic_reconstructBiquadratic (d i j))
      rw [hMM, hPP, ← (hh (i + 1) j).1, (hv i j).2.2]

/-- **Global $C^0$ continuity**: for $\Delta x > 0$, $\Delta y > 0$, and any interface-compatible
cell DOF family `d`, the piecewise biquadratic reconstruction `globalReconstructOfDofs dx dy d`
is globally continuous on $\mathbb{R}^2$. -/
theorem continuous_globalReconstructOfDofs {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {d : ℤ → ℤ → CellDofs} (hd : IsCompatibleCellDofs d) :
    Continuous (globalReconstructOfDofs dx dy d) := by
  rw [continuous_iff_continuousAt]
  intro p0
  set i0 := cellIndex dx p0.1
  set j0 := cellIndex dy p0.2
  have hcell_cont : ∀ i j : ℤ, ContinuousOn (globalReconstructOfDofs dx dy d)
      (cellRect2D dx dy i j) := fun i j ↦ by
    have hpoly : Continuous (fun p : ℝ × ℝ ↦
        evalBiquadratic (reconstructBiquadratic (d i j))
          (toRefCoord dx dy i j p).1 (toRefCoord dx dy i j p).2) := by
      simp only [evalBiquadratic, toRefCoord_def]
      fun_prop
    exact hpoly.continuousOn.congr fun p hp ↦ globalReconstructOfDofs_eq_on_cell hdx hdy hd hp
  have hclosed : ∀ i j : ℤ, IsClosed (cellRect2D dx dy i j) := fun _ _ ↦
    isClosed_Icc.prod isClosed_Icc
  let U : Set (ℝ × ℝ) :=
    Set.Ioo (cellLeftEdge dx (i0 - 1)) (cellRightEdge dx i0) ×ˢ
      Set.Ioo (cellLeftEdge dy (j0 - 1)) (cellRightEdge dy j0)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp0_mem : p0 ∈ U := by
    have hx := isCellIndex_cellIndex hdx p0.1
    have hy := isCellIndex_cellIndex hdy p0.2
    rw [isCellIndex_iff] at hx hy
    have hle_x : cellLeftEdge dx (i0 - 1) < cellLeftEdge dx i0 := by
      rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_sub, Int.cast_one]; nlinarith
    have hle_y : cellLeftEdge dy (j0 - 1) < cellLeftEdge dy j0 := by
      rw [cellLeftEdge_def, cellLeftEdge_def, Int.cast_sub, Int.cast_one]; nlinarith
    exact ⟨⟨hle_x.trans_le hx.1, hx.2⟩, ⟨hle_y.trans_le hy.1, hy.2⟩⟩
  let S : Set (ℝ × ℝ) :=
    (cellRect2D dx dy (i0 - 1) (j0 - 1) ∪ cellRect2D dx dy i0 (j0 - 1)) ∪
      (cellRect2D dx dy (i0 - 1) j0 ∪ cellRect2D dx dy i0 j0)
  have hS_bot : ContinuousOn (globalReconstructOfDofs dx dy d)
      (cellRect2D dx dy (i0 - 1) (j0 - 1) ∪ cellRect2D dx dy i0 (j0 - 1)) :=
    (hcell_cont _ _).union_of_isClosed (hcell_cont _ _) (hclosed _ _) (hclosed _ _)
  have hS_top : ContinuousOn (globalReconstructOfDofs dx dy d)
      (cellRect2D dx dy (i0 - 1) j0 ∪ cellRect2D dx dy i0 j0) :=
    (hcell_cont _ _).union_of_isClosed (hcell_cont _ _) (hclosed _ _) (hclosed _ _)
  have hS_cont : ContinuousOn (globalReconstructOfDofs dx dy d) S :=
    hS_bot.union_of_isClosed hS_top
      ((hclosed _ _).union (hclosed _ _)) ((hclosed _ _).union (hclosed _ _))
  have hU_sub_S : U ⊆ S := by
    intro p hp
    rcases hp with ⟨⟨hxL, hxR⟩, ⟨hyL, hyR⟩⟩
    have hx_split : p.1 ≤ cellRightEdge dx (i0 - 1) ∨ cellLeftEdge dx i0 ≤ p.1 := by
      rw [cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]
      exact le_total p.1 (cellLeftEdge dx i0)
    have hy_split : p.2 ≤ cellRightEdge dy (j0 - 1) ∨ cellLeftEdge dy j0 ≤ p.2 := by
      rw [cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]
      exact le_total p.2 (cellLeftEdge dy j0)
    have hxR' : p.1 ≤ cellRightEdge dx i0 := hxR.le
    have hyR' : p.2 ≤ cellRightEdge dy j0 := hyR.le
    rcases hx_split with hx1 | hx2 <;> rcases hy_split with hy1 | hy2
    · exact Or.inl (Or.inl (by simp [mem_cellRect2D_iff, hxL.le, hx1, hyL.le, hy1]))
    · exact Or.inr (Or.inl (by simp [mem_cellRect2D_iff, hxL.le, hx1, hy2, hyR']))
    · exact Or.inl (Or.inr (by simp [mem_cellRect2D_iff, hx2, hxR', hyL.le, hy1]))
    · exact Or.inr (Or.inr (by simp [mem_cellRect2D_iff, hx2, hxR', hy2, hyR']))
  exact (hS_cont.mono hU_sub_S).continuousAt (hU_open.mem_nhds hp0_mem)

/-- **Global $C^0$ continuity for compact 4-DOF storage**: for $\Delta x > 0$, $\Delta y > 0$,
and any `s : GridCellStorage`, the reconstructed piecewise biquadratic function
`globalReconstruct dx dy s` is continuous on $\mathbb{R}^2$. -/
theorem continuous_globalReconstruct {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (s : GridCellStorage) :
    Continuous (globalReconstruct dx dy s) :=
  continuous_globalReconstructOfDofs hdx hdy (isCompatibleCellDofs_cellDofs s)

/-! #### Non-Degenerate Concrete Instantiations and Witnesses -/

/-- Exact sampling of 9-DOF cell values for a physical function $q : \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$ on cell $(i, j)$ with mesh widths `dx, dy`. -/
noncomputable def sampleCellDofs (q : ℝ → ℝ → ℝ) (dx dy : ℝ) (i j : ℤ) : CellDofs where
  qMM := q (cellLeftEdge dx i) (cellLeftEdge dy j)
  qPM := q (cellRightEdge dx i) (cellLeftEdge dy j)
  qMP := q (cellLeftEdge dx i) (cellRightEdge dy j)
  qPP := q (cellRightEdge dx i) (cellRightEdge dy j)
  qZM := q (cellCenter dx i) (cellLeftEdge dy j)
  qPZ := q (cellRightEdge dx i) (cellCenter dy j)
  qZP := q (cellCenter dx i) (cellRightEdge dy j)
  qMZ := q (cellLeftEdge dx i) (cellCenter dy j)
  qBar := (dx * dy)⁻¹ *
    ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
      ∫ y in cellLeftEdge dy j..cellRightEdge dy j, q x y

/-- Exact sampling of the compact 4-DOF-per-cell storage from a physical function $q : \mathbb{R}
\to \mathbb{R} \to \mathbb{R}$ on a Cartesian grid of mesh widths `dx, dy`. -/
noncomputable def sampleStorage (q : ℝ → ℝ → ℝ) (dx dy : ℝ) : GridCellStorage where
  qAvg i j := (dx * dy)⁻¹ *
    ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
      ∫ y in cellLeftEdge dy j..cellRightEdge dy j, q x y
  qLeft i j := q (cellLeftEdge dx i) (cellCenter dy j)
  qCorner i j := q (cellLeftEdge dx i) (cellLeftEdge dy j)
  qBottom i j := q (cellCenter dx i) (cellLeftEdge dy j)

/-- For any function $q : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, extracting the 9-DOF
record from `sampleStorage q dx dy` recovers `sampleCellDofs q dx dy i j` at every cell
$(i, j)$. -/
theorem sampleStorage_cellDofs_eq (q : ℝ → ℝ → ℝ) (dx dy : ℝ) (i j : ℤ) :
    (sampleStorage q dx dy).cellDofs i j = sampleCellDofs q dx dy i j := by
  ext <;> simp only [GridCellStorage.cellDofs, sampleStorage, sampleCellDofs,
    cellRightEdge_eq_succ_cellLeftEdge]

/-- Concrete non-degenerate quadratic-biquadratic benchmark function
$q(x, y) = x^2 y^2 + 2 x - 3 y + 5$. -/
@[expose] def witnessQuadratic (x y : ℝ) : ℝ :=
  x ^ 2 * y ^ 2 + 2 * x - 3 * y + 5

/-- Non-degenerate concrete instantiation of `CellDofs`, `sampleCellDofs`, and
`reconstructBiquadratic` on `witnessQuadratic` over cell `(0, 0)` with mesh widths `2, 2`. -/
theorem witnessQuadratic_sample_00 :
    sampleCellDofs witnessQuadratic 2 2 0 0 =
      { qMM := 7, qPM := 11, qMP := 1, qPP := 5,
        qZM := 8, qPZ := 7, qZP := 2, qMZ := 3, qBar := 46 / 9 } := by
  have hL : cellLeftEdge 2 0 = -1 := by rw [cellLeftEdge_def]; norm_num
  have hR : cellRightEdge 2 0 = 1 := by rw [cellRightEdge_def]; norm_num
  have hC : cellCenter 2 0 = 0 := by rw [cellCenter_def]; norm_num
  have hInt :
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, witnessQuadratic x y = 184 / 9 := by
    have hinner : ∀ x : ℝ, ∫ y in (-1 : ℝ)..1, witnessQuadratic x y =
        (2 / 3 : ℝ) * x ^ 2 + 4 * x + 10 := by
      intro x
      have hw : (fun y : ℝ ↦ witnessQuadratic x y) =
          fun y ↦ (x ^ 2) * y ^ 2 + (-3 : ℝ) * y + (2 * x + 5) := by
        ext y; simp only [witnessQuadratic]; ring
      rw [hw]
      have ha : Continuous (fun y : ℝ ↦ x ^ 2 * y ^ 2 + (-3 : ℝ) * y) := by fun_prop
      have hb : Continuous (fun y : ℝ ↦ x ^ 2 * y ^ 2) := by fun_prop
      have hc : Continuous (fun y : ℝ ↦ (-3 : ℝ) * y) := by fun_prop
      rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_add (hb.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul, integral_id, integral_pow]
      norm_num
      ring
    simp_rw [hinner]
    have ha : Continuous (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 2 + 4 * x) := by fun_prop
    have hb : Continuous (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 2) := by fun_prop
    have hc : Continuous (fun x : ℝ ↦ (4 : ℝ) * x) := by fun_prop
    rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (hb.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, integral_id, integral_pow]
    norm_num
  ext <;> simp only [sampleCellDofs, hL, hR, hC]
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · simp only [witnessQuadratic]; norm_num
  · rw [hInt]; norm_num

/-- Non-degenerate exact recovery witness: reconstructing from `sampleCellDofs witnessQuadratic 2 2
0 0` reproduces `witnessQuadratic` pointwise on `[-1, 1]^2`. -/
theorem evalBiquadratic_reconstruct_witnessQuadratic (ξ η : ℝ) :
    evalBiquadratic (reconstructBiquadratic (sampleCellDofs witnessQuadratic 2 2 0 0)) ξ η =
      witnessQuadratic ξ η := by
  rw [witnessQuadratic_sample_00]
  simp only [evalBiquadratic_eq, reconstructBiquadratic, witnessQuadratic, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  ring

end BiquadraticReconstruction

end Papers.arxiv_2205_07572
