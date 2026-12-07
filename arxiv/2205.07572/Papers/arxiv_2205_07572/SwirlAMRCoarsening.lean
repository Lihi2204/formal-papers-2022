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

public import Papers.arxiv_2205_07572.QuadtreeAMR
public import Papers.arxiv_2205_07572.AdvectiveTransport

/-!
# 2:1 Coarsening Exactness and Quadrant Geometry for Swirl AMR (Section 4.3, Corollary 4.3)

Helper definitions and exactness lemmas supporting `Papers.arxiv_2205_07572.SwirlAMR`
(`af_amr.tex`, Section 4.3, lines 807–860, `arXiv:2205.07572v2`, CC BY 4.0):

1. **2:1 coarsening exactness**: `conservativeFixFlux_fdVelX/Y`, `swirlFaceFluxF/G`,
   `conservativeFixFlux_swirlFaceFluxF/G`, `constantstateAMR_swirlFlux*`, and
   `swirl_constantstateAMR_cell_preserved`.
2. **Quadrant geometry and native swirl fluxes**: `qLeftEdge`–`qCenterY`,
   `fdVel_discrete_div_free_quadrant`, `qSwirlFluxL/R/B/T`,
   `swirl_quadrant_preserves_constant_states`, `qSwirlFlux_cf_*`, and
   `swirl_amr_local_preserves_constant_states`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume Quadrature

/-! ### 1. Exactness of Staggered Velocities and Simpson Swirl Fluxes under 2:1 Coarsening -/

section CoarseningExactness

/-- Exactness of `fdVelX` under 2:1 vertical coarsening via `conservativeFixFlux`. -/
theorem conservativeFixFlux_fdVelX (Ψ : ℝ → ℝ → ℝ → ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (xFace yMid t : ℝ) :
    conservativeFixFlux (fdVelX Ψ (dy / 2) xFace (yMid - dy / 4) t)
        (fdVelX Ψ (dy / 2) xFace (yMid + dy / 4) t) = fdVelX Ψ dy xFace yMid t := by
  simp only [conservativeFixFlux_def, fdVelX_def]
  rw [show yMid - dy / 4 + (dy / 2) / 2 = yMid by ring,
    show yMid - dy / 4 - (dy / 2) / 2 = yMid - dy / 2 by ring,
    show yMid + dy / 4 + (dy / 2) / 2 = yMid + dy / 2 by ring,
    show yMid + dy / 4 - (dy / 2) / 2 = yMid by ring]; field_simp [hdy]; ring

/-- Exactness of `fdVelY` under 2:1 horizontal coarsening via `conservativeFixFlux`. -/
theorem conservativeFixFlux_fdVelY (Ψ : ℝ → ℝ → ℝ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (xMid yFace t : ℝ) :
    conservativeFixFlux (fdVelY Ψ (dx / 2) (xMid - dx / 4) yFace t)
        (fdVelY Ψ (dx / 2) (xMid + dx / 4) yFace t) = fdVelY Ψ dx xMid yFace t := by
  simp only [conservativeFixFlux_def, fdVelY_def]
  rw [show xMid - dx / 4 + (dx / 2) / 2 = xMid by ring,
    show xMid - dx / 4 - (dx / 2) / 2 = xMid - dx / 2 by ring,
    show xMid + dx / 4 + (dx / 2) / 2 = xMid + dx / 2 by ring,
    show xMid + dx / 4 - (dx / 2) / 2 = xMid by ring]; field_simp [hdx]; ring

/-- Space-time Simpson horizontal flux across `{xFace} × [yMid - dy / 2, yMid + dy / 2]`. -/
noncomputable def swirlFaceFluxF (a : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt xFace yMid dy : ℝ) : ℝ :=
  let yM := yMid - dy / 2; let yP := yMid + dy / 2
  (1 / 6 : ℝ) *
    ((1 / 6 : ℝ) * a xFace yMid t0 * (q0 xFace yM + 4 * q0 xFace yMid + q0 xFace yP) +
      (4 / 6 : ℝ) * a xFace yMid (t0 + dt / 2) *
        (qHalf xFace yM + 4 * qHalf xFace yMid + qHalf xFace yP) +
      (1 / 6 : ℝ) * a xFace yMid (t0 + dt) * (q1 xFace yM + 4 * q1 xFace yMid + q1 xFace yP))

/-- Space-time Simpson vertical flux across `[xMid - dx / 2, xMid + dx / 2] × {yFace}`. -/
noncomputable def swirlFaceFluxG (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt xMid yFace dx : ℝ) : ℝ :=
  let xM := xMid - dx / 2; let xP := xMid + dx / 2
  (1 / 6 : ℝ) *
    ((1 / 6 : ℝ) * b xMid yFace t0 * (q0 xM yFace + 4 * q0 xMid yFace + q0 xP yFace) +
      (4 / 6 : ℝ) * b xMid yFace (t0 + dt / 2) *
        (qHalf xM yFace + 4 * qHalf xMid yFace + qHalf xP yFace) +
      (1 / 6 : ℝ) * b xMid yFace (t0 + dt) * (q1 xM yFace + 4 * q1 xMid yFace + q1 xP yFace))

theorem swirlFaceFluxF_def (a : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt xFace yMid dy : ℝ) :
    let yM := yMid - dy / 2; let yP := yMid + dy / 2
    swirlFaceFluxF a q0 qHalf q1 t0 dt xFace yMid dy = (1 / 6 : ℝ) *
      ((1 / 6 : ℝ) * a xFace yMid t0 * (q0 xFace yM + 4 * q0 xFace yMid + q0 xFace yP) +
        (4 / 6 : ℝ) * a xFace yMid (t0 + dt / 2) *
          (qHalf xFace yM + 4 * qHalf xFace yMid + qHalf xFace yP) +
        (1 / 6 : ℝ) * a xFace yMid (t0 + dt) *
          (q1 xFace yM + 4 * q1 xFace yMid + q1 xFace yP)) := by rfl
theorem swirlFaceFluxG_def (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt xMid yFace dx : ℝ) :
    let xM := xMid - dx / 2; let xP := xMid + dx / 2
    swirlFaceFluxG b q0 qHalf q1 t0 dt xMid yFace dx = (1 / 6 : ℝ) *
      ((1 / 6 : ℝ) * b xMid yFace t0 * (q0 xM yFace + 4 * q0 xMid yFace + q0 xP yFace) +
        (4 / 6 : ℝ) * b xMid yFace (t0 + dt / 2) *
          (qHalf xM yFace + 4 * qHalf xMid yFace + qHalf xP yFace) +
        (1 / 6 : ℝ) * b xMid yFace (t0 + dt) *
          (q1 xM yFace + 4 * q1 xMid yFace + q1 xP yFace)) := by rfl
theorem swirlFaceFluxF_const (a : ℝ → ℝ → ℝ → ℝ) (C t0 dt xFace yMid dy : ℝ) :
    swirlFaceFluxF a (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) t0 dt xFace yMid dy =
      (C / 6) * (a xFace yMid t0 + 4 * a xFace yMid (t0 + dt / 2) + a xFace yMid (t0 + dt)) := by
  rw [swirlFaceFluxF_def]; ring
theorem swirlFaceFluxG_const (b : ℝ → ℝ → ℝ → ℝ) (C t0 dt xMid yFace dx : ℝ) :
    swirlFaceFluxG b (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) t0 dt xMid yFace dx =
      (C / 6) * (b xMid yFace t0 + 4 * b xMid yFace (t0 + dt / 2) + b xMid yFace (t0 + dt)) := by
  rw [swirlFaceFluxG_def]; ring
theorem swirlFaceFluxF_eq_iterated_simpsonAvg (a q : ℝ → ℝ → ℝ → ℝ) (t0 dt xFace yMid dy : ℝ) :
    swirlFaceFluxF a (fun x y ↦ q x y t0) (fun x y ↦ q x y (t0 + dt / 2))
        (fun x y ↦ q x y (t0 + dt)) t0 dt xFace yMid dy =
      simpsonAvg (fun t ↦ a xFace yMid t *
        simpsonAvg (fun y ↦ q xFace y t) (yMid - dy / 2) (yMid + dy / 2)) t0 (t0 + dt) := by
  rw [swirlFaceFluxF_def, simpsonAvg_def]
  simp only [simpsonAvg_def, show (yMid - dy / 2 + (yMid + dy / 2)) / 2 = yMid by ring,
    show (t0 + (t0 + dt)) / 2 = t0 + dt / 2 by ring]; ring
theorem swirlFaceFluxG_eq_iterated_simpsonAvg (b q : ℝ → ℝ → ℝ → ℝ) (t0 dt xMid yFace dx : ℝ) :
    swirlFaceFluxG b (fun x y ↦ q x y t0) (fun x y ↦ q x y (t0 + dt / 2))
        (fun x y ↦ q x y (t0 + dt)) t0 dt xMid yFace dx =
      simpsonAvg (fun t ↦ b xMid yFace t *
        simpsonAvg (fun x ↦ q x yFace t) (xMid - dx / 2) (xMid + dx / 2)) t0 (t0 + dt) := by
  rw [swirlFaceFluxG_def, simpsonAvg_def]
  simp only [simpsonAvg_def, show (xMid - dx / 2 + (xMid + dx / 2)) / 2 = xMid by ring,
    show (t0 + (t0 + dt)) / 2 = t0 + dt / 2 by ring]; ring
theorem swirlFluxF_eq_swirlFaceFluxF (a : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) : swirlFluxF a q0 qHalf q1 t0 dt dx dy i j =
      swirlFaceFluxF a q0 qHalf q1 t0 dt (cellRightEdge dx i) (cellCenter dy j) dy := by
  rw [swirlFluxF_def, swirlFaceFluxF_def,
    show cellCenter dy j - dy / 2 = cellLeftEdge dy j by
      rw [cellCenter_def, cellLeftEdge_def]; ring,
    show cellCenter dy j + dy / 2 = cellRightEdge dy j by
      rw [cellCenter_def, cellRightEdge_def]; ring]
theorem swirlFluxF_pred_eq_swirlFaceFluxF (a : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) : swirlFluxF a q0 qHalf q1 t0 dt dx dy (i - 1) j =
      swirlFaceFluxF a q0 qHalf q1 t0 dt (cellLeftEdge dx i) (cellCenter dy j) dy := by
  rw [swirlFluxF_eq_swirlFaceFluxF, cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]
theorem swirlFluxG_eq_swirlFaceFluxG (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) : swirlFluxG b q0 qHalf q1 t0 dt dx dy i j =
      swirlFaceFluxG b q0 qHalf q1 t0 dt (cellCenter dx i) (cellRightEdge dy j) dx := by
  rw [swirlFluxG_def, swirlFaceFluxG_def,
    show cellCenter dx i - dx / 2 = cellLeftEdge dx i by
      rw [cellCenter_def, cellLeftEdge_def]; ring,
    show cellCenter dx i + dx / 2 = cellRightEdge dx i by
      rw [cellCenter_def, cellRightEdge_def]; ring]
theorem swirlFluxG_pred_eq_swirlFaceFluxG (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt dx dy : ℝ) (i j : ℤ) : swirlFluxG b q0 qHalf q1 t0 dt dx dy i (j - 1) =
      swirlFaceFluxG b q0 qHalf q1 t0 dt (cellCenter dx i) (cellLeftEdge dy j) dx := by
  rw [swirlFluxG_eq_swirlFaceFluxG, cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]

/-- Lifting `conservativeFixFlux_fdVelX` to `swirlFaceFluxF` on constant state `C`. -/
theorem conservativeFixFlux_swirlFaceFluxF (Ψ : ℝ → ℝ → ℝ → ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (C t0 dt xFace yMid : ℝ) : conservativeFixFlux
      (swirlFaceFluxF (fdVelX Ψ (dy / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt xFace (yMid - dy / 4) (dy / 2))
      (swirlFaceFluxF (fdVelX Ψ (dy / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt xFace (yMid + dy / 4) (dy / 2)) =
      swirlFaceFluxF (fdVelX Ψ dy) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt xFace yMid dy := by
  simp only [swirlFaceFluxF_const]
  have h0 := conservativeFixFlux_fdVelX Ψ hdy xFace yMid t0
  have hh := conservativeFixFlux_fdVelX Ψ hdy xFace yMid (t0 + dt / 2)
  have h1 := conservativeFixFlux_fdVelX Ψ hdy xFace yMid (t0 + dt)
  rw [conservativeFixFlux_def] at h0 hh h1 ⊢; linear_combination (C / 6) * (h0 + 4 * hh + h1)

/-- Lifting `conservativeFixFlux_fdVelY` to `swirlFaceFluxG` on constant state `C`. -/
theorem conservativeFixFlux_swirlFaceFluxG (Ψ : ℝ → ℝ → ℝ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (C t0 dt xMid yFace : ℝ) : conservativeFixFlux
      (swirlFaceFluxG (fdVelY Ψ (dx / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt (xMid - dx / 4) yFace (dx / 2))
      (swirlFaceFluxG (fdVelY Ψ (dx / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt (xMid + dx / 4) yFace (dx / 2)) =
      swirlFaceFluxG (fdVelY Ψ dx) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt xMid yFace dx := by
  simp only [swirlFaceFluxG_const]
  have h0 := conservativeFixFlux_fdVelY Ψ hdx xMid yFace t0
  have hh := conservativeFixFlux_fdVelY Ψ hdx xMid yFace (t0 + dt / 2)
  have h1 := conservativeFixFlux_fdVelY Ψ hdx xMid yFace (t0 + dt)
  rw [conservativeFixFlux_def] at h0 hh h1 ⊢; linear_combination (C / 6) * (h0 + 4 * hh + h1)

/-- Coarse-left / two-fine-right configuration at `(x_{i+1/2}, y_j)`. -/
theorem constantstateAMR_swirlFluxF_right (Ψ : ℝ → ℝ → ℝ → ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (C t0 dt dx : ℝ) (i j : ℤ) : let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    conservativeFixFlux
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC t0 dt
          (cellRightEdge dx i) (cellCenter dy j - dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC t0 dt
          (cellRightEdge dx i) (cellCenter dy j + dy / 4) (dy / 2)) =
      swirlFluxF (fdVelX Ψ dy) qC qC qC t0 dt dx dy i j := by
  intro qC; rw [swirlFluxF_eq_swirlFaceFluxF]
  exact conservativeFixFlux_swirlFaceFluxF Ψ hdy C _ _ _ _

/-- Two-fine-left / coarse-right configuration at `(x_{i-1/2}, y_j)`. -/
theorem constantstateAMR_swirlFluxF_left (Ψ : ℝ → ℝ → ℝ → ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (C t0 dt dx : ℝ) (i j : ℤ) : let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    conservativeFixFlux
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC t0 dt
          (cellLeftEdge dx i) (cellCenter dy j - dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC t0 dt
          (cellLeftEdge dx i) (cellCenter dy j + dy / 4) (dy / 2)) =
      swirlFluxF (fdVelX Ψ dy) qC qC qC t0 dt dx dy (i - 1) j := by
  intro qC; rw [swirlFluxF_pred_eq_swirlFaceFluxF]
  exact conservativeFixFlux_swirlFaceFluxF Ψ hdy C _ _ _ _

/-- Coarse-bottom / two-fine-top configuration at `(x_i, y_{j+1/2})`. -/
theorem constantstateAMR_swirlFluxG_top (Ψ : ℝ → ℝ → ℝ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (C t0 dt dy : ℝ) (i j : ℤ) : let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    conservativeFixFlux
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC t0 dt
          (cellCenter dx i - dx / 4) (cellRightEdge dy j) (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC t0 dt
          (cellCenter dx i + dx / 4) (cellRightEdge dy j) (dx / 2)) =
      swirlFluxG (fdVelY Ψ dx) qC qC qC t0 dt dx dy i j := by
  intro qC; rw [swirlFluxG_eq_swirlFaceFluxG]
  exact conservativeFixFlux_swirlFaceFluxG Ψ hdx C _ _ _ _

/-- Two-fine-bottom / coarse-top configuration at `(x_i, y_{j-1/2})`. -/
theorem constantstateAMR_swirlFluxG_bottom (Ψ : ℝ → ℝ → ℝ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (C t0 dt dy : ℝ) (i j : ℤ) : let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    conservativeFixFlux
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC t0 dt
          (cellCenter dx i - dx / 4) (cellLeftEdge dy j) (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC t0 dt
          (cellCenter dx i + dx / 4) (cellLeftEdge dy j) (dx / 2)) =
      swirlFluxG (fdVelY Ψ dx) qC qC qC t0 dt dx dy i (j - 1) := by
  intro qC; rw [swirlFluxG_pred_eq_swirlFaceFluxG]
  exact conservativeFixFlux_swirlFaceFluxG Ψ hdx C _ _ _ _

/-- Single-cell constant-state preservation on `(i, j)` when each face independently uses either
the regular coarse swirl flux or the 2:1 Berger–Colella conservative fix without subcycling. -/
theorem swirl_constantstateAMR_cell_preserved (Ψ : ℝ → ℝ → ℝ → ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (C t0 dt : ℝ) (i j : ℤ) (fL fR gB gT : ℝ)
    (hfL : fL = swirlFluxF (fdVelX Ψ dy) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt dx dy (i - 1) j ∨
      fL = conservativeFixFlux
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellLeftEdge dx i) (cellCenter dy j - dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellLeftEdge dx i) (cellCenter dy j + dy / 4) (dy / 2)))
    (hfR : fR = swirlFluxF (fdVelX Ψ dy) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt dx dy i j ∨
      fR = conservativeFixFlux
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellRightEdge dx i) (cellCenter dy j - dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellRightEdge dx i) (cellCenter dy j + dy / 4) (dy / 2)))
    (hgB : gB = swirlFluxG (fdVelY Ψ dx) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt dx dy i (j - 1) ∨
      gB = conservativeFixFlux
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellCenter dx i - dx / 4) (cellLeftEdge dy j) (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellCenter dx i + dx / 4) (cellLeftEdge dy j) (dx / 2)))
    (hgT : gT = swirlFluxG (fdVelY Ψ dx) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
        t0 dt dx dy i j ∨
      gT = conservativeFixFlux
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellCenter dx i - dx / 4) (cellRightEdge dy j) (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C)
          t0 dt (cellCenter dx i + dx / 4) (cellRightEdge dy j) (dx / 2))) :
    subcycleCellUpdate 1 dt dx dy C (fun _ ↦ fL) (fun _ ↦ fR) (fun _ ↦ gB) (fun _ ↦ gT) = C := by
  rw [hfL.elim id fun h ↦ h ▸ constantstateAMR_swirlFluxF_left Ψ hdy C t0 dt dx i j,
    hfR.elim id fun h ↦ h ▸ constantstateAMR_swirlFluxF_right Ψ hdy C t0 dt dx i j,
    hgB.elim id fun h ↦ h ▸ constantstateAMR_swirlFluxG_bottom Ψ hdx C t0 dt dy i j,
    hgT.elim id fun h ↦ h ▸ constantstateAMR_swirlFluxG_top Ψ hdx C t0 dt dy i j,
    subcycleCellUpdate_one]
  simpa [fvUpdate2D_def] using swirl_preserves_constant_states Ψ hdx hdy C t0 dt i j

end CoarseningExactness

/-! ### 2. Quadrant Geometry and Native Swirl Fluxes -/

section QuadrantGeometry

/-- Left physical $x$-coordinate `q.ix * quadrantWidth L q` of quadrant `q`. -/
noncomputable def qLeftEdge (L : ℝ) (q : Quadrant) : ℝ := (q.ix : ℝ) * quadrantWidth L q
/-- Right physical $x$-coordinate `(q.ix + 1) * quadrantWidth L q` of quadrant `q`. -/
noncomputable def qRightEdge (L : ℝ) (q : Quadrant) : ℝ := ((q.ix : ℝ) + 1) * quadrantWidth L q
/-- Bottom physical $y$-coordinate `q.iy * quadrantWidth L q` of quadrant `q`. -/
noncomputable def qBottomEdge (L : ℝ) (q : Quadrant) : ℝ := (q.iy : ℝ) * quadrantWidth L q
/-- Top physical $y$-coordinate `(q.iy + 1) * quadrantWidth L q` of quadrant `q`. -/
noncomputable def qTopEdge (L : ℝ) (q : Quadrant) : ℝ := ((q.iy : ℝ) + 1) * quadrantWidth L q
/-- Physical $x$-center `(q.ix + 1 / 2) * quadrantWidth L q` of quadrant `q`. -/
noncomputable def qCenterX (L : ℝ) (q : Quadrant) : ℝ := ((q.ix : ℝ) + 1 / 2) * quadrantWidth L q
/-- Physical $y$-center `(q.iy + 1 / 2) * quadrantWidth L q` of quadrant `q`. -/
noncomputable def qCenterY (L : ℝ) (q : Quadrant) : ℝ := ((q.iy : ℝ) + 1 / 2) * quadrantWidth L q

theorem qLeftEdge_def (L : ℝ) (q : Quadrant) :
    qLeftEdge L q = (q.ix : ℝ) * quadrantWidth L q := by rfl
theorem qRightEdge_def (L : ℝ) (q : Quadrant) :
    qRightEdge L q = ((q.ix : ℝ) + 1) * quadrantWidth L q := by rfl
theorem qBottomEdge_def (L : ℝ) (q : Quadrant) :
    qBottomEdge L q = (q.iy : ℝ) * quadrantWidth L q := by rfl
theorem qTopEdge_def (L : ℝ) (q : Quadrant) :
    qTopEdge L q = ((q.iy : ℝ) + 1) * quadrantWidth L q := by rfl
theorem qCenterX_def (L : ℝ) (q : Quadrant) :
    qCenterX L q = ((q.ix : ℝ) + 1 / 2) * quadrantWidth L q := by rfl
theorem qCenterY_def (L : ℝ) (q : Quadrant) :
    qCenterY L q = ((q.iy : ℝ) + 1 / 2) * quadrantWidth L q := by rfl

@[simp, grind =] theorem qRightEdge_sub_qLeftEdge (L : ℝ) (q : Quadrant) :
    qRightEdge L q - qLeftEdge L q = quadrantWidth L q := by
  rw [qRightEdge_def, qLeftEdge_def]; ring
@[simp, grind =] theorem qTopEdge_sub_qBottomEdge (L : ℝ) (q : Quadrant) :
    qTopEdge L q - qBottomEdge L q = quadrantWidth L q := by
  rw [qTopEdge_def, qBottomEdge_def]; ring

theorem qCenterX_sub_half_width (L : ℝ) (q : Quadrant) :
    qCenterX L q - quadrantWidth L q / 2 = qLeftEdge L q := by
  rw [qCenterX_def L q, qLeftEdge_def L q]; ring
theorem qCenterX_add_half_width (L : ℝ) (q : Quadrant) :
    qCenterX L q + quadrantWidth L q / 2 = qRightEdge L q := by
  rw [qCenterX_def L q, qRightEdge_def L q]; ring
theorem qCenterY_sub_half_width (L : ℝ) (q : Quadrant) :
    qCenterY L q - quadrantWidth L q / 2 = qBottomEdge L q := by
  rw [qCenterY_def L q, qBottomEdge_def L q]; ring
theorem qCenterY_add_half_width (L : ℝ) (q : Quadrant) :
    qCenterY L q + quadrantWidth L q / 2 = qTopEdge L q := by
  rw [qCenterY_def L q, qTopEdge_def L q]; ring

theorem mem_quadrantRect_iff_edges (L : ℝ) (q : Quadrant) (p : ℝ × ℝ) :
    p ∈ quadrantRect L q ↔
      qLeftEdge L q ≤ p.1 ∧ p.1 ≤ qRightEdge L q ∧
        qBottomEdge L q ≤ p.2 ∧ p.2 ≤ qTopEdge L q := mem_quadrantRect_iff L q p

theorem quadrantWidth_ne_zero' {L : ℝ} (hL : L ≠ 0) (q : Quadrant) :
    quadrantWidth L q ≠ 0 := by
  rw [quadrantWidth_def L q]; exact div_ne_zero hL (pow_ne_zero q.level two_ne_zero)
theorem quadrantWidth_succ_mk (L : ℝ) (q : Quadrant) (ix' iy' : ℤ) :
    quadrantWidth L ⟨q.level + 1, ix', iy'⟩ = quadrantWidth L q / 2 := by
  simp only [quadrantWidth_def L q, quadrantWidth_def L ⟨q.level + 1, ix', iy'⟩, pow_succ]; ring
theorem qLeftEdge_rightFine (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qLeftEdge L ⟨q.level + 1, 2 * (q.ix + 1), dy⟩ = qRightEdge L q := by
  rw [qLeftEdge_def, qRightEdge_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qCenterY_fineBot (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qCenterY L ⟨q.level + 1, dx, 2 * q.iy⟩ = qCenterY L q - quadrantWidth L q / 4 := by
  rw [qCenterY_def, qCenterY_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qCenterY_fineTop (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qCenterY L ⟨q.level + 1, dx, 2 * q.iy + 1⟩ = qCenterY L q + quadrantWidth L q / 4 := by
  rw [qCenterY_def, qCenterY_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qRightEdge_leftFine (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qRightEdge L ⟨q.level + 1, 2 * q.ix - 1, dy⟩ = qLeftEdge L q := by
  rw [qRightEdge_def, qLeftEdge_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qBottomEdge_topFine (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qBottomEdge L ⟨q.level + 1, dx, 2 * (q.iy + 1)⟩ = qTopEdge L q := by
  rw [qBottomEdge_def, qTopEdge_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qCenterX_fineLeft (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qCenterX L ⟨q.level + 1, 2 * q.ix, dy⟩ = qCenterX L q - quadrantWidth L q / 4 := by
  rw [qCenterX_def, qCenterX_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qCenterX_fineRight (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qCenterX L ⟨q.level + 1, 2 * q.ix + 1, dy⟩ = qCenterX L q + quadrantWidth L q / 4 := by
  rw [qCenterX_def, qCenterX_def, quadrantWidth_succ_mk L q]; push_cast; ring
theorem qTopEdge_bottomFine (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qTopEdge L ⟨q.level + 1, dx, 2 * q.iy - 1⟩ = qBottomEdge L q := by
  rw [qTopEdge_def, qBottomEdge_def, quadrantWidth_succ_mk L q]; push_cast; ring

/-- Exact discrete divergence cancellation for `fdVelX` and `fdVelY` on any quadrant `q`. -/
theorem fdVel_discrete_div_free_quadrant (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0)
    (q : Quadrant) (t : ℝ) :
    let w := quadrantWidth L q
    (fdVelX Ψ w (qRightEdge L q) (qCenterY L q) t -
        fdVelX Ψ w (qLeftEdge L q) (qCenterY L q) t) / w +
      (fdVelY Ψ w (qCenterX L q) (qTopEdge L q) t -
        fdVelY Ψ w (qCenterX L q) (qBottomEdge L q) t) / w = 0 := by
  intro w; have hw : w ≠ 0 := quadrantWidth_ne_zero' hL q
  simp only [fdVelX_def, fdVelY_def]
  rw [qCenterY_add_half_width, qCenterY_sub_half_width, qCenterX_add_half_width,
    qCenterX_sub_half_width]; field_simp [hw]; ring

/-- Native swirl Active Flux left-face flux of quadrant `q`. -/
noncomputable def qSwirlFluxL (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) : ℝ :=
  let w := quadrantWidth L q
  swirlFaceFluxF (fdVelX Ψ w) q0 qHalf q1 t0 dt (qLeftEdge L q) (qCenterY L q) w
/-- Native swirl Active Flux right-face flux of quadrant `q`. -/
noncomputable def qSwirlFluxR (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) : ℝ :=
  let w := quadrantWidth L q
  swirlFaceFluxF (fdVelX Ψ w) q0 qHalf q1 t0 dt (qRightEdge L q) (qCenterY L q) w
/-- Native swirl Active Flux bottom-face flux of quadrant `q`. -/
noncomputable def qSwirlFluxB (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) : ℝ :=
  let w := quadrantWidth L q
  swirlFaceFluxG (fdVelY Ψ w) q0 qHalf q1 t0 dt (qCenterX L q) (qBottomEdge L q) w
/-- Native swirl Active Flux top-face flux of quadrant `q`. -/
noncomputable def qSwirlFluxT (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) : ℝ :=
  let w := quadrantWidth L q
  swirlFaceFluxG (fdVelY Ψ w) q0 qHalf q1 t0 dt (qCenterX L q) (qTopEdge L q) w

theorem qSwirlFluxL_def (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) :
    qSwirlFluxL Ψ q0 qHalf q1 L t0 dt q =
      swirlFaceFluxF (fdVelX Ψ (quadrantWidth L q)) q0 qHalf q1 t0 dt
        (qLeftEdge L q) (qCenterY L q) (quadrantWidth L q) := by rfl
theorem qSwirlFluxR_def (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) :
    qSwirlFluxR Ψ q0 qHalf q1 L t0 dt q =
      swirlFaceFluxF (fdVelX Ψ (quadrantWidth L q)) q0 qHalf q1 t0 dt
        (qRightEdge L q) (qCenterY L q) (quadrantWidth L q) := by rfl
theorem qSwirlFluxB_def (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) :
    qSwirlFluxB Ψ q0 qHalf q1 L t0 dt q =
      swirlFaceFluxG (fdVelY Ψ (quadrantWidth L q)) q0 qHalf q1 t0 dt
        (qCenterX L q) (qBottomEdge L q) (quadrantWidth L q) := by rfl
theorem qSwirlFluxT_def (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (q : Quadrant) :
    qSwirlFluxT Ψ q0 qHalf q1 L t0 dt q =
      swirlFaceFluxG (fdVelY Ψ (quadrantWidth L q)) q0 qHalf q1 t0 dt
        (qCenterX L q) (qTopEdge L q) (quadrantWidth L q) := by rfl

theorem qSwirlFluxL_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelX Ψ w (qLeftEdge L q) (qCenterY L q) t0 + 4 * fdVelX Ψ w (qLeftEdge L q)
        (qCenterY L q) (t0 + dt / 2) + fdVelX Ψ w (qLeftEdge L q) (qCenterY L q) (t0 + dt)) := by
  rw [qSwirlFluxL_def, swirlFaceFluxF_const]
theorem qSwirlFluxR_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelX Ψ w (qRightEdge L q) (qCenterY L q) t0 + 4 * fdVelX Ψ w (qRightEdge L q)
        (qCenterY L q) (t0 + dt / 2) + fdVelX Ψ w (qRightEdge L q) (qCenterY L q) (t0 + dt)) := by
  rw [qSwirlFluxR_def, swirlFaceFluxF_const]
theorem qSwirlFluxB_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelY Ψ w (qCenterX L q) (qBottomEdge L q) t0 + 4 * fdVelY Ψ w (qCenterX L q)
        (qBottomEdge L q) (t0 + dt / 2) +
        fdVelY Ψ w (qCenterX L q) (qBottomEdge L q) (t0 + dt)) := by
  rw [qSwirlFluxB_def, swirlFaceFluxG_const]
theorem qSwirlFluxT_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelY Ψ w (qCenterX L q) (qTopEdge L q) t0 + 4 * fdVelY Ψ w (qCenterX L q)
        (qTopEdge L q) (t0 + dt / 2) + fdVelY Ψ w (qCenterX L q) (qTopEdge L q) (t0 + dt)) := by
  rw [qSwirlFluxT_def, swirlFaceFluxG_const]

/-- Single-step constant-state preservation on any quadrant `q` using native swirl fluxes without
subcycling. -/
theorem swirl_quadrant_preserves_constant_states (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0)
    (C t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q; let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    subcycleCellUpdate 1 dt w w C
        (fun _ ↦ qSwirlFluxL Ψ qC qC qC L t0 dt q) (fun _ ↦ qSwirlFluxR Ψ qC qC qC L t0 dt q)
        (fun _ ↦ qSwirlFluxB Ψ qC qC qC L t0 dt q) (fun _ ↦ qSwirlFluxT Ψ qC qC qC L t0 dt q) =
      C := by
  intro w qC
  rw [subcycleCellUpdate_one, qSwirlFluxL_const, qSwirlFluxR_const, qSwirlFluxB_const,
    qSwirlFluxT_const]
  have h0 := fdVel_discrete_div_free_quadrant Ψ hL q t0
  have hh := fdVel_discrete_div_free_quadrant Ψ hL q (t0 + dt / 2)
  have h1 := fdVel_discrete_div_free_quadrant Ψ hL q (t0 + dt)
  dsimp only at h0 hh h1; linear_combination -(C * dt / 6) * (h0 + 4 * hh + h1)

theorem qSwirlFlux_cf_L (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩)
      (qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩) =
      qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  rw [qSwirlFluxR_def, qSwirlFluxR_def, qSwirlFluxL_def, quadrantWidth_succ_mk,
    quadrantWidth_succ_mk, qRightEdge_leftFine, qRightEdge_leftFine, qCenterY_fineBot,
    qCenterY_fineTop]
  exact conservativeFixFlux_swirlFaceFluxF Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

theorem qSwirlFlux_cf_R (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩)
      (qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩) =
      qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  rw [qSwirlFluxL_def, qSwirlFluxL_def, qSwirlFluxR_def, quadrantWidth_succ_mk,
    quadrantWidth_succ_mk, qLeftEdge_rightFine, qLeftEdge_rightFine, qCenterY_fineBot,
    qCenterY_fineTop]
  exact conservativeFixFlux_swirlFaceFluxF Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

theorem qSwirlFlux_cf_B (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩)
      (qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩) =
      qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  rw [qSwirlFluxT_def, qSwirlFluxT_def, qSwirlFluxB_def, quadrantWidth_succ_mk,
    quadrantWidth_succ_mk, qTopEdge_bottomFine, qTopEdge_bottomFine, qCenterX_fineLeft,
    qCenterX_fineRight]
  exact conservativeFixFlux_swirlFaceFluxG Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

theorem qSwirlFlux_cf_T (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩)
      (qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩) =
      qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  rw [qSwirlFluxB_def, qSwirlFluxB_def, qSwirlFluxT_def, quadrantWidth_succ_mk,
    quadrantWidth_succ_mk, qBottomEdge_topFine, qBottomEdge_topFine, qCenterX_fineLeft,
    qCenterX_fineRight]
  exact conservativeFixFlux_swirlFaceFluxG Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

/-- Local constant-state preservation on any quadrant `q` when each face independently uses
either its native swirl flux or the Berger–Colella conservative fix (`conservativeFixFlux`) of
the two adjacent half-width fine swirl fluxes without subcycling. -/
theorem swirl_amr_local_preserves_constant_states (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0)
    (C t0 dt : ℝ) (q : Quadrant) (fL fR gB gT : ℝ)
    (hfL : fL = qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q ∨
      fL = conservativeFixFlux
        (qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩)
        (qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩))
    (hfR : fR = qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q ∨
      fR = conservativeFixFlux
        (qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩)
        (qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩))
    (hgB : gB = qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q ∨
      gB = conservativeFixFlux
        (qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩)
        (qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩))
    (hgT : gT = qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q ∨
      gT = conservativeFixFlux
        (qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩)
        (qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
          ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩)) :
    let w := quadrantWidth L q
    subcycleCellUpdate 1 dt w w C (fun _ ↦ fL) (fun _ ↦ fR) (fun _ ↦ gB) (fun _ ↦ gT) = C := by
  rw [hfL.elim id (·.trans (qSwirlFlux_cf_L Ψ hL C t0 dt q)),
    hfR.elim id (·.trans (qSwirlFlux_cf_R Ψ hL C t0 dt q)),
    hgB.elim id (·.trans (qSwirlFlux_cf_B Ψ hL C t0 dt q)),
    hgT.elim id (·.trans (qSwirlFlux_cf_T Ψ hL C t0 dt q))]
  exact swirl_quadrant_preserves_constant_states Ψ hL C t0 dt q

end QuadrantGeometry

end Papers.arxiv_2205_07572
