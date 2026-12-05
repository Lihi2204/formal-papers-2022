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
# Constant-State Preservation for Swirl Active Flux on AMR Meshes (Section 4.3, Corollary 4.3)

Formalization of Corollary 4.3 (`constantstateAMR-eps-converted-to.pdf`, Section 4.3, lines
807–860 and 923–924) of Calhoun, Chudzik, and Helzel (`arXiv:2205.07572`, CC BY 4.0):

1. **2:1 coarsening exactness**: `conservativeFixFlux_fdVelX/Y`, `swirlFaceFluxF/G`,
   `conservativeFixFlux_swirlFaceFluxF/G`, `constantstateAMR_swirlFlux*`, and
   `swirl_constantstateAMR_cell_preserved`.
2. **Composite-mesh Corollary 4.3 (without subcycling)**: quadrant geometry
   (`qLeftEdge`–`qCenterY`), `fdVel_discrete_div_free_quadrant`,
   `swirl_amr_local_preserves_constant_states`, `amrSwirlFluxL/R/B/T`,
   `amrSwirlFlux_isConservativeFixFluxes`, `amrSwirlFlux_total_mass`,
   `swirlAMR_quadrant_preserves_constant_states`, and `N × N` patchwise Active Flux
   preservation (`swirlAMR_preserves_constant_states`).
3. **Subcycling counterexample & discrepancy**: `swirlAMR_twoLevel_witness`,
   `swirlSubcycled_constant_state_discrepancy`,
   `swirlSubcycled_timeIndep_preserves_constant_states`, and
   `not_swirlSubcycled_preserves_constant_states` on `twoLevelBalancedMesh` with `swirlStream`.

## Source correspondence & errata

- Source: `af_amr.tex`, Section 4.3, lines
  807–860 and 923–924 (`constantstateAMR-eps-converted-to.pdf`). Errata: None.
-/

@[expose] public section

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
        (1 / 6 : ℝ) * a xFace yMid (t0 + dt) * (q1 xFace yM + 4 * q1 xFace yMid + q1 xFace yP)) :=
  rfl
theorem swirlFaceFluxG_def (b : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (t0 dt xMid yFace dx : ℝ) :
    let xM := xMid - dx / 2; let xP := xMid + dx / 2
    swirlFaceFluxG b q0 qHalf q1 t0 dt xMid yFace dx = (1 / 6 : ℝ) *
      ((1 / 6 : ℝ) * b xMid yFace t0 * (q0 xM yFace + 4 * q0 xMid yFace + q0 xP yFace) +
        (4 / 6 : ℝ) * b xMid yFace (t0 + dt / 2) *
          (qHalf xM yFace + 4 * qHalf xMid yFace + qHalf xP yFace) +
        (1 / 6 : ℝ) * b xMid yFace (t0 + dt) * (q1 xM yFace + 4 * q1 xMid yFace + q1 xP yFace)) :=
  rfl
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
  simp only [conservativeFixFlux_def] at h0 hh h1 ⊢; linear_combination (C / 6) * (h0 + 4 * hh + h1)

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
  simp only [conservativeFixFlux_def] at h0 hh h1 ⊢; linear_combination (C / 6) * (h0 + 4 * hh + h1)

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

/-! ### 2. Quadrant-Level Swirl AMR Geometry and Constant-State Preservation -/

section QuadrantSwirlAMR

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
    qLeftEdge L q = (q.ix : ℝ) * quadrantWidth L q := rfl
theorem qRightEdge_def (L : ℝ) (q : Quadrant) :
    qRightEdge L q = ((q.ix : ℝ) + 1) * quadrantWidth L q := rfl
theorem qBottomEdge_def (L : ℝ) (q : Quadrant) :
    qBottomEdge L q = (q.iy : ℝ) * quadrantWidth L q := rfl
theorem qTopEdge_def (L : ℝ) (q : Quadrant) :
    qTopEdge L q = ((q.iy : ℝ) + 1) * quadrantWidth L q := rfl
theorem qCenterX_def (L : ℝ) (q : Quadrant) :
    qCenterX L q = ((q.ix : ℝ) + 1 / 2) * quadrantWidth L q := rfl
theorem qCenterY_def (L : ℝ) (q : Quadrant) :
    qCenterY L q = ((q.iy : ℝ) + 1 / 2) * quadrantWidth L q := rfl

@[simp, grind =] theorem qRightEdge_sub_qLeftEdge (L : ℝ) (q : Quadrant) :
    qRightEdge L q - qLeftEdge L q = quadrantWidth L q := by
  rw [qRightEdge_def, qLeftEdge_def]; ring
@[simp, grind =] theorem qTopEdge_sub_qBottomEdge (L : ℝ) (q : Quadrant) :
    qTopEdge L q - qBottomEdge L q = quadrantWidth L q := by
  rw [qTopEdge_def, qBottomEdge_def]; ring

theorem qCenterX_sub_half_width (L : ℝ) (q : Quadrant) :
    qCenterX L q - quadrantWidth L q / 2 = qLeftEdge L q := by
  rw [qCenterX_def, qLeftEdge_def]; ring
theorem qCenterX_add_half_width (L : ℝ) (q : Quadrant) :
    qCenterX L q + quadrantWidth L q / 2 = qRightEdge L q := by
  rw [qCenterX_def, qRightEdge_def]; ring
theorem qCenterY_sub_half_width (L : ℝ) (q : Quadrant) :
    qCenterY L q - quadrantWidth L q / 2 = qBottomEdge L q := by
  rw [qCenterY_def, qBottomEdge_def]; ring
theorem qCenterY_add_half_width (L : ℝ) (q : Quadrant) :
    qCenterY L q + quadrantWidth L q / 2 = qTopEdge L q := by rw [qCenterY_def, qTopEdge_def]; ring

theorem mem_quadrantRect_iff_edges (L : ℝ) (q : Quadrant) (p : ℝ × ℝ) :
    p ∈ quadrantRect L q ↔
      qLeftEdge L q ≤ p.1 ∧ p.1 ≤ qRightEdge L q ∧
        qBottomEdge L q ≤ p.2 ∧ p.2 ≤ qTopEdge L q := mem_quadrantRect_iff L q p

private lemma quadrantWidth_ne_zero' {L : ℝ} (hL : L ≠ 0) (q : Quadrant) :
    quadrantWidth L q ≠ 0 := by
  rw [quadrantWidth_def]; exact div_ne_zero hL (pow_ne_zero _ two_ne_zero)
private lemma quadrantWidth_succ_mk (L : ℝ) (q : Quadrant) (ix' iy' : ℤ) :
    quadrantWidth L ⟨q.level + 1, ix', iy'⟩ = quadrantWidth L q / 2 := by
  simp only [quadrantWidth_def, pow_succ]; ring
private lemma qLeftEdge_rightFine (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qLeftEdge L ⟨q.level + 1, 2 * (q.ix + 1), dy⟩ = qRightEdge L q := by
  rw [qLeftEdge_def, qRightEdge_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qCenterY_fineBot (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qCenterY L ⟨q.level + 1, dx, 2 * q.iy⟩ = qCenterY L q - quadrantWidth L q / 4 := by
  rw [qCenterY_def, qCenterY_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qCenterY_fineTop (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qCenterY L ⟨q.level + 1, dx, 2 * q.iy + 1⟩ = qCenterY L q + quadrantWidth L q / 4 := by
  rw [qCenterY_def, qCenterY_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qRightEdge_leftFine (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qRightEdge L ⟨q.level + 1, 2 * q.ix - 1, dy⟩ = qLeftEdge L q := by
  rw [qRightEdge_def, qLeftEdge_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qBottomEdge_topFine (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qBottomEdge L ⟨q.level + 1, dx, 2 * (q.iy + 1)⟩ = qTopEdge L q := by
  rw [qBottomEdge_def, qTopEdge_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qCenterX_fineLeft (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qCenterX L ⟨q.level + 1, 2 * q.ix, dy⟩ = qCenterX L q - quadrantWidth L q / 4 := by
  rw [qCenterX_def, qCenterX_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qCenterX_fineRight (L : ℝ) (q : Quadrant) (dy : ℤ) :
    qCenterX L ⟨q.level + 1, 2 * q.ix + 1, dy⟩ = qCenterX L q + quadrantWidth L q / 4 := by
  rw [qCenterX_def, qCenterX_def, quadrantWidth_succ_mk]; push_cast; ring
private lemma qTopEdge_bottomFine (L : ℝ) (q : Quadrant) (dx : ℤ) :
    qTopEdge L ⟨q.level + 1, dx, 2 * q.iy - 1⟩ = qBottomEdge L q := by
  rw [qTopEdge_def, qBottomEdge_def, quadrantWidth_succ_mk]; push_cast; ring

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

theorem qSwirlFluxL_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelX Ψ w (qLeftEdge L q) (qCenterY L q) t0 + 4 * fdVelX Ψ w (qLeftEdge L q)
        (qCenterY L q) (t0 + dt / 2) + fdVelX Ψ w (qLeftEdge L q) (qCenterY L q) (t0 + dt)) := by
  rw [qSwirlFluxL, swirlFaceFluxF_const]
theorem qSwirlFluxR_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelX Ψ w (qRightEdge L q) (qCenterY L q) t0 + 4 * fdVelX Ψ w (qRightEdge L q)
        (qCenterY L q) (t0 + dt / 2) + fdVelX Ψ w (qRightEdge L q) (qCenterY L q) (t0 + dt)) := by
  rw [qSwirlFluxR, swirlFaceFluxF_const]
theorem qSwirlFluxB_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelY Ψ w (qCenterX L q) (qBottomEdge L q) t0 + 4 * fdVelY Ψ w (qCenterX L q)
        (qBottomEdge L q) (t0 + dt / 2) +
        fdVelY Ψ w (qCenterX L q) (qBottomEdge L q) (t0 + dt)) := by
  rw [qSwirlFluxB, swirlFaceFluxG_const]
theorem qSwirlFluxT_const (Ψ : ℝ → ℝ → ℝ → ℝ) (C L t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q
    qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q = (C / 6) *
      (fdVelY Ψ w (qCenterX L q) (qTopEdge L q) t0 + 4 * fdVelY Ψ w (qCenterX L q)
        (qTopEdge L q) (t0 + dt / 2) + fdVelY Ψ w (qCenterX L q) (qTopEdge L q) (t0 + dt)) := by
  rw [qSwirlFluxT, swirlFaceFluxG_const]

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

private lemma qSwirlFlux_cf_L (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩)
      (qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩) =
      qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [qSwirlFluxR, qSwirlFluxL]
  rw [quadrantWidth_succ_mk, quadrantWidth_succ_mk, qRightEdge_leftFine,
    qRightEdge_leftFine, qCenterY_fineBot, qCenterY_fineTop]
  exact conservativeFixFlux_swirlFaceFluxF Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

private lemma qSwirlFlux_cf_R (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩)
      (qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩) =
      qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [qSwirlFluxL, qSwirlFluxR]
  rw [quadrantWidth_succ_mk, quadrantWidth_succ_mk, qLeftEdge_rightFine,
    qLeftEdge_rightFine, qCenterY_fineBot, qCenterY_fineTop]
  exact conservativeFixFlux_swirlFaceFluxF Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

private lemma qSwirlFlux_cf_B (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩)
      (qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩) =
      qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [qSwirlFluxT, qSwirlFluxB]
  rw [quadrantWidth_succ_mk, quadrantWidth_succ_mk, qTopEdge_bottomFine,
    qTopEdge_bottomFine, qCenterX_fineLeft, qCenterX_fineRight]
  exact conservativeFixFlux_swirlFaceFluxG Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _

private lemma qSwirlFlux_cf_T (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (q : Quadrant) : conservativeFixFlux
      (qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩)
      (qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt
        ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩) =
      qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [qSwirlFluxB, qSwirlFluxT]
  rw [quadrantWidth_succ_mk, quadrantWidth_succ_mk, qBottomEdge_topFine,
    qBottomEdge_topFine, qCenterX_fineLeft, qCenterX_fineRight]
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

/-- Constructive left-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxL (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qLB : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
  let qLT : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩
  if qLB ∈ cells ∧ qLT ∈ cells then
    conservativeFixFlux (qSwirlFluxR Ψ q0 qHalf q1 L t0 dt qLB)
      (qSwirlFluxR Ψ q0 qHalf q1 L t0 dt qLT)
  else qSwirlFluxL Ψ q0 qHalf q1 L t0 dt q
/-- Constructive right-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxR (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qRB : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
  let qRT : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩
  if qRB ∈ cells ∧ qRT ∈ cells then
    conservativeFixFlux (qSwirlFluxL Ψ q0 qHalf q1 L t0 dt qRB)
      (qSwirlFluxL Ψ q0 qHalf q1 L t0 dt qRT)
  else qSwirlFluxR Ψ q0 qHalf q1 L t0 dt q
/-- Constructive bottom-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxB (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qBL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩
  let qBR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩
  if qBL ∈ cells ∧ qBR ∈ cells then
    conservativeFixFlux (qSwirlFluxT Ψ q0 qHalf q1 L t0 dt qBL)
      (qSwirlFluxT Ψ q0 qHalf q1 L t0 dt qBR)
  else qSwirlFluxB Ψ q0 qHalf q1 L t0 dt q
/-- Constructive top-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxT (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qTL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩
  let qTR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩
  if qTL ∈ cells ∧ qTR ∈ cells then
    conservativeFixFlux (qSwirlFluxB Ψ q0 qHalf q1 L t0 dt qTL)
      (qSwirlFluxB Ψ q0 qHalf q1 L t0 dt qTR)
  else qSwirlFluxT Ψ q0 qHalf q1 L t0 dt q

private lemma child_not_mem {L : ℝ} (hL : 0 < L) {root q : Quadrant} {cells : Finset Quadrant}
    (hpart : IsQuadtreePartition L root cells) (hq : q ∈ cells) (ox oy : Fin 2)
    {lv : ℕ} {ix iy : ℤ} (hlv : lv = q.level + 1) (hix : ix = 2 * q.ix + ox)
    (hiy : iy = 2 * q.iy + oy) : (⟨lv, ix, iy⟩ : Quadrant) ∉ cells := by
  have hc : (⟨lv, ix, iy⟩ : Quadrant) = childQuadrant q ox oy := by
    rw [childQuadrant_def]; exact Quadrant.ext hlv hix hiy
  rw [hc]; intro hmem
  obtain ⟨p, hp⟩ := interior_quadrantRect_nonempty hL (childQuadrant q ox oy)
  have hne : childQuadrant q ox oy ≠ q := fun heq ↦ by
    have hlv' := congrArg Quadrant.level heq; simp only [childQuadrant_def] at hlv'; omega
  have hinter :
      p ∈ interior (quadrantRect L (childQuadrant q ox oy)) ∩ interior (quadrantRect L q) :=
    ⟨hp, interior_mono (quadrantRect_child_subset L q ox oy) hp⟩
  rw [hpart.2 _ hmem q hq hne] at hinter; exact Set.notMem_empty p hinter

private lemma child2_not_mem {L : ℝ} (hL : 0 < L) {root q : Quadrant} {cells : Finset Quadrant}
    (hpart : IsQuadtreePartition L root cells) (hq : q ∈ cells) (ox₁ oy₁ ox₂ oy₂ : Fin 2)
    {lv : ℕ} {ix iy : ℤ} (hlv : lv = (q.level + 1) + 1)
    (hix : ix = 2 * (2 * q.ix + ox₁) + ox₂) (hiy : iy = 2 * (2 * q.iy + oy₁) + oy₂) :
    (⟨lv, ix, iy⟩ : Quadrant) ∉ cells := by
  have hc : (⟨lv, ix, iy⟩ : Quadrant) = childQuadrant (childQuadrant q ox₁ oy₁) ox₂ oy₂ := by
    simp only [childQuadrant_def]; exact Quadrant.ext hlv hix hiy
  rw [hc]; intro hmem
  obtain ⟨p, hp⟩ :=
    interior_quadrantRect_nonempty hL (childQuadrant (childQuadrant q ox₁ oy₁) ox₂ oy₂)
  have hne : childQuadrant (childQuadrant q ox₁ oy₁) ox₂ oy₂ ≠ q := fun heq ↦ by
    have hlv' := congrArg Quadrant.level heq; simp only [childQuadrant_def] at hlv'; omega
  have hinter : p ∈ interior (quadrantRect L (childQuadrant (childQuadrant q ox₁ oy₁) ox₂ oy₂)) ∩
      interior (quadrantRect L q) :=
    ⟨hp, interior_mono ((quadrantRect_child_subset L _ ox₂ oy₂).trans
      (quadrantRect_child_subset L q ox₁ oy₁)) hp⟩
  rw [hpart.2 _ hmem q hq hne] at hinter; exact Set.notMem_empty p hinter

private lemma amrSwirlFluxL_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxL Ψ q0 qHalf q1 L t0 dt cells q = qSwirlFluxL Ψ q0 qHalf q1 L t0 dt q := by
  dsimp only [amrSwirlFluxL]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]
private lemma amrSwirlFluxR_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxR Ψ q0 qHalf q1 L t0 dt cells q = qSwirlFluxR Ψ q0 qHalf q1 L t0 dt q := by
  dsimp only [amrSwirlFluxR]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]
private lemma amrSwirlFluxB_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxB Ψ q0 qHalf q1 L t0 dt cells q = qSwirlFluxB Ψ q0 qHalf q1 L t0 dt q := by
  dsimp only [amrSwirlFluxB]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]
private lemma amrSwirlFluxT_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxT Ψ q0 qHalf q1 L t0 dt cells q = qSwirlFluxT Ψ q0 qHalf q1 L t0 dt q := by
  dsimp only [amrSwirlFluxT]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]

/-- On any quadtree partition `IsQuadtreePartition L root cells` (`0 < L`), the constructive AMR
swirl fluxes satisfy `IsConservativeFixFluxes cells` for arbitrary `Ψ`, `q0`, `qHalf`, `q1`. -/
theorem amrSwirlFlux_isConservativeFixFluxes {L : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ) (t0 dt : ℝ) :
    IsConservativeFixFluxes cells
      (amrSwirlFluxL Ψ q0 qHalf q1 L t0 dt cells) (amrSwirlFluxR Ψ q0 qHalf q1 L t0 dt cells)
      (amrSwirlFluxB Ψ q0 qHalf q1 L t0 dt cells) (amrSwirlFluxT Ψ q0 qHalf q1 L t0 dt cells) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro q hq hR
    have h1 : (⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ : Quadrant) ∉ cells :=
      child_not_mem hL hpart hR 0 0 rfl (by simp) (by simp)
    have h2 : (⟨q.level + 1, 2 * (q.ix + 1) - 1, 2 * q.iy⟩ : Quadrant) ∉ cells :=
      child_not_mem hL hpart hq 1 0 rfl (by simp; ring) (by simp)
    rw [amrSwirlFluxR_eq_native h1, amrSwirlFluxL_eq_native h2]
    dsimp only [qSwirlFluxR, qSwirlFluxL]
    rw [show quadrantWidth L ⟨q.level, q.ix + 1, q.iy⟩ = quadrantWidth L q from rfl,
      show qLeftEdge L ⟨q.level, q.ix + 1, q.iy⟩ = qRightEdge L q by
        simp [qLeftEdge_def, qRightEdge_def, quadrantWidth_def],
      show qCenterY L ⟨q.level, q.ix + 1, q.iy⟩ = qCenterY L q by
        simp [qCenterY_def, quadrantWidth_def]]
  · intro q hq h0 h1
    rw [amrSwirlFluxL_eq_native (child2_not_mem hL hpart hq 1 0 1 0 rfl (by simp; ring) (by simp)),
      amrSwirlFluxL_eq_native (child2_not_mem hL hpart hq 1 1 1 0 rfl (by simp; ring) (by simp))]
    dsimp only [amrSwirlFluxR]; split_ifs with hc <;> [rfl; exact absurd ⟨h0, h1⟩ hc]
  · intro q hq h0 h1
    rw [amrSwirlFluxR_eq_native (child2_not_mem hL hpart hq 0 0 0 0 rfl (by simp) (by simp)),
      amrSwirlFluxR_eq_native (child2_not_mem hL hpart hq 0 1 0 0 rfl (by simp) (by simp))]
    dsimp only [amrSwirlFluxL]; split_ifs with hc <;> [rfl; exact absurd ⟨h0, h1⟩ hc]
  · intro q hq hT
    have h1 : (⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ : Quadrant) ∉ cells :=
      child_not_mem hL hpart hT 0 0 rfl (by simp) (by simp)
    have h2 : (⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1) - 1⟩ : Quadrant) ∉ cells :=
      child_not_mem hL hpart hq 0 1 rfl (by simp) (by simp; ring)
    rw [amrSwirlFluxT_eq_native h1, amrSwirlFluxB_eq_native h2]
    dsimp only [qSwirlFluxT, qSwirlFluxB]
    rw [show quadrantWidth L ⟨q.level, q.ix, q.iy + 1⟩ = quadrantWidth L q from rfl,
      show qBottomEdge L ⟨q.level, q.ix, q.iy + 1⟩ = qTopEdge L q by
        simp [qBottomEdge_def, qTopEdge_def, quadrantWidth_def],
      show qCenterX L ⟨q.level, q.ix, q.iy + 1⟩ = qCenterX L q by
        simp [qCenterX_def, quadrantWidth_def]]
  · intro q hq h0 h1
    rw [amrSwirlFluxB_eq_native (child2_not_mem hL hpart hq 0 1 0 1 rfl (by simp) (by simp; ring)),
      amrSwirlFluxB_eq_native (child2_not_mem hL hpart hq 1 1 0 1 rfl (by simp) (by simp; ring))]
    dsimp only [amrSwirlFluxT]; split_ifs with hc <;> [rfl; exact absurd ⟨h0, h1⟩ hc]
  · intro q hq h0 h1
    rw [amrSwirlFluxT_eq_native (child2_not_mem hL hpart hq 0 0 0 0 rfl (by simp) (by simp)),
      amrSwirlFluxT_eq_native (child2_not_mem hL hpart hq 1 0 0 0 rfl (by simp) (by simp))]
    dsimp only [amrSwirlFluxB]; split_ifs with hc <;> [rfl; exact absurd ⟨h0, h1⟩ hc]

/-- Global discrete mass conservation for the swirl Active Flux method on any well-balanced
quadtree partition without subcycling. -/
theorem amrSwirlFlux_total_mass {L dt : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) (Ψ : ℝ → ℝ → ℝ → ℝ) (Q : Quadrant → ℝ)
    (q0 qHalf q1 : ℝ → ℝ → ℝ) (t0 : ℝ) :
    let fL := amrSwirlFluxL Ψ q0 qHalf q1 L t0 dt cells
    let fR := amrSwirlFluxR Ψ q0 qHalf q1 L t0 dt cells
    let gB := amrSwirlFluxB Ψ q0 qHalf q1 L t0 dt cells
    let gT := amrSwirlFluxT Ψ q0 qHalf q1 L t0 dt cells
    ∑ q ∈ cells, quadrantArea L q *
        subcycleCellUpdate 1 dt (quadrantWidth L q) (quadrantWidth L q) (Q q)
          (fun _ ↦ fL q) (fun _ ↦ fR q) (fun _ ↦ gB q) (fun _ ↦ gT q) =
      (∑ q ∈ cells, quadrantArea L q * Q q) -
        dt * amrOuterBoundaryFlux L root cells fL fR gB gT :=
  amr_conservative_fix_total_mass hL hpart hbal Q
    (amrSwirlFlux_isConservativeFixFluxes hL hpart Ψ q0 qHalf q1 t0 dt)

theorem amrSwirlFluxL_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxL]; split_ifs <;> [exact qSwirlFlux_cf_L Ψ hL C t0 dt q; rfl]
theorem amrSwirlFluxR_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxR]; split_ifs <;> [exact qSwirlFlux_cf_R Ψ hL C t0 dt q; rfl]
theorem amrSwirlFluxB_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxB]; split_ifs <;> [exact qSwirlFlux_cf_B Ψ hL C t0 dt q; rfl]
theorem amrSwirlFluxT_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxT]; split_ifs <;> [exact qSwirlFlux_cf_T Ψ hL C t0 dt q; rfl]

/-- **Quadrant-level AMR swirl constant-state preservation without subcycling**: on any
well-balanced quadtree partition `cells` of `root`, starting from constant data `C` and RK4
backward characteristic point values `swirlPointVal`, the global-timestep Berger–Colella AMR
swirl Active Flux update preserves `C` on every quadrant `q ∈ cells` and conserves total mass. -/
theorem swirlAMR_quadrant_preserves_constant_states {L : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) (Ψ : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ) (C t0 dt : ℝ) :
    let qN : ℝ → ℝ → ℝ := fun _ _ ↦ C
    let q0 : Quadrant → ℝ → ℝ → ℝ := fun q x y ↦
      swirlPointVal qN (fdVelX Ψ (quadrantWidth L q)) (fdVelY Ψ (quadrantWidth L q)) nSteps t0 0 x y
    let qHalf : Quadrant → ℝ → ℝ → ℝ := fun q x y ↦ swirlPointVal qN
      (fdVelX Ψ (quadrantWidth L q)) (fdVelY Ψ (quadrantWidth L q)) nSteps t0 (dt / 2) x y
    let q1 : Quadrant → ℝ → ℝ → ℝ := fun q x y ↦ swirlPointVal qN
      (fdVelX Ψ (quadrantWidth L q)) (fdVelY Ψ (quadrantWidth L q)) nSteps t0 dt x y
    let fL := amrSwirlFluxL Ψ qN qN qN L t0 dt cells
    let fR := amrSwirlFluxR Ψ qN qN qN L t0 dt cells
    let gB := amrSwirlFluxB Ψ qN qN qN L t0 dt cells
    let gT := amrSwirlFluxT Ψ qN qN qN L t0 dt cells
    let QNext : Quadrant → ℝ := fun q ↦ subcycleCellUpdate 1 dt (quadrantWidth L q)
      (quadrantWidth L q) C (fun _ ↦ fL q) (fun _ ↦ fR q) (fun _ ↦ gB q) (fun _ ↦ gT q)
    IsConservativeFixFluxes cells fL fR gB gT ∧
      (∑ q ∈ cells, quadrantArea L q * QNext q =
        (∑ q ∈ cells, quadrantArea L q * C) -
          dt * amrOuterBoundaryFlux L root cells fL fR gB gT) ∧
      (∀ q ∈ cells, QNext q = C ∧ (∀ x y, q0 q x y = C ∧ qHalf q x y = C ∧ q1 q x y = C)) := by
  intro qN q0 qHalf q1 fL fR gB gT QNext
  refine ⟨amrSwirlFlux_isConservativeFixFluxes hL hpart Ψ qN qN qN t0 dt,
    amrSwirlFlux_total_mass hL hpart hbal Ψ (fun _ ↦ C) qN qN qN t0, fun q _ ↦ ⟨?_, fun x y ↦
      ⟨swirlPointVal_const C _ _ nSteps t0 0 x y, swirlPointVal_const C _ _ nSteps t0 (dt / 2) x y,
        swirlPointVal_const C _ _ nSteps t0 dt x y⟩⟩⟩
  dsimp only [QNext, fL, fR, gB, gT, qN]
  rw [amrSwirlFluxL_const_eq Ψ hL.ne', amrSwirlFluxR_const_eq Ψ hL.ne',
    amrSwirlFluxB_const_eq Ψ hL.ne', amrSwirlFluxT_const_eq Ψ hL.ne']
  exact swirl_quadrant_preserves_constant_states Ψ hL.ne' C t0 dt q

end QuadrantSwirlAMR

/-! ### 3. Patchwise `N × N` Composite-Mesh Swirl Active Flux Method -/

section PatchSwirlAMR

/-- Constant 9-DOF Active Flux cell record with every DOF equal to `C`. -/
def constCellDofs (C : ℝ) : CellDofs where
  qMM := C; qPM := C; qMP := C; qPP := C
  qZM := C; qPZ := C; qZP := C; qMZ := C; qBar := C

theorem constCellDofs_def (C : ℝ) : constCellDofs C = ⟨C, C, C, C, C, C, C, C, C⟩ := rfl

/-- The biquadratic polynomial reconstructed from `constCellDofs C` equals `C` everywhere. -/
theorem evalBiquadratic_reconstruct_constCellDofs (C ξ η : ℝ) :
    evalBiquadratic (reconstructBiquadratic (constCellDofs C)) ξ η = C := by
  let c₀ : BiquadraticCoeff := ⟨fun a b ↦ if a = 0 ∧ b = 0 then C else 0⟩
  have hev : ∀ u v, evalBiquadratic c₀ u v = C := fun u v ↦ by rw [evalBiquadratic_eq]; simp [c₀]
  have havg : cellAverageRef c₀ = C := by rw [cellAverageRef_eq]; simp [c₀]
  have hc : reconstructBiquadratic (constCellDofs C) = c₀ := by
    symm; refine eq_reconstructBiquadratic_of_dofsOfBiquadratic_eq ?_
    ext <;> first | exact hev _ _ | exact havg
  rw [hc]; exact hev ξ η

/-- Uniform cell width `quadrantWidth L q / N` on an `N × N` patch occupying quadrant `q`. -/
noncomputable def patchStep (L : ℝ) (N : ℕ) (q : Quadrant) : ℝ := quadrantWidth L q / (N : ℝ)

theorem patchStep_def (L : ℝ) (N : ℕ) (q : Quadrant) :
    patchStep L N q = quadrantWidth L q / (N : ℝ) := rfl
theorem patchStep_pos {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (q : Quadrant) :
    0 < patchStep L N q := div_pos (quadrantWidth_pos hL q) (Nat.cast_pos.mpr hN)
theorem patchStep_ne_zero {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : N ≠ 0) (q : Quadrant) :
    patchStep L N q ≠ 0 :=
  div_ne_zero (quadrantWidth_ne_zero' hL q) (Nat.cast_ne_zero.mpr hN)

private lemma patchStep_succ_mk (L : ℝ) (N : ℕ) (q : Quadrant) (ix' iy' : ℤ) :
    patchStep L N ⟨q.level + 1, ix', iy'⟩ = patchStep L N q / 2 := by
  rw [patchStep_def, patchStep_def, quadrantWidth_succ_mk]; ring

/-- Left $x$-edge of cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellLeftEdge (L : ℝ) (N : ℕ) (q : Quadrant) (ci : Fin N) : ℝ :=
  qLeftEdge L q + (ci.val : ℝ) * patchStep L N q
/-- Right $x$-edge of cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellRightEdge (L : ℝ) (N : ℕ) (q : Quadrant) (ci : Fin N) : ℝ :=
  qLeftEdge L q + ((ci.val : ℝ) + 1) * patchStep L N q
/-- Bottom $y$-edge of cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellBottomEdge (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) : ℝ :=
  qBottomEdge L q + (cj.val : ℝ) * patchStep L N q
/-- Top $y$-edge of cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellTopEdge (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) : ℝ :=
  qBottomEdge L q + ((cj.val : ℝ) + 1) * patchStep L N q
/-- Cell center $x$-coordinate of cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellCenterX (L : ℝ) (N : ℕ) (q : Quadrant) (ci : Fin N) : ℝ :=
  qLeftEdge L q + ((ci.val : ℝ) + 1 / 2) * patchStep L N q
/-- Cell center $y$-coordinate of cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellCenterY (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) : ℝ :=
  qBottomEdge L q + ((cj.val : ℝ) + 1 / 2) * patchStep L N q
/-- Closed physical rectangle occupied by cell `(ci, cj)` inside the `N × N` patch on `q`. -/
noncomputable def patchCellRect (L : ℝ) (N : ℕ) (q : Quadrant) (ci cj : Fin N) : Set (ℝ × ℝ) :=
  Set.Icc (patchCellLeftEdge L N q ci) (patchCellRightEdge L N q ci) ×ˢ
    Set.Icc (patchCellBottomEdge L N q cj) (patchCellTopEdge L N q cj)

theorem patchCellCenterX_sub_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (ci : Fin N) :
    patchCellCenterX L N q ci - patchStep L N q / 2 = patchCellLeftEdge L N q ci := by
  rw [patchCellCenterX, patchCellLeftEdge]; ring
theorem patchCellCenterX_add_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (ci : Fin N) :
    patchCellCenterX L N q ci + patchStep L N q / 2 = patchCellRightEdge L N q ci := by
  rw [patchCellCenterX, patchCellRightEdge]; ring
theorem patchCellCenterY_sub_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) :
    patchCellCenterY L N q cj - patchStep L N q / 2 = patchCellBottomEdge L N q cj := by
  rw [patchCellCenterY, patchCellBottomEdge]; ring
theorem patchCellCenterY_add_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) :
    patchCellCenterY L N q cj + patchStep L N q / 2 = patchCellTopEdge L N q cj := by
  rw [patchCellCenterY, patchCellTopEdge]; ring

private lemma patchCellRightEdge_last (L : ℝ) {N : ℕ} (hN : N ≠ 0) (q : Quadrant) (ci : Fin N)
    (hci : ci.val + 1 = N) : patchCellRightEdge L N q ci = qRightEdge L q := by
  rw [patchCellRightEdge, ← Nat.cast_one, ← Nat.cast_add, hci, patchStep_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), qLeftEdge_def, qRightEdge_def]; ring
private lemma patchCellTopEdge_last (L : ℝ) {N : ℕ} (hN : N ≠ 0) (q : Quadrant) (cj : Fin N)
    (hcj : cj.val + 1 = N) : patchCellTopEdge L N q cj = qTopEdge L q := by
  rw [patchCellTopEdge, ← Nat.cast_one, ← Nat.cast_add, hcj, patchStep_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), qBottomEdge_def, qTopEdge_def]; ring

/-- Exact discrete divergence cancellation for `fdVelX` and `fdVelY` on any `N × N` patch cell. -/
theorem fdVel_discrete_div_free_patchCell (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (q : Quadrant) (ci cj : Fin N) (t : ℝ) :
    let h := patchStep L N q
    (fdVelX Ψ h (patchCellRightEdge L N q ci) (patchCellCenterY L N q cj) t -
        fdVelX Ψ h (patchCellLeftEdge L N q ci) (patchCellCenterY L N q cj) t) / h +
      (fdVelY Ψ h (patchCellCenterX L N q ci) (patchCellTopEdge L N q cj) t -
        fdVelY Ψ h (patchCellCenterX L N q ci) (patchCellBottomEdge L N q cj) t) / h = 0 := by
  intro h; have hh : h ≠ 0 := patchStep_ne_zero hL hN q
  simp only [fdVelX_def, fdVelY_def]
  rw [patchCellCenterY_add_half_step, patchCellCenterY_sub_half_step,
    patchCellCenterX_add_half_step, patchCellCenterX_sub_half_step]; field_simp [hh]; ring

/-- Native left-face swirl flux on patch cell `(q, ci, cj)`. -/
noncomputable def patchSwirlFluxL (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (N : ℕ) (q : Quadrant) (ci cj : Fin N) : ℝ :=
  swirlFaceFluxF (fdVelX Ψ (patchStep L N q)) q0 qHalf q1 t0 dt
    (patchCellLeftEdge L N q ci) (patchCellCenterY L N q cj) (patchStep L N q)
/-- Native right-face swirl flux on patch cell `(q, ci, cj)`. -/
noncomputable def patchSwirlFluxR (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (N : ℕ) (q : Quadrant) (ci cj : Fin N) : ℝ :=
  swirlFaceFluxF (fdVelX Ψ (patchStep L N q)) q0 qHalf q1 t0 dt
    (patchCellRightEdge L N q ci) (patchCellCenterY L N q cj) (patchStep L N q)
/-- Native bottom-face swirl flux on patch cell `(q, ci, cj)`. -/
noncomputable def patchSwirlFluxB (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (N : ℕ) (q : Quadrant) (ci cj : Fin N) : ℝ :=
  swirlFaceFluxG (fdVelY Ψ (patchStep L N q)) q0 qHalf q1 t0 dt
    (patchCellCenterX L N q ci) (patchCellBottomEdge L N q cj) (patchStep L N q)
/-- Native top-face swirl flux on patch cell `(q, ci, cj)`. -/
noncomputable def patchSwirlFluxT (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (N : ℕ) (q : Quadrant) (ci cj : Fin N) : ℝ :=
  swirlFaceFluxG (fdVelY Ψ (patchStep L N q)) q0 qHalf q1 t0 dt
    (patchCellCenterX L N q ci) (patchCellTopEdge L N q cj) (patchStep L N q)

/-- Indexes the fine-patch cell along a 2:1 refined boundary spanning child patches `q0, q1`. -/
def fineEdgeCell (q0 q1 : Quadrant) (N m : ℕ) (hm : m < 2 * N) : Quadrant × Fin N :=
  if hlt : m < N then (q0, ⟨m, hlt⟩) else (q1, ⟨m - N, by omega⟩)

/-- Left-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxL (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qLB : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
  let qLT : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩
  if ci.val = 0 ∧ qLB ∈ cells ∧ qLT ∈ cells then
    let pB := fineEdgeCell qLB qLT N (2 * cj.val) (by omega)
    let pT := fineEdgeCell qLB qLT N (2 * cj.val + 1) (by omega)
    conservativeFixFlux
      (patchSwirlFluxR Ψ q0 qHalf q1 L t0 dt N pB.1 ⟨N - 1, Nat.sub_lt hN one_pos⟩ pB.2)
      (patchSwirlFluxR Ψ q0 qHalf q1 L t0 dt N pT.1 ⟨N - 1, Nat.sub_lt hN one_pos⟩ pT.2)
  else patchSwirlFluxL Ψ q0 qHalf q1 L t0 dt N q ci cj
/-- Right-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxR (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qRB : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
  let qRT : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩
  if ci.val + 1 = N ∧ qRB ∈ cells ∧ qRT ∈ cells then
    let pB := fineEdgeCell qRB qRT N (2 * cj.val) (by omega)
    let pT := fineEdgeCell qRB qRT N (2 * cj.val + 1) (by omega)
    conservativeFixFlux (patchSwirlFluxL Ψ q0 qHalf q1 L t0 dt N pB.1 ⟨0, hN⟩ pB.2)
      (patchSwirlFluxL Ψ q0 qHalf q1 L t0 dt N pT.1 ⟨0, hN⟩ pT.2)
  else patchSwirlFluxR Ψ q0 qHalf q1 L t0 dt N q ci cj
/-- Bottom-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxB (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qBL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩
  let qBR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩
  if cj.val = 0 ∧ qBL ∈ cells ∧ qBR ∈ cells then
    let pL := fineEdgeCell qBL qBR N (2 * ci.val) (by omega)
    let pR := fineEdgeCell qBL qBR N (2 * ci.val + 1) (by omega)
    conservativeFixFlux
      (patchSwirlFluxT Ψ q0 qHalf q1 L t0 dt N pL.1 pL.2 ⟨N - 1, Nat.sub_lt hN one_pos⟩)
      (patchSwirlFluxT Ψ q0 qHalf q1 L t0 dt N pR.1 pR.2 ⟨N - 1, Nat.sub_lt hN one_pos⟩)
  else patchSwirlFluxB Ψ q0 qHalf q1 L t0 dt N q ci cj
/-- Top-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxT (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qTL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩
  let qTR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩
  if cj.val + 1 = N ∧ qTL ∈ cells ∧ qTR ∈ cells then
    let pL := fineEdgeCell qTL qTR N (2 * ci.val) (by omega)
    let pR := fineEdgeCell qTL qTR N (2 * ci.val + 1) (by omega)
    conservativeFixFlux (patchSwirlFluxB Ψ q0 qHalf q1 L t0 dt N pL.1 pL.2 ⟨0, hN⟩)
      (patchSwirlFluxB Ψ q0 qHalf q1 L t0 dt N pR.1 pR.2 ⟨0, hN⟩)
  else patchSwirlFluxT Ψ q0 qHalf q1 L t0 dt N q ci cj

private lemma patch_fine_offset (b w : ℝ) {N : ℕ} (hN : N ≠ 0) (m : ℕ) (hle : N ≤ m) :
    (b + w / 2) + (((m - N : ℕ) : ℝ) + 1 / 2) * (w / (N : ℝ) / 2) =
      b + ((m : ℝ) + 1 / 2) * (w / (N : ℝ) / 2) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Nat.cast_sub hle]; field_simp [hNR]; ring

private lemma fineEdgeCell_centerY_eq (L : ℝ) {N : ℕ} (hN : N ≠ 0) (q : Quadrant)
    (dx : ℤ) (m : ℕ) (hm : m < 2 * N) :
    let p := fineEdgeCell ⟨q.level + 1, dx, 2 * q.iy⟩ ⟨q.level + 1, dx, 2 * q.iy + 1⟩ N m hm
    patchCellCenterY L N p.1 p.2 = qBottomEdge L q + ((m : ℝ) + 1 / 2) * (patchStep L N q / 2) ∧
      patchStep L N p.1 = patchStep L N q / 2 := by
  dsimp only [fineEdgeCell]; split_ifs with hlt
  · refine ⟨?_, patchStep_succ_mk L N q dx (2 * q.iy)⟩
    rw [patchCellCenterY, patchStep_succ_mk, qBottomEdge_def, quadrantWidth_succ_mk,
      qBottomEdge_def, patchStep_def]; push_cast; ring
  · refine ⟨?_, patchStep_succ_mk L N q dx (2 * q.iy + 1)⟩
    rw [patchCellCenterY, patchStep_succ_mk, qBottomEdge_def, quadrantWidth_succ_mk,
      qBottomEdge_def, patchStep_def]; push_cast
    rw [show ((2 : ℝ) * (q.iy : ℝ) + 1) * (quadrantWidth L q / 2) =
      (q.iy : ℝ) * quadrantWidth L q + quadrantWidth L q / 2 by ring]
    exact patch_fine_offset _ _ hN m (by omega)

private lemma fineEdgeCell_centerX_eq (L : ℝ) {N : ℕ} (hN : N ≠ 0) (q : Quadrant)
    (dy : ℤ) (m : ℕ) (hm : m < 2 * N) :
    let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix, dy⟩ ⟨q.level + 1, 2 * q.ix + 1, dy⟩ N m hm
    patchCellCenterX L N p.1 p.2 = qLeftEdge L q + ((m : ℝ) + 1 / 2) * (patchStep L N q / 2) ∧
      patchStep L N p.1 = patchStep L N q / 2 := by
  dsimp only [fineEdgeCell]; split_ifs with hlt
  · refine ⟨?_, patchStep_succ_mk L N q (2 * q.ix) dy⟩
    rw [patchCellCenterX, patchStep_succ_mk, qLeftEdge_def, quadrantWidth_succ_mk,
      qLeftEdge_def, patchStep_def]; push_cast; ring
  · refine ⟨?_, patchStep_succ_mk L N q (2 * q.ix + 1) dy⟩
    rw [patchCellCenterX, patchStep_succ_mk, qLeftEdge_def, quadrantWidth_succ_mk,
      qLeftEdge_def, patchStep_def]; push_cast
    rw [show ((2 : ℝ) * (q.ix : ℝ) + 1) * (quadrantWidth L q / 2) =
      (q.ix : ℝ) * quadrantWidth L q + quadrantWidth L q / 2 by ring]
    exact patch_fine_offset _ _ hN m (by omega)

private lemma fineEdgeCell_face_const (q0 q1 : Quadrant) (f : Quadrant → ℝ) (hf0 : f q0 = f q1)
    (N m : ℕ) (hm : m < 2 * N) : f (fineEdgeCell q0 q1 N m hm).1 = f q0 := by
  dsimp only [fineEdgeCell]; split_ifs <;> [rfl; exact hf0.symm]

private lemma patch_vert_cf_const (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (C t0 dt : ℝ) (q : Quadrant) (cj : Fin N) (ixFine : ℤ) (xFace : ℝ) (fx : Quadrant → ℝ)
    (hfx : ∀ dy : ℤ, fx ⟨q.level + 1, ixFine, dy⟩ = xFace) :
    let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    let pB := fineEdgeCell ⟨q.level + 1, ixFine, 2 * q.iy⟩ ⟨q.level + 1, ixFine, 2 * q.iy + 1⟩
      N (2 * cj.val) (by omega)
    let pT := fineEdgeCell ⟨q.level + 1, ixFine, 2 * q.iy⟩ ⟨q.level + 1, ixFine, 2 * q.iy + 1⟩
      N (2 * cj.val + 1) (by omega)
    conservativeFixFlux
        (swirlFaceFluxF (fdVelX Ψ (patchStep L N pB.1)) qC qC qC t0 dt
          (fx pB.1) (patchCellCenterY L N pB.1 pB.2) (patchStep L N pB.1))
        (swirlFaceFluxF (fdVelX Ψ (patchStep L N pT.1)) qC qC qC t0 dt
          (fx pT.1) (patchCellCenterY L N pT.1 pT.2) (patchStep L N pT.1)) =
      swirlFaceFluxF (fdVelX Ψ (patchStep L N q)) qC qC qC t0 dt
        xFace (patchCellCenterY L N q cj) (patchStep L N q) := by
  have hh : patchStep L N q ≠ 0 := patchStep_ne_zero hL hN.ne' q
  have h1 := fineEdgeCell_centerY_eq L hN.ne' q ixFine (2 * cj.val) (by omega)
  have h2 := fineEdgeCell_centerY_eq L hN.ne' q ixFine (2 * cj.val + 1) (by omega)
  dsimp only at h1 h2 ⊢
  rw [h1.1, h1.2, h2.1, h2.2,
    fineEdgeCell_face_const _ _ fx (by rw [hfx, hfx]) N (2 * cj.val) (by omega),
    fineEdgeCell_face_const _ _ fx (by rw [hfx, hfx]) N (2 * cj.val + 1) (by omega), hfx,
    show qBottomEdge L q + ((↑(2 * cj.val) : ℝ) + 1 / 2) * (patchStep L N q / 2) =
      patchCellCenterY L N q cj - patchStep L N q / 4 by rw [patchCellCenterY]; push_cast; ring,
    show qBottomEdge L q + ((↑(2 * cj.val + 1) : ℝ) + 1 / 2) * (patchStep L N q / 2) =
      patchCellCenterY L N q cj + patchStep L N q / 4 by rw [patchCellCenterY]; push_cast; ring]
  exact conservativeFixFlux_swirlFaceFluxF Ψ hh C t0 dt xFace (patchCellCenterY L N q cj)

private lemma patch_horiz_cf_const (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (C t0 dt : ℝ) (q : Quadrant) (ci : Fin N) (iyFine : ℤ) (yFace : ℝ) (fy : Quadrant → ℝ)
    (hfy : ∀ dx : ℤ, fy ⟨q.level + 1, dx, iyFine⟩ = yFace) :
    let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    let pL := fineEdgeCell ⟨q.level + 1, 2 * q.ix, iyFine⟩ ⟨q.level + 1, 2 * q.ix + 1, iyFine⟩
      N (2 * ci.val) (by omega)
    let pR := fineEdgeCell ⟨q.level + 1, 2 * q.ix, iyFine⟩ ⟨q.level + 1, 2 * q.ix + 1, iyFine⟩
      N (2 * ci.val + 1) (by omega)
    conservativeFixFlux
        (swirlFaceFluxG (fdVelY Ψ (patchStep L N pL.1)) qC qC qC t0 dt
          (patchCellCenterX L N pL.1 pL.2) (fy pL.1) (patchStep L N pL.1))
        (swirlFaceFluxG (fdVelY Ψ (patchStep L N pR.1)) qC qC qC t0 dt
          (patchCellCenterX L N pR.1 pR.2) (fy pR.1) (patchStep L N pR.1)) =
      swirlFaceFluxG (fdVelY Ψ (patchStep L N q)) qC qC qC t0 dt
        (patchCellCenterX L N q ci) yFace (patchStep L N q) := by
  have hh : patchStep L N q ≠ 0 := patchStep_ne_zero hL hN.ne' q
  have h1 := fineEdgeCell_centerX_eq L hN.ne' q iyFine (2 * ci.val) (by omega)
  have h2 := fineEdgeCell_centerX_eq L hN.ne' q iyFine (2 * ci.val + 1) (by omega)
  dsimp only at h1 h2 ⊢
  rw [h1.1, h1.2, h2.1, h2.2,
    fineEdgeCell_face_const _ _ fy (by rw [hfy, hfy]) N (2 * ci.val) (by omega),
    fineEdgeCell_face_const _ _ fy (by rw [hfy, hfy]) N (2 * ci.val + 1) (by omega), hfy,
    show qLeftEdge L q + ((↑(2 * ci.val) : ℝ) + 1 / 2) * (patchStep L N q / 2) =
      patchCellCenterX L N q ci - patchStep L N q / 4 by rw [patchCellCenterX]; push_cast; ring,
    show qLeftEdge L q + ((↑(2 * ci.val + 1) : ℝ) + 1 / 2) * (patchStep L N q / 2) =
      patchCellCenterX L N q ci + patchStep L N q / 4 by rw [patchCellCenterX]; push_cast; ring]
  exact conservativeFixFlux_swirlFaceFluxG Ψ hh C t0 dt (patchCellCenterX L N q ci) yFace

theorem patchAMRSwirlFluxL_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (C t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) (ci cj : Fin N) :
    patchAMRSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L hN t0 dt cells q ci cj =
      patchSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt N q ci cj := by
  dsimp only [patchAMRSwirlFluxL]; split_ifs with hc
  · dsimp only [patchSwirlFluxR, patchSwirlFluxL]
    rw [show patchCellLeftEdge L N q ci = qLeftEdge L q by simp [patchCellLeftEdge, hc.1]]
    exact patch_vert_cf_const Ψ hL hN C t0 dt q cj (2 * q.ix - 1) (qLeftEdge L q)
      (fun q' ↦ patchCellRightEdge L N q' ⟨N - 1, Nat.sub_lt hN one_pos⟩) fun _ ↦ by
        rw [patchCellRightEdge_last L hN.ne' _ _ (by simp; omega), qRightEdge_leftFine]
  · rfl

theorem patchAMRSwirlFluxR_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (C t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) (ci cj : Fin N) :
    patchAMRSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L hN t0 dt cells q ci cj =
      patchSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt N q ci cj := by
  dsimp only [patchAMRSwirlFluxR]; split_ifs with hc
  · dsimp only [patchSwirlFluxL, patchSwirlFluxR]; rw [patchCellRightEdge_last L hN.ne' q ci hc.1]
    exact patch_vert_cf_const Ψ hL hN C t0 dt q cj (2 * (q.ix + 1)) (qRightEdge L q)
      (fun q' ↦ patchCellLeftEdge L N q' ⟨0, hN⟩) fun _ ↦ by
        simp [patchCellLeftEdge, qLeftEdge_rightFine]
  · rfl

theorem patchAMRSwirlFluxB_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (C t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) (ci cj : Fin N) :
    patchAMRSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L hN t0 dt cells q ci cj =
      patchSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt N q ci cj := by
  dsimp only [patchAMRSwirlFluxB]; split_ifs with hc
  · dsimp only [patchSwirlFluxT, patchSwirlFluxB]
    rw [show patchCellBottomEdge L N q cj = qBottomEdge L q by simp [patchCellBottomEdge, hc.1]]
    exact patch_horiz_cf_const Ψ hL hN C t0 dt q ci (2 * q.iy - 1) (qBottomEdge L q)
      (fun q' ↦ patchCellTopEdge L N q' ⟨N - 1, Nat.sub_lt hN one_pos⟩) fun _ ↦ by
        rw [patchCellTopEdge_last L hN.ne' _ _ (by simp; omega), qTopEdge_bottomFine]
  · rfl

theorem patchAMRSwirlFluxT_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (C t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) (ci cj : Fin N) :
    patchAMRSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L hN t0 dt cells q ci cj =
      patchSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt N q ci cj := by
  dsimp only [patchAMRSwirlFluxT]; split_ifs with hc
  · dsimp only [patchSwirlFluxB, patchSwirlFluxT]; rw [patchCellTopEdge_last L hN.ne' q cj hc.1]
    exact patch_horiz_cf_const Ψ hL hN C t0 dt q ci (2 * (q.iy + 1)) (qTopEdge L q)
      (fun q' ↦ patchCellBottomEdge L N q' ⟨0, hN⟩) fun _ ↦ by
        simp [patchCellBottomEdge, qBottomEdge_topFine]
  · rfl

/-- Local biquadratic reconstruction at `p` inside patch cell `(q, ci, cj)`. -/
noncomputable def patchCellReconstruct (L : ℝ) (N : ℕ) (q : Quadrant) (ci cj : Fin N)
    (d : CellDofs) (p : ℝ × ℝ) : ℝ :=
  let h := patchStep L N q
  evalBiquadratic (reconstructBiquadratic d)
    ((p.1 - patchCellCenterX L N q ci) / (h / 2)) ((p.2 - patchCellCenterY L N q cj) / (h / 2))

/-- Composite AMR piecewise biquadratic reconstruction over `cells` with `N × N` patch cell
records `d`, falling back to `qExt` outside the partition domain. -/
noncomputable def amrPatchReconstruct (L : ℝ) (cells : Finset Quadrant) (N : ℕ)
    (d : Quadrant → Fin N → Fin N → CellDofs) (qExt : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if h : ∃ q ∈ cells, ∃ ci cj : Fin N, p ∈ patchCellRect L N q ci cj then
    patchCellReconstruct L N h.choose h.choose_spec.2.choose h.choose_spec.2.choose_spec.choose
      (d h.choose h.choose_spec.2.choose h.choose_spec.2.choose_spec.choose) p
  else qExt p.1 p.2

/-- If every cell DOF record in `cells` equals `constCellDofs C` and `qExt = fun _ _ ↦ C`, then
`amrPatchReconstruct` equals `C` everywhere on `ℝ × ℝ`. -/
theorem amrPatchReconstruct_const (L : ℝ) (cells : Finset Quadrant) (N : ℕ)
    (d : Quadrant → Fin N → Fin N → CellDofs) (qExt : ℝ → ℝ → ℝ) (C : ℝ)
    (hd : ∀ q ∈ cells, ∀ ci cj : Fin N, d q ci cj = constCellDofs C)
    (hqExt : ∀ x y, qExt x y = C) (p : ℝ × ℝ) :
    amrPatchReconstruct L cells N d qExt p = C := by
  classical
  dsimp only [amrPatchReconstruct]; split_ifs with hex
  · rw [patchCellReconstruct, hd hex.choose hex.choose_spec.1 _ _]
    exact evalBiquadratic_reconstruct_constCellDofs C _ _
  · exact hqExt p.1 p.2

private lemma patch_swirl_preserves_const_cell (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (C t0 dt : ℝ) (q : Quadrant) (ci cj : Fin N) :
    let h := patchStep L N q; let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    subcycleCellUpdate 1 dt h h C
        (fun _ ↦ patchSwirlFluxL Ψ qC qC qC L t0 dt N q ci cj)
        (fun _ ↦ patchSwirlFluxR Ψ qC qC qC L t0 dt N q ci cj)
        (fun _ ↦ patchSwirlFluxB Ψ qC qC qC L t0 dt N q ci cj)
        (fun _ ↦ patchSwirlFluxT Ψ qC qC qC L t0 dt N q ci cj) = C := by
  intro h qC
  rw [subcycleCellUpdate_one, patchSwirlFluxL, patchSwirlFluxR, patchSwirlFluxB, patchSwirlFluxT,
    swirlFaceFluxF_const, swirlFaceFluxF_const, swirlFaceFluxG_const, swirlFaceFluxG_const]
  have h0 := fdVel_discrete_div_free_patchCell Ψ hL hN q ci cj t0
  have hh := fdVel_discrete_div_free_patchCell Ψ hL hN q ci cj (t0 + dt / 2)
  have h1 := fdVel_discrete_div_free_patchCell Ψ hL hN q ci cj (t0 + dt)
  dsimp only at h0 hh h1; linear_combination -(C * dt / 6) * (h0 + 4 * hh + h1)

/-- **Composite-mesh AMR swirl constant-state preservation without subcycling**: on any
well-balanced quadtree partition `IsQuadtreePartition L root cells` (`0 < L`, `IsWellBalanced
cells`) with arbitrary `N × N` (`0 < N`) cells per patch, starting from constant cell averages and
boundary point values equal to `C`, the biquadratic reconstruction, RK4 backward characteristic
point values, and single-step global-timestep (`dt`, no subcycling) Berger–Colella update leave
every cell average and updated boundary point value equal to `C`, while preserving total mass. -/
theorem swirlAMR_preserves_constant_states {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {root : Quadrant} {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) (Ψ : ℝ → ℝ → ℝ → ℝ) (nSteps : ℕ) (C t0 dt : ℝ)
    (d : Quadrant → Fin N → Fin N → CellDofs)
    (hd : ∀ q ∈ cells, ∀ ci cj : Fin N, d q ci cj = constCellDofs C) :
    let qN : ℝ → ℝ → ℝ := fun x y ↦ amrPatchReconstruct L cells N d (fun _ _ ↦ C) (x, y)
    let q0 : Quadrant → ℝ → ℝ → ℝ := fun q x y ↦
      swirlPointVal qN (fdVelX Ψ (patchStep L N q)) (fdVelY Ψ (patchStep L N q)) nSteps t0 0 x y
    let qHalf : Quadrant → ℝ → ℝ → ℝ := fun q x y ↦
      swirlPointVal qN (fdVelX Ψ (patchStep L N q)) (fdVelY Ψ (patchStep L N q))
        nSteps t0 (dt / 2) x y
    let q1 : Quadrant → ℝ → ℝ → ℝ := fun q x y ↦
      swirlPointVal qN (fdVelX Ψ (patchStep L N q)) (fdVelY Ψ (patchStep L N q)) nSteps t0 dt x y
    let fL := patchAMRSwirlFluxL Ψ qN qN qN L hN t0 dt cells
    let fR := patchAMRSwirlFluxR Ψ qN qN qN L hN t0 dt cells
    let gB := patchAMRSwirlFluxB Ψ qN qN qN L hN t0 dt cells
    let gT := patchAMRSwirlFluxT Ψ qN qN qN L hN t0 dt cells
    let dNext : Quadrant → Fin N → Fin N → CellDofs := fun q ci cj ↦
      let h := patchStep L N q
      let xL := patchCellLeftEdge L N q ci; let xC := patchCellCenterX L N q ci
      let xR := patchCellRightEdge L N q ci; let yB := patchCellBottomEdge L N q cj
      let yC := patchCellCenterY L N q cj; let yT := patchCellTopEdge L N q cj
      { qMM := q1 q xL yB, qPM := q1 q xR yB, qMP := q1 q xL yT, qPP := q1 q xR yT,
        qZM := q1 q xC yB, qPZ := q1 q xR yC, qZP := q1 q xC yT, qMZ := q1 q xL yC,
        qBar := subcycleCellUpdate 1 dt h h (d q ci cj).qBar (fun _ ↦ fL q ci cj)
          (fun _ ↦ fR q ci cj) (fun _ ↦ gB q ci cj) (fun _ ↦ gT q ci cj) }
    (∀ q ∈ cells, ∀ ci cj : Fin N, dNext q ci cj = constCellDofs C ∧
        (∀ x y, q0 q x y = C ∧ qHalf q x y = C ∧ q1 q x y = C)) ∧
      (∑ q ∈ cells, ∑ _ci : Fin N, ∑ _cj : Fin N,
          patchStep L N q ^ 2 * (dNext q _ci _cj).qBar =
        (∑ q ∈ cells, quadrantArea L q * C) -
          dt * amrOuterBoundaryFlux L root cells
            (amrSwirlFluxL Ψ qN qN qN L t0 dt cells)
            (amrSwirlFluxR Ψ qN qN qN L t0 dt cells)
            (amrSwirlFluxB Ψ qN qN qN L t0 dt cells)
            (amrSwirlFluxT Ψ qN qN qN L t0 dt cells)) := by
  intro qN q0 qHalf q1 fL fR gB gT dNext
  have hqN : qN = fun _ _ ↦ C := by
    ext x y; exact amrPatchReconstruct_const L cells N d _ C hd (fun _ _ ↦ rfl) (x, y)
  have hdNext : ∀ q ∈ cells, ∀ ci cj : Fin N, dNext q ci cj = constCellDofs C := by
    intro q hq ci cj
    have h1c : ∀ x y, q1 q x y = C := fun x y ↦ by
      dsimp only [q1]; rw [hqN]; exact swirlPointVal_const C _ _ nSteps t0 dt x y
    ext <;> first | exact h1c _ _ |
      (dsimp only [dNext, fL, fR, gB, gT]
       rw [congrArg CellDofs.qBar (hd q hq ci cj), hqN, patchAMRSwirlFluxL_const_eq Ψ hL.ne' hN,
         patchAMRSwirlFluxR_const_eq Ψ hL.ne' hN, patchAMRSwirlFluxB_const_eq Ψ hL.ne' hN,
         patchAMRSwirlFluxT_const_eq Ψ hL.ne' hN]
       exact patch_swirl_preserves_const_cell Ψ hL.ne' hN.ne' C t0 dt q ci cj)
  refine ⟨fun q hq ci cj ↦ ⟨hdNext q hq ci cj, fun x y ↦ ?_⟩, ?_⟩
  · dsimp only [q0, qHalf, q1]; rw [hqN]; exact ⟨swirlPointVal_const C _ _ nSteps t0 0 x y,
      swirlPointVal_const C _ _ nSteps t0 (dt / 2) x y, swirlPointVal_const C _ _ nSteps t0 dt x y⟩
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harea : ∀ q ∈ cells, ∑ _ci : Fin N, ∑ _cj : Fin N,
        patchStep L N q ^ 2 * (dNext q _ci _cj).qBar = quadrantArea L q * C := fun q hq ↦ by
      simp_rw [fun ci cj ↦ show patchStep L N q ^ 2 * (dNext q ci cj).qBar =
          patchStep L N q ^ 2 * C by rw [congrArg CellDofs.qBar (hdNext q hq ci cj)]; rfl,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        patchStep_def, quadrantArea_def]; field_simp [hNR]
    rw [Finset.sum_congr rfl harea]
    have hconst_mass := amrSwirlFlux_total_mass (dt := dt) hL hpart hbal Ψ (fun _ ↦ C) qN qN qN t0
    have hquad_c : ∀ q ∈ cells, quadrantArea L q *
        subcycleCellUpdate 1 dt (quadrantWidth L q) (quadrantWidth L q) C
          (fun _ ↦ amrSwirlFluxL Ψ qN qN qN L t0 dt cells q)
          (fun _ ↦ amrSwirlFluxR Ψ qN qN qN L t0 dt cells q)
          (fun _ ↦ amrSwirlFluxB Ψ qN qN qN L t0 dt cells q)
          (fun _ ↦ amrSwirlFluxT Ψ qN qN qN L t0 dt cells q) = quadrantArea L q * C := fun q hq ↦ by
      have hqpres :=
        (swirlAMR_quadrant_preserves_constant_states hL hpart hbal Ψ nSteps C t0 dt).2.2 q hq
      dsimp only at hqpres; rw [← hqN] at hqpres; rw [hqpres.1]
    dsimp only at hconst_mass; rw [Finset.sum_congr rfl hquad_c] at hconst_mass; exact hconst_mass

end PatchSwirlAMR

/-! ### 4. Two-Level Witness and Subcycling Counterexample -/

section SubcyclingCounterexample

private lemma swirlStream_right_101 (t : ℝ) :
    fdVelX swirlStream (1 / 2) (1 / 2) (3 / 4) t = (2 / Real.pi) * Real.cos (Real.pi * t) := by
  rw [fdVelX_def, show (3 / 4 : ℝ) + (1 / 2 : ℝ) / 2 = 1 by ring,
    show (3 / 4 : ℝ) - (1 / 2 : ℝ) / 2 = 1 / 2 by ring]
  simp only [swirlStream_def, mul_one, Real.sin_pi,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring

private lemma swirlStream_top_110 (t : ℝ) :
    fdVelY swirlStream (1 / 2) (3 / 4) (1 / 2) t = -(2 / Real.pi) * Real.cos (Real.pi * t) := by
  rw [fdVelY_def, show (3 / 4 : ℝ) + (1 / 2 : ℝ) / 2 = 1 by ring,
    show (3 / 4 : ℝ) - (1 / 2 : ℝ) / 2 = 1 / 2 by ring]
  simp only [swirlStream_def, mul_one, Real.sin_pi,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring

/-- Concrete non-trivial witness on `twoLevelBalancedMesh` (`L = 1`, `C = 1`, `dt = 1/4`, `t0 = 0`)
with `swirlStream`: the Berger–Colella conservative fix flux across the interface between
`⟨1, 0, 1⟩` and `⟨2, 2, 2⟩, ⟨2, 2, 3⟩` is nonzero, yet without subcycling every `16 × 16` patch
preserves `1` identically. -/
theorem swirlAMR_twoLevel_witness :
    let qC : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    let fR101 := amrSwirlFluxR swirlStream qC qC qC 1 0 (1 / 4) twoLevelBalancedMesh ⟨1, 0, 1⟩
    let d : Quadrant → Fin 16 → Fin 16 → CellDofs := fun _ _ _ ↦ constCellDofs 1
    (⟨1, 0, 1⟩ : Quadrant) ∈ twoLevelBalancedMesh ∧
      (⟨2, 2, 2⟩ : Quadrant) ∈ twoLevelBalancedMesh ∧
      (⟨2, 2, 3⟩ : Quadrant) ∈ twoLevelBalancedMesh ∧
      fR101 = (1 / (3 * Real.pi)) * (1 + 4 * Real.cos (Real.pi / 8) + Real.cos (Real.pi / 4)) ∧
      fR101 ≠ 0 ∧
      (∀ q ∈ twoLevelBalancedMesh, ∀ ci cj : Fin 16,
        subcycleCellUpdate 1 (1 / 4) (patchStep 1 16 q) (patchStep 1 16 q) (d q ci cj).qBar
          (fun _ ↦ patchAMRSwirlFluxL swirlStream qC qC qC 1 (by decide) 0 (1 / 4)
            twoLevelBalancedMesh q ci cj)
          (fun _ ↦ patchAMRSwirlFluxR swirlStream qC qC qC 1 (by decide) 0 (1 / 4)
            twoLevelBalancedMesh q ci cj)
          (fun _ ↦ patchAMRSwirlFluxB swirlStream qC qC qC 1 (by decide) 0 (1 / 4)
            twoLevelBalancedMesh q ci cj)
          (fun _ ↦ patchAMRSwirlFluxT swirlStream qC qC qC 1 (by decide) 0 (1 / 4)
            twoLevelBalancedMesh q ci cj) = 1) := by
  intro qC fR101 d
  have hfR : fR101 = (1 / (3 * Real.pi)) *
      (1 + 4 * Real.cos (Real.pi / 8) + Real.cos (Real.pi / 4)) := by
    dsimp only [fR101]; rw [amrSwirlFluxR_const_eq swirlStream one_ne_zero, qSwirlFluxR_const]
    have hw : quadrantWidth 1 ⟨1, 0, 1⟩ = 1 / 2 := by simp [quadrantWidth_def]
    have hre : qRightEdge 1 ⟨1, 0, 1⟩ = 1 / 2 := by simp [qRightEdge_def, hw]
    have hcy : qCenterY 1 ⟨1, 0, 1⟩ = 3 / 4 := by simp [qCenterY_def, hw]; norm_num
    rw [hw, hre, hcy, swirlStream_right_101, swirlStream_right_101, swirlStream_right_101]
    simp only [mul_zero, Real.cos_zero, show Real.pi * (0 + (1 / 4 : ℝ) / 2) = Real.pi / 8 by ring,
      show Real.pi * (0 + (1 / 4 : ℝ)) = Real.pi / 4 by ring]; ring
  have hc1 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc2 : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨by decide, by decide, by decide, hfR, ?_, ?_⟩
  · rw [hfR]; exact mul_ne_zero
      (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)) (by linarith)
  · have hpres := swirlAMR_preserves_constant_states (L := 1) one_pos (N := 16) (by decide)
      (twoLevelBalancedMesh_partition one_pos) twoLevelBalancedMesh_wellBalanced
      swirlStream 1 1 0 (1 / 4) d (fun _ _ _ _ ↦ rfl)
    intro q hq ci cj
    have hqN : (fun x y ↦ amrPatchReconstruct 1 twoLevelBalancedMesh 16 d (fun _ _ ↦ 1) (x, y)) =
        fun _ _ ↦ (1 : ℝ) := by
      ext x y; exact amrPatchReconstruct_const 1 twoLevelBalancedMesh 16 d _ 1 (fun _ _ _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (x, y)
    have hqBar := congrArg CellDofs.qBar (hpres.1 q hq ci cj).1
    dsimp only at hqBar; rw [hqN] at hqBar; exact hqBar

/-- Exact discrepancy between 2:1 subcycled `conservativeFixFluxSubcycled` and single-step coarse
`swirlFaceFluxF` on constant state `C`. -/
theorem conservativeFixFluxSubcycled_swirlFaceFluxF (Ψ : ℝ → ℝ → ℝ → ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (C t0 dt xFace yMid : ℝ) :
    let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C; let a : ℝ → ℝ := fdVelX Ψ dy xFace yMid
    conservativeFixFluxSubcycled
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC t0 (dt / 2) xFace (yMid - dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC t0 (dt / 2) xFace (yMid + dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC
          (t0 + dt / 2) (dt / 2) xFace (yMid - dy / 4) (dy / 2))
        (swirlFaceFluxF (fdVelX Ψ (dy / 2)) qC qC qC
          (t0 + dt / 2) (dt / 2) xFace (yMid + dy / 4) (dy / 2)) -
      swirlFaceFluxF (fdVelX Ψ dy) qC qC qC t0 dt xFace yMid dy =
      (C / 12) * (-a t0 + 4 * a (t0 + dt / 4) - 6 * a (t0 + dt / 2) +
        4 * a (t0 + 3 * dt / 4) - a (t0 + dt)) := by
  intro qC a
  rw [conservativeFixFluxSubcycled_def, conservativeFixFlux_swirlFaceFluxF Ψ hdy C t0 (dt / 2),
    conservativeFixFlux_swirlFaceFluxF Ψ hdy C (t0 + dt / 2) (dt / 2)]
  dsimp only [qC, a]; rw [swirlFaceFluxF_const, swirlFaceFluxF_const, swirlFaceFluxF_const,
    show t0 + (dt / 2) / 2 = t0 + dt / 4 by ring,
    show t0 + dt / 2 + (dt / 2) / 2 = t0 + 3 * dt / 4 by ring,
    show t0 + dt / 2 + dt / 2 = t0 + dt by ring]; ring

/-- Horizontal-face counterpart of `conservativeFixFluxSubcycled_swirlFaceFluxF`. -/
theorem conservativeFixFluxSubcycled_swirlFaceFluxG (Ψ : ℝ → ℝ → ℝ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (C t0 dt xMid yFace : ℝ) :
    let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C; let b : ℝ → ℝ := fdVelY Ψ dx xMid yFace
    conservativeFixFluxSubcycled
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC t0 (dt / 2) (xMid - dx / 4) yFace (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC t0 (dt / 2) (xMid + dx / 4) yFace (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC
          (t0 + dt / 2) (dt / 2) (xMid - dx / 4) yFace (dx / 2))
        (swirlFaceFluxG (fdVelY Ψ (dx / 2)) qC qC qC
          (t0 + dt / 2) (dt / 2) (xMid + dx / 4) yFace (dx / 2)) -
      swirlFaceFluxG (fdVelY Ψ dx) qC qC qC t0 dt xMid yFace dx =
      (C / 12) * (-b t0 + 4 * b (t0 + dt / 4) - 6 * b (t0 + dt / 2) +
        4 * b (t0 + 3 * dt / 4) - b (t0 + dt)) := by
  intro qC b
  rw [conservativeFixFluxSubcycled_def, conservativeFixFlux_swirlFaceFluxG Ψ hdx C t0 (dt / 2),
    conservativeFixFlux_swirlFaceFluxG Ψ hdx C (t0 + dt / 2) (dt / 2)]
  dsimp only [qC, b]; rw [swirlFaceFluxG_const, swirlFaceFluxG_const, swirlFaceFluxG_const,
    show t0 + (dt / 2) / 2 = t0 + dt / 4 by ring,
    show t0 + dt / 2 + (dt / 2) / 2 = t0 + 3 * dt / 4 by ring,
    show t0 + dt / 2 + dt / 2 = t0 + dt by ring]; ring

/-- **Exact algebraic discrepancy formula under subcycling**: when a coarse quadrant `q` uses
coarse swirl fluxes on three faces and `conservativeFixFluxSubcycled` on its 2:1 refined right
face over two fine substeps `dt / 2`, its updated cell average differs from `C` by `-(dt / w) *
(C / 12)` times the temporal fourth difference of `fdVelX Ψ w (qRightEdge L q) (qCenterY L q)`. -/
theorem swirlSubcycled_constant_state_discrepancy (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0)
    (C t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q; let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    let qRB : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
    let qRT : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩
    let fR_sub := conservativeFixFluxSubcycled
      (qSwirlFluxL Ψ qC qC qC L t0 (dt / 2) qRB) (qSwirlFluxL Ψ qC qC qC L t0 (dt / 2) qRT)
      (qSwirlFluxL Ψ qC qC qC L (t0 + dt / 2) (dt / 2) qRB)
      (qSwirlFluxL Ψ qC qC qC L (t0 + dt / 2) (dt / 2) qRT)
    let aR : ℝ → ℝ := fdVelX Ψ w (qRightEdge L q) (qCenterY L q)
    subcycleCellUpdate 1 dt w w C
        (fun _ ↦ qSwirlFluxL Ψ qC qC qC L t0 dt q) (fun _ ↦ fR_sub)
        (fun _ ↦ qSwirlFluxB Ψ qC qC qC L t0 dt q) (fun _ ↦ qSwirlFluxT Ψ qC qC qC L t0 dt q) -
      C = -(dt / w) * ((C / 12) * (-aR t0 + 4 * aR (t0 + dt / 4) - 6 * aR (t0 + dt / 2) +
        4 * aR (t0 + 3 * dt / 4) - aR (t0 + dt))) := by
  intro w qC qRB qRT fR_sub aR
  have hdisc : fR_sub - qSwirlFluxR Ψ qC qC qC L t0 dt q = (C / 12) * (-aR t0 +
      4 * aR (t0 + dt / 4) - 6 * aR (t0 + dt / 2) + 4 * aR (t0 + 3 * dt / 4) - aR (t0 + dt)) := by
    dsimp only [fR_sub, qSwirlFluxL, qSwirlFluxR, qRB, qRT]
    rw [quadrantWidth_succ_mk, quadrantWidth_succ_mk, qLeftEdge_rightFine, qLeftEdge_rightFine,
      qCenterY_fineBot, qCenterY_fineTop]
    exact conservativeFixFluxSubcycled_swirlFaceFluxF Ψ (quadrantWidth_ne_zero' hL q) C t0 dt _ _
  have hbase := swirl_quadrant_preserves_constant_states Ψ hL C t0 dt q
  dsimp only at hbase; rw [subcycleCellUpdate_one] at hbase ⊢
  linear_combination hbase - (dt / w) * hdisc

/-- When `Ψ` is time-independent, the temporal fourth-difference discrepancy vanishes and
subcycling preserves constant states on `q`. -/
theorem swirlSubcycled_timeIndep_preserves_constant_states (Ψ : ℝ → ℝ → ℝ → ℝ)
    (hstat : ∀ x y t, Ψ x y t = Ψ x y 0) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ) (q : Quadrant) :
    let w := quadrantWidth L q; let qC : ℝ → ℝ → ℝ := fun _ _ ↦ C
    let qRB : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
    let qRT : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩
    let fR_sub := conservativeFixFluxSubcycled
      (qSwirlFluxL Ψ qC qC qC L t0 (dt / 2) qRB) (qSwirlFluxL Ψ qC qC qC L t0 (dt / 2) qRT)
      (qSwirlFluxL Ψ qC qC qC L (t0 + dt / 2) (dt / 2) qRB)
      (qSwirlFluxL Ψ qC qC qC L (t0 + dt / 2) (dt / 2) qRT)
    subcycleCellUpdate 1 dt w w C
        (fun _ ↦ qSwirlFluxL Ψ qC qC qC L t0 dt q) (fun _ ↦ fR_sub)
        (fun _ ↦ qSwirlFluxB Ψ qC qC qC L t0 dt q) (fun _ ↦ qSwirlFluxT Ψ qC qC qC L t0 dt q) =
      C := by
  have hdisc := swirlSubcycled_constant_state_discrepancy Ψ hL C t0 dt q
  have ha : ∀ t, fdVelX Ψ (quadrantWidth L q) (qRightEdge L q) (qCenterY L q) t =
      fdVelX Ψ (quadrantWidth L q) (qRightEdge L q) (qCenterY L q) 0 := fun t ↦ by
    simp only [fdVelX_def, hstat]
  dsimp only at hdisc
  rw [ha t0, ha (t0 + dt / 4), ha (t0 + dt / 2), ha (t0 + 3 * dt / 4), ha (t0 + dt)] at hdisc
  linarith

private lemma fourth_diff_cos_scaled (s : ℝ) :
    -((1 / 4 : ℝ) / (1 / 2 : ℝ)) * ((1 / 12 : ℝ) * (-(s * Real.cos 0) +
        4 * (s * Real.cos (Real.pi / 16)) - 6 * (s * Real.cos (2 * (Real.pi / 16))) +
        4 * (s * Real.cos (3 * (Real.pi / 16))) - s * Real.cos (4 * (Real.pi / 16)))) =
      s * (1 / 6) * Real.cos (Real.pi / 8) * (1 - Real.cos (Real.pi / 16)) ^ 2 := by
  set θ := Real.pi / 16
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, h2, Real.sin_two_mul,
      show 2 * Real.sin θ * Real.cos θ * Real.sin θ = 2 * Real.sin θ ^ 2 * Real.cos θ by ring,
      show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]; ring
  have h4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, h2]; ring
  rw [Real.cos_zero, h3, h4, show Real.pi / 8 = 2 * θ by ring, h2]; ring

/-- **Counterexample showing constant states are not preserved under subcycling**: on
`twoLevelBalancedMesh` (`L = 1`, `C = 1`, `t0 = 0`, `dt = 1 / 4`) with `swirlStream` and
`conservativeFixFluxSubcycled`, the fine cells `⟨2, 2, 2⟩, ⟨2, 2, 3⟩` preserve `1` across both
substeps `dt / 2 = 1 / 8`, whereas the subcycled update on coarse cell `⟨1, 0, 1⟩` produces
`1 + (1 / (3 * Real.pi)) * Real.cos (Real.pi / 8) * (1 - Real.cos (Real.pi / 16)) ^ 2 > 1`
(and `⟨1, 1, 0⟩` drops strictly below `1`). -/
theorem not_swirlSubcycled_preserves_constant_states :
    let qC : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    let q101 : Quadrant := ⟨1, 0, 1⟩; let q110 : Quadrant := ⟨1, 1, 0⟩
    let q222 : Quadrant := ⟨2, 2, 2⟩; let q223 : Quadrant := ⟨2, 2, 3⟩
    let fR_sub := conservativeFixFluxSubcycled
      (qSwirlFluxL swirlStream qC qC qC 1 0 (1 / 8) q222)
      (qSwirlFluxL swirlStream qC qC qC 1 0 (1 / 8) q223)
      (qSwirlFluxL swirlStream qC qC qC 1 (1 / 8) (1 / 8) q222)
      (qSwirlFluxL swirlStream qC qC qC 1 (1 / 8) (1 / 8) q223)
    let Q101' := subcycleCellUpdate 1 (1 / 4) (quadrantWidth 1 q101) (quadrantWidth 1 q101) 1
      (fun _ ↦ qSwirlFluxL swirlStream qC qC qC 1 0 (1 / 4) q101) (fun _ ↦ fR_sub)
      (fun _ ↦ qSwirlFluxB swirlStream qC qC qC 1 0 (1 / 4) q101)
      (fun _ ↦ qSwirlFluxT swirlStream qC qC qC 1 0 (1 / 4) q101)
    let gT_sub := conservativeFixFluxSubcycled
      (qSwirlFluxB swirlStream qC qC qC 1 0 (1 / 8) q222)
      (qSwirlFluxB swirlStream qC qC qC 1 0 (1 / 8) ⟨2, 3, 2⟩)
      (qSwirlFluxB swirlStream qC qC qC 1 (1 / 8) (1 / 8) q222)
      (qSwirlFluxB swirlStream qC qC qC 1 (1 / 8) (1 / 8) ⟨2, 3, 2⟩)
    let Q110' := subcycleCellUpdate 1 (1 / 4) (quadrantWidth 1 q110) (quadrantWidth 1 q110) 1
      (fun _ ↦ qSwirlFluxL swirlStream qC qC qC 1 0 (1 / 4) q110)
      (fun _ ↦ qSwirlFluxR swirlStream qC qC qC 1 0 (1 / 4) q110)
      (fun _ ↦ qSwirlFluxB swirlStream qC qC qC 1 0 (1 / 4) q110) (fun _ ↦ gT_sub)
    let delta := (1 / (3 * Real.pi)) * Real.cos (Real.pi / 8) * (1 - Real.cos (Real.pi / 16)) ^ 2
    q101 ∈ twoLevelBalancedMesh ∧ q110 ∈ twoLevelBalancedMesh ∧
      q222 ∈ twoLevelBalancedMesh ∧ q223 ∈ twoLevelBalancedMesh ∧
      (∀ q ∈ ({q222, q223} : Finset Quadrant),
        subcycleCellUpdate 2 (1 / 8) (quadrantWidth 1 q) (quadrantWidth 1 q) 1
          (fun s ↦ qSwirlFluxL swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q)
          (fun s ↦ qSwirlFluxR swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q)
          (fun s ↦ qSwirlFluxB swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q)
          (fun s ↦ qSwirlFluxT swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q) = 1) ∧
      Q101' = 1 + delta ∧ Q110' = 1 - delta ∧ 0 < delta ∧ 1 < Q101' ∧ Q101' ≠ 1 ∧ Q110' < 1 := by
  intro qC q101 q110 q222 q223 fR_sub Q101' gT_sub Q110' delta
  have hfine : ∀ q ∈ ({q222, q223} : Finset Quadrant),
      subcycleCellUpdate 2 (1 / 8) (quadrantWidth 1 q) (quadrantWidth 1 q) 1
        (fun s ↦ qSwirlFluxL swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q)
        (fun s ↦ qSwirlFluxR swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q)
        (fun s ↦ qSwirlFluxB swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q)
        (fun s ↦ qSwirlFluxT swirlStream qC qC qC 1 (s * (1 / 8)) (1 / 8) q) = 1 := by
    intro q _
    have hs0 := swirl_quadrant_preserves_constant_states swirlStream one_ne_zero 1 0 (1 / 8) q
    have hs1 := swirl_quadrant_preserves_constant_states swirlStream one_ne_zero 1 (1 / 8) (1 / 8) q
    dsimp only at hs0 hs1; rw [subcycleCellUpdate_one] at hs0 hs1
    rw [subcycleCellUpdate_eq_sum, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]; linear_combination hs0 + hs1
  have hQ101_eq : Q101' = 1 + delta := by
    have hdisc := swirlSubcycled_constant_state_discrepancy swirlStream one_ne_zero 1 0 (1 / 4) q101
    have hw : quadrantWidth 1 q101 = 1 / 2 := by simp [q101, quadrantWidth_def]
    have hre : qRightEdge 1 q101 = 1 / 2 := by simp [q101, qRightEdge_def, hw]
    have hcy : qCenterY 1 q101 = 3 / 4 := by simp [q101, qCenterY_def, hw]; norm_num
    dsimp only at hdisc
    rw [hw, hre, hcy, show (1 / 4 : ℝ) / 2 = 1 / 8 by ring, show (0 : ℝ) + 1 / 8 = 1 / 8 by ring,
      swirlStream_right_101, swirlStream_right_101, swirlStream_right_101,
      swirlStream_right_101, swirlStream_right_101] at hdisc
    simp only [mul_zero, zero_add, show Real.pi * ((1 / 4 : ℝ) / 4) = Real.pi / 16 by ring,
      show Real.pi * (1 / 8 : ℝ) = 2 * (Real.pi / 16) by ring,
      show Real.pi * (3 * (1 / 4 : ℝ) / 4) = 3 * (Real.pi / 16) by ring,
      show Real.pi * (1 / 4 : ℝ) = 4 * (Real.pi / 16) by ring] at hdisc
    have hQ : Q101' - 1 = (2 / Real.pi) * (1 / 6) * Real.cos (Real.pi / 8) *
        (1 - Real.cos (Real.pi / 16)) ^ 2 := by
      change (subcycleCellUpdate 1 (1 / 4) (quadrantWidth 1 q101) (quadrantWidth 1 q101) 1 _ _ _ _)
        - 1 = _
      rw [hw]; exact hdisc.trans (fourth_diff_cos_scaled (2 / Real.pi))
    have hd : (2 / Real.pi) * (1 / 6) * Real.cos (Real.pi / 8) *
        (1 - Real.cos (Real.pi / 16)) ^ 2 = delta := by dsimp only [delta]; ring
    linarith
  have hQ110_eq : Q110' = 1 - delta := by
    have hw : quadrantWidth 1 q110 = 1 / 2 := by simp [q110, quadrantWidth_def]
    have hte : qTopEdge 1 q110 = 1 / 2 := by simp [q110, qTopEdge_def, hw]
    have hcx : qCenterX 1 q110 = 3 / 4 := by simp [q110, qCenterX_def, hw]; norm_num
    have hg_disc : gT_sub - qSwirlFluxT swirlStream qC qC qC 1 0 (1 / 4) q110 =
        (1 / 12 : ℝ) * (-fdVelY swirlStream (1 / 2) (3 / 4) (1 / 2) 0 +
          4 * fdVelY swirlStream (1 / 2) (3 / 4) (1 / 2) (0 + (1 / 4) / 4) -
          6 * fdVelY swirlStream (1 / 2) (3 / 4) (1 / 2) (0 + (1 / 4) / 2) +
          4 * fdVelY swirlStream (1 / 2) (3 / 4) (1 / 2) (0 + 3 * (1 / 4) / 4) -
          fdVelY swirlStream (1 / 2) (3 / 4) (1 / 2) (0 + 1 / 4)) := by
      dsimp only [gT_sub, qSwirlFluxB, qSwirlFluxT, qC]
      rw [show q222 = ⟨q110.level + 1, 2 * q110.ix, 2 * (q110.iy + 1)⟩ from rfl,
        show (⟨2, 3, 2⟩ : Quadrant) = ⟨q110.level + 1, 2 * q110.ix + 1, 2 * (q110.iy + 1)⟩
          from rfl, quadrantWidth_succ_mk, quadrantWidth_succ_mk, qBottomEdge_topFine,
        qBottomEdge_topFine, qCenterX_fineLeft, qCenterX_fineRight, hw, hte, hcx]
      have hg_raw := conservativeFixFluxSubcycled_swirlFaceFluxG swirlStream
        (by norm_num : (1 / 2 : ℝ) ≠ 0) 1 0 (1 / 4) (3 / 4) (1 / 2)
      dsimp only at hg_raw; convert hg_raw using 2; norm_num
    have hbase := swirl_quadrant_preserves_constant_states swirlStream one_ne_zero 1 0 (1 / 4) q110
    dsimp only at hbase; rw [subcycleCellUpdate_one] at hbase
    have hQ110_diff : Q110' - 1 = -((1 / 4 : ℝ) / (1 / 2 : ℝ)) *
        (gT_sub - qSwirlFluxT swirlStream qC qC qC 1 0 (1 / 4) q110) := by
      dsimp only [Q110']; rw [subcycleCellUpdate_one, hw]
      rw [hw] at hbase; linear_combination hbase
    rw [hg_disc, swirlStream_top_110, swirlStream_top_110, swirlStream_top_110,
      swirlStream_top_110, swirlStream_top_110] at hQ110_diff
    simp only [mul_zero, zero_add, show Real.pi * ((1 / 4 : ℝ) / 4) = Real.pi / 16 by ring,
      show Real.pi * ((1 / 4 : ℝ) / 2) = 2 * (Real.pi / 16) by ring,
      show Real.pi * (3 * (1 / 4 : ℝ) / 4) = 3 * (Real.pi / 16) by ring,
      show Real.pi * (1 / 4 : ℝ) = 4 * (Real.pi / 16) by ring] at hQ110_diff
    rw [fourth_diff_cos_scaled (-(2 / Real.pi)),
      show -(2 / Real.pi) * (1 / 6) * Real.cos (Real.pi / 8) *
        (1 - Real.cos (Real.pi / 16)) ^ 2 = -delta by dsimp only [delta]; ring] at hQ110_diff
    linarith
  have hcos8 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos16 : Real.cos (Real.pi / 16) < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hdelta_pos : 0 < delta := mul_pos (mul_pos
    (div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)) hcos8)
    (sq_pos_of_pos (sub_pos.mpr hcos16))
  refine ⟨by decide, by decide, by decide, by decide, hfine, hQ101_eq, hQ110_eq, hdelta_pos,
    by linarith, by linarith, by linarith⟩

end SubcyclingCounterexample

end Papers.arxiv_2205_07572
