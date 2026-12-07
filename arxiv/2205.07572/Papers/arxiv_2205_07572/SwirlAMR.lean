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
public import Papers.arxiv_2205_07572.SwirlAMRCoarsening

/-!
# Constant-State Preservation for Swirl Active Flux on AMR Meshes (Section 4.3, Corollary 4.3)

Formalization of Corollary 4.3 (`constantstateAMR-eps-converted-to.pdf`, Section 4.3, lines
807–860 and 923–924) of Calhoun, Chudzik, and Helzel (`arXiv:2205.07572v2`, CC BY 4.0);
2:1 coarsening exactness and quadrant-geometry helpers are in `SwirlAMRCoarsening.lean`:

1. **Composite-mesh Corollary 4.3 (without subcycling)**: `amrSwirlFluxL/R/B/T`,
   `amrSwirlFlux_isConservativeFixFluxes`, `amrSwirlFlux_total_mass`,
   `swirlAMR_quadrant_preserves_constant_states`, `patchAMRSwirlFluxL/R/B/T`,
   `patchAMROuterBoundaryFlux`, `patchAMRSwirlFlux_total_mass`, and `N × N` patchwise Active
   Flux preservation (`swirlAMR_preserves_constant_states`).
2. **Subcycling counterexample & discrepancy**: `swirlAMR_twoLevel_witness`,
   `swirlSubcycled_constant_state_discrepancy`,
   `swirlSubcycled_timeIndep_preserves_constant_states`, and
   `not_swirlSubcycled_preserves_constant_states` on `twoLevelBalancedMesh` with `swirlStream`.

## Source correspondence

- Source: `af_amr.tex`, Section 4.3, lines
  807–860 and 923–924 (`constantstateAMR-eps-converted-to.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume Quadrature

/-! ### 1. Quadrant-Level Constructive AMR Swirl Fluxes and Constant-State Preservation -/

section QuadrantSwirlAMR


/-- Constructive left-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxL (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qLB : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
  let qLT : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩
  if qLB ∈ cells ∧ qLT ∈ cells then
    conservativeFixFlux (qSwirlFluxR Ψ (q0 qLB) (qHalf qLB) (q1 qLB) L t0 dt qLB)
      (qSwirlFluxR Ψ (q0 qLT) (qHalf qLT) (q1 qLT) L t0 dt qLT)
  else qSwirlFluxL Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q
/-- Constructive right-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxR (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qRB : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
  let qRT : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩
  if qRB ∈ cells ∧ qRT ∈ cells then
    conservativeFixFlux (qSwirlFluxL Ψ (q0 qRB) (qHalf qRB) (q1 qRB) L t0 dt qRB)
      (qSwirlFluxL Ψ (q0 qRT) (qHalf qRT) (q1 qRT) L t0 dt qRT)
  else qSwirlFluxR Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q
/-- Constructive bottom-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxB (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qBL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩
  let qBR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩
  if qBL ∈ cells ∧ qBR ∈ cells then
    conservativeFixFlux (qSwirlFluxT Ψ (q0 qBL) (qHalf qBL) (q1 qBL) L t0 dt qBL)
      (qSwirlFluxT Ψ (q0 qBR) (qHalf qBR) (q1 qBR) L t0 dt qBR)
  else qSwirlFluxB Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q
/-- Constructive top-face AMR swirl flux on `cells` using `conservativeFixFlux`. -/
noncomputable def amrSwirlFluxT (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) : ℝ :=
  let qTL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩
  let qTR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩
  if qTL ∈ cells ∧ qTR ∈ cells then
    conservativeFixFlux (qSwirlFluxB Ψ (q0 qTL) (qHalf qTL) (q1 qTL) L t0 dt qTL)
      (qSwirlFluxB Ψ (q0 qTR) (qHalf qTR) (q1 qTR) L t0 dt qTR)
  else qSwirlFluxT Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q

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
    amrSwirlFluxL Ψ q0 qHalf q1 L t0 dt cells q =
      qSwirlFluxL Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q := by
  dsimp only [amrSwirlFluxL]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]
private lemma amrSwirlFluxR_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxR Ψ q0 qHalf q1 L t0 dt cells q =
      qSwirlFluxR Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q := by
  dsimp only [amrSwirlFluxR]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]
private lemma amrSwirlFluxB_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxB Ψ q0 qHalf q1 L t0 dt cells q =
      qSwirlFluxB Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q := by
  dsimp only [amrSwirlFluxB]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]
private lemma amrSwirlFluxT_eq_native {Ψ q0 qHalf q1 L t0 dt cells q}
    (h : (⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ : Quadrant) ∉ cells) :
    amrSwirlFluxT Ψ q0 qHalf q1 L t0 dt cells q =
      qSwirlFluxT Ψ (q0 q) (qHalf q) (q1 q) L t0 dt q := by
  dsimp only [amrSwirlFluxT]; split_ifs with hc <;> [exact absurd hc.1 h; rfl]

/-- On any quadtree partition `IsQuadtreePartition L root cells` (`0 < L`), the constructive AMR
swirl fluxes satisfy `IsConservativeFixFluxes cells` whenever `q0, qHalf, q1` depend on `q` only
through `q.level`. -/
theorem amrSwirlFlux_isConservativeFixFluxes {L : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (hq0 : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → q0 q₁ = q0 q₂)
    (hqHalf : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → qHalf q₁ = qHalf q₂)
    (hq1 : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → q1 q₁ = q1 q₂) (t0 dt : ℝ) :
    IsConservativeFixFluxes cells
      (amrSwirlFluxL Ψ q0 qHalf q1 L t0 dt cells) (amrSwirlFluxR Ψ q0 qHalf q1 L t0 dt cells)
      (amrSwirlFluxB Ψ q0 qHalf q1 L t0 dt cells) (amrSwirlFluxT Ψ q0 qHalf q1 L t0 dt cells) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro q hq hR
    have h1 : (⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ : Quadrant) ∉ cells :=
      child_not_mem hL hpart hR 0 0 rfl (by simp) (by simp)
    have h2 : (⟨q.level + 1, 2 * (q.ix + 1) - 1, 2 * q.iy⟩ : Quadrant) ∉ cells :=
      child_not_mem hL hpart hq 1 0 rfl (by simp; ring) (by simp)
    rw [amrSwirlFluxR_eq_native h1, amrSwirlFluxL_eq_native h2,
      hq0 ⟨q.level, q.ix + 1, q.iy⟩ q rfl, hqHalf ⟨q.level, q.ix + 1, q.iy⟩ q rfl,
      hq1 ⟨q.level, q.ix + 1, q.iy⟩ q rfl]
    rw [qSwirlFluxR_def, qSwirlFluxL_def]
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
    rw [amrSwirlFluxT_eq_native h1, amrSwirlFluxB_eq_native h2,
      hq0 ⟨q.level, q.ix, q.iy + 1⟩ q rfl, hqHalf ⟨q.level, q.ix, q.iy + 1⟩ q rfl,
      hq1 ⟨q.level, q.ix, q.iy + 1⟩ q rfl]
    rw [qSwirlFluxT_def, qSwirlFluxB_def]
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
    (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (hq0 : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → q0 q₁ = q0 q₂)
    (hqHalf : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → qHalf q₁ = qHalf q₂)
    (hq1 : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → q1 q₁ = q1 q₂) (t0 : ℝ) :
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
    (amrSwirlFlux_isConservativeFixFluxes hL hpart Ψ q0 qHalf q1 hq0 hqHalf hq1 t0 dt)

theorem amrSwirlFluxL_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxL Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxL Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxL]; split_ifs <;> [exact qSwirlFlux_cf_L Ψ hL C t0 dt q; rfl]
theorem amrSwirlFluxR_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxR Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxR]; split_ifs <;> [exact qSwirlFlux_cf_R Ψ hL C t0 dt q; rfl]
theorem amrSwirlFluxB_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxB Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L t0 dt cells q =
      qSwirlFluxB Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt q := by
  dsimp only [amrSwirlFluxB]; split_ifs <;> [exact qSwirlFlux_cf_B Ψ hL C t0 dt q; rfl]
theorem amrSwirlFluxT_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (C t0 dt : ℝ)
    (cells : Finset Quadrant) (q : Quadrant) :
    amrSwirlFluxT Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L t0 dt cells q =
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
    let fL := amrSwirlFluxL Ψ q0 qHalf q1 L t0 dt cells
    let fR := amrSwirlFluxR Ψ q0 qHalf q1 L t0 dt cells
    let gB := amrSwirlFluxB Ψ q0 qHalf q1 L t0 dt cells
    let gT := amrSwirlFluxT Ψ q0 qHalf q1 L t0 dt cells
    let QNext : Quadrant → ℝ := fun q ↦ subcycleCellUpdate 1 dt (quadrantWidth L q)
      (quadrantWidth L q) C (fun _ ↦ fL q) (fun _ ↦ fR q) (fun _ ↦ gB q) (fun _ ↦ gT q)
    IsConservativeFixFluxes cells fL fR gB gT ∧
      (∑ q ∈ cells, quadrantArea L q * QNext q =
        (∑ q ∈ cells, quadrantArea L q * C) -
          dt * amrOuterBoundaryFlux L root cells fL fR gB gT) ∧
      (∀ q ∈ cells, QNext q = C ∧ (∀ x y, q0 q x y = C ∧ qHalf q x y = C ∧ q1 q x y = C)) := by
  intro qN q0 qHalf q1 fL fR gB gT QNext
  have hq0_eq : q0 = fun _ _ _ ↦ C := by
    ext q x y; exact swirlPointVal_const C _ _ nSteps t0 0 x y
  have hqHalf_eq : qHalf = fun _ _ _ ↦ C := by
    ext q x y; exact swirlPointVal_const C _ _ nSteps t0 (dt / 2) x y
  have hq1_eq : q1 = fun _ _ _ ↦ C := by
    ext q x y; exact swirlPointVal_const C _ _ nSteps t0 dt x y
  refine ⟨amrSwirlFlux_isConservativeFixFluxes hL hpart Ψ q0 qHalf q1
      (fun _ _ _ ↦ by rw [hq0_eq]) (fun _ _ _ ↦ by rw [hqHalf_eq])
      (fun _ _ _ ↦ by rw [hq1_eq]) t0 dt,
    amrSwirlFlux_total_mass hL hpart hbal Ψ (fun _ ↦ C) q0 qHalf q1
      (fun _ _ _ ↦ by rw [hq0_eq]) (fun _ _ _ ↦ by rw [hqHalf_eq])
      (fun _ _ _ ↦ by rw [hq1_eq]) t0, fun q _ ↦ ⟨?_, fun x y ↦
      ⟨congrFun (congrFun (congrFun hq0_eq q) x) y,
        congrFun (congrFun (congrFun hqHalf_eq q) x) y,
        congrFun (congrFun (congrFun hq1_eq q) x) y⟩⟩⟩
  dsimp only [QNext, fL, fR, gB, gT]
  rw [hq0_eq, hqHalf_eq, hq1_eq, amrSwirlFluxL_const_eq Ψ hL.ne', amrSwirlFluxR_const_eq Ψ hL.ne',
    amrSwirlFluxB_const_eq Ψ hL.ne', amrSwirlFluxT_const_eq Ψ hL.ne']
  exact swirl_quadrant_preserves_constant_states Ψ hL.ne' C t0 dt q

end QuadrantSwirlAMR

/-! ### 3. Patchwise `N × N` Composite-Mesh Swirl Active Flux Method -/

section PatchSwirlAMR

/-- Constant 9-DOF Active Flux cell record with every DOF equal to `C`. -/
def constCellDofs (C : ℝ) : CellDofs where
  qMM := C; qPM := C; qMP := C; qPP := C
  qZM := C; qPZ := C; qZP := C; qMZ := C; qBar := C

theorem constCellDofs_def (C : ℝ) : constCellDofs C = ⟨C, C, C, C, C, C, C, C, C⟩ := by rfl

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
    patchStep L N q = quadrantWidth L q / (N : ℝ) := by rfl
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
  cases q; dsimp only [patchCellCenterX, patchCellLeftEdge]; ring
theorem patchCellCenterX_add_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (ci : Fin N) :
    patchCellCenterX L N q ci + patchStep L N q / 2 = patchCellRightEdge L N q ci := by
  cases q; dsimp only [patchCellCenterX, patchCellRightEdge]; ring
theorem patchCellCenterY_sub_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) :
    patchCellCenterY L N q cj - patchStep L N q / 2 = patchCellBottomEdge L N q cj := by
  cases q; dsimp only [patchCellCenterY, patchCellBottomEdge]; ring
theorem patchCellCenterY_add_half_step (L : ℝ) (N : ℕ) (q : Quadrant) (cj : Fin N) :
    patchCellCenterY L N q cj + patchStep L N q / 2 = patchCellTopEdge L N q cj := by
  cases q; dsimp only [patchCellCenterY, patchCellTopEdge]; ring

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
noncomputable def patchAMRSwirlFluxL (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qLB : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
  let qLT : Quadrant := ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩
  if ci.val = 0 ∧ qLB ∈ cells ∧ qLT ∈ cells then
    let pB := fineEdgeCell qLB qLT N (2 * cj.val) (by omega)
    let pT := fineEdgeCell qLB qLT N (2 * cj.val + 1) (by omega)
    conservativeFixFlux
      (patchSwirlFluxR Ψ (q0 pB.1) (qHalf pB.1) (q1 pB.1) L t0 dt N pB.1
        ⟨N - 1, Nat.sub_lt hN one_pos⟩ pB.2)
      (patchSwirlFluxR Ψ (q0 pT.1) (qHalf pT.1) (q1 pT.1) L t0 dt N pT.1
        ⟨N - 1, Nat.sub_lt hN one_pos⟩ pT.2)
  else patchSwirlFluxL Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci cj
/-- Right-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxR (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qRB : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
  let qRT : Quadrant := ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩
  if ci.val + 1 = N ∧ qRB ∈ cells ∧ qRT ∈ cells then
    let pB := fineEdgeCell qRB qRT N (2 * cj.val) (by omega)
    let pT := fineEdgeCell qRB qRT N (2 * cj.val + 1) (by omega)
    conservativeFixFlux
      (patchSwirlFluxL Ψ (q0 pB.1) (qHalf pB.1) (q1 pB.1) L t0 dt N pB.1 ⟨0, hN⟩ pB.2)
      (patchSwirlFluxL Ψ (q0 pT.1) (qHalf pT.1) (q1 pT.1) L t0 dt N pT.1 ⟨0, hN⟩ pT.2)
  else patchSwirlFluxR Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci cj
/-- Bottom-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxB (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qBL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩
  let qBR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩
  if cj.val = 0 ∧ qBL ∈ cells ∧ qBR ∈ cells then
    let pL := fineEdgeCell qBL qBR N (2 * ci.val) (by omega)
    let pR := fineEdgeCell qBL qBR N (2 * ci.val + 1) (by omega)
    conservativeFixFlux
      (patchSwirlFluxT Ψ (q0 pL.1) (qHalf pL.1) (q1 pL.1) L t0 dt N pL.1 pL.2
        ⟨N - 1, Nat.sub_lt hN one_pos⟩)
      (patchSwirlFluxT Ψ (q0 pR.1) (qHalf pR.1) (q1 pR.1) L t0 dt N pR.1 pR.2
        ⟨N - 1, Nat.sub_lt hN one_pos⟩)
  else patchSwirlFluxB Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci cj
/-- Top-face patchwise AMR swirl flux on `(q, ci, cj)` with Berger–Colella conservative fix. -/
noncomputable def patchAMRSwirlFluxT (Ψ : ℝ → ℝ → ℝ → ℝ) (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (L : ℝ) {N : ℕ} (hN : 0 < N) (t0 dt : ℝ) (cells : Finset Quadrant)
    (q : Quadrant) (ci cj : Fin N) : ℝ :=
  let qTL : Quadrant := ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩
  let qTR : Quadrant := ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩
  if cj.val + 1 = N ∧ qTL ∈ cells ∧ qTR ∈ cells then
    let pL := fineEdgeCell qTL qTR N (2 * ci.val) (by omega)
    let pR := fineEdgeCell qTL qTR N (2 * ci.val + 1) (by omega)
    conservativeFixFlux
      (patchSwirlFluxB Ψ (q0 pL.1) (qHalf pL.1) (q1 pL.1) L t0 dt N pL.1 pL.2 ⟨0, hN⟩)
      (patchSwirlFluxB Ψ (q0 pR.1) (qHalf pR.1) (q1 pR.1) L t0 dt N pR.1 pR.2 ⟨0, hN⟩)
  else patchSwirlFluxT Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci cj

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
    patchAMRSwirlFluxL Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L hN t0 dt cells q ci
        cj =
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
    patchAMRSwirlFluxR Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L hN t0 dt cells q ci
        cj =
      patchSwirlFluxR Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt N q ci cj := by
  dsimp only [patchAMRSwirlFluxR]; split_ifs with hc
  · dsimp only [patchSwirlFluxL, patchSwirlFluxR]; rw [patchCellRightEdge_last L hN.ne' q ci hc.1]
    exact patch_vert_cf_const Ψ hL hN C t0 dt q cj (2 * (q.ix + 1)) (qRightEdge L q)
      (fun q' ↦ patchCellLeftEdge L N q' ⟨0, hN⟩) fun _ ↦ by
        simp [patchCellLeftEdge, qLeftEdge_rightFine]
  · rfl

theorem patchAMRSwirlFluxB_const_eq (Ψ : ℝ → ℝ → ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (C t0 dt : ℝ) (cells : Finset Quadrant) (q : Quadrant) (ci cj : Fin N) :
    patchAMRSwirlFluxB Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L hN t0 dt cells q ci
        cj =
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
    patchAMRSwirlFluxT Ψ (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) (fun _ _ _ ↦ C) L hN t0 dt cells q ci
        cj =
      patchSwirlFluxT Ψ (fun _ _ ↦ C) (fun _ _ ↦ C) (fun _ _ ↦ C) L t0 dt N q ci cj := by
  dsimp only [patchAMRSwirlFluxT]; split_ifs with hc
  · dsimp only [patchSwirlFluxB, patchSwirlFluxT]; rw [patchCellTopEdge_last L hN.ne' q cj hc.1]
    exact patch_horiz_cf_const Ψ hL hN C t0 dt q ci (2 * (q.iy + 1)) (qTopEdge L q)
      (fun q' ↦ patchCellBottomEdge L N q' ⟨0, hN⟩) fun _ ↦ by
        simp [patchCellBottomEdge, qBottomEdge_topFine]
  · rfl

/-- Net outward boundary flux over the perimeter of `root` summed over all outer-boundary
patch cells of an `N × N` composite AMR mesh. -/
noncomputable def patchAMROuterBoundaryFlux (L : ℝ) (root : Quadrant) (cells : Finset Quadrant)
    {N : ℕ} (hN : 0 < N) (fL fR gB gT : Quadrant → Fin N → Fin N → ℝ) : ℝ :=
  (∑ q ∈ cells with isRightBoundary root q, ∑ cj : Fin N,
      patchStep L N q * fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj) -
    (∑ q ∈ cells with isLeftBoundary root q, ∑ cj : Fin N,
      patchStep L N q * fL q ⟨0, hN⟩ cj) +
    ((∑ q ∈ cells with isTopBoundary root q, ∑ ci : Fin N,
        patchStep L N q * gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩) -
      (∑ q ∈ cells with isBottomBoundary root q, ∑ ci : Fin N,
        patchStep L N q * gB q ci ⟨0, hN⟩))

private lemma fin_sum_telescope : ∀ {N : ℕ} (hN : 0 < N) (A B : Fin N → ℝ),
    (∀ k : ℕ, (hk : k + 1 < N) → A ⟨k, by omega⟩ = B ⟨k + 1, hk⟩) →
    ∑ i : Fin N, (A i - B i) = A ⟨N - 1, Nat.sub_lt hN one_pos⟩ - B ⟨0, hN⟩
  | 0, hN, _, _, _ => absurd hN (Nat.lt_irrefl 0)
  | 1, _, A, B, _ => by simp
  | n + 2, _, A, B, h => by
    rw [Fin.sum_univ_castSucc, fin_sum_telescope (Nat.succ_pos n) (fun i ↦ A i.castSucc)
      (fun i ↦ B i.castSucc) (fun k hk ↦ h k (by omega))]
    have heq := h n (by omega); dsimp [Fin.castSucc, Fin.last] at heq ⊢; linarith

private lemma sum_range_even_odd (N : ℕ) (F : ℕ → ℝ) :
    ∑ c ∈ Finset.range N, (F (2 * c) + F (2 * c + 1)) = ∑ m ∈ Finset.range (2 * N), F m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

private lemma sum_fineEdgeCell (q0 q1 : Quadrant) (N : ℕ) (g : Quadrant → Fin N → ℝ) :
    ∑ c : Fin N,
      ((let p := fineEdgeCell q0 q1 N (2 * c.val) (by omega); g p.1 p.2) +
        (let p := fineEdgeCell q0 q1 N (2 * c.val + 1) (by omega); g p.1 p.2)) =
      (∑ k : Fin N, g q0 k) + (∑ k : Fin N, g q1 k) := by
  let F : ℕ → ℝ := fun m ↦
    if h1 : m < N then g q0 ⟨m, h1⟩ else if h2 : m < 2 * N then g q1 ⟨m - N, by omega⟩ else 0
  have hval : ∀ m (hm : m < 2 * N),
      (let p := fineEdgeCell q0 q1 N m hm; g p.1 p.2) = F m := fun m hm ↦ by
    dsimp only [fineEdgeCell, F]; split_ifs <;> rfl
  have hsum : ∑ c : Fin N,
      ((let p := fineEdgeCell q0 q1 N (2 * c.val) (by omega); g p.1 p.2) +
        (let p := fineEdgeCell q0 q1 N (2 * c.val + 1) (by omega); g p.1 p.2)) =
      ∑ c ∈ Finset.range N, (F (2 * c) + F (2 * c + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hval _ (by omega), hval _ (by omega)]
  rw [hsum, sum_range_even_odd, two_mul, Finset.sum_range_add]
  congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · have hk := k.isLt; dsimp only [F]; split_ifs; rfl
  · have hk := k.isLt; dsimp only [F]; split_ifs with h1 h2
    · omega
    · exact congrArg (g q1) (Fin.ext (Nat.add_sub_cancel_left N k.val))
    · omega

/-- Global discrete mass conservation for the patchwise `N × N` swirl Active Flux method on any
well-balanced quadtree partition without subcycling. -/
theorem patchAMRSwirlFlux_total_mass {L dt : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {root : Quadrant} {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) (Ψ : ℝ → ℝ → ℝ → ℝ) (Q : Quadrant → Fin N → Fin N → ℝ)
    (q0 qHalf q1 : Quadrant → ℝ → ℝ → ℝ)
    (hq0 : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → q0 q₁ = q0 q₂)
    (hqHalf : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → qHalf q₁ = qHalf q₂)
    (hq1 : ∀ q₁ q₂ : Quadrant, q₁.level = q₂.level → q1 q₁ = q1 q₂) (t0 : ℝ) :
    let fL := patchAMRSwirlFluxL Ψ q0 qHalf q1 L hN t0 dt cells
    let fR := patchAMRSwirlFluxR Ψ q0 qHalf q1 L hN t0 dt cells
    let gB := patchAMRSwirlFluxB Ψ q0 qHalf q1 L hN t0 dt cells
    let gT := patchAMRSwirlFluxT Ψ q0 qHalf q1 L hN t0 dt cells
    ∑ q ∈ cells, ∑ ci : Fin N, ∑ cj : Fin N,
        patchStep L N q ^ 2 *
          subcycleCellUpdate 1 dt (patchStep L N q) (patchStep L N q) (Q q ci cj)
            (fun _ ↦ fL q ci cj) (fun _ ↦ fR q ci cj)
            (fun _ ↦ gB q ci cj) (fun _ ↦ gT q ci cj) =
      (∑ q ∈ cells, ∑ ci : Fin N, ∑ cj : Fin N, patchStep L N q ^ 2 * Q q ci cj) -
        dt * patchAMROuterBoundaryFlux L root cells hN fL fR gB gT := by
  intro fL fR gB gT
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcell : ∀ q ∈ cells,
      ∑ ci : Fin N, ∑ cj : Fin N,
        patchStep L N q ^ 2 *
          subcycleCellUpdate 1 dt (patchStep L N q) (patchStep L N q) (Q q ci cj)
            (fun _ ↦ fL q ci cj) (fun _ ↦ fR q ci cj)
            (fun _ ↦ gB q ci cj) (fun _ ↦ gT q ci cj) =
      (∑ ci : Fin N, ∑ cj : Fin N, patchStep L N q ^ 2 * Q q ci cj) -
        dt * patchStep L N q *
          ((∑ cj : Fin N, (fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj - fL q ⟨0, hN⟩ cj)) +
            (∑ ci : Fin N, (gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ - gB q ci ⟨0, hN⟩))) := by
    intro q _
    have hh : patchStep L N q ≠ 0 := patchStep_ne_zero hL.ne' hN.ne' q
    have hstep : ∀ ci cj : Fin N,
        patchStep L N q ^ 2 *
          subcycleCellUpdate 1 dt (patchStep L N q) (patchStep L N q) (Q q ci cj)
            (fun _ ↦ fL q ci cj) (fun _ ↦ fR q ci cj)
            (fun _ ↦ gB q ci cj) (fun _ ↦ gT q ci cj) =
        patchStep L N q ^ 2 * Q q ci cj -
          dt * patchStep L N q * ((fR q ci cj - fL q ci cj) + (gT q ci cj - gB q ci cj)) := by
      intro ci cj; rw [subcycleCellUpdate_one]; field_simp [hh]; ring
    have hsplit :
        ∑ ci : Fin N, ∑ cj : Fin N,
          (patchStep L N q ^ 2 * Q q ci cj -
            dt * patchStep L N q * ((fR q ci cj - fL q ci cj) + (gT q ci cj - gB q ci cj))) =
        (∑ ci : Fin N, ∑ cj : Fin N, patchStep L N q ^ 2 * Q q ci cj) -
          dt * patchStep L N q *
            ((∑ ci : Fin N, ∑ cj : Fin N, (fR q ci cj - fL q ci cj)) +
              (∑ ci : Fin N, ∑ cj : Fin N, (gT q ci cj - gB q ci cj))) := by
      have h1 : ∀ ci : Fin N, ∑ cj : Fin N,
          (patchStep L N q ^ 2 * Q q ci cj -
            dt * patchStep L N q * ((fR q ci cj - fL q ci cj) + (gT q ci cj - gB q ci cj))) =
          (∑ cj : Fin N, patchStep L N q ^ 2 * Q q ci cj) - dt * patchStep L N q *
            ((∑ cj : Fin N, (fR q ci cj - fL q ci cj)) +
              (∑ cj : Fin N, (gT q ci cj - gB q ci cj))) := fun ci ↦ by
        rw [Finset.sum_sub_distrib]; congr 1; rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hx : ∀ cj : Fin N, ∑ ci : Fin N, (fR q ci cj - fL q ci cj) =
        fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj - fL q ⟨0, hN⟩ cj := fun cj ↦
      fin_sum_telescope hN _ _ fun k hk ↦ by
        have hk1 : (⟨k, by omega⟩ : Fin N).val + 1 ≠ N := by dsimp; omega
        have hk2 : (⟨k + 1, hk⟩ : Fin N).val ≠ 0 := by dsimp; omega
        have hR_val : fR q ⟨k, by omega⟩ cj =
            patchSwirlFluxR Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ⟨k, by omega⟩ cj := by
          dsimp only [fR, patchAMRSwirlFluxR]
          rw [ite_eq_right (mt And.left hk1)]
        have hL_val : fL q ⟨k + 1, hk⟩ cj =
            patchSwirlFluxL Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ⟨k + 1, hk⟩ cj := by
          dsimp only [fL, patchAMRSwirlFluxL]
          rw [ite_eq_right (mt And.left hk2)]
        rw [hR_val, hL_val]
        dsimp only [patchSwirlFluxR, patchSwirlFluxL]
        rw [show patchCellRightEdge L N q ⟨k, by omega⟩ =
              patchCellLeftEdge L N q ⟨k + 1, hk⟩ by
            rw [patchCellRightEdge, patchCellLeftEdge]; push_cast; ring]
    have hy : ∀ ci : Fin N, ∑ cj : Fin N, (gT q ci cj - gB q ci cj) =
        gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ - gB q ci ⟨0, hN⟩ := fun ci ↦
      fin_sum_telescope hN _ _ fun k hk ↦ by
        have hk1 : (⟨k, by omega⟩ : Fin N).val + 1 ≠ N := by dsimp; omega
        have hk2 : (⟨k + 1, hk⟩ : Fin N).val ≠ 0 := by dsimp; omega
        have hT_val : gT q ci ⟨k, by omega⟩ =
            patchSwirlFluxT Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci ⟨k, by omega⟩ := by
          dsimp only [gT, patchAMRSwirlFluxT]
          rw [ite_eq_right (mt And.left hk1)]
        have hB_val : gB q ci ⟨k + 1, hk⟩ =
            patchSwirlFluxB Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci ⟨k + 1, hk⟩ := by
          dsimp only [gB, patchAMRSwirlFluxB]
          rw [ite_eq_right (mt And.left hk2)]
        rw [hT_val, hB_val]
        dsimp only [patchSwirlFluxT, patchSwirlFluxB]
        rw [show patchCellTopEdge L N q ⟨k, by omega⟩ =
              patchCellBottomEdge L N q ⟨k + 1, hk⟩ by
            rw [patchCellTopEdge, patchCellBottomEdge]; push_cast; ring]
    have hx_sum : ∑ ci : Fin N, ∑ cj : Fin N, (fR q ci cj - fL q ci cj) =
        ∑ cj : Fin N, (fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj - fL q ⟨0, hN⟩ cj) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun cj _ ↦ hx cj
    have hy_sum : ∑ ci : Fin N, ∑ cj : Fin N, (gT q ci cj - gB q ci cj) =
        ∑ ci : Fin N, (gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ - gB q ci ⟨0, hN⟩) :=
      Finset.sum_congr rfl fun ci _ ↦ hy ci
    simp_rw [hstep, hsplit, hx_sum, hy_sum]
  let avgFL : Quadrant → ℝ := fun q ↦ (1 / (N : ℝ)) * ∑ cj : Fin N, fL q ⟨0, hN⟩ cj
  let avgFR : Quadrant → ℝ := fun q ↦
    (1 / (N : ℝ)) * ∑ cj : Fin N, fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj
  let avgGB : Quadrant → ℝ := fun q ↦ (1 / (N : ℝ)) * ∑ ci : Fin N, gB q ci ⟨0, hN⟩
  let avgGT : Quadrant → ℝ := fun q ↦
    (1 / (N : ℝ)) * ∑ ci : Fin N, gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩
  have hcf : IsConservativeFixFluxes cells avgFL avgFR avgGB avgGT := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro q hq hR
      dsimp only [avgFR, avgFL]; congr 1; refine Finset.sum_congr rfl fun cj _ ↦ ?_
      have h1 : (⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ : Quadrant) ∉ cells :=
        child_not_mem hL hpart hR 0 0 rfl (by simp) (by simp)
      have h2 : (⟨q.level + 1, 2 * (q.ix + 1) - 1, 2 * q.iy⟩ : Quadrant) ∉ cells :=
        child_not_mem hL hpart hq 1 0 rfl (by simp; ring) (by simp)
      have hfR : fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj =
          patchSwirlFluxR Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q
            ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj := by
        dsimp only [fR, patchAMRSwirlFluxR]; split_ifs with hA <;> [exact absurd hA.2.1 h1; rfl]
      have hfL : fL ⟨q.level, q.ix + 1, q.iy⟩ ⟨0, hN⟩ cj =
          patchSwirlFluxL Ψ (q0 ⟨q.level, q.ix + 1, q.iy⟩)
            (qHalf ⟨q.level, q.ix + 1, q.iy⟩) (q1 ⟨q.level, q.ix + 1, q.iy⟩) L t0 dt N
            ⟨q.level, q.ix + 1, q.iy⟩ ⟨0, hN⟩ cj := by
        dsimp only [fL, patchAMRSwirlFluxL]; split_ifs with hB
        · exact absurd hB.2.1 (by simpa [sub_eq_add_neg] using h2)
        · rfl
      rw [hfR, hfL]
      dsimp only [patchSwirlFluxR, patchSwirlFluxL]
      rw [hq0 ⟨q.level, q.ix + 1, q.iy⟩ q rfl, hqHalf ⟨q.level, q.ix + 1, q.iy⟩ q rfl,
        hq1 ⟨q.level, q.ix + 1, q.iy⟩ q rfl,
        patchCellRightEdge_last L hN.ne' q _ (by simp; omega),
        show patchStep L N ⟨q.level, q.ix + 1, q.iy⟩ = patchStep L N q from rfl,
        show patchCellLeftEdge L N ⟨q.level, q.ix + 1, q.iy⟩ ⟨0, hN⟩ = qRightEdge L q by
          rw [patchCellLeftEdge, Nat.cast_zero, zero_mul, add_zero, qLeftEdge_def,
            qRightEdge_def, show quadrantWidth L ⟨q.level, q.ix + 1, q.iy⟩ =
              quadrantWidth L q from rfl]; push_cast; ring,
        show patchCellCenterY L N ⟨q.level, q.ix + 1, q.iy⟩ cj = patchCellCenterY L N q cj by
          rw [patchCellCenterY, patchCellCenterY, qBottomEdge_def, qBottomEdge_def]; rfl]
    · intro q hq h0 h1
      dsimp only [avgFR, avgFL]
      have h0L : ∀ cj : Fin N, fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ ⟨0, hN⟩ cj =
          patchSwirlFluxL Ψ (q0 ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩)
            (qHalf ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩)
            (q1 ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩) L t0 dt N
            ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ ⟨0, hN⟩ cj := fun cj ↦ by
        have hc : (⟨(q.level + 1) + 1, 2 * (2 * (q.ix + 1)) - 1, 2 * (2 * q.iy)⟩ : Quadrant) ∉
            cells := child2_not_mem hL hpart hq 1 0 1 0 rfl (by simp; ring) (by simp)
        dsimp only [fL, patchAMRSwirlFluxL]; split_ifs with ha
        · exact absurd ha.2.1 hc
        · rfl
      have h1L : ∀ cj : Fin N, fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ ⟨0, hN⟩ cj =
          patchSwirlFluxL Ψ (q0 ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩)
            (qHalf ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩)
            (q1 ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩) L t0 dt N
            ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ ⟨0, hN⟩ cj := fun cj ↦ by
        have hc : (⟨(q.level + 1) + 1, 2 * (2 * (q.ix + 1)) - 1,
            2 * (2 * q.iy + 1)⟩ : Quadrant) ∉ cells :=
          child2_not_mem hL hpart hq 1 1 1 0 rfl (by simp; ring) (by simp)
        dsimp only [fL, patchAMRSwirlFluxL]; split_ifs with ha
        · exact absurd ha.2.1 hc
        · rfl
      simp_rw [h0L, h1L]
      have hR_eq : ∀ cj : Fin N, fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj =
          (1 / 2 : ℝ) *
            ((let p := fineEdgeCell ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
                ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ N (2 * cj.val) (by omega);
              patchSwirlFluxL Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1 ⟨0, hN⟩ p.2) +
            (let p := fineEdgeCell ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩
                ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ N (2 * cj.val + 1) (by omega);
              patchSwirlFluxL Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1 ⟨0, hN⟩ p.2)) :=
        fun cj ↦ by
          dsimp only [fR, patchAMRSwirlFluxR]
          split_ifs with hc
          · rw [conservativeFixFlux_def]
          · exact absurd ⟨by omega, h0, h1⟩ hc
      simp_rw [hR_eq]
      rw [← Finset.mul_sum,
        sum_fineEdgeCell (g := fun r k ↦ patchSwirlFluxL Ψ (q0 r) (qHalf r) (q1 r) L t0 dt N r
          ⟨0, hN⟩ k),
        conservativeFixFlux_def]; ring
    · intro q hq h0 h1
      dsimp only [avgFL, avgFR]
      have h0R : ∀ cj : Fin N, fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
            ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj =
          patchSwirlFluxR Ψ (q0 ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩)
            (qHalf ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩)
            (q1 ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩) L t0 dt N
            ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩ ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj :=
        fun cj ↦ by
          have hc : (⟨(q.level + 1) + 1, 2 * ((2 * q.ix - 1) + 1), 2 * (2 * q.iy)⟩ : Quadrant) ∉
              cells := child2_not_mem hL hpart hq 0 0 0 0 rfl (by simp) (by simp)
          dsimp only [fR, patchAMRSwirlFluxR]; split_ifs with ha
          · exact absurd ha.2.1 hc
          · rfl
      have h1R : ∀ cj : Fin N, fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩
            ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj =
          patchSwirlFluxR Ψ (q0 ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩)
            (qHalf ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩)
            (q1 ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩) L t0 dt N
            ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj :=
        fun cj ↦ by
          have hc : (⟨(q.level + 1) + 1, 2 * ((2 * q.ix - 1) + 1),
              2 * (2 * q.iy + 1)⟩ : Quadrant) ∉ cells :=
            child2_not_mem hL hpart hq 0 1 0 0 rfl (by simp) (by simp)
          dsimp only [fR, patchAMRSwirlFluxR]; split_ifs with ha
          · exact absurd ha.2.1 hc
          · rfl
      simp_rw [h0R, h1R]
      have hL_eq : ∀ cj : Fin N, fL q ⟨0, hN⟩ cj =
          (1 / 2 : ℝ) *
            ((let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
                ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ N (2 * cj.val) (by omega);
              patchSwirlFluxR Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1
                ⟨N - 1, Nat.sub_lt hN one_pos⟩ p.2) +
            (let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩
                ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ N (2 * cj.val + 1) (by omega);
              patchSwirlFluxR Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1
                ⟨N - 1, Nat.sub_lt hN one_pos⟩ p.2)) :=
        fun cj ↦ by
          dsimp only [fL, patchAMRSwirlFluxL]
          split_ifs with hc
          · rw [conservativeFixFlux_def]
          · exact absurd ⟨rfl, h0, h1⟩ hc
      simp_rw [hL_eq]
      rw [← Finset.mul_sum,
        sum_fineEdgeCell (g := fun r k ↦ patchSwirlFluxR Ψ (q0 r) (qHalf r) (q1 r) L t0 dt N r
          ⟨N - 1, Nat.sub_lt hN one_pos⟩ k),
        conservativeFixFlux_def]; ring
    · intro q hq hT
      dsimp only [avgGT, avgGB]; congr 1; refine Finset.sum_congr rfl fun ci _ ↦ ?_
      have h1 : (⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ : Quadrant) ∉ cells :=
        child_not_mem hL hpart hT 0 0 rfl (by simp) (by simp)
      have h2 : (⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1) - 1⟩ : Quadrant) ∉ cells :=
        child_not_mem hL hpart hq 0 1 rfl (by simp) (by simp; ring)
      have hgT : gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ =
          patchSwirlFluxT Ψ (q0 q) (qHalf q) (q1 q) L t0 dt N q ci
            ⟨N - 1, Nat.sub_lt hN one_pos⟩ := by
        dsimp only [gT, patchAMRSwirlFluxT]; split_ifs with hA <;> [exact absurd hA.2.1 h1; rfl]
      have hgB : gB ⟨q.level, q.ix, q.iy + 1⟩ ci ⟨0, hN⟩ =
          patchSwirlFluxB Ψ (q0 ⟨q.level, q.ix, q.iy + 1⟩)
            (qHalf ⟨q.level, q.ix, q.iy + 1⟩) (q1 ⟨q.level, q.ix, q.iy + 1⟩) L t0 dt N
            ⟨q.level, q.ix, q.iy + 1⟩ ci ⟨0, hN⟩ := by
        dsimp only [gB, patchAMRSwirlFluxB]; split_ifs with hB
        · exact absurd hB.2.1 (by simpa [sub_eq_add_neg] using h2)
        · rfl
      rw [hgT, hgB]
      dsimp only [patchSwirlFluxT, patchSwirlFluxB]
      rw [hq0 ⟨q.level, q.ix, q.iy + 1⟩ q rfl, hqHalf ⟨q.level, q.ix, q.iy + 1⟩ q rfl,
        hq1 ⟨q.level, q.ix, q.iy + 1⟩ q rfl, patchCellTopEdge_last L hN.ne' q _ (by simp; omega),
        show patchStep L N ⟨q.level, q.ix, q.iy + 1⟩ = patchStep L N q from rfl,
        show patchCellBottomEdge L N ⟨q.level, q.ix, q.iy + 1⟩ ⟨0, hN⟩ = qTopEdge L q by
          rw [patchCellBottomEdge, Nat.cast_zero, zero_mul, add_zero, qBottomEdge_def,
            qTopEdge_def, show quadrantWidth L ⟨q.level, q.ix, q.iy + 1⟩ =
              quadrantWidth L q from rfl]; push_cast; ring,
        show patchCellCenterX L N ⟨q.level, q.ix, q.iy + 1⟩ ci = patchCellCenterX L N q ci by
          rw [patchCellCenterX, patchCellCenterX, qLeftEdge_def, qLeftEdge_def]; rfl]
    · intro q hq h0 h1
      dsimp only [avgGT, avgGB]
      have h0B : ∀ ci : Fin N, gB ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ ci ⟨0, hN⟩ =
          patchSwirlFluxB Ψ (q0 ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩)
            (qHalf ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩)
            (q1 ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩) L t0 dt N
            ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ ci ⟨0, hN⟩ := fun ci ↦ by
        have hc : (⟨(q.level + 1) + 1, 2 * (2 * q.ix), 2 * (2 * (q.iy + 1)) - 1⟩ : Quadrant) ∉
            cells := child2_not_mem hL hpart hq 0 1 0 1 rfl (by simp) (by simp; ring)
        dsimp only [gB, patchAMRSwirlFluxB]; split_ifs with ha
        · exact absurd ha.2.1 hc
        · rfl
      have h1B : ∀ ci : Fin N, gB ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ ci ⟨0, hN⟩ =
          patchSwirlFluxB Ψ (q0 ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩)
            (qHalf ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩)
            (q1 ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩) L t0 dt N
            ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ ci ⟨0, hN⟩ := fun ci ↦ by
        have hc : (⟨(q.level + 1) + 1, 2 * (2 * q.ix + 1),
            2 * (2 * (q.iy + 1)) - 1⟩ : Quadrant) ∉ cells :=
          child2_not_mem hL hpart hq 1 1 0 1 rfl (by simp) (by simp; ring)
        dsimp only [gB, patchAMRSwirlFluxB]; split_ifs with ha
        · exact absurd ha.2.1 hc
        · rfl
      simp_rw [h0B, h1B]
      have hT_eq : ∀ ci : Fin N, gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ =
          (1 / 2 : ℝ) *
            ((let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩
                ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ N (2 * ci.val) (by omega);
              patchSwirlFluxB Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1 p.2 ⟨0, hN⟩) +
            (let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩
                ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ N (2 * ci.val + 1) (by omega);
              patchSwirlFluxB Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1 p.2 ⟨0, hN⟩)) :=
        fun ci ↦ by
          dsimp only [gT, patchAMRSwirlFluxT]
          split_ifs with hc
          · rw [conservativeFixFlux_def]
          · exact absurd ⟨by omega, h0, h1⟩ hc
      simp_rw [hT_eq]
      rw [← Finset.mul_sum,
        sum_fineEdgeCell (g := fun r k ↦ patchSwirlFluxB Ψ (q0 r) (qHalf r) (q1 r) L t0 dt N r k
          ⟨0, hN⟩),
        conservativeFixFlux_def]; ring
    · intro q hq h0 h1
      dsimp only [avgGB, avgGT]
      have h0T : ∀ ci : Fin N, gT ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ ci
            ⟨N - 1, Nat.sub_lt hN one_pos⟩ =
          patchSwirlFluxT Ψ (q0 ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩)
            (qHalf ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩)
            (q1 ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩) L t0 dt N
            ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
        fun ci ↦ by
          have hc : (⟨(q.level + 1) + 1, 2 * (2 * q.ix), 2 * ((2 * q.iy - 1) + 1)⟩ : Quadrant) ∉
              cells := child2_not_mem hL hpart hq 0 0 0 0 rfl (by simp) (by simp)
          dsimp only [gT, patchAMRSwirlFluxT]; split_ifs with ha
          · exact absurd ha.2.1 hc
          · rfl
      have h1T : ∀ ci : Fin N, gT ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ ci
            ⟨N - 1, Nat.sub_lt hN one_pos⟩ =
          patchSwirlFluxT Ψ (q0 ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩)
            (qHalf ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩)
            (q1 ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩) L t0 dt N
            ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
        fun ci ↦ by
          have hc : (⟨(q.level + 1) + 1, 2 * (2 * q.ix + 1),
              2 * ((2 * q.iy - 1) + 1)⟩ : Quadrant) ∉ cells :=
            child2_not_mem hL hpart hq 1 0 0 0 rfl (by simp) (by simp)
          dsimp only [gT, patchAMRSwirlFluxT]; split_ifs with ha
          · exact absurd ha.2.1 hc
          · rfl
      simp_rw [h0T, h1T]
      have hB_eq : ∀ ci : Fin N, gB q ci ⟨0, hN⟩ =
          (1 / 2 : ℝ) *
            ((let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩
                ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ N (2 * ci.val) (by omega);
              patchSwirlFluxT Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1 p.2
                ⟨N - 1, Nat.sub_lt hN one_pos⟩) +
            (let p := fineEdgeCell ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩
                ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ N (2 * ci.val + 1) (by omega);
              patchSwirlFluxT Ψ (q0 p.1) (qHalf p.1) (q1 p.1) L t0 dt N p.1 p.2
                ⟨N - 1, Nat.sub_lt hN one_pos⟩)) :=
        fun ci ↦ by
          dsimp only [gB, patchAMRSwirlFluxB]
          split_ifs with hc
          · rw [conservativeFixFlux_def]
          · exact absurd ⟨rfl, h0, h1⟩ hc
      simp_rw [hB_eq]
      rw [← Finset.mul_sum,
        sum_fineEdgeCell (g := fun r k ↦ patchSwirlFluxT Ψ (q0 r) (qHalf r) (q1 r) L t0 dt N r k
          ⟨N - 1, Nat.sub_lt hN one_pos⟩),
        conservativeFixFlux_def]; ring
  have hmacro := amr_conservative_fix_total_mass (dt := dt) hL hpart hbal (fun _ ↦ 0) hcf
  have hbd : amrOuterBoundaryFlux L root cells avgFL avgFR avgGB avgGT =
      patchAMROuterBoundaryFlux L root cells hN fL fR gB gT := by
    have hmul : ∀ (q : Quadrant) (s : Fin N → ℝ),
        quadrantWidth L q * ((1 / (N : ℝ)) * ∑ k : Fin N, s k) =
          ∑ k : Fin N, patchStep L N q * s k :=
      fun q s ↦ by rw [← Finset.mul_sum, patchStep_def]; field_simp [hNR]
    change ((∑ q ∈ cells with isRightBoundary root q, quadrantWidth L q * avgFR q) -
        (∑ q ∈ cells with isLeftBoundary root q, quadrantWidth L q * avgFL q)) +
      ((∑ q ∈ cells with isTopBoundary root q, quadrantWidth L q * avgGT q) -
        (∑ q ∈ cells with isBottomBoundary root q, quadrantWidth L q * avgGB q)) = _
    dsimp only [avgFL, avgFR, avgGB, avgGT]
    simp_rw [hmul]; rfl
  have hq_eq : ∀ q ∈ cells,
      dt * patchStep L N q *
          ((∑ cj : Fin N, (fR q ⟨N - 1, Nat.sub_lt hN one_pos⟩ cj - fL q ⟨0, hN⟩ cj)) +
            (∑ ci : Fin N, (gT q ci ⟨N - 1, Nat.sub_lt hN one_pos⟩ - gB q ci ⟨0, hN⟩))) =
      -(quadrantArea L q *
        subcycleCellUpdate 1 dt (quadrantWidth L q) (quadrantWidth L q) 0
          (fun _ ↦ avgFL q) (fun _ ↦ avgFR q) (fun _ ↦ avgGB q) (fun _ ↦ avgGT q)) := by
    intro q _
    have hw : quadrantWidth L q ≠ 0 := quadrantWidth_ne_zero' hL.ne' q
    rw [subcycleCellUpdate_one, quadrantArea_def]
    simp only [avgFL, avgFR, avgGB, avgGT, Finset.sum_sub_distrib, patchStep_def]
    field_simp [hw, hNR]; ring
  rw [Finset.sum_congr rfl hcell, Finset.sum_sub_distrib, Finset.sum_congr rfl hq_eq,
    Finset.sum_neg_distrib, hmacro]
  simp only [mul_zero, Finset.sum_const_zero, zero_sub, neg_neg, hbd]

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
  · rw [patchCellReconstruct,
      show d hex.choose hex.choose_spec.2.choose hex.choose_spec.2.choose_spec.choose =
        constCellDofs C from hd hex.choose hex.choose_spec.1 _ _]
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
    let fL := patchAMRSwirlFluxL Ψ q0 qHalf q1 L hN t0 dt cells
    let fR := patchAMRSwirlFluxR Ψ q0 qHalf q1 L hN t0 dt cells
    let gB := patchAMRSwirlFluxB Ψ q0 qHalf q1 L hN t0 dt cells
    let gT := patchAMRSwirlFluxT Ψ q0 qHalf q1 L hN t0 dt cells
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
          dt * patchAMROuterBoundaryFlux L root cells hN fL fR gB gT) := by
  intro qN q0 qHalf q1 fL fR gB gT dNext
  have hqN : qN = fun _ _ ↦ C := by
    ext x y; exact amrPatchReconstruct_const L cells N d _ C hd (fun _ _ ↦ rfl) (x, y)
  have hq0_eq : q0 = fun _ _ _ ↦ C := by
    ext q x y; dsimp only [q0]; rw [hqN]; exact swirlPointVal_const C _ _ nSteps t0 0 x y
  have hqHalf_eq : qHalf = fun _ _ _ ↦ C := by
    ext q x y; dsimp only [qHalf]; rw [hqN]; exact swirlPointVal_const C _ _ nSteps t0 (dt / 2) x y
  have hq1_eq : q1 = fun _ _ _ ↦ C := by
    ext q x y; dsimp only [q1]; rw [hqN]; exact swirlPointVal_const C _ _ nSteps t0 dt x y
  have hdNext : ∀ q ∈ cells, ∀ ci cj : Fin N, dNext q ci cj = constCellDofs C := by
    intro q hq ci cj
    ext <;> first | exact congrFun (congrFun (congrFun hq1_eq q) _) _ |
      (dsimp only [dNext, fL, fR, gB, gT]
       rw [congrArg CellDofs.qBar (hd q hq ci cj), hq0_eq, hqHalf_eq, hq1_eq,
         patchAMRSwirlFluxL_const_eq Ψ hL.ne' hN, patchAMRSwirlFluxR_const_eq Ψ hL.ne' hN,
         patchAMRSwirlFluxB_const_eq Ψ hL.ne' hN, patchAMRSwirlFluxT_const_eq Ψ hL.ne' hN]
       exact patch_swirl_preserves_const_cell Ψ hL.ne' hN.ne' C t0 dt q ci cj)
  refine ⟨fun q hq ci cj ↦ ⟨hdNext q hq ci cj, fun x y ↦
    ⟨congrFun (congrFun (congrFun hq0_eq q) x) y,
      congrFun (congrFun (congrFun hqHalf_eq q) x) y,
      congrFun (congrFun (congrFun hq1_eq q) x) y⟩⟩, ?_⟩
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmass := patchAMRSwirlFlux_total_mass (dt := dt) hL hN hpart hbal Ψ
    (fun q ci cj ↦ (d q ci cj).qBar) q0 qHalf q1
    (fun _ _ _ ↦ by rw [hq0_eq]) (fun _ _ _ ↦ by rw [hqHalf_eq])
    (fun _ _ _ ↦ by rw [hq1_eq]) t0
  dsimp only at hmass
  have hlhs : ∑ q ∈ cells, ∑ ci : Fin N, ∑ cj : Fin N,
      patchStep L N q ^ 2 * (dNext q ci cj).qBar =
      ∑ q ∈ cells, ∑ ci : Fin N, ∑ cj : Fin N,
        patchStep L N q ^ 2 * subcycleCellUpdate 1 dt (patchStep L N q) (patchStep L N q)
          (d q ci cj).qBar (fun _ ↦ fL q ci cj) (fun _ ↦ fR q ci cj)
          (fun _ ↦ gB q ci cj) (fun _ ↦ gT q ci cj) := by rfl
  have hrhs : (∑ q ∈ cells, ∑ ci : Fin N, ∑ cj : Fin N,
      patchStep L N q ^ 2 * (d q ci cj).qBar) = ∑ q ∈ cells, quadrantArea L q * C :=
    Finset.sum_congr rfl fun q hq ↦ by
      simp_rw [fun ci cj ↦ show patchStep L N q ^ 2 * (d q ci cj).qBar =
          patchStep L N q ^ 2 * C by rw [congrArg CellDofs.qBar (hd q hq ci cj)]; rfl,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        patchStep_def, quadrantArea_def]; field_simp [hNR]
  rw [hlhs, hmass, hrhs]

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
    let qC : Quadrant → ℝ → ℝ → ℝ := fun _ _ _ ↦ (1 : ℝ)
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
  refine ⟨by simp [twoLevelBalancedMesh_def], by simp [twoLevelBalancedMesh_def],
    by simp [twoLevelBalancedMesh_def], hfR, ?_, ?_⟩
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
    dsimp only [constCellDofs] at hqBar
    simp_rw [hqN, swirlPointVal_const] at hqBar
    exact hqBar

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
    dsimp only [fR_sub, qRB, qRT]
    rw [qSwirlFluxL_def, qSwirlFluxL_def, qSwirlFluxL_def, qSwirlFluxL_def, qSwirlFluxR_def]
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
      dsimp only [gT_sub, qC]
      rw [qSwirlFluxB_def, qSwirlFluxB_def, qSwirlFluxB_def, qSwirlFluxB_def, qSwirlFluxT_def]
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
  refine ⟨by simp [twoLevelBalancedMesh_def, q101], by simp [twoLevelBalancedMesh_def, q110],
    by simp [twoLevelBalancedMesh_def, q222], by simp [twoLevelBalancedMesh_def, q223], hfine,
    hQ101_eq, hQ110_eq, hdelta_pos, by linarith, by linarith, by linarith⟩

end SubcyclingCounterexample

end Papers.arxiv_2205_07572
