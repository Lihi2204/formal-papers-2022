module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13306.SwitchedSaddleLoop

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Convex Quadrilateral Trapping and Adjacent Non-Circular Escape

Convex quadrilateral trapping regions and periodic switched linear loops in the left-right and
up-down saddle configurations, together with non-trapping and finite-time escape analysis on the
adjacent non-circular region, proved under standard Lean axioms.

## Main declarations

* **Quadrilateral trapping**: `lrTrapQuad`, `lrTrapQuadOpen`, `lrTrapQuad_geometry`,
  `exists_isPeriodicSwitchedLinearLoop_lrTrapQuadOpen`, `udTrapQuad`, `udTrapQuadOpen`,
  `udTrapQuad_geometry`, `exists_isPeriodicSwitchedLinearLoop_udTrapQuadOpen`.
* **Adjacent non-circular regions**: `blueAdjacentRegion`, `bottomAdjacentRegion`,
  `rightAdjacentRegion`, `leftAdjacentRegion`, `IsPiecewiseLinearSaddleSol`,
  `not_exists_isPeriodicSwitchedLinearLoop_{blue,bottom,right,left}AdjacentRegion`,
  `exists_notMem_{blue,bottom,right,left}AdjacentRegion_of_isPiecewiseLinearSaddleSol`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v2`):
  Section 5 (`main.tex:627-645`, Fig. 5 `\label{trapping2d}`) and Section 6 (`main.tex:716-737`,
  Fig. 6 `\label{left-right}`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology

/-! ### 5. Left-Right and Up-Down Convex Quadrilateral Trapping -/

private lemma continuous_saddleS (E : ℝ × ℝ) (m : ℝ) : Continuous (saddleS E m) := by
  rw [saddleS_def]; fun_prop
private lemma continuous_saddleU (E : ℝ × ℝ) (m : ℝ) : Continuous (saddleU E m) := by
  rw [saddleU_def]; fun_prop

private lemma convex_aff_le {L : ℝ × ℝ → ℝ}
    (haff : ∀ x y a b, a + b = 1 → L (a • x + b • y) = a * L x + b * L y) :
    Convex ℝ {z | L z ≤ 0} ∧ Convex ℝ {z | 0 ≤ L z} :=
  ⟨fun x hx y hy a b ha hb hab ↦ by
      simpa [haff x y a b hab] using
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy),
   fun x hx y hy a b ha hb hab ↦ by
      simpa [haff x y a b hab] using add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)⟩

private lemma saddleS_aff (E : ℝ × ℝ) (m : ℝ) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    saddleS E m (a • x + b • y) = a * saddleS E m x + b * saddleS E m y := by
  simp only [saddleS_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (E.2 - m * E.1) * hab

private lemma saddleU_aff (E : ℝ × ℝ) (m : ℝ) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    saddleU E m (a • x + b • y) = a * saddleU E m x + b * saddleU E m y := by
  simp only [saddleU_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (E.2 + m * E.1) * hab

private lemma interior_halfspaces {L : ℝ × ℝ → ℝ} (hc : Continuous L)
    (hsh : ∀ z (ε : ℝ), L (z.1, z.2 + ε) = L z + ε) :
    interior {z | L z ≤ 0} = {z | L z < 0} ∧ interior {z | 0 ≤ L z} = {z | 0 < L z} := by
  refine ⟨Subset.antisymm (fun z hz ↦ ?_)
      (interior_maximal (fun _ (h : L _ < 0) ↦ h.le) (isOpen_lt hc continuous_const)),
    Subset.antisymm (fun z hz ↦ ?_)
      (interior_maximal (fun _ (h : 0 < L _) ↦ h.le) (isOpen_lt continuous_const hc))⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hle : L (z.1, z.2 + r / 2) ≤ 0 := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hr, by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith⟩)
    rw [hsh] at hle; change L z < 0; linarith
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hge : 0 ≤ L (z.1, z.2 + -(r / 2)) := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hr, by
        rw [Real.dist_eq, add_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith⟩)
    rw [hsh] at hge; change 0 < L z; linarith

private noncomputable def saddleBalancePt (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : ℝ × ℝ :=
  ((m₁ * E₁.1 + m₂ * E₂.1) / (m₁ + m₂), (m₂ * E₁.2 + m₁ * E₂.2) / (m₁ + m₂))

private lemma saddleBalancePt_coords {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm : m₁ + m₂ ≠ 0) :
    let z := saddleBalancePt E₁ m₁ E₂ m₂
    saddleS E₁ m₁ z = (m₁ / (m₁ + m₂)) * ((E₂.2 - E₁.2) - m₂ * (E₂.1 - E₁.1)) ∧
    saddleU E₁ m₁ z = (m₁ / (m₁ + m₂)) * ((E₂.2 - E₁.2) + m₂ * (E₂.1 - E₁.1)) ∧
    saddleS E₂ m₂ z = (m₂ / (m₁ + m₂)) * (m₁ * (E₂.1 - E₁.1) - (E₂.2 - E₁.2)) ∧
    saddleU E₂ m₂ z = -(m₂ / (m₁ + m₂)) * (m₁ * (E₂.1 - E₁.1) + (E₂.2 - E₁.2)) := by
  dsimp [saddleBalancePt]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [saddleS_apply, saddleU_apply] <;> field_simp [hm] <;> ring

private lemma saddleBalancePt_antiAligned {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    let m₁ := eigSlope α₁ β₁; let m₂ := eigSlope α₂ β₂
    (1 / Real.sqrt (α₁ * β₁)) • linearSaddleVec E₁ α₁ β₁ (saddleBalancePt E₁ m₁ E₂ m₂) +
      (1 / Real.sqrt (α₂ * β₂)) • linearSaddleVec E₂ α₂ β₂ (saddleBalancePt E₁ m₁ E₂ m₂) = 0 := by
  intro m₁ m₂
  have hm₁ : 0 < m₁ := eigSlope_pos hα₁ hβ₁; have hm₂ : 0 < m₂ := eigSlope_pos hα₂ hβ₂
  have hsum : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hr₁ := (Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)).ne'
  have hr₂ := (Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)).ne'
  obtain ⟨hi₁a, hi₁b⟩ := eigSlope_identities hα₁ hβ₁
  obtain ⟨hi₂a, hi₂b⟩ := eigSlope_identities hα₂ hβ₂
  have hvα₁ : 1 / Real.sqrt (α₁ * β₁) * α₁ = 1 / m₁ := by
    rw [← hi₁a]; dsimp [m₁]; field_simp [hm₁.ne', hα₁.ne']
  have hvα₂ : 1 / Real.sqrt (α₂ * β₂) * α₂ = 1 / m₂ := by
    rw [← hi₂a]; dsimp [m₂]; field_simp [hm₂.ne', hα₂.ne']
  have hvβ₁ : 1 / Real.sqrt (α₁ * β₁) * β₁ = m₁ := by
    calc 1 / Real.sqrt (α₁ * β₁) * β₁
        = 1 / Real.sqrt (α₁ * β₁) * (Real.sqrt (α₁ * β₁) * m₁) := by rw [hi₁b]
      _ = m₁ := by field_simp [hr₁]
  have hvβ₂ : 1 / Real.sqrt (α₂ * β₂) * β₂ = m₂ := by
    calc 1 / Real.sqrt (α₂ * β₂) * β₂
        = 1 / Real.sqrt (α₂ * β₂) * (Real.sqrt (α₂ * β₂) * m₂) := by rw [hi₂b]
      _ = m₂ := by field_simp [hr₂]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, linearSaddleVec_fst, Prod.fst_zero,
      ← mul_assoc, hvα₁, hvα₂, saddleBalancePt]
    field_simp [hm₁.ne', hm₂.ne', hsum]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, linearSaddleVec_snd, Prod.snd_zero,
      ← mul_assoc, hvβ₁, hvβ₂, saddleBalancePt]
    field_simp [hsum]; ring

/-- Closed convex quadrilateral trapping region in the left-right configuration. -/
noncomputable def lrTrapQuad (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  if E₁.1 ≤ E₂.1 then
    {z | saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0}
  else
    {z | saddleS E₂ m₂ z ≤ 0 ∧ 0 ≤ saddleU E₂ m₂ z ∧ 0 ≤ saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z ≤ 0}

theorem lrTrapQuad_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    lrTrapQuad E₁ m₁ E₂ m₂ = if E₁.1 ≤ E₂.1 then
      {z | saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0}
    else
      {z | saddleS E₂ m₂ z ≤ 0 ∧ 0 ≤ saddleU E₂ m₂ z ∧
        0 ≤ saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z ≤ 0} := by rfl
@[simp, grind =] theorem mem_lrTrapQuad_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ lrTrapQuad E₁ m₁ E₂ m₂ ↔ if E₁.1 ≤ E₂.1 then
      saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleU E₁ m₁ z ∧ 0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0
    else
      saddleS E₂ m₂ z ≤ 0 ∧ 0 ≤ saddleU E₂ m₂ z ∧ 0 ≤ saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z ≤ 0 := by
  rw [lrTrapQuad_def]; split_ifs <;> rfl

/-- Open interior quadrilateral in the left-right configuration. -/
noncomputable def lrTrapQuadOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  if E₁.1 ≤ E₂.1 then
    {z | saddleS E₁ m₁ z < 0 ∧ 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0}
  else
    {z | saddleS E₂ m₂ z < 0 ∧ 0 < saddleU E₂ m₂ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z < 0}

theorem lrTrapQuadOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    lrTrapQuadOpen E₁ m₁ E₂ m₂ = if E₁.1 ≤ E₂.1 then
      {z | saddleS E₁ m₁ z < 0 ∧ 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0}
    else
      {z | saddleS E₂ m₂ z < 0 ∧ 0 < saddleU E₂ m₂ z ∧
        0 < saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z < 0} := by rfl
@[simp, grind =] theorem mem_lrTrapQuadOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ lrTrapQuadOpen E₁ m₁ E₂ m₂ ↔ if E₁.1 ≤ E₂.1 then
      saddleS E₁ m₁ z < 0 ∧ 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z < 0
    else
      saddleS E₂ m₂ z < 0 ∧ 0 < saddleU E₂ m₂ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z < 0 := by
  rw [lrTrapQuadOpen_def]; split_ifs <;> rfl

theorem lrTrapQuad_symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.1 ≠ E₂.1) :
    lrTrapQuad E₁ m₁ E₂ m₂ = lrTrapQuad E₂ m₂ E₁ m₁ := by
  rw [lrTrapQuad_def, lrTrapQuad_def]; split_ifs <;> first | rfl | exfalso; exact h (by linarith)

theorem lrTrapQuadOpen_symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.1 ≠ E₂.1) :
    lrTrapQuadOpen E₁ m₁ E₂ m₂ = lrTrapQuadOpen E₂ m₂ E₁ m₁ := by
  rw [lrTrapQuadOpen_def, lrTrapQuadOpen_def]
  split_ifs <;> first | rfl | exfalso; exact h (by linarith)

theorem isOpen_lrTrapQuadOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (lrTrapQuadOpen E₁ m₁ E₂ m₂) := by
  rw [lrTrapQuadOpen_def]; split_ifs <;>
    exact (isOpen_lt (continuous_saddleS _ _) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_saddleU _ _)).inter
        ((isOpen_lt continuous_const (continuous_saddleS _ _)).inter
          (isOpen_lt (continuous_saddleU _ _) continuous_const)))

theorem convex_lrTrapQuad (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (lrTrapQuad E₁ m₁ E₂ m₂) := by
  rw [lrTrapQuad_def]; split_ifs <;> simp only [ofPred_and] <;>
    exact (convex_aff_le (saddleS_aff _ _)).1.inter ((convex_aff_le (saddleU_aff _ _)).2.inter
      ((convex_aff_le (saddleS_aff _ _)).2.inter (convex_aff_le (saddleU_aff _ _)).1))

private lemma isCompact_lr_core {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    IsCompact {z | saddleS E₁ m₁ z ≤ 0 ∧ 0 ≤ saddleU E₁ m₁ z ∧
      0 ≤ saddleS E₂ m₂ z ∧ saddleU E₂ m₂ z ≤ 0} := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := E₁.1) (b := E₂.1)).prod
      (isCompact_Icc (a := E₁.2 - m₁ * |E₂.1 - E₁.1|) (b := E₁.2 + m₁ * |E₂.1 - E₁.1|)))
    ((isClosed_le (continuous_saddleS _ _) continuous_const).inter
      ((isClosed_le continuous_const (continuous_saddleU _ _)).inter
        ((isClosed_le continuous_const (continuous_saddleS _ _)).inter
          (isClosed_le (continuous_saddleU _ _) continuous_const))))
    fun z ⟨hs₁, hu₁, hs₂, hu₂⟩ ↦ ?_
  simp only [saddleS_apply, saddleU_apply] at hs₁ hu₁ hs₂ hu₂
  have hx1 : E₁.1 ≤ z.1 := by nlinarith
  have hx2 : z.1 ≤ E₂.1 := by nlinarith
  have habs : z.1 - E₁.1 ≤ |E₂.1 - E₁.1| :=
    (show z.1 - E₁.1 ≤ E₂.1 - E₁.1 by linarith).trans (le_abs_self _)
  exact ⟨⟨hx1, hx2⟩, ⟨by nlinarith, by nlinarith⟩⟩

theorem isCompact_lrTrapQuad {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : IsCompact (lrTrapQuad E₁ m₁ E₂ m₂) := by
  rw [lrTrapQuad_def]; split_ifs
  · exact isCompact_lr_core hm₁ hm₂
  · exact isCompact_lr_core hm₂ hm₁

theorem interior_lrTrapQuad (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    interior (lrTrapQuad E₁ m₁ E₂ m₂) = lrTrapQuadOpen E₁ m₁ E₂ m₂ := by
  have hS := fun E m ↦ interior_halfspaces (continuous_saddleS E m) fun z ε ↦ by simp; ring
  have hU := fun E m ↦ interior_halfspaces (continuous_saddleU E m) fun z ε ↦ by simp; ring
  rw [lrTrapQuad_def, lrTrapQuadOpen_def]
  split_ifs <;>
    simp only [ofPred_and, interior_inter, (hS _ _).1, (hU _ _).2, (hS _ _).2, (hU _ _).1]

private lemma balancePt_mem_lrTrapQuadOpen {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlr : IsLeftRightConfig E₁ m₁ E₂ m₂) (hle : E₁.1 < E₂.1) :
    saddleBalancePt E₁ m₁ E₂ m₂ ∈ lrTrapQuadOpen E₁ m₁ E₂ m₂ := by
  obtain ⟨hs₁, hu₁, hs₂, hu₂⟩ :=
    saddleBalancePt_coords (E₁ := E₁) (E₂ := E₂) (add_pos hm₁ hm₂).ne'
  rw [isLeftRightConfig_iff, abs_sub_comm E₁.1 E₂.1, abs_of_pos (sub_pos.mpr hle)] at hlr
  obtain ⟨h1a, h1b⟩ := abs_lt.mp (abs_sub_comm E₁.2 E₂.2 ▸
    hlr.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_pos.mpr hle).le))
  obtain ⟨h2a, h2b⟩ := abs_lt.mp (abs_sub_comm E₁.2 E₂.2 ▸
    hlr.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr hle).le))
  have hc₁ : 0 < m₁ / (m₁ + m₂) := div_pos hm₁ (add_pos hm₁ hm₂)
  have hc₂ : 0 < m₂ / (m₁ + m₂) := div_pos hm₂ (add_pos hm₁ hm₂)
  rw [mem_lrTrapQuadOpen_iff, ite_eq_left_iff.mpr (fun h ↦ (h hle.le).elim), hs₁, hu₁, hs₂, hu₂]
  exact ⟨mul_neg_of_pos_of_neg hc₁ (by linarith), mul_pos hc₁ (by linarith),
    mul_pos hc₂ (by linarith), by nlinarith⟩

/-- Under `IsLeftRightConfig`, `lrTrapQuadOpen` is nonempty and both `E₁` and `E₂` lie on
`frontier (lrTrapQuad E₁ m₁ E₂ m₂)`. -/
theorem lrTrapQuad_geometry {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlr : IsLeftRightConfig E₁ m₁ E₂ m₂) :
    (lrTrapQuadOpen E₁ m₁ E₂ m₂).Nonempty ∧
      E₁ ∈ frontier (lrTrapQuad E₁ m₁ E₂ m₂) ∧ E₂ ∈ frontier (lrTrapQuad E₁ m₁ E₂ m₂) := by
  wlog hlt : E₁.1 < E₂.1 generalizing E₁ m₁ E₂ m₂
  · have hgt : E₂.1 < E₁.1 := lt_of_le_of_ne (not_lt.mp hlt) hlr.fst_ne.symm
    rw [lrTrapQuadOpen_symm hlr.fst_ne, lrTrapQuad_symm hlr.fst_ne]
    obtain ⟨hne, h2, h1⟩ := this hm₂ hm₁ hlr.symm hgt; exact ⟨hne, h1, h2⟩
  refine ⟨⟨_, balancePt_mem_lrTrapQuadOpen hm₁ hm₂ hlr hlt⟩, ?_, ?_⟩ <;>
    rw [frontier, (isCompact_lrTrapQuad hm₁ hm₂).isClosed.closure_eq, interior_lrTrapQuad] <;>
    rw [isLeftRightConfig_iff, abs_sub_comm E₁.1 E₂.1, abs_of_pos (sub_pos.mpr hlt)] at hlr
  · have h2 := abs_lt.mp (hlr.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (sub_pos.mpr hlt).le))
    exact ⟨by simp [hlt.le]; constructor <;> linarith, by simp [hlt.le]⟩
  · have h1 := abs_lt.mp (hlr.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sub_pos.mpr hlt).le))
    exact ⟨by simp [hlt.le]; constructor <;> linarith, by simp [hlt.le]⟩

/-- **Left-Right Convex Quadrilateral Trapping Theorem**: under `IsLeftRightConfig`, there is a
periodic switched linear saddle loop contained strictly inside `lrTrapQuadOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_lrTrapQuadOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hlr : IsLeftRightConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (lrTrapQuadOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  wlog hlt : E₁.1 < E₂.1 generalizing E₁ α₁ β₁ E₂ α₂ β₂
  · have hgt : E₂.1 < E₁.1 := lt_of_le_of_ne (not_lt.mp hlt) hlr.fst_ne.symm
    rw [lrTrapQuadOpen_symm hlr.fst_ne]
    obtain ⟨τ₂, τ₁, γ, hγ⟩ := this hα₂ hβ₂ hα₁ hβ₁ hlr.symm hgt; exact ⟨τ₁, τ₂, _, hγ.symm⟩
  have hz := balancePt_mem_lrTrapQuadOpen (eigSlope_pos hα₁ hβ₁) (eigSlope_pos hα₂ hβ₂) hlr hlt
  have hne : saddleBalancePt E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ≠ E₁ := fun heq ↦ by
    rw [mem_lrTrapQuadOpen_iff, ite_eq_left_iff.mpr (fun h ↦ (h hlt.le).elim), heq] at hz
    simp at hz
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_lrTrapQuadOpen _ _ _ _) hz hne (by positivity) (by positivity)
    (saddleBalancePt_antiAligned hα₁ hβ₁ hα₂ hβ₂)

/-- Closed convex quadrilateral trapping region in the up-down configuration. -/
noncomputable def udTrapQuad (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  if E₁.2 ≤ E₂.2 then
    {z | 0 ≤ saddleS E₁ m₁ z ∧ 0 ≤ saddleU E₁ m₁ z ∧ saddleS E₂ m₂ z ≤ 0 ∧ saddleU E₂ m₂ z ≤ 0}
  else
    {z | 0 ≤ saddleS E₂ m₂ z ∧ 0 ≤ saddleU E₂ m₂ z ∧ saddleS E₁ m₁ z ≤ 0 ∧ saddleU E₁ m₁ z ≤ 0}

theorem udTrapQuad_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    udTrapQuad E₁ m₁ E₂ m₂ = if E₁.2 ≤ E₂.2 then
      {z | 0 ≤ saddleS E₁ m₁ z ∧ 0 ≤ saddleU E₁ m₁ z ∧ saddleS E₂ m₂ z ≤ 0 ∧ saddleU E₂ m₂ z ≤ 0}
    else
      {z | 0 ≤ saddleS E₂ m₂ z ∧ 0 ≤ saddleU E₂ m₂ z ∧
        saddleS E₁ m₁ z ≤ 0 ∧ saddleU E₁ m₁ z ≤ 0} := by rfl
@[simp, grind =] theorem mem_udTrapQuad_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ udTrapQuad E₁ m₁ E₂ m₂ ↔ if E₁.2 ≤ E₂.2 then
      0 ≤ saddleS E₁ m₁ z ∧ 0 ≤ saddleU E₁ m₁ z ∧ saddleS E₂ m₂ z ≤ 0 ∧ saddleU E₂ m₂ z ≤ 0
    else
      0 ≤ saddleS E₂ m₂ z ∧ 0 ≤ saddleU E₂ m₂ z ∧ saddleS E₁ m₁ z ≤ 0 ∧ saddleU E₁ m₁ z ≤ 0 := by
  rw [udTrapQuad_def]; split_ifs <;> rfl

/-- Open interior quadrilateral in the up-down configuration. -/
noncomputable def udTrapQuadOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  if E₁.2 ≤ E₂.2 then
    {z | 0 < saddleS E₁ m₁ z ∧ 0 < saddleU E₁ m₁ z ∧ saddleS E₂ m₂ z < 0 ∧ saddleU E₂ m₂ z < 0}
  else
    {z | 0 < saddleS E₂ m₂ z ∧ 0 < saddleU E₂ m₂ z ∧ saddleS E₁ m₁ z < 0 ∧ saddleU E₁ m₁ z < 0}

theorem udTrapQuadOpen_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    udTrapQuadOpen E₁ m₁ E₂ m₂ = if E₁.2 ≤ E₂.2 then
      {z | 0 < saddleS E₁ m₁ z ∧ 0 < saddleU E₁ m₁ z ∧ saddleS E₂ m₂ z < 0 ∧ saddleU E₂ m₂ z < 0}
    else
      {z | 0 < saddleS E₂ m₂ z ∧ 0 < saddleU E₂ m₂ z ∧
        saddleS E₁ m₁ z < 0 ∧ saddleU E₁ m₁ z < 0} := by rfl
@[simp, grind =] theorem mem_udTrapQuadOpen_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ udTrapQuadOpen E₁ m₁ E₂ m₂ ↔ if E₁.2 ≤ E₂.2 then
      0 < saddleS E₁ m₁ z ∧ 0 < saddleU E₁ m₁ z ∧ saddleS E₂ m₂ z < 0 ∧ saddleU E₂ m₂ z < 0
    else
      0 < saddleS E₂ m₂ z ∧ 0 < saddleU E₂ m₂ z ∧ saddleS E₁ m₁ z < 0 ∧ saddleU E₁ m₁ z < 0 := by
  rw [udTrapQuadOpen_def]; split_ifs <;> rfl

theorem udTrapQuad_symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.2 ≠ E₂.2) :
    udTrapQuad E₁ m₁ E₂ m₂ = udTrapQuad E₂ m₂ E₁ m₁ := by
  rw [udTrapQuad_def, udTrapQuad_def]; split_ifs <;> first | rfl | exfalso; exact h (by linarith)

theorem udTrapQuadOpen_symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.2 ≠ E₂.2) :
    udTrapQuadOpen E₁ m₁ E₂ m₂ = udTrapQuadOpen E₂ m₂ E₁ m₁ := by
  rw [udTrapQuadOpen_def, udTrapQuadOpen_def]
  split_ifs <;> first | rfl | exfalso; exact h (by linarith)

theorem isOpen_udTrapQuadOpen (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsOpen (udTrapQuadOpen E₁ m₁ E₂ m₂) := by
  rw [udTrapQuadOpen_def]; split_ifs <;>
    exact (isOpen_lt continuous_const (continuous_saddleS _ _)).inter
      ((isOpen_lt continuous_const (continuous_saddleU _ _)).inter
        ((isOpen_lt (continuous_saddleS _ _) continuous_const).inter
          (isOpen_lt (continuous_saddleU _ _) continuous_const)))

theorem convex_udTrapQuad (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    Convex ℝ (udTrapQuad E₁ m₁ E₂ m₂) := by
  rw [udTrapQuad_def]; split_ifs <;> simp only [ofPred_and] <;>
    exact (convex_aff_le (saddleS_aff _ _)).2.inter ((convex_aff_le (saddleU_aff _ _)).2.inter
      ((convex_aff_le (saddleS_aff _ _)).1.inter (convex_aff_le (saddleU_aff _ _)).1))

private lemma isCompact_ud_core {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (hm₁ : 0 < m₁) :
    IsCompact {z | 0 ≤ saddleS E₁ m₁ z ∧ 0 ≤ saddleU E₁ m₁ z ∧
      saddleS E₂ m₂ z ≤ 0 ∧ saddleU E₂ m₂ z ≤ 0} := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := E₁.1 - |E₂.2 - E₁.2| / m₁) (b := E₁.1 + |E₂.2 - E₁.2| / m₁)).prod
      (isCompact_Icc (a := E₁.2) (b := E₂.2)))
    ((isClosed_le continuous_const (continuous_saddleS _ _)).inter
      ((isClosed_le continuous_const (continuous_saddleU _ _)).inter
        ((isClosed_le (continuous_saddleS _ _) continuous_const).inter
          (isClosed_le (continuous_saddleU _ _) continuous_const))))
    fun z ⟨hs₁, hu₁, hs₂, hu₂⟩ ↦ ?_
  simp only [saddleS_apply, saddleU_apply] at hs₁ hu₁ hs₂ hu₂
  have hy1 : E₁.2 ≤ z.2 := by linarith
  have hy2 : z.2 ≤ E₂.2 := by linarith
  have hdy : z.2 - E₁.2 ≤ |E₂.2 - E₁.2| :=
    (show z.2 - E₁.2 ≤ E₂.2 - E₁.2 by linarith).trans (le_abs_self _)
  have hx_up : z.1 - E₁.1 ≤ |E₂.2 - E₁.2| / m₁ := (le_div_iff₀ hm₁).mpr (by linarith)
  have hx_lo : -(|E₂.2 - E₁.2| / m₁) ≤ z.1 - E₁.1 := by rw [← neg_div, div_le_iff₀ hm₁]; linarith
  exact ⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩

theorem isCompact_udTrapQuad {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : IsCompact (udTrapQuad E₁ m₁ E₂ m₂) := by
  rw [udTrapQuad_def]; split_ifs
  · exact isCompact_ud_core hm₁
  · exact isCompact_ud_core hm₂

theorem interior_udTrapQuad (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    interior (udTrapQuad E₁ m₁ E₂ m₂) = udTrapQuadOpen E₁ m₁ E₂ m₂ := by
  have hS := fun E m ↦ interior_halfspaces (continuous_saddleS E m) fun z ε ↦ by simp; ring
  have hU := fun E m ↦ interior_halfspaces (continuous_saddleU E m) fun z ε ↦ by simp; ring
  rw [udTrapQuad_def, udTrapQuadOpen_def]
  split_ifs <;>
    simp only [ofPred_and, interior_inter, (hS _ _).2, (hU _ _).2, (hS _ _).1, (hU _ _).1]

private lemma balancePt_mem_udTrapQuadOpen {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hud : IsUpDownConfig E₁ m₁ E₂ m₂) (hlt : E₁.2 < E₂.2) :
    saddleBalancePt E₁ m₁ E₂ m₂ ∈ udTrapQuadOpen E₁ m₁ E₂ m₂ := by
  obtain ⟨hs₁, hu₁, hs₂, hu₂⟩ :=
    saddleBalancePt_coords (E₁ := E₁) (E₂ := E₂) (add_pos hm₁ hm₂).ne'
  rw [isUpDownConfig_iff, abs_sub_comm E₁.2 E₂.2, abs_of_pos (sub_pos.mpr hlt),
    abs_sub_comm E₁.1 E₂.1] at hud
  have h1 : m₁ * |E₂.1 - E₁.1| < E₂.2 - E₁.2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans_lt hud
  have h2 : m₂ * |E₂.1 - E₁.1| < E₂.2 - E₁.2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans_lt hud
  obtain ⟨h1a, h1b⟩ := abs_lt.mp (by rwa [← abs_of_pos hm₁, ← abs_mul] at h1)
  obtain ⟨h2a, h2b⟩ := abs_lt.mp (by rwa [← abs_of_pos hm₂, ← abs_mul] at h2)
  have hc₁ : 0 < m₁ / (m₁ + m₂) := div_pos hm₁ (add_pos hm₁ hm₂)
  have hc₂ : 0 < m₂ / (m₁ + m₂) := div_pos hm₂ (add_pos hm₁ hm₂)
  rw [mem_udTrapQuadOpen_iff, ite_eq_left_iff.mpr (fun h ↦ (h hlt.le).elim), hs₁, hu₁, hs₂, hu₂]
  exact ⟨mul_pos hc₁ (by linarith), mul_pos hc₁ (by linarith),
    mul_neg_of_pos_of_neg hc₂ (by linarith), by nlinarith⟩

/-- Under `IsUpDownConfig`, `udTrapQuadOpen` is nonempty and both `E₁` and `E₂` lie on
`frontier (udTrapQuad E₁ m₁ E₂ m₂)`. -/
theorem udTrapQuad_geometry {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hud : IsUpDownConfig E₁ m₁ E₂ m₂) :
    (udTrapQuadOpen E₁ m₁ E₂ m₂).Nonempty ∧
      E₁ ∈ frontier (udTrapQuad E₁ m₁ E₂ m₂) ∧ E₂ ∈ frontier (udTrapQuad E₁ m₁ E₂ m₂) := by
  have hsnd := hud.snd_ne hm₁
  wlog hlt : E₁.2 < E₂.2 generalizing E₁ m₁ E₂ m₂
  · have hgt : E₂.2 < E₁.2 := lt_of_le_of_ne (not_lt.mp hlt) hsnd.symm
    rw [udTrapQuadOpen_symm hsnd, udTrapQuad_symm hsnd]
    obtain ⟨hne, h2, h1⟩ := this hm₂ hm₁ hud.symm hsnd.symm hgt; exact ⟨hne, h1, h2⟩
  refine ⟨⟨_, balancePt_mem_udTrapQuadOpen hm₁ hm₂ hud hlt⟩, ?_, ?_⟩ <;>
    rw [frontier, (isCompact_udTrapQuad hm₁ hm₂).isClosed.closure_eq, interior_udTrapQuad] <;>
    rw [isUpDownConfig_iff, abs_sub_comm E₁.2 E₂.2, abs_of_pos (sub_pos.mpr hlt)] at hud
  · have h2 : m₂ * |E₁.1 - E₂.1| < E₂.2 - E₁.2 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans_lt hud
    obtain ⟨h2a, h2b⟩ := abs_lt.mp (by rwa [← abs_of_pos hm₂, ← abs_mul] at h2)
    exact ⟨by simp [hlt.le]; constructor <;> linarith, by simp [hlt.le]⟩
  · have h1 : m₁ * |E₁.1 - E₂.1| < E₂.2 - E₁.2 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans_lt hud
    obtain ⟨h1a, h1b⟩ := abs_lt.mp (by rwa [← abs_of_pos hm₁, ← abs_mul] at h1)
    exact ⟨by simp [hlt.le]; constructor <;> linarith, by simp [hlt.le]⟩

/-- **Up-Down Convex Quadrilateral Trapping Theorem**: under `IsUpDownConfig`, there exists a
periodic switched linear saddle loop contained strictly inside `udTrapQuadOpen`. -/
theorem exists_isPeriodicSwitchedLinearLoop_udTrapQuadOpen
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hud : IsUpDownConfig E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (udTrapQuadOpen E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂)) τ₁ τ₂ γ := by
  have hm₁ := eigSlope_pos hα₁ hβ₁; have hm₂ := eigSlope_pos hα₂ hβ₂
  have hsnd := hud.snd_ne hm₁
  wlog hlt : E₁.2 < E₂.2 generalizing E₁ α₁ β₁ E₂ α₂ β₂
  · have hgt : E₂.2 < E₁.2 := lt_of_le_of_ne (not_lt.mp hlt) hsnd.symm
    rw [udTrapQuadOpen_symm hsnd]
    obtain ⟨τ₂, τ₁, γ, hγ⟩ := this hα₂ hβ₂ hα₁ hβ₁ hud.symm hm₂ hm₁ hsnd.symm hgt
    exact ⟨τ₁, τ₂, _, hγ.symm⟩
  have hz := balancePt_mem_udTrapQuadOpen hm₁ hm₂ hud hlt
  have hne : saddleBalancePt E₁ (eigSlope α₁ β₁) E₂ (eigSlope α₂ β₂) ≠ E₁ := fun heq ↦ by
    rw [mem_udTrapQuadOpen_iff, ite_eq_left_iff.mpr (fun h ↦ (h hlt.le).elim), heq] at hz
    simp at hz
  exact exists_isPeriodicSwitchedLinearLoop_of_antiAligned hα₁ hβ₁ hα₂ hβ₂
    (isOpen_udTrapQuadOpen _ _ _ _) hz hne (by positivity) (by positivity)
    (saddleBalancePt_antiAligned hα₁ hβ₁ hα₂ hβ₂)

/-! ### 6. Non-Trapping and Finite-Time Escape of Adjacent Non-Circular Region -/

/-- Upper-left adjacent region `{z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧
saddleU E₂ m₂ z < 0}` whose boundary orientations fail to form a closed cycle. -/
def blueAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleU E₂ m₂ z < 0}

theorem blueAdjacentRegion_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    blueAdjacentRegion E₁ m₁ E₂ m₂ =
      {z | 0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleU E₂ m₂ z < 0} := by rfl
@[simp, grind =] theorem mem_blueAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} : z ∈ blueAdjacentRegion E₁ m₁ E₂ m₂ ↔
      0 < saddleU E₁ m₁ z ∧ 0 < saddleS E₁ m₁ z ∧ saddleU E₂ m₂ z < 0 := by rfl

/-- Nonemptiness of `blueAdjacentRegion` under `IsLeftRightConfig` with `E₁.1 < E₂.1`. -/
theorem blueAdjacentRegion_nonempty {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hlr : IsLeftRightConfig E₁ m₁ E₂ m₂) (hlt : E₁.1 < E₂.1) :
    (blueAdjacentRegion E₁ m₁ E₂ m₂).Nonempty := by
  rw [isLeftRightConfig_iff, abs_sub_comm E₁.1 E₂.1, abs_of_pos (sub_pos.mpr hlt)] at hlr
  have h2 := (abs_lt.mp (hlr.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (sub_pos.mpr hlt).le))).2
  refine ⟨(E₁.1, E₁.2 + (m₂ * (E₂.1 - E₁.1) - (E₁.2 - E₂.2)) / 2), ?_⟩
  simp only [mem_blueAdjacentRegion_iff, saddleU_apply, saddleS_apply]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Continuous trajectory on `[0, ∞)` satisfying either `linearSaddleVec E₁ α₁ β₁` or
`linearSaddleVec E₂ α₂ β₂` off a locally finite switching set `S`. -/
def IsPiecewiseLinearSaddleSol (E₁ : ℝ × ℝ) (α₁ β₁ : ℝ) (E₂ : ℝ × ℝ) (α₂ β₂ : ℝ)
    (S : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ (∀ T > 0, (S ∩ Ioo 0 T).Finite) ∧
    ∀ t > 0, t ∉ S →
      HasDerivAt γ (linearSaddleVec E₁ α₁ β₁ (γ t)) t ∨
      HasDerivAt γ (linearSaddleVec E₂ α₂ β₂ (γ t)) t

theorem isPiecewiseLinearSaddleSol_def (E₁ : ℝ × ℝ) (α₁ β₁ : ℝ) (E₂ : ℝ × ℝ) (α₂ β₂ : ℝ)
    (S : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ =
      (ContinuousOn γ (Ici 0) ∧ (∀ T > 0, (S ∩ Ioo 0 T).Finite) ∧
        ∀ t > 0, t ∉ S →
          HasDerivAt γ (linearSaddleVec E₁ α₁ β₁ (γ t)) t ∨
          HasDerivAt γ (linearSaddleVec E₂ α₂ β₂ (γ t)) t) := by rfl

@[grind =] theorem isPiecewiseLinearSaddleSol_iff {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ}
    {α₂ β₂ : ℝ} {S : Set ℝ} {γ : ℝ → ℝ × ℝ} :
    IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ ↔
      ContinuousOn γ (Ici 0) ∧ (∀ T > 0, (S ∩ Ioo 0 T).Finite) ∧
        ∀ t > 0, t ∉ S →
          HasDerivAt γ (linearSaddleVec E₁ α₁ β₁ (γ t)) t ∨
          HasDerivAt γ (linearSaddleVec E₂ α₂ β₂ (γ t)) t := by rfl

/-- **Zero Periodic Switched Loops in `blueAdjacentRegion`**: when `E₂.2 ≤ E₁.2` and `0 < α₁`,
`0 < α₂`, no periodic switched linear saddle loop can remain in `blueAdjacentRegion`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_blueAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hE : E₂.2 ≤ E₁.2) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (blueAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  intro h
  obtain ⟨τ₁, τ₂, γ, hτ₁, hτ₂, hcont, hper, _, hmem, hode⟩ := by
    simpa only [isPeriodicSwitchedLinearLoop_iff] using h
  have hy_gt : ∀ t, E₁.2 < (γ t).2 := fun t ↦ by
    obtain ⟨hu, hs, _⟩ := mem_blueAdjacentRegion_iff.mp (hmem t)
    simp only [saddleU_apply, saddleS_apply] at hu hs; linarith
  have hxc : Continuous (fun t ↦ (γ t).1) := continuous_fst.comp hcont
  have hmono₁ : StrictMonoOn (fun t ↦ (γ t).1) (Icc 0 τ₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 τ₁) hxc.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s ↦ (γ s).1) (α₁ * ((γ t).2 - E₁.2)) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hode 0).1 t (by simpa using ht))).congr_deriv (linearSaddleVec_fst _ _ _ _)
      rw [hd.deriv]; exact mul_pos hα₁ (sub_pos.mpr (hy_gt t))
  have hmono₂ : StrictMonoOn (fun t ↦ (γ t).1) (Icc τ₁ (τ₁ + τ₂)) :=
    strictMonoOn_of_deriv_pos (convex_Icc τ₁ (τ₁ + τ₂)) hxc.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s ↦ (γ s).1) (α₂ * ((γ t).2 - E₂.2)) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hode 0).2 t (by simpa using ht))).congr_deriv (linearSaddleVec_fst _ _ _ _)
      rw [hd.deriv]; exact mul_pos hα₂ (sub_pos.mpr (hE.trans_lt (hy_gt t)))
  have h1 := hmono₁ ⟨le_rfl, hτ₁.le⟩ ⟨hτ₁.le, le_rfl⟩ hτ₁
  have h2 := hmono₂ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hp : (γ (τ₁ + τ₂)).1 = (γ 0).1 := by simpa using congrArg Prod.fst (hper 0)
  linarith

private lemma sub_ge_mul_of_piecewise_hasDerivAt {f : ℝ → ℝ} {c : ℝ} (B : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → ∃ d ≥ c, HasDerivAt f d x) : c * (b - a) ≤ f b - f a := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    let g : ℝ → ℝ := fun x ↦ c * x - f x
    have hgc : ContinuousOn g (Icc a b) := (continuousOn_const.mul continuousOn_id).sub hf
    have hgd : ∀ x ∈ Ioo a b, ∃ d ≥ c, HasDerivAt g (c - d) x := fun x hx ↦ by
      obtain ⟨d, hdc, hfx⟩ := hd x hx (by simp)
      exact ⟨d, hdc, (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).sub hfx⟩
    have hant : AntitoneOn g (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b) hgc
      (fun x hx ↦ by
        rw [interior_Icc] at hx; obtain ⟨_, _, hg⟩ := hgd x hx
        exact hg.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; obtain ⟨d, hdc, hg⟩ := hgd x hx; rw [hg.deriv]; linarith)
    have hle := hant ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab; dsimp [g] at hle; linarith
  | @insert t B _ ih =>
    by_cases ht : t ∈ Ioo a b
    · have h1 := ih ht.1.le (hf.mono (Icc_subset_Icc_right ht.2.le))
        fun x hx hxB ↦ hd x ⟨hx.1, hx.2.trans ht.2⟩ (by simp [hx.2.ne, hxB])
      have h2 := ih ht.2.le (hf.mono (Icc_subset_Icc_left ht.1.le))
        fun x hx hxB ↦ hd x ⟨ht.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxB])
      linarith
    · exact ih hab hf fun x hx hxB ↦ hd x hx (by simp [show x ≠ t from fun h ↦ ht (h ▸ hx), hxB])

/-- **Finite-Time Escape from `blueAdjacentRegion`**: for every initial state
`γ 0 ∈ blueAdjacentRegion E₁ m₁ E₂ m₂` with `E₁.1 < (γ 0).1` (`E₂.2 ≤ E₁.2`), any continuous
piecewise-linear-saddle trajectory exits `blueAdjacentRegion` at some finite time `t > 0`. -/
theorem exists_notMem_blueAdjacentRegion_of_isPiecewiseLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ} {S : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₂.2 ≤ E₁.2)
    (hsol : IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ)
    (h0 : γ 0 ∈ blueAdjacentRegion E₁ m₁ E₂ m₂) (hx0 : E₁.1 < (γ 0).1) :
    ∃ t > 0, γ t ∉ blueAdjacentRegion E₁ m₁ E₂ m₂ := by
  by_contra hall; push Not at hall
  have hall' : ∀ s ≥ 0, γ s ∈ blueAdjacentRegion E₁ m₁ E₂ m₂ := fun s hs ↦
    (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ h0) (hall s)
  obtain ⟨hc, hfin, hode⟩ := hsol
  have hxc : ContinuousOn (fun s ↦ (γ s).1) (Ici 0) := continuous_fst.comp_continuousOn hc
  have hy_gt : ∀ s ≥ 0, E₁.2 < (γ s).2 := fun s hs ↦ by
    obtain ⟨hu, hss, _⟩ := mem_blueAdjacentRegion_iff.mp (hall' s hs)
    simp only [saddleU_apply, saddleS_apply] at hu hss; linarith
  have hx_lt_E₂ : ∀ s ≥ 0, (γ s).1 < E₂.1 := fun s hs ↦ by
    obtain ⟨_, _, hu₂⟩ := mem_blueAdjacentRegion_iff.mp (hall' s hs)
    simp only [saddleU_apply] at hu₂; have hy2 := hE.trans_lt (hy_gt s hs); nlinarith
  have hx_ge : ∀ t ≥ 0, (γ 0).1 ≤ (γ t).1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact le_rfl
    · have hlb := sub_ge_mul_of_piecewise_hasDerivAt (c := 0) (hfin t hpos).toFinset ht
        (hxc.mono Icc_subset_Ici_self) fun s hs hsB ↦ by
          rcases hode s hs.1 (fun hS ↦ hsB ((hfin t hpos).mem_toFinset.mpr ⟨hS, hs⟩)) with hd | hd
          · exact ⟨α₁ * ((γ s).2 - E₁.2), (mul_pos hα₁ (sub_pos.mpr (hy_gt s hs.1.le))).le,
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
                (linearSaddleVec_fst _ _ _ _)⟩
          · exact ⟨α₂ * ((γ s).2 - E₂.2),
              (mul_pos hα₂ (sub_pos.mpr (hE.trans_lt (hy_gt s hs.1.le)))).le,
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
                (linearSaddleVec_fst _ _ _ _)⟩
      linarith
  let c := min α₁ α₂ * (m₁ * ((γ 0).1 - E₁.1))
  have hc_pos : 0 < c := mul_pos (lt_min hα₁ hα₂) (mul_pos hm₁ (sub_pos.mpr hx0))
  let T := (E₂.1 - (γ 0).1) / c + 1
  have hT_pos : 0 < T := add_pos (div_pos (sub_pos.mpr (hx_lt_E₂ 0 le_rfl)) hc_pos) zero_lt_one
  have hlb := sub_ge_mul_of_piecewise_hasDerivAt (c := c) (hfin T hT_pos).toFinset hT_pos.le
    (hxc.mono Icc_subset_Ici_self) fun s hs hsB ↦ by
      have hs₁ := (mem_blueAdjacentRegion_iff.mp (hall' s hs.1.le)).2.1
      simp only [saddleS_apply] at hs₁
      have hdy : m₁ * ((γ 0).1 - E₁.1) ≤ (γ s).2 - E₁.2 := by nlinarith [hx_ge s hs.1.le]
      rcases hode s hs.1 (fun hS ↦ hsB ((hfin T hT_pos).mem_toFinset.mpr ⟨hS, hs⟩)) with hd | hd
      · exact ⟨α₁ * ((γ s).2 - E₁.2),
          mul_le_mul (min_le_left _ _) hdy (by positivity) hα₁.le,
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
            (linearSaddleVec_fst _ _ _ _)⟩
      · exact ⟨α₂ * ((γ s).2 - E₂.2),
          mul_le_mul (min_le_right _ _) (by linarith) (by positivity) hα₂.le,
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
            (linearSaddleVec_fst _ _ _ _)⟩
  have hT_mul : c * (T - 0) = E₂.1 - (γ 0).1 + c := by dsimp [T]; field_simp [hc_pos.ne']; ring
  linarith [hx_lt_E₂ T hT_pos.le]

/-- Bottom adjacent non-circular region `{z | saddleU E₁ m₁ z < 0 ∧ saddleS E₁ m₁ z < 0 ∧
0 < saddleU E₂ m₂ z}` (negative-reflection dual of `blueAdjacentRegion`). -/
def bottomAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | saddleU E₁ m₁ z < 0 ∧ saddleS E₁ m₁ z < 0 ∧ 0 < saddleU E₂ m₂ z}

@[simp, grind =] theorem mem_bottomAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ bottomAdjacentRegion E₁ m₁ E₂ m₂ ↔
      saddleU E₁ m₁ z < 0 ∧ saddleS E₁ m₁ z < 0 ∧ 0 < saddleU E₂ m₂ z := by rfl

/-- Right adjacent non-circular region `{z | 0 < saddleU E₁ m₁ z ∧ saddleS E₁ m₁ z < 0 ∧
saddleU E₂ m₂ z < 0}` (coordinate-swap dual of `blueAdjacentRegion`). -/
def rightAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₁ m₁ z ∧ saddleS E₁ m₁ z < 0 ∧ saddleU E₂ m₂ z < 0}

@[simp, grind =] theorem mem_rightAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ rightAdjacentRegion E₁ m₁ E₂ m₂ ↔
      0 < saddleU E₁ m₁ z ∧ saddleS E₁ m₁ z < 0 ∧ saddleU E₂ m₂ z < 0 := by rfl

/-- Left adjacent non-circular region `{z | saddleU E₁ m₁ z < 0 ∧ 0 < saddleS E₁ m₁ z ∧
0 < saddleU E₂ m₂ z}` (opposite-swap dual of `blueAdjacentRegion`). -/
def leftAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | saddleU E₁ m₁ z < 0 ∧ 0 < saddleS E₁ m₁ z ∧ 0 < saddleU E₂ m₂ z}

@[simp, grind =] theorem mem_leftAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ leftAdjacentRegion E₁ m₁ E₂ m₂ ↔
      saddleU E₁ m₁ z < 0 ∧ 0 < saddleS E₁ m₁ z ∧ 0 < saddleU E₂ m₂ z := by rfl

private lemma neg_mem_blue_iff_bottom {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} {z : ℝ × ℝ} :
    -z ∈ blueAdjacentRegion (-E₁) m₁ (-E₂) m₂ ↔ z ∈ bottomAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_blueAdjacentRegion_iff, mem_bottomAdjacentRegion_iff, saddleU_apply,
    saddleS_apply, Prod.fst_neg, Prod.snd_neg]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma swap_mem_blue_iff_right {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {z : ℝ × ℝ} :
    z.swap ∈ blueAdjacentRegion E₁.swap m₁⁻¹ E₂.swap m₂⁻¹ ↔
      z ∈ rightAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_blueAdjacentRegion_iff, mem_rightAdjacentRegion_iff, saddleU_apply,
    saddleS_apply, Prod.fst_swap, Prod.snd_swap]
  have h1 : 0 < z.1 - E₁.1 + m₁⁻¹ * (z.2 - E₁.2) ↔ 0 < z.2 - E₁.2 + m₁ * (z.1 - E₁.1) := by
    have hmul : z.1 - E₁.1 + m₁⁻¹ * (z.2 - E₁.2) = m₁⁻¹ * (z.2 - E₁.2 + m₁ * (z.1 - E₁.1)) := by
      field_simp [hm₁.ne']; ring
    have hi : 0 < m₁⁻¹ := inv_pos.mpr hm₁
    constructor <;> intro h <;> nlinarith
  have h2 : 0 < z.1 - E₁.1 - m₁⁻¹ * (z.2 - E₁.2) ↔ z.2 - E₁.2 - m₁ * (z.1 - E₁.1) < 0 := by
    have hmul : z.1 - E₁.1 - m₁⁻¹ * (z.2 - E₁.2) = -m₁⁻¹ * (z.2 - E₁.2 - m₁ * (z.1 - E₁.1)) := by
      field_simp [hm₁.ne']; ring
    have hi : 0 < m₁⁻¹ := inv_pos.mpr hm₁
    constructor <;> intro h <;> nlinarith
  have h3 : z.1 - E₂.1 + m₂⁻¹ * (z.2 - E₂.2) < 0 ↔ z.2 - E₂.2 + m₂ * (z.1 - E₂.1) < 0 := by
    have hmul : z.1 - E₂.1 + m₂⁻¹ * (z.2 - E₂.2) = m₂⁻¹ * (z.2 - E₂.2 + m₂ * (z.1 - E₂.1)) := by
      field_simp [hm₂.ne']; ring
    have hi : 0 < m₂⁻¹ := inv_pos.mpr hm₂
    constructor <;> intro h <;> nlinarith
  tauto

private lemma neg_swap_mem_right_iff_left {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    {z : ℝ × ℝ} :
    -z ∈ rightAdjacentRegion (-E₁) m₁ (-E₂) m₂ ↔ z ∈ leftAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_rightAdjacentRegion_iff, mem_leftAdjacentRegion_iff, saddleU_apply,
    saddleS_apply, Prod.fst_neg, Prod.snd_neg]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma isPeriodicLoop_neg {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {R₁ R₂ : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hmem : ∀ z, -z ∈ R₂ ↔ z ∈ R₁)
    (h : IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R₁ τ₁ τ₂ γ) :
    IsPeriodicSwitchedLinearLoop (-E₁) α₁ β₁ (-E₂) α₂ β₂ R₂ τ₁ τ₂ (fun t ↦ -γ t) := by
  obtain ⟨hτ₁, hτ₂, hcont, hper, ⟨t₁, t₂, hne⟩, hR, hode⟩ :=
    isPeriodicSwitchedLinearLoop_iff.mp h
  refine isPeriodicSwitchedLinearLoop_iff.mpr ⟨hτ₁, hτ₂, hcont.neg, fun t ↦ by simp [hper t],
    ⟨t₁, t₂, fun heq ↦ hne (neg_inj.mp heq)⟩, fun t ↦ (hmem _).mpr (hR t), fun k ↦ ⟨?_, ?_⟩⟩
  · intro t ht
    exact ((hode k).1 t ht).neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring))
  · intro t ht
    exact ((hode k).2 t ht).neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring))

private lemma isPeriodicLoop_swap {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {R₁ R₂ : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hmem : ∀ z, z.swap ∈ R₂ ↔ z ∈ R₁)
    (h : IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R₁ τ₁ τ₂ γ) :
    IsPeriodicSwitchedLinearLoop E₁.swap β₁ α₁ E₂.swap β₂ α₂ R₂ τ₁ τ₂ (fun t ↦ (γ t).swap) := by
  obtain ⟨hτ₁, hτ₂, hcont, hper, ⟨t₁, t₂, hne⟩, hR, hode⟩ :=
    isPeriodicSwitchedLinearLoop_iff.mp h
  refine isPeriodicSwitchedLinearLoop_iff.mpr ⟨hτ₁, hτ₂, hcont.snd.prodMk hcont.fst,
    fun t ↦ by simp [hper t], ⟨t₁, t₂, fun heq ↦ hne (Prod.swap_inj.mp heq)⟩,
    fun t ↦ (hmem _).mpr (hR t), fun k ↦ ⟨?_, ?_⟩⟩
  · intro t ht
    have hd := (hode k).1 t ht
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv
      (Prod.ext (by simp) (by simp))
  · intro t ht
    have hd := (hode k).2 t ht
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv
      (Prod.ext (by simp) (by simp))

private lemma isPiecewiseSol_neg {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ} {S : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (h : IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ) :
    IsPiecewiseLinearSaddleSol (-E₁) α₁ β₁ (-E₂) α₂ β₂ S (fun t ↦ -γ t) := by
  obtain ⟨hc, hfin, hode⟩ := h
  refine ⟨hc.neg, hfin, fun t ht hS ↦ (hode t ht hS).elim ?_ ?_⟩
  · exact fun hd ↦ Or.inl (hd.neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring)))
  · exact fun hd ↦ Or.inr (hd.neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring)))

private lemma isPiecewiseSol_swap {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ} {S : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (h : IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ) :
    IsPiecewiseLinearSaddleSol E₁.swap β₁ α₁ E₂.swap β₂ α₂ S (fun t ↦ (γ t).swap) := by
  obtain ⟨hc, hfin, hode⟩ := h
  refine ⟨hc.snd.prodMk hc.fst, hfin, fun t ht hS ↦ (hode t ht hS).elim ?_ ?_⟩
  · exact fun hd ↦ Or.inl ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      hd).prodMk ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv
      (Prod.ext (by simp) (by simp)))
  · exact fun hd ↦ Or.inr ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      hd).prodMk ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv
      (Prod.ext (by simp) (by simp)))

/-- Zero periodic switched loops in `bottomAdjacentRegion` when `E₁.2 ≤ E₂.2` and `0 < α₁, α₂`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_bottomAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hE : E₁.2 ≤ E₂.2) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (bottomAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  exact not_exists_isPeriodicSwitchedLinearLoop_blueAdjacentRegion hα₁ hα₂
    (neg_le_neg hE) ⟨τ₁, τ₂, _, isPeriodicLoop_neg (fun _ ↦ neg_mem_blue_iff_bottom) hγ⟩

/-- Finite-time escape from `bottomAdjacentRegion` when `(γ 0).1 < E₁.1` and `E₁.2 ≤ E₂.2`. -/
theorem exists_notMem_bottomAdjacentRegion_of_isPiecewiseLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ} {S : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ)
    (h0 : γ 0 ∈ bottomAdjacentRegion E₁ m₁ E₂ m₂) (hx0 : (γ 0).1 < E₁.1) :
    ∃ t > 0, γ t ∉ bottomAdjacentRegion E₁ m₁ E₂ m₂ := by
  obtain ⟨t, ht, hnot⟩ := exists_notMem_blueAdjacentRegion_of_isPiecewiseLinearSaddleSol
    hα₁ hα₂ hm₁ hm₂ (neg_le_neg hE) (isPiecewiseSol_neg hsol)
    (neg_mem_blue_iff_bottom.mpr h0) (neg_lt_neg hx0)
  exact ⟨t, ht, fun hm ↦ hnot (neg_mem_blue_iff_bottom.mpr hm)⟩

/-- Zero periodic switched loops in `rightAdjacentRegion` when `E₂.1 ≤ E₁.1` and `0 < β₁, β₂`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_rightAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₂.1 ≤ E₁.1) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (rightAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  exact not_exists_isPeriodicSwitchedLinearLoop_blueAdjacentRegion hβ₁ hβ₂
    (by simpa using hE)
    ⟨τ₁, τ₂, _, isPeriodicLoop_swap (fun _ ↦ swap_mem_blue_iff_right hm₁ hm₂) hγ⟩

/-- Finite-time escape from `rightAdjacentRegion` when `E₁.2 < (γ 0).2` and `E₂.1 ≤ E₁.1`. -/
theorem exists_notMem_rightAdjacentRegion_of_isPiecewiseLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ} {S : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₂.1 ≤ E₁.1)
    (hsol : IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ)
    (h0 : γ 0 ∈ rightAdjacentRegion E₁ m₁ E₂ m₂) (hy0 : E₁.2 < (γ 0).2) :
    ∃ t > 0, γ t ∉ rightAdjacentRegion E₁ m₁ E₂ m₂ := by
  obtain ⟨t, ht, hnot⟩ := exists_notMem_blueAdjacentRegion_of_isPiecewiseLinearSaddleSol
    hβ₁ hβ₂ (inv_pos.mpr hm₁) (inv_pos.mpr hm₂) (by simpa using hE) (isPiecewiseSol_swap hsol)
    ((swap_mem_blue_iff_right hm₁ hm₂).mpr h0) (by simpa using hy0)
  exact ⟨t, ht, fun hm ↦ hnot ((swap_mem_blue_iff_right hm₁ hm₂).mpr hm)⟩

/-- Zero periodic switched loops in `leftAdjacentRegion` when `E₁.1 ≤ E₂.1` and `0 < β₁, β₂`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_leftAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₁.1 ≤ E₂.1) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (leftAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  exact not_exists_isPeriodicSwitchedLinearLoop_rightAdjacentRegion hβ₁ hβ₂ hm₁ hm₂
    (neg_le_neg hE) ⟨τ₁, τ₂, _, isPeriodicLoop_neg (fun _ ↦ neg_swap_mem_right_iff_left) hγ⟩

/-- Finite-time escape from `leftAdjacentRegion` when `(γ 0).2 < E₁.2` and `E₁.1 ≤ E₂.1`. -/
theorem exists_notMem_leftAdjacentRegion_of_isPiecewiseLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ} {S : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₁.1 ≤ E₂.1)
    (hsol : IsPiecewiseLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ S γ)
    (h0 : γ 0 ∈ leftAdjacentRegion E₁ m₁ E₂ m₂) (hy0 : (γ 0).2 < E₁.2) :
    ∃ t > 0, γ t ∉ leftAdjacentRegion E₁ m₁ E₂ m₂ := by
  obtain ⟨t, ht, hnot⟩ := exists_notMem_rightAdjacentRegion_of_isPiecewiseLinearSaddleSol
    hβ₁ hβ₂ hm₁ hm₂ (neg_le_neg hE) (isPiecewiseSol_neg hsol)
    (neg_swap_mem_right_iff_left.mpr h0) (neg_lt_neg hy0)
  exact ⟨t, ht, fun hm ↦ hnot (neg_swap_mem_right_iff_left.mpr hm)⟩

end Papers.arxiv_2208_13306
