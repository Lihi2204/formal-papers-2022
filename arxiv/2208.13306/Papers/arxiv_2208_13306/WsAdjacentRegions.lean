module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v1, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13306.SharedManifoldTrapping

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# `W^s`-Adjacent Non-Circular Regions, `flipTimeRev` Duality, and Unbounded Escape

Formalizes the two `W^s`-adjacent non-circular regions surrounding `lrTrapQuad`
(`wsLeftAdjacentRegion`, `wsRightAdjacentRegion`) and their two `UD` coordinate-swap duals
surrounding `udTrapQuad` (`wsBottomAdjacentRegion`, `wsTopAdjacentRegion`), proved under standard
Lean axioms.

## Main declarations

* **Regions and nonemptiness**: `wsLeftAdjacentRegion`, `wsRightAdjacentRegion`,
  `wsBottomAdjacentRegion`, `wsTopAdjacentRegion`,
  `ws{Left,Right,Bottom,Top}AdjacentRegion_nonempty`.
* **Zero periodic switched loops (via `flipTimeRev`)**:
  `not_exists_isPeriodicSwitchedLinearLoop_ws{Left,Right,Bottom,Top}AdjacentRegion`.
* **Divergence / bounded-subset escape**:
  `exists_notMem_or_tendsto_norm_ws*AdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol`,
  `exists_notMem_inter_bounded_ws*AdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol`,
  `linearSaddleFlow_wsLeftAdjacentRegion_unbounded_witness`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v1`): Section 5 (`main.tex:642-644`, Fig. 5).

## Formalization Notes

* Zero periodic loops holds on all four `W^s`-adjacent regions by `flipTimeRev` duality from
  `blueAdjacentRegion` (under the monotone-drift ordering `E₁.2 ≤ E₂.2` for LR and `E₁.1 ≤ E₂.1`
  for UD).
* Unlike the `W^u`-adjacent regions, finite-time exit from the unbounded linearized `W^s`-adjacent
  strip itself is false (`linearSaddleFlow_wsLeftAdjacentRegion_unbounded_witness`); instead, every
  periodically switched trajectory either exits in finite time or diverges with `‖γ t‖ → +∞`,
  escaping every bounded subset (in particular `[0, 1]²`).
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Metric Set Topology

/-! ### 1. Definitions and Symmetry Equivalences -/

/-- Left `W^s(E₁)`-adjacent non-circular region `{z | saddleU E₁ m₁ z < 0 ∧ saddleS E₁ m₁ z < 0 ∧
0 < saddleS E₂ m₂ z}` of `lrTrapQuad` (vertical-reflection dual of `blueAdjacentRegion`). -/
def wsLeftAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | saddleU E₁ m₁ z < 0 ∧ saddleS E₁ m₁ z < 0 ∧ 0 < saddleS E₂ m₂ z}

@[simp, grind =] theorem mem_wsLeftAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂ ↔
      saddleU E₁ m₁ z < 0 ∧ saddleS E₁ m₁ z < 0 ∧ 0 < saddleS E₂ m₂ z := by rfl

/-- Right `W^s(E₂)`-adjacent non-circular region `{z | 0 < saddleU E₂ m₂ z ∧
0 < saddleS E₂ m₂ z ∧ saddleS E₁ m₁ z < 0}` of `lrTrapQuad`. -/
def wsRightAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₂ m₂ z ∧ 0 < saddleS E₂ m₂ z ∧ saddleS E₁ m₁ z < 0}

@[simp, grind =] theorem mem_wsRightAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ wsRightAdjacentRegion E₁ m₁ E₂ m₂ ↔
      0 < saddleU E₂ m₂ z ∧ 0 < saddleS E₂ m₂ z ∧ saddleS E₁ m₁ z < 0 := by rfl

/-- Bottom `W^s(E₁)`-adjacent non-circular region `{z | 0 < saddleS E₁ m₁ z ∧
saddleU E₁ m₁ z < 0 ∧ saddleS E₂ m₂ z < 0}` of `udTrapQuad`. -/
def wsBottomAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z < 0 ∧ saddleS E₂ m₂ z < 0}

@[simp, grind =] theorem mem_wsBottomAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ wsBottomAdjacentRegion E₁ m₁ E₂ m₂ ↔
      0 < saddleS E₁ m₁ z ∧ saddleU E₁ m₁ z < 0 ∧ saddleS E₂ m₂ z < 0 := by rfl

/-- Top `W^s(E₂)`-adjacent non-circular region `{z | 0 < saddleU E₂ m₂ z ∧
saddleS E₂ m₂ z < 0 ∧ 0 < saddleS E₁ m₁ z}` of `udTrapQuad`. -/
def wsTopAdjacentRegion (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < saddleU E₂ m₂ z ∧ saddleS E₂ m₂ z < 0 ∧ 0 < saddleS E₁ m₁ z}

@[simp, grind =] theorem mem_wsTopAdjacentRegion_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ}
    {m₂ : ℝ} {z : ℝ × ℝ} : z ∈ wsTopAdjacentRegion E₁ m₁ E₂ m₂ ↔
      0 < saddleU E₂ m₂ z ∧ saddleS E₂ m₂ z < 0 ∧ 0 < saddleS E₁ m₁ z := by rfl

private lemma flipY_mem_blue_iff_wsLeft {E₁ E₂ z : ℝ × ℝ} {m₁ m₂ : ℝ} :
    flipY z ∈ blueAdjacentRegion (flipY E₁) m₁ (flipY E₂) m₂ ↔
      z ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_blueAdjacentRegion_iff, mem_wsLeftAdjacentRegion_iff, saddleU_flipY,
    saddleS_flipY]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma neg_mem_wsLeft_iff_wsRight {E₁ E₂ z : ℝ × ℝ} {m₁ m₂ : ℝ} :
    -z ∈ wsLeftAdjacentRegion (-E₂) m₂ (-E₁) m₁ ↔ z ∈ wsRightAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_wsLeftAdjacentRegion_iff, mem_wsRightAdjacentRegion_iff, saddleU_apply,
    saddleS_apply, Prod.fst_neg, Prod.snd_neg]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma swap_mem_wsLeft_iff_wsBottom {E₁ E₂ z : ℝ × ℝ} {m₁ m₂ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) : z.swap ∈ wsLeftAdjacentRegion E₁.swap m₁⁻¹ E₂.swap m₂⁻¹ ↔
      z ∈ wsBottomAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_wsLeftAdjacentRegion_iff, mem_wsBottomAdjacentRegion_iff, saddleU_apply,
    saddleS_apply, Prod.fst_swap, Prod.snd_swap]
  have h1 : z.1 - E₁.1 + m₁⁻¹ * (z.2 - E₁.2) < 0 ↔ z.2 - E₁.2 + m₁ * (z.1 - E₁.1) < 0 := by
    have hmul : z.1 - E₁.1 + m₁⁻¹ * (z.2 - E₁.2) = m₁⁻¹ * (z.2 - E₁.2 + m₁ * (z.1 - E₁.1)) := by
      field_simp [hm₁.ne']; ring
    have hi : 0 < m₁⁻¹ := inv_pos.mpr hm₁
    constructor <;> intro h <;> nlinarith
  have h2 : z.1 - E₁.1 - m₁⁻¹ * (z.2 - E₁.2) < 0 ↔ 0 < z.2 - E₁.2 - m₁ * (z.1 - E₁.1) := by
    have hmul : z.1 - E₁.1 - m₁⁻¹ * (z.2 - E₁.2) = -m₁⁻¹ * (z.2 - E₁.2 - m₁ * (z.1 - E₁.1)) := by
      field_simp [hm₁.ne']; ring
    have hi : 0 < m₁⁻¹ := inv_pos.mpr hm₁
    constructor <;> intro h <;> nlinarith
  have h3 : 0 < z.1 - E₂.1 - m₂⁻¹ * (z.2 - E₂.2) ↔ z.2 - E₂.2 - m₂ * (z.1 - E₂.1) < 0 := by
    have hmul : z.1 - E₂.1 - m₂⁻¹ * (z.2 - E₂.2) = -m₂⁻¹ * (z.2 - E₂.2 - m₂ * (z.1 - E₂.1)) := by
      field_simp [hm₂.ne']; ring
    have hi : 0 < m₂⁻¹ := inv_pos.mpr hm₂
    constructor <;> intro h <;> nlinarith
  tauto

private lemma neg_mem_wsBottom_iff_wsTop {E₁ E₂ z : ℝ × ℝ} {m₁ m₂ : ℝ} :
    -z ∈ wsBottomAdjacentRegion (-E₂) m₂ (-E₁) m₁ ↔ z ∈ wsTopAdjacentRegion E₁ m₁ E₂ m₂ := by
  simp only [mem_wsBottomAdjacentRegion_iff, mem_wsTopAdjacentRegion_iff, saddleU_apply,
    saddleS_apply, Prod.fst_neg, Prod.snd_neg]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma isLeftRightConfig_swap_of_isUpDownConfig {E₁ E₂ : ℝ × ℝ} {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hud : IsUpDownConfig E₁ m₁ E₂ m₂) :
    IsLeftRightConfig E₁.swap m₁⁻¹ E₂.swap m₂⁻¹ := by
  rw [isUpDownConfig_iff] at hud
  rw [isLeftRightConfig_iff, Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap]
  have hmax : max m₁ m₂ * |E₁.1 - E₂.1| =
      (max m₁ m₂) * |E₁.1 - E₂.1| := rfl
  have hinv : min m₁⁻¹ m₂⁻¹ = (max m₁ m₂)⁻¹ := by
    rcases le_total m₁ m₂ with hle | hle
    · rw [max_eq_right hle, min_eq_right (inv_anti₀ hm₁ hle)]
    · rw [max_eq_left hle, min_eq_left (inv_anti₀ hm₂ hle)]
  rw [hinv]
  have hmp : 0 < max m₁ m₂ := lt_max_of_lt_left hm₁
  exact (lt_inv_mul_iff₀ hmp).mpr hud

/-- Nonemptiness of `wsLeftAdjacentRegion` under `IsLeftRightConfig` with `E₁.1 < E₂.1`. -/
theorem wsLeftAdjacentRegion_nonempty {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hlr : IsLeftRightConfig E₁ m₁ E₂ m₂) (hlt : E₁.1 < E₂.1) :
    (wsLeftAdjacentRegion E₁ m₁ E₂ m₂).Nonempty := by
  have hlr' : IsLeftRightConfig (flipY E₁) m₁ (flipY E₂) m₂ := by
    rw [isLeftRightConfig_iff] at hlr ⊢
    simpa only [flipY_apply, show (-E₁.2) - (-E₂.2) = -(E₁.2 - E₂.2) by ring, abs_neg] using hlr
  obtain ⟨w, hw⟩ := blueAdjacentRegion_nonempty hlr' (by simpa [flipY_apply] using hlt)
  exact ⟨flipY w, flipY_mem_blue_iff_wsLeft.mp (by simpa [flipY_flipY] using hw)⟩

/-- Nonemptiness of `wsRightAdjacentRegion` under `IsLeftRightConfig` with `E₁.1 < E₂.1`. -/
theorem wsRightAdjacentRegion_nonempty {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hlr : IsLeftRightConfig E₁ m₁ E₂ m₂) (hlt : E₁.1 < E₂.1) :
    (wsRightAdjacentRegion E₁ m₁ E₂ m₂).Nonempty := by
  have hlr' : IsLeftRightConfig (-E₂) m₂ (-E₁) m₁ := by
    rw [isLeftRightConfig_iff] at hlr ⊢
    have h2 : (-E₂).2 - (-E₁).2 = E₁.2 - E₂.2 := by simp; ring
    have h1 : (-E₂).1 - (-E₁).1 = E₁.1 - E₂.1 := by simp; ring
    rw [h2, h1, min_comm]
    exact hlr
  obtain ⟨w, hw⟩ := wsLeftAdjacentRegion_nonempty hlr' (neg_lt_neg hlt)
  exact ⟨-w, neg_mem_wsLeft_iff_wsRight.mp (by simpa using hw)⟩

/-- Nonemptiness of `wsBottomAdjacentRegion` under `IsUpDownConfig` with `E₁.2 < E₂.2`. -/
theorem wsBottomAdjacentRegion_nonempty {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hud : IsUpDownConfig E₁ m₁ E₂ m₂) (hlt : E₁.2 < E₂.2) :
    (wsBottomAdjacentRegion E₁ m₁ E₂ m₂).Nonempty := by
  obtain ⟨w, hw⟩ := wsLeftAdjacentRegion_nonempty
    (isLeftRightConfig_swap_of_isUpDownConfig hm₁ hm₂ hud) (by simpa using hlt)
  exact ⟨w.swap, (swap_mem_wsLeft_iff_wsBottom hm₁ hm₂).mp (by simpa using hw)⟩

/-- Nonemptiness of `wsTopAdjacentRegion` under `IsUpDownConfig` with `E₁.2 < E₂.2`. -/
theorem wsTopAdjacentRegion_nonempty {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hud : IsUpDownConfig E₁ m₁ E₂ m₂) (hlt : E₁.2 < E₂.2) :
    (wsTopAdjacentRegion E₁ m₁ E₂ m₂).Nonempty := by
  have hud' : IsUpDownConfig (-E₂) m₂ (-E₁) m₁ := by
    rw [isUpDownConfig_iff] at hud ⊢
    have h2 : (-E₂).2 - (-E₁).2 = E₁.2 - E₂.2 := by simp; ring
    have h1 : (-E₂).1 - (-E₁).1 = E₁.1 - E₂.1 := by simp; ring
    rw [h2, h1, max_comm]
    exact hud
  obtain ⟨w, hw⟩ := wsBottomAdjacentRegion_nonempty hm₂ hm₁ hud' (neg_lt_neg hlt)
  exact ⟨-w, neg_mem_wsBottom_iff_wsTop.mp (by simpa using hw)⟩

/-! ### 2. Zero Periodic Switched Loops via `flipTimeRev` Duality -/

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

/-- **Zero Periodic Switched Loops in `wsLeftAdjacentRegion`**: via
`isPeriodicSwitchedLinearLoop_flipTimeRev` duality from `blueAdjacentRegion`, no periodic switched
loop can remain in `wsLeftAdjacentRegion` when `E₁.2 ≤ E₂.2` and `0 < α₁, α₂`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_wsLeftAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hE : E₁.2 ≤ E₂.2) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (wsLeftAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  have hflip := (isPeriodicSwitchedLinearLoop_flipTimeRev hγ).mono (R' :=
    blueAdjacentRegion (flipY E₁) m₁ (flipY E₂) m₂) fun w hw ↦ by
      rw [mem_preimage] at hw
      simpa only [flipY_flipY] using flipY_mem_blue_iff_wsLeft.mpr hw
  exact not_exists_isPeriodicSwitchedLinearLoop_blueAdjacentRegion hα₁ hα₂
    (by simpa only [flipY_apply] using neg_le_neg hE) ⟨τ₁, τ₂, _, hflip⟩

/-- **Zero Periodic Switched Loops in `wsRightAdjacentRegion`** when `E₁.2 ≤ E₂.2`, `0 < α₁, α₂`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_wsRightAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hE : E₁.2 ≤ E₂.2) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (wsRightAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  exact not_exists_isPeriodicSwitchedLinearLoop_wsLeftAdjacentRegion hα₂ hα₁
    (neg_le_neg hE) ⟨τ₂, τ₁, _, (isPeriodicLoop_neg (fun _ ↦ neg_mem_wsLeft_iff_wsRight) hγ).symm⟩

/-- **Zero Periodic Switched Loops in `wsBottomAdjacentRegion`** when `E₁.1 ≤ E₂.1`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_wsBottomAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₁.1 ≤ E₂.1) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (wsBottomAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  exact not_exists_isPeriodicSwitchedLinearLoop_wsLeftAdjacentRegion hβ₁ hβ₂ hE
    ⟨τ₁, τ₂, _, isPeriodicLoop_swap (fun _ ↦ swap_mem_wsLeft_iff_wsBottom hm₁ hm₂) hγ⟩

/-- **Zero Periodic Switched Loops in `wsTopAdjacentRegion`** when `E₁.1 ≤ E₂.1`. -/
theorem not_exists_isPeriodicSwitchedLinearLoop_wsTopAdjacentRegion
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE : E₁.1 ≤ E₂.1) :
    ¬ ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂
      (wsTopAdjacentRegion E₁ m₁ E₂ m₂) τ₁ τ₂ γ := by
  rintro ⟨τ₁, τ₂, γ, hγ⟩
  exact not_exists_isPeriodicSwitchedLinearLoop_wsBottomAdjacentRegion hβ₂ hβ₁ hm₂ hm₁
    (neg_le_neg hE) ⟨τ₂, τ₁, _, (isPeriodicLoop_neg (fun _ ↦ neg_mem_wsBottom_iff_wsTop) hγ).symm⟩

/-! ### 3. Unbounded Divergence and Bounded-Subset Escape -/

private lemma sub_ge_mul_of_hasDerivAt {f : ℝ → ℝ} {c a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d ≥ c, HasDerivAt f d x) : c * (b - a) ≤ f b - f a := by
  let g : ℝ → ℝ := fun x ↦ c * x - f x
  have hgc : ContinuousOn g (Icc a b) := (continuousOn_const.mul continuousOn_id).sub hf
  have hgd : ∀ x ∈ Ioo a b, ∃ d ≥ c, HasDerivAt g (c - d) x := fun x hx ↦ by
    obtain ⟨d, hdc, hfx⟩ := hd x hx
    exact ⟨d, hdc, (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).sub hfx⟩
  have hant : AntitoneOn g (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b) hgc
    (fun x hx ↦ by
      rw [interior_Icc] at hx; obtain ⟨_, _, hg⟩ := hgd x hx
      exact hg.differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; obtain ⟨d, hdc, hg⟩ := hgd x hx; rw [hg.deriv]; linarith)
  have hle := hant ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hle; linarith

private lemma antitone_fst_of_wsLeft {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ}
    {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (hall : ∀ s ≥ 0, γ s ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂) :
    AntitoneOn (fun s ↦ (γ s).1) (Ici 0) := by
  obtain ⟨hτ₁, hτ₂, hcont, hode⟩ := isPeriodicallySwitchedLinearSaddleSol_iff.mp hsol
  let T := τ₁ + τ₂
  have hT_pos : 0 < T := add_pos hτ₁ hτ₂
  have hy_lt : ∀ s ≥ 0, (γ s).2 < E₁.2 := fun s hs ↦ by
    obtain ⟨hu, hss, _⟩ := mem_wsLeftAdjacentRegion_iff.mp (hall s hs)
    simp only [saddleU_apply, saddleS_apply] at hu hss; linarith
  have hxc : ContinuousOn (fun s ↦ (γ s).1) (Ici 0) := continuous_fst.comp_continuousOn hcont
  have hstep1 : ∀ k : ℕ, AntitoneOn (fun s ↦ (γ s).1) (Icc ((k : ℝ) * T) ((k : ℝ) * T + τ₁)) :=
    fun k ↦ antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hxc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
        (mul_nonneg (Nat.cast_nonneg k) hT_pos.le))))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hode k).1 t ht)).congr_deriv (linearSaddleVec_fst _ _ _ _)).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s ↦ (γ s).1) (α₁ * ((γ t).2 - E₁.2)) t :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            ((hode k).1 t ht)).congr_deriv (linearSaddleVec_fst _ _ _ _)
        rw [hd.deriv]
        have hk0 : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT_pos.le
        exact mul_nonpos_of_nonneg_of_nonpos hα₁.le
          (sub_nonpos.mpr (hy_lt t (hk0.trans ht.1.le)).le))
  have hstep2 : ∀ k : ℕ,
      AntitoneOn (fun s ↦ (γ s).1) (Icc ((k : ℝ) * T + τ₁) (((k : ℝ) + 1) * T)) :=
    fun k ↦ antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hxc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
        (by linarith [mul_nonneg (Nat.cast_nonneg k) hT_pos.le]))))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s ↦ (γ s).1) (α₂ * ((γ t).2 - E₂.2)) t :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            ((hode k).2 t (by simpa [T] using ht))).congr_deriv (linearSaddleVec_fst _ _ _ _)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s ↦ (γ s).1) (α₂ * ((γ t).2 - E₂.2)) t :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            ((hode k).2 t (by simpa [T] using ht))).congr_deriv (linearSaddleVec_fst _ _ _ _)
        rw [hd.deriv]
        have hk0 : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT_pos.le
        exact mul_nonpos_of_nonneg_of_nonpos hα₂.le
          (sub_nonpos.mpr ((hy_lt t (by linarith [ht.1])).le.trans hE)))
  have hper : ∀ k : ℕ, AntitoneOn (fun s ↦ (γ s).1) (Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) :=
    fun k a ha b hb hab ↦ by
      rcases le_total a ((k : ℝ) * T + τ₁) with ha1 | ha2 <;>
        rcases le_total b ((k : ℝ) * T + τ₁) with hb1 | hb2
      · exact hstep1 k ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab
      · have h1 := hstep1 k ⟨ha.1, ha1⟩ ⟨by linarith, le_rfl⟩ ha1
        have h2 := hstep2 k ⟨le_rfl, by dsimp [T]; linarith⟩ ⟨hb2, hb.2⟩ hb2
        exact h2.trans h1
      · have heq : a = b := by linarith
        rw [heq]
      · exact hstep2 k ⟨ha2, ha.2⟩ ⟨hb2, hb.2⟩ hab
  have hgrid : ∀ n m : ℕ, n ≤ m → (γ ((m : ℝ) * T)).1 ≤ (γ ((n : ℝ) * T)).1 := by
    intro n m hnm
    induction hnm with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hk : (γ (((m : ℝ) + 1) * T)).1 ≤ (γ ((m : ℝ) * T)).1 :=
        hper m ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      push_cast; exact hk.trans ih
  intro a ha b hb hab
  let ka := Nat.floor (a / T)
  let kb := Nat.floor (b / T)
  have hka_lo : (ka : ℝ) * T ≤ a := (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg ha hT_pos.le))
  have hka_hi : a ≤ ((ka : ℝ) + 1) * T :=
    ((div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one (a / T))).le
  have hkb_lo : (kb : ℝ) * T ≤ b := (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg hb hT_pos.le))
  have hkb_hi : b ≤ ((kb : ℝ) + 1) * T :=
    ((div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one (b / T))).le
  have hkab : ka ≤ kb := Nat.floor_mono (div_le_div_of_nonneg_right hab hT_pos.le)
  rcases eq_or_lt_of_le hkab with heq | hlt
  · rw [heq] at hka_lo hka_hi
    exact hper kb ⟨hka_lo, hka_hi⟩ ⟨hkb_lo, hkb_hi⟩ hab
  · have h1 : (γ (((ka : ℝ) + 1) * T)).1 ≤ (γ a).1 :=
      hper ka ⟨hka_lo, hka_hi⟩ ⟨by linarith, le_rfl⟩ hka_hi
    have h2 : (γ ((kb : ℝ) * T)).1 ≤ (γ (((ka + 1 : ℕ) : ℝ) * T)).1 :=
      hgrid (ka + 1) kb hlt
    have h3 : (γ b).1 ≤ (γ ((kb : ℝ) * T)).1 :=
      hper kb ⟨le_rfl, by linarith⟩ ⟨hkb_lo, hkb_hi⟩ hkb_lo
    push_cast at h2; linarith

private lemma isPeriodicallySwitched_neg {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ) :
    IsPeriodicallySwitchedLinearSaddleSol (-E₁) α₁ β₁ (-E₂) α₂ β₂ τ₁ τ₂ (fun t ↦ -γ t) := by
  obtain ⟨hτ₁, hτ₂, hc, hode⟩ := isPeriodicallySwitchedLinearSaddleSol_iff.mp h
  refine isPeriodicallySwitchedLinearSaddleSol_iff.mpr ⟨hτ₁, hτ₂, hc.neg, fun k ↦ ⟨?_, ?_⟩⟩
  · intro t ht; exact ((hode k).1 t ht).neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring))
  · intro t ht; exact ((hode k).2 t ht).neg.congr_deriv (Prod.ext (by simp; ring) (by simp; ring))

private lemma isPeriodicallySwitched_swap {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ) :
    IsPeriodicallySwitchedLinearSaddleSol E₁.swap β₁ α₁ E₂.swap β₂ α₂ τ₁ τ₂
      (fun t ↦ (γ t).swap) := by
  obtain ⟨hτ₁, hτ₂, hc, hode⟩ := isPeriodicallySwitchedLinearSaddleSol_iff.mp h
  refine isPeriodicallySwitchedLinearSaddleSol_iff.mpr
    ⟨hτ₁, hτ₂, hc.snd.prodMk hc.fst, fun k ↦ ⟨?_, ?_⟩⟩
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

private lemma notMem_inter_bounded_of_or_tendsto {R B : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ}
    (hB : Bornology.IsBounded B)
    (h : (∃ t > 0, γ t ∉ R) ∨ Tendsto (fun t ↦ ‖γ t‖) atTop atTop) :
    ∃ t > 0, γ t ∉ R ∩ B := by
  rcases h with ⟨t, ht, hnot⟩ | htend
  · exact ⟨t, ht, fun hm ↦ hnot hm.1⟩
  · obtain ⟨C, hC⟩ := hB.exists_norm_le
    obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (max C 0) |>.and
      (eventually_gt_atTop (0 : ℝ))).exists
    exact ⟨t, ht.2, fun hm ↦ not_lt.mpr (hC _ hm.2) (lt_of_le_of_lt (le_max_left _ _) ht.1)⟩

/-- **Escape or Unbounded Divergence from `wsLeftAdjacentRegion`**: under `E₁ ≠ E₂` and
`E₁.2 ≤ E₂.2`, any periodically switched linear saddle trajectory starting in
`wsLeftAdjacentRegion` either exits in finite time or satisfies `‖γ t‖ → +∞` (escaping every
bounded subset). -/
theorem exists_notMem_or_tendsto_norm_wsLeftAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂) :
    (∃ t > 0, γ t ∉ wsLeftAdjacentRegion E₁ m₁ E₂ m₂) ∨
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  by_cases hall : ∃ t > 0, γ t ∉ wsLeftAdjacentRegion E₁ m₁ E₂ m₂
  · exact Or.inl hall
  push Not at hall
  refine Or.inr ?_
  have hall' : ∀ s ≥ 0, γ s ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂ := fun s hs ↦
    (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ h0) (hall s)
  have hy_lt : ∀ s ≥ 0, (γ s).2 < E₁.2 := fun s hs ↦ by
    obtain ⟨hu, hss, _⟩ := mem_wsLeftAdjacentRegion_iff.mp (hall' s hs)
    simp only [saddleU_apply, saddleS_apply] at hu hss; linarith
  have hx_anti := antitone_fst_of_wsLeft hα₁ hα₂ hE hsol hall'
  obtain ⟨hτ₁, hτ₂, hcont, hode⟩ := isPeriodicallySwitchedLinearSaddleSol_iff.mp hsol
  have hxc : ContinuousOn (fun s ↦ (γ s).1) (Ici 0) := continuous_fst.comp_continuousOn hcont
  have hyc : ContinuousOn (fun s ↦ (γ s).2) (Ici 0) := continuous_snd.comp_continuousOn hcont
  let T := τ₁ + τ₂
  have hT_pos : 0 < T := add_pos hτ₁ hτ₂
  have hx_lt : ∃ t₀ ≥ 0, (γ t₀).1 < E₁.1 := by
    by_contra hx_ge; push Not at hx_ge
    rcases lt_trichotomy E₁.1 E₂.1 with hlt | heq | hgt
    · let δ := m₁ * (E₂.1 - E₁.1) / (m₁ + m₂)
      have hδ_pos : 0 < δ := div_pos (mul_pos hm₁ (sub_pos.mpr hlt)) (add_pos hm₁ hm₂)
      have hδ : ∀ s ≥ 0, δ ≤ E₂.1 - (γ s).1 := fun s hs ↦ by
        obtain ⟨hu₁, _, hs₂⟩ := mem_wsLeftAdjacentRegion_iff.mp (hall' s hs)
        simp only [saddleU_apply, saddleS_apply] at hu₁ hs₂
        exact (div_le_iff₀ (add_pos hm₁ hm₂)).mpr (by nlinarith)
      have hstep : ∀ k : ℕ, (γ (((k : ℝ) + 1) * T)).1 ≤
          (γ ((k : ℝ) * T)).1 - α₂ * β₂ * δ * (τ₂ / 2) * (τ₂ / 2) := fun k ↦ by
        have hk0 : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT_pos.le
        have hkm : 0 ≤ (k : ℝ) * T + τ₁ + τ₂ / 2 := by positivity
        have hke : (k : ℝ) * T + τ₁ + τ₂ / 2 ≤ ((k : ℝ) + 1) * T := by dsimp [T]; linarith
        have hx1 : (γ ((k : ℝ) * T + τ₁ + τ₂ / 2)).1 ≤ (γ ((k : ℝ) * T)).1 :=
          hx_anti hk0 hkm (by linarith)
        have hy_drop : ∀ t ∈ Icc ((k : ℝ) * T + τ₁ + τ₂ / 2) (((k : ℝ) + 1) * T),
            (γ t).2 ≤ E₁.2 - β₂ * δ * (τ₂ / 2) := fun t ht ↦ by
          have hle_t : (k : ℝ) * T + τ₁ ≤ t := by linarith [ht.1]
          have hlb := sub_ge_mul_of_hasDerivAt (f := fun s ↦ -(γ s).2) (c := β₂ * δ) hle_t
            ((hyc.neg).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))
            fun s hs ↦ by
              have hd : HasDerivAt (fun u ↦ -(γ u).2) (-(β₂ * ((γ s).1 - E₂.1))) s :=
                (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
                  ((hode k).2 s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)).neg).congr_deriv
                  (by simp [linearSaddleVec_snd])
              have hsδ := hδ s (by linarith [hs.1])
              exact ⟨-(β₂ * ((γ s).1 - E₂.1)), by nlinarith, hd⟩
          have hy_mid := hy_lt ((k : ℝ) * T + τ₁) (by linarith)
          have hdt : β₂ * δ * (τ₂ / 2) ≤ β₂ * δ * (t - ((k : ℝ) * T + τ₁)) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_pos hβ₂ hδ_pos).le
          linarith
        have hlb₂ := sub_ge_mul_of_hasDerivAt (f := fun s ↦ -(γ s).1)
          (c := α₂ * (β₂ * δ * (τ₂ / 2))) hke
          ((hxc.neg).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))
          fun t ht ↦ by
            have hd : HasDerivAt (fun s ↦ -(γ s).1) (-(α₂ * ((γ t).2 - E₂.2))) t :=
              (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
                ((hode k).2 t ⟨by linarith [ht.1], ht.2⟩)).neg).congr_deriv
                (by simp [linearSaddleVec_fst])
            have hyt := hy_drop t ⟨ht.1.le, ht.2.le⟩
            exact ⟨-(α₂ * ((γ t).2 - E₂.2)), by nlinarith, hd⟩
        have hsub : ((k : ℝ) + 1) * T - ((k : ℝ) * T + τ₁ + τ₂ / 2) = τ₂ / 2 := by
          dsimp [T]; ring
        rw [hsub] at hlb₂; linarith
      have hind : ∀ k : ℕ, (γ ((k : ℝ) * T)).1 ≤
          (γ 0).1 - (k : ℝ) * (α₂ * β₂ * δ * (τ₂ / 2) * (τ₂ / 2)) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => push_cast; linarith [hstep k]
      have hr : 0 < α₂ * β₂ * δ * (τ₂ / 2) * (τ₂ / 2) := by positivity
      obtain ⟨k, hk⟩ := exists_nat_gt (((γ 0).1 - E₁.1) / (α₂ * β₂ * δ * (τ₂ / 2) * (τ₂ / 2)))
      have hk1 := (div_lt_iff₀ hr).mp hk
      linarith [hind k, hx_ge ((k : ℝ) * T) (mul_nonneg (Nat.cast_nonneg k) hT_pos.le)]
    · have hyE : E₁.2 < E₂.2 := lt_of_le_of_ne hE fun hy ↦ hne (Prod.ext heq hy)
      have hstep : ∀ k : ℕ, (γ (((k : ℝ) + 1) * T)).1 ≤
          (γ ((k : ℝ) * T)).1 - α₂ * (E₂.2 - E₁.2) * τ₂ := fun k ↦ by
        have hk0 : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT_pos.le
        have hkm : 0 ≤ (k : ℝ) * T + τ₁ := by positivity
        have hke : (k : ℝ) * T + τ₁ ≤ ((k : ℝ) + 1) * T := by dsimp [T]; linarith
        have hx1 : (γ ((k : ℝ) * T + τ₁)).1 ≤ (γ ((k : ℝ) * T)).1 :=
          hx_anti hk0 hkm (by linarith)
        have hlb₂ := sub_ge_mul_of_hasDerivAt (f := fun s ↦ -(γ s).1)
          (c := α₂ * (E₂.2 - E₁.2)) hke
          ((hxc.neg).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))
          fun t ht ↦ by
            have hd : HasDerivAt (fun s ↦ -(γ s).1) (-(α₂ * ((γ t).2 - E₂.2))) t :=
              (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
                ((hode k).2 t (by simpa [T] using ht))).neg).congr_deriv
                (by simp [linearSaddleVec_fst])
            have hyt := hy_lt t (by linarith [ht.1])
            exact ⟨-(α₂ * ((γ t).2 - E₂.2)), by nlinarith, hd⟩
        have hsub : ((k : ℝ) + 1) * T - ((k : ℝ) * T + τ₁) = τ₂ := by dsimp [T]; ring
        rw [hsub] at hlb₂; linarith
      have hind : ∀ k : ℕ, (γ ((k : ℝ) * T)).1 ≤
          (γ 0).1 - (k : ℝ) * (α₂ * (E₂.2 - E₁.2) * τ₂) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => push_cast; linarith [hstep k]
      have hr : 0 < α₂ * (E₂.2 - E₁.2) * τ₂ := mul_pos (mul_pos hα₂ (sub_pos.mpr hyE)) hτ₂
      obtain ⟨k, hk⟩ := exists_nat_gt (((γ 0).1 - E₁.1) / (α₂ * (E₂.2 - E₁.2) * τ₂))
      have hk1 := (div_lt_iff₀ hr).mp hk
      linarith [hind k, hx_ge ((k : ℝ) * T) (mul_nonneg (Nat.cast_nonneg k) hT_pos.le)]
    · have hstep : ∀ k : ℕ, (γ ((k : ℝ) * T)).2 + β₂ * (E₁.1 - E₂.1) * τ₂ ≤
          (γ (((k : ℝ) + 1) * T)).2 := fun k ↦ by
        have hk0 : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT_pos.le
        have hlb₁ := sub_ge_mul_of_hasDerivAt (f := fun s ↦ (γ s).2) (c := 0)
          (by linarith : (k : ℝ) * T ≤ (k : ℝ) * T + τ₁)
          (hyc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hk0))) fun t ht ↦ by
            have hd : HasDerivAt (fun s ↦ (γ s).2) (β₁ * ((γ t).1 - E₁.1)) t :=
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
                ((hode k).1 t ht)).congr_deriv (linearSaddleVec_snd _ _ _ _)
            exact ⟨β₁ * ((γ t).1 - E₁.1),
              mul_nonneg hβ₁.le (sub_nonneg.mpr (hx_ge t (by linarith [ht.1]))), hd⟩
        have hke : (k : ℝ) * T + τ₁ ≤ ((k : ℝ) + 1) * T := by dsimp [T]; linarith
        have hlb₂ := sub_ge_mul_of_hasDerivAt (f := fun s ↦ (γ s).2)
          (c := β₂ * (E₁.1 - E₂.1)) hke
          (hyc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))
          fun t ht ↦ by
            have hd : HasDerivAt (fun s ↦ (γ s).2) (β₂ * ((γ t).1 - E₂.1)) t :=
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
                ((hode k).2 t (by simpa [T] using ht))).congr_deriv (linearSaddleVec_snd _ _ _ _)
            have hxt := hx_ge t (by linarith [ht.1])
            exact ⟨β₂ * ((γ t).1 - E₂.1), by nlinarith, hd⟩
        have hsub : ((k : ℝ) + 1) * T - ((k : ℝ) * T + τ₁) = τ₂ := by dsimp [T]; ring
        rw [hsub] at hlb₂; linarith
      have hind : ∀ k : ℕ, (γ 0).2 + (k : ℝ) * (β₂ * (E₁.1 - E₂.1) * τ₂) ≤
          (γ ((k : ℝ) * T)).2 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => push_cast; linarith [hstep k]
      have hr : 0 < β₂ * (E₁.1 - E₂.1) * τ₂ := mul_pos (mul_pos hβ₂ (sub_pos.mpr hgt)) hτ₂
      obtain ⟨k, hk⟩ := exists_nat_gt ((E₁.2 - (γ 0).2) / (β₂ * (E₁.1 - E₂.1) * τ₂))
      have hk1 := (div_lt_iff₀ hr).mp hk
      linarith [hind k, hy_lt ((k : ℝ) * T) (mul_nonneg (Nat.cast_nonneg k) hT_pos.le)]
  obtain ⟨t₀, ht₀, hxt₀⟩ := hx_lt
  let c := min α₁ α₂ * (m₁ * (E₁.1 - (γ t₀).1))
  have hc_pos : 0 < c := mul_pos (lt_min hα₁ hα₂) (mul_pos hm₁ (sub_pos.mpr hxt₀))
  have hmδ : 0 < m₁ * (E₁.1 - (γ t₀).1) := mul_pos hm₁ (sub_pos.mpr hxt₀)
  have hper_drop : ∀ k : ℕ, t₀ ≤ (k : ℝ) * T →
      c * T ≤ (γ ((k : ℝ) * T)).1 - (γ (((k : ℝ) + 1) * T)).1 := fun k hk ↦ by
    have hk1 : (k : ℝ) * T ≤ (k : ℝ) * T + τ₁ := by linarith
    have hk2 : (k : ℝ) * T + τ₁ ≤ ((k : ℝ) + 1) * T := by dsimp [T]; linarith
    have hlb₁ := sub_ge_mul_of_hasDerivAt (f := fun s ↦ -(γ s).1) (c := c) hk1
      ((hxc.neg).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ht₀.trans hk))))
      fun s hs ↦ by
        have hs₀ : 0 ≤ s := ht₀.trans (hk.trans hs.1.le)
        have hs₁ := (mem_wsLeftAdjacentRegion_iff.mp (hall' s hs₀)).2.1
        simp only [saddleS_apply] at hs₁
        have hxle : (γ s).1 ≤ (γ t₀).1 := hx_anti ht₀ hs₀ (hk.trans hs.1.le)
        have hd : HasDerivAt (fun u ↦ -(γ u).1) (-(α₁ * ((γ s).2 - E₁.2))) s :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            ((hode k).1 s hs)).neg).congr_deriv (by simp [linearSaddleVec_fst])
        have hdy : (γ s).2 - E₁.2 ≤ -(m₁ * (E₁.1 - (γ t₀).1)) := by nlinarith [hm₁, hs₁, hxle]
        have hmul : α₁ * (m₁ * (E₁.1 - (γ t₀).1)) ≤ -(α₁ * ((γ s).2 - E₁.2)) := by
          nlinarith [hα₁, hdy]
        have hma : c ≤ α₁ * (m₁ * (E₁.1 - (γ t₀).1)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hmδ.le
        exact ⟨-(α₁ * ((γ s).2 - E₁.2)), hma.trans hmul, hd⟩
    have hlb₂ := sub_ge_mul_of_hasDerivAt (f := fun s ↦ -(γ s).1) (c := c) hk2
      ((hxc.neg).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))
      fun s hs ↦ by
        have hs₀ : 0 ≤ s := by linarith [hs.1]
        have hst₀ : t₀ ≤ s := by linarith [hs.1]
        have hs₁ := (mem_wsLeftAdjacentRegion_iff.mp (hall' s hs₀)).2.1
        simp only [saddleS_apply] at hs₁
        have hxle : (γ s).1 ≤ (γ t₀).1 := hx_anti ht₀ hs₀ hst₀
        have hd : HasDerivAt (fun u ↦ -(γ u).1) (-(α₂ * ((γ s).2 - E₂.2))) s :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            ((hode k).2 s (by simpa [T] using hs))).neg).congr_deriv
            (by simp [linearSaddleVec_fst])
        have hdy : (γ s).2 - E₂.2 ≤ -(m₁ * (E₁.1 - (γ t₀).1)) := by
          nlinarith [hm₁, hs₁, hxle, hE]
        have hmul : α₂ * (m₁ * (E₁.1 - (γ t₀).1)) ≤ -(α₂ * ((γ s).2 - E₂.2)) := by
          nlinarith [hα₂, hdy]
        have hma : c ≤ α₂ * (m₁ * (E₁.1 - (γ t₀).1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hmδ.le
        exact ⟨-(α₂ * ((γ s).2 - E₂.2)), hma.trans hmul, hd⟩
    have hsum : c * (((k : ℝ) * T + τ₁) - (k : ℝ) * T) +
        c * (((k : ℝ) + 1) * T - ((k : ℝ) * T + τ₁)) = c * T := by dsimp [T]; ring
    linarith
  let K₀ := Nat.floor (t₀ / T) + 1
  have hK₀ : t₀ ≤ (K₀ : ℝ) * T := by
    have := (div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one (t₀ / T))
    push_cast [K₀]; exact this.le
  have hgrid : ∀ n : ℕ, (γ (((K₀ + n : ℕ) : ℝ) * T)).1 ≤
      (γ ((K₀ : ℝ) * T)).1 - (n : ℝ) * (c * T) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := hper_drop (K₀ + n) (hK₀.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right K₀ n) hT_pos.le))
      have hcast : ((K₀ + (n + 1) : ℕ) : ℝ) * T = (((K₀ + n : ℕ) : ℝ) + 1) * T := by
        push_cast; ring
      rw [hcast]
      push_cast at hk ih ⊢
      linarith
  have hbound : ∀ t ≥ (K₀ : ℝ) * T,
      ((t / T - (K₀ : ℝ) - 1) * (c * T) - (γ ((K₀ : ℝ) * T)).1) ≤ ‖γ t‖ := fun t ht ↦ by
    let n := Nat.floor (t / T) - K₀
    have hn_le : ((K₀ + n : ℕ) : ℝ) * T ≤ t := by
      have hle : K₀ ≤ Nat.floor (t / T) :=
        Nat.le_floor ((le_div_iff₀ hT_pos).mpr ht)
      rw [Nat.add_sub_of_le hle]
      exact (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg (ht₀.trans (hK₀.trans ht)) hT_pos.le))
    have hxn := hx_anti (mul_nonneg (Nat.cast_nonneg (K₀ + n)) hT_pos.le)
      (ht₀.trans (hK₀.trans ht)) hn_le
    have hgn := hgrid n
    have hn_lo : t / T - (K₀ : ℝ) - 1 ≤ (n : ℝ) := by
      have hle : K₀ ≤ Nat.floor (t / T) := Nat.le_floor ((le_div_iff₀ hT_pos).mpr ht)
      have h1 : t / T - 1 < (Nat.floor (t / T) : ℝ) := by
        linarith [Nat.lt_floor_add_one (t / T)]
      have h2 : (n : ℝ) = (Nat.floor (t / T) : ℝ) - (K₀ : ℝ) := by
        rw [Nat.cast_sub hle]
      linarith
    have hmul : (t / T - (K₀ : ℝ) - 1) * (c * T) ≤ (n : ℝ) * (c * T) :=
      mul_le_mul_of_nonneg_right hn_lo (mul_pos hc_pos hT_pos).le
    have hnorm : -(γ t).1 ≤ ‖γ t‖ :=
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le (γ t)))
    linarith
  have h1 : Tendsto (fun t : ℝ ↦ t / T + (-((K₀ : ℝ) + 1))) atTop atTop :=
    (tendsto_id.atTop_div_const hT_pos).atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun t : ℝ ↦ (c * T) * (t / T + (-((K₀ : ℝ) + 1))) +
      (-(γ ((K₀ : ℝ) * T)).1)) atTop atTop :=
    (h1.const_mul_atTop (mul_pos hc_pos hT_pos)).atTop_add tendsto_const_nhds
  have htend : Tendsto (fun t ↦ (t / T - (K₀ : ℝ) - 1) * (c * T) - (γ ((K₀ : ℝ) * T)).1)
      atTop atTop := h2.congr fun t ↦ by ring
  exact tendsto_atTop_mono' atTop
    (eventually_ge_atTop ((K₀ : ℝ) * T) |>.mono fun t ht ↦ hbound t ht) htend

private lemma hasDerivAt_shift_right {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (s τ₂ : ℝ)
    (hd : HasDerivAt γ v (s + τ₂)) : HasDerivAt (fun u ↦ γ (u + τ₂)) v s := by
  rw [hasDerivAt_iff_tendsto] at hd ⊢
  have ht : Filter.Tendsto (fun u : ℝ ↦ u + τ₂) (𝓝 s) (𝓝 (s + τ₂)) :=
    (continuous_id.add continuous_const).tendsto s
  exact (hd.comp ht).congr fun u ↦ by
    have hsub : u + τ₂ - (s + τ₂) = u - s := by ring
    simp [hsub]

private lemma wsLeft_phaseTwoFirst {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ}
    {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₂ α₂ β₂ E₁ α₁ β₁ τ₂ τ₁ γ)
    (_h0 : γ 0 ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂) :
    (∃ t > 0, γ t ∉ wsLeftAdjacentRegion E₁ m₁ E₂ m₂) ∨
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  obtain ⟨hτ₂, hτ₁, hcont, hode⟩ := isPeriodicallySwitchedLinearSaddleSol_iff.mp hsol
  by_cases hτ₂_mem : γ τ₂ ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂
  · have hshift : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂
        (fun s ↦ γ (s + τ₂)) := by
      refine isPeriodicallySwitchedLinearSaddleSol_iff.mpr ⟨hτ₁, hτ₂,
        hcont.comp (continuous_id.add continuous_const).continuousOn
          (fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith), fun k ↦ ⟨?_, ?_⟩⟩
      · intro s hs
        exact hasDerivAt_shift_right s τ₂
          ((hode k).2 (s + τ₂) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      · intro s hs
        exact hasDerivAt_shift_right s τ₂ ((hode (k + 1)).1 (s + τ₂)
          (by push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    have hrec :=
      exists_notMem_or_tendsto_norm_wsLeftAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
        hα₁ hβ₁ hα₂ hβ₂ hm₁ hm₂ hne hE hshift (by simpa using hτ₂_mem)
    rcases hrec with ⟨s, hs, hnot⟩ | htend
    · exact Or.inl ⟨s + τ₂, by linarith, by simpa using hnot⟩
    · refine Or.inr ?_
      have hcomp := htend.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -τ₂)))
      exact hcomp.congr fun t ↦ by simp
  · exact Or.inl ⟨τ₂, hτ₂, hτ₂_mem⟩

/-- **Escape or Unbounded Divergence from `wsRightAdjacentRegion`** under `E₁ ≠ E₂`,
`E₁.2 ≤ E₂.2`. -/
theorem exists_notMem_or_tendsto_norm_wsRightAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsRightAdjacentRegion E₁ m₁ E₂ m₂) :
    (∃ t > 0, γ t ∉ wsRightAdjacentRegion E₁ m₁ E₂ m₂) ∨
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  rcases wsLeft_phaseTwoFirst hα₂ hβ₂ hα₁ hβ₁ hm₂ hm₁ (neg_inj.ne.mpr hne.symm) (neg_le_neg hE)
      (isPeriodicallySwitched_neg hsol) (neg_mem_wsLeft_iff_wsRight.mpr h0) with
    ⟨t, ht, hnot⟩ | htend
  · exact Or.inl ⟨t, ht, fun hm ↦ hnot (neg_mem_wsLeft_iff_wsRight.mpr hm)⟩
  · exact Or.inr (by simpa [norm_neg] using htend)

/-- **Escape or Unbounded Divergence from `wsBottomAdjacentRegion`** under `E₁ ≠ E₂`,
`E₁.1 ≤ E₂.1`. -/
theorem
  exists_notMem_or_tendsto_norm_wsBottomAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.1 ≤ E₂.1)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsBottomAdjacentRegion E₁ m₁ E₂ m₂) :
    (∃ t > 0, γ t ∉ wsBottomAdjacentRegion E₁ m₁ E₂ m₂) ∨
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  rcases exists_notMem_or_tendsto_norm_wsLeftAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
      hβ₁ hα₁ hβ₂ hα₂ (inv_pos.mpr hm₁) (inv_pos.mpr hm₂) (Prod.swap_inj.ne.mpr hne)
      (by simpa using hE) (isPeriodicallySwitched_swap hsol)
      ((swap_mem_wsLeft_iff_wsBottom hm₁ hm₂).mpr h0) with ⟨t, ht, hnot⟩ | htend
  · exact Or.inl ⟨t, ht, fun hm ↦ hnot ((swap_mem_wsLeft_iff_wsBottom hm₁ hm₂).mpr hm)⟩
  · exact Or.inr (by simpa [Prod.norm_def, max_comm] using htend)

/-- **Escape or Unbounded Divergence from `wsTopAdjacentRegion`** under `E₁ ≠ E₂`,
`E₁.1 ≤ E₂.1`. -/
theorem exists_notMem_or_tendsto_norm_wsTopAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.1 ≤ E₂.1)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsTopAdjacentRegion E₁ m₁ E₂ m₂) :
    (∃ t > 0, γ t ∉ wsTopAdjacentRegion E₁ m₁ E₂ m₂) ∨
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  have hnot_swap :=
    exists_notMem_or_tendsto_norm_wsRightAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
      hβ₁ hα₁ hβ₂ hα₂ (inv_pos.mpr hm₁) (inv_pos.mpr hm₂) (Prod.swap_inj.ne.mpr hne)
      (by simpa using hE) (isPeriodicallySwitched_swap hsol)
  rcases hnot_swap (by
      rw [← neg_mem_wsBottom_iff_wsTop] at h0
      have hs := (swap_mem_wsLeft_iff_wsBottom hm₂ hm₁).mpr h0
      simpa only [Prod.swap_neg] using neg_mem_wsLeft_iff_wsRight.mp (by simpa using hs)) with
    ⟨t, ht, hnot⟩ | htend
  · exact Or.inl ⟨t, ht, fun hm ↦ hnot (by
      rw [← neg_mem_wsBottom_iff_wsTop] at hm
      have hs := (swap_mem_wsLeft_iff_wsBottom hm₂ hm₁).mpr hm
      simpa only [Prod.swap_neg] using neg_mem_wsLeft_iff_wsRight.mp (by simpa using hs))⟩
  · exact Or.inr (by simpa [Prod.norm_def, max_comm] using htend)

/-- Bounded-subset escape from `wsLeftAdjacentRegion` (e.g. escaping `[0, 1]²`). -/
theorem exists_notMem_inter_bounded_wsLeftAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    {B : Set (ℝ × ℝ)} (hB : Bornology.IsBounded B)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsLeftAdjacentRegion E₁ m₁ E₂ m₂) :
    ∃ t > 0, γ t ∉ wsLeftAdjacentRegion E₁ m₁ E₂ m₂ ∩ B :=
  notMem_inter_bounded_of_or_tendsto hB
    (exists_notMem_or_tendsto_norm_wsLeftAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
      hα₁ hβ₁ hα₂ hβ₂ hm₁ hm₂ hne hE hsol h0)

/-- Bounded-subset escape from `wsRightAdjacentRegion`. -/
theorem exists_notMem_inter_bounded_wsRightAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    {B : Set (ℝ × ℝ)} (hB : Bornology.IsBounded B)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.2 ≤ E₂.2)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsRightAdjacentRegion E₁ m₁ E₂ m₂) :
    ∃ t > 0, γ t ∉ wsRightAdjacentRegion E₁ m₁ E₂ m₂ ∩ B :=
  notMem_inter_bounded_of_or_tendsto hB
    (exists_notMem_or_tendsto_norm_wsRightAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
      hα₁ hβ₁ hα₂ hβ₂ hm₁ hm₂ hne hE hsol h0)

/-- Bounded-subset escape from `wsBottomAdjacentRegion`. -/
theorem exists_notMem_inter_bounded_wsBottomAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    {B : Set (ℝ × ℝ)} (hB : Bornology.IsBounded B)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.1 ≤ E₂.1)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsBottomAdjacentRegion E₁ m₁ E₂ m₂) :
    ∃ t > 0, γ t ∉ wsBottomAdjacentRegion E₁ m₁ E₂ m₂ ∩ B :=
  notMem_inter_bounded_of_or_tendsto hB
    (exists_notMem_or_tendsto_norm_wsBottomAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
      hα₁ hβ₁ hα₂ hβ₂ hm₁ hm₂ hne hE hsol h0)

/-- Bounded-subset escape from `wsTopAdjacentRegion`. -/
theorem exists_notMem_inter_bounded_wsTopAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
    {E₁ : ℝ × ℝ} {α₁ β₁ m₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ m₂ τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    {B : Set (ℝ × ℝ)} (hB : Bornology.IsBounded B)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : E₁ ≠ E₂) (hE : E₁.1 ≤ E₂.1)
    (hsol : IsPeriodicallySwitchedLinearSaddleSol E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ γ)
    (h0 : γ 0 ∈ wsTopAdjacentRegion E₁ m₁ E₂ m₂) :
    ∃ t > 0, γ t ∉ wsTopAdjacentRegion E₁ m₁ E₂ m₂ ∩ B :=
  notMem_inter_bounded_of_or_tendsto hB
    (exists_notMem_or_tendsto_norm_wsTopAdjacentRegion_of_isPeriodicallySwitchedLinearSaddleSol
      hα₁ hβ₁ hα₂ hβ₂ hm₁ hm₂ hne hE hsol h0)

/-- **Unbounded Linear Flow Witness in `wsLeftAdjacentRegion`**: unlike the `W^u`-adjacent
regions, finite-time exit from the unbounded linearized `W^s`-adjacent strip itself is false. The
trajectory `γ t = linearSaddleFlow (0, 0) 1 1 t (-1, -2)` is an `IsPiecewiseLinearSaddleSol` for
`((0, 0), 1, 1)` and `((2, 0), 1, 1)` that remains inside `wsLeftAdjacentRegion (0, 0) 1 (2, 0) 1`
for all `t ≥ 0` while diverging with `‖γ t‖ → +∞` (escaping every bounded set). -/
theorem linearSaddleFlow_wsLeftAdjacentRegion_unbounded_witness :
    let γ : ℝ → ℝ × ℝ := fun t ↦ linearSaddleFlow (0, 0) 1 1 t (-1, -2)
    IsPiecewiseLinearSaddleSol (0, 0) 1 1 (2, 0) 1 1 ∅ γ ∧
      (∀ t ≥ 0, γ t ∈ wsLeftAdjacentRegion (0, 0) 1 (2, 0) 1) ∧
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  intro γ
  refine ⟨isPiecewiseLinearSaddleSol_iff.mpr
      ⟨(continuous_linearSaddleFlow (0, 0) 1 1).comp
        (continuous_id.prodMk continuous_const) |>.continuousOn,
      fun _ _ ↦ by simp, fun t _ _ ↦
        Or.inl (hasDerivAt_linearSaddleFlow zero_lt_one zero_lt_one _ t)⟩,
    fun t ht ↦ ?_, ?_⟩
  · have hS := saddleS_linearSaddleFlow (E := (0, 0)) zero_lt_one zero_lt_one t (-1, -2)
    have hU := saddleU_linearSaddleFlow (E := (0, 0)) zero_lt_one zero_lt_one t (-1, -2)
    have hm1 : eigSlope 1 1 = 1 := by simp [eigSlope_apply]
    rw [hm1] at hS hU
    have hS0 : saddleS (0, 0) 1 (-1, -2) = -1 := by simp; norm_num
    have hU0 : saddleU (0, 0) 1 (-1, -2) = -3 := by simp; norm_num
    rw [hS0] at hS; rw [hU0] at hU
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [mem_wsLeftAdjacentRegion_iff]
    dsimp only [γ]
    have hS2 : saddleS (2, 0) 1 (linearSaddleFlow (0, 0) 1 1 t (-1, -2)) =
        saddleS (0, 0) 1 (linearSaddleFlow (0, 0) 1 1 t (-1, -2)) + 2 := by simp; ring
    rw [hS2, show Real.sqrt (1 * 1) = (1 : ℝ) by norm_num] at *
    rw [neg_one_mul] at hS
    rw [one_mul] at hU
    exact ⟨by linarith, by linarith [Real.exp_pos (-t)], by linarith [Real.exp_pos (-t)]⟩
  · have hU := saddleU_linearSaddleFlow (E := (0, 0)) zero_lt_one zero_lt_one
    have hm1 : eigSlope 1 1 = 1 := by simp [eigSlope_apply]
    have hbound : ∀ t ≥ 0, 3 / 2 * Real.exp t - 1 ≤ ‖γ t‖ := fun t ht ↦ by
      dsimp only [γ]
      have hu := hU t (-1, -2)
      have hs := saddleS_linearSaddleFlow (E := (0, 0)) zero_lt_one zero_lt_one t (-1, -2)
      rw [hm1] at hu hs
      simp only [saddleU_apply, saddleS_apply, sub_zero, one_mul, Real.sqrt_one, mul_one] at hu hs
      rw [neg_one_mul] at hs
      have hle : -(linearSaddleFlow (0, 0) 1 1 t (-1, -2)).1 ≤
          ‖linearSaddleFlow (0, 0) 1 1 t (-1, -2)‖ :=
        (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le _))
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun t ht ↦ hbound t ht)
      ((Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)

end Papers.arxiv_2208_13306
