module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Meijer, Tillmann Miltzow, "Sometimes
   Two Irrational Guards are Needed", arXiv:2212.01211, https://arxiv.org/abs/2212.01211, DOI:
   https://doi.org/10.46298/dmtcs.11563. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01211.Polygon

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Guardability of the 26-Vertex Polygon (Sections 1.1 and 5.2)

Proves the sufficiency direction for the optimal irrational 2-guard set `{guardL, guardT}`
(`main.tex:586–605`) and constructs an explicit 3-guard rational set showing that the optimal
rational guard count is 3 (`main.tex:234–237`, yielding the `3/2` grid-approximation lower bound
when combined with `Uniqueness.lean`).

## Main definitions

* `coreSet`, `pocketT1`, `pocketT2`, `pocketQ1`, `pocketQ2`, `pocketT3`, `pocketQ3`, `pocketT4`:
  the eight convex pieces covering `polygonRegion repairedPolygon`.
* `ratGuard1`, `ratGuard2`, `ratGuard3`: explicit rational guards `(1/2, 17/2)`, `(67/10, 1)`,
  and `(5, 5)`.

## Main results

* `isGuardSet_repairedPolygon_guardL_guardT`: `{guardL, guardT}` guards `repairedPolygon`.
* `isGuardSet_repairedPolygon_three_rational_guards`: `{ratGuard1, ratGuard2, ratGuard3}` guards
  `repairedPolygon` with rational coordinates.
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-! ### Convex decomposition of `polygonRegion repairedPolygon` into 8 convex pieces -/

/-- The central square core `[0, 10] × [0, 10]`. -/
def coreSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 10 ∧ 0 ≤ p 1 ∧ p 1 ≤ 10}

/-- Upper-left triangular pocket `T₁ = conv(v₂, v₃, v₄)`. -/
def pocketT1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 2 ≤ p 0 ∧ p 0 ≤ 5 / 2 ∧ 10 ≤ p 1 ∧ p 1 ≤ p 0 + 8}

/-- Middle-left triangular pocket `T₂ = conv(v₂₄, v₂₅, v₂₆)`. -/
def pocketT2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -1 / 2 ≤ p 0 ∧ p 0 ≤ 0 ∧ p 0 + 8 ≤ p 1 ∧ p 1 ≤ 8 / 5 * p 0 + 83 / 10}

/-- Top quadrilateral pocket `Q₁ = conv(v₅, v₆, v₇, v₈)`. -/
def pocketQ1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 4 ≤ p 0 ∧ p 0 ≤ 6 ∧ 10 ≤ p 1 ∧ p 1 ≤ topWallY (p 0)}

/-- Right quadrilateral pocket `Q₂` below `y = 6`. -/
def pocketQ2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 10 ≤ p 0 ∧ p 0 ≤ 12 ∧ 4 ≤ p 1 ∧ p 1 ≤ 6 ∧ rightWallY (p 0) ≤ p 1}

/-- Upper-right triangular pocket `T₃ = conv(v₁₁, v₁₂, (12, 6))`. -/
def pocketT3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 117 / 10 ≤ p 0 ∧ p 0 ≤ 12 ∧ 6 ≤ p 1 ∧ p 1 ≤ p 0 - 57 / 10}

/-- Bottom convex pentagon pocket `Q₃ = conv(v₁₇, v₁₈, v₁₉, v₂₀, v₂₂)`. -/
def pocketQ3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 4 ≤ p 0 ∧ p 0 ≤ 6 ∧ p 1 ≤ 0 ∧ bottomWallY (p 0) ≤ p 1 ∧
    botPocketDiagY (p 0) ≤ p 1 ∧ (-137 / 33 : ℝ) * (p 0 - 4) ≤ p 1}

/-- Bottom-left triangular pocket `T₄ = conv(v₂₀, v₂₁, v₂₂)`. -/
def pocketT4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 4 ≤ p 0 ∧ p 0 ≤ 433 / 100 ∧ p 0 - 57 / 10 ≤ p 1 ∧ p 1 ≤ (-137 / 33 : ℝ) * (p 0 - 4)}

/-- Membership characterization for `coreSet`. -/
theorem mem_coreSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ coreSet ↔ 0 ≤ p 0 ∧ p 0 ≤ 10 ∧ 0 ≤ p 1 ∧ p 1 ≤ 10 := Iff.rfl

/-- Membership characterization for `pocketT1`. -/
theorem mem_pocketT1_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketT1 ↔ 2 ≤ p 0 ∧ p 0 ≤ 5 / 2 ∧ 10 ≤ p 1 ∧ p 1 ≤ p 0 + 8 := Iff.rfl

/-- Membership characterization for `pocketT2`. -/
theorem mem_pocketT2_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketT2 ↔ -1 / 2 ≤ p 0 ∧ p 0 ≤ 0 ∧ p 0 + 8 ≤ p 1 ∧ p 1 ≤ 8 / 5 * p 0 + 83 / 10 := Iff.rfl

/-- Membership characterization for `pocketQ1`. -/
theorem mem_pocketQ1_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketQ1 ↔ 4 ≤ p 0 ∧ p 0 ≤ 6 ∧ 10 ≤ p 1 ∧ p 1 ≤ topWallY (p 0) := Iff.rfl

/-- Membership characterization for `pocketQ3`. -/
theorem mem_pocketQ3_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketQ3 ↔ 4 ≤ p 0 ∧ p 0 ≤ 6 ∧ p 1 ≤ 0 ∧ bottomWallY (p 0) ≤ p 1 ∧
      botPocketDiagY (p 0) ≤ p 1 ∧ (-137 / 33 : ℝ) * (p 0 - 4) ≤ p 1 := Iff.rfl

/-- Membership characterization for `pocketT4`. -/
theorem mem_pocketT4_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketT4 ↔
      4 ≤ p 0 ∧ p 0 ≤ 433 / 100 ∧ p 0 - 57 / 10 ≤ p 1 ∧ p 1 ≤ (-137 / 33 : ℝ) * (p 0 - 4) := Iff.rfl

/-- `coreSet` is convex. -/
theorem convex_coreSet : Convex ℝ coreSet := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `pocketT1` is convex. -/
theorem convex_pocketT1 : Convex ℝ pocketT1 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `pocketT2` is convex. -/
theorem convex_pocketT2 : Convex ℝ pocketT2 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `pocketQ1` is convex. -/
theorem convex_pocketQ1 : Convex ℝ pocketQ1 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  rw [topWallY_eq] at hx4 hy4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [topWallY_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith

private lemma convex_pocketQ2 : Convex ℝ pocketQ2 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
  rw [rightWallY_eq] at hx5 hy5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rightWallY_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith

private lemma convex_pocketT3 : Convex ℝ pocketT3 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `pocketQ3` is convex. -/
theorem convex_pocketQ3 : Convex ℝ pocketQ3 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
  rw [bottomWallY_eq] at hx4 hy4
  rw [botPocketDiagY_eq] at hx5 hy5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bottomWallY_eq, botPocketDiagY_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

/-- `pocketT4` is convex. -/
theorem convex_pocketT4 : Convex ℝ pocketT4 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

private lemma coreSet_subset : coreSet ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4⟩
  exact mem_repairedRegion_core h1 h2 h3 h4

private lemma pocketT1_subset : pocketT1 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4⟩
  rw [mem_repairedRegion_iff]
  exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, h4⟩))

private lemma pocketT2_subset : pocketT2 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4⟩
  rw [mem_repairedRegion_iff]
  exact Or.inl ⟨h1, h2, h3, h4⟩

private lemma pocketQ1_subset : pocketQ1 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4⟩
  rw [mem_repairedRegion_iff]
  by_cases hx1 : p 0 ≤ 433 / 100
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hx1, by linarith, h4⟩))))
  · by_cases hx2 : p 0 ≤ 9 / 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, hx2, by rw [botPocketDiagY_eq]; linarith, h4⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, h2, by rw [bottomWallY_eq]; linarith, h4⟩))))))

private lemma pocketQ2_subset : pocketQ2 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4, h5⟩
  rw [mem_repairedRegion_iff]
  by_cases hx1 : p 0 ≤ 1016072 / 101007
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h1, hx1, h3, h4⟩))))))))
  · by_cases hx2 : p 0 ≤ 117 / 10
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, hx2, h5, h4⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨by linarith, h2, h5, by linarith⟩)))))))))

private lemma pocketT3_subset : pocketT3 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4⟩
  rw [mem_repairedRegion_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨h1, h2, by rw [rightWallY_eq]; linarith, h4⟩)))))))))

private lemma pocketQ3_subset : pocketQ3 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4, h5, h6⟩
  rw [mem_repairedRegion_iff]
  by_cases hx1 : p 0 ≤ 433 / 100
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, hx1, by linarith, by rw [topWallY_eq]; linarith⟩))))
  · by_cases hx2 : p 0 ≤ 9 / 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, hx2, h5, by rw [topWallY_eq]; linarith⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, h2, h4, by rw [topWallY_eq]; linarith⟩))))))

private lemma pocketT4_subset : pocketT4 ⊆ polygonRegion repairedPolygon := by
  intro p ⟨h1, h2, h3, h4⟩
  rw [mem_repairedRegion_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨h1, h2, h3, by rw [topWallY_eq]; linarith⟩))))

private lemma repairedRegion_cover {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) :
    p ∈ coreSet ∨ p ∈ pocketT1 ∨ p ∈ pocketT2 ∨ p ∈ pocketQ1 ∨
      p ∈ pocketQ2 ∨ p ∈ pocketT3 ∨ p ∈ pocketQ3 ∨ p ∈ pocketT4 := by
  rw [mem_repairedRegion_iff] at hp
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
  · exact Or.inl ⟨h1, by linarith, h3, h4⟩
  · by_cases hy : p 1 ≤ 10
    · exact Or.inl ⟨by linarith, by linarith, h3, hy⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by linarith, h4⟩)
  · exact Or.inl ⟨by linarith, by linarith, h3, h4⟩
  · by_cases hy1 : 10 ≤ p 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by linarith, hy1, h4⟩)))
    · by_cases hy0 : 0 ≤ p 1
      · exact Or.inl ⟨by linarith, by linarith, hy0, by linarith⟩
      · by_cases hd : (-137 / 33 : ℝ) * (p 0 - 4) ≤ p 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨h1, by linarith, by linarith, by rw [bottomWallY_eq]; linarith,
              by rw [botPocketDiagY_eq]; linarith, hd⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨h1, h2, h3, by linarith⟩))))))
  · by_cases hy1 : 10 ≤ p 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, hy1, h4⟩)))
    · by_cases hy0 : 0 ≤ p 1
      · exact Or.inl ⟨by linarith, by linarith, hy0, by linarith⟩
      · rw [botPocketDiagY_eq] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by linarith, by linarith, by linarith, by rw [bottomWallY_eq]; linarith,
            by rw [botPocketDiagY_eq]; linarith, by linarith⟩))))))
  · by_cases hy1 : 10 ≤ p 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h2, hy1, h4⟩)))
    · by_cases hy0 : 0 ≤ p 1
      · exact Or.inl ⟨by linarith, by linarith, hy0, by linarith⟩
      · rw [bottomWallY_eq] at h3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by linarith, h2, by linarith, by rw [bottomWallY_eq]; linarith,
            by rw [botPocketDiagY_eq]; linarith, by linarith⟩))))))
  · exact Or.inl ⟨by linarith, h2, h3, h4⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, by linarith, h3, h4, by rw [rightWallY_eq]; linarith⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by rw [rightWallY_eq] at h3; linarith, h4, h3⟩))))
  · by_cases hy : p 1 ≤ 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, h2, by rw [rightWallY_eq] at h3; linarith, hy, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, h4⟩)))))

/-! ### Generic guard-segment visibility lemmas -/

private lemma sees_pocketT1_of_upperLine {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hg_line : g 1 = g 0 + 8) (hgx : g 0 < 2)
    (hp : p ∈ pocketT1) : Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hden : 0 < p 1 - g 1 := by linarith
  let t : ℝ := (10 - g 1) / (p 1 - g 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have hqy : AffineMap.lineMap g p t 1 = 10 := by
    rw [lineMap_one]; dsimp only [t]; field_simp [hden.ne']; ring
  have hqx_lo : 2 ≤ AffineMap.lineMap g p t 0 := by
    rw [lineMap_zero]; dsimp only [t]
    rw [← sub_nonneg]
    have hnum : 0 ≤ (p 0 - p 1 + 8) * (2 - g 0) :=
      mul_nonneg (by linarith) (by linarith)
    have heq : (1 - (10 - g 1) / (p 1 - g 1)) * g 0 + (10 - g 1) / (p 1 - g 1) * p 0 - 2 =
        ((p 0 - p 1 + 8) * (2 - g 0)) / (p 1 - g 1) := by
      field_simp [hden.ne']; rw [hg_line]; ring
    rw [heq]
    exact div_nonneg hnum hden.le
  have hqx_hi : AffineMap.lineMap g p t 0 ≤ 5 / 2 := by
    rw [lineMap_zero]; dsimp only [t]
    have ht1 : (10 - g 1) / (p 1 - g 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    nlinarith
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqT : AffineMap.lineMap g p t ∈ pocketT1 :=
    ⟨hqx_lo, hqx_hi, by linarith, by linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketT1 hg_core ⟨hp1, hp2, hp3, hp4⟩
    ht0 hqC hqT).mono (union_subset coreSet_subset pocketT1_subset)

private lemma sees_pocketT2_of_upperLine {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hg_line : g 1 = g 0 + 8) (hgx : 0 < g 0)
    (hp : p ∈ pocketT2) : Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hden : 0 < g 0 - p 0 := by linarith
  let t : ℝ := g 0 / (g 0 - p 0)
  have ht0 : 0 ≤ t := div_nonneg hgx.le hden.le
  have hqx : AffineMap.lineMap g p t 0 = 0 := by
    rw [lineMap_zero]; dsimp only [t]; field_simp [hden.ne']; ring
  have hqy_lo : 8 ≤ AffineMap.lineMap g p t 1 := by
    rw [lineMap_one]; dsimp only [t]
    rw [← sub_nonneg]
    have hnum : 0 ≤ g 0 * (p 1 - p 0 - 8) := mul_nonneg hgx.le (by linarith)
    have heq : (1 - g 0 / (g 0 - p 0)) * g 1 + g 0 / (g 0 - p 0) * p 1 - 8 =
        (g 0 * (p 1 - p 0 - 8)) / (g 0 - p 0) := by
      field_simp [hden.ne']; rw [hg_line]; ring
    rw [heq]
    exact div_nonneg hnum hden.le
  have hqy_hi : AffineMap.lineMap g p t 1 ≤ 83 / 10 := by
    rw [lineMap_one]; dsimp only [t]
    rw [← sub_nonneg]
    have hnum : 0 ≤ (-p 0) * (3 / 10 + 3 / 5 * g 0) + g 0 * (8 / 5 * p 0 + 83 / 10 - p 1) := by
      nlinarith
    have heq : 83 / 10 - ((1 - g 0 / (g 0 - p 0)) * g 1 + g 0 / (g 0 - p 0) * p 1) =
        ((-p 0) * (3 / 10 + 3 / 5 * g 0) + g 0 * (8 / 5 * p 0 + 83 / 10 - p 1)) / (g 0 - p 0) := by
      field_simp [hden.ne']; rw [hg_line]; ring
    rw [heq]
    exact div_nonneg hnum hden.le
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqT : AffineMap.lineMap g p t ∈ pocketT2 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketT2 hg_core ⟨hp1, hp2, hp3, hp4⟩
    ht0 hqC hqT).mono (union_subset coreSet_subset pocketT2_subset)

private lemma sees_pocketT3_of_lowerLine {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hg_line : g 1 = g 0 - 57 / 10)
    (hgx_hi : g 0 < 10)
    (hp : p ∈ pocketT3) : Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hd1 : 0 < p 0 - g 0 := by linarith
  have hd2 : 0 < p 1 - g 1 := by linarith
  let t₁ : ℝ := (10 - g 0) / (p 0 - g 0)
  let t₂ : ℝ := (6 - g 1) / (p 1 - g 1)
  have ht₁0 : 0 ≤ t₁ := div_nonneg (by linarith) hd1.le
  have hq₁x : AffineMap.lineMap g p t₁ 0 = 10 := by
    rw [lineMap_zero]; dsimp only [t₁]; field_simp [hd1.ne']; ring
  have hq₁y_lo : 4 ≤ AffineMap.lineMap g p t₁ 1 := by
    rw [lineMap_one]; dsimp only [t₁]
    rw [← sub_nonneg]
    have hnum : 0 ≤ (10 - g 0) * (p 1 - g 1) - (4 - g 1) * (p 0 - g 0) := by
      nlinarith
    have heq : (1 - (10 - g 0) / (p 0 - g 0)) * g 1 + (10 - g 0) / (p 0 - g 0) * p 1 - 4 =
        ((10 - g 0) * (p 1 - g 1) - (4 - g 1) * (p 0 - g 0)) / (p 0 - g 0) := by
      field_simp [hd1.ne']; ring
    rw [heq]
    exact div_nonneg hnum hd1.le
  have hq₁y_hi : AffineMap.lineMap g p t₁ 1 ≤ 6 := by
    rw [lineMap_one]; dsimp only [t₁]
    rw [← sub_nonneg]
    have hnum : 0 ≤ (10 - g 0) * (p 0 - 57 / 10 - p 1) + (17 / 10) * (p 0 - g 0) := by
      nlinarith
    have heq : 6 - ((1 - (10 - g 0) / (p 0 - g 0)) * g 1 + (10 - g 0) / (p 0 - g 0) * p 1) =
        ((10 - g 0) * (p 0 - 57 / 10 - p 1) + (17 / 10) * (p 0 - g 0)) / (p 0 - g 0) := by
      field_simp [hd1.ne']; rw [hg_line]; ring
    rw [heq]
    exact div_nonneg hnum hd1.le
  have hq₂y : AffineMap.lineMap g p t₂ 1 = 6 := by
    rw [lineMap_one]; dsimp only [t₂]; field_simp [hd2.ne']; ring
  have hq₂x_lo : 117 / 10 ≤ AffineMap.lineMap g p t₂ 0 := by
    rw [lineMap_zero]; dsimp only [t₂]
    rw [← sub_nonneg]
    have hnum : 0 ≤ (117 / 10 - g 0) * (p 0 - 57 / 10 - p 1) :=
      mul_nonneg (by linarith) (by linarith)
    have heq : (1 - (6 - g 1) / (p 1 - g 1)) * g 0 + (6 - g 1) / (p 1 - g 1) * p 0 - 117 / 10 =
        ((117 / 10 - g 0) * (p 0 - 57 / 10 - p 1)) / (p 1 - g 1) := by
      field_simp [hd2.ne']; rw [hg_line]; ring
    rw [heq]
    exact div_nonneg hnum hd2.le
  have hq₂x_hi : AffineMap.lineMap g p t₂ 0 ≤ 12 := by
    rw [lineMap_zero]; dsimp only [t₂]
    have ht₂1 : (6 - g 1) / (p 1 - g 1) ≤ 1 := (div_le_one hd2).mpr (by linarith)
    have ht₂0 : 0 ≤ (6 - g 1) / (p 1 - g 1) := div_nonneg (by linarith) hd2.le
    nlinarith
  have hq₁C : AffineMap.lineMap g p t₁ ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq₁Q : AffineMap.lineMap g p t₁ ∈ pocketQ2 :=
    ⟨by linarith, by linarith, hq₁y_lo, hq₁y_hi, by rw [rightWallY_eq]; linarith⟩
  have hq₂Q : AffineMap.lineMap g p t₂ ∈ pocketQ2 :=
    ⟨by linarith, hq₂x_hi, by linarith, by linarith, by rw [rightWallY_eq]; linarith⟩
  have hq₂T : AffineMap.lineMap g p t₂ ∈ pocketT3 :=
    ⟨hq₂x_lo, hq₂x_hi, by linarith, by linarith⟩
  exact (sees_union₃_of_crossings convex_coreSet convex_pocketQ2 convex_pocketT3
    hg_core ⟨hp1, hp2, hp3, hp4⟩ ht₁0 hq₁C hq₁Q hq₂Q hq₂T).mono
    (union_subset (union_subset coreSet_subset pocketQ2_subset) pocketT3_subset)

private lemma sees_pocketT4_of_lowerLine {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hg_line : g 1 = g 0 - 57 / 10)
    (hgx_lo : 6 < g 0) (hgy_pos : 0 < g 1)
    (hp : p ∈ pocketT4) : Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hp_neg : p 1 ≤ 0 := by linarith
  have hd1 : 0 < g 1 - p 1 := by linarith
  let t₁ : ℝ := g 1 / (g 1 - p 1)
  have ht₁0 : 0 ≤ t₁ := div_nonneg hgy_pos.le hd1.le
  have hq₁y : AffineMap.lineMap g p t₁ 1 = 0 := by
    rw [lineMap_one]; dsimp only [t₁]; field_simp [hd1.ne']; ring
  have hq₁x_lo : 4 ≤ AffineMap.lineMap g p t₁ 0 := by
    rw [lineMap_zero]; dsimp only [t₁]
    have ht₁1 : g 1 / (g 1 - p 1) ≤ 1 := (div_le_one hd1).mpr (by linarith)
    nlinarith
  have hq₁x_hi : AffineMap.lineMap g p t₁ 0 ≤ 6 := by
    rw [lineMap_zero]; dsimp only [t₁]
    rw [← sub_nonneg]
    have hnum : 0 ≤ g 1 * (6 - p 0) - (g 0 - 6) * (-p 1) := by nlinarith
    have heq : 6 - ((1 - g 1 / (g 1 - p 1)) * g 0 + g 1 / (g 1 - p 1) * p 0) =
        (g 1 * (6 - p 0) - (g 0 - 6) * (-p 1)) / (g 1 - p 1) := by
      field_simp [hd1.ne']; ring
    rw [heq]
    exact div_nonneg hnum hd1.le
  let fg : ℝ := 137 * g 0 + 33 * g 1 - 548
  let fp : ℝ := 137 * p 0 + 33 * p 1 - 548
  have hfg : 0 < fg := by dsimp only [fg]; linarith
  have hfp : fp ≤ 0 := by dsimp only [fp]; linarith
  have hd2 : 0 < fg - fp := by linarith
  let t₂ : ℝ := fg / (fg - fp)
  have ht₂0 : 0 ≤ t₂ := div_nonneg hfg.le hd2.le
  have ht₂1 : t₂ ≤ 1 := (div_le_one hd2).mpr (by linarith)
  have hq₂_line : AffineMap.lineMap g p t₂ 1 =
      (-137 / 33 : ℝ) * (AffineMap.lineMap g p t₂ 0 - 4) := by
    rw [lineMap_zero, lineMap_one]
    dsimp only [t₂, fg, fp]
    have hd2' : (137 * g 0 + 33 * g 1 - 548) - (137 * p 0 + 33 * p 1 - 548) ≠ 0 := hd2.ne'
    field_simp [hd2']; ring
  have hq₂_above : AffineMap.lineMap g p t₂ 0 - 57 / 10 ≤ AffineMap.lineMap g p t₂ 1 := by
    rw [lineMap_zero, lineMap_one]
    nlinarith
  have hq₂x_lo : 4 ≤ AffineMap.lineMap g p t₂ 0 := by
    rw [lineMap_zero]; nlinarith
  have hq₂x_hi : AffineMap.lineMap g p t₂ 0 ≤ 433 / 100 := by linarith
  have hq₁C : AffineMap.lineMap g p t₁ ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq₁Q : AffineMap.lineMap g p t₁ ∈ pocketQ3 :=
    ⟨hq₁x_lo, hq₁x_hi, by linarith, by rw [bottomWallY_eq]; linarith,
      by rw [botPocketDiagY_eq]; linarith, by linarith⟩
  have hq₂Q : AffineMap.lineMap g p t₂ ∈ pocketQ3 :=
    ⟨hq₂x_lo, by linarith, by linarith, by rw [bottomWallY_eq]; linarith,
      by rw [botPocketDiagY_eq]; linarith, by linarith⟩
  have hq₂T : AffineMap.lineMap g p t₂ ∈ pocketT4 :=
    ⟨hq₂x_lo, hq₂x_hi, hq₂_above, by linarith⟩
  exact (sees_union₃_of_crossings convex_coreSet convex_pocketQ3 convex_pocketT4
    hg_core ⟨hp1, hp2, hp3, hp4⟩ ht₁0 hq₁C hq₁Q hq₂Q hq₂T).mono
    (union_subset (union_subset coreSet_subset pocketQ3_subset) pocketT4_subset)

private lemma sees_pocketQ1_of_leftGuard {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hgx : g 0 < 4) (hgy : g 1 < 10)
    (hp : p ∈ pocketQ1)
    (hvis : (4 - g 0) * (p 1 - 10) ≤ (10 - g 1) * (p 0 - 4)) :
    Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hd : 0 < p 1 - g 1 := by linarith
  let t : ℝ := (10 - g 1) / (p 1 - g 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqy : AffineMap.lineMap g p t 1 = 10 := by
    rw [lineMap_one]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqx_lo : 4 ≤ AffineMap.lineMap g p t 0 := by
    rw [lineMap_zero]; dsimp only [t]
    rw [← sub_nonneg]
    have heq : (1 - (10 - g 1) / (p 1 - g 1)) * g 0 + (10 - g 1) / (p 1 - g 1) * p 0 - 4 =
        ((10 - g 1) * (p 0 - 4) - (4 - g 0) * (p 1 - 10)) / (p 1 - g 1) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hd.le
  have hqx_hi : AffineMap.lineMap g p t 0 ≤ 6 := by
    rw [lineMap_zero]; nlinarith
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap g p t ∈ pocketQ1 :=
    ⟨hqx_lo, hqx_hi, by linarith, by rw [topWallY_eq]; linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ1 hg_core ⟨hp1, hp2, hp3, hp4⟩
    ht0 hqC hqQ).mono (union_subset coreSet_subset pocketQ1_subset)

private lemma sees_pocketQ1_of_rightGuard {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hgx : 6 < g 0) (hgy : g 1 < 10)
    (hp : p ∈ pocketQ1)
    (hvis : (g 0 - 6) * (p 1 - 10) ≤ (10 - g 1) * (6 - p 0)) :
    Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hd : 0 < p 1 - g 1 := by linarith
  let t : ℝ := (10 - g 1) / (p 1 - g 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqy : AffineMap.lineMap g p t 1 = 10 := by
    rw [lineMap_one]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqx_lo : 4 ≤ AffineMap.lineMap g p t 0 := by
    rw [lineMap_zero]; nlinarith
  have hqx_hi : AffineMap.lineMap g p t 0 ≤ 6 := by
    rw [lineMap_zero]; dsimp only [t]
    rw [← sub_nonneg]
    have heq : 6 - ((1 - (10 - g 1) / (p 1 - g 1)) * g 0 + (10 - g 1) / (p 1 - g 1) * p 0) =
        ((10 - g 1) * (6 - p 0) - (g 0 - 6) * (p 1 - 10)) / (p 1 - g 1) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hd.le
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap g p t ∈ pocketQ1 :=
    ⟨hqx_lo, hqx_hi, by linarith, by rw [topWallY_eq]; linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ1 hg_core ⟨hp1, hp2, hp3, hp4⟩
    ht0 hqC hqQ).mono (union_subset coreSet_subset pocketQ1_subset)

private lemma sees_pocketQ2_of_upperGuard {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hgx : g 0 < 10) (hgy : 6 < g 1)
    (hp : p ∈ pocketQ2)
    (hvis : (g 1 - 6) * (p 0 - 10) ≤ (10 - g 0) * (6 - p 1)) :
    Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5⟩
  have hd : 0 < p 0 - g 0 := by linarith
  let t : ℝ := (10 - g 0) / (p 0 - g 0)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqx : AffineMap.lineMap g p t 0 = 10 := by
    rw [lineMap_zero]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqy_lo : 4 ≤ AffineMap.lineMap g p t 1 := by
    rw [lineMap_one]; nlinarith
  have hqy_hi : AffineMap.lineMap g p t 1 ≤ 6 := by
    rw [lineMap_one]; dsimp only [t]
    rw [← sub_nonneg]
    have heq : 6 - ((1 - (10 - g 0) / (p 0 - g 0)) * g 1 + (10 - g 0) / (p 0 - g 0) * p 1) =
        ((10 - g 0) * (6 - p 1) - (g 1 - 6) * (p 0 - 10)) / (p 0 - g 0) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hd.le
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap g p t ∈ pocketQ2 :=
    ⟨by linarith, by linarith, hqy_lo, hqy_hi, by rw [rightWallY_eq]; linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ2 hg_core ⟨hp1, hp2, hp3, hp4, hp5⟩
    ht0 hqC hqQ).mono (union_subset coreSet_subset pocketQ2_subset)

private lemma sees_pocketQ2_of_lowerGuard {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hgx : g 0 < 10) (hgy : g 1 < 4)
    (hp : p ∈ pocketQ2)
    (hvis : (4 - g 1) * (p 0 - 10) ≤ (10 - g 0) * (p 1 - 4)) :
    Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5⟩
  have hd : 0 < p 0 - g 0 := by linarith
  let t : ℝ := (10 - g 0) / (p 0 - g 0)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqx : AffineMap.lineMap g p t 0 = 10 := by
    rw [lineMap_zero]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqy_lo : 4 ≤ AffineMap.lineMap g p t 1 := by
    rw [lineMap_one]; dsimp only [t]
    rw [← sub_nonneg]
    have heq : (1 - (10 - g 0) / (p 0 - g 0)) * g 1 + (10 - g 0) / (p 0 - g 0) * p 1 - 4 =
        ((10 - g 0) * (p 1 - 4) - (4 - g 1) * (p 0 - 10)) / (p 0 - g 0) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hd.le
  have hqy_hi : AffineMap.lineMap g p t 1 ≤ 6 := by
    rw [lineMap_one]; nlinarith
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap g p t ∈ pocketQ2 :=
    ⟨by linarith, by linarith, hqy_lo, hqy_hi, by rw [rightWallY_eq]; linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ2 hg_core ⟨hp1, hp2, hp3, hp4, hp5⟩
    ht0 hqC hqQ).mono (union_subset coreSet_subset pocketQ2_subset)

private lemma sees_pocketQ3_of_leftGuard {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hgx : g 0 < 4) (hgy : 0 < g 1)
    (hp : p ∈ pocketQ3)
    (hvis : (4 - g 0) * (-p 1) ≤ g 1 * (p 0 - 4)) :
    Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  have hd : 0 < g 1 - p 1 := by linarith
  let t : ℝ := g 1 / (g 1 - p 1)
  have ht0 : 0 ≤ t := div_nonneg hgy.le hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqy : AffineMap.lineMap g p t 1 = 0 := by
    rw [lineMap_one]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqx_lo : 4 ≤ AffineMap.lineMap g p t 0 := by
    rw [lineMap_zero]; dsimp only [t]
    rw [← sub_nonneg]
    have heq : (1 - g 1 / (g 1 - p 1)) * g 0 + g 1 / (g 1 - p 1) * p 0 - 4 =
        (g 1 * (p 0 - 4) - (4 - g 0) * (-p 1)) / (g 1 - p 1) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hd.le
  have hqx_hi : AffineMap.lineMap g p t 0 ≤ 6 := by
    rw [lineMap_zero]; nlinarith
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap g p t ∈ pocketQ3 :=
    ⟨hqx_lo, hqx_hi, by linarith, by rw [bottomWallY_eq]; linarith,
      by rw [botPocketDiagY_eq]; linarith, by linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ3 hg_core
    ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ ht0 hqC hqQ).mono
    (union_subset coreSet_subset pocketQ3_subset)

private lemma sees_pocketQ3_of_rightGuard {g p : EuclideanSpace ℝ (Fin 2)}
    (hg_core : g ∈ coreSet) (hgx : 6 < g 0) (hgy : 0 < g 1)
    (hp : p ∈ pocketQ3)
    (hvis : (g 0 - 6) * (-p 1) ≤ g 1 * (6 - p 0)) :
    Sees (polygonRegion repairedPolygon) g p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  have hd : 0 < g 1 - p 1 := by linarith
  let t : ℝ := g 1 / (g 1 - p 1)
  have ht0 : 0 ≤ t := div_nonneg hgy.le hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqy : AffineMap.lineMap g p t 1 = 0 := by
    rw [lineMap_one]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqx_lo : 4 ≤ AffineMap.lineMap g p t 0 := by
    rw [lineMap_zero]; nlinarith
  have hqx_hi : AffineMap.lineMap g p t 0 ≤ 6 := by
    rw [lineMap_zero]; dsimp only [t]
    rw [← sub_nonneg]
    have heq : 6 - ((1 - g 1 / (g 1 - p 1)) * g 0 + g 1 / (g 1 - p 1) * p 0) =
        (g 1 * (6 - p 0) - (g 0 - 6) * (-p 1)) / (g 1 - p 1) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hd.le
  have hqC : AffineMap.lineMap g p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap g p t ∈ pocketQ3 :=
    ⟨hqx_lo, hqx_hi, by linarith, by rw [bottomWallY_eq]; linarith,
      by rw [botPocketDiagY_eq]; linarith, by linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ3 hg_core
    ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ ht0 hqC hqQ).mono
    (union_subset coreSet_subset pocketQ3_subset)

/-! ### Exact `√2` bounds and window-end collinearities for `{guardL, guardT}` -/

private lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma guardL_mem_core : guardL ∈ coreSet := by
  have ⟨hlo, hhi⟩ := sqrt_two_bounds
  rw [coreSet, Set.mem_ofPred_eq, guardL_zero, guardL_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma guardT_mem_core : guardT ∈ coreSet := by
  have ⟨hlo, hhi⟩ := sqrt_two_bounds
  rw [coreSet, Set.mem_ofPred_eq, guardT_zero, guardT_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma windowW1_collinear_L :
    (4 - guardL 0) * (windowW1 1 - 10) = (10 - guardL 1) * (windowW1 0 - 4) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [guardL_zero, guardL_one, windowW1_zero, windowW1_one]
  linear_combination (-2330328 / 1425913 : ℝ) * hsq

private lemma windowW1_collinear_T :
    (guardT 0 - 6) * (windowW1 1 - 10) = (10 - guardT 1) * (6 - windowW1 0) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [guardT_zero, guardT_one, windowW1_zero, windowW1_one]
  linear_combination (529620 / 1425913 : ℝ) * hsq

private lemma windowW2_collinear_L :
    (guardL 1 - 6) * (windowW2 0 - 10) = (10 - guardL 0) * (6 - windowW2 1) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [guardL_zero, guardL_one, windowW2_zero, windowW2_one]
  linear_combination (-45232 / 891161 : ℝ) * hsq

private lemma windowW2_collinear_T :
    (4 - guardT 1) * (windowW2 0 - 10) = (10 - guardT 0) * (windowW2 1 - 4) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [guardT_zero, guardT_one, windowW2_zero, windowW2_one]
  linear_combination (10280 / 891161 : ℝ) * hsq

private lemma windowW3_collinear_L :
    (4 - guardL 0) * (-windowW3 1) = guardL 1 * (windowW3 0 - 4) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [guardL_zero, guardL_one, windowW3_zero, windowW3_one]
  linear_combination (37136 / 253601 : ℝ) * hsq

private lemma windowW3_collinear_T :
    (guardT 0 - 6) * (-windowW3 1) = guardT 1 * (6 - windowW3 0) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [guardT_zero, guardT_one, windowW3_zero, windowW3_one]
  linear_combination (-8440 / 253601 : ℝ) * hsq

/-- **Sufficiency (`main.tex:586–605`)**: `{guardL, guardT}` is a valid 2-guard set for
`polygonRegion repairedPolygon`. -/
theorem isGuardSet_repairedPolygon_guardL_guardT :
    IsGuardSet (polygonRegion repairedPolygon) {guardL, guardT} := by
  have ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hLx : guardL 0 = 37 / 10 - 22 / 10 * Real.sqrt 2 := guardL_zero
  have hLy : guardL 1 = 117 / 10 - 22 / 10 * Real.sqrt 2 := guardL_one
  have hTx : guardT 0 = 74 / 10 - 5 / 10 * Real.sqrt 2 := guardT_zero
  have hTy : guardT 1 = 17 / 10 - 5 / 10 * Real.sqrt 2 := guardT_one
  rw [isGuardSet_iff]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · intro g hg
    rcases hg with rfl | rfl
    · exact coreSet_subset guardL_mem_core
    · exact coreSet_subset guardT_mem_core
  · rcases repairedRegion_cover hp with hpC | hpT1 | hpT2 | hpQ1 | hpQ2 | hpT3 | hpQ3 | hpT4
    · exact ⟨guardL, by simp, (sees_of_convex convex_coreSet guardL_mem_core hpC).mono
        coreSet_subset⟩
    · exact ⟨guardL, by simp, sees_pocketT1_of_upperLine guardL_mem_core guardL_on_line
        (by linarith) hpT1⟩
    · exact ⟨guardL, by simp, sees_pocketT2_of_upperLine guardL_mem_core guardL_on_line
        (by linarith) hpT2⟩
    · by_cases hpx : p 0 ≤ windowW1 0
      · refine ⟨guardT, by simp, sees_pocketQ1_of_rightGuard guardT_mem_core
          (by linarith) (by linarith) hpQ1 ?_⟩
        have hp_wall : p 1 ≤ topWallY (p 0) := hpQ1.2.2.2
        have hw_wall : windowW1 1 = topWallY (windowW1 0) := windowW1_on_topWall
        rw [topWallY_eq] at hp_wall hw_wall
        have hcol := windowW1_collinear_T
        have hslope : 0 ≤ (10 - guardT 1) - (guardT 0 - 6) * (76567 / 29357 : ℝ) := by linarith
        nlinarith
      · refine ⟨guardL, by simp, sees_pocketQ1_of_leftGuard guardL_mem_core
          (by linarith) (by linarith) hpQ1 ?_⟩
        have hp_wall : p 1 ≤ topWallY (p 0) := hpQ1.2.2.2
        have hw_wall : windowW1 1 = topWallY (windowW1 0) := windowW1_on_topWall
        rw [topWallY_eq] at hp_wall hw_wall
        have hcol := windowW1_collinear_L
        have hslope : 0 ≤ (10 - guardL 1) + (4 - guardL 0) * (76567 / 29357 : ℝ) := by linarith
        nlinarith
    · by_cases hT : (4 - guardT 1) * (p 0 - 10) ≤ (10 - guardT 0) * (p 1 - 4)
      · exact ⟨guardT, by simp, sees_pocketQ2_of_lowerGuard guardT_mem_core
          (by linarith) (by linarith) hpQ2 hT⟩
      · refine ⟨guardL, by simp, sees_pocketQ2_of_upperGuard guardL_mem_core
          (by linarith) (by linarith) hpQ2 ?_⟩
        push Not at hT
        have hp_wall : rightWallY (p 0) ≤ p 1 := hpQ2.2.2.2.2
        have hw_wall : windowW2 1 = rightWallY (windowW2 0) := windowW2_on_rightWall
        rw [rightWallY_eq] at hp_wall hw_wall
        have hcolT := windowW2_collinear_T
        have hcolL := windowW2_collinear_L
        have hslope : 0 < (10 - guardT 0) * (33669 / 35725 : ℝ) - (4 - guardT 1) := by linarith
        have hpx : p 0 < windowW2 0 := by nlinarith
        have hpy : p 1 < windowW2 1 := by nlinarith
        nlinarith
    · exact ⟨guardT, by simp, sees_pocketT3_of_lowerLine guardT_mem_core guardT_on_line
        (by linarith) hpT3⟩
    · by_cases hpx : p 0 ≤ windowW3 0
      · refine ⟨guardT, by simp, sees_pocketQ3_of_rightGuard guardT_mem_core
          (by linarith) (by linarith) hpQ3 ?_⟩
        have hp_wall : bottomWallY (p 0) ≤ p 1 := hpQ3.2.2.2.1
        have hw_wall : windowW3 1 = bottomWallY (windowW3 0) := windowW3_on_bottomWall
        rw [bottomWallY_eq] at hp_wall hw_wall
        have hcol := windowW3_collinear_T
        have hslope : 0 ≤ guardT 1 - (guardT 0 - 6) * (9781 / 11469 : ℝ) := by linarith
        nlinarith
      · refine ⟨guardL, by simp, sees_pocketQ3_of_leftGuard guardL_mem_core
          (by linarith) (by linarith) hpQ3 ?_⟩
        have hp_wall : bottomWallY (p 0) ≤ p 1 := hpQ3.2.2.2.1
        have hw_wall : windowW3 1 = bottomWallY (windowW3 0) := windowW3_on_bottomWall
        rw [bottomWallY_eq] at hp_wall hw_wall
        have hcol := windowW3_collinear_L
        have hslope : 0 ≤ guardL 1 + (4 - guardL 0) * (9781 / 11469 : ℝ) := by linarith
        nlinarith
    · exact ⟨guardT, by simp, sees_pocketT4_of_lowerLine guardT_mem_core guardT_on_line
        (by linarith) (by linarith) hpT4⟩

/-! ### Explicit 3-guard rational set (`main.tex:234–237`) -/

/-- First rational guard `(1/2, 17/2)` on the upper-left guard segment `y = x + 8`. -/
noncomputable def ratGuard1 : EuclideanSpace ℝ (Fin 2) := pt (1 / 2) (17 / 2)

/-- Second rational guard `(67/10, 1)` on the lower-right guard segment `y = x - 5.7`. -/
noncomputable def ratGuard2 : EuclideanSpace ℝ (Fin 2) := pt (67 / 10) 1

/-- Third rational guard `(5, 5)` in the center of the core square. -/
noncomputable def ratGuard3 : EuclideanSpace ℝ (Fin 2) := pt 5 5

/-- First coordinate of `ratGuard1`. -/
theorem ratGuard1_zero : ratGuard1 0 = 1 / 2 := by simp [ratGuard1]

/-- First coordinate of `ratGuard2`. -/
theorem ratGuard2_zero : ratGuard2 0 = 67 / 10 := by simp [ratGuard2]

/-- First coordinate of `ratGuard3`. -/
theorem ratGuard3_zero : ratGuard3 0 = 5 := by simp [ratGuard3]

/-- `ratGuard1` has rational coordinates. -/
theorem hasRationalCoords_ratGuard1 : HasRationalCoords ratGuard1 := by
  rw [hasRationalCoords_iff]
  exact ⟨⟨1 / 2, by simp [ratGuard1]⟩, ⟨17 / 2, by simp [ratGuard1]⟩⟩

/-- `ratGuard2` has rational coordinates. -/
theorem hasRationalCoords_ratGuard2 : HasRationalCoords ratGuard2 := by
  rw [hasRationalCoords_iff]
  exact ⟨⟨67 / 10, by simp [ratGuard2]⟩, ⟨1, by simp [ratGuard2]⟩⟩

/-- `ratGuard3` has rational coordinates. -/
theorem hasRationalCoords_ratGuard3 : HasRationalCoords ratGuard3 := by
  rw [hasRationalCoords_iff]
  exact ⟨⟨5, by simp [ratGuard3]⟩, ⟨5, by simp [ratGuard3]⟩⟩

private lemma sees_pocketQ1_ratGuard3 {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ pocketQ1) :
    Sees (polygonRegion repairedPolygon) ratGuard3 p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hg : ratGuard3 ∈ coreSet := by
    rw [coreSet, Set.mem_ofPred_eq, ratGuard3, pt_zero, pt_one]; norm_num
  have hd : 0 < p 1 - 5 := by linarith
  let t : ℝ := 5 / (p 1 - 5)
  have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqy : AffineMap.lineMap ratGuard3 p t 1 = 10 := by
    rw [lineMap_one, ratGuard3, pt_one]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqx_lo : 4 ≤ AffineMap.lineMap ratGuard3 p t 0 := by
    rw [lineMap_zero, ratGuard3, pt_zero]; nlinarith
  have hqx_hi : AffineMap.lineMap ratGuard3 p t 0 ≤ 6 := by
    rw [lineMap_zero, ratGuard3, pt_zero]; nlinarith
  have hqC : AffineMap.lineMap ratGuard3 p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap ratGuard3 p t ∈ pocketQ1 :=
    ⟨hqx_lo, hqx_hi, by linarith, by rw [topWallY_eq]; linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ1 hg ⟨hp1, hp2, hp3, hp4⟩
    ht0 hqC hqQ).mono (union_subset coreSet_subset pocketQ1_subset)

private lemma sees_pocketQ3_ratGuard3 {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ pocketQ3) :
    Sees (polygonRegion repairedPolygon) ratGuard3 p := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  have hg : ratGuard3 ∈ coreSet := by
    rw [coreSet, Set.mem_ofPred_eq, ratGuard3, pt_zero, pt_one]; norm_num
  have hd : 0 < 5 - p 1 := by linarith
  let t : ℝ := 5 / (5 - p 1)
  have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqy : AffineMap.lineMap ratGuard3 p t 1 = 0 := by
    rw [lineMap_one, ratGuard3, pt_one]; dsimp only [t]; field_simp [hd.ne']; ring
  have hqx_lo : 4 ≤ AffineMap.lineMap ratGuard3 p t 0 := by
    rw [lineMap_zero, ratGuard3, pt_zero]; nlinarith
  have hqx_hi : AffineMap.lineMap ratGuard3 p t 0 ≤ 6 := by
    rw [lineMap_zero, ratGuard3, pt_zero]; nlinarith
  have hqC : AffineMap.lineMap ratGuard3 p t ∈ coreSet :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hqQ : AffineMap.lineMap ratGuard3 p t ∈ pocketQ3 :=
    ⟨hqx_lo, hqx_hi, by linarith, by rw [bottomWallY_eq]; linarith,
      by rw [botPocketDiagY_eq]; linarith, by linarith⟩
  exact (sees_union_of_crossing convex_coreSet convex_pocketQ3 hg
    ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ ht0 hqC hqQ).mono
    (union_subset coreSet_subset pocketQ3_subset)

/-- Three rational guards `{ratGuard1, ratGuard2, ratGuard3}` guard
`polygonRegion repairedPolygon`. -/
theorem isGuardSet_repairedPolygon_three_rational_guards :
    IsGuardSet (polygonRegion repairedPolygon) {ratGuard1, ratGuard2, ratGuard3} := by
  have hg1C : ratGuard1 ∈ coreSet := by
    rw [coreSet, Set.mem_ofPred_eq, ratGuard1, pt_zero, pt_one]; norm_num
  have hg2C : ratGuard2 ∈ coreSet := by
    rw [coreSet, Set.mem_ofPred_eq, ratGuard2, pt_zero, pt_one]; norm_num
  have hg3C : ratGuard3 ∈ coreSet := by
    rw [coreSet, Set.mem_ofPred_eq, ratGuard3, pt_zero, pt_one]; norm_num
  have hg1_line : ratGuard1 1 = ratGuard1 0 + 8 := by
    simp only [ratGuard1, pt_zero, pt_one]; norm_num
  have hg2_line : ratGuard2 1 = ratGuard2 0 - 57 / 10 := by
    simp only [ratGuard2, pt_zero, pt_one]; norm_num
  rw [isGuardSet_iff]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · intro g hg
    rcases hg with rfl | rfl | rfl
    · exact coreSet_subset hg1C
    · exact coreSet_subset hg2C
    · exact coreSet_subset hg3C
  · rcases repairedRegion_cover hp with hpC | hpT1 | hpT2 | hpQ1 | hpQ2 | hpT3 | hpQ3 | hpT4
    · exact ⟨ratGuard3, by simp, (sees_of_convex convex_coreSet hg3C hpC).mono coreSet_subset⟩
    · exact ⟨ratGuard1, by simp, sees_pocketT1_of_upperLine hg1C hg1_line
        (by simp [ratGuard1]; norm_num) hpT1⟩
    · exact ⟨ratGuard1, by simp, sees_pocketT2_of_upperLine hg1C hg1_line
        (by simp [ratGuard1]) hpT2⟩
    · exact ⟨ratGuard3, by simp, sees_pocketQ1_ratGuard3 hpQ1⟩
    · by_cases h2 : (4 - ratGuard2 1) * (p 0 - 10) ≤ (10 - ratGuard2 0) * (p 1 - 4)
      · exact ⟨ratGuard2, by simp, sees_pocketQ2_of_lowerGuard hg2C
          (by simp [ratGuard2]; norm_num) (by simp [ratGuard2]) hpQ2 h2⟩
      · refine ⟨ratGuard1, by simp, sees_pocketQ2_of_upperGuard hg1C
          (by simp [ratGuard1]; norm_num) (by simp [ratGuard1]; norm_num) hpQ2 ?_⟩
        simp only [ratGuard1, ratGuard2, pt_zero, pt_one] at h2 ⊢
        have hp_wall : rightWallY (p 0) ≤ p 1 := hpQ2.2.2.2.2
        rw [rightWallY_eq] at hp_wall
        by_cases hx : p 0 ≤ 1168 / 100
        · linarith
        · linarith
    · exact ⟨ratGuard2, by simp, sees_pocketT3_of_lowerLine hg2C hg2_line
        (by simp [ratGuard2]; norm_num) hpT3⟩
    · exact ⟨ratGuard3, by simp, sees_pocketQ3_ratGuard3 hpQ3⟩
    · exact ⟨ratGuard2, by simp, sees_pocketT4_of_lowerLine hg2C hg2_line
        (by simp [ratGuard2]; norm_num) (by simp [ratGuard2]) hpT4⟩

end Papers.arxiv_2212_01211
