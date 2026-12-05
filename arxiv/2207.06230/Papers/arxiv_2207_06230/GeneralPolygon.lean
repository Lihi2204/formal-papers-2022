module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kula, "Intersections of vertical
   lines with non-vertical lines", arXiv:2207.06230 (v1), https://arxiv.org/abs/2207.06230.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06230.RegularPolygon
public import PaperLib.Geometry.Polygon.Regular.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Regular Polygons, Canonical `Polygon.IsRegular` Bridge, and Heptagon Chords

Generalizes the unit regular polygon spectra from `RegularPolygon.lean` to arbitrary regular
polygons `(c, r, θ₀)` in `ℝ × ℝ` via similarity transformations, bridges them to the canonical
`Polygon.IsRegular EuclideanGeometry.stdPlaneOrientation` predicate from
`PaperLib.Geometry.Polygon.Regular.Basic`, and formalizes the explicit heptagon chord
parallel-cover property (`main.tex:74`).

## Main declarations

- `Papers.«arxiv-2207.06230».generalRegPolyVertex`,
  `Papers.«arxiv-2207.06230».generalRegPolyVertices`,
  `Papers.«arxiv-2207.06230».generalCenteredRegPolyVertices`: vertices of an arbitrary regular
  `n`-gon with center `c`, radius `r`, and base angle `θ₀`, and its centered extension.
- `Papers.«arxiv-2207.06230».parallelCoverSizes_generalRegPoly_even`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_generalRegPoly_odd`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_generalCenteredRegPoly_fourMulAddTwo`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_generalCenteredRegPoly_fourMul`: items (1)–(4)
  (`main.tex:90-93`) for arbitrary `(c, r, θ₀)` with `0 < r`.
- `Papers.«arxiv-2207.06230».generalRegPolyVertices_eq_image_regular`: vertex-set equality
  between `generalRegPolyVertices (c 0, c 1) r θ₀ n` and `Polygon.regular n c r θ₀`.
- `Papers.«arxiv-2207.06230».parallelCoverSizes_isRegular_even`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_isRegular_odd`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_isRegular_heptagon`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_isRegular_centered_fourMulAddTwo`,
  `Papers.«arxiv-2207.06230».parallelCoverSizes_isRegular_centered_fourMul`: parallel-cover
  spectra for canonical `Polygon.IsRegular EuclideanGeometry.stdPlaneOrientation` polygons.
- `Papers.«arxiv-2207.06230».heptagon_chord_parallelCover_card`,
  `Papers.«arxiv-2207.06230».heptagon_chord_exists_parallelCover`,
  `Papers.«arxiv-2207.06230».heptagon_chord_ncard_parallel_lines`,
  `Papers.«arxiv-2207.06230».heptagon_chord_isRegular_ncard_parallel_lines`,
  `Papers.«arxiv-2207.06230».heptagon_chord_nonvacuous`,
  `Papers.«arxiv-2207.06230».heptagon_chord_isRegular_nonvacuous`,
  `Papers.«arxiv-2207.06230».isRegular_centered_nonvacuous`: explicit heptagon chord
  parallel-cover theorems (`main.tex:74`) and non-vacuity witnesses.

## Source correspondence

- `main.tex:74`: `heptagon_chord_parallelCover_card`, `heptagon_chord_exists_parallelCover`,
  `heptagon_chord_ncard_parallel_lines`, `heptagon_chord_isRegular_ncard_parallel_lines`.
- `main.tex:88-94`: `parallelCoverSizes_generalRegPoly_*`, `parallelCoverSizes_isRegular_*`.

## Formalization notes

- As noted in `RegularPolygon.lean`, item (2) (`main.tex:91`) has spectrum `{k + 1, 2k + 1}` for
  `n = 2k + 1` (`1 ≤ k`).
-/

public section

namespace Papers.arxiv_2207_06230

open scoped EuclideanGeometry

/-! ### General regular polygons and similarity invariance -/

/-- The `j`-th vertex of the regular `n`-gon with center `c`, radius `r`, and initial angle
`θ₀`. -/
noncomputable def generalRegPolyVertex (c : ℝ × ℝ) (r θ₀ : ℝ) (n j : ℕ) : ℝ × ℝ :=
  (c.1 + r * Real.cos (θ₀ + 2 * Real.pi * j / n),
    c.2 + r * Real.sin (θ₀ + 2 * Real.pi * j / n))

/-- Definitional equation for `generalRegPolyVertex`. -/
theorem generalRegPolyVertex_def (c : ℝ × ℝ) (r θ₀ : ℝ) (n j : ℕ) :
    generalRegPolyVertex c r θ₀ n j =
      (c.1 + r * Real.cos (θ₀ + 2 * Real.pi * j / n),
        c.2 + r * Real.sin (θ₀ + 2 * Real.pi * j / n)) := by rfl

/-- The finite set of vertices of the regular `n`-gon with center `c`, radius `r`, and initial
angle `θ₀`. -/
noncomputable def generalRegPolyVertices (c : ℝ × ℝ) (r θ₀ : ℝ) (n : ℕ) : Finset (ℝ × ℝ) :=
  @Finset.image ℕ (ℝ × ℝ) (Classical.decEq _) (generalRegPolyVertex c r θ₀ n) (Finset.range n)

/-- Definitional equation for `generalRegPolyVertices`. -/
theorem generalRegPolyVertices_def (c : ℝ × ℝ) (r θ₀ : ℝ) (n : ℕ) :
    generalRegPolyVertices c r θ₀ n =
      @Finset.image ℕ (ℝ × ℝ) (Classical.decEq _)
        (generalRegPolyVertex c r θ₀ n) (Finset.range n) := by rfl

/-- Membership characterization for `generalRegPolyVertices`. -/
@[simp] theorem mem_generalRegPolyVertices_iff {c : ℝ × ℝ} {r θ₀ : ℝ} {n : ℕ}
    {p : ℝ × ℝ} :
    p ∈ generalRegPolyVertices c r θ₀ n ↔ ∃ j < n, generalRegPolyVertex c r θ₀ n j = p := by
  classical
  simp [generalRegPolyVertices]

/-- The finite set consisting of the center `c` and the vertices of the regular `n`-gon
`(c, r, θ₀)`. -/
noncomputable def generalCenteredRegPolyVertices (c : ℝ × ℝ) (r θ₀ : ℝ) (n : ℕ) :
    Finset (ℝ × ℝ) :=
  @insert (ℝ × ℝ) (Finset (ℝ × ℝ)) Finset.instInsert c (generalRegPolyVertices c r θ₀ n)

/-- Definitional equation for `generalCenteredRegPolyVertices`. -/
theorem generalCenteredRegPolyVertices_def (c : ℝ × ℝ) (r θ₀ : ℝ) (n : ℕ) :
    generalCenteredRegPolyVertices c r θ₀ n =
      @insert (ℝ × ℝ) (Finset (ℝ × ℝ)) Finset.instInsert
        c (generalRegPolyVertices c r θ₀ n) := by rfl

/-- Membership characterization for `generalCenteredRegPolyVertices`. -/
@[simp] theorem mem_generalCenteredRegPolyVertices_iff {c : ℝ × ℝ} {r θ₀ : ℝ} {n : ℕ}
    {p : ℝ × ℝ} :
    p ∈ generalCenteredRegPolyVertices c r θ₀ n ↔
      p = c ∨ p ∈ generalRegPolyVertices c r θ₀ n := by
  classical
  simp [generalCenteredRegPolyVertices]

private noncomputable def regPolySimilarity (c : ℝ × ℝ) (r θ₀ : ℝ) (hr : r ≠ 0) :
    (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  let cs := Real.cos θ₀
  let sn := Real.sin θ₀
  { toFun := fun p ↦ (c.1 + r * (cs * p.1 - sn * p.2), c.2 + r * (sn * p.1 + cs * p.2))
    invFun := fun q ↦
      ((cs * (q.1 - c.1) + sn * (q.2 - c.2)) / r,
        (-sn * (q.1 - c.1) + cs * (q.2 - c.2)) / r)
    left_inv := fun p ↦ by
      have h1 : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
      ext <;> dsimp <;> field_simp [hr] <;>
        first | linear_combination r * p.1 * h1 | linear_combination r * p.2 * h1
    right_inv := fun q ↦ by
      have h1 : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
      ext <;> dsimp <;> field_simp [hr] <;>
        first | linear_combination (q.1 - c.1) * h1 | linear_combination (q.2 - c.2) * h1
    linear :=
      { toFun := fun p ↦ (r * (cs * p.1 - sn * p.2), r * (sn * p.1 + cs * p.2))
        map_add' := fun p q ↦ by ext <;> dsimp <;> ring
        map_smul' := fun a p ↦ by ext <;> dsimp <;> ring
        invFun := fun q ↦ ((cs * q.1 + sn * q.2) / r, (-sn * q.1 + cs * q.2) / r)
        left_inv := fun p ↦ by
          have h1 : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
          ext <;> dsimp <;> field_simp [hr] <;>
            first | linear_combination p.1 * h1 | linear_combination p.2 * h1
        right_inv := fun q ↦ by
          have h1 : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
          ext <;> dsimp <;> field_simp [hr] <;>
            first | linear_combination q.1 * h1 | linear_combination q.2 * h1 }
    map_vadd' := fun p v ↦ by ext <;> dsimp [vadd_eq_add] <;> ring }

private lemma regPolySimilarity_zero (c : ℝ × ℝ) (r θ₀ : ℝ) (hr : r ≠ 0) :
    regPolySimilarity c r θ₀ hr (0, 0) = c := by ext <;> simp [regPolySimilarity]

private lemma regPolySimilarity_regPolyVertex (c : ℝ × ℝ) (r θ₀ : ℝ) (hr : r ≠ 0) (n j : ℕ) :
    regPolySimilarity c r θ₀ hr (regPolyVertex n j) = generalRegPolyVertex c r θ₀ n j := by
  rw [regPolyVertex_def, generalRegPolyVertex_def]
  dsimp [regPolySimilarity]
  have hadd : θ₀ + 2 * Real.pi * (j : ℝ) / n = θ₀ + (2 * Real.pi * j / n) := by ring
  rw [hadd, Real.cos_add, Real.sin_add]

private lemma generalRegPolyVertices_eq_map (c : ℝ × ℝ) (r θ₀ : ℝ) (hr : r ≠ 0) (n : ℕ) :
    generalRegPolyVertices c r θ₀ n =
      (regPolyVertices n).map (regPolySimilarity c r θ₀ hr).toEquiv.toEmbedding := by
  classical
  ext p
  simp only [mem_generalRegPolyVertices_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
    AffineEquiv.coe_toEquiv, mem_regPolyVertices_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨regPolyVertex n j, ⟨j, hj, rfl⟩, regPolySimilarity_regPolyVertex c r θ₀ hr n j⟩
  · rintro ⟨q, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (regPolySimilarity_regPolyVertex c r θ₀ hr n j).symm⟩

private lemma generalCenteredRegPolyVertices_eq_map (c : ℝ × ℝ) (r θ₀ : ℝ) (hr : r ≠ 0)
    (n : ℕ) :
    generalCenteredRegPolyVertices c r θ₀ n =
      (centeredRegPolyVertices n).map (regPolySimilarity c r θ₀ hr).toEquiv.toEmbedding := by
  classical
  ext p
  simp only [mem_generalCenteredRegPolyVertices_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
    AffineEquiv.coe_toEquiv, mem_centeredRegPolyVertices_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hp)
    · exact ⟨(0, 0), Or.inl rfl, regPolySimilarity_zero p r θ₀ hr⟩
    · rw [generalRegPolyVertices_eq_map c r θ₀ hr] at hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact ⟨q, Or.inr hq, rfl⟩
  · rintro ⟨q, rfl | hq, rfl⟩
    · exact Or.inl (regPolySimilarity_zero c r θ₀ hr)
    · right
      rw [generalRegPolyVertices_eq_map c r θ₀ hr]
      exact Finset.mem_map.mpr ⟨q, hq, rfl⟩

/-- A general regular `n`-gon (`1 ≤ n`, `r ≠ 0`) has `n` distinct vertices. -/
theorem generalRegPolyVertices_card {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : r ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (generalRegPolyVertices c r θ₀ n).card = n := by
  rw [generalRegPolyVertices_eq_map c r θ₀ hr, Finset.card_map, regPolyVertices_card hn]

/-- A centered general regular `n`-gon (`1 ≤ n`, `r ≠ 0`) has `n + 1` distinct points. -/
theorem generalCenteredRegPolyVertices_card {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : r ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    (generalCenteredRegPolyVertices c r θ₀ n).card = n + 1 := by
  rw [generalCenteredRegPolyVertices_eq_map c r θ₀ hr, Finset.card_map,
    centeredRegPolyVertices_card hn]

private lemma not_collinear_map_affineEquiv_gp {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    ¬ Collinear ℝ ((Q.map e.toEquiv.toEmbedding : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  intro hcol
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hv⟩ := hcol
  refine ⟨e.symm p₀, e.symm.linear v, fun q hq ↦ ?_⟩
  have hq_img : e q ∈ (Q.map e.toEquiv.toEmbedding : Finset (ℝ × ℝ)) :=
    Finset.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨r, hr⟩ := hv (e q) hq_img
  refine ⟨r, ?_⟩
  have h1 := congrArg e.symm hr
  rw [AffineEquiv.symm_apply_apply, AffineEquiv.map_vadd, LinearEquiv.map_smul] at h1
  exact h1

/-- The vertices of a general regular `n`-gon (`3 ≤ n`, `r ≠ 0`) are not collinear. -/
theorem generalRegPolyVertices_not_collinear {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : r ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) :
    ¬ Collinear ℝ (generalRegPolyVertices c r θ₀ n : Set (ℝ × ℝ)) := by
  rw [generalRegPolyVertices_eq_map c r θ₀ hr]
  exact not_collinear_map_affineEquiv_gp (regPolyVertices_not_collinear hn) _

/-- Similarity invariance of `parallelCoverSizes` for `generalRegPolyVertices`. -/
theorem parallelCoverSizes_generalRegPoly_eq {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : r ≠ 0) (n : ℕ) :
    parallelCoverSizes (generalRegPolyVertices c r θ₀ n) =
      parallelCoverSizes (regPolyVertices n) := by
  rw [generalRegPolyVertices_eq_map c r θ₀ hr, parallelCoverSizes_map_affineEquiv]

/-- Similarity invariance of `parallelCoverSizes` for `generalCenteredRegPolyVertices`. -/
theorem parallelCoverSizes_generalCenteredRegPoly_eq {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : r ≠ 0)
    (n : ℕ) :
    parallelCoverSizes (generalCenteredRegPolyVertices c r θ₀ n) =
      parallelCoverSizes (centeredRegPolyVertices n) := by
  rw [generalCenteredRegPolyVertices_eq_map c r θ₀ hr, parallelCoverSizes_map_affineEquiv]

/-- Item (1) (`main.tex:90`) for arbitrary regular `2k`-gons (`1 ≤ k`, `0 < r`). -/
theorem parallelCoverSizes_generalRegPoly_even {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : 1 ≤ k) :
    parallelCoverSizes (generalRegPolyVertices c r θ₀ (2 * k)) = {k, k + 1, 2 * k} := by
  rw [parallelCoverSizes_generalRegPoly_eq hr.ne', parallelCoverSizes_regPoly_even hk]

/-- Item (2) (`main.tex:91`) for arbitrary regular `(2k + 1)`-gons (`1 ≤ k`, `0 < r`). -/
theorem parallelCoverSizes_generalRegPoly_odd {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : 1 ≤ k) :
    parallelCoverSizes (generalRegPolyVertices c r θ₀ (2 * k + 1)) = {k + 1, 2 * k + 1} := by
  rw [parallelCoverSizes_generalRegPoly_eq hr.ne', parallelCoverSizes_regPoly_odd hk]

/-- Regular heptagon spectrum (`main.tex:73-75`) for arbitrary `(c, r, θ₀)` with `0 < r`. -/
theorem parallelCoverSizes_generalRegPoly_heptagon {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : 0 < r) :
    parallelCoverSizes (generalRegPolyVertices c r θ₀ 7) = {4, 7} := by
  rw [parallelCoverSizes_generalRegPoly_eq hr.ne', parallelCoverSizes_regPoly_heptagon]

/-- Item (3) (`main.tex:92`) for arbitrary centered regular `(4k + 2)`-gons (`1 ≤ k`, `0 < r`). -/
theorem parallelCoverSizes_generalCenteredRegPoly_fourMulAddTwo {c : ℝ × ℝ} {r θ₀ : ℝ}
    (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    parallelCoverSizes (generalCenteredRegPolyVertices c r θ₀ (4 * k + 2)) =
      {2 * k + 1, 2 * k + 3, 4 * k + 3} := by
  rw [parallelCoverSizes_generalCenteredRegPoly_eq hr.ne',
    parallelCoverSizes_centeredRegPoly_fourMulAddTwo hk]

/-- Item (4) (`main.tex:93`) for arbitrary centered regular `4k`-gons (`1 ≤ k`, `0 < r`). -/
theorem parallelCoverSizes_generalCenteredRegPoly_fourMul {c : ℝ × ℝ} {r θ₀ : ℝ}
    (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    parallelCoverSizes (generalCenteredRegPolyVertices c r θ₀ (4 * k)) =
      {2 * k + 1, 4 * k + 1} := by
  rw [parallelCoverSizes_generalCenteredRegPoly_eq hr.ne',
    parallelCoverSizes_centeredRegPoly_fourMul hk]

/-! ### Bridge to `PaperLib` `Polygon.IsRegular` -/

/-- The vertex set of `Polygon.regular n c r θ₀` in `ℝ × ℝ` equals
`generalRegPolyVertices (c 0, c 1) r θ₀ n`. -/
theorem generalRegPolyVertices_eq_image_regular (n : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) :
    generalRegPolyVertices (c 0, c 1) r θ₀ n =
      Finset.univ.image (fun k : Fin n ↦ (Polygon.regular n c r θ₀ k 0,
        Polygon.regular n c r θ₀ k 1)) := by
  classical
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_generalRegPolyVertices_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    ext <;> simp [generalRegPolyVertex, Polygon.regular_apply]
  · rintro ⟨k, rfl⟩
    refine ⟨k.1, k.isLt, ?_⟩
    ext <;> simp [generalRegPolyVertex, Polygon.regular_apply]

private lemma image_reverse_eq {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Finset.univ.image (fun k : Fin n ↦ (poly.reverse k 0, poly.reverse k 1)) =
      Finset.univ.image (fun k : Fin n ↦ (poly k 0, poly k 1)) := by
  classical
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Polygon.reverse_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩

private lemma pos_radius_of_regular_perimeter_pos {n : ℕ} (hn : 2 ≤ n)
    {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (hr0 : 0 ≤ r)
    (hper : 0 < (Polygon.regular n c r θ₀).perimeter) : 0 < r := by
  rw [Polygon.perimeter_regular hn c hr0 θ₀] at hper
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · simp at hper
  · exact hpos

private lemma exists_general_of_isRegular {n : ℕ} (hn : 2 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
      0 < r ∧
      (∀ k : Fin n, dist (poly k) c = r) ∧
      Finset.univ.image (fun k : Fin n ↦ (poly k 0, poly k 1)) =
        generalRegPolyVertices (c 0, c 1) r θ₀ n := by
  rcases Polygon.isRegular_iff_exists_regular.mp hreg with
    ⟨c, r, θ₀, hr0, hpoly⟩ | ⟨c, r, θ₀, hr0, hpoly⟩
  · subst hpoly
    have hr : 0 < r := pos_radius_of_regular_perimeter_pos hn hr0 hper
    refine ⟨c, r, θ₀, hr, fun k ↦ Polygon.dist_regular_center n c hr0 θ₀ k, ?_⟩
    exact (generalRegPolyVertices_eq_image_regular n c r θ₀).symm
  · have hper' : 0 < (Polygon.regular n c r θ₀).perimeter := by
      rwa [← hpoly, Polygon.perimeter_reverse]
    have hr : 0 < r := pos_radius_of_regular_perimeter_pos hn hr0 hper'
    refine ⟨c, r, θ₀, hr, fun k ↦ ?_, ?_⟩
    · have hrev : poly k = poly.reverse (-k) := by simp [Polygon.reverse_apply]
      rw [hrev, hpoly]
      exact Polygon.dist_regular_center n c hr0 θ₀ (-k)
    · rw [← image_reverse_eq poly, hpoly]
      exact (generalRegPolyVertices_eq_image_regular n c r θ₀).symm

private lemma eq_center_of_equidistant {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {c q : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (hr : 0 < r)
    (hdist_c : ∀ k : Fin n, dist (poly k) c = r)
    (hdist_q : ∀ k : Fin n, dist (poly k) q = dist (poly ⟨0, by omega⟩) q)
    (himg : Finset.univ.image (fun k : Fin n ↦ (poly k 0, poly k 1)) =
      generalRegPolyVertices (c 0, c 1) r θ₀ n) :
    q = c := by
  by_contra hne
  have hu : (c 0 - q 0, c 1 - q 1) ≠ 0 := fun h0 ↦ hne <| by
    have h0' : c 0 = q 0 := sub_eq_zero.mp (congrArg Prod.fst h0)
    have h1' : c 1 = q 1 := sub_eq_zero.mp (congrArg Prod.snd h0)
    ext i; fin_cases i <;> simp [h0', h1']
  have hsq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y ↦ by
    rw [EuclideanSpace.dist_sq_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  let k₀ : Fin n := ⟨0, by omega⟩
  have hconst : ∀ k : Fin n,
      (c 0 - q 0) * poly k 0 + (c 1 - q 1) * poly k 1 =
        (c 0 - q 0) * poly k₀ 0 + (c 1 - q 1) * poly k₀ 1 := fun k ↦ by
    have hq_sq : dist (poly k) q ^ 2 = dist (poly k₀) q ^ 2 := by rw [hdist_q k]
    have hc_sq : dist (poly k) c ^ 2 = dist (poly k₀) c ^ 2 := by rw [hdist_c k, hdist_c k₀]
    rw [hsq, hsq] at hq_sq hc_sq; linarith
  have hcol : Collinear ℝ (generalRegPolyVertices (c 0, c 1) r θ₀ n : Set (ℝ × ℝ)) := by
    rw [EuclideanGeometry.collinear_iff_exists_normal]
    refine ⟨(c 0 - q 0, c 1 - q 1), hu,
      (c 0 - q 0) * poly k₀ 0 + (c 1 - q 1) * poly k₀ 1, fun p hp ↦ ?_⟩
    rw [Finset.mem_coe, ← himg, Finset.mem_image] at hp
    obtain ⟨k, -, rfl⟩ := hp; exact hconst k
  exact generalRegPolyVertices_not_collinear hr.ne' hn hcol

/-- Item (1) (`main.tex:90`) for any canonical `Polygon.IsRegular` `2k`-gon (`1 ≤ k`) of
positive perimeter. -/
theorem parallelCoverSizes_isRegular_even {k : ℕ} (hk : 1 ≤ k)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter) :
    parallelCoverSizes (Finset.univ.image (fun i ↦ (poly i 0, poly i 1))) =
      {k, k + 1, 2 * k} := by
  obtain ⟨c, r, θ₀, hr, -, himg⟩ := exists_general_of_isRegular (by omega) hreg hper
  rw [himg, parallelCoverSizes_generalRegPoly_even hr hk]

/-- Item (2) (`main.tex:91`) for any canonical `Polygon.IsRegular` `(2k + 1)`-gon (`1 ≤ k`) of
positive perimeter. -/
theorem parallelCoverSizes_isRegular_odd {k : ℕ} (hk : 1 ≤ k)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k + 1)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter) :
    parallelCoverSizes (Finset.univ.image (fun i ↦ (poly i 0, poly i 1))) =
      {k + 1, 2 * k + 1} := by
  obtain ⟨c, r, θ₀, hr, -, himg⟩ := exists_general_of_isRegular (by omega) hreg hper
  rw [himg, parallelCoverSizes_generalRegPoly_odd hr hk]

/-- Regular heptagon spectrum (`main.tex:73-75`) for any canonical `Polygon.IsRegular`
`7`-gon of positive perimeter. -/
theorem parallelCoverSizes_isRegular_heptagon {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 7}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter) :
    parallelCoverSizes (Finset.univ.image (fun i ↦ (poly i 0, poly i 1))) = {4, 7} := by
  obtain ⟨c, r, θ₀, hr, -, himg⟩ := exists_general_of_isRegular (by omega) hreg hper
  rw [himg, parallelCoverSizes_generalRegPoly_heptagon hr]

/-- Item (3) (`main.tex:92`) for any canonical `Polygon.IsRegular` `(4k + 2)`-gon (`1 ≤ k`) of
positive perimeter together with the center `q` of its circumscribed circle. -/
theorem parallelCoverSizes_isRegular_centered_fourMulAddTwo {k : ℕ} (hk : 1 ≤ k)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (4 * k + 2)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ i : Fin (4 * k + 2), dist (poly i) q = dist (poly ⟨0, by omega⟩) q) :
    parallelCoverSizes (insert (q 0, q 1)
        (Finset.univ.image (fun i ↦ (poly i 0, poly i 1)))) =
      {2 * k + 1, 2 * k + 3, 4 * k + 3} := by
  obtain ⟨c, r, θ₀, hr, hdist_c, himg⟩ := exists_general_of_isRegular (by omega) hreg hper
  have hqc : q = c := eq_center_of_equidistant (by omega) hr hdist_c hq himg
  subst hqc
  rw [himg, ← generalCenteredRegPolyVertices_def]
  exact parallelCoverSizes_generalCenteredRegPoly_fourMulAddTwo hr hk

/-- Item (4) (`main.tex:93`) for any canonical `Polygon.IsRegular` `4k`-gon (`1 ≤ k`) of
positive perimeter together with the center `q` of its circumscribed circle. -/
theorem parallelCoverSizes_isRegular_centered_fourMul {k : ℕ} (hk : 1 ≤ k)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (4 * k)}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : ∀ i : Fin (4 * k), dist (poly i) q = dist (poly ⟨0, by omega⟩) q) :
    parallelCoverSizes (insert (q 0, q 1)
        (Finset.univ.image (fun i ↦ (poly i 0, poly i 1)))) =
      {2 * k + 1, 4 * k + 1} := by
  obtain ⟨c, r, θ₀, hr, hdist_c, himg⟩ := exists_general_of_isRegular (by omega) hreg hper
  have hqc : q = c := eq_center_of_equidistant (by omega) hr hdist_c hq himg
  subst hqc
  rw [himg, ← generalCenteredRegPolyVertices_def]
  exact parallelCoverSizes_generalCenteredRegPoly_fourMul hr hk

/-! ### Explicit `n = 7` heptagon chord parallel-cover theorem (`main.tex:74`) -/

/-- Explicit `n = 7` chord property (`main.tex:74`): if `q₁, q₂` are two distinct vertices of a
regular heptagon `(c, r, θ₀)` (`0 < r`) lying on a line `K`, then every parallel cover `G` of the
heptagon whose lines are parallel to `K` has cardinality `4`. -/
theorem heptagon_chord_parallelCover_card {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : 0 < r)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ generalRegPolyVertices c r θ₀ 7)
    (hq₂ : q₂ ∈ generalRegPolyVertices c r θ₀ 7) (hne : q₁ ≠ q₂)
    {K : PlaneLine} (hK₁ : q₁ ∈ K) (hK₂ : q₂ ∈ K)
    {G : Finset PlaneLine}
    (hG : IsParallelCover (generalRegPolyVertices c r θ₀ 7 : Set (ℝ × ℝ)) (G : Set PlaneLine))
    (hG_par : ∀ l ∈ G, AffineSubspace.Parallel l.1 K.1) :
    G.card = 4 := by
  classical
  rw [isParallelCover_iff] at hG
  let Q := generalRegPolyVertices c r θ₀ 7
  have hmem_sizes : G.card ∈ parallelCoverSizes Q := by
    rw [EuclideanGeometry.mem_parallelCoverCardinalities_iff]
    refine ⟨G, fun l₁ hl₁ l₂ hl₂ ↦ (parallel_iff_configuration_parallel l₁ l₂).mp
      (hG.1 l₁ hl₁ l₂ hl₂), hG.2.1, hG.2.2, rfl⟩
  rw [parallelCoverSizes_generalRegPoly_heptagon hr] at hmem_sizes
  obtain ⟨l₁, hl₁G, hq₁l₁⟩ := hG.2.1 q₁ hq₁
  have hl₁_eq : l₁ = K :=
    ((parallel_iff_configuration_parallel l₁ K).mp (hG_par l₁ hl₁G)).eq_of_mem hq₁l₁ hK₁
  have hK_mem : K ∈ G := hl₁_eq ▸ hl₁G
  choose f hf using hG.2.2
  have hle : (G.erase K).card ≤ ((Q.erase q₁).erase q₂).card := by
    refine Finset.card_le_card_of_injOn
      (fun l ↦ if hl : l ∈ G then f l hl else q₁) ?_ ?_
    · intro l hl
      obtain ⟨hl_ne, hlG⟩ := Finset.mem_erase.mp hl
      simp only [dite_eq_left hlG]
      have hf_not_K : f l hlG ∉ K := fun hfK ↦
        hl_ne (((parallel_iff_configuration_parallel l K).mp (hG_par l hlG)).eq_of_mem
          (hf l hlG).1 hfK)
      exact Finset.mem_erase.mpr ⟨fun hq₂_eq ↦ hf_not_K (hq₂_eq ▸ hK₂),
        Finset.mem_erase.mpr ⟨fun hq₁_eq ↦ hf_not_K (hq₁_eq ▸ hK₁), (hf l hlG).2⟩⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      obtain ⟨_, hl₁G⟩ := Finset.mem_erase.mp hl₁
      obtain ⟨_, hl₂G⟩ := Finset.mem_erase.mp hl₂
      simp only [dite_eq_left hl₁G, dite_eq_left hl₂G] at heq
      have hconf := (parallel_iff_configuration_parallel l₁ l₂).mp (hG.1 l₁ hl₁G l₂ hl₂G)
      exact hconf.eq_of_mem (hf l₁ hl₁G).1 (heq ▸ (hf l₂ hl₂G).1)
  have hQ_card : Q.card = 7 := generalRegPolyVertices_card hr.ne' (by omega)
  have hq₂_er : q₂ ∈ Q.erase q₁ := Finset.mem_erase.mpr ⟨hne.symm, hq₂⟩
  have her_card : ((Q.erase q₁).erase q₂).card = 5 := by
    rw [Finset.card_erase_of_mem hq₂_er, Finset.card_erase_of_mem hq₁, hQ_card]
  have hG_le : G.card ≤ 6 := by
    have h1 := Finset.card_erase_add_one hK_mem
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_sizes
  omega

/-- Existence of the `4`-line parallel cover parallel to a heptagon chord `K` (`main.tex:74`). -/
theorem heptagon_chord_exists_parallelCover {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : 0 < r)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ generalRegPolyVertices c r θ₀ 7)
    (hq₂ : q₂ ∈ generalRegPolyVertices c r θ₀ 7) (hne : q₁ ≠ q₂)
    {K : PlaneLine} (hK₁ : q₁ ∈ K) (hK₂ : q₂ ∈ K) :
    ∃ G : Finset PlaneLine,
      IsParallelCover (generalRegPolyVertices c r θ₀ 7 : Set (ℝ × ℝ)) (G : Set PlaneLine) ∧
        (∀ l ∈ G, AffineSubspace.Parallel l.1 K.1) ∧ G.card = 4 := by
  classical
  obtain ⟨u, hu, c₀, hK_eq⟩ := EuclideanGeometry.exists_normal_of_line K
  let Q := generalRegPolyVertices c r θ₀ 7
  let G : Finset PlaneLine :=
    (Q.image (fun p ↦ u.1 * p.1 + u.2 * p.2)).image (EuclideanGeometry.lineOfNormal u hu)
  have hpar_normal :
      ∀ d : ℝ, AffineSubspace.Parallel (EuclideanGeometry.lineOfNormal u hu d).1 K.1 := by
    intro d
    rw [parallel_iff_configuration_parallel, hK_eq]
    exact EuclideanGeometry.parallel_lineOfNormal_iff.mpr ⟨1, one_ne_zero, (one_smul ℝ u).symm⟩
  have hG : IsParallelCover (Q : Set (ℝ × ℝ)) (G : Set PlaneLine) := by
    rw [isParallelCover_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro l₁ hl₁ l₂ hl₂
      obtain ⟨d₁, -, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨d₂, -, rfl⟩ := Finset.mem_image.mp hl₂
      rw [parallel_iff_configuration_parallel]
      exact EuclideanGeometry.parallel_lineOfNormal_iff.mpr ⟨1, one_ne_zero, (one_smul ℝ u).symm⟩
    · intro q hqQ
      exact ⟨EuclideanGeometry.lineOfNormal u hu (u.1 * q.1 + u.2 * q.2),
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hqQ),
        EuclideanGeometry.mem_lineOfNormal.mpr rfl⟩
    · intro l hl
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨q, EuclideanGeometry.mem_lineOfNormal.mpr rfl, hqQ⟩
  have hG_par : ∀ l ∈ G, AffineSubspace.Parallel l.1 K.1 := by
    intro l hl
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hl
    exact hpar_normal d
  exact ⟨G, hG, hG_par,
    heptagon_chord_parallelCover_card hr hq₁ hq₂ hne hK₁ hK₂ hG hG_par⟩

/-- Literal `main.tex:74` set-cardinality theorem: the set of all lines parallel to a chord `K`
through two distinct vertices of a regular heptagon `(c, r, θ₀)` (`0 < r`) that meet the
heptagon is finite and has cardinality `4`. -/
theorem heptagon_chord_ncard_parallel_lines {c : ℝ × ℝ} {r θ₀ : ℝ} (hr : 0 < r)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ generalRegPolyVertices c r θ₀ 7)
    (hq₂ : q₂ ∈ generalRegPolyVertices c r θ₀ 7) (hne : q₁ ≠ q₂)
    {K : PlaneLine} (hK₁ : q₁ ∈ K) (hK₂ : q₂ ∈ K) :
    {l : PlaneLine | AffineSubspace.Parallel l.1 K.1 ∧
      ((l : Set (ℝ × ℝ)) ∩
        (generalRegPolyVertices c r θ₀ 7 : Set (ℝ × ℝ))).Nonempty}.Finite ∧
    {l : PlaneLine | AffineSubspace.Parallel l.1 K.1 ∧
      ((l : Set (ℝ × ℝ)) ∩
        (generalRegPolyVertices c r θ₀ 7 : Set (ℝ × ℝ))).Nonempty}.ncard = 4 := by
  obtain ⟨G, hG, hG_par, hG_card⟩ :=
    heptagon_chord_exists_parallelCover hr hq₁ hq₂ hne hK₁ hK₂
  rw [isParallelCover_iff] at hG
  let Q := generalRegPolyVertices c r θ₀ 7
  let S : Set PlaneLine := {l : PlaneLine | AffineSubspace.Parallel l.1 K.1 ∧
    ((l : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty}
  have hS_eq : S = (G : Set PlaneLine) := by
    ext l
    simp only [S, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨hl_par, q, hql, hqQ⟩
      obtain ⟨l', hl'G, hql'⟩ := hG.2.1 q hqQ
      have hll' : Configuration.Parallel (ℝ × ℝ) l l' :=
        ((parallel_iff_configuration_parallel l K).mp hl_par).trans
          ((parallel_iff_configuration_parallel l' K).mp (hG_par l' hl'G)).symm
      exact (hll'.eq_of_mem hql hql') ▸ hl'G
    · intro hlG
      exact ⟨hG_par l hlG, hG.2.2 l hlG⟩
  change S.Finite ∧ S.ncard = 4
  rw [hS_eq]
  exact ⟨G.finite_toSet, by rw [Set.ncard_coe_finset, hG_card]⟩

/-- Literal `main.tex:74` set-cardinality theorem for any canonical `Polygon.IsRegular` heptagon
of positive perimeter. -/
theorem heptagon_chord_isRegular_ncard_parallel_lines
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 7}
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hper : 0 < poly.perimeter)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ Finset.univ.image (fun i ↦ (poly i 0, poly i 1)))
    (hq₂ : q₂ ∈ Finset.univ.image (fun i ↦ (poly i 0, poly i 1))) (hne : q₁ ≠ q₂)
    {K : PlaneLine} (hK₁ : q₁ ∈ K) (hK₂ : q₂ ∈ K) :
    {l : PlaneLine | AffineSubspace.Parallel l.1 K.1 ∧
      ((l : Set (ℝ × ℝ)) ∩
        ((Finset.univ.image (fun i ↦ (poly i 0, poly i 1)) : Finset (ℝ × ℝ)) :
          Set (ℝ × ℝ))).Nonempty}.Finite ∧
    {l : PlaneLine | AffineSubspace.Parallel l.1 K.1 ∧
      ((l : Set (ℝ × ℝ)) ∩
        ((Finset.univ.image (fun i ↦ (poly i 0, poly i 1)) : Finset (ℝ × ℝ)) :
          Set (ℝ × ℝ))).Nonempty}.ncard = 4 := by
  obtain ⟨c, r, θ₀, hr, -, himg⟩ := exists_general_of_isRegular (by omega) hreg hper
  rw [himg] at hq₁ hq₂ ⊢
  exact heptagon_chord_ncard_parallel_lines hr hq₁ hq₂ hne hK₁ hK₂

/-- Concrete non-vacuity witness for the heptagon chord parallel-cover theorem (`main.tex:74`). -/
theorem heptagon_chord_nonvacuous :
    ∃ (c : ℝ × ℝ) (r θ₀ : ℝ) (q₁ q₂ : ℝ × ℝ) (K : PlaneLine) (G : Finset PlaneLine),
      0 < r ∧
      q₁ ∈ generalRegPolyVertices c r θ₀ 7 ∧ q₂ ∈ generalRegPolyVertices c r θ₀ 7 ∧
      q₁ ≠ q₂ ∧ q₁ ∈ K ∧ q₂ ∈ K ∧
      IsParallelCover (generalRegPolyVertices c r θ₀ 7 : Set (ℝ × ℝ)) (G : Set PlaneLine) ∧
      (∀ l ∈ G, AffineSubspace.Parallel l.1 K.1) ∧ G.card = 4 := by
  let q₁ := generalRegPolyVertex (0, 0) 1 0 7 0
  let q₂ := generalRegPolyVertex (0, 0) 1 0 7 1
  have hq₁ : q₁ ∈ generalRegPolyVertices (0, 0) 1 0 7 :=
    mem_generalRegPolyVertices_iff.mpr ⟨0, by omega, rfl⟩
  have hq₂ : q₂ ∈ generalRegPolyVertices (0, 0) 1 0 7 :=
    mem_generalRegPolyVertices_iff.mpr ⟨1, by omega, rfl⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    have hfst := congrArg Prod.fst heq
    dsimp [q₁, q₂] at hfst
    rw [generalRegPolyVertex_def, generalRegPolyVertex_def] at hfst
    simp only [zero_add, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Nat.cast_one, one_mul] at hfst
    have hlt : Real.cos (2 * Real.pi / 7) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
    rw [Real.cos_zero] at hlt
    exact hlt.ne hfst.symm
  let K : PlaneLine := EuclideanGeometry.lineOfNe hne
  obtain ⟨hK₁, hK₂⟩ := EuclideanGeometry.lineOfNe_spec hne
  obtain ⟨G, hG, hG_par, hG_card⟩ :=
    heptagon_chord_exists_parallelCover one_pos hq₁ hq₂ hne hK₁ hK₂
  exact ⟨(0, 0), 1, 0, q₁, q₂, K, G, one_pos, hq₁, hq₂, hne, hK₁, hK₂, hG, hG_par, hG_card⟩

private lemma perimeter_regular_unit_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (Polygon.regular n 0 1 0).perimeter := by
  rw [Polygon.perimeter_regular hn 0 zero_le_one 0]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hsin : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
      (div_lt_self Real.pi_pos hn_gt_one)
  positivity

/-- Concrete non-vacuity witness for `heptagon_chord_isRegular_ncard_parallel_lines` and
`parallelCoverSizes_isRegular_heptagon`. -/
theorem heptagon_chord_isRegular_nonvacuous :
    ∃ (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 7) (q₁ q₂ : ℝ × ℝ) (K : PlaneLine),
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      0 < poly.perimeter ∧
      q₁ ∈ Finset.univ.image (fun i ↦ (poly i 0, poly i 1)) ∧
      q₂ ∈ Finset.univ.image (fun i ↦ (poly i 0, poly i 1)) ∧
      q₁ ≠ q₂ ∧ q₁ ∈ K ∧ q₂ ∈ K := by
  let poly := Polygon.regular 7 0 1 0
  have hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation :=
    Polygon.isRegular_regular 7 0 zero_le_one 0
  have hper : 0 < poly.perimeter := perimeter_regular_unit_pos (by omega)
  let q₁ : ℝ × ℝ := (poly 0 0, poly 0 1)
  let q₂ : ℝ × ℝ := (poly 1 0, poly 1 1)
  have hq₁ : q₁ ∈ Finset.univ.image (fun i ↦ (poly i 0, poly i 1)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have hq₂ : q₂ ∈ Finset.univ.image (fun i ↦ (poly i 0, poly i 1)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  have hne : q₁ ≠ q₂ := by
    intro heq
    have hfst := congrArg Prod.fst heq
    dsimp [q₁, q₂, poly] at hfst
    rw [Polygon.regular_apply, Polygon.regular_apply] at hfst
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero,
      zero_div, Real.cos_zero, mul_one, one_mul, PiLp.zero_apply, ↓reduceIte] at hfst
    have hlt : Real.cos (2 * Real.pi / 7) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
    rw [Real.cos_zero] at hlt
    exact hlt.ne hfst.symm
  let K : PlaneLine := EuclideanGeometry.lineOfNe hne
  obtain ⟨hK₁, hK₂⟩ := EuclideanGeometry.lineOfNe_spec hne
  exact ⟨poly, q₁, q₂, K, hreg, hper, hq₁, hq₂, hne, hK₁, hK₂⟩

/-- Concrete non-vacuity witnesses for `parallelCoverSizes_isRegular_centered_fourMulAddTwo` and
`parallelCoverSizes_isRegular_centered_fourMul` at `k = 1`. -/
theorem isRegular_centered_nonvacuous :
    (∃ (poly : Polygon (EuclideanSpace ℝ (Fin 2)) (4 * 1 + 2))
        (q : EuclideanSpace ℝ (Fin 2)),
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      0 < poly.perimeter ∧
      (∀ i : Fin (4 * 1 + 2), dist (poly i) q = dist (poly ⟨0, by omega⟩) q)) ∧
    (∃ (poly : Polygon (EuclideanSpace ℝ (Fin 2)) (4 * 1))
        (q : EuclideanSpace ℝ (Fin 2)),
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      0 < poly.perimeter ∧
      (∀ i : Fin (4 * 1), dist (poly i) q = dist (poly ⟨0, by omega⟩) q)) := by
  refine ⟨⟨Polygon.regular (4 * 1 + 2) 0 1 0, 0,
    Polygon.isRegular_regular (4 * 1 + 2) 0 zero_le_one 0,
    perimeter_regular_unit_pos (by omega), fun i ↦ by
      rw [Polygon.dist_regular_center _ 0 zero_le_one 0 i,
        Polygon.dist_regular_center _ 0 zero_le_one 0 ⟨0, by omega⟩]⟩,
    ⟨Polygon.regular (4 * 1) 0 1 0, 0,
    Polygon.isRegular_regular (4 * 1) 0 zero_le_one 0,
    perimeter_regular_unit_pos (by omega), fun i ↦ by
      rw [Polygon.dist_regular_center _ 0 zero_le_one 0 i,
        Polygon.dist_regular_center _ 0 zero_le_one 0 ⟨0, by omega⟩]⟩⟩

end Papers.arxiv_2207_06230

end
