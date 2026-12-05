module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, "A Proof Without Words:
   Triangles in the Triangular Grid", arXiv:2211.00186 (v1), https://arxiv.org/abs/2211.00186v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2211_00186.Grid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Bijection Between 4-Element Subsets and Equilateral Grid Triangles

Formalization of Peter Kagey's Proof Without Words (`arXiv:2211.00186v1`, `main.tex` lines 22–43
and `assets/triangles_in_triangles_subset.pdf`, `assets/triangles_in_triangles.pdf`): an explicit
bijection between $4$-element subsets $\{A, B, C, D\} \subseteq \{1, 2, \dots, n + 2\}$ and all
equilateral triangles with vertices in the $n$-vertices-per-side triangular grid, yielding the
exact count $\binom{n + 2}{4}$.

## Main declarations

- `Papers.arxiv_2211_00186.fourSubsets`: the finite set of $4$-element subsets of
  `Finset.Icc 1 (n + 2)`, of cardinality `(n + 2).choose 4`.
- `Papers.arxiv_2211_00186.upwardSubTriangle`,
  `Papers.arxiv_2211_00186.inscribedTriangleVertices`,
  `Papers.arxiv_2211_00186.inscribedTriangle`: the bounding upward sub-triangle of side
  `B - 1 = s + t` at position `(xMin, yMin) = (C - B - 1, D - C - 1)` and its inscribed
  equilateral triangle with offset `s = A - 1` and complementary step `t = B - A`.
- `Papers.arxiv_2211_00186.subsetEquivEquilateralTrianglesInGrid`: the explicit equivalence
  between `fourSubsets n` and `equilateralTrianglesInGrid n`.
- `Papers.arxiv_2211_00186.exampleSubset`,
  `Papers.arxiv_2211_00186.subsetEquivEquilateralTrianglesInGrid_exampleSubset`: verification of
  the paper's $n = 10$, $\{4, 5, 8, 11\}$ illustration.
- `Papers.arxiv_2211_00186.card_equilateralTrianglesInGrid`: main theorem proving
  `(equilateralTrianglesInGrid n).card = (n + 2).choose 4` for all $n \in \mathbb{N}$ (strictly
  generalizing the paper's $n > 2$ hypothesis).

## Source correspondence

- Abstract (`main.tex:22–29`) and Figures (`assets/triangles_in_triangles_subset.pdf`,
  `assets/triangles_in_triangles.pdf`):
  `fourSubsets`, `upwardSubTriangle`, `inscribedTriangle`, `subsetEquivEquilateralTrianglesInGrid`,
  `exampleSubset_mem_fourSubsets`, `subsetEquivEquilateralTrianglesInGrid_exampleSubset`.
- Theorem (`main.tex:31–35`): `card_equilateralTrianglesInGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00186

/-! ### 1. Four-Element Subsets of `{1, ..., n + 2}` and Ordered Quadruples -/

/-- The finite set of $4$-element subsets of `{1, 2, ..., n + 2}`. -/
def fourSubsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (n + 2)).powersetCard 4

/-- Definitional unfolding of `fourSubsets`. -/
theorem fourSubsets_def (n : ℕ) :
    fourSubsets n = (Finset.Icc 1 (n + 2)).powersetCard 4 := by
  rfl

/-- Membership characterization for `fourSubsets n`. -/
@[simp, grind =]
theorem mem_fourSubsets_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ fourSubsets n ↔ S ⊆ Finset.Icc 1 (n + 2) ∧ S.card = 4 := by
  rw [fourSubsets_def, Finset.mem_powersetCard]

/-- Cardinality of `fourSubsets n` equals `(n + 2).choose 4`. -/
theorem card_fourSubsets (n : ℕ) : (fourSubsets n).card = (n + 2).choose 4 := by
  rw [fourSubsets_def, Finset.card_powersetCard, Nat.card_Icc]
  simp

/-- Predicate characterizing strictly increasing quadruples `(a, b, c, d)` inside
`{1, 2, ..., n + 2}`. -/
def IsFourChain (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  1 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 ≤ n + 2

/-- Definitional unfolding of `IsFourChain`. -/
theorem isFourChain_def (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) :
    IsFourChain n q =
      (1 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 ≤ n + 2) := by
  rfl

/-- Characterization of `IsFourChain`. -/
@[simp, grind =]
theorem isFourChain_iff {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    IsFourChain n q ↔
      1 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 ≤ n + 2 := by
  rw [isFourChain_def]

/-- Every strictly increasing quadruple `(a, b, c, d)` inside `{1, ..., n + 2}` defines a
$4$-element subset in `fourSubsets n`. -/
theorem mem_fourSubsets_of_isFourChain {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ}
    (hq : IsFourChain n q) : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) ∈ fourSubsets n := by
  rcases isFourChain_iff.mp hq with ⟨h1, h12, h23, h34, h4⟩
  rw [mem_fourSubsets_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rfl

private lemma finset_four_eq_of_orderEmb {n : ℕ} {S : Finset ℕ} (hS : S ∈ fourSubsets n) :
    let f := S.orderEmbOfFin (mem_fourSubsets_iff.mp hS).2
    S = {f 0, f 1, f 2, f 3} := by
  intro f
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hrange : x ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    rcases hrange with ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem _ _ _

/-- Canonical equivalence between $4$-element subsets of `{1, ..., n + 2}` and strictly
increasing quadruples `(A, B, C, D)` inside `{1, ..., n + 2}`. -/
def fourSubsetsEquivChain (n : ℕ) :
    { S : Finset ℕ // S ∈ fourSubsets n } ≃ { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q } where
  toFun S :=
    let f := S.1.orderEmbOfFin (mem_fourSubsets_iff.mp S.2).2
    ⟨(f 0, f 1, f 2, f 3), by
      have hsub := (mem_fourSubsets_iff.mp S.2).1
      have h0 : f 0 ∈ Finset.Icc 1 (n + 2) := hsub (Finset.orderEmbOfFin_mem _ _ 0)
      have h3 : f 3 ∈ Finset.Icc 1 (n + 2) := hsub (Finset.orderEmbOfFin_mem _ _ 3)
      rw [Finset.mem_Icc] at h0 h3
      exact ⟨h0.1, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2),
        f.strictMono (by decide : (2 : Fin 4) < 3), h3.2⟩⟩
  invFun q := ⟨{q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2}, mem_fourSubsets_of_isFourChain q.2⟩
  left_inv S := Subtype.ext (finset_four_eq_of_orderEmb S.2).symm
  right_inv q := by
    apply Subtype.ext
    rcases q with ⟨⟨a, b, c, d⟩, hq⟩
    set S : Finset ℕ := {a, b, c, d}
    have hS : S ∈ fourSubsets n := mem_fourSubsets_of_isFourChain hq
    rw [isFourChain_iff] at hq
    dsimp only at hq ⊢
    rcases hq with ⟨h1, hab, hbc, hcd, hd⟩
    let f := S.orderEmbOfFin (mem_fourSubsets_iff.mp hS).2
    have himage : ({f 0, f 1, f 2, f 3} : Finset ℕ) = S :=
      (finset_four_eq_of_orderEmb hS).symm
    have ha_mem : a ∈ ({f 0, f 1, f 2, f 3} : Finset ℕ) := by rw [himage]; simp [S]
    have hb_mem : b ∈ ({f 0, f 1, f 2, f 3} : Finset ℕ) := by rw [himage]; simp [S]
    have hc_mem : c ∈ ({f 0, f 1, f 2, f 3} : Finset ℕ) := by rw [himage]; simp [S]
    have hd_mem : d ∈ ({f 0, f 1, f 2, f 3} : Finset ℕ) := by rw [himage]; simp [S]
    have hf_mem : ∀ i : Fin 4, f i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S _ i
    have hf01 : f 0 < f 1 := f.strictMono (by decide)
    have hf12 : f 1 < f 2 := f.strictMono (by decide)
    have hf23 : f 2 < f 3 := f.strictMono (by decide)
    have hf0S := hf_mem 0
    have hf1S := hf_mem 1
    have hf2S := hf_mem 2
    have hf3S := hf_mem 3
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf0S hf1S hf2S hf3S
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem hc_mem hd_mem
    have hf0 : f 0 = a := by omega
    have hf1 : f 1 = b := by omega
    have hf2 : f 2 = c := by omega
    have hf3 : f 3 = d := by omega
    exact Prod.ext hf0 (Prod.ext hf1 (Prod.ext hf2 hf3))

/-- Evaluation of `fourSubsetsEquivChain` on an explicit ordered quadruple `{a, b, c, d}`. -/
theorem fourSubsetsEquivChain_symm_apply {n : ℕ}
    (q : { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q }) :
    ((fourSubsetsEquivChain n).symm q).1 = {q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} := by
  rfl

/-- Forward evaluation of `fourSubsetsEquivChain` on `{a, b, c, d}` for an ordered chain. -/
@[simp]
theorem fourSubsetsEquivChain_apply_eq {n : ℕ} (q : { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q }) :
    fourSubsetsEquivChain n ⟨{q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2},
      mem_fourSubsets_of_isFourChain q.2⟩ = q :=
  (fourSubsetsEquivChain n).right_inv q

/-! ### 2. Kagey's Bounding Upward Triangle and Inscribed Equilateral Triangle -/

/-- Lattice indices of the bounding upward sub-triangle of side `sideSteps` (so `sideSteps + 1`
vertices on each side) with bottom-left corner `(xMin, yMin)` and apex
`(xMin, yMin + sideSteps)`. -/
def upwardSubTriangle (xMin yMin sideSteps : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (xMin : ℤ) (xMin + sideSteps) ×ˢ
    Finset.Icc (yMin : ℤ) (yMin + sideSteps)).filter
    fun p ↦ p.1 + p.2 ≤ (xMin : ℤ) + (yMin : ℤ) + (sideSteps : ℤ)

/-- Definitional unfolding of `upwardSubTriangle`. -/
theorem upwardSubTriangle_def (xMin yMin sideSteps : ℕ) :
    upwardSubTriangle xMin yMin sideSteps =
      (Finset.Icc (xMin : ℤ) (xMin + sideSteps) ×ˢ
        Finset.Icc (yMin : ℤ) (yMin + sideSteps)).filter
        fun p ↦ p.1 + p.2 ≤ (xMin : ℤ) + (yMin : ℤ) + (sideSteps : ℤ) := by
  rfl

/-- Membership characterization for `upwardSubTriangle`. -/
@[simp, grind =]
theorem mem_upwardSubTriangle {xMin yMin sideSteps : ℕ} {p : ℤ × ℤ} :
    p ∈ upwardSubTriangle xMin yMin sideSteps ↔
      (xMin : ℤ) ≤ p.1 ∧ (yMin : ℤ) ≤ p.2 ∧
        p.1 + p.2 ≤ (xMin : ℤ) + (yMin : ℤ) + (sideSteps : ℤ) := by
  rw [upwardSubTriangle_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  omega

/-- Whenever `xMin + yMin + sideSteps < n`, the bounding upward sub-triangle lies entirely inside
`triangularGridIndices n`. -/
theorem upwardSubTriangle_subset_triangularGridIndices {n xMin yMin sideSteps : ℕ}
    (h : xMin + yMin + sideSteps < n) :
    upwardSubTriangle xMin yMin sideSteps ⊆ triangularGridIndices n := by
  intro p hp
  rw [mem_upwardSubTriangle] at hp
  rw [mem_triangularGridIndices]
  omega

/-- The three lattice vertices `(xMin + s, yMin)`, `(xMin + t, yMin + s)`, and `(xMin, yMin + t)`
inscribed along the bottom, right, and left boundary edges of the bounding upward sub-triangle
`upwardSubTriangle xMin yMin (s + t)`. -/
def inscribedTriangleVertices (xMin yMin s t : ℕ) : Finset (ℤ × ℤ) :=
  {((xMin : ℤ) + (s : ℤ), (yMin : ℤ)),
   ((xMin : ℤ) + (t : ℤ), (yMin : ℤ) + (s : ℤ)),
   ((xMin : ℤ), (yMin : ℤ) + (t : ℤ))}

/-- Definitional unfolding of `inscribedTriangleVertices`. -/
theorem inscribedTriangleVertices_def (xMin yMin s t : ℕ) :
    inscribedTriangleVertices xMin yMin s t =
      {((xMin : ℤ) + (s : ℤ), (yMin : ℤ)),
       ((xMin : ℤ) + (t : ℤ), (yMin : ℤ) + (s : ℤ)),
       ((xMin : ℤ), (yMin : ℤ) + (t : ℤ))} := by
  rfl

/-- Every vertex of `inscribedTriangleVertices xMin yMin s t` belongs to
`upwardSubTriangle xMin yMin (s + t)`. -/
theorem inscribedTriangleVertices_subset_upwardSubTriangle (xMin yMin s t : ℕ) :
    inscribedTriangleVertices xMin yMin s t ⊆ upwardSubTriangle xMin yMin (s + t) := by
  intro p hp
  rw [inscribedTriangleVertices_def] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rw [mem_upwardSubTriangle]
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega

/-- Every vertex of `inscribedTriangleVertices xMin yMin s t` lies on one of the three sides
(bottom `y = yMin`, right `x + y = xMin + yMin + s + t`, left `x = xMin`) of the bounding upward
triangle `upwardSubTriangle xMin yMin (s + t)`, and each of those three sides is attained. -/
theorem inscribedTriangleVertices_on_boundary (xMin yMin s t : ℕ) :
    (∀ p ∈ inscribedTriangleVertices xMin yMin s t,
      p.2 = (yMin : ℤ) ∨
        p.1 + p.2 = (xMin : ℤ) + (yMin : ℤ) + (s : ℤ) + (t : ℤ) ∨
        p.1 = (xMin : ℤ)) ∧
      (∃ p ∈ inscribedTriangleVertices xMin yMin s t, p.2 = (yMin : ℤ)) ∧
      (∃ p ∈ inscribedTriangleVertices xMin yMin s t,
        p.1 + p.2 = (xMin : ℤ) + (yMin : ℤ) + (s : ℤ) + (t : ℤ)) ∧
      (∃ p ∈ inscribedTriangleVertices xMin yMin s t, p.1 = (xMin : ℤ)) := by
  rw [inscribedTriangleVertices_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr rfl)
  · exact ⟨((xMin : ℤ) + (s : ℤ), (yMin : ℤ)), by simp, rfl⟩
  · exact ⟨((xMin : ℤ) + (t : ℤ), (yMin : ℤ) + (s : ℤ)), by simp, by dsimp only; omega⟩
  · exact ⟨((xMin : ℤ), (yMin : ℤ) + (t : ℤ)), by simp, rfl⟩

/-- The Euclidean $3$-element vertex set of the equilateral triangle parameterized by
`(xMin, yMin, s, t)`. -/
noncomputable def inscribedTriangle (xMin yMin s t : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (inscribedTriangleVertices xMin yMin s t).map gridEmbed

/-- Definitional unfolding of `inscribedTriangle`. -/
theorem inscribedTriangle_def (xMin yMin s t : ℕ) :
    inscribedTriangle xMin yMin s t = (inscribedTriangleVertices xMin yMin s t).map gridEmbed := by
  rfl

/-- Explicit $3$-element enumeration of `inscribedTriangle xMin yMin s t`. -/
@[simp, grind =]
theorem inscribedTriangle_eq (xMin yMin s t : ℕ) :
    inscribedTriangle xMin yMin s t =
      {gridEmbed ((xMin : ℤ) + (s : ℤ), (yMin : ℤ)),
       gridEmbed ((xMin : ℤ) + (t : ℤ), (yMin : ℤ) + (s : ℤ)),
       gridEmbed ((xMin : ℤ), (yMin : ℤ) + (t : ℤ))} := by
  simp [inscribedTriangle_def, inscribedTriangleVertices_def]

/-- For `1 ≤ t` and `xMin + yMin + s + t < n`, `inscribedTriangle xMin yMin s t` is an equilateral
triangle with vertices in `triangularGridPoints n`. -/
theorem inscribedTriangle_mem_equilateralTrianglesInGrid {n xMin yMin s t : ℕ}
    (ht : 1 ≤ t) (hbound : xMin + yMin + s + t < n) :
    inscribedTriangle xMin yMin s t ∈ equilateralTrianglesInGrid n := by
  rw [mem_equilateralTrianglesInGrid_iff]
  simp only [PaperLib.Metric.isEquilateralSet_iff]
  let p0 : ℤ × ℤ := ((xMin : ℤ) + (s : ℤ), (yMin : ℤ))
  let p1 : ℤ × ℤ := ((xMin : ℤ) + (t : ℤ), (yMin : ℤ) + (s : ℤ))
  let p2 : ℤ × ℤ := ((xMin : ℤ), (yMin : ℤ) + (t : ℤ))
  have hsub_ind : inscribedTriangleVertices xMin yMin s t ⊆ triangularGridIndices n :=
    (inscribedTriangleVertices_subset_upwardSubTriangle xMin yMin s t).trans
      (upwardSubTriangle_subset_triangularGridIndices (by omega))
  have hsub : inscribedTriangle xMin yMin s t ⊆ triangularGridPoints n := by
    rw [inscribedTriangle_def, triangularGridPoints_def]
    exact Finset.map_subset_map.mpr hsub_ind
  have hp01 : p0 ≠ p1 := fun h ↦ by
    simp only [p0, p1, Prod.mk.injEq] at h
    omega
  have hp02 : p0 ≠ p2 := fun h ↦ by
    simp only [p0, p2, Prod.mk.injEq] at h
    omega
  have hp12 : p1 ≠ p2 := fun h ↦ by
    simp only [p1, p2, Prod.mk.injEq] at h
    omega
  have hg01 : gridEmbed p0 ≠ gridEmbed p1 := gridEmbed.injective.ne hp01
  have hg02 : gridEmbed p0 ≠ gridEmbed p2 := gridEmbed.injective.ne hp02
  have hg12 : gridEmbed p1 ≠ gridEmbed p2 := gridEmbed.injective.ne hp12
  have hcard : (inscribedTriangle xMin yMin s t).card = 3 := by
    rw [inscribedTriangle_eq]
    rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hg01, hg02⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hg12),
      Finset.card_singleton]
  let rSq : ℝ := (s : ℝ) ^ 2 - (s : ℝ) * (t : ℝ) + (t : ℝ) ^ 2
  have hrSq_pos : 0 < rSq := by
    have h2 : 2 * rSq = (s : ℝ) ^ 2 + (t : ℝ) ^ 2 + ((s : ℝ) - (t : ℝ)) ^ 2 := by
      simp only [rSq]; ring
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith [sq_nonneg (s : ℝ), sq_nonneg ((s : ℝ) - (t : ℝ))]
  let r : ℝ := Real.sqrt rSq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrSq_pos
  have hd_eq : ∀ u v : ℤ × ℤ,
      latticeNormSq (u - v) = (s : ℤ) ^ 2 - (s : ℤ) * (t : ℤ) + (t : ℤ) ^ 2 →
        dist (gridEmbed u) (gridEmbed v) = r := by
    intro u v hnorm
    have hsq : dist (gridEmbed u) (gridEmbed v) ^ 2 = r ^ 2 := by
      rw [dist_sq_gridEmbed, hnorm, Real.sq_sqrt hrSq_pos.le]
      simp only [rSq]
      push_cast
      ring
    exact (sq_eq_sq₀ dist_nonneg hr_pos.le).mp hsq
  have h01_norm : latticeNormSq (p0 - p1) = (s : ℤ) ^ 2 - (s : ℤ) * (t : ℤ) + (t : ℤ) ^ 2 := by
    simp only [p0, p1, latticeNormSq_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have h02_norm : latticeNormSq (p0 - p2) = (s : ℤ) ^ 2 - (s : ℤ) * (t : ℤ) + (t : ℤ) ^ 2 := by
    simp only [p0, p2, latticeNormSq_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have h12_norm : latticeNormSq (p1 - p2) = (s : ℤ) ^ 2 - (s : ℤ) * (t : ℤ) + (t : ℤ) ^ 2 := by
    simp only [p1, p2, latticeNormSq_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have hdist01 : dist (gridEmbed p0) (gridEmbed p1) = r := hd_eq p0 p1 h01_norm
  have hdist02 : dist (gridEmbed p0) (gridEmbed p2) = r := hd_eq p0 p2 h02_norm
  have hdist12 : dist (gridEmbed p1) (gridEmbed p2) = r := hd_eq p1 p2 h12_norm
  refine ⟨hsub, hcard, r, hr_pos, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe, inscribedTriangle_eq] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact hdist01
  · exact hdist02
  · exact (dist_comm _ _).trans hdist01
  · exact (hxy rfl).elim
  · exact hdist12
  · exact (dist_comm _ _).trans hdist02
  · exact (dist_comm _ _).trans hdist12
  · exact (hxy rfl).elim

/-! ### 3. Parameter Equivalence and Main Bijection -/

/-- Predicate characterizing canonical grid triangle coordinates `(xMin, yMin, s, t)` inside the
`n`-vertices-per-side triangular grid. -/
def IsGridTriangleCoord (n : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Prop :=
  1 ≤ p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 < n

/-- Definitional unfolding of `IsGridTriangleCoord`. -/
theorem isGridTriangleCoord_def (n : ℕ) (p : ℕ × ℕ × ℕ × ℕ) :
    IsGridTriangleCoord n p = (1 ≤ p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 < n) := by
  rfl

/-- Characterization of `IsGridTriangleCoord`. -/
@[simp, grind =]
theorem isGridTriangleCoord_iff {n : ℕ} {p : ℕ × ℕ × ℕ × ℕ} :
    IsGridTriangleCoord n p ↔ 1 ≤ p.2.2.2 ∧ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 < n := by
  rw [isGridTriangleCoord_def]

/-- Kagey's two-sub-triangle parameter correspondence between strictly increasing quadruples
`(A, B, C, D)` in `{1, ..., n + 2}` and canonical triangle coordinates `(xMin, yMin, s, t)` given by
`xMin = C - B - 1`, `yMin = D - C - 1`, `s = A - 1`, `t = B - A`. -/
def chainEquivGridCoord (n : ℕ) :
    { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q } ≃
      { p : ℕ × ℕ × ℕ × ℕ // IsGridTriangleCoord n p } where
  toFun q :=
    ⟨(q.1.2.2.1 - q.1.2.1 - 1, q.1.2.2.2 - q.1.2.2.1 - 1, q.1.1 - 1, q.1.2.1 - q.1.1), by
      rcases q with ⟨⟨a, b, c, d⟩, hq⟩
      rw [isFourChain_iff] at hq
      dsimp only at hq ⊢
      exact isGridTriangleCoord_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  invFun p :=
    ⟨(p.1.2.2.1 + 1, p.1.2.2.1 + p.1.2.2.2 + 1,
        p.1.2.2.1 + p.1.2.2.2 + p.1.1 + 2, p.1.2.2.1 + p.1.2.2.2 + p.1.1 + p.1.2.1 + 3), by
      rcases p with ⟨⟨xMin, yMin, s, t⟩, hp⟩
      rw [isGridTriangleCoord_iff] at hp
      dsimp only at hp ⊢
      exact isFourChain_iff.mpr
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
         by dsimp only; omega, by dsimp only; omega⟩⟩
  left_inv q := by
    apply Subtype.ext
    rcases q with ⟨⟨a, b, c, d⟩, hq⟩
    rw [isFourChain_iff] at hq
    dsimp only at hq ⊢
    ext <;> dsimp only <;> omega
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨xMin, yMin, s, t⟩, hp⟩
    rw [isGridTriangleCoord_iff] at hp
    dsimp only at hp ⊢
    ext <;> dsimp only <;> omega

/-- Coordinate formula for `chainEquivGridCoord`. -/
@[simp]
theorem chainEquivGridCoord_apply {n : ℕ} (q : { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q }) :
    (chainEquivGridCoord n q).1 =
      (q.1.2.2.1 - q.1.2.1 - 1, q.1.2.2.2 - q.1.2.2.1 - 1, q.1.1 - 1, q.1.2.1 - q.1.1) := by
  rfl

/-- Brace identities from Kagey's second figure (`assets/triangles_in_triangles.pdf`): for a
chain `(A, B, C, D)`, the bounding upward triangle has bottom-edge length `B - 1` (`B` vertices),
its apex lies at `C - B` dots from the left grid boundary (`xMin + 1 = C - B`), and `n + 3 - D`
dots from the right grid boundary (`n - (xMin + yMin + s + t) = n + 3 - D`). -/
theorem chainEquivGridCoord_brace_identities {n : ℕ}
    (q : { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q }) :
    let p := (chainEquivGridCoord n q).1
    p.2.2.1 + p.2.2.2 + 1 = q.1.2.1 ∧
      p.1 + 1 = q.1.2.2.1 - q.1.2.1 ∧
      n - (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) = n + 3 - q.1.2.2.2 := by
  rcases q with ⟨⟨a, b, c, d⟩, hq⟩
  rw [isFourChain_iff] at hq
  dsimp only at hq ⊢
  simp only [chainEquivGridCoord_apply]
  refine ⟨by omega, by omega, by omega⟩

/-- Map from canonical grid coordinates `(xMin, yMin, s, t)` to equilateral triangles in
`triangularGridPoints n`. -/
noncomputable def gridCoordToTriangle (n : ℕ)
    (p : { p : ℕ × ℕ × ℕ × ℕ // IsGridTriangleCoord n p }) :
    { T : Finset (EuclideanSpace ℝ (Fin 2)) // T ∈ equilateralTrianglesInGrid n } :=
  ⟨inscribedTriangle p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2,
    inscribedTriangle_mem_equilateralTrianglesInGrid
      (isGridTriangleCoord_iff.mp p.2).1 (isGridTriangleCoord_iff.mp p.2).2⟩

/-- Explicit formula for `gridCoordToTriangle`. -/
@[simp, grind =]
theorem gridCoordToTriangle_coe {n : ℕ}
    (p : { p : ℕ × ℕ × ℕ × ℕ // IsGridTriangleCoord n p }) :
    (gridCoordToTriangle n p).1 = inscribedTriangle p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 := by
  rfl

private lemma gridCoordToTriangle_bijective (n : ℕ) :
    Function.Bijective (gridCoordToTriangle n) := by
  have inj : Function.Injective (gridCoordToTriangle n) := by
    rintro ⟨⟨x1, y1, s1, t1⟩, hp1⟩ ⟨⟨x2, y2, s2, t2⟩, hp2⟩ h
    have hp1' := isGridTriangleCoord_iff.mp hp1
    have hp2' := isGridTriangleCoord_iff.mp hp2
    have hT : inscribedTriangle x1 y1 s1 t1 = inscribedTriangle x2 y2 s2 t2 :=
      congrArg Subtype.val h
    have hmem := inscribedTriangle_mem_equilateralTrianglesInGrid hp1'.1 hp1'.2
    obtain ⟨hsub, hcard, r, hr⟩ := mem_equilateralTrianglesInGrid_iff.mp hmem
    have hpts : ∀ x ∈ inscribedTriangle x1 y1 s1 t1, ∃ p : ℤ × ℤ, gridEmbed p = x := by
      intro x hx
      obtain ⟨p, _, hp⟩ := mem_triangularGridPoints.mp (hsub hx)
      exact ⟨p, hp⟩
    obtain ⟨q₀, _, huniq⟩ := exists_unique_canonical_triangle_params hcard r hr hpts
    have h1 := huniq ((x1 : ℤ), (y1 : ℤ), s1, t1) ⟨hp1'.1, by simp [inscribedTriangle_eq]⟩
    have h2 := huniq ((x2 : ℤ), (y2 : ℤ), s2, t2)
      ⟨hp2'.1, by rw [hT]; simp [inscribedTriangle_eq]⟩
    have heq := h1.trans h2.symm
    have hx : x1 = x2 := by
      have hfst : (x1 : ℤ) = (x2 : ℤ) := congrArg Prod.fst heq
      exact_mod_cast hfst
    have hy : y1 = y2 := by
      have hsnd : (y1 : ℤ) = (y2 : ℤ) := congrArg (fun z : ℤ × ℤ × ℕ × ℕ ↦ z.2.1) heq
      exact_mod_cast hsnd
    have hs : s1 = s2 := congrArg (fun z : ℤ × ℤ × ℕ × ℕ ↦ z.2.2.1) heq
    have ht : t1 = t2 := congrArg (fun z : ℤ × ℤ × ℕ × ℕ ↦ z.2.2.2) heq
    apply Subtype.ext
    exact Prod.ext hx (Prod.ext hy (Prod.ext hs ht))
  have surj : Function.Surjective (gridCoordToTriangle n) := by
    rintro ⟨T, hT⟩
    obtain ⟨hsub, hcard, r, hr⟩ := mem_equilateralTrianglesInGrid_iff.mp hT
    have hpts : ∀ x ∈ T, ∃ p : ℤ × ℤ, gridEmbed p = x := by
      intro x hx
      obtain ⟨p, _, hp⟩ := mem_triangularGridPoints.mp (hsub hx)
      exact ⟨p, hp⟩
    obtain ⟨⟨xMin, yMin, s, t⟩, ⟨ht, hTeq⟩, _⟩ :=
      exists_unique_canonical_triangle_params hcard r hr hpts
    have hmem_T : ∀ v ∈ ({(xMin + (s : ℤ), yMin),
        (xMin + (t : ℤ), yMin + (s : ℤ)), (xMin, yMin + (t : ℤ))} : Finset (ℤ × ℤ)),
        v ∈ triangularGridIndices n := by
      intro v hv
      have hgv : gridEmbed v ∈ T := by
        rw [hTeq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl <;> simp
      obtain ⟨p, hp, hpe⟩ := mem_triangularGridPoints.mp (hsub hgv)
      rw [gridEmbed.injective hpe] at hp
      exact hp
    have h0 := mem_triangularGridIndices.mp (hmem_T (xMin + (s : ℤ), yMin) (by simp))
    have h1 := mem_triangularGridIndices.mp
      (hmem_T (xMin + (t : ℤ), yMin + (s : ℤ)) (by simp))
    have h2 := mem_triangularGridIndices.mp (hmem_T (xMin, yMin + (t : ℤ)) (by simp))
    have hx0 : 0 ≤ xMin := h2.1
    have hy0 : 0 ≤ yMin := h0.2.1
    have hsum_lt : xMin.toNat + yMin.toNat + s + t < n := by
      have h1sum := h1.2.2
      dsimp only at h1sum
      omega
    refine ⟨⟨(xMin.toNat, yMin.toNat, s, t), isGridTriangleCoord_iff.mpr ⟨ht, hsum_lt⟩⟩,
      Subtype.ext ?_⟩
    simp only [gridCoordToTriangle_coe, inscribedTriangle_eq]
    have hx_cast : (xMin.toNat : ℤ) = xMin := by omega
    have hy_cast : (yMin.toNat : ℤ) = yMin := by omega
    rw [hx_cast, hy_cast, hTeq]
  exact ⟨inj, surj⟩

/-- Bijection between canonical grid coordinates `(xMin, yMin, s, t)` and
`equilateralTrianglesInGrid n`. -/
noncomputable def gridCoordEquivTriangles (n : ℕ) :
    { p : ℕ × ℕ × ℕ × ℕ // IsGridTriangleCoord n p } ≃
      { T : Finset (EuclideanSpace ℝ (Fin 2)) // T ∈ equilateralTrianglesInGrid n } :=
  Equiv.ofBijective (gridCoordToTriangle n) (gridCoordToTriangle_bijective n)

/-- Evaluation of `gridCoordEquivTriangles`. -/
@[simp, grind =]
theorem gridCoordEquivTriangles_apply {n : ℕ}
    (p : { p : ℕ × ℕ × ℕ × ℕ // IsGridTriangleCoord n p }) :
    (gridCoordEquivTriangles n p).1 = inscribedTriangle p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 := by
  rfl

/-- **Kagey's Proof Without Words bijection**: explicit equivalence between $4$-element subsets of
`{1, 2, ..., n + 2}` and all equilateral triangles with vertices in `triangularGridPoints n`. -/
noncomputable def subsetEquivEquilateralTrianglesInGrid (n : ℕ) :
    { S : Finset ℕ // S ∈ fourSubsets n } ≃
      { T : Finset (EuclideanSpace ℝ (Fin 2)) // T ∈ equilateralTrianglesInGrid n } :=
  (fourSubsetsEquivChain n).trans
    ((chainEquivGridCoord n).trans (gridCoordEquivTriangles n))

/-- Evaluation formula for `subsetEquivEquilateralTrianglesInGrid` on an ordered chain
`{A, B, C, D}`. -/
theorem subsetEquivEquilateralTrianglesInGrid_chain {n : ℕ}
    (q : { q : ℕ × ℕ × ℕ × ℕ // IsFourChain n q }) :
    (subsetEquivEquilateralTrianglesInGrid n ((fourSubsetsEquivChain n).symm q)).1 =
      inscribedTriangle (q.1.2.2.1 - q.1.2.1 - 1) (q.1.2.2.2 - q.1.2.2.1 - 1)
        (q.1.1 - 1) (q.1.2.1 - q.1.1) := by
  simp [subsetEquivEquilateralTrianglesInGrid]

/-! ### 4. Paper Example (`n = 10`, `{4, 5, 8, 11}`) and Main Theorem -/

/-- The concrete $4$-element subset `{4, 5, 8, 11}` illustrated in the abstract and figures of the
paper for `n = 10`. -/
def exampleSubset : Finset ℕ := {4, 5, 8, 11}

/-- Definitional unfolding of `exampleSubset`. -/
theorem exampleSubset_def : exampleSubset = {4, 5, 8, 11} := by rfl

/-- `exampleSubset` belongs to `fourSubsets 10`. -/
theorem exampleSubset_mem_fourSubsets : exampleSubset ∈ fourSubsets 10 := by
  rw [exampleSubset_def]
  exact mem_fourSubsets_of_isFourChain (n := 10) (q := (4, 5, 8, 11))
    (isFourChain_iff.mpr (by decide))

/-- Under Kagey's bijection for `n = 10`, `{4, 5, 8, 11}` maps to the equilateral triangle with
lattice vertices `(5, 2)`, `(3, 5)`, and `(2, 3)` inside the $5$-vertex-per-side bounding
sub-triangle at `(2, 2)` whose apex `(2, 6)` sits `3 = C - B` dots from the left edge and
`2 = n + 3 - D` dots from the right edge. -/
theorem subsetEquivEquilateralTrianglesInGrid_exampleSubset :
    (subsetEquivEquilateralTrianglesInGrid 10 ⟨exampleSubset, exampleSubset_mem_fourSubsets⟩).1 =
      {gridEmbed (5, 2), gridEmbed (3, 5), gridEmbed (2, 3)} := by
  let q : { q : ℕ × ℕ × ℕ × ℕ // IsFourChain 10 q } :=
    ⟨(4, 5, 8, 11), isFourChain_iff.mpr (by decide)⟩
  have hsub : (⟨exampleSubset, exampleSubset_mem_fourSubsets⟩ :
      { S : Finset ℕ // S ∈ fourSubsets 10 }) = (fourSubsetsEquivChain 10).symm q := by
    apply Subtype.ext
    dsimp only
    rw [exampleSubset_def, fourSubsetsEquivChain_symm_apply]
  rw [hsub, subsetEquivEquilateralTrianglesInGrid_chain]
  norm_num [inscribedTriangle_eq]

/-- **Main Theorem**: For every $n \in \mathbb{N}$ (and in particular for $n > 2$), there are
exactly $\binom{n + 2}{4}$ equilateral triangles with vertices in the regular triangular grid
with $n$ vertices on each side. -/
theorem card_equilateralTrianglesInGrid (n : ℕ) :
    (equilateralTrianglesInGrid n).card = (n + 2).choose 4 := by
  calc
    (equilateralTrianglesInGrid n).card
      = Fintype.card { T : Finset (EuclideanSpace ℝ (Fin 2)) //
          T ∈ equilateralTrianglesInGrid n } :=
        (Fintype.card_coe (equilateralTrianglesInGrid n)).symm
    _ = Fintype.card { S : Finset ℕ // S ∈ fourSubsets n } :=
        Fintype.card_congr (subsetEquivEquilateralTrianglesInGrid n).symm
    _ = (fourSubsets n).card := Fintype.card_coe (fourSubsets n)
    _ = (n + 2).choose 4 := card_fourSubsets n

/-- Non-vacuity check at $n = 2$: there is $1$ equilateral triangle in the $2$-per-side grid. -/
theorem card_equilateralTrianglesInGrid_two : (equilateralTrianglesInGrid 2).card = 1 := by
  rw [card_equilateralTrianglesInGrid]
  decide

/-- Non-vacuity check at $n = 3$: there are $5$ equilateral triangles in the $3$-per-side grid. -/
theorem card_equilateralTrianglesInGrid_three : (equilateralTrianglesInGrid 3).card = 5 := by
  rw [card_equilateralTrianglesInGrid]
  decide

/-- Exact count at $n = 10$ (matching the example grid size in the paper):
$\binom{12}{4} = 495$ equilateral triangles. -/
theorem card_equilateralTrianglesInGrid_ten : (equilateralTrianglesInGrid 10).card = 495 := by
  rw [card_equilateralTrianglesInGrid]
  decide

end Papers.arxiv_2211_00186
