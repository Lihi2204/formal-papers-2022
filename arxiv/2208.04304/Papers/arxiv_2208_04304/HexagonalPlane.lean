module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.BarycentricQC

import Mathlib.Topology.LocallyFinite

/-!
# The Standard Infinite Equilateral Hexagonal Geodesic Triangulated Plane

This module constructs in Lean with standard axioms the standard infinite equilateral hexagonal
geodesic triangulated plane on vertex set $\mathbb{Z} \times \mathbb{Z}$, together with its
canonical piecewise-affine realization into $\mathbb{C}$, positive-dilation discrete conformal
family, exact unit edge lengths, equilateral $\pi / 3$ interior angles, and uniform metric
predicates for Song Dai's paper *A Remark on the Rigidity of Delaunay Triangulated Plane*
(`arXiv:2208.04304v1`).

## Main declarations

- Combinatorial hexagonal plane complex on $\mathbb{Z} \times \mathbb{Z}$:
  `hexLowerTri`, `hexUpperTri`, `hexPlaneComplex`, `mem_hexPlaneComplex_iff`,
  `hexPlaneComplex_adj_iff`, `isTriangle_hexPlaneComplex_iff`, `isPure_hexPlaneComplex`,
  `isLinkCycle_vertexLink_hexPlaneComplex`, `isLocallyFiniteSurface_hexPlaneComplex`.
- Equilateral lattice realization, Courant hat inverse, and geodesic homeomorphism:
  `hexPlaneVertex`, `hexPlaneMap`, `hexPlaneMap_vertex`, `hexPlaneMap_eq_baryEmbedding`,
  `hexShear`, `hexSquareInv`, `continuous_hexSquareInv`, `hexPlaneHomeomorph`,
  `isGeodesicEmbedding_hexPlaneMap`, `isGeodesicHomeomorphism_hexPlaneMap`.
- Positive dilations and constant conformal scaling:
  `isGeodesicHomeomorphism_scale_hexPlaneMap`, `isGeodesicEmbedding_scale_hexPlaneMap`,
  `inducedMetric_scale_hexPlaneMap`, `isDiscretelyConformal_scale_hexPlaneMap`.
- Exact unit edge lengths, $\pi / 3$ angles, and uniform metric predicates:
  `inducedMetric_hexPlaneMap_of_adj`, `triAngle_hexPlaneMap_of_isTriangle`,
  `isPLMetric_hexPlaneMap`, `isFlatPLMetric_hexPlaneMap`,
  `isUniformlyNondegenerate_hexPlaneMap`, `isUniformlyNondegenerate_hexPlaneMap_pi_div_six`,
  `isUniformlyNondegenerate_hexPlaneMap_pi_div_twelve`, `isUniformlyAcute_hexPlaneMap`,
  `isUniformlyDelaunay_hexPlaneMap`, `isDelaunay_hexPlaneMap` (and positive-dilation counterparts,
  all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 1, line 102: the standard hexagonal triangulation of the plane with unit edge lengths
  $l \equiv 1$, serving as the canonical infinite intended-domain witness for
  `\label{main acute}` (lines 103--105) and `\label{main Delaunay}` (lines 107--109).
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Real

/-! ### 1. Combinatorial Hexagonal Triangulation on `ℤ × ℤ` -/

section HexagonalComplex

/-- The lower-left model triangle `{(m, n), (m + 1, n), (m, n + 1)}` in grid cell `(m, n)`. -/
def hexLowerTri (m n : ℤ) : Finset (ℤ × ℤ) :=
  {(m, n), (m + 1, n), (m, n + 1)}

/-- Definitional equation for `hexLowerTri`. -/
lemma hexLowerTri_def (m n : ℤ) :
    hexLowerTri m n = {(m, n), (m + 1, n), (m, n + 1)} := by rfl

/-- Membership characterization for `hexLowerTri m n`. -/
@[simp, grind =]
lemma mem_hexLowerTri_iff {m n : ℤ} {p : ℤ × ℤ} :
    p ∈ hexLowerTri m n ↔ p = (m, n) ∨ p = (m + 1, n) ∨ p = (m, n + 1) := by
  simp [hexLowerTri]

/-- Every lower-left grid triangle has cardinality `3`. -/
lemma card_hexLowerTri (m n : ℤ) : (hexLowerTri m n).card = 3 := by
  rw [hexLowerTri_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- The upper-right model triangle `{(m + 1, n), (m + 1, n + 1), (m, n + 1)}` in grid cell
`(m, n)`. -/
def hexUpperTri (m n : ℤ) : Finset (ℤ × ℤ) :=
  {(m + 1, n), (m + 1, n + 1), (m, n + 1)}

/-- Definitional equation for `hexUpperTri`. -/
lemma hexUpperTri_def (m n : ℤ) :
    hexUpperTri m n = {(m + 1, n), (m + 1, n + 1), (m, n + 1)} := by rfl

/-- Membership characterization for `hexUpperTri m n`. -/
@[simp, grind =]
lemma mem_hexUpperTri_iff {m n : ℤ} {p : ℤ × ℤ} :
    p ∈ hexUpperTri m n ↔ p = (m + 1, n) ∨ p = (m + 1, n + 1) ∨ p = (m, n + 1) := by
  simp [hexUpperTri]

/-- Every upper-right grid triangle has cardinality `3`. -/
lemma card_hexUpperTri (m n : ℤ) : (hexUpperTri m n).card = 3 := by
  rw [hexUpperTri_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private lemma hexPlaneFaces_isRelLowerSet :
    IsRelLowerSet
      {σ : Finset (ℤ × ℤ) | σ.Nonempty ∧
        ∃ m n : ℤ, σ ⊆ hexLowerTri m n ∨ σ ⊆ hexUpperTri m n}
      Finset.Nonempty := by
  rintro σ ⟨hσ, m, n, hsub⟩
  refine ⟨hσ, fun {τ} hτσ hτ ↦ ⟨hτ, m, n, ?_⟩⟩
  exact hsub.imp (fun h ↦ hτσ.trans h) (fun h ↦ hτσ.trans h)

private lemma hexPlaneFaces_singleton_mem (v : ℤ × ℤ) :
    ({v} : Finset (ℤ × ℤ)) ∈
      {σ : Finset (ℤ × ℤ) | σ.Nonempty ∧
        ∃ m n : ℤ, σ ⊆ hexLowerTri m n ∨ σ ⊆ hexUpperTri m n} :=
  ⟨Finset.singleton_nonempty v, v.1, v.2,
    Or.inl (Finset.singleton_subset_iff.mpr (by simp))⟩

/-- The infinite combinatorial hexagonal triangulation of the plane on vertex set `ℤ × ℤ`,
generated by `hexLowerTri m n` and `hexUpperTri m n` over all `(m, n) : ℤ × ℤ`. -/
def hexPlaneComplex : AbstractSimplicialComplex (ℤ × ℤ) where
  faces := {σ : Finset (ℤ × ℤ) | σ.Nonempty ∧
    ∃ m n : ℤ, σ ⊆ hexLowerTri m n ∨ σ ⊆ hexUpperTri m n}
  isRelLowerSet_faces := hexPlaneFaces_isRelLowerSet
  singleton_mem := hexPlaneFaces_singleton_mem

/-- Definitional description of the face set of `hexPlaneComplex`. -/
lemma faces_hexPlaneComplex :
    hexPlaneComplex.faces = {σ : Finset (ℤ × ℤ) | σ.Nonempty ∧
      ∃ m n : ℤ, σ ⊆ hexLowerTri m n ∨ σ ⊆ hexUpperTri m n} := by rfl

/-- Face membership characterization for `hexPlaneComplex`. -/
@[simp, grind =]
theorem mem_hexPlaneComplex_iff {σ : Finset (ℤ × ℤ)} :
    σ ∈ hexPlaneComplex ↔
      σ.Nonempty ∧ ∃ m n : ℤ, σ ⊆ hexLowerTri m n ∨ σ ⊆ hexUpperTri m n := by rfl

/-- Every lower-left grid triangle is a face of `hexPlaneComplex`. -/
lemma hexLowerTri_mem_hexPlaneComplex (m n : ℤ) : hexLowerTri m n ∈ hexPlaneComplex :=
  ⟨⟨(m, n), by simp⟩, m, n, Or.inl Finset.Subset.rfl⟩

/-- Every upper-right grid triangle is a face of `hexPlaneComplex`. -/
lemma hexUpperTri_mem_hexPlaneComplex (m n : ℤ) : hexUpperTri m n ∈ hexPlaneComplex :=
  ⟨⟨(m + 1, n), by simp⟩, m, n, Or.inr Finset.Subset.rfl⟩

/-- `hexPlaneComplex` is pure of dimension `2`. -/
theorem isPure_hexPlaneComplex : hexPlaneComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, m, n, hsub | hsub⟩ := mem_hexPlaneComplex_iff.mp hσ
  · exact ⟨hexLowerTri m n, hexLowerTri_mem_hexPlaneComplex m n, hsub, card_hexLowerTri m n⟩
  · exact ⟨hexUpperTri m n, hexUpperTri_mem_hexPlaneComplex m n, hsub, card_hexUpperTri m n⟩

/-- Characterization of $1$-skeleton adjacency in `hexPlaneComplex` by the six lattice unit steps
`(±1, 0)`, `(0, ±1)`, `(-1, 1)`, and `(1, -1)`. -/
theorem hexPlaneComplex_adj_iff {u v : ℤ × ℤ} :
    hexPlaneComplex.oneSkeleton.Adj u v ↔
      u ≠ v ∧ -1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1 ∧
        -1 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 1 ∧
        -1 ≤ (v.1 - u.1) + (v.2 - u.2) ∧ (v.1 - u.1) + (v.2 - u.2) ≤ 1 := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_hexPlaneComplex_iff]
  constructor
  · rintro ⟨huv, _, m, n, hsub | hsub⟩
    · have hu := mem_hexLowerTri_iff.mp (hsub (Finset.mem_insert_self u {v}))
      have hv := mem_hexLowerTri_iff.mp
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
    · have hu := mem_hexUpperTri_iff.mp (hsub (Finset.mem_insert_self u {v}))
      have hv := mem_hexUpperTri_iff.mp
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
  · rintro ⟨huv, h1, h2, h3, h4, h5, h6⟩
    refine ⟨huv, Finset.insert_nonempty _ _, ?_⟩
    have hcases : (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) ∨
        (v = (u.1 - 1, u.2 + 1) ∨ v = (u.1 - 1, u.2)) ∨
        (v = (u.1, u.2 - 1) ∨ v = (u.1 + 1, u.2 - 1)) := by
      rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
      have hne : a ≠ c ∨ b ≠ d := by
        by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)
      simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 ⊢; omega
    rcases hcases with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact ⟨u.1, u.2, Or.inl (by intro p hp; simp at hp ⊢; tauto)⟩
    · exact ⟨u.1, u.2, Or.inl (by intro p hp; simp at hp ⊢; tauto)⟩
    · exact ⟨u.1 - 1, u.2, Or.inl (by intro p hp; simp at hp ⊢; tauto)⟩
    · exact ⟨u.1 - 1, u.2, Or.inl (by intro p hp; simp at hp ⊢; tauto)⟩
    · exact ⟨u.1, u.2 - 1, Or.inl (by intro p hp; simp at hp ⊢; tauto)⟩
    · exact ⟨u.1, u.2 - 1, Or.inl (by intro p hp; simp at hp ⊢; tauto)⟩

/-- Three vertices `u, v, w : ℤ × ℤ` form a combinatorial triangle of `hexPlaneComplex` if and only
if `{u, v, w}` equals `hexLowerTri m n` or `hexUpperTri m n` for some `(m, n) : ℤ × ℤ`. -/
theorem isTriangle_hexPlaneComplex_iff {u v w : ℤ × ℤ} :
    IsTriangle hexPlaneComplex u v w ↔
      ∃ m n : ℤ, ({u, v, w} : Finset (ℤ × ℤ)) = hexLowerTri m n ∨
        ({u, v, w} : Finset (ℤ × ℤ)) = hexUpperTri m n := by
  rw [isTriangle_iff]
  constructor
  · rintro ⟨huv, hvw, hwu, hmem⟩
    have hcard : ({u, v, w} : Finset (ℤ × ℤ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
        Finset.card_pair hvw]
    obtain ⟨_, m, n, hsub | hsub⟩ := mem_hexPlaneComplex_iff.mp hmem
    · exact ⟨m, n, Or.inl (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_hexLowerTri]))⟩
    · exact ⟨m, n, Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_hexUpperTri]))⟩
  · rintro ⟨m, n, heq | heq⟩
    · have hcard : ({u, v, w} : Finset (ℤ × ℤ)).card = 3 := by rw [heq, card_hexLowerTri]
      refine ⟨?_, ?_, ?_, heq ▸ hexLowerTri_mem_hexPlaneComplex m n⟩
      · rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          Finset.insert_eq_of_mem] at hcard
        have := Finset.card_le_two (a := u) (b := w); omega
      · rintro rfl; have : ({u, v, v} : Finset (ℤ × ℤ)) = {u, v} := by ext; simp
        rw [this] at hcard; have := Finset.card_le_two (a := u) (b := v); omega
      · rintro rfl; have : ({w, v, w} : Finset (ℤ × ℤ)) = {w, v} := by ext; simp; tauto
        rw [this] at hcard; have := Finset.card_le_two (a := w) (b := v); omega
    · have hcard : ({u, v, w} : Finset (ℤ × ℤ)).card = 3 := by rw [heq, card_hexUpperTri]
      refine ⟨?_, ?_, ?_, heq ▸ hexUpperTri_mem_hexPlaneComplex m n⟩
      · rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton, true_or,
          Finset.insert_eq_of_mem] at hcard
        have := Finset.card_le_two (a := u) (b := w); omega
      · rintro rfl; have : ({u, v, v} : Finset (ℤ × ℤ)) = {u, v} := by ext; simp
        rw [this] at hcard; have := Finset.card_le_two (a := u) (b := v); omega
      · rintro rfl; have : ({w, v, w} : Finset (ℤ × ℤ)) = {w, v} := by ext; simp; tauto
        rw [this] at hcard; have := Finset.card_le_two (a := w) (b := v); omega

private def hexUnitStep : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, -1)

private def hexLinkEnum (p : ℤ × ℤ) (i : Fin 6) : ℤ × ℤ :=
  (p.1 + (hexUnitStep i).1, p.2 + (hexUnitStep i).2)

private lemma hexUnitStep_injective : Function.Injective hexUnitStep := by
  decide

private lemma hexLinkEnum_injective (p : ℤ × ℤ) : Function.Injective (hexLinkEnum p) := by
  intro i j h
  apply hexUnitStep_injective
  ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
    simp only [hexLinkEnum] at this <;> omega

private lemma cycAdj_of_hexUnitStep_diff {i j : Fin 6} (hij : i ≠ j)
    (h1 : -1 ≤ (hexUnitStep j).1 - (hexUnitStep i).1)
    (h2 : (hexUnitStep j).1 - (hexUnitStep i).1 ≤ 1)
    (h3 : -1 ≤ (hexUnitStep j).2 - (hexUnitStep i).2)
    (h4 : (hexUnitStep j).2 - (hexUnitStep i).2 ≤ 1)
    (h5 : -1 ≤ ((hexUnitStep j).1 - (hexUnitStep i).1) + ((hexUnitStep j).2 - (hexUnitStep i).2))
    (h6 : ((hexUnitStep j).1 - (hexUnitStep i).1) + ((hexUnitStep j).2 - (hexUnitStep i).2) ≤ 1) :
    cycAdj 6 i j := by
  rw [cycAdj_iff]
  decide +revert

private lemma hexLinkEnum_succ_adj (p : ℤ × ℤ) (i : Fin 6) :
    (hexPlaneComplex.vertexLink p).oneSkeleton.Adj
      (hexLinkEnum p i) (hexLinkEnum p (cycNext (by decide) i)) := by
  rw [vertexLink_oneSkeleton_adj_iff_isTriangle, isTriangle_hexPlaneComplex_iff]
  fin_cases i <;> dsimp only
  · rw [show cycNext (by decide : 0 < 6) ⟨0, _⟩ = 1 from Fin.ext (by simp [cycNext_val])]
    refine ⟨p.1, p.2, Or.inl ?_⟩
    rcases p with ⟨a, b⟩; ext ⟨x, y⟩; simp [hexLinkEnum, hexUnitStep]
  · rw [show cycNext (by decide : 0 < 6) ⟨1, _⟩ = 2 from Fin.ext (by simp [cycNext_val])]
    refine ⟨p.1 - 1, p.2, Or.inr ?_⟩
    rcases p with ⟨a, b⟩; ext ⟨x, y⟩; simp [hexLinkEnum, hexUnitStep]; omega
  · rw [show cycNext (by decide : 0 < 6) ⟨2, _⟩ = 3 from Fin.ext (by simp [cycNext_val])]
    refine ⟨p.1 - 1, p.2, Or.inl ?_⟩
    rcases p with ⟨a, b⟩; ext ⟨x, y⟩; simp [hexLinkEnum, hexUnitStep]; omega
  · rw [show cycNext (by decide : 0 < 6) ⟨3, _⟩ = 4 from Fin.ext (by simp [cycNext_val])]
    refine ⟨p.1 - 1, p.2 - 1, Or.inr ?_⟩
    rcases p with ⟨a, b⟩; ext ⟨x, y⟩; simp [hexLinkEnum, hexUnitStep]; omega
  · rw [show cycNext (by decide : 0 < 6) ⟨4, _⟩ = 5 from Fin.ext (by simp [cycNext_val])]
    refine ⟨p.1, p.2 - 1, Or.inl ?_⟩
    rcases p with ⟨a, b⟩; ext ⟨x, y⟩; simp [hexLinkEnum, hexUnitStep]; omega
  · rw [show cycNext (by decide : 0 < 6) ⟨5, _⟩ = 0 from Fin.ext (by simp [cycNext_val])]
    refine ⟨p.1, p.2 - 1, Or.inr ?_⟩
    rcases p with ⟨a, b⟩; ext ⟨x, y⟩; simp [hexLinkEnum, hexUnitStep]; omega

/-- Every vertex link of `hexPlaneComplex` is a $6$-cycle (`IsLinkCycle`). -/
theorem isLinkCycle_vertexLink_hexPlaneComplex (p : ℤ × ℤ) :
    (hexPlaneComplex.vertexLink p).IsLinkCycle := by
  have hpure : (hexPlaneComplex.vertexLink p).IsPure 1 := by
    rw [hexPlaneComplex.vertexLink_eq_link p]
    simpa using isPure_hexPlaneComplex.link (σ := {p})
  refine isLinkCycle_of_cyclic_enum (by decide : 3 ≤ 6) hpure (hexLinkEnum p)
    (hexLinkEnum_injective p) ?_ ?_
  · ext q
    rw [hexPlaneComplex.mem_vertices_vertexLink_iff, hexPlaneComplex_adj_iff, Set.mem_range]
    constructor
    · rintro ⟨hpq, h1, h2, h3, h4, h5, h6⟩
      have hcases : (q.1 - p.1 = 1 ∧ q.2 - p.2 = 0) ∨ (q.1 - p.1 = 0 ∧ q.2 - p.2 = 1) ∨
          (q.1 - p.1 = -1 ∧ q.2 - p.2 = 1) ∨ (q.1 - p.1 = -1 ∧ q.2 - p.2 = 0) ∨
          (q.1 - p.1 = 0 ∧ q.2 - p.2 = -1) ∨ (q.1 - p.1 = 1 ∧ q.2 - p.2 = -1) := by
        rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
        have hne : a ≠ c ∨ b ≠ d := by
          by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
        dsimp at h1 h2 h3 h4 h5 h6 ⊢; omega
      rcases hcases with h | h | h | h | h | h
      · exact ⟨0, by ext <;> simp [hexLinkEnum, hexUnitStep] <;> omega⟩
      · exact ⟨1, by ext <;> simp [hexLinkEnum, hexUnitStep] <;> omega⟩
      · exact ⟨2, by ext <;> simp [hexLinkEnum, hexUnitStep] <;> omega⟩
      · exact ⟨3, by ext <;> simp [hexLinkEnum, hexUnitStep] <;> omega⟩
      · exact ⟨4, by ext <;> simp [hexLinkEnum, hexUnitStep] <;> omega⟩
      · exact ⟨5, by ext <;> simp [hexLinkEnum, hexUnitStep] <;> omega⟩
    · rintro ⟨i, rfl⟩
      rcases p with ⟨a, b⟩
      fin_cases i <;> (simp only [hexLinkEnum, hexUnitStep, ne_eq, Prod.mk.injEq]; omega)
  · intro i j
    constructor
    · intro hadj
      have htri := vertexLink_oneSkeleton_adj_iff_isTriangle.mp hadj
      have hadj' := hexPlaneComplex_adj_iff.mp htri.adj_23
      have hij : i ≠ j := fun h ↦ hadj.ne (congrArg (hexLinkEnum p) h)
      simp only [hexLinkEnum] at hadj'
      exact cycAdj_of_hexUnitStep_diff hij (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · intro hcyc
      rcases (cycAdj_iff_eq_next_or_prev (by decide : 0 < 6) i j).mp hcyc with rfl | rfl
      · exact hexLinkEnum_succ_adj p i
      · have hprev := hexLinkEnum_succ_adj p (cycPrev (by decide) i)
        rw [cycNext_cycPrev] at hprev
        exact hprev.symm

/-- `hexPlaneComplex` is a locally finite triangulated surface without boundary. -/
theorem isLocallyFiniteSurface_hexPlaneComplex : IsLocallyFiniteSurface hexPlaneComplex :=
  ⟨isPure_hexPlaneComplex, fun p ↦ Or.inl (isLinkCycle_vertexLink_hexPlaneComplex p)⟩

end HexagonalComplex

/-! ### 2. Equilateral Lattice Realization, Courant Hat Inverse, and Geodesic Homeomorphism -/

section RealizationAndHomeomorphism

/-- Canonical equilateral lattice embedding `ℤ × ℤ → ℂ` sending `(a, b)` to
`a + b * (1 / 2 + (√3 / 2) * I)`. -/
noncomputable def hexPlaneVertex (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)

/-- Definitional equation for `hexPlaneVertex`. -/
lemma hexPlaneVertex_def :
    hexPlaneVertex = fun p : ℤ × ℤ ↦
      (p.1 : ℂ) + (p.2 : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

/-- Evaluation formula for `hexPlaneVertex`. -/
@[simp, grind =]
lemma hexPlaneVertex_apply (p : ℤ × ℤ) :
    hexPlaneVertex p =
      (p.1 : ℂ) + (p.2 : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

/-- Real part of `hexPlaneVertex p`. -/
lemma hexPlaneVertex_re (p : ℤ × ℤ) :
    (hexPlaneVertex p).re = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by
  simp [hexPlaneVertex_apply]; ring

/-- Imaginary part of `hexPlaneVertex p`. -/
lemma hexPlaneVertex_im (p : ℤ × ℤ) :
    (hexPlaneVertex p).im = (p.2 : ℝ) * (Real.sqrt 3 / 2) := by
  simp [hexPlaneVertex_apply]

/-- Piecewise-affine realization map `hexPlaneComplex.Realization → ℂ` interpolating
`hexPlaneVertex` barycentrically on every simplex. -/
noncomputable def hexPlaneMap (x : hexPlaneComplex.Realization) : ℂ :=
  x.1.sum fun v c ↦ c • hexPlaneVertex v

/-- Definitional equation for `hexPlaneMap`. -/
lemma hexPlaneMap_def :
    hexPlaneMap = fun x : hexPlaneComplex.Realization ↦
      x.1.sum fun v c ↦ c • hexPlaneVertex v := by rfl

/-- Evaluation formula for `hexPlaneMap`. -/
@[grind =]
lemma hexPlaneMap_apply (x : hexPlaneComplex.Realization) :
    hexPlaneMap x = x.1.sum fun v c ↦ c • hexPlaneVertex v := by rfl

/-- On each vertex of `hexPlaneComplex`, `hexPlaneMap` evaluates to `hexPlaneVertex`. -/
@[simp, grind =]
theorem hexPlaneMap_vertex (v : ℤ × ℤ) :
    hexPlaneMap (hexPlaneComplex.vertex v) = hexPlaneVertex v := by
  rw [hexPlaneMap_apply, vertex_val,
    Finsupp.sum_single_index (h := fun w c ↦ c • hexPlaneVertex w) (zero_smul _ _), one_smul]

/-- `hexPlaneMap` coincides with its own canonical `baryEmbedding`. -/
theorem hexPlaneMap_eq_baryEmbedding :
    hexPlaneMap = baryEmbedding hexPlaneComplex hexPlaneMap := by
  ext x; simp [hexPlaneMap_apply, baryEmbedding_def]

/-- `hexPlaneMap` is continuous in the weak topology on `hexPlaneComplex.Realization`. -/
theorem continuous_hexPlaneMap : Continuous hexPlaneMap :=
  hexPlaneMap_eq_baryEmbedding ▸ continuous_baryEmbedding hexPlaneComplex hexPlaneMap

private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by norm_num)

private noncomputable def hexShearLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast; ring
  invFun z := (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3)
  left_inv p := by
    have h3 := sqrt_three_ne_zero
    ext <;> simp <;> field_simp; ring
  right_inv z := by
    have h3 := sqrt_three_ne_zero
    apply Complex.ext <;> simp <;> field_simp; ring

/-- Continuous `ℝ`-linear shear equivalence `(ℝ × ℝ) ≃L[ℝ] ℂ` mapping the standard basis of
`ℝ × ℝ` to `1` and `1 / 2 + (√3 / 2) * I`. -/
noncomputable def hexShear : (ℝ × ℝ) ≃L[ℝ] ℂ where
  toLinearEquiv := hexShearLinearEquiv
  continuous_toFun := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  continuous_invFun := (Complex.continuous_re.sub (Complex.continuous_im.div_const _)).prodMk
    ((continuous_const.mul Complex.continuous_im).div_const _)

/-- Definitional equation for `hexShear`. -/
lemma hexShear_def (p : ℝ × ℝ) :
    hexShear p =
      (p.1 : ℂ) + (p.2 : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

/-- Evaluation formula for `hexShear`. -/
@[simp, grind =]
lemma hexShear_apply (p : ℝ × ℝ) :
    hexShear p =
      (p.1 : ℂ) + (p.2 : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

/-- Evaluation formula for `hexShear.symm`. -/
@[simp, grind =]
lemma hexShear_symm_apply (z : ℂ) :
    hexShear.symm z = (z.re - z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3) := by rfl

private lemma hexShear_intCast (p : ℤ × ℤ) :
    hexShear ((p.1 : ℝ), (p.2 : ℝ)) = hexPlaneVertex p := by
  simp [hexShear_apply, hexPlaneVertex_apply]

private lemma hexShear_symm_hexPlaneVertex (p : ℤ × ℤ) :
    hexShear.symm (hexPlaneVertex p) = ((p.1 : ℝ), (p.2 : ℝ)) := by
  rw [← hexShear_intCast p, hexShear.symm_apply_apply]

/-- Piecewise-linear Courant hat function on the square grid triangulation. -/
private def hat (u t : ℝ) : ℝ :=
  max 0 (1 - max (max u 0 + max t 0) (max (-u) 0 + max (-t) 0))

private lemma hat_nonneg (u t : ℝ) : 0 ≤ hat u t := le_max_left _ _

private lemma continuous_hat : Continuous (fun q : ℝ × ℝ ↦ hat q.1 q.2) := by
  unfold hat
  have hu : Continuous (fun q : ℝ × ℝ ↦ q.1) := continuous_fst
  have ht : Continuous (fun q : ℝ × ℝ ↦ q.2) := continuous_snd
  exact continuous_const.max (continuous_const.sub
    (((hu.max continuous_const).add (ht.max continuous_const)).max
      ((hu.neg.max continuous_const).add (ht.neg.max continuous_const))))

private lemma hat_eq_zero_of_bound {u t : ℝ}
    (h : 1 ≤ u ∨ 1 ≤ -u ∨ 1 ≤ t ∨ 1 ≤ -t ∨ 1 ≤ u + t ∨ 1 ≤ -u - t) :
    hat u t = 0 := by
  unfold hat
  have hM : 1 ≤ max (max u 0 + max t 0) (max (-u) 0 + max (-t) 0) := by
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · exact le_trans (by linarith [le_max_left u 0, le_max_right t 0]) (le_max_left _ _)
    · exact le_trans (by linarith [le_max_left (-u) 0, le_max_right (-t) 0]) (le_max_right _ _)
    · exact le_trans (by linarith [le_max_right u 0, le_max_left t 0]) (le_max_left _ _)
    · exact le_trans (by linarith [le_max_right (-u) 0, le_max_left (-t) 0]) (le_max_right _ _)
    · exact le_trans (by linarith [le_max_left u 0, le_max_left t 0]) (le_max_left _ _)
    · exact le_trans (by linarith [le_max_left (-u) 0, le_max_left (-t) 0]) (le_max_right _ _)
  exact max_eq_left (by linarith)

private def lowerCellTri (m n : ℤ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | (m : ℝ) ≤ q.1 ∧ (n : ℝ) ≤ q.2 ∧ q.1 + q.2 ≤ (m : ℝ) + (n : ℝ) + 1}

private def upperCellTri (m n : ℤ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ≤ (m : ℝ) + 1 ∧ q.2 ≤ (n : ℝ) + 1 ∧ (m : ℝ) + (n : ℝ) + 1 ≤ q.1 + q.2}

private lemma isClosed_lowerCellTri (m n : ℤ) : IsClosed (lowerCellTri m n) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private lemma isClosed_upperCellTri (m n : ℤ) : IsClosed (upperCellTri m n) :=
  (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.add continuous_snd)))

private lemma mem_cellTri_floor (q : ℝ × ℝ) :
    q ∈ lowerCellTri ⌊q.1⌋ ⌊q.2⌋ ∨ q ∈ upperCellTri ⌊q.1⌋ ⌊q.2⌋ := by
  have hx1 : (⌊q.1⌋ : ℝ) ≤ q.1 := Int.floor_le q.1
  have hx2 : q.1 ≤ (⌊q.1⌋ : ℝ) + 1 := (Int.lt_floor_add_one q.1).le
  have hy1 : (⌊q.2⌋ : ℝ) ≤ q.2 := Int.floor_le q.2
  have hy2 : q.2 ≤ (⌊q.2⌋ : ℝ) + 1 := (Int.lt_floor_add_one q.2).le
  rcases le_total (q.1 + q.2) ((⌊q.1⌋ : ℝ) + (⌊q.2⌋ : ℝ) + 1) with hle | hge
  · exact Or.inl ⟨hx1, hy1, hle⟩
  · exact Or.inr ⟨hx2, hy2, hge⟩

private lemma hat_eq_zero_outside_lower {m n : ℤ} {q : ℝ × ℝ} (hq : q ∈ lowerCellTri m n)
    {v : ℤ × ℤ} (hv : v ∉ hexLowerTri m n) :
    hat (q.1 - v.1) (q.2 - v.2) = 0 := by
  obtain ⟨hx, hy, hxy⟩ := hq
  rcases v with ⟨a, b⟩
  simp only [mem_hexLowerTri_iff, Prod.mk.injEq, not_or] at hv
  have hcases : a ≤ m - 1 ∨ m + 2 ≤ a ∨ b ≤ n - 1 ∨ n + 2 ≤ b ∨
      (a = m + 1 ∧ b = n + 1) := by omega
  apply hat_eq_zero_of_bound
  rcases hcases with ha | ha | hb | hb | ⟨rfl, rfl⟩
  · have ha' : (a : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast ha
    exact Or.inl (by linarith)
  · have ha' : (m : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast ha
    exact Or.inr (Or.inl (by linarith))
  · have hb' : (b : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hb
    exact Or.inr (Or.inr (Or.inl (by linarith)))
  · have hb' : (n : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hb
    exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · push_cast; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))

private lemma hat_eq_zero_outside_upper {m n : ℤ} {q : ℝ × ℝ} (hq : q ∈ upperCellTri m n)
    {v : ℤ × ℤ} (hv : v ∉ hexUpperTri m n) :
    hat (q.1 - v.1) (q.2 - v.2) = 0 := by
  obtain ⟨hx, hy, hxy⟩ := hq
  rcases v with ⟨a, b⟩
  simp only [mem_hexUpperTri_iff, Prod.mk.injEq, not_or] at hv
  have hcases : a ≤ m - 1 ∨ m + 2 ≤ a ∨ b ≤ n - 1 ∨ n + 2 ≤ b ∨
      (a = m ∧ b = n) := by omega
  apply hat_eq_zero_of_bound
  rcases hcases with ha | ha | hb | hb | ⟨rfl, rfl⟩
  · have ha' : (a : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast ha
    exact Or.inl (by linarith)
  · have ha' : (m : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast ha
    exact Or.inr (Or.inl (by linarith))
  · have hb' : (b : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hb
    exact Or.inr (Or.inr (Or.inl (by linarith)))
  · have hb' : (n : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hb
    exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))

private lemma hat_quad_pp {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hut : u + t ≤ 1) :
    hat u t = 1 - u - t := by
  have ha : max u 0 + max t 0 = u + t := by rw [max_eq_left hu, max_eq_left ht]
  have hb : max (-u) 0 + max (-t) 0 = 0 := by
    rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero]
  have hc : max (u + t) 0 = u + t := max_eq_left (by linarith)
  rw [hat, ha, hb, hc, max_eq_right (by linarith)]
  ring

private lemma hat_quad_np {u t : ℝ} (hu : u ≤ 0) (ht : 0 ≤ t) (h1 : -u ≤ 1) (h2 : t ≤ 1) :
    hat u t = 1 - max t (-u) := by
  have ha : max u 0 + max t 0 = t := by rw [max_eq_right hu, max_eq_left ht, zero_add]
  have hb : max (-u) 0 + max (-t) 0 = -u := by
    rw [max_eq_left (by linarith), max_eq_right (by linarith), add_zero]
  have hc : max t (-u) ≤ 1 := max_le h2 h1
  rw [hat, ha, hb, max_eq_right (by linarith)]

private lemma hat_quad_pn {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 0) (h1 : u ≤ 1) (h2 : -t ≤ 1) :
    hat u t = 1 - max u (-t) := by
  have ha : max u 0 + max t 0 = u := by rw [max_eq_left hu, max_eq_right ht, add_zero]
  have hb : max (-u) 0 + max (-t) 0 = -t := by
    rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_add]
  have hc : max u (-t) ≤ 1 := max_le h1 h2
  rw [hat, ha, hb, max_eq_right (by linarith)]

private lemma hat_quad_nn {u t : ℝ} (hu : u ≤ 0) (ht : t ≤ 0) (hut : -u - t ≤ 1) :
    hat u t = 1 + u + t := by
  have ha : max u 0 + max t 0 = 0 := by rw [max_eq_right hu, max_eq_right ht, add_zero]
  have hb : max (-u) 0 + max (-t) 0 = -u - t := by
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hc : max 0 (-u - t) = -u - t := max_eq_right (by linarith)
  rw [hat, ha, hb, hc, max_eq_right (by linarith)]
  ring

private lemma hat_lower_vals {m n : ℤ} {q : ℝ × ℝ} (hq : q ∈ lowerCellTri m n) :
    hat (q.1 - (m : ℝ)) (q.2 - (n : ℝ)) = 1 - (q.1 - (m : ℝ)) - (q.2 - (n : ℝ)) ∧
      hat (q.1 - ((m + 1 : ℤ) : ℝ)) (q.2 - (n : ℝ)) = q.1 - (m : ℝ) ∧
      hat (q.1 - (m : ℝ)) (q.2 - ((n + 1 : ℤ) : ℝ)) = q.2 - (n : ℝ) := by
  obtain ⟨hx, hy, hxy⟩ := hq
  push_cast
  refine ⟨hat_quad_pp (by linarith) (by linarith) (by linarith), ?_, ?_⟩
  · rw [hat_quad_np (by linarith) (by linarith) (by linarith) (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [hat_quad_pn (by linarith) (by linarith) (by linarith) (by linarith),
      max_eq_right (by linarith)]
    ring

private lemma hat_upper_vals {m n : ℤ} {q : ℝ × ℝ} (hq : q ∈ upperCellTri m n) :
    hat (q.1 - ((m + 1 : ℤ) : ℝ)) (q.2 - (n : ℝ)) = 1 - (q.2 - (n : ℝ)) ∧
      hat (q.1 - ((m + 1 : ℤ) : ℝ)) (q.2 - ((n + 1 : ℤ) : ℝ)) =
        (q.1 - (m : ℝ)) + (q.2 - (n : ℝ)) - 1 ∧
      hat (q.1 - (m : ℝ)) (q.2 - ((n + 1 : ℤ) : ℝ)) = 1 - (q.1 - (m : ℝ)) := by
  obtain ⟨hx, hy, hxy⟩ := hq
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [hat_quad_np (by linarith) (by linarith) (by linarith) (by linarith),
      max_eq_left (by linarith)]
  · rw [hat_quad_nn (by linarith) (by linarith) (by linarith)]
    ring
  · rw [hat_quad_pn (by linarith) (by linarith) (by linarith) (by linarith),
      max_eq_left (by linarith)]

private noncomputable def mkStandardSimplex {σ : Finset (ℤ × ℤ)} (f : (ℤ × ℤ) →₀ ℝ)
    (hnonneg : ∀ v, 0 ≤ f v) (hsum : f.sum (fun _ r ↦ r) = 1) (hsupp : f.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨f, by
    suffices f ∈ convexHull ℝ
        ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set (ℤ × ℤ))) by
      convert this using 2
      ext y; simp
    exact mem_standardSimplex_iff.mpr ⟨hnonneg, hsum, hsupp⟩⟩

private noncomputable def hexHatFinsupp (q : ℝ × ℝ) : (ℤ × ℤ) →₀ ℝ :=
  Finsupp.onFinset (hexLowerTri ⌊q.1⌋ ⌊q.2⌋ ∪ hexUpperTri ⌊q.1⌋ ⌊q.2⌋)
    (fun v ↦ hat (q.1 - v.1) (q.2 - v.2)) fun v hv ↦ by
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      rcases mem_cellTri_floor q with hq | hq
      · exact hv (hat_eq_zero_outside_lower hq hnot.1)
      · exact hv (hat_eq_zero_outside_upper hq hnot.2)

private lemma hexHatFinsupp_apply (q : ℝ × ℝ) (v : ℤ × ℤ) :
    hexHatFinsupp q v = hat (q.1 - v.1) (q.2 - v.2) :=
  Finsupp.onFinset_apply

private noncomputable def hexHatLowerSimplex {m n : ℤ} {q : ℝ × ℝ} (hq : q ∈ lowerCellTri m n) :
    StandardSimplex (hexLowerTri m n) :=
  mkStandardSimplex (hexHatFinsupp q)
    (fun v ↦ by rw [hexHatFinsupp_apply]; exact hat_nonneg _ _)
    (by
      have hsupp : (hexHatFinsupp q).support ⊆ hexLowerTri m n := fun v hv ↦ by
        by_contra hnot
        exact Finsupp.mem_support_iff.mp hv
          (by rw [hexHatFinsupp_apply]; exact hat_eq_zero_outside_lower hq hnot)
      obtain ⟨h1, h2, h3⟩ := hat_lower_vals hq
      rw [Finsupp.sum, Finset.sum_subset hsupp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        hexLowerTri_def, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton, hexHatFinsupp_apply, hexHatFinsupp_apply, hexHatFinsupp_apply,
        h1, h2, h3]
      ring)
    (fun v hv ↦ by
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hv
        (by rw [hexHatFinsupp_apply]; exact hat_eq_zero_outside_lower hq hnot))

private noncomputable def hexHatUpperSimplex {m n : ℤ} {q : ℝ × ℝ} (hq : q ∈ upperCellTri m n) :
    StandardSimplex (hexUpperTri m n) :=
  mkStandardSimplex (hexHatFinsupp q)
    (fun v ↦ by rw [hexHatFinsupp_apply]; exact hat_nonneg _ _)
    (by
      have hsupp : (hexHatFinsupp q).support ⊆ hexUpperTri m n := fun v hv ↦ by
        by_contra hnot
        exact Finsupp.mem_support_iff.mp hv
          (by rw [hexHatFinsupp_apply]; exact hat_eq_zero_outside_upper hq hnot)
      obtain ⟨h1, h2, h3⟩ := hat_upper_vals hq
      rw [Finsupp.sum, Finset.sum_subset hsupp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        hexUpperTri_def, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton, hexHatFinsupp_apply, hexHatFinsupp_apply, hexHatFinsupp_apply,
        h1, h2, h3]
      ring)
    (fun v hv ↦ by
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hv
        (by rw [hexHatFinsupp_apply]; exact hat_eq_zero_outside_upper hq hnot))

private lemma hexHatFinsupp_mem_realization (q : ℝ × ℝ) :
    hexHatFinsupp q ∈ (standardGeometricComplex hexPlaneComplex).space := by
  rcases mem_cellTri_floor q with hq | hq
  · let σ : TauCeti.SetLike.Face hexPlaneComplex :=
      ⟨hexLowerTri ⌊q.1⌋ ⌊q.2⌋, hexLowerTri_mem_hexPlaneComplex _ _⟩
    have hval : (hexPlaneComplex.faceInclusion σ (hexHatLowerSimplex hq)).1 = hexHatFinsupp q :=
      hexPlaneComplex.faceInclusion_val σ (hexHatLowerSimplex hq)
    exact hval ▸ (hexPlaneComplex.faceInclusion σ (hexHatLowerSimplex hq)).2
  · let σ : TauCeti.SetLike.Face hexPlaneComplex :=
      ⟨hexUpperTri ⌊q.1⌋ ⌊q.2⌋, hexUpperTri_mem_hexPlaneComplex _ _⟩
    have hval : (hexPlaneComplex.faceInclusion σ (hexHatUpperSimplex hq)).1 = hexHatFinsupp q :=
      hexPlaneComplex.faceInclusion_val σ (hexHatUpperSimplex hq)
    exact hval ▸ (hexPlaneComplex.faceInclusion σ (hexHatUpperSimplex hq)).2

/-- Piecewise-linear Courant hat inverse map `ℝ × ℝ → hexPlaneComplex.Realization` assigning to
`(x, y)` the barycentric point with coordinate `hat (x - a) (y - b)` at each `v = (a, b)`. -/
noncomputable def hexSquareInv (q : ℝ × ℝ) : hexPlaneComplex.Realization :=
  ⟨hexHatFinsupp q, hexHatFinsupp_mem_realization q⟩

/-- Coordinate evaluation formula for `hexSquareInv`. -/
lemma hexSquareInv_val_apply (q : ℝ × ℝ) (v : ℤ × ℤ) :
    (hexSquareInv q).1 v =
      max 0 (1 - max (max (q.1 - v.1) 0 + max (q.2 - v.2) 0)
        (max (-(q.1 - v.1)) 0 + max (-(q.2 - v.2)) 0)) :=
  hexHatFinsupp_apply q v

private lemma hexSquareInv_apply_eq_hat (q : ℝ × ℝ) (v : ℤ × ℤ) :
    (hexSquareInv q).1 v = hat (q.1 - v.1) (q.2 - v.2) :=
  hexHatFinsupp_apply q v

private lemma locallyFinite_unitBoxes :
    LocallyFinite (fun p : ℤ × ℤ ↦
      Set.Icc (p.1 : ℝ) ((p.1 : ℝ) + 1) ×ˢ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1)) := by
  intro q
  let U : Set (ℝ × ℝ) := Set.Ioo (q.1 - 1) (q.1 + 1) ×ˢ Set.Ioo (q.2 - 1) (q.2 + 1)
  have hU_nhds : U ∈ nhds q :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (⌊q.1⌋ - 2) (⌈q.1⌉ + 1) ×ˢ Finset.Icc (⌊q.2⌋ - 2) (⌈q.2⌉ + 1)
  refine ⟨U, hU_nhds, B.finite_toSet.subset fun p hp ↦ ?_⟩
  obtain ⟨r, ⟨⟨hr1, hr2⟩, ⟨hr3, hr4⟩⟩, ⟨⟨hu1, hu2⟩, ⟨hu3, hu4⟩⟩⟩ := hp
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hqx1 := Int.floor_le q.1
  have hqx2 := Int.le_ceil q.1
  have hqy1 := Int.floor_le q.2
  have hqy2 := Int.le_ceil q.2
  have hp1_lo : ((⌊q.1⌋ - 2 : ℤ) : ℝ) < (p.1 : ℝ) + 1 := by push_cast; linarith
  have hp1_hi : (p.1 : ℝ) < ((⌈q.1⌉ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
  have hp2_lo : ((⌊q.2⌋ - 2 : ℤ) : ℝ) < (p.2 : ℝ) + 1 := by push_cast; linarith
  have hp2_hi : (p.2 : ℝ) < ((⌈q.2⌉ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
  have ip1_lo : ⌊q.1⌋ - 2 < p.1 + 1 := by exact_mod_cast hp1_lo
  have ip1_hi : p.1 < (⌈q.1⌉ + 1) + 1 := by exact_mod_cast hp1_hi
  have ip2_lo : ⌊q.2⌋ - 2 < p.2 + 1 := by exact_mod_cast hp2_lo
  have ip2_hi : p.2 < (⌈q.2⌉ + 1) + 1 := by exact_mod_cast hp2_hi
  omega

private lemma continuousOn_hexSquareInv_lower (m n : ℤ) :
    ContinuousOn hexSquareInv (lowerCellTri m n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let σ : TauCeti.SetLike.Face hexPlaneComplex :=
    ⟨hexLowerTri m n, hexLowerTri_mem_hexPlaneComplex m n⟩
  let g : lowerCellTri m n → StandardSimplex σ.1 := fun q ↦ hexHatLowerSimplex q.2
  have hg_cont : Continuous g := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro v
    have hfun : (fun q : lowerCellTri m n ↦
        ((fun x : StandardSimplex σ.1 ↦ (x.1 : ℤ × ℤ → ℝ)) ∘ g) q v) =
        fun q : lowerCellTri m n ↦ hat (q.1.1 - v.1) (q.1.2 - v.2) :=
      funext fun q ↦ hexHatFinsupp_apply q.1 v
    rw [hfun]
    exact continuous_hat.comp
      (((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
        ((continuous_snd.comp continuous_subtype_val).sub continuous_const))
  refine ((hexPlaneComplex.continuous_faceInclusion σ).comp hg_cont).congr fun q ↦ ?_
  exact Subtype.ext (hexPlaneComplex.faceInclusion_val σ (g q))

private lemma continuousOn_hexSquareInv_upper (m n : ℤ) :
    ContinuousOn hexSquareInv (upperCellTri m n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let σ : TauCeti.SetLike.Face hexPlaneComplex :=
    ⟨hexUpperTri m n, hexUpperTri_mem_hexPlaneComplex m n⟩
  let g : upperCellTri m n → StandardSimplex σ.1 := fun q ↦ hexHatUpperSimplex q.2
  have hg_cont : Continuous g := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro v
    have hfun : (fun q : upperCellTri m n ↦
        ((fun x : StandardSimplex σ.1 ↦ (x.1 : ℤ × ℤ → ℝ)) ∘ g) q v) =
        fun q : upperCellTri m n ↦ hat (q.1.1 - v.1) (q.1.2 - v.2) :=
      funext fun q ↦ hexHatFinsupp_apply q.1 v
    rw [hfun]
    exact continuous_hat.comp
      (((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
        ((continuous_snd.comp continuous_subtype_val).sub continuous_const))
  refine ((hexPlaneComplex.continuous_faceInclusion σ).comp hg_cont).congr fun q ↦ ?_
  exact Subtype.ext (hexPlaneComplex.faceInclusion_val σ (g q))

/-- `hexSquareInv` is continuous from `ℝ × ℝ` into `hexPlaneComplex.Realization` equipped with its
weak topology. -/
theorem continuous_hexSquareInv : Continuous hexSquareInv := by
  let f : (ℤ × ℤ) ⊕ (ℤ × ℤ) → Set (ℝ × ℝ) :=
    Sum.elim (fun p ↦ lowerCellTri p.1 p.2) (fun p ↦ upperCellTri p.1 p.2)
  have hlf_lo : LocallyFinite (fun p : ℤ × ℤ ↦ lowerCellTri p.1 p.2) :=
    locallyFinite_unitBoxes.subset fun p q ⟨hx, hy, hxy⟩ ↦
      ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  have hlf_hi : LocallyFinite (fun p : ℤ × ℤ ↦ upperCellTri p.1 p.2) :=
    locallyFinite_unitBoxes.subset fun p q ⟨hx, hy, hxy⟩ ↦
      ⟨⟨by linarith, hx⟩, ⟨by linarith, hy⟩⟩
  have hcov : (⋃ i, f i) = Set.univ := Set.eq_univ_of_forall fun q ↦ by
    rcases mem_cellTri_floor q with hq | hq
    · exact Set.mem_iUnion.mpr ⟨Sum.inl (⌊q.1⌋, ⌊q.2⌋), hq⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr (⌊q.1⌋, ⌊q.2⌋), hq⟩
  refine (hlf_lo.sumElim hlf_hi).continuous hcov (fun i ↦ ?_) (fun i ↦ ?_)
  · rcases i with p | p
    · exact isClosed_lowerCellTri p.1 p.2
    · exact isClosed_upperCellTri p.1 p.2
  · rcases i with p | p
    · exact continuousOn_hexSquareInv_lower p.1 p.2
    · exact continuousOn_hexSquareInv_upper p.1 p.2

private lemma hexShear_symm_hexPlaneMap_eq_sum {x : hexPlaneComplex.Realization}
    {s : Finset (ℤ × ℤ)} (hs : x.1.support ⊆ s) :
    hexShear.symm (hexPlaneMap x) =
      ∑ v ∈ s, x.1 v • ((v.1 : ℝ), (v.2 : ℝ)) := by
  rw [hexPlaneMap_apply, Finsupp.sum_of_support_subset x.1 hs
    (fun v c ↦ c • hexPlaneVertex v) (fun _ _ ↦ zero_smul _ _), map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, hexShear_symm_hexPlaneVertex]

private lemma hexShear_symm_hexPlaneMap_hexSquareInv (q : ℝ × ℝ) :
    hexShear.symm (hexPlaneMap (hexSquareInv q)) = q := by
  rcases mem_cellTri_floor q with hq | hq
  · have hsupp : (hexSquareInv q).1.support ⊆ hexLowerTri ⌊q.1⌋ ⌊q.2⌋ := fun v hv ↦ by
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hv
        (by rw [hexSquareInv_apply_eq_hat]; exact hat_eq_zero_outside_lower hq hnot)
    obtain ⟨h1, h2, h3⟩ := hat_lower_vals hq
    rw [hexShear_symm_hexPlaneMap_eq_sum hsupp, hexLowerTri_def,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      hexSquareInv_apply_eq_hat, hexSquareInv_apply_eq_hat, hexSquareInv_apply_eq_hat,
      h1, h2, h3]
    ext <;> simp [-Int.self_sub_floor] <;> ring
  · have hsupp : (hexSquareInv q).1.support ⊆ hexUpperTri ⌊q.1⌋ ⌊q.2⌋ := fun v hv ↦ by
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hv
        (by rw [hexSquareInv_apply_eq_hat]; exact hat_eq_zero_outside_upper hq hnot)
    obtain ⟨h1, h2, h3⟩ := hat_upper_vals hq
    rw [hexShear_symm_hexPlaneMap_eq_sum hsupp, hexUpperTri_def,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      hexSquareInv_apply_eq_hat, hexSquareInv_apply_eq_hat, hexSquareInv_apply_eq_hat,
      h1, h2, h3]
    ext <;> simp [-Int.self_sub_floor] <;> ring

private lemma hexSquareInv_hexShear_symm_hexPlaneMap (x : hexPlaneComplex.Realization) :
    hexSquareInv (hexShear.symm (hexPlaneMap x)) = x := by
  obtain ⟨_, m, n, hsub | hsub⟩ := mem_hexPlaneComplex_iff.mp (support_mem hexPlaneComplex x)
  · have hsum1 : x.1 (m, n) + x.1 (m + 1, n) + x.1 (m, n + 1) = 1 := by
      have hs := Realization.sum_eq_one hexPlaneComplex x
      rw [Finsupp.sum, Finset.sum_subset hsub (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        hexLowerTri_def, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton] at hs
      linarith
    set q := hexShear.symm (hexPlaneMap x)
    have hq_eq : q = ((m : ℝ) + x.1 (m + 1, n), (n : ℝ) + x.1 (m, n + 1)) := by
      rw [show q = _ from hexShear_symm_hexPlaneMap_eq_sum hsub, hexLowerTri_def,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      ext <;> simp <;> [linear_combination (m : ℝ) * hsum1;
        linear_combination (n : ℝ) * hsum1]
    have hq_mem : q ∈ lowerCellTri m n := by
      rw [hq_eq]
      exact ⟨by simp [Realization.nonneg], by simp [Realization.nonneg],
        by dsimp; linarith [Realization.nonneg hexPlaneComplex x (m, n)]⟩
    obtain ⟨h1, h2, h3⟩ := hat_lower_vals hq_mem
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    rw [hexSquareInv_apply_eq_hat]
    by_cases hv : v ∈ hexLowerTri m n
    · rcases mem_hexLowerTri_iff.mp hv with rfl | rfl | rfl
      · rw [h1, hq_eq]; dsimp; linarith
      · rw [h2, hq_eq]; ring
      · rw [h3, hq_eq]; ring
    · rw [hat_eq_zero_outside_lower hq_mem hv]
      exact (Finsupp.notMem_support_iff.mp fun h ↦ hv (hsub h)).symm
  · have hsum1 : x.1 (m + 1, n) + x.1 (m + 1, n + 1) + x.1 (m, n + 1) = 1 := by
      have hs := Realization.sum_eq_one hexPlaneComplex x
      rw [Finsupp.sum, Finset.sum_subset hsub (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        hexUpperTri_def, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton] at hs
      linarith
    set q := hexShear.symm (hexPlaneMap x)
    have hq_eq : q = ((m : ℝ) + 1 - x.1 (m, n + 1), (n : ℝ) + 1 - x.1 (m + 1, n)) := by
      rw [show q = _ from hexShear_symm_hexPlaneMap_eq_sum hsub, hexUpperTri_def,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      ext <;> simp <;> [linear_combination ((m : ℝ) + 1) * hsum1;
        linear_combination ((n : ℝ) + 1) * hsum1]
    have hq_mem : q ∈ upperCellTri m n := by
      rw [hq_eq]
      exact ⟨by dsimp; linarith [Realization.nonneg hexPlaneComplex x (m, n + 1)],
        by dsimp; linarith [Realization.nonneg hexPlaneComplex x (m + 1, n)],
        by dsimp; linarith [Realization.nonneg hexPlaneComplex x (m + 1, n + 1)]⟩
    obtain ⟨h1, h2, h3⟩ := hat_upper_vals hq_mem
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    rw [hexSquareInv_apply_eq_hat]
    by_cases hv : v ∈ hexUpperTri m n
    · rcases mem_hexUpperTri_iff.mp hv with rfl | rfl | rfl
      · rw [h1, hq_eq]; ring
      · rw [h2, hq_eq]; dsimp; linarith
      · rw [h3, hq_eq]; ring
    · rw [hat_eq_zero_outside_upper hq_mem hv]
      exact (Finsupp.notMem_support_iff.mp fun h ↦ hv (hsub h)).symm

private lemma hexPlaneMap_right_inv (z : ℂ) :
    hexPlaneMap (hexSquareInv (hexShear.symm z)) = z := by
  apply hexShear.symm.injective
  exact hexShear_symm_hexPlaneMap_hexSquareInv (hexShear.symm z)

/-- Explicit global homeomorphism `hexPlaneComplex.Realization ≃ₜ ℂ` given by `hexPlaneMap` and
inverse `hexSquareInv ∘ hexShear.symm`. -/
noncomputable def hexPlaneHomeomorph : hexPlaneComplex.Realization ≃ₜ ℂ where
  toFun := hexPlaneMap
  invFun z := hexSquareInv (hexShear.symm z)
  left_inv := hexSquareInv_hexShear_symm_hexPlaneMap
  right_inv := hexPlaneMap_right_inv
  continuous_toFun := continuous_hexPlaneMap
  continuous_invFun := continuous_hexSquareInv.comp hexShear.symm.continuous

/-- Evaluation of `hexPlaneHomeomorph` agrees with `hexPlaneMap`. -/
@[simp, grind =]
lemma hexPlaneHomeomorph_apply (x : hexPlaneComplex.Realization) :
    hexPlaneHomeomorph x = hexPlaneMap x := by rfl

/-- Evaluation of `hexPlaneHomeomorph.symm`. -/
@[simp, grind =]
lemma hexPlaneHomeomorph_symm_apply (z : ℂ) :
    hexPlaneHomeomorph.symm z = hexSquareInv (hexShear.symm z) := by rfl

/-- `hexPlaneMap` is a topological embedding into `ℂ`. -/
theorem isEmbedding_hexPlaneMap : Topology.IsEmbedding hexPlaneMap :=
  hexPlaneHomeomorph.isEmbedding

/-- `hexPlaneMap` is surjective onto `ℂ`. -/
theorem surjective_hexPlaneMap : Function.Surjective hexPlaneMap :=
  hexPlaneHomeomorph.surjective

private lemma hexPlaneMap_image_edge {i j : ℤ × ℤ} {σ : Finset (ℤ × ℤ)}
    (hij : i ≠ j) (hσ : σ ∈ hexPlaneComplex) (hσ_eq : (σ : Set (ℤ × ℤ)) = {i, j}) :
    hexPlaneMap '' closedSimplex hexPlaneComplex σ =
      segment ℝ (hexPlaneMap (hexPlaneComplex.vertex i))
        (hexPlaneMap (hexPlaneComplex.vertex j)) := by
  have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq)
  subst hσ_fin
  rw [hexPlaneMap_vertex, hexPlaneMap_vertex, segment_eq_image]
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum := Realization.sum_eq_one hexPlaneComplex x
    rw [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
      Finset.sum_pair hij] at hsum
    refine ⟨x.1 j, ⟨Realization.nonneg hexPlaneComplex x j,
      Realization.le_one hexPlaneComplex x j⟩, ?_⟩
    rw [hexPlaneMap_apply, Finsupp.sum_of_support_subset x.1 hx
      (fun v c ↦ c • hexPlaneVertex v) (fun _ _ ↦ zero_smul _ _), Finset.sum_pair hij,
      show x.1 i = 1 - x.1 j by linarith]
  · rintro ⟨t, ht, rfl⟩
    let f : (ℤ × ℤ) →₀ ℝ := (1 - t) • Finsupp.single i 1 + t • Finsupp.single j 1
    have hf_apply (v : ℤ × ℤ) :
        f v = (if i = v then 1 - t else 0) + (if j = v then t else 0) := by
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hf_supp : f.support ⊆ ({i, j} : Finset (ℤ × ℤ)) := fun v hv ↦ by
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hf_apply, Ne.symm hn.1, Ne.symm hn.2])
    let sPt : StandardSimplex {i, j} := mkStandardSimplex f
      (fun v ↦ by rw [hf_apply]; split_ifs <;> linarith [ht.1, ht.2])
      (by
        rw [Finsupp.sum, Finset.sum_subset hf_supp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
          Finset.sum_pair hij, hf_apply, hf_apply]
        simp [hij, hij.symm])
      hf_supp
    have hsPt_supp : (hexPlaneComplex.faceInclusion ⟨{i, j}, hσ⟩ sPt).1.support ⊆ {i, j} := by
      simpa [faceInclusion_val, sPt, mkStandardSimplex] using hf_supp
    refine ⟨hexPlaneComplex.faceInclusion ⟨{i, j}, hσ⟩ sPt,
      mem_closedSimplex_iff.mpr hsPt_supp, ?_⟩
    rw [hexPlaneMap_apply, Finsupp.sum_of_support_subset _ hsPt_supp
      (fun v c ↦ c • hexPlaneVertex v) (fun _ _ ↦ zero_smul _ _), Finset.sum_pair hij]
    simp [faceInclusion_val, sPt, mkStandardSimplex, hf_apply, hij, hij.symm]

/-- `hexPlaneMap` is a planar geodesic embedding of `hexPlaneComplex` into `ℂ`. -/
theorem isGeodesicEmbedding_hexPlaneMap : IsGeodesicEmbedding hexPlaneComplex hexPlaneMap :=
  ⟨isEmbedding_hexPlaneMap, fun _ _ _ hij hσ hσ_eq ↦ hexPlaneMap_image_edge hij hσ hσ_eq⟩

/-- `hexPlaneMap` is a global planar geodesic homeomorphism of `hexPlaneComplex` onto `ℂ`. -/
theorem isGeodesicHomeomorphism_hexPlaneMap :
    IsGeodesicHomeomorphism hexPlaneComplex hexPlaneMap :=
  ⟨isGeodesicEmbedding_hexPlaneMap, surjective_hexPlaneMap⟩

end RealizationAndHomeomorphism

/-! ### 3. Positive-Dilation Family and Constant Conformal Scaling -/

section DilationFamily

/-- For every `s > 0`, scaling `hexPlaneMap` by `(s : ℂ)` yields a planar geodesic homeomorphism
of `hexPlaneComplex` onto `ℂ`. -/
theorem isGeodesicHomeomorphism_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsGeodesicHomeomorphism hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (s : ℂ) hs_ne
  refine ⟨⟨e.isEmbedding.comp isEmbedding_hexPlaneMap, fun i j σ hij hσ hσ_eq ↦ ?_⟩,
    e.surjective.comp surjective_hexPlaneMap⟩
  change ((fun z : ℂ ↦ (s : ℂ) * z) ∘ hexPlaneMap) '' closedSimplex hexPlaneComplex σ = _
  rw [Set.image_comp, hexPlaneMap_image_edge hij hσ hσ_eq]
  ext z; simp only [Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp only [Complex.real_smul]; ring⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • hexPlaneMap (hexPlaneComplex.vertex i) +
      t • hexPlaneMap (hexPlaneComplex.vertex j), ⟨t, ht, rfl⟩,
      by simp only [Complex.real_smul]; ring⟩

/-- For every `s > 0`, `fun x ↦ (s : ℂ) * hexPlaneMap x` is a planar geodesic embedding. -/
theorem isGeodesicEmbedding_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsGeodesicEmbedding hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x) :=
  (isGeodesicHomeomorphism_scale_hexPlaneMap hs).isGeodesicEmbedding

/-- Scaling `hexPlaneMap` by `s > 0` scales the induced metric by the constant discrete conformal
factor `fun _ ↦ Real.log s`. -/
theorem inducedMetric_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x) =
      conformalScale (fun _ ↦ Real.log s) (inducedMetric hexPlaneComplex hexPlaneMap) := by
  have hlog : (Real.log s + Real.log s) / 2 = Real.log s := by ring
  ext u v
  simp only [inducedMetric_apply, conformalScale_apply, hlog, Real.exp_log hs]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- For every `s > 0`, the metric induced by `fun x ↦ (s : ℂ) * hexPlaneMap x` is discretely
conformal to the unit hexagonal metric `inducedMetric hexPlaneComplex hexPlaneMap`. -/
theorem isDiscretelyConformal_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsDiscretelyConformal hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap)
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) :=
  ⟨fun _ ↦ Real.log s, fun i j _ ↦ congrFun₂ (inducedMetric_scale_hexPlaneMap hs) i j⟩

end DilationFamily

/-! ### 4. Unit Edge Lengths, Equilateral Angles, and Uniform Metric Predicates -/

section MetricProperties

private lemma norm_sq_hexPlaneVertex_sub (u v : ℤ × ℤ) :
    ‖hexPlaneVertex u - hexPlaneVertex v‖ ^ 2 =
      ((u.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((u.1 : ℝ) - (v.1 : ℝ)) * ((u.2 : ℝ) - (v.2 : ℝ)) +
        ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, hexPlaneVertex_re, hexPlaneVertex_im]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc ((u.1 : ℝ) + (u.2 : ℝ) / 2 - ((v.1 : ℝ) + (v.2 : ℝ) / 2)) *
          ((u.1 : ℝ) + (u.2 : ℝ) / 2 - ((v.1 : ℝ) + (v.2 : ℝ) / 2)) +
          ((u.2 : ℝ) * (Real.sqrt 3 / 2) - (v.2 : ℝ) * (Real.sqrt 3 / 2)) *
          ((u.2 : ℝ) * (Real.sqrt 3 / 2) - (v.2 : ℝ) * (Real.sqrt 3 / 2))
      = ((u.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((u.1 : ℝ) - (v.1 : ℝ)) * ((u.2 : ℝ) - (v.2 : ℝ)) +
          ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 / 4 +
          ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 * (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
    _ = ((u.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((u.1 : ℝ) - (v.1 : ℝ)) * ((u.2 : ℝ) - (v.2 : ℝ)) +
          ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 := by rw [hsq]; ring

/-- Every $1$-skeleton edge of `hexPlaneComplex` has unit Euclidean length `1` under
`hexPlaneMap`. -/
theorem inducedMetric_hexPlaneMap_of_adj {u v : ℤ × ℤ}
    (hadj : hexPlaneComplex.oneSkeleton.Adj u v) :
    inducedMetric hexPlaneComplex hexPlaneMap u v = 1 := by
  obtain ⟨huv, h1, h2, h3, h4, h5, h6⟩ := hexPlaneComplex_adj_iff.mp hadj
  rw [inducedMetric_apply, hexPlaneMap_vertex, hexPlaneMap_vertex]
  have hsq1 : ‖hexPlaneVertex u - hexPlaneVertex v‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_hexPlaneVertex_sub]
    set dx : ℤ := v.1 - u.1
    set dy : ℤ := v.2 - u.2
    have hdx : (u.1 : ℝ) - (v.1 : ℝ) = -(dx : ℝ) := by push_cast [dx]; ring
    have hdy : (u.2 : ℝ) - (v.2 : ℝ) = -(dy : ℝ) := by push_cast [dy]; ring
    rw [hdx, hdy]
    have hcases : (dx = 1 ∧ dy = 0) ∨ (dx = 0 ∧ dy = 1) ∨ (dx = -1 ∧ dy = 1) ∨
        (dx = -1 ∧ dy = 0) ∨ (dx = 0 ∧ dy = -1) ∨ (dx = 1 ∧ dy = -1) := by
      rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
      have hne : a ≠ c ∨ b ≠ d := by
        by_contra h; push Not at h; exact huv (Prod.ext h.1 h.2)
      dsimp [dx, dy] at h1 h2 h3 h4 h5 h6 ⊢; omega
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [hx, hy] <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1

/-- Every $1$-skeleton edge of `hexPlaneComplex` has Euclidean length `s` under the scaled map
`fun x ↦ (s : ℂ) * hexPlaneMap x` (`s > 0`). -/
theorem inducedMetric_scale_hexPlaneMap_of_adj {s : ℝ} (hs : 0 < s) {u v : ℤ × ℤ}
    (hadj : hexPlaneComplex.oneSkeleton.Adj u v) :
    inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x) u v = s := by
  have hlog : (Real.log s + Real.log s) / 2 = Real.log s := by ring
  rw [inducedMetric_scale_hexPlaneMap hs, conformalScale_apply,
    inducedMetric_hexPlaneMap_of_adj hadj, hlog, Real.exp_log hs, mul_one]

/-- Every interior angle of every combinatorial triangle in `hexPlaneComplex` equals `π / 3` under
`hexPlaneMap`. -/
theorem triAngle_hexPlaneMap_of_isTriangle {i j k : ℤ × ℤ}
    (htri : IsTriangle hexPlaneComplex i j k) :
    triAngle (inducedMetric hexPlaneComplex hexPlaneMap) i j k = Real.pi / 3 := by
  rw [triAngle_def, triCosAngle_def,
    inducedMetric_hexPlaneMap_of_adj htri.adj_12,
    inducedMetric_hexPlaneMap_of_adj htri.adj_13,
    inducedMetric_hexPlaneMap_of_adj htri.adj_23]
  have hhalf : ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; norm_num
  rw [hhalf, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Every interior angle of every combinatorial triangle in `hexPlaneComplex` equals `π / 3` under
`fun x ↦ (s : ℂ) * hexPlaneMap x` (`s > 0`). -/
theorem triAngle_scale_hexPlaneMap_of_isTriangle {s : ℝ} (hs : 0 < s) {i j k : ℤ × ℤ}
    (htri : IsTriangle hexPlaneComplex i j k) :
    triAngle (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) i j k =
      Real.pi / 3 := by
  rw [inducedMetric_scale_hexPlaneMap hs, triAngle_conformalScale_const,
    triAngle_hexPlaneMap_of_isTriangle htri]

/-- The induced metric of `hexPlaneMap` is a Euclidean piecewise-linear metric on
`hexPlaneComplex`. -/
theorem isPLMetric_hexPlaneMap :
    IsPLMetric hexPlaneComplex (inducedMetric hexPlaneComplex hexPlaneMap) :=
  isGeodesicEmbedding_hexPlaneMap.isPLMetric_inducedMetric

/-- The induced metric of `hexPlaneMap` is flat (`discreteCurvature = 0` at every vertex). -/
theorem isFlatPLMetric_hexPlaneMap :
    IsFlatPLMetric hexPlaneComplex (inducedMetric hexPlaneComplex hexPlaneMap) :=
  isFlatPLMetric_inducedMetric_of_geodesicHomeomorphism
    isLocallyFiniteSurface_hexPlaneComplex isGeodesicHomeomorphism_hexPlaneMap

/-- For every `s > 0`, the metric induced by `fun x ↦ (s : ℂ) * hexPlaneMap x` is a flat PL
metric on `hexPlaneComplex`. -/
theorem isPLMetric_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsPLMetric hexPlaneComplex (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) :=
  (isGeodesicEmbedding_scale_hexPlaneMap hs).isPLMetric_inducedMetric

/-- For every `s > 0`, `fun x ↦ (s : ℂ) * hexPlaneMap x` induces a flat PL metric on
`hexPlaneComplex`. -/
theorem isFlatPLMetric_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsFlatPLMetric hexPlaneComplex
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) :=
  isFlatPLMetric_inducedMetric_of_geodesicHomeomorphism
    isLocallyFiniteSurface_hexPlaneComplex (isGeodesicHomeomorphism_scale_hexPlaneMap hs)

/-- The unit hexagonal metric is `ε`-uniformly nondegenerate for every `0 < ε ≤ π / 3`. -/
theorem isUniformlyNondegenerate_hexPlaneMap_of_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ Real.pi / 3) :
    IsUniformlyNondegenerate hexPlaneComplex (inducedMetric hexPlaneComplex hexPlaneMap) ε :=
  ⟨hε0, fun _ _ _ htri ↦ (triAngle_hexPlaneMap_of_isTriangle htri) ▸ hε⟩

/-- The unit hexagonal metric is `(π / 3)`-uniformly nondegenerate. -/
theorem isUniformlyNondegenerate_hexPlaneMap :
    IsUniformlyNondegenerate hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 3) :=
  isUniformlyNondegenerate_hexPlaneMap_of_le (by positivity) le_rfl

/-- The unit hexagonal metric is `(π / 6)`-uniformly nondegenerate. -/
theorem isUniformlyNondegenerate_hexPlaneMap_pi_div_six :
    IsUniformlyNondegenerate hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 6) :=
  isUniformlyNondegenerate_hexPlaneMap_of_le (by positivity) (by linarith [Real.pi_pos])

/-- The unit hexagonal metric is `(π / 12)`-uniformly nondegenerate. -/
theorem isUniformlyNondegenerate_hexPlaneMap_pi_div_twelve :
    IsUniformlyNondegenerate hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 12) :=
  isUniformlyNondegenerate_hexPlaneMap_of_le (by positivity) (by linarith [Real.pi_pos])

/-- The unit hexagonal metric is `ε`-uniformly acute for every `0 < ε ≤ π / 6`. -/
theorem isUniformlyAcute_hexPlaneMap_of_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ Real.pi / 6) :
    IsUniformlyAcute hexPlaneComplex (inducedMetric hexPlaneComplex hexPlaneMap) ε :=
  ⟨hε0, fun i j k htri ↦ by
    rw [triAngle_hexPlaneMap_of_isTriangle htri]; linarith⟩

/-- The unit hexagonal metric is `(π / 12)`-uniformly acute. -/
theorem isUniformlyAcute_hexPlaneMap :
    IsUniformlyAcute hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 12) :=
  isUniformlyAcute_hexPlaneMap_of_le (by positivity) (by linarith [Real.pi_pos])

/-- The unit hexagonal metric is `(π / 6)`-uniformly acute (sharp margin). -/
theorem isUniformlyAcute_hexPlaneMap_pi_div_six :
    IsUniformlyAcute hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 6) :=
  isUniformlyAcute_hexPlaneMap_of_le (by positivity) le_rfl

/-- The unit hexagonal metric is `ε`-uniformly Delaunay for every `0 < ε ≤ π / 3`. -/
theorem isUniformlyDelaunay_hexPlaneMap_of_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ Real.pi / 3) :
    IsUniformlyDelaunay hexPlaneComplex (inducedMetric hexPlaneComplex hexPlaneMap) ε :=
  ⟨hε0, fun i j k₁ k₂ _ h1 h2 ↦ by
    rw [triAngle_hexPlaneMap_of_isTriangle h1.rot', triAngle_hexPlaneMap_of_isTriangle h2.rot']
    linarith⟩

/-- The unit hexagonal metric is `(π / 6)`-uniformly Delaunay. -/
theorem isUniformlyDelaunay_hexPlaneMap :
    IsUniformlyDelaunay hexPlaneComplex
      (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 6) :=
  isUniformlyDelaunay_hexPlaneMap_of_le (by positivity) (by linarith [Real.pi_pos])

/-- The unit hexagonal metric satisfies the Euclidean Delaunay condition. -/
theorem isDelaunay_hexPlaneMap :
    IsDelaunay hexPlaneComplex (inducedMetric hexPlaneComplex hexPlaneMap) :=
  isUniformlyDelaunay_hexPlaneMap.isDelaunay

/-- For every `s > 0` and `0 < ε ≤ π / 3`, the scaled hexagonal metric is `ε`-uniformly
nondegenerate. -/
theorem isUniformlyNondegenerate_scale_hexPlaneMap_of_le {s ε : ℝ} (hs : 0 < s) (hε0 : 0 < ε)
    (hε : ε ≤ Real.pi / 3) :
    IsUniformlyNondegenerate hexPlaneComplex
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) ε :=
  ⟨hε0, fun _ _ _ htri ↦ (triAngle_scale_hexPlaneMap_of_isTriangle hs htri) ▸ hε⟩

/-- For every `s > 0`, the scaled hexagonal metric is `(π / 3)`-uniformly nondegenerate. -/
theorem isUniformlyNondegenerate_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsUniformlyNondegenerate hexPlaneComplex
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) (Real.pi / 3) :=
  isUniformlyNondegenerate_scale_hexPlaneMap_of_le hs (by positivity) le_rfl

/-- For every `s > 0`, the scaled hexagonal metric is `(π / 12)`-uniformly acute. -/
theorem isUniformlyAcute_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsUniformlyAcute hexPlaneComplex
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) (Real.pi / 12) :=
  ⟨by positivity, fun i j k htri ↦ by
    rw [triAngle_scale_hexPlaneMap_of_isTriangle hs htri]; linarith [Real.pi_pos]⟩

/-- For every `s > 0`, the scaled hexagonal metric is `(π / 6)`-uniformly Delaunay. -/
theorem isUniformlyDelaunay_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsUniformlyDelaunay hexPlaneComplex
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) (Real.pi / 6) :=
  ⟨by positivity, fun i j k₁ k₂ _ h1 h2 ↦ by
    rw [triAngle_scale_hexPlaneMap_of_isTriangle hs h1.rot',
      triAngle_scale_hexPlaneMap_of_isTriangle hs h2.rot']
    linarith [Real.pi_pos]⟩

/-- For every `s > 0`, the scaled hexagonal metric satisfies the Euclidean Delaunay condition. -/
theorem isDelaunay_scale_hexPlaneMap {s : ℝ} (hs : 0 < s) :
    IsDelaunay hexPlaneComplex
      (inducedMetric hexPlaneComplex (fun x ↦ (s : ℂ) * hexPlaneMap x)) :=
  (isUniformlyDelaunay_scale_hexPlaneMap hs).isDelaunay

end MetricProperties

end Papers.arxiv_2208_04304
