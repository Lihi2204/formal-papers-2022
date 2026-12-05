module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.Grid.RectGrid

/-!
# Borromean Network Lattice Definitions

Defines the lattice-to-graph mappings for Hopf-linked, Borromean-linked, and asymmetric
$2 \times 2$ chainmail Borromean square-lattice networks on $\mathbb{Z} \times \mathbb{Z}$ and on
finite rectangular grids $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$.

## Main declarations

- `Papers.«arxiv-2206.13571».IsRightAngleCorner`: predicate asserting that $v$ is the right-angle
  apex of a unit-leg right triangle $\{v, a, b\}$ on $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2206.13571».IsUnitRightTriangle`: predicate asserting that three lattice sites
  form a unit-leg right triangle on $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2206.13571».trianglesContaining`: the $12$-element `Finset` of unit-leg right
  triangles containing a given site $v \in \mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2206.13571».hopfGraphZ2`, `Papers.«arxiv-2206.13571».borromeanGraphZ2`: Hopf and
  Borromean `SimpleGraph` structures on occupied sites of $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2206.13571».hopfRectGraph`, `Papers.«arxiv-2206.13571».borromeanRectGraph`:
  Hopf and Borromean `SimpleGraph` structures on occupied sites of
  $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$.
- `Papers.«arxiv-2206.13571».ChainmailColor`, `Papers.«arxiv-2206.13571».IsChainmailTriangle`,
  `Papers.«arxiv-2206.13571».chainmailGraphZ2`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph`: the $2 \times 2$ sublattice-colored asymmetric
  Borromean network model.

## Source correspondence

- `main.tex` (`arXiv:2206.13571v1`), Section II (`Mapping and
  Computation`, lines 46–160), Figure 1 (`\label{fig:chainmail}`), Figure 2
  (`\label{fig:mapping}`), and Appendix (lines 239–248).
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid

/-- Right-angle corner relation on $\mathbb{Z} \times \mathbb{Z}$: $v$ is the right-angle apex
of a unit-leg right triangle with legs $(v, a)$ and $(v, b)$ when $a$ and $b$ are orthogonal
nearest neighbors of $v$ in perpendicular coordinate directions. -/
def IsRightAngleCorner (v a b : ℤ × ℤ) : Prop :=
  gridGraphZ2.Adj v a ∧ gridGraphZ2.Adj v b ∧
    (a.1 - b.1).natAbs = 1 ∧ (a.2 - b.2).natAbs = 1

/-- Definitional unfolding of `IsRightAngleCorner`. -/
lemma isRightAngleCorner_def {v a b : ℤ × ℤ} :
    IsRightAngleCorner v a b ↔
      gridGraphZ2.Adj v a ∧ gridGraphZ2.Adj v b ∧
        (a.1 - b.1).natAbs = 1 ∧ (a.2 - b.2).natAbs = 1 :=
  Iff.rfl

/-- Symmetry of `IsRightAngleCorner` in its two acute vertices. -/
lemma IsRightAngleCorner.symm {v a b : ℤ × ℤ} (h : IsRightAngleCorner v a b) :
    IsRightAngleCorner v b a := by
  rcases h with ⟨ha, hb, hx, hy⟩
  refine ⟨hb, ha, ?_, ?_⟩ <;> omega

/-- Coordinate characterization of `IsRightAngleCorner`: $a$ and $b$ are obtained from $v$ by
unit steps along distinct coordinate axes. -/
lemma isRightAngleCorner_iff_coords {v a b : ℤ × ℤ} :
    IsRightAngleCorner v a b ↔
      ((a.1 = v.1 + 1 ∨ a.1 = v.1 - 1) ∧ a.2 = v.2 ∧
        b.1 = v.1 ∧ (b.2 = v.2 + 1 ∨ b.2 = v.2 - 1)) ∨
      (a.1 = v.1 ∧ (a.2 = v.2 + 1 ∨ a.2 = v.2 - 1) ∧
        (b.1 = v.1 + 1 ∨ b.1 = v.1 - 1) ∧ b.2 = v.2) := by
  simp only [isRightAngleCorner_def, gridGraphZ2_adj_iff]
  omega

/-- Decidability of `IsRightAngleCorner`. -/
instance instDecidableIsRightAngleCorner (v a b : ℤ × ℤ) :
    Decidable (IsRightAngleCorner v a b) :=
  inferInstanceAs
    (Decidable (gridGraphZ2.Adj v a ∧ gridGraphZ2.Adj v b ∧
      (a.1 - b.1).natAbs = 1 ∧ (a.2 - b.2).natAbs = 1))

/-- Three lattice sites $a, b, c \in \mathbb{Z} \times \mathbb{Z}$ form a unit-leg right triangle
if and only if one of them is the right-angle corner of a unit-leg right triangle with the other
two. -/
def IsUnitRightTriangle (a b c : ℤ × ℤ) : Prop :=
  IsRightAngleCorner a b c ∨ IsRightAngleCorner b a c ∨ IsRightAngleCorner c a b

/-- Definitional unfolding of `IsUnitRightTriangle`. -/
lemma isUnitRightTriangle_def {a b c : ℤ × ℤ} :
    IsUnitRightTriangle a b c ↔
      IsRightAngleCorner a b c ∨ IsRightAngleCorner b a c ∨ IsRightAngleCorner c a b :=
  Iff.rfl

/-- Decidability of `IsUnitRightTriangle`. -/
instance instDecidableIsUnitRightTriangle (a b c : ℤ × ℤ) :
    Decidable (IsUnitRightTriangle a b c) :=
  inferInstanceAs
    (Decidable (IsRightAngleCorner a b c ∨ IsRightAngleCorner b a c ∨ IsRightAngleCorner c a b))

/-- Transposition of the first two vertices preserves `IsUnitRightTriangle`. -/
lemma IsUnitRightTriangle.symm₁₂ {a b c : ℤ × ℤ} (h : IsUnitRightTriangle a b c) :
    IsUnitRightTriangle b a c := by
  rcases h with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr h3.symm)

/-- Transposition of the last two vertices preserves `IsUnitRightTriangle`. -/
lemma IsUnitRightTriangle.symm₂₃ {a b c : ℤ × ℤ} (h : IsUnitRightTriangle a b c) :
    IsUnitRightTriangle a c b := by
  rcases h with h1 | h2 | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

/-- Transposition of the first and third vertices preserves `IsUnitRightTriangle`. -/
lemma IsUnitRightTriangle.symm₁₃ {a b c : ℤ × ℤ} (h : IsUnitRightTriangle a b c) :
    IsUnitRightTriangle c b a :=
  h.symm₁₂.symm₂₃.symm₁₂

/-- The three vertices of a unit-leg right triangle are pairwise distinct. -/
lemma IsUnitRightTriangle.pairwise_ne {a b c : ℤ × ℤ} (h : IsUnitRightTriangle a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases h with ⟨ha, hb, hx, hy⟩ | ⟨ha, hb, hx, hy⟩ | ⟨ha, hb, hx, hy⟩
  · refine ⟨ha.ne, hb.ne, fun hbc ↦ by subst hbc; simp at hx⟩
  · refine ⟨ha.ne', fun hac ↦ by subst hac; simp at hx, hb.ne⟩
  · refine ⟨fun hab ↦ by subst hab; simp at hx, ha.ne', hb.ne'⟩

/-- Every pair of vertices in a unit-leg right triangle either is orthogonally adjacent in
`gridGraphZ2` or shares a common orthogonal neighbor in `gridGraphZ2` (the third vertex). -/
lemma IsUnitRightTriangle.adj_or_common_neighbor {a b c : ℤ × ℤ}
    (h : IsUnitRightTriangle a b c) :
    gridGraphZ2.Adj a b ∨ (gridGraphZ2.Adj a c ∧ gridGraphZ2.Adj c b) := by
  rcases h with ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩ | ⟨ha, hb, _, _⟩
  · exact Or.inl ha
  · exact Or.inl ha.symm
  · exact Or.inr ⟨ha.symm, hb⟩

/-- The $12$ ordered pairs of neighbors of $v \in \mathbb{Z} \times \mathbb{Z}$ that complete a
unit-leg right triangle with $v$: $4$ where $v$ is the right-angle corner and $8$ where $v$ is an
acute corner. -/
def triangleNeighborPairs (v : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  { ((v.1 + 1, v.2), (v.1, v.2 + 1)),
    ((v.1 + 1, v.2), (v.1, v.2 - 1)),
    ((v.1 - 1, v.2), (v.1, v.2 + 1)),
    ((v.1 - 1, v.2), (v.1, v.2 - 1)),
    ((v.1 + 1, v.2), (v.1 + 1, v.2 + 1)),
    ((v.1 + 1, v.2), (v.1 + 1, v.2 - 1)),
    ((v.1 - 1, v.2), (v.1 - 1, v.2 + 1)),
    ((v.1 - 1, v.2), (v.1 - 1, v.2 - 1)),
    ((v.1, v.2 + 1), (v.1 + 1, v.2 + 1)),
    ((v.1, v.2 + 1), (v.1 - 1, v.2 + 1)),
    ((v.1, v.2 - 1), (v.1 + 1, v.2 - 1)),
    ((v.1, v.2 - 1), (v.1 - 1, v.2 - 1)) }

/-- The `Finset` of $3$-element vertex sets forming a unit-leg right triangle containing
$v \in \mathbb{Z} \times \mathbb{Z}$. -/
def trianglesContaining (v : ℤ × ℤ) : Finset (Finset (ℤ × ℤ)) :=
  (triangleNeighborPairs v).image fun p ↦ ({v, p.1, p.2} : Finset (ℤ × ℤ))

private def shiftZ2 (v : ℤ × ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) where
  toFun p := (v.1 + p.1, v.2 + p.2)
  inj' p q h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)

@[simp] private lemma shiftZ2_apply (v p : ℤ × ℤ) :
    shiftZ2 v p = (v.1 + p.1, v.2 + p.2) :=
  rfl

private def triangleOffsetPairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  { ((1, 0), (0, 1)),
    ((1, 0), (0, -1)),
    ((-1, 0), (0, 1)),
    ((-1, 0), (0, -1)),
    ((1, 0), (1, 1)),
    ((1, 0), (1, -1)),
    ((-1, 0), (-1, 1)),
    ((-1, 0), (-1, -1)),
    ((0, 1), (1, 1)),
    ((0, 1), (-1, 1)),
    ((0, -1), (1, -1)),
    ((0, -1), (-1, -1)) }

private lemma triangleNeighborPairs_eq_image (v : ℤ × ℤ) :
    triangleNeighborPairs v =
      triangleOffsetPairs.image fun p ↦ (shiftZ2 v p.1, shiftZ2 v p.2) := by
  ext p
  simp only [triangleNeighborPairs, triangleOffsetPairs, shiftZ2_apply,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨((1, 0), (0, 1)), by decide, by simp⟩
    · exact ⟨((1, 0), (0, -1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((-1, 0), (0, 1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((-1, 0), (0, -1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((1, 0), (1, 1)), by decide, by simp⟩
    · exact ⟨((1, 0), (1, -1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((-1, 0), (-1, 1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((-1, 0), (-1, -1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((0, 1), (1, 1)), by decide, by simp⟩
    · exact ⟨((0, 1), (-1, 1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((0, -1), (1, -1)), by decide, by simp [sub_eq_add_neg]⟩
    · exact ⟨((0, -1), (-1, -1)), by decide, by simp [sub_eq_add_neg]⟩
  · rintro ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sub_eq_add_neg]

private lemma trianglesContaining_eq_image (v : ℤ × ℤ) :
    trianglesContaining v =
      triangleOffsetPairs.image fun p ↦
        (({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)).map (shiftZ2 v)) := by
  rw [trianglesContaining, triangleNeighborPairs_eq_image, Finset.image_image]
  congr 1
  ext p z
  simp [shiftZ2_apply]

private lemma injOn_triangleOffsetSets :
    Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ ({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)))
      (triangleOffsetPairs : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
  decide

private lemma mem_triangleOffsetPairs_of_triangle {a b : ℤ × ℤ}
    (h : IsUnitRightTriangle (0, 0) a b) :
    (a, b) ∈ triangleOffsetPairs ∨ (b, a) ∈ triangleOffsetPairs := by
  have ha1 : a.1 = -1 ∨ a.1 = 0 ∨ a.1 = 1 := by
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords] at h
    omega
  have ha2 : a.2 = -1 ∨ a.2 = 0 ∨ a.2 = 1 := by
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords] at h
    omega
  have hb1 : b.1 = -1 ∨ b.1 = 0 ∨ b.1 = 1 := by
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords] at h
    omega
  have hb2 : b.2 = -1 ∨ b.2 = 0 ∨ b.2 = 1 := by
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords] at h
    omega
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  dsimp only at ha1 ha2 hb1 hb2
  rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with rfl | rfl | rfl <;>
    rcases hb1 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl <;>
    first
    | exact absurd h (by decide)
    | decide

private lemma isRightAngleCorner_sub (v : ℤ × ℤ) {r a b : ℤ × ℤ}
    (h : IsRightAngleCorner r a b) :
    IsRightAngleCorner (r.1 - v.1, r.2 - v.2) (a.1 - v.1, a.2 - v.2) (b.1 - v.1, b.2 - v.2) := by
  rw [isRightAngleCorner_iff_coords] at h ⊢
  dsimp only
  omega

private lemma triplet_swap23 {v a b : ℤ × ℤ} :
    ({v, a, b} : Finset (ℤ × ℤ)) = {v, b, a} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Membership characterization for `trianglesContaining`: a finite set $T$ belongs to
`trianglesContaining v` if and only if $T = \{v, a, b\}$ for some $a, b$ forming a unit-leg
right triangle with $v$. -/
lemma mem_trianglesContaining_iff {v : ℤ × ℤ} {T : Finset (ℤ × ℤ)} :
    T ∈ trianglesContaining v ↔
      ∃ a b : ℤ × ℤ, IsUnitRightTriangle v a b ∧ T = {v, a, b} := by
  constructor
  · simp only [trianglesContaining, Finset.mem_image, triangleNeighborPairs, Finset.mem_insert,
      Finset.mem_singleton]
    rintro ⟨p, hmem, rfl⟩
    refine ⟨p.1, p.2, ?_, rfl⟩
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  · rintro ⟨a, b, htri, rfl⟩
    have h0 : IsUnitRightTriangle (0, 0) (a.1 - v.1, a.2 - v.2) (b.1 - v.1, b.2 - v.2) := by
      have hv0 : (v.1 - v.1, v.2 - v.2) = ((0 : ℤ), (0 : ℤ)) := by simp
      rw [← hv0]
      rcases htri with h1 | h2 | h3
      · exact Or.inl (isRightAngleCorner_sub v h1)
      · exact Or.inr (Or.inl (isRightAngleCorner_sub v h2))
      · exact Or.inr (Or.inr (isRightAngleCorner_sub v h3))
    rw [trianglesContaining, Finset.mem_image]
    rcases mem_triangleOffsetPairs_of_triangle h0 with h1 | h2
    · refine ⟨(a, b), ?_, rfl⟩
      rw [triangleNeighborPairs_eq_image, Finset.mem_image]
      refine ⟨((a.1 - v.1, a.2 - v.2), (b.1 - v.1, b.2 - v.2)), h1, ?_⟩
      simp [shiftZ2_apply]
    · refine ⟨(b, a), ?_, triplet_swap23⟩
      rw [triangleNeighborPairs_eq_image, Finset.mem_image]
      refine ⟨((b.1 - v.1, b.2 - v.2), (a.1 - v.1, a.2 - v.2)), h2, ?_⟩
      simp [shiftZ2_apply]

/-- Every site $v \in \mathbb{Z} \times \mathbb{Z}$ belongs to exactly $12$ distinct unit-leg
right triangles on the square lattice (Section II, line 66). -/
theorem card_trianglesContaining (v : ℤ × ℤ) : (trianglesContaining v).card = 12 := by
  rw [trianglesContaining_eq_image, Finset.card_image_of_injOn]
  · decide
  · intro p hp q hq hpq
    exact injOn_triangleOffsetSets hp hq (Finset.map_injective (shiftZ2 v) hpq)

/-- The subtype of occupied lattice sites in an infinite site configuration
$\omega : \mathbb{Z} \times \mathbb{Z} \to \mathrm{Bool}$. -/
abbrev OccupiedSite (ω : ℤ × ℤ → Bool) : Type :=
  {v : ℤ × ℤ // ω v = true}

/-- Standard pairwise (Hopf-linked) square-lattice graph on occupied sites of
$\mathbb{Z} \times \mathbb{Z}$: two occupied sites are adjacent if and only if they are
orthogonally adjacent in `Combinatorics.Grid.gridGraphZ2`. -/
def hopfGraphZ2 (ω : ℤ × ℤ → Bool) : SimpleGraph (OccupiedSite ω) :=
  gridGraphZ2.comap Subtype.val

/-- Adjacency characterization for `hopfGraphZ2`. -/
@[simp, grind =] lemma hopfGraphZ2_adj {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω} :
    (hopfGraphZ2 ω).Adj u v ↔ gridGraphZ2.Adj u.1 v.1 :=
  Iff.rfl

/-- Borromean square-lattice graph on occupied sites of $\mathbb{Z} \times \mathbb{Z}$: two
occupied sites $u$ and $v$ are adjacent if and only if there exists a third occupied site $w$
such that $\{u, v, w\}$ forms a unit-leg right triangle. -/
def borromeanGraphZ2 (ω : ℤ × ℤ → Bool) : SimpleGraph (OccupiedSite ω) where
  Adj u v := ∃ w : ℤ × ℤ, ω w = true ∧ IsUnitRightTriangle u.1 v.1 w
  symm := ⟨fun _ _ ⟨w, hw, htri⟩ ↦ ⟨w, hw, htri.symm₁₂⟩⟩
  loopless := ⟨fun _ ⟨_, _, htri⟩ ↦ htri.pairwise_ne.1 rfl⟩

/-- Adjacency characterization for `borromeanGraphZ2`. -/
@[simp, grind =] lemma borromeanGraphZ2_adj {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω} :
    (borromeanGraphZ2 ω).Adj u v ↔
      ∃ w : ℤ × ℤ, ω w = true ∧ IsUnitRightTriangle u.1 v.1 w :=
  Iff.rfl

/-- Canonical integer-coordinate inclusion of a finite rectangular grid cell
$u \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ into $\mathbb{Z} \times \mathbb{Z}$, agreeing with
`Combinatorics.Grid.rectGridToZ2Embedding`. -/
def rectSiteToZ2 {m n : ℕ} (u : Fin m × Fin n) : ℤ × ℤ :=
  rectGridToZ2Embedding m n u

/-- Definitional unfolding of `rectSiteToZ2`. -/
lemma rectSiteToZ2_def {m n : ℕ} (u : Fin m × Fin n) :
    rectSiteToZ2 u = ((u.1 : ℤ), (u.2 : ℤ)) :=
  rectGridToZ2Embedding_apply u

/-- Coordinate evaluation of `rectSiteToZ2`. -/
@[simp, grind =] lemma rectSiteToZ2_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectSiteToZ2 u = ((u.1 : ℤ), (u.2 : ℤ)) :=
  rectGridToZ2Embedding_apply u

/-- Injectivity of `rectSiteToZ2`. -/
lemma rectSiteToZ2_injective (m n : ℕ) :
    Function.Injective (rectSiteToZ2 (m := m) (n := n)) :=
  (rectGridToZ2Embedding m n).injective

/-- The subtype of occupied lattice sites in a finite $m \times n$ configuration
$\omega : \mathrm{Fin}\,m \times \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
abbrev RectOccupiedSite {m n : ℕ} (ω : Fin m × Fin n → Bool) : Type :=
  {v : Fin m × Fin n // ω v = true}

/-- Standard pairwise (Hopf-linked) square-lattice graph on occupied sites of a finite
$m \times n$ grid without periodic boundary conditions. -/
def hopfRectGraph {m n : ℕ} (ω : Fin m × Fin n → Bool) : SimpleGraph (RectOccupiedSite ω) :=
  (rectGridGraph m n).comap Subtype.val

/-- Adjacency characterization for `hopfRectGraph`. -/
@[simp, grind =] lemma hopfRectGraph_adj {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} :
    (hopfRectGraph ω).Adj u v ↔ (rectGridGraph m n).Adj u.1 v.1 :=
  Iff.rfl

/-- Decidability of adjacency in `hopfRectGraph`. -/
instance instDecidableRelHopfRectGraphAdj {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    DecidableRel (hopfRectGraph ω).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((rectGridGraph m n).Adj u.1 v.1))

/-- Borromean square-lattice graph on occupied sites of a finite $m \times n$ grid without
periodic boundary conditions: two occupied sites $u$ and $v$ are adjacent if and only if there
exists an occupied site $w \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ such that
$\{u, v, w\}$ forms a unit-leg right triangle in $\mathbb{Z} \times \mathbb{Z}$. -/
def borromeanRectGraph {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    SimpleGraph (RectOccupiedSite ω) where
  Adj u v :=
    ∃ w : Fin m × Fin n, ω w = true ∧
      IsUnitRightTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w)
  symm := ⟨fun _ _ ⟨w, hw, htri⟩ ↦ ⟨w, hw, htri.symm₁₂⟩⟩
  loopless := ⟨fun _ ⟨_, _, htri⟩ ↦ htri.pairwise_ne.1 rfl⟩

/-- Adjacency characterization for `borromeanRectGraph`. -/
@[simp, grind =] lemma borromeanRectGraph_adj {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} :
    (borromeanRectGraph ω).Adj u v ↔
      ∃ w : Fin m × Fin n, ω w = true ∧
        IsUnitRightTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w) :=
  Iff.rfl

/-- Decidability of adjacency in `borromeanRectGraph`. -/
instance instDecidableRelBorromeanRectGraphAdj {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    DecidableRel (borromeanRectGraph ω).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (∃ w : Fin m × Fin n, ω w = true ∧
      IsUnitRightTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w)))

/-- Four-sublattice coloring of the $2 \times 2$ unit cell in the asymmetric Borromean chainmail
network (Figure 1, Section II line 158, and Appendix line 241): green $(0,0)$, blue $(0,1)$,
yellow $(1,0)$, and red $(1,1)$. -/
inductive ChainmailColor : Type
  | green
  | blue
  | yellow
  | red
  deriving DecidableEq, Repr

/-- Assigns each lattice site $(x, y) \in \mathbb{Z} \times \mathbb{Z}$ its $2 \times 2$ unit-cell
sublattice color according to $(x \bmod 2, y \bmod 2)$. -/
def chainmailColor (v : ℤ × ℤ) : ChainmailColor :=
  match v.1 % 2 == 0, v.2 % 2 == 0 with
  | true, true => .green
  | true, false => .blue
  | false, true => .yellow
  | false, false => .red

/-- Definitional unfolding of `chainmailColor`. -/
lemma chainmailColor_def (v : ℤ × ℤ) :
    chainmailColor v =
      match v.1 % 2 == 0, v.2 % 2 == 0 with
      | true, true => .green
      | true, false => .blue
      | false, true => .yellow
      | false, false => .red := by
  unfold chainmailColor
  rfl

/-- Parity predicate distinguishing the green/red sublattices ($x + y$ even) from the blue/yellow
sublattices ($x + y$ odd) in the $2 \times 2$ chainmail coloring. -/
def IsGreenOrRed (v : ℤ × ℤ) : Prop :=
  chainmailColor v = .green ∨ chainmailColor v = .red

/-- Definitional unfolding of `IsGreenOrRed`. -/
lemma isGreenOrRed_def (v : ℤ × ℤ) :
    IsGreenOrRed v ↔ chainmailColor v = .green ∨ chainmailColor v = .red := by
  unfold IsGreenOrRed
  rfl

/-- Coordinate parity characterization of `IsGreenOrRed`: $(x + y) \bmod 2 = 0$. -/
lemma isGreenOrRed_iff_even_sum (v : ℤ × ℤ) :
    IsGreenOrRed v ↔ (v.1 + v.2) % 2 = 0 := by
  have h1 : (v.1 % 2 == 0) = decide (v.1 % 2 = 0) := rfl
  have h2 : (v.2 % 2 == 0) = decide (v.2 % 2 = 0) := rfl
  simp only [IsGreenOrRed, chainmailColor, h1, h2]
  by_cases hx : v.1 % 2 = 0 <;> by_cases hy : v.2 % 2 = 0 <;>
    simp [hx, hy] <;> omega

/-- Decidability of `IsGreenOrRed`. -/
instance instDecidableIsGreenOrRed (v : ℤ × ℤ) : Decidable (IsGreenOrRed v) :=
  inferInstanceAs (Decidable (chainmailColor v = .green ∨ chainmailColor v = .red))

/-- Allowed Borromean triplet in the asymmetric $2 \times 2$ chainmail network (Section II line
158 and Appendix line 241): a unit-leg right triangle whose right-angle vertex lies in the
blue/yellow sublattice ($\neg\mathrm{IsGreenOrRed}$) and whose two acute vertices lie in the
green/red sublattice ($\mathrm{IsGreenOrRed}$). -/
def IsChainmailTriangle (a b c : ℤ × ℤ) : Prop :=
  IsUnitRightTriangle a b c ∧
    ((IsRightAngleCorner a b c ∧ ¬IsGreenOrRed a) ∨
      (IsRightAngleCorner b a c ∧ ¬IsGreenOrRed b) ∨
      (IsRightAngleCorner c a b ∧ ¬IsGreenOrRed c))

/-- Definitional unfolding of `IsChainmailTriangle`. -/
lemma isChainmailTriangle_def {a b c : ℤ × ℤ} :
    IsChainmailTriangle a b c ↔
      IsUnitRightTriangle a b c ∧
        ((IsRightAngleCorner a b c ∧ ¬IsGreenOrRed a) ∨
          (IsRightAngleCorner b a c ∧ ¬IsGreenOrRed b) ∨
          (IsRightAngleCorner c a b ∧ ¬IsGreenOrRed c)) := by
  unfold IsChainmailTriangle
  rfl

/-- Decidability of `IsChainmailTriangle`. -/
instance instDecidableIsChainmailTriangle (a b c : ℤ × ℤ) :
    Decidable (IsChainmailTriangle a b c) :=
  inferInstanceAs
    (Decidable (IsUnitRightTriangle a b c ∧
      ((IsRightAngleCorner a b c ∧ ¬IsGreenOrRed a) ∨
        (IsRightAngleCorner b a c ∧ ¬IsGreenOrRed b) ∨
        (IsRightAngleCorner c a b ∧ ¬IsGreenOrRed c))))

/-- Every chainmail triangle is a unit-leg right triangle. -/
lemma IsChainmailTriangle.isUnitRightTriangle {a b c : ℤ × ℤ} (h : IsChainmailTriangle a b c) :
    IsUnitRightTriangle a b c :=
  h.1

/-- Symmetry of `IsChainmailTriangle` in the first two vertices. -/
lemma IsChainmailTriangle.symm₁₂ {a b c : ℤ × ℤ} (h : IsChainmailTriangle a b c) :
    IsChainmailTriangle b a c := by
  refine ⟨h.1.symm₁₂, ?_⟩
  rcases h.2 with h1 | h2 | ⟨h3, hc⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨h3.symm, hc⟩)

/-- Symmetry of `IsChainmailTriangle` in the last two vertices. -/
lemma IsChainmailTriangle.symm₂₃ {a b c : ℤ × ℤ} (h : IsChainmailTriangle a b c) :
    IsChainmailTriangle a c b := by
  refine ⟨h.1.symm₂₃, ?_⟩
  rcases h.2 with ⟨h1, ha⟩ | ⟨h2, hb⟩ | ⟨h3, hc⟩
  · exact Or.inl ⟨h1.symm, ha⟩
  · exact Or.inr (Or.inr ⟨h2, hb⟩)
  · exact Or.inr (Or.inl ⟨h3, hc⟩)

/-- Symmetry of `IsChainmailTriangle` in the first and third vertices. -/
lemma IsChainmailTriangle.symm₁₃ {a b c : ℤ × ℤ} (h : IsChainmailTriangle a b c) :
    IsChainmailTriangle c b a :=
  h.symm₁₂.symm₂₃.symm₁₂

private def IsGreenOrRedCornerTriangle (a b c : ℤ × ℤ) : Prop :=
  IsUnitRightTriangle a b c ∧
    ((IsRightAngleCorner a b c ∧ IsGreenOrRed a) ∨
      (IsRightAngleCorner b a c ∧ IsGreenOrRed b) ∨
      (IsRightAngleCorner c a b ∧ IsGreenOrRed c))

private instance instDecidableIsGreenOrRedCornerTriangle (a b c : ℤ × ℤ) :
    Decidable (IsGreenOrRedCornerTriangle a b c) :=
  inferInstanceAs
    (Decidable (IsUnitRightTriangle a b c ∧
      ((IsRightAngleCorner a b c ∧ IsGreenOrRed a) ∨
        (IsRightAngleCorner b a c ∧ IsGreenOrRed b) ∨
        (IsRightAngleCorner c a b ∧ IsGreenOrRed c))))

private lemma isChainmailTriangle_shift_iff {v a b c : ℤ × ℤ} :
    IsChainmailTriangle (shiftZ2 v a) (shiftZ2 v b) (shiftZ2 v c) ↔
      if IsGreenOrRed v then IsChainmailTriangle a b c else IsGreenOrRedCornerTriangle a b c := by
  have hrc : ∀ x y z : ℤ × ℤ,
      IsRightAngleCorner (shiftZ2 v x) (shiftZ2 v y) (shiftZ2 v z) ↔
        IsRightAngleCorner x y z := by
    intro x y z
    simp only [isRightAngleCorner_iff_coords, shiftZ2_apply]
    omega
  have htri : IsUnitRightTriangle (shiftZ2 v a) (shiftZ2 v b) (shiftZ2 v c) ↔
      IsUnitRightTriangle a b c := by
    simp only [isUnitRightTriangle_def, hrc]
  have hgr : ∀ x : ℤ × ℤ, IsGreenOrRed (shiftZ2 v x) ↔ (IsGreenOrRed v ↔ IsGreenOrRed x) := by
    intro x
    simp only [isGreenOrRed_iff_even_sum, shiftZ2_apply]
    omega
  by_cases hv : IsGreenOrRed v
  · simp only [hv, ↓reduceIte, IsChainmailTriangle, htri, hgr, hrc, true_iff]
  · simp only [hv, ↓reduceIte, IsChainmailTriangle, IsGreenOrRedCornerTriangle, htri, hgr, hrc,
      false_iff, not_not]

/-- Predicate asserting that a finite set $T \subseteq \mathbb{Z} \times \mathbb{Z}$ is the vertex
set $\{a, b, c\}$ of an allowed $2 \times 2$ chainmail Borromean triangle. -/
def isChainmailTriangleSet (T : Finset (ℤ × ℤ)) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, T = {a, b, c} ∧ IsChainmailTriangle a b c

/-- Decidability of `isChainmailTriangleSet`. -/
instance instDecidableIsChainmailTriangleSet (T : Finset (ℤ × ℤ)) :
    Decidable (isChainmailTriangleSet T) :=
  inferInstanceAs
    (Decidable (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, T = {a, b, c} ∧ IsChainmailTriangle a b c))

/-- Unbounded existential characterization of `isChainmailTriangleSet`. -/
lemma isChainmailTriangleSet_iff {T : Finset (ℤ × ℤ)} :
    isChainmailTriangleSet T ↔
      ∃ a b c, T = {a, b, c} ∧ IsChainmailTriangle a b c := by
  constructor
  · rintro ⟨a, _, b, _, c, _, rfl, htri⟩
    exact ⟨a, b, c, rfl, htri⟩
  · rintro ⟨a, b, c, rfl, htri⟩
    exact ⟨a, by simp, b, by simp, c, by simp, rfl, htri⟩

private lemma isChainmailTriangleSet_map_shift_iff (v : ℤ × ℤ) (T : Finset (ℤ × ℤ)) :
    isChainmailTriangleSet (T.map (shiftZ2 v)) ↔
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, T = {a, b, c} ∧
        IsChainmailTriangle (shiftZ2 v a) (shiftZ2 v b) (shiftZ2 v c) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, heq, htri⟩
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    refine ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, Finset.map_injective (shiftZ2 v) ?_, htri⟩
    rw [heq]
    ext z
    simp
  · rintro ⟨a, ha, b, hb, c, hc, rfl, htri⟩
    refine ⟨shiftZ2 v a, Finset.mem_map_of_mem _ ha,
      shiftZ2 v b, Finset.mem_map_of_mem _ hb,
      shiftZ2 v c, Finset.mem_map_of_mem _ hc, ?_, htri⟩
    ext z
    simp

/-- A green or red site belongs to exactly $8$ allowed chainmail triangles (each involving one
orthogonal nearest neighbor and one diagonal next-nearest neighbor along the hypotenuse), while a
blue or yellow site belongs to exactly $4$ allowed chainmail triangles (those having it as the
right-angle apex with two orthogonal nearest neighbors) (Section II line 158, Appendix line 241).
-/
theorem card_chainmailTrianglesContaining (v : ℤ × ℤ) :
    ((trianglesContaining v).filter isChainmailTriangleSet).card =
    if IsGreenOrRed v then 8 else 4 := by
  rw [trianglesContaining_eq_image,
    Finset.filter_image (p := isChainmailTriangleSet),
    Finset.card_image_of_injOn]
  · have hfilt : (triangleOffsetPairs.filter fun p ↦
        isChainmailTriangleSet (({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)).map (shiftZ2 v))) =
        triangleOffsetPairs.filter fun p ↦
          ∃ a ∈ ({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)),
            ∃ b ∈ ({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)),
            ∃ c ∈ ({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)),
            ({(0, 0), p.1, p.2} : Finset (ℤ × ℤ)) = {a, b, c} ∧
              if IsGreenOrRed v then IsChainmailTriangle a b c
              else IsGreenOrRedCornerTriangle a b c := by
      ext p
      simp only [Finset.mem_filter, isChainmailTriangleSet_map_shift_iff,
        isChainmailTriangle_shift_iff]
    rw [hfilt]
    by_cases hv : IsGreenOrRed v
    · simp only [hv, ↓reduceIte]
      decide
    · simp only [hv, ↓reduceIte]
      decide
  · intro p hp q hq hpq
    exact injOn_triangleOffsetSets (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
      (Finset.map_injective (shiftZ2 v) hpq)

/-- Asymmetric $2 \times 2$ chainmail Borromean graph on occupied sites of
$\mathbb{Z} \times \mathbb{Z}$. -/
def chainmailGraphZ2 (ω : ℤ × ℤ → Bool) : SimpleGraph (OccupiedSite ω) where
  Adj u v := ∃ w : ℤ × ℤ, ω w = true ∧ IsChainmailTriangle u.1 v.1 w
  symm := ⟨fun _ _ ⟨w, hw, htri⟩ ↦ ⟨w, hw, htri.symm₁₂⟩⟩
  loopless := ⟨fun _ ⟨_, _, htri⟩ ↦ htri.isUnitRightTriangle.pairwise_ne.1 rfl⟩

/-- Adjacency characterization for `chainmailGraphZ2`. -/
@[simp, grind =] lemma chainmailGraphZ2_adj {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω} :
    (chainmailGraphZ2 ω).Adj u v ↔
      ∃ w : ℤ × ℤ, ω w = true ∧ IsChainmailTriangle u.1 v.1 w :=
  Iff.rfl

/-- Asymmetric $2 \times 2$ chainmail Borromean graph on occupied sites of a finite
$m \times n$ rectangular grid. -/
def chainmailRectGraph {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    SimpleGraph (RectOccupiedSite ω) where
  Adj u v :=
    ∃ w : Fin m × Fin n, ω w = true ∧
      IsChainmailTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w)
  symm := ⟨fun _ _ ⟨w, hw, htri⟩ ↦ ⟨w, hw, htri.symm₁₂⟩⟩
  loopless := ⟨fun _ ⟨_, _, htri⟩ ↦ htri.isUnitRightTriangle.pairwise_ne.1 rfl⟩

/-- Adjacency characterization for `chainmailRectGraph`. -/
@[simp, grind =] lemma chainmailRectGraph_adj {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} :
    (chainmailRectGraph ω).Adj u v ↔
      ∃ w : Fin m × Fin n, ω w = true ∧
        IsChainmailTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w) :=
  Iff.rfl

/-- Decidability of adjacency in `chainmailRectGraph`. -/
instance instDecidableRelChainmailRectGraphAdj {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    DecidableRel (chainmailRectGraph ω).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (∃ w : Fin m × Fin n, ω w = true ∧
      IsChainmailTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w)))

end Papers.arxiv_2206_13571
