module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Metric Space Attachments, Bound Points, and Directed Chains of Metric Spaces

This module formalizes the general metric-space constructions from Sections 3 and 4 of Petr Hájek
and Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz retracts*
(`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`,
`arXiv:2206.10279`):

1. **Metric space attachment** (`Attachment`): gluing a family of metric spaces `{N i}_{i : ι}`
   onto a base metric space `M` along nonempty compact subsets `S i ⊆ N i` isometrically embedded
   into `M` via `Φ i : S i → M`, including distance attainment, the metric space structure
   `Attachment.metricSpace`, isometric inclusions `inclBase` and `inclPiece`, openness of piece
   interiors (`isOpen_piece`), closedness of the base (`isClosed_range_inclBase`), completeness
   (`completeSpace`), and cardinality bounds (`card_le`, `card_le_lift`).
2. **Bound points** (`IsBoundTo`): points `p ∈ N` whose distance to every exterior point `x ∉ N`
   factors through a fixed anchor `s ∈ N`, with basic API and the two-point attachment
   characterization `Attachment.isBoundTo_inclPiece_of_pair`.
3. **Directed limits of increasing metric spaces** (`MetricChainLimit`): colimits along linearly
   ordered isometric chains, isometric inclusions, cardinality bounds, and for ordinals `κ` of
   uncountable cofinality (`Cardinal.aleph0 < κ.cof`), bounding countable sets
   (`exists_bound_of_countable`), completeness (`completeSpace_of_aleph0_lt_cof`), and bounding
   separable subsets (`exists_bound_of_isSeparable`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `Attachment`, `Attachment.inclBase`, `Attachment.inclPiece`, `Attachment.distToBase`,
  `Attachment.distPiecePiece`, `Attachment.exists_distToBase_eq`,
  `Attachment.exists_distPiecePiece_eq`, `Attachment.attachDist`, `Attachment.metricSpace`,
  `Attachment.isometry_inclBase`, `Attachment.isometry_inclPiece`, `Attachment.isOpen_piece`,
  `Attachment.isClosed_range_inclBase`, `Attachment.completeSpace`, `Attachment.card_le`.
- `IsBoundTo`, `isBoundTo_def`, `IsBoundTo.self`, `IsBoundTo.dist_le`,
  `IsBoundTo.dist_eq_of_not_mem`, `IsBoundTo.trans_subset`,
  `Attachment.isBoundTo_inclPiece_of_pair`.
- `MetricChainLimit.setoid`, `MetricChainLimit`, `MetricChainLimit.incl`,
  `MetricChainLimit.incl_comp`, `MetricChainLimit.metricSpace`, `MetricChainLimit.isometry_incl`,
  `MetricChainLimit.card_le`, `MetricChainLimit.exists_bound_of_countable`,
  `MetricChainLimit.completeSpace_of_aleph0_lt_cof`,
  `MetricChainLimit.exists_bound_of_isSeparable`.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 3 (`lines 701–730`, metric space attachment): `Attachment` and its metric,
    completeness, openness, and cardinality API.
  - Section 3 (`lines 804–810`, bound points): `IsBoundTo` and
    `Attachment.isBoundTo_inclPiece_of_pair`.
  - Section 4 (`lines 860–868`, directed limit of increasing metric spaces): `MetricChainLimit`
    and its metric, completeness, and uncountable-cofinality API.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_10279

open Filter Set
open scoped Topology Cardinal Ordinal

universe u v w

/-! ### Metric Space Attachment -/

/-- The underlying set of the metric attachment of a base space `M` with a family of spaces
`N i` along gluing subsets `S i ⊆ N i`: the disjoint union of `M` with each `N i \ S i`. -/
inductive Attachment (M : Type u) {ι : Type v} (N : ι → Type w) (S : ∀ i, Set (N i)) :
    Type (max u v w) where
  /-- A point belonging to the base metric space `M`. -/
  | base (x : M) : Attachment M N S
  /-- A point belonging to the interior `N i \ S i` of the attached piece `i`. -/
  | piece (i : ι) (p : N i) (hp : p ∉ S i) : Attachment M N S

namespace Attachment

section Definitions

variable {M : Type u} {ι : Type v} {N : ι → Type w} {S : ∀ i, Set (N i)}

/-- Canonical inclusion of the base space `M` into the attachment `Attachment M N S`. -/
def inclBase (x : M) : Attachment M N S :=
  .base x

@[simp]
theorem inclBase_apply (x : M) : (inclBase x : Attachment M N S) = .base x :=
  rfl

/-- The base inclusion `inclBase` is injective. -/
theorem inclBase_injective : Function.Injective (inclBase : M → Attachment M N S) := by
  intro x y h
  cases h
  rfl

/-- Canonical inclusion of piece `N i` into `Attachment M N S` via the attaching map `Φ i`,
sending points of `S i` to `.base (Φ i ⟨p, hp⟩)` and points outside `S i` to `.piece i p hp`. -/
noncomputable def inclPiece (Φ : ∀ i, S i → M) (i : ι) (p : N i) : Attachment M N S := by
  classical
  exact if hp : p ∈ S i then .base (Φ i ⟨p, hp⟩) else .piece i p hp

@[simp]
theorem inclPiece_mem (Φ : ∀ i, S i → M) {i : ι} {p : N i} (hp : p ∈ S i) :
    inclPiece Φ i p = .base (Φ i ⟨p, hp⟩) := by
  classical
  exact dite_eq_left hp

@[simp]
theorem inclPiece_not_mem (Φ : ∀ i, S i → M) {i : ι} {p : N i} (hp : p ∉ S i) :
    inclPiece Φ i p = .piece i p hp := by
  classical
  exact dite_eq_right hp

/-- Every interior constructor `.piece i p hp` lies in the range of `inclPiece Φ i`. -/
theorem piece_mem_range_inclPiece (Φ : ∀ i, S i → M) {i : ι} {p : N i} (hp : p ∉ S i) :
    Attachment.piece i p hp ∈ Set.range (inclPiece Φ i) :=
  ⟨p, inclPiece_not_mem Φ hp⟩

end Definitions

section Distances

variable {M : Type u} {ι : Type v} {N : ι → Type w} {S : ∀ i, Set (N i)}
variable [MetricSpace M] [∀ i, MetricSpace (N i)]

/-- Infimal path distance from `p : N i` to `q : M` passing through an attaching point `x ∈ S i`. -/
noncomputable def distToBase (Φ : ∀ i, S i → M) (i : ι) (p : N i) (q : M) : ℝ :=
  sInf ((fun x : S i ↦ dist p x.1 + dist (Φ i x) q) '' Set.univ)

/-- Infimal path distance between `p : N i` and `q : N j` passing through `S i` and `S j`. -/
noncomputable def distPiecePiece (Φ : ∀ i, S i → M) (i j : ι) (p : N i) (q : N j) : ℝ :=
  sInf ((fun xy : S i × S j ↦
    dist p xy.1.1 + dist (Φ i xy.1) (Φ j xy.2) + dist xy.2.1 q) '' Set.univ)

private theorem bddBelow_distToBase (Φ : ∀ i, S i → M) (i : ι) (p : N i) (q : M) :
    BddBelow ((fun x : S i ↦ dist p x.1 + dist (Φ i x) q) '' Set.univ) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩

private theorem bddBelow_distPiecePiece (Φ : ∀ i, S i → M) (i j : ι) (p : N i) (q : N j) :
    BddBelow ((fun xy : S i × S j ↦
      dist p xy.1.1 + dist (Φ i xy.1) (Φ j xy.2) + dist xy.2.1 q) '' Set.univ) :=
  ⟨0, by rintro _ ⟨xy, -, rfl⟩; positivity⟩

/-- `distToBase` is bounded above by the two-step path length through any `x : S i`. -/
theorem distToBase_le (Φ : ∀ i, S i → M) {i : ι} (p : N i) (q : M) (x : S i) :
    distToBase Φ i p q ≤ dist p x.1 + dist (Φ i x) q :=
  csInf_le (bddBelow_distToBase Φ i p q) ⟨x, mem_univ x, rfl⟩

/-- `distToBase` is always nonnegative. -/
theorem distToBase_nonneg (Φ : ∀ i, S i → M) (i : ι) (p : N i) (q : M) :
    0 ≤ distToBase Φ i p q :=
  Real.sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; positivity)

/-- `distPiecePiece` is bounded above by the three-step path length through any `x : S i` and
`y : S j`. -/
theorem distPiecePiece_le (Φ : ∀ i, S i → M) {i j : ι} (p : N i) (q : N j) (x : S i) (y : S j) :
    distPiecePiece Φ i j p q ≤ dist p x.1 + dist (Φ i x) (Φ j y) + dist y.1 q :=
  csInf_le (bddBelow_distPiecePiece Φ i j p q) ⟨(x, y), mem_univ (x, y), rfl⟩

/-- `distPiecePiece` is always nonnegative. -/
theorem distPiecePiece_nonneg (Φ : ∀ i, S i → M) (i j : ι) (p : N i) (q : N j) :
    0 ≤ distPiecePiece Φ i j p q :=
  Real.sInf_nonneg (by rintro _ ⟨xy, -, rfl⟩; positivity)

/-- When `S i` is nonempty and compact and `Φ i` is an isometry, `distToBase Φ i p q` attains
its infimum at some `x : S i`. -/
theorem exists_distToBase_eq (Φ : ∀ i, S i → M) {i : ι} (hS_ne : (S i).Nonempty)
    (hS_compact : IsCompact (S i)) (hΦ_isom : Isometry (Φ i)) (p : N i) (q : M) :
    ∃ x : S i, distToBase Φ i p q = dist p x.1 + dist (Φ i x) q := by
  have hcomp : CompactSpace (S i) := isCompact_iff_compactSpace.mp hS_compact
  have hne : Nonempty (S i) := hS_ne.to_subtype
  let g : S i → ℝ := fun x ↦ dist p x.1 + dist (Φ i x) q
  have hg : Continuous g :=
    (continuous_const.dist continuous_subtype_val).add
      ((hΦ_isom.continuous).dist continuous_const)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  refine ⟨x, le_antisymm (distToBase_le Φ p q x) ?_⟩
  exact le_csInf (Set.univ_nonempty.image g) (by rintro _ ⟨y, hy, rfl⟩; exact hx hy)

/-- When `S i` and `S j` are nonempty and compact and `Φ i`, `Φ j` are isometries,
`distPiecePiece Φ i j p q` attains its infimum at some pair `(x, y) : S i × S j`. -/
theorem exists_distPiecePiece_eq (Φ : ∀ i, S i → M) {i j : ι}
    (hSi_ne : (S i).Nonempty) (hSj_ne : (S j).Nonempty)
    (hSi_compact : IsCompact (S i)) (hSj_compact : IsCompact (S j))
    (hΦi_isom : Isometry (Φ i)) (hΦj_isom : Isometry (Φ j)) (p : N i) (q : N j) :
    ∃ x : S i, ∃ y : S j,
      distPiecePiece Φ i j p q = dist p x.1 + dist (Φ i x) (Φ j y) + dist y.1 q := by
  have hci : CompactSpace (S i) := isCompact_iff_compactSpace.mp hSi_compact
  have hcj : CompactSpace (S j) := isCompact_iff_compactSpace.mp hSj_compact
  have hni : Nonempty (S i) := hSi_ne.to_subtype
  have hnj : Nonempty (S j) := hSj_ne.to_subtype
  let g : S i × S j → ℝ :=
    fun xy ↦ dist p xy.1.1 + dist (Φ i xy.1) (Φ j xy.2) + dist xy.2.1 q
  have hg : Continuous g :=
    ((continuous_const.dist (continuous_subtype_val.comp continuous_fst)).add
      ((hΦi_isom.continuous.comp continuous_fst).dist
        (hΦj_isom.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_snd).dist continuous_const)
  obtain ⟨⟨x, y⟩, -, hxy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  refine ⟨x, y, le_antisymm (distPiecePiece_le Φ p q x y) ?_⟩
  exact le_csInf (Set.univ_nonempty.image g) (by rintro _ ⟨uv, huv, rfl⟩; exact hxy huv)

/-- `distPiecePiece` is symmetric in `(i, p)` and `(j, q)`. -/
theorem distPiecePiece_comm (Φ : ∀ i, S i → M) (i j : ι) (p : N i) (q : N j) :
    distPiecePiece Φ i j p q = distPiecePiece Φ j i q p := by
  unfold distPiecePiece
  congr 1
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, -, rfl⟩
    refine ⟨⟨y, x⟩, mem_univ _, ?_⟩
    dsimp only
    rw [dist_comm p x.1, dist_comm y.1 q, dist_comm (Φ i x) (Φ j y)]
    ring
  · rintro ⟨⟨y, x⟩, -, rfl⟩
    refine ⟨⟨x, y⟩, mem_univ _, ?_⟩
    dsimp only
    rw [dist_comm q y.1, dist_comm x.1 p, dist_comm (Φ j y) (Φ i x)]
    ring

/-- The attachment metric `d_{𝒩, 𝒮}` on `Attachment M N S`. -/
noncomputable def attachDist (Φ : ∀ i, S i → M) : Attachment M N S → Attachment M N S → ℝ
  | .base x, .base y => dist x y
  | .piece i p _, .base y => distToBase Φ i p y
  | .base x, .piece j q _ => distToBase Φ j q x
  | .piece i p _, .piece j q _ => by
    classical
    exact if h : i = j then dist (h ▸ p) q else distPiecePiece Φ i j p q

@[simp]
theorem attachDist_base_base (Φ : ∀ i, S i → M) (x y : M) :
    attachDist Φ (.base x) (.base y) = dist x y :=
  rfl

@[simp]
theorem attachDist_piece_base (Φ : ∀ i, S i → M) {i : ι} {p : N i} (hp : p ∉ S i) (y : M) :
    attachDist Φ (.piece i p hp) (.base y) = distToBase Φ i p y :=
  rfl

@[simp]
theorem attachDist_base_piece (Φ : ∀ i, S i → M) (x : M) {j : ι} {q : N j} (hq : q ∉ S j) :
    attachDist Φ (.base x) (.piece j q hq) = distToBase Φ j q x :=
  rfl

@[simp]
theorem attachDist_piece_piece_same (Φ : ∀ i, S i → M) {i : ι} {p q : N i}
    (hp : p ∉ S i) (hq : q ∉ S i) :
    attachDist Φ (.piece i p hp) (.piece i q hq) = dist p q := by
  classical
  simp [attachDist]

@[simp]
theorem attachDist_piece_piece_ne (Φ : ∀ i, S i → M) {i j : ι} (hij : i ≠ j)
    {p : N i} {q : N j} (hp : p ∉ S i) (hq : q ∉ S j) :
    attachDist Φ (.piece i p hp) (.piece j q hq) = distPiecePiece Φ i j p q := by
  classical
  simp [attachDist, hij]

/-- Every point has zero attachment distance to itself. -/
@[simp]
theorem attachDist_self (Φ : ∀ i, S i → M) (a : Attachment M N S) :
    attachDist Φ a a = 0 := by
  cases a with
  | base x => simp
  | piece i p hp => simp

/-- The attachment distance is symmetric. -/
theorem attachDist_comm (Φ : ∀ i, S i → M) (a b : Attachment M N S) :
    attachDist Φ a b = attachDist Φ b a := by
  classical
  cases a with
  | base x =>
    cases b with
    | base y => exact dist_comm x y
    | piece j q hq => rfl
  | piece i p hp =>
    cases b with
    | base y => rfl
    | piece j q hq =>
      by_cases hij : i = j
      · subst hij
        simp [dist_comm]
      · simp [hij, Ne.symm hij, distPiecePiece_comm]

private theorem distToBase_le_add_distToBase (Φ : ∀ i, S i → M) {i : ι}
    (hS_ne : (S i).Nonempty) (hS_compact : IsCompact (S i)) (hΦ_isom : Isometry (Φ i))
    (p : N i) (x y : M) :
    distToBase Φ i p x ≤ dist x y + distToBase Φ i p y := by
  obtain ⟨u, hu⟩ := exists_distToBase_eq Φ hS_ne hS_compact hΦ_isom p y
  rw [hu]
  calc
    distToBase Φ i p x ≤ dist p u.1 + dist (Φ i u) x := distToBase_le Φ p x u
    _ ≤ dist p u.1 + (dist (Φ i u) y + dist y x) := by
      gcongr
      exact dist_triangle _ _ _
    _ = dist x y + (dist p u.1 + dist (Φ i u) y) := by
      rw [dist_comm x y]
      ring

private theorem dist_le_distToBase_add (Φ : ∀ i, S i → M) {i : ι}
    (hS_ne : (S i).Nonempty) (hS_compact : IsCompact (S i)) (hΦ_isom : Isometry (Φ i))
    (p : N i) (x y : M) :
    dist x y ≤ distToBase Φ i p x + distToBase Φ i p y := by
  obtain ⟨u, hu⟩ := exists_distToBase_eq Φ hS_ne hS_compact hΦ_isom p x
  obtain ⟨v, hv⟩ := exists_distToBase_eq Φ hS_ne hS_compact hΦ_isom p y
  rw [hu, hv]
  have huv : dist (Φ i u) (Φ i v) = dist u.1 v.1 := hΦ_isom.dist_eq u v
  calc
    dist x y ≤ dist x (Φ i u) + dist (Φ i u) (Φ i v) + dist (Φ i v) y :=
      dist_triangle4 _ _ _ _
    _ = dist (Φ i u) x + dist u.1 v.1 + dist (Φ i v) y := by
      rw [huv, dist_comm x (Φ i u)]
    _ ≤ dist (Φ i u) x + (dist u.1 p + dist p v.1) + dist (Φ i v) y := by
      gcongr
      exact dist_triangle _ _ _
    _ = (dist p u.1 + dist (Φ i u) x) + (dist p v.1 + dist (Φ i v) y) := by
      rw [dist_comm u.1 p]
      ring

private theorem distToBase_le_dist_add_distToBase (Φ : ∀ i, S i → M) {i : ι}
    (hS_ne : (S i).Nonempty) (hS_compact : IsCompact (S i)) (hΦ_isom : Isometry (Φ i))
    (p q : N i) (y : M) :
    distToBase Φ i p y ≤ dist p q + distToBase Φ i q y := by
  obtain ⟨v, hv⟩ := exists_distToBase_eq Φ hS_ne hS_compact hΦ_isom q y
  rw [hv]
  calc
    distToBase Φ i p y ≤ dist p v.1 + dist (Φ i v) y := distToBase_le Φ p y v
    _ ≤ (dist p q + dist q v.1) + dist (Φ i v) y := by
      gcongr
      exact dist_triangle _ _ _
    _ = dist p q + (dist q v.1 + dist (Φ i v) y) := by ring

private theorem dist_le_distToBase_add_piece (Φ : ∀ i, S i → M) {i : ι}
    (hS_ne : (S i).Nonempty) (hS_compact : IsCompact (S i)) (hΦ_isom : Isometry (Φ i))
    (p q : N i) (y : M) :
    dist p q ≤ distToBase Φ i p y + distToBase Φ i q y := by
  obtain ⟨u, hu⟩ := exists_distToBase_eq Φ hS_ne hS_compact hΦ_isom p y
  obtain ⟨v, hv⟩ := exists_distToBase_eq Φ hS_ne hS_compact hΦ_isom q y
  rw [hu, hv]
  have huv : dist u.1 v.1 = dist (Φ i u) (Φ i v) := (hΦ_isom.dist_eq u v).symm
  calc
    dist p q ≤ dist p u.1 + dist u.1 v.1 + dist v.1 q := dist_triangle4 _ _ _ _
    _ = dist p u.1 + dist (Φ i u) (Φ i v) + dist q v.1 := by
      rw [huv, dist_comm v.1 q]
    _ ≤ dist p u.1 + (dist (Φ i u) y + dist y (Φ i v)) + dist q v.1 := by
      gcongr
      exact dist_triangle _ _ _
    _ = (dist p u.1 + dist (Φ i u) y) + (dist q v.1 + dist (Φ i v) y) := by
      rw [dist_comm y (Φ i v)]
      ring

private theorem distPiecePiece_le_distToBase_add (Φ : ∀ i, S i → M) {i j : ι}
    (hSi_ne : (S i).Nonempty) (hSj_ne : (S j).Nonempty)
    (hSi_compact : IsCompact (S i)) (hSj_compact : IsCompact (S j))
    (hΦi_isom : Isometry (Φ i)) (hΦj_isom : Isometry (Φ j))
    (p : N i) (q : N j) (y : M) :
    distPiecePiece Φ i j p q ≤ distToBase Φ i p y + distToBase Φ j q y := by
  obtain ⟨u, hu⟩ := exists_distToBase_eq Φ hSi_ne hSi_compact hΦi_isom p y
  obtain ⟨v, hv⟩ := exists_distToBase_eq Φ hSj_ne hSj_compact hΦj_isom q y
  rw [hu, hv]
  calc
    distPiecePiece Φ i j p q ≤ dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 q :=
      distPiecePiece_le Φ p q u v
    _ ≤ dist p u.1 + (dist (Φ i u) y + dist y (Φ j v)) + dist v.1 q := by
      gcongr
      exact dist_triangle _ _ _
    _ = (dist p u.1 + dist (Φ i u) y) + (dist q v.1 + dist (Φ j v) y) := by
      rw [dist_comm v.1 q, dist_comm y (Φ j v)]
      ring

private theorem distToBase_le_distPiecePiece_add_distToBase (Φ : ∀ i, S i → M) {i j : ι}
    (hSi_ne : (S i).Nonempty) (hSj_ne : (S j).Nonempty)
    (hSi_compact : IsCompact (S i)) (hSj_compact : IsCompact (S j))
    (hΦi_isom : Isometry (Φ i)) (hΦj_isom : Isometry (Φ j))
    (p : N i) (q : N j) (y : M) :
    distToBase Φ i p y ≤ distPiecePiece Φ i j p q + distToBase Φ j q y := by
  obtain ⟨u, v, huv⟩ :=
    exists_distPiecePiece_eq Φ hSi_ne hSj_ne hSi_compact hSj_compact hΦi_isom hΦj_isom p q
  obtain ⟨w, hw⟩ := exists_distToBase_eq Φ hSj_ne hSj_compact hΦj_isom q y
  rw [huv, hw]
  have hvw : dist (Φ j v) (Φ j w) = dist v.1 w.1 := hΦj_isom.dist_eq v w
  calc
    distToBase Φ i p y ≤ dist p u.1 + dist (Φ i u) y := distToBase_le Φ p y u
    _ ≤ dist p u.1 + (dist (Φ i u) (Φ j v) + dist (Φ j v) (Φ j w) + dist (Φ j w) y) := by
      gcongr
      exact dist_triangle4 _ _ _ _
    _ = dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 w.1 + dist (Φ j w) y := by
      rw [hvw]; ring
    _ ≤ dist p u.1 + dist (Φ i u) (Φ j v) + (dist v.1 q + dist q w.1) + dist (Φ j w) y := by
      gcongr
      exact dist_triangle _ _ _
    _ = (dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 q) + (dist q w.1 + dist (Φ j w) y) := by
      ring

private theorem distPiecePiece_le_dist_add_distPiecePiece (Φ : ∀ i, S i → M) {i j : ι}
    (hSi_ne : (S i).Nonempty) (hSj_ne : (S j).Nonempty)
    (hSi_compact : IsCompact (S i)) (hSj_compact : IsCompact (S j))
    (hΦi_isom : Isometry (Φ i)) (hΦj_isom : Isometry (Φ j))
    (p r : N i) (q : N j) :
    distPiecePiece Φ i j p q ≤ dist p r + distPiecePiece Φ i j r q := by
  obtain ⟨u, v, huv⟩ :=
    exists_distPiecePiece_eq Φ hSi_ne hSj_ne hSi_compact hSj_compact hΦi_isom hΦj_isom r q
  rw [huv]
  calc
    distPiecePiece Φ i j p q ≤ dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 q :=
      distPiecePiece_le Φ p q u v
    _ ≤ (dist p r + dist r u.1) + dist (Φ i u) (Φ j v) + dist v.1 q := by
      gcongr
      exact dist_triangle _ _ _
    _ = dist p r + (dist r u.1 + dist (Φ i u) (Φ j v) + dist v.1 q) := by ring

private theorem dist_le_distPiecePiece_add (Φ : ∀ i, S i → M) {i j : ι}
    (hSi_ne : (S i).Nonempty) (hSj_ne : (S j).Nonempty)
    (hSi_compact : IsCompact (S i)) (hSj_compact : IsCompact (S j))
    (hΦi_isom : Isometry (Φ i)) (hΦj_isom : Isometry (Φ j))
    (p r : N i) (q : N j) :
    dist p r ≤ distPiecePiece Φ i j p q + distPiecePiece Φ i j r q := by
  obtain ⟨u₁, v₁, h₁⟩ :=
    exists_distPiecePiece_eq Φ hSi_ne hSj_ne hSi_compact hSj_compact hΦi_isom hΦj_isom p q
  obtain ⟨u₂, v₂, h₂⟩ :=
    exists_distPiecePiece_eq Φ hSi_ne hSj_ne hSi_compact hSj_compact hΦi_isom hΦj_isom r q
  rw [h₁, h₂]
  have hu : dist u₁.1 u₂.1 = dist (Φ i u₁) (Φ i u₂) := (hΦi_isom.dist_eq u₁ u₂).symm
  have hv : dist (Φ j v₁) (Φ j v₂) = dist v₁.1 v₂.1 := hΦj_isom.dist_eq v₁ v₂
  calc
    dist p r ≤ dist p u₁.1 + dist u₁.1 u₂.1 + dist u₂.1 r := dist_triangle4 _ _ _ _
    _ = dist p u₁.1 + dist (Φ i u₁) (Φ i u₂) + dist r u₂.1 := by
      rw [hu, dist_comm u₂.1 r]
    _ ≤ dist p u₁.1 + (dist (Φ i u₁) (Φ j v₁) + dist (Φ j v₁) (Φ j v₂) +
          dist (Φ j v₂) (Φ i u₂)) + dist r u₂.1 := by
      gcongr
      exact dist_triangle4 _ _ _ _
    _ = dist p u₁.1 + dist (Φ i u₁) (Φ j v₁) + dist v₁.1 v₂.1 +
          dist (Φ i u₂) (Φ j v₂) + dist r u₂.1 := by
      rw [hv, dist_comm (Φ j v₂) (Φ i u₂)]; ring
    _ ≤ dist p u₁.1 + dist (Φ i u₁) (Φ j v₁) + (dist v₁.1 q + dist q v₂.1) +
          dist (Φ i u₂) (Φ j v₂) + dist r u₂.1 := by
      gcongr
      exact dist_triangle _ _ _
    _ = (dist p u₁.1 + dist (Φ i u₁) (Φ j v₁) + dist v₁.1 q) +
          (dist r u₂.1 + dist (Φ i u₂) (Φ j v₂) + dist v₂.1 q) := by
      rw [dist_comm q v₂.1]; ring

private theorem distPiecePiece_triangle (Φ : ∀ i, S i → M) {i j k : ι}
    (hSi_ne : (S i).Nonempty) (hSj_ne : (S j).Nonempty) (hSk_ne : (S k).Nonempty)
    (hSi_compact : IsCompact (S i)) (hSj_compact : IsCompact (S j))
    (hSk_compact : IsCompact (S k))
    (hΦi_isom : Isometry (Φ i)) (hΦj_isom : Isometry (Φ j)) (hΦk_isom : Isometry (Φ k))
    (p : N i) (q : N j) (r : N k) :
    distPiecePiece Φ i k p r ≤ distPiecePiece Φ i j p q + distPiecePiece Φ j k q r := by
  obtain ⟨u, v₁, h₁⟩ :=
    exists_distPiecePiece_eq Φ hSi_ne hSj_ne hSi_compact hSj_compact hΦi_isom hΦj_isom p q
  obtain ⟨v₂, w, h₂⟩ :=
    exists_distPiecePiece_eq Φ hSj_ne hSk_ne hSj_compact hSk_compact hΦj_isom hΦk_isom q r
  rw [h₁, h₂]
  have hv : dist (Φ j v₁) (Φ j v₂) = dist v₁.1 v₂.1 := hΦj_isom.dist_eq v₁ v₂
  calc
    distPiecePiece Φ i k p r ≤ dist p u.1 + dist (Φ i u) (Φ k w) + dist w.1 r :=
      distPiecePiece_le Φ p r u w
    _ ≤ dist p u.1 + (dist (Φ i u) (Φ j v₁) + dist (Φ j v₁) (Φ j v₂) +
          dist (Φ j v₂) (Φ k w)) + dist w.1 r := by
      gcongr
      exact dist_triangle4 _ _ _ _
    _ = dist p u.1 + dist (Φ i u) (Φ j v₁) + dist v₁.1 v₂.1 +
          dist (Φ j v₂) (Φ k w) + dist w.1 r := by
      rw [hv]; ring
    _ ≤ dist p u.1 + dist (Φ i u) (Φ j v₁) + (dist v₁.1 q + dist q v₂.1) +
          dist (Φ j v₂) (Φ k w) + dist w.1 r := by
      gcongr
      exact dist_triangle _ _ _
    _ = (dist p u.1 + dist (Φ i u) (Φ j v₁) + dist v₁.1 q) +
          (dist q v₂.1 + dist (Φ j v₂) (Φ k w) + dist w.1 r) := by ring

private theorem attachDist_triangle_piece_mid (Φ : ∀ i, S i → M)
    (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i))
    (hΦ_isom : ∀ i, Isometry (Φ i)) (a : Attachment M N S) {j : ι} (q : N j) (hq : q ∉ S j)
    (c : Attachment M N S) :
    attachDist Φ a c ≤ attachDist Φ a (.piece j q hq) + attachDist Φ (.piece j q hq) c := by
  cases a with
  | base x =>
    cases c with
    | base z =>
      simpa [attachDist_comm Φ (.base x) (.piece j q hq)] using
        dist_le_distToBase_add Φ (hS_ne j) (hS_compact j) (hΦ_isom j) q x z
    | piece k r hr =>
      by_cases hjk : j = k
      · subst hjk
        simpa [dist_comm q r, add_comm] using
          distToBase_le_dist_add_distToBase Φ (hS_ne j) (hS_compact j) (hΦ_isom j) r q x
      · rw [attachDist_base_piece, attachDist_base_piece, attachDist_piece_piece_ne Φ hjk,
          distPiecePiece_comm Φ j k q r, add_comm]
        exact distToBase_le_distPiecePiece_add_distToBase Φ (hS_ne k) (hS_ne j)
          (hS_compact k) (hS_compact j) (hΦ_isom k) (hΦ_isom j) r q x
  | piece i p hp =>
    cases c with
    | base z =>
      by_cases hij : i = j
      · subst hij
        simpa using distToBase_le_dist_add_distToBase Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p q z
      · simpa [hij] using distToBase_le_distPiecePiece_add_distToBase Φ (hS_ne i) (hS_ne j)
          (hS_compact i) (hS_compact j) (hΦ_isom i) (hΦ_isom j) p q z
    | piece k r hr =>
      by_cases hij : i = j <;> by_cases hjk : j = k
      · subst hij hjk; simp [dist_triangle]
      · subst hij
        simpa [hjk] using distPiecePiece_le_dist_add_distPiecePiece Φ (hS_ne i) (hS_ne k)
          (hS_compact i) (hS_compact k) (hΦ_isom i) (hΦ_isom k) p q r
      · subst hjk
        rw [attachDist_piece_piece_ne Φ hij, attachDist_piece_piece_ne Φ hij,
          attachDist_piece_piece_same, distPiecePiece_comm Φ i j p r,
          distPiecePiece_comm Φ i j p q, dist_comm q r, add_comm]
        exact distPiecePiece_le_dist_add_distPiecePiece Φ (hS_ne j) (hS_ne i)
          (hS_compact j) (hS_compact i) (hΦ_isom j) (hΦ_isom i) r q p
      · by_cases hik : i = k
        · subst hik
          simpa [hij, Ne.symm hij, distPiecePiece_comm Φ j i q r] using
            dist_le_distPiecePiece_add Φ (hS_ne i) (hS_ne j)
              (hS_compact i) (hS_compact j) (hΦ_isom i) (hΦ_isom j) p r q
        · simpa [hij, hjk, hik] using distPiecePiece_triangle Φ (hS_ne i) (hS_ne j) (hS_ne k)
            (hS_compact i) (hS_compact j) (hS_compact k)
            (hΦ_isom i) (hΦ_isom j) (hΦ_isom k) p q r

/-- Triangle inequality for the attachment distance `attachDist`. -/
theorem attachDist_triangle (Φ : ∀ i, S i → M)
    (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i))
    (hΦ_isom : ∀ i, Isometry (Φ i)) (a b c : Attachment M N S) :
    attachDist Φ a c ≤ attachDist Φ a b + attachDist Φ b c := by
  cases b with
  | piece j q hq => exact attachDist_triangle_piece_mid Φ hS_ne hS_compact hΦ_isom a q hq c
  | base y =>
    cases a with
    | base x =>
      cases c with
      | base z => exact dist_triangle x y z
      | piece k r hr =>
        simpa using distToBase_le_add_distToBase Φ (hS_ne k) (hS_compact k) (hΦ_isom k) r x y
    | piece i p hp =>
      cases c with
      | base z =>
        simpa [add_comm] using
          distToBase_le_add_distToBase Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p z y |>.trans_eq
            (by rw [dist_comm z y, add_comm])
      | piece k r hr =>
        by_cases hik : i = k
        · subst hik
          simpa using dist_le_distToBase_add_piece Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p r y
        · simpa [hik] using distPiecePiece_le_distToBase_add Φ (hS_ne i) (hS_ne k)
            (hS_compact i) (hS_compact k) (hΦ_isom i) (hΦ_isom k) p r y

/-- Two points of `Attachment M N S` at zero `attachDist` are equal. -/
theorem eq_of_attachDist_eq_zero (Φ : ∀ i, S i → M)
    (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i))
    (hΦ_isom : ∀ i, Isometry (Φ i)) {a b : Attachment M N S} (h : attachDist Φ a b = 0) :
    a = b := by
  cases a with
  | base x =>
    cases b with
    | base y => exact congrArg Attachment.base (eq_of_dist_eq_zero h)
    | piece j q hq =>
      obtain ⟨u, hu⟩ := exists_distToBase_eq Φ (hS_ne j) (hS_compact j) (hΦ_isom j) q x
      rw [attachDist_base_piece, hu] at h
      have h0 : dist q u.1 = 0 := le_antisymm
        (le_trans (le_add_of_nonneg_right dist_nonneg) h.le) dist_nonneg
      exact absurd (eq_of_dist_eq_zero h0 ▸ u.2) hq
  | piece i p hp =>
    cases b with
    | base y =>
      obtain ⟨u, hu⟩ := exists_distToBase_eq Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p y
      rw [attachDist_piece_base, hu] at h
      have h0 : dist p u.1 = 0 := le_antisymm
        (le_trans (le_add_of_nonneg_right dist_nonneg) h.le) dist_nonneg
      exact absurd (eq_of_dist_eq_zero h0 ▸ u.2) hp
    | piece j q hq =>
      by_cases hij : i = j
      · subst hij
        rw [attachDist_piece_piece_same] at h
        obtain rfl := eq_of_dist_eq_zero h
        rfl
      · obtain ⟨u, v, huv⟩ := exists_distPiecePiece_eq Φ (hS_ne i) (hS_ne j)
          (hS_compact i) (hS_compact j) (hΦ_isom i) (hΦ_isom j) p q
        rw [attachDist_piece_piece_ne Φ hij, huv] at h
        have h0 : dist p u.1 = 0 := by
          have : dist p u.1 ≤ dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 q := by
            linarith [dist_nonneg (x := Φ i u) (y := Φ j v), dist_nonneg (x := v.1) (y := q)]
          exact le_antisymm (this.trans h.le) dist_nonneg
        exact absurd (eq_of_dist_eq_zero h0 ▸ u.2) hp

/-- The metric space structure on `Attachment M N S` determined by the attaching maps `Φ`. -/
@[instance_reducible]
noncomputable def metricSpace (Φ : ∀ i, S i → M)
    (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i))
    (hΦ_isom : ∀ i, Isometry (Φ i)) :
    MetricSpace (Attachment M N S) where
  dist := attachDist Φ
  dist_self := attachDist_self Φ
  dist_comm := attachDist_comm Φ
  dist_triangle := attachDist_triangle Φ hS_ne hS_compact hΦ_isom
  eq_of_dist_eq_zero := eq_of_attachDist_eq_zero Φ hS_ne hS_compact hΦ_isom

section MetricAPI

variable (Φ : ∀ i, S i → M)
variable (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i))
variable (hΦ_isom : ∀ i, Isometry (Φ i))

/-- Unfolding lemma for `dist` in `Attachment.metricSpace`. -/
theorem dist_eq_attachDist (a b : Attachment M N S) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist a b = attachDist Φ a b :=
  rfl

@[simp]
theorem dist_base_base (x y : M) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist (.base x) (.base y) = dist x y :=
  rfl

@[simp]
theorem dist_piece_base {i : ι} {p : N i} (hp : p ∉ S i) (y : M) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist (.piece i p hp) (.base y) =
      distToBase Φ i p y :=
  rfl

@[simp]
theorem dist_base_piece (x : M) {j : ι} {q : N j} (hq : q ∉ S j) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist (.base x) (.piece j q hq) =
      distToBase Φ j q x :=
  rfl

@[simp]
theorem dist_piece_piece_same {i : ι} {p q : N i} (hp : p ∉ S i) (hq : q ∉ S i) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist (.piece i p hp) (.piece i q hq) =
      dist p q :=
  attachDist_piece_piece_same Φ hp hq

@[simp]
theorem dist_piece_piece_ne {i j : ι} (hij : i ≠ j) {p : N i} {q : N j}
    (hp : p ∉ S i) (hq : q ∉ S j) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist (.piece i p hp) (.piece j q hq) =
      distPiecePiece Φ i j p q :=
  attachDist_piece_piece_ne Φ hij hp hq

/-- Distance between `inclPiece Φ i p` and a base point `.base q` equals `distToBase Φ i p q`. -/
theorem dist_inclPiece_base {i : ι} (p : N i) (q : M) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist (inclPiece Φ i p) (.base q) =
      distToBase Φ i p q := by
  by_cases hp : p ∈ S i
  · rw [inclPiece_mem Φ hp, dist_base_base]
    refine le_antisymm ?_ ?_
    · have : Nonempty (S i) := ⟨⟨p, hp⟩⟩
      refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨x, -, rfl⟩
      calc
        dist (Φ i ⟨p, hp⟩) q ≤ dist (Φ i ⟨p, hp⟩) (Φ i x) + dist (Φ i x) q :=
          dist_triangle _ _ _
        _ = dist p x.1 + dist (Φ i x) q := by
          rw [(hΦ_isom i).dist_eq ⟨p, hp⟩ x]; rfl
    · simpa using distToBase_le Φ p q ⟨p, hp⟩
  · rw [inclPiece_not_mem Φ hp, dist_piece_base]

/-- Distance between two points from the same piece `N i` equals their distance in `N i`. -/
theorem dist_inclPiece_inclPiece_eq {i : ι} (p q : N i) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist
      (inclPiece Φ i p) (inclPiece Φ i q) = dist p q := by
  by_cases hp : p ∈ S i <;> by_cases hq : q ∈ S i
  · rw [inclPiece_mem Φ hp, inclPiece_mem Φ hq, dist_base_base]
    exact (hΦ_isom i).dist_eq ⟨p, hp⟩ ⟨q, hq⟩
  · rw [inclPiece_mem Φ hp, inclPiece_not_mem Φ hq, dist_base_piece]
    refine le_antisymm (by simpa [dist_comm] using distToBase_le Φ q (Φ i ⟨p, hp⟩) ⟨p, hp⟩) ?_
    have : Nonempty (S i) := ⟨⟨p, hp⟩⟩
    refine le_csInf (Set.univ_nonempty.image _) ?_
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [(hΦ_isom i).dist_eq x ⟨p, hp⟩, Subtype.dist_eq]
    exact (dist_triangle p x.1 q).trans_eq
      (by rw [dist_comm p x.1, dist_comm x.1 q, add_comm])
  · rw [inclPiece_not_mem Φ hp, inclPiece_mem Φ hq, dist_piece_base]
    refine le_antisymm (by simpa using distToBase_le Φ p (Φ i ⟨q, hq⟩) ⟨q, hq⟩) ?_
    have : Nonempty (S i) := ⟨⟨q, hq⟩⟩
    refine le_csInf (Set.univ_nonempty.image _) ?_
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [(hΦ_isom i).dist_eq x ⟨q, hq⟩, Subtype.dist_eq]
    exact dist_triangle _ _ _
  · rw [inclPiece_not_mem Φ hp, inclPiece_not_mem Φ hq, dist_piece_piece_same]

/-- Distance between points from distinct pieces `N i` and `N j` equals `distPiecePiece`. -/
theorem dist_inclPiece_inclPiece_ne {i j : ι} (hij : i ≠ j) (p : N i) (q : N j) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist
      (inclPiece Φ i p) (inclPiece Φ j q) = distPiecePiece Φ i j p q := by
  by_cases hp : p ∈ S i <;> by_cases hq : q ∈ S j
  · rw [inclPiece_mem Φ hp, inclPiece_mem Φ hq, dist_base_base]
    refine le_antisymm ?_ ?_
    · have : Nonempty (S i) := ⟨⟨p, hp⟩⟩
      have : Nonempty (S j) := ⟨⟨q, hq⟩⟩
      refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, y⟩, -, rfl⟩
      calc
        dist (Φ i ⟨p, hp⟩) (Φ j ⟨q, hq⟩)
            ≤ dist (Φ i ⟨p, hp⟩) (Φ i x) + dist (Φ i x) (Φ j y) + dist (Φ j y) (Φ j ⟨q, hq⟩) :=
          dist_triangle4 _ _ _ _
        _ = dist p x.1 + dist (Φ i x) (Φ j y) + dist y.1 q := by
          rw [(hΦ_isom i).dist_eq ⟨p, hp⟩ x, (hΦ_isom j).dist_eq y ⟨q, hq⟩]; rfl
    · simpa using distPiecePiece_le Φ p q ⟨p, hp⟩ ⟨q, hq⟩
  · rw [inclPiece_mem Φ hp, inclPiece_not_mem Φ hq, dist_base_piece]
    refine le_antisymm ?_ ?_
    · have : Nonempty (S i) := ⟨⟨p, hp⟩⟩
      have : Nonempty (S j) := (hS_ne j).to_subtype
      refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, y⟩, -, rfl⟩
      calc
        distToBase Φ j q (Φ i ⟨p, hp⟩) ≤ dist q y.1 + dist (Φ j y) (Φ i ⟨p, hp⟩) :=
          distToBase_le Φ q _ y
        _ ≤ dist q y.1 + (dist (Φ j y) (Φ i x) + dist (Φ i x) (Φ i ⟨p, hp⟩)) := by
          gcongr
          exact dist_triangle _ _ _
        _ = dist p x.1 + dist (Φ i x) (Φ j y) + dist y.1 q := by
          rw [(hΦ_isom i).dist_eq x ⟨p, hp⟩, Subtype.dist_eq, dist_comm q y.1,
            dist_comm (Φ j y) (Φ i x), dist_comm x.1 p]
          ring
    · obtain ⟨y, hy⟩ := exists_distToBase_eq Φ (hS_ne j) (hS_compact j) (hΦ_isom j) q (Φ i ⟨p, hp⟩)
      rw [hy]
      calc
        dist q y.1 + dist (Φ j y) (Φ i ⟨p, hp⟩)
            = dist p (⟨p, hp⟩ : S i).1 + dist (Φ i ⟨p, hp⟩) (Φ j y) + dist y.1 q := by
          rw [dist_self, zero_add, dist_comm q y.1, dist_comm (Φ j y) (Φ i ⟨p, hp⟩)]
          ring
        _ ≥ distPiecePiece Φ i j p q := distPiecePiece_le Φ p q ⟨p, hp⟩ y
  · rw [inclPiece_not_mem Φ hp, inclPiece_mem Φ hq, dist_piece_base]
    refine le_antisymm ?_ ?_
    · have : Nonempty (S i) := (hS_ne i).to_subtype
      have : Nonempty (S j) := ⟨⟨q, hq⟩⟩
      refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨x, y⟩, -, rfl⟩
      calc
        distToBase Φ i p (Φ j ⟨q, hq⟩) ≤ dist p x.1 + dist (Φ i x) (Φ j ⟨q, hq⟩) :=
          distToBase_le Φ p _ x
        _ ≤ dist p x.1 + (dist (Φ i x) (Φ j y) + dist (Φ j y) (Φ j ⟨q, hq⟩)) := by
          gcongr
          exact dist_triangle _ _ _
        _ = dist p x.1 + dist (Φ i x) (Φ j y) + dist y.1 q := by
          rw [(hΦ_isom j).dist_eq y ⟨q, hq⟩, Subtype.dist_eq]
          ring
    · obtain ⟨x, hx⟩ := exists_distToBase_eq Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p (Φ j ⟨q, hq⟩)
      rw [hx]
      simpa using distPiecePiece_le Φ p q x ⟨q, hq⟩
  · rw [inclPiece_not_mem Φ hp, inclPiece_not_mem Φ hq,
      dist_piece_piece_ne Φ hS_ne hS_compact hΦ_isom hij]

/-- The base inclusion `inclBase : M → Attachment M N S` is an isometry. -/
theorem isometry_inclBase :
    @Isometry M (Attachment M N S) _
      (metricSpace Φ hS_ne hS_compact hΦ_isom).toPseudoEMetricSpace inclBase :=
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Each piece inclusion `inclPiece Φ i : N i → Attachment M N S` is an isometry. -/
theorem isometry_inclPiece (i : ι) :
    @Isometry (N i) (Attachment M N S) _
      (metricSpace Φ hS_ne hS_compact hΦ_isom).toPseudoEMetricSpace (inclPiece Φ i) :=
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  Isometry.of_dist_eq fun p q ↦ dist_inclPiece_inclPiece_eq Φ hS_ne hS_compact hΦ_isom p q

/-- The interior `N i \ S i` of each piece `i` is open in `Attachment M N S`. -/
theorem isOpen_piece (i : ι) :
    @IsOpen (Attachment M N S)
      (metricSpace Φ hS_ne hS_compact hΦ_isom).toUniformSpace.toTopologicalSpace
      {x : Attachment M N S | ∃ p hp, x = .piece i p hp} := by
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  rw [Metric.isOpen_iff]
  rintro x ⟨p, hp, rfl⟩
  have hpos : 0 < Metric.infDist p (S i) :=
    ((hS_compact i).isClosed.notMem_iff_infDist_pos (hS_ne i)).mp hp
  refine ⟨Metric.infDist p (S i), hpos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  cases y with
  | base q =>
    obtain ⟨u, hu⟩ := exists_distToBase_eq Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p q
    rw [dist_piece_base, hu] at hy
    have hle : Metric.infDist p (S i) ≤ dist p u.1 + dist (Φ i u) q :=
      (Metric.infDist_le_dist_of_mem u.2).trans (le_add_of_nonneg_right dist_nonneg)
    exact absurd (hy.trans_le hle) (lt_irrefl _)
  | piece j q hq =>
    by_cases hij : i = j
    · subst hij
      exact ⟨q, hq, rfl⟩
    · obtain ⟨u, v, huv⟩ := exists_distPiecePiece_eq Φ (hS_ne i) (hS_ne j)
        (hS_compact i) (hS_compact j) (hΦ_isom i) (hΦ_isom j) p q
      rw [dist_piece_piece_ne Φ hS_ne hS_compact hΦ_isom hij, huv] at hy
      have hle : Metric.infDist p (S i) ≤ dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 q := by
        have h1 : Metric.infDist p (S i) ≤ dist p u.1 := Metric.infDist_le_dist_of_mem u.2
        linarith [dist_nonneg (x := Φ i u) (y := Φ j v), dist_nonneg (x := v.1) (y := q)]
      exact absurd (hy.trans_le hle) (lt_irrefl _)

/-- The range of the base inclusion `inclBase` is closed in `Attachment M N S`. -/
theorem isClosed_range_inclBase :
    @IsClosed (Attachment M N S)
      (metricSpace Φ hS_ne hS_compact hΦ_isom).toUniformSpace.toTopologicalSpace
      (Set.range (inclBase : M → Attachment M N S)) := by
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  rw [← isOpen_compl_iff]
  have hcompl :
      (Set.range (inclBase : M → Attachment M N S))ᶜ =
        ⋃ i : ι, {x : Attachment M N S | ∃ p hp, x = .piece i p hp} := by
    ext x
    cases x with
    | base y => simp [inclBase]
    | piece i p hp =>
      simp only [Set.mem_compl_iff, Set.mem_range, inclBase_apply, reduceCtorEq, exists_false,
        not_false_eq_true, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨i, p, hp, rfl⟩
  rw [hcompl]
  exact isOpen_iUnion fun i ↦ isOpen_piece Φ hS_ne hS_compact hΦ_isom i

private noncomputable def projToBase (Φ : ∀ i, S i → M)
    (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i)) :
    Attachment M N S → M
  | .base x => x
  | .piece i p _ =>
    let x := Classical.choose ((hS_compact i).exists_infDist_eq_dist (hS_ne i) p)
    have hx : x ∈ S i :=
      (Classical.choose_spec ((hS_compact i).exists_infDist_eq_dist (hS_ne i) p)).1
    Φ i ⟨x, hx⟩

private theorem dist_projToBase_le (Φ : ∀ i, S i → M)
    (hS_ne : ∀ i, (S i).Nonempty) (hS_compact : ∀ i, IsCompact (S i))
    (hΦ_isom : ∀ i, Isometry (Φ i)) (z : Attachment M N S) :
    @dist _ (metricSpace Φ hS_ne hS_compact hΦ_isom).toDist
        z (.base (projToBase Φ hS_ne hS_compact z)) ≤
      match z with
      | .base _ => 0
      | .piece i p _ => Metric.infDist p (S i) := by
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  cases z with
  | base x => simp [projToBase]
  | piece i p hp =>
    simp only [projToBase, dist_piece_base]
    have hspec := Classical.choose_spec ((hS_compact i).exists_infDist_eq_dist (hS_ne i) p)
    set x := Classical.choose ((hS_compact i).exists_infDist_eq_dist (hS_ne i) p)
    calc
      distToBase Φ i p (Φ i ⟨x, hspec.1⟩)
          ≤ dist p x + dist (Φ i ⟨x, hspec.1⟩) (Φ i ⟨x, hspec.1⟩) :=
        distToBase_le Φ p _ ⟨x, hspec.1⟩
      _ = Metric.infDist p (S i) := by rw [dist_self, add_zero, hspec.2]

/-- If `M` and every `N i` are complete metric spaces, then `Attachment M N S` is complete. -/
theorem completeSpace [CompleteSpace M] [∀ i, CompleteSpace (N i)] :
    @CompleteSpace (Attachment M N S)
      (metricSpace Φ hS_ne hS_compact hΦ_isom).toUniformSpace := by
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let gap : Attachment M N S → ℝ
    | .base _ => 0
    | .piece i p _ => Metric.infDist p (S i)
  by_cases hgap : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, gap (u n) < ε
  · let v : ℕ → M := fun n ↦ projToBase Φ hS_ne hS_compact (u n)
    have hproj : ∀ n, dist (u n) (.base (v n)) ≤ gap (u n) :=
      fun n ↦ dist_projToBase_le Φ hS_ne hS_compact hΦ_isom (u n)
    have hv : CauchySeq v := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hu (ε / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hgap (ε / 3) (by positivity)
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      calc
        dist (v m) (v n) = dist (.base (v m) : Attachment M N S) (.base (v n)) := rfl
        _ ≤ dist (.base (v m)) (u m) + dist (u m) (u n) + dist (u n) (.base (v n)) :=
          dist_triangle4 _ _ _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by
          have hgm := (hproj m).trans_lt (hN₂ m hm2)
          have hgn := (hproj n).trans_lt (hN₂ n hn2)
          rw [dist_comm (.base (v m)) (u m)]
          exact add_lt_add (add_lt_add hgm (hN₁ m hm1 n hn1)) hgn
        _ = ε := by ring
    obtain ⟨m₀, hm₀⟩ := cauchySeq_tendsto_of_complete hv
    refine ⟨.base m₀, ?_⟩
    rw [Metric.tendsto_atTop] at hm₀ ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hm₀ (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hgap (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    calc
      dist (u n) (.base m₀)
          ≤ dist (u n) (Attachment.base (v n)) + dist (Attachment.base (v n)) (.base m₀) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hproj n).trans_lt (hN₂ n hn2)) (hN₁ n hn1)
      _ = ε := add_halves ε
  · push Not at hgap
    obtain ⟨ε, hε, hN⟩ := hgap
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N₀, hN₀⟩ := hu ε hε
    obtain ⟨n₀, hn₀, hgn₀⟩ := hN N₀
    cases hun₀ : u n₀ with
    | base x =>
      simp only [hun₀, gap] at hgn₀
      linarith
    | piece i₀ p₀ hp₀ =>
      simp only [hun₀, gap] at hgn₀
      have hmem : ∀ n ≥ N₀, ∃ q : N i₀, ∃ hq : q ∉ S i₀, u n = .piece i₀ q hq := by
        intro n hn
        have hd : dist (u n₀) (u n) < ε := hN₀ n₀ hn₀ n hn
        rw [hun₀] at hd
        cases hun : u n with
        | base y =>
          obtain ⟨x, hx⟩ := exists_distToBase_eq Φ (hS_ne i₀) (hS_compact i₀) (hΦ_isom i₀) p₀ y
          rw [hun, dist_piece_base, hx] at hd
          have hle : Metric.infDist p₀ (S i₀) ≤ dist p₀ x.1 + dist (Φ i₀ x) y :=
            (Metric.infDist_le_dist_of_mem x.2).trans (le_add_of_nonneg_right dist_nonneg)
          linarith
        | piece j q hq =>
          by_cases hij : i₀ = j
          · subst hij
            exact ⟨q, hq, rfl⟩
          · obtain ⟨x, y, hxy⟩ := exists_distPiecePiece_eq Φ (hS_ne i₀) (hS_ne j)
              (hS_compact i₀) (hS_compact j) (hΦ_isom i₀) (hΦ_isom j) p₀ q
            rw [hun, dist_piece_piece_ne Φ hS_ne hS_compact hΦ_isom hij, hxy] at hd
            have hle : Metric.infDist p₀ (S i₀) ≤
                dist p₀ x.1 + dist (Φ i₀ x) (Φ j y) + dist y.1 q := by
              have h1 : Metric.infDist p₀ (S i₀) ≤ dist p₀ x.1 := Metric.infDist_le_dist_of_mem x.2
              linarith [dist_nonneg (x := Φ i₀ x) (y := Φ j y), dist_nonneg (x := y.1) (y := q)]
            linarith
      let w : ℕ → N i₀ := fun n ↦
        if hn : N₀ ≤ n then Classical.choose (hmem n hn) else p₀
      have hw_eq : ∀ n ≥ N₀, inclPiece Φ i₀ (w n) = u n := by
        intro n hn
        simp only [w, dite_eq_left hn]
        have hspec := Classical.choose_spec (hmem n hn)
        exact (inclPiece_not_mem Φ hspec.1).trans hspec.2.symm
      have hw_cauchy : CauchySeq w := by
        rw [Metric.cauchySeq_iff]
        intro δ hδ
        obtain ⟨N₁, hN₁⟩ := hu δ hδ
        refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
        have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hm
        have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
        have hm1 : N₁ ≤ m := le_trans (le_max_right _ _) hm
        have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
        calc
          dist (w m) (w n) = dist (inclPiece Φ i₀ (w m)) (inclPiece Φ i₀ (w n)) :=
            ((isometry_inclPiece Φ hS_ne hS_compact hΦ_isom i₀).dist_eq _ _).symm
          _ = dist (u m) (u n) := by rw [hw_eq m hm0, hw_eq n hn0]
          _ < δ := hN₁ m hm1 n hn1
      obtain ⟨p_lim, hp_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
      refine ⟨inclPiece Φ i₀ p_lim, ?_⟩
      have hcont := (isometry_inclPiece Φ hS_ne hS_compact hΦ_isom i₀).continuous.tendsto p_lim
      have htend : Tendsto (fun n ↦ inclPiece Φ i₀ (w n)) atTop (𝓝 (inclPiece Φ i₀ p_lim)) :=
        hcont.comp hp_lim
      refine htend.congr' ?_
      rw [Filter.EventuallyEq, eventually_atTop]
      exact ⟨N₀, hw_eq⟩

end MetricAPI

end Distances

section Cardinality

/-- Cardinality bound for an attachment `Attachment M N S` across arbitrary universes. -/
theorem card_le_lift {M : Type u} {ι : Type v} {N : ι → Type w} {S : ∀ i, Set (N i)} :
    #(Attachment M N S) ≤
      Cardinal.lift.{max v w, u} #M + Cardinal.lift.{u, max v w} (Cardinal.sum fun i ↦ #(N i)) := by
  let f : Attachment M N S → M ⊕ (Σ i : ι, N i)
    | .base x => .inl x
    | .piece i p _ => .inr ⟨i, p⟩
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | base x =>
      cases b with
      | base y =>
        simp only [f, Sum.inl.injEq] at hab
        subst hab
        rfl
      | piece j q hq => simp [f] at hab
    | piece i p hp =>
      cases b with
      | base y => simp [f] at hab
      | piece j q hq =>
        simp only [f, Sum.inr.injEq, Sigma.mk.inj_iff] at hab
        obtain ⟨rfl, hpeq⟩ := hab
        cases eq_of_heq hpeq
        rfl
  calc
    #(Attachment M N S) ≤ #(M ⊕ (Σ i : ι, N i)) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.lift.{max v w, u} #M +
        Cardinal.lift.{u, max v w} (Cardinal.sum fun i ↦ #(N i)) := by
      rw [Cardinal.mk_sum, Cardinal.mk_sigma]

/-- Cardinality bound for an attachment `Attachment M N S` in a shared universe `u`. -/
theorem card_le {M : Type u} {ι : Type u} {N : ι → Type u} {S : ∀ i, Set (N i)} :
    #(Attachment M N S) ≤ #M + Cardinal.sum fun i ↦ #(N i) := by
  simpa using card_le_lift (M := M) (N := N) (S := S)

end Cardinality

end Attachment

/-! ### Bound Points -/

section BoundPoints

variable {M : Type*} [MetricSpace M]

/-- A point `p ∈ N` is *bound to* `s ∈ N` in `N` if for every exterior point `x ∉ N`, the
distance `dist p x` factors through `s` as `dist p s + dist s x`. -/
def IsBoundTo (N : Set M) (p s : M) : Prop :=
  p ∈ N ∧ s ∈ N ∧ ∀ x : M, x ∉ N → dist p x = dist p s + dist s x

/-- Unfolding characterization of `IsBoundTo`. -/
theorem isBoundTo_def (N : Set M) (p s : M) :
    IsBoundTo N p s ↔ p ∈ N ∧ s ∈ N ∧ ∀ x : M, x ∉ N → dist p x = dist p s + dist s x :=
  Iff.rfl

namespace IsBoundTo

/-- Every point of `N` is bound to itself in `N`. -/
theorem self {N : Set M} {p : M} (hp : p ∈ N) : IsBoundTo N p p :=
  ⟨hp, hp, fun _ _ ↦ by simp⟩

/-- If `p` is bound to `s` in `N`, then `dist p x = dist p s + dist s x` for all `x ∉ N`. -/
theorem dist_eq_of_not_mem {N : Set M} {p s : M} (h : IsBoundTo N p s) {x : M} (hx : x ∉ N) :
    dist p x = dist p s + dist s x :=
  h.2.2 x hx

/-- If `p` is bound to `s` in `N`, then `s` is at least as close to any `x ∉ N` as `p` is. -/
theorem dist_le {N : Set M} {p s : M} (h : IsBoundTo N p s) {x : M} (hx : x ∉ N) :
    dist s x ≤ dist p x := by
  rw [h.dist_eq_of_not_mem hx]
  exact le_add_of_nonneg_left dist_nonneg

/-- Being bound passes upward to any superset `N₂ ⊇ N₁`. -/
theorem mono {N₁ N₂ : Set M} {p s : M} (hsub : N₁ ⊆ N₂) (h : IsBoundTo N₁ p s) :
    IsBoundTo N₂ p s :=
  ⟨hsub h.1, hsub h.2.1, fun _ hx ↦ h.dist_eq_of_not_mem fun hx1 ↦ hx (hsub hx1)⟩

/-- Binding is transitive inside `N`. -/
theorem trans {N : Set M} {p s t : M} (hp : IsBoundTo N p s) (hs : IsBoundTo N s t) :
    IsBoundTo N p t := by
  refine ⟨hp.1, hs.2.1, fun x hx ↦ ?_⟩
  have h1 : dist p x = dist p s + dist s t + dist t x := by
    rw [hp.dist_eq_of_not_mem hx, hs.dist_eq_of_not_mem hx, add_assoc]
  refine le_antisymm (dist_triangle _ _ _) ?_
  rw [h1]
  gcongr
  exact dist_triangle _ _ _

/-- Transitivity of binding across nested subsets `N₁ ⊆ N₂`. -/
theorem trans_subset {N₁ N₂ : Set M} {p s t : M} (hsub : N₁ ⊆ N₂)
    (hp : IsBoundTo N₁ p s) (hs : IsBoundTo N₂ s t) :
    IsBoundTo N₂ p t :=
  (hp.mono hsub).trans hs

end IsBoundTo

end BoundPoints

namespace Attachment

/-- In an attachment `Attachment M N S` where piece `i` attaches along a two-point set
`S i = {a, b}`, any point `p : N i` satisfying `dist p a + dist a b ≤ dist p b` is bound to
`inclPiece Φ i a` in `Set.range (inclPiece Φ i)`. -/
theorem isBoundTo_inclPiece_of_pair {M : Type u} {ι : Type v} {N : ι → Type w}
    {S : ∀ i, Set (N i)} [MetricSpace M] [∀ i, MetricSpace (N i)]
    (Φ : ∀ i, S i → M) (hS_ne : ∀ i, (S i).Nonempty)
    (hS_compact : ∀ i, IsCompact (S i)) (hΦ_isom : ∀ i, Isometry (Φ i))
    {i : ι} {a b : N i} (hS_eq : S i = {a, b}) {p : N i}
    (hp : dist p a + dist a b ≤ dist p b) :
    @IsBoundTo (Attachment M N S) (metricSpace Φ hS_ne hS_compact hΦ_isom)
      (Set.range (inclPiece Φ i)) (inclPiece Φ i p) (inclPiece Φ i a) := by
  let _ := metricSpace Φ hS_ne hS_compact hΦ_isom
  have ha : a ∈ S i := by simp [hS_eq]
  have hb : b ∈ S i := by simp [hS_eq]
  have step_le : ∀ (u : S i) (q : M),
      dist p a + dist (Φ i ⟨a, ha⟩) q ≤ dist p u.1 + dist (Φ i u) q := by
    intro u q
    have hu : u.1 = a ∨ u.1 = b := by simpa [hS_eq] using u.2
    rcases hu with hua | hub
    · have : u = ⟨a, ha⟩ := Subtype.ext hua
      subst this
      exact le_rfl
    · have : u = ⟨b, hb⟩ := Subtype.ext hub
      subst this
      have hab : dist (Φ i ⟨a, ha⟩) (Φ i ⟨b, hb⟩) = dist a b :=
        (hΦ_isom i).dist_eq ⟨a, ha⟩ ⟨b, hb⟩
      calc
        dist p a + dist (Φ i ⟨a, ha⟩) q
            ≤ dist p a + (dist (Φ i ⟨a, ha⟩) (Φ i ⟨b, hb⟩) + dist (Φ i ⟨b, hb⟩) q) := by
          gcongr; exact dist_triangle _ _ _
        _ = (dist p a + dist a b) + dist (Φ i ⟨b, hb⟩) q := by rw [hab]; ring
        _ ≤ dist p b + dist (Φ i ⟨b, hb⟩) q := by gcongr
  refine ⟨⟨p, rfl⟩, ⟨a, rfl⟩, fun x hx ↦ ?_⟩
  refine le_antisymm (dist_triangle _ _ _) ?_
  rw [dist_inclPiece_inclPiece_eq Φ hS_ne hS_compact hΦ_isom p a]
  cases x with
  | base q =>
    rw [dist_inclPiece_base Φ hS_ne hS_compact hΦ_isom p q,
      dist_inclPiece_base Φ hS_ne hS_compact hΦ_isom a q]
    obtain ⟨u, hu⟩ := exists_distToBase_eq Φ (hS_ne i) (hS_compact i) (hΦ_isom i) p q
    rw [hu]
    calc
      dist p a + distToBase Φ i a q ≤ dist p a + (dist a a + dist (Φ i ⟨a, ha⟩) q) := by
        gcongr; exact distToBase_le Φ a q ⟨a, ha⟩
      _ = dist p a + dist (Φ i ⟨a, ha⟩) q := by simp
      _ ≤ dist p u.1 + dist (Φ i u) q := step_le u q
  | piece j q hq =>
    have hij : i ≠ j := by
      rintro rfl
      exact hx (piece_mem_range_inclPiece Φ hq)
    rw [← inclPiece_not_mem Φ hq,
      dist_inclPiece_inclPiece_ne Φ hS_ne hS_compact hΦ_isom hij p q,
      dist_inclPiece_inclPiece_ne Φ hS_ne hS_compact hΦ_isom hij a q]
    obtain ⟨u, v, huv⟩ := exists_distPiecePiece_eq Φ (hS_ne i) (hS_ne j)
      (hS_compact i) (hS_compact j) (hΦ_isom i) (hΦ_isom j) p q
    rw [huv]
    calc
      dist p a + distPiecePiece Φ i j a q
          ≤ dist p a + (dist a a + dist (Φ i ⟨a, ha⟩) (Φ j v) + dist v.1 q) := by
        gcongr; exact distPiecePiece_le Φ a q ⟨a, ha⟩ v
      _ = (dist p a + dist (Φ i ⟨a, ha⟩) (Φ j v)) + dist v.1 q := by simp; ring
      _ ≤ (dist p u.1 + dist (Φ i u) (Φ j v)) + dist v.1 q := by
        linarith [step_le u (Φ j v)]
      _ = dist p u.1 + dist (Φ i u) (Φ j v) + dist v.1 q := by ring

end Attachment

/-! ### Directed Limit of Increasing Metric Spaces -/

namespace MetricChainLimit

section SetoidAndType

variable {α : Type u} [LinearOrder α]

/-- The equivalence relation on `Σ i : α, X i` generated by identifying `⟨i, x⟩` with
`⟨j, f hij x⟩` for `i ≤ j`. -/
def setoid (X : α → Type v) (f : ∀ {i j : α}, i ≤ j → X i → X j) : Setoid (Σ i : α, X i) :=
  Relation.EqvGen.setoid fun a b ↦ ∃ h : a.1 ≤ b.1, f h a.2 = b.2

end SetoidAndType

end MetricChainLimit

/-- The directed limit (colimit) of an increasing chain of metric spaces `X i` with transition maps
`f : ∀ {i j}, i ≤ j → X i → X j`. -/
def MetricChainLimit {α : Type u} [LinearOrder α] (X : α → Type v)
    (f : ∀ {i j : α}, i ≤ j → X i → X j) : Type (max u v) :=
  Quotient (MetricChainLimit.setoid X f)

namespace MetricChainLimit

section Inclusions

variable {α : Type u} [LinearOrder α] {X : α → Type v} {f : ∀ {i j : α}, i ≤ j → X i → X j}

/-- Canonical inclusion of `X i` into the directed limit `MetricChainLimit X f`. -/
def incl (i : α) (x : X i) : MetricChainLimit X f :=
  Quotient.mk (setoid X f) ⟨i, x⟩

/-- The inclusions commute with the transition maps `f hij`. -/
theorem incl_comp {i j : α} (hij : i ≤ j) (x : X i) :
    (incl j (f hij x) : MetricChainLimit X f) = incl i x :=
  (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hij, rfl⟩)).symm

/-- Cardinality of `MetricChainLimit X f` is bounded by the cardinal sum of the `X i`. -/
theorem card_le : #(MetricChainLimit X f) ≤ Cardinal.sum (fun i ↦ #(X i)) :=
  (Cardinal.mk_quotient_le).trans_eq (Cardinal.mk_sigma X)

end Inclusions

section MetricStructure

variable {α : Type u} [LinearOrder α]
variable (X : α → Type v) [∀ i, MetricSpace (X i)]
variable (f : ∀ {i j : α}, i ≤ j → X i → X j)

omit [∀ i, MetricSpace (X i)] in
private theorem setoid_iff_exists
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (a b : Σ i : α, X i) :
    (setoid X f).r a b ↔ ∃ k : α, ∃ (hak : a.1 ≤ k) (hbk : b.1 ≤ k), f hak a.2 = f hbk b.2 := by
  constructor
  · intro hab
    let R : (Σ i : α, X i) → (Σ i : α, X i) → Prop :=
      fun p q ↦ ∃ k : α, ∃ (hpk : p.1 ≤ k) (hqk : q.1 ≤ k), f hpk p.2 = f hqk q.2
    have hR_eqv : Equivalence R := by
      refine ⟨fun p ↦ ⟨p.1, le_rfl, le_rfl, rfl⟩, ?_, ?_⟩
      · rintro p q ⟨k, hpk, hqk, hpq⟩
        exact ⟨k, hqk, hpk, hpq.symm⟩
      · rintro p q r ⟨k₁, hp1, hq1, hpq⟩ ⟨k₂, hq2, hr2, hqr⟩
        refine ⟨max k₁ k₂, hp1.trans (le_max_left k₁ k₂), hr2.trans (le_max_right k₁ k₂), ?_⟩
        calc
          f (hp1.trans (le_max_left k₁ k₂)) p.2
              = f (le_max_left k₁ k₂) (f hp1 p.2) := (hf_comp _ _ _).symm
          _ = f (le_max_left k₁ k₂) (f hq1 q.2) := by rw [hpq]
          _ = f (hq1.trans (le_max_left k₁ k₂)) q.2 := hf_comp _ _ _
          _ = f (hq2.trans (le_max_right k₁ k₂)) q.2 := rfl
          _ = f (le_max_right k₁ k₂) (f hq2 q.2) := (hf_comp _ _ _).symm
          _ = f (le_max_right k₁ k₂) (f hr2 r.2) := by rw [hqr]
          _ = f (hr2.trans (le_max_right k₁ k₂)) r.2 := hf_comp _ _ _
    have hsub : ∀ p q, (∃ h : p.1 ≤ q.1, f h p.2 = q.2) → R p q := by
      rintro p q ⟨hpq, hfpq⟩
      exact ⟨q.1, hpq, le_rfl, hfpq.trans (hf_id q.1 q.2).symm⟩
    exact hR_eqv.eqvGen_iff.mp (Relation.EqvGen.mono hsub _ _ hab)
  · rintro ⟨k, hak, hbk, hab⟩
    have h1 : (setoid X f).r a ⟨k, f hak a.2⟩ := Relation.EqvGen.rel _ _ ⟨hak, rfl⟩
    have h2 : (setoid X f).r b ⟨k, f hbk b.2⟩ := Relation.EqvGen.rel _ _ ⟨hbk, rfl⟩
    rw [← hab] at h2
    exact (setoid X f).trans h1 ((setoid X f).symm h2)

/-- Distance between representatives `⟨i, x⟩` and `⟨j, y⟩` computed inside `X (max i j)`. -/
noncomputable def pairDist (a b : Σ i : α, X i) : ℝ :=
  dist (f (le_max_left a.1 b.1) a.2) (f (le_max_right a.1 b.1) b.2)

private theorem pairDist_eq_at
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij))
    (a b : Σ i : α, X i) {m : α} (ham : a.1 ≤ m) (hbm : b.1 ≤ m) :
    pairDist X f a b = dist (f ham a.2) (f hbm b.2) := by
  have hm : max a.1 b.1 ≤ m := max_le ham hbm
  rw [pairDist, ← (hf_isom hm).dist_eq, hf_comp, hf_comp]

/-- `pairDist` respects the chain equivalence relation `setoid X f`. -/
theorem pairDist_well_defined
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij))
    (a₁ b₁ a₂ b₂ : Σ i : α, X i) (ha : (setoid X f).r a₁ a₂) (hb : (setoid X f).r b₁ b₂) :
    pairDist X f a₁ b₁ = pairDist X f a₂ b₂ := by
  obtain ⟨k₁, ha₁, ha₂, hfa⟩ := (setoid_iff_exists X f hf_id hf_comp a₁ a₂).mp ha
  obtain ⟨k₂, hb₁, hb₂, hfb⟩ := (setoid_iff_exists X f hf_id hf_comp b₁ b₂).mp hb
  let m := max k₁ k₂
  have hm1 : k₁ ≤ m := le_max_left k₁ k₂
  have hm2 : k₂ ≤ m := le_max_right k₁ k₂
  rw [pairDist_eq_at X f hf_comp hf_isom a₁ b₁ (ha₁.trans hm1) (hb₁.trans hm2),
    pairDist_eq_at X f hf_comp hf_isom a₂ b₂ (ha₂.trans hm1) (hb₂.trans hm2),
    ← hf_comp ha₁ hm1, ← hf_comp ha₂ hm1, hfa, ← hf_comp hb₁ hm2, ← hf_comp hb₂ hm2, hfb]

/-- Quotient distance on `MetricChainLimit X f`. -/
noncomputable def limitDist
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij)) :
    MetricChainLimit X f → MetricChainLimit X f → ℝ :=
  Quotient.lift₂ (pairDist X f) (pairDist_well_defined X f hf_id hf_comp hf_isom)

/-- The metric space structure on `MetricChainLimit X f`. -/
@[instance_reducible]
noncomputable def metricSpace
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij)) :
    MetricSpace (MetricChainLimit X f) where
  dist := limitDist X f hf_id hf_comp hf_isom
  dist_self x := by
    induction x using Quotient.inductionOn with
    | h a =>
      change pairDist X f a a = 0
      simp [pairDist]
  dist_comm x y := by
    induction x, y using Quotient.inductionOn₂ with
    | h a b =>
      change pairDist X f a b = pairDist X f b a
      rw [pairDist_eq_at X f hf_comp hf_isom a b (le_max_left a.1 b.1) (le_max_right a.1 b.1),
        pairDist_eq_at X f hf_comp hf_isom b a (le_max_right a.1 b.1) (le_max_left a.1 b.1),
        dist_comm]
  dist_triangle x y z := by
    induction x, y, z using Quotient.inductionOn₃ with
    | h a b c =>
      change pairDist X f a c ≤ pairDist X f a b + pairDist X f b c
      let m := max (max a.1 b.1) c.1
      have ham : a.1 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
      have hbm : b.1 ≤ m := (le_max_right _ _).trans (le_max_left _ _)
      have hcm : c.1 ≤ m := le_max_right _ _
      rw [pairDist_eq_at X f hf_comp hf_isom a c ham hcm,
        pairDist_eq_at X f hf_comp hf_isom a b ham hbm,
        pairDist_eq_at X f hf_comp hf_isom b c hbm hcm]
      exact dist_triangle _ _ _
  eq_of_dist_eq_zero {x y} h := by
    induction x, y using Quotient.inductionOn₂ with
    | h a b =>
      change pairDist X f a b = 0 at h
      have heq : f (le_max_left a.1 b.1) a.2 = f (le_max_right a.1 b.1) b.2 :=
        eq_of_dist_eq_zero h
      exact Quotient.sound ((setoid_iff_exists X f hf_id hf_comp a b).mpr
        ⟨max a.1 b.1, le_max_left a.1 b.1, le_max_right a.1 b.1, heq⟩)

variable {X f}

/-- Distance between two points in the same stage `X i` inside `MetricChainLimit X f`. -/
@[simp]
theorem dist_incl_incl
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij))
    {i : α} (x y : X i) :
    @dist _ (metricSpace X f hf_id hf_comp hf_isom).toDist (incl i x) (incl i y) = dist x y := by
  change pairDist X f ⟨i, x⟩ ⟨i, y⟩ = dist x y
  rw [pairDist_eq_at X f hf_comp hf_isom ⟨i, x⟩ ⟨i, y⟩ le_rfl le_rfl]
  exact (hf_isom le_rfl).dist_eq x y

/-- Distance between `incl i x` and `incl j y` when `i ≤ j` equals `dist (f hij x) y`. -/
theorem dist_incl_of_le
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij))
    {i j : α} (hij : i ≤ j) (x : X i) (y : X j) :
    @dist _ (metricSpace X f hf_id hf_comp hf_isom).toDist (incl i x) (incl j y) =
      dist (f hij x) y := by
  rw [← incl_comp hij x, dist_incl_incl]

/-- Each canonical inclusion `incl i : X i → MetricChainLimit X f` is an isometry. -/
theorem isometry_incl
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij)) (i : α) :
    @Isometry (X i) (MetricChainLimit X f) _
      (metricSpace X f hf_id hf_comp hf_isom).toPseudoEMetricSpace (incl i) :=
  let _ := metricSpace X f hf_id hf_comp hf_isom
  Isometry.of_dist_eq fun x y ↦ dist_incl_incl hf_id hf_comp hf_isom x y

end MetricStructure

section UncountableCofinality

/-- If `κ` is an ordinal of uncountable cofinality (`ℵ₀ < κ.cof`), every countable subset of
`MetricChainLimit X f` (indexed by `Set.Iio κ`) lies in the range of a single stage `incl i`. -/
theorem exists_bound_of_countable {κ : Ordinal.{u}} (hκ : ℵ₀ < κ.cof)
    {X : Set.Iio κ → Type v} {f : ∀ {i j : Set.Iio κ}, i ≤ j → X i → X j}
    {D : Set (MetricChainLimit X f)} (hD : D.Countable) :
    ∃ i : Set.Iio κ, D ⊆ Set.range (incl i) := by
  have : Countable D := hD.to_subtype
  have hrep : ∀ y : D, ∃ i : Set.Iio κ, ∃ x : X i, incl i x = y.1 := by
    intro y
    obtain ⟨⟨i, x⟩, hx⟩ := Quotient.exists_rep y.1
    exact ⟨i, x, hx⟩
  choose idx witness hw using hrep
  have hlt : Cardinal.lift.{u} #D < (Ordinal.lift.{max (u + 1) v} κ).cof := by
    calc
      Cardinal.lift.{u} #D ≤ Cardinal.lift.{u} ℵ₀ :=
        Cardinal.lift_le.mpr Cardinal.mk_le_aleph0
      _ = ℵ₀ := Cardinal.lift_aleph0
      _ = Cardinal.lift.{max (u + 1) v} ℵ₀ := Cardinal.lift_aleph0.symm
      _ < Cardinal.lift.{max (u + 1) v} κ.cof := Cardinal.lift_lt.mpr hκ
      _ = (Ordinal.lift.{max (u + 1) v} κ).cof := Ordinal.lift_cof κ
  have hsup_lt : (⨆ y : D, (idx y).1) < κ :=
    Ordinal.lift_iSup_lt_of_lt_cof hlt fun y ↦ (idx y).2
  have hbdd : BddAbove (Set.range fun y : D ↦ (idx y).1) :=
    ⟨κ, by rintro _ ⟨y, rfl⟩; exact (idx y).2.le⟩
  refine ⟨⟨⨆ y : D, (idx y).1, hsup_lt⟩, fun y hy ↦ ?_⟩
  have hle : idx ⟨y, hy⟩ ≤ ⟨⨆ z : D, (idx z).1, hsup_lt⟩ := le_ciSup hbdd ⟨y, hy⟩
  refine ⟨f hle (witness ⟨y, hy⟩), ?_⟩
  rw [incl_comp hle, hw ⟨y, hy⟩]

/-- If `κ` has uncountable cofinality and every stage `X i` (`i < κ`) is complete, then
`MetricChainLimit X f` is a complete metric space. -/
theorem completeSpace_of_aleph0_lt_cof {κ : Ordinal.{u}} (hκ : ℵ₀ < κ.cof)
    (X : Set.Iio κ → Type v) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (f : ∀ {i j : Set.Iio κ}, i ≤ j → X i → X j)
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij)) :
    @CompleteSpace (MetricChainLimit X f)
      (metricSpace X f hf_id hf_comp hf_isom).toUniformSpace := by
  let _ := metricSpace X f hf_id hf_comp hf_isom
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨i, hi⟩ := exists_bound_of_countable hκ (Set.countable_range u)
  have hmem : ∀ n : ℕ, ∃ x : X i, incl i x = u n := fun n ↦ hi ⟨n, rfl⟩
  choose v hv using hmem
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc
      dist (v m) (v n) = dist (incl i (v m) : MetricChainLimit X f) (incl i (v n)) :=
        ((isometry_incl hf_id hf_comp hf_isom i).dist_eq _ _).symm
      _ = dist (u m) (u n) := by rw [hv m, hv n]
      _ < ε := hN m hm n hn
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  refine ⟨incl i a, ?_⟩
  have hcont := (isometry_incl hf_id hf_comp hf_isom i).continuous.tendsto a
  exact (hcont.comp ha).congr fun n ↦ hv n

/-- If `κ` has uncountable cofinality and every stage `X i` (`i < κ`) is complete, then every
separable subset `S` of `MetricChainLimit X f` is contained in the range of a single `incl i`. -/
theorem exists_bound_of_isSeparable {κ : Ordinal.{u}} (hκ : ℵ₀ < κ.cof)
    {X : Set.Iio κ → Type v} [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    {f : ∀ {i j : Set.Iio κ}, i ≤ j → X i → X j}
    (hf_id : ∀ i (x : X i), f le_rfl x = x)
    (hf_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) x, f hjk (f hij x) = f (hij.trans hjk) x)
    (hf_isom : ∀ {i j} (hij : i ≤ j), Isometry (f hij))
    {S : Set (MetricChainLimit X f)}
    (hS : @TopologicalSpace.IsSeparable _
      (metricSpace X f hf_id hf_comp hf_isom).toUniformSpace.toTopologicalSpace S) :
    ∃ i : Set.Iio κ, S ⊆ Set.range (incl i) := by
  let _ := metricSpace X f hf_id hf_comp hf_isom
  obtain ⟨D, hDc, hSD⟩ := hS
  obtain ⟨i, hi⟩ := exists_bound_of_countable hκ hDc
  have hclosed : IsClosed (Set.range (incl i : X i → MetricChainLimit X f)) :=
    (isometry_incl hf_id hf_comp hf_isom i).isClosedEmbedding.isClosed_range
  exact ⟨i, hSD.trans (closure_minimal hi hclosed)⟩

end UncountableCofinality

end MetricChainLimit

end Papers.arxiv_2206_10279
