module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Non-Geometric
   Cospectral Mates of Line Graphs with a Linear Representation", arXiv:2204.09355,
   https://arxiv.org/abs/2204.09355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.Tactical
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Partial Geometries, Line Graphs, Cospectral SRGs, and Linear Representations

Foundational incidence-geometric and spectral-graph definitions and lemmas for the formalization of
Ferdinand Ihringer's *Non-Geometric Cospectral Mates of Line Graphs with a Linear Representation*
(`arXiv:2204.09355`), proved under standard Lean axioms:

1. **Incomplete and partial geometries**: point collinearity (`Configuration.Collinear`), incomplete
   `(s, t, α)`-geometries (`IsIncompleteGeometry`), partial geometries (`IsPartialGeometry`),
   the anti-flag point/line bijection under partial linearity (`antiFlagCollinearEquivLines`), and
   point–line duality (`Dual.instIsIncompleteGeometry`, `Dual.instIsPartialGeometry`).
2. **Line graphs, point graphs, and strongly regular parameters**: `lineGraph`, `pointGraph`,
   dual graph isomorphisms, point-pencil cliques, double-counting vertex/line cardinalities, and
   strongly regular parameter theorems (`isSRGWith_pointGraph`, `isSRGWith_lineGraph`).
3. **Spectral invariance of connected strongly regular graphs**: `isSRGWith_of_areCospectral`,
   proving via the spectral radius and Rayleigh–Ritz equality that any graph cospectral with a
   connected strongly regular graph `(n, k, ℓ, μ)` (`0 < μ`, `k + 1 < n`) is itself strongly regular
   with the same parameters.
4. **Linear representations `T_n^*(K)`**: `TStarLine K` modeled on `AffineSubspace F V` with
   one-dimensional direction lying in `K : Set (ℙ F V)`, partial linearity, tacticality, line
   count `|K| * q ^ (dim V - 1)`, line-graph valency `q * (|K| - 1)`, and parameter recovery from
   `IsIncompleteGeometry`.
5. **Concrete witness**: `ovalZMod2` in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`, realizing `T_2^*(K)` as a
   non-degenerate partial geometry of order `(1, 3, 1)` whose line graph is `srg(16, 6, 2, 2)`.

## Main declarations

- `Papers.«arxiv-2204.09355».IsIncompleteGeometry`,
  `Papers.«arxiv-2204.09355».IsPartialGeometry`,
  `Papers.«arxiv-2204.09355».antiFlagCollinearEquivLines`,
  `Papers.«arxiv-2204.09355».Dual.instIsPartialGeometry`.
- `Papers.«arxiv-2204.09355».lineGraph`, `Papers.«arxiv-2204.09355».pointGraph`,
  `Papers.«arxiv-2204.09355».IsPartialGeometry.isSRGWith_pointGraph`,
  `Papers.«arxiv-2204.09355».IsPartialGeometry.isSRGWith_lineGraph`,
  `Papers.«arxiv-2204.09355».isSRGWith_of_areCospectral`.
- `Papers.«arxiv-2204.09355».TStarLine`, `Papers.«arxiv-2204.09355».TStarLine.instPartialLinear`,
  `Papers.«arxiv-2204.09355».TStarLine.instIsTactical`,
  `Papers.«arxiv-2204.09355».TStarLine.natCard_eq`,
  `Papers.«arxiv-2204.09355».TStarLine.isRegularOfDegree_lineGraph`.
- `Papers.«arxiv-2204.09355».ovalZMod2`,
  `Papers.«arxiv-2204.09355».isPartialGeometry_ovalZMod2`.

## Source correspondence

Corresponds to the introductory definitions and parameter identities in `main.tex` (Section 1,
partial geometries, linear representations, incomplete geometries, and strongly regular graph
parameters).

## Formalization notes

None for the definitions and parameter formulas in this module.
-/

@[expose] public section

namespace Papers.arxiv_2204_09355

open scoped LinearAlgebra.Projectivization Matrix

private lemma natCard_subtype_ne {α : Type*} (P : α → Prop) [Finite {x : α // P x}]
    {a : α} (ha : P a) :
    Nat.card {x : α // P x ∧ x ≠ a} = Nat.card {x : α // P x} - 1 := by
  classical
  cases nonempty_fintype {x : α // P x}
  let e : {x : α // P x ∧ x ≠ a} ≃ {y : {x : α // P x} // y.1 ≠ a} :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl fun y : {x : α // P x} ↦ y.1 = a]
  have h1 : Fintype.card {y : {x : α // P x} // y.1 = a} = 1 := by
    convert Fintype.card_subtype_eq (⟨a, ha⟩ : {x : α // P x}) using 2
    simp [Subtype.ext_iff]
  rw [h1, Nat.card_eq_fintype_card]

private lemma card_subtype_ne {α : Type*} (P : α → Prop) [Finite {x : α // P x}] {a : α}
    [Fintype {x : α // P x ∧ x ≠ a}] (ha : P a) :
    Fintype.card {x : α // P x ∧ x ≠ a} = Nat.card {x : α // P x} - 1 := by
  rw [← Nat.card_eq_fintype_card, natCard_subtype_ne P ha]

/-! ### 1. Collinearity, Incomplete Geometries, and Partial Geometries -/

section PartialGeometry

/-- In a point-regular configuration of positive point degree `0 < r`, every point is collinear
with itself. -/
lemma collinear_self_of_isPointRegular {P L : Type*} [Membership P L] {r : ℕ}
    [Configuration.IsPointRegular P L r] (hr : 0 < r) (p : P) :
    Configuration.Collinear L p p := by
  have hcard : 0 < Nat.card {l : L // p ∈ l} := by
    rw [← Configuration.lineCount,
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := r) p]
    exact hr
  obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.mp hcard).1
  exact ⟨l, hl, hl⟩

/-- For any anti-flag `(p, l)` (`p ∉ l`) in a partial linear configuration `(P, L)`, the points on
`l` collinear with `p` are in canonical bijection with the lines through `p` meeting `l`. -/
noncomputable def antiFlagCollinearEquivLines {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] {p : P} {l : L} (hp : p ∉ l) :
    {q : P // q ∈ l ∧ Configuration.Collinear L p q} ≃
      {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ l ∧ q ∈ l'} where
  toFun q :=
    ⟨Classical.choose q.2.2, (Classical.choose_spec q.2.2).1,
      q.1, q.2.1, (Classical.choose_spec q.2.2).2⟩
  invFun l' :=
    ⟨Classical.choose l'.2.2, (Classical.choose_spec l'.2.2).1,
      l'.1, l'.2.1, (Classical.choose_spec l'.2.2).2⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    have hl' := Classical.choose_spec q.2.2
    have hq' := Classical.choose_spec
      (⟨q.1, q.2.1, hl'.2⟩ : ∃ r : P, r ∈ l ∧ r ∈ Classical.choose q.2.2)
    exact Configuration.PartialLinear.eq_of_ne_line
      (fun heq : Classical.choose q.2.2 = l ↦ hp (heq ▸ hl'.1)) hq'.2 hl'.2 hq'.1 q.2.1
  right_inv l' := by
    apply Subtype.ext; dsimp only
    have hq := Classical.choose_spec l'.2.2
    have hl'' := Classical.choose_spec
      (⟨l'.1, l'.2.1, hq.2⟩ : Configuration.Collinear L p (Classical.choose l'.2.2))
    exact Configuration.PartialLinear.eq_of_ne_point
      (fun heq : p = Classical.choose l'.2.2 ↦ hp (heq ▸ hq.1)) hl''.1 hl''.2 l'.2.1 hq.2

/-- In a partial linear configuration, for any anti-flag `(p, l)`, the number of points on `l`
collinear with `p` equals the number of lines through `p` meeting `l`. -/
theorem natCard_collinear_on_line_eq_natCard_linesThrough_meeting {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] {p : P} {l : L} (hp : p ∉ l) :
    Nat.card {q : P // q ∈ l ∧ Configuration.Collinear L p q} =
      Nat.card {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ l ∧ q ∈ l'} :=
  Nat.card_congr (antiFlagCollinearEquivLines hp)

/-- Under line regularity, the set of points on `l` collinear with `p` is finite. -/
lemma finite_collinear_on_line_of_isLineRegular {P L : Type*} [Membership P L] {k : ℕ}
    [Configuration.IsLineRegular P L k] (p : P) (l : L) :
    Finite {q : P // q ∈ l ∧ Configuration.Collinear L p q} :=
  have : Finite {q : P // q ∈ l} :=
    Configuration.IsLineRegular.finite_pointsOn (P := P) (k := k) l
  Finite.of_injective (fun q : {q : P // q ∈ l ∧ Configuration.Collinear L p q} ↦
    (⟨q.1, q.2.1⟩ : {q : P // q ∈ l})) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [Subtype.mk.injEq] at h; subst h; rfl

/-- Under point regularity, the set of lines through `p` meeting `l` is finite. -/
lemma finite_linesThrough_meeting_of_isPointRegular {P L : Type*} [Membership P L] {r : ℕ}
    [Configuration.IsPointRegular P L r] (p : P) (l : L) :
    Finite {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ l ∧ q ∈ l'} :=
  have : Finite {l' : L // p ∈ l'} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := r) p
  Finite.of_injective (fun l' : {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ l ∧ q ∈ l'} ↦
    (⟨l'.1, l'.2.1⟩ : {l' : L // p ∈ l'})) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [Subtype.mk.injEq] at h; subst h; rfl

/-- An *incomplete `(s, t, α)`-geometry* is a partial linear space of order `(s, t)` (`t + 1`
lines per point, `s + 1` points per line) such that for every anti-flag `(p, l)`, `p` is
collinear with at most `α` points on `l`. -/
class IsIncompleteGeometry (P L : Type*) [Membership P L] (s t α : ℕ) : Prop extends
    Configuration.PartialLinear P L, Configuration.IsTactical P L (t + 1) (s + 1) where
  /-- Every point `p ∉ l` is collinear with at most `α` points of `l`. -/
  card_collinear_on_line_le :
    ∀ (p : P) (l : L), p ∉ l → Nat.card {q : P // q ∈ l ∧ Configuration.Collinear L p q} ≤ α

/-- Explicit characterization of `IsIncompleteGeometry`. -/
@[simp, grind =]
lemma isIncompleteGeometry_iff {P L : Type*} [Membership P L] {s t α : ℕ} :
    IsIncompleteGeometry P L s t α ↔
      Configuration.PartialLinear P L ∧ Configuration.IsTactical P L (t + 1) (s + 1) ∧
        ∀ (p : P) (l : L), p ∉ l →
          Nat.card {q : P // q ∈ l ∧ Configuration.Collinear L p q} ≤ α :=
  ⟨fun h ↦ ⟨h.toPartialLinear, h.toIsTactical, h.card_collinear_on_line_le⟩,
    fun ⟨_, _, hle⟩ ↦ ⟨hle⟩⟩

/-- In an incomplete `(s, t, α)`-geometry, for every anti-flag `(p, l)`, at most `α` lines
through `p` meet `l`. -/
lemma IsIncompleteGeometry.card_linesThrough_meeting_le {P L : Type*} [Membership P L]
    {s t α : ℕ} [IsIncompleteGeometry P L s t α] {p : P} {l : L} (hp : p ∉ l) :
    Nat.card {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ l ∧ q ∈ l'} ≤ α := by
  rw [← natCard_collinear_on_line_eq_natCard_linesThrough_meeting hp]
  exact IsIncompleteGeometry.card_collinear_on_line_le (s := s) (t := t) (α := α) p l hp

/-- A *partial geometry* with parameters `(s, t, α)` is a partial linear space of order `(s, t)`
such that for every anti-flag `(p, l)`, `p` is collinear with precisely `α` points on `l`
(equivalently, precisely `α` lines through `p` meet `l`). -/
class IsPartialGeometry (P L : Type*) [Membership P L] (s t α : ℕ) : Prop extends
    Configuration.PartialLinear P L, Configuration.IsTactical P L (t + 1) (s + 1) where
  /-- Every point `p ∉ l` is collinear with precisely `α` points of `l`. -/
  card_collinear_on_line_eq :
    ∀ (p : P) (l : L), p ∉ l → Nat.card {q : P // q ∈ l ∧ Configuration.Collinear L p q} = α

/-- Explicit characterization of `IsPartialGeometry`. -/
@[simp, grind =]
lemma isPartialGeometry_iff {P L : Type*} [Membership P L] {s t α : ℕ} :
    IsPartialGeometry P L s t α ↔
      Configuration.PartialLinear P L ∧ Configuration.IsTactical P L (t + 1) (s + 1) ∧
        ∀ (p : P) (l : L), p ∉ l →
          Nat.card {q : P // q ∈ l ∧ Configuration.Collinear L p q} = α :=
  ⟨fun h ↦ ⟨h.toPartialLinear, h.toIsTactical, h.card_collinear_on_line_eq⟩,
    fun ⟨_, _, heq⟩ ↦ ⟨heq⟩⟩

/-- Every partial geometry with parameters `(s, t, α)` is an incomplete `(s, t, α)`-geometry. -/
instance IsPartialGeometry.toIsIncompleteGeometry {P L : Type*} [Membership P L] {s t α : ℕ}
    [IsPartialGeometry P L s t α] : IsIncompleteGeometry P L s t α where
  card_collinear_on_line_le p l hp :=
    (IsPartialGeometry.card_collinear_on_line_eq (s := s) (t := t) (α := α) p l hp).le

/-- In a partial geometry with parameters `(s, t, α)`, for every anti-flag `(p, l)`, precisely
`α` lines through `p` meet `l`. -/
lemma IsPartialGeometry.card_linesThrough_meeting_eq {P L : Type*} [Membership P L]
    {s t α : ℕ} [IsPartialGeometry P L s t α] {p : P} {l : L} (hp : p ∉ l) :
    Nat.card {l' : L // p ∈ l' ∧ ∃ q : P, q ∈ l ∧ q ∈ l'} = α := by
  rw [← natCard_collinear_on_line_eq_natCard_linesThrough_meeting hp]
  exact IsPartialGeometry.card_collinear_on_line_eq (s := s) (t := t) (α := α) p l hp

private def dualAntiFlagEquiv {P L : Type*} [Membership P L]
    (l : Configuration.Dual L) (p : Configuration.Dual P) :
    {q : Configuration.Dual L // q ∈ p ∧
        Configuration.Collinear (Configuration.Dual P) l q} ≃
      {l' : L // Configuration.Dual.ofDual p ∈ l' ∧
        ∃ q : P, q ∈ Configuration.Dual.ofDual l ∧ q ∈ l'} where
  toFun x := ⟨Configuration.Dual.ofDual x.1, x.2.1,
    x.2.2.elim fun q hq ↦ ⟨Configuration.Dual.ofDual q, hq.1, hq.2⟩⟩
  invFun y := ⟨Configuration.Dual.toDual y.1, y.2.1,
    y.2.2.elim fun q hq ↦ ⟨Configuration.Dual.toDual q, hq.1, hq.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Dual

/-- The dual of an incomplete `(s, t, α)`-geometry is an incomplete `(t, s, α)`-geometry. -/
instance instIsIncompleteGeometry {P L : Type*} [Membership P L] {s t α : ℕ}
    [IsIncompleteGeometry P L s t α] :
    IsIncompleteGeometry (Configuration.Dual L) (Configuration.Dual P) t s α where
  card_collinear_on_line_le l p hlp := by
    rw [Nat.card_congr (dualAntiFlagEquiv l p)]
    exact IsIncompleteGeometry.card_linesThrough_meeting_le (s := s) (t := t) (α := α) hlp

/-- The dual of a partial geometry with parameters `(s, t, α)` is a partial geometry with
parameters `(t, s, α)`. -/
instance instIsPartialGeometry {P L : Type*} [Membership P L] {s t α : ℕ}
    [IsPartialGeometry P L s t α] :
    IsPartialGeometry (Configuration.Dual L) (Configuration.Dual P) t s α where
  card_collinear_on_line_eq l p hlp := by
    rw [Nat.card_congr (dualAntiFlagEquiv l p)]
    exact IsPartialGeometry.card_linesThrough_meeting_eq (s := s) (t := t) (α := α) hlp

end Dual

/-- If a tactical configuration `(P, L)` with order `(s, t)` has a point, it has a line. -/
lemma nonempty_lines_of_nonempty_points {P L : Type*} [Membership P L] {s t : ℕ}
    [Configuration.IsTactical P L (t + 1) (s + 1)] [Nonempty P] : Nonempty L := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have hpos : 0 < Nat.card {l : L // p ∈ l} := by
    rw [← Configuration.lineCount,
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := t + 1) p]
    exact Nat.succ_pos t
  exact ⟨(Nat.card_pos_iff.mp hpos).1.some.1⟩

/-- If a tactical configuration `(P, L)` with order `(s, t)` has a line, it has a point. -/
lemma nonempty_points_of_nonempty_lines {P L : Type*} [Membership P L] {s t : ℕ}
    [Configuration.IsTactical P L (t + 1) (s + 1)] [Nonempty L] : Nonempty P := by
  obtain ⟨l⟩ := ‹Nonempty L›
  have hpos : 0 < Nat.card {p : P // p ∈ l} := by
    rw [← Configuration.pointCount,
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := s + 1) l]
    exact Nat.succ_pos s
  exact ⟨(Nat.card_pos_iff.mp hpos).1.some.1⟩

/-- In a nonempty partial geometry with `1 ≤ s` and `1 ≤ t`, the incidence constant `α` is
positive (`1 ≤ α`). -/
lemma IsPartialGeometry.one_le_alpha {P L : Type*} [Membership P L] {s t α : ℕ}
    [IsPartialGeometry P L s t α] [Nonempty P] (hs : 1 ≤ s) (ht : 1 ≤ t) : 1 ≤ α := by
  classical
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have : Finite {l : L // p₀ ∈ l} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p₀
  have hl_card : 1 < Nat.card {l : L // p₀ ∈ l} := by
    rw [← Configuration.lineCount,
      Configuration.IsPointRegular.lineCount_eq (L := L) (r := t + 1) p₀]; omega
  cases nonempty_fintype {l : L // p₀ ∈ l}
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hl_card
  obtain ⟨⟨l₁, hp₀l₁⟩, ⟨l₂, hp₀l₂⟩, hlne⟩ := hl_card
  have : Finite {p : P // p ∈ l₁} :=
    Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l₁
  have hp_card : 1 < Nat.card {p : P // p ∈ l₁} := by
    rw [← Configuration.pointCount,
      Configuration.IsLineRegular.pointCount_eq (P := P) (k := s + 1) l₁]; omega
  cases nonempty_fintype {p : P // p ∈ l₁}
  rw [Nat.card_eq_fintype_card] at hp_card
  obtain ⟨⟨q, hql₁⟩, hqp₀⟩ := Fintype.exists_ne_of_one_lt_card hp_card ⟨p₀, hp₀l₁⟩
  have hq_not_l₂ : q ∉ l₂ := fun hql₂ ↦ hlne (Subtype.ext
    (Configuration.PartialLinear.eq_of_ne_point
      (fun h ↦ hqp₀ (Subtype.ext h)) hql₁ hp₀l₁ hql₂ hp₀l₂))
  have hpos : 0 < Nat.card {r : P // r ∈ l₂ ∧ Configuration.Collinear L q r} := by
    have : Finite {r : P // r ∈ l₂ ∧ Configuration.Collinear L q r} :=
      finite_collinear_on_line_of_isLineRegular (k := s + 1) q l₂
    exact Nat.card_pos_iff.mpr ⟨⟨⟨p₀, hp₀l₂, l₁, hql₁, hp₀l₁⟩⟩, inferInstance⟩
  rwa [IsPartialGeometry.card_collinear_on_line_eq (s := s) (t := t) (α := α) q l₂ hq_not_l₂]
    at hpos

end PartialGeometry

/-! ### 2. Line Graph, Point Graph, Cliques, and Strongly Regular Parameters -/

section GraphsAndSRG

/-- The *line graph* of a configuration `(P, L)` has vertex set `L`, with two distinct lines
adjacent iff they share at least one point. -/
def lineGraph (P L : Type*) [Membership P L] : SimpleGraph L where
  Adj l₁ l₂ := l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hp ↦ ⟨hp.2, hp.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `lineGraph`. -/
lemma lineGraph_def (P L : Type*) [Membership P L] :
    lineGraph P L = {
      Adj := fun l₁ l₂ ↦ l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hp ↦ ⟨hp.2, hp.1⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `lineGraph`. -/
@[simp, grind =]
lemma lineGraph_adj {P L : Type*} [Membership P L] {l₁ l₂ : L} :
    (lineGraph P L).Adj l₁ l₂ ↔ l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := Iff.rfl

/-- Classical adjacency decidability for `lineGraph P L`. -/
noncomputable instance (priority := 100) instDecidableRelLineGraphAdj {P L : Type*}
    [Membership P L] : DecidableRel (lineGraph P L).Adj :=
  Classical.decRel _

/-- The *point graph* (collinearity graph) of a configuration `(P, L)` has vertex set `P`, with
two distinct points adjacent iff they are collinear. -/
def pointGraph (P L : Type*) [Membership P L] : SimpleGraph P where
  Adj p₁ p₂ := p₁ ≠ p₂ ∧ Configuration.Collinear L p₁ p₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `pointGraph`. -/
lemma pointGraph_def (P L : Type*) [Membership P L] :
    pointGraph P L = {
      Adj := fun p₁ p₂ ↦ p₁ ≠ p₂ ∧ Configuration.Collinear L p₁ p₂
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `pointGraph`. -/
@[simp, grind =]
lemma pointGraph_adj {P L : Type*} [Membership P L] {p₁ p₂ : P} :
    (pointGraph P L).Adj p₁ p₂ ↔ p₁ ≠ p₂ ∧ Configuration.Collinear L p₁ p₂ := Iff.rfl

/-- Classical adjacency decidability for `pointGraph P L`. -/
noncomputable instance (priority := 100) instDecidableRelPointGraphAdj {P L : Type*}
    [Membership P L] : DecidableRel (pointGraph P L).Adj :=
  Classical.decRel _

/-- The line graph of the dual configuration is canonically isomorphic to the point graph of
`(P, L)`. -/
def lineGraphDualIsoPointGraph (P L : Type*) [Membership P L] :
    lineGraph (Configuration.Dual L) (Configuration.Dual P) ≃g pointGraph P L where
  toEquiv := Configuration.Dual.ofDual
  map_rel_iff' := by
    intro p₁ p₂
    simp only [lineGraph_adj, pointGraph_adj, Configuration.collinear_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨l, hl₁, hl₂⟩ ↦ ⟨Configuration.Dual.ofDual l, hl₁, hl₂⟩,
      fun ⟨l, hl₁, hl₂⟩ ↦ ⟨Configuration.Dual.toDual l, hl₁, hl₂⟩⟩

/-- The line graph of `(P, L)` is canonically isomorphic to the point graph of the dual
configuration. -/
def lineGraphIsoPointGraphDual (P L : Type*) [Membership P L] :
    lineGraph P L ≃g pointGraph (Configuration.Dual L) (Configuration.Dual P) where
  toEquiv := Configuration.Dual.toDual
  map_rel_iff' := by
    intro l₁ l₂
    simp only [lineGraph_adj, pointGraph_adj, Configuration.collinear_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp₁, hp₂⟩ ↦ ⟨Configuration.Dual.toDual p, hp₁, hp₂⟩,
      fun ⟨p, hp₁, hp₂⟩ ↦ ⟨Configuration.Dual.ofDual p, hp₁, hp₂⟩⟩

/-- The pencil of all lines through a fixed point `p : P` forms a clique in `lineGraph P L`. -/
lemma isClique_linesThrough {P L : Type*} [Membership P L] (p : P) :
    (lineGraph P L).IsClique {l : L | p ∈ l} := fun _ hl₁ _ hl₂ hne ↦
  ⟨hne, p, hl₁, hl₂⟩

/-- In a point-regular configuration of degree `r`, the pencil of lines through `p` forms an
`r`-clique in `lineGraph P L`. -/
lemma exists_isNClique_linesThrough {P L : Type*} [Membership P L] {r : ℕ}
    [Configuration.IsPointRegular P L r] (p : P) :
    ∃ S : Finset L, (∀ l : L, l ∈ S ↔ p ∈ l) ∧ (lineGraph P L).IsNClique r S := by
  classical
  have hfin : ({l : L | p ∈ l} : Set L).Finite :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := r) p
  refine ⟨hfin.toFinset, fun l ↦ Set.Finite.mem_toFinset hfin, ?_, ?_⟩
  · intro _ hl₁ _ hl₂ hne
    exact ⟨hne, p, (Set.Finite.mem_toFinset hfin).mp hl₁, (Set.Finite.mem_toFinset hfin).mp hl₂⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    exact Configuration.IsPointRegular.lineCount_eq (L := L) (r := r) p

/-- In a point-regular configuration of degree `r`, any two adjacent lines in `lineGraph P L` lie in
an `r`-clique of `lineGraph P L` (namely the pencil of their intersection point). -/
lemma exists_isNClique_of_lineGraph_adj {P L : Type*} [Membership P L] {r : ℕ}
    [Configuration.IsPointRegular P L r] {l₁ l₂ : L} (hadj : (lineGraph P L).Adj l₁ l₂) :
    ∃ S : Finset L, (lineGraph P L).IsNClique r S ∧ l₁ ∈ S ∧ l₂ ∈ S := by
  obtain ⟨_, p, hp₁, hp₂⟩ := hadj
  obtain ⟨S, hmem, hclique⟩ := exists_isNClique_linesThrough (P := P) (L := L) (r := r) p
  exact ⟨S, hclique, (hmem l₁).mpr hp₁, (hmem l₂).mpr hp₂⟩

private noncomputable def partialGeomOffLineFlagEquiv {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] (l₀ : L) :
    (Σ p : {p : P // p ∉ l₀}, {l' : L // p.1 ∈ l' ∧ ∃ q : P, q ∈ l₀ ∧ q ∈ l'}) ≃
      (Σ q : {q : P // q ∈ l₀},
        Σ l' : {l' : L // q.1 ∈ l' ∧ l' ≠ l₀}, {p : P // p ∈ l'.1 ∧ p ≠ q.1}) where
  toFun x :=
    let q := Classical.choose x.2.2.2
    have hq := Classical.choose_spec x.2.2.2
    ⟨⟨q, hq.1⟩, ⟨x.2.1, hq.2, fun heq ↦ x.1.2 (Eq.mp (congrArg (x.1.1 ∈ ·) heq) x.2.2.1)⟩,
      ⟨x.1.1, x.2.2.1, fun heq ↦ x.1.2 (by rw [heq]; exact hq.1)⟩⟩
  invFun y :=
    have hpnot : y.2.2.1 ∉ l₀ := fun hpl₀ ↦
      y.2.1.2.2 (Configuration.PartialLinear.eq_of_ne_point y.2.2.2.2
        y.2.2.2.1 y.2.1.2.1 hpl₀ y.1.2)
    ⟨⟨y.2.2.1, hpnot⟩, ⟨y.2.1.1, y.2.2.2.1, y.1.1, y.1.2, y.2.1.2.1⟩⟩
  left_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact Sigma.ext rfl (heq_of_eq rfl)
  right_inv y := by
    rcases y with ⟨⟨q, hq₀⟩, ⟨l', hql', hl'ne⟩, ⟨p, hpl', hpq⟩⟩
    dsimp only
    have hex : ∃ r : P, r ∈ l₀ ∧ r ∈ l' := ⟨q, hq₀, hql'⟩
    have hqeq : Classical.choose hex = q :=
      Configuration.PartialLinear.eq_of_ne_line hl'ne
        (Classical.choose_spec hex).2 hql' (Classical.choose_spec hex).1 hq₀
    refine Sigma.ext (Subtype.ext hqeq) ?_
    have h1 : ∀ {q₁ q₂ : {q : P // q ∈ l₀}} (hq : q₁ = q₂)
        {x₁ : Σ l' : {l' : L // q₁.1 ∈ l' ∧ l' ≠ l₀}, {p : P // p ∈ l'.1 ∧ p ≠ q₁.1}}
        {x₂ : Σ l' : {l' : L // q₂.1 ∈ l' ∧ l' ≠ l₀}, {p : P // p ∈ l'.1 ∧ p ≠ q₂.1}},
        x₁.1.1 = x₂.1.1 → x₁.2.1 = x₂.2.1 → HEq x₁ x₂ := by
      rintro ⟨q₁, _⟩ ⟨q₂, _⟩ hq ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ hl hp
      simp only [Subtype.ext_iff] at hq; subst hq; subst hl; subst hp; rfl
    exact h1 (Subtype.ext hqeq) rfl rfl

private noncomputable def pointGraphAdjCommonEquiv {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] {u v : P} {l₀ : L} (hu₀ : u ∈ l₀) (hv₀ : v ∈ l₀)
    (huv : u ≠ v) :
    ((pointGraph P L).commonNeighbors u v) ≃
      {w : P // w ∈ l₀ ∧ w ≠ u ∧ w ≠ v} ⊕
        (Σ l₁ : {l : L // u ∈ l ∧ l ≠ l₀},
          {w : P // w ∈ l₁.1 ∧ w ≠ u ∧ Configuration.Collinear L v w}) := by
  classical
  refine
    { toFun := fun w ↦ by
        have hadj := (pointGraph P L).mem_commonNeighbors.mp w.2
        simp only [pointGraph_adj] at hadj
        by_cases hwl₀ : w.1 ∈ l₀
        · exact Sum.inl ⟨w.1, hwl₀, hadj.1.1.symm, hadj.2.1.symm⟩
        · let l₁ := Classical.choose hadj.1.2; have hl₁ := Classical.choose_spec hadj.1.2
          exact Sum.inr ⟨⟨l₁, hl₁.1, fun h ↦ hwl₀ (h ▸ hl₁.2)⟩,
            ⟨w.1, hl₁.2, hadj.1.1.symm, hadj.2.2⟩⟩
      invFun := Sum.elim
        (fun w ↦ ⟨w.1, ⟨⟨w.2.2.1.symm, l₀, hu₀, w.2.1⟩, ⟨w.2.2.2.symm, l₀, hv₀, w.2.1⟩⟩⟩)
        (fun y ↦ ⟨y.2.1, ⟨⟨y.2.2.2.1.symm, y.1.1, y.1.2.1, y.2.2.1⟩,
          ⟨fun h ↦ y.1.2.2 (Configuration.PartialLinear.eq_of_ne_point huv
            y.1.2.1 (Eq.mpr (congrArg (· ∈ y.1.1) h) y.2.2.1) hu₀ hv₀), y.2.2.2.2⟩⟩⟩)
      left_inv := fun w ↦ by simp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨w, hwl₀, _, _⟩ | ⟨⟨l₁, hul₁, hl₁ne⟩, ⟨w, hwl₁, hwu, _⟩⟩)
        · simp [hwl₀]
        · have hwnot : w ∉ l₀ := fun hwl₀ ↦
            hl₁ne (Configuration.PartialLinear.eq_of_ne_point hwu hwl₁ hul₁ hwl₀ hu₀)
          dsimp only [Sum.elim_inr]; split_ifs
          refine congrArg Sum.inr (Sigma.ext (Subtype.ext ?_) ?_)
          · have hspec := Classical.choose_spec (⟨l₁, hul₁, hwl₁⟩ : Configuration.Collinear L u w)
            exact Configuration.PartialLinear.eq_of_ne_point hwu hspec.2 hspec.1 hwl₁ hul₁
          · have h1 : ∀ {l₁' l₂' : {l : L // u ∈ l ∧ l ≠ l₀}} (hl : l₁' = l₂')
                {x₁ : {w : P // w ∈ l₁'.1 ∧ w ≠ u ∧ Configuration.Collinear L v w}}
                {x₂ : {w : P // w ∈ l₂'.1 ∧ w ≠ u ∧ Configuration.Collinear L v w}},
                x₁.1 = x₂.1 → HEq x₁ x₂ := by
              rintro ⟨_, _⟩ ⟨_, _⟩ hl ⟨_, _⟩ ⟨_, _⟩ hxy
              simp only [Subtype.ext_iff] at hl; subst hl; subst hxy; rfl
            refine h1 (Subtype.ext ?_) rfl
            have hspec := Classical.choose_spec (⟨l₁, hul₁, hwl₁⟩ : Configuration.Collinear L u w)
            exact Configuration.PartialLinear.eq_of_ne_point hwu hspec.2 hspec.1 hwl₁ hul₁ }

private noncomputable def pointGraphNonAdjCommonEquiv {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] {u v : P} (huv : ¬ Configuration.Collinear L u v) :
    ((pointGraph P L).commonNeighbors u v) ≃
      (Σ l : {l : L // u ∈ l}, {w : P // w ∈ l.1 ∧ Configuration.Collinear L v w}) := by
  classical
  refine
    ⟨fun w ↦
       let h := (pointGraph P L).mem_commonNeighbors.mp w.2
       ⟨⟨Classical.choose h.1.2, (Classical.choose_spec h.1.2).1⟩,
         ⟨w.1, (Classical.choose_spec h.1.2).2, h.2.2⟩⟩,
     fun y ↦ ⟨y.2.1, ⟨⟨fun heq ↦ huv (by rw [heq]; exact y.2.2.2.symm), y.1.1, y.1.2, y.2.2.1⟩,
       ⟨fun heq ↦ huv ⟨y.1.1, y.1.2, Eq.mpr (congrArg (· ∈ y.1.1) heq) y.2.2.1⟩, y.2.2.2⟩⟩⟩,
     fun _ ↦ rfl,
     by rintro ⟨⟨l, hul⟩, ⟨w, hwl, hwv⟩⟩
        have hs := Classical.choose_spec (⟨l, hul, hwl⟩ : Configuration.Collinear L u w)
        ext <;> [exact Configuration.PartialLinear.eq_of_ne_point
          (fun heq ↦ huv (by rw [heq]; exact hwv.symm)) hs.1 hs.2 hul hwl; rfl]⟩

private lemma card_commonNeighbors_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) = Fintype.card (H.commonNeighbors (e u) (e v)) := by
  refine Fintype.card_congr ⟨fun x ↦ ⟨e x.1, e.map_rel_iff.mpr x.2.1, e.map_rel_iff.mpr x.2.2⟩,
    fun y ↦ ⟨e.symm y.1, ?_⟩, fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
    fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  exact ⟨e.map_rel_iff.mp (by simpa using y.2.1), e.map_rel_iff.mp (by simpa using y.2.2)⟩

section PartialGeometryCounting

variable {P L : Type*} [Membership P L] {s t α : ℕ} [IsPartialGeometry P L s t α]
include P L s t α

private lemma card_pointsOnLine_eq (l : L) :
    Nat.card {p : P // p ∈ l} = s + 1 := by
  rw [← Configuration.pointCount]
  exact Configuration.IsLineRegular.pointCount_eq (P := P) (k := s + 1) l

private lemma card_linesThroughPoint_eq (p : P) :
    Nat.card {l : L // p ∈ l} = t + 1 := by
  rw [← Configuration.lineCount]
  exact Configuration.IsPointRegular.lineCount_eq (L := L) (r := t + 1) p

/-- Point-count equation in a nonempty finite partial geometry of parameters `(s, t, α)`:
`Fintype.card P * α = (s + 1) * (s * t + α)`. -/
theorem IsPartialGeometry.fintypeCard_points_mul_eq [Fintype P] [Nonempty P] :
    Fintype.card P * α = (s + 1) * (s * t + α) := by
  classical
  have : Nonempty L := nonempty_lines_of_nonempty_points (P := P) (L := L) (s := s) (t := t)
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have : ∀ p : {p : P // p ∉ l₀},
      Fintype {l' : L // p.1 ∈ l' ∧ ∃ q : P, q ∈ l₀ ∧ q ∈ l'} := fun p ↦
    @Fintype.ofFinite _ (finite_linesThrough_meeting_of_isPointRegular (r := t + 1) p.1 l₀)
  have : ∀ q : P, Finite {l' : L // q ∈ l'} :=
    fun q ↦ Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) q
  have : ∀ q : P, Finite {l' : L // q ∈ l' ∧ l' ≠ l₀} := fun q ↦
    Finite.of_injective (fun l' : {l' : L // q ∈ l' ∧ l' ≠ l₀} ↦
      (⟨l'.1, l'.2.1⟩ : {l' : L // q ∈ l'})) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [Subtype.mk.injEq] at h; subst h; rfl
  have : ∀ l' : L, Finite {p : P // p ∈ l'} :=
    fun l' ↦ Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l'
  have : ∀ (q : P) (l' : L), Finite {p : P // p ∈ l' ∧ p ≠ q} := fun q l' ↦
    Finite.of_injective (fun p : {p : P // p ∈ l' ∧ p ≠ q} ↦ (⟨p.1, p.2.1⟩ : {p : P // p ∈ l'}))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
  cases nonempty_fintype {q : P // q ∈ l₀}
  have heq := Nat.card_congr (partialGeomOffLineFlagEquiv (P := P) (L := L) l₀)
  have hlhs : Nat.card (Σ p : {p : P // p ∉ l₀},
      {l' : L // p.1 ∈ l' ∧ ∃ q : P, q ∈ l₀ ∧ q ∈ l'}) = (Fintype.card P - (s + 1)) * α := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ p : {p : P // p ∉ l₀},
        Fintype.card {l' : L // p.1 ∈ l' ∧ ∃ q : P, q ∈ l₀ ∧ q ∈ l'} = α := fun p ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact IsPartialGeometry.card_linesThrough_meeting_eq (s := s) (t := t) (α := α) p.2
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, card_pointsOnLine_eq (P := P) (s := s) (t := t) (α := α) l₀]
  have hrhs : Nat.card (Σ q : {q : P // q ∈ l₀},
      Σ l' : {l' : L // q.1 ∈ l' ∧ l' ≠ l₀}, {p : P // p ∈ l'.1 ∧ p ≠ q.1}) =
      (s + 1) * t * s := by
    have : ∀ q : {q : P // q ∈ l₀}, Fintype {l' : L // q.1 ∈ l' ∧ l' ≠ l₀} :=
      fun _ ↦ Fintype.ofFinite _
    have : ∀ (q : {q : P // q ∈ l₀}) (l' : {l' : L // q.1 ∈ l' ∧ l' ≠ l₀}),
        Fintype {p : P // p ∈ l'.1 ∧ p ≠ q.1} := fun _ _ ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hq : ∀ q : {q : P // q ∈ l₀}, Fintype.card (Σ l' : {l' : L // q.1 ∈ l' ∧ l' ≠ l₀},
        {p : P // p ∈ l'.1 ∧ p ≠ q.1}) = t * s := fun q ↦ by
      rw [Fintype.card_sigma]
      have hl' : ∀ l' : {l' : L // q.1 ∈ l' ∧ l' ≠ l₀},
          Fintype.card {p : P // p ∈ l'.1 ∧ p ≠ q.1} = s := fun l' ↦ by
        rw [card_subtype_ne (· ∈ l'.1) l'.2.1,
          card_pointsOnLine_eq (P := P) (s := s) (t := t) (α := α) l'.1]; omega
      have hcnt : Fintype.card {l' : L // q.1 ∈ l' ∧ l' ≠ l₀} = t := by
        rw [card_subtype_ne (q.1 ∈ ·) q.2,
          card_linesThroughPoint_eq (P := P) (L := L) (s := s) (t := t) (α := α) q.1]; omega
      simp_rw [hl', Finset.sum_const, Finset.card_univ, smul_eq_mul, hcnt]
    simp_rw [hq, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      card_pointsOnLine_eq (P := P) (s := s) (t := t) (α := α) l₀, mul_assoc]
  rw [hlhs, hrhs] at heq
  have hle : s + 1 ≤ Fintype.card P := by
    rw [← card_pointsOnLine_eq (P := P) (s := s) (t := t) (α := α) l₀, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hsub : (Fintype.card P - (s + 1)) * α + (s + 1) * α = Fintype.card P * α := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  calc Fintype.card P * α = (Fintype.card P - (s + 1)) * α + (s + 1) * α := hsub.symm
    _ = (s + 1) * t * s + (s + 1) * α := by rw [heq]
    _ = (s + 1) * (s * t + α) := by ring

/-- Line-count equation in a nonempty finite partial geometry of parameters `(s, t, α)`:
`Fintype.card L * α = (t + 1) * (s * t + α)`. -/
theorem IsPartialGeometry.fintypeCard_lines_mul_eq [Fintype L] [Nonempty L] :
    Fintype.card L * α = (t + 1) * (s * t + α) := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have : Nonempty (Configuration.Dual L) := ⟨Configuration.Dual.toDual l₀⟩
  have hcard : Fintype.card (Configuration.Dual L) = Fintype.card L :=
    Fintype.card_congr Configuration.Dual.ofDual
  rw [← hcard]
  simpa only [mul_comm t s] using IsPartialGeometry.fintypeCard_points_mul_eq
    (P := Configuration.Dual L) (L := Configuration.Dual P) (s := t) (t := s) (α := α)

/-- Divisibility `α ∣ (s + 1) * (s * t + α)` in a nonempty finite partial geometry. -/
lemma IsPartialGeometry.alpha_dvd_points_mul [Finite P] [Nonempty P] :
    α ∣ (s + 1) * (s * t + α) := by
  cases nonempty_fintype P
  exact ⟨Fintype.card P, (IsPartialGeometry.fintypeCard_points_mul_eq (P := P) (L := L)
    (s := s) (t := t) (α := α)).symm.trans (mul_comm _ _)⟩

/-- Divisibility `α ∣ (t + 1) * (s * t + α)` in a nonempty finite partial geometry. -/
lemma IsPartialGeometry.alpha_dvd_lines_mul [Finite L] [Nonempty L] :
    α ∣ (t + 1) * (s * t + α) := by
  cases nonempty_fintype L
  exact ⟨Fintype.card L, (IsPartialGeometry.fintypeCard_lines_mul_eq (P := P) (L := L)
    (s := s) (t := t) (α := α)).symm.trans (mul_comm _ _)⟩

/-- Point cardinality formula `Fintype.card P = (s + 1) * (s * t + α) / α` for `0 < α`. -/
theorem IsPartialGeometry.fintypeCard_points_eq [Fintype P] [Nonempty P] (hα : 0 < α) :
    Fintype.card P = (s + 1) * (s * t + α) / α := by
  rw [← IsPartialGeometry.fintypeCard_points_mul_eq (P := P) (L := L) (s := s) (t := t) (α := α),
    Nat.mul_div_cancel _ hα]

/-- Line cardinality formula `Fintype.card L = (t + 1) * (s * t + α) / α` for `0 < α`. -/
theorem IsPartialGeometry.fintypeCard_lines_eq [Fintype L] [Nonempty L] (hα : 0 < α) :
    Fintype.card L = (t + 1) * (s * t + α) / α := by
  rw [← IsPartialGeometry.fintypeCard_lines_mul_eq (P := P) (L := L) (s := s) (t := t) (α := α),
    Nat.mul_div_cancel _ hα]

/-- The point graph of a finite partial geometry of order `(s, t, α)` is regular of degree
`s * (t + 1)`. -/
theorem IsPartialGeometry.isRegularOfDegree_pointGraph [Fintype P]
    [DecidableRel (pointGraph P L).Adj] :
    (pointGraph P L).IsRegularOfDegree (s * (t + 1)) := by
  classical
  intro p₀
  have : Finite {l : L // p₀ ∈ l} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p₀
  have : ∀ l : L, Finite {p : P // p ∈ l} :=
    fun l ↦ Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l
  cases nonempty_fintype {l : L // p₀ ∈ l}
  rw [← (pointGraph P L).card_neighborFinset_eq_degree]
  have e₁ : (pointGraph P L).neighborFinset p₀ ≃
      {p : P // p ≠ p₀ ∧ Configuration.Collinear L p₀ p} :=
    ⟨fun x ↦ let h := ((pointGraph P L).mem_neighborFinset _ _).mp x.2; ⟨x.1, h.1.symm, h.2⟩,
      fun y ↦ ⟨y.1, ((pointGraph P L).mem_neighborFinset _ _).mpr ⟨y.2.1.symm, y.2.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have e₂ : (Σ l : {l : L // p₀ ∈ l}, {p : P // p ∈ l.1 ∧ p ≠ p₀}) ≃
      {p : P // p ≠ p₀ ∧ Configuration.Collinear L p₀ p} :=
    ⟨fun x ↦ ⟨x.2.1, x.2.2.2, x.1.1, x.1.2, x.2.2.1⟩,
      fun y ↦ ⟨⟨Classical.choose y.2.2, (Classical.choose_spec y.2.2).1⟩,
        ⟨y.1, (Classical.choose_spec y.2.2).2, y.2.1⟩⟩,
      by rintro ⟨⟨l, hl₀⟩, ⟨p, hpl, hpne⟩⟩
         have hs := Classical.choose_spec (⟨l, hl₀, hpl⟩ : Configuration.Collinear L p₀ p)
         ext <;> [exact Configuration.PartialLinear.eq_of_ne_point hpne hs.2 hs.1 hpl hl₀; rfl],
      by rintro ⟨_, _, _⟩; rfl⟩
  have : ∀ l : {l : L // p₀ ∈ l}, Fintype {p : P // p ∈ l.1 ∧ p ≠ p₀} :=
    fun _ ↦ Fintype.ofFinite _
  rw [← Fintype.card_coe, Fintype.card_congr e₁, ← Fintype.card_congr e₂, Fintype.card_sigma]
  have hfib : ∀ l : {l : L // p₀ ∈ l}, Fintype.card {p : P // p ∈ l.1 ∧ p ≠ p₀} = s := fun l ↦ by
    rw [card_subtype_ne (· ∈ l.1) l.2,
      card_pointsOnLine_eq (P := P) (L := L) (s := s) (t := t) (α := α) l.1]; omega
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_linesThroughPoint_eq (P := P) (L := L) (s := s) (t := t) (α := α) p₀]; ring

/-- The line graph of a finite partial geometry of order `(s, t, α)` is regular of degree
`t * (s + 1)`. -/
theorem IsPartialGeometry.isRegularOfDegree_lineGraph [Fintype L]
    [DecidableRel (lineGraph P L).Adj] :
    (lineGraph P L).IsRegularOfDegree (t * (s + 1)) := by
  classical
  intro l
  rw [← (lineGraphIsoPointGraphDual P L).degree_eq l]
  exact IsPartialGeometry.isRegularOfDegree_pointGraph
    (P := Configuration.Dual L) (L := Configuration.Dual P) (s := t) (t := s) (α := α)
    (Configuration.Dual.toDual l)

/-- Common neighbor count for adjacent vertices in `pointGraph P L`:
`Fintype.card ((pointGraph P L).commonNeighbors u v) = s - 1 + t * (α - 1)`. -/
theorem IsPartialGeometry.card_commonNeighbors_pointGraph_of_adj [Fintype P]
    [DecidableRel (pointGraph P L).Adj] {u v : P} (hadj : (pointGraph P L).Adj u v) :
    Fintype.card ((pointGraph P L).commonNeighbors u v) = s - 1 + t * (α - 1) := by
  classical
  obtain ⟨huv, l₀, hu₀, hv₀⟩ := hadj
  have : Finite {l : L // u ∈ l} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) u
  have : Finite {l : L // u ∈ l ∧ l ≠ l₀} :=
    Finite.of_injective (fun l : {l : L // u ∈ l ∧ l ≠ l₀} ↦ (⟨l.1, l.2.1⟩ : {l : L // u ∈ l}))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
  cases nonempty_fintype {l : L // u ∈ l ∧ l ≠ l₀}
  rw [Fintype.card_congr (pointGraphAdjCommonEquiv hu₀ hv₀ huv), Fintype.card_sum,
    Fintype.card_sigma]
  have h1 : Fintype.card {w : P // w ∈ l₀ ∧ w ≠ u ∧ w ≠ v} = s - 1 := by
    have : Finite {w : P // w ∈ l₀} :=
      Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l₀
    have : Finite {w : P // w ∈ l₀ ∧ w ≠ u} :=
      Finite.of_injective (fun w : {w : P // w ∈ l₀ ∧ w ≠ u} ↦ (⟨w.1, w.2.1⟩ : {w : P // w ∈ l₀}))
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl
    let e₁ : {w : P // w ∈ l₀ ∧ w ≠ u ∧ w ≠ v} ≃ {x : P // (x ∈ l₀ ∧ x ≠ u) ∧ x ≠ v} :=
      ⟨fun w ↦ ⟨w.1, ⟨w.2.1, w.2.2.1⟩, w.2.2.2⟩,
        fun x ↦ ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e₁, card_subtype_ne (fun x ↦ x ∈ l₀ ∧ x ≠ u) ⟨hv₀, huv.symm⟩,
      natCard_subtype_ne (· ∈ l₀) hu₀,
      card_pointsOnLine_eq (P := P) (L := L) (s := s) (t := t) (α := α) l₀]; omega
  have hfib : ∀ l₁ : {l : L // u ∈ l ∧ l ≠ l₀},
      Fintype.card {w : P // w ∈ l₁.1 ∧ w ≠ u ∧ Configuration.Collinear L v w} = α - 1 :=
    fun l₁ ↦ by
      have hvnot : v ∉ l₁.1 := fun hvl₁ ↦
        l₁.2.2 (Configuration.PartialLinear.eq_of_ne_point huv l₁.2.1 hvl₁ hu₀ hv₀)
      have : Finite {x : P // x ∈ l₁.1 ∧ Configuration.Collinear L v x} :=
        finite_collinear_on_line_of_isLineRegular (k := s + 1) v l₁.1
      let e : {w : P // w ∈ l₁.1 ∧ w ≠ u ∧ Configuration.Collinear L v w} ≃
          {x : P // (x ∈ l₁.1 ∧ Configuration.Collinear L v x) ∧ x ≠ u} :=
        ⟨fun w ↦ ⟨w.1, ⟨w.2.1, w.2.2.2⟩, w.2.2.1⟩,
          fun x ↦ ⟨x.1, x.2.1.1, x.2.2, x.2.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr e,
        card_subtype_ne (fun x ↦ x ∈ l₁.1 ∧ Configuration.Collinear L v x) ⟨l₁.2.1, l₀, hv₀, hu₀⟩,
        IsPartialGeometry.card_collinear_on_line_eq (s := s) (t := t) (α := α) v l₁.1 hvnot]
  have hcnt : Fintype.card {l : L // u ∈ l ∧ l ≠ l₀} = t := by
    rw [card_subtype_ne (u ∈ ·) hu₀,
      card_linesThroughPoint_eq (P := P) (L := L) (s := s) (t := t) (α := α) u]; omega
  rw [h1]; simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcnt]

/-- Common neighbor count for distinct nonadjacent vertices in `pointGraph P L`:
`Fintype.card ((pointGraph P L).commonNeighbors u v) = α * (t + 1)`. -/
theorem IsPartialGeometry.card_commonNeighbors_pointGraph_of_not_adj [Fintype P]
    [DecidableRel (pointGraph P L).Adj] {u v : P} (hne : u ≠ v)
    (hnadj : ¬ (pointGraph P L).Adj u v) :
    Fintype.card ((pointGraph P L).commonNeighbors u v) = α * (t + 1) := by
  classical
  have : Finite {l : L // u ∈ l} :=
    Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) u
  cases nonempty_fintype {l : L // u ∈ l}
  have hnc : ¬ Configuration.Collinear L u v := fun hc ↦ hnadj ⟨hne, hc⟩
  rw [Fintype.card_congr (pointGraphNonAdjCommonEquiv hnc), Fintype.card_sigma]
  have hfib : ∀ l : {l : L // u ∈ l},
      Fintype.card {w : P // w ∈ l.1 ∧ Configuration.Collinear L v w} = α :=
    fun l ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact IsPartialGeometry.card_collinear_on_line_eq (s := s) (t := t) (α := α) v l.1
        fun hvl ↦ hnc ⟨l.1, l.2, hvl⟩
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_linesThroughPoint_eq (P := P) (L := L) (s := s) (t := t) (α := α) u]
  ring

/-- The point graph of a nonempty finite partial geometry with parameters `(s, t, α)` (`0 < α`)
is strongly regular with parameters `((s + 1) * (s * t + α) / α, s * (t + 1), s - 1 + t * (α - 1),
α * (t + 1))`. -/
theorem IsPartialGeometry.isSRGWith_pointGraph [Fintype P] [DecidableRel (pointGraph P L).Adj]
    [Nonempty P] (hα : 0 < α) :
    (pointGraph P L).IsSRGWith ((s + 1) * (s * t + α) / α) (s * (t + 1))
      (s - 1 + t * (α - 1)) (α * (t + 1)) where
  card := IsPartialGeometry.fintypeCard_points_eq (P := P) (L := L) (s := s) (t := t) hα
  regular := IsPartialGeometry.isRegularOfDegree_pointGraph (P := P) (L := L) (α := α)
  of_adj _ _ h := IsPartialGeometry.card_commonNeighbors_pointGraph_of_adj (P := P) (L := L) h
  of_not_adj _ _ hne hnadj :=
    IsPartialGeometry.card_commonNeighbors_pointGraph_of_not_adj (P := P) (L := L) (s := s)
      hne hnadj

/-- The line graph of a nonempty finite partial geometry with parameters `(s, t, α)` (`0 < α`) is
strongly regular with parameters `((t + 1) * (s * t + α) / α, t * (s + 1), t - 1 + s * (α - 1),
α * (s + 1))`. -/
theorem IsPartialGeometry.isSRGWith_lineGraph [Fintype L] [DecidableRel (lineGraph P L).Adj]
    [Nonempty L] (hα : 0 < α) :
    (lineGraph P L).IsSRGWith ((t + 1) * (s * t + α) / α) (t * (s + 1))
      (t - 1 + s * (α - 1)) (α * (s + 1)) := by
  classical
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have : Nonempty (Configuration.Dual L) := ⟨Configuration.Dual.toDual l₀⟩
  have hsrg := IsPartialGeometry.isSRGWith_pointGraph
    (P := Configuration.Dual L) (L := Configuration.Dual P) (s := t) (t := s) (α := α) hα
  rw [mul_comm t s] at hsrg
  let e := lineGraphIsoPointGraphDual P L
  refine ⟨hsrg.card, fun l ↦ by rw [← e.degree_eq l]; exact hsrg.regular (e l),
    fun l₁ l₂ h ↦ by
      rw [card_commonNeighbors_iso e l₁ l₂]; exact hsrg.of_adj _ _ (e.map_rel_iff.mpr h),
    fun l₁ l₂ hne hn ↦ by
      rw [card_commonNeighbors_iso e l₁ l₂]
      exact hsrg.of_not_adj (fun h ↦ hne (e.injective h)) (fun h ↦ hn (e.map_rel_iff.mp h))⟩

/-- Non-completeness bound `k + 1 < v` for the point graph of a partial geometry when `1 ≤ s`,
`1 ≤ t`, and `α ≤ s`. -/
lemma IsPartialGeometry.pointGraph_add_one_lt_card [Fintype P] [Nonempty P] (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hαs : α ≤ s) : s * (t + 1) + 1 < Fintype.card P := by
  have hα : 0 < α :=
    IsPartialGeometry.one_le_alpha (P := P) (L := L) (s := s) (t := t) (α := α) hs ht
  have hlt : α * (s * t) < (s + 1) * (s * t) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hs ht)
  have hmul : (s * (t + 1) + 1) * α < (s + 1) * (s * t + α) := by
    calc (s * (t + 1) + 1) * α = α * (s * t) + (s * α + α) := by ring
      _ < (s + 1) * (s * t) + (s * α + α) := Nat.add_lt_add_right hlt _
      _ = (s + 1) * (s * t + α) := by ring
  rw [← IsPartialGeometry.fintypeCard_points_mul_eq (P := P) (L := L) (s := s) (t := t) (α := α)]
    at hmul
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le α)

/-- Non-completeness bound `k + 1 < v` for the line graph of a partial geometry when `1 ≤ s`,
`1 ≤ t`, and `α ≤ t`. -/
lemma IsPartialGeometry.lineGraph_add_one_lt_card [Fintype L] [Nonempty L] (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hαt : α ≤ t) : t * (s + 1) + 1 < Fintype.card L := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have : Nonempty (Configuration.Dual L) := ⟨Configuration.Dual.toDual l₀⟩
  exact IsPartialGeometry.pointGraph_add_one_lt_card
    (P := Configuration.Dual L) (L := Configuration.Dual P) (s := t) (t := s) (α := α) ht hs hαt

/-- The point graph of a nonempty partial geometry with `1 ≤ s` is not edgeless. -/
lemma IsPartialGeometry.pointGraph_ne_bot [Nonempty P] (hs : 1 ≤ s) : pointGraph P L ≠ ⊥ := by
  classical
  have : Nonempty L := nonempty_lines_of_nonempty_points (P := P) (L := L) (s := s) (t := t)
  obtain ⟨l⟩ := ‹Nonempty L›
  have : Finite {p : P // p ∈ l} :=
    Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l
  have hcard : 1 < Nat.card {p : P // p ∈ l} := by
    rw [card_pointsOnLine_eq (P := P) (L := L) (s := s) (t := t) (α := α) l]; omega
  cases nonempty_fintype {p : P // p ∈ l}
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hcard
  obtain ⟨⟨p, hpl⟩, ⟨q, hql⟩, hpq⟩ := hcard
  intro hbot
  have hadj : (pointGraph P L).Adj p q := ⟨fun h ↦ hpq (Subtype.ext h), l, hpl, hql⟩
  rw [hbot] at hadj; exact hadj

/-- The point graph of a nonempty finite partial geometry with `1 ≤ s`, `1 ≤ t`, `α ≤ s` is not
complete. -/
lemma IsPartialGeometry.pointGraph_ne_top [Finite P] [Nonempty P] (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hαs : α ≤ s) : pointGraph P L ≠ ⊤ := by
  classical
  cases nonempty_fintype P
  have hα := IsPartialGeometry.one_le_alpha (P := P) (L := L) (s := s) (t := t) (α := α) hs ht
  have hsrg := IsPartialGeometry.isSRGWith_pointGraph (P := P) (L := L) (s := s) (t := t) hα
  have hlt := IsPartialGeometry.pointGraph_add_one_lt_card (P := P) (L := L) (s := s) (t := t)
    (α := α) hs ht hαs
  rw [IsPartialGeometry.fintypeCard_points_eq (P := P) (L := L) (s := s) (t := t) hα] at hlt
  exact hsrg.ne_top hlt

/-- The line graph of a nonempty partial geometry with `1 ≤ t` is not edgeless. -/
lemma IsPartialGeometry.lineGraph_ne_bot [Nonempty L] (ht : 1 ≤ t) : lineGraph P L ≠ ⊥ := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  have : Nonempty (Configuration.Dual L) := ⟨Configuration.Dual.toDual l₀⟩
  intro hbot
  apply IsPartialGeometry.pointGraph_ne_bot
    (P := Configuration.Dual L) (L := Configuration.Dual P) (s := t) (t := s) (α := α) ht
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  rintro ⟨hne, p, hx, hy⟩
  have hadj : (lineGraph P L).Adj (Configuration.Dual.ofDual x) (Configuration.Dual.ofDual y) :=
    ⟨fun h ↦ hne (Configuration.Dual.toDual.injective h), Configuration.Dual.ofDual p, hx, hy⟩
  rw [hbot] at hadj; exact hadj

/-- The line graph of a nonempty finite partial geometry with `1 ≤ s`, `1 ≤ t`, `α ≤ t` is not
complete. -/
lemma IsPartialGeometry.lineGraph_ne_top [Finite L] [Nonempty L] (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hαt : α ≤ t) : lineGraph P L ≠ ⊤ := by
  classical
  cases nonempty_fintype L
  have : Nonempty P := nonempty_points_of_nonempty_lines (P := P) (L := L) (s := s) (t := t)
  have hα := IsPartialGeometry.one_le_alpha (P := P) (L := L) (s := s) (t := t) (α := α) hs ht
  have hsrg := IsPartialGeometry.isSRGWith_lineGraph (P := P) (L := L) (s := s) (t := t) hα
  have hlt := IsPartialGeometry.lineGraph_add_one_lt_card (P := P) (L := L) (s := s) (t := t)
    (α := α) hs ht hαt
  rw [IsPartialGeometry.fintypeCard_lines_eq (P := P) (L := L) (s := s) (t := t) hα] at hlt
  exact hsrg.ne_top hlt

end PartialGeometryCounting

end GraphsAndSRG

/-! ### 3. Cospectrality Preserves Connected Strongly Regular Graphs -/

section CospectralSRG

/-- Any graph `H` cospectral with a connected strongly regular graph `G` of parameters
`(n, k, ℓ, μ)` (`0 < μ` and `k + 1 < n`) is itself strongly regular with the same parameters. -/
theorem isSRGWith_of_areCospectral {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) (hcos : G.AreCospectral H) :
    H.IsSRGWith n k ℓ μ := by
  have hcardW : Fintype.card W = n := hcos.card_eq.symm.trans hG.card
  have hn_pos : 0 < n := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; exact hn_pos)
  have : Nonempty W := Fintype.card_pos_iff.mp (hcardW ▸ hn_pos)
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly :=
    (SimpleGraph.areCospectral_def G H).mp hcos
  have hlist : List.ofFn G.adjEigenvalues = List.ofFn H.adjEigenvalues := by
    rw [SimpleGraph.adjEigenvalues_def, SimpleGraph.adjEigenvalues_def,
      ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← H.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hidx0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ =
      H.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    have hget := congrArg (fun l : List ℝ ↦ l[0]?) hlist
    have hVp : (0 : ℕ) < Fintype.card V := Fintype.card_pos
    have hWp : (0 : ℕ) < Fintype.card W := Fintype.card_pos
    simpa only [List.getElem?_ofFn, hVp, hWp, ↓reduceDIte, Option.some.injEq] using hget
  have hmaxH : (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = (k : ℝ) := by
    rw [← H.adjSpectralRadius_eq_maxEigenvalue, H.adjSpectralRadius_eq_adjEigenvalues_zero,
      ← hidx0, ← G.adjSpectralRadius_eq_adjEigenvalues_zero, hthree.adjSpectralRadius_eq]
  let ones : W → ℝ := Function.const W 1
  have hones_dot : ones ⬝ᵥ ones = (n : ℝ) := by simp [ones, dotProduct, hcardW]
  have hedgeG : 2 * G.edgeFinset.card = n * k := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp_rw [hG.regular _, Finset.sum_const, Finset.card_univ, smul_eq_mul, hG.card]
  have hedgeH : 2 * H.edgeFinset.card = n * k := by
    rw [← hcos.card_edgeFinset_eq, hedgeG]
  have hquad_ones : ones ⬝ᵥ (H.adjMatrix ℝ *ᵥ ones) =
      (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (ones ⬝ᵥ ones) := by
    have h1 := H.adjWalkCount_cast_eq_dotProduct ℝ 1
    rw [SimpleGraph.adjWalkCount_one, hedgeH, pow_one, Nat.cast_mul] at h1
    change (n : ℝ) * (k : ℝ) = ones ⬝ᵥ (H.adjMatrix ℝ *ᵥ ones) at h1
    rw [← h1, hmaxH, hones_dot, mul_comm]
  have hones_eig : H.adjMatrix ℝ *ᵥ ones = (k : ℝ) • ones := by
    simpa only [hmaxH] using
      (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hquad_ones
  have hregH : H.IsRegularOfDegree k := fun w ↦ by
    have hw := congrFun hones_eig w
    have hrow : (H.adjMatrix ℝ *ᵥ ones) w = (H.degree w : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, ones, Function.const_apply, mul_one,
        ← H.card_neighborFinset_eq_degree]
      rw [show (H.neighborFinset w).card = (Finset.univ.filter fun y ↦ H.Adj w y).card from
        congrArg Finset.card (by ext y; simp), ← Finset.sum_boole]
      simp [SimpleGraph.adjMatrix_apply]
    rw [hrow, Pi.smul_apply, smul_eq_mul] at hw
    simp only [ones, Function.const_apply, mul_one] at hw; exact Nat.cast_injective hw
  have hcnt_k : ((H.adjMatrix ℝ).charpoly).roots.count (k : ℝ) = 1 := by
    rw [← H.spectrumMultiset_def, ← H.eigenvalueMultiplicity_def,
      ← hcos.eigenvalueMultiplicity_eq (k : ℝ)]
    exact hG.eigenvalueMultiplicity_k hμ hkn
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hEk : H.spectralProj (k : ℝ) = (1 / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v
    rw [H.spectralProj_apply_of_count_roots_eq_one hcnt_k (fun h0 ↦ one_ne_zero (congrFun h0 w₀))
      hones_eig u v, hones_dot]; simp [ones]
  set r : ℝ := SimpleGraph.srgEigPos k ℓ μ
  set s : ℝ := SimpleGraph.srgEigNeg k ℓ μ
  have hroots : ((H.adjMatrix ℝ).charpoly).roots.toFinset = {(k : ℝ), r, s} := by
    rw [← H.spectrumMultiset_def, ← (SimpleGraph.areCospectral_iff_spectrumMultiset_eq G H).mp hcos]
    ext θ; simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hthree.mem_spectrum_imp θ, fun hθ ↦ by
      rcases hθ with rfl | rfl | rfl <;>
        [exact hthree.mem_θ₀; exact hthree.mem_θ₁; exact hthree.mem_θ₂]⟩
  have haev := H.aeval_eq_sum_eval_smul_spectralProj
    ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s))
  rw [hroots, Finset.sum_insert (by simp [hthree.lt_right.ne',
      (hthree.lt_left.trans hthree.lt_right).ne']),
    Finset.sum_insert (by simp [hthree.lt_left.ne']), Finset.sum_singleton] at haev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul, mul_zero, zero_smul, add_zero] at haev
  have hlhs : Polynomial.aeval (H.adjMatrix ℝ)
      ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s)) =
      (H.adjMatrix ℝ) ^ 2 - (r + s) • H.adjMatrix ℝ + (r * s) • 1 := by
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, ← sq, Polynomial.aeval_X_pow]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsum_rs : r + s = (ℓ : ℝ) - (μ : ℝ) := SimpleGraph.srgEigPos_add_srgEigNeg k ℓ μ
  have hmul_rs : r * s = (μ : ℝ) - (k : ℝ) :=
    SimpleGraph.srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le
  have hcoeff : ((k : ℝ) - r) * ((k : ℝ) - s) = (n : ℝ) * (μ : ℝ) := by
    have hpar := hG.param_eq_real hμ hkn
    rw [show ((k : ℝ) - r) * ((k : ℝ) - s) = (k : ℝ) ^ 2 - (r + s) * (k : ℝ) + r * s by ring,
      hsum_rs, hmul_rs]; linarith
  have hmat : (H.adjMatrix ℝ) ^ 2 + ((μ : ℝ) - (ℓ : ℝ)) • H.adjMatrix ℝ +
      ((μ : ℝ) - (k : ℝ)) • (1 : Matrix W W ℝ) = (μ : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have h1 : (H.adjMatrix ℝ) ^ 2 - (r + s) • H.adjMatrix ℝ + (r * s) • 1 =
        (μ : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
      rw [← hlhs, haev, hEk, smul_smul, hcoeff,
        show (n : ℝ) * (μ : ℝ) * (1 / (n : ℝ)) = (μ : ℝ) by field_simp [hn_ne]]
    ext u v; have huv := congrArg (fun M : Matrix W W ℝ ↦ M u v) h1
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at huv ⊢
    rw [hsum_rs, hmul_rs] at huv; linarith
  have hsq_cn : ∀ u v : W, ((H.adjMatrix ℝ) ^ 2) u v =
      (Fintype.card (H.commonNeighbors u v) : ℝ) := fun u v ↦ by
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    exact congrArg Nat.cast (Fintype.card_congr (H.walkLengthTwoEquivCommonNeighbors u v))
  refine ⟨hcardW, hregH, fun u v huv ↦ ?_, fun u v hne hnadj ↦ ?_⟩ <;>
    have hent := congrArg (fun M : Matrix W W ℝ ↦ M u v) hmat
  · simp only [hsq_cn, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply_ne huv.ne, SimpleGraph.adjMatrix_apply, huv, ↓reduceIte] at hent
    exact Nat.cast_injective (R := ℝ) (by linarith)
  · simp only [hsq_cn, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply_ne hne, SimpleGraph.adjMatrix_apply, hnadj, ↓reduceIte] at hent
    exact Nat.cast_injective (R := ℝ) (by linarith)

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` is not edgeless. -/
lemma isSRGWith_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) : G ≠ ⊥ := by
  intro hbot
  have hk := hG.k_pos hμ hkn
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [hG.card]; omega)
  have hdeg := hG.regular v
  have hdeg0 : G.degree v = 0 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; have hadj := (G.mem_neighborFinset v w).mp hw; rw [hbot] at hadj; exact hadj
  omega

end CospectralSRG

/-! ### 4. Linear Representation `T_n^*(K)` -/

section LinearRepresentation

/-- An affine line of `AG(V)` belonging to the linear representation `T_n^*(K)` determined by
`K : Set (ℙ F V)`: a `1`-dimensional affine subspace of `V` whose projective direction lies in `K`.
-/
structure TStarLine {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (K : Set (ℙ F V)) where
  /-- Underlying affine subspace of `V`. -/
  toAffineSubspace : AffineSubspace F V
  /-- Dimension `1` of the direction submodule. -/
  finrank_direction_eq_one : Module.finrank F toAffineSubspace.direction = 1
  /-- Every nonzero direction vector of the line projects into `K`. -/
  direction_mem : ∀ (v : V) (hv : v ≠ 0), v ∈ toAffineSubspace.direction →
    Projectivization.mk F v hv ∈ K

namespace TStarLine

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {K : Set (ℙ F V)}

/-- Two lines of `T_n^*(K)` are equal if their underlying affine subspaces coincide. -/
@[ext (iff := false)]
theorem ext {l₁ l₂ : TStarLine K} (h : l₁.toAffineSubspace = l₂.toAffineSubspace) : l₁ = l₂ := by
  cases l₁; cases l₂; congr

/-- Two lines of `T_n^*(K)` are equal if and only if their underlying affine subspaces coincide. -/
theorem ext_iff {l₁ l₂ : TStarLine K} :
    l₁ = l₂ ↔ l₁.toAffineSubspace = l₂.toAffineSubspace := ⟨fun h ↦ h ▸ rfl, ext⟩

/-- Classical decidable equality on `TStarLine K`. -/
noncomputable instance (priority := 100) instDecidableEq : DecidableEq (TStarLine K) :=
  Classical.decEq _

/-- Incidence of a point `p : V` with a line `l : TStarLine K` inherited from `AffineSubspace`. -/
instance instMembership : Membership V (TStarLine K) := ⟨fun l p ↦ p ∈ l.toAffineSubspace⟩

/-- Point–line incidence in `TStarLine K` reduces to membership in `toAffineSubspace`. -/
@[grind =]
lemma mem_iff {p : V} {l : TStarLine K} : p ∈ l ↔ p ∈ l.toAffineSubspace := Iff.rfl

/-- Every line of `TStarLine K` is nonempty as a subset of `V`. -/
lemma nonempty (l : TStarLine K) : (l.toAffineSubspace : Set V).Nonempty := by
  rw [AffineSubspace.nonempty_iff_ne_bot]
  intro hbot; have hfr := l.finrank_direction_eq_one
  rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hfr; exact one_ne_zero hfr.symm

/-- Every line of `TStarLine K` contains at least one point of `V`. -/
lemma exists_mem (l : TStarLine K) : ∃ p : V, p ∈ l := l.nonempty

/-- The direction submodule of any `TStarLine K` is finite-dimensional (`finrank = 1`). -/
instance finite_direction (l : TStarLine K) : Module.Finite F l.toAffineSubspace.direction :=
  Module.finite_of_finrank_eq_succ l.finrank_direction_eq_one

/-- The unique projective point at infinity `directionPoint l ∈ K` of a line `l : TStarLine K`. -/
noncomputable def directionPoint (l : TStarLine K) : ℙ F V :=
  Projectivization.mk'' l.toAffineSubspace.direction l.finrank_direction_eq_one

/-- Definitional unfolding of `TStarLine.directionPoint`. -/
lemma directionPoint_def (l : TStarLine K) : l.directionPoint =
    Projectivization.mk'' l.toAffineSubspace.direction l.finrank_direction_eq_one := rfl

/-- The projective submodule of `l.directionPoint` equals `l.toAffineSubspace.direction`. -/
@[simp, grind =]
lemma submodule_directionPoint (l : TStarLine K) :
    l.directionPoint.submodule = l.toAffineSubspace.direction := Projectivization.submodule_mk'' _ _

/-- Any nonzero direction vector `v` of `l` projects to `l.directionPoint`. -/
lemma directionPoint_eq_mk {l : TStarLine K} {v : V} (hv : v ≠ 0)
    (hmem : v ∈ l.toAffineSubspace.direction) :
    l.directionPoint = Projectivization.mk F v hv := by
  apply Projectivization.submodule_injective
  rw [submodule_directionPoint, Projectivization.submodule_mk]
  have := l.finite_direction
  exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
    (by rw [finrank_span_singleton hv, l.finrank_direction_eq_one])).symm

/-- The direction point `l.directionPoint` belongs to `K`. -/
lemma directionPoint_mem (l : TStarLine K) : l.directionPoint ∈ K := by
  have hrep : l.directionPoint.rep ∈ l.toAffineSubspace.direction := by
    rw [← submodule_directionPoint, Projectivization.submodule_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  simpa only [Projectivization.mk_rep] using
    l.direction_mem l.directionPoint.rep l.directionPoint.rep_ne_zero hrep

/-- For any two distinct points `p₁, p₂ ∈ l`, `l.directionPoint` is `[p₁ - p₂]`. -/
lemma directionPoint_eq_mk_sub {l : TStarLine K} {p₁ p₂ : V} (hp₁ : p₁ ∈ l) (hp₂ : p₂ ∈ l)
    (hne : p₁ ≠ p₂) :
    l.directionPoint = Projectivization.mk F (p₁ - p₂) (sub_ne_zero.mpr hne) :=
  directionPoint_eq_mk (sub_ne_zero.mpr hne) (AffineSubspace.vsub_mem_direction hp₁ hp₂)

/-- Construct a line of `T_n^*(K)` passing through `p` with nonzero direction vector `d`
projecting into `K`. -/
def mkLine (p : V) {d : V} (hd : d ≠ 0) (hdK : Projectivization.mk F d hd ∈ K) : TStarLine K where
  toAffineSubspace := AffineSubspace.mk' p (F ∙ d)
  finrank_direction_eq_one := by rw [AffineSubspace.direction_mk', finrank_span_singleton hd]
  direction_mem v hv hmem := by
    rw [AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hmem
    obtain ⟨c, rfl⟩ := hmem
    rwa [(Projectivization.mk_eq_mk_iff' F (c • d) d hv hd).mpr ⟨c, rfl⟩]

/-- Membership characterization for `TStarLine.mkLine`. -/
@[simp, grind =]
lemma mem_mkLine_iff {p q d : V} (hd : d ≠ 0) (hdK : Projectivization.mk F d hd ∈ K) :
    q ∈ mkLine p hd hdK ↔ ∃ c : F, q = p + c • d := by
  simp only [mem_iff, mkLine, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, eq_add_of_sub_eq' hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, by subst hc; simp⟩⟩

/-- The basepoint `p` lies on `mkLine p hd hdK`. -/
lemma self_mem_mkLine (p : V) {d : V} (hd : d ≠ 0) (hdK : Projectivization.mk F d hd ∈ K) :
    p ∈ mkLine p hd hdK := (mem_mkLine_iff hd hdK).mpr ⟨0, by simp⟩

/-- The shifted point `p + c • d` lies on `mkLine p hd hdK`. -/
lemma add_smul_mem_mkLine (p : V) (c : F) {d : V} (hd : d ≠ 0)
    (hdK : Projectivization.mk F d hd ∈ K) : p + c • d ∈ mkLine p hd hdK :=
  (mem_mkLine_iff hd hdK).mpr ⟨c, rfl⟩

/-- The direction point of `mkLine p hd hdK` is `[d]`. -/
@[simp, grind =]
lemma directionPoint_mkLine (p : V) {d : V} (hd : d ≠ 0) (hdK : Projectivization.mk F d hd ∈ K) :
    (mkLine p hd hdK).directionPoint = Projectivization.mk F d hd :=
  directionPoint_eq_mk hd <| by
    rw [mkLine, AffineSubspace.direction_mk']; exact Submodule.mem_span_singleton_self d

/-- Construct a line of `T_n^*(K)` through `p` with projective direction `Q ∈ K`. -/
noncomputable def mkLineProj (p : V) (Q : ℙ F V) (hQ : Q ∈ K) : TStarLine K where
  toAffineSubspace := AffineSubspace.mk' p Q.submodule
  finrank_direction_eq_one := by rw [AffineSubspace.direction_mk', Q.finrank_submodule]
  direction_mem v hv hmem := by
    rw [AffineSubspace.direction_mk'] at hmem
    have heq : Projectivization.mk F v hv = Q := Projectivization.submodule_injective <| by
      rw [Projectivization.submodule_mk]
      exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
        (by rw [finrank_span_singleton hv, Q.finrank_submodule])
    rwa [heq]

/-- Membership characterization for `TStarLine.mkLineProj`. -/
@[simp, grind =]
lemma mem_mkLineProj_iff {p q : V} {Q : ℙ F V} (hQ : Q ∈ K) :
    q ∈ mkLineProj p Q hQ ↔ q - p ∈ Q.submodule := by
  simp [mem_iff, mkLineProj, AffineSubspace.mem_mk', vsub_eq_sub]

/-- The basepoint `p` lies on `mkLineProj p Q hQ`. -/
lemma self_mem_mkLineProj (p : V) (Q : ℙ F V) (hQ : Q ∈ K) :
    p ∈ mkLineProj p Q hQ := (mem_mkLineProj_iff hQ).mpr (by simp)

/-- The direction point of `mkLineProj p Q hQ` is `Q`. -/
@[simp, grind =]
lemma directionPoint_mkLineProj (p : V) (Q : ℙ F V) (hQ : Q ∈ K) :
    (mkLineProj p Q hQ).directionPoint = Q :=
  Projectivization.submodule_injective <| by
    rw [submodule_directionPoint, mkLineProj, AffineSubspace.direction_mk']

/-- Reconstructing `l` from any point `p ∈ l` and `l.directionPoint` recovers `l`. -/
@[simp]
lemma mkLineProj_directionPoint {l : TStarLine K} {p : V} (hp : p ∈ l) :
    mkLineProj p l.directionPoint l.directionPoint_mem = l := by
  ext1
  refine AffineSubspace.ext_of_direction_eq ?_ ⟨p, AffineSubspace.self_mem_mk' _ _, hp⟩
  change (AffineSubspace.mk' p l.directionPoint.submodule).direction = l.toAffineSubspace.direction
  rw [AffineSubspace.direction_mk', submodule_directionPoint]

/-- Two lines of `T_n^*(K)` sharing two distinct points coincide. -/
lemma eq_of_mem_of_mem {p₁ p₂ : V} {l₁ l₂ : TStarLine K} (hne : p₁ ≠ p₂)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₁₂ : p₁ ∈ l₂) (h₂₂ : p₂ ∈ l₂) : l₁ = l₂ := by
  have hdir : l₁.directionPoint = l₂.directionPoint := by
    rw [directionPoint_eq_mk_sub h₁₁ h₂₁ hne, directionPoint_eq_mk_sub h₁₂ h₂₂ hne]
  rw [← mkLineProj_directionPoint h₁₁, ← mkLineProj_directionPoint h₁₂]; congr 1

/-- Two lines of `T_n^*(K)` sharing a point coincide iff they have the same direction point. -/
lemma eq_iff_directionPoint_eq_of_mem {p : V} {l₁ l₂ : TStarLine K}
    (hp₁ : p ∈ l₁) (hp₂ : p ∈ l₂) :
    l₁ = l₂ ↔ l₁.directionPoint = l₂.directionPoint :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by
    rw [← mkLineProj_directionPoint hp₁, ← mkLineProj_directionPoint hp₂]; congr 1⟩

/-- A `TStarLine K` is contained in an affine subspace `M` iff it intersects `M` and its direction
point submodule lies in `M.direction`. -/
lemma toAffineSubspace_le_iff {l : TStarLine K} {M : AffineSubspace F V} :
    l.toAffineSubspace ≤ M ↔
      (∃ p : V, p ∈ l ∧ p ∈ M) ∧ l.directionPoint.submodule ≤ M.direction := by
  constructor
  · intro hle; obtain ⟨p, hp⟩ := l.exists_mem
    exact ⟨⟨p, hp, hle hp⟩, by rw [submodule_directionPoint]; exact AffineSubspace.direction_le hle⟩
  · rintro ⟨⟨p, hpl, hpM⟩, hdir⟩ q hql
    have hsub : q - p ∈ M.direction :=
      hdir (by rw [submodule_directionPoint]; exact AffineSubspace.vsub_mem_direction hql hpl)
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hsub hpM

/-- `(V, TStarLine K)` is a partial linear configuration. -/
instance instPartialLinear : Configuration.PartialLinear V (TStarLine K) where
  eq_or_eq {p₁ p₂ _ _} h₁₁ h₂₁ h₁₂ h₂₂ := by
    rcases eq_or_ne p₁ p₂ with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (eq_of_mem_of_mem hne h₁₁ h₂₁ h₁₂ h₂₂)

/-- Explicit characterization of collinearity in `T_n^*(K)`. -/
lemma collinear_iff {p₁ p₂ : V} :
    Configuration.Collinear (TStarLine K) p₁ p₂ ↔
      (p₁ = p₂ ∧ K.Nonempty) ∨
        ∃ (h : p₁ ≠ p₂), Projectivization.mk F (p₁ - p₂) (sub_ne_zero.mpr h) ∈ K := by
  constructor
  · rintro ⟨l, hp₁, hp₂⟩
    rcases eq_or_ne p₁ p₂ with rfl | hne
    · exact Or.inl ⟨rfl, ⟨l.directionPoint, l.directionPoint_mem⟩⟩
    · exact Or.inr ⟨hne, by rw [← directionPoint_eq_mk_sub hp₁ hp₂ hne]; exact l.directionPoint_mem⟩
  · rintro (⟨rfl, ⟨Q, hQ⟩⟩ | ⟨hne, hmem⟩)
    · exact ⟨mkLineProj p₁ Q hQ, self_mem_mkLineProj p₁ Q hQ, self_mem_mkLineProj p₁ Q hQ⟩
    · exact ⟨mkLine p₂ (sub_ne_zero.mpr hne) hmem,
        (mem_mkLine_iff _ hmem).mpr ⟨1, by simp⟩, self_mem_mkLine _ _ _⟩

/-- Equivalence between lines of `T_n^*(K)` through `p` and points of `K`. -/
noncomputable def linesThroughEquiv (K : Set (ℙ F V)) (p : V) :
    {l : TStarLine K // p ∈ l} ≃ K where
  toFun l := ⟨l.1.directionPoint, l.1.directionPoint_mem⟩
  invFun Q := ⟨mkLineProj p Q.1 Q.2, self_mem_mkLineProj p Q.1 Q.2⟩
  left_inv l := Subtype.ext (mkLineProj_directionPoint l.2)
  right_inv Q := Subtype.ext (directionPoint_mkLineProj p Q.1 Q.2)

/-- Every line of `T_n^*(K)` over a finite field `F` contains `Nat.card F` points. -/
@[simp, grind =]
lemma pointCount_eq (l : TStarLine K) :
    Configuration.pointCount V l = Nat.card F := by
  have : Module.Finite F l.toAffineSubspace.direction := l.finite_direction
  change Nat.card l.toAffineSubspace = Nat.card F
  rw [AffineSubspace.natCard_eq_pow_finrank_direction (K := F) l.nonempty,
    l.finrank_direction_eq_one, pow_one]

/-- Every point `p : V` lies on `Nat.card K` lines of `T_n^*(K)`. -/
@[simp, grind =]
lemma lineCount_eq (p : V) :
    Configuration.lineCount (TStarLine K) p = Nat.card K := by
  rw [Configuration.lineCount, Nat.card_congr (linesThroughEquiv K p)]

/-- Over a finite field `F` and finite-dimensional space `V`, `(V, TStarLine K)` is a tactical
configuration of bidegree `(Nat.card K, Nat.card F)`. -/
instance instIsTactical [Finite F] [FiniteDimensional F V] :
    Configuration.IsTactical V (TStarLine K) (Nat.card K) (Nat.card F) where
  finite_linesThrough p := by
    have : Finite V := Module.finite_of_finite F
    exact Finite.of_equiv K (linesThroughEquiv K p).symm
  lineCount_eq := lineCount_eq
  finite_pointsOn l := by
    have : Module.Finite F l.toAffineSubspace.direction := l.finite_direction
    exact AffineSubspace.finite_of_moduleFinite l.toAffineSubspace
  pointCount_eq := pointCount_eq

/-- Tacticality of `(V, TStarLine K)` with explicit parameter values `t + 1` and `s + 1`. -/
lemma isTactical_of_eq [Finite F] [FiniteDimensional F V] {s t : ℕ}
    (ht : Nat.card K = t + 1) (hs : Nat.card F = s + 1) :
    Configuration.IsTactical V (TStarLine K) (t + 1) (s + 1) := by
  rw [← ht, ← hs]; infer_instance

/-- Over a finite field `F` and finite-dimensional space `V`, `TStarLine K` is finite. -/
instance instFinite [Finite F] [FiniteDimensional F V] : Finite (TStarLine K) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun l : TStarLine K ↦ (l.toAffineSubspace : Set V))
    fun _ _ h ↦ ext (SetLike.coe_injective h)

/-- Total number of lines in `T_n^*(K)`: `Nat.card (TStarLine K) = Nat.card K * Nat.card F ^
(Module.finrank F V - 1)`. -/
theorem natCard_eq [Finite F] [FiniteDimensional F V] :
    Nat.card (TStarLine K) = Nat.card K * Nat.card F ^ (Module.finrank F V - 1) := by
  by_cases hK : K.Nonempty
  · obtain ⟨Q, _⟩ := hK
    have : Nonempty (ℙ F V) := ⟨Q⟩
    have : Nontrivial V := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact (Projectivization.isEmpty_of_subsingleton F V).false Q
    have hfr_pos : 1 ≤ Module.finrank F V := Module.finrank_pos
    have : Finite V := Module.finite_of_finite F
    have hmul := Configuration.IsTactical.card_points_mul_eq_card_lines_mul
      (P := V) (L := TStarLine K) (r := Nat.card K) (k := Nat.card F)
    rw [Module.natCard_eq_pow_finrank (K := F) (V := V)] at hmul
    have hpow : Nat.card F ^ Module.finrank F V =
        Nat.card F ^ (Module.finrank F V - 1) * Nat.card F := by
      conv_lhs => rw [show Module.finrank F V = (Module.finrank F V - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_right_comm] at hmul
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul).symm.trans (mul_comm _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK
    have : IsEmpty (TStarLine (∅ : Set (ℙ F V))) :=
      ⟨fun l ↦ Set.notMem_empty _ l.directionPoint_mem⟩
    simp

/-- `Fintype.card` version of `TStarLine.natCard_eq`. -/
theorem fintypeCard_eq [Finite F] [FiniteDimensional F V] [Fintype (TStarLine K)] :
    Fintype.card (TStarLine K) = Nat.card K * Nat.card F ^ (Module.finrank F V - 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_eq]

/-- `Set.ncard` and `Fintype.card F` version of `TStarLine.natCard_eq`. -/
theorem fintypeCard_eq_ncard [Fintype F] [FiniteDimensional F V] [Fintype (TStarLine K)] :
    Fintype.card (TStarLine K) = K.ncard * Fintype.card F ^ (Module.finrank F V - 1) := by
  rw [fintypeCard_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- Adjacency characterization for the line graph of `T_n^*(K)`. -/
lemma lineGraph_adj_iff {l₁ l₂ : TStarLine K} :
    (lineGraph V (TStarLine K)).Adj l₁ l₂ ↔ l₁ ≠ l₂ ∧ ∃ p : V, p ∈ l₁ ∧ p ∈ l₂ := Iff.rfl

/-- The line graph of `T_n^*(K)` is regular of degree `Nat.card F * (Nat.card K - 1)`. -/
theorem isRegularOfDegree_lineGraph [Finite F] [FiniteDimensional F V]
    [Fintype (TStarLine K)] [DecidableRel (lineGraph V (TStarLine K)).Adj] :
    (lineGraph V (TStarLine K)).IsRegularOfDegree (Nat.card F * (Nat.card K - 1)) := by
  classical
  intro l₀
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  rw [← (lineGraph V (TStarLine K)).card_neighborFinset_eq_degree]
  have e₁ : (lineGraph V (TStarLine K)).neighborFinset l₀ ≃
      {l₁ : TStarLine K // l₁ ≠ l₀ ∧ ∃ p : V, p ∈ l₀ ∧ p ∈ l₁} :=
    ⟨fun x ↦ (let h := ((lineGraph V (TStarLine K)).mem_neighborFinset _ _).mp x.2
       ⟨x.1, h.1.symm, h.2⟩),
      fun y ↦ ⟨y.1, ((lineGraph V (TStarLine K)).mem_neighborFinset _ _).mpr ⟨y.2.1.symm, y.2.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have e₂ : (Σ p : {p : V // p ∈ l₀}, {l₁ : TStarLine K // p.1 ∈ l₁ ∧ l₁ ≠ l₀}) ≃
      {l₁ : TStarLine K // l₁ ≠ l₀ ∧ ∃ p : V, p ∈ l₀ ∧ p ∈ l₁} :=
    ⟨fun x ↦ ⟨x.2.1, x.2.2.2, x.1.1, x.1.2, x.2.2.1⟩,
      fun y ↦ ⟨⟨Classical.choose y.2.2, (Classical.choose_spec y.2.2).1⟩,
        ⟨y.1, (Classical.choose_spec y.2.2).2, y.2.1⟩⟩,
      by rintro ⟨⟨p, hp₀⟩, ⟨l₁, hpl₁, hne⟩⟩
         have hs := Classical.choose_spec (⟨p, hp₀, hpl₁⟩ : ∃ q : V, q ∈ l₀ ∧ q ∈ l₁)
         ext <;> [exact Configuration.PartialLinear.eq_of_ne_line hne.symm hs.1 hp₀ hs.2 hpl₁; rfl],
      by rintro ⟨_, _, _⟩; rfl⟩
  have : ∀ p : {p : V // p ∈ l₀}, Fintype {l₁ : TStarLine K // p.1 ∈ l₁ ∧ l₁ ≠ l₀} :=
    fun _ ↦ Fintype.ofFinite _
  rw [← Fintype.card_coe, Fintype.card_congr e₁, ← Fintype.card_congr e₂, Fintype.card_sigma]
  have hfib : ∀ p : {p : V // p ∈ l₀},
      Fintype.card {l₁ : TStarLine K // p.1 ∈ l₁ ∧ l₁ ≠ l₀} = Nat.card K - 1 := fun p ↦ by
    rw [card_subtype_ne (p.1 ∈ ·) p.2, ← Configuration.lineCount, lineCount_eq p.1]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [← Configuration.pointCount, pointCount_eq l₀]

/-- If `(V, TStarLine K)` is an incomplete `(s, t, α)`-geometry, then `t + 1 = Nat.card K`. -/
lemma t_add_one_eq_natCard {s t α : ℕ}
    [IsIncompleteGeometry V (TStarLine K) s t α] : t + 1 = Nat.card K := by
  have h1 := Configuration.IsPointRegular.lineCount_eq (P := V) (L := TStarLine K) (r := t + 1) 0
  rw [lineCount_eq] at h1; exact h1.symm

/-- If `(V, TStarLine K)` is an incomplete `(s, t, α)`-geometry, then `K` is nonempty. -/
lemma nonempty_of_isIncompleteGeometry {s t α : ℕ}
    [IsIncompleteGeometry V (TStarLine K) s t α] : K.Nonempty := by
  have hpos : 0 < Nat.card K := by
    rw [← t_add_one_eq_natCard (F := F) (V := V) (K := K) (s := s) (t := t) (α := α)]
    exact Nat.succ_pos t
  exact ⟨(Nat.card_pos_iff.mp hpos).1.some.1, (Nat.card_pos_iff.mp hpos).1.some.2⟩

/-- If `(V, TStarLine K)` is an incomplete `(s, t, α)`-geometry, then `s + 1 = Nat.card F`. -/
lemma s_add_one_eq_natCard {s t α : ℕ}
    [IsIncompleteGeometry V (TStarLine K) s t α] : s + 1 = Nat.card F := by
  obtain ⟨Q, hQ⟩ := nonempty_of_isIncompleteGeometry (F := F) (V := V) (K := K)
    (s := s) (t := t) (α := α)
  have h1 := Configuration.IsLineRegular.pointCount_eq (P := V) (L := TStarLine K) (k := s + 1)
    (mkLineProj 0 Q hQ)
  rw [pointCount_eq] at h1; exact h1.symm

end TStarLine

end LinearRepresentation

/-! ### 5. Non-Degenerate Concrete Witness: `T_2^*(K)` on `PG(2, 2)` -/

section ConcreteWitness

private lemma units_zmod_two_eq_one (a : (ZMod 2)ˣ) : (a : ZMod 2) = 1 := by revert a; decide

private lemma parity_xor_zmod2 (p q₀ d : Fin 3 → ZMod 2) (hd : d 0 + d 1 + d 2 = 1) :
    ((p - q₀) 0 + (p - q₀) 1 + (p - q₀) 2 = 1 ∧
        (p - (q₀ + d)) 0 + (p - (q₀ + d)) 1 + (p - (q₀ + d)) 2 ≠ 1) ∨
      ((p - q₀) 0 + (p - q₀) 1 + (p - q₀) 2 ≠ 1 ∧
        (p - (q₀ + d)) 0 + (p - (q₀ + d)) 1 + (p - (q₀ + d)) 2 = 1) := by revert p q₀ d; decide

/-- Complement of the projective line `x₀ + x₁ + x₂ = 0` in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`, an oval
of `4` points yielding a partial geometry `T_2^*(K)` of order `(1, 3, 1)`. -/
def ovalZMod2 : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
  {Q | ∃ v : Fin 3 → ZMod 2, ∃ hv : v ≠ 0,
    v 0 + v 1 + v 2 = 1 ∧ Projectivization.mk (ZMod 2) v hv = Q}

private lemma mk_mem_ovalZMod2_iff {w : Fin 3 → ZMod 2} (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) w hw ∈ ovalZMod2 ↔ w 0 + w 1 + w 2 = 1 := by
  refine ⟨?_, fun hwsum ↦ ⟨w, hw, hwsum, rfl⟩⟩
  rintro ⟨v, hv, _, heq⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) w v hw hv).mp heq.symm
  rw [Units.smul_def, units_zmod_two_eq_one a, one_smul] at ha; rwa [← ha]

private lemma card_ovalZMod2 : Nat.card ovalZMod2 = 4 := by
  classical
  have : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  let e : {v : Fin 3 → ZMod 2 // v ≠ 0 ∧ v 0 + v 1 + v 2 = 1} ≃ ovalZMod2 :=
    ⟨fun v ↦ ⟨Projectivization.mk (ZMod 2) v.1 v.2.1, (mk_mem_ovalZMod2_iff v.2.1).mpr v.2.2⟩,
      fun Q ↦ ⟨Q.1.rep, Q.1.rep_ne_zero, (mk_mem_ovalZMod2_iff Q.1.rep_ne_zero).mp
        (by simpa only [Projectivization.mk_rep] using Q.2)⟩,
      fun v ↦ Subtype.ext <| by
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) _ v.1 _ v.2.1).mp
          (Projectivization.mk_rep (Projectivization.mk (ZMod 2) v.1 v.2.1))
        rw [Units.smul_def, units_zmod_two_eq_one a, one_smul] at ha; exact ha.symm,
      fun Q ↦ Subtype.ext (Projectivization.mk_rep Q.1)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- The linear representation `T_2^*(ovalZMod2)` over `ZMod 2` is a non-degenerate partial geometry
with parameters `(s, t, α) = (1, 3, 1)`. -/
theorem isPartialGeometry_ovalZMod2 :
    IsPartialGeometry (Fin 3 → ZMod 2) (TStarLine ovalZMod2) 1 3 1 where
  toPartialLinear := TStarLine.instPartialLinear
  toIsTactical := TStarLine.isTactical_of_eq card_ovalZMod2 (by simp)
  card_collinear_on_line_eq p l hp := by
    classical
    obtain ⟨q₀, hq₀⟩ := l.exists_mem
    have hpq₀ : p ≠ q₀ := fun h ↦ hp (h ▸ hq₀)
    let d := l.directionPoint.rep
    have hd0 : d ≠ 0 := l.directionPoint.rep_ne_zero
    have hd_par : d 0 + d 1 + d 2 = 1 := (mk_mem_ovalZMod2_iff hd0).mp
      (by simpa only [d, Projectivization.mk_rep] using l.directionPoint_mem)
    have hq₁ : q₀ + d ∈ l := by
      have hdir : d ∈ l.toAffineSubspace.direction := by
        rw [← TStarLine.submodule_directionPoint, Projectivization.submodule_eq]
        exact Submodule.subset_span (Set.mem_singleton d)
      rw [TStarLine.mem_iff]
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir hq₀
    have hpq₁ : p ≠ q₀ + d := fun h ↦ hp (h ▸ hq₁)
    have hmem_iff : ∀ q : Fin 3 → ZMod 2, q ∈ l ↔ q = q₀ ∨ q = q₀ + d := fun q ↦ by
      rw [← TStarLine.mkLineProj_directionPoint hq₀, TStarLine.mem_mkLineProj_iff,
        Projectivization.submodule_eq, Submodule.mem_span_singleton]
      change (∃ c : ZMod 2, c • d = q - q₀) ↔ q = q₀ ∨ q = q₀ + d
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, by rintro (rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩
      have hc01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hc01 c with rfl | rfl
      · left; simpa [sub_eq_zero] using hc.symm
      · right; rw [one_smul] at hc; exact eq_add_of_sub_eq' hc.symm
    have hpar_iff : ∀ q : Fin 3 → ZMod 2, p ≠ q →
        (Configuration.Collinear (TStarLine ovalZMod2) p q ↔
          (p - q) 0 + (p - q) 1 + (p - q) 2 = 1) := fun q hpq ↦ by
      rw [TStarLine.collinear_iff]
      refine ⟨fun h ↦ ?_, fun h1 ↦ Or.inr ⟨hpq, (mk_mem_ovalZMod2_iff _).mpr h1⟩⟩
      rcases h with h | ⟨_, hmem⟩
      · exact False.elim (hpq h.1)
      · exact (mk_mem_ovalZMod2_iff _).mp hmem
    cases nonempty_fintype (Fin 3 → ZMod 2)
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    rcases parity_xor_zmod2 p q₀ d hd_par with ⟨h1, hn1⟩ | ⟨hn0, h1⟩
    · have hc0 := (hpar_iff q₀ hpq₀).mpr h1
      have hnc1 : ¬ Configuration.Collinear (TStarLine ovalZMod2) p (q₀ + d) :=
        fun hc ↦ hn1 ((hpar_iff (q₀ + d) hpq₁).mp hc)
      refine ⟨⟨q₀, hq₀, hc0⟩, fun ⟨q, hql, hcol⟩ ↦ Subtype.ext ?_⟩
      rcases (hmem_iff q).mp hql with rfl | rfl <;> [rfl; exact absurd hcol hnc1]
    · have hc1 := (hpar_iff (q₀ + d) hpq₁).mpr h1
      have hnc0 : ¬ Configuration.Collinear (TStarLine ovalZMod2) p q₀ :=
        fun hc ↦ hn0 ((hpar_iff q₀ hpq₀).mp hc)
      refine ⟨⟨q₀ + d, hq₁, hc1⟩, fun ⟨q, hql, hcol⟩ ↦ Subtype.ext ?_⟩
      rcases (hmem_iff q).mp hql with rfl | rfl <;> [exact absurd hcol hnc0; rfl]

/-- Finite type instance on the lines of `T_2^*(ovalZMod2)`. -/
noncomputable instance instFintypeTStarLineOvalZMod2 : Fintype (TStarLine ovalZMod2) :=
  Fintype.ofFinite _

/-- The point graph of `T_2^*(ovalZMod2)` is strongly regular with parameters `(8, 4, 0, 4)`. -/
theorem isSRGWith_pointGraph_ovalZMod2
    [DecidableRel (pointGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)).Adj] :
    (pointGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)).IsSRGWith 8 4 0 4 := by
  have := isPartialGeometry_ovalZMod2
  simpa using IsPartialGeometry.isSRGWith_pointGraph
    (P := Fin 3 → ZMod 2) (L := TStarLine ovalZMod2) (s := 1) (t := 3) (α := 1) (by decide)

/-- The line graph of `T_2^*(ovalZMod2)` is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem isSRGWith_lineGraph_ovalZMod2
    [DecidableRel (lineGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)).Adj] :
    (lineGraph (Fin 3 → ZMod 2) (TStarLine ovalZMod2)).IsSRGWith 16 6 2 2 := by
  have := isPartialGeometry_ovalZMod2
  have : Nonempty (TStarLine ovalZMod2) := nonempty_lines_of_nonempty_points
    (P := Fin 3 → ZMod 2) (L := TStarLine ovalZMod2) (s := 1) (t := 3)
  simpa using IsPartialGeometry.isSRGWith_lineGraph
    (P := Fin 3 → ZMod 2) (L := TStarLine ovalZMod2) (s := 1) (t := 3) (α := 1) (by decide)

end ConcreteWitness
end Papers.arxiv_2204_09355
end
