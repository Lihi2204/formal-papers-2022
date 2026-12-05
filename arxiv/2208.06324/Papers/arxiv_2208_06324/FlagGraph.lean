module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Etgar, Nati Linial, "On the
   connectivity and diameter of geodetic graphs", arXiv:2208.06324,
   https://arxiv.org/abs/2208.06324, DOI: https://doi.org/10.1016/j.ejc.2023.103886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Finset.Card

/-!
# Flag Graphs of Incidence Configurations and 2-Vertex-Connectivity

This module defines the flag graph `flagGraph P L` of an arbitrary point-line incidence
configuration `(P, L)` (`[Membership P L]`), computes vertex degrees and cardinalities for
tactical configurations, affine planes, and projective planes, proves the 2-connectivity transfer
from the Levi incidence graph (`Configuration.leviGraph P L`) to `flagGraph P L`, and establishes
2-vertex-connectivity of both graphs for arbitrary (finite or infinite) affine and projective
planes.

## Main declarations

- `Papers.arxiv_2208_06324.Flag`, `Papers.arxiv_2208_06324.FlagVertex`,
  `Papers.arxiv_2208_06324.flagGraph`: incidence flags `{fl : P × L // fl.1 ∈ fl.2}`,
  flag-graph vertices `P ⊕ Flag P L`, and the flag graph where `p` is adjacent to `(p, l)` and
  distinct points on a common line `l` form a clique on their flags.
- `Papers.arxiv_2208_06324.degree_flagGraph_inl`,
  `Papers.arxiv_2208_06324.degree_flagGraph_inr`: degree formulas
  `degree (.inl p) = Configuration.lineCount L p` and
  `degree (.inr f) = Configuration.pointCount P f.1.2`.
- `Papers.arxiv_2208_06324.natCard_flagVertex_affinePlane`,
  `Papers.arxiv_2208_06324.fintypeCard_flagVertex_affinePlane`,
  `Papers.arxiv_2208_06324.natCard_flagVertex_projectivePlane`,
  `Papers.arxiv_2208_06324.fintypeCard_flagVertex_projectivePlane`: exact vertex counts
  `q ^ 3 + 2 * q ^ 2` for finite affine planes and `(q + 1) ^ 3 + 1` for finite projective planes.
- `Papers.arxiv_2208_06324.isVertexConnected_two_flagGraph_of_leviGraph`: if `leviGraph P L` is
  2-vertex-connected, then so is `flagGraph P L` (with no finiteness assumptions).
- `Papers.arxiv_2208_06324.isVertexConnected_two_leviGraph_affinePlane`,
  `Papers.arxiv_2208_06324.isVertexConnected_two_flagGraph_affinePlane`,
  `Papers.arxiv_2208_06324.isVertexConnected_two_leviGraph_projectivePlane`,
  `Papers.arxiv_2208_06324.isVertexConnected_two_flagGraph_projectivePlane`: 2-vertex-connectivity
  of the Levi and flag graphs of arbitrary affine and projective planes, plus concrete order-`2`
  affine (`ZMod 2 × ZMod 2`) and Fano (`ZMod 7`) checks.

## Source correspondence

- Section 3 (`point_flag_section`) of Etgar–Linial (`arXiv:2208.06324`): definitions of `Flag` and
  `flagGraph`, and Corollary `levi:cohen` (`isVertexConnected_two_flagGraph_of_leviGraph`).
- Section 3.1: vertex count `q ^ 3 + 2 * q ^ 2` (`natCard_flagVertex_affinePlane`) and
  2-connectivity (`isVertexConnected_two_leviGraph_affinePlane`,
  `isVertexConnected_two_flagGraph_affinePlane`) for affine planes.
- Section 3.2: vertex count `(q + 1) ^ 3 + 1` (`natCard_flagVertex_projectivePlane`) and
  2-connectivity (`isVertexConnected_two_leviGraph_projectivePlane`,
  `isVertexConnected_two_flagGraph_projectivePlane`) for projective planes.
-/

@[expose] public section

namespace Papers.arxiv_2208_06324

section FlagGraphDef

/-- An incidence *flag* of a configuration `(P, L)`: a point-line pair `(p, l)` with `p ∈ l`. -/
abbrev Flag (P L : Type*) [Membership P L] : Type _ := {fl : P × L // fl.1 ∈ fl.2}

/-- Constructor for `Flag P L` from a point `p : P`, a line `l : L`, and incidence `p ∈ l`. -/
def mkFlag {P L : Type*} [Membership P L] (p : P) (l : L) (h : p ∈ l) : Flag P L :=
  ⟨(p, l), h⟩

/-- Definitional unfolding of the underlying pair of `mkFlag p l h`. -/
@[simp, grind =] lemma mkFlag_coe {P L : Type*} [Membership P L]
    (p : P) (l : L) (h : p ∈ l) : (mkFlag p l h : P × L) = (p, l) := rfl

/-- The point coordinate of `mkFlag p l h` is `p`. -/
lemma mkFlag_fst {P L : Type*} [Membership P L]
    (p : P) (l : L) (h : p ∈ l) : (mkFlag p l h).1.1 = p := rfl

/-- The line coordinate of `mkFlag p l h` is `l`. -/
lemma mkFlag_snd {P L : Type*} [Membership P L]
    (p : P) (l : L) (h : p ∈ l) : (mkFlag p l h).1.2 = l := rfl

/-- Extensionality for `Flag P L` by point and line coordinates. -/
lemma flag_ext {P L : Type*} [Membership P L] {f₁ f₂ : Flag P L}
    (hp : f₁.1.1 = f₂.1.1) (hl : f₁.1.2 = f₂.1.2) : f₁ = f₂ :=
  Subtype.ext (Prod.ext hp hl)

/-- The vertex type `P ⊕ Flag P L` of the flag graph of `(P, L)`. -/
abbrev FlagVertex (P L : Type*) [Membership P L] : Type _ := P ⊕ Flag P L

variable (P L : Type*) [Membership P L]

/-- The *flag graph* of a point-line configuration `(P, L)`: on vertex set `P ⊕ Flag P L`, a point
`p` is adjacent to each flag `(p, l)` containing it, and two distinct flags `(p₁, l)` and `(p₂, l)`
on the same line are adjacent. -/
def flagGraph : SimpleGraph (FlagVertex P L) where
  Adj
    | .inl p, .inr f => p = f.1.1
    | .inr f, .inl p => f.1.1 = p
    | .inr f₁, .inr f₂ => f₁.1.2 = f₂.1.2 ∧ f₁.1.1 ≠ f₂.1.1
    | .inl _, .inl _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all [eq_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u <;> simp_all⟩

/-- Definitional unfolding of adjacency in `flagGraph P L`. -/
lemma flagGraph_adj_def :
    (flagGraph P L).Adj = fun u v ↦ match u, v with
      | .inl p, .inr f => p = f.1.1
      | .inr f, .inl p => f.1.1 = p
      | .inr f₁, .inr f₂ => f₁.1.2 = f₂.1.2 ∧ f₁.1.1 ≠ f₂.1.1
      | .inl _, .inl _ => False := rfl

variable {P L}

/-- No two point vertices are adjacent in `flagGraph P L`. -/
@[simp, grind =] lemma flagGraph_adj_inl_inl {p₁ p₂ : P} :
    (flagGraph P L).Adj (.inl p₁) (.inl p₂) ↔ False := Iff.rfl

/-- A point `Sum.inl p` is adjacent to a flag `Sum.inr f` in `flagGraph P L` iff `p = f.1.1`. -/
@[simp, grind =] lemma flagGraph_adj_inl_inr {p : P} {f : Flag P L} :
    (flagGraph P L).Adj (.inl p) (.inr f) ↔ p = f.1.1 := Iff.rfl

/-- A flag `Sum.inr f` is adjacent to a point `Sum.inl p` in `flagGraph P L` iff `f.1.1 = p`. -/
@[simp, grind =] lemma flagGraph_adj_inr_inl {f : Flag P L} {p : P} :
    (flagGraph P L).Adj (.inr f) (.inl p) ↔ f.1.1 = p := Iff.rfl

/-- Two flags `Sum.inr f₁` and `Sum.inr f₂` are adjacent in `flagGraph P L` iff they share the
same line and have distinct points. -/
@[simp, grind =] lemma flagGraph_adj_inr_inr {f₁ f₂ : Flag P L} :
    (flagGraph P L).Adj (.inr f₁) (.inr f₂) ↔ f₁.1.2 = f₂.1.2 ∧ f₁.1.1 ≠ f₂.1.1 := Iff.rfl

/-- Explicit characterization of adjacency in `flagGraph P L`. -/
lemma flagGraph_adj_iff {u v : FlagVertex P L} :
    (flagGraph P L).Adj u v ↔
      (∃ (p : P) (f : Flag P L), u = .inl p ∧ v = .inr f ∧ p = f.1.1) ∨
      (∃ (f : Flag P L) (p : P), u = .inr f ∧ v = .inl p ∧ f.1.1 = p) ∨
      (∃ (f₁ f₂ : Flag P L), u = .inr f₁ ∧ v = .inr f₂ ∧
        f₁.1.2 = f₂.1.2 ∧ f₁.1.1 ≠ f₂.1.1) := by
  constructor
  · intro h
    rcases u with p | f <;> rcases v with p' | f'
    · exact False.elim h
    · exact .inl ⟨p, f', rfl, rfl, h⟩
    · exact .inr (.inl ⟨f, p', rfl, rfl, h⟩)
    · exact .inr (.inr ⟨f, f', rfl, rfl, h⟩)
  · rintro (⟨p, f, rfl, rfl, hp⟩ | ⟨f, p, rfl, rfl, hp⟩ | ⟨f₁, f₂, rfl, rfl, hl, hp⟩)
    · exact hp
    · exact hp
    · exact ⟨hl, hp⟩

variable (P L) in
/-- Decidable adjacency on `flagGraph P L` from decidable equality on `P` and `L`. -/
scoped instance instDecidableRelFlagGraphAdj [DecidableEq P] [DecidableEq L] :
    DecidableRel (flagGraph P L).Adj
  | .inl p, .inr f => inferInstanceAs (Decidable (p = f.1.1))
  | .inr f, .inl p => inferInstanceAs (Decidable (f.1.1 = p))
  | .inr f₁, .inr f₂ => inferInstanceAs (Decidable (f₁.1.2 = f₂.1.2 ∧ f₁.1.1 ≠ f₂.1.1))
  | .inl _, .inl _ => isFalse id

end FlagGraphDef

section NeighborhoodsAndDegree

variable {P L : Type*} [Membership P L]

/-- Explicit equivalence between the neighbor set of a point vertex `Sum.inl p` in `flagGraph P L`
and `{l : L // p ∈ l}`. -/
def flagGraphNeighborInlEquiv (p : P) :
    (flagGraph P L).neighborSet (.inl p) ≃ {l : L // p ∈ l} where
  toFun
    | ⟨.inr f, h⟩ => ⟨f.1.2, h ▸ f.2⟩
    | ⟨.inl _, h⟩ => False.elim h
  invFun l := ⟨.inr ⟨(p, l.1), l.2⟩, rfl⟩
  left_inv x := by
    rcases x with ⟨_ | ⟨⟨q, l⟩, hql⟩, h⟩
    · exact False.elim h
    · cases h; rfl
  right_inv _ := rfl

/-- Underlying line of `flagGraphNeighborInlEquiv p ⟨.inr f, h⟩`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInlEquiv_inr (p : P) (f : Flag P L)
    (h : (flagGraph P L).Adj (.inl p) (.inr f)) :
    (flagGraphNeighborInlEquiv p ⟨.inr f, h⟩ : L) = f.1.2 := rfl

/-- Underlying vertex of `(flagGraphNeighborInlEquiv p).symm l`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInlEquiv_symm (p : P) (l : {l : L // p ∈ l}) :
    ((flagGraphNeighborInlEquiv p).symm l : FlagVertex P L) = .inr (mkFlag p l.1 l.2) := rfl

/-- Constructive equivalence between the neighbor set of a flag vertex `Sum.inr f` in
`flagGraph P L` and `Option {q : P // q ∈ f.1.2 ∧ q ≠ f.1.1}`. -/
def flagGraphNeighborInrEquivOption (f : Flag P L) :
    (flagGraph P L).neighborSet (.inr f) ≃ Option {q : P // q ∈ f.1.2 ∧ q ≠ f.1.1} where
  toFun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr f', h⟩ => some ⟨f'.1.1, h.1 ▸ f'.2, h.2.symm⟩
  invFun
    | none => ⟨.inl f.1.1, rfl⟩
    | some q => ⟨.inr ⟨(q.1, f.1.2), q.2.1⟩, ⟨rfl, q.2.2.symm⟩⟩
  left_inv x := by
    rcases x with ⟨q | ⟨⟨q, l'⟩, hql'⟩, h⟩
    · cases h; rfl
    · rcases h with ⟨hl, _⟩; cases hl; rfl
  right_inv x := by
    cases x <;> rfl

/-- Image of a point neighbor `Sum.inl p` under `flagGraphNeighborInrEquivOption f`. -/
@[simp, grind =] lemma flagGraphNeighborInrEquivOption_inl (f : Flag P L) (p : P)
    (h : (flagGraph P L).Adj (.inr f) (.inl p)) :
    flagGraphNeighborInrEquivOption f ⟨.inl p, h⟩ = none := rfl

/-- Image of a flag neighbor `Sum.inr f'` under `flagGraphNeighborInrEquivOption f`. -/
@[simp, grind =] lemma flagGraphNeighborInrEquivOption_inr (f f' : Flag P L)
    (h : (flagGraph P L).Adj (.inr f) (.inr f')) :
    flagGraphNeighborInrEquivOption f ⟨.inr f', h⟩ = some ⟨f'.1.1, h.1 ▸ f'.2, h.2.symm⟩ := rfl

/-- Underlying vertex of `(flagGraphNeighborInrEquivOption f).symm none`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInrEquivOption_symm_none (f : Flag P L) :
    ((flagGraphNeighborInrEquivOption f).symm none : FlagVertex P L) = .inl f.1.1 := rfl

/-- Underlying vertex of `(flagGraphNeighborInrEquivOption f).symm (some q)`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInrEquivOption_symm_some (f : Flag P L)
    (q : {q : P // q ∈ f.1.2 ∧ q ≠ f.1.1}) :
    ((flagGraphNeighborInrEquivOption f).symm (some q) : FlagVertex P L) =
      .inr (mkFlag q.1 f.1.2 q.2.1) := rfl

/-- Equivalence between the neighbor set of a flag vertex `Sum.inr f` in `flagGraph P L` and
`{q : P // q ∈ f.1.2}`. -/
noncomputable def flagGraphNeighborInrEquiv (f : Flag P L) :
    (flagGraph P L).neighborSet (.inr f) ≃ {q : P // q ∈ f.1.2} := by
  classical
  exact
    { toFun := fun
        | ⟨.inl _, _⟩ => ⟨f.1.1, f.2⟩
        | ⟨.inr f', h⟩ => ⟨f'.1.1, h.1 ▸ f'.2⟩
      invFun q :=
        if h : q.1 = f.1.1 then ⟨.inl f.1.1, rfl⟩
        else ⟨.inr ⟨(q.1, f.1.2), q.2⟩, ⟨rfl, fun e ↦ h e.symm⟩⟩
      left_inv x := by
        rcases x with ⟨q | ⟨⟨q, l'⟩, hql'⟩, h⟩
        · cases h; simp
        · rcases h with ⟨hl, hne⟩; cases hl; simp [hne.symm]
      right_inv q := by
        by_cases h : q.1 = f.1.1
        · exact Subtype.ext (by simp [h])
        · simp [h] }

/-- Underlying point of `flagGraphNeighborInrEquiv f ⟨.inl p, h⟩`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInrEquiv_inl (f : Flag P L) (p : P)
    (h : (flagGraph P L).Adj (.inr f) (.inl p)) :
    (flagGraphNeighborInrEquiv f ⟨.inl p, h⟩ : P) = f.1.1 := rfl

/-- Underlying point of `flagGraphNeighborInrEquiv f ⟨.inr f', h⟩`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInrEquiv_inr (f f' : Flag P L)
    (h : (flagGraph P L).Adj (.inr f) (.inr f')) :
    (flagGraphNeighborInrEquiv f ⟨.inr f', h⟩ : P) = f'.1.1 := rfl

/-- Underlying vertex of `(flagGraphNeighborInrEquiv f).symm q` when `q.1 = f.1.1`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInrEquiv_symm_of_eq (f : Flag P L)
    {q : {q : P // q ∈ f.1.2}} (hq : q.1 = f.1.1) :
    ((flagGraphNeighborInrEquiv f).symm q : FlagVertex P L) = .inl f.1.1 := by
  dsimp [flagGraphNeighborInrEquiv]
  simp [hq]

/-- Underlying vertex of `(flagGraphNeighborInrEquiv f).symm q` when `q.1 ≠ f.1.1`. -/
@[simp, grind =] lemma coe_flagGraphNeighborInrEquiv_symm_of_ne (f : Flag P L)
    {q : {q : P // q ∈ f.1.2}} (hq : q.1 ≠ f.1.1) :
    ((flagGraphNeighborInrEquiv f).symm q : FlagVertex P L) =
      .inr (mkFlag q.1 f.1.2 q.2) := by
  dsimp [flagGraphNeighborInrEquiv]
  simp [hq, mkFlag]

/-- The `Nat.card` of the neighbor set of `Sum.inl p` in `flagGraph P L` equals `lineCount L p`. -/
@[grind =] theorem natCard_neighborSet_flagGraph_inl (p : P) :
    Nat.card ((flagGraph P L).neighborSet (.inl p)) = Configuration.lineCount L p :=
  Nat.card_congr (flagGraphNeighborInlEquiv p)

/-- The `Nat.card` of the neighbor set of `Sum.inr f` in `flagGraph P L` equals
`pointCount P f.1.2`. -/
@[grind =] theorem natCard_neighborSet_flagGraph_inr (f : Flag P L) :
    Nat.card ((flagGraph P L).neighborSet (.inr f)) = Configuration.pointCount P f.1.2 :=
  Nat.card_congr (flagGraphNeighborInrEquiv f)

/-- The `ENat.card` of the neighbor set of `Sum.inl p` in `flagGraph P L` equals
`ENat.card {l : L // p ∈ l}`. -/
@[grind =] theorem enatCard_neighborSet_flagGraph_inl (p : P) :
    ENat.card ((flagGraph P L).neighborSet (.inl p)) = ENat.card {l : L // p ∈ l} :=
  ENat.card_congr (flagGraphNeighborInlEquiv p)

/-- The `ENat.card` of the neighbor set of `Sum.inr f` in `flagGraph P L` equals
`ENat.card {q : P // q ∈ f.1.2}`. -/
@[grind =] theorem enatCard_neighborSet_flagGraph_inr (f : Flag P L) :
    ENat.card ((flagGraph P L).neighborSet (.inr f)) = ENat.card {q : P // q ∈ f.1.2} :=
  ENat.card_congr (flagGraphNeighborInrEquiv f)

variable (P L) in
/-- Construct `SimpleGraph.LocallyFinite` on `flagGraph P L` from `Fintype` instances on all
incident point and line fibers. -/
@[instance_reducible]
noncomputable def locallyFiniteFlagGraph
    [∀ p : P, Fintype {l : L // p ∈ l}] [∀ l : L, Fintype {p : P // p ∈ l}] :
    (flagGraph P L).LocallyFinite
  | .inl p => Fintype.ofEquiv {l : L // p ∈ l} (flagGraphNeighborInlEquiv p).symm
  | .inr f => Fintype.ofEquiv {q : P // q ∈ f.1.2} (flagGraphNeighborInrEquiv f).symm

/-- When `Sum.inl p` has finitely many neighbors in `flagGraph P L`, its graph degree equals
`Configuration.lineCount L p`. -/
@[simp, grind =] theorem degree_flagGraph_inl (p : P)
    [Fintype ((flagGraph P L).neighborSet (.inl p))] :
    (flagGraph P L).degree (.inl p) = Configuration.lineCount L p := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_flagGraph_inl]

/-- When `Sum.inr f` has finitely many neighbors in `flagGraph P L`, its graph degree equals
`Configuration.pointCount P f.1.2`. -/
@[simp, grind =] theorem degree_flagGraph_inr (f : Flag P L)
    [Fintype ((flagGraph P L).neighborSet (.inr f))] :
    (flagGraph P L).degree (.inr f) = Configuration.pointCount P f.1.2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_flagGraph_inr]

/-- Since `f.1.1 ∈ f.1.2`, if `f.1.2` has finitely many points then
`1 ≤ Configuration.pointCount P f.1.2`. -/
theorem one_le_pointCount_of_flag (f : Flag P L) [Finite {q : P // q ∈ f.1.2}] :
    1 ≤ Configuration.pointCount P f.1.2 := by
  cases nonempty_fintype {q : P // q ∈ f.1.2}
  rw [Configuration.pointCount, Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨f.1.1, f.2⟩⟩

/-- When `flagGraph P L` is locally finite and `(P, L)` is `k`-symmetric, `flagGraph P L` is
`k`-regular. -/
theorem isRegularOfDegree_flagGraph_of_isSymmetricConfig [(flagGraph P L).LocallyFinite] {k : ℕ}
    [Configuration.IsSymmetricConfig P L k] : (flagGraph P L).IsRegularOfDegree k := by
  intro v
  rcases v with p | f
  · rw [degree_flagGraph_inl, Configuration.IsPointRegular.lineCount_eq (L := L) (r := k) p]
  · rw [degree_flagGraph_inr, Configuration.IsLineRegular.pointCount_eq (P := P) (k := k) f.1.2]

end NeighborhoodsAndDegree

section VertexCounts

/-- Equivalence between `Flag P L` and the disjoint union of point ranges over all lines. -/
def flagEquivSigmaLine (P L : Type*) [Membership P L] :
    Flag P L ≃ Σ l : L, {p : P // p ∈ l} where
  toFun f := ⟨f.1.2, ⟨f.1.1, f.2⟩⟩
  invFun x := ⟨(x.2.1, x.1), x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `flagEquivSigmaLine P L`. -/
@[simp, grind =] lemma flagEquivSigmaLine_apply {P L : Type*} [Membership P L]
    (f : Flag P L) :
    flagEquivSigmaLine P L f = ⟨f.1.2, ⟨f.1.1, f.2⟩⟩ := rfl

/-- Inverse evaluation of `flagEquivSigmaLine P L`. -/
@[simp, grind =] lemma flagEquivSigmaLine_symm_apply {P L : Type*} [Membership P L]
    (x : Σ l : L, {p : P // p ∈ l}) :
    (flagEquivSigmaLine P L).symm x = mkFlag x.2.1 x.1 x.2.2 := rfl

/-- Equivalence between `Flag P L` and the disjoint union of line pencils over all points. -/
def flagEquivSigmaPoint (P L : Type*) [Membership P L] :
    Flag P L ≃ Σ p : P, {l : L // p ∈ l} where
  toFun f := ⟨f.1.1, ⟨f.1.2, f.2⟩⟩
  invFun x := ⟨(x.1, x.2.1), x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `flagEquivSigmaPoint P L`. -/
@[simp, grind =] lemma flagEquivSigmaPoint_apply {P L : Type*} [Membership P L]
    (f : Flag P L) :
    flagEquivSigmaPoint P L f = ⟨f.1.1, ⟨f.1.2, f.2⟩⟩ := rfl

/-- Inverse evaluation of `flagEquivSigmaPoint P L`. -/
@[simp, grind =] lemma flagEquivSigmaPoint_symm_apply {P L : Type*} [Membership P L]
    (x : Σ p : P, {l : L // p ∈ l}) :
    (flagEquivSigmaPoint P L).symm x = mkFlag x.1 x.2.1 x.2.2 := rfl

/-- In a finite `k`-line-regular configuration `(P, L)`, the number of flags is `Nat.card L * k`. -/
theorem natCard_flag_of_isLineRegular {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {k : ℕ} [Configuration.IsLineRegular P L k] :
    Nat.card (Flag P L) = Nat.card L * k := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  rw [Nat.card_congr (flagEquivSigmaLine P L), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ l : L, Fintype.card {p : P // p ∈ l} = k := fun l ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact Configuration.IsLineRegular.pointCount_eq (P := P) (k := k) l
  simp [hfib]

/-- In a finite `r`-point-regular configuration `(P, L)`, the number of flags is
`Nat.card P * r`. -/
theorem natCard_flag_of_isPointRegular {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {r : ℕ} [Configuration.IsPointRegular P L r] :
    Nat.card (Flag P L) = Nat.card P * r := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  rw [Nat.card_congr (flagEquivSigmaPoint P L), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ p : P, Fintype.card {l : L // p ∈ l} = r := fun p ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact Configuration.IsPointRegular.lineCount_eq (L := L) (r := r) p
  simp [hfib]

/-- In a finite `k`-line-regular configuration `(P, L)`, `FlagVertex P L` has
`Nat.card P + Nat.card L * k` vertices. -/
theorem natCard_flagVertex_of_isLineRegular {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {k : ℕ} [Configuration.IsLineRegular P L k] :
    Nat.card (FlagVertex P L) = Nat.card P + Nat.card L * k := by
  classical
  cases nonempty_fintype P
  have : Finite (Flag P L) := Subtype.finite
  cases nonempty_fintype (Flag P L)
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, natCard_flag_of_isLineRegular (P := P) (L := L) (k := k)]

/-- The flag graph of a finite affine plane of order `q` has `q ^ 3 + 2 * q ^ 2` vertices
(`Nat.card`). -/
theorem natCard_flagVertex_affinePlane {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.AffinePlane P L] :
    Nat.card (FlagVertex P L) =
      Configuration.AffinePlane.order P L ^ 3 + 2 * Configuration.AffinePlane.order P L ^ 2 := by
  rw [natCard_flagVertex_of_isLineRegular (P := P) (L := L)
      (k := Configuration.AffinePlane.order P L),
    Configuration.AffinePlane.card_points_eq P L, Configuration.AffinePlane.card_lines_eq P L]
  ring

/-- `Fintype.card` version of `natCard_flagVertex_affinePlane`. -/
theorem fintypeCard_flagVertex_affinePlane {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [Fintype (FlagVertex P L)] [Configuration.AffinePlane P L] :
    Fintype.card (FlagVertex P L) =
      Configuration.AffinePlane.order P L ^ 3 + 2 * Configuration.AffinePlane.order P L ^ 2 :=
  Nat.card_eq_fintype_card.symm.trans natCard_flagVertex_affinePlane

/-- The flag graph of a finite projective plane of order `q` has `(q + 1) ^ 3 + 1` vertices
(`Nat.card`). -/
theorem natCard_flagVertex_projectivePlane {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [Configuration.ProjectivePlane P L] :
    Nat.card (FlagVertex P L) = (Configuration.ProjectivePlane.order P L + 1) ^ 3 + 1 := by
  cases nonempty_fintype P
  cases nonempty_fintype L
  rw [natCard_flagVertex_of_isLineRegular (P := P) (L := L)
      (k := Configuration.ProjectivePlane.order P L + 1),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Configuration.ProjectivePlane.card_points P L, Configuration.ProjectivePlane.card_lines P L]
  ring

/-- `Fintype.card` version of `natCard_flagVertex_projectivePlane`. -/
theorem fintypeCard_flagVertex_projectivePlane {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [Fintype (FlagVertex P L)] [Configuration.ProjectivePlane P L] :
    Fintype.card (FlagVertex P L) = (Configuration.ProjectivePlane.order P L + 1) ^ 3 + 1 :=
  Nat.card_eq_fintype_card.symm.trans natCard_flagVertex_projectivePlane

end VertexCounts

section LeviToFlagConnectivity

private lemma two_le_encard_neighborSet_of_isVertexConnected_two {V : Type*}
    {G : SimpleGraph V} (h : G.IsVertexConnected 2) (u : V) :
    2 ≤ (G.neighborSet u).encard := by
  by_contra! hlt
  obtain ⟨hcard, hconn, hcut⟩ := SimpleGraph.isVertexConnected_two_iff.mp h
  have hle1 : (G.neighborSet u).encard ≤ 1 := ENat.lt_two_iff.mp hlt
  have hsub : (G.neighborSet u).Subsingleton := Set.encard_le_one_iff_subsingleton.mp hle1
  rcases (G.neighborSet u).eq_empty_or_nonempty with hemp | ⟨s, hs⟩
  · obtain ⟨v, hv, -⟩ := ENat.exists_ne_ne_of_three_le hcard u u
    obtain ⟨w⟩ := hconn.preconnected u v
    cases w with
    | nil => exact hv rfl
    | cons hadj _ => exact Set.notMem_empty _ (by rwa [← hemp])
  · obtain ⟨v, hvu, hvs⟩ := ENat.exists_ne_ne_of_three_le hcard u s
    refine hcut s (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨u, v, hs.ne, hvs, hconn.preconnected u v, fun w ↦ ?_⟩)
    cases w with
    | nil => exact (hvu rfl).elim
    | @cons _ y _ huy rest =>
      have hys : y = s := hsub huy hs
      subst hys
      simp [rest.start_mem_support]

private lemma exists_liftWalk_of_leviGraph {P L : Type*} [Membership P L] :
    ∀ (n : ℕ) {p₁ p₂ : P} (w : (Configuration.leviGraph P L).Walk (.inl p₁) (.inl p₂)),
      w.length = n →
      ∃ q : (flagGraph P L).Walk (.inl p₁) (.inl p₂),
        (∀ a : P, .inl a ∈ q.support → .inl a ∈ w.support) ∧
        (∀ f : Flag P L, .inr f ∈ q.support → .inr f.1.2 ∈ w.support) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p₁ p₂ w hwlen
    cases w with
    | nil =>
      refine ⟨.nil, ?_, ?_⟩
      · intro a ha; simpa using ha
      · intro f hf; simp at hf
    | @cons _ v _ h₁ w₁ =>
      cases v with
      | inl _ => exact False.elim h₁
      | inr l =>
        cases w₁ with
        | @cons _ u _ h₂ w₂ =>
          cases u with
          | inr _ => exact False.elim h₂
          | inl p' =>
            have hlt : w₂.length < n := by
              rw [← hwlen, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
              omega
            obtain ⟨q₂, hq₂_inl, hq₂_inr⟩ := ih w₂.length hlt w₂ rfl
            have hw₂_sub : ∀ x, x ∈ w₂.support →
                x ∈ (SimpleGraph.Walk.cons h₁ (.cons h₂ w₂)).support :=
              fun x hx ↦ by simp [hx]
            by_cases hp : p₁ = p'
            · subst hp
              exact ⟨q₂, fun a ha ↦ hw₂_sub _ (hq₂_inl a ha),
                fun f hf ↦ hw₂_sub _ (hq₂_inr f hf)⟩
            · let f₁ : Flag P L := mkFlag p₁ l h₁
              let f₂ : Flag P L := mkFlag p' l h₂
              have ha₁ : (flagGraph P L).Adj (.inl p₁) (.inr f₁) := rfl
              have ha₂ : (flagGraph P L).Adj (.inr f₁) (.inr f₂) := ⟨rfl, hp⟩
              have ha₃ : (flagGraph P L).Adj (.inr f₂) (.inl p') := rfl
              refine ⟨.cons ha₁ (.cons ha₂ (.cons ha₃ q₂)), fun a ha ↦ ?_, fun f hf ↦ ?_⟩
              · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Sum.inl.injEq,
                  reduceCtorEq, false_or] at ha
                rcases ha with rfl | ha'
                · exact SimpleGraph.Walk.start_mem_support _
                · exact hw₂_sub _ (hq₂_inl a ha')
              · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, reduceCtorEq,
                  Sum.inr.injEq, false_or] at hf
                rcases hf with rfl | rfl | hf'
                · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                  exact .inr (.inl rfl)
                · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                  exact .inr (.inl rfl)
                · exact hw₂_sub _ (hq₂_inr f hf')

/-- If the Levi incidence graph `Configuration.leviGraph P L` is 2-vertex-connected, then the flag
graph `flagGraph P L` is also 2-vertex-connected (with no finiteness assumption). -/
theorem isVertexConnected_two_flagGraph_of_leviGraph {P L : Type*} [Membership P L]
    (h : (Configuration.leviGraph P L).IsVertexConnected 2) :
    (flagGraph P L).IsVertexConnected 2 := by
  classical
  obtain ⟨hcard_levi, hconn_levi, hcut_levi⟩ := SimpleGraph.isVertexConnected_two_iff.mp h
  have hdeg : ∀ u : P ⊕ L, 2 ≤ ((Configuration.leviGraph P L).neighborSet u).encard :=
    two_le_encard_neighborSet_of_isVertexConnected_two h
  have hline_nonempty : ∀ l : L, ∃ p : P, p ∈ l := fun l ↦ by
    obtain ⟨u, hu⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by decide) (hdeg (.inr l)))
    rcases u with p | _
    · exact ⟨p, hu⟩
    · exact False.elim hu
  have hcard : 3 ≤ ENat.card (FlagVertex P L) := by
    let φ : P ⊕ L → FlagVertex P L
      | .inl p => .inl p
      | .inr l => .inr (mkFlag (hline_nonempty l).choose l (hline_nonempty l).choose_spec)
    have hinj : Function.Injective φ := fun u v huv ↦ by
      rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
      · exact congrArg Sum.inl (Sum.inl.inj huv)
      · exact (Sum.inl_ne_inr huv).elim
      · exact (Sum.inr_ne_inl huv).elim
      · exact congrArg Sum.inr (congrArg (fun f : Flag P L ↦ f.1.2) (Sum.inr.inj huv))
    exact hcard_levi.trans (ENat.card_le_card_of_injective hinj)
  have hconn : (flagGraph P L).Connected := by
    refine (SimpleGraph.connected_iff (flagGraph P L)).mpr ⟨fun u v ↦ ?_,
      (ENat.one_le_card_iff_nonempty _).1 (le_trans (by decide) hcard)⟩
    have hto_inl : ∀ w : FlagVertex P L, ∃ p : P, (flagGraph P L).Reachable w (.inl p) := by
      intro w
      rcases w with p | f
      · exact ⟨p, .refl _⟩
      · exact ⟨f.1.1, (flagGraph_adj_inr_inl.mpr rfl).toWalk.reachable⟩
    obtain ⟨p₁, hp₁⟩ := hto_inl u
    obtain ⟨p₂, hp₂⟩ := hto_inl v
    obtain ⟨w⟩ := hconn_levi.preconnected (.inl p₁) (.inl p₂)
    obtain ⟨q, -⟩ := exists_liftWalk_of_leviGraph w.length w rfl
    exact (hp₁.trans q.reachable).trans hp₂.symm
  refine SimpleGraph.isVertexConnected_two_iff.mpr ⟨hcard, hconn, fun x hx ↦ ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hx
  obtain ⟨a, b, hax, hbx, -, hall⟩ := hx
  have hstep : ∀ c : FlagVertex P L, c ≠ x →
      ∃ p : P, (.inl p : FlagVertex P L) ≠ x ∧
        ∃ qc : (flagGraph P L).Walk c (.inl p), x ∉ qc.support := by
    intro c hcx
    rcases c with p | f
    · exact ⟨p, hcx, .nil, by simp [hcx.symm]⟩
    · by_cases hxp : (.inl f.1.1 : FlagVertex P L) = x
      · have hne_card : 2 ≤ ENat.card {p : P // p ∈ f.1.2} := by
          rw [← Configuration.enatCard_neighborSet_leviGraph_inr, ENat.card_coe_set_eq]
          exact hdeg (.inr f.1.2)
        have hnt : Nontrivial {p : P // p ∈ f.1.2} :=
          (ENat.one_lt_card_iff_nontrivial _).1 (lt_of_lt_of_le (by decide) hne_card)
        obtain ⟨⟨p', hp'⟩, hne'⟩ := exists_ne (⟨f.1.1, f.2⟩ : {p : P // p ∈ f.1.2})
        have hp'ne : f.1.1 ≠ p' := fun e ↦ hne' (Subtype.ext e.symm)
        let f' : Flag P L := mkFlag p' f.1.2 hp'
        have hadj₁ : (flagGraph P L).Adj (.inr f) (.inr f') := ⟨rfl, hp'ne⟩
        have hadj₂ : (flagGraph P L).Adj (.inr f') (.inl p') := rfl
        have hpx : (.inl p' : FlagVertex P L) ≠ x := fun e ↦
          hp'ne (Sum.inl.inj (hxp.trans e.symm))
        refine ⟨p', hpx, .cons hadj₁ (.cons hadj₂ .nil), fun hmem ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · exact hcx h1.symm
        · exact Sum.inl_ne_inr (hxp.trans h2)
        · exact hpx h3.symm
      · exact ⟨f.1.1, hxp, (flagGraph_adj_inr_inl.mpr rfl).toWalk, fun hmem ↦ by
          simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact hmem.elim (fun h1 ↦ hcx h1.symm) (fun h2 ↦ hxp h2.symm)⟩
  obtain ⟨p₁, hp₁x, qa, hqa⟩ := hstep a hax
  obtain ⟨p₂, hp₂x, qb, hqb⟩ := hstep b hbx
  have hmid : ∃ qm : (flagGraph P L).Walk (.inl p₁) (.inl p₂), x ∉ qm.support := by
    rcases x with q₀ | f₀
    · have hp₁q : (.inl p₁ : P ⊕ L) ≠ .inl q₀ := fun e ↦ hp₁x (congrArg Sum.inl (Sum.inl.inj e))
      have hp₂q : (.inl p₂ : P ⊕ L) ≠ .inl q₀ := fun e ↦ hp₂x (congrArg Sum.inl (Sum.inl.inj e))
      obtain ⟨w, hw⟩ :=
        (hconn_levi.preconnected (.inl p₁) (.inl p₂)).exists_walk_notMem_support_of_not_isCutVertex
          (hcut_levi (.inl q₀)) hp₁q hp₂q
      obtain ⟨qm, hq_inl, -⟩ := exists_liftWalk_of_leviGraph w.length w rfl
      exact ⟨qm, fun hmem ↦ hw (hq_inl q₀ hmem)⟩
    · obtain ⟨w, hw⟩ :=
        (hconn_levi.preconnected (.inl p₁) (.inl p₂)).exists_walk_notMem_support_of_not_isCutVertex
          (hcut_levi (.inr f₀.1.2)) (by simp) (by simp)
      obtain ⟨qm, -, hq_inr⟩ := exists_liftWalk_of_leviGraph w.length w rfl
      exact ⟨qm, fun hmem ↦ hw (hq_inr f₀ hmem)⟩
  obtain ⟨qm, hqm⟩ := hmid
  have hmem := hall ((qa.append qm).append qb.reverse)
  simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact hqa h1
  · exact hqm h2
  · exact hqb h3

end LeviToFlagConnectivity

section PlaneConnectivity

private lemma isVertexConnected_two_leviGraph_of_properties {P L : Type*} [Membership P L]
    [Configuration.Nondegenerate P L]
    (hjoin : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l)
    (hline : ∀ l : L, ∃ x y : P, x ≠ y ∧ x ∈ l ∧ y ∈ l)
    (h3 : ∃ p₁ p₂ p₃ : P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) :
    (Configuration.leviGraph P L).IsVertexConnected 2 := by
  obtain ⟨p₀₁, p₀₂, p₀₃, h₀₁₂, h₀₁₃, h₀₂₃⟩ := h3
  have hnt : Nontrivial P := ⟨⟨p₀₁, p₀₂, h₀₁₂⟩⟩
  have hcard : 3 ≤ ENat.card (P ⊕ L) :=
    ENat.three_le_card_iff.mpr ⟨.inl p₀₁, .inl p₀₂, .inl p₀₃,
      Sum.inl_injective.ne h₀₁₂, Sum.inl_injective.ne h₀₁₃, Sum.inl_injective.ne h₀₂₃⟩
  have hconn : (Configuration.leviGraph P L).Connected := by
    refine (SimpleGraph.connected_iff (Configuration.leviGraph P L)).mpr ⟨fun u v ↦ ?_, ⟨.inl p₀₁⟩⟩
    have hto_inl : ∀ w : P ⊕ L, ∃ p : P, (Configuration.leviGraph P L).Reachable w (.inl p) := by
      intro w
      rcases w with p | l
      · exact ⟨p, .refl _⟩
      · obtain ⟨x, _, _, hx, -⟩ := hline l
        exact ⟨x, (Configuration.leviGraph_adj_inr_inl.mpr hx).toWalk.reachable⟩
    obtain ⟨p₁, hp₁⟩ := hto_inl u
    obtain ⟨p₂, hp₂⟩ := hto_inl v
    have hmid : (Configuration.leviGraph P L).Reachable (.inl p₁) (.inl p₂) := by
      rcases eq_or_ne p₁ p₂ with rfl | hne
      · exact .refl _
      · obtain ⟨l, hl₁, hl₂⟩ := hjoin hne
        exact (Configuration.leviGraph_adj_inl_inr.mpr hl₁).toWalk.reachable.trans
          (Configuration.leviGraph_adj_inr_inl.mpr hl₂).toWalk.reachable
    exact (hp₁.trans hmid).trans hp₂.symm
  refine SimpleGraph.isVertexConnected_two_iff.mpr ⟨hcard, hconn, fun z hz ↦ ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hz
  obtain ⟨u, v, huz, hvz, -, hall⟩ := hz
  rcases z with q | l₀
  · have hto_inr : ∀ w : P ⊕ L, w ≠ .inl q →
        ∃ l : L, ∃ ww : (Configuration.leviGraph P L).Walk w (.inr l), .inl q ∉ ww.support := by
      intro w hwq
      rcases w with p | l
      · obtain ⟨p', hp'⟩ := exists_ne p
        obtain ⟨l, hpl, -⟩ := hjoin hp'.symm
        refine ⟨l, (Configuration.leviGraph_adj_inl_inr.mpr hpl).toWalk, fun hmem ↦ ?_⟩
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hmem.elim (fun h1 ↦ hwq h1.symm) (fun h2 ↦ Sum.inl_ne_inr h2)
      · exact ⟨l, .nil, by simp⟩
    obtain ⟨l₁, wu, hwu⟩ := hto_inr u huz
    obtain ⟨l₂, wv, hwv⟩ := hto_inr v hvz
    have hmid : ∃ wm : (Configuration.leviGraph P L).Walk (.inr l₁) (.inr l₂),
        .inl q ∉ wm.support := by
      by_cases hl : l₁ = l₂
      · subst hl; exact ⟨.nil, by simp⟩
      · by_cases hinter : ∃ x : P, x ≠ q ∧ x ∈ l₁ ∧ x ∈ l₂
        · obtain ⟨x, hxq, hx₁, hx₂⟩ := hinter
          refine ⟨.cons (Configuration.leviGraph_adj_inr_inl.mpr hx₁)
            (.cons (Configuration.leviGraph_adj_inl_inr.mpr hx₂) .nil), fun hmem ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2 | h3
          · exact Sum.inl_ne_inr h1
          · exact hxq (Sum.inl.inj h2.symm)
          · exact Sum.inl_ne_inr h3
        · push Not at hinter
          have pick_ne : ∀ l : L, ∃ a : P, a ≠ q ∧ a ∈ l := fun l ↦ by
            obtain ⟨x, y, hxy, hx, hy⟩ := hline l
            by_cases hxq : x = q
            · exact ⟨y, fun e ↦ hxy (hxq.trans e.symm), hy⟩
            · exact ⟨x, hxq, hx⟩
          obtain ⟨a, haq, hal₁⟩ := pick_ne l₁
          obtain ⟨b, hbq, hbl₂⟩ := pick_ne l₂
          have hab : a ≠ b := fun e ↦ hinter a haq hal₁ (e ▸ hbl₂)
          obtain ⟨m, ham, hbm⟩ := hjoin hab
          refine ⟨.cons (Configuration.leviGraph_adj_inr_inl.mpr hal₁)
            (.cons (Configuration.leviGraph_adj_inl_inr.mpr ham)
              (.cons (Configuration.leviGraph_adj_inr_inl.mpr hbm)
                (.cons (Configuration.leviGraph_adj_inl_inr.mpr hbl₂) .nil))), fun hmem ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2 | h3 | h4 | h5
          · exact Sum.inl_ne_inr h1
          · exact haq (Sum.inl.inj h2.symm)
          · exact Sum.inl_ne_inr h3
          · exact hbq (Sum.inl.inj h4.symm)
          · exact Sum.inl_ne_inr h5
    obtain ⟨wm, hwm⟩ := hmid
    have hmem := hall ((wu.append wm).append wv.reverse)
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hwu h1
    · exact hwm h2
    · exact hwv h3
  · have hto_inl : ∀ w : P ⊕ L, w ≠ .inr l₀ →
        ∃ p : P, ∃ ww : (Configuration.leviGraph P L).Walk w (.inl p), .inr l₀ ∉ ww.support := by
      intro w hwl
      rcases w with p | l
      · exact ⟨p, .nil, by simp⟩
      · obtain ⟨p, _, _, hp, -⟩ := hline l
        refine ⟨p, (Configuration.leviGraph_adj_inr_inl.mpr hp).toWalk, fun hmem ↦ ?_⟩
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hmem.elim (fun h1 ↦ hwl h1.symm) (fun h2 ↦ Sum.inr_ne_inl h2)
    obtain ⟨p₁, wu, hwu⟩ := hto_inl u huz
    obtain ⟨p₂, wv, hwv⟩ := hto_inl v hvz
    have hmid : ∃ wm : (Configuration.leviGraph P L).Walk (.inl p₁) (.inl p₂),
        .inr l₀ ∉ wm.support := by
      by_cases hp : p₁ = p₂
      · subst hp; exact ⟨.nil, by simp⟩
      · obtain ⟨m, hp₁m, hp₂m⟩ := hjoin hp
        by_cases hm : m = l₀
        · subst hm
          obtain ⟨p₃, hp₃⟩ := Configuration.Nondegenerate.exists_point (P := P) m
          have hp₁₃ : p₁ ≠ p₃ := ne_of_mem_of_not_mem hp₁m hp₃
          have hp₃₂ : p₃ ≠ p₂ := (ne_of_mem_of_not_mem hp₂m hp₃).symm
          obtain ⟨m₁, h₁₁, h₁₃⟩ := hjoin hp₁₃
          obtain ⟨m₂, h₂₃, h₂₂⟩ := hjoin hp₃₂
          have hm₁ : m₁ ≠ m := fun e ↦ hp₃ (e ▸ h₁₃)
          have hm₂ : m₂ ≠ m := fun e ↦ hp₃ (e ▸ h₂₃)
          refine ⟨.cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₁)
            (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₁₃)
              (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₂₃)
                (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₂) .nil))), fun hmem ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2 | h3 | h4 | h5
          · exact Sum.inr_ne_inl h1
          · exact hm₁ (Sum.inr.inj h2.symm)
          · exact Sum.inr_ne_inl h3
          · exact hm₂ (Sum.inr.inj h4.symm)
          · exact Sum.inr_ne_inl h5
        · refine ⟨.cons (Configuration.leviGraph_adj_inl_inr.mpr hp₁m)
            (.cons (Configuration.leviGraph_adj_inr_inl.mpr hp₂m) .nil), fun hmem ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2 | h3
          · exact Sum.inr_ne_inl h1
          · exact hm (Sum.inr.inj h2.symm)
          · exact Sum.inr_ne_inl h3
    obtain ⟨wm, hwm⟩ := hmid
    have hmem := hall ((wu.append wm).append wv.reverse)
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hwu h1
    · exact hwm h2
    · exact hwv h3

/-- The Levi incidence graph of any (finite or infinite) affine plane is 2-vertex-connected. -/
theorem isVertexConnected_two_leviGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] : (Configuration.leviGraph P L).IsVertexConnected 2 := by
  obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, -⟩ := Configuration.AffinePlane.exists_noncollinear (P := P)
    (L := L)
  exact isVertexConnected_two_leviGraph_of_properties
    (fun hne ↦ (Configuration.AffinePlane.existsUnique_line (L := L) hne).exists)
    Configuration.AffinePlane.exists_pair_mem_line ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃⟩

/-- The flag graph of any (finite or infinite) affine plane is 2-vertex-connected. -/
theorem isVertexConnected_two_flagGraph_affinePlane {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] : (flagGraph P L).IsVertexConnected 2 :=
  isVertexConnected_two_flagGraph_of_leviGraph isVertexConnected_two_leviGraph_affinePlane

/-- The Levi incidence graph of any (finite or infinite) projective plane is 2-vertex-connected. -/
theorem isVertexConnected_two_leviGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : (Configuration.leviGraph P L).IsVertexConnected 2 := by
  obtain ⟨p₁, p₂, p₃, _, l₂, l₃, h₁₂, h₁₃, _, h₂₂, h₂₃, _, h₃₂, h₃₃⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  exact isVertexConnected_two_leviGraph_of_properties
    (fun hne ↦ ⟨Configuration.HasLines.mkLine hne, Configuration.HasLines.mkLine_ax hne⟩)
    (fun l ↦ by
      obtain ⟨x, y, _, hxy, -, -, hx, hy, -⟩ :=
        Configuration.ProjectivePlane.exists_three_points_mem (P := P) l
      exact ⟨x, y, hxy, hx, hy⟩)
    ⟨p₁, p₂, p₃, (ne_of_mem_of_not_mem h₂₂ h₁₂).symm,
      (ne_of_mem_of_not_mem h₃₂ h₁₂).symm, ne_of_mem_of_not_mem h₂₃ h₃₃⟩

/-- The flag graph of any (finite or infinite) projective plane is 2-vertex-connected. -/
theorem isVertexConnected_two_flagGraph_projectivePlane {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] : (flagGraph P L).IsVertexConnected 2 :=
  isVertexConnected_two_flagGraph_of_leviGraph isVertexConnected_two_leviGraph_projectivePlane

end PlaneConnectivity

section BenchmarkExamples

/-- The flag graph of the order-`2` affine plane `(ZMod 2 × ZMod 2, AffinePlaneLine (ZMod 2))`
has `16` vertices and is 2-vertex-connected. -/
theorem zmodTwoAffine_flagGraph_card_and_isVertexConnected :
    Nat.card (FlagVertex (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))) = 16 ∧
      (flagGraph (ZMod 2 × ZMod 2)
        (Configuration.AffinePlaneLine (ZMod 2))).IsVertexConnected 2 := by
  have hfin : Finite (Configuration.AffinePlaneLine (ZMod 2)) :=
    Nat.finite_of_card_ne_zero (by rw [Configuration.card_lines_coord_zmodTwo]; decide)
  have hcard :
      Nat.card (FlagVertex (ZMod 2 × ZMod 2) (Configuration.AffinePlaneLine (ZMod 2))) = 16 := by
    rw [natCard_flagVertex_affinePlane, Configuration.affineOrder_coord_zmodTwo]
    norm_num
  exact ⟨hcard, isVertexConnected_two_flagGraph_affinePlane⟩

/-- The flag graph of the Fano plane `(ZMod 7, Configuration.FanoCyclicLine)` (`PG(2, 2)`) has
`28` vertices, is `3`-regular, and is 2-vertex-connected. -/
theorem fanoCyclic_flagGraph_card_regular_and_isVertexConnected :
    Fintype.card (FlagVertex (ZMod 7) Configuration.FanoCyclicLine) = 28 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsRegularOfDegree 3 ∧
      (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsVertexConnected 2 := by
  have hcard : Fintype.card (FlagVertex (ZMod 7) Configuration.FanoCyclicLine) = 28 := by
    rw [fintypeCard_flagVertex_projectivePlane, Configuration.order_fanoCyclic]
    norm_num
  have hreg : (flagGraph (ZMod 7) Configuration.FanoCyclicLine).IsRegularOfDegree 3 :=
    isRegularOfDegree_flagGraph_of_isSymmetricConfig
  exact ⟨hcard, hreg, isVertexConnected_two_flagGraph_projectivePlane⟩

end BenchmarkExamples

end Papers.arxiv_2208_06324

end
