/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v2, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05557.Defs
public import Papers.arxiv_2202_05557.RamseyBound
import Mathlib.Data.Finset.Sort

/-!
# Templates, Template Sequences, and 1-Nice through 5-Nice Reductions

This module defines `(w, t)`-templates, `(w, t)`-template sequences, their support and restriction
API, the hierarchy of niceness predicates `Is1Nice` through `Is8Nice`, and establishes the first
five structural and chromatic-number reductions (`oneNiceProp`, `twoNice`, `threeNice`,
`fourNice`, and `fiveNice`) for the formalization of Alex Scott and Paul Seymour, *Polynomial
bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite graph*
(`arXiv:2202.05557v2`, `main.tex`). All proofs rely exclusively on
standard Lean axioms.

## Main declarations

- **Templates and template sequences**:
  `card_neighbors_add_nonneighbors_eq_of_not_mem_core`, `Template`, `TemplateSeq`,
  `TemplateSeq.vertexSet`, `TemplateSeq.mem_vertexSet`, `TemplateSeq.coe_vertexSet`,
  `TemplateSeq.verts_subset_vertexSet`, `TemplateSeq.coreVerts_subset_vertexSet`,
  `TemplateSeq.eq_of_mem_verts`, `TemplateSeq.not_mem_verts_of_ne`,
  `TemplateSeq.not_mem_coreVerts_of_ne`, `TemplateSeq.support`, `TemplateSeq.chromaticNumber`,
  `TemplateSeq.restrict`, `TemplateSeq.colorable_of_cover_restrict`.
- **Niceness hierarchy and restriction preservation**:
  `TemplateSeq.Is1Nice` through `TemplateSeq.Is8Nice`, their `_def`/`_iff` characterizations,
  downward projections, and `Is1Nice.restrict` through `Is8Nice.restrict`.
- **Reductions for 1-nice through 5-nice template sequences**:
  `oneNiceProp`, `twoNice`, `threeNice`, `threeNice_chromaticNumber`, `fourNice`, `fiveNice`,
  `fiveNice_chromaticNumber`.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- Templates, template sequences, and 1-nice through 8-nice predicates.
- : `oneNiceProp`.
- : `twoNice`.
- : `threeNice`, `threeNice_chromaticNumber`.
- : `fourNice`.
- : `fiveNice`, `fiveNice_chromaticNumber`.

## Formalization notes

In the proof of , the source writes $\omega(G) \le dt$ (whereas $\tau_{d+1}(G) < t$
yields $\omega(G) < (d + 1)t$) and does not explicitly separate the at most $s - 1$ indices where
$v$ has at least $s^3 t^{s-1}$ neighbors in some part of $C_i$. The proof of `fourNice` resolves
both slips using `exists_indepSet_subset_of_cliqueFree_succ_mul` from `RamseyBound.lean`.
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

/-! ### 1. Templates and Template Sequences -/

section Templates

private lemma ncard_mem_and_eq_card_filter {α : Type*} (A : Finset α) (p : α → Prop)
    [DecidablePred p] :
    ({u : α | u ∈ A ∧ p u} : Set α).ncard = (A.filter p).card := by
  have h : ({u : α | u ∈ A ∧ p u} : Set α) = ((A.filter p : Finset α) : Set α) := by
    ext u
    simp
  rw [h, Set.ncard_coe_finset]

private lemma ncard_coe_and_eq_card_filter {α : Type*} (A : Finset α) (p : α → Prop)
    [DecidablePred p] :
    {u ∈ (A : Set α) | p u}.ncard = (A.filter p).card := by
  have h : {u ∈ (A : Set α) | p u} = ((A.filter p : Finset α) : Set α) := by
    ext u
    simp
  rw [h, Set.ncard_coe_finset]

/-- For a part `A` of a complete equipartite subgraph `C` with part size `w` and a vertex
`v ∉ C.verts`, the neighbor and non-neighbor counts of `v` in `A` sum to `w`. -/
lemma card_neighbors_add_nonneighbors_eq_of_not_mem_core {V : Type*}
    {G : SimpleGraph V} {d w : ℕ}
    {C : G.CompleteEquipartiteSubgraph d w} {A : Finset V} (hA : A ∈ C.parts)
    {v : V} (hv : v ∉ C.verts) :
    ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard +
      ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard = w := by
  classical
  rw [ncard_mem_and_eq_card_filter, ncard_mem_and_eq_card_filter]
  have hfilt : A.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u) = A.filter (fun u ↦ ¬ G.Adj v u) := by
    refine Finset.filter_congr fun u hu ↦ ?_
    have huv : u ≠ v := fun heq ↦ hv (C.mem_verts.mpr ⟨A, hA, heq ▸ hu⟩)
    simp [huv]
  have hdisj : Disjoint (A.filter (G.Adj v)) (A.filter (fun u ↦ ¬ G.Adj v u)) :=
    Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
  have hunion : A.filter (G.Adj v) ∪ A.filter (fun u ↦ ¬ G.Adj v u) = A := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [hfilt, ← Finset.card_union_of_disjoint hdisj, hunion, C.card_mem_parts hA]

/-- A `(w, t)`-template in `G` (for fixed parameters `s, d`) consists of a stable `(w, d)`-core
`core` and a vertex finset `verts ⊇ core.verts` such that every vertex in `verts \ core.verts`
has at least `s * t ^ (s - 1)` neighbors in some part of `core` and at least `w / t` non-neighbors
in some part of `core`. -/
structure Template {V : Type*} (G : SimpleGraph V) (s d w t : ℕ) where
  /-- The underlying complete equipartite subgraph with `d` parts of size `w`. -/
  core : G.CompleteEquipartiteSubgraph d w
  /-- Stability witness: every part of `core` is an independent set in `G`. -/
  isStable : IsStableCore G w d core
  /-- The vertex finset of the template. -/
  verts : Finset V
  /-- Containment of the core vertex set inside `verts`. -/
  core_subset : core.verts ⊆ verts
  /-- Every non-core vertex in `verts` has at least `s * t ^ (s - 1)` neighbors in some part. -/
  many_neighbors : ∀ v ∈ verts, v ∉ core.verts →
    ∃ A ∈ core.parts, s * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard
  /-- Every non-core vertex in `verts` has at least `w / t` non-neighbors in some part. -/
  many_nonneighbors : ∀ v ∈ verts, v ∉ core.verts →
    ∃ A ∈ core.parts, w / t ≤ ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard

/-- A `(w, t)`-template sequence in `G` indexed by a finite set of integers `indices`. -/
structure TemplateSeq {V : Type*} (G : SimpleGraph V) (s d w t : ℕ) where
  /-- The finite index set of integers. -/
  indices : Finset ℤ
  /-- The template associated to each integer index. -/
  tpl : ℤ → Template G s d w t
  /-- The template vertex sets indexed by `indices` are pairwise disjoint. -/
  pairwiseDisjoint : (indices : Set ℤ).PairwiseDisjoint (fun i ↦ (tpl i).verts)
  /-- Ordering condition: for `i < j` in `indices`, every vertex of `(tpl j).verts` fails either
  the neighbor threshold or the non-neighbor threshold with respect to `(tpl i).core`. -/
  ordered : ∀ i ∈ indices, ∀ j ∈ indices, i < j → ∀ v ∈ (tpl j).verts,
    (∀ A ∈ (tpl i).core.parts,
      ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s * t ^ (s - 1)) ∨
    (∀ A ∈ (tpl i).core.parts,
      ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard < w / t)

variable {V : Type*} {G : SimpleGraph V} {s d w t : ℕ}

/-- The vertex set of a template sequence `S`, namely the union of `(S.tpl i).verts` over
`i ∈ S.indices`. -/
noncomputable def TemplateSeq.vertexSet (S : TemplateSeq G s d w t) : Finset V := by
  classical exact S.indices.biUnion (fun i ↦ (S.tpl i).verts)

/-- Membership characterization for `TemplateSeq.vertexSet`. -/
@[simp, grind =]
lemma TemplateSeq.mem_vertexSet {S : TemplateSeq G s d w t} {v : V} :
    v ∈ S.vertexSet ↔ ∃ i ∈ S.indices, v ∈ (S.tpl i).verts := by
  classical
  simp [TemplateSeq.vertexSet]

/-- Set-coercion expansion of `TemplateSeq.vertexSet`. -/
lemma TemplateSeq.coe_vertexSet (S : TemplateSeq G s d w t) :
    (S.vertexSet : Set V) = ⋃ i ∈ S.indices, ((S.tpl i).verts : Set V) := by
  ext v
  simp [TemplateSeq.mem_vertexSet]

/-- Each template's vertex set is a subset of the sequence vertex set. -/
lemma TemplateSeq.verts_subset_vertexSet {S : TemplateSeq G s d w t} {i : ℤ}
    (hi : i ∈ S.indices) : (S.tpl i).verts ⊆ S.vertexSet :=
  fun _ hv ↦ TemplateSeq.mem_vertexSet.mpr ⟨i, hi, hv⟩

/-- Each template's core vertex set is a subset of the sequence vertex set. -/
lemma TemplateSeq.coreVerts_subset_vertexSet {S : TemplateSeq G s d w t} {i : ℤ}
    (hi : i ∈ S.indices) : (S.tpl i).core.verts ⊆ S.vertexSet :=
  (S.tpl i).core_subset.trans (S.verts_subset_vertexSet hi)

/-- A vertex cannot belong to two templates at distinct indices of a template sequence. -/
lemma TemplateSeq.eq_of_mem_verts {S : TemplateSeq G s d w t} {i j : ℤ}
    (hi : i ∈ S.indices) (hj : j ∈ S.indices) {v : V}
    (hvi : v ∈ (S.tpl i).verts) (hvj : v ∈ (S.tpl j).verts) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (S.pairwiseDisjoint hi hj hne) hvi hvj

/-- A vertex in `(S.tpl j).verts` does not belong to `(S.tpl i).verts` when `i ≠ j`. -/
lemma TemplateSeq.not_mem_verts_of_ne {S : TemplateSeq G s d w t} {i j : ℤ}
    (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hne : i ≠ j) {v : V}
    (hvj : v ∈ (S.tpl j).verts) : v ∉ (S.tpl i).verts :=
  fun hvi ↦ hne (S.eq_of_mem_verts hi hj hvi hvj)

/-- A vertex in `(S.tpl j).verts` does not belong to `(S.tpl i).core.verts` when `i ≠ j`. -/
lemma TemplateSeq.not_mem_coreVerts_of_ne {S : TemplateSeq G s d w t} {i j : ℤ}
    (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hne : i ≠ j) {v : V}
    (hvj : v ∈ (S.tpl j).verts) : v ∉ (S.tpl i).core.verts :=
  fun hvcore ↦ S.not_mem_verts_of_ne hi hj hne hvj ((S.tpl i).core_subset hvcore)

/-- The support of a template sequence `S`: the subgraph of `G` induced on `S.vertexSet`. -/
noncomputable def TemplateSeq.support (S : TemplateSeq G s d w t) :
    SimpleGraph (S.vertexSet : Set V) :=
  G.induce (S.vertexSet : Set V)

/-- Definitional expansion of `TemplateSeq.support`. -/
lemma TemplateSeq.support_def (S : TemplateSeq G s d w t) :
    S.support = G.induce (S.vertexSet : Set V) := by rfl

/-- The chromatic number of a template sequence `S`, defined as that of its support. -/
noncomputable def TemplateSeq.chromaticNumber (S : TemplateSeq G s d w t) : ℕ∞ :=
  S.support.chromaticNumber

/-- Definitional expansion of `TemplateSeq.chromaticNumber`. -/
lemma TemplateSeq.chromaticNumber_def (S : TemplateSeq G s d w t) :
    S.chromaticNumber = S.support.chromaticNumber := by rfl

/-- A template sequence has chromatic number at most `k` iff its support is `k`-colorable. -/
lemma TemplateSeq.chromaticNumber_le_iff_colorable (S : TemplateSeq G s d w t) (k : ℕ) :
    S.chromaticNumber ≤ k ↔ S.support.Colorable k := by
  rw [TemplateSeq.chromaticNumber_def, SimpleGraph.chromaticNumber_le_iff_colorable]

/-- Restrict a template sequence `S` to a subset `J ⊆ S.indices`, preserving `S.tpl`. -/
def TemplateSeq.restrict (S : TemplateSeq G s d w t) {J : Finset ℤ} (hJ : J ⊆ S.indices) :
    TemplateSeq G s d w t where
  indices := J
  tpl := S.tpl
  pairwiseDisjoint := S.pairwiseDisjoint.subset (Finset.coe_subset.mpr hJ)
  ordered := fun i hi j hj hij v hv ↦ S.ordered i (hJ hi) j (hJ hj) hij v hv

/-- The index set of `S.restrict hJ` is `J`. -/
@[simp]
lemma TemplateSeq.restrict_indices (S : TemplateSeq G s d w t) {J : Finset ℤ}
    (hJ : J ⊆ S.indices) : (S.restrict hJ).indices = J := by rfl

/-- The template family of `S.restrict hJ` is `S.tpl`. -/
@[simp]
lemma TemplateSeq.restrict_tpl (S : TemplateSeq G s d w t) {J : Finset ℤ}
    (hJ : J ⊆ S.indices) : (S.restrict hJ).tpl = S.tpl := by rfl

/-- Restricting a template sequence yields a subset of the original vertex set. -/
lemma TemplateSeq.vertexSet_restrict_subset (S : TemplateSeq G s d w t) {J : Finset ℤ}
    (hJ : J ⊆ S.indices) : (S.restrict hJ).vertexSet ⊆ S.vertexSet := by
  intro v hv
  obtain ⟨i, hi, hvi⟩ := TemplateSeq.mem_vertexSet.mp hv
  exact TemplateSeq.mem_vertexSet.mpr ⟨i, hJ hi, hvi⟩

/-- If `S.indices` is covered by `m` subsets `J c ⊆ S.indices` whose restricted template sequences
are each `k`-colorable, then `S.support` is `(m * k)`-colorable. -/
theorem TemplateSeq.colorable_of_cover_restrict (S : TemplateSeq G s d w t) {m k : ℕ}
    {J : Fin m → Finset ℤ} (hJ : ∀ c, J c ⊆ S.indices)
    (hcov : ∀ i ∈ S.indices, ∃ c, i ∈ J c)
    (hcol : ∀ c, (S.restrict (hJ c)).support.Colorable k) :
    S.support.Colorable (m * k) := by
  have hsub : (S.vertexSet : Set V) ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin m)), ((S.restrict (hJ c)).vertexSet : Set V) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := TemplateSeq.mem_vertexSet.mp hv
    obtain ⟨c, hic⟩ := hcov i hi
    exact Set.mem_biUnion (Finset.mem_univ c) (TemplateSeq.mem_vertexSet.mpr ⟨i, hic, hvi⟩)
  have hbound := SimpleGraph.colorable_induce_of_subset_biUnion (G := G) (c := fun _ ↦ k) hsub
    fun c _ ↦ by
      rw [← TemplateSeq.support_def]
      exact hcol c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbound
  rwa [TemplateSeq.support_def]

end Templates

/-! ### 2. Niceness Hierarchy `Is1Nice` through `Is8Nice` -/

section Niceness

variable {V : Type*} {G : SimpleGraph V} {s d w t : ℕ}

/-- A template sequence `S` is **1-nice** if for every `i ∈ S.indices`, every vertex
`v ∈ S.vertexSet \ (S.tpl i).core.verts` has at least `w / t` non-neighbors in some part of
`(S.tpl i).core`. -/
def TemplateSeq.Is1Nice (S : TemplateSeq G s d w t) : Prop :=
  ∀ i ∈ S.indices, ∀ v ∈ S.vertexSet, v ∉ (S.tpl i).core.verts →
    ∃ A ∈ (S.tpl i).core.parts,
      w / t ≤ ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard

/-- Definitional expansion of `TemplateSeq.Is1Nice`. -/
lemma TemplateSeq.is1Nice_def (S : TemplateSeq G s d w t) :
    S.Is1Nice = (∀ i ∈ S.indices, ∀ v ∈ S.vertexSet, v ∉ (S.tpl i).core.verts →
      ∃ A ∈ (S.tpl i).core.parts,
        w / t ≤ ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard) := by rfl

/-- Logical characterization of `TemplateSeq.Is1Nice`. -/
lemma TemplateSeq.is1Nice_iff (S : TemplateSeq G s d w t) :
    S.Is1Nice ↔ ∀ i ∈ S.indices, ∀ v ∈ S.vertexSet, v ∉ (S.tpl i).core.verts →
      ∃ A ∈ (S.tpl i).core.parts,
        w / t ≤ ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard := by rfl

/-- Restricting a 1-nice template sequence preserves 1-niceness. -/
theorem TemplateSeq.Is1Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is1Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is1Nice :=
  fun i hi v hv hnot ↦ h i (hJ hi) v (S.vertexSet_restrict_subset hJ hv) hnot

/-- A template sequence `S` is **2-nice** if it is 1-nice and every `v ∈ S.vertexSet` has fewer
than `s` indices `i ∈ S.indices` with `v ∉ (S.tpl i).core.verts` such that `v` has at least
`s ^ 3 * t ^ (s - 1)` neighbors in some part of `(S.tpl i).core`. -/
def TemplateSeq.Is2Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is1Nice ∧ ∀ v ∈ S.vertexSet,
    {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).core.verts ∧
      ∃ A ∈ (S.tpl i).core.parts,
        s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard}.ncard < s

/-- Definitional expansion of `TemplateSeq.Is2Nice`. -/
lemma TemplateSeq.is2Nice_def (S : TemplateSeq G s d w t) :
    S.Is2Nice = (S.Is1Nice ∧ ∀ v ∈ S.vertexSet,
      {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).core.verts ∧
        ∃ A ∈ (S.tpl i).core.parts,
          s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard}.ncard < s) := by rfl

/-- Logical characterization of `TemplateSeq.Is2Nice`. -/
lemma TemplateSeq.is2Nice_iff (S : TemplateSeq G s d w t) :
    S.Is2Nice ↔ S.Is1Nice ∧ ∀ v ∈ S.vertexSet,
      {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).core.verts ∧
        ∃ A ∈ (S.tpl i).core.parts,
          s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard}.ncard < s := by rfl

/-- Every 2-nice template sequence is 1-nice. -/
lemma TemplateSeq.Is2Nice.is1Nice {S : TemplateSeq G s d w t} (h : S.Is2Nice) : S.Is1Nice := h.1

/-- Restricting a 2-nice template sequence preserves 2-niceness. -/
theorem TemplateSeq.Is2Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is2Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is2Nice := by
  refine ⟨h.1.restrict hJ, fun v hv ↦
    lt_of_le_of_lt ?_ (h.2 v (S.vertexSet_restrict_subset hJ hv))⟩
  exact Set.ncard_le_ncard (fun _ hi ↦ ⟨hJ hi.1, hi.2⟩)
    (S.indices.finite_toSet.subset fun _ hi ↦ hi.1)

/-- A template sequence `S` is **3-nice** if it is 2-nice and for all distinct `i, j ∈ S.indices`,
every vertex in `(S.tpl i).core.verts` has fewer than `s ^ 3 * t ^ (s - 1)` neighbors in every
part of `(S.tpl j).core`. -/
def TemplateSeq.Is3Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is2Nice ∧ ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
    ∀ v ∈ (S.tpl i).core.verts, ∀ A ∈ (S.tpl j).core.parts,
      ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s ^ 3 * t ^ (s - 1)

/-- Definitional expansion of `TemplateSeq.Is3Nice`. -/
lemma TemplateSeq.is3Nice_def (S : TemplateSeq G s d w t) :
    S.Is3Nice = (S.Is2Nice ∧ ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
      ∀ v ∈ (S.tpl i).core.verts, ∀ A ∈ (S.tpl j).core.parts,
        ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s ^ 3 * t ^ (s - 1)) := by rfl

/-- Logical characterization of `TemplateSeq.Is3Nice`. -/
lemma TemplateSeq.is3Nice_iff (S : TemplateSeq G s d w t) :
    S.Is3Nice ↔ S.Is2Nice ∧ ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
      ∀ v ∈ (S.tpl i).core.verts, ∀ A ∈ (S.tpl j).core.parts,
        ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s ^ 3 * t ^ (s - 1) := by rfl

/-- Every 3-nice template sequence is 2-nice. -/
lemma TemplateSeq.Is3Nice.is2Nice {S : TemplateSeq G s d w t} (h : S.Is3Nice) : S.Is2Nice := h.1

/-- Restricting a 3-nice template sequence preserves 3-niceness. -/
theorem TemplateSeq.Is3Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is3Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is3Nice :=
  ⟨h.1.restrict hJ, fun i hi j hj hne v hv A hA ↦ h.2 i (hJ hi) j (hJ hj) hne v hv A hA⟩

/-- A template sequence `S` is **4-nice** if it is 3-nice and every `v ∈ S.vertexSet` has fewer
than `(d * t) ^ s` indices `i ∈ S.indices` with `v ∉ (S.tpl i).verts` such that `v` has a neighbor
in `(S.tpl i).core.verts`. -/
def TemplateSeq.Is4Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is3Nice ∧ ∀ v ∈ S.vertexSet,
    {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
      ∃ u ∈ (S.tpl i).core.verts, G.Adj v u}.ncard < (d * t) ^ s

/-- Definitional expansion of `TemplateSeq.Is4Nice`. -/
lemma TemplateSeq.is4Nice_def (S : TemplateSeq G s d w t) :
    S.Is4Nice = (S.Is3Nice ∧ ∀ v ∈ S.vertexSet,
      {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).core.verts, G.Adj v u}.ncard < (d * t) ^ s) := by rfl

/-- Logical characterization of `TemplateSeq.Is4Nice`. -/
lemma TemplateSeq.is4Nice_iff (S : TemplateSeq G s d w t) :
    S.Is4Nice ↔ S.Is3Nice ∧ ∀ v ∈ S.vertexSet,
      {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).core.verts, G.Adj v u}.ncard < (d * t) ^ s := by rfl

/-- Every 4-nice template sequence is 3-nice. -/
lemma TemplateSeq.Is4Nice.is3Nice {S : TemplateSeq G s d w t} (h : S.Is4Nice) : S.Is3Nice := h.1

/-- Restricting a 4-nice template sequence preserves 4-niceness. -/
theorem TemplateSeq.Is4Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is4Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is4Nice := by
  refine ⟨h.1.restrict hJ, fun v hv ↦
    lt_of_le_of_lt ?_ (h.2 v (S.vertexSet_restrict_subset hJ hv))⟩
  exact Set.ncard_le_ncard (fun _ hi ↦ ⟨hJ hi.1, hi.2⟩)
    (S.indices.finite_toSet.subset fun _ hi ↦ hi.1)

/-- A template sequence `S` is **5-nice** if it is 4-nice and for all distinct `i, j ∈ S.indices`,
there are no edges between `(S.tpl i).core.verts` and `(S.tpl j).core.verts`. -/
def TemplateSeq.Is5Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is4Nice ∧ ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
    ∀ u ∈ (S.tpl i).core.verts, ∀ v ∈ (S.tpl j).core.verts, ¬ G.Adj u v

/-- Definitional expansion of `TemplateSeq.Is5Nice`. -/
lemma TemplateSeq.is5Nice_def (S : TemplateSeq G s d w t) :
    S.Is5Nice = (S.Is4Nice ∧ ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
      ∀ u ∈ (S.tpl i).core.verts,
        ∀ v ∈ (S.tpl j).core.verts, ¬ G.Adj u v) := by rfl

/-- Logical characterization of `TemplateSeq.Is5Nice`. -/
lemma TemplateSeq.is5Nice_iff (S : TemplateSeq G s d w t) :
    S.Is5Nice ↔ S.Is4Nice ∧ ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
      ∀ u ∈ (S.tpl i).core.verts,
        ∀ v ∈ (S.tpl j).core.verts, ¬ G.Adj u v := by rfl

/-- Every 5-nice template sequence is 4-nice. -/
lemma TemplateSeq.Is5Nice.is4Nice {S : TemplateSeq G s d w t} (h : S.Is5Nice) : S.Is4Nice := h.1

/-- Restricting a 5-nice template sequence preserves 5-niceness. -/
theorem TemplateSeq.Is5Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is5Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is5Nice :=
  ⟨h.1.restrict hJ, fun i hi j hj hne u hu v hv ↦ h.2 i (hJ hi) j (hJ hj) hne u hu v hv⟩

/-- A template sequence `S` is **6-nice** if it is 5-nice and every `v ∈ S.vertexSet` has fewer
than `2 * (d * t) ^ (2 * s) + (d * t) ^ s` indices `i ∈ S.indices` with `v ∉ (S.tpl i).verts`
such that `v` has a neighbor in `(S.tpl i).verts`. -/
def TemplateSeq.Is6Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is5Nice ∧ ∀ v ∈ S.vertexSet,
    {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
      ∃ u ∈ (S.tpl i).verts, G.Adj v u}.ncard < 2 * (d * t) ^ (2 * s) + (d * t) ^ s

/-- Definitional expansion of `TemplateSeq.Is6Nice`. -/
lemma TemplateSeq.is6Nice_def (S : TemplateSeq G s d w t) :
    S.Is6Nice = (S.Is5Nice ∧ ∀ v ∈ S.vertexSet,
      {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).verts, G.Adj v u}.ncard <
          2 * (d * t) ^ (2 * s) + (d * t) ^ s) := by rfl

/-- Logical characterization of `TemplateSeq.Is6Nice`. -/
lemma TemplateSeq.is6Nice_iff (S : TemplateSeq G s d w t) :
    S.Is6Nice ↔ S.Is5Nice ∧ ∀ v ∈ S.vertexSet,
      {i ∈ (S.indices : Set ℤ) | v ∉ (S.tpl i).verts ∧
        ∃ u ∈ (S.tpl i).verts, G.Adj v u}.ncard <
          2 * (d * t) ^ (2 * s) + (d * t) ^ s := by rfl

/-- Every 6-nice template sequence is 5-nice. -/
lemma TemplateSeq.Is6Nice.is5Nice {S : TemplateSeq G s d w t} (h : S.Is6Nice) : S.Is5Nice := h.1

/-- Restricting a 6-nice template sequence preserves 6-niceness. -/
theorem TemplateSeq.Is6Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is6Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is6Nice := by
  refine ⟨h.1.restrict hJ, fun v hv ↦
    lt_of_le_of_lt ?_ (h.2 v (S.vertexSet_restrict_subset hJ hv))⟩
  exact Set.ncard_le_ncard (fun _ hi ↦ ⟨hJ hi.1, hi.2⟩)
    (S.indices.finite_toSet.subset fun _ hi ↦ hi.1)

/-- A template sequence `S` is **7-nice** if it is 6-nice and for every `i ∈ S.indices`, fewer
than `60 * d * w * s * (d * t) ^ (5 * s)` indices `j ∈ S.indices \ {i}` admit a vertex
`v ∈ (S.tpl i).verts` with at least `(d * t) ^ s` neighbors in `(S.tpl j).verts`. -/
def TemplateSeq.Is7Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is6Nice ∧ ∀ i ∈ S.indices,
    {j ∈ (S.indices : Set ℤ) | j ≠ i ∧
      ∃ v ∈ (S.tpl i).verts,
        (d * t) ^ s ≤ ({u : V | u ∈ (S.tpl j).verts ∧ G.Adj v u} : Set V).ncard}.ncard <
      60 * d * w * s * (d * t) ^ (5 * s)

/-- Definitional expansion of `TemplateSeq.Is7Nice`. -/
lemma TemplateSeq.is7Nice_def (S : TemplateSeq G s d w t) :
    S.Is7Nice = (S.Is6Nice ∧ ∀ i ∈ S.indices,
      {j ∈ (S.indices : Set ℤ) | j ≠ i ∧
        ∃ v ∈ (S.tpl i).verts,
          (d * t) ^ s ≤ ({u : V | u ∈ (S.tpl j).verts ∧ G.Adj v u} : Set V).ncard}.ncard <
        60 * d * w * s * (d * t) ^ (5 * s)) := by rfl

/-- Logical characterization of `TemplateSeq.Is7Nice`. -/
lemma TemplateSeq.is7Nice_iff (S : TemplateSeq G s d w t) :
    S.Is7Nice ↔ S.Is6Nice ∧ ∀ i ∈ S.indices,
      {j ∈ (S.indices : Set ℤ) | j ≠ i ∧
        ∃ v ∈ (S.tpl i).verts,
          (d * t) ^ s ≤ ({u : V | u ∈ (S.tpl j).verts ∧ G.Adj v u} : Set V).ncard}.ncard <
        60 * d * w * s * (d * t) ^ (5 * s) := by rfl

/-- Every 7-nice template sequence is 6-nice. -/
lemma TemplateSeq.Is7Nice.is6Nice {S : TemplateSeq G s d w t} (h : S.Is7Nice) : S.Is6Nice := h.1

/-- Restricting a 7-nice template sequence preserves 7-niceness. -/
theorem TemplateSeq.Is7Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is7Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is7Nice := by
  refine ⟨h.1.restrict hJ, fun i hi ↦ lt_of_le_of_lt ?_ (h.2 i (hJ hi))⟩
  exact Set.ncard_le_ncard (fun _ hj ↦ ⟨hJ hj.1, hj.2⟩)
    (S.indices.finite_toSet.subset fun _ hj ↦ hj.1)

/-- A template sequence `S` is **8-nice** if it is 7-nice and for every `i ∈ S.indices` and
`v ∈ (S.tpl i).verts`, `v` has fewer than `3 * (d * t) ^ (3 * s)` neighbors in
`S.vertexSet \ (S.tpl i).verts`. -/
def TemplateSeq.Is8Nice (S : TemplateSeq G s d w t) : Prop :=
  S.Is7Nice ∧ ∀ i ∈ S.indices, ∀ v ∈ (S.tpl i).verts,
    {u : V | u ∈ S.vertexSet ∧ u ∉ (S.tpl i).verts ∧ G.Adj v u}.ncard <
      3 * (d * t) ^ (3 * s)

/-- Definitional expansion of `TemplateSeq.Is8Nice`. -/
lemma TemplateSeq.is8Nice_def (S : TemplateSeq G s d w t) :
    S.Is8Nice = (S.Is7Nice ∧ ∀ i ∈ S.indices, ∀ v ∈ (S.tpl i).verts,
      {u : V | u ∈ S.vertexSet ∧ u ∉ (S.tpl i).verts ∧ G.Adj v u}.ncard <
        3 * (d * t) ^ (3 * s)) := by rfl

/-- Logical characterization of `TemplateSeq.Is8Nice`. -/
lemma TemplateSeq.is8Nice_iff (S : TemplateSeq G s d w t) :
    S.Is8Nice ↔ S.Is7Nice ∧ ∀ i ∈ S.indices, ∀ v ∈ (S.tpl i).verts,
      {u : V | u ∈ S.vertexSet ∧ u ∉ (S.tpl i).verts ∧ G.Adj v u}.ncard <
        3 * (d * t) ^ (3 * s) := by rfl

/-- Every 8-nice template sequence is 7-nice. -/
lemma TemplateSeq.Is8Nice.is7Nice {S : TemplateSeq G s d w t} (h : S.Is8Nice) : S.Is7Nice := h.1

/-- Restricting an 8-nice template sequence preserves 8-niceness. -/
theorem TemplateSeq.Is8Nice.restrict {S : TemplateSeq G s d w t} (h : S.Is8Nice)
    {J : Finset ℤ} (hJ : J ⊆ S.indices) : (S.restrict hJ).Is8Nice := by
  refine ⟨h.1.restrict hJ, fun i hi v hv ↦ lt_of_le_of_lt ?_ (h.2 i (hJ hi) v hv)⟩
  refine Set.ncard_le_ncard ?_ (S.vertexSet.finite_toSet.subset fun _ hu ↦ hu.1)
  exact fun u hu ↦ ⟨S.vertexSet_restrict_subset hJ hu.1, hu.2⟩

end Niceness

/-! ### 3. Properties of 1-Nice through 5-Nice Template Sequences -/

section BasicReductions

variable {V : Type*} {G : SimpleGraph V} {s d w t : ℕ}

/-- In a 1-nice template sequence, for distinct `i, j ∈ S.indices`, every vertex of
`(S.tpl j).verts` has at least `w / t` non-neighbors in some part of `(S.tpl i).core`. -/
theorem TemplateSeq.Is1Nice.exists_part_many_nonneighbors_of_ne {S : TemplateSeq G s d w t}
    (h1 : S.Is1Nice) {i j : ℤ} (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hne : i ≠ j)
    {v : V} (hv : v ∈ (S.tpl j).verts) :
    ∃ A ∈ (S.tpl i).core.parts,
      w / t ≤ ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard :=
  (TemplateSeq.is1Nice_iff S).mp h1 i hi v (S.verts_subset_vertexSet hj hv)
    (S.not_mem_coreVerts_of_ne hi hj hne hv)

/-- In a 1-nice template sequence, for `i < j` in `S.indices`, every vertex of `(S.tpl j).verts`
has fewer than `s * t ^ (s - 1)` neighbors in every part of `(S.tpl i).core`. -/
theorem TemplateSeq.Is1Nice.card_neighbors_lt_of_lt {S : TemplateSeq G s d w t}
    (h1 : S.Is1Nice) {i j : ℤ} (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hij : i < j)
    {v : V} (hv : v ∈ (S.tpl j).verts) {A : Finset V} (hA : A ∈ (S.tpl i).core.parts) :
    ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s * t ^ (s - 1) := by
  rcases S.ordered i hi j hj hij v hv with hlt | hnon
  · exact hlt A hA
  · obtain ⟨B, hB, hle⟩ := h1.exists_part_many_nonneighbors_of_ne hi hj (ne_of_lt hij) hv
    exact absurd (lt_of_le_of_lt hle (hnon B hB)) (lt_irrefl _)

/-- **Basic properties of 1-nice template sequences.** In any 1-nice
`(w, t)`-template sequence `S`, for `i < j` in `S.indices` every vertex of `(S.tpl j).verts` has
fewer than `s * t ^ (s - 1)` neighbors in every part of `(S.tpl i).core`, and for distinct `i, j`
every vertex of `(S.tpl j).verts` has at least `w / t` non-neighbors in some part of
`(S.tpl i).core`. -/
theorem oneNiceProp {S : TemplateSeq G s d w t} (h1 : S.Is1Nice) :
    (∀ i ∈ S.indices, ∀ j ∈ S.indices, i < j → ∀ v ∈ (S.tpl j).verts,
      ∀ A ∈ (S.tpl i).core.parts,
        ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard < s * t ^ (s - 1)) ∧
    (∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j → ∀ v ∈ (S.tpl j).verts,
      ∃ A ∈ (S.tpl i).core.parts,
        w / t ≤ ({u : V | u ∈ A ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard) :=
  ⟨fun _ hi _ hj hij _ hv _ hA ↦ h1.card_neighbors_lt_of_lt hi hj hij hv hA,
   fun _ hi _ hj hne _ hv ↦ h1.exists_part_many_nonneighbors_of_ne hi hj hne hv⟩

/-- Strictly decreasing enumeration of an `s`-element finset of integers. -/
private lemma exists_strictAnti_fin_of_card_eq {I : Finset ℤ} {s : ℕ} (hI : I.card = s) :
    ∃ idx : Fin s → ℤ, (∀ k, idx k ∈ I) ∧ Function.Injective idx ∧
      ∀ {k₁ k₂ : Fin s}, k₁ < k₂ → idx k₂ < idx k₁ := by
  let emb : Fin s ↪o ℤ := I.orderEmbOfFin hI
  refine ⟨fun k ↦ emb k.rev, fun k ↦ Finset.orderEmbOfFin_mem I hI _,
    fun k₁ k₂ h ↦ Fin.rev_injective (emb.injective h), fun {k₁ k₂} hlt ↦ ?_⟩
  apply emb.strictMono
  change k₂.rev < k₁.rev
  simp only [Fin.lt_def, Fin.val_rev]
  omega

/-- Convert a finset-valued leaf witness `(r, a, Y)` into an induced embedding of
`SimpleGraph.radiusTwoTree s s`. -/
private lemma radiusTwoTree_isIndContained_of_finset_witness (hs : 2 ≤ s)
    (r : V) (a : Fin s → V) (Y : Fin s → Finset V)
    (ha_adj : ∀ k, G.Adj r (a k))
    (ha_indep : ∀ k₁ k₂, k₁ < k₂ → ¬ G.Adj (a k₁) (a k₂))
    (hY_card : ∀ k, (Y k).card = s)
    (hY_not_adj_r : ∀ k, ∀ y ∈ Y k, ¬ G.Adj r y)
    (haY_adj : ∀ k, ∀ y ∈ Y k, G.Adj (a k) y)
    (haY_not_adj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ y ∈ Y k₂, ¬ G.Adj (a k₁) y)
    (hY_same_indep : ∀ k, ∀ y₁ ∈ Y k, ∀ y₂ ∈ Y k, ¬ G.Adj y₁ y₂)
    (hY_cross_indep : ∀ k₁ k₂, k₁ < k₂ → ∀ y₁ ∈ Y k₁, ∀ y₂ ∈ Y k₂, ¬ G.Adj y₁ y₂) :
    SimpleGraph.radiusTwoTree s s ⊴ G := by
  let e : (k : Fin s) → {x // x ∈ Y k} ≃ Fin s :=
    fun k ↦ Fintype.equivFinOfCardEq (by simpa using hY_card k)
  let b : Fin s → Fin s → V := fun k l ↦ ((e k).symm l).1
  have hb_mem : ∀ k l, b k l ∈ Y k := fun k l ↦ ((e k).symm l).2
  refine radiusTwoTree_isIndContained_of_witness hs r a b ha_adj ?_ ?_ ?_ ?_ ?_
  · intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha_indep k₁ k₂ hlt
    · exact fun hadj ↦ ha_indep k₂ k₁ hgt hadj.symm
  · exact fun k l ↦ hY_not_adj_r k (b k l) (hb_mem k l)
  · intro k₁ k₂ l
    refine ⟨fun hadj ↦ by_contra fun hne ↦ haY_not_adj k₁ k₂ hne (b k₂ l) (hb_mem k₂ l) hadj, ?_⟩
    rintro rfl
    exact haY_adj k₁ (b k₁ l) (hb_mem k₁ l)
  · exact fun k ↦ Subtype.val_injective.comp (e k).symm.injective
  · intro k₁ k₂ l₁ l₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hY_cross_indep k₁ k₂ hlt (b k₁ l₁) (hb_mem k₁ l₁) (b k₂ l₂) (hb_mem k₂ l₂)
    · exact hY_same_indep k₁ (b k₁ l₁) (hb_mem k₁ l₁) (b k₁ l₂) (hb_mem k₁ l₂)
    · exact fun hadj ↦
        hY_cross_indep k₂ k₁ hgt (b k₂ l₂) (hb_mem k₂ l₂) (b k₁ l₁) (hb_mem k₁ l₁) hadj.symm

/-- Helper for `twoNice`: choose two distinct parts of a stable `(w, d)`-core witnessing the
neighbor and non-neighbor lower bounds for a vertex outside the core. -/
private lemma exists_distinct_parts_many_nbrs_nonnbrs
    {C : G.CompleteEquipartiteSubgraph d w} (hC : IsStableCore G w d C)
    (hs : 2 ≤ s) (hd : 2 ≤ d) (ht : 1 ≤ t) (hw : (s + 1) * t + s ^ 3 * t ^ s ≤ w)
    {v : V} (hv : v ∉ C.verts)
    (hnbr : ∃ A ∈ C.parts, s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard)
    (hnon : ∃ B ∈ C.parts,
      w / t ≤ ({u : V | u ∈ B ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard) :
    ∃ p : Finset V × Finset V, p.1 ∈ C.parts ∧ p.2 ∈ C.parts ∧ p.1 ≠ p.2 ∧
      s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ p.1 ∧ G.Adj v u} : Set V).ncard ∧
      w / t ≤ ({u : V | u ∈ p.2 ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard := by
  obtain ⟨A, hA, hAnbr⟩ := hnbr
  obtain ⟨B, hB, hBnon⟩ := hnon
  by_cases hne : A ≠ B
  · exact ⟨(A, B), hA, hB, hne, hAnbr, hBnon⟩
  · push Not at hne
    subst hne
    have hsumA := card_neighbors_add_nonneighbors_eq_of_not_mem_core hA hv
    by_cases ht1 : t = 1
    · subst ht1
      rw [Nat.div_one] at hBnon
      have hpow : 1 ≤ s ^ 3 * 1 ^ (s - 1) := by
        simp only [one_pow, mul_one]
        calc 1 ≤ 2 ^ 3 := by norm_num
          _ ≤ s ^ 3 := Nat.pow_le_pow_left hs 3
      omega
    · have ht2 : 2 ≤ t := by omega
      have hw1 : 1 ≤ w := by
        have h1 : 1 ≤ (s + 1) * t :=
          le_trans (by omega : 1 ≤ 3 * 1) (Nat.mul_le_mul (by omega) ht)
        omega
      obtain ⟨A', hA', hA'ne, _⟩ := hC.exists_other_part hd hw1 A
      by_cases hA'non : w / t ≤ ({u : V | u ∈ A' ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard
      · exact ⟨(A, A'), hA, hA', hA'ne.symm, hAnbr, hA'non⟩
      · push Not at hA'non
        have hsumA' := card_neighbors_add_nonneighbors_eq_of_not_mem_core hA' hv
        have hpow_mul : s ^ 3 * t ^ (s - 1) * t = s ^ 3 * t ^ s := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        have h2nbr : 2 * (s ^ 3 * t ^ (s - 1)) ≤ w := by
          calc 2 * (s ^ 3 * t ^ (s - 1))
              ≤ t * (s ^ 3 * t ^ (s - 1)) := Nat.mul_le_mul_right _ ht2
            _ = s ^ 3 * t ^ (s - 1) * t := Nat.mul_comm _ _
            _ = s ^ 3 * t ^ s := hpow_mul
            _ ≤ w := by omega
        have h2div : 2 * (w / t) ≤ w :=
          le_trans (Nat.mul_le_mul_right _ ht2) (Nat.mul_div_le w t)
        have hA'nbr : s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A' ∧ G.Adj v u} : Set V).ncard := by
          omega
        exact ⟨(A', A), hA', hA, hA'ne, hA'nbr, hBnon⟩

/-- **1-nice implies 2-nice.** Under `2 ≤ s`, `2 ≤ d`, `1 ≤ t`, and
`(s + 1) * t + s ^ 3 * t ^ s ≤ w`, every 1-nice `(w, t)`-template sequence in an
induced-$H_s$-free graph is 2-nice. -/
theorem twoNice (hs : 2 ≤ s) (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hw : (s + 1) * t + s ^ 3 * t ^ s ≤ w)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (S : TemplateSeq G s d w t) (h1 : S.Is1Nice) :
    S.Is2Nice := by
  classical
  rw [TemplateSeq.is2Nice_iff]
  refine ⟨h1, fun v hv ↦ ?_⟩
  by_contra hge
  push Not at hge
  rw [ncard_coe_and_eq_card_filter] at hge
  set I_bad := S.indices.filter (fun i ↦ v ∉ (S.tpl i).core.verts ∧
    ∃ A ∈ (S.tpl i).core.parts,
      s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard)
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hge
  obtain ⟨idx, hidx_I', _, hidx_lt⟩ := exists_strictAnti_fin_of_card_eq hI'card
  have hidx_mem : ∀ k : Fin s, idx k ∈ I_bad := fun k ↦ hI'sub (hidx_I' k)
  have hparts : ∀ k : Fin s,
      ∃ p : Finset V × Finset V,
        p.1 ∈ (S.tpl (idx k)).core.parts ∧ p.2 ∈ (S.tpl (idx k)).core.parts ∧ p.1 ≠ p.2 ∧
        s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ p.1 ∧ G.Adj v u} : Set V).ncard ∧
        w / t ≤ ({u : V | u ∈ p.2 ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard := fun k ↦ by
    have hk := Finset.mem_filter.mp (hidx_mem k)
    exact exists_distinct_parts_many_nbrs_nonnbrs (S.tpl (idx k)).isStable hs hd ht hw hk.2.1
      hk.2.2 ((TemplateSeq.is1Nice_iff S).mp h1 (idx k) hk.1 v hv hk.2.1)
  let AB : Fin s → Finset V × Finset V := fun k ↦ Classical.choose (hparts k)
  have hAB : ∀ k, (AB k).1 ∈ (S.tpl (idx k)).core.parts ∧
      (AB k).2 ∈ (S.tpl (idx k)).core.parts ∧ (AB k).1 ≠ (AB k).2 ∧
      s ^ 3 * t ^ (s - 1) ≤ ((AB k).1.filter (G.Adj v)).card ∧
      w / t ≤ ((AB k).2.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card := fun k ↦ by
    have hspec := Classical.choose_spec (hparts k)
    rw [ncard_mem_and_eq_card_filter, ncard_mem_and_eq_card_filter] at hspec
    exact hspec
  have hsq : (s - 1) * (s + 1) + 1 = s ^ 2 := by
    zify [show 1 ≤ s by omega]
    ring
  have hlt_nbr : (s - 1) * (s + 1) * (s * t ^ (s - 1)) < s ^ 3 * t ^ (s - 1) := by
    have hpos : 0 < s * t ^ (s - 1) :=
      Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    calc (s - 1) * (s + 1) * (s * t ^ (s - 1))
        < s ^ 2 * (s * t ^ (s - 1)) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = s ^ 3 * t ^ (s - 1) := by ring
  have hdiv_bound : s + (s - 1) * (s + 1) * (s * t ^ (s - 1)) ≤ w / t := by
    have hmul : (s + 1 + s ^ 3 * t ^ (s - 1)) * t ≤ w := by
      have hpow : s ^ 3 * t ^ (s - 1) * t = s ^ 3 * t ^ s := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul, hpow]
      exact hw
    have hdiv : s + 1 + s ^ 3 * t ^ (s - 1) ≤ w / t :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  have hstep : ∀ m (hm : m ≤ s), ∃ (a : Fin m → V) (Y : Fin m → Finset V),
      (∀ k : Fin m, a k ∈ (AB ⟨k.1, lt_of_lt_of_le k.2 hm⟩).1 ∧ G.Adj v (a k)) ∧
      (∀ k : Fin m, Y k ⊆ (AB ⟨k.1, lt_of_lt_of_le k.2 hm⟩).2 ∧ (Y k).card = s ∧
        ∀ y ∈ Y k, ¬ G.Adj v y) ∧
      (∀ k₁ k₂ : Fin m, k₁ < k₂ → ¬ G.Adj (a k₁) (a k₂)) ∧
      (∀ k₁ k₂ : Fin m, k₁ < k₂ → ∀ y ∈ Y k₂, ¬ G.Adj (a k₁) y) ∧
      (∀ k₁ k₂ : Fin m, k₁ < k₂ → ∀ y ∈ Y k₁, ¬ G.Adj y (a k₂)) ∧
      (∀ k₁ k₂ : Fin m, k₁ < k₂ → ∀ y₁ ∈ Y k₁, ∀ y₂ ∈ Y k₂, ¬ G.Adj y₁ y₂) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
        fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
    | succ m ih =>
      intro hms
      obtain ⟨a, Y, ha, hY, haa, haY, hYa, hYY⟩ := ih (by omega)
      let km : Fin s := ⟨m, by omega⟩
      let X : Finset V := (Finset.univ : Finset (Fin m)).biUnion (fun k ↦ insert (a k) (Y k))
      have hXcard : X.card ≤ (s - 1) * (s + 1) := by
        calc X.card
            ≤ ∑ k : Fin m, (insert (a k) (Y k)).card := Finset.card_biUnion_le
          _ ≤ ∑ _k : Fin m, (s + 1) := Finset.sum_le_sum fun k _ ↦
                (Finset.card_insert_le (a k) (Y k)).trans (Nat.add_le_add_right (hY k).2.1.le 1)
          _ = m * (s + 1) := by simp
          _ ≤ (s - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have hbad_le : ∀ P ∈ (S.tpl (idx km)).core.parts,
          (X.biUnion (fun x ↦ P.filter (G.Adj x))).card ≤
            (s - 1) * (s + 1) * (s * t ^ (s - 1)) := fun P hP ↦ by
        calc (X.biUnion (fun x ↦ P.filter (G.Adj x))).card
            ≤ ∑ x ∈ X, (P.filter (G.Adj x)).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ X, (s * t ^ (s - 1)) := Finset.sum_le_sum fun x hx ↦ by
                obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
                let ks : Fin s := ⟨k.1, by omega⟩
                have hx_v : x ∈ (S.tpl (idx ks)).verts := by
                  apply (S.tpl (idx ks)).core_subset
                  rw [(S.tpl (idx ks)).core.mem_verts]
                  rcases Finset.mem_insert.mp hxk with rfl | hxY
                  · exact ⟨(AB ks).1, (hAB ks).1, (ha k).1⟩
                  · exact ⟨(AB ks).2, (hAB ks).2.1, (hY k).1 hxY⟩
                rw [← ncard_mem_and_eq_card_filter]
                exact (h1.card_neighbors_lt_of_lt (Finset.mem_filter.mp (hidx_mem km)).1
                  (Finset.mem_filter.mp (hidx_mem ks)).1 (hidx_lt (show ks < km from k.2))
                  hx_v hP).le
          _ = X.card * (s * t ^ (s - 1)) := by simp
          _ ≤ (s - 1) * (s + 1) * (s * t ^ (s - 1)) := Nat.mul_le_mul_right _ hXcard
      let badA := X.biUnion (fun x ↦ (AB km).1.filter (G.Adj x))
      have hgoodA : 0 < (((AB km).1.filter (G.Adj v)) \ badA).card := by
        have h1' := Finset.le_card_sdiff badA ((AB km).1.filter (G.Adj v))
        have h2' : badA.card ≤ (s - 1) * (s + 1) * (s * t ^ (s - 1)) :=
          hbad_le (AB km).1 (hAB km).1
        have h3' := (hAB km).2.2.2.1
        omega
      obtain ⟨am, ham⟩ := Finset.card_pos.mp hgoodA
      have ham_mem := Finset.mem_sdiff.mp ham
      have ham_nbr := Finset.mem_filter.mp ham_mem.1
      have ham_notX : ∀ x ∈ X, ¬ G.Adj x am := fun x hx hadj ↦
        ham_mem.2 (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨ham_nbr.1, hadj⟩⟩)
      let badB := X.biUnion (fun x ↦ (AB km).2.filter (G.Adj x))
      have hgoodB : s ≤ (((AB km).2.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)) \ badB).card := by
        have h1' := Finset.le_card_sdiff badB ((AB km).2.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u))
        have h2' : badB.card ≤ (s - 1) * (s + 1) * (s * t ^ (s - 1)) :=
          hbad_le (AB km).2 (hAB km).2.1
        have h3' := (hAB km).2.2.2.2
        omega
      obtain ⟨Ym, hYm_sub, hYm_card⟩ := Finset.exists_subset_card_eq hgoodB
      have hYm_B : Ym ⊆ (AB km).2 := fun y hy ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYm_sub hy)).1).1
      have hYm_notv : ∀ y ∈ Ym, ¬ G.Adj v y := fun y hy ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hYm_sub hy)).1).2.2
      have hYm_notX : ∀ y ∈ Ym, ∀ x ∈ X, ¬ G.Adj x y := fun y hy x hx hadj ↦
        (Finset.mem_sdiff.mp (hYm_sub hy)).2
          (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hYm_B hy, hadj⟩⟩)
      have ha_in_X : ∀ k : Fin m, a k ∈ X := fun k ↦
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      have hY_in_X : ∀ (k : Fin m), ∀ y ∈ Y k, y ∈ X := fun k y hy ↦
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_of_mem hy⟩
      let a' : Fin (m + 1) → V := fun k ↦ if hk : k.1 < m then a ⟨k.1, hk⟩ else am
      let Y' : Fin (m + 1) → Finset V := fun k ↦ if hk : k.1 < m then Y ⟨k.1, hk⟩ else Ym
      refine ⟨a', Y', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k.1 < m
        · simpa [a', hk] using ha ⟨k.1, hk⟩
        · have hklt : k.1 < m + 1 := k.2
          have heq : (⟨k.1, lt_of_lt_of_le k.2 hms⟩ : Fin s) = km :=
            Fin.ext (show k.1 = m by omega)
          simpa [a', hk, heq] using And.intro ham_nbr.1 ham_nbr.2
      · intro k
        by_cases hk : k.1 < m
        · simpa [Y', hk] using hY ⟨k.1, hk⟩
        · have hklt : k.1 < m + 1 := k.2
          have heq : (⟨k.1, lt_of_lt_of_le k.2 hms⟩ : Fin s) = km :=
            Fin.ext (show k.1 = m by omega)
          simpa [Y', hk, heq] using And.intro hYm_B (And.intro hYm_card hYm_notv)
      · intro k₁ k₂ hlt
        by_cases hk₂ : k₂.1 < m
        · have hk₁ : k₁.1 < m := lt_trans hlt hk₂
          simpa [a', hk₁, hk₂] using haa ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ hlt
        · have hk₁ : k₁.1 < m := by omega
          simp only [a', hk₁, hk₂, ↓reduceDIte]
          exact ham_notX _ (ha_in_X ⟨k₁.1, hk₁⟩)
      · intro k₁ k₂ hlt y hy
        by_cases hk₂ : k₂.1 < m
        · have hk₁ : k₁.1 < m := lt_trans hlt hk₂
          simp only [a', Y', hk₁, hk₂, ↓reduceDIte] at hy ⊢
          exact haY ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ hlt y hy
        · have hk₁ : k₁.1 < m := by omega
          simp only [a', Y', hk₁, hk₂, ↓reduceDIte] at hy ⊢
          exact hYm_notX y hy _ (ha_in_X ⟨k₁.1, hk₁⟩)
      · intro k₁ k₂ hlt y hy
        by_cases hk₂ : k₂.1 < m
        · have hk₁ : k₁.1 < m := lt_trans hlt hk₂
          simp only [a', Y', hk₁, hk₂, ↓reduceDIte] at hy ⊢
          exact hYa ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ hlt y hy
        · have hk₁ : k₁.1 < m := by omega
          simp only [a', Y', hk₁, hk₂, ↓reduceDIte] at hy ⊢
          exact ham_notX y (hY_in_X ⟨k₁.1, hk₁⟩ y hy)
      · intro k₁ k₂ hlt y₁ hy₁ y₂ hy₂
        by_cases hk₂ : k₂.1 < m
        · have hk₁ : k₁.1 < m := lt_trans hlt hk₂
          simp only [Y', hk₁, hk₂, ↓reduceDIte] at hy₁ hy₂
          exact hYY ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ hlt y₁ hy₁ y₂ hy₂
        · have hk₁ : k₁.1 < m := by omega
          simp only [Y', hk₁, hk₂, ↓reduceDIte] at hy₁ hy₂
          exact hYm_notX y₂ hy₂ y₁ (hY_in_X ⟨k₁.1, hk₁⟩ y₁ hy₁)
  obtain ⟨a, Y, ha, hY, haa, haY, hYa, hYY⟩ := hstep s le_rfl
  refine hG (radiusTwoTree_isIndContained_of_finset_witness hs v a Y
    (fun k ↦ (ha k).2) haa (fun k ↦ (hY k).2.1) (fun k ↦ (hY k).2.2)
    (fun k y hy ↦ IsStableCore.adj_of_mem_parts_ne (hAB k).1 (hAB k).2.1 (hAB k).2.2.1
      (ha k).1 ((hY k).1 hy))
    (fun k₁ k₂ hne y hy ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haY k₁ k₂ hlt y hy
      · exact fun hadj ↦ hYa k₂ k₁ hgt y hy hadj.symm)
    (fun k y₁ hy₁ y₂ hy₂ ↦ (S.tpl (idx k)).isStable.not_adj_of_mem_same_part (hAB k).2.1
      ((hY k).1 hy₁) ((hY k).1 hy₂))
    hYY)

/-- **2-nice to 3-nice reduction.** For `1 ≤ s`, `1 ≤ d`, `1 ≤ w`, if every
3-nice `(w, t)`-template sequence in `G` is `k`-colorable, then every 2-nice `(w, t)`-template
sequence in `G` is `(2 * s * d * w * k)`-colorable. -/
theorem threeNice {k : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (h3 : ∀ S' : TemplateSeq G s d w t, S'.Is3Nice → S'.support.Colorable k)
    (S : TemplateSeq G s d w t) (h2 : S.Is2Nice) :
    S.support.Colorable (2 * s * d * w * k) := by
  classical
  let D : Digraph ℤ :=
    ⟨fun i j ↦ ∃ v ∈ (S.tpl i).core.verts,
      ∃ A ∈ (S.tpl j).core.parts,
        s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard⟩
  have hout : ∀ i ∈ S.indices,
      {j ∈ (S.indices : Set ℤ) | j ≠ i ∧ D.Adj i j}.ncard ≤ d * w * (s - 1) := by
    intro i hi
    rw [ncard_coe_and_eq_card_filter]
    let f (v : V) : Finset ℤ :=
      S.indices.filter (fun j ↦ v ∉ (S.tpl j).core.verts ∧
        ∃ A ∈ (S.tpl j).core.parts,
          s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard)
    have hsub : S.indices.filter (fun j ↦ j ≠ i ∧ D.Adj i j) ⊆
        (S.tpl i).core.verts.biUnion f := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      obtain ⟨v, hv, A, hA, hcard⟩ := hj'.2.2
      refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hj'.1, ?_, A, hA, hcard⟩⟩
      exact S.not_mem_coreVerts_of_ne hj'.1 hi hj'.2.1 ((S.tpl i).core_subset hv)
    calc (S.indices.filter (fun j ↦ j ≠ i ∧ D.Adj i j)).card
        ≤ ((S.tpl i).core.verts.biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ (S.tpl i).core.verts, (f v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ (S.tpl i).core.verts, (s - 1) := Finset.sum_le_sum fun v hv ↦ by
            have hlt : (f v).card < s := by
              rw [← ncard_coe_and_eq_card_filter]
              exact ((TemplateSeq.is2Nice_iff S).mp h2).2 v (S.coreVerts_subset_vertexSet hi hv)
            omega
      _ = (S.tpl i).core.verts.card * (s - 1) := by simp
      _ = d * w * (s - 1) := by rw [(S.tpl i).core.card_verts]
  obtain ⟨J, hJsub, _, hJcov, hJind⟩ := exists_indep_cover_of_digraph_outDegree_le hout
  have hcol := S.colorable_of_cover_restrict hJsub hJcov fun c ↦ by
    apply h3 (S.restrict (hJsub c))
    rw [TemplateSeq.is3Nice_iff]
    refine ⟨h2.restrict (hJsub c), fun i hi j hj hne v hv A hA ↦ ?_⟩
    by_contra hge
    push Not at hge
    exact hJind c i hi j hj hne ⟨v, hv, A, hA, hge⟩
  have hle : 2 * (d * w * (s - 1)) + 1 ≤ 2 * s * d * w := by
    have hdw : 1 ≤ d * w := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hd hw)
    have hmul : d * w * (s - 1) + d * w = s * (d * w) := by
      calc d * w * (s - 1) + d * w = d * w * (s - 1 + 1) := (Nat.mul_add_one _ _).symm
        _ = d * w * s := by rw [Nat.sub_add_cancel hs]
        _ = s * (d * w) := Nat.mul_comm _ _
    have hassoc : 2 * s * d * w = 2 * (s * (d * w)) := by ring
    omega
  exact hcol.mono (Nat.mul_le_mul_right k hle)

/-- Chromatic-number form of `threeNice`. -/
theorem threeNice_chromaticNumber {k : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (h3 : ∀ S' : TemplateSeq G s d w t, S'.Is3Nice → S'.chromaticNumber ≤ k)
    (S : TemplateSeq G s d w t) (h2 : S.Is2Nice) :
    S.chromaticNumber ≤ (2 * s * d * w * k : ℕ) :=
  (S.chromaticNumber_le_iff_colorable _).mpr
    (threeNice hs hd hw
      (fun S' hS' ↦ (S'.chromaticNumber_le_iff_colorable k).mp (h3 S' hS')) S h2)

/-- **3-nice implies 4-nice.** On a finite induced-$H_s$-free graph `G` with
`completeEquipartiteNum G (d + 1) < t`, under `2 ≤ s`, `2 ≤ d`, `1 ≤ t`, and
`(s - 1) * s ^ 2 * t ^ (s - 1) + s ^ 4 * t ^ (s - 1) + s ≤ w`, every 3-nice `(w, t)`-template
sequence is 4-nice. -/
theorem fourNice [Finite V] (hs : 2 ≤ s) (hd : 2 ≤ d) (ht : 1 ≤ t)
    (htau : completeEquipartiteNum G (d + 1) < t)
    (hw : (s - 1) * s ^ 2 * t ^ (s - 1) + s ^ 4 * t ^ (s - 1) + s ≤ w)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (S : TemplateSeq G s d w t) (h3 : S.Is3Nice) :
    S.Is4Nice := by
  classical
  have h2 : S.Is2Nice := h3.is2Nice
  have h1 : S.Is1Nice := h2.is1Nice
  rw [TemplateSeq.is4Nice_iff]
  refine ⟨h3, fun v hv ↦ ?_⟩
  by_contra hge
  push Not at hge
  rw [ncard_coe_and_eq_card_filter] at hge
  set I' := S.indices.filter (fun i ↦ v ∉ (S.tpl i).verts ∧
    ∃ u ∈ (S.tpl i).core.verts, G.Adj v u)
  set I_bad := S.indices.filter (fun i ↦ v ∉ (S.tpl i).core.verts ∧
    ∃ A ∈ (S.tpl i).core.parts,
      s ^ 3 * t ^ (s - 1) ≤ ({u : V | u ∈ A ∧ G.Adj v u} : Set V).ncard)
  let I_good : Finset ℤ := I' \ I_bad
  have hIbad_lt : I_bad.card < s := by
    rw [← ncard_coe_and_eq_card_filter]
    exact ((TemplateSeq.is2Nice_iff S).mp h2).2 v hv
  have hIgood_card : (d * t) ^ s ≤ I_good.card + (s - 1) := by
    have hsub : I' ⊆ I_good ∪ I_bad := fun i hi ↦ by
      by_cases h : i ∈ I_bad
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le I_good I_bad)
    omega
  have hIgood_prop : ∀ i ∈ I_good,
      i ∈ S.indices ∧ v ∉ (S.tpl i).verts ∧
        (∃ u ∈ (S.tpl i).core.verts, G.Adj v u) ∧
        (∀ A ∈ (S.tpl i).core.parts, (A.filter (G.Adj v)).card < s ^ 3 * t ^ (s - 1)) := by
    intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    have hmem := Finset.mem_filter.mp hi'.1
    refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun A hA ↦ ?_⟩
    by_contra hnbr
    push Not at hnbr
    rw [← ncard_mem_and_eq_card_filter] at hnbr
    exact hi'.2 (Finset.mem_filter.mpr
      ⟨hmem.1, fun hvcore ↦ hmem.2.1 ((S.tpl i).core_subset hvcore), A, hA, hnbr⟩)
  let pick : ℤ → V := fun i ↦
    if hi : i ∈ I_good then Classical.choose (hIgood_prop i hi).2.2.1 else v
  have hpick_mem : ∀ i ∈ I_good, pick i ∈ (S.tpl i).core.verts ∧ G.Adj v (pick i) := by
    intro i hi
    simp only [pick, hi, ↓reduceDIte]
    exact Classical.choose_spec (hIgood_prop i hi).2.2.1
  have hpick_inj : Set.InjOn pick (I_good : Set ℤ) := fun i hi j hj heq ↦
    S.eq_of_mem_verts (hIgood_prop i hi).1 (hIgood_prop j hj).1
      ((S.tpl i).core_subset (hpick_mem i hi).1)
      (heq ▸ (S.tpl j).core_subset (hpick_mem j hj).1)
  let Aset : Finset V := I_good.image pick
  have hcf : G.CliqueFree ((d + 1) * t) :=
    cliqueFree_of_completeEquipartiteNum_lt (by omega) htau
  obtain ⟨T, hTsub, hTindep⟩ := exists_indepSet_subset_of_cliqueFree_succ_mul G Aset hd ht hs hcf
    (by rw [Finset.card_image_of_injOn hpick_inj]; exact hIgood_card)
  let I'' : Finset ℤ := I_good.filter (fun i ↦ pick i ∈ T)
  have hI''_card : I''.card = s := by
    have himg : I''.image pick = T := by
      ext x
      simp only [Finset.mem_image, I'', Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hx⟩, h⟩ ↦ h ▸ hx, fun hx ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hTsub hx)
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
    rw [← Finset.card_image_of_injOn (hpick_inj.mono (Finset.filter_subset _ _)),
      himg, hTindep.card_eq]
  obtain ⟨idx, hidx_I'', hidx_inj, hidx_lt⟩ := exists_strictAnti_fin_of_card_eq hI''_card
  have hidx_good : ∀ k : Fin s, idx k ∈ I_good := fun k ↦ (Finset.mem_filter.mp (hidx_I'' k)).1
  let a : Fin s → V := fun k ↦ pick (idx k)
  have ha_core : ∀ k : Fin s, a k ∈ (S.tpl (idx k)).core.verts :=
    fun k ↦ (hpick_mem (idx k) (hidx_good k)).1
  have ha_indep : ∀ k₁ k₂ : Fin s, k₁ < k₂ → ¬ G.Adj (a k₁) (a k₂) := fun k₁ k₂ hlt ↦ by
    have hane : a k₁ ≠ a k₂ := fun heq ↦
      (ne_of_lt hlt) (hidx_inj (hpick_inj (hidx_good k₁) (hidx_good k₂) heq))
    exact hTindep.isIndepSet (Finset.mem_filter.mp (hidx_I'' k₁)).2
      (Finset.mem_filter.mp (hidx_I'' k₂)).2 hane
  have hAB_ex : ∀ k : Fin s, ∃ p : Finset V × Finset V,
      p.1 ∈ (S.tpl (idx k)).core.parts ∧ p.2 ∈ (S.tpl (idx k)).core.parts ∧
      p.1 ≠ p.2 ∧ a k ∈ p.1 := fun k ↦ by
    obtain ⟨A, hA, haA⟩ := (S.tpl (idx k)).core.mem_verts.mp (ha_core k)
    obtain ⟨B, hB, hBA, _⟩ := (S.tpl (idx k)).isStable.exists_other_part hd (by omega) A
    exact ⟨(A, B), hA, hB, hBA.symm, haA⟩
  let AB : Fin s → Finset V × Finset V := fun k ↦ Classical.choose (hAB_ex k)
  have hAB : ∀ k, (AB k).1 ∈ (S.tpl (idx k)).core.parts ∧
      (AB k).2 ∈ (S.tpl (idx k)).core.parts ∧ (AB k).1 ≠ (AB k).2 ∧ a k ∈ (AB k).1 :=
    fun k ↦ Classical.choose_spec (hAB_ex k)
  have hstep : ∀ m (hm : m ≤ s), ∃ Y : Fin m → Finset V,
      (∀ k : Fin m, Y k ⊆ (AB ⟨k.1, lt_of_lt_of_le k.2 hm⟩).2 ∧ (Y k).card = s ∧
        (∀ y ∈ Y k, ¬ G.Adj v y) ∧
        (∀ j : Fin s, j ≠ ⟨k.1, lt_of_lt_of_le k.2 hm⟩ → ∀ y ∈ Y k, ¬ G.Adj (a j) y)) ∧
      (∀ k₁ k₂ : Fin m, k₁ < k₂ → ∀ y₁ ∈ Y k₁, ∀ y₂ ∈ Y k₂, ¬ G.Adj y₁ y₂) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
    | succ m ih =>
      intro hms
      obtain ⟨Y, hY, hYY⟩ := ih (by omega)
      let km : Fin s := ⟨m, by omega⟩
      let Bm : Finset V := (AB km).2
      let X : Finset V := (Finset.univ : Finset (Fin m)).biUnion Y
      have hXcard : X.card ≤ (s - 1) * s := by
        calc X.card
            ≤ ∑ k : Fin m, (Y k).card := Finset.card_biUnion_le
          _ = ∑ _k : Fin m, s := Finset.sum_congr rfl fun k _ ↦ (hY k).2.1
          _ = m * s := by simp
          _ ≤ (s - 1) * s := Nat.mul_le_mul_right s (by omega)
      let badX : Finset V := X.biUnion (fun x ↦ Bm.filter (G.Adj x))
      have hbadX_card : badX.card ≤ (s - 1) * s ^ 2 * t ^ (s - 1) := by
        calc badX.card
            ≤ ∑ x ∈ X, (Bm.filter (G.Adj x)).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ X, (s * t ^ (s - 1)) := Finset.sum_le_sum fun x hx ↦ by
                obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
                let ks : Fin s := ⟨k.1, by omega⟩
                have hx_v : x ∈ (S.tpl (idx ks)).verts :=
                  (S.tpl (idx ks)).core_subset
                    ((S.tpl (idx ks)).core.mem_verts.mpr ⟨(AB ks).2, (hAB ks).2.1, (hY k).1 hxk⟩)
                rw [← ncard_mem_and_eq_card_filter]
                exact (h1.card_neighbors_lt_of_lt (hIgood_prop (idx km) (hidx_good km)).1
                  (hIgood_prop (idx ks) (hidx_good ks)).1 (hidx_lt (show ks < km from k.2))
                  hx_v (hAB km).2.1).le
          _ = X.card * (s * t ^ (s - 1)) := by simp
          _ ≤ (s - 1) * s * (s * t ^ (s - 1)) := Nat.mul_le_mul_right _ hXcard
          _ = (s - 1) * s ^ 2 * t ^ (s - 1) := by ring
      let badV : Finset V := Bm.filter (G.Adj v)
      have hbadV_card : badV.card ≤ s ^ 3 * t ^ (s - 1) :=
        ((hIgood_prop (idx km) (hidx_good km)).2.2.2 Bm (hAB km).2.1).le
      let others : Finset (Fin s) := Finset.univ.erase km
      let badA : Finset V := others.biUnion (fun j ↦ Bm.filter (G.Adj (a j)))
      have hbadA_card : badA.card ≤ (s - 1) * (s ^ 3 * t ^ (s - 1)) := by
        calc badA.card
            ≤ ∑ j ∈ others, (Bm.filter (G.Adj (a j))).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ others, (s ^ 3 * t ^ (s - 1)) := Finset.sum_le_sum fun j hj ↦ by
                have hidx_ne : idx j ≠ idx km := fun h ↦ (Finset.mem_erase.mp hj).1 (hidx_inj h)
                rw [← ncard_mem_and_eq_card_filter]
                exact (((TemplateSeq.is3Nice_iff S).mp h3).2
                  (idx j) (hIgood_prop (idx j) (hidx_good j)).1
                  (idx km) (hIgood_prop (idx km) (hidx_good km)).1
                  hidx_ne (a j) (ha_core j) Bm (hAB km).2.1).le
          _ = others.card * (s ^ 3 * t ^ (s - 1)) := by simp
          _ = (s - 1) * (s ^ 3 * t ^ (s - 1)) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ km), Finset.card_univ,
                  Fintype.card_fin]
      let bad : Finset V := badX ∪ (badV ∪ badA)
      have hbad_card : bad.card ≤ (s - 1) * s ^ 2 * t ^ (s - 1) + s ^ 4 * t ^ (s - 1) := by
        have hs4 : s ^ 3 * t ^ (s - 1) + (s - 1) * (s ^ 3 * t ^ (s - 1)) =
            s ^ 4 * t ^ (s - 1) := by
          calc s ^ 3 * t ^ (s - 1) + (s - 1) * (s ^ 3 * t ^ (s - 1))
              = (1 + (s - 1)) * (s ^ 3 * t ^ (s - 1)) := by rw [Nat.add_mul, one_mul]
            _ = s * (s ^ 3 * t ^ (s - 1)) := by rw [Nat.add_sub_of_le (by omega)]
            _ = s ^ 4 * t ^ (s - 1) := by ring
        calc bad.card
            ≤ badX.card + (badV ∪ badA).card := Finset.card_union_le _ _
          _ ≤ badX.card + (badV.card + badA.card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ (s - 1) * s ^ 2 * t ^ (s - 1) +
                (s ^ 3 * t ^ (s - 1) + (s - 1) * (s ^ 3 * t ^ (s - 1))) :=
              Nat.add_le_add hbadX_card (Nat.add_le_add hbadV_card hbadA_card)
          _ = (s - 1) * s ^ 2 * t ^ (s - 1) + s ^ 4 * t ^ (s - 1) := by rw [hs4]
      have hgood_card : s ≤ (Bm \ bad).card := by
        have hle := Finset.le_card_sdiff bad Bm
        have hBcard : Bm.card = w := (S.tpl (idx km)).core.card_mem_parts (hAB km).2.1
        omega
      obtain ⟨Ym, hYm_sub, hYm_card⟩ := Finset.exists_subset_card_eq hgood_card
      have hYm_B : Ym ⊆ Bm := fun y hy ↦ (Finset.mem_sdiff.mp (hYm_sub hy)).1
      have hYm_notbad : ∀ y ∈ Ym, y ∉ bad := fun y hy ↦ (Finset.mem_sdiff.mp (hYm_sub hy)).2
      let Y' : Fin (m + 1) → Finset V := fun k ↦ if hk : k.1 < m then Y ⟨k.1, hk⟩ else Ym
      refine ⟨Y', ?_, ?_⟩
      · intro k
        by_cases hk : k.1 < m
        · simpa [Y', hk] using hY ⟨k.1, hk⟩
        · have hklt : k.1 < m + 1 := k.2
          have heq : (⟨k.1, lt_of_lt_of_le k.2 hms⟩ : Fin s) = km :=
            Fin.ext (show k.1 = m by omega)
          simp only [Y', hk, ↓reduceDIte, heq]
          refine ⟨hYm_B, hYm_card, ?_, ?_⟩
          · exact fun y hy hadj ↦ hYm_notbad y hy
              (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hYm_B hy, hadj⟩)))
          · exact fun j hjne y hy hadj ↦ hYm_notbad y hy
              (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩,
                  Finset.mem_filter.mpr ⟨hYm_B hy, hadj⟩⟩)))
      · intro k₁ k₂ hlt y₁ hy₁ y₂ hy₂
        by_cases hk₂ : k₂.1 < m
        · have hk₁ : k₁.1 < m := lt_trans hlt hk₂
          simp only [Y', hk₁, hk₂, ↓reduceDIte] at hy₁ hy₂
          exact hYY ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ hlt y₁ hy₁ y₂ hy₂
        · have hk₁ : k₁.1 < m := by omega
          simp only [Y', hk₁, hk₂, ↓reduceDIte] at hy₁ hy₂
          exact fun hadj ↦ hYm_notbad y₂ hy₂
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨y₁, Finset.mem_biUnion.mpr ⟨⟨k₁.1, hk₁⟩, Finset.mem_univ _, hy₁⟩,
                Finset.mem_filter.mpr ⟨hYm_B hy₂, hadj⟩⟩))
  obtain ⟨Y, hY, hYY⟩ := hstep s le_rfl
  refine hG (radiusTwoTree_isIndContained_of_finset_witness hs v a Y
    (fun k ↦ (hpick_mem (idx k) (hidx_good k)).2) ha_indep
    (fun k ↦ (hY k).2.1) (fun k ↦ (hY k).2.2.1)
    (fun k y hy ↦ IsStableCore.adj_of_mem_parts_ne (hAB k).1 (hAB k).2.1 (hAB k).2.2.1
      (hAB k).2.2.2 ((hY k).1 hy))
    (fun k₁ k₂ hne y hy ↦ (hY k₂).2.2.2 k₁ hne y hy)
    (fun k y₁ hy₁ y₂ hy₂ ↦ (S.tpl (idx k)).isStable.not_adj_of_mem_same_part (hAB k).2.1
      ((hY k).1 hy₁) ((hY k).1 hy₂))
    hYY)

/-- **4-nice to 5-nice reduction.** For `1 ≤ d`, `1 ≤ w`, `1 ≤ t`, if every
5-nice `(w, t)`-template sequence in `G` is `k`-colorable, then every 4-nice `(w, t)`-template
sequence in `G` is `(2 * d * w * (d * t) ^ s * k)`-colorable. -/
theorem fiveNice {k : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (h5 : ∀ S' : TemplateSeq G s d w t, S'.Is5Nice → S'.support.Colorable k)
    (S : TemplateSeq G s d w t) (h4 : S.Is4Nice) :
    S.support.Colorable (2 * d * w * (d * t) ^ s * k) := by
  classical
  have hdt_pos : 1 ≤ (d * t) ^ s :=
    Nat.one_le_pow s (d * t) (le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hd ht))
  have hdw_pos : 1 ≤ d * w := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hd hw)
  have hm_pos : 1 ≤ d * w * (d * t) ^ s :=
    le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hdw_pos hdt_pos)
  let D : Digraph ℤ :=
    ⟨fun i j ↦ ∃ u ∈ (S.tpl i).core.verts, ∃ v ∈ (S.tpl j).core.verts, G.Adj u v⟩
  have hout : ∀ i ∈ S.indices,
      {j ∈ (S.indices : Set ℤ) | j ≠ i ∧ D.Adj i j}.ncard ≤ d * w * (d * t) ^ s - 1 := by
    intro i hi
    rw [ncard_coe_and_eq_card_filter]
    let f (u : V) : Finset ℤ :=
      S.indices.filter (fun j ↦ u ∉ (S.tpl j).verts ∧
        ∃ v ∈ (S.tpl j).core.verts, G.Adj u v)
    have hsub : S.indices.filter (fun j ↦ j ≠ i ∧ D.Adj i j) ⊆
        (S.tpl i).core.verts.biUnion f := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      obtain ⟨u, hu, v, hv, hadj⟩ := hj'.2.2
      refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hj'.1, ?_, v, hv, hadj⟩⟩
      exact S.not_mem_verts_of_ne hj'.1 hi hj'.2.1 ((S.tpl i).core_subset hu)
    have hmul_le : d * w * ((d * t) ^ s - 1) ≤ d * w * (d * t) ^ s - 1 := by
      have hadd : d * w * ((d * t) ^ s - 1) + d * w = d * w * (d * t) ^ s := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hdt_pos]
      omega
    calc (S.indices.filter (fun j ↦ j ≠ i ∧ D.Adj i j)).card
        ≤ ((S.tpl i).core.verts.biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ (S.tpl i).core.verts, (f u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (S.tpl i).core.verts, ((d * t) ^ s - 1) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hlt : (f u).card < (d * t) ^ s := by
              rw [← ncard_coe_and_eq_card_filter]
              exact ((TemplateSeq.is4Nice_iff S).mp h4).2 u (S.coreVerts_subset_vertexSet hi hu)
            omega
      _ = (S.tpl i).core.verts.card * ((d * t) ^ s - 1) := by simp
      _ = d * w * ((d * t) ^ s - 1) := by rw [(S.tpl i).core.card_verts]
      _ ≤ d * w * (d * t) ^ s - 1 := hmul_le
  obtain ⟨J, hJsub, _, hJcov, hJind⟩ := exists_indep_cover_of_digraph_outDegree_le hout
  have hcol := S.colorable_of_cover_restrict hJsub hJcov fun c ↦ by
    apply h5 (S.restrict (hJsub c))
    rw [TemplateSeq.is5Nice_iff]
    refine ⟨h4.restrict (hJsub c), fun i hi j hj hne u hu v hv hadj ↦ ?_⟩
    exact hJind c i hi j hj hne ⟨u, hu, v, hv, hadj⟩
  have hle : 2 * (d * w * (d * t) ^ s - 1) + 1 ≤ 2 * d * w * (d * t) ^ s := by
    have hassoc : 2 * d * w * (d * t) ^ s = 2 * (d * w * (d * t) ^ s) := by ring
    omega
  exact hcol.mono (Nat.mul_le_mul_right k hle)

/-- Chromatic-number form of `fiveNice`. -/
theorem fiveNice_chromaticNumber {k : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (h5 : ∀ S' : TemplateSeq G s d w t, S'.Is5Nice → S'.chromaticNumber ≤ k)
    (S : TemplateSeq G s d w t) (h4 : S.Is4Nice) :
    S.chromaticNumber ≤ (2 * d * w * (d * t) ^ s * k : ℕ) :=
  (S.chromaticNumber_le_iff_colorable _).mpr
    (fiveNice hd hw ht
      (fun S' hS' ↦ (S'.chromaticNumber_le_iff_colorable k).mp (h5 S' hS')) S h4)

end BasicReductions

end Papers.arxiv_2202_05557
