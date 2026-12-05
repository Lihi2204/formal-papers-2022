module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Lyndon-Word
   Representable Graphs", arXiv:2205.13752, https://arxiv.org/abs/2205.13752. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.Words.LyndonFactorization
public import PaperLib.Combinatorics.Words.Primitivity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Definitions, Basic Properties, and Tripartite / Hereditary Structure

This module formalizes Section 2 (`Basic Definitions and Notations`, lines 101–298) and the basic
structural propositions of Subsection 2.1 (`Main Results`, lines 324–354) of
*On Lyndon-Word Representable Graphs* (`arXiv:2205.13752`).

## Main declarations

- `Papers.«arxiv-2205.13752».lyndonGraph`, `Papers.«arxiv-2205.13752».IsLyndonRepresentable`:
  the Lyndon graph $G(w)$ on `Fin w.length` and the class of Lyndon-word representable graphs
  over an ordered alphabet `α`.
- `Papers.«arxiv-2205.13752».parikhGraph`, `Papers.«arxiv-2205.13752».IsParikhRepresentable`,
  `Papers.«arxiv-2205.13752».parikhGraph_fin_two_eq_lyndonGraph`,
  `Papers.«arxiv-2205.13752».isParikhRepresentable_two_iff_isLyndonRepresentable`:
  the Parikh-word graph and Remark 1 (equivalence with binary Lyndon representability).
- `Papers.«arxiv-2205.13752».exampleWordAbccab`,
  `Papers.«arxiv-2205.13752».lyndonGraph_exampleWordAbccab_adj_iff`,
  `Papers.«arxiv-2205.13752».card_edgeFinset_lyndonGraph_exampleWordAbccab`,
  `Papers.«arxiv-2205.13752».degrees_lyndonGraph_exampleWordAbccab`:
  the concrete `6`-vertex ternary example `w = abccab` and its TikZ edge diagram.
- `Papers.«arxiv-2205.13752».IsRSChordal`,
  `Papers.«arxiv-2205.13752».isRSChordal_four_one_iff_isChordal`:
  $(r, s)$-chordal graphs and equivalence of $(4, 1)$-chordality with `SimpleGraph.IsChordal`.
- `Papers.«arxiv-2205.13752».IsProperFactor`, `Papers.«arxiv-2205.13752».isProperFactor_tail`,
  `List.wordPow`, `Papers.«arxiv-2205.13752».wordPow_eq_replicate_flatten`,
  `Papers.«arxiv-2205.13752».isPrimitive_iff_forall_wordPow`,
  `List.IsRotated`, `List.IsRotated.setoid`,
  `Papers.«arxiv-2205.13752».isRotated_iff_conjugate`,
  `Papers.«arxiv-2205.13752».isLyndon_iff_isPrimitive_and_min_conjugate`,
  `Papers.«arxiv-2205.13752».chenFoxLyndon_unique`,
  `Papers.«arxiv-2205.13752».standardFactorization_iff`:
  word factors, powers, primitivity equivalence, conjugacy equivalence relation, and
  Chen–Fox–Lyndon / standard factorization bridges.
- `Papers.«arxiv-2205.13752».lyndonColoring`,
  `Papers.«arxiv-2205.13752».ternary_lyndon_tripartition`,
  `Papers.«arxiv-2205.13752».isLyndonRepresentable_ternary_colorable`,
  `Papers.«arxiv-2205.13752».IsLyndonRepresentable.of_embedding`,
  `Papers.«arxiv-2205.13752».not_isLyndonRepresentable_of_embedding`:
  ternary tripartition / `3`-colorability and hereditary closure under induced subgraphs.

## Source correspondence

Compiled source `main.tex` (`arXiv:2205.13752`):
- Definition `\label{firstdef:Lyndon}` (lines 101–142): `lyndonGraph`, `IsLyndonRepresentable`.
- Remark 1 (lines 145–152): `parikhGraph`, `IsParikhRepresentable`,
  `parikhGraph_fin_two_eq_lyndonGraph`, `isParikhRepresentable_two_iff_isLyndonRepresentable`.
- Example `\label{fig:results}` (lines 170–212): `exampleWordAbccab`,
  `lyndonGraph_exampleWordAbccab_adj_iff`, `card_edgeFinset_lyndonGraph_exampleWordAbccab`,
  `degrees_lyndonGraph_exampleWordAbccab`.
- Definition (lines 222–227): `IsRSChordal`, `isRSChordal_four_one_iff_isChordal`.
- Definitions (lines 229–272): `IsProperFactor`, `isProperFactor_tail`, `List.wordPow`,
  `wordPow_eq_replicate_flatten`, `isPrimitive_iff_forall_wordPow`, `List.IsRotated`,
  `List.IsRotated.setoid`, `isRotated_iff_conjugate`,
  `isLyndon_iff_isPrimitive_and_min_conjugate`.
- Theorem & Proposition (lines 277–298): `chenFoxLyndon_unique`, `standardFactorization_iff`,
  `standardFactorization_split`.
- Proposition (lines 324–343): `ternary_lyndon_tripartition`,
  `isLyndonRepresentable_ternary_colorable`.
- Corollary (lines 349–354): `IsLyndonRepresentable.of_embedding`,
  `not_isLyndonRepresentable_of_embedding`, `not_isLyndonRepresentable_of_induce`.

## Formalization notes

None in this module (Remark 2, Lemma 2, Main Theorem, Lemma 4, and `S(N; n, 0) = 1` are
addressed with explicit counterexamples, disproofs, and repairs in `CharacterizationAndErrata.lean`,
`StirlingAndConjectures.lean`, and `RealRootsDisproof.lean`).
-/

public section

namespace Papers.arxiv_2205_13752

open SimpleGraph List

/-! ### Lyndon Graphs and Lyndon-Word Representability (Definition `firstdef:Lyndon`) -/

section LyndonGraph

/-- The **Lyndon graph** `lyndonGraph w` associated with a finite word `w : List α` over a
strict-ordered alphabet `[LT α]`: vertices are positions `i : Fin w.length`, and `i` is adjacent
to `j` iff `w[i] w[j]` (when `i < j`) or `w[j] w[i]` (when `j < i`) is strictly increasing. -/
def lyndonGraph {α : Type*} [LT α] (w : List α) : SimpleGraph (Fin w.length) where
  Adj i j := (i.val < j.val ∧ w[i.val] < w[j.val]) ∨ (j.val < i.val ∧ w[j.val] < w[i.val])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨hlt, _⟩ ↦ Nat.lt_irrefl _ hlt)
    (fun ⟨hlt, _⟩ ↦ Nat.lt_irrefl _ hlt)⟩

/-- Definitional expansion of `lyndonGraph`. -/
theorem lyndonGraph_def {α : Type*} [LT α] (w : List α) :
    (lyndonGraph w).Adj = fun i j ↦
      (i.val < j.val ∧ w[i.val] < w[j.val]) ∨ (j.val < i.val ∧ w[j.val] < w[i.val]) := by
  rfl

/-- Adjacency characterization in `lyndonGraph w`. -/
@[simp, grind =]
theorem lyndonGraph_adj {α : Type*} [LT α] (w : List α) (i j : Fin w.length) :
    (lyndonGraph w).Adj i j ↔
      (i.val < j.val ∧ w[i.val] < w[j.val]) ∨ (j.val < i.val ∧ w[j.val] < w[i.val]) := by
  exact Iff.rfl

/-- For `i < j`, `(lyndonGraph w).Adj i j` holds iff `w[i.val] < w[j.val]`. -/
theorem lyndonGraph_adj_of_lt {α : Type*} [LT α] {w : List α} {i j : Fin w.length} (hij : i < j) :
    (lyndonGraph w).Adj i j ↔ w[i.val] < w[j.val] := by
  rw [lyndonGraph_adj]
  have hijv : i.val < j.val := hij
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 (Nat.not_lt_of_gt hijv)),
    fun h ↦ Or.inl ⟨hijv, h⟩⟩

/-- Decidability of adjacency in `lyndonGraph w`. -/
instance instDecidableRelLyndonGraphAdj {α : Type*} [LT α] [DecidableLT α] (w : List α) :
    DecidableRel (lyndonGraph w).Adj :=
  fun i j ↦ decidable_of_iff
    ((i.val < j.val ∧ w[i.val] < w[j.val]) ∨ (j.val < i.val ∧ w[j.val] < w[i.val]))
    (lyndonGraph_adj w i j).symm

/-- Neighbor finset formula in `lyndonGraph w`. -/
theorem neighborFinset_lyndonGraph {α : Type*} [LT α] [DecidableLT α] (w : List α)
    (i : Fin w.length) :
    (lyndonGraph w).neighborFinset i = Finset.univ.filter fun j : Fin w.length ↦
      (i.val < j.val ∧ w[i.val] < w[j.val]) ∨ (j.val < i.val ∧ w[j.val] < w[i.val]) := by
  ext j
  simp only [mem_neighborFinset, lyndonGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Vertex degree formula in `lyndonGraph w`. -/
theorem degree_lyndonGraph {α : Type*} [LT α] [DecidableLT α] (w : List α) (i : Fin w.length) :
    (lyndonGraph w).degree i = (Finset.univ.filter fun j : Fin w.length ↦
      (i.val < j.val ∧ w[i.val] < w[j.val]) ∨ (j.val < i.val ∧ w[j.val] < w[i.val])).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_lyndonGraph]

/-- Order-embedding an alphabet `α ↪o β` preserves the Lyndon graph up to canonical isomorphism. -/
def lyndonGraphMapOrderEmbedding {α β : Type*} [Preorder α] [Preorder β] (f : α ↪o β)
    (w : List α) : lyndonGraph w ≃g lyndonGraph (w.map f) where
  toFun i := i.cast (w.length_map f).symm
  invFun i := i.cast (w.length_map f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {i j} := by
    simp only [lyndonGraph_adj, getElem_map, f.lt_iff_lt]
    rfl

/-- Restricting a word `w` along a strictly monotone index map `σ : Fin m ↪o Fin w.length` yields
a word whose Lyndon graph is canonically isomorphic to the induced subgraph on `Set.range σ`. -/
noncomputable def lyndonGraphSubwordIso {α : Type*} [LT α] (w : List α) {m : ℕ}
    (σ : Fin m ↪o Fin w.length) :
    (lyndonGraph w).induce (Set.range σ) ≃g
      lyndonGraph (List.ofFn fun i : Fin m ↦ w[(σ i).val]) := by
  classical
  let preimg (v : Set.range σ) : Fin m := Classical.choose v.2
  have hpreimg (v : Set.range σ) : σ (preimg v) = v.1 := Classical.choose_spec v.2
  refine
    { toFun := fun v ↦ (preimg v).cast List.length_ofFn.symm
      invFun := fun i ↦ ⟨σ (i.cast List.length_ofFn), ⟨i.cast List.length_ofFn, rfl⟩⟩
      left_inv := fun v ↦ Subtype.ext (hpreimg v)
      right_inv := fun i ↦ by
        have hspec := σ.injective (hpreimg ⟨σ (i.cast List.length_ofFn),
          ⟨i.cast List.length_ofFn, rfl⟩⟩)
        simp [hspec]
      map_rel_iff' := fun {u v} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  change (lyndonGraph (List.ofFn fun i : Fin m ↦ w[(σ i).val])).Adj
    ((preimg u).cast List.length_ofFn.symm) ((preimg v).cast List.length_ofFn.symm) ↔
    ((lyndonGraph w).induce (Set.range σ)).Adj u v
  rw [lyndonGraph_adj, induce_adj, lyndonGraph_adj]
  simp only [Fin.val_cast, List.getElem_ofFn, Fin.eta, hpreimg]
  have hlt1 : (preimg u).val < (preimg v).val ↔ u.1.val < v.1.val := by
    have h1 : (preimg u).val < (preimg v).val ↔ preimg u < preimg v := Iff.rfl
    rw [h1, ← σ.lt_iff_lt, hpreimg u, hpreimg v]
    rfl
  have hlt2 : (preimg v).val < (preimg u).val ↔ v.1.val < u.1.val := by
    have h2 : (preimg v).val < (preimg u).val ↔ preimg v < preimg u := Iff.rfl
    rw [h2, ← σ.lt_iff_lt, hpreimg u, hpreimg v]
    rfl
  rw [hlt1, hlt2]

/-- A simple graph `G` is **Lyndon-word representable** over an ordered alphabet `α` if there
exists a finite word `w : List α` such that `G` is isomorphic to `lyndonGraph w`. -/
def IsLyndonRepresentable (α : Type*) [LT α] {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ w : List α, Nonempty (G ≃g lyndonGraph w)

/-- Definitional expansion of `IsLyndonRepresentable`. -/
theorem isLyndonRepresentable_def (α : Type*) [LT α] {V : Type*} (G : SimpleGraph V) :
    IsLyndonRepresentable α G = ∃ w : List α, Nonempty (G ≃g lyndonGraph w) := by
  rfl

/-- Logical characterization of `IsLyndonRepresentable`. -/
@[grind =]
theorem isLyndonRepresentable_iff (α : Type*) [LT α] {V : Type*} (G : SimpleGraph V) :
    IsLyndonRepresentable α G ↔ ∃ w : List α, Nonempty (G ≃g lyndonGraph w) := by
  exact Iff.rfl

/-- Every Lyndon graph `lyndonGraph w` is trivially Lyndon-word representable over `α`. -/
theorem isLyndonRepresentable_lyndonGraph {α : Type*} [LT α] (w : List α) :
    IsLyndonRepresentable α (lyndonGraph w) :=
  ⟨w, ⟨Iso.refl⟩⟩

/-- Lyndon-word representability is invariant under graph isomorphism. -/
theorem IsLyndonRepresentable.of_iso {α : Type*} [LT α] {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsLyndonRepresentable α G) :
    IsLyndonRepresentable α H :=
  let ⟨w, ⟨φ⟩⟩ := hG
  ⟨w, ⟨e.symm.trans φ⟩⟩

/-- Graph isomorphisms preserve and reflect Lyndon-word representability. -/
theorem Iso.isLyndonRepresentable_iff {α : Type*} [LT α] {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsLyndonRepresentable α G ↔ IsLyndonRepresentable α H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- An order-embedding `α ↪o β` of alphabets transfers Lyndon-word representability from `α` to
`β`. -/
theorem IsLyndonRepresentable.map_orderEmbedding {α β : Type*} [Preorder α] [Preorder β]
    (f : α ↪o β) {V : Type*} {G : SimpleGraph V} (h : IsLyndonRepresentable α G) :
    IsLyndonRepresentable β G :=
  let ⟨w, ⟨e⟩⟩ := h
  ⟨w.map f, ⟨e.trans (lyndonGraphMapOrderEmbedding f w)⟩⟩

/-- **Hereditary closure (Embedding)**: every graph embedding as an induced subgraph of a
Lyndon-word representable graph is also Lyndon-word representable over the same alphabet. -/
theorem IsLyndonRepresentable.of_embedding {α : Type*} [LT α] {V W : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (hG : IsLyndonRepresentable α G) :
    IsLyndonRepresentable α H := by
  rcases hG with ⟨w, ⟨e⟩⟩
  let g : W → Fin w.length := fun x ↦ e (f x)
  have hg_inj : Function.Injective g := e.injective.comp f.injective
  have : Finite W := Finite.of_injective g hg_inj
  cases nonempty_fintype W
  classical
  let S : Finset (Fin w.length) := Finset.univ.image g
  let σ : Fin S.card ↪o Fin w.length := S.orderEmbOfFin rfl
  have hmem (x : W) : g x ∈ Set.range σ := by
    have hgx : g x ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ x)
    rw [← Finset.image_orderEmbOfFin_univ (s := S) rfl] at hgx
    rcases Finset.mem_image.mp hgx with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  have hbij : Function.Bijective (fun x : W ↦ (⟨g x, hmem x⟩ : Set.range σ)) := by
    refine ⟨fun x y hxy ↦ hg_inj (Subtype.ext_iff.mp hxy), ?_⟩
    rintro ⟨y, k, rfl⟩
    have hyS : S.orderEmbOfFin rfl k ∈ S := S.orderEmbOfFin_mem rfl k
    rcases Finset.mem_image.mp hyS with ⟨x, _, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let e₁ : H ≃g (lyndonGraph w).induce (Set.range σ) :=
    { toEquiv := Equiv.ofBijective _ hbij
      map_rel_iff' := fun {x y} ↦ by
        change (lyndonGraph w).Adj (g x) (g y) ↔ H.Adj x y
        exact (e.map_adj_iff).trans f.map_adj_iff }
  exact ⟨List.ofFn (fun i : Fin S.card ↦ w[(σ i).val]),
    ⟨e₁.trans (lyndonGraphSubwordIso w σ)⟩⟩

/-- Induced subgraphs of Lyndon-word representable graphs are Lyndon-word representable. -/
theorem IsLyndonRepresentable.induce {α : Type*} [LT α] {V : Type*} {G : SimpleGraph V}
    (hG : IsLyndonRepresentable α G) (S : Set V) : IsLyndonRepresentable α (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- **Corollary (Hereditary non-representability)**: if an induced subgraph `H ↪g G` is not
Lyndon-word representable over `α`, then `G` is not Lyndon-word representable over `α`. -/
theorem not_isLyndonRepresentable_of_embedding {α : Type*} [LT α] {V W : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (hH : ¬ IsLyndonRepresentable α H) :
    ¬ IsLyndonRepresentable α G :=
  fun hG ↦ hH (hG.of_embedding f)

/-- Induced-set version of hereditary non-representability. -/
theorem not_isLyndonRepresentable_of_induce {α : Type*} [LT α] {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : ¬ IsLyndonRepresentable α (G.induce S)) :
    ¬ IsLyndonRepresentable α G :=
  fun hG ↦ hS (hG.induce S)

end LyndonGraph

/-! ### Parikh-Word Representability and Binary Equivalence (Remark 1) -/

section ParikhGraph

/-- The **Parikh-word graph** `parikhGraph w` (Bera–Mahalingam 2016) of a word `w : List (Fin n)`
over the ordered `n`-letter alphabet `{0, …, n - 1}`: `i` and `j` are adjacent iff they form a
scattered subword `r (r + 1)` (i.e. `i < j ∧ w[i].val + 1 = w[j].val` or symmetrically). -/
def parikhGraph {n : ℕ} (w : List (Fin n)) : SimpleGraph (Fin w.length) where
  Adj i j :=
    (i.val < j.val ∧ w[i.val].val + 1 = w[j.val].val) ∨
      (j.val < i.val ∧ w[j.val].val + 1 = w[i.val].val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨hlt, _⟩ ↦ Nat.lt_irrefl _ hlt)
    (fun ⟨hlt, _⟩ ↦ Nat.lt_irrefl _ hlt)⟩

/-- Definitional expansion of `parikhGraph`. -/
theorem parikhGraph_def {n : ℕ} (w : List (Fin n)) :
    (parikhGraph w).Adj = fun i j ↦
      (i.val < j.val ∧ w[i.val].val + 1 = w[j.val].val) ∨
        (j.val < i.val ∧ w[j.val].val + 1 = w[i.val].val) := by
  rfl

/-- Adjacency characterization in `parikhGraph w`. -/
@[simp, grind =]
theorem parikhGraph_adj {n : ℕ} (w : List (Fin n)) (i j : Fin w.length) :
    (parikhGraph w).Adj i j ↔
      (i.val < j.val ∧ w[i.val].val + 1 = w[j.val].val) ∨
        (j.val < i.val ∧ w[j.val].val + 1 = w[i.val].val) := by
  exact Iff.rfl

/-- Decidability of adjacency in `parikhGraph w`. -/
instance instDecidableRelParikhGraphAdj {n : ℕ} (w : List (Fin n)) :
    DecidableRel (parikhGraph w).Adj :=
  fun i j ↦ decidable_of_iff
    ((i.val < j.val ∧ w[i.val].val + 1 = w[j.val].val) ∨
      (j.val < i.val ∧ w[j.val].val + 1 = w[i.val].val))
    (parikhGraph_adj w i j).symm

/-- A simple graph `G` is **Parikh-word representable** over `n` letters if `G ≃g parikhGraph w`
for some `w : List (Fin n)`. -/
def IsParikhRepresentable (n : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ w : List (Fin n), Nonempty (G ≃g parikhGraph w)

/-- Definitional expansion of `IsParikhRepresentable`. -/
theorem isParikhRepresentable_def (n : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsParikhRepresentable n G = ∃ w : List (Fin n), Nonempty (G ≃g parikhGraph w) := by
  rfl

/-- Logical characterization of `IsParikhRepresentable`. -/
@[simp, grind =]
theorem isParikhRepresentable_iff (n : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsParikhRepresentable n G ↔ ∃ w : List (Fin n), Nonempty (G ≃g parikhGraph w) := by
  exact Iff.rfl

private lemma fin_two_lt_iff_succ_eq (a b : Fin 2) : a < b ↔ a.val + 1 = b.val := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Binary Parikh–Lyndon graph identity**: over a `2`-letter alphabet `Fin 2`, `parikhGraph w`
and `lyndonGraph w` have identical edge sets. -/
theorem parikhGraph_fin_two_eq_lyndonGraph (w : List (Fin 2)) :
    parikhGraph w = lyndonGraph w := by
  ext i j
  simp only [parikhGraph_adj, lyndonGraph_adj, fin_two_lt_iff_succ_eq]

/-- **Binary Parikh–Lyndon representability equivalence**: over a `2`-letter alphabet, a graph is
Parikh-word representable if and only if it is binary Lyndon-word representable. -/
theorem isParikhRepresentable_two_iff_isLyndonRepresentable {V : Type*} (G : SimpleGraph V) :
    IsParikhRepresentable 2 G ↔ IsLyndonRepresentable (Fin 2) G := by
  simp only [isParikhRepresentable_iff, isLyndonRepresentable_iff,
    parikhGraph_fin_two_eq_lyndonGraph]

end ParikhGraph

/-! ### Worked Example `w = abccab` (Figure `fig:results`) -/

section ExampleFigResults

/-- The ternary word `w = abccab`, encoded over `Fin 3` with `0 < 1 < 2` representing
`a ≺ b ≺ c`. -/
def exampleWordAbccab : List (Fin 3) := [0, 1, 2, 2, 0, 1]

/-- Length of `exampleWordAbccab`. -/
theorem exampleWordAbccab_length : exampleWordAbccab.length = 6 := by
  rfl

/-- Exact edge list of `lyndonGraph exampleWordAbccab`: the `7` edges are `{0, 1}`, `{0, 2}`,
`{0, 3}`, `{0, 5}`, `{1, 2}`, `{1, 3}`, `{4, 5}` (corresponding to `{1, 2}`, `{1, 3}`, `{1, 4}`,
`{1, 6}`, `{2, 3}`, `{2, 4}`, `{5, 6}` in `1`-based labels). -/
theorem lyndonGraph_exampleWordAbccab_adj_iff (i j : Fin 6) :
    (lyndonGraph exampleWordAbccab).Adj (i.cast exampleWordAbccab_length.symm)
        (j.cast exampleWordAbccab_length.symm) ↔
      ({i, j} : Finset (Fin 6)) ∈
        ({ {0, 1}, {0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 3}, {4, 5} } :
          Finset (Finset (Fin 6))) := by
  fin_cases i <;> fin_cases j <;> decide

/-- `lyndonGraph exampleWordAbccab` has exactly `7` edges. -/
theorem card_edgeFinset_lyndonGraph_exampleWordAbccab :
    (lyndonGraph exampleWordAbccab).edgeFinset.card = 7 := by
  decide

/-- Vertex degrees of `lyndonGraph exampleWordAbccab` (`[4, 3, 2, 2, 1, 2]`). -/
theorem degrees_lyndonGraph_exampleWordAbccab :
    let d := (lyndonGraph exampleWordAbccab).degree
    let c := fun i : Fin 6 ↦ i.cast exampleWordAbccab_length.symm
    d (c 0) = 4 ∧ d (c 1) = 3 ∧ d (c 2) = 2 ∧ d (c 3) = 2 ∧ d (c 4) = 1 ∧ d (c 5) = 2 := by
  decide

end ExampleFigResults

/-! ### `(r, s)`-Chordality and Chordality Bridge -/

section RSChordal

/-- A simple graph `G` is **(r, s)-chordal** if every simple cycle in `G` of length at least `r`
possesses at least `s` chords. -/
def IsRSChordal {V : Type*} (G : SimpleGraph V) (r s : ℕ) : Prop :=
  ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → r ≤ c.length → s ≤ {e : Sym2 V | c.IsChord e}.ncard

/-- Definitional expansion of `IsRSChordal`. -/
theorem isRSChordal_def {V : Type*} (G : SimpleGraph V) (r s : ℕ) :
    IsRSChordal G r s =
      (∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄,
        c.IsCycle → r ≤ c.length → s ≤ {e : Sym2 V | c.IsChord e}.ncard) := by
  rfl

/-- Logical characterization of `IsRSChordal`. -/
@[grind =]
theorem isRSChordal_iff {V : Type*} {G : SimpleGraph V} {r s : ℕ} :
    IsRSChordal G r s ↔
      ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄,
        c.IsCycle → r ≤ c.length → s ≤ {e : Sym2 V | c.IsChord e}.ncard := by
  exact Iff.rfl

/-- Monotonicity of `(r, s)`-chordality: increasing `r` or decreasing `s` weakens the condition. -/
theorem IsRSChordal.mono {V : Type*} {G : SimpleGraph V} {r r' s s' : ℕ}
    (hr : r ≤ r') (hs : s' ≤ s) (hG : IsRSChordal G r s) : IsRSChordal G r' s' :=
  fun _ _ hc hlen ↦ le_trans hs (hG hc (le_trans hr hlen))

private lemma finite_isChord {V : Type*} {G : SimpleGraph V} {u : V} (c : G.Walk u u) :
    {e : Sym2 V | c.IsChord e}.Finite := by
  classical
  refine ((c.support.toFinset.sym2).finite_toSet).subset fun e he ↦ ?_
  induction e with | h a b =>
  change c.IsChord s(a, b) at he
  rw [Walk.isChord_sym2Mk] at he
  rw [Finset.mem_coe, Finset.mem_sym2_iff]
  rintro x hx
  simp only [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact List.mem_toFinset.mpr he.2.2.1
  · exact List.mem_toFinset.mpr he.2.2.2

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves `(r, s)`-chordality. -/
theorem IsRSChordal.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r s : ℕ} (hH : IsRSChordal H r s) (f : G ↪g H) : IsRSChordal G r s := by
  intro u c hc hlen
  have hc' : (c.map f.toHom).IsCycle := hc.map f.injective
  have hlen' : r ≤ (c.map f.toHom).length := by simpa using hlen
  have hcard' : s ≤ {e : Sym2 W | (c.map f.toHom).IsChord e}.ncard := hH hc' hlen'
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have himg : Sym2.map f '' {e : Sym2 V | c.IsChord e} =
      {e : Sym2 W | (c.map f.toHom).IsChord e} := by
    ext e'
    induction e' with | h x y =>
    constructor
    · rintro ⟨e, he, heq⟩
      induction e with | h a b =>
      change c.IsChord s(a, b) at he
      rw [Walk.isChord_sym2Mk] at he
      change (c.map f.toHom).IsChord s(x, y)
      rw [← heq, Sym2.map_mk, Walk.isChord_sym2Mk]
      refine ⟨f.map_adj_iff.2 he.1, ?_,
        Walk.support_map _ _ ▸ List.mem_map_of_mem he.2.2.1,
        Walk.support_map _ _ ▸ List.mem_map_of_mem he.2.2.2⟩
      rw [Walk.edges_map, List.mem_map]
      rintro ⟨e0, he0, he0eq⟩
      induction e0 with | h p q =>
      have hpq : s(p, q) = s(a, b) := hinj he0eq
      exact he.2.1 (hpq ▸ he0)
    · intro hch
      change (c.map f.toHom).IsChord s(x, y) at hch
      rw [Walk.isChord_sym2Mk] at hch
      have hx : x ∈ f '' {v | v ∈ c.support} := by
        simpa [Walk.support_map] using hch.2.2.1
      have hy : y ∈ f '' {v | v ∈ c.support} := by
        simpa [Walk.support_map] using hch.2.2.2
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      refine ⟨s(a, b), ?_, rfl⟩
      change c.IsChord s(a, b)
      rw [Walk.isChord_sym2Mk]
      refine ⟨f.map_adj_iff.1 hch.1, ?_, ha, hb⟩
      intro hmem
      exact hch.2.1 (Walk.edges_map _ _ ▸ List.mem_map_of_mem hmem)
  have hncard : {e : Sym2 V | c.IsChord e}.ncard =
      {e : Sym2 W | (c.map f.toHom).IsChord e}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ hinj]
  omega

/-- Induced subgraphs preserve `(r, s)`-chordality. -/
theorem IsRSChordal.induce {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (hG : IsRSChordal G r s) (S : Set V) : IsRSChordal (G.induce S) r s :=
  hG.of_embedding (Embedding.induce S)

/-- Graph isomorphisms preserve and reflect `(r, s)`-chordality. -/
theorem Iso.isRSChordal_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r s : ℕ} (e : G ≃g H) : IsRSChordal G r s ↔ IsRSChordal H r s :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- `(4, 1)`-chordality coincides with `SimpleGraph.IsChordal`. -/
theorem isRSChordal_four_one_iff_isChordal {V : Type*} {G : SimpleGraph V} :
    IsRSChordal G 4 1 ↔ G.IsChordal := by
  rw [isRSChordal_iff, SimpleGraph.isChordal_iff_exists_isChord]
  constructor
  · intro h u c hc hlen
    have h1 := h hc hlen
    exact (Set.ncard_pos (finite_isChord c)).mp (by omega)
  · intro h u c hc hlen
    obtain ⟨e, he⟩ := h hc hlen
    exact Nat.succ_le_of_lt ((Set.ncard_pos (finite_isChord c)).mpr ⟨e, he⟩)

/-- Every chordal graph is `(r, 1)`-chordal for all `r ≥ 4`. -/
theorem IsChordal.isRSChordal {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal)
    {r : ℕ} (hr : 4 ≤ r) : IsRSChordal G r 1 :=
  (isRSChordal_four_one_iff_isChordal.mpr hG).mono hr le_rfl

end RSChordal

/-! ### Word Factors, Powers, Conjugacy, and Lyndon Factorizations -/

section WordsAndFactorizations

/-- `u` is a **proper factor** of `w` if `u` is an infix factor of `w` with `u ≠ w`. -/
def IsProperFactor {α : Type*} (u w : List α) : Prop :=
  u <:+: w ∧ u ≠ w

/-- Definitional expansion of `IsProperFactor`. -/
theorem isProperFactor_def {α : Type*} (u w : List α) :
    IsProperFactor u w = (u <:+: w ∧ u ≠ w) := by
  rfl

/-- Logical characterization of `IsProperFactor`. -/
@[simp, grind =]
theorem isProperFactor_iff {α : Type*} {u w : List α} :
    IsProperFactor u w ↔ u <:+: w ∧ u ≠ w := by
  exact Iff.rfl

/-- The tail `t` is a proper factor of any `cons` word `a :: t`. -/
theorem isProperFactor_tail {α : Type*} (a : α) (t : List α) : IsProperFactor t (a :: t) :=
  ⟨List.suffix_cons a t |>.isInfix, fun h ↦ by
    have := congrArg List.length h; simp at this⟩

/-- `w.wordPow k` equals `(List.replicate k w).flatten`. -/
theorem wordPow_eq_replicate_flatten {α : Type*} (w : List α) (k : ℕ) :
    w.wordPow k = (List.replicate k w).flatten := by
  induction k with
  | zero => rw [List.wordPow_zero]; rfl
  | succ k ih => rw [List.wordPow_succ, List.replicate_succ, List.flatten_cons, ih]

/-- **Equivalence of rotation primitivity and power-free primitivity**: a finite word `w : List α`
is primitive (`List.IsPrimitive w`) if and only if `w` is nonempty and every representation
`w = u.wordPow n` with `u ≠ []` satisfies `n = 1`. -/
theorem isPrimitive_iff_forall_wordPow {α : Type*} {w : List α} :
    List.IsPrimitive w ↔
      w ≠ [] ∧ ∀ (u : List α) (n : ℕ), u ≠ [] → w = u.wordPow n → n = 1 := by
  rw [List.isPrimitive_iff_forall_eq_wordPow]
  refine and_congr_right fun hw ↦ ⟨fun h u n _ hpow ↦ (h u n hpow).2, fun h u n hpow ↦ ?_⟩
  have hu : u ≠ [] := by
    rintro rfl; rw [List.wordPow_nil] at hpow; exact hw hpow
  have hn := h u n hu hpow
  subst hn; exact ⟨by simpa [List.wordPow_one] using hpow.symm, rfl⟩

/-- **Word conjugacy (`List.IsRotated`)**: `u ~r w` holds if and only if `w = w₁ ++ w₂` and
`u = w₂ ++ w₁` for some words `w₁, w₂` (`main.tex:257-260`). -/
theorem isRotated_iff_conjugate {α : Type*} {u w : List α} :
    u ~r w ↔ ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧ u = w₂ ++ w₁ := by
  rw [List.isRotated_iff_exists_append]
  exact ⟨fun ⟨w₂, w₁, hu, hw⟩ ↦ ⟨w₁, w₂, hw, hu⟩, fun ⟨w₁, w₂, hw, hu⟩ ↦ ⟨w₂, w₁, hu, hw⟩⟩

/-- Equivalence with the paper's conjugacy-class definition of Lyndon words (`main.tex:267-272`):
over a linear order, `w` is a Lyndon word iff `w` is primitive and strictly smaller than every
distinct conjugate (`u ~r w`). -/
theorem isLyndon_iff_isPrimitive_and_min_conjugate {α : Type*} [LinearOrder α]
    {w : List α} :
    List.IsLyndon w ↔ List.IsPrimitive w ∧ ∀ u : List α, u ~r w → u ≠ w → w < u := by
  rw [List.isLyndon_iff_isPrimitive_and_lt_rotation]
  refine and_congr_right fun hprim ↦ ⟨fun h u hu hne ↦ ?_, fun h u hu hne ↦ ?_⟩
  · rcases List.isRotated_iff_mod.mp hu.symm with ⟨k, _, rfl⟩
    have hpos : 0 < w.length := hprim.length_pos
    rcases eq_or_lt_of_le ‹k ≤ w.length› with rfl | hk
    · rw [List.rotate_length] at hne; exact absurd rfl hne
    · exact h _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) hne
  · rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
    exact h _ (List.IsRotated.forall w k) hne

/-- **Chen–Fox–Lyndon Factorization Theorem**: every word over a linearly ordered alphabet admits
a unique non-increasing factorization into Lyndon words. -/
theorem chenFoxLyndon_unique {α : Type*} [LinearOrder α] (w : List α) :
    ∃! L : List (List α), List.IsLyndonFactorization w L :=
  List.existsUnique_isLyndonFactorization w

/-- **Standard Factorization Characterization**: `w` is a Lyndon word iff `w` has length `1` or
splits as `r ++ s` with `r, s` Lyndon words satisfying `r < s`. -/
theorem standardFactorization_iff {α : Type*} [LinearOrder α] {w : List α} :
    List.IsLyndon w ↔
      w.length = 1 ∨ ∃ r s : List α, List.IsLyndon r ∧ List.IsLyndon s ∧ r < s ∧ w = r ++ s :=
  List.isLyndon_iff_singleton_or_exists_append_lt

/-- **Standard Factorization Splitting**: if `w = r ++ s` is Lyndon with `r ≠ []` and `s` Lyndon
of maximal length among proper Lyndon suffixes of `w`, then `r` is Lyndon and `r < w ∧ w < s`. -/
theorem standardFactorization_split {α : Type*} [LinearOrder α] {w r s : List α}
    (hw : List.IsLyndon w) (hr : r ≠ []) (hs : List.IsLyndon s) (hrs : w = r ++ s)
    (hmax : ∀ r' s' : List α, r' ≠ [] → List.IsLyndon s' → w = r' ++ s' → s'.length ≤ s.length) :
    List.IsLyndon r ∧ r < w ∧ w < s :=
  List.isLyndon_split_longest_suffix hw hr hs hrs hmax

end WordsAndFactorizations

/-! ### Tripartite / Coloring Structure of Lyndon Graphs (Proposition at lines 324–343) -/

section TripartitionAndColoring

/-- Canonical proper coloring of `lyndonGraph w` by the letter `w[i]` at vertex `i`. -/
def lyndonColoring {α : Type*} [Preorder α] (w : List α) : (lyndonGraph w).Coloring α :=
  Coloring.mk (fun i ↦ w[i.val]) fun hadj hEq ↦ by
    rw [lyndonGraph_adj] at hadj
    rcases hadj with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · exact lt_irrefl _ (hEq ▸ hlt)
    · exact lt_irrefl _ (hEq ▸ hlt)

@[simp]
theorem lyndonColoring_apply {α : Type*} [Preorder α] (w : List α) (i : Fin w.length) :
    lyndonColoring w i = w[i.val] := by
  rfl

/-- Every letter fiber `{i | w[i] = a}` in `lyndonGraph w` is an independent set. -/
theorem isIndepSet_letterFiber {α : Type*} [Preorder α] (w : List α) (a : α) :
    (lyndonGraph w).IsIndepSet {i : Fin w.length | w[i.val] = a} := by
  intro i hi j hj _ hadj
  have hij : w[i.val] = w[j.val] := hi.trans hj.symm
  exact (lyndonColoring w).valid hadj hij

/-- Every Lyndon-word representable graph over a finite preordered alphabet `α` is
`Fintype.card α`-colorable. -/
theorem isLyndonRepresentable_colorable {α : Type*} [Fintype α] [Preorder α] {V : Type*}
    {G : SimpleGraph V} (hG : IsLyndonRepresentable α G) : G.Colorable (Fintype.card α) := by
  rcases hG with ⟨w, ⟨e⟩⟩
  exact ((lyndonColoring w).comap e.toHom).colorable

/-- **Ternary Tripartition**: for any ternary word `w : List (Fin 3)`, the letter fibers
`A = {i | w[i] = 0}`, `B = {j | w[j] = 1}`, and `C = {k | w[k] = 2}` form a pairwise disjoint
independent tripartition covering all vertices of `lyndonGraph w`. -/
theorem ternary_lyndon_tripartition (w : List (Fin 3)) :
    let A : Set (Fin w.length) := {i | w[i.val] = 0}
    let B : Set (Fin w.length) := {j | w[j.val] = 1}
    let C : Set (Fin w.length) := {k | w[k.val] = 2}
    (lyndonGraph w).IsIndepSet A ∧ (lyndonGraph w).IsIndepSet B ∧ (lyndonGraph w).IsIndepSet C ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ := by
  refine ⟨isIndepSet_letterFiber w 0, isIndepSet_letterFiber w 1, isIndepSet_letterFiber w 2,
    ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun i hiA hiB ↦ by simp_all
  · exact Set.disjoint_left.mpr fun i hiA hiC ↦ by simp_all
  · exact Set.disjoint_left.mpr fun i hiB hiC ↦ by simp_all
  · ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hlt : (w[i.val]).val < 3 := (w[i.val]).isLt
    rcases (by omega : w[i.val] = 0 ∨ w[i.val] = 1 ∨ w[i.val] = 2) with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right; exact h

/-- Every ternary Lyndon-word representable graph is `3`-colorable (tripartite). -/
theorem isLyndonRepresentable_ternary_colorable {V : Type*} {G : SimpleGraph V}
    (hG : IsLyndonRepresentable (Fin 3) G) : G.Colorable 3 := by
  simpa using isLyndonRepresentable_colorable hG

end TripartitionAndColoring

end Papers.arxiv_2205_13752
