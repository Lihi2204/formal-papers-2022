module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.JumpGraph
public import PaperLib.Combinatorics.SimpleGraph.LineGraphIso

import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for Iterated Jump Graphs

This module formalizes the foundational definitions and Section 2 results of Fran Herr and Legrand
Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), built on canonical `SimpleGraph`,
`SimpleGraph.jumpGraph`, `SimpleGraph.quotientGraph`, `SimpleGraph.IsContained`, and
`SimpleGraph.IsIndContained` carriers under standard Lean axioms:

1. **Iterated jump graphs**: `iteratedJumpPair`, `IteratedJumpVert`, `iteratedJumpGraph`
   ($J^0(G) = G$, $J^{k+1}(G) = J(J^k(G))$), functoriality along copies, induced embeddings, and
   isomorphisms, and isolated-vertex support invariance for `k ≥ 1`.
2. **Dissipation and dissipation number**: `Dissipates` and `dissipationNumber` ($d(G) :
   \mathbb{N}_\infty$), including `dissipationNumber_succ`, `dissipationNumber_support_eq`, and
   empty/edgeless values.
3. **Quotient graphs and snipped subgraphs**: `IsQuotientGraph` (using `SimpleGraph.quotientGraph`)
   and `IsSnippedSubgraph`, transitivity, edge-preserving preimage subgraphs of quotients,
   subgraph monotonicity `isContained_jumpGraph_of_isSnippedSubgraph` ($H$ snipped in $G \implies
   J(H) \sqsubseteq J(G)$), `dissipationNumber_le_of_isSnippedSubgraph`, and
   `dissipationNumber_eq_top_of_isSnippedSubgraph`.
4. **Backward containment and accumulation**: `isContained_of_isIndContained_jumpGraph`,
   `Accumulates`, and the concrete witnesses from `fig:snipped_example`.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 2 & Section 4.1):
  - Definition `\ref{mypick}`: `SimpleGraph.jumpGraph` (`PaperLib`).
  - Lemma `\ref{Lemma: J(H)_subgraph_of_J(G)}`: `isIndContained_jumpGraph_of_isContained`.
  - Lemma `\ref{Lemma: H_subgraph_of_G}`: `isContained_of_isIndContained_jumpGraph`.
  - Iterated jump graph & dissipation definitions: `iteratedJumpGraph`, `Dissipates`,
    `dissipationNumber`.
  - Quotient graph & Definition `\ref{defn:snipped}`: `IsQuotientGraph`, `IsSnippedSubgraph`.
  - Example (`fig:snipped_example`): `figSnippedG`, `figSnippedH1`, `figSnippedH2`, `figSnippedH3`,
    and snipped-subgraph proofs.
  - Lemma `\ref{Lemma: baby}`: `exists_le_card_edgeFinset_quotientGraph`.
  - Lemma `\ref{Lemma: H_snipped_of_G, J(H)_in_J(G)}`:
    `isContained_jumpGraph_of_isSnippedSubgraph`.
  - Proposition `\ref{Prop: subgraph-d-value}`: `dissipationNumber_le_of_isSnippedSubgraph`.
  - Corollary `\ref{Corollary: snipped_d=infinity}`:
    `dissipationNumber_eq_top_of_isSnippedSubgraph`.
  - Section 4.1 Accumulation definition: `Accumulates`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset

universe u

/-! ### 1. Iterated Jump Graphs -/

section IteratedJump

/-- Recursive pair `(IteratedJumpVert G k, iteratedJumpGraph G k)` defining $J^k(G)$. -/
@[expose] public def iteratedJumpPair {V : Type u} (G : SimpleGraph V) :
    ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 => let p := iteratedJumpPair G k; ⟨p.2.edgeSet, p.2.jumpGraph⟩

/-- Vertex type of the $k^{\text{th}}$ iterated jump graph $J^k(G)$. -/
@[expose] public def IteratedJumpVert {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u :=
  (iteratedJumpPair G k).1

/-- The $k^{\text{th}}$ iterated jump graph $J^k(G)$: $J^0(G) = G$ and
$J^{k+1}(G) = J(J^k(G))$. -/
@[expose] public def iteratedJumpGraph {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (IteratedJumpVert G k) :=
  (iteratedJumpPair G k).2

public section

lemma iteratedJumpGraph_zero_eq {V : Type*} (G : SimpleGraph V) :
    iteratedJumpGraph G 0 = G := rfl

lemma iteratedJumpGraph_succ_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    iteratedJumpGraph G (k + 1) = (iteratedJumpGraph G k).jumpGraph := rfl

private lemma iteratedJumpPair_succ {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iteratedJumpPair G (k + 1) = iteratedJumpPair G.jumpGraph k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (⟨(iteratedJumpPair G (k + 1)).2.edgeSet, (iteratedJumpPair G (k + 1)).2.jumpGraph⟩ :
      Σ W : Type u, SimpleGraph W) =
      ⟨(iteratedJumpPair G.jumpGraph k).2.edgeSet, (iteratedJumpPair G.jumpGraph k).2.jumpGraph⟩
    rw [ih]

private def isoOfSigmaEq {p q : Σ W : Type u, SimpleGraph W} (h : p = q) :
    p.2 ≃g q.2 where
  toEquiv := Equiv.cast (congrArg Sigma.fst h)
  map_rel_iff' := by subst h; exact fun {a b} ↦ Iff.rfl

/-- Vertex-type equivalence identifying `IteratedJumpVert G (k + 1)` with
`IteratedJumpVert G.jumpGraph k`. -/
def iteratedJumpVertSuccEquiv {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    IteratedJumpVert G (k + 1) ≃ IteratedJumpVert G.jumpGraph k :=
  Equiv.cast (congrArg Sigma.fst (iteratedJumpPair_succ G k))

/-- Graph isomorphism identifying $J^{k+1}(G)$ with $J^k(J(G))$. -/
def iteratedJumpSuccIso {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    iteratedJumpGraph G (k + 1) ≃g iteratedJumpGraph G.jumpGraph k :=
  isoOfSigmaEq (iteratedJumpPair_succ G k)

private lemma iteratedJumpPair_add {V : Type u} (G : SimpleGraph V) (m n : ℕ) :
    iteratedJumpPair G (m + n) = iteratedJumpPair (iteratedJumpGraph G m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (⟨(iteratedJumpPair G (m + n)).2.edgeSet, (iteratedJumpPair G (m + n)).2.jumpGraph⟩ :
      Σ W : Type u, SimpleGraph W) =
      ⟨(iteratedJumpPair (iteratedJumpGraph G m) n).2.edgeSet,
        (iteratedJumpPair (iteratedJumpGraph G m) n).2.jumpGraph⟩
    rw [ih]

/-- Graph isomorphism identifying $J^{m+n}(G)$ with $J^n(J^m(G))$. -/
def iteratedJumpAddIso {V : Type u} (G : SimpleGraph V) (m n : ℕ) :
    iteratedJumpGraph G (m + n) ≃g iteratedJumpGraph (iteratedJumpGraph G m) n :=
  isoOfSigmaEq (iteratedJumpPair_add G m n)

/-- Finiteness of vertex sets propagates along all jump-graph iterates. -/
instance instFiniteIteratedJumpVert {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ k : ℕ, Finite (IteratedJumpVert G k)
  | 0 => ‹Finite V›
  | k + 1 =>
    have : Finite (IteratedJumpVert G k) := instFiniteIteratedJumpVert G k
    inferInstanceAs (Finite (iteratedJumpGraph G k).edgeSet)

/-- Decidable equality propagates along all jump-graph iterates. -/
instance instDecidableEqIteratedJumpVert {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ k : ℕ, DecidableEq (IteratedJumpVert G k)
  | 0 => ‹DecidableEq V›
  | k + 1 =>
    have : DecidableEq (IteratedJumpVert G k) := instDecidableEqIteratedJumpVert G k
    inferInstanceAs (DecidableEq (iteratedJumpGraph G k).edgeSet)

/-- Decidable adjacency propagates along all jump-graph iterates. -/
instance instDecidableRelIteratedJumpGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, DecidableRel (iteratedJumpGraph G k).Adj
  | 0 => ‹DecidableRel G.Adj›
  | k + 1 =>
    have : DecidableEq (IteratedJumpVert G k) := instDecidableEqIteratedJumpVert G k
    inferInstanceAs (DecidableRel (iteratedJumpGraph G k).jumpGraph.Adj)

/-- `Fintype` propagates along all jump-graph iterates. -/
instance instFintypeIteratedJumpVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, Fintype (IteratedJumpVert G k)
  | 0 => ‹Fintype V›
  | k + 1 =>
    have : Fintype (IteratedJumpVert G k) := instFintypeIteratedJumpVert G k
    have : DecidableEq (IteratedJumpVert G k) := instDecidableEqIteratedJumpVert G k
    have : DecidableRel (iteratedJumpGraph G k).Adj := instDecidableRelIteratedJumpGraph G k
    inferInstanceAs (Fintype (iteratedJumpGraph G k).edgeSet)

/-- Lift a subgraph containment `G ⊑ H` to all iterated jump graphs `J^k(G) ⊑ J^k(H)`. -/
theorem IsContained.iteratedJump {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G ⊑ H) : ∀ k : ℕ, iteratedJumpGraph G k ⊑ iteratedJumpGraph H k
  | 0 => h
  | k + 1 => IsContained.jumpGraph (IsContained.iteratedJump h k)

/-- For `k ≥ 1`, subgraph containment `G ⊑ H` lifts to induced containment `J^k(G) ⊴ J^k(H)`. -/
theorem IsContained.isIndContained_iteratedJump_succ {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G ⊑ H) (k : ℕ) :
    iteratedJumpGraph G (k + 1) ⊴ iteratedJumpGraph H (k + 1) :=
  IsContained.isIndContained_jumpGraph (IsContained.iteratedJump h k)

/-- Lift induced containment `G ⊴ H` to `J^k(G) ⊴ J^k(H)` for all `k`. -/
theorem IsIndContained.iteratedJump {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G ⊴ H) : ∀ k : ℕ, iteratedJumpGraph G k ⊴ iteratedJumpGraph H k
  | 0 => h
  | k + 1 => IsIndContained.jumpGraph (IsIndContained.iteratedJump h k)

/-- Lift a graph isomorphism `G ≃g H` to `J^k(G) ≃g J^k(H)` for every `k : ℕ`. -/
def Iso.iteratedJump {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : ∀ k : ℕ, iteratedJumpGraph G k ≃g iteratedJumpGraph H k
  | 0 => f
  | k + 1 => SimpleGraph.Iso.jumpGraph (Iso.iteratedJump f k)

/-- Restricting `G` to its non-isolated support `G.support` gives isomorphic iterated jump
graphs `J^k(G[supp(G)]) ≃g J^k(G)` for every `k ≥ 1`. -/
def iteratedJumpSupportIso {V : Type*} (G : SimpleGraph V) :
    ∀ k : ℕ, iteratedJumpGraph (G.induce G.support) (k + 1) ≃g iteratedJumpGraph G (k + 1)
  | 0 => G.jumpGraphSupportIso
  | k + 1 => SimpleGraph.Iso.jumpGraph (iteratedJumpSupportIso G k)

/-- Once `IteratedJumpVert G m` is empty, `IteratedJumpVert G n` is empty for all `n ≥ m`. -/
theorem isEmpty_iteratedJumpVert_of_le {V : Type*} (G : SimpleGraph V) {m n : ℕ}
    (hmn : m ≤ n) (hm : IsEmpty (IteratedJumpVert G m)) :
    IsEmpty (IteratedJumpVert G n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact hm
  | succ d ih =>
    have hem : IsEmpty (IteratedJumpVert G (m + d)) := ih (Nat.le_add_right m d)
    refine ⟨fun e ↦ ?_⟩
    rcases e with ⟨z, _⟩
    induction z using Sym2.ind with | _ u _ => exact hem.false u

/-- All positive jump-graph iterates of the edgeless graph `⊥` have empty vertex types. -/
theorem isEmpty_iteratedJumpVert_bot {V : Type*} (k : ℕ) :
    IsEmpty (IteratedJumpVert (⊥ : SimpleGraph V) (k + 1)) := by
  apply isEmpty_iteratedJumpVert_of_le (⊥ : SimpleGraph V) (m := 1)
    (Nat.succ_le_succ (Nat.zero_le k))
  refine ⟨fun e ↦ ?_⟩
  have h : e.1 ∈ (⊥ : SimpleGraph V).edgeSet := e.2
  rw [edgeSet_bot] at h
  exact h.elim

/-- Lemma 2.1 (`\ref{Lemma: J(H)_subgraph_of_J(G)}`): if `H` is a subgraph of `G`, then `J(H)` is
an induced subgraph of `J(G)`. -/
theorem isIndContained_jumpGraph_of_isContained {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : H ⊑ G) :
    H.jumpGraph ⊴ G.jumpGraph :=
  IsContained.isIndContained_jumpGraph h

/-- Lemma 2.2 (`\ref{Lemma: H_subgraph_of_G}`): if `H` and `G` are finite connected simple graphs
with `J(H) ≄ J(C_3)` and `J(H) ⊴ J(G)`, then `H ⊑ G`. (The theorem holds without needing
`J(G) ≄ J(C_3)`.) -/
theorem isContained_of_isIndContained_jumpGraph {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hnotH : ¬ Nonempty (H.jumpGraph ≃g (cycleGraph 3).jumpGraph))
    (hind : H.jumpGraph ⊴ G.jumpGraph) :
    H ⊑ G := by
  have hnotL : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph) := by
    rintro ⟨e⟩
    have e' : H.lineGraphᶜ ≃g (cycleGraph 3).lineGraphᶜ :=
      { toEquiv := e.toEquiv, map_rel_iff' := by intro a b; simp [compl_adj, e.map_adj_iff] }
    rw [← H.jumpGraph_def, ← (cycleGraph 3).jumpGraph_def] at e'
    exact hnotH ⟨e'⟩
  obtain ⟨emb⟩ := hind
  rw [H.jumpGraph_def, G.jumpGraph_def] at emb
  have hindL : H.lineGraph ⊴ G.lineGraph := by
    refine ⟨⟨⟨emb, emb.injective⟩, ?_⟩⟩
    intro a b
    have h1 := emb.map_rel_iff (a := a) (b := b)
    by_cases hab : a = b
    · subst hab; simp
    · simp only [compl_adj, ne_eq, hab, not_false_eq_true, true_and,
        emb.injective.ne hab] at h1
      exact not_iff_not.mp h1
  exact isContained_of_isIndContained_lineGraph hG hH hnotL hindL

end

end IteratedJump

/-! ### 2. Dissipation and Dissipation Number -/

public section

section Dissipation

/-- A graph `G` *dissipates* if some iterated jump graph `J^k(G)` has an empty vertex set. -/
def Dissipates {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, IsEmpty (IteratedJumpVert G k)

lemma dissipates_def {V : Type*} (G : SimpleGraph V) :
    Dissipates G = ∃ k : ℕ, IsEmpty (IteratedJumpVert G k) := by rfl

@[simp, grind =]
theorem dissipates_iff {V : Type*} (G : SimpleGraph V) :
    Dissipates G ↔ ∃ k : ℕ, IsEmpty (IteratedJumpVert G k) := by rfl

/-- The *dissipation number* `d(G) : ℕ∞`, the least `k` such that `J^k(G)` is empty, or `⊤` when
`G` does not dissipate. -/
noncomputable def dissipationNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsEmpty (IteratedJumpVert G k)), (k : ℕ∞)

lemma dissipationNumber_def {V : Type*} (G : SimpleGraph V) :
    dissipationNumber G = ⨅ (k : ℕ) (_ : IsEmpty (IteratedJumpVert G k)), (k : ℕ∞) := by rfl

theorem dissipationNumber_le_coe {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : IsEmpty (IteratedJumpVert G k)) :
    dissipationNumber G ≤ k :=
  iInf₂_le k hk

theorem dissipationNumber_eq_top_iff {V : Type*} (G : SimpleGraph V) :
    dissipationNumber G = ⊤ ↔ ∀ k : ℕ, Nonempty (IteratedJumpVert G k) := by
  simp only [dissipationNumber_def, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_isEmpty_iff]

theorem dissipationNumber_ne_top_iff {V : Type*} (G : SimpleGraph V) :
    dissipationNumber G ≠ ⊤ ↔ Dissipates G := by
  rw [ne_eq, dissipationNumber_eq_top_iff, dissipates_iff]
  push Not
  simp only

theorem not_dissipates_iff_dissipationNumber_eq_top {V : Type*} (G : SimpleGraph V) :
    ¬ Dissipates G ↔ dissipationNumber G = ⊤ := by
  rw [dissipationNumber_eq_top_iff, dissipates_iff]
  simp only [not_exists, not_isEmpty_iff]

theorem dissipationNumber_le_coe_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    dissipationNumber G ≤ k ↔ IsEmpty (IteratedJumpVert G k) := by
  refine ⟨fun h ↦ ?_, dissipationNumber_le_coe⟩
  by_contra hne
  rw [not_isEmpty_iff] at hne
  have hle : (k + 1 : ℕ∞) ≤ dissipationNumber G := by
    refine le_iInf₂ fun m hm ↦ ?_
    exact_mod_cast (by
      by_contra! hmk
      have := isEmpty_iteratedJumpVert_of_le G (Nat.le_of_lt_succ hmk) hm
      exact (not_isEmpty_iff.mpr hne) this : k + 1 ≤ m)
  have hlt : (k : ℕ∞) < (k + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
  exact absurd (hle.trans h) (not_le_of_gt hlt)

theorem dissipationNumber_eq_zero_iff {V : Type*} (G : SimpleGraph V) :
    dissipationNumber G = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero]
  exact dissipationNumber_le_coe_iff G 0

private lemma isEmpty_iteratedJumpVert_succ_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsEmpty (IteratedJumpVert G (k + 1)) ↔ IsEmpty (IteratedJumpVert G.jumpGraph k) :=
  (iteratedJumpVertSuccEquiv G k).isEmpty_congr

/-- Successor recurrence for the dissipation number on any nonempty graph:
`d(G) = 1 + d(J(G))`. -/
theorem dissipationNumber_succ {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    dissipationNumber G = 1 + dissipationNumber G.jumpGraph := by
  apply le_antisymm
  · cases hd : dissipationNumber G.jumpGraph using ENat.recTopCoe with
    | top => simp
    | coe m =>
      have hm : IsEmpty (IteratedJumpVert G.jumpGraph m) :=
        (dissipationNumber_le_coe_iff G.jumpGraph m).mp (le_of_eq hd)
      have hm' : IsEmpty (IteratedJumpVert G (m + 1)) :=
        (isEmpty_iteratedJumpVert_succ_iff G m).mpr hm
      have hle : dissipationNumber G ≤ (m + 1 : ℕ) := dissipationNumber_le_coe hm'
      simpa [add_comm] using hle
  · rw [dissipationNumber_def]
    refine le_iInf₂ fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact (not_isEmpty_iff.mpr ‹Nonempty V›) hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm : IsEmpty (IteratedJumpVert G.jumpGraph m) :=
      (isEmpty_iteratedJumpVert_succ_iff G m).mp hk
    have hle : dissipationNumber G.jumpGraph ≤ m := dissipationNumber_le_coe hm
    calc (1 : ℕ∞) + dissipationNumber G.jumpGraph
        ≤ 1 + m := add_le_add_right hle 1
      _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast; rw [Nat.add_comm]

/-- Subgraph containment `G ⊑ H` implies `d(G) ≤ d(H)`. -/
theorem dissipationNumber_le_of_isContained {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G ⊑ H) :
    dissipationNumber G ≤ dissipationNumber H := by
  rw [dissipationNumber_def]
  refine le_iInf₂ fun k hk ↦ ?_
  obtain ⟨c⟩ := IsContained.iteratedJump h k
  have hkG : IsEmpty (IteratedJumpVert G k) := Function.isEmpty c
  exact dissipationNumber_le_coe hkG

/-- Graph isomorphism preserves the dissipation number. -/
theorem Iso.dissipationNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : dissipationNumber G = dissipationNumber H :=
  le_antisymm (dissipationNumber_le_of_isContained (SimpleGraph.Iso.isContained f))
    (dissipationNumber_le_of_isContained (SimpleGraph.Iso.isContained f.symm))

/-- Removing isolated vertices preserves `d(G)` whenever `G` has at least one edge. -/
theorem dissipationNumber_support_eq {V : Type*} (G : SimpleGraph V) (he : G.edgeSet.Nonempty) :
    dissipationNumber (G.induce G.support) = dissipationNumber G := by
  obtain ⟨z, hz⟩ := he
  have hne_supp : Nonempty G.support := by
    induction z using Sym2.ind with | _ u v =>
    exact ⟨⟨u, G.mem_support.mpr ⟨v, hz⟩⟩⟩
  have hne_V : Nonempty V := ⟨hne_supp.some.1⟩
  rw [@dissipationNumber_succ _ hne_supp (G.induce G.support), @dissipationNumber_succ _ hne_V G,
    Iso.dissipationNumber_eq G.jumpGraphSupportIso]

/-- On a nonempty vertex set, the edgeless graph `⊥` has dissipation number `1`. -/
theorem dissipationNumber_bot {V : Type*} [Nonempty V] :
    dissipationNumber (⊥ : SimpleGraph V) = 1 := by
  have he : IsEmpty (IteratedJumpVert (⊥ : SimpleGraph V) 1) :=
    @isEmpty_iteratedJumpVert_bot V 0
  have hle : dissipationNumber (⊥ : SimpleGraph V) ≤ 1 := dissipationNumber_le_coe he
  have hge : 1 ≤ dissipationNumber (⊥ : SimpleGraph V) := by
    rw [dissipationNumber_succ]
    exact le_self_add
  exact le_antisymm hle hge

/-- For any `k : ℕ`, `d(G) = k + d(J^k(G))` provided all iterates below `k` are nonempty. -/
theorem dissipationNumber_eq_add_iteratedJump {V : Type*} (G : SimpleGraph V) :
    ∀ k : ℕ, (∀ j < k, Nonempty (IteratedJumpVert G j)) →
      dissipationNumber G = k + dissipationNumber (iteratedJumpGraph G k)
  | 0, _ => by rw [iteratedJumpGraph_zero_eq, Nat.cast_zero, zero_add]; rfl
  | k + 1, hne => by
    have h0 : Nonempty V := hne 0 (Nat.zero_lt_succ k)
    have ih := dissipationNumber_eq_add_iteratedJump G.jumpGraph k fun j hj ↦ by
      rw [← not_isEmpty_iff, ← isEmpty_iteratedJumpVert_succ_iff, not_isEmpty_iff]
      exact hne (j + 1) (Nat.succ_lt_succ hj)
    have heq : dissipationNumber (iteratedJumpGraph G (k + 1)) =
        dissipationNumber (iteratedJumpGraph G.jumpGraph k) :=
      Iso.dissipationNumber_eq (iteratedJumpSuccIso G k)
    rw [dissipationNumber_succ G, ih, heq, Nat.cast_add, Nat.cast_one, add_left_comm, add_assoc]

/-- If `d(G) = ⊤`, then `d(J^k(G)) = ⊤` for every `k : ℕ`. -/
theorem dissipationNumber_iteratedJump_eq_top {V : Type*} {G : SimpleGraph V}
    (h : dissipationNumber G = ⊤) (k : ℕ) :
    dissipationNumber (iteratedJumpGraph G k) = ⊤ := by
  rw [dissipationNumber_eq_add_iteratedJump G k fun j _ ↦
    (dissipationNumber_eq_top_iff G).mp h j] at h
  by_contra hne
  cases hd : dissipationNumber (iteratedJumpGraph G k) using ENat.recTopCoe with
  | top => exact hne hd
  | coe m =>
    rw [hd] at h
    have htop : ((k + m : ℕ) : ℕ∞) = ⊤ := by
      rw [Nat.cast_add]
      exact h
    exact ENat.natCast_ne_top (k + m) htop

/-- Conversely, if `d(J^k(G)) = ⊤`, then `d(G) = ⊤`. -/
theorem dissipationNumber_eq_top_of_iteratedJump {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : dissipationNumber (iteratedJumpGraph G k) = ⊤) :
    dissipationNumber G = ⊤ := by
  rw [dissipationNumber_eq_top_iff]
  intro m
  by_cases hm : m < k
  · rw [← not_isEmpty_iff]
    intro hem
    have hem_k := isEmpty_iteratedJumpVert_of_le G hm.le hem
    have hem_0 : IsEmpty (IteratedJumpVert (iteratedJumpGraph G k) 0) := hem_k
    obtain ⟨x⟩ := (dissipationNumber_eq_top_iff _).mp h 0
    exact hem_0.false x
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
    have hnon := (dissipationNumber_eq_top_iff _).mp h d
    exact ⟨(iteratedJumpAddIso G k d).symm hnon.some⟩

end Dissipation

/-! ### 3. Quotient Graphs and Snipped Subgraphs -/

section QuotientAndSnipped

/-- `H` is a *quotient graph* of `G` if `H ≃g G.quotientGraph s` for some equivalence relation `s`
on `V`. -/
def IsQuotientGraph {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ s : Setoid V, Nonempty (H ≃g G.quotientGraph s)

lemma isQuotientGraph_def {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    IsQuotientGraph H G = ∃ s : Setoid V, Nonempty (H ≃g G.quotientGraph s) := by rfl

@[simp, grind =]
theorem isQuotientGraph_iff {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    IsQuotientGraph H G ↔ ∃ s : Setoid V, Nonempty (H ≃g G.quotientGraph s) := by rfl

theorem IsQuotientGraph.refl {V : Type*} (G : SimpleGraph V) : IsQuotientGraph G G := by
  let eqv : V ≃ Quotient (⊥ : Setoid V) :=
    { toFun := Quotient.mk ⊥
      invFun := Quotient.lift id fun _ _ h ↦ h
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rfl }
  refine ⟨⊥, ⟨eqv, fun {a b} ↦ ?_⟩⟩
  change (G.quotientGraph ⊥).Adj (Quotient.mk ⊥ a) (Quotient.mk ⊥ b) ↔ G.Adj a b
  rw [quotientGraph_adj_iff]
  refine ⟨fun ⟨_, a', b', ha'b', ha', hb'⟩ ↦ ?_, fun hab ↦ ⟨?_, a, b, hab, rfl, rfl⟩⟩
  · have ha_eq : a' = a := Quotient.exact ha'
    have hb_eq : b' = b := Quotient.exact hb'
    exact ha_eq ▸ hb_eq ▸ ha'b'
  · intro h
    exact hab.ne (Quotient.exact h)

theorem IsQuotientGraph.congr_left {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : H₁ ≃g H₂) (h : IsQuotientGraph H₁ G) :
    IsQuotientGraph H₂ G := by
  obtain ⟨s, ⟨iso⟩⟩ := h
  exact ⟨s, ⟨e.symm.trans iso⟩⟩

theorem IsQuotientGraph.congr_right {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (h : IsQuotientGraph H G₁) :
    IsQuotientGraph H G₂ := by
  obtain ⟨s, ⟨iso⟩⟩ := h
  let s' : Setoid V₂ := Setoid.comap e.symm s
  have hmap : G₁.quotientGraph s ≃g G₂.quotientGraph s' := by
    let eqv : Quotient s ≃ Quotient s' :=
      { toFun := Quotient.lift (fun x ↦ Quotient.mk s' (e x)) fun x y hxy ↦
          Quotient.sound (show s.r (e.symm (e x)) (e.symm (e y)) by simpa using hxy)
        invFun := Quotient.lift (fun y ↦ Quotient.mk s (e.symm y)) fun x y hxy ↦
          Quotient.sound hxy
        left_inv := fun c ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; simp
        right_inv := fun c ↦ by obtain ⟨y, rfl⟩ := Quotient.exists_rep c; simp }
    refine ⟨eqv, fun {c₁ c₂} ↦ ?_⟩
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
    simp only [quotientGraph_adj_iff, ne_eq]
    refine ⟨fun ⟨hne, a, b, hab, ha, hb⟩ ↦ ?_, fun ⟨hne, a, b, hab, ha, hb⟩ ↦ ?_⟩
    · have ha' : s'.r a (e x₁) :=
        Quotient.exact (show Quotient.mk s' a = Quotient.mk s' (e x₁) from ha)
      have hb' : s'.r b (e x₂) :=
        Quotient.exact (show Quotient.mk s' b = Quotient.mk s' (e x₂) from hb)
      have ha'' : s.r (e.symm a) x₁ := by
        change s.r (e.symm a) (e.symm (e x₁)) at ha'
        rwa [e.symm_apply_apply] at ha'
      have hb'' : s.r (e.symm b) x₂ := by
        change s.r (e.symm b) (e.symm (e x₂)) at hb'
        rwa [e.symm_apply_apply] at hb'
      exact ⟨fun h' ↦ hne (congrArg eqv h'), e.symm a, e.symm b, e.symm.map_adj_iff.mpr hab,
        Quotient.sound ha'', Quotient.sound hb''⟩
    · exact ⟨fun h' ↦ hne (eqv.injective h'), e a, e b, e.map_adj_iff.mpr hab,
        congrArg eqv ha, congrArg eqv hb⟩
  exact ⟨s', ⟨iso.trans hmap⟩⟩

/-- Definition `\ref{defn:snipped}`: `H` is a *snipped subgraph* of `G` if `H` is a quotient graph
of a subgraph `G'` of `G`. -/
def IsSnippedSubgraph {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (G' : G.Subgraph) (s : Setoid G'.verts), Nonempty (H ≃g G'.coe.quotientGraph s)

lemma isSnippedSubgraph_def {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    IsSnippedSubgraph H G =
      ∃ (G' : G.Subgraph) (s : Setoid G'.verts), Nonempty (H ≃g G'.coe.quotientGraph s) := by
  rfl

@[simp, grind =]
theorem isSnippedSubgraph_iff {W : Type*} {V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    IsSnippedSubgraph H G ↔
      ∃ (G' : G.Subgraph) (s : Setoid G'.verts), Nonempty (H ≃g G'.coe.quotientGraph s) := by
  rfl

theorem IsSnippedSubgraph.congr_left {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : H₁ ≃g H₂) (h : IsSnippedSubgraph H₁ G) :
    IsSnippedSubgraph H₂ G := by
  obtain ⟨G', s, ⟨iso⟩⟩ := h
  exact ⟨G', s, ⟨e.symm.trans iso⟩⟩

theorem IsSnippedSubgraph.congr_right {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (h : IsSnippedSubgraph H G₁) :
    IsSnippedSubgraph H G₂ := by
  obtain ⟨G', s, ⟨iso⟩⟩ := h
  let G'' : G₂.Subgraph := G'.map e.toHom
  let eG : G'.coe ≃g G''.coe := e.toCopy.isoSubgraphMap G'
  obtain ⟨s', ⟨iso'⟩⟩ := (IsQuotientGraph.congr_right eG ⟨s, ⟨iso⟩⟩)
  exact ⟨G'', s', ⟨iso'⟩⟩

theorem IsQuotientGraph.isSnippedSubgraph {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsQuotientGraph H G) : IsSnippedSubgraph H G := by
  obtain ⟨s, ⟨iso⟩⟩ := h
  obtain ⟨s', ⟨iso'⟩⟩ := IsQuotientGraph.congr_right Subgraph.topIso.symm ⟨s, ⟨iso⟩⟩
  exact ⟨⊤, s', ⟨iso'⟩⟩

theorem IsContained.isSnippedSubgraph {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : IsSnippedSubgraph H G := by
  obtain ⟨f⟩ := h
  obtain ⟨s, ⟨iso⟩⟩ := IsQuotientGraph.congr_right f.isoToSubgraph (IsQuotientGraph.refl H)
  exact ⟨f.toSubgraph, s, ⟨iso⟩⟩

theorem IsSnippedSubgraph.refl {V : Type*} (G : SimpleGraph V) : IsSnippedSubgraph G G :=
  IsContained.isSnippedSubgraph (IsContained.refl G)

theorem IsSnippedSubgraph.of_le {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    IsSnippedSubgraph G₁ G₂ :=
  IsContained.isSnippedSubgraph (IsContained.of_le h)

theorem IsSnippedSubgraph.trans {U W V : Type*} {H : SimpleGraph U} {K : SimpleGraph W}
    {G : SimpleGraph V} (hHK : IsSnippedSubgraph H K) (hKG : IsSnippedSubgraph K G) :
    IsSnippedSubgraph H G := by
  obtain ⟨G₁, s₁, ⟨iso₁⟩⟩ := hHK
  obtain ⟨G₂, s₂, ⟨iso₂⟩⟩ := hKG
  let K' : (G₂.coe.quotientGraph s₂).Subgraph := G₁.map iso₂.toHom
  have hK'iso : G₁.coe ≃g K'.coe := iso₂.toCopy.isoSubgraphMap G₁
  obtain ⟨s₁', ⟨iso₁'⟩⟩ := IsQuotientGraph.congr_right hK'iso ⟨s₁, ⟨iso₁⟩⟩
  let G₃ : G.Subgraph :=
    { verts := {v : V | ∃ hv : v ∈ G₂.verts, Quotient.mk s₂ ⟨v, hv⟩ ∈ K'.verts}
      Adj := fun u v ↦ ∃ hu : u ∈ G₂.verts, ∃ hv : v ∈ G₂.verts,
        G₂.Adj u v ∧ K'.Adj (Quotient.mk s₂ ⟨u, hu⟩) (Quotient.mk s₂ ⟨v, hv⟩)
      adj_sub := fun ⟨_, _, h2, _⟩ ↦ G₂.adj_sub h2
      edge_vert := fun ⟨hu, _, _, hK⟩ ↦ ⟨hu, K'.edge_vert hK⟩
      symm := ⟨fun _ _ ⟨hu, hv, h2, hK⟩ ↦ ⟨hv, hu, h2.symm, hK.symm⟩⟩ }
  let π : G₃.verts → K'.verts := fun ⟨_, h⟩ ↦ ⟨Quotient.mk s₂ ⟨_, h.1⟩, h.2⟩
  have hπ_surj : Function.Surjective π := by
    rintro ⟨c, hc⟩
    obtain ⟨⟨v, hv⟩, hvc⟩ := Quotient.exists_rep c
    refine ⟨⟨v, hv, hvc.symm ▸ hc⟩, Subtype.ext hvc⟩
  let s₃ : Setoid G₃.verts := Setoid.comap π s₁'
  let eqv : Quotient s₁' ≃ Quotient s₃ :=
    { toFun := fun q ↦ Quotient.mk s₃ (hπ_surj.hasRightInverse.choose q.out)
      invFun := Quotient.lift (fun x ↦ Quotient.mk s₁' (π x)) fun _ _ h ↦ Quotient.sound h
      left_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        apply Quotient.sound
        change s₁'.r (π (hπ_surj.hasRightInverse.choose ⟦y⟧.out)) y
        rw [hπ_surj.hasRightInverse.choose_spec]
        exact Quotient.exact (Quotient.out_eq _)
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        apply Quotient.sound
        change s₁'.r (π (hπ_surj.hasRightInverse.choose ⟦π x⟧.out)) (π x)
        rw [hπ_surj.hasRightInverse.choose_spec]
        exact Quotient.exact (Quotient.out_eq _) }
  have heqv_symm : ∀ x : G₃.verts, eqv.symm (Quotient.mk s₃ x) = Quotient.mk s₁' (π x) :=
    fun _ ↦ rfl
  have heqv_mk : ∀ x : G₃.verts, eqv (Quotient.mk s₁' (π x)) = Quotient.mk s₃ x := fun x ↦
    eqv.symm.injective (by simp [heqv_symm])
  refine ⟨G₃, s₃, ⟨iso₁'.trans ⟨eqv, fun {c₁ c₂} ↦ ?_⟩⟩⟩
  obtain ⟨y₁, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨x₁, rfl⟩ := hπ_surj y₁
  obtain ⟨y₂, rfl⟩ := Quotient.exists_rep c₂
  obtain ⟨x₂, rfl⟩ := hπ_surj y₂
  rw [heqv_mk x₁, heqv_mk x₂]
  simp only [quotientGraph_adj_iff, ne_eq]
  refine ⟨fun ⟨hne, a, b, hab, ha, hb⟩ ↦ ?_, fun ⟨hne, a, b, hab, ha, hb⟩ ↦ ?_⟩
  · refine ⟨fun h ↦ hne (by rw [← heqv_mk x₁, ← heqv_mk x₂, h]), π a, π b, hab.2.2.2, ?_, ?_⟩
    · rw [← heqv_symm a, ← heqv_symm x₁, ha]
    · rw [← heqv_symm b, ← heqv_symm x₂, hb]
  · obtain ⟨_, u, v, huv, hua, hvb⟩ :=
      (quotientGraph_adj_iff (G := G₂.coe) (s := s₂)).mp (K'.adj_sub hab)
    let u' : G₃.verts := ⟨u.1, u.2, hua ▸ a.2⟩
    let v' : G₃.verts := ⟨v.1, v.2, hvb ▸ b.2⟩
    have hπu : π u' = a := Subtype.ext hua
    have hπv : π v' = b := Subtype.ext hvb
    have hK_uv : K'.Adj (Quotient.mk s₂ u) (Quotient.mk s₂ v) := by
      have : (⟨Quotient.mk s₂ u, hua ▸ a.2⟩ : K'.verts) = a := Subtype.ext hua
      have : (⟨Quotient.mk s₂ v, hvb ▸ b.2⟩ : K'.verts) = b := Subtype.ext hvb
      simpa [hua, hvb] using hab
    refine ⟨?_, u', v', ⟨u.2, v.2, huv, hK_uv⟩, ?_, ?_⟩
    · intro h
      have h' := congrArg eqv.symm h
      rw [heqv_symm, heqv_symm] at h'
      exact hne h'
    · exact eqv.symm.injective (by rw [heqv_symm, hπu, ha, heqv_symm])
    · exact eqv.symm.injective (by rw [heqv_symm, hπv, hb, heqv_symm])

theorem IsContained.trans_isSnippedSubgraph {U W V : Type*} {H : SimpleGraph U}
    {K : SimpleGraph W} {G : SimpleGraph V} (h₁ : H ⊑ K) (h₂ : IsSnippedSubgraph K G) :
    IsSnippedSubgraph H G :=
  (IsContained.isSnippedSubgraph h₁).trans h₂

theorem IsSnippedSubgraph.trans_isContained {U W V : Type*} {H : SimpleGraph U}
    {K : SimpleGraph W} {G : SimpleGraph V} (h₁ : IsSnippedSubgraph H K) (h₂ : K ⊑ G) :
    IsSnippedSubgraph H G :=
  h₁.trans (IsContained.isSnippedSubgraph h₂)

/-- Construct a snipped subgraph witness `IsSnippedSubgraph H G` from a spanning subgraph `G' ≤ G`
and a surjective quotient labeling `tag : V → W` mapping edges of `G'` onto all edges of `H`. -/
theorem isSnippedSubgraph_of_le_tag {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (G' : SimpleGraph V) (hle : G' ≤ G) (tag : V → W) (hsurj : Function.Surjective tag)
    (hfwd : ∀ ⦃u v : V⦄, G'.Adj u v → H.Adj (tag u) (tag v))
    (hbwd : ∀ ⦃i j : W⦄, H.Adj i j → ∃ u v : V, G'.Adj u v ∧ tag u = i ∧ tag v = j) :
    IsSnippedSubgraph H G := by
  let S : G.Subgraph :=
    { verts := Set.univ
      Adj := G'.Adj
      adj_sub := fun h ↦ hle h
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  let tagS : S.verts → W := fun x ↦ tag x.1
  let s : Setoid S.verts := Setoid.ker tagS
  let eqv : W ≃ Quotient s :=
    { toFun := fun w ↦ Quotient.mk s ⟨(hsurj w).choose, Set.mem_univ _⟩
      invFun := Quotient.lift tagS fun _ _ h ↦ h
      left_inv := fun w ↦ (hsurj w).choose_spec
      right_inv := fun c ↦ by
        obtain ⟨⟨v, _⟩, rfl⟩ := Quotient.exists_rep c
        exact Quotient.sound (hsurj (tag v)).choose_spec }
  have hinv : ∀ (w : W), Quotient.lift tagS (fun _ _ h ↦ h) (eqv w) = w :=
    fun w ↦ (hsurj w).choose_spec
  refine ⟨S, s, ⟨eqv, fun {i j} ↦ ?_⟩⟩
  rw [quotientGraph_adj_iff]
  constructor
  · rintro ⟨_, ⟨a, _⟩, ⟨b, _⟩, hab, ha, hb⟩
    have ha' : tag a = i := by
      have := congrArg (Quotient.lift tagS fun _ _ h ↦ h) ha
      simpa [hinv] using this
    have hb' : tag b = j := by
      have := congrArg (Quotient.lift tagS fun _ _ h ↦ h) hb
      simpa [hinv] using this
    exact ha' ▸ hb' ▸ hfwd hab
  · intro hij
    have hne : eqv i ≠ eqv j := fun h ↦ hij.ne (eqv.injective h)
    obtain ⟨u, v, huv, rfl, rfl⟩ := hbwd hij
    refine ⟨hne, ⟨u, Set.mem_univ _⟩, ⟨v, Set.mem_univ _⟩, huv, ?_, ?_⟩
    · exact Quotient.sound (hsurj (tag u)).choose_spec.symm
    · exact Quotient.sound (hsurj (tag v)).choose_spec.symm

/-- Construct `IsSnippedSubgraph H G` from an arbitrary (not necessarily symmetric) relation `R`
contained in `G.Adj` and a surjective labeling `tag : V → W`. -/
theorem isSnippedSubgraph_of_rel_tag {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (R : V → V → Prop) (hle : ∀ ⦃u v : V⦄, R u v → G.Adj u v)
    (tag : V → W) (hsurj : Function.Surjective tag)
    (hfwd : ∀ ⦃u v : V⦄, R u v → H.Adj (tag u) (tag v))
    (hbwd : ∀ ⦃i j : W⦄, H.Adj i j → ∃ u v : V, R u v ∧ tag u = i ∧ tag v = j) :
    IsSnippedSubgraph H G := by
  refine isSnippedSubgraph_of_le_tag (SimpleGraph.fromRel R) ?_ tag hsurj ?_ ?_
  · intro u v huv
    rcases huv with ⟨_, h | h⟩
    · exact hle h
    · exact (hle h).symm
  · intro u v huv
    rcases huv with ⟨_, h | h⟩
    · exact hfwd h
    · exact (hfwd h).symm
  · intro i j hij
    obtain ⟨u, v, huv, rfl, rfl⟩ := hbwd hij
    exact ⟨u, v, ⟨(hle huv).ne, Or.inl huv⟩, rfl, rfl⟩

/-- Lemma 2.5 (`\ref{Lemma: baby}`): if `H` is a quotient graph of a finite graph `G`, then there
exists a spanning subgraph `G' ≤ G` with `|E(G')| = |E(H)|` such that `H` is still a quotient
graph of `G'`. -/
theorem exists_le_card_edgeFinset_quotientGraph {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj]
    (h : IsQuotientGraph H G) :
    ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
      #G'.edgeFinset = #H.edgeFinset ∧ IsQuotientGraph H G' := by
  classical
  obtain ⟨s, ⟨iso⟩⟩ := h
  let Q := G.quotientGraph s
  have hlift : ∀ e : Q.edgeSet, ∃ p : V × V, G.Adj p.1 p.2 ∧
      s(Quotient.mk s p.1, Quotient.mk s p.2) = e.1 := by
    rintro ⟨q, hq⟩
    induction q using Sym2.ind with | _ c₁ c₂ =>
    obtain ⟨_, x, y, hxy, hx, hy⟩ := (quotientGraph_adj_iff (G := G) (s := s)).mp hq
    exact ⟨(x, y), hxy, by rw [hx, hy]⟩
  let pick : Q.edgeSet → V × V := fun e ↦ (hlift e).choose
  have hpick_adj : ∀ e : Q.edgeSet, G.Adj (pick e).1 (pick e).2 := fun e ↦ (hlift e).choose_spec.1
  have hpick_eq : ∀ e : Q.edgeSet,
      s(Quotient.mk s (pick e).1, Quotient.mk s (pick e).2) = e.1 :=
    fun e ↦ (hlift e).choose_spec.2
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ e : Q.edgeSet, s(u, v) = s((pick e).1, (pick e).2)
      symm := ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, Sym2.eq_swap.trans he⟩⟩
      loopless := ⟨fun u ⟨e, he⟩ ↦ by
        have hadj := hpick_adj e
        have hdiag : (s((pick e).1, (pick e).2)).IsDiag := he ▸ Sym2.mk_isDiag_iff.mpr rfl
        exact hadj.ne (Sym2.mk_isDiag_iff.mp hdiag)⟩ }
  have hle : G' ≤ G := fun u v ⟨e, he⟩ ↦ by
    have hadj := hpick_adj e
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hedge_equiv : G'.edgeSet ≃ Q.edgeSet := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun e ↦ ⟨s((pick e).1, (pick e).2), ?_⟩, ?_, ?_⟩
    · have hqQ : q.map (Quotient.mk s) ∈ Q.edgeSet := by
        induction q using Sym2.ind with | _ u v =>
        obtain ⟨e, he⟩ := G'.mem_edgeSet.mp hq
        have hs : s(Quotient.mk s u, Quotient.mk s v) = e.1 := by
          rw [← hpick_eq e]
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        simp [Sym2.map_mk, hs]
      exact ⟨q.map (Quotient.mk s), hqQ⟩
    · exact G'.mem_edgeSet.mpr ⟨e, rfl⟩
    · rintro ⟨q, hq⟩
      induction q using Sym2.ind with | _ u v =>
      obtain ⟨e, he⟩ := G'.mem_edgeSet.mp hq
      have hmk : s(Quotient.mk s u, Quotient.mk s v) = e.1 := by
        rw [← hpick_eq e]
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have hsub_eq : (⟨s(Quotient.mk s u, Quotient.mk s v), by simp [hmk]⟩ : Q.edgeSet) = e :=
        Subtype.ext hmk
      apply Subtype.ext
      simpa [Sym2.map_mk, hsub_eq] using he.symm
    · intro e
      apply Subtype.ext
      simpa [Sym2.map_mk] using hpick_eq e
  have hcard : #G'.edgeFinset = #H.edgeFinset := by
    rw [← G'.card_edgeSet, ← H.card_edgeSet]
    exact Fintype.card_congr (hedge_equiv.trans iso.symm.mapEdgeSet)
  have hq_iso : G'.quotientGraph s = Q := by
    ext c₁ c₂
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
    refine ⟨fun hadj ↦ quotientGraph_adj_iff.mp hadj |> fun ⟨hne, u, v, huv, hu, hv⟩ ↦
        quotientGraph_adj_iff.mpr ⟨hne, u, v, hle huv, hu, hv⟩, fun hadj ↦ ?_⟩
    have he : s(Quotient.mk s x₁, Quotient.mk s x₂) ∈ Q.edgeSet := Q.mem_edgeSet.mpr hadj
    let e : Q.edgeSet := ⟨s(Quotient.mk s x₁, Quotient.mk s x₂), he⟩
    have hpe := hpick_eq e
    dsimp only [e] at hpe
    rcases Sym2.eq_iff.mp hpe with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact quotientGraph_adj_iff.mpr
        ⟨hadj.ne, (pick e).1, (pick e).2, ⟨e, rfl⟩, hx, hy⟩
    · exact quotientGraph_adj_iff.mpr
        ⟨hadj.ne, (pick e).2, (pick e).1, ⟨e, Sym2.eq_swap⟩, hy, hx⟩
  refine ⟨G', hle, inferInstance, hcard, s, ⟨iso.trans ?_⟩⟩
  rw [hq_iso]

private theorem isContained_jumpGraph_of_isQuotientGraph {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsQuotientGraph H G) :
    H.jumpGraph ⊑ G.jumpGraph := by
  classical
  obtain ⟨s, ⟨iso⟩⟩ := h
  let Q := G.quotientGraph s
  have hlift : ∀ e : Q.edgeSet, ∃ p : V × V, G.Adj p.1 p.2 ∧
      s(Quotient.mk s p.1, Quotient.mk s p.2) = e.1 := by
    rintro ⟨q, hq⟩
    induction q using Sym2.ind with | _ c₁ c₂ =>
    obtain ⟨_, x, y, hxy, hx, hy⟩ := (quotientGraph_adj_iff (G := G) (s := s)).mp hq
    exact ⟨(x, y), hxy, by rw [hx, hy]⟩
  let φ : Q.edgeSet → G.edgeSet := fun e ↦
    ⟨s((hlift e).choose.1, (hlift e).choose.2), G.mem_edgeSet.mpr (hlift e).choose_spec.1⟩
  have hφ_mk : ∀ e : Q.edgeSet, (φ e).1.map (Quotient.mk s) = e.1 := fun e ↦ by
    simpa [φ, Sym2.map_mk] using (hlift e).choose_spec.2
  have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ by
    apply Subtype.ext
    rw [← hφ_mk e₁, ← hφ_mk e₂, congrArg Subtype.val h]
  have hcopy : Copy Q.jumpGraph G.jumpGraph :=
    { toHom :=
        { toFun := φ
          map_rel' := fun {e₁ e₂} hadj ↦ by
            rw [jumpGraph_adj, Set.disjoint_left] at hadj ⊢
            intro v hv₁ hv₂
            apply hadj (a := Quotient.mk s v)
            · rw [← hφ_mk e₁]; exact Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩
            · rw [← hφ_mk e₂]; exact Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩ }
      injective' := hφ_inj }
  exact IsContained.trans (SimpleGraph.Iso.isContained (SimpleGraph.Iso.jumpGraph iso)) ⟨hcopy⟩

/-- Lemma 2.6 (`\ref{Lemma: H_snipped_of_G, J(H)_in_J(G)}`): if `H` is a snipped subgraph of `G`,
then `J(H)` is a subgraph of `J(G)`. -/
theorem isContained_jumpGraph_of_isSnippedSubgraph {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsSnippedSubgraph H G) :
    H.jumpGraph ⊑ G.jumpGraph := by
  obtain ⟨G', s, ⟨iso⟩⟩ := h
  exact IsContained.trans (isContained_jumpGraph_of_isQuotientGraph ⟨s, ⟨iso⟩⟩)
    (IsContained.jumpGraph G'.coe_isContained)

/-- Proposition 2.7 (`\ref{Prop: subgraph-d-value}`): if `H` is a snipped subgraph of `G`, then
`d(H) ≤ d(G)`. -/
theorem dissipationNumber_le_of_isSnippedSubgraph {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsSnippedSubgraph H G) :
    dissipationNumber H ≤ dissipationNumber G := by
  rw [dissipationNumber_def]
  refine le_iInf₂ fun k hk ↦ ?_
  cases k with
  | zero =>
    obtain ⟨G', s, ⟨iso⟩⟩ := h
    have heV : IsEmpty V := hk
    have heG' : IsEmpty G'.verts := ⟨fun ⟨v, _⟩ ↦ heV.false v⟩
    have heQ : IsEmpty (Quotient s) := ⟨fun c ↦ by
      obtain ⟨v, _⟩ := Quotient.exists_rep c
      exact heG'.false v⟩
    have heW : IsEmpty W := Function.isEmpty iso
    exact dissipationNumber_le_coe (k := 0) heW
  | succ m =>
    have hJ : H.jumpGraph ⊑ G.jumpGraph := isContained_jumpGraph_of_isSnippedSubgraph h
    obtain ⟨c⟩ := IsContained.iteratedJump hJ m
    have hm' : IsEmpty (IteratedJumpVert G.jumpGraph m) :=
      (isEmpty_iteratedJumpVert_succ_iff G m).mp hk
    have hmH : IsEmpty (IteratedJumpVert H.jumpGraph m) := Function.isEmpty c
    exact dissipationNumber_le_coe ((isEmpty_iteratedJumpVert_succ_iff H m).mpr hmH)

/-- Corollary 2.8 (`\ref{Corollary: snipped_d=infinity}`): if `H` is a snipped subgraph of `G` and
`d(H) = ⊤`, then `d(G) = ⊤`. -/
theorem dissipationNumber_eq_top_of_isSnippedSubgraph {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsSnippedSubgraph H G)
    (hH : dissipationNumber H = ⊤) :
    dissipationNumber G = ⊤ :=
  top_unique (hH ▸ dissipationNumber_le_of_isSnippedSubgraph h)

end QuotientAndSnipped

/-! ### 4. Accumulation and Snipped Subgraph Example -/

section Accumulation

/-- A graph `G` *accumulates* `H` if `H ⊑ J^k(G)` for some `k : ℕ`. -/
def Accumulates {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ k : ℕ, H ⊑ iteratedJumpGraph G k

lemma accumulates_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    Accumulates G H = ∃ k : ℕ, H ⊑ iteratedJumpGraph G k := by rfl

@[simp, grind =]
theorem accumulates_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    Accumulates G H ↔ ∃ k : ℕ, H ⊑ iteratedJumpGraph G k := by rfl

theorem Accumulates.of_isContained_self {V : Type*} (G : SimpleGraph V) :
    Accumulates G G :=
  ⟨0, IsContained.refl G⟩

theorem Accumulates.mono_left {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (hG : G₁ ⊑ G₂) (hacc : Accumulates G₁ H) :
    Accumulates G₂ H := by
  obtain ⟨k, hk⟩ := hacc
  exact ⟨k, IsContained.trans hk (IsContained.iteratedJump hG k)⟩

theorem Accumulates.mono_right {V W₁ W₂ : Type*} {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (hH : H₁ ⊑ H₂) (hacc : Accumulates G H₂) :
    Accumulates G H₁ := by
  obtain ⟨k, hk⟩ := hacc
  exact ⟨k, IsContained.trans hH hk⟩

theorem Accumulates.of_jumpGraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Accumulates G.jumpGraph H) :
    Accumulates G H := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, IsContained.trans hk (SimpleGraph.Iso.isContained (iteratedJumpSuccIso G k).symm)⟩

theorem Accumulates.of_iteratedJump {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {m : ℕ} (h : Accumulates (iteratedJumpGraph G m) H) :
    Accumulates G H := by
  obtain ⟨k, hk⟩ := h
  exact ⟨m + k, IsContained.trans hk (SimpleGraph.Iso.isContained (iteratedJumpAddIso G m k).symm)⟩

theorem Accumulates.of_isSnippedSubgraph {V U W : Type*} {G : SimpleGraph V}
    {K : SimpleGraph U} {H : SimpleGraph W} (hKG : IsSnippedSubgraph K G)
    (hacc : Accumulates K.jumpGraph H) :
    Accumulates G.jumpGraph H :=
  hacc.mono_left (isContained_jumpGraph_of_isSnippedSubgraph hKG)

theorem Accumulates.of_isSnippedSubgraph_of_pos {V U W : Type*} {G : SimpleGraph V}
    {K : SimpleGraph U} {H : SimpleGraph W} (hKG : IsSnippedSubgraph K G)
    {k : ℕ} (hk : H ⊑ iteratedJumpGraph K (k + 1)) :
    Accumulates G H := by
  have hk' : H ⊑ iteratedJumpGraph K.jumpGraph k :=
    IsContained.trans hk (SimpleGraph.Iso.isContained (iteratedJumpSuccIso K k))
  exact (Accumulates.of_isSnippedSubgraph hKG ⟨k, hk'⟩).of_jumpGraph

end Accumulation

/-! ### 5. Example (`fig:snipped_example`) -/

section SnippedExample

/-- The `7`-vertex graph `G` from `fig:snipped_example`. -/
@[expose] def figSnippedG : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(3, 1) ∨ s(u, v) = s(3, 2) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(1, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨ s(u, v) = s(5, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFigSnippedG : DecidableRel figSnippedG.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(3, 1) ∨ s(u, v) = s(3, 2) ∨
    s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨
    s(u, v) = s(5, 6)))

/-- The `7`-vertex subgraph `H₁` from `fig:snipped_example` (`S₃` and `P₃`, edges 1, 2, 4, 6, 7). -/
@[expose] def figSnippedH1 : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(3, 1) ∨ s(u, v) = s(1, 2) ∨
    s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFigSnippedH1 : DecidableRel figSnippedH1.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(3, 1) ∨ s(u, v) = s(1, 2) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6)))

/-- The `4`-cycle snipped subgraph `H₂` from `fig:snipped_example`. -/
@[expose] def figSnippedH2 : SimpleGraph (Fin 4) :=
  cycleGraph 4

instance instDecidableRelFigSnippedH2 : DecidableRel figSnippedH2.Adj :=
  inferInstanceAs (DecidableRel (cycleGraph 4).Adj)

/-- The `5`-cycle snipped subgraph `H₃` from `fig:snipped_example`. -/
@[expose] def figSnippedH3 : SimpleGraph (Fin 5) :=
  cycleGraph 5

instance instDecidableRelFigSnippedH3 : DecidableRel figSnippedH3.Adj :=
  inferInstanceAs (DecidableRel (cycleGraph 5).Adj)

/-- `H₁` in `fig:snipped_example` is a snipped subgraph of `G`. -/
theorem isSnippedSubgraph_figSnippedH1 : IsSnippedSubgraph figSnippedH1 figSnippedG := by
  let hom : figSnippedH1 →g figSnippedG :=
    { toFun := id
      map_rel' := by decide }
  exact IsContained.isSnippedSubgraph ⟨⟨hom, Function.injective_id⟩⟩

/-- `H₂` in `fig:snipped_example` is a snipped subgraph of `G`. -/
theorem isSnippedSubgraph_figSnippedH2 : IsSnippedSubgraph figSnippedH2 figSnippedG := by
  let G' : SimpleGraph (Fin 7) :=
    { Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6)
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
      loopless := ⟨by decide⟩ }
  let tag : Fin 7 → Fin 4 := ![1, 0, 3, 0, 2, 1, 3]
  refine isSnippedSubgraph_of_le_tag G' ?_ tag ?_ ?_ ?_
  · intro u v h; revert u v h; decide
  · intro i
    fin_cases i <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨4, rfl⟩
  · intro u v h; revert u v h; decide
  · intro i j h; revert i j h; decide

/-- `H₃` in `fig:snipped_example` is a snipped subgraph of `G`. -/
theorem isSnippedSubgraph_figSnippedH3 : IsSnippedSubgraph figSnippedH3 figSnippedG := by
  let G' : SimpleGraph (Fin 7) :=
    { Adj u v := s(u, v) = s(3, 2) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(4, 6) ∨
        s(u, v) = s(1, 4) ∨ s(u, v) = s(0, 1)
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
      loopless := ⟨by decide⟩ }
  let tag : Fin 7 → Fin 5 := ![0, 4, 1, 0, 3, 1, 2]
  refine isSnippedSubgraph_of_le_tag G' ?_ tag ?_ ?_ ?_
  · intro u v h; revert u v h; decide
  · intro i
    fin_cases i <;>
      first | exact ⟨0, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨1, rfl⟩
  · intro u v h; revert u v h; decide
  · intro i j h; revert i j h; decide

end SnippedExample

end

end Papers.arxiv_2205_01796
