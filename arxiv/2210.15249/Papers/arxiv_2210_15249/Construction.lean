module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249v1, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic

import Mathlib.Data.Set.Card

/-!
# Construction of Non-Trivially Unstable Graphs

This module formalizes under standard Lean axioms the unstable graph construction $X(A, B)$ and
its structural and stability properties from Section 5 of Hujdurović and Mitrović, *Some conditions
implying stability of graphs* (`arXiv:2210.15249v1`).

Given any simple graph $X$ on a vertex type $V$ and subsets $A, B \subseteq V$, the graph $X(A, B)$
(`Papers.arxiv_2210_15249.constructionGraph`) is formed on $V \oplus \{a_1, a_2, b_1, b_2\}$ by
adjoining two disjoint edges $\{a_1, b_1\}$ and $\{a_2, b_2\}$, joining $a_1, a_2$ to every vertex
in $A$, and joining $b_1, b_2$ to every vertex in $B$. The permutation
$$\gamma^* = ((a_1, 0), (a_2, 0))((b_1, 1), (b_2, 1))$$
is an unexpected automorphism of order $2$ of the canonical bipartite double cover $B(X(A, B))$,
proving that $X(A, B)$ is unconditionally unstable. When $X$ is connected, non-bipartite, and
twin-free and $A \neq \emptyset$ or $B \neq \emptyset$, the graph $X(A, B)$ is non-trivially
unstable. Consequently, every finite connected, non-bipartite, twin-free graph of order $n$ embeds
as an induced subgraph into a non-trivially unstable graph of order $n + 4$. We also verify the
small-order threshold $n \ge 5$ for non-trivially unstable graphs and construct explicit $5$-vertex
and $7$-vertex witnesses realized by $X(A, B)$.

## Main declarations

* `Papers.arxiv_2210_15249.AuxVertex`: the four fresh auxiliary vertices `a1`, `a2`, `b1`, `b2`.
* `Papers.arxiv_2210_15249.constructionGraph`,
  `Papers.arxiv_2210_15249.constructionGraph_def`,
  `Papers.arxiv_2210_15249.constructionBaseEmbedding`,
  `Papers.arxiv_2210_15249.card_constructionVertex`: the graph $X(A, B)$, its explicit edge-set
  characterization, the canonical induced-subgraph embedding $X \hookrightarrow X(A, B)$, and the
  vertex-count identity $|V(X(A, B))| = |V(X)| + 4$.
* `Papers.arxiv_2210_15249.constructionLeftSwap`,
  `Papers.arxiv_2210_15249.constructionRightSwap`,
  `Papers.arxiv_2210_15249.isDoubleCoverPairAut_constructionSwap`,
  `Papers.arxiv_2210_15249.constructionUnexpectedAut`,
  `Papers.arxiv_2210_15249.orderOf_constructionUnexpectedAut`,
  `Papers.arxiv_2210_15249.notMem_canonicalDoubleCoverAut_constructionUnexpectedAut`:
  the unexpected involution $\gamma^*$ of $B(X(A, B))$ and proof that it has order $2$ and lies
  outside the canonical automorphism subgroup.
* `Papers.arxiv_2210_15249.not_isStable_constructionGraph`,
  `Papers.arxiv_2210_15249.connected_constructionGraph`,
  `Papers.arxiv_2210_15249.isTwinFree_constructionGraph`,
  `Papers.arxiv_2210_15249.isTwinFree_constructionGraph_iff`,
  `Papers.arxiv_2210_15249.not_isBipartite_constructionGraph_of_not_isBipartite`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_constructionGraph`,
  `Papers.arxiv_2210_15249.exists_induced_nontriviallyUnstable_add_four`: unconditional
  instability of $X(A, B)$, preservation and characterization of twin-freeness, preservation of
  connectivity and non-bipartiteness, non-trivial instability of $X(A, B)$, and the
  $(n + 4)$-vertex induced-subgraph embedding theorem.
* `Papers.arxiv_2210_15249.five_le_card_of_isGraphNontriviallyUnstable`,
  `Papers.arxiv_2210_15249.not_isGraphNontriviallyUnstable_of_card_le_four`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_bowtie`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_completeGraph_fin_three_singleton`:
  proof that no graph on at most $4$ vertices is non-trivially unstable, together with concrete
  $5$-vertex and $7$-vertex witnesses realized by $X(A, B)$.

## Source correspondence

* `StabilityConditions2.tex`:
  * Construction 5.1 (lines 487–494): `AuxVertex`, `constructionGraph`, `constructionGraph_def`,
    `constructionBaseEmbedding`, `card_constructionVertex`.
  * Proposition 5.2 (lines 503–512): `constructionUnexpectedAut`,
    `orderOf_constructionUnexpectedAut`,
    `notMem_canonicalDoubleCoverAut_constructionUnexpectedAut`, `not_isStable_constructionGraph`,
    `isTwinFree_constructionGraph_iff`, `isGraphNontriviallyUnstable_constructionGraph`.
  * Induced-subgraph embedding into order $n + 4$ (lines 220 & 485):
    `isGraphNontriviallyUnstable_constructionGraph_univ_empty`,
    `exists_induced_nontriviallyUnstable_add_four`.
  * Table 1 (lines 516–532, orders $n = 3, 4, 5, 7$):
    `not_isGraphNontriviallyUnstable_of_card_le_four`,
    `five_le_card_of_isGraphNontriviallyUnstable`, `isGraphNontriviallyUnstable_bowtie`,
    `isGraphNontriviallyUnstable_completeGraph_fin_three_singleton`.

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_15249

/-! ### 1. Auxiliary Vertices and the Graph `X(A, B)` -/

/-- The four fresh auxiliary vertices `a₁, a₂, b₁, b₂` adjoined to a base graph `X` in the
unstable graph construction `X(A, B)`. -/
inductive AuxVertex : Type
  | a1
  | a2
  | b1
  | b2
  deriving DecidableEq

/-- Explicit finite enumeration `{a₁, a₂, b₁, b₂}` of `AuxVertex`. -/
instance instFintypeAuxVertex : Fintype AuxVertex where
  elems := {.a1, .a2, .b1, .b2}
  complete x := by cases x <;> decide

/-- The auxiliary vertex type `AuxVertex` has cardinality `4`. -/
@[simp, grind =]
theorem card_auxVertex : Fintype.card AuxVertex = 4 := rfl

/-- Adjoining the four auxiliary vertices increases the vertex count of a finite type by `4`. -/
@[grind =]
theorem card_constructionVertex (V : Type u) [Fintype V] :
    Fintype.card (V ⊕ AuxVertex) = Fintype.card V + 4 := by
  rw [Fintype.card_sum, card_auxVertex]

section ConstructionDef

variable {V : Type u}

/-- Given a simple graph `X` on `V` and vertex subsets `A, B ⊆ V`, `constructionGraph X A B` is
the graph `X(A, B)` on `V ⊕ AuxVertex` obtained by adding two disjoint edges `{a₁, b₁}` and
`{a₂, b₂}` on `AuxVertex`, joining `a₁` and `a₂` to every vertex in `A`, and joining `b₁` and
`b₂` to every vertex in `B`. -/
def constructionGraph (X : SimpleGraph V) (A B : Set V) : SimpleGraph (V ⊕ AuxVertex) where
  Adj
    | .inl x, .inl y => X.Adj x y
    | .inl x, .inr v => match v with | .a1 | .a2 => x ∈ A | .b1 | .b2 => x ∈ B
    | .inr u, .inl y => match u with | .a1 | .a2 => y ∈ A | .b1 | .b2 => y ∈ B
    | .inr u, .inr v =>
        (u = .a1 ∧ v = .b1) ∨ (u = .b1 ∧ v = .a1) ∨
          (u = .a2 ∧ v = .b2) ∨ (u = .b2 ∧ v = .a2)
  symm := ⟨by
    rintro (x | u) (y | v) h
    · exact X.adj_symm h
    · cases v <;> exact h
    · cases u <;> exact h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by
    rintro (x | u) h
    · exact X.loopless.irrefl x h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases h1.symm.trans h2⟩

/-- Explicit edge characterization for `constructionGraph X A B` as the union of the edges of `X`,
the two auxiliary edges `{a₁, b₁}` and `{a₂, b₂}`, the edges between `{a₁, a₂}` and `A`, and the
edges between `{b₁, b₂}` and `B`. -/
lemma constructionGraph_def (X : SimpleGraph V) (A B : Set V) (u v : V ⊕ AuxVertex) :
    (constructionGraph X A B).Adj u v ↔
      (∃ x y : V, u = .inl x ∧ v = .inl y ∧ X.Adj x y) ∨
      ((u = .inr .a1 ∧ v = .inr .b1) ∨ (u = .inr .b1 ∧ v = .inr .a1) ∨
        (u = .inr .a2 ∧ v = .inr .b2) ∨ (u = .inr .b2 ∧ v = .inr .a2)) ∨
      (∃ a ∈ A, (u = .inr .a1 ∧ v = .inl a) ∨ (u = .inl a ∧ v = .inr .a1) ∨
        (u = .inr .a2 ∧ v = .inl a) ∨ (u = .inl a ∧ v = .inr .a2)) ∨
      (∃ b ∈ B, (u = .inr .b1 ∧ v = .inl b) ∨ (u = .inl b ∧ v = .inr .b1) ∨
        (u = .inr .b2 ∧ v = .inl b) ∨ (u = .inl b ∧ v = .inr .b2)) := by
  rcases u with x | u <;> rcases v with y | v
  · simp [constructionGraph]
  · cases v <;> simp [constructionGraph]
  · cases u <;> simp [constructionGraph]
  · cases u <;> cases v <;> simp [constructionGraph]

@[simp, grind =]
theorem constructionGraph_adj_inl_inl (X : SimpleGraph V) (A B : Set V) (x y : V) :
    (constructionGraph X A B).Adj (.inl x) (.inl y) ↔ X.Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem constructionGraph_adj_inl_inr (X : SimpleGraph V) (A B : Set V) (x : V) (u : AuxVertex) :
    (constructionGraph X A B).Adj (.inl x) (.inr u) ↔
      ((u = .a1 ∨ u = .a2) ∧ x ∈ A) ∨ ((u = .b1 ∨ u = .b2) ∧ x ∈ B) := by
  cases u <;> simp [constructionGraph]

@[simp, grind =]
theorem constructionGraph_adj_inr_inl (X : SimpleGraph V) (A B : Set V) (u : AuxVertex) (x : V) :
    (constructionGraph X A B).Adj (.inr u) (.inl x) ↔
      ((u = .a1 ∨ u = .a2) ∧ x ∈ A) ∨ ((u = .b1 ∨ u = .b2) ∧ x ∈ B) := by
  cases u <;> simp [constructionGraph]

@[simp, grind =]
theorem constructionGraph_adj_inr_inr (X : SimpleGraph V) (A B : Set V) (u v : AuxVertex) :
    (constructionGraph X A B).Adj (.inr u) (.inr v) ↔
      (u = .a1 ∧ v = .b1) ∨ (u = .b1 ∧ v = .a1) ∨
        (u = .a2 ∧ v = .b2) ∨ (u = .b2 ∧ v = .a2) :=
  Iff.rfl

/-- Adjacency in `constructionGraph X A B` is decidable whenever adjacency in `X` and membership
in `A` and `B` are decidable. -/
instance instDecidableRelConstructionGraphAdj (X : SimpleGraph V) (A B : Set V)
    [DecidableRel X.Adj] [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    DecidableRel (constructionGraph X A B).Adj := fun a b ↦
  match a, b with
  | .inl x, .inl y => inferInstanceAs (Decidable (X.Adj x y))
  | .inl x, .inr v =>
      match v with
      | .a1 | .a2 => inferInstanceAs (Decidable (x ∈ A))
      | .b1 | .b2 => inferInstanceAs (Decidable (x ∈ B))
  | .inr u, .inl y =>
      match u with
      | .a1 | .a2 => inferInstanceAs (Decidable (y ∈ A))
      | .b1 | .b2 => inferInstanceAs (Decidable (y ∈ B))
  | .inr u, .inr v =>
      inferInstanceAs (Decidable ((u = .a1 ∧ v = .b1) ∨ (u = .b1 ∧ v = .a1) ∨
        (u = .a2 ∧ v = .b2) ∨ (u = .b2 ∧ v = .a2)))

/-- Canonical induced-subgraph embedding of `X` into `constructionGraph X A B` via `Sum.inl`. -/
def constructionBaseEmbedding (X : SimpleGraph V) (A B : Set V) :
    X ↪g constructionGraph X A B where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem constructionBaseEmbedding_apply (X : SimpleGraph V) (A B : Set V) (x : V) :
    constructionBaseEmbedding X A B x = .inl x := by rfl

end ConstructionDef

/-! ### 2. The Unexpected Involution `γ*` and Unconditional Instability -/

/-- Left-fiber permutation of `V ⊕ AuxVertex` swapping `a₁` and `a₂` and fixing `b₁`, `b₂`, and
all base vertices in `V`. -/
def constructionLeftSwap (V : Type u) : Equiv.Perm (V ⊕ AuxVertex) :=
  Equiv.sumCongr (Equiv.refl V) (Equiv.swap .a1 .a2)

/-- Right-fiber permutation of `V ⊕ AuxVertex` swapping `b₁` and `b₂` and fixing `a₁`, `a₂`, and
all base vertices in `V`. -/
def constructionRightSwap (V : Type u) : Equiv.Perm (V ⊕ AuxVertex) :=
  Equiv.sumCongr (Equiv.refl V) (Equiv.swap .b1 .b2)

section Instability

variable {V : Type u}

@[simp, grind =]
theorem constructionLeftSwap_inl (x : V) :
    constructionLeftSwap V (.inl x) = .inl x := by rfl

@[simp, grind =]
theorem constructionLeftSwap_inr (u : AuxVertex) :
    constructionLeftSwap V (.inr u) = .inr (Equiv.swap .a1 .a2 u) := by rfl

@[simp, grind =]
theorem constructionRightSwap_inl (x : V) :
    constructionRightSwap V (.inl x) = .inl x := by rfl

@[simp, grind =]
theorem constructionRightSwap_inr (u : AuxVertex) :
    constructionRightSwap V (.inr u) = .inr (Equiv.swap .b1 .b2 u) := by rfl

/-- The swaps `constructionLeftSwap V` and `constructionRightSwap V` are distinct permutations. -/
theorem constructionLeftSwap_ne_rightSwap :
    constructionLeftSwap V ≠ constructionRightSwap V := fun h ↦ by
  have ha := DFunLike.congr_fun h (.inr .a1)
  simp only [constructionLeftSwap_inr, constructionRightSwap_inr, Equiv.swap_apply_left] at ha
  have h1 : (Equiv.swap AuxVertex.b1 .b2) .a1 = .a1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  rw [h1] at ha
  exact absurd (Sum.inr.inj ha) (by decide)

/-- The pair `(constructionLeftSwap V, constructionRightSwap V)` defines a bipartition-preserving
automorphism of `(constructionGraph X A B).bipartiteDoubleCover`. -/
theorem isDoubleCoverPairAut_constructionSwap (X : SimpleGraph V) (A B : Set V) :
    (constructionGraph X A B).IsDoubleCoverPairAut
      (constructionLeftSwap V) (constructionRightSwap V) := by
  rw [SimpleGraph.isDoubleCoverPairAut_iff]
  rintro (x | u) (y | v)
  · rfl
  · cases v <;> rfl
  · cases u <;> rfl
  · simp only [constructionLeftSwap_inr, constructionRightSwap_inr, constructionGraph_adj_inr_inr]
    revert u v
    decide

/-- The explicit unexpected automorphism `γ* = ((a₁, 0), (a₂, 0))((b₁, 1), (b₂, 1))` of the
canonical bipartite double cover `(constructionGraph X A B).bipartiteDoubleCover`. -/
def constructionUnexpectedAut (X : SimpleGraph V) (A B : Set V) :
    (constructionGraph X A B).bipartiteDoubleCover ≃g
      (constructionGraph X A B).bipartiteDoubleCover :=
  (constructionGraph X A B).doubleCoverPairAut (isDoubleCoverPairAut_constructionSwap X A B)

@[simp, grind =]
theorem constructionUnexpectedAut_inl (X : SimpleGraph V) (A B : Set V) (z : V ⊕ AuxVertex) :
    constructionUnexpectedAut X A B (.inl z) = .inl (constructionLeftSwap V z) := by rfl

@[simp, grind =]
theorem constructionUnexpectedAut_inr (X : SimpleGraph V) (A B : Set V) (z : V ⊕ AuxVertex) :
    constructionUnexpectedAut X A B (.inr z) = .inr (constructionRightSwap V z) := by rfl

@[simp]
theorem constructionUnexpectedAut_mul_self (X : SimpleGraph V) (A B : Set V) :
    constructionUnexpectedAut X A B * constructionUnexpectedAut X A B = 1 := by
  ext (z | z) <;> rcases z with x | u
  · rfl
  · exact congrArg Sum.inl (congrArg Sum.inr (Equiv.swap_apply_self .a1 .a2 u))
  · rfl
  · exact congrArg Sum.inr (congrArg Sum.inr (Equiv.swap_apply_self .b1 .b2 u))

@[simp]
theorem constructionUnexpectedAut_sq (X : SimpleGraph V) (A B : Set V) :
    constructionUnexpectedAut X A B ^ 2 = 1 := by
  rw [sq, constructionUnexpectedAut_mul_self]

/-- The automorphism `constructionUnexpectedAut X A B` is non-identity. -/
theorem constructionUnexpectedAut_ne_one (X : SimpleGraph V) (A B : Set V) :
    constructionUnexpectedAut X A B ≠ 1 := fun h ↦ by
  have ha := DFunLike.congr_fun h (.inl (.inr .a1))
  simp only [constructionUnexpectedAut_inl, constructionLeftSwap_inr, Equiv.swap_apply_left,
    RelIso.coe_one, id_eq] at ha
  exact absurd (Sum.inr.inj (Sum.inl.inj ha)) (by decide)

/-- The unexpected automorphism `γ*` of `(constructionGraph X A B).bipartiteDoubleCover` has
order `2`. -/
theorem orderOf_constructionUnexpectedAut (X : SimpleGraph V) (A B : Set V) :
    orderOf (constructionUnexpectedAut X A B) = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨constructionUnexpectedAut_sq X A B, fun m hm hpos ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  rw [pow_one]
  exact constructionUnexpectedAut_ne_one X A B

/-- The involution `constructionUnexpectedAut X A B` does not belong to the canonical automorphism
subgroup `(constructionGraph X A B).canonicalDoubleCoverAut`. -/
theorem notMem_canonicalDoubleCoverAut_constructionUnexpectedAut
    (X : SimpleGraph V) (A B : Set V) :
    constructionUnexpectedAut X A B ∉ (constructionGraph X A B).canonicalDoubleCoverAut := by
  have : Nonempty (V ⊕ AuxVertex) := ⟨.inr .a1⟩
  rw [constructionUnexpectedAut, SimpleGraph.mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff]
  exact constructionLeftSwap_ne_rightSwap

/-- For every simple graph `X` and all subsets `A, B ⊆ V`, the graph `constructionGraph X A B` is
unstable. -/
theorem not_isStable_constructionGraph (X : SimpleGraph V) (A B : Set V) :
    ¬ (constructionGraph X A B).IsStable := fun hstab ↦
  notMem_canonicalDoubleCoverAut_constructionUnexpectedAut X A B
    (SimpleGraph.isStable_iff.mp hstab (constructionUnexpectedAut X A B))

end Instability

/-! ### 3. Connectivity, Non-Bipartiteness, Twin-Freeness, and Non-Trivial Instability -/

section NonTrivialInstability

variable {V : Type u}

/-- If `X` is connected and at least one of `A` or `B` is nonempty, then `constructionGraph X A B`
is connected. -/
theorem connected_constructionGraph {X : SimpleGraph V} {A B : Set V}
    (hconn : X.Connected) (hne : A.Nonempty ∨ B.Nonempty) :
    (constructionGraph X A B).Connected := by
  have : Nonempty (V ⊕ AuxVertex) := ⟨.inr .a1⟩
  have hbase : ∀ x y : V, (constructionGraph X A B).Reachable (.inl x) (.inl y) := fun x y ↦
    (hconn.preconnected x y).map (constructionBaseEmbedding X A B).toHom
  have haux_of_A : ∀ {a₀ : V}, a₀ ∈ A → ∀ z : V ⊕ AuxVertex,
      (constructionGraph X A B).Reachable (.inl a₀) z := fun {a₀} ha₀ z ↦ by
    have ha1 : (constructionGraph X A B).Reachable (.inl a₀) (.inr .a1) :=
      SimpleGraph.Adj.reachable (by simp [ha₀])
    have ha2 : (constructionGraph X A B).Reachable (.inl a₀) (.inr .a2) :=
      SimpleGraph.Adj.reachable (by simp [ha₀])
    rcases z with x | u
    · exact hbase a₀ x
    · cases u
      · exact ha1
      · exact ha2
      · exact ha1.trans (SimpleGraph.Adj.reachable (by simp))
      · exact ha2.trans (SimpleGraph.Adj.reachable (by simp))
  have haux_of_B : ∀ {b₀ : V}, b₀ ∈ B → ∀ z : V ⊕ AuxVertex,
      (constructionGraph X A B).Reachable (.inl b₀) z := fun {b₀} hb₀ z ↦ by
    have hb1 : (constructionGraph X A B).Reachable (.inl b₀) (.inr .b1) :=
      SimpleGraph.Adj.reachable (by simp [hb₀])
    have hb2 : (constructionGraph X A B).Reachable (.inl b₀) (.inr .b2) :=
      SimpleGraph.Adj.reachable (by simp [hb₀])
    rcases z with x | u
    · exact hbase b₀ x
    · cases u
      · exact hb1.trans (SimpleGraph.Adj.reachable (by simp))
      · exact hb2.trans (SimpleGraph.Adj.reachable (by simp))
      · exact hb1
      · exact hb2
  refine ⟨fun w₁ w₂ ↦ ?_⟩
  rcases hne with ⟨a₀, ha₀⟩ | ⟨b₀, hb₀⟩
  · exact (haux_of_A ha₀ w₁).symm.trans (haux_of_A ha₀ w₂)
  · exact (haux_of_B hb₀ w₁).symm.trans (haux_of_B hb₀ w₂)

/-- Sharpness of the nonemptiness hypothesis: `constructionGraph X ∅ ∅` is always disconnected,
since `{a₁, b₁}` is an isolated edge detached from `{a₂, b₂}`. -/
theorem not_connected_constructionGraph_empty (X : SimpleGraph V) :
    ¬ (constructionGraph X ∅ ∅).Connected := fun hconn ↦ by
  let S : Set (V ⊕ AuxVertex) := {.inr .a1, .inr .b1}
  have hclosed : ∀ {u v : V ⊕ AuxVertex},
      (constructionGraph X ∅ ∅).Adj u v → u ∈ S → v ∈ S := by
    rintro (x | u) (y | v) hadj (hu | hu)
    · cases hu
    · cases hu
    · cases hu
    · cases hu
    · cases Sum.inr.inj hu; simp at hadj
    · cases Sum.inr.inj (Set.mem_singleton_iff.mp hu); simp at hadj
    · cases Sum.inr.inj hu
      rcases v with _ | _ | _ | _ <;> simp [S] at hadj ⊢
    · cases Sum.inr.inj (Set.mem_singleton_iff.mp hu)
      rcases v with _ | _ | _ | _ <;> simp [S] at hadj ⊢
  obtain ⟨p⟩ := hconn.preconnected (.inr .a1) (.inr .a2)
  have hwalk : ∀ {u v : V ⊕ AuxVertex} (q : (constructionGraph X ∅ ∅).Walk u v),
      u ∈ S → v ∈ S := fun q hu ↦ by
    induction q with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hclosed hadj hu)
  have ha2 : (Sum.inr AuxVertex.a2 : V ⊕ AuxVertex) ∈ S := hwalk p (Or.inl rfl)
  rcases ha2 with h | h <;> cases Sum.inr.inj h

/-- If `X` is non-bipartite, then `constructionGraph X A B` is non-bipartite. -/
theorem not_isBipartite_constructionGraph_of_not_isBipartite {X : SimpleGraph V}
    (A B : Set V) (hnb : ¬ X.IsBipartite) :
    ¬ (constructionGraph X A B).IsBipartite := fun ⟨c⟩ ↦
  hnb ⟨c.comp (constructionBaseEmbedding X A B).toHom⟩

/-- If `A ∩ B` is nonempty, then `constructionGraph X A B` contains a triangle `{v, a₁, b₁}` and is
therefore non-bipartite even when `X` itself is bipartite. -/
theorem not_isBipartite_constructionGraph_of_inter_nonempty {X : SimpleGraph V} {A B : Set V}
    (h : (A ∩ B).Nonempty) :
    ¬ (constructionGraph X A B).IsBipartite := fun ⟨c⟩ ↦ by
  obtain ⟨v, hvA, hvB⟩ := h
  have h01 : (c (.inl v)).val ≠ (c (.inr .a1)).val := fun heq ↦
    c.valid (by simp [hvA]) (Fin.ext heq)
  have h02 : (c (.inl v)).val ≠ (c (.inr .b1)).val := fun heq ↦
    c.valid (by simp [hvB]) (Fin.ext heq)
  have h12 : (c (.inr .a1)).val ≠ (c (.inr .b1)).val := fun heq ↦
    c.valid (by simp) (Fin.ext heq)
  have c0 := (c (.inl v)).isLt
  have c1 := (c (.inr .a1)).isLt
  have c2 := (c (.inr .b1)).isLt
  omega

/-- Exact characterization of twin-freeness for `constructionGraph X A B`: the graph `X(A, B)` is
twin-free if and only if no two distinct base vertices share the same neighborhood in `X` together
with identical membership in both `A` and `B`. -/
@[simp, grind =]
theorem isTwinFree_constructionGraph_iff (X : SimpleGraph V) (A B : Set V) :
    (constructionGraph X A B).IsTwinFree ↔
      ∀ ⦃x y : V⦄, X.neighborSet x = X.neighborSet y →
        (x ∈ A ↔ y ∈ A) → (x ∈ B ↔ y ∈ B) → x = y := by
  constructor
  · intro htf x y hN hA hB
    refine Sum.inl.inj (SimpleGraph.isTwinFree_iff.mp htf (Set.ext fun z ↦ ?_))
    rcases z with w | u
    · simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hN w
    · cases u <;> simp [SimpleGraph.mem_neighborSet, hA, hB]
  · intro hcond
    rw [SimpleGraph.isTwinFree_iff]
    have not_inl_inr : ∀ (x : V) (v : AuxVertex),
        (constructionGraph X A B).neighborSet (.inl x) ≠
          (constructionGraph X A B).neighborSet (.inr v) := fun x v hN ↦ by
      have hext : ∀ z : V ⊕ AuxVertex,
          (constructionGraph X A B).Adj (.inl x) z ↔ (constructionGraph X A B).Adj (.inr v) z :=
        fun z ↦ by simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hN z
      cases v
      · exact (by simpa using (hext (.inr .b2)).mp : x ∉ B)
          (by simpa using (hext (.inr .b1)).mpr (by simp))
      · exact (by simpa using (hext (.inr .b1)).mp : x ∉ B)
          (by simpa using (hext (.inr .b2)).mpr (by simp))
      · exact (by simpa using (hext (.inr .a2)).mp : x ∉ A)
          (by simpa using (hext (.inr .a1)).mpr (by simp))
      · exact (by simpa using (hext (.inr .a1)).mp : x ∉ A)
          (by simpa using (hext (.inr .a2)).mpr (by simp))
    rintro (x | u) (y | v) hN
    · refine congrArg Sum.inl (hcond (Set.ext fun z ↦ ?_) ?_ ?_)
      · simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hN (.inl z)
      · simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hN (.inr .a1)
      · simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hN (.inr .b1)
    · exact (not_inl_inr x v hN).elim
    · exact (not_inl_inr y u hN.symm).elim
    · refine congrArg Sum.inr ?_
      have hext : ∀ w : AuxVertex,
          ((u = .a1 ∧ w = .b1) ∨ (u = .b1 ∧ w = .a1) ∨
            (u = .a2 ∧ w = .b2) ∨ (u = .b2 ∧ w = .a2)) ↔
          ((v = .a1 ∧ w = .b1) ∨ (v = .b1 ∧ w = .a1) ∨
            (v = .a2 ∧ w = .b2) ∨ (v = .b2 ∧ w = .a2)) := fun w ↦ by
        simpa only [SimpleGraph.mem_neighborSet, constructionGraph_adj_inr_inr] using
          Set.ext_iff.mp hN (.inr w)
      clear hN not_inl_inr hcond
      revert u v hext
      decide

/-- If `X` is twin-free, then `constructionGraph X A B` is twin-free for every choice of subsets
`A, B ⊆ V`. -/
theorem isTwinFree_constructionGraph {X : SimpleGraph V} (A B : Set V) (htf : X.IsTwinFree) :
    (constructionGraph X A B).IsTwinFree :=
  (isTwinFree_constructionGraph_iff X A B).mpr fun _ _ hN _ _ ↦
    SimpleGraph.isTwinFree_iff.mp htf hN

/-- If `X` is connected, non-bipartite, and twin-free, and at least one of `A` or `B` is nonempty,
then `constructionGraph X A B` is non-trivially unstable. -/
theorem isGraphNontriviallyUnstable_constructionGraph {X : SimpleGraph V} {A B : Set V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (htf : X.IsTwinFree)
    (hne : A.Nonempty ∨ B.Nonempty) :
    (constructionGraph X A B).IsGraphNontriviallyUnstable :=
  SimpleGraph.isGraphNontriviallyUnstable_iff.mpr
    ⟨not_isStable_constructionGraph X A B,
     connected_constructionGraph hconn hne,
     isTwinFree_constructionGraph A B htf,
     not_isBipartite_constructionGraph_of_not_isBipartite A B hnb⟩

/-- For every connected, non-bipartite, twin-free graph `X`, the specialization
`constructionGraph X Set.univ ∅` is non-trivially unstable. -/
theorem isGraphNontriviallyUnstable_constructionGraph_univ_empty {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (htf : X.IsTwinFree) :
    (constructionGraph X Set.univ ∅).IsGraphNontriviallyUnstable :=
  let ⟨v⟩ := hconn.nonempty
  isGraphNontriviallyUnstable_constructionGraph hconn hnb htf (Or.inl ⟨v, trivial⟩)

/-- Every finite connected, non-bipartite, twin-free graph `X` of order `n` embeds as an induced
subgraph into a finite non-trivially unstable graph of order `n + 4`. -/
theorem exists_induced_nontriviallyUnstable_add_four [Fintype V] {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (htf : X.IsTwinFree) :
    ∃ (W : Type u) (_ : Fintype W) (Y : SimpleGraph W),
      Fintype.card W = Fintype.card V + 4 ∧
        Y.IsGraphNontriviallyUnstable ∧ Nonempty (X ↪g Y) :=
  ⟨V ⊕ AuxVertex, inferInstance, constructionGraph X Set.univ ∅,
    card_constructionVertex V,
    isGraphNontriviallyUnstable_constructionGraph_univ_empty hconn hnb htf,
    ⟨constructionBaseEmbedding X Set.univ ∅⟩⟩

end NonTrivialInstability

/-! ### 4. Small-Order Threshold `n ≥ 5` and Concrete Witnesses -/

private lemma exists_triangle_fin_four {G : SimpleGraph (Fin 4)} (hnb : ¬ G.IsBipartite) :
    ∃ a b c : Fin 4, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  have hbool : ∀ e01 e02 e03 e12 e13 e23 : Bool,
      (∀ c1 c2 c3 : Bool,
        ¬ ((e01 = true → false ≠ c1) ∧ (e02 = true → false ≠ c2) ∧
           (e03 = true → false ≠ c3) ∧ (e12 = true → c1 ≠ c2) ∧
           (e13 = true → c1 ≠ c3) ∧ (e23 = true → c2 ≠ c3))) →
      ((e01 = true ∧ e12 = true ∧ e02 = true) ∨
       (e01 = true ∧ e13 = true ∧ e03 = true) ∨
       (e02 = true ∧ e23 = true ∧ e03 = true) ∨
       (e12 = true ∧ e23 = true ∧ e13 = true)) := by
    intro e01 e02 e03 e12 e13 e23
    cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;> decide
  have hmap : ∀ a b : Bool, a ≠ b → (cond a (1 : Fin 2) 0) ≠ (cond b (1 : Fin 2) 0) := by
    intro a b; cases a <;> cases b <;> decide
  classical
  have hbad : ∀ c1 c2 c3 : Bool,
      ¬ ((decide (G.Adj 0 1) = true → false ≠ c1) ∧
         (decide (G.Adj 0 2) = true → false ≠ c2) ∧
         (decide (G.Adj 0 3) = true → false ≠ c3) ∧
         (decide (G.Adj 1 2) = true → c1 ≠ c2) ∧
         (decide (G.Adj 1 3) = true → c1 ≠ c3) ∧
         (decide (G.Adj 2 3) = true → c2 ≠ c3)) :=
    fun c1 c2 c3 ⟨h01, h02, h03, h12, h13, h23⟩ ↦
      hnb ⟨SimpleGraph.Coloring.mk
        ![0, cond c1 1 0, cond c2 1 0, cond c3 1 0] fun {x y} hadj ↦ by
          fin_cases x <;> fin_cases y
          · exact absurd hadj (G.loopless.irrefl 0)
          · exact hmap false c1 (h01 (decide_eq_true hadj))
          · exact hmap false c2 (h02 (decide_eq_true hadj))
          · exact hmap false c3 (h03 (decide_eq_true hadj))
          · exact (hmap false c1 (h01 (decide_eq_true hadj.symm))).symm
          · exact absurd hadj (G.loopless.irrefl 1)
          · exact hmap c1 c2 (h12 (decide_eq_true hadj))
          · exact hmap c1 c3 (h13 (decide_eq_true hadj))
          · exact (hmap false c2 (h02 (decide_eq_true hadj.symm))).symm
          · exact (hmap c1 c2 (h12 (decide_eq_true hadj.symm))).symm
          · exact absurd hadj (G.loopless.irrefl 2)
          · exact hmap c2 c3 (h23 (decide_eq_true hadj))
          · exact (hmap false c3 (h03 (decide_eq_true hadj.symm))).symm
          · exact (hmap c1 c3 (h13 (decide_eq_true hadj.symm))).symm
          · exact (hmap c2 c3 (h23 (decide_eq_true hadj.symm))).symm
          · exact absurd hadj (G.loopless.irrefl 3)⟩
  rcases hbool (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) hbad with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨0, 1, 2, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  · exact ⟨0, 1, 3, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  · exact ⟨0, 2, 3, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  · exact ⟨1, 2, 3, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩

private lemma paw_not_isGraphNontriviallyUnstable_fin_four {G : SimpleGraph (Fin 4)}
    (hns : ¬ G.IsStable) (hconn : G.Connected) (htf : G.IsTwinFree) (hnb : ¬ G.IsBipartite)
    (u v w p : Fin 4) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hpu : p ≠ u) (hpv : p ≠ v) (hpw : p ≠ w)
    (hcov : ∀ x : Fin 4, x = u ∨ x = v ∨ x = w ∨ x = p)
    (huv' : G.Adj u v) (hvw' : G.Adj v w) (huw' : G.Adj u w)
    (hpw' : G.Adj p w) (hnpu : ¬ G.Adj p u) (hnpv : ¬ G.Adj p v) : False := by
  classical
  obtain ⟨g₁, g₂, hne, hpair⟩ := (SimpleGraph.not_isStable_iff_exists_pairAut hconn hnb).mp hns
  have hNp : G.neighborSet p = {w} := by
    ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    rcases hcov x with hx | hx | hx | hx <;> rw [hx]
    · exact ⟨fun h ↦ absurd h hnpu, fun e ↦ absurd e huw⟩
    · exact ⟨fun h ↦ absurd h hnpv, fun e ↦ absurd e hvw⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hpw'⟩
    · exact ⟨fun h ↦ absurd h (G.loopless.irrefl p), fun e ↦ absurd e hpw⟩
  have hNu : G.neighborSet u = {v, w} := by
    ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcov x with hx | hx | hx | hx <;> rw [hx]
    · exact ⟨fun h ↦ absurd h (G.loopless.irrefl u),
        fun e ↦ e.elim (absurd · huv) (absurd · huw)⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ huv'⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ huw'⟩
    · exact ⟨fun h ↦ absurd h.symm hnpu, fun e ↦ e.elim (absurd · hpv) (absurd · hpw)⟩
  have hNv : G.neighborSet v = {u, w} := by
    ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcov x with hx | hx | hx | hx <;> rw [hx]
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ huv'.symm⟩
    · exact ⟨fun h ↦ absurd h (G.loopless.irrefl v),
        fun e ↦ e.elim (absurd · huv.symm) (absurd · hvw)⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hvw'⟩
    · exact ⟨fun h ↦ absurd h.symm hnpv, fun e ↦ e.elim (absurd · hpu) (absurd · hpw)⟩
  have hNw : G.neighborSet w = {u, v, p} := by
    ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcov x with hx | hx | hx | hx <;> rw [hx]
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ huw'.symm⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hvw'.symm⟩
    · exact ⟨fun h ↦ absurd h (G.loopless.irrefl w),
        fun e ↦ e.elim (absurd · huw.symm)
          (fun e' ↦ e'.elim (absurd · hvw.symm) (absurd · hpw.symm))⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ hpw'.symm⟩
  have hcard_p : (G.neighborSet p).ncard = 1 := by rw [hNp, Set.ncard_singleton]
  have hcard_u : (G.neighborSet u).ncard = 2 := by rw [hNu, Set.ncard_pair hvw]
  have hcard_v : (G.neighborSet v).ncard = 2 := by rw [hNv, Set.ncard_pair huw]
  have hcard_w : (G.neighborSet w).ncard = 3 := by
    rw [hNw, Set.ncard_insert_of_notMem (by simp [huv, hpu.symm]), Set.ncard_pair hpv.symm]
  have hdeg_pres : ∀ {k₁ k₂ : Equiv.Perm (Fin 4)}, G.IsDoubleCoverPairAut k₁ k₂ →
      ∀ x : Fin 4, (G.neighborSet (k₁ x)).ncard = (G.neighborSet x).ncard :=
    fun {k₁ k₂} hk x ↦ by
      rw [hk.neighborSet_apply_left x, Set.ncard_image_of_injective _ k₂.injective]
  have hfix : ∀ {k₁ k₂ : Equiv.Perm (Fin 4)}, G.IsDoubleCoverPairAut k₁ k₂ →
      k₁ p = p ∧ k₁ w = w := fun {k₁ k₂} hk ↦ by
    refine ⟨?_, ?_⟩
    · have hp1 := (hdeg_pres hk p).trans hcard_p
      rcases hcov (k₁ p) with h | h | h | h
      · rw [h, hcard_u] at hp1; omega
      · rw [h, hcard_v] at hp1; omega
      · rw [h, hcard_w] at hp1; omega
      · exact h
    · have hw3 := (hdeg_pres hk w).trans hcard_w
      rcases hcov (k₁ w) with h | h | h | h
      · rw [h, hcard_u] at hw3; omega
      · rw [h, hcard_v] at hw3; omega
      · exact h
      · rw [h, hcard_p] at hw3; omega
  have hf1 := hfix hpair
  have hf2 := hfix hpair.symm
  have hsupp_sub : SimpleGraph.permSubgroupSupport
      (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 4)))) ⊆ {u, v} := by
    intro x hx
    rw [SimpleGraph.permSubgroupSupport_closure_pair, Set.mem_ofPred_eq] at hx
    rcases hcov x with hx' | hx' | hx' | hx' <;> rw [hx'] at hx ⊢
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hx.elim (fun h ↦ h hf1.2) (fun h ↦ h hf2.2)).elim
    · exact (hx.elim (fun h ↦ h hf1.1) (fun h ↦ h hf2.1)).elim
  have h4 := hpair.four_le_ncard_support_of_isTwinFree htf hne
  have hle2 : (SimpleGraph.permSubgroupSupport
      (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 4))))).ncard ≤ 2 :=
    (Set.ncard_pair huv) ▸ Set.ncard_le_ncard hsupp_sub (Set.toFinite _)
  omega

private lemma not_isGraphNontriviallyUnstable_fin_four (G : SimpleGraph (Fin 4)) :
    ¬ G.IsGraphNontriviallyUnstable := fun hG ↦ by
  classical
  obtain ⟨hns, hconn, htf, hnb⟩ := SimpleGraph.isGraphNontriviallyUnstable_iff.mp hG
  obtain ⟨a, b, c, hab, hbc, hac⟩ := exists_triangle_fin_four hnb
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hac_ne : a ≠ c := G.ne_of_adj hac
  have hd_exists : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    have hcard : ({a, b, c} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
      have hle : ({a, b, c} : Finset (Fin 4)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      simpa using Nat.lt_of_le_of_lt hle (by decide : 3 < 4)
    obtain ⟨d, _, hdnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdnot
    push Not at hdnot
    exact ⟨d, hdnot.1, hdnot.2.1, hdnot.2.2⟩
  obtain ⟨d, hda, hdb, hdc⟩ := hd_exists
  have hcover : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := fun x ↦ by
    have h4 : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hbc_ne, hdb.symm]),
        Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
      decide
    simpa using (Finset.ext_iff.mp h4 x).mpr (Finset.mem_univ x)
  have hpaw := paw_not_isGraphNontriviallyUnstable_fin_four hns hconn htf hnb
  have htwin : ∀ (u v w p : Fin 4),
      p ≠ w → (∀ x : Fin 4, x = u ∨ x = v ∨ x = w ∨ x = p) →
      G.Adj u w → G.Adj v w → G.Adj p u → G.Adj p v → ¬ G.Adj p w → False :=
    fun u v w p hpw hcov huw' hvw' hpu' hpv' hnpw ↦ by
      refine hpw (SimpleGraph.isTwinFree_iff.mp htf (Set.ext fun x ↦ ?_))
      simp only [SimpleGraph.mem_neighborSet]
      rcases hcov x with hx | hx | hx | hx <;> rw [hx]
      · exact ⟨fun _ ↦ huw'.symm, fun _ ↦ hpu'⟩
      · exact ⟨fun _ ↦ hvw'.symm, fun _ ↦ hpv'⟩
      · exact ⟨fun h ↦ absurd h hnpw, fun h ↦ absurd h (G.loopless.irrefl w)⟩
      · exact ⟨fun h ↦ absurd h (G.loopless.irrefl p), fun h ↦ absurd h.symm hnpw⟩
  by_cases h_da : G.Adj d a <;> by_cases h_db : G.Adj d b <;> by_cases h_dc : G.Adj d c
  · have htop : G = SimpleGraph.completeGraph (Fin 4) := by
      ext x y; simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
      refine ⟨G.ne_of_adj, fun hxy ↦ ?_⟩
      rcases hcover x with hx | hx | hx | hx <;> rcases hcover y with hy | hy | hy | hy <;>
        rw [hx, hy] at hxy ⊢
      all_goals first
        | exact absurd rfl hxy
        | assumption
        | exact SimpleGraph.adj_symm G ‹_›
    rw [htop] at hns
    exact hns (SimpleGraph.isStable_completeGraph (Fin 4)
      ⟨0, 1, 2, by decide, by decide, by decide⟩)
  · exact htwin a b c d hdc hcover hac hbc h_da h_db h_dc
  · exact htwin a c b d hdb (fun x ↦ by rcases hcover x with h | h | h | h <;> tauto)
      hab hbc.symm h_da h_dc h_db
  · exact hpaw b c a d hbc_ne hac_ne.symm hab_ne.symm hdb hdc hda
      (fun x ↦ by rcases hcover x with h | h | h | h <;> tauto)
      hbc hac.symm hab.symm h_da h_db h_dc
  · exact htwin b c a d hda (fun x ↦ by rcases hcover x with h | h | h | h <;> tauto)
      hab.symm hac.symm h_db h_dc h_da
  · exact hpaw a c b d hac_ne hbc_ne.symm hab_ne hda hdc hdb
      (fun x ↦ by rcases hcover x with h | h | h | h <;> tauto)
      hac hbc.symm hab h_db h_da h_dc
  · exact hpaw a b c d hab_ne hbc_ne hac_ne hda hdb hdc hcover hab hbc hac h_dc h_da h_db
  · obtain ⟨q⟩ := hconn.preconnected d a
    cases q with
    | nil => exact hda rfl
    | @cons _ y _ hadj _ =>
      rcases hcover y with hy | hy | hy | hy <;> rw [hy] at hadj
      · exact h_da hadj
      · exact h_db hadj
      · exact h_dc hadj
      · exact G.loopless.irrefl d hadj

/-- Every finite non-trivially unstable graph has at least `5` vertices. -/
theorem five_le_card_of_isGraphNontriviallyUnstable {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsGraphNontriviallyUnstable) :
    5 ≤ Fintype.card V := by
  obtain ⟨hns, hconn, htf, hnb⟩ := SimpleGraph.isGraphNontriviallyUnstable_iff.mp hG
  obtain ⟨g₁, g₂, hne, hpair⟩ := (SimpleGraph.not_isStable_iff_exists_pairAut hconn hnb).mp hns
  have h4 : 4 ≤ Fintype.card V := by
    have hsupp := hpair.four_le_ncard_support_of_isTwinFree htf hne
    have hle : (SimpleGraph.permSubgroupSupport
        (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V)))).ncard ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ V]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  by_contra hlt
  have hc4 : Fintype.card V = 4 := by omega
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hc4
  let iso : G ≃g G.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by simp [SimpleGraph.comap_adj] }
  exact not_isGraphNontriviallyUnstable_fin_four (G.comap e.symm)
    (iso.isGraphNontriviallyUnstable_iff.mp hG)

/-- No graph on at most `4` vertices is non-trivially unstable. -/
theorem not_isGraphNontriviallyUnstable_of_card_le_four {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 4) :
    ¬ G.IsGraphNontriviallyUnstable := fun hG ↦
  Nat.not_lt.mpr hcard (five_le_card_of_isGraphNontriviallyUnstable hG)

/-- Concrete `5`-vertex witness: `constructionGraph (⊥ : SimpleGraph (Fin 1)) Set.univ Set.univ`
(the bowtie graph formed by two triangles sharing one vertex) is non-trivially unstable, showing
that the minimum order `5` is sharp and realized by `constructionGraph`. -/
theorem isGraphNontriviallyUnstable_bowtie :
    (constructionGraph (⊥ : SimpleGraph (Fin 1)) Set.univ Set.univ).IsGraphNontriviallyUnstable ∧
      Fintype.card (Fin 1 ⊕ AuxVertex) = 5 := by
  have hconn1 : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩
  have htf1 : (⊥ : SimpleGraph (Fin 1)).IsTwinFree := fun u v _ ↦ Subsingleton.elim u v
  refine ⟨SimpleGraph.isGraphNontriviallyUnstable_iff.mpr
    ⟨not_isStable_constructionGraph _ _ _,
     connected_constructionGraph hconn1 (Or.inl ⟨0, trivial⟩),
     isTwinFree_constructionGraph _ _ htf1,
     not_isBipartite_constructionGraph_of_inter_nonempty ⟨0, trivial, trivial⟩⟩,
    by simp⟩

/-- Concrete `7`-vertex joint witness: `completeGraph (Fin 3)` satisfies all hypotheses of the
non-trivial instability construction with `A = {0}` and `B = ∅`, yielding a `7`-vertex
non-trivially unstable graph containing `K_3` as an induced subgraph. -/
theorem isGraphNontriviallyUnstable_completeGraph_fin_three_singleton :
    (constructionGraph (SimpleGraph.completeGraph (Fin 3)) {0} ∅).IsGraphNontriviallyUnstable ∧
      Fintype.card (Fin 3 ⊕ AuxVertex) = 7 := by
  have hconn3 : (SimpleGraph.completeGraph (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  have hnb3 : ¬ (SimpleGraph.completeGraph (Fin 3)).IsBipartite := fun ⟨c⟩ ↦ by
    have h01 : (c 0).val ≠ (c 1).val := fun h ↦ c.valid (by decide) (Fin.ext h)
    have h02 : (c 0).val ≠ (c 2).val := fun h ↦ c.valid (by decide) (Fin.ext h)
    have h12 : (c 1).val ≠ (c 2).val := fun h ↦ c.valid (by decide) (Fin.ext h)
    have c0 := (c 0).isLt
    have c1 := (c 1).isLt
    have c2 := (c 2).isLt
    omega
  refine ⟨isGraphNontriviallyUnstable_constructionGraph hconn3 hnb3
    (SimpleGraph.isTwinFree_completeGraph (Fin 3)) (Or.inl ⟨0, Set.mem_singleton 0⟩),
    by simp⟩

end Papers.arxiv_2210_15249
