module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Morteza Hasanvand,
"The existence of m-tree-connected (g,f+f'-m)-factors using (g,f)-factors and
m-tree-connected (m,f')-factors", arXiv:2205.06717 (v1),
https://arxiv.org/abs/2205.06717. Original paper copyright (c) 2022 Morteza Hasanvand,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.TreeConnectivity
public import PaperLib.Combinatorics.GraphFactor.SetFactor

/-!
# Paper-Local Definitions for arXiv:2205.06717

This module defines the paper-local predicate `Papers.arxiv_2205_06717.IsMinTreeConnectedWith`
for minimal $m$-tree-connected subgraphs containing a prescribed pair of vertices, together with its
basic projection lemmas, building directly on the canonical multigraph factor, Hamiltonian path,
and $m$-tree-connectivity carriers in `Mathlib`, `TauCeti`, and `PaperLib`:

* `Graph.IsGFFactor`, `Graph.HasGFFactor`, `Graph.IsKFactor`
  (`PaperLib.Combinatorics.GraphFactor.Multigraph`)
* `Graph.Walk.IsHamiltonianPath` (`PaperLib.Combinatorics.EdgeColoring.AlternatingFactor`)
* `Graph.IsSetFactor`, `Graph.HasSetFactor`, `Graph.IsSpanningFTree`, `Graph.HasSpanningFTree`,
  `Graph.HasHamiltonianPath` (`PaperLib.Combinatorics.GraphFactor.SetFactor`)
* `Graph.IsTreeConnected`, `Graph.isTreeConnected_iff_forall_isVertexPartition`,
  `Graph.exists_isMatching_component_nonCutVertex`, `Graph.IsSpanningTree.exists_inc_exchange`
  (`PaperLib.Combinatorics.EdgeConnectivity.TreeConnectivity`)

## Main declarations

* `Papers.arxiv_2205_06717.IsMinTreeConnectedWith`: `Q` is a minimal $m$-tree-connected subgraph
  of `H` containing vertices `x` and `y`.
* `Papers.arxiv_2205_06717.isMinTreeConnectedWith_def`,
  `Papers.arxiv_2205_06717.isMinTreeConnectedWith_iff`,
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith.le`,
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith.left_mem`,
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith.right_mem`,
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith.isTreeConnected`,
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith.eq_of_le`,
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith.symm`: unfolding and projection API.

## Source correspondence

* Section 3, Lemma 3.1 (, line 359 of `arXiv:2205.06717v1`):
  `Papers.arxiv_2205_06717.IsMinTreeConnectedWith`.

## Formalization notes

None in this definitions module; see `Papers/arxiv_2205_06717/README.md`
(`## Formalization Notes`) for the ambient-subgraph statement note in Lemma 3.1, formalized in
`Papers/arxiv_2205_06717/TreeExchange.lean`.
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Papers.arxiv_2205_06717

section MinTreeConnectedWith

variable {α : Type u} {β : Type v}

/-- `Q` is a minimal $m$-tree-connected subgraph of `H` containing vertices `x` and `y`: `Q ≤ H`,
`x ∈ V(Q)`, `y ∈ V(Q)`, `Q` is $m$-tree-connected, and no proper subgraph of `Q` containing `x` and
`y` is $m$-tree-connected. -/
def IsMinTreeConnectedWith (Q H : Graph α β) (m : ℕ) (x y : α) : Prop :=
  Q ≤ H ∧ x ∈ V(Q) ∧ y ∈ V(Q) ∧ Q.IsTreeConnected m ∧
    ∀ Q' : Graph α β, Q' ≤ Q → x ∈ V(Q') → y ∈ V(Q') → Q'.IsTreeConnected m → Q' = Q

/-- Unfolding characterization of `IsMinTreeConnectedWith`. -/
theorem isMinTreeConnectedWith_def (Q H : Graph α β) (m : ℕ) (x y : α) :
    IsMinTreeConnectedWith Q H m x y ↔
      Q ≤ H ∧ x ∈ V(Q) ∧ y ∈ V(Q) ∧ Q.IsTreeConnected m ∧
        ∀ Q' : Graph α β, Q' ≤ Q → x ∈ V(Q') → y ∈ V(Q') → Q'.IsTreeConnected m → Q' = Q :=
  Iff.rfl

/-- Simp characterization of `IsMinTreeConnectedWith`. -/
@[simp, grind =]
theorem isMinTreeConnectedWith_iff {Q H : Graph α β} {m : ℕ} {x y : α} :
    IsMinTreeConnectedWith Q H m x y ↔
      Q ≤ H ∧ x ∈ V(Q) ∧ y ∈ V(Q) ∧ Q.IsTreeConnected m ∧
        ∀ Q' : Graph α β, Q' ≤ Q → x ∈ V(Q') → y ∈ V(Q') → Q'.IsTreeConnected m → Q' = Q :=
  Iff.rfl

/-- Every minimal $m$-tree-connected subgraph of `H` containing `x` and `y` is a subgraph of `H`. -/
theorem IsMinTreeConnectedWith.le {Q H : Graph α β} {m : ℕ} {x y : α}
    (h : IsMinTreeConnectedWith Q H m x y) : Q ≤ H := h.1

/-- The first prescribed vertex `x` belongs to `V(Q)`. -/
theorem IsMinTreeConnectedWith.left_mem {Q H : Graph α β} {m : ℕ} {x y : α}
    (h : IsMinTreeConnectedWith Q H m x y) : x ∈ V(Q) := h.2.1

/-- The second prescribed vertex `y` belongs to `V(Q)`. -/
theorem IsMinTreeConnectedWith.right_mem {Q H : Graph α β} {m : ℕ} {x y : α}
    (h : IsMinTreeConnectedWith Q H m x y) : y ∈ V(Q) := h.2.2.1

/-- Every minimal $m$-tree-connected subgraph containing `x` and `y` is $m$-tree-connected. -/
theorem IsMinTreeConnectedWith.isTreeConnected {Q H : Graph α β} {m : ℕ} {x y : α}
    (h : IsMinTreeConnectedWith Q H m x y) : Q.IsTreeConnected m := h.2.2.2.1

/-- Minimality property of `IsMinTreeConnectedWith` on subgraphs `Q' ≤ Q`. -/
theorem IsMinTreeConnectedWith.eq_of_le {Q H Q' : Graph α β} {m : ℕ} {x y : α}
    (h : IsMinTreeConnectedWith Q H m x y) (hle : Q' ≤ Q) (hx : x ∈ V(Q')) (hy : y ∈ V(Q'))
    (hm : Q'.IsTreeConnected m) : Q' = Q :=
  h.2.2.2.2 Q' hle hx hy hm

/-- Symmetry of `IsMinTreeConnectedWith` in the two prescribed vertices `x` and `y`. -/
theorem IsMinTreeConnectedWith.symm {Q H : Graph α β} {m : ℕ} {x y : α}
    (h : IsMinTreeConnectedWith Q H m x y) : IsMinTreeConnectedWith Q H m y x :=
  ⟨h.le, h.right_mem, h.left_mem, h.isTreeConnected,
    fun _ hle hy hx hm ↦ h.eq_of_le hle hx hy hm⟩

end MinTreeConnectedWith

end Papers.arxiv_2205_06717
