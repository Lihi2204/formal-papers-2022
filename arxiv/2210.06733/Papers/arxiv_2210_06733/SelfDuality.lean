module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Mallik, Bahattin Yildiz, "Codes
   from incidence matrices of hypergraphs", arXiv:2210.06733 (v1),
   https://arxiv.org/abs/2210.06733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2210_06733.Defs
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
import Mathlib.Tactic.FinCases

/-!
# Self-Duality of Binary Hypergraph Incidence Codes

This module formalizes Section 3 (Remark 3.1 and Theorem 3.2) and the connected `2`-uniform
edge-cut remark from Section 2 (p. 2, line 125) of Sudipta Mallik and Bahattin Yildiz,
*Codes from incidence matrices of hypergraphs* (`arXiv:2210.06733v1`), under standard Lean axioms.

## Main Definitions

- `IndexedHypergraph.primalGraph`: the primal simple graph (2-section) on `V` where distinct
  vertices `u ≠ v` are adjacent iff some hyperedge contains both `u` and `v`.
- `IndexedHypergraph.IsConnected`: connectedness of a hypergraph, defined as connectedness of its
  primal graph.
- `doubledPath3Hypergraph`: a connected `2`-uniform hypergraph on `3` vertices and `4` edges (a
  path of length `2` with each edge doubled) witnessing self-duality in Theorem 3.2.

## Main Results

- `IndexedHypergraph.euclideanDual_hypergraphCode_eq_checkedBy`,
  `IndexedHypergraph.isSelfDual_hypergraphCode_iff_eq_checkedBy`, and
  `IndexedHypergraph.isSelfDual_hypergraphCode_iff_isSelfOrthogonal_and_two_mul_finrank`:
  `RS(M)^⊥ = NS(M)` and the dimension-plus-self-orthogonality criterion for self-duality
  (Section 1, p. 2, and Section 3, p. 8).
- `IndexedHypergraph.dotProduct_incMatrix_row`,
  `IndexedHypergraph.incMatrix_mul_transpose_apply`,
  `IndexedHypergraph.isSelfOrthogonal_hypergraphCode_iff_mul_transpose_eq_zero`,
  `IndexedHypergraph.isSelfOrthogonal_hypergraphCode_iff_even_degree_and_even_inter`, and
  `IndexedHypergraph.isSelfOrthogonal_hypergraphCode_iff_forall_even_card_inter`:
  **Remark 3.1(2)** for arbitrary finite hypergraphs.
- `IndexedHypergraph.mem_eonv_iff_edge_cut_of_isUniform_two` and
  `IndexedHypergraph.eonv_nonempty_of_proper_subset_of_isConnected_isUniform_two`:
  the Section 2 (line 125) edge-cut characterization of `eonv(S)` for `2`-uniform hypergraphs.
- `IndexedHypergraph.finrank_hypergraphCode_of_isConnected_isUniform_two` and
  `IndexedHypergraph.finrank_hypergraphCode_of_isConnected_edge_card_le_two`:
  **Remark 3.1(1)** and the `2`-rank formula `rank_2(M) = |V| - 1` for connected `2`-uniform
  hypergraphs (and `|V|` when a loop edge is present).
- `IndexedHypergraph.isSelfDual_hypergraphCode_iff_of_isConnected_isUniform_two`:
  **Theorem 3.2** (`\label{selfdual}`), characterizing self-duality of `RS(M)` for connected
  `2`-uniform hypergraphs.
- `IndexedHypergraph.isSelfDual_ofSimpleGraph_iff` and
  `IndexedHypergraph.not_isSelfDual_ofSimpleGraph_of_two_le_card`: specialization to simple
  connected graphs.
- `doubledPath3Hypergraph_isSelfDual`: non-vacuity witness for Theorem 3.2.
-/

namespace Papers.arxiv_2210_06733

public section

open Finset Matrix Submodule TauCeti

variable {V E : Type*}

namespace IndexedHypergraph

private lemma zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  revert a b
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma vecMul_incMatrix_apply [Fintype V] [DecidableEq V]
    (H : IndexedHypergraph V E) (μ : V → ZMod 2) (e : E) :
    (μ ᵥ* H.incMatrix) e = ∑ v ∈ H.edge e, μ v := by
  simp only [vecMul, dotProduct, incMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

private lemma incMatrix_mul_transpose_eq_dotProduct_row [Fintype E] [DecidableEq V]
    (H : IndexedHypergraph V E) (u v : V) :
    (H.incMatrix * H.incMatrixᵀ) u v = H.incMatrix.row u ⬝ᵥ H.incMatrix.row v := by
  simp [Matrix.mul_apply, dotProduct]

/-! ### Dual code `RS(M)^⊥ = NS(M)` and self-duality criteria (Section 1 & Section 3) -/

/-- The Euclidean dual of the binary hypergraph code `C = RS(M)` is the null space `NS(M)` of the
incidence matrix `M` (Section 1, p. 2, line 87; Section 3, p. 8, line 451). -/
theorem euclideanDual_hypergraphCode_eq_checkedBy
    [Fintype V] [Fintype E] [DecidableEq V] (H : IndexedHypergraph V E) :
    H.hypergraphCode.euclideanDual = H.incMatrix.checkedBy := by
  ext y
  rw [H.hypergraphCode_eq_span_rows, Submodule.mem_euclideanDual_span, Matrix.mem_checkedBy_iff]
  constructor
  · intro hy
    funext u
    exact hy ⟨u, rfl⟩
  · rintro hy _ ⟨u, rfl⟩
    exact congrFun hy u

/-- A binary hypergraph code `C = RS(M)` is self-dual if and only if `RS(M) = NS(M)`
(Section 3, p. 8, line 451). -/
theorem isSelfDual_hypergraphCode_iff_eq_checkedBy
    [Fintype V] [Fintype E] [DecidableEq V] (H : IndexedHypergraph V E) :
    H.hypergraphCode.IsSelfDual ↔ H.hypergraphCode = H.incMatrix.checkedBy := by
  rw [Submodule.isSelfDual_iff, H.euclideanDual_hypergraphCode_eq_checkedBy]

/-- A binary hypergraph code `C = RS(M)` is self-dual if and only if it is self-orthogonal and
its dimension is half its length `|E|` (Section 3, p. 8, line 451). -/
theorem isSelfDual_hypergraphCode_iff_isSelfOrthogonal_and_two_mul_finrank
    [Fintype V] [Fintype E] [DecidableEq V] (H : IndexedHypergraph V E) :
    H.hypergraphCode.IsSelfDual ↔
      H.hypergraphCode.IsSelfOrthogonal ∧
        2 * Module.finrank (ZMod 2) H.hypergraphCode = Fintype.card E :=
  Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq

/-! ### Self-orthogonality characterization — Remark 3.1(2) -/

/-- The binary dot product of rows `u` and `v` of the incidence matrix `M` equals
`|E[u] ∩ E[v]| mod 2`. -/
theorem dotProduct_incMatrix_row [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : IndexedHypergraph V E) (u v : V) :
    H.incMatrix.row u ⬝ᵥ H.incMatrix.row v = (#(H.incEdges u ∩ H.incEdges v) : ZMod 2) := by
  rw [TauCeti.dotProduct_eq_card_support_inter]
  congr 2
  ext e
  simp

/-- The `(u, v)` entry of `M Mᵀ` over `𝔽₂` equals `|E[u] ∩ E[v]| mod 2`. -/
theorem incMatrix_mul_transpose_apply [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : IndexedHypergraph V E) (u v : V) :
    (H.incMatrix * H.incMatrixᵀ) u v = (#(H.incEdges u ∩ H.incEdges v) : ZMod 2) := by
  rw [H.incMatrix_mul_transpose_eq_dotProduct_row, H.dotProduct_incMatrix_row]

/-- **Remark 3.1(2)** (first equivalence, p. 8, line 459): `RS(M)` is self-orthogonal if and only
if `M Mᵀ = 0` over `𝔽₂`. -/
theorem isSelfOrthogonal_hypergraphCode_iff_mul_transpose_eq_zero
    [Fintype V] [Fintype E] [DecidableEq V] (H : IndexedHypergraph V E) :
    H.hypergraphCode.IsSelfOrthogonal ↔ H.incMatrix * H.incMatrixᵀ = 0 := by
  rw [Submodule.isSelfOrthogonal_iff_le, H.euclideanDual_hypergraphCode_eq_checkedBy,
    H.hypergraphCode_def, Matrix.generatedBy_le_checkedBy_iff]

/-- **Remark 3.1(2)** (second equivalence, p. 8, line 459): `M Mᵀ = 0` over `𝔽₂` if and only if
`M_u · M_v = 0` for all vertices `u, v ∈ V`. -/
theorem incMatrix_mul_transpose_eq_zero_iff_dotProduct_row
    [Fintype E] [DecidableEq V] (H : IndexedHypergraph V E) :
    H.incMatrix * H.incMatrixᵀ = 0 ↔
      ∀ u v : V, H.incMatrix.row u ⬝ᵥ H.incMatrix.row v = 0 := by
  constructor
  · intro h u v
    rw [← H.incMatrix_mul_transpose_eq_dotProduct_row, h, Matrix.zero_apply]
  · intro h
    ext u v
    rw [H.incMatrix_mul_transpose_eq_dotProduct_row, Matrix.zero_apply]
    exact h u v

/-- **Remark 3.1(2)** (unified combinatorial form, p. 8, lines 459–463): `RS(M)` is self-orthogonal
if and only if `|E[u] ∩ E[v]|` is even for all vertices `u, v ∈ V`. -/
theorem isSelfOrthogonal_hypergraphCode_iff_forall_even_card_inter
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (H : IndexedHypergraph V E) :
    H.hypergraphCode.IsSelfOrthogonal ↔ ∀ u v : V, Even (#(H.incEdges u ∩ H.incEdges v)) := by
  rw [H.isSelfOrthogonal_hypergraphCode_iff_mul_transpose_eq_zero,
    H.incMatrix_mul_transpose_eq_zero_iff_dotProduct_row]
  simp only [H.dotProduct_incMatrix_row, ZMod.natCast_eq_zero_iff_even]

/-- **Remark 3.1(2)** (split form, p. 8, lines 460–463): `RS(M)` is self-orthogonal if and only if
every vertex has even degree and `|E[u] ∩ E[v]|` is even for all distinct vertices `u ≠ v`. -/
theorem isSelfOrthogonal_hypergraphCode_iff_even_degree_and_even_inter
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (H : IndexedHypergraph V E) :
    H.hypergraphCode.IsSelfOrthogonal ↔
      (∀ u : V, Even (H.degree u)) ∧
        (∀ u v : V, u ≠ v → Even (#(H.incEdges u ∩ H.incEdges v))) := by
  rw [H.isSelfOrthogonal_hypergraphCode_iff_forall_even_card_inter]
  constructor
  · intro h
    refine ⟨fun u ↦ ?_, fun u v _ ↦ h u v⟩
    simpa [degree_eq_card_incEdges] using h u u
  · rintro ⟨hdeg, hne⟩ u v
    by_cases huv : u = v
    · subst huv
      simpa [degree_eq_card_incEdges] using hdeg u
    · exact hne u v huv

/-- Remark in **Theorem 3.2(b)** (p. 8, line 474): if `|E(u) ∩ E(v)|` is even for all vertices
`u, v`, then every vertex has even degree. -/
theorem even_degree_of_forall_even_card_inter
    [Fintype E] [DecidableEq V] [DecidableEq E] {H : IndexedHypergraph V E}
    (h : ∀ u v : V, Even (#(H.incEdges u ∩ H.incEdges v))) (u : V) :
    Even (H.degree u) := by
  simpa [degree_eq_card_incEdges] using h u u

/-! ### Connectedness (`primalGraph`), edge-cuts (Section 2), and rank (Remark 3.1(1)) -/

/-- The primal simple graph (2-section) of an indexed hypergraph `H = (V, E)`: distinct vertices
`u ≠ v` are adjacent if and only if they belong to a common edge of `H`. -/
def primalGraph (H : IndexedHypergraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, u ∈ H.edge e ∧ v ∈ H.edge e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.2, he.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma primalGraph_adj_def (H : IndexedHypergraph V E) :
    H.primalGraph.Adj = fun u v ↦ u ≠ v ∧ ∃ e : E, u ∈ H.edge e ∧ v ∈ H.edge e := by
  rfl

@[simp]
lemma primalGraph_adj (H : IndexedHypergraph V E) (u v : V) :
    H.primalGraph.Adj u v ↔ u ≠ v ∧ ∃ e : E, u ∈ H.edge e ∧ v ∈ H.edge e := by
  rfl

/-- An indexed hypergraph `H` is connected if its primal simple graph is connected. Note that
`SimpleGraph.Connected` includes `Nonempty V`. -/
def IsConnected (H : IndexedHypergraph V E) : Prop :=
  H.primalGraph.Connected

lemma isConnected_def (H : IndexedHypergraph V E) :
    H.IsConnected = H.primalGraph.Connected := by rfl

@[simp]
lemma isConnected_iff (H : IndexedHypergraph V E) :
    H.IsConnected ↔ H.primalGraph.Connected := by rfl

/-- The primal graph of `ofSimpleGraph G` is `G` itself. -/
@[simp]
theorem primalGraph_ofSimpleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (ofSimpleGraph G).primalGraph = G := by
  ext u v
  simp only [primalGraph_adj, mem_ofSimpleGraph_edge]
  constructor
  · rintro ⟨huv, ⟨e, he⟩, hu, hv⟩
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact he
      · exact (G.adj_comm _ _).mp he
      · exact absurd rfl huv
  · intro huv
    exact ⟨G.ne_of_adj huv, ⟨s(u, v), huv⟩, by simp, by simp⟩

/-- A simple graph `G` is connected if and only if `ofSimpleGraph G` is connected as a
hypergraph. -/
theorem isConnected_ofSimpleGraph_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (ofSimpleGraph G).IsConnected ↔ G.Connected := by
  rw [isConnected_iff, primalGraph_ofSimpleGraph]

/-- **Section 2 edge-cut observation** (p. 2, line 125): in a `2`-uniform hypergraph `H`, an edge
`e` lies in `eonv(S)` if and only if `e` crosses the cut between `S` and `V \ S` (i.e., `e = {u, v}`
with `u ∈ S` and `v ∉ S`). -/
theorem mem_eonv_iff_edge_cut_of_isUniform_two [Fintype E] [DecidableEq V]
    {H : IndexedHypergraph V E} (h2 : H.IsUniform 2) (S : Finset V) (e : E) :
    e ∈ H.eonv S ↔ ∃ u ∈ S, ∃ v ∉ S, H.edge e = {u, v} := by
  rw [isUniform_iff] at h2
  rw [mem_eonv]
  rcases Finset.card_eq_two.mp (h2 e) with ⟨a, b, hab, he⟩
  constructor
  · intro hodd
    rw [he] at hodd
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have hinter : ({a, b} : Finset V) ∩ S = {a, b} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl) <;> simp [ha, hb]
      rw [hinter, Finset.card_pair hab] at hodd
      exact absurd hodd (by decide)
    · exact ⟨a, ha, b, hb, he⟩
    · exact ⟨b, hb, a, ha, he.trans (Finset.pair_comm a b)⟩
    · have hinter : ({a, b} : Finset V) ∩ S = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [hinter, Finset.card_empty] at hodd
      exact absurd hodd (by decide)
  · rintro ⟨u, hu, v, hv, he'⟩
    have hinter : H.edge e ∩ S = {u} := by
      rw [he']
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hx hv
      · rintro rfl
        exact ⟨Or.inl rfl, hu⟩
    rw [hinter, Finset.card_singleton]
    exact odd_one

/-- In a connected `2`-uniform hypergraph `H`, every proper nonempty vertex subset `S ⊂ V`
induces a nonempty edge-cut `eonv(S)` (Section 2, p. 2, line 125). -/
theorem eonv_nonempty_of_proper_subset_of_isConnected_isUniform_two
    [Fintype E] [DecidableEq V] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (h2 : H.IsUniform 2) {S : Finset V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    (H.eonv S).Nonempty := by
  rw [isConnected_iff] at hconn
  have h2' : ∀ e : E, #(H.edge e) = 2 := (isUniform_iff H 2).mp h2
  have hreach : H.primalGraph.Reachable u v := hconn u v
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · rcases (H.primalGraph_adj a b).mp hab with ⟨hne, e, hae, hbe⟩
      have hedge : H.edge e = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [h2' e, Finset.card_pair hne]
      exact ⟨e, (mem_eonv_iff_edge_cut_of_isUniform_two h2 S e).mpr ⟨a, hu, b, hb, hedge⟩⟩

private lemma eq_of_mem_ker_vecMulLinear_of_adj [Fintype V] [DecidableEq V]
    {H : IndexedHypergraph V E} (hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2)
    {μ : V → ZMod 2} (hμ : μ ∈ LinearMap.ker H.incMatrix.vecMulLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) :
    μ u = μ v := by
  rcases (H.primalGraph_adj u v).mp hadj with ⟨huv, e, hue, hve⟩
  have hsub : ({u, v} : Finset V) ⊆ H.edge e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : #(H.edge e) = 2 := by
    have hge : 2 ≤ #(H.edge e) := by
      simpa [Finset.card_pair huv] using Finset.card_le_card hsub
    rcases hle e with h1 | h2
    · omega
    · exact h2
  have hedge : H.edge e = {u, v} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [hcard2, Finset.card_pair huv]
  have hzero : (μ ᵥ* H.incMatrix) e = 0 := by
    have hker : μ ᵥ* H.incMatrix = 0 := by
      simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hμ
    exact congrFun hker e
  rw [vecMul_incMatrix_apply, hedge, Finset.sum_pair huv, zmod2_add_eq_zero_iff] at hzero
  exact hzero

private lemma const_of_mem_ker_vecMulLinear [Fintype V] [DecidableEq V]
    {H : IndexedHypergraph V E} (hconn : H.IsConnected)
    (hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2)
    {μ : V → ZMod 2} (hμ : μ ∈ LinearMap.ker H.incMatrix.vecMulLinear) :
    ∀ u v : V, μ u = μ v := by
  rw [isConnected_iff] at hconn
  intro u v
  rcases (hconn u v) with ⟨p⟩
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    exact (eq_of_mem_ker_vecMulLinear_of_adj hle hμ hab).trans ih

/-- For a connected `2`-uniform hypergraph `H` (a connected loopless multigraph), the `2`-rank of
its incidence matrix (i.e., the dimension of `RS(M)`) is `|V| - 1`
(Theorem 3.2 proof, p. 8, line 479). -/
theorem finrank_hypergraphCode_of_isConnected_isUniform_two
    [Fintype V] [DecidableEq V] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (h2 : H.IsUniform 2) :
    Module.finrank (ZMod 2) H.hypergraphCode = Fintype.card V - 1 := by
  have h2' : ∀ e : E, #(H.edge e) = 2 := (isUniform_iff H 2).mp h2
  let L := H.incMatrix.vecMulLinear
  have hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2 := fun e ↦ Or.inr (h2' e)
  have hker : LinearMap.ker L = Submodule.span (ZMod 2) {(1 : V → ZMod 2)} := by
    ext μ
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hμ
      rcases ((isConnected_iff H).mp hconn).nonempty with ⟨v₀⟩
      refine ⟨μ v₀, ?_⟩
      ext v
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact const_of_mem_ker_vecMulLinear hconn hle hμ v₀ v
    · rintro ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      change (c • (1 : V → ZMod 2)) ᵥ* H.incMatrix = 0
      funext e
      rw [vecMul_incMatrix_apply]
      rcases Finset.card_eq_two.mp (h2' e) with ⟨a, b, hab, he⟩
      rw [he, Finset.sum_pair hab]
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply]
      exact zmod2_add_self c
  have hone_ne : (1 : V → ZMod 2) ≠ 0 := by
    rcases ((isConnected_iff H).mp hconn).nonempty with ⟨v₀⟩
    intro h0
    have h10 : (1 : ZMod 2) = 0 := congrFun h0 v₀
    exact one_ne_zero h10
  have hfinrank_ker : Module.finrank (ZMod 2) (LinearMap.ker L) = 1 := by
    rw [hker, finrank_span_singleton hone_ne]
  have hrange : LinearMap.range L = H.hypergraphCode := by
    rw [H.hypergraphCode_def, Matrix.generatedBy_def]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, hfinrank_ker, Module.finrank_pi] at hrn
  omega

/-- For a connected graph allowing loops (`∀ e, |e| = 1 ∨ |e| = 2`) that has at least one loop
edge (`∃ e, |e| = 1`), the `2`-rank of its incidence matrix is `|V|`
(Remark 3.1(1), p. 8, line 457). -/
theorem finrank_hypergraphCode_of_isConnected_of_exists_loop
    [Fintype V] [DecidableEq V] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2)
    (hloop : ∃ e : E, #(H.edge e) = 1) :
    Module.finrank (ZMod 2) H.hypergraphCode = Fintype.card V := by
  let L := H.incMatrix.vecMulLinear
  have hker : LinearMap.ker L = ⊥ := by
    ext μ
    rw [Submodule.mem_bot]
    constructor
    · intro hμ
      rcases hloop with ⟨e₀, he₀⟩
      rcases Finset.card_eq_one.mp he₀ with ⟨v₀, hv₀⟩
      have hzero : (μ ᵥ* H.incMatrix) e₀ = 0 := by
        have hker' : μ ᵥ* H.incMatrix = 0 := by
          simpa [L, LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hμ
        exact congrFun hker' e₀
      rw [vecMul_incMatrix_apply, hv₀, Finset.sum_singleton] at hzero
      funext v
      exact (const_of_mem_ker_vecMulLinear hconn hle hμ v v₀).trans hzero
    · rintro rfl
      exact zero_mem _
  have hfinrank_ker : Module.finrank (ZMod 2) (LinearMap.ker L) = 0 := by
    rw [hker, finrank_bot]
  have hrange : LinearMap.range L = H.hypergraphCode := by
    rw [H.hypergraphCode_def, Matrix.generatedBy_def]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, hfinrank_ker, add_zero, Module.finrank_pi] at hrn
  exact hrn

/-- **Remark 3.1(1)** (dimension dichotomy, p. 8, line 457): for a connected graph `H` (possibly
with loops and parallel edges, i.e., `|e| ∈ {1, 2}` for all `e`), the dimension of `RS(M)` is
either `|V| - 1` or `|V|`. -/
theorem finrank_hypergraphCode_of_isConnected_edge_card_le_two
    [Fintype V] [DecidableEq V] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2) :
    Module.finrank (ZMod 2) H.hypergraphCode = Fintype.card V - 1 ∨
      Module.finrank (ZMod 2) H.hypergraphCode = Fintype.card V := by
  by_cases hloop : ∃ e : E, #(H.edge e) = 1
  · exact Or.inr (finrank_hypergraphCode_of_isConnected_of_exists_loop hconn hle hloop)
  · push Not at hloop
    have h2 : H.IsUniform 2 := by
      rw [isUniform_iff]
      intro e
      rcases hle e with h1 | h2
      · exact absurd h1 (hloop e)
      · exact h2
    exact Or.inl (finrank_hypergraphCode_of_isConnected_isUniform_two hconn h2)

/-- **Remark 3.1(1)** (necessary conditions for self-duality, p. 8, line 457): if a connected
graph `H` (allowing loops and parallel edges) generates a self-dual code `RS(M)`, then the number
of edges `|E|` is even and satisfies `2|V| - 2 ≤ |E|`. -/
theorem even_card_edges_and_le_of_isSelfDual_of_isConnected
    [Fintype V] [Fintype E] [DecidableEq V] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2)
    (hsd : H.hypergraphCode.IsSelfDual) :
    Even (Fintype.card E) ∧ 2 * Fintype.card V - 2 ≤ Fintype.card E := by
  have hdim : 2 * Module.finrank (ZMod 2) H.hypergraphCode = Fintype.card E :=
    hsd.two_mul_finrank_eq_card
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ((isConnected_iff H).mp hconn).nonempty
  refine ⟨⟨Module.finrank (ZMod 2) H.hypergraphCode, by omega⟩, ?_⟩
  rcases finrank_hypergraphCode_of_isConnected_edge_card_le_two hconn hle with h | h <;> omega

/-- Contrapositive formulation of **Remark 3.1(1)** (p. 8, line 457): a connected graph `H`
cannot generate a self-dual code if `|E|` is odd or `|E| < 2|V| - 2`. -/
theorem not_isSelfDual_of_odd_or_lt_two_mul_card_sub_two
    [Fintype V] [Fintype E] [DecidableEq V] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (hle : ∀ e : E, #(H.edge e) = 1 ∨ #(H.edge e) = 2)
    (h : Odd (Fintype.card E) ∨ Fintype.card E < 2 * Fintype.card V - 2) :
    ¬ H.hypergraphCode.IsSelfDual := by
  intro hsd
  rcases even_card_edges_and_le_of_isSelfDual_of_isConnected hconn hle hsd with ⟨heven, hge⟩
  rcases h with hodd | hlt
  · exact Nat.not_even_iff_odd.mpr hodd heven
  · omega

/-! ### Theorem 3.2 (`\label{selfdual}`) and `SimpleGraph` specialization -/

/-- **Theorem 3.2** (`\label{selfdual}`, Section 3, p. 8, lines 470–481):
Let `H` be a connected `2`-uniform hypergraph (a connected graph without loops, possibly with
parallel edges) on finite vertex set `V` and finite edge set `E`. Then the binary linear code
`RS(M)` is self-dual if and only if:
- (a) `|E| = 2|V| - 2`, and
- (b) `|E(u) ∩ E(v)|` is even for all vertices `u, v ∈ V` (which implies even degree of each
  vertex; see `even_degree_of_forall_even_card_inter`). -/
theorem isSelfDual_hypergraphCode_iff_of_isConnected_isUniform_two
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {H : IndexedHypergraph V E}
    (hconn : H.IsConnected) (h2 : H.IsUniform 2) :
    H.hypergraphCode.IsSelfDual ↔
      Fintype.card E = 2 * Fintype.card V - 2 ∧
        ∀ u v : V, Even (#(H.incEdges u ∩ H.incEdges v)) := by
  rw [H.isSelfDual_hypergraphCode_iff_isSelfOrthogonal_and_two_mul_finrank,
    H.isSelfOrthogonal_hypergraphCode_iff_forall_even_card_inter,
    finrank_hypergraphCode_of_isConnected_isUniform_two hconn h2]
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ((isConnected_iff H).mp hconn).nonempty
  constructor
  · rintro ⟨heven, hdim⟩
    exact ⟨by omega, heven⟩
  · rintro ⟨hcard, heven⟩
    exact ⟨heven, by omega⟩

/-- Specialization of **Theorem 3.2** to a connected simple graph `G : SimpleGraph V`. -/
theorem isSelfDual_ofSimpleGraph_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected) :
    (ofSimpleGraph G).hypergraphCode.IsSelfDual ↔
      Fintype.card G.edgeSet = 2 * Fintype.card V - 2 ∧
        ∀ u v : V,
          Even (#((ofSimpleGraph G).incEdges u ∩ (ofSimpleGraph G).incEdges v)) :=
  isSelfDual_hypergraphCode_iff_of_isConnected_isUniform_two
    ((isConnected_ofSimpleGraph_iff G).mpr hconn) (isUniform_ofSimpleGraph G)

/-- No connected simple graph on at least `2` vertices generates a self-dual incidence code,
because any edge `{u, w}` has `|E(u) ∩ E(w)| = 1` (odd), violating condition (b) of Theorem 3.2. -/
theorem not_isSelfDual_ofSimpleGraph_of_two_le_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    ¬ (ofSimpleGraph G).hypergraphCode.IsSelfDual := by
  intro hsd
  have heven := ((isSelfDual_ofSimpleGraph_iff hconn).mp hsd).2
  have hlt : 1 < Fintype.card V := by omega
  rcases Fintype.exists_pair_of_one_lt_card hlt with ⟨x, y, hxy⟩
  rcases hconn x y with ⟨p⟩
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ w _ hxw _ =>
    let e₀ : G.edgeSet := ⟨s(x, w), hxw⟩
    have hne : x ≠ w := G.ne_of_adj hxw
    have hinter :
        (ofSimpleGraph G).incEdges x ∩ (ofSimpleGraph G).incEdges w = {e₀} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_inter, mem_incEdges, mem_ofSimpleGraph_edge, Finset.mem_singleton,
        Subtype.ext_iff, e₀]
      induction e using Sym2.ind with
      | h a b =>
        simp only [Sym2.mem_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact absurd rfl hne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have hodd : Even (#((ofSimpleGraph G).incEdges x ∩ (ofSimpleGraph G).incEdges w)) := heven x w
    rw [hinter, Finset.card_singleton] at hodd
    exact absurd hodd (by decide)

end IndexedHypergraph

/-! ### Non-vacuity witness for Theorem 3.2: doubled 3-vertex path -/

/-- A connected `2`-uniform hypergraph on `3` vertices and `4 = 2·3 - 2` edges obtained by
doubling both edges of the `3`-vertex path `0 — 1 — 2`:
`e₀ = e₁ = {0, 1}` and `e₂ = e₃ = {1, 2}`. -/
def doubledPath3Hypergraph : IndexedHypergraph (Fin 3) (Fin 4) where
  edge
    | 0 => {0, 1}
    | 1 => {0, 1}
    | 2 => {1, 2}
    | 3 => {1, 2}

@[simp]
lemma doubledPath3Hypergraph_edge (e : Fin 4) :
    doubledPath3Hypergraph.edge e =
      match e with
      | 0 => {0, 1}
      | 1 => {0, 1}
      | 2 => {1, 2}
      | 3 => {1, 2} := by
  rfl

theorem doubledPath3Hypergraph_isUniform_two :
    doubledPath3Hypergraph.IsUniform 2 := by
  rw [IndexedHypergraph.isUniform_iff]
  intro e
  fin_cases e <;> decide

theorem doubledPath3Hypergraph_isConnected :
    doubledPath3Hypergraph.IsConnected := by
  rw [IndexedHypergraph.isConnected_iff]
  have h01 : doubledPath3Hypergraph.primalGraph.Adj 0 1 := by
    rw [IndexedHypergraph.primalGraph_adj]
    exact ⟨by decide, 0, by simp, by simp⟩
  have h12 : doubledPath3Hypergraph.primalGraph.Adj 1 2 := by
    rw [IndexedHypergraph.primalGraph_adj]
    exact ⟨by decide, 2, by simp, by simp⟩
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 3, doubledPath3Hypergraph.primalGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0 u).symm.trans (h0 v)

theorem doubledPath3Hypergraph_even_inter :
    ∀ u v : Fin 3,
      Even (#(doubledPath3Hypergraph.incEdges u ∩ doubledPath3Hypergraph.incEdges v)) := by
  intro u v
  rw [IndexedHypergraph.incEdges_def, IndexedHypergraph.incEdges_def]
  fin_cases u <;> fin_cases v <;> decide

/-- Non-vacuity witness for **Theorem 3.2**: `doubledPath3Hypergraph` is a connected `2`-uniform
hypergraph on `3` vertices and `4 = 2·3 - 2` edges whose binary incidence code is self-dual. -/
theorem doubledPath3Hypergraph_isSelfDual :
    doubledPath3Hypergraph.hypergraphCode.IsSelfDual := by
  rw [IndexedHypergraph.isSelfDual_hypergraphCode_iff_of_isConnected_isUniform_two
    doubledPath3Hypergraph_isConnected doubledPath3Hypergraph_isUniform_two]
  exact ⟨by decide, doubledPath3Hypergraph_even_inter⟩

end

end Papers.arxiv_2210_06733
