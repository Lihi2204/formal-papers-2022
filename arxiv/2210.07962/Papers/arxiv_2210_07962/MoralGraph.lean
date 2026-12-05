module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Duttweiler, Sally W. Thurston, Anthony
   Almudevar, "Spectral Bayesian Network Theory", arXiv:2210.07962 (v1),
   https://arxiv.org/abs/2210.07962. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.DSeparation

import PaperLib.Combinatorics.Digraph.OutForest
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Weighted DAGs, Markov Boundaries, Moral Forests, and Bipartiteness (`arXiv:2210.07962v1`)

This module formalizes the foundational graph-theoretic, causal, and matrix-algebraic structures of
*Spectral Bayesian Network Theory* (`arXiv:2210.07962v1`) in `namespace Papers.arxiv_2210_07962`
under standard Lean axioms:

1. **Markov boundaries, closed parent families, and the moral graph**:
   Pearl's Markov boundary $\mathrm{mb}_D(v) = (\mathrm{pa}_D(v) \cup \mathrm{ch}_D(v) \cup
   \{u \in \mathrm{pa}_D(k) \mid k \in \mathrm{ch}_D(v)\}) \setminus \{v\}$
   (`markovBoundary`), its equivalence with undirected adjacency in the
   Frydenberg–Lauritzen moral graph (`mem_markovBoundary_iff_moralGraph_adj`) and unit
   entries of $(A_M)_{ij}$ (`moralGraph_adjMatrix_eq_one_iff_mem_markovBoundary`),
   injectivity of the closed-parent-family map $k \mapsto \{k\} \cup \mathrm{pa}_D(k)$ on acyclic
   digraphs (`injective_insert_inNeighborSet`), the closed-parent-family
   co-membership characterization of moral edges
   (`moralGraph_adj_iff_exists_mem_insert_inNeighborSet`), and Pearl's minimal Markov
   blanket $d$-separation theorem (`isDSeparated_singleton_markovBoundary`,
   `markovBoundary_subset_of_isDSeparated`).
2. **Weighted directed acyclic graphs and nilpotent adjacency matrices (`WeightedDAG`)**:
   real-weighted DAGs $G = (V, E, \xi)$ whose weight support coincides with `dag.Adj`, topological
   strictly-upper-triangular nilpotency `isNilpotent_of_support_subset`, and
   nilpotency of $A$ and $A^\top$ together with invertibility and nonsingular inverse identities for
   $I - A$ and $I - A^\top$ (`WeightedDAG.isNilpotent_adjMatrix`,
   `WeightedDAG.isUnit_one_sub_adjMatrix`, `WeightedDAG.one_sub_adjMatrix_mul_inv`,
   `WeightedDAG.transpose_inv_one_sub_adjMatrix`).
3. **Max-indegree and bipartite characterizations of moral forests**:
   equivalence on any DAG between moral acyclicity (`D.moralGraph.IsAcyclic`), moral bipartiteness
   (`D.moralGraph.IsBipartite`), parent uniqueness (`(D.inNeighborSet v).Subsingleton`), and—on
   finite vertex types—maximum indegree $\max_v \lvert \mathrm{pa}_D(v) \rvert \le 1$
   (`moralGraph_isAcyclic_iff_forall_inDegree_le_one`) and closed-parent-family
   size $\lvert \{v\} \cup \mathrm{pa}_D(v) \rvert \le 2$
   (`moralGraph_isAcyclic_iff_forall_ncard_insert_inNeighborSet_le_two`), plus
   the connected specialization `moralGraph_isTree_iff_isBipartite_of_connected`.
4. **Disconnected moral-graph counterexample and sharpness witnesses**:
   explicit `Fin 3` disproof of the literal unquantified `IsTree ↔ IsBipartite` biconditional on
   disconnected DAGs (`disconnectedMoralCounterexample`,
   `not_forall_moralGraph_isTree_iff_isBipartite`), positive connected weighted-path
   witness (`WeightedDAG.weightedPathFinThree`), collider witness on `Fin 3`, and directed `4`-cycle
   sharpness witness on `Fin 4` showing `D.IsAcyclic` cannot be omitted.

## Main declarations

All declarations live in `namespace Papers.arxiv_2210_07962`:

- `markovBoundary`, `mem_markovBoundary_iff_moralGraph_adj`,
  `moralGraph_adjMatrix_eq_one_iff_mem_markovBoundary`,
  `moralGraph_adj_iff_exists_mem_insert_inNeighborSet`,
  `injective_insert_inNeighborSet`,
  `isDSeparated_singleton_markovBoundary`,
  `markovBoundary_subset_of_isDSeparated`
- `isNilpotent_of_support_subset`, `WeightedDAG`, `WeightedDAG.ofWeight`,
  `WeightedDAG.adjMatrix`, `WeightedDAG.isNilpotent_adjMatrix`,
  `WeightedDAG.isNilpotent_adjMatrix_transpose`, `WeightedDAG.isUnit_one_sub_adjMatrix`,
  `WeightedDAG.isUnit_one_sub_adjMatrix_transpose`, `WeightedDAG.one_sub_adjMatrix_mul_inv`,
  `WeightedDAG.inv_mul_one_sub_adjMatrix`, `WeightedDAG.transpose_inv_one_sub_adjMatrix`
- `moralGraph_isAcyclic_iff_forall_inDegree_le_one`,
  `moralGraph_isAcyclic_iff_forall_ncard_insert_inNeighborSet_le_two`,
  `moralGraph_isAcyclic_iff_isBipartite`,
  `moralGraph_isTree_iff_isBipartite_of_connected`
- `disconnectedMoralCounterexample`,
  `not_isTree_moralGraph_disconnectedMoralCounterexample`,
  `not_forall_moralGraph_isTree_iff_isBipartite`,
  `WeightedDAG.weightedPathFinThree`,
  `exists_fin_four_not_isAcyclic_connected_isBipartite_not_moralGraph_isAcyclic`

## Source correspondence

`main.tex`:
- Section 2.3, Weighted DAG definition (lines 238–250): `WeightedDAG`, `WeightedDAG.ofWeight`,
  `WeightedDAG.adjMatrix`, `WeightedDAG.weight_eq_zero_iff`, `WeightedDAG.weight_diag_eq_zero`,
  `WeightedDAG.weight_mul_symm_eq_zero`.
- Section 2.3, Markov boundary and moral graph definition (lines 291–305):
  `markovBoundary`, `mem_markovBoundary_iff_moralGraph_adj`,
  `moralGraph_adjMatrix_eq_one_iff_mem_markovBoundary`,
  `isDSeparated_singleton_markovBoundary`.
- Section 3.1,  closed-parent-family cardinality step (line 326):
  `injective_insert_inNeighborSet`.
- Section 3.1,  nilpotency and $(I - A)^{-1}$ step (line 364):
  `isNilpotent_of_support_subset`, `WeightedDAG.isNilpotent_adjMatrix`,
  `WeightedDAG.isNilpotent_adjMatrix_transpose`, `WeightedDAG.isUnit_one_sub_adjMatrix`,
  `WeightedDAG.isUnit_one_sub_adjMatrix_transpose`, `WeightedDAG.one_sub_adjMatrix_mul_inv`,
  `WeightedDAG.inv_mul_one_sub_adjMatrix`, `WeightedDAG.one_sub_adjMatrix_transpose_mul_inv`,
  `WeightedDAG.inv_mul_one_sub_adjMatrix_transpose`, `WeightedDAG.transpose_inv_one_sub_adjMatrix`.
- Appendix A.2,  combinatorial characterization (lines 626–650):
  `moralGraph_isAcyclic_iff_forall_inDegree_le_one`,
  `moralGraph_isAcyclic_iff_forall_ncard_insert_inNeighborSet_le_two`.
- Appendix B.2,  closed-parent-family co-membership step (lines 698–718):
  `moralGraph_adj_iff_exists_mem_insert_inNeighborSet`,
  `mem_markovBoundary_iff_exists_mem_insert_inNeighborSet`.
- Appendix B.3,  disproof and sharp repairs (lines 751–765):
  `disconnectedMoralCounterexample`,
  `not_forall_moralGraph_isTree_iff_isBipartite`,
  `moralGraph_isAcyclic_iff_isBipartite`,
  `moralGraph_isTree_iff_isBipartite_of_connected`.

## Formalization notes

- **Appendix B.3, Lemma B.3.1 (, `main.tex:751–765`, `arXiv:2210.07962v1`)**:
  1. *Source location*: `main.tex`, Appendix B.3, Lemma B.3.1
     (lines 751–753) and proof step *"Since $G_M$ is not a tree, there exists an undirected cycle
     within $G_M$"* (line 759), compared with the paper's tree vs. sub-tree definition (line 214)
     and Lemma A.2.1 (, line 627: *"tree (or sub-tree)"*).
  2. *Mathematical explanation*: By the paper's own definition (line 214) and standard graph theory
     (`SimpleGraph.IsTree`), a tree must be both acyclic and connected, whereas a disconnected
     acyclic graph is a forest (*sub-tree*). On any disconnected DAG with maximum indegree at most
     $1$—such as the three-vertex DAG on `Fin 3` with single arc $0 \to 1$ and isolated vertex $2$—
     the moral graph $G_M$ has no cycles and is bipartite ($2$-colorable), yet $G_M$ is
     disconnected and therefore not a tree. Line 759 treats *"not a tree"* (`¬ (Connected ∧
     IsAcyclic)`) as *"contains an undirected cycle"* (`¬ IsAcyclic`), omitting the connectivity
     hypothesis needed to distinguish trees from disconnected moral forests.
  3. *Compiling counterexample*: `Papers.arxiv_2210_07962.disconnectedMoralCounterexample`,
     `Papers.arxiv_2210_07962.isAcyclic_disconnectedMoralCounterexample`,
     `Papers.arxiv_2210_07962.nonempty_arcSet_disconnectedMoralCounterexample`,
     `Papers.arxiv_2210_07962.isBipartite_moralGraph_disconnectedMoralCounterexample`,
     `Papers.arxiv_2210_07962.isAcyclic_moralGraph_disconnectedMoralCounterexample`,
     `Papers.arxiv_2210_07962.not_isTree_moralGraph_disconnectedMoralCounterexample`, and
     `Papers.arxiv_2210_07962.not_forall_moralGraph_isTree_iff_isBipartite`.
  4. *Sharp repaired theorems*: replacing `IsTree` with `IsAcyclic` (matching Lemma A.2.1's "tree
     or sub-tree", i.e. forest) gives the unconditional equivalence
     `Papers.arxiv_2210_07962.moralGraph_isAcyclic_iff_isBipartite`; imposing
     `D.moralGraph.Connected` recovers the literal tree equivalence
     `Papers.arxiv_2210_07962.moralGraph_isTree_iff_isBipartite_of_connected`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07962

open _root_.Digraph Matrix SimpleGraph

/-! ### 1. Markov Boundaries, Closed Parent Families, and the Moral Graph -/

section MarkovBoundary
variable {V : Type*}

/-- The Markov boundary $\mathrm{mb}_D(v)$ of a vertex `v` in a digraph `D`, defined as the union
of its parents `D.inNeighborSet v`, its children `D.outNeighborSet v`, and the parents of its
children, with `v` itself removed. -/
@[expose]
def markovBoundary (D : Digraph V) (v : V) : Set V :=
  (D.inNeighborSet v ∪ D.outNeighborSet v ∪
    {u | ∃ k ∈ D.outNeighborSet v, u ∈ D.inNeighborSet k}) \ {v}

/-- Definitional unfolding of `markovBoundary`. -/
lemma markovBoundary_def (D : Digraph V) (v : V) :
    markovBoundary D v =
      (D.inNeighborSet v ∪ D.outNeighborSet v ∪
        {u | ∃ k ∈ D.outNeighborSet v, u ∈ D.inNeighborSet k}) \ {v} := rfl

/-- A vertex `u` belongs to `markovBoundary D v` if and only if `u ≠ v` and either `u → v`,
`v → u`, or `v` and `u` share a common child `k` in `D`. -/
@[simp, grind =]
theorem mem_markovBoundary_iff {D : Digraph V} {u v : V} :
    u ∈ markovBoundary D v ↔
      u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ ∃ k : V, D.Adj v k ∧ D.Adj u k) := by
  simp [markovBoundary_def, and_comm, or_assoc]

/-- No vertex belongs to its own Markov boundary. -/
theorem notMem_markovBoundary_self (D : Digraph V) (v : V) : v ∉ markovBoundary D v := by
  simp

/-- In the empty digraph `⊥`, every vertex has empty Markov boundary. -/
@[simp]
theorem markovBoundary_bot (v : V) : markovBoundary (⊥ : Digraph V) v = ∅ := by
  ext
  simp

/-- Membership `u ∈ markovBoundary D v` is equivalent to undirected adjacency between `u` and `v`
in the moral graph `D.moralGraph`. -/
theorem mem_markovBoundary_iff_moralGraph_adj {D : Digraph V} {u v : V} :
    u ∈ markovBoundary D v ↔ D.moralGraph.Adj u v := by
  simp only [mem_markovBoundary_iff, moralGraph_adj]
  exact and_congr_right' (or_congr_right (or_congr_right (exists_congr fun _ ↦ and_comm)))

/-- Symmetry of Markov boundary membership: `u ∈ markovBoundary D v` holds if and only if
`v ∈ markovBoundary D u`. -/
theorem mem_markovBoundary_comm {D : Digraph V} {u v : V} :
    u ∈ markovBoundary D v ↔ v ∈ markovBoundary D u := by
  rw [mem_markovBoundary_iff_moralGraph_adj, mem_markovBoundary_iff_moralGraph_adj, adj_comm]

/-- The Markov boundary of `v` in `D` coincides with the neighbor set of `v` in `D.moralGraph`. -/
theorem markovBoundary_eq_moralGraph_neighborSet (D : Digraph V) (v : V) :
    markovBoundary D v = D.moralGraph.neighborSet v := by
  ext u
  rw [mem_markovBoundary_iff_moralGraph_adj, mem_neighborSet, adj_comm]

/-- Entry `(i, j)` of the real adjacency matrix `D.moralGraph.adjMatrix ℝ` equals `1` if and only
if `i` belongs to the Markov boundary `markovBoundary D j`. -/
theorem moralGraph_adjMatrix_eq_one_iff_mem_markovBoundary (D : Digraph V)
    [DecidableRel D.moralGraph.Adj] (i j : V) :
    D.moralGraph.adjMatrix ℝ i j = 1 ↔ i ∈ markovBoundary D j := by
  rw [SimpleGraph.adjMatrix_apply, mem_markovBoundary_iff_moralGraph_adj, ite_eq_left_iff]
  exact ⟨fun h ↦ Classical.not_not.mp fun hn ↦ zero_ne_one (h hn), fun h hn ↦ (hn h).elim⟩

/-- Entry `(i, j)` of the real adjacency matrix `D.moralGraph.adjMatrix ℝ` equals `0` if and only
if `i` does not belong to the Markov boundary `markovBoundary D j`. -/
theorem moralGraph_adjMatrix_eq_zero_iff_notMem_markovBoundary (D : Digraph V)
    [DecidableRel D.moralGraph.Adj] (i j : V) :
    D.moralGraph.adjMatrix ℝ i j = 0 ↔ i ∉ markovBoundary D j := by
  rw [SimpleGraph.adjMatrix_apply, mem_markovBoundary_iff_moralGraph_adj, ite_eq_right_iff]
  exact ⟨fun h hm ↦ one_ne_zero (h hm), fun h hm ↦ (h hm).elim⟩

/-- Two vertices `i` and `j` are adjacent in `D.moralGraph` if and only if `i ≠ j` and both belong
to a common closed parent family `insert k (D.inNeighborSet k)` for some vertex `k : V`. -/
theorem moralGraph_adj_iff_exists_mem_insert_inNeighborSet {D : Digraph V} {i j : V} :
    D.moralGraph.Adj i j ↔
      i ≠ j ∧ ∃ k : V, i ∈ insert k (D.inNeighborSet k) ∧ j ∈ insert k (D.inNeighborSet k) := by
  rw [moralGraph_adj]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro (hij | hji | ⟨c, hic, hjc⟩)
    · exact ⟨j, .inr hij, .inl rfl⟩
    · exact ⟨i, .inl rfl, .inr hji⟩
    · exact ⟨c, .inr hic, .inr hjc⟩
  · rintro ⟨k, hik, hjk⟩
    rcases hik with rfl | hik
    · exact .inr (.inl (hjk.resolve_left hne.symm))
    · rcases hjk with rfl | hjk
      · exact .inl hik
      · exact .inr (.inr ⟨k, hik, hjk⟩)

/-- A vertex `i` belongs to `markovBoundary D j` if and only if `i ≠ j` and `i, j` belong to at
least one common closed parent family `insert k (D.inNeighborSet k)`. -/
theorem mem_markovBoundary_iff_exists_mem_insert_inNeighborSet {D : Digraph V} {i j : V} :
    i ∈ markovBoundary D j ↔
      i ≠ j ∧ ∃ k : V, i ∈ insert k (D.inNeighborSet k) ∧ j ∈ insert k (D.inNeighborSet k) :=
  mem_markovBoundary_iff_moralGraph_adj.trans moralGraph_adj_iff_exists_mem_insert_inNeighborSet

/-- On any acyclic digraph `D`, assigning to each vertex `k` its closed parent family
`insert k (D.inNeighborSet k)` ($\{k\} \cup \mathrm{pa}_D(k)$) is injective. -/
theorem injective_insert_inNeighborSet {D : Digraph V} (hD : D.IsAcyclic) :
    Function.Injective (fun k : V ↦ insert k (D.inNeighborSet k)) := by
  intro j k hjk
  dsimp only at hjk
  by_contra hne
  have hj_mem : j ∈ insert k (D.inNeighborSet k) := by
    rw [← hjk]
    exact Set.mem_insert j (D.inNeighborSet j)
  have hk_mem : k ∈ insert j (D.inNeighborSet j) := by
    rw [hjk]
    exact Set.mem_insert k (D.inNeighborSet k)
  have hjk_adj : D.Adj j k := (Set.mem_insert_iff.mp hj_mem).resolve_left hne
  have hkj_adj : D.Adj k j := (Set.mem_insert_iff.mp hk_mem).resolve_left (Ne.symm hne)
  exact hD.isOriented.not_adj_symm hjk_adj hkj_adj

/-- Helper: no `markovBoundary D v`-active signed walk of length at most `n` in a loopless digraph
`D` can link `v` to a vertex outside `insert v (markovBoundary D v)`. -/
private lemma not_isActive_markovBoundary_of_length_le {D : Digraph V} (hD : D.IsLoopless) :
    ∀ (n : ℕ) {v y : V} (w : SignedWalk D v y),
      w.length ≤ n → y ∉ insert v (markovBoundary D v) → ¬ w.IsActive (markovBoundary D v)
  | _, _, _, .nil, _, hy, _ => hy (Set.mem_insert _ _)
  | _, _, _, .consBwd huv _, _, _, hw =>
    hw.2.start_notMem (mem_markovBoundary_iff.mpr ⟨hD.ne_of_adj huv, .inl huv⟩)
  | _, _, _, .consFwd hvk .nil, _, _, hw =>
    hw.2 (mem_markovBoundary_iff.mpr ⟨(hD.ne_of_adj hvk).symm, .inr (.inl hvk)⟩)
  | _, _, _, .consFwd hvk (.consFwd _ _), _, _, hw =>
    hw.2.start_notMem (mem_markovBoundary_iff.mpr ⟨(hD.ne_of_adj hvk).symm, .inr (.inl hvk)⟩)
  | 0, _, _, .consFwd _ (.consBwd _ _), hlen, _, _ => absurd hlen (by simp)
  | n + 1, v, _, .consFwd (v := k) hvk (.consBwd (v := u) huk rest), hlen, hy, hw => by
    by_cases huv : u = v
    · subst huv
      have hlen' : rest.length ≤ n := by
        simp only [SignedWalk.length_consFwd, SignedWalk.length_consBwd] at hlen
        omega
      exact not_isActive_markovBoundary_of_length_le hD n rest hlen' hy hw.2.2
    · exact hw.2.2.start_notMem (mem_markovBoundary_iff.mpr ⟨huv, .inr (.inr ⟨k, hvk, huk⟩)⟩)

/-- In any loopless digraph `D`, the Markov boundary `markovBoundary D v` $d$-separates `{v}` from
all remaining vertices `(insert v (markovBoundary D v))ᶜ`. -/
theorem isDSeparated_singleton_markovBoundary_of_isLoopless {D : Digraph V} (hD : D.IsLoopless)
    (v : V) :
    D.IsDSeparated {v} (insert v (markovBoundary D v))ᶜ (markovBoundary D v) := by
  rw [isDSeparated_iff]
  rintro ⟨x, hx, y, hy, w, hw⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact not_isActive_markovBoundary_of_length_le hD w.length w le_rfl hy hw

/-- **Markov blanket $d$-separation property**: in any acyclic digraph `D`, `markovBoundary D v`
$d$-separates `{v}` from `(insert v (markovBoundary D v))ᶜ`. -/
theorem isDSeparated_singleton_markovBoundary {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    D.IsDSeparated {v} (insert v (markovBoundary D v))ᶜ (markovBoundary D v) :=
  isDSeparated_singleton_markovBoundary_of_isLoopless hD.isLoopless v

/-- **Minimality of the Markov boundary**: in any acyclic digraph `D`, every conditioning set `B`
not containing `v` that $d$-separates `{v}` from `(insert v B)ᶜ` contains `markovBoundary D v`. -/
theorem markovBoundary_subset_of_isDSeparated {D : Digraph V} (hD : D.IsAcyclic)
    {v : V} {B : Set V} (hvB : v ∉ B) (hsep : D.IsDSeparated {v} (insert v B)ᶜ B) :
    markovBoundary D v ⊆ B := by
  intro u hu
  by_contra huB
  obtain ⟨hne, hor⟩ := mem_markovBoundary_iff.mp hu
  have hu_compl : u ∈ (insert v B)ᶜ := fun h ↦ (Set.mem_insert_iff.mp h).elim hne huB
  rw [isDSeparated_iff] at hsep
  rcases hor with huv | hvu | ⟨k, hvk, huk⟩
  · exact hsep ⟨v, rfl, u, hu_compl, .consBwd huv .nil, hvB, huB⟩
  · exact hsep ⟨v, rfl, u, hu_compl, .consFwd hvu .nil, hvB, huB⟩
  · by_cases hkB : k ∈ B
    · exact hsep ⟨v, rfl, u, hu_compl, .consFwd hvk (.consBwd huk .nil),
        hvB, D.subset_ancestorSet B hkB, huB⟩
    · have hk_compl : k ∈ (insert v B)ᶜ := fun h ↦
        (Set.mem_insert_iff.mp h).elim (hD.isLoopless.ne_of_adj hvk).symm hkB
      exact hsep ⟨v, rfl, k, hk_compl, .consFwd hvk .nil, hvB, hkB⟩

end MarkovBoundary

/-! ### 2. Topological Matrix Nilpotency and Weighted Directed Acyclic Graphs -/

section MatrixNilpotency
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any real square matrix `A : Matrix V V ℝ` on a finite vertex type whose nonzero support is
contained in an acyclic digraph `D` (`A i j ≠ 0 → D.Adj i j`) is nilpotent. -/
theorem isNilpotent_of_support_subset {D : Digraph V} (hD : D.IsAcyclic)
    {A : Matrix V V ℝ} (hsupp : ∀ i j, A i j ≠ 0 → D.Adj i j) : IsNilpotent A := by
  obtain ⟨e, he⟩ := isAcyclic_iff_exists_equiv_fin.mp hD
  let φ : Matrix V V ℝ ≃ₐ[ℝ] Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ e
  have htri : (φ A).IsUpperTriangular := by
    intro i j hji
    by_contra hne
    have hadj : D.Adj (e.symm i) (e.symm j) := by
      apply hsupp
      simpa [φ] using hne
    have hij : i < j := by simpa using he hadj
    exact lt_asymm hji hij
  have hdiag : ∀ i, (φ A) i i = 0 := by
    intro i
    by_contra hne
    have hadj : D.Adj (e.symm i) (e.symm i) := by
      apply hsupp
      simpa [φ] using hne
    exact hD.isLoopless.not_adj_self _ hadj
  obtain ⟨k, hk⟩ := Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero htri hdiag
  refine ⟨k, φ.injective ?_⟩
  rw [map_pow, hk, map_zero]

end MatrixNilpotency

/-- A real-weighted directed acyclic graph $G = (V, E, \xi)$, consisting of an acyclic digraph
`dag` on `V` together with a weight function `weight : V → V → ℝ` whose nonzero support coincides
with the directed arc relation `dag.Adj`. -/
structure WeightedDAG (V : Type*) where
  /-- The underlying directed graph $(V, E)$. -/
  dag : Digraph V
  /-- Directed acyclicity of the underlying digraph `dag`. -/
  is_acyclic : dag.IsAcyclic
  /-- The real edge-weight function $\xi : V \to V \to \mathbb{R}$. -/
  weight : V → V → ℝ
  /-- Exact support compatibility: $\xi(u, v) \neq 0$ if and only if $(u, v)$ is an arc of `dag`. -/
  weight_ne_zero_iff : ∀ u v : V, weight u v ≠ 0 ↔ dag.Adj u v

namespace WeightedDAG

section Basic
variable {V : Type*}

/-- Two weighted DAGs on `V` are equal if and only if they have the same edge weights, because the
underlying digraph is uniquely determined by the support of `weight`. -/
@[ext]
theorem ext {W₁ W₂ : WeightedDAG V} (h : ∀ u v, W₁.weight u v = W₂.weight u v) : W₁ = W₂ := by
  have hw : W₁.weight = W₂.weight := funext₂ h
  have hdag : W₁.dag = W₂.dag := by
    ext u v
    rw [← W₁.weight_ne_zero_iff, ← W₂.weight_ne_zero_iff, h u v]
  cases W₁
  cases W₂
  congr

/-- Construct a `WeightedDAG` from an acyclic digraph `D`, its acyclicity proof `hD`, a weight
function `ξ : V → V → ℝ`, and support compatibility `∀ u v, ξ u v ≠ 0 ↔ D.Adj u v`. -/
@[expose]
def ofWeight (D : Digraph V) (hD : D.IsAcyclic) (ξ : V → V → ℝ)
    (hξ : ∀ u v, ξ u v ≠ 0 ↔ D.Adj u v) : WeightedDAG V where
  dag := D
  is_acyclic := hD
  weight := ξ
  weight_ne_zero_iff := hξ

/-- Definitional unfolding of `WeightedDAG.ofWeight`. -/
lemma ofWeight_def (D : Digraph V) (hD : D.IsAcyclic) (ξ : V → V → ℝ)
    (hξ : ∀ u v, ξ u v ≠ 0 ↔ D.Adj u v) :
    ofWeight D hD ξ hξ = ⟨D, hD, ξ, hξ⟩ := rfl

/-- Underlying digraph projection of `WeightedDAG.ofWeight`. -/
@[simp, grind =]
theorem ofWeight_dag (D : Digraph V) (hD : D.IsAcyclic) (ξ : V → V → ℝ)
    (hξ : ∀ u v, ξ u v ≠ 0 ↔ D.Adj u v) :
    (ofWeight D hD ξ hξ).dag = D := rfl

/-- Weight-function projection of `WeightedDAG.ofWeight`. -/
@[simp, grind =]
theorem ofWeight_weight (D : Digraph V) (hD : D.IsAcyclic) (ξ : V → V → ℝ)
    (hξ : ∀ u v, ξ u v ≠ 0 ↔ D.Adj u v) :
    (ofWeight D hD ξ hξ).weight = ξ := rfl

/-- The edgeless weighted DAG on `V` with underlying digraph `⊥` and identically zero weights. -/
@[expose]
def empty (V : Type*) : WeightedDAG V where
  dag := ⊥
  is_acyclic := Digraph.isAcyclic_bot
  weight _ _ := 0
  weight_ne_zero_iff _ _ := by simp

/-- Definitional unfolding of `WeightedDAG.empty`. -/
lemma empty_def (V : Type*) :
    empty V = ⟨⊥, Digraph.isAcyclic_bot, fun _ _ ↦ 0, fun _ _ ↦ by simp⟩ := rfl

/-- Underlying digraph of `WeightedDAG.empty`. -/
@[simp]
theorem empty_dag : (empty V).dag = ⊥ := rfl

/-- Edge weights of `WeightedDAG.empty` vanish identically. -/
@[simp]
theorem empty_weight (u v : V) : (empty V).weight u v = 0 := rfl

/-- The weight `W.weight u v` vanishes if and only if `(u, v)` is not an arc of `W.dag`. -/
@[grind =]
theorem weight_eq_zero_iff (W : WeightedDAG V) (u v : V) :
    W.weight u v = 0 ↔ ¬ W.dag.Adj u v :=
  (not_iff_comm.mp (W.weight_ne_zero_iff u v)).symm

/-- Every diagonal weight `W.weight v v` of a weighted DAG is zero because DAGs are loopless. -/
@[simp, grind =]
theorem weight_diag_eq_zero (W : WeightedDAG V) (v : V) : W.weight v v = 0 :=
  (W.weight_eq_zero_iff v v).mpr (W.is_acyclic.isLoopless.not_adj_self v)

/-- For any pair of vertices `u, v`, at least one of `W.weight u v` and `W.weight v u` vanishes by
asymmetry of the underlying DAG. -/
@[simp]
theorem weight_mul_symm_eq_zero (W : WeightedDAG V) (u v : V) :
    W.weight u v * W.weight v u = 0 := by
  by_cases huv : W.dag.Adj u v
  · rw [(W.weight_eq_zero_iff v u).mpr (W.is_acyclic.isOriented.not_adj_symm huv), mul_zero]
  · rw [(W.weight_eq_zero_iff u v).mpr huv, zero_mul]

/-- The weighted adjacency matrix $A \in \mathbb{R}^{V \times V}$ of a weighted DAG `W`, with
entries $A_{ij} = \xi(i, j)$. -/
@[expose]
def adjMatrix (W : WeightedDAG V) : Matrix V V ℝ :=
  Matrix.of W.weight

/-- Definitional unfolding of `WeightedDAG.adjMatrix`. -/
lemma adjMatrix_def (W : WeightedDAG V) : W.adjMatrix = Matrix.of W.weight := rfl

/-- Entry `(i, j)` of `W.adjMatrix` equals `W.weight i j`. -/
@[simp, grind =]
theorem adjMatrix_apply (W : WeightedDAG V) (i j : V) :
    W.adjMatrix i j = W.weight i j := rfl

/-- The weighted adjacency matrix of `WeightedDAG.empty` is zero. -/
@[simp]
theorem adjMatrix_empty : (empty V).adjMatrix = 0 := by
  ext
  simp

/-- Entry `(i, j)` of `W.adjMatrix` is nonzero if and only if `W.dag.Adj i j`. -/
theorem adjMatrix_ne_zero_iff (W : WeightedDAG V) (i j : V) :
    W.adjMatrix i j ≠ 0 ↔ W.dag.Adj i j :=
  W.weight_ne_zero_iff i j

/-- Entry `(i, j)` of `W.adjMatrix` is zero if and only if `¬ W.dag.Adj i j`. -/
theorem adjMatrix_eq_zero_iff (W : WeightedDAG V) (i j : V) :
    W.adjMatrix i j = 0 ↔ ¬ W.dag.Adj i j :=
  W.weight_eq_zero_iff i j

/-- Every diagonal entry of `W.adjMatrix` vanishes. -/
theorem adjMatrix_diag_eq_zero (W : WeightedDAG V) (i : V) : W.adjMatrix i i = 0 :=
  W.weight_diag_eq_zero i

end Basic

section NilpotencyAndInverse
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted adjacency matrix `W.adjMatrix` of any finite weighted DAG is nilpotent. -/
theorem isNilpotent_adjMatrix (W : WeightedDAG V) : IsNilpotent W.adjMatrix :=
  isNilpotent_of_support_subset W.is_acyclic fun i j hij ↦ (W.weight_ne_zero_iff i j).mp hij

/-- The transposed weighted adjacency matrix `W.adjMatrixᵀ` of any finite weighted DAG is
nilpotent. -/
theorem isNilpotent_adjMatrix_transpose (W : WeightedDAG V) : IsNilpotent W.adjMatrixᵀ :=
  isNilpotent_of_support_subset W.is_acyclic.reverse fun i j hij ↦
    (W.weight_ne_zero_iff j i).mp hij

/-- For any finite weighted DAG `W`, `1 - W.adjMatrix` is a unit in `Matrix V V ℝ`. -/
theorem isUnit_one_sub_adjMatrix (W : WeightedDAG V) : IsUnit (1 - W.adjMatrix) :=
  W.isNilpotent_adjMatrix.isUnit_one_sub

/-- For any finite weighted DAG `W`, `1 - W.adjMatrixᵀ` is a unit in `Matrix V V ℝ`. -/
theorem isUnit_one_sub_adjMatrix_transpose (W : WeightedDAG V) : IsUnit (1 - W.adjMatrixᵀ) :=
  W.isNilpotent_adjMatrix_transpose.isUnit_one_sub

/-- For any finite weighted DAG `W`, `1 - W.adjMatrix` has invertible determinant. -/
theorem isUnit_det_one_sub_adjMatrix (W : WeightedDAG V) : IsUnit (1 - W.adjMatrix).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp W.isUnit_one_sub_adjMatrix

/-- For any finite weighted DAG `W`, `1 - W.adjMatrixᵀ` has invertible determinant. -/
theorem isUnit_det_one_sub_adjMatrix_transpose (W : WeightedDAG V) :
    IsUnit (1 - W.adjMatrixᵀ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp W.isUnit_one_sub_adjMatrix_transpose

/-- Right nonsingular inverse cancellation for `1 - W.adjMatrix`. -/
@[simp]
theorem one_sub_adjMatrix_mul_inv (W : WeightedDAG V) :
    (1 - W.adjMatrix) * (1 - W.adjMatrix)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ W.isUnit_det_one_sub_adjMatrix

/-- Left nonsingular inverse cancellation for `1 - W.adjMatrix`. -/
@[simp]
theorem inv_mul_one_sub_adjMatrix (W : WeightedDAG V) :
    (1 - W.adjMatrix)⁻¹ * (1 - W.adjMatrix) = 1 :=
  Matrix.nonsing_inv_mul _ W.isUnit_det_one_sub_adjMatrix

/-- Right nonsingular inverse cancellation for `1 - W.adjMatrixᵀ`. -/
@[simp]
theorem one_sub_adjMatrix_transpose_mul_inv (W : WeightedDAG V) :
    (1 - W.adjMatrixᵀ) * (1 - W.adjMatrixᵀ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ W.isUnit_det_one_sub_adjMatrix_transpose

/-- Left nonsingular inverse cancellation for `1 - W.adjMatrixᵀ`. -/
@[simp]
theorem inv_mul_one_sub_adjMatrix_transpose (W : WeightedDAG V) :
    (1 - W.adjMatrixᵀ)⁻¹ * (1 - W.adjMatrixᵀ) = 1 :=
  Matrix.nonsing_inv_mul _ W.isUnit_det_one_sub_adjMatrix_transpose

/-- Transposition commutes with inverting `1 - W.adjMatrix`:
`((1 - W.adjMatrix)⁻¹)ᵀ = (1 - W.adjMatrixᵀ)⁻¹`. -/
theorem transpose_inv_one_sub_adjMatrix (W : WeightedDAG V) :
    ((1 - W.adjMatrix)⁻¹)ᵀ = (1 - W.adjMatrixᵀ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one]

end NilpotencyAndInverse
end WeightedDAG

/-! ### 3. Max-Indegree and Bipartite Characterizations of Moral Forests -/

section MoralForests
variable {V : Type*}

/-- When every vertex of `D` has at most one parent (`(D.inNeighborSet v).Subsingleton`), no two
distinct vertices share a common child, so `D.moralGraph` coincides with the inclusive underlying
simple graph `D.toSimpleGraphInclusive`. -/
theorem moralGraph_eq_toSimpleGraphInclusive_of_inNeighborSet_subsingleton {D : Digraph V}
    (hsub : ∀ v : V, (D.inNeighborSet v).Subsingleton) :
    D.moralGraph = D.toSimpleGraphInclusive := by
  ext u v
  simp only [moralGraph_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine and_congr_right fun hne ↦ ⟨?_, fun h ↦ h.elim .inl (.inr ∘ .inl)⟩
  rintro (huv | hvu | ⟨c, huc, hvc⟩)
  · exact .inl huv
  · exact .inr hvu
  · exact (hne (hsub c huc hvc)).elim

/-- In any loopless digraph `D` whose moral graph `D.moralGraph` is bipartite, every vertex has at
most one parent (`(D.inNeighborSet v).Subsingleton`), since two distinct parents `u₁ ≠ u₂` of `v`
would span a $3$-clique `{u₁, u₂, v}` in `D.moralGraph`. -/
theorem inNeighborSet_subsingleton_of_moralGraph_isBipartite {D : Digraph V}
    (hD : D.IsLoopless) (hbip : D.moralGraph.IsBipartite) (v : V) :
    (D.inNeighborSet v).Subsingleton := by
  obtain ⟨c⟩ := hbip
  intro u₁ hu₁ u₂ hu₂
  by_contra hne
  have hu₁v : D.moralGraph.Adj u₁ v := ⟨hD.ne_of_adj hu₁, .inl hu₁⟩
  have hu₂v : D.moralGraph.Adj u₂ v := ⟨hD.ne_of_adj hu₂, .inl hu₂⟩
  have hu₁₂ : D.moralGraph.Adj u₁ u₂ := ⟨hne, .inr (.inr ⟨v, hu₁, hu₂⟩)⟩
  have hc₁v : c u₁ ≠ c v := c.valid hu₁v
  have hc₂v : c u₂ ≠ c v := c.valid hu₂v
  have hc₁₂ : c u₁ ≠ c u₂ := c.valid hu₁₂
  omega

/-- On any acyclic digraph `D`, the moral graph `D.moralGraph` is acyclic (a forest) if and only if
every vertex has at most one parent (`(D.inNeighborSet v).Subsingleton`). -/
theorem moralGraph_isAcyclic_iff_inNeighborSet_subsingleton {D : Digraph V}
    (hD : D.IsAcyclic) :
    D.moralGraph.IsAcyclic ↔ ∀ v : V, (D.inNeighborSet v).Subsingleton := by
  refine ⟨fun hacyc ↦ inNeighborSet_subsingleton_of_moralGraph_isBipartite hD.isLoopless
    hacyc.isBipartite, fun hsub ↦ ?_⟩
  have hout : D.IsOutForest := ⟨hD, fun u₁ u₂ v h₁ h₂ ↦ hsub v h₁ h₂⟩
  rw [moralGraph_eq_toSimpleGraphInclusive_of_inNeighborSet_subsingleton hsub]
  exact hout.isAcyclic_toSimpleGraphInclusive

/-- **Moral forest–bipartite equivalence**: for every acyclic digraph `D` on an arbitrary vertex
type `V`, the moral graph `D.moralGraph` is acyclic (an undirected forest) if and only if
`D.moralGraph` is bipartite. -/
theorem moralGraph_isAcyclic_iff_isBipartite {D : Digraph V} (hD : D.IsAcyclic) :
    D.moralGraph.IsAcyclic ↔ D.moralGraph.IsBipartite :=
  ⟨SimpleGraph.IsAcyclic.isBipartite, fun hbip ↦
    (moralGraph_isAcyclic_iff_inNeighborSet_subsingleton hD).mpr
      (inNeighborSet_subsingleton_of_moralGraph_isBipartite hD.isLoopless hbip)⟩

/-- **Connected moral tree–bipartite equivalence**: for every acyclic digraph `D` whose moral graph
`D.moralGraph` is connected, `D.moralGraph` is a tree if and only if `D.moralGraph` is bipartite. -/
theorem moralGraph_isTree_iff_isBipartite_of_connected {D : Digraph V}
    (hD : D.IsAcyclic) (hconn : D.moralGraph.Connected) :
    D.moralGraph.IsTree ↔ D.moralGraph.IsBipartite := by
  rw [SimpleGraph.isTree_iff, and_iff_right hconn, moralGraph_isAcyclic_iff_isBipartite hD]

end MoralForests

section FiniteMoralForests

/-- **Maximum-indegree characterization of moral forests**: for every acyclic digraph `D` on a
finite vertex type `V`, the moral graph `D.moralGraph` is acyclic if and only if every vertex of
`D` has indegree at most `1`. -/
theorem moralGraph_isAcyclic_iff_forall_inDegree_le_one {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) :
    D.moralGraph.IsAcyclic ↔ ∀ v : V, D.inDegree v ≤ 1 := by
  rw [moralGraph_isAcyclic_iff_inNeighborSet_subsingleton hD]
  refine forall_congr' fun v ↦ ?_
  rw [inDegree_def, Set.ncard_le_one_iff (Set.toFinite _)]
  exact ⟨fun h _ _ ha hb ↦ h ha hb, fun h _ ha _ hb ↦ h ha hb⟩

/-- In any finite loopless digraph `D`, the cardinality of the closed parent family
`insert v (D.inNeighborSet v)` equals `D.inDegree v + 1`. -/
theorem ncard_insert_inNeighborSet_of_isLoopless {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) :
    (insert v (D.inNeighborSet v)).ncard = D.inDegree v + 1 := by
  rw [Set.ncard_insert_of_notMem (hD.not_adj_self v) (Set.toFinite _), inDegree_def]

/-- In any finite acyclic digraph `D`, the cardinality of the closed parent family
`insert v (D.inNeighborSet v)` equals `D.inDegree v + 1`. -/
theorem ncard_insert_inNeighborSet {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) :
    (insert v (D.inNeighborSet v)).ncard = D.inDegree v + 1 :=
  ncard_insert_inNeighborSet_of_isLoopless hD.isLoopless v

/-- On any finite acyclic digraph `D`, the moral graph `D.moralGraph` is acyclic if and only if
every closed parent family `insert v (D.inNeighborSet v)` has cardinality at most `2`. -/
theorem moralGraph_isAcyclic_iff_forall_ncard_insert_inNeighborSet_le_two {V : Type*}
    [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.moralGraph.IsAcyclic ↔ ∀ v : V, (insert v (D.inNeighborSet v)).ncard ≤ 2 := by
  cases nonempty_fintype V
  rw [moralGraph_isAcyclic_iff_forall_inDegree_le_one hD]
  refine forall_congr' fun v ↦ ?_
  rw [ncard_insert_inNeighborSet hD v]
  omega

end FiniteMoralForests

/-! ### 4. Disconnected Moral-Graph Counterexample and Sharpness Witnesses -/

section CounterexamplesAndWitnesses

/-- Explicit three-vertex disconnected DAG on `Fin 3` with single directed arc `0 → 1` and isolated
vertex `2`, refuting the literal unquantified `IsTree ↔ IsBipartite` biconditional on disconnected
DAGs. -/
@[expose]
def disconnectedMoralCounterexample : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Definitional unfolding of `disconnectedMoralCounterexample`. -/
lemma disconnectedMoralCounterexample_def :
    disconnectedMoralCounterexample = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := rfl

/-- Adjacency characterization for `disconnectedMoralCounterexample`. -/
@[simp, grind =]
theorem disconnectedMoralCounterexample_adj (u v : Fin 3) :
    disconnectedMoralCounterexample.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

/-- `disconnectedMoralCounterexample` (`0 → 1` with isolated `2` on `Fin 3`) is a directed acyclic
graph. -/
theorem isAcyclic_disconnectedMoralCounterexample :
    disconnectedMoralCounterexample.IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨hu, hv⟩ ↦ by subst hu hv; decide⟩

/-- `disconnectedMoralCounterexample` has a nonempty arc set (witnessed by `(0, 1)`). -/
theorem nonempty_arcSet_disconnectedMoralCounterexample :
    disconnectedMoralCounterexample.arcSet.Nonempty :=
  ⟨(0, 1), rfl, rfl⟩

/-- The moral graph of `disconnectedMoralCounterexample` is acyclic (a forest). -/
theorem isAcyclic_moralGraph_disconnectedMoralCounterexample :
    disconnectedMoralCounterexample.moralGraph.IsAcyclic := by
  have hacyc := isAcyclic_disconnectedMoralCounterexample
  refine (moralGraph_isAcyclic_iff_inNeighborSet_subsingleton hacyc).mpr fun _ _ hu₁ _ hu₂ ↦ ?_
  exact hu₁.1.trans hu₂.1.symm

/-- The moral graph of `disconnectedMoralCounterexample` is bipartite. -/
theorem isBipartite_moralGraph_disconnectedMoralCounterexample :
    disconnectedMoralCounterexample.moralGraph.IsBipartite :=
  isAcyclic_moralGraph_disconnectedMoralCounterexample.isBipartite

/-- Vertex `2` has no incident edges in `disconnectedMoralCounterexample.moralGraph`, so the moral
graph is disconnected. -/
theorem not_connected_moralGraph_disconnectedMoralCounterexample :
    ¬ disconnectedMoralCounterexample.moralGraph.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 2 0
  cases w with
  | @cons _ b _ h2b _ =>
    rcases h2b.2 with ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨_, ⟨h2, _⟩, _⟩ <;> exact absurd h2 (by decide)

/-- The moral graph of `disconnectedMoralCounterexample` is not a tree, because vertex `2` is
disconnected from `{0, 1}`. -/
theorem not_isTree_moralGraph_disconnectedMoralCounterexample :
    ¬ disconnectedMoralCounterexample.moralGraph.IsTree :=
  fun htree ↦ not_connected_moralGraph_disconnectedMoralCounterexample htree.connected

/-- Disproof of the literal `IsTree ↔ IsBipartite` equivalence over all DAGs on `Fin 3`: there
exists an acyclic digraph `D : Digraph (Fin 3)` whose moral graph is bipartite yet not a tree. -/
theorem not_forall_moralGraph_isTree_iff_isBipartite :
    ¬ ∀ (D : Digraph (Fin 3)), D.IsAcyclic →
        (D.moralGraph.IsTree ↔ D.moralGraph.IsBipartite) := by
  intro hall
  exact not_isTree_moralGraph_disconnectedMoralCounterexample
    ((hall disconnectedMoralCounterexample isAcyclic_disconnectedMoralCounterexample).mpr
      isBipartite_moralGraph_disconnectedMoralCounterexample)

/-- On the collider DAG `colliderDigraphFinThree` (`0 → 1 ← 2`), co-parents `0` and `2` lie in each
other's Markov boundary despite having no directed arc between them in either direction. -/
theorem mem_markovBoundary_colliderDigraphFinThree :
    (0 : Fin 3) ∈ markovBoundary colliderDigraphFinThree 2 ∧
      ¬ colliderDigraphFinThree.Adj 0 2 ∧ ¬ colliderDigraphFinThree.Adj 2 0 := by
  refine ⟨mem_markovBoundary_iff.mpr ⟨by decide, .inr (.inr ⟨1, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩)⟩,
    by simp, by simp⟩

/-- On the collider DAG `colliderDigraphFinThree` (`0 → 1 ← 2`), vertex `1` has two distinct
parents, so the moral graph is neither bipartite nor acyclic. -/
theorem not_isBipartite_moralGraph_colliderDigraphFinThree :
    ¬ colliderDigraphFinThree.moralGraph.IsBipartite ∧
      ¬ colliderDigraphFinThree.moralGraph.IsAcyclic := by
  have hnbip : ¬ colliderDigraphFinThree.moralGraph.IsBipartite := by
    intro hbip
    have hloop := isAcyclic_colliderDigraphFinThree.isLoopless
    have hsub := inNeighborSet_subsingleton_of_moralGraph_isBipartite hloop hbip 1
    have h02 : (0 : Fin 3) = 2 := hsub (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
    exact absurd h02 (by decide)
  exact ⟨hnbip, fun hacyc ↦ hnbip hacyc.isBipartite⟩

/-- **Sharpness of directed acyclicity**: on `Fin 4`, the directed $4$-cycle `0 → 1 → 2 → 3 → 0`
is not acyclic, yet its moral graph (the undirected $4$-cycle $C_4$) is connected and bipartite
while failing to be acyclic or a tree. -/
theorem exists_fin_four_not_isAcyclic_connected_isBipartite_not_moralGraph_isAcyclic :
    ∃ D : Digraph (Fin 4),
      ¬ D.IsAcyclic ∧ D.moralGraph.Connected ∧ D.moralGraph.IsBipartite ∧
        ¬ D.moralGraph.IsAcyclic ∧ ¬ D.moralGraph.IsTree := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
  have hnot_acyc : ¬ D.IsAcyclic := by
    intro hD
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h23 : D.Adj 2 3 := rfl
    have h30 : D.Adj 3 0 := rfl
    exact hD 0 ((((Relation.TransGen.single h01).tail h12).tail h23).tail h30)
  have hm01 : D.moralGraph.Adj 0 1 := ⟨by decide, .inl rfl⟩
  have hm12 : D.moralGraph.Adj 1 2 := ⟨by decide, .inl rfl⟩
  have hm23 : D.moralGraph.Adj 2 3 := ⟨by decide, .inl rfl⟩
  have hm30 : D.moralGraph.Adj 3 0 := ⟨by decide, .inl rfl⟩
  have hconn : D.moralGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 4, D.moralGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact hm01.reachable
      · exact hm01.reachable.trans hm12.reachable
      · exact hm30.symm.reachable
    exact (h0 u).symm.trans (h0 v)
  have hbip : D.moralGraph.IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) ?_⟩
    intro u v huv
    rcases huv.2 with h1 | h2 | ⟨c, hc1, hc2⟩
    · change v = u + 1 at h1
      subst h1
      fin_cases u <;> decide
    · change u = v + 1 at h2
      subst h2
      fin_cases v <;> decide
    · change c = u + 1 at hc1
      change c = v + 1 at hc2
      exact (huv.1 (add_right_cancel (hc1.symm.trans hc2))).elim
  have hnot_moral_acyc : ¬ D.moralGraph.IsAcyclic := by
    intro hacyc
    let w : D.moralGraph.Walk 0 0 := .cons hm01 (.cons hm12 (.cons hm23 (.cons hm30 .nil)))
    have hw_cycle : w.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, fun h ↦ by simpa [w] using congrArg SimpleGraph.Walk.length h, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def]
        simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
        decide
      · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
        decide
    exact hacyc w hw_cycle
  exact ⟨D, hnot_acyc, hconn, hbip, hnot_moral_acyc, fun ht ↦ hnot_moral_acyc ht.isAcyclic⟩

end CounterexamplesAndWitnesses

namespace WeightedDAG
section Witnesses

/-- Concrete connected three-vertex weighted DAG `0 → 1 → 2` on `Fin 3` with signed edge weights
$\xi(0, 1) = 2$ and $\xi(1, 2) = -3$, jointly witnessing non-vacuity of all connected moral-tree
and nilpotent-matrix hypotheses. -/
@[expose]
def weightedPathFinThree : WeightedDAG (Fin 3) where
  dag := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  is_acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
  weight u v := if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then -3 else 0
  weight_ne_zero_iff u v := by
    fin_cases u <;> fin_cases v <;> norm_num

/-- Definitional unfolding of `WeightedDAG.weightedPathFinThree`. -/
lemma weightedPathFinThree_def :
    weightedPathFinThree.weight =
      fun u v : Fin 3 ↦ if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then -3 else 0 := rfl

/-- Joint non-vacuity check on `weightedPathFinThree`: its underlying DAG has a nonempty arc set,
every vertex has indegree at most `1`, its moral graph is connected, a tree, and bipartite, and its
weighted adjacency matrix is nonzero with invertible `1 - W.adjMatrix`. -/
theorem moralGraph_weightedPathFinThree_isTree_and_isBipartite :
    weightedPathFinThree.dag.arcSet.Nonempty ∧
      (∀ v : Fin 3, weightedPathFinThree.dag.inDegree v ≤ 1) ∧
      weightedPathFinThree.dag.moralGraph.Connected ∧
      weightedPathFinThree.dag.moralGraph.IsTree ∧
      weightedPathFinThree.dag.moralGraph.IsBipartite ∧
      weightedPathFinThree.adjMatrix ≠ 0 ∧
      IsUnit (1 - weightedPathFinThree.adjMatrix) := by
  let W := weightedPathFinThree
  have hm01 : W.dag.moralGraph.Adj 0 1 := ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩
  have hm12 : W.dag.moralGraph.Adj 1 2 := ⟨by decide, .inl (.inr ⟨rfl, rfl⟩)⟩
  have hconn : W.dag.moralGraph.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h1 : ∀ x : Fin 3, W.dag.moralGraph.Reachable 1 x := by
      intro x
      fin_cases x
      · exact hm01.symm.reachable
      · exact Reachable.refl 1
      · exact hm12.reachable
    exact (h1 u).symm.trans (h1 v)
  have hsub : ∀ v : Fin 3, (W.dag.inNeighborSet v).Subsingleton := by
    intro v u₁ hu₁ u₂ hu₂
    rcases hu₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
      first | rfl | exact absurd h2 (by decide)
  have hacyc : W.dag.moralGraph.IsAcyclic :=
    (moralGraph_isAcyclic_iff_inNeighborSet_subsingleton W.is_acyclic).mpr hsub
  have htree : W.dag.moralGraph.IsTree := ⟨hconn, hacyc⟩
  have hne_zero : W.adjMatrix ≠ 0 := by
    intro h0
    have h01 : W.adjMatrix 0 1 = 0 := by rw [h0]; rfl
    have h2 : W.adjMatrix 0 1 = 2 := by simp [W, weightedPathFinThree_def]
    linarith
  exact ⟨⟨(0, 1), .inl ⟨rfl, rfl⟩⟩,
    (moralGraph_isAcyclic_iff_forall_inDegree_le_one W.is_acyclic).mp hacyc,
    hconn, htree, htree.isBipartite, hne_zero, W.isUnit_one_sub_adjMatrix⟩

end Witnesses
end WeightedDAG

end Papers.arxiv_2210_07962

end

end
