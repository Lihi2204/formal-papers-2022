module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01224.LeastEigenvalueBounds

/-!
# Tight Edge Clique Partitions, Induced Subgraph Upper Bounds, and Counterexample

This module formalizes tight edge clique partitions `IsTightECP` (ECPs attaining
`-(maxEcpCliqueDegree P : ℝ)` as an eigenvalue), the induced-subgraph spectral upper bound and
matching-degree equality criterion of Section 3, and the `6`-vertex
graph showing that equality in the ambient maximum clique degree is
sufficient but not necessary for equality `G.adjMinEigenvalue = -(maxEcpCliqueDegree P' : ℝ)`.

## Main declarations

* **Tight edge clique partitions**: `IsTightECP`, `isTightECP_def`, `isTightECP_iff`,
  `IsTightECP.of_cond`, `IsTightECP.isEdgeCliquePartition`, `IsTightECP.nonempty`,
  `IsTightECP.neg_maxEcpCliqueDegree_mem_spectrumMultiset`, `IsTightECP.adjMinEigenvalue_eq`.
* **Induced-subgraph upper bounds and equality criteria**:
  `embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree`,
  `embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_cond`,
  `embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree`,
  `embedding_isTightECP_of_maxEcpCliqueDegree_eq`,
  `adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_induce`,
  `adjMinEigenvalue_eq_neg_maxEcpCliqueDegree_of_induce`.
* **`6`-vertex non-necessity counterexample**: `fig2EdgeFinset`, `fig2EdgeFinset_def`,
  `fig2Graph`, `fig2Graph_def`, `fig2Graph_adj`, `instDecidableRelFig2GraphAdj`, `fig2Subverts`,
  `fig2Subverts_def`, `instDecidablePredMemFig2Subverts`, `instDecidableRelInduceFig2SubvertsAdj`,
  `fig2SubECP`, `fig2SubECP_def`, `maxEcpCliqueDegree_fig2SubECP`, `isTightECP_fig2SubECP`,
  `adjMinEigenvalue_fig2Graph`, `three_le_maxEcpCliqueDegree_fig2Graph`,
  `not_exists_ecp_maxEcpCliqueDegree_eq_two_fig2Graph`.

## Source correspondence

Corresponds to Section 3 (`main.tex:276-333`) of Domingos M. Cardoso, Inês Serôdio Costa, and
Rui Duarte, *Sharp bounds on the least eigenvalue of a graph determined from edge clique
partitions* (`arXiv:2201.01224`):
* , ,  (`main.tex:278-292`, `332-333`):
  `IsTightECP`, `IsTightECP.adjMinEigenvalue_eq`,
  `embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree`,
  `embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_cond`,
  `embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree`,
  `adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_induce`,
  `adjMinEigenvalue_eq_neg_maxEcpCliqueDegree_of_induce`.
* Unlabelled sufficiency-vs-necessity remark and  (`main.tex:293-329`):
  `fig2Graph`, `fig2Subverts`, `fig2SubECP`, `isTightECP_fig2SubECP`, `adjMinEigenvalue_fig2Graph`,
  `three_le_maxEcpCliqueDegree_fig2Graph`, `not_exists_ecp_maxEcpCliqueDegree_eq_two_fig2Graph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Tight Edge Clique Partitions and Induced Subgraph Upper Bounds -/

section TightECP

/-- An edge clique partition `P` of a finite simple graph `G` is *tight* (`IsTightECP G P`) if `G`
admits a nonzero real vector `X : V → ℝ` summing to `0` on `edgeEndVerts E'` for every `E' ∈ P` and
vanishing at every vertex `v` with `ecpCliqueDegree P v ≠ maxEcpCliqueDegree P` (equivalently,
`-(maxEcpCliqueDegree P : ℝ)` is an adjacency eigenvalue of `G`). -/
def IsTightECP {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset (Sym2 V))) : Prop :=
  IsEdgeCliquePartition G P ∧
    ∃ X : V → ℝ, X ≠ 0 ∧
      (∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) ∧
      (∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0)

/-- Definitional unfolding of `IsTightECP`. -/
theorem isTightECP_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} :
    IsTightECP G P ↔
      IsEdgeCliquePartition G P ∧
        ∃ X : V → ℝ, X ≠ 0 ∧
          (∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) ∧
          (∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) := by rfl

/-- An edge clique partition `P` of `G` is tight if and only if `P` is an edge clique partition of
`G` and `-(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset`. -/
@[simp, grind =]
theorem isTightECP_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} :
    IsTightECP G P ↔
      IsEdgeCliquePartition G P ∧ -(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset := by
  rw [isTightECP_def]
  exact and_congr_right fun hP ↦ hP.neg_maxEcpCliqueDegree_mem_spectrumMultiset_iff.symm

/-- Constructs `IsTightECP G P` from an edge clique partition `P` and an explicit witnessing
vector `X ≠ 0` satisfying the zero-clique-sum and maximum-clique-degree support conditions. -/
theorem IsTightECP.of_cond {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    {X : V → ℝ} (hX : X ≠ 0) (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) :
    IsTightECP G P :=
  isTightECP_def.mpr ⟨hP, X, hX, hsum, hsupp⟩

/-- Every tight edge clique partition is an edge clique partition. -/
theorem IsTightECP.isEdgeCliquePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP G P) : IsEdgeCliquePartition G P :=
  (isTightECP_def.mp hP).1

/-- Any graph admitting a tight edge clique partition has a nonempty vertex type. -/
theorem IsTightECP.nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP G P) : Nonempty V := by
  obtain ⟨_, X, hX, _, _⟩ := isTightECP_def.mp hP
  by_contra hEmpty
  have : IsEmpty V := not_nonempty_iff.mp hEmpty
  exact hX (Subsingleton.elim X 0)

/-- If `IsTightECP G P`, then `-(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset`. -/
theorem IsTightECP.neg_maxEcpCliqueDegree_mem_spectrumMultiset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP G P) :
    -(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset :=
  (isTightECP_iff.mp hP).2

/-- If `IsTightECP G P`, then `G.adjMinEigenvalue = -(maxEcpCliqueDegree P : ℝ)`. -/
theorem IsTightECP.adjMinEigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP G P) :
    G.adjMinEigenvalue = -(maxEcpCliqueDegree P : ℝ) :=
  hP.isEdgeCliquePartition.adjMinEigenvalue_eq_of_mem_spectrumMultiset
    hP.neg_maxEcpCliqueDegree_mem_spectrumMultiset

/-- **Sharp induced-subgraph upper bound on `adjMinEigenvalue`**: if `f : H ↪g G` embeds `H` as an
induced subgraph of `G` and `P'` is a tight edge clique partition of `H`, then
`G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P' : ℝ)`. -/
theorem embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) {P' : Finset (Finset (Sym2 W))} (hP' : IsTightECP H P') :
    G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P' : ℝ) := by
  have : Nonempty W := hP'.nonempty
  exact f.adjMinEigenvalue_le.trans hP'.adjMinEigenvalue_eq.le

/-- Explicit-vector induced-subgraph upper bound on `adjMinEigenvalue`: if `f : H ↪g G`, `P'` is an
edge clique partition of `H`, and `X : W → ℝ` is a nonzero vector with zero clique sums on `P'`
supported on vertices of maximum clique degree, then
`G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P' : ℝ)`. -/
theorem embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_cond
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) {P' : Finset (Finset (Sym2 W))} (hP' : IsEdgeCliquePartition H P')
    {X : W → ℝ} (hX : X ≠ 0)
    (hsum : ∀ E' ∈ P', ∑ j ∈ edgeEndVerts E', X j = 0)
    (hsupp : ∀ v : W, ecpCliqueDegree P' v ≠ maxEcpCliqueDegree P' → X v = 0) :
    G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P' : ℝ) :=
  embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree f (IsTightECP.of_cond hP' hX hsum hsupp)

/-- **Induced-subgraph matching-degree equality criterion**: if `f : H ↪g G` embeds `H` into `G`,
`P'` is a tight edge clique partition of `H`, and `G` admits an edge clique partition `P` with
`maxEcpCliqueDegree P = maxEcpCliqueDegree P'`, then
`G.adjMinEigenvalue = -(maxEcpCliqueDegree P' : ℝ)`. -/
theorem embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) {P' : Finset (Finset (Sym2 W))} (hP' : IsTightECP H P')
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    (hm : maxEcpCliqueDegree P = maxEcpCliqueDegree P') :
    G.adjMinEigenvalue = -(maxEcpCliqueDegree P' : ℝ) := by
  refine le_antisymm (embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree f hP') ?_
  simpa [hm] using hP.neg_maxEcpCliqueDegree_le_adjMinEigenvalue

/-- Under the hypotheses of `embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree`, the ambient
edge clique partition `P` of `G` is itself tight (`IsTightECP G P`). -/
theorem embedding_isTightECP_of_maxEcpCliqueDegree_eq
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) {P' : Finset (Finset (Sym2 W))} (hP' : IsTightECP H P')
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    (hm : maxEcpCliqueDegree P = maxEcpCliqueDegree P') :
    IsTightECP G P := by
  have : Nonempty V := hP'.nonempty.map f
  rw [isTightECP_iff]
  refine ⟨hP, ?_⟩
  have hEq := embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree f hP' hP hm
  rw [hm, ← hEq]
  exact G.adjMinEigenvalue_mem_spectrumMultiset

/-- Subset-induced subgraph upper bound on `G.adjMinEigenvalue`: if `P'` is a tight edge clique
partition of `G.induce s`, then `G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P' : ℝ)`. -/
theorem adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_induce
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableEq s] [DecidableRel (G.induce s).Adj]
    {P' : Finset (Finset (Sym2 s))} (hP' : IsTightECP (G.induce s) P') :
    G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P' : ℝ) :=
  embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree (Embedding.induce s) hP'

/-- Subset-induced subgraph matching-degree equality criterion: if `P'` is a tight edge clique
partition of `G.induce s` and `P` is an edge clique partition of `G` with
`maxEcpCliqueDegree P = maxEcpCliqueDegree P'`, then
`G.adjMinEigenvalue = -(maxEcpCliqueDegree P' : ℝ)`. -/
theorem adjMinEigenvalue_eq_neg_maxEcpCliqueDegree_of_induce
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableEq s] [DecidableRel (G.induce s).Adj]
    {P' : Finset (Finset (Sym2 s))} (hP' : IsTightECP (G.induce s) P')
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P)
    (hm : maxEcpCliqueDegree P = maxEcpCliqueDegree P') :
    G.adjMinEigenvalue = -(maxEcpCliqueDegree P' : ℝ) :=
  embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree (Embedding.induce s) hP' hP hm

end TightECP

/-! ### 2. Non-Necessity Counterexample on `6` Vertices -/

section Counterexample

/-- Edge set of the `6`-vertex counterexample graph `fig2Graph` (`Fin 6` 0-indexed for `{1..6}`):
the `4`-cycle `{0, 1, 2, 3}` together with vertices `4, 5` each adjacent to `2` and `3`. -/
@[expose] def fig2EdgeFinset : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)}

/-- Definitional expansion of `fig2EdgeFinset`. -/
theorem fig2EdgeFinset_def :
    fig2EdgeFinset =
      {s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)} := by rfl

/-- The `6`-vertex counterexample graph `fig2Graph` on `Fin 6` having edges
`01, 03, 12, 23, 24, 25, 34, 35`. -/
@[expose] def fig2Graph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ fig2EdgeFinset
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `fig2Graph`. -/
theorem fig2Graph_def : fig2Graph = {
    Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ fig2EdgeFinset
    symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem fig2Graph_adj {u v : Fin 6} :
    fig2Graph.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ fig2EdgeFinset := Iff.rfl

/-- Decidability of adjacency in `fig2Graph`. -/
instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ fig2EdgeFinset))

/-- The `4`-vertex subset `{0, 1, 2, 3} ⊆ Fin 6` inducing a `4`-cycle in `fig2Graph`. -/
@[expose] def fig2Subverts : Set (Fin 6) := {0, 1, 2, 3}

/-- Definitional expansion of `fig2Subverts`. -/
theorem fig2Subverts_def : fig2Subverts = ({0, 1, 2, 3} : Set (Fin 6)) := by rfl

/-- Decidable membership in `fig2Subverts`. -/
instance instDecidablePredMemFig2Subverts : DecidablePred (· ∈ fig2Subverts) :=
  fun v ↦ decidable_of_iff (v ∈ ({0, 1, 2, 3} : Finset (Fin 6))) (by simp [fig2Subverts])

/-- Decidability of adjacency in the induced `4`-cycle `fig2Graph.induce fig2Subverts`. -/
instance instDecidableRelInduceFig2SubvertsAdj :
    DecidableRel (fig2Graph.induce fig2Subverts).Adj :=
  fun u w ↦ inferInstanceAs (Decidable (fig2Graph.Adj u.1 w.1))

/-- The singleton-edge ECP of the induced `4`-cycle `fig2Graph.induce fig2Subverts`. -/
@[expose] def fig2SubECP : Finset (Finset (Sym2 fig2Subverts)) :=
  singleEdgeECP (fig2Graph.induce fig2Subverts)

/-- Definitional expansion of `fig2SubECP`. -/
theorem fig2SubECP_def : fig2SubECP = singleEdgeECP (fig2Graph.induce fig2Subverts) := by rfl

/-- The singleton-edge ECP `fig2SubECP` on the induced `4`-cycle `{0, 1, 2, 3}` has maximum clique
degree `2`. -/
theorem maxEcpCliqueDegree_fig2SubECP : maxEcpCliqueDegree fig2SubECP = 2 := by decide

/-- `fig2SubECP` is a tight edge clique partition of `fig2Graph.induce fig2Subverts`, witnessed by
the alternating vector `[1, -1, 1, -1]` on `{0, 1, 2, 3}`. -/
theorem isTightECP_fig2SubECP : IsTightECP (fig2Graph.induce fig2Subverts) fig2SubECP := by
  let X : fig2Subverts → ℝ := fun v ↦ if v.1 = 0 ∨ v.1 = 2 then 1 else -1
  refine IsTightECP.of_cond (isEdgeCliquePartition_singleEdgeECP _) (X := X) ?_ ?_ ?_
  · intro hX
    have h0 : X ⟨0, by simp [fig2Subverts]⟩ = 0 := congrFun hX _
    norm_num [X] at h0
  · intro E' hE'
    rw [fig2SubECP_def, mem_singleEdgeECP] at hE'
    obtain ⟨e, he, rfl⟩ := hE'
    induction e using Sym2.ind with | _ u w =>
    have hadj : (fig2Graph.induce fig2Subverts).Adj u w := mem_edgeFinset.mp he
    have hne : u ≠ w := hadj.ne
    rw [edgeEndVerts_singleton_mk, Finset.sum_pair hne]
    rcases u with ⟨i, hi⟩
    rcases w with ⟨j, hj⟩
    have hij : fig2Graph.Adj i j := hadj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hi (by decide)
      | exact absurd hj (by decide)
      | exact absurd hij (by decide)
      | norm_num [X]
  · have hall : ∀ w : fig2Subverts,
        ecpCliqueDegree fig2SubECP w = maxEcpCliqueDegree fig2SubECP := by decide
    intro v hv
    exact absurd (hall v) hv

private lemma dotProduct_fig2Graph_adjMatrix_add_two (X : Fin 6 → ℝ) :
    X ⬝ᵥ (fig2Graph.adjMatrix ℝ *ᵥ X) + 2 * (X ⬝ᵥ X) =
      (X 0 + X 1) ^ 2 + (X 0 + X 3) ^ 2 + (X 1 + X 2) ^ 2 +
        (X 2 + X 3 + X 4 + X 5) ^ 2 + (X 4 - X 5) ^ 2 := by
  have hval (i j : Fin 6) :
      fig2Graph.adjMatrix ℝ i j = if i ≠ j ∧ s(i, j) ∈ fig2EdgeFinset then 1 else 0 := by
    rw [adjMatrix_apply]
    by_cases hij : i ≠ j ∧ s(i, j) ∈ fig2EdgeFinset
    · simp [hij]
    · simp [hij]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, hval]
  simp only [fig2EdgeFinset_def, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  norm_num
  ring

/-- The `6`-vertex graph `fig2Graph` has adjacency least eigenvalue `-2` (matching
`-(maxEcpCliqueDegree fig2SubECP : ℝ)` on its induced `4`-cycle). -/
theorem adjMinEigenvalue_fig2Graph : fig2Graph.adjMinEigenvalue = -2 := by
  refine le_antisymm ?_ ?_
  · have hle := adjMinEigenvalue_le_neg_maxEcpCliqueDegree_of_induce fig2Subverts
      isTightECP_fig2SubECP
    rw [maxEcpCliqueDegree_fig2SubECP] at hle
    norm_num at hle ⊢
    exact hle
  · refine fig2Graph.le_adjMinEigenvalue_of_forall_dotProduct_le fun X ↦ ?_
    have hid := dotProduct_fig2Graph_adjMatrix_add_two X
    nlinarith [sq_nonneg (X 0 + X 1), sq_nonneg (X 0 + X 3), sq_nonneg (X 1 + X 2),
      sq_nonneg (X 2 + X 3 + X 4 + X 5), sq_nonneg (X 4 - X 5)]

/-- Every edge clique partition `P` of `fig2Graph` has `3 ≤ maxEcpCliqueDegree P`, because at
vertex `2` the three incident edges `{1, 2}`, `{2, 4}`, `{2, 5}` have pairwise non-adjacent other
endpoints `1, 4, 5` and therefore belong to three distinct parts of `P`. -/
theorem three_le_maxEcpCliqueDegree_fig2Graph :
    ∀ P, IsEdgeCliquePartition fig2Graph P → 3 ≤ maxEcpCliqueDegree P := by
  intro P hP
  obtain ⟨E₁, ⟨hE₁P, he₁⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(1, 2) (by decide)
  obtain ⟨E₂, ⟨hE₂P, he₂⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(2, 4) (by decide)
  obtain ⟨E₃, ⟨hE₃P, he₃⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(2, 5) (by decide)
  have hv₁ : (2 : Fin 6) ∈ edgeEndVerts E₁ :=
    mem_edgeEndVerts.mpr ⟨s(1, 2), he₁, Sym2.mem_mk_right 1 2⟩
  have hv₂ : (2 : Fin 6) ∈ edgeEndVerts E₂ :=
    mem_edgeEndVerts.mpr ⟨s(2, 4), he₂, Sym2.mem_mk_left 2 4⟩
  have hv₃ : (2 : Fin 6) ∈ edgeEndVerts E₃ :=
    mem_edgeEndVerts.mpr ⟨s(2, 5), he₃, Sym2.mem_mk_left 2 5⟩
  have h12 : E₁ ≠ E₂ := fun hEq ↦ by
    subst hEq
    have h1 : (1 : Fin 6) ∈ edgeEndVerts E₁ :=
      mem_edgeEndVerts.mpr ⟨s(1, 2), he₁, Sym2.mem_mk_left 1 2⟩
    have h4 : (4 : Fin 6) ∈ edgeEndVerts E₁ :=
      mem_edgeEndVerts.mpr ⟨s(2, 4), he₂, Sym2.mem_mk_right 2 4⟩
    exact (by decide : ¬ fig2Graph.Adj 1 4)
      (hP.isClique_edgeEndVerts E₁ hE₁P h1 h4 (by decide))
  have h13 : E₁ ≠ E₃ := fun hEq ↦ by
    subst hEq
    have h1 : (1 : Fin 6) ∈ edgeEndVerts E₁ :=
      mem_edgeEndVerts.mpr ⟨s(1, 2), he₁, Sym2.mem_mk_left 1 2⟩
    have h5 : (5 : Fin 6) ∈ edgeEndVerts E₁ :=
      mem_edgeEndVerts.mpr ⟨s(2, 5), he₃, Sym2.mem_mk_right 2 5⟩
    exact (by decide : ¬ fig2Graph.Adj 1 5)
      (hP.isClique_edgeEndVerts E₁ hE₁P h1 h5 (by decide))
  have h23 : E₂ ≠ E₃ := fun hEq ↦ by
    subst hEq
    have h4 : (4 : Fin 6) ∈ edgeEndVerts E₂ :=
      mem_edgeEndVerts.mpr ⟨s(2, 4), he₂, Sym2.mem_mk_right 2 4⟩
    have h5 : (5 : Fin 6) ∈ edgeEndVerts E₂ :=
      mem_edgeEndVerts.mpr ⟨s(2, 5), he₃, Sym2.mem_mk_right 2 5⟩
    exact (by decide : ¬ fig2Graph.Adj 4 5)
      (hP.isClique_edgeEndVerts E₂ hE₂P h4 h5 (by decide))
  have hsub : ({E₁, E₂, E₃} : Finset (Finset (Sym2 (Fin 6)))) ⊆
      P.filter (fun E' ↦ (2 : Fin 6) ∈ edgeEndVerts E') := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hE₁P, hv₁⟩, ?_⟩
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hE₂P, hv₂⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hE₃P, hv₃⟩)
  have hcard3 : ({E₁, E₂, E₃} : Finset (Finset (Sym2 (Fin 6)))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hdeg3 : 3 ≤ ecpCliqueDegree P 2 := by
    rw [ecpCliqueDegree_def, ← hcard3]
    exact Finset.card_le_card hsub
  exact hdeg3.trans (ecpCliqueDegree_le_maxEcpCliqueDegree P 2)

/-- Although `fig2Graph.adjMinEigenvalue = -2 = -(maxEcpCliqueDegree fig2SubECP : ℝ)`,
`fig2Graph` admits no edge clique partition `P` with `maxEcpCliqueDegree P = 2` (showing that the
matching maximum-clique-degree condition in `embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree`
is sufficient but not necessary). -/
theorem not_exists_ecp_maxEcpCliqueDegree_eq_two_fig2Graph :
    ¬ ∃ P, IsEdgeCliquePartition fig2Graph P ∧ maxEcpCliqueDegree P = 2 := by
  rintro ⟨P, hP, hm⟩
  have h3 := three_le_maxEcpCliqueDegree_fig2Graph P hP
  omega

end Counterexample

end Papers.arxiv_2201_01224
