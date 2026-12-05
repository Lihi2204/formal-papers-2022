module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15339.PendantDeletion

/-!
# Pendant-Edge Deletion Sequences, Vertex-Weight Eigenvalues, and Subtree Reduction

Iterative pendant-edge deletion sequences (`H_0 = H`, `H_i = H_{i-1} \ e_i`), the sharp
characterization of subhypertrees reachable by pendant-edge deletions (together with the
`3`-uniform `Fin 3` counterexample for edgeless `1`-vertex subtrees), vertex-weight eigenvalues
for `3 ≤ k`, and the full subtree support reduction for eigenvalues of weighted uniform hypertrees
(`arXiv:2203.15339`, Sections 1, 2.3, and 4, proved under standard Lean axioms).

## Main declarations
- **Pendant-edge deletion sequences**: `IsPendantDeletionSeq`, `isPendantDeletionSeq_nil_iff`,
  `isPendantDeletionSeq_cons_iff`, `IsPendantDeletionSeq.append`, `isPendantDeletionSeq_append_iff`,
  `IsPendantDeletionSeq.edgeSet_nonempty_or_eq`,
  `IsPendantDeletionSeq.isEigenvalue_weightedAdjTensor`.
- **Sharp deletion characterization and counterexample**: `singleEdgeThreeFinThree`,
  `not_lemma_2_3_edgeless_subhypertree_fin_three`, `exists_isPendantDeletionSeq_iff`,
  `IsSubhypertree.exists_isPendantDeletionSeq`.
- **Vertex-weight eigenvalues and subtree reduction**: `isEigenvalue_weightedAdjTensor_vertex`,
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree`.

## Source correspondence
- `main.tex`,  (lines 406–410):
  `IsPendantDeletionSeq`, `not_lemma_2_3_edgeless_subhypertree_fin_three`,
  `exists_isPendantDeletionSeq_iff`, `IsSubhypertree.exists_isPendantDeletionSeq`.
-  first assertion (lines 222–224, 653–662):
  `isEigenvalue_weightedAdjTensor_vertex`.
-  (lines 416–433):
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree`.

## Formalization Notes
- **Statement discrepancy in  (lines 406–410)**: The compiled statement
  asserts that for every `k`-tree `T` and every subtree `T'` of `T`, `T'` can be obtained from `T`
  by iteratively deleting pendant edges along with resultant isolated vertices. When `T` has at
  least one hyperedge (such as `singleEdgeThreeFinThree` on `Fin 3`) and `T'` is an edgeless
  `1`-vertex subtree `trivialOn {0}`, deleting a pendant edge from any `k`-uniform hypergraph
  (`1 ≤ k`) always leaves at least one hyperedge incident to the attachment vertex, so no
  pendant-edge deletion sequence reaches `T'`. Certified by
  `not_lemma_2_3_edgeless_subhypertree_fin_three` and repaired sharply by
  `exists_isPendantDeletionSeq_iff` (`E(T').Nonempty ∨ T' = T`). Note that
  holds unconditionally because for an edgeless `1`-vertex subtree `T' = trivialOn {v}`, any
  eigenvalue equals `w.vertex v`, which is directly an eigenvalue of `T` for `3 ≤ k` by
  `isEigenvalue_weightedAdjTensor_vertex`.
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section PendantDeletionSequences
variable {V : Type*}

/-- Iterative sequence of pendant-edge deletions (`H_0 = H`, `H_i = H_{i-1} \ e_i`, `H_s = H'`). -/
inductive IsPendantDeletionSeq (k : ℕ) : Hypergraph V → List (Set V) → Hypergraph V → Prop
  /-- Zero deletions leave `H` unchanged. -/
  | nil {H : Hypergraph V} : IsPendantDeletionSeq k H [] H
  /-- Delete a pendant edge `e` of `H` along with resultant isolated vertices and continue. -/
  | cons {H H' : Hypergraph V} {e : Set V} {es : List (Set V)} :
      IsPendantEdge H k e → IsPendantDeletionSeq k (deleteEdgeIsolated H e) es H' →
        IsPendantDeletionSeq k H (e :: es) H'

@[simp, grind =] theorem isPendantDeletionSeq_nil_iff {k : ℕ} {H H' : Hypergraph V} :
    IsPendantDeletionSeq k H [] H' ↔ H' = H :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩

@[simp, grind =] theorem isPendantDeletionSeq_cons_iff {k : ℕ} {H H' : Hypergraph V} {e : Set V}
    {es : List (Set V)} :
    IsPendantDeletionSeq k H (e :: es) H' ↔
      IsPendantEdge H k e ∧ IsPendantDeletionSeq k (deleteEdgeIsolated H e) es H' :=
  ⟨fun h ↦ by cases h with | cons hp hs => exact ⟨hp, hs⟩, fun ⟨hp, hs⟩ ↦ .cons hp hs⟩

/-- Concatenation of pendant-edge deletion sequences. -/
theorem IsPendantDeletionSeq.append {k : ℕ} {H₁ H₂ H₃ : Hypergraph V} {es₁ es₂ : List (Set V)}
    (h₁ : IsPendantDeletionSeq k H₁ es₁ H₂) (h₂ : IsPendantDeletionSeq k H₂ es₂ H₃) :
    IsPendantDeletionSeq k H₁ (es₁ ++ es₂) H₃ := by
  induction h₁ with | nil => exact h₂ | cons hp _ ih => exact .cons hp (ih h₂)

/-- Characterization of `IsPendantDeletionSeq` on a concatenated hyperedge list `es₁ ++ es₂`. -/
theorem isPendantDeletionSeq_append_iff {k : ℕ} {H₁ H₃ : Hypergraph V} {es₁ es₂ : List (Set V)} :
    IsPendantDeletionSeq k H₁ (es₁ ++ es₂) H₃ ↔
      ∃ H₂ : Hypergraph V,
        IsPendantDeletionSeq k H₁ es₁ H₂ ∧ IsPendantDeletionSeq k H₂ es₂ H₃ := by
  induction es₁ generalizing H₁ with
  | nil => simp
  | cons e es ih =>
    simp only [List.cons_append, isPendantDeletionSeq_cons_iff, ih]
    exact ⟨fun ⟨hp, H₂, h₁, h₂⟩ ↦ ⟨H₂, ⟨hp, h₁⟩, h₂⟩, fun ⟨H₂, ⟨hp, h₁⟩, h₂⟩ ↦ ⟨hp, H₂, h₁, h₂⟩⟩

/-- If `H'` is obtained from a `k`-uniform hypergraph `H` (`1 ≤ k`) by a pendant-edge deletion
sequence, then either `E(H')` is nonempty or `H' = H`. -/
theorem IsPendantDeletionSeq.edgeSet_nonempty_or_eq {H H' : Hypergraph V} {k : ℕ}
    {es : List (Set V)} (hseq : IsPendantDeletionSeq k H es H') (hk : 1 ≤ k)
    (hu : H.IsUniform k) : E(H').Nonempty ∨ H' = H := by
  induction hseq with
  | nil => exact Or.inr rfl
  | @cons G G' e rest hp _ ih =>
    exact (ih (isUniform_deleteEdgeIsolated hu e)).elim Or.inl fun h ↦
      Or.inl (h ▸ hp.edgeSet_deleteEdgeIsolated_nonempty hk hu)

/-- Eigenvalues of `weightedAdjTensor` lift along any pendant-edge deletion sequence (`3 ≤ k`). -/
theorem IsPendantDeletionSeq.isEigenvalue_weightedAdjTensor {R : Type*} [Field R] [CharZero R]
    {H H' : Hypergraph V} {k : ℕ} {es : List (Set V)} (hseq : IsPendantDeletionSeq k H es H')
    [instH : Fintype V(H)] [instH' : Fintype V(H')] (hk : 3 ≤ k) (hu : H.IsUniform k)
    (w : Weighting V R) {lam : R} :
    (weightedAdjTensor H' k w).IsEigenvalue lam →
      (weightedAdjTensor H k w).IsEigenvalue lam := by
  classical
  induction es generalizing H with
  | nil =>
    have heq : H' = H := isPendantDeletionSeq_nil_iff.mp hseq; subst heq
    obtain rfl : instH = instH' := Subsingleton.elim _ _; exact id
  | cons e rest ih =>
    rcases isPendantDeletionSeq_cons_iff.mp hseq with ⟨hp, hrest⟩
    let instMid : Fintype V(deleteEdgeIsolated H e) :=
      ((Set.toFinite V(H)).subset
        (isSubhypergraph_iff.mp (isSubhypergraph_deleteEdgeIsolated H e)).1).fintype
    exact fun hlam ↦ @IsPendantEdge.isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated V R _ _ H
      e k hp instH instMid hk hu w lam
      (@ih (deleteEdgeIsolated H e) hrest instMid (isUniform_deleteEdgeIsolated hu e) hlam)

/-- The single-edge `3`-uniform hypertree on `Fin 3` (`V = Set.univ`, `E = {Set.univ}`). -/
def singleEdgeThreeFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma singleEdgeThreeFinThree_def :
    singleEdgeThreeFinThree =
      { vertexSet := Set.univ
        edgeSet := {Set.univ}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp, grind =] theorem singleEdgeThreeFinThree_vertexSet :
    V(singleEdgeThreeFinThree) = Set.univ := by rfl

@[simp, grind =] theorem singleEdgeThreeFinThree_edgeSet :
    E(singleEdgeThreeFinThree) = {Set.univ} := by rfl

/-- `singleEdgeThreeFinThree` is a `3`-uniform hypertree on `Fin 3` and `trivialOn {0}` is an
edgeless subhypertree of `singleEdgeThreeFinThree`, yet no pendant-edge deletion sequence
transforms `singleEdgeThreeFinThree` into `trivialOn {0}`. -/
theorem not_lemma_2_3_edgeless_subhypertree_fin_three :
    singleEdgeThreeFinThree.IsUniform 3 ∧
      singleEdgeThreeFinThree.IsHypertree ∧
      IsSubhypertree (trivialOn ({(0 : Fin 3)} : Set (Fin 3))) singleEdgeThreeFinThree ∧
      ¬ ∃ es : List (Set (Fin 3)),
        IsPendantDeletionSeq 3 singleEdgeThreeFinThree es
          (trivialOn ({(0 : Fin 3)} : Set (Fin 3))) := by
  have hu : singleEdgeThreeFinThree.IsUniform 3 := by
    rw [isUniform_def]; intro e he
    simp only [singleEdgeThreeFinThree_edgeSet, Set.mem_singleton_iff] at he; subst he
    exact ⟨Set.toFinite _, by rw [Set.ncard_univ, Nat.card_fin]⟩
  have hT : singleEdgeThreeFinThree.IsHypertree := by
    rw [isHypertree_def]; refine ⟨?_, hu.hasNonemptyEdges (by omega), ?_⟩
    · rw [isConnected_def]
      exact ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦
        VertReachable.of_mem_edgeSet (by simp) (Set.mem_univ u) (Set.mem_univ v)⟩
    · rw [isAcyclic_def]; intro u w hw
      rcases Walk.isCycle_iff.mp hw with ⟨hlen, -, hnd⟩
      rw [← w.length_edges] at hlen
      rcases heq : w.edges with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
      · simp [heq] at hlen
      · simp [heq] at hlen
      · have he₁ : e₁ = Set.univ :=
          Set.mem_singleton_iff.mp (w.mem_edgeSet_of_mem_edges (heq ▸ List.mem_cons_self))
        have he₂ : e₂ = Set.univ := Set.mem_singleton_iff.mp
          (w.mem_edgeSet_of_mem_edges (heq ▸ List.mem_cons_of_mem e₁ List.mem_cons_self))
        rw [heq, he₁, he₂] at hnd; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
  have hsub : IsSubhypertree (trivialOn ({(0 : Fin 3)} : Set (Fin 3))) singleEdgeThreeFinThree :=
    isSubhypertree_iff.mpr ⟨isSubhypergraph_iff.mpr ⟨Set.subset_univ _, Set.empty_subset _⟩,
      isHypertree_trivialOn_singleton 0⟩
  refine ⟨hu, hT, hsub, fun ⟨es, hseq⟩ ↦ ?_⟩
  rcases hseq.edgeSet_nonempty_or_eq (by omega) hu with ⟨e, he⟩ | heq
  · simp at he
  · have hE := congrArg Hypergraph.edgeSet heq; simp at hE

private lemma eq_of_isSubhypertree_of_edgeSet_eq {T T' : Hypergraph V} (hc : T.IsConnected)
    (hsub : IsSubhypertree T' T) (hE : E(T') = E(T)) : T' = T := by
  refine Hypergraph.ext
    (Set.Subset.antisymm (isSubhypergraph_iff.mp hsub.isSubhypergraph).1 fun x hx ↦ ?_) hE
  obtain ⟨u₀, hu₀'⟩ := (isConnected_def T' |>.mp hsub.isHypertree.isConnected).1
  by_cases hxu : x = u₀
  · exact hxu ▸ hu₀'
  · have hu₀T : u₀ ∈ V(T) := (isSubhypergraph_iff.mp hsub.isSubhypergraph).1 hu₀'
    obtain ⟨w⟩ := (T.isConnected_iff_exists_walk.mp hc).2 hx hu₀T
    cases w with
    | nil _ => exact (hxu rfl).elim
    | cons f hf hxf _ _ _ => exact T'.mem_vertexSet_of_mem_edgeSet (hE ▸ hf) hxf

private lemma vertReachable_of_mem_vertices {G : Hypergraph V} {u v w : V} (p : G.Walk u v)
    (hw : w ∈ p.vertices) : G.VertReachable u w := by
  induction p with
  | nil hu =>
    simp only [Walk.vertices_nil, List.mem_singleton] at hw; subst hw; exact VertReachable.refl hu
  | cons f hf hu hv _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hwr
    · exact VertReachable.refl (G.mem_vertexSet_of_mem_edgeSet hf hu)
    · exact (VertReachable.of_mem_edgeSet hf hu hv).trans (ih hwr)

private lemma vertReachable_deleteEdge_of_notMem_edges {G : Hypergraph V} {f : Set V} {u v : V}
    (p : G.Walk u v) (hf : f ∉ p.edges) : (G.deleteEdge f).VertReachable u v := by
  induction p with
  | nil hu => exact VertReachable.refl hu
  | cons g hg hu hv _ _ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hf
    have hgf : g ∈ E(G.deleteEdge f) := mem_deleteEdge_edgeSet_iff.mpr ⟨hg, fun h ↦ hf.1 h.symm⟩
    exact (VertReachable.of_mem_edgeSet hgf hu hv).trans (ih hf.2)

private lemma exists_unique_parent_deleteEdge {T : Hypergraph V} (hT : T.IsHypertree) {u₀ : V}
    (hu₀ : u₀ ∈ V(T)) {e : Set V} (he : e ∈ E(T)) :
    ∃! a : V, a ∈ e ∧ (T.deleteEdge e).VertReachable u₀ a := by
  obtain ⟨himg, hinj⟩ := hT.deleteEdge_components_eq_image he
  obtain ⟨a, hae, ha_eq⟩ : (T.deleteEdge e).componentOf u₀ ∈ (T.deleteEdge e).componentOf '' e :=
    himg ▸ (T.deleteEdge e).componentOf_mem_components (by simpa using hu₀)
  have hua : (T.deleteEdge e).VertReachable u₀ a :=
    ((T.deleteEdge e).componentOf_eq_componentOf_iff (by simpa using hu₀)).mp ha_eq.symm
  refine ⟨a, ⟨hae, hua⟩, fun b ⟨hbe, hub⟩ ↦ hinj hbe hae ?_⟩
  exact (((T.deleteEdge e).componentOf_eq_componentOf_iff (by simpa using hu₀)).mpr hub).symm.trans
    ha_eq.symm

private lemma parent_path_and_dist_step {T : Hypergraph V} (hT : T.IsHypertree) {u₀ a v : V}
    {e : Set V} (he : e ∈ E(T)) (hae : a ∈ e) (hua : (T.deleteEdge e).VertReachable u₀ a)
    (hve : v ∈ e) (hva : v ≠ a) :
    ∃ r : T.Walk u₀ v, r.IsPath ∧ e ∈ r.edges ∧
      (∀ f ∈ r.edges, f ≠ e → ∃ w ∈ f, (T.deleteEdge e).VertReachable u₀ w) ∧
      T.dist u₀ v = T.dist u₀ a + 1 := by
  obtain ⟨q, hq⟩ := vertReachable_iff_exists_isPath.mp hua
  let q₀ : T.Walk u₀ a := q.ofSubhypergraph (T.isSubhypergraph_deleteEdge e)
  have hq₀ : q₀.IsPath := hq.ofSubhypergraph (T.isSubhypergraph_deleteEdge e)
  have he_not_q₀ : e ∉ q₀.edges := fun hm ↦ by
    rw [q.edges_ofSubhypergraph] at hm
    exact (mem_deleteEdge_edgeSet_iff.mp (q.mem_edgeSet_of_mem_edges hm)).2 rfl
  have hv_not_q₀ : v ∉ q₀.vertices := fun hvm ↦ by
    rw [q.vertices_ofSubhypergraph] at hvm
    have huv : (T.deleteEdge e).VertReachable u₀ v := vertReachable_of_mem_vertices q hvm
    exact hva ((exists_unique_parent_deleteEdge hT hua.mem_left he).unique ⟨hve, huv⟩ ⟨hae, hua⟩)
  let s : T.Walk a v := Walk.single e he hae hve hva.symm
  let r : T.Walk u₀ v := q₀.append s
  have hr_path : r.IsPath := by
    refine hq₀.append (Walk.isPath_single e he hae hve hva.symm) ?_ ?_
    · intro x hx₁ hx₂
      simp only [s, Walk.vertices_single, List.tail_cons, List.mem_singleton] at hx₂
      exact hv_not_q₀ (hx₂ ▸ hx₁)
    · intro f hf₁ hf₂
      simp only [s, Walk.edges_single, List.mem_singleton] at hf₂
      exact he_not_q₀ (hf₂ ▸ hf₁)
  refine ⟨r, hr_path, by simp [r, s], ?_, ?_⟩
  · intro f hfr hfe
    simp only [r, Walk.edges_append, s, Walk.edges_single, List.mem_append,
      List.mem_singleton] at hfr
    have hfq : f ∈ q.edges := by
      have hfq₀ := hfr.resolve_right hfe; rwa [q.edges_ofSubhypergraph] at hfq₀
    obtain ⟨w, hw_vert, _, _, -, hwf, -⟩ := q.exists_mem_vertices_of_mem_edges hfq
    exact ⟨w, hwf, vertReachable_of_mem_vertices q hw_vert⟩
  · rw [← hT.isPath_eq_dist hr_path, ← hT.isPath_eq_dist hq₀]; simp [r, s]

/-- Sharp characterization of pendant-edge deletion sequences: for a finite `k`-uniform hypertree
`T` (`2 ≤ k`) and a subhypertree `T'` of `T`, `T'` can be obtained from `T` by a sequence of
pendant-edge deletions (`H \ e`) if and only if `E(T')` is nonempty or `T' = T`. -/
theorem exists_isPendantDeletionSeq_iff {T T' : Hypergraph V} {k : ℕ} (hV : V(T).Finite)
    (hk : 2 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) (hsub : IsSubhypertree T' T) :
    (∃ es : List (Set V), IsPendantDeletionSeq k T es T') ↔ (E(T').Nonempty ∨ T' = T) := by
  refine ⟨fun ⟨es, hseq⟩ ↦ hseq.edgeSet_nonempty_or_eq (by omega) hu, ?_⟩
  rintro (hE' | rfl)
  · classical
    suffices hmain : ∀ (n : ℕ) (G : Hypergraph V), V(G).Finite → G.IsUniform k → G.IsHypertree →
        IsSubhypertree T' G → G.size = n → ∃ es : List (Set V), IsPendantDeletionSeq k G es T' from
      hmain T.size T hV hu hT hsub rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hVG huG hTG hsubG hsize
      by_cases heq : T' = G
      · exact ⟨[], heq ▸ .nil⟩
      · have hE_ne : E(T') ≠ E(G) := fun hEeq ↦
          heq (eq_of_isSubhypertree_of_edgeSet_eq hTG.isConnected hsubG hEeq)
        have hdiff_ne : (E(G) \ E(T')).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
          hE_ne (Set.Subset.antisymm (isSubhypergraph_iff.mp hsubG.isSubhypergraph).2
            (Set.sdiff_eq_empty.mp hemp))
        obtain ⟨e₀, he₀'⟩ := hE'
        obtain ⟨u₀, hu₀e₀⟩ := hsubG.isHypertree.hasNonemptyEdges e₀ he₀'
        have hu₀T' : u₀ ∈ V(T') := T'.mem_vertexSet_of_mem_edgeSet he₀' hu₀e₀
        have hu₀G : u₀ ∈ V(G) := (isSubhypergraph_iff.mp hsubG.isSubhypergraph).1 hu₀T'
        let par : ∀ f : Set V, f ∈ E(G) → V := fun f hf ↦
          (exists_unique_parent_deleteEdge hTG hu₀G hf).choose
        have par_spec : ∀ {f : Set V} (hf : f ∈ E(G)),
            par f hf ∈ f ∧ (G.deleteEdge f).VertReachable u₀ (par f hf) := fun hf ↦
          (exists_unique_parent_deleteEdge hTG hu₀G hf).choose_spec.1
        have par_uniq : ∀ {f : Set V} (hf : f ∈ E(G)) {b : V},
            b ∈ f → (G.deleteEdge f).VertReachable u₀ b → b = par f hf :=
          fun {f} hf {b} hb hub ↦
            (exists_unique_parent_deleteEdge hTG hu₀G hf).choose_spec.2 b ⟨hb, hub⟩
        have hDf : (E(G) \ E(T')).Finite :=
          (G.finite_edgeSet_of_finite_vertexSet hVG).subset Set.sdiff_subset
        let score : Set V → ℕ := fun f ↦ if hf : f ∈ E(G) then G.dist u₀ (par f hf) else 0
        obtain ⟨e, he_fin, hmax⟩ := Finset.exists_max_image hDf.toFinset score
          (by obtain ⟨f₀, hf₀⟩ := hdiff_ne; exact ⟨f₀, hDf.mem_toFinset.mpr hf₀⟩)
        rcases hDf.mem_toFinset.mp he_fin with ⟨heG, he_not_T'⟩
        let a : V := par e heG
        obtain ⟨hae, hua⟩ := par_spec heG
        have hscore_e : score e = G.dist u₀ a := by simp [score, a, heG]
        have hv_props : ∀ v ∈ e, v ≠ a → v ∉ V(T') ∧ G.degree v = 1 := by
          intro v hve hva
          obtain ⟨r, hr_path, he_in_r, hr_other, hr_dist⟩ :=
            parent_path_and_dist_step hTG heG hae hua hve hva
          have hv_not_T' : v ∉ V(T') := fun hvT' ↦ by
            obtain ⟨p', hp'⟩ :=
              (T'.isConnected_iff_exists_isPath.mp hsubG.isHypertree.isConnected).2 hu₀T' hvT'
            let p₀ : G.Walk u₀ v := p'.ofSubhypergraph hsubG.isSubhypergraph
            have hp₀ : p₀.IsPath := hp'.ofSubhypergraph hsubG.isSubhypergraph
            have hp₀_eq : p₀ = r := hTG.unique_isPath hp₀ hr_path
            have he_p' : e ∈ p'.edges := by
              rw [← p'.edges_ofSubhypergraph hsubG.isSubhypergraph]
              change e ∈ p₀.edges; rw [hp₀_eq]; exact he_in_r
            exact he_not_T' (p'.mem_edgeSet_of_mem_edges he_p')
          refine ⟨hv_not_T', ?_⟩
          have hinc_v : G.incEdges v = {e} := by
            ext f; simp only [mem_incEdges_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨hfG, hvf⟩ ↦ by_contra fun hfe ↦ ?_, fun hfe ↦ hfe ▸ ⟨heG, hve⟩⟩
            have hf_not_r : f ∉ r.edges := fun hfr ↦ by
              obtain ⟨w, hwf, huw⟩ := hr_other f hfr hfe
              have huv : (G.deleteEdge e).VertReachable u₀ v :=
                huw.trans (VertReachable.of_mem_edgeSet
                  (mem_deleteEdge_edgeSet_iff.mpr ⟨hfG, hfe⟩) hwf hvf)
              exact hva (par_uniq heG hve huv)
            have huv_f : (G.deleteEdge f).VertReachable u₀ v :=
              vertReachable_deleteEdge_of_notMem_edges r hf_not_r
            have hpar_f : par f hfG = v := (par_uniq hfG hvf huv_f).symm
            have hf_not_T' : f ∉ E(T') := fun hfT' ↦
              hv_not_T' (T'.mem_vertexSet_of_mem_edgeSet hfT' hvf)
            have hscore_f : score f = G.dist u₀ v := by simp [score, hfG, hpar_f]
            have hcontr : G.dist u₀ a + 1 ≤ G.dist u₀ a := by
              calc G.dist u₀ a + 1 = G.dist u₀ v := hr_dist.symm
                _ = score f := hscore_f.symm
                _ ≤ score e := hmax f (hDf.mem_toFinset.mpr ⟨hfG, hf_not_T'⟩)
                _ = G.dist u₀ a := hscore_e
            omega
          rw [degree_def, hinc_v, Set.ncard_singleton]
        have ha_deg : G.degree a ≠ 1 := by
          intro hdeg1
          obtain ⟨f, hf_inc⟩ := Set.ncard_eq_one.mp (degree_def G a ▸ hdeg1)
          have hef : e = f :=
            Set.mem_singleton_iff.mp (hf_inc ▸ mem_incEdges_iff.mpr ⟨heG, hae⟩)
          have hinc_a : G.incEdges a = {e} := hef ▸ hf_inc
          by_cases hau : a = u₀
          · have he₀G : e₀ ∈ E(G) := (isSubhypergraph_iff.mp hsubG.isSubhypergraph).2 he₀'
            have ha_e₀ : a ∈ e₀ := hau ▸ hu₀e₀
            have he₀_eq : e₀ = e :=
              Set.mem_singleton_iff.mp (hinc_a ▸ mem_incEdges_iff.mpr ⟨he₀G, ha_e₀⟩)
            exact he_not_T' (he₀_eq ▸ he₀')
          · have hex_edge : ∀ {x y : V} (q : (G.deleteEdge e).Walk x y),
                x ≠ y → ∃ g ∈ E(G.deleteEdge e), x ∈ g := fun q hne ↦ by
              cases q with
              | nil _ => exact (hne rfl).elim
              | cons g hg hxg _ _ _ => exact ⟨g, hg, hxg⟩
            obtain ⟨q⟩ := vertReachable_iff_exists_walk.mp hua.symm
            obtain ⟨g, hg, hag⟩ := hex_edge q hau
            rcases mem_deleteEdge_edgeSet_iff.mp hg with ⟨hgG, hge⟩
            exact hge (Set.mem_singleton_iff.mp (hinc_a ▸ mem_incEdges_iff.mpr ⟨hgG, hag⟩))
        have hdeg_set : {v ∈ e | G.degree v = 1} = e \ {a} := by
          ext v; simp only [Set.mem_sep_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hve, h1⟩ ↦ ⟨hve, fun hva ↦ ha_deg (hva ▸ h1)⟩,
            fun ⟨hve, hva⟩ ↦ ⟨hve, (hv_props v hve hva).2⟩⟩
        have hp_e : IsPendantEdge G k e := by
          rw [isPendantEdge_iff, hdeg_set, Set.ncard_sdiff_singleton_of_mem hae, huG.ncard_eq heG]
          exact ⟨heG, rfl⟩
        let G₁ := deleteEdgeIsolated G e
        have hsubG₁ : IsSubhypertree T' G₁ := by
          rw [isSubhypertree_iff, isSubhypergraph_iff]
          refine ⟨⟨fun x hx ↦ ?_, fun g hg ↦ ?_⟩, hsubG.isHypertree⟩
          · rw [deleteEdgeIsolated_vertexSet_of_mem heG, hdeg_set]
            exact ⟨(isSubhypergraph_iff.mp hsubG.isSubhypergraph).1 hx,
              fun ⟨hxe, hxa⟩ ↦ (hv_props x hxe hxa).1 hx⟩
          · rw [deleteEdgeIsolated_edgeSet]
            exact ⟨(isSubhypergraph_iff.mp hsubG.isSubhypergraph).2 hg,
              fun hge ↦ he_not_T' (hge ▸ hg)⟩
        have hsize₁ : G₁.size < n := by
          have hs : G₁.size + 1 = n := hsize ▸ hp_e.size_deleteEdgeIsolated_add_one hVG
          omega
        obtain ⟨es, hes⟩ := ih G₁.size hsize₁ G₁
          (hVG.subset (isSubhypergraph_iff.mp (isSubhypergraph_deleteEdgeIsolated G e)).1)
          (isUniform_deleteEdgeIsolated huG e)
          (hp_e.isSubhypertree_deleteEdgeIsolated hk huG hTG).isHypertree
          hsubG₁ rfl
        exact ⟨e :: es, .cons hp_e hes⟩
  · exact ⟨[], .nil⟩

/-- Every subhypertree `T'` with `E(T').Nonempty` of a finite `k`-uniform hypertree `T` (`2 ≤ k`)
is obtained from `T` by a sequence of pendant-edge deletions (`H \ e`). -/
theorem IsSubhypertree.exists_isPendantDeletionSeq {T T' : Hypergraph V} {k : ℕ}
    (hsub : IsSubhypertree T' T) (hV : V(T).Finite) (hk : 2 ≤ k) (hu : T.IsUniform k)
    (hT : T.IsHypertree) (hE' : E(T').Nonempty) :
    ∃ es : List (Set V), IsPendantDeletionSeq k T es T' :=
  (exists_isPendantDeletionSeq_iff hV hk hu hT hsub).mpr (Or.inl hE')

end PendantDeletionSequences

section VertexWeightEigenvaluesAndSubtreeReduction
variable {V : Type*}

/-- For every `k`-uniform hypergraph `H` (`3 ≤ k`) and every vertex `v ∈ V(H)`, the vertex weight
`w.vertex v` is an eigenvalue of `weightedAdjTensor H k w`. -/
theorem isEigenvalue_weightedAdjTensor_vertex {R : Type*} [Field R] [CharZero R]
    {H : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(H)] (hu : H.IsUniform k)
    (w : Weighting V R) {v : V} (hv : v ∈ V(H)) :
    (weightedAdjTensor H k w).IsEigenvalue (w.vertex v) := by
  classical
  let v₀ : V(H) := ⟨v, hv⟩
  let x : V(H) → R := fun u ↦ if u = v₀ then 1 else 0
  have hx_ne : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 v₀
  rw [Hypermatrix.isEigenvalue_iff]
  refine ⟨x, (isEigenvector_weightedAdjTensor_iff (H := H) (by omega) hu w (w.vertex v) x).mpr
    ⟨hx_ne, fun u ↦ ?_⟩⟩
  have hlhs : (w.vertex v - w.vertex u.1) * x u ^ (k - 1) = 0 := by
    by_cases huv : u = v₀
    · subst huv; simp [v₀]
    · simp [x, huv, zero_pow (by omega : k - 1 ≠ 0)]
  rw [hlhs]; symm
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rcases mem_incEdgesFinset.mp he with ⟨heE, hue⟩
  have hcard : 1 < #(vertFinsetOf H (e \ {u.1})) := by
    rw [card_vertFinsetOf_of_subset
        (Set.sdiff_subset.trans (H.subset_vertexSet_of_mem_edgeSet heE)),
      Set.ncard_sdiff_singleton_of_mem hue, hu.ncard_eq heE]
    omega
  obtain ⟨z, hz_mem, hzv₀⟩ := Finset.exists_mem_ne hcard v₀
  rw [Finset.prod_eq_zero hz_mem (by simp [x, hzv₀]), mul_zero]

/-- Subtree eigenvalue reduction for weighted uniform hypertrees: for a `k`-uniform hypertree `T`
(`3 ≤ k`), a scalar `lam` is an eigenvalue of `weightedAdjTensor T k w` if and only if `T` contains
a subhypertree `T'` such that `lam` is an eigenvalue of `weightedAdjTensor T' k w` witnessed by a
nowhere-vanishing eigenvector on `V(T')`. -/
theorem isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree {R : Type*} [Field R] [CharZero R]
    {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) (w : Weighting V R) (lam : R) :
    (weightedAdjTensor T k w).IsEigenvalue lam ↔
      ∃ (T' : Hypergraph V) (hfin : Fintype V(T')), IsSubhypertree T' T ∧
        ∃ x : V(T') → R, (∀ v : V(T'), x v ≠ 0) ∧
          @Hypermatrix.IsEigenvector k V(T') R hfin _ (weightedAdjTensor T' k w) lam x := by
  classical
  constructor
  · intro hlam; rw [Hypermatrix.isEigenvalue_iff] at hlam; obtain ⟨x, hx⟩ := hlam
    obtain ⟨hx_ne, hx_eq⟩ := (isEigenvector_weightedAdjTensor_iff (H := T) (by omega) hu w lam x).mp
      hx
    let S : Set V := Subtype.val '' {v : V(T) | x v ≠ 0}
    have hmem_S : ∀ v : V(T), v.1 ∈ S ↔ x v ≠ 0 := fun v ↦
      ⟨fun ⟨u, huS, huv⟩ ↦ Subtype.ext huv ▸ huS, fun hxv ↦ ⟨v, hxv, rfl⟩⟩
    obtain ⟨v₀, hv₀_ne⟩ : ∃ v : V(T), x v ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    let C : Set V := (T.induce S).componentOf v₀.1
    have hC : C ∈ (T.induce S).components :=
      (T.induce S).componentOf_mem_components ⟨v₀.2, (hmem_S v₀).mpr hv₀_ne⟩
    have hCS : C ⊆ S := ((T.induce S).subset_vertexSet_of_mem_components hC).trans
      (by rw [induce_vertexSet]; exact Set.inter_subset_right)
    let T' : Hypergraph V := T.induce C
    have hsub : IsSubhypertree T' T :=
      isSubhypertree_induce_of_mem_components hT.isAcyclic hT.hasNonemptyEdges hC
    have hVsub : V(T') ⊆ V(T) := (isSubhypergraph_iff.mp hsub.isSubhypergraph).1
    let hfin : Fintype V(T') := ((Set.toFinite V(T)).subset hVsub).fintype
    let x' : V(T') → R := fun v ↦ x ⟨v.1, hVsub v.2⟩
    have hx'_nz : ∀ v : V(T'), x' v ≠ 0 := fun v ↦ (hmem_S ⟨v.1, hVsub v.2⟩).mp (hCS v.2.2)
    have hx'_ne : x' ≠ 0 := by
      obtain ⟨u, hu'⟩ := (isConnected_def T' |>.mp hsub.isHypertree.isConnected).1
      exact fun h0 ↦ hx'_nz ⟨u, hu'⟩ (congrFun h0 ⟨u, hu'⟩)
    refine ⟨T', hfin, hsub, x', hx'_nz,
      (isEigenvector_weightedAdjTensor_iff (H := T') (by omega) (hsub.isUniform hu) w lam x').mpr
        ⟨hx'_ne, fun v' ↦ ?_⟩⟩
    let v : V(T) := ⟨v'.1, hVsub v'.2⟩
    change (lam - w.vertex v.1) * x v ^ (k - 1) = _
    rw [hx_eq v]; symm
    rw [← Finset.sum_subset (incEdgesFinset_subset_of_isSubhypergraph hsub.isSubhypergraph v.1)]
    · refine Finset.sum_congr rfl fun e he ↦ congrArg (w.edge e * ·) ?_
      have heV' : e \ {v.1} ⊆ V(T') :=
        Set.sdiff_subset.trans (T'.subset_vertexSet_of_mem_edgeSet (mem_incEdgesFinset.mp he).1)
      exact prod_vertFinsetOf_eq_of_isSubhypergraph hsub.isSubhypergraph heV' fun _ ↦ rfl
    · intro e heT he_not
      rcases mem_incEdgesFinset.mp heT with ⟨heE, hve⟩
      by_cases heS : e ⊆ S
      · have heC : e ⊆ C :=
          (T.induce S).componentOf_eq_of_mem_components hC v'.2.2 ▸
            (T.induce S).subset_componentOf_of_mem_edgeSet
              (mem_induce_edgeSet_iff.mpr ⟨heE, heS⟩) hve
        have heT' : e ∈ E(T') := (mem_induce_edgeSet_iff (H := T)).mpr ⟨heE, heC⟩
        exact (he_not ((mem_incEdgesFinset (H := T')).mpr ⟨heT', hve⟩)).elim
      · obtain ⟨z, hze, hz_not_S⟩ := Set.not_subset.mp heS
        have hzT : z ∈ V(T) := T.mem_vertexSet_of_mem_edgeSet heE hze
        have hzv : z ≠ v.1 := fun hzv ↦ hz_not_S (hzv ▸ hCS v'.2.2)
        have hxz : x ⟨z, hzT⟩ = 0 := not_not.mp (mt (hmem_S ⟨z, hzT⟩).mpr hz_not_S)
        have hz_mem : (⟨z, hzT⟩ : V(T)) ∈ vertFinsetOf T (e \ {v.1}) :=
          mem_vertFinsetOf.mpr ⟨hze, Set.mem_singleton_iff.not.mpr hzv⟩
        rw [Finset.prod_eq_zero hz_mem hxz, mul_zero]
  · rintro ⟨T', hfin, hsub, x, hx_nz, hx_eig⟩
    rcases E(T').eq_empty_or_nonempty with hE0 | hE'
    · obtain ⟨u, hu'⟩ := (isConnected_def T' |>.mp hsub.isHypertree.isConnected).1
      let u₀ : V(T') := ⟨u, hu'⟩
      have heq := ((isEigenvector_weightedAdjTensor_iff (H := T') (by omega)
        (hsub.isUniform hu) w lam x).mp hx_eig).2 u₀
      have hsum0 : ∑ e ∈ incEdgesFinset T' u₀.1,
          w.edge e * ∏ z ∈ vertFinsetOf T' (e \ {u₀.1}), x z = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have heE' := (mem_incEdgesFinset.mp he).1; rw [hE0] at heE'; exact heE'.elim
      rw [hsum0] at heq
      have hlam_eq : lam = w.vertex u :=
        sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (pow_ne_zero (k - 1) (hx_nz u₀)))
      rw [hlam_eq]
      exact isEigenvalue_weightedAdjTensor_vertex hk hu w
        ((isSubhypergraph_iff.mp hsub.isSubhypergraph).1 hu')
    · obtain ⟨es, hseq⟩ :=
        hsub.exists_isPendantDeletionSeq (Set.toFinite V(T)) (by omega) hu hT hE'
      exact hseq.isEigenvalue_weightedAdjTensor hk hu w hx_eig.isEigenvalue

end VertexWeightEigenvaluesAndSubtreeReduction

end Papers.arxiv_2203_15339
