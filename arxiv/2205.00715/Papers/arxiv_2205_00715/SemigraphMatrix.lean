module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.Semigraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semigraph Adjacency Matrices, Excess Matrices, Degrees, and Spectral Invariants

This module formalizes the adjacency matrix `A(G)`, skeleton adjacency matrix `A^S(G)`, excess
adjacency matrix `A^E(G) = A(G) - A^S(G)`, vertex degrees (`skeletonDegree`, `excessDegree`,
`degree`), and spectral invariants (`eigenvalues`, `largestEigenvalue`, `spectrumMultiset`,
`eigenvalueMultiplicity`, `rank`, `maxSkeletonDegree`, `minDegree`) from Pralhad M. Shinde,
*Adjacency Spectra of Semigraphs* (`arXiv:2205.00715`).

## Main declarations

- `Papers.arxiv_2205_00715.Semigraph.adjMatrix`: symmetric real semigraph adjacency matrix.
- `Papers.arxiv_2205_00715.Semigraph.skeletonAdjMatrix`: adjacency matrix `A^S` of
  `G.skeleton`.
- `Papers.arxiv_2205_00715.Semigraph.excessAdjMatrix`: excess adjacency matrix `A - A^S`.
- `Papers.arxiv_2205_00715.Semigraph.isGraph_iff_excessAdjMatrix_eq_zero`: `G` is an ordinary
  simple graph iff its excess adjacency matrix vanishes.
- `Papers.arxiv_2205_00715.Semigraph.skeletonDegree`,
  `Papers.arxiv_2205_00715.Semigraph.excessDegree`,
  `Papers.arxiv_2205_00715.Semigraph.degree`: vertex degrees and fractional characterization.
- `Papers.arxiv_2205_00715.Semigraph.eigenvalues`,
  `Papers.arxiv_2205_00715.Semigraph.largestEigenvalue`: ordered real eigenvalues and `λ₁`.
- `Papers.arxiv_2205_00715.Semigraph.rank`,
  `Papers.arxiv_2205_00715.Semigraph.maxSkeletonDegree`,
  `Papers.arxiv_2205_00715.Semigraph.minDegree`.

## Source correspondence

- `\label{def:4}`–`\label{def:6}` (pp. 5–7, lines 220–340): `Semigraph.adjMatrix`,
  `Semigraph.skeletonAdjMatrix`, `Semigraph.excessAdjMatrix`, `Semigraph.skeletonDegree`,
  `Semigraph.excessDegree`, `Semigraph.degree`, `Semigraph.exists_int_add_quarter_excessDegree`.
- Section 3 & Section 4 spectral definitions (pp. 10, 12, lines 514–525, 655–658):
  `Semigraph.eigenvalues`, `Semigraph.largestEigenvalue`, `Semigraph.spectrumMultiset`,
  `Semigraph.eigenvalueMultiplicity`, `Semigraph.rank`, `Semigraph.maxSkeletonDegree`,
  `Semigraph.minDegree`.

## Formalization Notes

None in the definitions covered by this module.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2205_00715

namespace Semigraph

variable {V W : Type*}

/-! ### 1. Adjacency, Skeleton, and Excess Matrices -/

/-- Semigraph adjacency matrix `A(G) : Matrix V V ℝ`: entry `(u, v)` is `1/2` for a partial half
edge, `1/4` for a quarter edge, `d_e(u, v)` on full or half edges otherwise, and `0` when
non-adjacent or `u = v`. -/
noncomputable def adjMatrix (G : Semigraph V) : Matrix V V ℝ :=
  fun u v ↦ by
    classical
    exact
      if G.IsPartialHalfEdge u v then 1 / 2
      else if ∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h) then 1 / 4
      else if h : ∃ e ∈ G.edges, (G.IsFullEdge e ∨ G.IsHalfEdge e) ∧ u ∈ e ∧ v ∈ e then
        (h.choose.dist u v : ℝ)
      else 0

theorem adjMatrix_def (G : Semigraph V) (u v : V) :
    G.adjMatrix u v =
      (by
        classical
        exact
          if G.IsPartialHalfEdge u v then 1 / 2
          else if ∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h) then 1 / 4
          else if h : ∃ e ∈ G.edges, (G.IsFullEdge e ∨ G.IsHalfEdge e) ∧ u ∈ e ∧ v ∈ e then
            (h.choose.dist u v : ℝ)
          else 0) := by
  rfl

@[simp, grind =]
theorem adjMatrix_self (G : Semigraph V) (v : V) : G.adjMatrix v v = 0 := by
  classical
  rw [adjMatrix_def]
  have h1 : ¬ G.IsPartialHalfEdge v v := fun h ↦ h.consecAdj.ne rfl
  have h2 : ¬ ∃ h : v ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge v v h) :=
    fun ⟨h, _⟩ ↦ h rfl
  simp only [h1, h2, ↓reduceIte]
  split_ifs with h3
  · simp
  · rfl

theorem adjMatrix_comm (G : Semigraph V) (u v : V) : G.adjMatrix u v = G.adjMatrix v u := by
  classical
  by_cases huv : u = v
  · subst huv
    rfl
  rw [adjMatrix_def, adjMatrix_def]
  have hph : G.IsPartialHalfEdge u v ↔ G.IsPartialHalfEdge v u :=
    ⟨IsPartialHalfEdge.symm, IsPartialHalfEdge.symm⟩
  have hq :
      (∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h)) ↔
        (∃ h : v ≠ u, G.IsQuarterEdge (SemigraphEdge.pairEdge v u h)) := by
    constructor <;> rintro ⟨h, hqe⟩ <;> exact ⟨h.symm, by
      first | rwa [SemigraphEdge.pairEdge_symm v u h.symm]
            | rwa [SemigraphEdge.pairEdge_symm u v h.symm]⟩
  have hex :
      (∃ e ∈ G.edges, (G.IsFullEdge e ∨ G.IsHalfEdge e) ∧ u ∈ e ∧ v ∈ e) ↔
        (∃ e ∈ G.edges, (G.IsFullEdge e ∨ G.IsHalfEdge e) ∧ v ∈ e ∧ u ∈ e) := by
    constructor <;> rintro ⟨e, he, hfh, hu, hv⟩ <;> exact ⟨e, he, hfh, hv, hu⟩
  by_cases hp : G.IsPartialHalfEdge u v
  · simp only [hp, hph.mp hp, ↓reduceIte]
  · have hp' : ¬ G.IsPartialHalfEdge v u := mt hph.mpr hp
    by_cases hqu : ∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h)
    · simp only [hp, hp', hqu, hq.mp hqu, ↓reduceIte]
    · have hqv : ¬ ∃ h : v ≠ u, G.IsQuarterEdge (SemigraphEdge.pairEdge v u h) := mt hq.mpr hqu
      simp only [hp, hp', hqu, hqv, ↓reduceIte]
      split_ifs with he1 he2 he2
      · have heq : he1.choose = he2.choose :=
          G.eq_of_mem_edges_of_mem_of_mem he1.choose_spec.1 he2.choose_spec.1 huv
            he1.choose_spec.2.2.1 he1.choose_spec.2.2.2 he2.choose_spec.2.2.2 he2.choose_spec.2.2.1
        rw [heq, SemigraphEdge.dist_comm]
      · exact False.elim (he2 (hex.mp he1))
      · exact False.elim (he1 (hex.mpr he2))
      · rfl

theorem isSymm_adjMatrix (G : Semigraph V) : G.adjMatrix.IsSymm := by
  ext u v
  exact G.adjMatrix_comm v u

theorem adjMatrix_nonneg (G : Semigraph V) (u v : V) : 0 ≤ G.adjMatrix u v := by
  classical
  rw [adjMatrix_def]
  split_ifs
  · norm_num
  · norm_num
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- Exact formula for `G.adjMatrix u v` when `u ≠ v` belong to an edge `e ∈ G.edges`. -/
theorem adjMatrix_of_mem_edge {G : Semigraph V} {e : SemigraphEdge V} (he : e ∈ G.edges)
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) :
    G.adjMatrix u v =
      (by
        classical
        exact
          if G.IsQuarterEdge e then 1 / 4
          else if G.IsPartialHalfEdgeOf e u v then 1 / 2
          else (e.dist u v : ℝ)) := by
  classical
  rw [adjMatrix_def]
  have huniq : ∀ e' ∈ G.edges, u ∈ e' → v ∈ e' → e' = e :=
    fun e' he' hu' hv' ↦ G.eq_of_mem_edges_of_mem_of_mem he' he huv hu' hv' hu hv
  have hph_iff : G.IsPartialHalfEdge u v ↔ G.IsPartialHalfEdgeOf e u v := by
    constructor
    · rintro ⟨e', he'⟩
      have hu' : u ∈ e' :=
        SemigraphEdge.mem_left_of_dist_pos (by rw [he'.2.1]; exact Nat.one_pos)
      have hv' : v ∈ e' :=
        SemigraphEdge.mem_right_of_dist_pos (by rw [he'.2.1]; exact Nat.one_pos)
      have heeq : e' = e := huniq e' he'.1.1 hu' hv'
      rwa [heeq] at he'
    · intro hph
      exact ⟨e, hph⟩
  have hq_iff :
      (∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h)) ↔ G.IsQuarterEdge e := by
    constructor
    · rintro ⟨h, hq⟩
      have heeq : SemigraphEdge.pairEdge u v h = e := huniq _ hq.1 (by simp) (by simp)
      rwa [heeq] at hq
    · intro hq
      have hl2 : e.length = 2 := hq.2.1
      obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
      rw [SemigraphEdge.length_mkEdge] at hl2
      have he_eq : SemigraphEdge.mkEdge l hn hl = SemigraphEdge.pairEdge u v huv := by
        obtain ⟨a, b, rfl⟩ : ∃ a b : V, l = [a, b] := by
          match l with
          | [a, b] => exact ⟨a, b, rfl⟩
        simp only [SemigraphEdge.mem_mkEdge, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact False.elim (huv rfl)
        · exact (SemigraphEdge.pairEdge_def u v huv).symm
        · calc
            SemigraphEdge.mkEdge [v, u] hn hl = SemigraphEdge.pairEdge v u huv.symm :=
              (SemigraphEdge.pairEdge_def v u huv.symm).symm
            _ = SemigraphEdge.pairEdge u v huv := (SemigraphEdge.pairEdge_symm u v huv).symm
        · exact False.elim (huv rfl)
      exact ⟨huv, he_eq ▸ hq⟩
  by_cases hqe : G.IsQuarterEdge e
  · have hnp : ¬ G.IsPartialHalfEdge u v := fun hp ↦
      G.isQuarterEdge_not_isHalfEdge e hqe (hph_iff.mp hp).1
    simp only [hqe, hnp, hq_iff.mpr hqe, ↓reduceIte]
  · have hnq : ¬ ∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h) := mt hq_iff.mp hqe
    by_cases hphe : G.IsPartialHalfEdgeOf e u v
    · simp only [hqe, hphe, hph_iff.mpr hphe, ↓reduceIte]
    · have hnp : ¬ G.IsPartialHalfEdge u v := mt hph_iff.mp hphe
      have hex : ∃ e' ∈ G.edges, (G.IsFullEdge e' ∨ G.IsHalfEdge e') ∧ u ∈ e' ∧ v ∈ e' := by
        rcases G.edge_classification_three he with hf | hq | hh
        · exact ⟨e, he, Or.inl hf, hu, hv⟩
        · exact False.elim (hqe hq)
        · exact ⟨e, he, Or.inr hh, hu, hv⟩
      simp only [hqe, hnq, hphe, hnp, hex, ↓reduceIte, ↓reduceDIte]
      have hch : hex.choose = e :=
        huniq hex.choose hex.choose_spec.1 hex.choose_spec.2.2.1 hex.choose_spec.2.2.2
      rw [hch]

theorem adjMatrix_eq_zero_of_not_adj {G : Semigraph V} {u v : V} (h : ¬ G.Adj u v) :
    G.adjMatrix u v = 0 := by
  classical
  by_cases huv : u = v
  · subst huv
    simp
  rw [adjMatrix_def]
  have h1 : ¬ G.IsPartialHalfEdge u v := fun hp ↦ h hp.consecAdj.adj
  have h2 : ¬ ∃ h' : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h') :=
    fun ⟨_, hq⟩ ↦ h ⟨huv, _, hq.1, by simp, by simp⟩
  have h3 : ¬ ∃ e ∈ G.edges, (G.IsFullEdge e ∨ G.IsHalfEdge e) ∧ u ∈ e ∧ v ∈ e :=
    fun ⟨e, he, _, hu, hv⟩ ↦ h ⟨huv, e, he, hu, hv⟩
  simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]

theorem adjMatrix_pos_of_adj {G : Semigraph V} {u v : V} (h : G.Adj u v) :
    0 < G.adjMatrix u v := by
  classical
  obtain ⟨huv, e, he, hu, hv⟩ := h
  rw [adjMatrix_of_mem_edge he hu hv huv]
  split_ifs
  · norm_num
  · norm_num
  · exact Nat.cast_pos.mpr (SemigraphEdge.dist_pos_iff.mpr ⟨hu, hv, huv⟩)

theorem adjMatrix_pos_iff_adj (G : Semigraph V) (u v : V) :
    0 < G.adjMatrix u v ↔ G.Adj u v := by
  refine ⟨fun hpos ↦ ?_, G.adjMatrix_pos_of_adj⟩
  by_contra hnot
  rw [G.adjMatrix_eq_zero_of_not_adj hnot] at hpos
  exact lt_irrefl 0 hpos

theorem adjMatrix_ne_zero_iff_adj (G : Semigraph V) (u v : V) :
    G.adjMatrix u v ≠ 0 ↔ G.Adj u v := by
  constructor
  · intro hne
    exact (G.adjMatrix_pos_iff_adj u v).mp (lt_of_le_of_ne (G.adjMatrix_nonneg u v) hne.symm)
  · intro hadj
    exact (G.adjMatrix_pos_of_adj hadj).ne'

theorem Iso.reindex_adjMatrix {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) :
    Matrix.reindex φ.toEquiv φ.toEquiv G.adjMatrix = H.adjMatrix := by
  classical
  ext w₁ w₂
  obtain ⟨u, rfl⟩ := φ.toEquiv.surjective w₁
  obtain ⟨v, rfl⟩ := φ.toEquiv.surjective w₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_apply_apply]
  by_cases huv : u = v
  · subst huv
    simp
  have hne : φ.toEquiv u ≠ φ.toEquiv v := φ.toEquiv.injective.ne huv
  by_cases hadj : G.Adj u v
  · obtain ⟨_, e, he, hu, hv⟩ := hadj
    have he' : e.map φ.toEquiv.toEmbedding ∈ H.edges := (φ.mem_edges_iff e).mpr he
    have hu' : φ.toEquiv u ∈ e.map φ.toEquiv.toEmbedding :=
      (SemigraphEdge.mem_map_apply (f := φ.toEquiv.toEmbedding)).mpr hu
    have hv' : φ.toEquiv v ∈ e.map φ.toEquiv.toEmbedding :=
      (SemigraphEdge.mem_map_apply (f := φ.toEquiv.toEmbedding)).mpr hv
    rw [G.adjMatrix_of_mem_edge he hu hv huv, H.adjMatrix_of_mem_edge he' hu' hv' hne]
    simp only [φ.isQuarterEdge_map_iff, φ.isPartialHalfEdgeOf_map_iff]
    have hd : (e.map φ.toEquiv.toEmbedding).dist (φ.toEquiv u) (φ.toEquiv v) = e.dist u v :=
      SemigraphEdge.dist_map_apply φ.toEquiv.toEmbedding e u v
    rw [hd]
  · have hnot : ¬ H.Adj (φ.toEquiv u) (φ.toEquiv v) := by
      rintro ⟨_, e', he', hu', hv'⟩
      refine hadj ⟨huv, e'.map φ.toEquiv.symm.toEmbedding, (φ.symm.mem_edges_iff e').mpr he',
        ?_, ?_⟩
      · have hmem := (SemigraphEdge.mem_map_apply (f := φ.toEquiv.symm.toEmbedding) (e := e')
          (v := φ.toEquiv u)).mpr hu'
        simpa using hmem
      · have hmem := (SemigraphEdge.mem_map_apply (f := φ.toEquiv.symm.toEmbedding) (e := e')
          (v := φ.toEquiv v)).mpr hv'
        simpa using hmem
    rw [G.adjMatrix_eq_zero_of_not_adj hadj, H.adjMatrix_eq_zero_of_not_adj hnot]

/-- Adjacency matrix `A^S` of the graph skeleton `G.skeleton`. -/
noncomputable def skeletonAdjMatrix (G : Semigraph V) : Matrix V V ℝ :=
  fun u v ↦ by
    classical
    exact if G.ConsecAdj u v then 1 else 0

theorem skeletonAdjMatrix_def (G : Semigraph V) (u v : V) :
    G.skeletonAdjMatrix u v = (by classical exact if G.ConsecAdj u v then 1 else 0) := by
  rfl

@[simp, grind =]
theorem skeletonAdjMatrix_apply (G : Semigraph V) (u v : V) :
    G.skeletonAdjMatrix u v = (by classical exact if G.ConsecAdj u v then 1 else 0) := by
  rfl

@[simp]
theorem skeletonAdjMatrix_eq_adjMatrix (G : Semigraph V) [DecidableRel G.skeleton.Adj] :
    G.skeletonAdjMatrix = G.skeleton.adjMatrix ℝ := by
  classical
  ext u v
  rw [skeletonAdjMatrix_def, SimpleGraph.adjMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (G.skeleton_adj.mpr h1))
  · exact False.elim (h1 (G.skeleton_adj.mp h2))
  · rfl

/-- Excess adjacency matrix `A^E = A - A^S`. -/
noncomputable def excessAdjMatrix (G : Semigraph V) : Matrix V V ℝ :=
  G.adjMatrix - G.skeletonAdjMatrix

theorem excessAdjMatrix_def (G : Semigraph V) :
    G.excessAdjMatrix = G.adjMatrix - G.skeletonAdjMatrix := by
  rfl

@[simp, grind =]
theorem excessAdjMatrix_apply (G : Semigraph V) (u v : V) :
    G.excessAdjMatrix u v = G.adjMatrix u v - G.skeletonAdjMatrix u v := by
  rfl

theorem adjMatrix_eq_skeletonAdjMatrix_add_excessAdjMatrix (G : Semigraph V) :
    G.adjMatrix = G.skeletonAdjMatrix + G.excessAdjMatrix := by
  rw [excessAdjMatrix_def]
  abel

theorem isSymm_skeletonAdjMatrix (G : Semigraph V) : G.skeletonAdjMatrix.IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, skeletonAdjMatrix_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rfl

theorem isSymm_excessAdjMatrix (G : Semigraph V) : G.excessAdjMatrix.IsSymm := by
  rw [excessAdjMatrix_def]
  ext u v
  simp only [Matrix.transpose_apply, Matrix.sub_apply]
  rw [G.isSymm_adjMatrix.apply, G.isSymm_skeletonAdjMatrix.apply]

theorem IsGraph.adjMatrix_eq_skeletonAdjMatrix {G : Semigraph V} (hG : G.IsGraph) :
    G.adjMatrix = G.skeletonAdjMatrix := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    have hnot : ¬ G.ConsecAdj u u := fun h ↦ h.ne rfl
    rw [adjMatrix_self, skeletonAdjMatrix_def]
    simp only [hnot, ↓reduceIte]
  by_cases hcon : G.ConsecAdj u v
  · obtain ⟨e, he, hd⟩ := hcon
    have hpos : 0 < e.dist u v := by rw [hd]; exact Nat.one_pos
    obtain ⟨hu, hv, _⟩ := SemigraphEdge.dist_pos_iff.mp hpos
    rw [G.adjMatrix_of_mem_edge he hu hv huv, skeletonAdjMatrix_def]
    have hnq : ¬ G.IsQuarterEdge e := hG.not_isQuarterEdge e
    have hnh : ¬ G.IsHalfEdge e := hG.not_isHalfEdge e
    have hnp : ¬ G.IsPartialHalfEdgeOf e u v := fun hp ↦ hnh hp.1
    have hc : G.ConsecAdj u v := ⟨e, he, hd⟩
    simp only [hnq, hnp, hc, hd, Nat.cast_one, ↓reduceIte]
  · have hnot_adj : ¬ G.Adj u v := by
      rintro ⟨_, e, he, hu, hv⟩
      have hl2 : e.length = 2 := hG e he
      obtain ⟨f, hf⟩ := e.exists_hasOrder
      obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
      obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
      have hij : i ≠ j := fun h ↦ huv (congrArg f h)
      have hd1 : e.dist (f i) (f j) = 1 := by
        rw [hf.dist_eq]
        have hi := i.2
        have hj := j.2
        have hlt := hf.length_eq
        omega
      exact hcon ⟨e, he, hd1⟩
    rw [G.adjMatrix_eq_zero_of_not_adj hnot_adj, skeletonAdjMatrix_def]
    simp only [hcon, ↓reduceIte]

/-- A semigraph is an ordinary simple graph (`IsGraph`) if and only if its excess adjacency matrix
is zero. -/
theorem isGraph_iff_excessAdjMatrix_eq_zero (G : Semigraph V) :
    G.IsGraph ↔ G.excessAdjMatrix = 0 := by
  classical
  constructor
  · intro hG
    rw [excessAdjMatrix_def, hG.adjMatrix_eq_skeletonAdjMatrix, sub_self]
  · intro h0 e he
    have hA : G.adjMatrix = G.skeletonAdjMatrix := sub_eq_zero.mp h0
    by_contra hne2
    have h2 : 2 ≤ e.length := e.two_le_length
    have h3 : 3 ≤ e.length := by omega
    obtain ⟨f, hf⟩ := e.exists_hasOrder
    let i0 : Fin e.length := ⟨0, by omega⟩
    let i2 : Fin e.length := ⟨2, by omega⟩
    have hu : f i0 ∈ e := hf.mem_iff.mpr ⟨i0, rfl⟩
    have hv : f i2 ∈ e := hf.mem_iff.mpr ⟨i2, rfl⟩
    have huv : f i0 ≠ f i2 := fun h ↦ by
      have := congrArg Fin.val (f.injective h)
      simp [i0, i2] at this
    have hd2 : e.dist (f i0) (f i2) = 2 := by
      rw [hf.dist_eq]
      simp [i0, i2]
    have hcon : ¬ G.ConsecAdj (f i0) (f i2) := by
      rintro ⟨e', he', hd'⟩
      have hpos : 0 < e'.dist (f i0) (f i2) := by rw [hd']; exact Nat.one_pos
      obtain ⟨hu', hv', _⟩ := SemigraphEdge.dist_pos_iff.mp hpos
      have heeq := G.eq_of_mem_edges_of_mem_of_mem he' he huv hu' hv' hu hv
      subst heeq
      omega
    have hsk0 : G.skeletonAdjMatrix (f i0) (f i2) = 0 := by
      rw [skeletonAdjMatrix_def]
      simp only [hcon, ↓reduceIte]
    have hval := congrFun (congrFun hA (f i0)) (f i2)
    rw [hsk0] at hval
    have hpos := G.adjMatrix_pos_of_adj ⟨huv, e, he, hu, hv⟩
    linarith

/-! ### 2. Vertex Degrees -/

private lemma exists_int_four_mul_excessAdjMatrix (G : Semigraph V) (v w : V) :
    ∃ z : ℤ, 4 * G.excessAdjMatrix v w = (z : ℝ) := by
  classical
  rw [excessAdjMatrix_apply, skeletonAdjMatrix_def, adjMatrix_def]
  by_cases hcon : G.ConsecAdj v w
  · simp only [hcon, ↓reduceIte]
    split_ifs
    · exact ⟨-2, by norm_num⟩
    · exact ⟨-3, by norm_num⟩
    · rename_i h
      exact ⟨4 * ((h.choose.dist v w : ℕ) : ℤ) - 4, by push_cast; ring⟩
    · exact ⟨-4, by norm_num⟩
  · simp only [hcon, ↓reduceIte]
    split_ifs
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · rename_i h
      exact ⟨4 * ((h.choose.dist v w : ℕ) : ℤ), by push_cast; ring⟩
    · exact ⟨0, by norm_num⟩

section Degrees

variable [Fintype V]

/-- Skeleton degree `d^S(v)` of a vertex `v` in `G`. -/
noncomputable def skeletonDegree (G : Semigraph V) (v : V) : ℝ :=
  ∑ w : V, G.skeletonAdjMatrix v w

/-- Excess degree `d^E(v)` of a vertex `v` in `G`. -/
noncomputable def excessDegree (G : Semigraph V) (v : V) : ℝ :=
  ∑ w : V, G.excessAdjMatrix v w

/-- Semigraph degree `d(v) = d^S(v) + d^E(v)` of a vertex `v` in `G`. -/
noncomputable def degree (G : Semigraph V) (v : V) : ℝ :=
  G.skeletonDegree v + G.excessDegree v

theorem skeletonDegree_def (G : Semigraph V) (v : V) :
    G.skeletonDegree v = ∑ w : V, G.skeletonAdjMatrix v w := by rfl

theorem excessDegree_def (G : Semigraph V) (v : V) :
    G.excessDegree v = ∑ w : V, G.excessAdjMatrix v w := by rfl

theorem degree_def (G : Semigraph V) (v : V) :
    G.degree v = G.skeletonDegree v + G.excessDegree v := by rfl

theorem degree_eq_sum_adjMatrix (G : Semigraph V) (v : V) :
    G.degree v = ∑ w : V, G.adjMatrix v w := by
  rw [degree_def, skeletonDegree_def, excessDegree_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [excessAdjMatrix_apply]
  ring

theorem skeletonDegree_eq_mulVec_one (G : Semigraph V) (v : V) :
    G.skeletonDegree v = (G.skeletonAdjMatrix *ᵥ 1) v := by
  simp [skeletonDegree_def, Matrix.mulVec, dotProduct]

theorem excessDegree_eq_mulVec_one (G : Semigraph V) (v : V) :
    G.excessDegree v = (G.excessAdjMatrix *ᵥ 1) v := by
  simp [excessDegree_def, Matrix.mulVec, dotProduct]

theorem degree_eq_mulVec_one (G : Semigraph V) (v : V) :
    G.degree v = (G.adjMatrix *ᵥ 1) v := by
  simp [degree_eq_sum_adjMatrix, Matrix.mulVec, dotProduct]

theorem skeletonDegree_eq_natCast_degree (G : Semigraph V) [DecidableRel G.skeleton.Adj] (v : V) :
    G.skeletonDegree v = (G.skeleton.degree v : ℝ) := by
  rw [skeletonDegree_def, skeletonAdjMatrix_eq_adjMatrix]
  rw [← G.skeleton.card_neighborFinset_eq_degree]
  calc
    ∑ w : V, (G.skeleton.adjMatrix ℝ) v w =
        ∑ w ∈ Finset.univ.filter (fun w ↦ G.skeleton.Adj v w), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [SimpleGraph.adjMatrix_apply]
    _ = ∑ _w ∈ G.skeleton.neighborFinset v, (1 : ℝ) := by
      congr 1
      ext w
      simp
    _ = ((G.skeleton.neighborFinset v).card : ℝ) := by
      simp

theorem skeletonDegree_eq_int_nat (G : Semigraph V) (v : V) :
    ∃ k : ℕ, G.skeletonDegree v = (k : ℝ) := by
  classical
  exact ⟨G.skeleton.degree v, G.skeletonDegree_eq_natCast_degree v⟩

/-- The excess degree `d^E(v)` of any vertex is of the form `n + α` with `n : ℤ` and
`α ∈ {0, 1/4, 1/2, 3/4}`. -/
theorem exists_int_add_quarter_excessDegree (G : Semigraph V) (v : V) :
    ∃ (n : ℤ) (α : ℝ), α ∈ ({0, (1 / 4 : ℝ), 1 / 2, 3 / 4} : Set ℝ) ∧
      G.excessDegree v = (n : ℝ) + α := by
  have hsum : ∃ S : ℤ, 4 * G.excessDegree v = (S : ℝ) := by
    rw [excessDegree_def, Finset.mul_sum]
    choose z hz using fun w : V ↦ G.exists_int_four_mul_excessAdjMatrix v w
    refine ⟨∑ w : V, z w, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun w _ ↦ hz w
  obtain ⟨S, hS⟩ := hsum
  refine ⟨S / 4, ((S % 4 : ℤ) : ℝ) / 4, ?_, ?_⟩
  · have hm : S % 4 = 0 ∨ S % 4 = 1 ∨ S % 4 = 2 ∨ S % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]; norm_num
    · simp [h]
  · have hdiv : 4 * (S / 4) + S % 4 = S := Int.mul_ediv_add_emod S 4
    have hdivR : 4 * ((S / 4 : ℤ) : ℝ) + ((S % 4 : ℤ) : ℝ) = (S : ℝ) := by exact_mod_cast hdiv
    linarith

theorem degree_nonneg (G : Semigraph V) (v : V) : 0 ≤ G.degree v := by
  rw [degree_eq_sum_adjMatrix]
  exact Finset.sum_nonneg fun w _ ↦ G.adjMatrix_nonneg v w

theorem degree_iso_eq {W : Type*} [Fintype W] {G : Semigraph V} {H : Semigraph W}
    (φ : G.Iso H) (v : V) : H.degree (φ.toEquiv v) = G.degree v := by
  rw [degree_eq_sum_adjMatrix, degree_eq_sum_adjMatrix, ← φ.reindex_adjMatrix]
  refine (Equiv.sum_comp φ.toEquiv (fun w ↦ Matrix.reindex φ.toEquiv φ.toEquiv G.adjMatrix
    (φ.toEquiv v) w)).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Degrees

/-! ### 3. Spectral Theory, Rank, and Degree Extrema -/

/-- The real adjacency matrix of any semigraph is Hermitian. -/
theorem isHermitian_adjMatrix (G : Semigraph V) : G.adjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

section Spectrum

variable [Fintype V] [DecidableEq V]

/-- Ordered real adjacency eigenvalues `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ` of `G`. -/
noncomputable def eigenvalues (G : Semigraph V) : Fin (Fintype.card V) → ℝ :=
  G.isHermitian_adjMatrix.eigenvalues₀

theorem eigenvalues_def (G : Semigraph V) :
    G.eigenvalues = G.isHermitian_adjMatrix.eigenvalues₀ := by
  rfl

/-- The ordered eigenvalues of `G` are antitone (nonincreasing). -/
theorem eigenvalues_antitone (G : Semigraph V) : Antitone G.eigenvalues :=
  G.isHermitian_adjMatrix.eigenvalues₀_antitone

/-- Largest adjacency eigenvalue `λ₁` of a nonempty finite semigraph `G`. -/
noncomputable def largestEigenvalue (G : Semigraph V) [Nonempty V] : ℝ :=
  G.eigenvalues ⟨0, Fintype.card_pos⟩

theorem largestEigenvalue_def (G : Semigraph V) [Nonempty V] :
    G.largestEigenvalue = G.eigenvalues ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- Multiset of real eigenvalues of `G` (roots of `G.adjMatrix.charpoly`). -/
noncomputable def spectrumMultiset (G : Semigraph V) : Multiset ℝ :=
  G.adjMatrix.charpoly.roots

theorem spectrumMultiset_def (G : Semigraph V) :
    G.spectrumMultiset = G.adjMatrix.charpoly.roots := by
  rfl

/-- Multiplicity of `μ : ℝ` as an eigenvalue of `G`. -/
noncomputable def eigenvalueMultiplicity (G : Semigraph V) (μ : ℝ) : ℕ :=
  G.spectrumMultiset.count μ

theorem eigenvalueMultiplicity_def (G : Semigraph V) (μ : ℝ) :
    G.eigenvalueMultiplicity μ = G.spectrumMultiset.count μ := by
  rfl

theorem spectrumMultiset_eq_map_eigenvalues (G : Semigraph V) :
    G.spectrumMultiset = Multiset.map G.eigenvalues Finset.univ.val := by
  simpa [spectrumMultiset_def, eigenvalues_def] using
    G.isHermitian_adjMatrix.roots_charpoly_eq_eigenvalues₀

theorem card_spectrumMultiset (G : Semigraph V) :
    G.spectrumMultiset.card = Fintype.card V := by
  rw [spectrumMultiset_eq_map_eigenvalues, Multiset.card_map, Finset.card_val, Finset.card_fin]

theorem eigenvalueMultiplicity_eq_count (G : Semigraph V) (μ : ℝ) :
    G.eigenvalueMultiplicity μ = (Finset.univ.filter fun i ↦ G.eigenvalues i = μ).card := by
  rw [eigenvalueMultiplicity_def, spectrumMultiset_eq_map_eigenvalues, Multiset.count_map]
  rw [← Finset.filter_val]
  simp only [eq_comm]
  rfl

theorem sum_eigenvalues_eq_zero (G : Semigraph V) :
    ∑ i : Fin (Fintype.card V), G.eigenvalues i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), G.eigenvalues i =
      ∑ v : V, G.isHermitian_adjMatrix.eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  have htr : ∑ v : V, G.isHermitian_adjMatrix.eigenvalues v = G.adjMatrix.trace := by
    simpa using G.isHermitian_adjMatrix.trace_eq_sum_eigenvalues.symm
  rw [htr]
  simp [Matrix.trace]

theorem trace_adjMatrix_sq_eq_sum_sq (G : Semigraph V) :
    (G.adjMatrix ^ 2).trace = ∑ u : V, ∑ v : V, (G.adjMatrix u v) ^ 2 := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.adjMatrix_comm v u, sq]

theorem sum_eigenvalues_sq_eq_trace_sq (G : Semigraph V) :
    ∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2 = (G.adjMatrix ^ 2).trace := by
  let hH := G.isHermitian_adjMatrix
  have hsq : G.adjMatrix ^ 2 =
      Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
        (Matrix.diagonal (fun v ↦ (hH.eigenvalues v) ^ 2)) := by
    rw [sq]
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_mul]
    congr 1
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [sq]
    · simp [huv]
  have htr : (G.adjMatrix ^ 2).trace = ∑ v : V, (hH.eigenvalues v) ^ 2 := by
    rw [hsq, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
    fun _ ↦ rfl).symm

theorem eigenvalues_zero_ge_zero_of_nonempty [Nonempty V] (G : Semigraph V) :
    0 ≤ G.largestEigenvalue := by
  have hsum := G.sum_eigenvalues_eq_zero
  by_contra hlt
  push Not at hlt
  have hall : ∀ i : Fin (Fintype.card V), G.eigenvalues i < 0 := fun i ↦
    (G.eigenvalues_antitone (Fin.zero_le i)).trans_lt hlt
  have hneg : ∑ i : Fin (Fintype.card V), G.eigenvalues i < 0 :=
    Finset.sum_neg (fun i _ ↦ hall i) Finset.univ_nonempty
  linarith

theorem largestEigenvalue_nonneg [Nonempty V] (G : Semigraph V) :
    0 ≤ G.largestEigenvalue :=
  G.eigenvalues_zero_ge_zero_of_nonempty

end Spectrum

/-- Rank `r(G)` of a semigraph `G`: supremum of edge lengths over `G.edges` (`0` if edgeless). -/
noncomputable def rank (G : Semigraph V) : ℕ :=
  sSup (SemigraphEdge.length '' G.edges)

theorem rank_def (G : Semigraph V) : G.rank = sSup (SemigraphEdge.length '' G.edges) := by rfl

theorem length_le_rank [Finite V] (G : Semigraph V) {e : SemigraphEdge V} (he : e ∈ G.edges) :
    e.length ≤ G.rank :=
  le_csSup ((Set.toFinite _).bddAbove) ⟨e, he, rfl⟩

theorem rank_eq_zero_iff (G : Semigraph V) [Finite V] : G.rank = 0 ↔ G.edges = ∅ := by
  rw [rank_def]
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h2 : 2 ≤ e.length := e.two_le_length
    have hle := G.length_le_rank he
    rw [rank_def] at hle
    omega
  · intro h
    simp [h]

theorem two_le_rank_of_nonempty_edges [Finite V] (G : Semigraph V) (h : G.edges.Nonempty) :
    2 ≤ G.rank := by
  obtain ⟨e, he⟩ := h
  exact e.two_le_length.trans (G.length_le_rank he)

/-- Maximum vertex degree `Δ^S(G)` in the graph skeleton `G.skeleton`. -/
noncomputable def maxSkeletonDegree (G : Semigraph V) [Fintype V] [Nonempty V] : ℕ :=
  let _ := Classical.propDecidable
  Finset.univ.sup' Finset.univ_nonempty fun v ↦ (Finset.univ.filter fun w ↦ G.ConsecAdj v w).card

theorem maxSkeletonDegree_def (G : Semigraph V) [Fintype V] [Nonempty V] :
    G.maxSkeletonDegree =
      let _ := Classical.propDecidable
      Finset.univ.sup' Finset.univ_nonempty fun v ↦
        (Finset.univ.filter fun w ↦ G.ConsecAdj v w).card := by
  rfl

theorem skeleton_degree_le_maxSkeletonDegree (G : Semigraph V) [Fintype V] [Nonempty V]
    [DecidableRel G.skeleton.Adj] (v : V) :
    G.skeleton.degree v ≤ G.maxSkeletonDegree := by
  classical
  have hle := Finset.le_sup'
    (fun x : V ↦ (Finset.univ.filter fun w ↦ G.ConsecAdj x w).card) (Finset.mem_univ v)
  have hdeg : G.skeleton.degree v = (Finset.univ.filter fun w ↦ G.ConsecAdj v w).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  rw [hdeg, maxSkeletonDegree_def]
  convert hle

/-- Minimum semigraph degree `δ(G)` over `V`. -/
noncomputable def minDegree (G : Semigraph V) [Fintype V] [Nonempty V] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty G.degree

theorem minDegree_def (G : Semigraph V) [Fintype V] [Nonempty V] :
    G.minDegree = Finset.univ.inf' Finset.univ_nonempty G.degree := by
  rfl

theorem minDegree_le_degree (G : Semigraph V) [Fintype V] [Nonempty V] (v : V) :
    G.minDegree ≤ G.degree v :=
  Finset.inf'_le _ (Finset.mem_univ v)

end Semigraph

end Papers.arxiv_2205_00715
