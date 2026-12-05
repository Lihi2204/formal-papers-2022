module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.Semigraphical

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2.2: Matrix-Only Reconstruction, Berge-Triangle-Free Uniqueness, and Counterexample

This module formalizes Section 2.2 (*Algorithm to construct Semigraphs from the semigraphical
matrices*, pp. 9–10, lines 484–510) of Pralhad M. Shinde, *Adjacency Spectra of Semigraphs*
(`arXiv:2205.00715`):

- **Berge-triangle-free and diamond-free conditions**: `Semigraph.IsDiamondFree`,
  `Semigraph.IsBergeTriangleFree`, `Semigraph.IsBergeTriangleFree.isDiamondFree`, and
  `Semigraph.isBergeTriangleFree_of_common_vertex`.
- **Exact pure-matrix vertex characterizations under `IsBergeTriangleFree`**:
  `Semigraph.isMiddleEndVertex_of_half_and_two` and
  `Semigraph.isPureMiddleVertex_iff_adjMatrix_of_isBergeTriangleFree`.
- **Constructive edge extraction and sharp uniqueness**: `Semigraph.algoReconstruct_adjMatrix_eq`
  (showing `algoReconstruct G.adjMatrix = G.edges` for every Berge-triangle-free semigraph `G`),
  `Semigraph.eq_of_adjMatrix_eq_of_isBergeTriangleFree`,
  `Semigraph.reconstructBergeTriangleFreeSemigraph`, and `Semigraph.reconstructSemigraph`.
- **Connected non-isomorphic counterexample without Berge-triangle-freeness**:
  `nonIsoCospectralMatrix₁` and `nonIsoCospectralMatrix₂` (`nonIsoCospectralMatrix_counterexample`)
  are connected 7-vertex semigraphs with identical adjacency matrices that are not even isomorphic.

## Main declarations

- `Papers.arxiv_2205_00715.Semigraph.IsDiamondFree`,
  `Papers.arxiv_2205_00715.Semigraph.IsBergeTriangleFree`: structural conditions ensuring unique
  edge reconstruction from the adjacency matrix.
- `Papers.arxiv_2205_00715.Semigraph.algoReconstruct_adjMatrix_eq`: exact recovery of `G.edges`
  from `G.adjMatrix` for Berge-triangle-free semigraphs.
- `Papers.arxiv_2205_00715.Semigraph.eq_of_adjMatrix_eq_of_isBergeTriangleFree`,
  `Papers.arxiv_2205_00715.Semigraph.reconstructBergeTriangleFreeSemigraph`,
  `Papers.arxiv_2205_00715.Semigraph.reconstructSemigraph`: uniqueness and constructive
  realization.
- `Papers.arxiv_2205_00715.nonIsoCospectralMatrix_counterexample`: connected 7-vertex
  non-isomorphic semigraphs with identical adjacency matrices.

## Source correspondence

- Section 2.2 Algorithm (pp. 9–10, lines 484–510): `Semigraph.IsDiamondFree`,
  `Semigraph.IsBergeTriangleFree`, `Semigraph.algoReconstruct_adjMatrix_eq`,
  `Semigraph.eq_of_adjMatrix_eq_of_isBergeTriangleFree`,
  `Semigraph.reconstructBergeTriangleFreeSemigraph`, `Semigraph.reconstructSemigraph`,
  `nonIsoCospectralMatrix_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for details of the Section 2.2 uniqueness discrepancy
(`nonIsoCospectralMatrix_counterexample` on `Fin 7`, complementing
`nonUniqueSemigraph_counterexample` on `Fin 4` in `Papers/arxiv_2205_00715/SemigraphExamples.lean`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_00715

namespace Semigraph

variable {V : Type*}

private lemma eq_pairEdge_of_mem {e : SemigraphEdge V} (hl2 : e.length = 2) {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) :
    e = SemigraphEdge.pairEdge u v huv := by
  obtain ⟨l, hn, hl, rfl⟩ := e.exists_rep
  rw [SemigraphEdge.length_mkEdge] at hl2
  obtain ⟨a, b, rfl⟩ : ∃ a b : V, l = [a, b] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl2
    exact ⟨a, b, rfl⟩
  simp only [SemigraphEdge.mem_mkEdge, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rw [SemigraphEdge.pairEdge_def, SemigraphEdge.mkEdge_eq_iff]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (huv rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (huv rfl)

private lemma dist_eq_of_adjMatrix_eq_natCast {G : Semigraph V} {e : SemigraphEdge V}
    (he : e ∈ G.edges) {u v : V} (hu : u ∈ e) (hv : v ∈ e) {d : ℕ} (hd2 : 2 ≤ d)
    (hA : G.adjMatrix u v = (d : ℝ)) : e.dist u v = d := by
  classical
  have huv : u ≠ v := fun h ↦ by
    subst h; rw [G.adjMatrix_self] at hA
    have : 0 = d := by exact_mod_cast hA
    omega
  rw [G.adjMatrix_of_mem_edge he hu hv huv] at hA
  split_ifs at hA
  · exfalso
    have : 4 * d = 1 := by exact_mod_cast (by linarith : 4 * (d : ℝ) = 1)
    omega
  · exfalso
    have : 2 * d = 1 := by exact_mod_cast (by linarith : 2 * (d : ℝ) = 1)
    omega
  · exact_mod_cast hA

private lemma matrixEdgeTemplate_apply_ne_zero {A : Matrix V V ℝ} {r : ℕ} {f : Fin r ↪ V}
    {isQ : Bool} {μ₁ μ₂ : ℝ} (ht : MatrixEdgeTemplate A f isQ μ₁ μ₂) {i j : Fin r}
    (hij : i ≠ j) : A (f i) (f j) ≠ 0 := by
  cases isQ
  · rw [MatrixEdgeTemplate_def] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨_, hμ₁, hμ₂, _, hval⟩ := ht
    rw [hval i j]
    simp only [hij, ↓reduceIte]
    split_ifs
    · norm_num
    · norm_num
    · rcases hμ₁ with rfl | rfl <;> norm_num
    · rcases hμ₂ with rfl | rfl <;> norm_num
    · have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      exact Nat.cast_ne_zero.mpr (by omega)
  · rw [MatrixEdgeTemplate_def] at ht
    simp only [↓reduceIte] at ht
    rw [ht.2 i j]; simp only [hij, ↓reduceIte]; norm_num

/-- A semigraph `G` is diamond-free if no distance-2 pair `u, w` inside an edge `e ∈ G.edges` of
length `≥ 3` is also joined by an external 2-step skeleton walk `u - x - w` (`x ∉ e`). -/
def IsDiamondFree (G : Semigraph V) : Prop :=
  ∀ e ∈ G.edges, 3 ≤ e.length →
    ∀ u ∈ e, ∀ w ∈ e, e.dist u w = 2 →
      ¬ ∃ x : V, x ∉ e ∧ G.ConsecAdj u x ∧ G.ConsecAdj x w

theorem IsDiamondFree_def (G : Semigraph V) :
    G.IsDiamondFree =
      (∀ e ∈ G.edges, 3 ≤ e.length →
        ∀ u ∈ e, ∀ w ∈ e, e.dist u w = 2 →
          ¬ ∃ x : V, x ∉ e ∧ G.ConsecAdj u x ∧ G.ConsecAdj x w) := by rfl

@[grind =]
theorem isDiamondFree_iff {G : Semigraph V} :
    G.IsDiamondFree ↔
      ∀ e ∈ G.edges, 3 ≤ e.length →
        ∀ u ∈ e, ∀ w ∈ e, e.dist u w = 2 →
          ¬ ∃ x : V, x ∉ e ∧ G.ConsecAdj u x ∧ G.ConsecAdj x w := by rfl

/-- A semigraph `G` is Berge-triangle-free if it contains no three pairwise distinct edges
`e₁, e₂, e₃ ∈ G.edges` intersecting at three pairwise distinct vertices `x, y, z`. -/
def IsBergeTriangleFree (G : Semigraph V) : Prop :=
  ¬ ∃ (e₁ e₂ e₃ : SemigraphEdge V) (x y z : V),
    e₁ ∈ G.edges ∧ e₂ ∈ G.edges ∧ e₃ ∈ G.edges ∧
    e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
    x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    x ∈ e₁ ∧ x ∈ e₂ ∧ y ∈ e₂ ∧ y ∈ e₃ ∧ z ∈ e₃ ∧ z ∈ e₁

theorem IsBergeTriangleFree_def (G : Semigraph V) :
    G.IsBergeTriangleFree =
      ¬ ∃ (e₁ e₂ e₃ : SemigraphEdge V) (x y z : V),
        e₁ ∈ G.edges ∧ e₂ ∈ G.edges ∧ e₃ ∈ G.edges ∧
        e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        x ∈ e₁ ∧ x ∈ e₂ ∧ y ∈ e₂ ∧ y ∈ e₃ ∧ z ∈ e₃ ∧ z ∈ e₁ := by rfl

@[grind =]
theorem isBergeTriangleFree_iff {G : Semigraph V} :
    G.IsBergeTriangleFree ↔
      ¬ ∃ (e₁ e₂ e₃ : SemigraphEdge V) (x y z : V),
        e₁ ∈ G.edges ∧ e₂ ∈ G.edges ∧ e₃ ∈ G.edges ∧
        e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        x ∈ e₁ ∧ x ∈ e₂ ∧ y ∈ e₂ ∧ y ∈ e₃ ∧ z ∈ e₃ ∧ z ∈ e₁ := by rfl

/-- In a Berge-triangle-free semigraph `G`, any vertex `x` adjacent in `G` to two distinct vertices
`u ≠ w` of an edge `e ∈ G.edges` must itself belong to `e`. -/
theorem IsBergeTriangleFree.mem_of_adj_of_adj {G : Semigraph V}
    (hG : G.IsBergeTriangleFree) {e : SemigraphEdge V} (he : e ∈ G.edges)
    {u w x : V} (hu : u ∈ e) (hw : w ∈ e) (huw : u ≠ w)
    (hxu : G.Adj x u) (hxw : G.Adj x w) : x ∈ e := by
  by_contra hx
  obtain ⟨_, e₁, he₁, hxe₁, hue₁⟩ := hxu
  obtain ⟨_, e₂, he₂, hxe₂, hwe₂⟩ := hxw
  have he₁_ne : e₁ ≠ e := fun h ↦ hx (h ▸ hxe₁)
  have he₂_ne : e₂ ≠ e := fun h ↦ hx (h ▸ hxe₂)
  have he₁₂ : e₁ ≠ e₂ := fun h ↦
    he₁_ne (G.eq_of_mem_edges_of_mem_of_mem he₁ he huw hue₁ (h ▸ hwe₂) hu hw)
  exact hG ⟨e, e₁, e₂, u, x, w, he, he₁, he₂, he₁_ne.symm, he₁₂, he₂_ne.symm,
    fun h ↦ hx (h ▸ hu), fun h ↦ hx (h ▸ hw), huw, hu, hue₁, hxe₁, hxe₂, hwe₂, hw⟩

/-- Every Berge-triangle-free semigraph is diamond-free. -/
theorem IsBergeTriangleFree.isDiamondFree {G : Semigraph V}
    (hG : G.IsBergeTriangleFree) : G.IsDiamondFree := by
  intro e he _ u hu w hw hd ⟨x, hx, hux, hxw⟩
  have huw : u ≠ w := SemigraphEdge.ne_of_dist_pos (by rw [hd]; exact Nat.zero_lt_two)
  exact hx (hG.mem_of_adj_of_adj he hu hw huw hux.adj.symm hxw.adj)

/-- Every star-like semigraph whose edges all share a common center vertex `c` is
Berge-triangle-free. -/
theorem isBergeTriangleFree_of_common_vertex {G : Semigraph V} {c : V}
    (hc : ∀ e ∈ G.edges, c ∈ e) : G.IsBergeTriangleFree := by
  rintro ⟨e₁, e₂, e₃, x, y, _, he₁, he₂, he₃, h12, h23, _, hxy, _, _, hx1, hx2, hy2, hy3, _, _⟩
  exact hxy ((G.inter_subsingleton he₁ he₂ h12 ⟨hx1, hx2⟩ ⟨hc e₁ he₁, hc e₂ he₂⟩).trans
    (G.inter_subsingleton he₂ he₃ h23 ⟨hy2, hy3⟩ ⟨hc e₂ he₂, hc e₃ he₃⟩).symm)

/-- Under `IsBergeTriangleFree`, the half-edge progression condition `G.adjMatrix v j = 1 / 2`,
`G.adjMatrix v k = 2`, `G.adjMatrix j k ∈ {1, 1 / 2}` implies `G.IsMiddleEndVertex v`.
(Without `IsBergeTriangleFree`, the 5-vertex Berge-triangle semigraph with edges `(0, 1)`,
`(0, 3, 2)`, `(4, 1, 2)` satisfies `a_{01} = 1 / 2`, `a_{02} = 2`, `a_{12} = 1` with `0` pure
end.) -/
theorem isMiddleEndVertex_of_half_and_two {G : Semigraph V}
    (hG : G.IsBergeTriangleFree) {v j k : V} (hj : G.adjMatrix v j = 1 / 2)
    (hk : G.adjMatrix v k = 2) (hjk : G.adjMatrix j k = 1 ∨ G.adjMatrix j k = 1 / 2) :
    G.IsMiddleEndVertex v := by
  classical
  obtain ⟨hvk, e, he, hve, hke⟩ :=
    (G.adjMatrix_pos_iff_adj v k).mp (by rw [hk]; norm_num)
  have hjv_adj : G.Adj j v :=
    ((G.adjMatrix_pos_iff_adj v j).mp (by rw [hj]; norm_num)).symm
  have hjk_con : G.ConsecAdj j k :=
    (G.consecAdj_iff_adjMatrix j k).mpr (hjk.elim Or.inl fun h ↦ Or.inr (Or.inl h))
  have hje : j ∈ e := hG.mem_of_adj_of_adj he hve hke hvk hjv_adj hjk_con.adj
  have hd_vk : e.dist v k = 2 :=
    dist_eq_of_adjMatrix_eq_natCast he hve hke (by omega) (by simpa using hk)
  have hd_jk : e.dist j k = 1 := by
    obtain ⟨e', he', hd'⟩ := hjk_con
    have hjk_ne : j ≠ k := SemigraphEdge.ne_of_dist_pos (hd' ▸ Nat.one_pos)
    have heq := G.eq_of_mem_edges_of_mem_of_mem he' he hjk_ne
      (SemigraphEdge.mem_left_of_dist_pos (hd' ▸ Nat.one_pos))
      (SemigraphEdge.mem_right_of_dist_pos (hd' ▸ Nat.one_pos)) hje hke
    rwa [heq] at hd'
  have hph : G.IsPartialHalfEdgeOf e v j := by
    rw [G.adjMatrix_of_mem_edge he hve hje hjv_adj.ne.symm] at hj
    split_ifs at hj with _ hp
    · norm_num at hj
    · exact hp
    · have : 2 * e.dist v j = 1 := by exact_mod_cast (by linarith : 2 * (e.dist v j : ℝ) = 1)
      omega
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  obtain ⟨iv, rfl⟩ := hf.mem_iff.mp hve
  obtain ⟨ij, rfl⟩ := hf.mem_iff.mp hje
  obtain ⟨ik, rfl⟩ := hf.mem_iff.mp hke
  have d1 : Int.natAbs ((iv : ℤ) - (ik : ℤ)) = 2 := hf.dist_eq iv ik ▸ hd_vk
  have d2 : Int.natAbs ((ij : ℤ) - (ik : ℤ)) = 1 := hf.dist_eq ij ik ▸ hd_jk
  have d3 : Int.natAbs ((iv : ℤ) - (ij : ℤ)) = 1 := hf.dist_eq iv ij ▸ hph.2.1
  have hj_mid : e.IsMiddleVertex (f ij) := by
    rw [hf.isMiddleVertex_iff]; have := iv.2; have := ik.2; omega
  rcases hph.2.2 with ⟨_, hv_me⟩ | ⟨hj_end, _⟩
  · exact hv_me
  · exact False.elim (hj_end.not_isMiddleVertex hj_mid)

/-- Exact pure-matrix characterization of pure middle vertices in any Berge-triangle-free semigraph
`G`. -/
theorem isPureMiddleVertex_iff_adjMatrix_of_isBergeTriangleFree {G : Semigraph V}
    (hG : G.IsBergeTriangleFree) (v : V) :
    G.IsPureMiddleVertex v ↔
      (∃ j : V, G.adjMatrix v j ≠ 0) ∧
      (∀ j : V, G.adjMatrix v j ≠ 1 / 4) ∧
      ∀ j : V, G.adjMatrix v j = 1 ∨ G.adjMatrix v j = 1 / 2 →
        ∃ k : V, G.adjMatrix k j = 2 ∧
          (G.adjMatrix k v = 1 ∨ G.adjMatrix k v = 1 / 2) := by
  classical
  constructor
  · intro hv
    obtain ⟨hne, hall⟩ := G.isPureMiddleVertex_matrix_forward hv
    exact ⟨hne, fun j hq ↦ G.isPureMiddleVertex_not_isMiddleEndVertex v hv
      (G.isMiddleEndVertex_of_adjMatrix_eq_quarter hq), hall⟩
  · rintro ⟨⟨u₀, hu₀⟩, hno4, hall⟩
    obtain ⟨_, e₀, he₀, hv₀, _⟩ := (G.adjMatrix_ne_zero_iff_adj v u₀).mp hu₀
    refine ⟨⟨e₀, he₀, hv₀⟩, fun e he hve ↦ ?_⟩
    obtain ⟨f, hf⟩ := e.exists_hasOrder
    obtain ⟨iv, rfl⟩ := hf.mem_iff.mp hve
    have hr2 : 2 ≤ e.length := e.two_le_length
    let ij : Fin e.length := if iv.1 = 0 then ⟨1, by omega⟩ else ⟨iv.1 - 1, by omega⟩
    have hij_val : ij.1 = if iv.1 = 0 then 1 else iv.1 - 1 := by dsimp [ij]; split_ifs <;> rfl
    have hd_vj : e.dist (f iv) (f ij) = 1 := by rw [hf.dist_eq, hij_val]; split_ifs <;> omega
    have hcon_vj : G.ConsecAdj (f iv) (f ij) := ⟨e, he, hd_vj⟩
    have hj_or : G.adjMatrix (f iv) (f ij) = 1 ∨ G.adjMatrix (f iv) (f ij) = 1 / 2 :=
      ((G.consecAdj_iff_adjMatrix _ _).mp hcon_vj).elim Or.inl
        (fun h ↦ h.elim Or.inr fun h4 ↦ False.elim (hno4 _ h4))
    obtain ⟨k, hk2, hkv⟩ := hall (f ij) hj_or
    have hkv_con : G.ConsecAdj k (f iv) :=
      (G.consecAdj_iff_adjMatrix k (f iv)).mpr (hkv.elim Or.inl fun h ↦ Or.inr (Or.inl h))
    have hkj_adj : G.Adj k (f ij) :=
      (G.adjMatrix_pos_iff_adj k (f ij)).mp (by rw [hk2]; norm_num)
    have hje : f ij ∈ e := hf.mem_iff.mpr ⟨ij, rfl⟩
    have hke : k ∈ e :=
      hG.mem_of_adj_of_adj he hve hje (ConsecAdj.ne hcon_vj) hkv_con.adj hkj_adj
    have hd_kj : e.dist k (f ij) = 2 :=
      dist_eq_of_adjMatrix_eq_natCast he hke hje (by omega) (by simpa using hk2)
    have hd_kv : e.dist k (f iv) = 1 := by
      obtain ⟨e', he', hd'⟩ := hkv_con
      have hkv_ne : k ≠ f iv := SemigraphEdge.ne_of_dist_pos (hd' ▸ Nat.one_pos)
      have heq := G.eq_of_mem_edges_of_mem_of_mem he' he hkv_ne
        (SemigraphEdge.mem_left_of_dist_pos (hd' ▸ Nat.one_pos))
        (SemigraphEdge.mem_right_of_dist_pos (hd' ▸ Nat.one_pos)) hke hve
      rwa [heq] at hd'
    obtain ⟨ik, rfl⟩ := hf.mem_iff.mp hke
    have d1 : Int.natAbs ((ik : ℤ) - (ij : ℤ)) = 2 := hf.dist_eq ik ij ▸ hd_kj
    have d2 : Int.natAbs ((ik : ℤ) - (iv : ℤ)) = 1 := hf.dist_eq ik iv ▸ hd_kv
    rw [hf.isMiddleVertex_iff]
    have hik_lt := ik.2; have hij_lt := ij.2; have hiv_lt := iv.2
    split_ifs at hij_val with hiv0 <;> omega

/-- Explicit matrix-only edge reconstruction theorem: for every Berge-triangle-free semigraph `G`,
`algoReconstruct G.adjMatrix` recovers `G.edges` exactly. -/
theorem algoReconstruct_adjMatrix_eq {G : Semigraph V} (hG : G.IsBergeTriangleFree) :
    algoReconstruct G.adjMatrix = G.edges := by
  classical
  ext e'
  rw [algoReconstruct_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨r, f, isQ, μ₁, μ₂, hf, htemp⟩, hmax⟩
    have hr : 2 ≤ r := hf.two_le
    let i0 : Fin r := ⟨0, by omega⟩
    let ilast : Fin r := ⟨r - 1, by omega⟩
    have hi0_ne : i0 ≠ ilast := fun h ↦ by
      have := congrArg Fin.val h; simp only [i0, ilast] at this; omega
    obtain ⟨huw, e, he, hu_e, hw_e⟩ :=
      (G.adjMatrix_ne_zero_iff_adj _ _).mp (matrixEdgeTemplate_apply_ne_zero htemp hi0_ne)
    have hsub : ∀ v ∈ e', v ∈ e := by
      intro v hv
      obtain ⟨i, rfl⟩ := hf.mem_iff.mp hv
      by_cases hi0 : i = i0
      · exact hi0 ▸ hu_e
      by_cases hil : i = ilast
      · exact hil ▸ hw_e
      exact hG.mem_of_adj_of_adj he hu_e hw_e huw
        ((G.adjMatrix_ne_zero_iff_adj _ _).mp (matrixEdgeTemplate_apply_ne_zero htemp hi0))
        ((G.adjMatrix_ne_zero_iff_adj _ _).mp (matrixEdgeTemplate_apply_ne_zero htemp hil))
    have hsup : ∀ x ∈ e, x ∈ e' := by
      intro x hx_e
      by_contra hx_not
      exact hmax ⟨x, hx_not, fun v hv ↦ (G.adjMatrix_ne_zero_iff_adj x v).mpr
        ⟨fun h ↦ hx_not (h ▸ hv), e, he, hx_e, hsub v hv⟩⟩
    have heq_vert : e'.vertSet = e.vertSet := by
      ext x; simp only [SemigraphEdge.mem_vertSet]; exact ⟨hsub x, hsup x⟩
    have hlen_eq : e.length = r := by
      rw [← e.ncard_vertSet_eq_length, ← heq_vert, e'.ncard_vertSet_eq_length, hf.length_eq]
    obtain ⟨l, hn, hl, he_rep⟩ := e.exists_rep
    have hl_eq : l.length = r := by simpa [he_rep] using hlen_eq
    let g : Fin r ↪ V :=
      ⟨fun i ↦ l[i.1]'(hl_eq ▸ i.2), fun i j hij ↦ Fin.ext ((hn.getElem_inj_iff).mp hij)⟩
    have hlist : l = List.ofFn g :=
      List.ext_getElem (by simp [hl_eq]) fun i hi₁ _ ↦ by rw [List.getElem_ofFn]; rfl
    have hg : e.HasOrder g :=
      SemigraphEdge.hasOrder_iff.mpr ⟨hr, he_rep.trans (by simp only [hlist])⟩
    by_cases hr2 : r = 2
    · have he'_pair : e' = SemigraphEdge.pairEdge (f i0) (f ilast) huw :=
        eq_pairEdge_of_mem (hf.length_eq.trans hr2) (hf.mem_iff.mpr ⟨i0, rfl⟩)
          (hf.mem_iff.mpr ⟨ilast, rfl⟩) huw
      have he_pair : e = SemigraphEdge.pairEdge (f i0) (f ilast) huw :=
        eq_pairEdge_of_mem (hlen_eq.trans hr2) hu_e hw_e huw
      exact (he'_pair.trans he_pair.symm) ▸ he
    · have hr3 : 3 ≤ r := by omega
      have hisQ : isQ = false := by
        cases isQ
        · rfl
        · simp only [MatrixEdgeTemplate_def, ↓reduceIte] at htemp; omega
      subst hisQ
      simp only [MatrixEdgeTemplate_def, Bool.false_eq_true, ↓reduceIte] at htemp
      have hval := htemp.2.2.2.2
      have hA_end : G.adjMatrix (f i0) (f ilast) = ((r - 1 : ℕ) : ℝ) := by
        rw [hval i0 ilast]
        have h1 : ¬ ((i0.1 = 0 ∧ ilast.1 = 1) ∨ (i0.1 = 1 ∧ ilast.1 = 0)) := by
          simp only [i0, ilast]; omega
        have h2 : ¬ ((i0.1 = r - 1 ∧ ilast.1 = r - 2) ∨ (i0.1 = r - 2 ∧ ilast.1 = r - 1)) := by
          simp only [i0, ilast]; omega
        simp only [hi0_ne, hr2, h1, h2, ↓reduceIte]
        exact congrArg Nat.cast (by simp only [i0, ilast]; omega :
          Int.natAbs ((i0.1 : ℤ) - (ilast.1 : ℤ)) = r - 1)
      obtain ⟨p₀, hp₀⟩ := hg.mem_iff.mp hu_e
      obtain ⟨q₀, hq₀⟩ := hg.mem_iff.mp hw_e
      have hpq_ends : (p₀.1 = 0 ∧ q₀.1 = r - 1) ∨ (p₀.1 = r - 1 ∧ q₀.1 = 0) := by
        have hd_end : e.dist (g p₀) (g q₀) = r - 1 :=
          dist_eq_of_adjMatrix_eq_natCast he (hp₀.symm ▸ hu_e) (hq₀.symm ▸ hw_e) (by omega)
            (by rw [hp₀, hq₀]; exact hA_end)
        rw [hg.dist_eq] at hd_end
        have := p₀.2; have := q₀.2; omega
      let g' : Fin r ↪ V := if p₀.1 = 0 then g else Fin.revPerm.toEmbedding.trans g
      have hg' : e.HasOrder g' := by dsimp only [g']; split_ifs; exacts [hg, hg.rev]
      have hg'_0 : g' i0 = f i0 := by
        dsimp only [g']
        rcases hpq_ends with ⟨hp0, _⟩ | ⟨hpl, _⟩
        · simp only [hp0, ↓reduceIte]
          exact (congrArg g (Fin.ext hp0.symm)).trans hp₀
        · have hne0 : p₀.1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Fin.revPerm_apply]
          exact (congrArg g (Fin.ext (by simp only [Fin.val_rev, i0]; omega))).trans hp₀
      have hg'_last : g' ilast = f ilast := by
        dsimp only [g']
        rcases hpq_ends with ⟨hp0, hql⟩ | ⟨hpl, hq0⟩
        · simp only [hp0, ↓reduceIte]
          exact (congrArg g (Fin.ext hql.symm)).trans hq₀
        · have hne0 : p₀.1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Fin.revPerm_apply]
          exact (congrArg g (Fin.ext (by simp only [Fin.val_rev, ilast]; omega))).trans hq₀
      have hmid_eq : ∀ i : Fin r, 2 ≤ i.1 → i.1 ≤ r - 2 → g' i = f i := by
        intro i hi2 hir2
        have hAi : G.adjMatrix (f i0) (f i) = (i.1 : ℝ) := by
          rw [hval i0 i]
          have hne_i : i0 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
          have hc1 : ¬ ((i0.1 = 0 ∧ i.1 = 1) ∨ (i0.1 = 1 ∧ i.1 = 0)) := by simp [i0]; omega
          have hc2 : ¬ ((i0.1 = r - 1 ∧ i.1 = r - 2) ∨ (i0.1 = r - 2 ∧ i.1 = r - 1)) := by
            simp [i0]; omega
          simp only [hne_i, hr2, hc1, hc2, ↓reduceIte]
          exact congrArg Nat.cast (by simp [i0] : Int.natAbs ((i0.1 : ℤ) - (i.1 : ℤ)) = i.1)
        obtain ⟨p, hp⟩ := hg'.mem_iff.mp (hsub (f i) (hf.mem_iff.mpr ⟨i, rfl⟩))
        have hd_p : e.dist (g' i0) (g' p) = i.1 :=
          dist_eq_of_adjMatrix_eq_natCast he (hg'_0.symm ▸ hu_e) (hg'.mem_iff.mpr ⟨p, rfl⟩) hi2
            (by rw [hg'_0, hp]; exact hAi)
        rw [hg'.dist_eq] at hd_p
        have hpi : p = i := Fin.ext (by simp only [i0] at hd_p; omega)
        rw [← hpi, hp, hpi]
      have h1_eq : g' ⟨1, by omega⟩ = f ⟨1, by omega⟩ := by
        let i1 : Fin r := ⟨1, by omega⟩
        obtain ⟨p, hp⟩ := hg'.mem_iff.mp (hsub (f i1) (hf.mem_iff.mpr ⟨i1, rfl⟩))
        have hp1 : p = i1 := by
          by_contra hne1
          have hp_val_ne : p.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
          by_cases hp0 : p.1 = 0
          · have hpeq : p = i0 := Fin.ext hp0
            exact hp_val_ne (hpeq ▸ congrArg Fin.val (f.injective (hg'_0.symm.trans (hpeq ▸ hp))))
          by_cases hpl : p.1 = r - 1
          · have hpeq : p = ilast := Fin.ext hpl
            exact hp_val_ne (hpeq ▸ congrArg Fin.val
              (f.injective (hg'_last.symm.trans (hpeq ▸ hp))))
          have hfp : g' p = f p := hmid_eq p (by have := p.2; omega) (by have := p.2; omega)
          exact hne1 (f.injective (hfp.symm.trans hp))
        change g' i1 = f i1
        rw [← hp1, hp, hp1]
      have hfg : f = g' := by
        ext i
        by_cases hi0 : i.1 = 0
        · exact (congrArg f (Fin.ext hi0)).trans
            (hg'_0.symm.trans (congrArg g' (Fin.ext hi0).symm))
        by_cases hi1 : i.1 = 1
        · exact (congrArg f (Fin.ext hi1)).trans
            (h1_eq.symm.trans (congrArg g' (Fin.ext hi1).symm))
        by_cases hil : i.1 = r - 1
        · exact (congrArg f (Fin.ext hil)).trans
            (hg'_last.symm.trans (congrArg g' (Fin.ext hil).symm))
        exact (hmid_eq i (by have := i.2; omega) (by have := i.2; omega)).symm
      obtain ⟨_, he'⟩ := SemigraphEdge.hasOrder_iff.mp hf
      obtain ⟨_, he_g'⟩ := SemigraphEdge.hasOrder_iff.mp hg'
      have he_eq : e' = e := he'.trans (hfg ▸ he_g'.symm)
      exact he_eq ▸ he
  · intro he
    obtain ⟨f, hf⟩ := e'.exists_hasOrder
    refine ⟨⟨e'.length, f, _, _, _, hf, G.adjMatrix_matrixEdgeTemplate he hf⟩, ?_⟩
    rintro ⟨x, hx_not, hx_all⟩
    obtain ⟨u, w, huw, hiff⟩ := e'.exists_two_endVertices
    have hu : u ∈ e' := ((hiff u).mpr (Or.inl rfl)).mem
    have hw : w ∈ e' := ((hiff w).mpr (Or.inr rfl)).mem
    exact hx_not (hG.mem_of_adj_of_adj he hu hw huw
      ((G.adjMatrix_ne_zero_iff_adj x u).mp (hx_all u hu))
      ((G.adjMatrix_ne_zero_iff_adj x w).mp (hx_all w hw)))

/-- Sharp uniqueness theorem for Berge-triangle-free semigraphs: any two Berge-triangle-free
semigraphs on `V` having the same adjacency matrix are equal. -/
theorem eq_of_adjMatrix_eq_of_isBergeTriangleFree {G₁ G₂ : Semigraph V}
    (h₁ : G₁.IsBergeTriangleFree) (h₂ : G₂.IsBergeTriangleFree)
    (hA : G₁.adjMatrix = G₂.adjMatrix) : G₁ = G₂ := by
  ext1
  rw [← G₁.algoReconstruct_adjMatrix_eq h₁, hA, G₂.algoReconstruct_adjMatrix_eq h₂]

/-- Constructive semigraph reconstruction directly from `algoReconstruct A` (zero `Classical.choose`
in the edge set) for any matrix `A` realized by a Berge-triangle-free semigraph. -/
def reconstructBergeTriangleFreeSemigraph (A : Matrix V V ℝ)
    (hA : ∃ G : Semigraph V, G.IsBergeTriangleFree ∧ G.adjMatrix = A) : Semigraph V where
  edges := algoReconstruct A
  inter_subsingleton := by
    obtain ⟨G, hG, rfl⟩ := hA
    rw [G.algoReconstruct_adjMatrix_eq hG]
    exact G.inter_subsingleton

theorem reconstructBergeTriangleFreeSemigraph_edges (A : Matrix V V ℝ)
    (hA : ∃ G : Semigraph V, G.IsBergeTriangleFree ∧ G.adjMatrix = A) :
    (reconstructBergeTriangleFreeSemigraph A hA).edges = algoReconstruct A := by rfl

theorem reconstructBergeTriangleFreeSemigraph_spec (A : Matrix V V ℝ)
    (hA : ∃ G : Semigraph V, G.IsBergeTriangleFree ∧ G.adjMatrix = A) :
    (reconstructBergeTriangleFreeSemigraph A hA).IsBergeTriangleFree ∧
      (reconstructBergeTriangleFreeSemigraph A hA).adjMatrix = A ∧
      ∀ G : Semigraph V, G.IsBergeTriangleFree → G.adjMatrix = A →
        G = reconstructBergeTriangleFreeSemigraph A hA := by
  have ⟨G₀, hG₀, hA₀⟩ := hA
  have heq : reconstructBergeTriangleFreeSemigraph A hA = G₀ := by
    ext1
    change algoReconstruct A = G₀.edges
    rw [← hA₀, G₀.algoReconstruct_adjMatrix_eq hG₀]
  rw [heq]
  exact ⟨hG₀, hA₀, fun G hG hGA ↦
    eq_of_adjMatrix_eq_of_isBergeTriangleFree hG hG₀ (hGA.trans hA₀.symm)⟩

/-- Witness semigraph realizing any semigraphical matrix `A`, selecting a realization guaranteed by
`IsSemigraphical A`. -/
noncomputable def reconstructSemigraph (A : Matrix V V ℝ) (hA : IsSemigraphical A) :
    Semigraph V :=
  Classical.choose hA

theorem reconstructSemigraph_adjMatrix (A : Matrix V V ℝ) (hA : IsSemigraphical A) :
    (reconstructSemigraph A hA).adjMatrix = A :=
  Classical.choose_spec hA

/-- Semigraph isomorphisms preserve pure middle vertices. -/
theorem Iso.isPureMiddleVertex_map_iff {W : Type*} {G : Semigraph V} {H : Semigraph W}
    (φ : G.Iso H) (v : V) :
    H.IsPureMiddleVertex (φ.toEquiv v) ↔ G.IsPureMiddleVertex v := by
  constructor
  · rintro ⟨⟨e, he, hv⟩, hall⟩
    refine ⟨⟨e.map φ.toEquiv.symm.toEmbedding, (φ.symm.mem_edges_iff e).mpr he,
      by simpa using (SemigraphEdge.mem_map_apply (f := φ.toEquiv.symm.toEmbedding) (e := e)
        (v := φ.toEquiv v)).mpr hv⟩, fun e' he' hv' ↦ ?_⟩
    exact (SemigraphEdge.isMiddleVertex_map_apply φ.toEquiv.toEmbedding e' v).mp
      (hall (e'.map φ.toEquiv.toEmbedding) ((φ.mem_edges_iff e').mpr he')
        ((SemigraphEdge.mem_map_apply (f := φ.toEquiv.toEmbedding)).mpr hv'))
  · rintro ⟨⟨e, he, hv⟩, hall⟩
    refine ⟨⟨e.map φ.toEquiv.toEmbedding, (φ.mem_edges_iff e).mpr he,
        (SemigraphEdge.mem_map_apply (f := φ.toEquiv.toEmbedding)).mpr hv⟩, fun e' he' hv' ↦ ?_⟩
    have hsymm_v : φ.symm.toEquiv (φ.toEquiv v) = v := φ.toEquiv.symm_apply_apply v
    have hv'' : v ∈ e'.map φ.symm.toEquiv.toEmbedding := by
      rw [← hsymm_v]
      exact (SemigraphEdge.mem_map_apply (f := φ.symm.toEquiv.toEmbedding)
        (e := e') (v := φ.toEquiv v)).mpr hv'
    have h1 : (e'.map φ.symm.toEquiv.toEmbedding).IsMiddleVertex
        (φ.symm.toEquiv.toEmbedding (φ.toEquiv v)) := by
      have hmid := hall _ ((φ.symm.mem_edges_iff e').mpr he') hv''
      rwa [← hsymm_v] at hmid
    exact (SemigraphEdge.isMiddleVertex_map_apply φ.symm.toEquiv.toEmbedding e' (φ.toEquiv v)).mp h1

end Semigraph

/-! ### 4. Connected Non-Isomorphic Semigraphs with Identical Adjacency Matrix -/

private lemma subsingleton_inter_fin7 {e₁ e₂ : SemigraphEdge (Fin 7)}
    {l₁ l₂ : List (Fin 7)} {hn₁ : l₁.Nodup} {hl₁ : 2 ≤ l₁.length}
    {hn₂ : l₂.Nodup} {hl₂ : 2 ≤ l₂.length}
    (he₁ : e₁ = SemigraphEdge.mkEdge l₁ hn₁ hl₁)
    (he₂ : e₂ = SemigraphEdge.mkEdge l₂ hn₂ hl₂)
    (hcard : (l₁.toFinset ∩ l₂.toFinset).card ≤ 1) :
    ({v : Fin 7 | v ∈ e₁ ∧ v ∈ e₂} : Set (Fin 7)).Subsingleton := by
  subst he₁; subst he₂
  intro u ⟨hu₁, hu₂⟩ v ⟨hv₁, hv₂⟩
  rw [SemigraphEdge.mem_mkEdge] at hu₁ hu₂ hv₁ hv₂
  exact Finset.card_le_one.mp hcard u
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hu₁, List.mem_toFinset.mpr hu₂⟩) v
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv₁, List.mem_toFinset.mpr hv₂⟩)

private def fullEdgeListDist (L : List (List (Fin 7))) (u v : Fin 7) : ℕ :=
  if u == v then 0
  else
    match L.find? (fun l ↦ u ∈ l && v ∈ l) with
    | none => 0
    | some l => Int.natAbs ((l.findIdx (· == u) : ℤ) - (l.findIdx (· == v) : ℤ))

private lemma adjMatrix_eq_fullEdgeListDist (G : Semigraph (Fin 7)) (L : List (List (Fin 7)))
    (hnd : ∀ l ∈ L, l.Nodup ∧ 2 ≤ l.length)
    (hedges : ∀ e : SemigraphEdge (Fin 7), e ∈ G.edges ↔
      ∃ l ∈ L, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2)
    (hnoME : ∀ x : Fin 7, ¬ G.IsMiddleEndVertex x) (u v : Fin 7) :
    G.adjMatrix u v = (fullEdgeListDist L u v : ℝ) := by
  classical
  by_cases huv : u = v
  · subst huv; simp [fullEdgeListDist]
  simp only [fullEdgeListDist, beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte]
  cases hfind : L.find? (fun l ↦ u ∈ l && v ∈ l) with
  | none =>
    have hnot : ¬ G.Adj u v := by
      rintro ⟨_, e, he, hu, hv⟩
      obtain ⟨l, hl, _, rfl⟩ := (hedges e).mp he
      have := List.find?_eq_none.mp hfind l hl
      rw [SemigraphEdge.mem_mkEdge] at hu hv; simp [hu, hv] at this
    rw [G.adjMatrix_eq_zero_of_not_adj hnot]; simp
  | some l =>
    have hl_mem : l ∈ L := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hu_l, hv_l⟩ := hp
    have h := hnd l hl_mem
    let e := SemigraphEdge.mkEdge l h.1 h.2
    have he : e ∈ G.edges := (hedges e).mpr ⟨l, hl_mem, h, rfl⟩
    have hu_e : u ∈ e := SemigraphEdge.mem_mkEdge.mpr hu_l
    have hv_e : v ∈ e := SemigraphEdge.mem_mkEdge.mpr hv_l
    have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ by
      obtain ⟨a, _, _, hiff⟩ := e.exists_two_endVertices
      exact hnoME a (hq.2.2 a ((hiff a).mpr (Or.inl rfl)))
    have hnp : ¬ G.IsPartialHalfEdgeOf e u v := fun hph ↦
      hph.2.2.elim (fun hm ↦ hnoME u hm.2) (fun hm ↦ hnoME v hm.2)
    rw [G.adjMatrix_of_mem_edge he hu_e hv_e huv]
    simp only [hnq, hnp, ↓reduceIte]
    let f : Fin l.length ↪ Fin 7 :=
      ⟨fun i ↦ l[i.1], fun i j hij ↦ Fin.ext ((h.1.getElem_inj_iff).mp hij)⟩
    have he_rep : e = SemigraphEdge.mkEdge l h.1 h.2 := rfl
    have hlist : l = List.ofFn f :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by rw [List.getElem_ofFn]; rfl
    have hf : e.HasOrder f :=
      SemigraphEdge.hasOrder_iff.mpr
        ⟨h.2, he_rep.trans (SemigraphEdge.mkEdge_eq_iff.mpr (Or.inl hlist))⟩
    have hu_lt : l.findIdx (· == u) < l.length :=
      List.findIdx_lt_length_of_exists ⟨u, hu_l, by simp⟩
    have hv_lt : l.findIdx (· == v) < l.length :=
      List.findIdx_lt_length_of_exists ⟨v, hv_l, by simp⟩
    have hu_f : f ⟨l.findIdx (· == u), hu_lt⟩ = u :=
      beq_iff_eq.mp (List.findIdx_getElem (w := hu_lt))
    have hv_f : f ⟨l.findIdx (· == v), hv_lt⟩ = v :=
      beq_iff_eq.mp (List.findIdx_getElem (w := hv_lt))
    have hd := hf.dist_eq ⟨l.findIdx (· == u), hu_lt⟩ ⟨l.findIdx (· == v), hv_lt⟩
    rw [hu_f, hv_f] at hd
    exact congrArg Nat.cast hd

/-- First connected 7-vertex semigraph with edges `(0,1,2)`, `(4,1,5)`, `(0,3)`, `(3,2)`, `(4,6)`,
`(6,5)` (having a single pure middle vertex `1`). -/
def nonIsoCospectralMatrix₁ : Semigraph (Fin 7) where
  edges :=
    { SemigraphEdge.tripleEdge 0 1 2 (by decide) (by decide) (by decide),
      SemigraphEdge.tripleEdge 4 1 5 (by decide) (by decide) (by decide),
      SemigraphEdge.pairEdge 0 3 (by decide),
      SemigraphEdge.pairEdge 3 2 (by decide),
      SemigraphEdge.pairEdge 4 6 (by decide),
      SemigraphEdge.pairEdge 6 5 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_fin7 rfl rfl (by decide)

/-- Second connected 7-vertex semigraph with edges `(0,3,2)`, `(4,6,5)`, `(0,1)`, `(1,2)`, `(4,1)`,
`(1,5)` (having two distinct pure middle vertices `3` and `6`). -/
def nonIsoCospectralMatrix₂ : Semigraph (Fin 7) where
  edges :=
    { SemigraphEdge.tripleEdge 0 3 2 (by decide) (by decide) (by decide),
      SemigraphEdge.tripleEdge 4 6 5 (by decide) (by decide) (by decide),
      SemigraphEdge.pairEdge 0 1 (by decide),
      SemigraphEdge.pairEdge 1 2 (by decide),
      SemigraphEdge.pairEdge 4 1 (by decide),
      SemigraphEdge.pairEdge 1 5 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_fin7 rfl rfl (by decide)

private def nonIsoLists₁ : List (List (Fin 7)) :=
  [[0, 1, 2], [4, 1, 5], [0, 3], [3, 2], [4, 6], [6, 5]]

private def nonIsoLists₂ : List (List (Fin 7)) :=
  [[0, 3, 2], [4, 6, 5], [0, 1], [1, 2], [4, 1], [1, 5]]

private lemma nonIso₁_hedges (e : SemigraphEdge (Fin 7)) :
    e ∈ nonIsoCospectralMatrix₁.edges ↔
      ∃ l ∈ nonIsoLists₁, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [nonIsoCospectralMatrix₁, nonIsoLists₁, Set.mem_insert_iff, Set.mem_singleton_iff,
    SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact ⟨_, by simp, ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma nonIso₂_hedges (e : SemigraphEdge (Fin 7)) :
    e ∈ nonIsoCospectralMatrix₂.edges ↔
      ∃ l ∈ nonIsoLists₂, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [nonIsoCospectralMatrix₂, nonIsoLists₂, Set.mem_insert_iff, Set.mem_singleton_iff,
    SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact ⟨_, by simp, ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma connected_of_spanning_star {G : Semigraph (Fin 7)}
    (h01 : G.ConsecAdj 0 1) (h21 : G.ConsecAdj 2 1) (h41 : G.ConsecAdj 4 1)
    (h51 : G.ConsecAdj 5 1) (h30 : G.ConsecAdj 3 0) (h64 : G.ConsecAdj 6 4) :
    G.Connected := by
  rw [G.connected_iff_skeleton_connected]
  have hreach : ∀ u : Fin 7, G.skeleton.Reachable u 1 := by
    intro u
    fin_cases u
    · exact (Semigraph.skeleton_adj.mpr h01).reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact (Semigraph.skeleton_adj.mpr h21).reachable
    · exact (Semigraph.skeleton_adj.mpr h30).reachable.trans
        (Semigraph.skeleton_adj.mpr h01).reachable
    · exact (Semigraph.skeleton_adj.mpr h41).reachable
    · exact (Semigraph.skeleton_adj.mpr h51).reachable
    · exact (Semigraph.skeleton_adj.mpr h64).reachable.trans
        (Semigraph.skeleton_adj.mpr h41).reachable
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

/-- Without `IsBergeTriangleFree`, even up to semigraph isomorphism `G.adjMatrix` does not uniquely
determine a connected semigraph: `nonIsoCospectralMatrix₁` and `nonIsoCospectralMatrix₂` are both
connected on `Fin 7` and have the exact same adjacency matrix, yet admit no semigraph isomorphism.
-/
theorem nonIsoCospectralMatrix_counterexample :
    nonIsoCospectralMatrix₁.Connected ∧
    nonIsoCospectralMatrix₂.Connected ∧
    nonIsoCospectralMatrix₁.adjMatrix = nonIsoCospectralMatrix₂.adjMatrix ∧
    IsEmpty (nonIsoCospectralMatrix₁.Iso nonIsoCospectralMatrix₂) := by
  let t012 := SemigraphEdge.tripleEdge (0 : Fin 7) 1 2 (by decide) (by decide) (by decide)
  let t415 := SemigraphEdge.tripleEdge (4 : Fin 7) 1 5 (by decide) (by decide) (by decide)
  let p03 := SemigraphEdge.pairEdge (0 : Fin 7) 3 (by decide)
  let p32 := SemigraphEdge.pairEdge (3 : Fin 7) 2 (by decide)
  let p46 := SemigraphEdge.pairEdge (4 : Fin 7) 6 (by decide)
  let p65 := SemigraphEdge.pairEdge (6 : Fin 7) 5 (by decide)
  have hconn₁ : nonIsoCospectralMatrix₁.Connected :=
    connected_of_spanning_star
      ⟨t012, by simp [nonIsoCospectralMatrix₁, t012], by simp [t012]⟩
      ⟨t012, by simp [nonIsoCospectralMatrix₁, t012], by simp [t012]⟩
      ⟨t415, by simp [nonIsoCospectralMatrix₁, t415], by simp [t415]⟩
      ⟨t415, by simp [nonIsoCospectralMatrix₁, t415], by simp [t415]⟩
      ⟨p03, by simp [nonIsoCospectralMatrix₁, p03], by simp [p03]⟩
      ⟨p46, by simp [nonIsoCospectralMatrix₁, p46], by simp [p46]⟩
  let t032 := SemigraphEdge.tripleEdge (0 : Fin 7) 3 2 (by decide) (by decide) (by decide)
  let t465 := SemigraphEdge.tripleEdge (4 : Fin 7) 6 5 (by decide) (by decide) (by decide)
  let p01 := SemigraphEdge.pairEdge (0 : Fin 7) 1 (by decide)
  let p12 := SemigraphEdge.pairEdge (1 : Fin 7) 2 (by decide)
  let p41 := SemigraphEdge.pairEdge (4 : Fin 7) 1 (by decide)
  let p15 := SemigraphEdge.pairEdge (1 : Fin 7) 5 (by decide)
  have hconn₂ : nonIsoCospectralMatrix₂.Connected :=
    connected_of_spanning_star
      ⟨p01, by simp [nonIsoCospectralMatrix₂, p01], by simp [p01]⟩
      ⟨p12, by simp [nonIsoCospectralMatrix₂, p12], by simp [p12]⟩
      ⟨p41, by simp [nonIsoCospectralMatrix₂, p41], by simp [p41]⟩
      ⟨p15, by simp [nonIsoCospectralMatrix₂, p15], by simp [p15]⟩
      ⟨t032, by simp [nonIsoCospectralMatrix₂, t032], by simp [t032]⟩
      ⟨t465, by simp [nonIsoCospectralMatrix₂, t465], by simp [t465]⟩
  have hnoME₁ : ∀ x : Fin 7, ¬ nonIsoCospectralMatrix₁.IsMiddleEndVertex x := by
    rintro x ⟨⟨e₁, he₁, hm₁⟩, ⟨e₂, he₂, hend₂⟩⟩
    have hx1 : x = 1 := by
      simp only [nonIsoCospectralMatrix₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he₁
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [SemigraphEdge.isMiddleVertex_tripleEdge,
          SemigraphEdge.not_isMiddleVertex_pairEdge] at hm₁ <;>
        exact hm₁
    subst hx1
    simp only [nonIsoCospectralMatrix₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he₂
    rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hend₂
  have hnoME₂ : ∀ x : Fin 7, ¬ nonIsoCospectralMatrix₂.IsMiddleEndVertex x := by
    rintro x ⟨⟨e₁, he₁, hm₁⟩, ⟨e₂, he₂, hend₂⟩⟩
    have hx36 : x = 3 ∨ x = 6 := by
      simp only [nonIsoCospectralMatrix₂, Set.mem_insert_iff, Set.mem_singleton_iff] at he₁
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [SemigraphEdge.isMiddleVertex_tripleEdge,
          SemigraphEdge.not_isMiddleVertex_pairEdge] at hm₁
      · exact Or.inl hm₁
      · exact Or.inr hm₁
    simp only [nonIsoCospectralMatrix₂, Set.mem_insert_iff, Set.mem_singleton_iff] at he₂
    rcases hx36 with rfl | rfl <;>
      (rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hend₂)
  have hdist_eq : ∀ i j : Fin 7, fullEdgeListDist nonIsoLists₁ i j =
      fullEdgeListDist nonIsoLists₂ i j := by
    have hall : ((List.finRange 7).all fun i ↦ (List.finRange 7).all fun j ↦
        fullEdgeListDist nonIsoLists₁ i j == fullEdgeListDist nonIsoLists₂ i j) = true := by
      decide
    exact fun i j ↦ beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hall i (List.mem_finRange i)) j (List.mem_finRange j))
  have hmat : nonIsoCospectralMatrix₁.adjMatrix = nonIsoCospectralMatrix₂.adjMatrix := by
    ext i j
    rw [adjMatrix_eq_fullEdgeListDist nonIsoCospectralMatrix₁ nonIsoLists₁ (by decide)
        nonIso₁_hedges hnoME₁,
      adjMatrix_eq_fullEdgeListDist nonIsoCospectralMatrix₂ nonIsoLists₂ (by decide)
        nonIso₂_hedges hnoME₂, hdist_eq i j]
  have hiso : IsEmpty (nonIsoCospectralMatrix₁.Iso nonIsoCospectralMatrix₂) := by
    refine ⟨fun φ ↦ ?_⟩
    have hpm3 : nonIsoCospectralMatrix₂.IsPureMiddleVertex 3 := by
      refine ⟨⟨t032, by simp [nonIsoCospectralMatrix₂, t032], by simp [t032]⟩, fun e he hv ↦ ?_⟩
      simp only [nonIsoCospectralMatrix₂, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hv ⊢
    have hpm6 : nonIsoCospectralMatrix₂.IsPureMiddleVertex 6 := by
      refine ⟨⟨t465, by simp [nonIsoCospectralMatrix₂, t465], by simp [t465]⟩, fun e he hv ↦ ?_⟩
      simp only [nonIsoCospectralMatrix₂, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hv ⊢
    have honly1 : ∀ v : Fin 7, nonIsoCospectralMatrix₁.IsPureMiddleVertex v → v = 1 := by
      intro v ⟨_, hall⟩
      fin_cases v
      · exact False.elim (SemigraphEdge.not_isMiddleVertex_pairEdge (by decide)
          (hall p03 (by simp [nonIsoCospectralMatrix₁, p03]) (by simp [p03])))
      · rfl
      · exact False.elim (SemigraphEdge.not_isMiddleVertex_pairEdge (by decide)
          (hall p32 (by simp [nonIsoCospectralMatrix₁, p32]) (by simp [p32])))
      · exact False.elim (SemigraphEdge.not_isMiddleVertex_pairEdge (by decide)
          (hall p03 (by simp [nonIsoCospectralMatrix₁, p03]) (by simp [p03])))
      · exact False.elim (SemigraphEdge.not_isMiddleVertex_pairEdge (by decide)
          (hall p46 (by simp [nonIsoCospectralMatrix₁, p46]) (by simp [p46])))
      · exact False.elim (SemigraphEdge.not_isMiddleVertex_pairEdge (by decide)
          (hall p65 (by simp [nonIsoCospectralMatrix₁, p65]) (by simp [p65])))
      · exact False.elim (SemigraphEdge.not_isMiddleVertex_pairEdge (by decide)
          (hall p46 (by simp [nonIsoCospectralMatrix₁, p46]) (by simp [p46])))
    have h3_eq : φ.symm.toEquiv 3 = 1 :=
      honly1 _ ((φ.symm.isPureMiddleVertex_map_iff 3).mpr hpm3)
    have h6_eq : φ.symm.toEquiv 6 = 1 :=
      honly1 _ ((φ.symm.isPureMiddleVertex_map_iff 6).mpr hpm6)
    exact absurd (φ.symm.toEquiv.injective (h3_eq.trans h6_eq.symm)) (by decide)
  exact ⟨hconn₁, hconn₂, hmat, hiso⟩

end Papers.arxiv_2205_00715
