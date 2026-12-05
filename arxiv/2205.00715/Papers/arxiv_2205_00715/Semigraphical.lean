module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.SemigraphMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2: Adjacency Matrix Properties, Matrix-Intrinsic Characterization, and Reconstruction

This module formalizes Section 2 of Pralhad M. Shinde, *Adjacency Spectra of Semigraphs*
(`arXiv:2205.00715`):

- **Section 2.1 Properties 1–6**: submatrix templates (`edgeSubmatrix_quarter_eq`,
  `edgeSubmatrix_pair_eq`, `edgeSubmatrix_ge_three_eq`), quarter-edge entry and count formulas
  (`prop_two`, `prop_three`), pure-matrix consecutive-adjacency and repaired pure-middle and
  middle-end characterizations (`consecAdj_iff_adjMatrix`, `isPureMiddleVertex_matrix_forward`,
  `isMiddleEndVertex_matrix_forward`, `isMiddleEndVertex_of_adjMatrix_eq_quarter`,
  `isMiddleEndVertex_of_half_and_two`, `prop_four_forward_repaired`, `prop_five_forward`), and the
  pure-end complement property (`prop_six`).
- **Theorem 2.1 (`thm:1`)**: both the general semigraph-indexed characterization `SemigraphicalCond`
  (`theorem_two_one`) and the matrix-intrinsic tuple-cover characterization
  `SemigraphicalTupleCover` (`isSemigraphical_iff_semigraphicalTupleCover`,
  `exists_noIsolated_adjMatrix_iff_semigraphicalTupleCover`) over finite vertex sets, including the
  entry-value bound `{0, 1/4, 1/2, 1, ..., n - 1}`, off-edge vanishing, and consistent middle-end
  endpoint weights.
- **Section 2.2 Reconstruction and Uniqueness**: explicit matrix-only edge extraction
  `algoReconstruct` recovering `G.edges` and proving uniqueness for all Berge-triangle-free
  semigraphs (`algoReconstruct_adjMatrix_eq`, `eq_of_adjMatrix_eq_of_isBergeTriangleFree`,
  `reconstructBergeTriangleFreeSemigraph`), general witness realization (`reconstructSemigraph`),
  and the 7-vertex connected non-isomorphic counterexample (`nonIsoCospectralMatrix₁`,
  `nonIsoCospectralMatrix₂`, `nonIsoCospectralMatrix_counterexample`) showing that without
  `IsBergeTriangleFree`, `adjMatrix` does not determine a connected semigraph even up to
  isomorphism.

## Main declarations

- `Papers.arxiv_2205_00715.IsSemigraphical`,
  `Papers.arxiv_2205_00715.MatrixEdgeTemplate`,
  `Papers.arxiv_2205_00715.SemigraphicalTupleCover`,
  `Papers.arxiv_2205_00715.isSemigraphical_iff_semigraphicalTupleCover`: semigraphicality and its
  matrix-intrinsic tuple-cover characterization.
- `Papers.arxiv_2205_00715.Semigraph.isPureMiddleVertex_matrix_forward`,
  `Papers.arxiv_2205_00715.Semigraph.isMiddleEndVertex_matrix_forward`: pure-matrix repaired
  vertex-type conditions.
- `Papers.arxiv_2205_00715.algoReconstruct`,
  `Papers.arxiv_2205_00715.Semigraph.IsBergeTriangleFree`,
  `Papers.arxiv_2205_00715.Semigraph.algoReconstruct_adjMatrix_eq`,
  `Papers.arxiv_2205_00715.Semigraph.eq_of_adjMatrix_eq_of_isBergeTriangleFree`: constructive
  edge extraction and sharp uniqueness theorem.

## Source correspondence

- Section 2.1 Properties 1–6 (pp. 7–8, lines 415–464): `edgeSubmatrix_quarter_eq`,
  `edgeSubmatrix_pair_eq`, `edgeSubmatrix_ge_three_eq`, `prop_two`, `prop_three`,
  `consecAdj_iff_adjMatrix`, `isPureMiddleVertex_matrix_forward`, `prop_four_forward_repaired`,
  `isMiddleEndVertex_matrix_forward`, `isMiddleEndVertex_of_adjMatrix_eq_quarter`,
  `isMiddleEndVertex_of_half_and_two`, `prop_five_forward`, `prop_six`.
- Section 2.1 `\label{thm:1}` (pp. 8–9, lines 470–482): `IsSemigraphical`, `MatrixEdgeTemplate`,
  `SemigraphicalTupleCover`, `isSemigraphical_iff_semigraphicalTupleCover`,
  `exists_noIsolated_adjMatrix_iff_semigraphicalTupleCover`, `SemigraphicalCond`,
  `theorem_two_one`.
- Section 2.2 Algorithm (pp. 9–10, lines 484–510): `IsDiamondFree`, `IsBergeTriangleFree`,
  `algoReconstruct`, `algoReconstruct_adjMatrix_eq`, `eq_of_adjMatrix_eq_of_isBergeTriangleFree`,
  `reconstructBergeTriangleFreeSemigraph`, `reconstructSemigraph`.

## Formalization Notes

See `README.md#formalization-notes` for full details of the discrepancies in Property 4,
Property 5, Theorem 2.1 (backward direction), and the Section 2 uniqueness claim
(`nonIsoCospectralMatrix_counterexample`, plus companion examples and counterexamples in
`Papers/arxiv_2205_00715/SemigraphExamples.lean`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_00715

section MatrixPredicates

variable {V : Type*}

/-- A matrix `A : Matrix V V ℝ` is semigraphical if it equals `G.adjMatrix` for some semigraph `G`
on `V`. -/
def IsSemigraphical (A : Matrix V V ℝ) : Prop :=
  ∃ G : Semigraph V, G.adjMatrix = A

theorem IsSemigraphical_def (A : Matrix V V ℝ) :
    IsSemigraphical A = ∃ G : Semigraph V, G.adjMatrix = A := by rfl

@[simp, grind =]
theorem isSemigraphical_iff {A : Matrix V V ℝ} :
    IsSemigraphical A ↔ ∃ G : Semigraph V, G.adjMatrix = A := by rfl

theorem isSemigraphical_adjMatrix (G : Semigraph V) : IsSemigraphical G.adjMatrix :=
  ⟨G, rfl⟩

/-- Matrix-intrinsic submatrix template for an ordered vertex tuple `f : Fin r ↪ V` with endpoint
weights `μ₁, μ₂ ∈ {1, 1 / 2}` (or quarter-edge off-diagonal weight `1 / 4` when `r = 2`). -/
def MatrixEdgeTemplate (A : Matrix V V ℝ) {r : ℕ} (f : Fin r ↪ V)
    (isQ : Bool) (μ₁ μ₂ : ℝ) : Prop :=
  if isQ then
    r = 2 ∧ ∀ i j : Fin r, A (f i) (f j) = if i = j then 0 else 1 / 4
  else
    2 ≤ r ∧ (μ₁ = 1 ∨ μ₁ = 1 / 2) ∧ (μ₂ = 1 ∨ μ₂ = 1 / 2) ∧
    (r = 2 → ¬ (μ₁ = 1 / 2 ∧ μ₂ = 1 / 2)) ∧
    ∀ i j : Fin r, A (f i) (f j) =
      if i = j then 0
      else if r = 2 then (if μ₁ = 1 / 2 ∨ μ₂ = 1 / 2 then 1 / 2 else 1)
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then μ₁
      else if (i.1 = r - 1 ∧ j.1 = r - 2) ∨ (i.1 = r - 2 ∧ j.1 = r - 1) then μ₂
      else (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)

theorem MatrixEdgeTemplate_def (A : Matrix V V ℝ) {r : ℕ} (f : Fin r ↪ V)
    (isQ : Bool) (μ₁ μ₂ : ℝ) :
    MatrixEdgeTemplate A f isQ μ₁ μ₂ =
      if isQ then
        r = 2 ∧ ∀ i j : Fin r, A (f i) (f j) = if i = j then 0 else 1 / 4
      else
        2 ≤ r ∧ (μ₁ = 1 ∨ μ₁ = 1 / 2) ∧ (μ₂ = 1 ∨ μ₂ = 1 / 2) ∧
        (r = 2 → ¬ (μ₁ = 1 / 2 ∧ μ₂ = 1 / 2)) ∧
        ∀ i j : Fin r, A (f i) (f j) =
          if i = j then 0
          else if r = 2 then (if μ₁ = 1 / 2 ∨ μ₂ = 1 / 2 then 1 / 2 else 1)
          else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then μ₁
          else if (i.1 = r - 1 ∧ j.1 = r - 2) ∨ (i.1 = r - 2 ∧ j.1 = r - 1) then μ₂
          else (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) := by rfl

private lemma MatrixEdgeTemplate.apply_ne_zero_of_ne {A : Matrix V V ℝ} {r : ℕ} {f : Fin r ↪ V}
    {isQ : Bool} {μ₁ μ₂ : ℝ} (ht : MatrixEdgeTemplate A f isQ μ₁ μ₂) {i j : Fin r}
    (hij : i ≠ j) : A (f i) (f j) ≠ 0 := by
  cases isQ
  · simp only [MatrixEdgeTemplate, Bool.false_eq_true, ↓reduceIte] at ht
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
  · simp only [MatrixEdgeTemplate, ↓reduceIte] at ht
    rw [ht.2 i j]; simp only [hij, ↓reduceIte]; norm_num

/-- Matrix-intrinsic characterization of semigraphical matrices over a finite vertex type `V`:
(1) `A` is symmetric with zero diagonal and entries in `{0, 1/4, 1/2, 1, 2, ..., |V| - 1}`; and
(2) there exists a finite family of duplicate-free vertex tuples `f s : Fin (r s) ↪ V` of length
`≥ 2` with pairwise subsingleton intersections, supporting all nonzero entries of `A`, whose
submatrices match `MatrixEdgeTemplate` with consistent middle-end endpoint weights. -/
def SemigraphicalTupleCover [Fintype V] (A : Matrix V V ℝ) : Prop :=
  (A.IsSymm ∧ (∀ v : V, A v v = 0) ∧
    ∀ u v : V,
      A u v = 0 ∨ A u v = 1 / 4 ∨ A u v = 1 / 2 ∨
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ Fintype.card V - 1 ∧ A u v = (d : ℝ)) ∧
  ∃ (m : ℕ) (r : Fin m → ℕ) (f : ∀ s : Fin m, Fin (r s) ↪ V) (hr : ∀ s : Fin m, 2 ≤ r s),
    (∀ s t : Fin m, s ≠ t →
      ({v : V | (∃ i, f s i = v) ∧ (∃ j, f t j = v)} : Set V).Subsingleton) ∧
    (∀ u v : V, A u v ≠ 0 → u ≠ v ∧ ∃ (s : Fin m) (i j : Fin (r s)), f s i = u ∧ f s j = v) ∧
    let isMid : V → Prop := fun v ↦
      ∃ (t : Fin m) (p : Fin (r t)), 0 < p.1 ∧ p.1 + 1 < r t ∧ f t p = v
    let isEnd : V → Prop := fun v ↦
      ∃ (t : Fin m) (p : Fin (r t)), (p.1 = 0 ∨ p.1 + 1 = r t) ∧ f t p = v
    let isME : V → Prop := fun v ↦ isMid v ∧ isEnd v
    ∀ s : Fin m,
      MatrixEdgeTemplate A (f s)
        (by classical exact decide (r s = 2 ∧ isME (f s ⟨0, by have := hr s; omega⟩) ∧
          isME (f s ⟨r s - 1, by have := hr s; omega⟩)))
        (by classical exact if isME (f s ⟨0, by have := hr s; omega⟩) then 1 / 2 else 1)
        (by classical exact if isME (f s ⟨r s - 1, by have := hr s; omega⟩) then 1 / 2 else 1)

theorem SemigraphicalTupleCover_def [Fintype V] (A : Matrix V V ℝ) :
    SemigraphicalTupleCover A =
      ((A.IsSymm ∧ (∀ v : V, A v v = 0) ∧
        ∀ u v : V,
          A u v = 0 ∨ A u v = 1 / 4 ∨ A u v = 1 / 2 ∨
            ∃ d : ℕ, 1 ≤ d ∧ d ≤ Fintype.card V - 1 ∧ A u v = (d : ℝ)) ∧
      ∃ (m : ℕ) (r : Fin m → ℕ) (f : ∀ s : Fin m, Fin (r s) ↪ V) (hr : ∀ s : Fin m, 2 ≤ r s),
        (∀ s t : Fin m, s ≠ t →
          ({v : V | (∃ i, f s i = v) ∧ (∃ j, f t j = v)} : Set V).Subsingleton) ∧
        (∀ u v : V, A u v ≠ 0 → u ≠ v ∧ ∃ (s : Fin m) (i j : Fin (r s)), f s i = u ∧ f s j = v) ∧
        let isMid : V → Prop := fun v ↦
          ∃ (t : Fin m) (p : Fin (r t)), 0 < p.1 ∧ p.1 + 1 < r t ∧ f t p = v
        let isEnd : V → Prop := fun v ↦
          ∃ (t : Fin m) (p : Fin (r t)), (p.1 = 0 ∨ p.1 + 1 = r t) ∧ f t p = v
        let isME : V → Prop := fun v ↦ isMid v ∧ isEnd v
        ∀ s : Fin m,
          MatrixEdgeTemplate A (f s)
            (by classical exact decide (r s = 2 ∧ isME (f s ⟨0, by have := hr s; omega⟩) ∧
              isME (f s ⟨r s - 1, by have := hr s; omega⟩)))
            (by classical exact if isME (f s ⟨0, by have := hr s; omega⟩) then 1 / 2 else 1)
            (by classical exact if isME (f s ⟨r s - 1, by have := hr s; omega⟩) then 1 / 2 else 1))
    := by rfl

/-- Explicit matrix-only edge-extraction set from `A : Matrix V V ℝ`: an unoriented vertex tuple `e`
belongs to `algoReconstruct A` iff `e` admits an ordering whose submatrix in `A` satisfies
`MatrixEdgeTemplate` and `e` is maximal with respect to common nonzero off-diagonal support. -/
def algoReconstruct (A : Matrix V V ℝ) : Set (SemigraphEdge V) :=
  {e : SemigraphEdge V |
    (∃ (r : ℕ) (f : Fin r ↪ V) (isQ : Bool) (μ₁ μ₂ : ℝ),
      e.HasOrder f ∧ MatrixEdgeTemplate A f isQ μ₁ μ₂) ∧
    ¬ ∃ x : V, x ∉ e ∧ ∀ v ∈ e, A x v ≠ 0}

theorem algoReconstruct_def (A : Matrix V V ℝ) :
    algoReconstruct A =
      {e : SemigraphEdge V |
        (∃ (r : ℕ) (f : Fin r ↪ V) (isQ : Bool) (μ₁ μ₂ : ℝ),
          e.HasOrder f ∧ MatrixEdgeTemplate A f isQ μ₁ μ₂) ∧
        ¬ ∃ x : V, x ∉ e ∧ ∀ v ∈ e, A x v ≠ 0} := by rfl

end MatrixPredicates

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

private lemma adjMatrix_eq_natCast_of_two_le_dist {G : Semigraph V} {e : SemigraphEdge V}
    (he : e ∈ G.edges) {u v : V} (hd : 2 ≤ e.dist u v) :
    G.adjMatrix u v = (e.dist u v : ℝ) := by
  classical
  obtain ⟨hu, hv, huv⟩ := SemigraphEdge.dist_pos_iff.mp (by omega : 0 < e.dist u v)
  have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ by
    have := e.dist_le_length_sub_one u v; have := hq.2.1; omega
  have hnp : ¬ G.IsPartialHalfEdgeOf e u v := fun hp ↦ by have := hp.2.1; omega
  rw [G.adjMatrix_of_mem_edge he hu hv huv]
  simp only [hnq, hnp, ↓reduceIte]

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

/-! ### 1. Section 2.1 Properties 1–6 and Pure-Matrix Vertex Conditions -/

/-- On a quarter edge `e = (u, v)`, the `2 × 2` submatrix of `G.adjMatrix` has zero diagonal and
off-diagonal entries equal to `1 / 4`. -/
theorem edgeSubmatrix_quarter_eq {G : Semigraph V} {e : SemigraphEdge V} (hq : G.IsQuarterEdge e)
    {u v : V} (hu : e.IsEndVertex u) (hv : e.IsEndVertex v) (huv : u ≠ v) :
    G.adjMatrix u u = 0 ∧ G.adjMatrix v v = 0 ∧
      G.adjMatrix u v = 1 / 4 ∧ G.adjMatrix v u = 1 / 4 := by
  refine ⟨G.adjMatrix_self u, G.adjMatrix_self v, ?_, ?_⟩
  · rw [G.adjMatrix_of_mem_edge hq.1 hu.mem hv.mem huv]; simp only [hq, ↓reduceIte]
  · rw [G.adjMatrix_comm]
    rw [G.adjMatrix_of_mem_edge hq.1 hu.mem hv.mem huv]
    simp only [hq, ↓reduceIte]

/-- On a length-2 non-quarter edge `e` with end vertices `u ≠ v`, `G.adjMatrix u v = 1 / 2` if `u`
or `v` is a middle-end vertex, else `1`. -/
theorem edgeSubmatrix_pair_eq {G : Semigraph V} {e : SemigraphEdge V} (he : e ∈ G.edges)
    (hl2 : e.length = 2) (hnq : ¬ G.IsQuarterEdge e) {u v : V}
    (hu : e.IsEndVertex u) (hv : e.IsEndVertex v) (huv : u ≠ v) :
    G.adjMatrix u v =
      (by classical exact if G.IsMiddleEndVertex u ∨ G.IsMiddleEndVertex v then 1 / 2 else 1) := by
  classical
  rw [G.adjMatrix_of_mem_edge he hu.mem hv.mem huv]
  simp only [hnq, ↓reduceIte]
  have hd : e.dist u v = 1 := by
    simpa [hl2] using SemigraphEdge.dist_endVertices_eq_length_sub_one hu hv huv
  have hnot_both : ¬ (G.IsMiddleEndVertex u ∧ G.IsMiddleEndVertex v) := by
    rintro ⟨hmu, hmv⟩
    refine hnq ⟨he, hl2, fun w hw ↦ ?_⟩
    obtain ⟨a, b, _, hiff⟩ := e.exists_two_endVertices
    rcases (hiff u).mp hu with rfl | rfl <;> rcases (hiff v).mp hv with rfl | rfl <;>
      rcases (hiff w).mp hw with rfl | rfl <;>
      first | exact hmu | exact hmv | exact False.elim (huv rfl)
  by_cases hm : G.IsMiddleEndVertex u ∨ G.IsMiddleEndVertex v
  · have hhalf : G.IsHalfEdge e := by
      rcases hm with hmu | hmv
      · exact ⟨he, Or.inr ⟨hl2, ⟨u, hu, hmu⟩, ⟨v, hv,
          (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hv).resolve_right
            fun hmv ↦ hnot_both ⟨hmu, hmv⟩⟩⟩⟩
      · exact ⟨he, Or.inr ⟨hl2, ⟨v, hv, hmv⟩, ⟨u, hu,
          (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hu).resolve_right
            fun hmu ↦ hnot_both ⟨hmu, hmv⟩⟩⟩⟩
    have hp : G.IsPartialHalfEdgeOf e u v :=
      ⟨hhalf, hd, hm.elim (fun hmu ↦ Or.inl ⟨hu, hmu⟩) (fun hmv ↦ Or.inr ⟨hv, hmv⟩)⟩
    simp only [hp, hm, ↓reduceIte]
  · have hnp : ¬ G.IsPartialHalfEdgeOf e u v := fun hp ↦
      hm (hp.2.2.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
    simp only [hnp, hm, ↓reduceIte, hd, Nat.cast_one]

/-- For an ordered edge `f : Fin r ↪ V` with `e.HasOrder f` and `3 ≤ r`, the `r × r` submatrix
`(G.adjMatrix (f i) (f j))` has endpoint weights `1 / 2` at middle-end endpoints (`1` at pure-end
endpoints) and path distances `|i - j|` elsewhere. -/
theorem edgeSubmatrix_ge_three_eq {G : Semigraph V} {e : SemigraphEdge V} (he : e ∈ G.edges)
    {r : ℕ} (hr3 : 3 ≤ r) {f : Fin r ↪ V} (hf : e.HasOrder f) (i j : Fin r) :
    G.adjMatrix (f i) (f j) =
      if i = j then 0
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then
        by classical exact if G.IsMiddleEndVertex (f ⟨0, by omega⟩) then 1 / 2 else 1
      else if (i.1 = r - 1 ∧ j.1 = r - 2) ∨ (i.1 = r - 2 ∧ j.1 = r - 1) then
        by classical exact if G.IsMiddleEndVertex (f ⟨r - 1, by omega⟩) then 1 / 2 else 1
      else (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ by have := hq.2.1; rw [hf.length_eq] at this; omega
  rw [G.adjMatrix_of_mem_edge he (hf.mem_iff.mpr ⟨i, rfl⟩) (hf.mem_iff.mpr ⟨j, rfl⟩)
    (f.injective.ne hij)]
  simp only [hnq, ↓reduceIte]
  have hdist : e.dist (f i) (f j) = Int.natAbs ((i : ℤ) - (j : ℤ)) := hf.dist_eq i j
  have hend_step : ∀ (k : Fin r), (k.1 = 0 ∨ k.1 = r - 1) → e.dist (f i) (f j) = 1 →
      (i = k ∧ ¬ e.IsEndVertex (f j) ∨ j = k ∧ ¬ e.IsEndVertex (f i)) →
      (if G.IsPartialHalfEdgeOf e (f i) (f j) then (1 / 2 : ℝ) else (e.dist (f i) (f j) : ℝ)) =
        if G.IsMiddleEndVertex (f k) then 1 / 2 else 1 := by
    intro k hk hd1 hor
    have hk_end : e.IsEndVertex (f k) := (hf.isEndVertex_iff k).mpr hk
    by_cases hmk : G.IsMiddleEndVertex (f k)
    · have hhalf : G.IsHalfEdge e := ⟨he, Or.inl ⟨hf.length_eq ▸ hr3, _, hk_end, hmk⟩⟩
      have hp : G.IsPartialHalfEdgeOf e (f i) (f j) := ⟨hhalf, hd1, hor.elim
        (fun ⟨hik, _⟩ ↦ Or.inl ⟨hik ▸ hk_end, hik ▸ hmk⟩)
        (fun ⟨hjk, _⟩ ↦ Or.inr ⟨hjk ▸ hk_end, hjk ▸ hmk⟩)⟩
      simp only [hp, hmk, ↓reduceIte]
    · have hnp : ¬ G.IsPartialHalfEdgeOf e (f i) (f j) := by
        intro hp
        rcases hor with ⟨rfl, hnj⟩ | ⟨rfl, hni⟩ <;> rcases hp.2.2 with ⟨he1, hm1⟩ | ⟨he2, hm2⟩
        · exact hmk hm1
        · exact hnj he2
        · exact hni he1
        · exact hmk hm2
      simp only [hnp, hmk, ↓reduceIte, hd1, Nat.cast_one]
  by_cases h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
  · simp only [hij, h01, ↓reduceIte]
    refine hend_step ⟨0, by omega⟩ (Or.inl rfl) (by rw [hdist]; omega) ?_
    rcases h01 with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl ⟨Fin.ext hi, fun h ↦ by rw [hf.isEndVertex_iff] at h; omega⟩
    · exact Or.inr ⟨Fin.ext hj, fun h ↦ by rw [hf.isEndVertex_iff] at h; omega⟩
  · by_cases hlast : (i.1 = r - 1 ∧ j.1 = r - 2) ∨ (i.1 = r - 2 ∧ j.1 = r - 1)
    · simp only [hij, h01, hlast, ↓reduceIte]
      refine hend_step ⟨r - 1, by omega⟩ (Or.inr rfl) (by rw [hdist]; omega) ?_
      rcases hlast with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl ⟨Fin.ext hi, fun h ↦ by rw [hf.isEndVertex_iff] at h; omega⟩
      · exact Or.inr ⟨Fin.ext hj, fun h ↦ by rw [hf.isEndVertex_iff] at h; omega⟩
    · have hnp : ¬ G.IsPartialHalfEdgeOf e (f i) (f j) := by
        intro hp
        have hd1 : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := hdist ▸ hp.2.1
        rcases hp.2.2 with ⟨hi_end, _⟩ | ⟨hj_end, _⟩ <;>
          rw [hf.isEndVertex_iff] at * <;> omega
      simp only [hij, h01, hlast, hnp, ↓reduceIte, hdist]

/-- Entry `G.adjMatrix u v` equals `1 / 4` if and only if `(u, v)` is a quarter edge of `G`. -/
theorem prop_two (G : Semigraph V) (u v : V) :
    G.adjMatrix u v = 1 / 4 ↔ ∃ h : u ≠ v, G.IsQuarterEdge (SemigraphEdge.pairEdge u v h) := by
  constructor
  · intro hval
    obtain ⟨huv, e, he, hu, hv⟩ :=
      (G.adjMatrix_pos_iff_adj u v).mp (by rw [hval]; norm_num)
    rw [G.adjMatrix_of_mem_edge he hu hv huv] at hval
    have hqe : G.IsQuarterEdge e := by
      by_contra hnq
      simp only [hnq, ↓reduceIte] at hval
      split_ifs at hval
      · norm_num at hval
      · have : 1 = 4 * e.dist u v := by exact_mod_cast (by linarith : (1 : ℝ) = 4 * e.dist u v)
        omega
    exact ⟨huv, eq_pairEdge_of_mem hqe.2.1 hu hv huv ▸ hqe⟩
  · rintro ⟨huv, hqe⟩
    rw [G.adjMatrix_of_mem_edge hqe.1 (by simp) (by simp) huv]
    simp only [hqe, ↓reduceIte]

/-- Twice the number of quarter edges equals the number of entries equal to `1 / 4` in
`G.adjMatrix`. -/
theorem prop_three [Fintype V] (G : Semigraph V) :
    2 * G.quarterEdgeCount =
      (Finset.univ.filter fun p : V × V ↦ G.adjMatrix p.1 p.2 = 1 / 4).card := by
  classical
  let s : Finset (SemigraphEdge V) := Finset.univ.filter fun e ↦ G.IsQuarterEdge e
  let t : Finset (V × V) := Finset.univ.filter fun p ↦ G.adjMatrix p.1 p.2 = 1 / 4
  have hq_card : G.quarterEdgeCount = s.card := by
    rw [quarterEdgeCount_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp [s]
  rw [hq_card]
  have hf_map : (s.biUnion fun e ↦ (Finset.univ.filter fun p : V × V ↦
      p.1 ≠ p.2 ∧ p.1 ∈ e ∧ p.2 ∈ e)).card = 2 * s.card := by
    rw [Finset.card_biUnion]
    · have heach : ∀ e ∈ s, (Finset.univ.filter fun p : V × V ↦
          p.1 ≠ p.2 ∧ p.1 ∈ e ∧ p.2 ∈ e).card = 2 := by
        intro e he
        have hl2 : e.length = 2 := (Finset.mem_filter.mp he).2.2.1
        obtain ⟨u, v, huv, hiff⟩ := e.exists_two_endVertices
        have hmem_iff : ∀ w : V, w ∈ e ↔ w = u ∨ w = v := fun w ↦ by
          rw [← hiff]
          exact ⟨fun hw ↦ (e.isEndVertex_or_isMiddleVertex_of_mem hw).resolve_right
            (SemigraphEdge.not_isMiddleVertex_of_length_eq_two hl2 w),
            SemigraphEdge.IsEndVertex.mem⟩
        have hsub : (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ p.1 ∈ e ∧ p.2 ∈ e) =
            {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, hmem_iff]
          constructor
          · rintro ⟨hab, rfl | rfl, rfl | rfl⟩
            · exact False.elim (hab rfl)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact False.elim (hab rfl)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨huv, Or.inl rfl, Or.inr rfl⟩
            · exact ⟨huv.symm, Or.inr rfl, Or.inl rfl⟩
        rw [hsub, Finset.card_pair (fun heq ↦ huv (Prod.ext_iff.mp heq).1)]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (G.eq_of_mem_edges_of_mem_of_mem (Finset.mem_filter.mp he₁).2.1
        (Finset.mem_filter.mp he₂).2.1 h₁.1 h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2)
  have hbi : s.biUnion (fun e ↦ Finset.univ.filter fun p : V × V ↦
      p.1 ≠ p.2 ∧ p.1 ∈ e ∧ p.2 ∈ e) = t := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, s, t,
      G.prop_two u v]
    exact ⟨fun ⟨e, hqe, huv, hu, hv⟩ ↦ ⟨huv, eq_pairEdge_of_mem hqe.2.1 hu hv huv ▸ hqe⟩,
      fun ⟨huv, hqe⟩ ↦ ⟨SemigraphEdge.pairEdge u v huv, hqe, huv, by simp, by simp⟩⟩
  change _ = t.card
  rw [← hbi, hf_map]

/-- Two vertices `u, v` are consecutively adjacent in `G` if and only if `G.adjMatrix u v` belongs
to `{1, 1 / 2, 1 / 4}`. -/
theorem consecAdj_iff_adjMatrix (G : Semigraph V) (u v : V) :
    G.ConsecAdj u v ↔
      G.adjMatrix u v = 1 ∨ G.adjMatrix u v = 1 / 2 ∨ G.adjMatrix u v = 1 / 4 := by
  classical
  constructor
  · rintro ⟨e, he, hd⟩
    obtain ⟨hu, hv, huv⟩ := SemigraphEdge.dist_pos_iff.mp (hd ▸ Nat.one_pos)
    rw [G.adjMatrix_of_mem_edge he hu hv huv]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by simp [hd])
  · intro hval
    have hpos : 0 < G.adjMatrix u v := by rcases hval with h | h | h <;> rw [h] <;> norm_num
    obtain ⟨huv, e, he, hu, hv⟩ := (G.adjMatrix_pos_iff_adj u v).mp hpos
    rw [G.adjMatrix_of_mem_edge he hu hv huv] at hval
    by_cases hq : G.IsQuarterEdge e
    · have hd_pos : 0 < e.dist u v := SemigraphEdge.dist_pos_iff.mpr ⟨hu, hv, huv⟩
      have hd_le : e.dist u v ≤ 1 := by simpa [hq.2.1] using e.dist_le_length_sub_one u v
      exact ⟨e, he, by omega⟩
    · simp only [hq, ↓reduceIte] at hval
      by_cases hp : G.IsPartialHalfEdgeOf e u v
      · exact ⟨e, he, hp.2.1⟩
      · simp only [hp, ↓reduceIte] at hval
        rcases hval with h1 | hhalf | hquarter
        · exact ⟨e, he, by exact_mod_cast h1⟩
        · have : 2 * e.dist u v = 1 := by exact_mod_cast (by linarith : 2 * (e.dist u v : ℝ) = 1)
          omega
        · have : 4 * e.dist u v = 1 := by exact_mod_cast (by linarith : 4 * (e.dist u v : ℝ) = 1)
          omega

/-- Consecutive vertices along any edge `e ∈ G.edges` of length at least `3` have adjacency entry
`1` or `1 / 2` (never `1 / 4`). -/
theorem adjMatrix_eq_one_or_half_of_three_le_length {G : Semigraph V} {e : SemigraphEdge V}
    (he : e ∈ G.edges) (hl3 : 3 ≤ e.length) {u v : V} (hd : e.dist u v = 1) :
    G.adjMatrix u v = 1 ∨ G.adjMatrix u v = 1 / 2 := by
  classical
  obtain ⟨hu, hv, huv⟩ := SemigraphEdge.dist_pos_iff.mp (hd ▸ Nat.one_pos)
  have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ by have := hq.2.1; omega
  rw [G.adjMatrix_of_mem_edge he hu hv huv]
  simp only [hnq, ↓reduceIte]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl (by simp [hd])

/-- Pure-matrix forward characterization of pure middle vertices: if `v` is a pure middle vertex of
`G`, then `v` has at least one nonzero off-diagonal entry in `G.adjMatrix` and for every `j` with
`G.adjMatrix v j ∈ {1, 1 / 2}`, there exists `k` with `G.adjMatrix k j = 2` and
`G.adjMatrix k v ∈ {1, 1 / 2}`. -/
theorem isPureMiddleVertex_matrix_forward {G : Semigraph V} {v : V} (hv : G.IsPureMiddleVertex v) :
    (∃ j : V, G.adjMatrix v j ≠ 0) ∧
      ∀ j : V, G.adjMatrix v j = 1 ∨ G.adjMatrix v j = 1 / 2 →
        ∃ k : V, G.adjMatrix k j = 2 ∧
          (G.adjMatrix k v = 1 ∨ G.adjMatrix k v = 1 / 2) := by
  classical
  refine ⟨?_, fun j hj ↦ ?_⟩
  · obtain ⟨⟨e, he, hve⟩, _⟩ := hv
    obtain ⟨u, w, huw, hiff⟩ := e.exists_two_endVertices
    by_cases hvu : v = u
    · exact ⟨w, (G.adjMatrix_ne_zero_iff_adj v w).mpr
        ⟨hvu ▸ huw, e, he, hve, ((hiff w).mpr (Or.inr rfl)).mem⟩⟩
    · exact ⟨u, (G.adjMatrix_ne_zero_iff_adj v u).mpr
        ⟨hvu, e, he, hve, ((hiff u).mpr (Or.inl rfl)).mem⟩⟩
  · obtain ⟨e, he, hd1⟩ := (G.consecAdj_iff_adjMatrix v j).mpr
      (hj.elim Or.inl fun h ↦ Or.inr (Or.inl h))
    obtain ⟨hve, hje, _⟩ := SemigraphEdge.dist_pos_iff.mp (hd1 ▸ Nat.one_pos)
    have hmid : e.IsMiddleVertex v := hv.2 e he hve
    have hlen : 3 ≤ e.length := e.three_le_length_of_isMiddleVertex hmid
    obtain ⟨f, hf⟩ := e.exists_hasOrder
    obtain ⟨iv, rfl⟩ := hf.mem_iff.mp hve
    obtain ⟨ij, rfl⟩ := hf.mem_iff.mp hje
    rw [hf.isMiddleVertex_iff] at hmid
    have hdist1 : Int.natAbs ((iv : ℤ) - (ij : ℤ)) = 1 := hf.dist_eq iv ij ▸ hd1
    let ik : Fin e.length :=
      if iv.1 < ij.1 then ⟨iv.1 - 1, by omega⟩ else ⟨iv.1 + 1, by omega⟩
    have hik_val : ik.1 = if iv.1 < ij.1 then iv.1 - 1 else iv.1 + 1 := by
      dsimp [ik]; split_ifs <;> rfl
    have hkv_dist : e.dist (f ik) (f iv) = 1 := by rw [hf.dist_eq, hik_val]; split_ifs <;> omega
    have hkj_dist : e.dist (f ik) (f ij) = 2 := by rw [hf.dist_eq, hik_val]; split_ifs <;> omega
    refine ⟨f ik, ?_, G.adjMatrix_eq_one_or_half_of_three_le_length he hlen hkv_dist⟩
    rw [adjMatrix_eq_natCast_of_two_le_dist he (by omega : 2 ≤ e.dist (f ik) (f ij)), hkj_dist]
    norm_num

/-- If `v` is a pure middle vertex and `G.adjMatrix v j = 1`, then there exists `k` such that
`G.adjMatrix k j = 2` and `G.ConsecAdj k v` (`G.adjMatrix k v` may be `1 / 2` rather than `1` when
`k` is a middle-end vertex of the edge containing `v`). -/
theorem prop_four_forward_repaired {G : Semigraph V} {v j : V} (hv : G.IsPureMiddleVertex v)
    (h1 : G.adjMatrix v j = 1) :
    ∃ k : V, G.adjMatrix k j = 2 ∧ G.ConsecAdj k v := by
  obtain ⟨k, hk2, hkv⟩ := (G.isPureMiddleVertex_matrix_forward hv).2 j (Or.inl h1)
  exact ⟨k, hk2, (G.consecAdj_iff_adjMatrix k v).mpr
    (hkv.elim Or.inl fun h ↦ Or.inr (Or.inl h))⟩

/-- Pure-matrix forward characterization of middle-end vertices: every middle-end vertex `v`
satisfies (a) a quarter-edge entry `1 / 4`, or (b) a half-edge length-`≥ 3` progression
`a_{vj} = 1 / 2`, `a_{vk} = 2`, `a_{jk} ∈ {1, 1 / 2}`, or (c) a 2-vertex half-edge entry
`a_{vj} = 1 / 2` with no `k` having `a_{kv} = 2` and `a_{kj} ∈ {1, 1 / 2}` together with an
interior middle-vertex witness `a_{xy} = 2` and `a_{vx}, a_{vy} ∈ {1, 1 / 2}`. -/
theorem isMiddleEndVertex_matrix_forward {G : Semigraph V} {v : V}
    (hv : G.IsMiddleEndVertex v) :
    (∃ j : V, G.adjMatrix v j = 1 / 4) ∨
      (∃ j k : V, G.adjMatrix v j = 1 / 2 ∧ G.adjMatrix v k = 2 ∧
        (G.adjMatrix j k = 1 ∨ G.adjMatrix j k = 1 / 2)) ∨
      ((∃ j : V, G.adjMatrix v j = 1 / 2 ∧
          ¬ ∃ k : V, G.adjMatrix k v = 2 ∧
            (G.adjMatrix k j = 1 ∨ G.adjMatrix k j = 1 / 2)) ∧
        ∃ x y : V, G.adjMatrix x y = 2 ∧
          (G.adjMatrix v x = 1 ∨ G.adjMatrix v x = 1 / 2) ∧
          (G.adjMatrix v y = 1 ∨ G.adjMatrix v y = 1 / 2)) := by
  classical
  have hv_me : G.IsMiddleEndVertex v := hv
  obtain ⟨⟨em, hem, hvm_mid⟩, ⟨e, he, hv_end⟩⟩ := hv
  have hint : ∃ x y : V, G.adjMatrix x y = 2 ∧
      (G.adjMatrix v x = 1 ∨ G.adjMatrix v x = 1 / 2) ∧
      (G.adjMatrix v y = 1 ∨ G.adjMatrix v y = 1 / 2) := by
    have hlm3 : 3 ≤ em.length := em.three_le_length_of_isMiddleVertex hvm_mid
    obtain ⟨fm, hfm⟩ := em.exists_hasOrder
    obtain ⟨iv, rfl⟩ := hfm.mem_iff.mp hvm_mid.mem
    rw [hfm.isMiddleVertex_iff] at hvm_mid
    let ix : Fin em.length := ⟨iv.1 - 1, by omega⟩
    let iy : Fin em.length := ⟨iv.1 + 1, by omega⟩
    have hd_xy : em.dist (fm ix) (fm iy) = 2 := by rw [hfm.dist_eq]; simp only [ix, iy]; omega
    have hd_vx : em.dist (fm iv) (fm ix) = 1 := by rw [hfm.dist_eq]; simp only [ix]; omega
    have hd_vy : em.dist (fm iv) (fm iy) = 1 := by rw [hfm.dist_eq]; simp only [iy]; omega
    refine ⟨fm ix, fm iy, ?_,
      G.adjMatrix_eq_one_or_half_of_three_le_length hem hlm3 hd_vx,
      G.adjMatrix_eq_one_or_half_of_three_le_length hem hlm3 hd_vy⟩
    rw [adjMatrix_eq_natCast_of_two_le_dist hem (by omega : 2 ≤ em.dist (fm ix) (fm iy)), hd_xy]
    norm_num
  rcases G.edge_classification_three he with hf | hq | hh
  · exact False.elim (G.isPureEndVertex_not_isMiddleEndVertex v (hf.2 v hv_end) hv_me)
  · obtain ⟨u, w, huw, hiff⟩ := e.exists_two_endVertices
    let j := if v = u then w else u
    have hj_end : e.IsEndVertex j := (hiff j).mpr (by dsimp [j]; split_ifs <;> tauto)
    have hvj : v ≠ j := by
      have := (hiff v).mp hv_end; dsimp [j]; split_ifs with h <;> simp [h, huw]
    exact Or.inl ⟨j, (G.edgeSubmatrix_quarter_eq hq hv_end hj_end hvj).2.2.1⟩
  · obtain ⟨f, hf⟩ := e.exists_hasOrder
    obtain ⟨iv, rfl⟩ := hf.mem_iff.mp hv_end.mem
    rw [hf.isEndVertex_iff] at hv_end
    have hr2 : 2 ≤ e.length := e.two_le_length
    let ij : Fin e.length := if iv.1 = 0 then ⟨1, by omega⟩ else ⟨e.length - 2, by omega⟩
    have hij_val : ij.1 = if iv.1 = 0 then 1 else e.length - 2 := by
      dsimp [ij]; split_ifs <;> rfl
    have hdvj : e.dist (f iv) (f ij) = 1 := by
      rw [hf.dist_eq, hij_val]; rcases hv_end with h | h <;> split_ifs <;> omega
    have hvj : f iv ≠ f ij := SemigraphEdge.ne_of_dist_pos (hdvj ▸ Nat.one_pos)
    have hp : G.IsPartialHalfEdgeOf e (f iv) (f ij) :=
      ⟨hh, hdvj, Or.inl ⟨(hf.isEndVertex_iff iv).mpr hv_end, hv_me⟩⟩
    have hval : G.adjMatrix (f iv) (f ij) = 1 / 2 := by
      rw [G.adjMatrix_of_mem_edge he (hf.mem_iff.mpr ⟨iv, rfl⟩) (hf.mem_iff.mpr ⟨ij, rfl⟩) hvj]
      have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ G.isQuarterEdge_not_isHalfEdge e hq hh
      simp only [hnq, hp, ↓reduceIte]
    right
    by_cases hl3 : 3 ≤ e.length
    · left
      let ik : Fin e.length := if iv.1 = 0 then ⟨2, by omega⟩ else ⟨e.length - 3, by omega⟩
      have hik_val : ik.1 = if iv.1 = 0 then 2 else e.length - 3 := by
        dsimp [ik]; split_ifs <;> rfl
      have hdvk : e.dist (f iv) (f ik) = 2 := by
        rw [hf.dist_eq, hik_val]; rcases hv_end with h | h <;> split_ifs <;> omega
      have hdjk : e.dist (f ij) (f ik) = 1 := by
        rw [hf.dist_eq, hij_val, hik_val]; rcases hv_end with h | h <;> split_ifs <;> omega
      refine ⟨f ij, f ik, hval, ?_, G.adjMatrix_eq_one_or_half_of_three_le_length he hl3 hdjk⟩
      rw [adjMatrix_eq_natCast_of_two_le_dist he (by omega : 2 ≤ e.dist (f iv) (f ik)), hdvk]
      norm_num
    · by_cases hkc : ∃ k : V, G.adjMatrix k (f iv) = 2 ∧
          (G.adjMatrix k (f ij) = 1 ∨ G.adjMatrix k (f ij) = 1 / 2)
      · obtain ⟨k, hk2, hkc'⟩ := hkc
        exact Or.inl ⟨f ij, k, hval, (G.adjMatrix_comm _ _).trans hk2, G.adjMatrix_comm _ _ ▸ hkc'⟩
      · exact Or.inr ⟨⟨f ij, hval, hkc⟩, hint⟩

/-- Unconditional sufficient matrix criterion: any vertex incident to a `1 / 4` entry in
`G.adjMatrix` is a middle-end vertex of `G`. -/
theorem isMiddleEndVertex_of_adjMatrix_eq_quarter {G : Semigraph V} {v j : V}
    (h : G.adjMatrix v j = 1 / 4) : G.IsMiddleEndVertex v := by
  obtain ⟨_, hq⟩ := (G.prop_two v j).mp h
  exact hq.2.2 v (by simp)

/-- Every middle-end vertex satisfies at least one of the three adjacency-matrix conditions (with
`G.ConsecAdj` for consecutive neighbors). -/
theorem prop_five_forward {G : Semigraph V} {v : V} (hv : G.IsMiddleEndVertex v) :
    (∃ j : V, G.adjMatrix v j = 1 / 4) ∨
      (∃ j k : V, G.adjMatrix v j = 1 / 2 ∧ G.adjMatrix v k = 2 ∧ G.ConsecAdj j k) ∨
      (∃ j : V, G.adjMatrix v j = 1 / 2 ∧
        ¬ ∃ k : V, G.adjMatrix k v = 2 ∧ G.ConsecAdj k j) := by
  rcases G.isMiddleEndVertex_matrix_forward hv with h1 | ⟨j, k, hj, hk, hjk⟩ | ⟨⟨j, hj, _⟩, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨j, k, hj, hk,
      (G.consecAdj_iff_adjMatrix j k).mpr (hjk.elim Or.inl fun h ↦ Or.inr (Or.inl h))⟩)
  · by_cases hkc : ∃ k : V, G.adjMatrix k v = 2 ∧ G.ConsecAdj k j
    · obtain ⟨k, hk2, hcon⟩ := hkc
      exact Or.inr (Or.inl ⟨j, k, hj, (G.adjMatrix_comm _ _).trans hk2, hcon.symm⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hkc⟩)

/-- Any non-isolated vertex `v` is a pure end vertex if and only if it is neither a pure middle
vertex nor a middle-end vertex. -/
theorem prop_six {G : Semigraph V} {v : V} (hnoniso : ∃ e ∈ G.edges, v ∈ e) :
    G.IsPureEndVertex v ↔ ¬ G.IsPureMiddleVertex v ∧ ¬ G.IsMiddleEndVertex v := by
  refine ⟨fun hp ↦ ⟨G.isPureEndVertex_not_isPureMiddleVertex v hp,
    G.isPureEndVertex_not_isMiddleEndVertex v hp⟩, fun ⟨hnpm, hnme⟩ ↦ ?_⟩
  rcases G.vertex_classification v with hpe | hpm | hme | hiso
  · exact hpe
  · exact False.elim (hnpm hpm)
  · exact False.elim (hnme hme)
  · obtain ⟨e, he, hv⟩ := hnoniso; exact False.elim (hiso e he hv)

/-! ### 2. Theorem 2.1 (`thm:1`): Characterization of Semigraphical Matrices -/

/-- Exact submatrix template condition for a candidate ordered edge `f : Fin r ↪ V` with endpoint
weights `μ₁, μ₂ ∈ {1, 1 / 2}` (or quarter-edge weight `1 / 4` when `r = 2`). -/
def EdgeSubmatrixTemplate {V : Type*} (A : Matrix V V ℝ) {r : ℕ} (f : Fin r ↪ V)
    (isQ : Bool) (μ₁ μ₂ : ℝ) : Prop :=
  MatrixEdgeTemplate A f isQ μ₁ μ₂

theorem EdgeSubmatrixTemplate_def {V : Type*} (A : Matrix V V ℝ) {r : ℕ} (f : Fin r ↪ V)
    (isQ : Bool) (μ₁ μ₂ : ℝ) :
    EdgeSubmatrixTemplate A f isQ μ₁ μ₂ = MatrixEdgeTemplate A f isQ μ₁ μ₂ := by rfl

/-- Semigraph-indexed submatrix characterization `SemigraphicalCond A` for an arbitrary vertex type
`V`: `A` is symmetric with zero diagonal, and there exists a semigraph `G` whose edges support every
nonzero entry of `A` and whose ordered edge submatrices match `EdgeSubmatrixTemplate`. -/
def SemigraphicalCond {V : Type*} (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ (∀ v : V, A v v = 0) ∧
  ∃ G : Semigraph V,
    (∀ u v : V, A u v ≠ 0 → u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e) ∧
    (∀ e ∈ G.edges, ∃ (f : Fin e.length ↪ V), e.HasOrder f ∧
      EdgeSubmatrixTemplate A f (by classical exact decide (G.IsQuarterEdge e))
        (by classical exact if G.IsMiddleEndVertex (f ⟨0, by have := e.two_le_length; omega⟩)
          then 1 / 2 else 1)
        (by classical exact
          if G.IsMiddleEndVertex (f ⟨e.length - 1, by have := e.two_le_length; omega⟩)
            then 1 / 2 else 1))

theorem SemigraphicalCond_def {V : Type*} (A : Matrix V V ℝ) :
    SemigraphicalCond A =
      (A.IsSymm ∧ (∀ v : V, A v v = 0) ∧
      ∃ G : Semigraph V,
        (∀ u v : V, A u v ≠ 0 → u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e) ∧
        (∀ e ∈ G.edges, ∃ (f : Fin e.length ↪ V), e.HasOrder f ∧
          EdgeSubmatrixTemplate A f (by classical exact decide (G.IsQuarterEdge e))
            (by classical exact if G.IsMiddleEndVertex (f ⟨0, by have := e.two_le_length; omega⟩)
              then 1 / 2 else 1)
            (by classical exact
              if G.IsMiddleEndVertex (f ⟨e.length - 1, by have := e.two_le_length; omega⟩)
                then 1 / 2 else 1))) := by rfl

/-- Every ordered enumeration `f : Fin r ↪ V` of an edge `e ∈ G.edges` satisfies
`MatrixEdgeTemplate` on `G.adjMatrix`. -/
theorem adjMatrix_matrixEdgeTemplate {G : Semigraph V} {e : SemigraphEdge V} (he : e ∈ G.edges)
    {r : ℕ} {f : Fin r ↪ V} (hf : e.HasOrder f) :
    MatrixEdgeTemplate G.adjMatrix f (by classical exact decide (G.IsQuarterEdge e))
      (by classical exact if G.IsMiddleEndVertex (f ⟨0, by have := hf.two_le; omega⟩)
        then 1 / 2 else 1)
      (by classical exact if G.IsMiddleEndVertex (f ⟨r - 1, by have := hf.two_le; omega⟩)
        then 1 / 2 else 1) := by
  classical
  have hr2 : 2 ≤ r := hf.two_le
  have hlen_eq : e.length = r := hf.length_eq
  by_cases hq : G.IsQuarterEdge e
  · simp only [MatrixEdgeTemplate, hq, decide_true, ↓reduceIte]
    have hr_two : r = 2 := hlen_eq ▸ hq.2.1
    refine ⟨hr_two, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    have hi_end : e.IsEndVertex (f i) := by rw [hf.isEndVertex_iff]; omega
    have hj_end : e.IsEndVertex (f j) := by rw [hf.isEndVertex_iff]; omega
    simp only [hij, ↓reduceIte]
    exact (G.edgeSubmatrix_quarter_eq hq hi_end hj_end (f.injective.ne hij)).2.2.1
  · simp only [MatrixEdgeTemplate, hq, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hr2, by split_ifs <;> simp, by split_ifs <;> simp, ?_, fun i j ↦ ?_⟩
    · intro hr_two ⟨h0, h1⟩
      have hm0 : G.IsMiddleEndVertex (f ⟨0, by omega⟩) := by
        by_contra hn; simp only [hn, ↓reduceIte] at h0; norm_num at h0
      have hm1 : G.IsMiddleEndVertex (f ⟨r - 1, by omega⟩) := by
        by_contra hn; simp only [hn, ↓reduceIte] at h1; norm_num at h1
      refine hq ⟨he, hlen_eq.trans hr_two, fun w hw ↦ ?_⟩
      obtain ⟨iw, rfl⟩ := hf.mem_iff.mp hw.mem
      rcases (hf.isEndVertex_iff iw).mp hw with h | h
      · exact (by convert hm0 using 2; exact Fin.ext h)
      · exact (by convert hm1 using 2; exact Fin.ext h)
    · by_cases hij : i = j
      · subst hij; simp
      simp only [hij, ↓reduceIte]
      by_cases hr_two : r = 2
      · have hl2 : e.length = 2 := hlen_eq.trans hr_two
        have hi_end : e.IsEndVertex (f i) := by rw [hf.isEndVertex_iff]; omega
        have hj_end : e.IsEndVertex (f j) := by rw [hf.isEndVertex_iff]; omega
        rw [G.edgeSubmatrix_pair_eq he hl2 hq hi_end hj_end (f.injective.ne hij)]
        simp only [hr_two, ↓reduceIte]
        have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases Nat.eq_zero_or_pos i.1 with h | _
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by dsimp; omega))
        have hj01 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
          rcases Nat.eq_zero_or_pos j.1 with h | _
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by dsimp; omega))
        have hpair_or :
            (G.IsMiddleEndVertex (f i) ∨ G.IsMiddleEndVertex (f j)) ↔
              ((if G.IsMiddleEndVertex (f ⟨0, by omega⟩) then (1 / 2 : ℝ) else 1) = 1 / 2 ∨
               (if G.IsMiddleEndVertex (f ⟨1, by omega⟩) then (1 / 2 : ℝ) else 1) = 1 / 2) := by
          rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
          · exact False.elim (hij rfl)
          · split_ifs <;> simp_all
          · split_ifs <;> simp_all
          · exact False.elim (hij rfl)
        by_cases h1 : G.IsMiddleEndVertex (f i) ∨ G.IsMiddleEndVertex (f j)
        · simp only [h1, hpair_or.mp h1, ↓reduceIte]
        · simp only [h1, mt hpair_or.mpr h1, ↓reduceIte]
      · rw [G.edgeSubmatrix_ge_three_eq he (by omega) hf i j]
        simp only [hij, hr_two, ↓reduceIte]

private lemma adjMatrix_eq_of_matrixEdgeTemplate {G : Semigraph V} {A : Matrix V V ℝ}
    (hsupp : ∀ u v : V, A u v ≠ 0 → u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e)
    (htemp : ∀ e ∈ G.edges, ∃ (r : ℕ) (hr : 2 ≤ r) (f : Fin r ↪ V), e.HasOrder f ∧
      MatrixEdgeTemplate A f (by classical exact decide (G.IsQuarterEdge e))
        (by classical exact if G.IsMiddleEndVertex (f ⟨0, by omega⟩) then 1 / 2 else 1)
        (by classical exact if G.IsMiddleEndVertex (f ⟨r - 1, by omega⟩) then 1 / 2 else 1)) :
    G.adjMatrix = A := by
  classical
  ext u v
  by_cases hadj : G.Adj u v
  · obtain ⟨_, e, he, hu, hv⟩ := hadj
    obtain ⟨_, _, f, hf, ht⟩ := htemp e he
    obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
    obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
    have htG := G.adjMatrix_matrixEdgeTemplate he hf
    by_cases hq : G.IsQuarterEdge e
    · simp only [MatrixEdgeTemplate, hq, decide_true, ↓reduceIte] at ht htG
      rw [htG.2 i j, ht.2 i j]
    · simp only [MatrixEdgeTemplate, hq, decide_false, Bool.false_eq_true, ↓reduceIte] at ht htG
      rw [htG.2.2.2.2 i j, ht.2.2.2.2 i j]
  · have hzero : A u v = 0 := by by_contra hne; exact hadj (hsupp u v hne)
    rw [G.adjMatrix_eq_zero_of_not_adj hadj, hzero]

/-- A matrix `A : Matrix V V ℝ` is semigraphical if and only if it satisfies
`SemigraphicalCond A`. -/
theorem theorem_two_one {V : Type*} (A : Matrix V V ℝ) :
    IsSemigraphical A ↔ SemigraphicalCond A := by
  classical
  constructor
  · rintro ⟨G, rfl⟩
    refine ⟨G.isSymm_adjMatrix, G.adjMatrix_self, G, fun u v hne ↦
      (G.adjMatrix_ne_zero_iff_adj u v).mp hne, fun e he ↦ ?_⟩
    obtain ⟨f, hf⟩ := e.exists_hasOrder
    exact ⟨f, hf, G.adjMatrix_matrixEdgeTemplate he hf⟩
  · rintro ⟨_, _, G, hsupp, htemp⟩
    refine ⟨G, adjMatrix_eq_of_matrixEdgeTemplate hsupp fun e he ↦ ?_⟩
    obtain ⟨f, hf, ht⟩ := htemp e he
    exact ⟨e.length, e.two_le_length, f, hf, ht⟩

end Semigraph

section TupleCoverCharacterization

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma tupleCover_me_and_quarter_iff {G : Semigraph V} {m : ℕ} {r : Fin m → ℕ}
    {f : ∀ s : Fin m, Fin (r s) ↪ V} (hr : ∀ s : Fin m, 2 ≤ r s)
    {es : Fin m → SemigraphEdge V} (hf : ∀ s : Fin m, (es s).HasOrder (f s))
    (hrange : G.edges = Set.range es) :
    let isMid : V → Prop := fun v ↦
      ∃ (t : Fin m) (p : Fin (r t)), 0 < p.1 ∧ p.1 + 1 < r t ∧ f t p = v
    let isEnd : V → Prop := fun v ↦
      ∃ (t : Fin m) (p : Fin (r t)), (p.1 = 0 ∨ p.1 + 1 = r t) ∧ f t p = v
    let isME : V → Prop := fun v ↦ isMid v ∧ isEnd v
    (∀ v : V, isME v ↔ G.IsMiddleEndVertex v) ∧
    ∀ s : Fin m,
      (r s = 2 ∧ isME (f s ⟨0, by have := hr s; omega⟩) ∧
        isME (f s ⟨r s - 1, by have := hr s; omega⟩)) ↔ G.IsQuarterEdge (es s) := by
  intro isMid isEnd isME
  have hmid_iff : ∀ v : V, isMid v ↔ ∃ e ∈ G.edges, e.IsMiddleVertex v := fun v ↦ by
    rw [hrange]
    constructor
    · rintro ⟨t, p, hp0, hpl, rfl⟩
      have hlen := (hf t).length_eq
      exact ⟨es t, ⟨t, rfl⟩, ((hf t).isMiddleVertex_iff p).mpr ⟨hp0, by omega⟩⟩
    · rintro ⟨_, ⟨t, rfl⟩, hvm⟩
      obtain ⟨p, rfl⟩ := (hf t).mem_iff.mp hvm.mem
      have hp := ((hf t).isMiddleVertex_iff p).mp hvm
      exact ⟨t, p, hp.1, by omega, rfl⟩
  have hend_iff : ∀ v : V, isEnd v ↔ ∃ e ∈ G.edges, e.IsEndVertex v := fun v ↦ by
    rw [hrange]
    constructor
    · rintro ⟨t, p, hp, rfl⟩
      have h2 := hr t
      exact ⟨es t, ⟨t, rfl⟩, ((hf t).isEndVertex_iff p).mpr (by omega)⟩
    · rintro ⟨_, ⟨t, rfl⟩, hve⟩
      obtain ⟨p, rfl⟩ := (hf t).mem_iff.mp hve.mem
      have hp := ((hf t).isEndVertex_iff p).mp hve
      have h2 := hr t
      exact ⟨t, p, by omega, rfl⟩
  have hme_iff : ∀ v : V, isME v ↔ G.IsMiddleEndVertex v := fun v ↦ by
    rw [Semigraph.isMiddleEndVertex_iff]; exact and_congr (hmid_iff v) (hend_iff v)
  refine ⟨hme_iff, fun s ↦ ?_⟩
  rw [Semigraph.isQuarterEdge_iff, (hf s).length_eq, hme_iff, hme_iff, hrange]
  have h2 := hr s
  constructor
  · rintro ⟨hl2, hm0, hml⟩
    refine ⟨⟨s, rfl⟩, hl2, fun w hw ↦ ?_⟩
    obtain ⟨iw, rfl⟩ := (hf s).mem_iff.mp hw.mem
    rcases ((hf s).isEndVertex_iff iw).mp hw with h | h
    · exact (by convert hm0 using 2; exact Fin.ext h)
    · exact (by convert hml using 2; exact Fin.ext h)
  · rintro ⟨_, hl2, hall⟩
    exact ⟨hl2, hall _ (((hf s).isEndVertex_iff _).mpr (Or.inl rfl)),
      hall _ (((hf s).isEndVertex_iff _).mpr (Or.inr rfl))⟩

/-- Matrix-intrinsic characterization of semigraphical matrices over finite vertex sets:
`A : Matrix V V ℝ` is semigraphical if and only if it satisfies `SemigraphicalTupleCover A`. -/
theorem isSemigraphical_iff_semigraphicalTupleCover (A : Matrix V V ℝ) :
    IsSemigraphical A ↔ SemigraphicalTupleCover A := by
  classical
  constructor
  · rintro ⟨G, rfl⟩
    refine ⟨⟨G.isSymm_adjMatrix, G.adjMatrix_self, fun u v ↦ ?_⟩, ?_⟩
    · by_cases hadj : G.Adj u v
      · obtain ⟨huv, e, he, hu, hv⟩ := hadj
        rw [G.adjMatrix_of_mem_edge he hu hv huv]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · right; right; right
          obtain ⟨g, hg⟩ := e.exists_hasOrder
          have hcard : e.length ≤ Fintype.card V := by
            rw [hg.length_eq]; simpa using Fintype.card_le_of_injective g g.injective
          have hpos : 0 < e.dist u v := SemigraphEdge.dist_pos_iff.mpr ⟨hu, hv, huv⟩
          have hle : e.dist u v ≤ e.length - 1 := e.dist_le_length_sub_one u v
          exact ⟨e.dist u v, by omega, by omega, rfl⟩
      · exact Or.inl (G.adjMatrix_eq_zero_of_not_adj hadj)
    · let m : ℕ := Fintype.card {e : SemigraphEdge V // e ∈ G.edgeFinset}
      let eqv : Fin m ≃ {e : SemigraphEdge V // e ∈ G.edgeFinset} :=
        (Fintype.equivFin {e : SemigraphEdge V // e ∈ G.edgeFinset}).symm
      let es : Fin m → SemigraphEdge V := fun s ↦ (eqv s).1
      have hes_mem : ∀ s : Fin m, es s ∈ G.edges := fun s ↦ G.mem_edgeFinset.mp (eqv s).2
      have hes_inj : ∀ {s t : Fin m}, es s = es t → s = t := fun h ↦
        eqv.injective (Subtype.ext h)
      have hes_surj : ∀ {e : SemigraphEdge V}, e ∈ G.edges → ∃ s : Fin m, es s = e := fun he ↦
        ⟨eqv.symm ⟨_, G.mem_edgeFinset.mpr he⟩, by simp [es]⟩
      have hrange : G.edges = Set.range es :=
        Set.ext fun e ↦ ⟨fun he ↦ hes_surj he, fun ⟨s, hs⟩ ↦ hs ▸ hes_mem s⟩
      let r : Fin m → ℕ := fun s ↦ (es s).length
      have hr : ∀ s : Fin m, 2 ≤ r s := fun s ↦ (es s).two_le_length
      let f : ∀ s : Fin m, Fin (r s) ↪ V := fun s ↦ Classical.choose (es s).exists_hasOrder
      have hf : ∀ s : Fin m, (es s).HasOrder (f s) :=
        fun s ↦ Classical.choose_spec (es s).exists_hasOrder
      obtain ⟨hme_iff, hq_iff⟩ := tupleCover_me_and_quarter_iff hr hf hrange
      refine ⟨m, r, f, hr, ?_, ?_, fun s ↦ ?_⟩
      · intro s t hst u ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ w ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
        exact G.inter_subsingleton (hes_mem s) (hes_mem t) (fun h ↦ hst (hes_inj h))
          ⟨(hf s).mem_iff.mpr ⟨i, hi⟩, (hf t).mem_iff.mpr ⟨j, hj⟩⟩
          ⟨(hf s).mem_iff.mpr ⟨i', hi'⟩, (hf t).mem_iff.mpr ⟨j', hj'⟩⟩
      · intro u v hne
        obtain ⟨huv, e, he, hu, hv⟩ := (G.adjMatrix_ne_zero_iff_adj u v).mp hne
        obtain ⟨s, rfl⟩ := hes_surj he
        obtain ⟨i, hi⟩ := (hf s).mem_iff.mp hu
        obtain ⟨j, hj⟩ := (hf s).mem_iff.mp hv
        exact ⟨huv, s, i, j, hi, hj⟩
      · have h1 := propext (hq_iff s)
        have h2 := propext (hme_iff (f s ⟨0, by have := hr s; omega⟩))
        have h3 := propext (hme_iff (f s ⟨r s - 1, by have := hr s; omega⟩))
        simpa only [← h1, h2, h3] using G.adjMatrix_matrixEdgeTemplate (hes_mem s) (hf s)
  · rintro ⟨_, m, r, f, hr, hinter, hsupp, htemp⟩
    let es : Fin m → SemigraphEdge V := fun s ↦
      SemigraphEdge.mkEdge (List.ofFn (f s)) (List.nodup_ofFn.mpr (f s).injective)
        (by simpa using hr s)
    have hf : ∀ s : Fin m, (es s).HasOrder (f s) :=
      fun s ↦ SemigraphEdge.hasOrder_iff.mpr ⟨hr s, rfl⟩
    let G : Semigraph V :=
      { edges := Set.range es
        inter_subsingleton := by
          rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne u ⟨hu1, hu2⟩ w ⟨hw1, hw2⟩
          exact hinter s t (fun h ↦ hne (congrArg es h))
            ⟨(hf s).mem_iff.mp hu1, (hf t).mem_iff.mp hu2⟩
            ⟨(hf s).mem_iff.mp hw1, (hf t).mem_iff.mp hw2⟩ }
    obtain ⟨hme_iff, hq_iff⟩ := tupleCover_me_and_quarter_iff (G := G) hr hf rfl
    refine ⟨G, Semigraph.adjMatrix_eq_of_matrixEdgeTemplate ?_ ?_⟩
    · intro u v hne
      obtain ⟨huv, s, i, j, rfl, rfl⟩ := hsupp u v hne
      exact ⟨huv, es s, ⟨s, rfl⟩, (hf s).mem_iff.mpr ⟨i, rfl⟩, (hf s).mem_iff.mpr ⟨j, rfl⟩⟩
    · rintro _ ⟨s, rfl⟩
      refine ⟨r s, hr s, f s, hf s, ?_⟩
      have h1 := propext (hq_iff s)
      have h2 := propext (hme_iff (f s ⟨0, by have := hr s; omega⟩))
      have h3 := propext (hme_iff (f s ⟨r s - 1, by have := hr s; omega⟩))
      simpa only [h1, ← h2, ← h3] using htemp s

/-- Covering variant of `isSemigraphical_iff_semigraphicalTupleCover` matching `X = ⋃_{i=1}^m e_i`
(no isolated vertices): `A` is the adjacency matrix of an isolate-free semigraph on `V` if and only
if `SemigraphicalTupleCover A` holds and every row of `A` has at least one nonzero entry. -/
theorem exists_noIsolated_adjMatrix_iff_semigraphicalTupleCover (A : Matrix V V ℝ) :
    (∃ G : Semigraph V, (∀ v : V, ¬ G.IsIsolatedVertex v) ∧ G.adjMatrix = A) ↔
      SemigraphicalTupleCover A ∧ ∀ v : V, ∃ u : V, A v u ≠ 0 := by
  constructor
  · rintro ⟨G, hno, rfl⟩
    refine ⟨(isSemigraphical_iff_semigraphicalTupleCover G.adjMatrix).mp ⟨G, rfl⟩, fun v ↦ ?_⟩
    have hex : ∃ e ∈ G.edges, v ∈ e := by
      by_contra hnot; exact hno v fun e he hv ↦ hnot ⟨e, he, hv⟩
    obtain ⟨e, he, hv⟩ := hex
    obtain ⟨a, b, hab, hiff⟩ := e.exists_two_endVertices
    by_cases hva : v = a
    · exact ⟨b, (G.adjMatrix_ne_zero_iff_adj v b).mpr
        ⟨hva ▸ hab, e, he, hv, ((hiff b).mpr (Or.inr rfl)).mem⟩⟩
    · exact ⟨a, (G.adjMatrix_ne_zero_iff_adj v a).mpr
        ⟨hva, e, he, hv, ((hiff a).mpr (Or.inl rfl)).mem⟩⟩
  · rintro ⟨hcov, hrow⟩
    obtain ⟨G, rfl⟩ := (isSemigraphical_iff_semigraphicalTupleCover A).mpr hcov
    refine ⟨G, fun v hiso ↦ ?_, rfl⟩
    obtain ⟨u, hne⟩ := hrow v
    obtain ⟨_, e, he, hv, _⟩ := (G.adjMatrix_ne_zero_iff_adj v u).mp hne
    exact hiso e he hv

end TupleCoverCharacterization

end Papers.arxiv_2205_00715
