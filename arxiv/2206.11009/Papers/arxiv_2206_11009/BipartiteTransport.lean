module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "An
   Interior-Point-Inspired algorithm for Linear Programs arising in Discrete Optimal Transport",
   arXiv:2206.11009 (v2), https://arxiv.org/abs/2206.11009, DOI:
   https://doi.org/10.1287/ijoc.2022.0184. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2206_11009.ChordalMatrix
public import Papers.arxiv_2206_11009.KantorovichLP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Bipartite Transport Polytope Vertices, Sparse Optimal Couplings, and Chordal Gram Patterns

This module formalizes under standard Lean axioms the bipartite graph vertex theory of discrete
optimal transport and the resulting chordal Gram sparsity of optimal transport solutions from
Section 2.2, Section 4.1, Section 5.1, and Section 5.4 of Zanetti and Gondzio
(`arXiv:2206.11009v2`).

1. **Acyclic bipartite characterization of coupling polytope vertices**:
   `mem_extremePoints_couplingRegion_iff` proves that a matrix `P` is an extreme point of
   `couplingRegion a b` if and only if `P ∈ couplingRegion a b` and `primaryBipartiteGraph P` is
   acyclic, yielding the vertex sparsity bounds `nnz_add_one_le_of_mem_extremePoints_couplingRegion`
   and `nnz_le_of_mem_extremePoints_couplingRegion` (`P.nnz ≤ m + n - 1`).
2. **Cycle-cancelling purification and sparse optimal vertex couplings**:
   `exists_mem_extremePoints_couplingRegion_le_otObjective`,
   `exists_mem_extremePoints_couplingRegion`, `exists_isOptimalCoupling_mem_extremePoints`, and
   `exists_isOptimalCoupling_isAcyclic_and_nnz_le` establish that whenever `couplingRegion a b` is
   nonempty, every feasible coupling can be purified within its support to an extreme-point coupling
   of non-increasing transport cost, so there exists an optimal vertex coupling with acyclic primary
   bipartite graph and at most `m + n - 1` nonzero entries.
3. **Indicator pattern matrix `optimalPatternMatrix` and chordal Gram sparsity**:
   `optimalPatternMatrix` models the binary support indicator $\hat{\mathcal{V}}$ of a coupling
   matrix, preserving support patterns, primary bipartite graphs, secondary graphs, and nonnegative
   Gram sparsity graphs (`matrixSparsityGraph (V * Vᵀ)` and `matrixSparsityGraph (Vᵀ * V)`).
   `hasChordalSparsity_optimalPatternMatrix_mul_transpose_of_isAcyclic`,
   `hasChordalSparsity_transpose_optimalPatternMatrix_mul_of_isAcyclic`,
   `hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints`,
   `exists_isOptimalCoupling_hasChordalSparsity_optimalPatternMatrix`, and
   `exists_hasZeroFillInCholesky_optimalPatternMatrix_mul_transpose` prove that both limiting Schur
   complement patterns $\hat{\mathcal{V}}\hat{\mathcal{V}}^T$ and
   $\hat{\mathcal{V}}^T\hat{\mathcal{V}}$ are chordal at any acyclic or vertex optimal coupling and
   admit zero-fill-in Cholesky permutations for positive definite matrices supported within them.
4. **Pixel-grid sparsity scaling and non-unique optimal face sharpness witness**:
   `nnz_le_of_mem_extremePoints_pixelGrid`, `card_pixelGrid_vars_two_mul`,
   `card_pixelGrid_constraints_two_mul`, and `nnz_div_vars_le_of_mem_extremePoints_pixelGrid`
   establish the `2 * res ^ 2 - 1` vertex support bound, `16×` variable vs `4×` constraint growth
   under resolution doubling, and `2 / res ^ 2` relative density decay on `PixelGrid res`. Finally,
   `eightCycleCoupling` and `optimal_face_chordal_and_non_chordal_fin_four` exhibit on
   `Fin 4 × Fin 4` both an acyclic vertex optimal coupling (`1`, `nnz = 4`, chordal Gram patterns)
   and a non-vertex optimal coupling (`eightCycleCoupling`, `nnz = 8`) whose indicator Gram products
   have induced `4`-cycles and fail `HasChordalSparsity`.

## Main declarations

- **Polytope vertices & sparsity**:
  `Papers.arxiv_2206_11009.mem_extremePoints_couplingRegion_iff`,
  `Papers.arxiv_2206_11009.isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion`,
  `Papers.arxiv_2206_11009.nnz_add_one_le_of_mem_extremePoints_couplingRegion`,
  `Papers.arxiv_2206_11009.nnz_le_of_mem_extremePoints_couplingRegion`.
- **Sparse optimal vertex existence**:
  `Papers.arxiv_2206_11009.exists_mem_extremePoints_couplingRegion_le_otObjective`,
  `Papers.arxiv_2206_11009.exists_mem_extremePoints_couplingRegion`,
  `Papers.arxiv_2206_11009.exists_isOptimalCoupling_mem_extremePoints`,
  `Papers.arxiv_2206_11009.exists_isOptimalCoupling_isAcyclic_and_nnz_le`.
- **Indicator pattern matrix & chordal Gram sparsity**:
  `Papers.arxiv_2206_11009.optimalPatternMatrix`,
  `Papers.arxiv_2206_11009.optimalPatternMatrix_supportPattern_of_nonneg`,
  `Papers.arxiv_2206_11009.optimalPatternMatrix_nnz_of_nonneg`,
  `Papers.arxiv_2206_11009.primaryBipartiteGraph_optimalPatternMatrix_of_nonneg`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_optimalPatternMatrix_mul_transpose_of_nonneg`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_transpose_optimalPatternMatrix_mul_of_nonneg`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_optimalPatternMatrix_mul_transpose_of_isAcyclic`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_transpose_optimalPatternMatrix_mul_of_isAcyclic`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints`,
  `Papers.arxiv_2206_11009.exists_isOptimalCoupling_hasChordalSparsity_optimalPatternMatrix`,
  `Papers.arxiv_2206_11009.exists_hasZeroFillInCholesky_optimalPatternMatrix_mul_transpose`,
  `Papers.arxiv_2206_11009.exists_hasZeroFillInCholesky_transpose_optimalPatternMatrix_mul`.
- **Pixel-grid scaling & optimal-face sharpness witness**:
  `Papers.arxiv_2206_11009.nnz_le_of_mem_extremePoints_pixelGrid`,
  `Papers.arxiv_2206_11009.exists_isOptimalCoupling_pixelGrid_nnz_le`,
  `Papers.arxiv_2206_11009.card_pixelGrid_two_mul`,
  `Papers.arxiv_2206_11009.card_pixelGrid_vars_two_mul`,
  `Papers.arxiv_2206_11009.card_pixelGrid_constraints_two_mul`,
  `Papers.arxiv_2206_11009.nnz_div_vars_le_of_mem_extremePoints_pixelGrid`,
  `Papers.arxiv_2206_11009.eightCycleCoupling`,
  `Papers.arxiv_2206_11009.optimal_face_chordal_and_non_chordal_fin_four`.

## Source correspondence

`main.tex` (`arXiv:2206.11009v2`):
- Section 2.2 (`Graph formulation`, lines 184–192):
  `mem_extremePoints_couplingRegion_iff`,
  `isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion`,
  `nnz_le_of_mem_extremePoints_couplingRegion`,
  `exists_isOptimalCoupling_mem_extremePoints`,
  `exists_isOptimalCoupling_isAcyclic_and_nnz_le`.
- Section 4.1 (`Chordal sparsity`, lines 465–482, Corollary 1 `\label{corollarychordal}`):
  `optimalPatternMatrix`, `primaryBipartiteGraph_optimalPatternMatrix_of_nonneg`,
  `matrixSparsityGraph_optimalPatternMatrix_mul_transpose_of_nonneg`,
  `matrixSparsityGraph_transpose_optimalPatternMatrix_mul_of_nonneg`,
  `hasChordalSparsity_optimalPatternMatrix_mul_transpose_of_isAcyclic`,
  `hasChordalSparsity_transpose_optimalPatternMatrix_mul_of_isAcyclic`,
  `hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints`,
  `exists_isOptimalCoupling_hasChordalSparsity_optimalPatternMatrix`,
  `exists_hasZeroFillInCholesky_optimalPatternMatrix_mul_transpose`, and the multiple-optima
  sharpness witness `optimal_face_chordal_and_non_chordal_fin_four` (lines 480–481).
- Section 5.1 (`DOTmark test set`, lines 546–571), Section 5.3 (line 714), and Section 5.4
  (`Results for large instances`, line 732): `nnz_le_of_mem_extremePoints_pixelGrid`,
  `card_pixelGrid_vars_two_mul`, `card_pixelGrid_constraints_two_mul`, and
  `nnz_div_vars_le_of_mem_extremePoints_pixelGrid`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2206_11009

/-! ### 1. Cycle Perturbations and Extreme Points of `couplingRegion` -/

section ExtremePoints

private def stepMatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    (ι ⊕ κ) → (ι ⊕ κ) → Matrix ι κ ℝ
  | .inl i, .inr j => Matrix.single i j 1
  | .inr j, .inl i => Matrix.single i j (-1)
  | _, _ => 0

private def walkPerturbation {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {G : SimpleGraph (ι ⊕ κ)} : ∀ {u v : ι ⊕ κ}, G.Walk u v → Matrix ι κ ℝ
  | _, _, .nil => 0
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ _ q => stepMatrix x y + walkPerturbation q

private lemma stepMatrix_row_sum {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι κ ℝ} {x y : ι ⊕ κ} (hadj : (primaryBipartiteGraph M).Adj x y) (i : ι) :
    ∑ j : κ, stepMatrix x y i j =
      (if x = .inl i then (1 : ℝ) else 0) - (if y = .inl i then 1 else 0) := by
  cases x with
  | inl i₀ =>
    cases y with
    | inl _ => exact hadj.elim
    | inr j₀ =>
      simp only [stepMatrix, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
      by_cases hi : i = i₀
      · subst hi; simp [Matrix.single]
      · simp [Matrix.single, Ne.symm hi]
  | inr j₀ =>
    cases y with
    | inl i₀ =>
      simp only [stepMatrix, reduceCtorEq, Sum.inl.injEq, ↓reduceIte, zero_sub]
      by_cases hi : i = i₀
      · subst hi; simp [Matrix.single]
      · simp [Matrix.single, Ne.symm hi]
    | inr _ => exact hadj.elim

private lemma stepMatrix_col_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι κ ℝ} {x y : ι ⊕ κ} (hadj : (primaryBipartiteGraph M).Adj x y) (j : κ) :
    ∑ i : ι, stepMatrix x y i j =
      (if y = .inr j then (1 : ℝ) else 0) - (if x = .inr j then 1 else 0) := by
  cases x with
  | inl i₀ =>
    cases y with
    | inl _ => exact hadj.elim
    | inr j₀ =>
      simp only [stepMatrix, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
      by_cases hj : j = j₀
      · subst hj; simp [Matrix.single]
      · simp [Matrix.single, Ne.symm hj]
  | inr j₀ =>
    cases y with
    | inl i₀ =>
      simp only [stepMatrix, reduceCtorEq, Sum.inr.injEq, ↓reduceIte, zero_sub]
      by_cases hj : j = j₀
      · subst hj; simp [Matrix.single]
      · simp [Matrix.single, Ne.symm hj]
    | inr _ => exact hadj.elim

private lemma walkPerturbation_row_sum {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι κ ℝ} :
    ∀ {u v : ι ⊕ κ} (p : (primaryBipartiteGraph M).Walk u v) (i : ι),
      ∑ j : κ, walkPerturbation p i j =
        (if u = .inl i then (1 : ℝ) else 0) - (if v = .inl i then 1 else 0)
  | _, _, .nil, i => by simp [walkPerturbation]
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ hadj q, i => by
    simp only [walkPerturbation, Matrix.add_apply, Finset.sum_add_distrib]
    rw [stepMatrix_row_sum hadj i, walkPerturbation_row_sum q i]
    ring

private lemma walkPerturbation_col_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι κ ℝ} :
    ∀ {u v : ι ⊕ κ} (p : (primaryBipartiteGraph M).Walk u v) (j : κ),
      ∑ i : ι, walkPerturbation p i j =
        (if v = .inr j then (1 : ℝ) else 0) - (if u = .inr j then 1 else 0)
  | _, _, .nil, j => by simp [walkPerturbation]
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ hadj q, j => by
    simp only [walkPerturbation, Matrix.add_apply, Finset.sum_add_distrib]
    rw [stepMatrix_col_sum hadj j, walkPerturbation_col_sum q j]
    ring

private lemma stepMatrix_eq_zero_of_ne_edge {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {x y : ι ⊕ κ} {i : ι} {j : κ} (hne : s(x, y) ≠ s(Sum.inl i, Sum.inr j)) :
    stepMatrix x y i j = 0 := by
  cases x with
  | inl i₀ =>
    cases y with
    | inl _ => rfl
    | inr j₀ =>
      rcases eq_or_ne i₀ i with rfl | hi
      · rcases eq_or_ne j₀ j with rfl | hj
        · exact (hne rfl).elim
        · simp [stepMatrix, Matrix.single, hj]
      · simp [stepMatrix, Matrix.single, hi]
  | inr j₀ =>
    cases y with
    | inl i₀ =>
      rcases eq_or_ne i₀ i with rfl | hi
      · rcases eq_or_ne j₀ j with rfl | hj
        · exact (hne Sym2.eq_swap).elim
        · simp [stepMatrix, Matrix.single, hj]
      · simp [stepMatrix, Matrix.single, hi]
    | inr _ => rfl

private lemma stepMatrix_eq_neg_one_or_one_of_eq_edge {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {x y : ι ⊕ κ} {i : ι} {j : κ} (heq : s(x, y) = s(Sum.inl i, Sum.inr j)) :
    stepMatrix x y i j = -1 ∨ stepMatrix x y i j = 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; simp [stepMatrix]
  · left; simp [stepMatrix]

private lemma walkPerturbation_eq_zero_of_notMem_edges {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] {G : SimpleGraph (ι ⊕ κ)} :
    ∀ {u v : ι ⊕ κ} (p : G.Walk u v) {i : ι} {j : κ},
      s(Sum.inl i, Sum.inr j) ∉ p.edges → walkPerturbation p i j = 0
  | _, _, .nil, _, _, _ => rfl
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ _ q, _, _, hnot => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    simp only [walkPerturbation, Matrix.add_apply]
    rw [stepMatrix_eq_zero_of_ne_edge (Ne.symm hnot.1),
      walkPerturbation_eq_zero_of_notMem_edges q hnot.2, add_zero]

private lemma walkPerturbation_trail_values {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {G : SimpleGraph (ι ⊕ κ)} :
    ∀ {u v : ι ⊕ κ} {p : G.Walk u v}, p.IsTrail → ∀ (i : ι) (j : κ),
      walkPerturbation p i j = -1 ∨ walkPerturbation p i j = 0 ∨ walkPerturbation p i j = 1
  | _, _, .nil, _, _, _ => .inr (.inl rfl)
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ _ q, hp, i, j => by
    have hnodup : (SimpleGraph.Walk.cons ‹_› q).edges.Nodup := hp.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hq : q.IsTrail := ⟨hnodup.2⟩
    simp only [walkPerturbation, Matrix.add_apply]
    by_cases he : s(x, y) = s(Sum.inl i, Sum.inr j)
    · rw [walkPerturbation_eq_zero_of_notMem_edges q (he ▸ hnodup.1), add_zero]
      rcases stepMatrix_eq_neg_one_or_one_of_eq_edge he with h1 | h1
      · exact .inl h1
      · exact .inr (.inr h1)
    · rw [stepMatrix_eq_zero_of_ne_edge he, zero_add]
      exact walkPerturbation_trail_values hq i j

private lemma exists_cycle_perturbation {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix ι κ ℝ} (hNotAc : ¬ (primaryBipartiteGraph M).IsAcyclic) :
    ∃ Δ : Matrix ι κ ℝ,
      (∃ i j, Δ i j ≠ 0) ∧
      (∀ i j, Δ i j = -1 ∨ Δ i j = 0 ∨ Δ i j = 1) ∧
      (∀ i j, Δ i j ≠ 0 → M i j ≠ 0) ∧
      (∀ i, ∑ j, Δ i j = 0) ∧
      (∀ j, ∑ i, Δ i j = 0) := by
  classical
  obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNotAc
  refine ⟨walkPerturbation c, ?_, walkPerturbation_trail_values hc.isTrail, ?_, ?_, ?_⟩
  · cases c with
    | nil => exact (SimpleGraph.Walk.not_isCycle_nil hc).elim
    | @cons _ y _ hadj q =>
      have hnodup : (SimpleGraph.Walk.cons hadj q).edges.Nodup := hc.isTrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      cases u with
      | inl i₀ =>
        cases y with
        | inl _ => exact hadj.elim
        | inr j₀ =>
          refine ⟨i₀, j₀, ?_⟩
          simp only [walkPerturbation, Matrix.add_apply,
            walkPerturbation_eq_zero_of_notMem_edges q hnodup.1, add_zero, stepMatrix,
            Matrix.single_apply, and_self, ↓reduceIte]
          norm_num
      | inr j₀ =>
        cases y with
        | inl i₀ =>
          refine ⟨i₀, j₀, ?_⟩
          have hnot : s(Sum.inl i₀, Sum.inr j₀) ∉ q.edges := Sym2.eq_swap ▸ hnodup.1
          simp only [walkPerturbation, Matrix.add_apply,
            walkPerturbation_eq_zero_of_notMem_edges q hnot, add_zero, stepMatrix,
            Matrix.single_apply, and_self, ↓reduceIte]
          norm_num
        | inr _ => exact hadj.elim
  · intro i j hne
    have hmem : s(Sum.inl i, Sum.inr j) ∈ c.edges :=
      by_contra fun hnot ↦ hne (walkPerturbation_eq_zero_of_notMem_edges c hnot)
    exact primaryBipartiteGraph_adj_inl_inr.mp (c.edges_subset_edgeSet hmem)
  · exact fun i ↦ by simpa using walkPerturbation_row_sum c i
  · exact fun j ↦ by simpa using walkPerturbation_col_sum c j

private lemma eq_zero_of_row_col_sum_zero_of_isAcyclic {ι κ : Type*} [Fintype ι] [Fintype κ]
    {D : Matrix ι κ ℝ} (hAc : (primaryBipartiteGraph D).IsAcyclic)
    (hrow : ∀ i, ∑ j, D i j = 0) (hcol : ∀ j, ∑ i, D i j = 0) : D = 0 := by
  by_contra hne0
  obtain ⟨i₀, hdi₀⟩ := Function.ne_iff.mp hne0
  obtain ⟨j₀, hdij₀⟩ := Function.ne_iff.mp hdi₀
  have : Nonempty (ι ⊕ κ) := ⟨.inl i₀⟩
  let G := primaryBipartiteGraph D
  have : Finite G.edgeSet := Set.toFinite _
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hadj₀ : G.Adj (.inl i₀) (.inr j₀) := primaryBipartiteGraph_adj_inl_inr.mpr hdij₀
  have hp_pos : 1 ≤ p.length :=
    hmax (.inl i₀) (.inr j₀) (.cons hadj₀ .nil) (SimpleGraph.Adj.isPath_toWalk hadj₀)
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr hp_pos
  have hadj_snd : G.Adj u p.snd := p.adj_snd hnil
  have huniq : ∀ w, G.Adj u w → w = p.snd := by
    intro w hadj
    have hw_mem : w ∈ p.support := by
      by_contra hw_not
      have hle := hmax w v (.cons hadj.symm p) (hp.cons hw_not)
      simp only [SimpleGraph.Walk.length_cons] at hle; omega
    exact hAc.eq_snd_of_adj_start hp hadj hw_mem
  cases u with
  | inl i =>
    cases hs : p.snd with
    | inl _ => exact primaryBipartiteGraph_not_adj_inl_inl (hs ▸ hadj_snd)
    | inr j =>
      have hDij : D i j ≠ 0 := primaryBipartiteGraph_adj_inl_inr.mp (hs ▸ hadj_snd)
      have hsingle : ∑ j', D i j' = D i j :=
        Finset.sum_eq_single j
          (fun j' _ hjj' ↦ by_contra fun hne' ↦
            hjj' (Sum.inr.inj ((huniq (.inr j')
              (primaryBipartiteGraph_adj_inl_inr.mpr hne')).trans hs)))
          (fun h ↦ (h (Finset.mem_univ j)).elim)
      exact hDij (hsingle.symm.trans (hrow i))
  | inr j =>
    cases hs : p.snd with
    | inl i =>
      have hDij : D i j ≠ 0 := primaryBipartiteGraph_adj_inr_inl.mp (hs ▸ hadj_snd)
      have hsingle : ∑ i', D i' j = D i j :=
        Finset.sum_eq_single i
          (fun i' _ hii' ↦ by_contra fun hne' ↦
            hii' (Sum.inl.inj ((huniq (.inl i')
              (primaryBipartiteGraph_adj_inr_inl.mpr hne')).trans hs)))
          (fun h ↦ (h (Finset.mem_univ i)).elim)
      exact hDij (hsingle.symm.trans (hcol j))
    | inr _ => exact primaryBipartiteGraph_not_adj_inr_inr (hs ▸ hadj_snd)

/-- **Vertex Characterization of the Kantorovich Coupling Polytope**: a real matrix `P` is an
extreme point of `couplingRegion a b` if and only if `P ∈ couplingRegion a b` and its primary
bipartite support graph `primaryBipartiteGraph P` is acyclic. -/
theorem mem_extremePoints_couplingRegion_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ (couplingRegion a b).extremePoints ℝ ↔
      P ∈ couplingRegion a b ∧ (primaryBipartiteGraph P).IsAcyclic := by
  rw [mem_extremePoints_iff_left]
  refine ⟨fun ⟨hP, hext⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, hAc⟩ ↦ ⟨hP, fun P₁ hP₁ P₂ hP₂ hseg ↦ ?_⟩⟩
  · by_contra hNotAc
    classical
    obtain ⟨Δ, ⟨i₀, j₀, hΔ₀⟩, hvals, hsupp, hrow, hcol⟩ := exists_cycle_perturbation hNotAc
    let S : Finset (ι × κ) := Finset.univ.filter fun p ↦ Δ p.1 p.2 ≠ 0
    have hSne : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ₀⟩⟩
    obtain ⟨pMin, hpMinS, hpMin⟩ := Finset.exists_min_image S (fun p ↦ P p.1 p.2) hSne
    set ε : ℝ := P pMin.1 pMin.2
    have hΔpMin : Δ pMin.1 pMin.2 ≠ 0 := (Finset.mem_filter.mp hpMinS).2
    have hε_pos : 0 < ε :=
      lt_of_le_of_ne (nonneg_of_mem_couplingRegion hP pMin.1 pMin.2) (Ne.symm (hsupp _ _ hΔpMin))
    have hpert {s : ℝ} (hs : -ε ≤ s ∧ s ≤ ε) : P + s • Δ ∈ couplingRegion a b := by
      rw [mem_couplingRegion_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rcases hvals i j with h1 | h0 | h1
        · have hle : ε ≤ P i j :=
            hpMin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; norm_num⟩)
          rw [h1]; linarith
        · rw [h0, mul_zero, add_zero]; exact nonneg_of_mem_couplingRegion hP i j
        · have hle : ε ≤ P i j :=
            hpMin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1]; norm_num⟩)
          rw [h1]; linarith
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hrow i, mul_zero, add_zero]
        exact row_sum_of_mem_couplingRegion hP i
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hcol j, mul_zero, add_zero]
        exact col_sum_of_mem_couplingRegion hP j
    have hminus : P - ε • Δ ∈ couplingRegion a b := by
      simpa [sub_eq_add_neg, neg_smul] using hpert (s := -ε) ⟨le_rfl, by linarith⟩
    have hplus : P + ε • Δ ∈ couplingRegion a b := hpert (s := ε) ⟨by linarith, le_rfl⟩
    have hmem_seg : P ∈ openSegment ℝ (P - ε • Δ) (P + ε • Δ) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩
    have heq := hext (P - ε • Δ) hminus (P + ε • Δ) hplus hmem_seg
    have hentry := congrArg (fun M : Matrix ι κ ℝ ↦ M i₀ j₀) heq
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_self, mul_eq_zero] at hentry
    exact hentry.elim hε_pos.ne' hΔ₀
  · rcases hseg with ⟨u, v, hu, hv, huv, huvP⟩
    have hzero (i : ι) (j : κ) (hPij0 : P i j = 0) : (P₁ - P₂) i j = 0 := by
      have hcomb : u * P₁ i j + v * P₂ i j = 0 := by
        simpa [hPij0] using congrArg (fun M : Matrix ι κ ℝ ↦ M i j) huvP
      have h1nonneg : 0 ≤ u * P₁ i j := mul_nonneg hu.le (nonneg_of_mem_couplingRegion hP₁ i j)
      have h2nonneg : 0 ≤ v * P₂ i j := mul_nonneg hv.le (nonneg_of_mem_couplingRegion hP₂ i j)
      have hP₁0 : P₁ i j = 0 := (mul_eq_zero.mp (by linarith : u * P₁ i j = 0)).resolve_left hu.ne'
      have hP₂0 : P₂ i j = 0 := (mul_eq_zero.mp (by linarith : v * P₂ i j = 0)).resolve_left hv.ne'
      simp [hP₁0, hP₂0]
    have hle : primaryBipartiteGraph (P₁ - P₂) ≤ primaryBipartiteGraph P := by
      intro x y hadj
      cases x <;> cases y
      · exact hadj.elim
      · exact fun h0 ↦ primaryBipartiteGraph_adj_inl_inr.mp hadj (hzero _ _ h0)
      · exact fun h0 ↦ primaryBipartiteGraph_adj_inr_inl.mp hadj (hzero _ _ h0)
      · exact hadj.elim
    have hD0 : P₁ - P₂ = 0 :=
      eq_zero_of_row_col_sum_zero_of_isAcyclic (hAc.anti hle)
        (fun i ↦ by
          simp only [Matrix.sub_apply, Finset.sum_sub_distrib,
            row_sum_of_mem_couplingRegion hP₁ i, row_sum_of_mem_couplingRegion hP₂ i, sub_self])
        (fun j ↦ by
          simp only [Matrix.sub_apply, Finset.sum_sub_distrib,
            col_sum_of_mem_couplingRegion hP₁ j, col_sum_of_mem_couplingRegion hP₂ j, sub_self])
    have hP₁P₂ : P₁ = P₂ := sub_eq_zero.mp hD0
    rw [← huvP, ← hP₁P₂, ← add_smul, huv, one_smul]

/-- The primary bipartite graph of any extreme point of `couplingRegion a b` is acyclic. -/
theorem isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    (primaryBipartiteGraph P).IsAcyclic :=
  (mem_extremePoints_couplingRegion_iff.mp hP).2

/-- On a nonempty vertex set `ι ⊕ κ`, every extreme point `P` of `couplingRegion a b` satisfies
`P.nnz + 1 ≤ Fintype.card ι + Fintype.card κ`. -/
theorem nnz_add_one_le_of_mem_extremePoints_couplingRegion
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty (ι ⊕ κ)]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    P.nnz + 1 ≤ Fintype.card ι + Fintype.card κ :=
  nnz_add_one_le_of_isAcyclic_primaryBipartiteGraph
    (isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion hP)

/-- Every extreme point `P` of `couplingRegion a b` has at most
`Fintype.card ι + Fintype.card κ - 1` nonzero entries. -/
theorem nnz_le_of_mem_extremePoints_couplingRegion
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 :=
  nnz_le_of_isAcyclic_primaryBipartiteGraph
    (isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion hP)

end ExtremePoints

/-! ### 2. Cycle-Cancelling Purification and Sparse Optimal Vertex Couplings -/

section OptimalVertexExistence

private lemma exists_strict_nnz_reduction_of_not_isAcyclic {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ couplingRegion a b) (hNotAc : ¬ (primaryBipartiteGraph P).IsAcyclic) :
    ∃ P' : Matrix ι κ ℝ,
      P' ∈ couplingRegion a b ∧
      P'.supportPattern ⊂ P.supportPattern ∧
      P'.nnz < P.nnz ∧
      otObjective C P' ≤ otObjective C P := by
  classical
  obtain ⟨Δ, ⟨i₀, j₀, hΔ₀⟩, hvals, hsupp, hrow, hcol⟩ := exists_cycle_perturbation hNotAc
  let D : Matrix ι κ ℝ := if otObjective C Δ ≤ 0 then Δ else -Δ
  have hD_obj : otObjective C D ≤ 0 := by
    dsimp only [D]
    split_ifs with hle
    · exact hle
    · rw [← neg_one_smul ℝ Δ, otObjective_smul_right]
      linarith
  have hD_ne : ∃ i j, D i j ≠ 0 := by
    refine ⟨i₀, j₀, ?_⟩
    dsimp only [D]; split_ifs <;> simp [hΔ₀]
  have hD_vals (i : ι) (j : κ) : D i j = -1 ∨ D i j = 0 ∨ D i j = 1 := by
    dsimp only [D]
    split_ifs
    · exact hvals i j
    · simp only [Matrix.neg_apply]
      rcases hvals i j with h1 | h0 | h1
      · right; right; rw [h1]; norm_num
      · right; left; rw [h0]; norm_num
      · left; rw [h1]
  have hD_supp (i : ι) (j : κ) (hne : D i j ≠ 0) : P i j ≠ 0 := by
    apply hsupp i j
    dsimp only [D] at hne
    split_ifs at hne with h
    · exact hne
    · simpa using hne
  have hD_row (i : ι) : ∑ j, D i j = 0 := by
    dsimp only [D]; split_ifs <;> simp [hrow i]
  have hD_col (j : κ) : ∑ i, D i j = 0 := by
    dsimp only [D]; split_ifs <;> simp [hcol j]
  have hex_neg : ∃ i₁ j₁, D i₁ j₁ = -1 := by
    by_contra! hno
    have hD_nonneg (i : ι) (j : κ) : 0 ≤ D i j := by
      rcases hD_vals i j with h1 | h0 | h1
      · exact (hno i j h1).elim
      · linarith
      · linarith
    obtain ⟨i₂, j₂, hD₂⟩ := hD_ne
    have hsum0 : ∑ j, D i₂ j = 0 := hD_row i₂
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hD_nonneg i₂ j).mp hsum0
    exact hD₂ (hall0 j₂ (Finset.mem_univ j₂))
  obtain ⟨i₁, j₁, hD₁⟩ := hex_neg
  let S : Finset (ι × κ) := Finset.univ.filter fun p ↦ D p.1 p.2 = -1
  have hSne : S.Nonempty := ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₁⟩⟩
  obtain ⟨pMin, hpMinS, hpMin⟩ := Finset.exists_min_image S (fun p ↦ P p.1 p.2) hSne
  set t : ℝ := P pMin.1 pMin.2
  have hDpMin : D pMin.1 pMin.2 = -1 := (Finset.mem_filter.mp hpMinS).2
  have ht_ne : t ≠ 0 := hD_supp pMin.1 pMin.2 (by rw [hDpMin]; norm_num)
  have ht_pos : 0 < t :=
    lt_of_le_of_ne (nonneg_of_mem_couplingRegion hP pMin.1 pMin.2) (Ne.symm ht_ne)
  let P' : Matrix ι κ ℝ := P + t • D
  have hP'_mem : P' ∈ couplingRegion a b := by
    rw [mem_couplingRegion_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [P', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rcases hD_vals i j with h1 | h0 | h1
      · have hle : t ≤ P i j :=
          hpMin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        rw [h1]; linarith
      · rw [h0, mul_zero, add_zero]; exact nonneg_of_mem_couplingRegion hP i j
      · rw [h1]; linarith [nonneg_of_mem_couplingRegion hP i j]
    · simp only [P', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hD_row i, mul_zero, add_zero]
      exact row_sum_of_mem_couplingRegion hP i
    · simp only [P', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hD_col j, mul_zero, add_zero]
      exact col_sum_of_mem_couplingRegion hP j
  have hsub : P'.supportPattern ⊆ P.supportPattern := by
    rintro ⟨i, j⟩ hmem
    rw [Matrix.mem_supportPattern_iff] at hmem ⊢
    intro hPij0
    have hDij0 : D i j = 0 := by_contra fun hne ↦ hD_supp i j hne hPij0
    exact hmem (by simp [P', hPij0, hDij0])
  have hssub : P'.supportPattern ⊂ P.supportPattern := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hp_in : pMin ∈ P.supportPattern := Matrix.mem_supportPattern_iff.mpr ht_ne
    have hp_not : pMin ∉ P'.supportPattern := by
      rw [Matrix.mem_supportPattern_iff]
      simp only [P', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hDpMin]
      change t + t * -1 ≠ 0 → False
      intro h; apply h; ring
    exact hp_not (heq.symm ▸ hp_in)
  have hnnz : P'.nnz < P.nnz := by
    rw [Matrix.nnz_def, Matrix.nnz_def]
    exact Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hobj : otObjective C P' ≤ otObjective C P := by
    rw [otObjective_add_right, otObjective_smul_right]
    have hnonpos : t * otObjective C D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hD_obj
    linarith
  exact ⟨P', hP'_mem, hssub, hnnz, hobj⟩

/-- **Cycle-Cancelling Vertex Purification**: every feasible coupling `P₀ ∈ couplingRegion a b`
dominates an extreme point `P ∈ (couplingRegion a b).extremePoints ℝ` supported within
`P₀.supportPattern` whose objective cost `otObjective C P` does not exceed `otObjective C P₀`. -/
theorem exists_mem_extremePoints_couplingRegion_le_otObjective
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (C : Matrix ι κ ℝ) {P₀ : Matrix ι κ ℝ} (hP₀ : P₀ ∈ couplingRegion a b) :
    ∃ P : Matrix ι κ ℝ,
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      P.supportPattern ⊆ P₀.supportPattern ∧
      otObjective C P ≤ otObjective C P₀ := by
  suffices h : ∀ k : ℕ, ∀ Q : Matrix ι κ ℝ, Q.nnz = k → Q ∈ couplingRegion a b →
      ∃ P : Matrix ι κ ℝ,
        P ∈ (couplingRegion a b).extremePoints ℝ ∧
        P.supportPattern ⊆ Q.supportPattern ∧
        otObjective C P ≤ otObjective C Q from
    h P₀.nnz P₀ rfl hP₀
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro Q hk hQ
    by_cases hAc : (primaryBipartiteGraph Q).IsAcyclic
    · exact ⟨Q, mem_extremePoints_couplingRegion_iff.mpr ⟨hQ, hAc⟩, Set.Subset.rfl, le_rfl⟩
    · obtain ⟨Q', hQ', hssub, hnnz, hobj⟩ := exists_strict_nnz_reduction_of_not_isAcyclic C hQ hAc
      obtain ⟨P, hPext, hPsub, hPobj⟩ := ih Q'.nnz (hk ▸ hnnz) Q' rfl hQ'
      exact ⟨P, hPext, hPsub.trans hssub.subset, hPobj.trans hobj⟩

/-- Whenever `couplingRegion a b` is nonempty, its set of extreme points is nonempty. -/
theorem exists_mem_extremePoints_couplingRegion {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (hne : (couplingRegion a b).Nonempty) :
    ((couplingRegion a b).extremePoints ℝ).Nonempty := by
  obtain ⟨P₀, hP₀⟩ := hne
  obtain ⟨P, hP, _, _⟩ := exists_mem_extremePoints_couplingRegion_le_otObjective 0 hP₀
  exact ⟨P, hP⟩

/-- **Attainment of an Optimal Extreme-Point Coupling**: for any marginals `a`, `b` with
`(couplingRegion a b).Nonempty` and any cost matrix `C`, there exists an optimal coupling `P` that
is an extreme point of `couplingRegion a b`. -/
theorem exists_isOptimalCoupling_mem_extremePoints {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ) (hne : (couplingRegion a b).Nonempty) :
    ∃ P : Matrix ι κ ℝ,
      IsOptimalCoupling a b C P ∧ P ∈ (couplingRegion a b).extremePoints ℝ := by
  obtain ⟨P₀, hP₀⟩ := exists_isOptimalCoupling C hne
  obtain ⟨P, hPext, _, hle⟩ :=
    exists_mem_extremePoints_couplingRegion_le_otObjective C hP₀.mem_couplingRegion
  have hPmem : P ∈ couplingRegion a b := extremePoints_subset hPext
  exact ⟨P, isOptimalCoupling_iff.mpr ⟨hPmem, fun Q hQ ↦ hle.trans (hP₀.otObjective_le hQ)⟩, hPext⟩

/-- **Existence of a Sparse Acyclic Optimal Coupling**: whenever `couplingRegion a b` is nonempty,
there exists an optimal Kantorovich coupling `P` that is an extreme point of `couplingRegion a b`,
has acyclic primary bipartite graph, and contains at most `Fintype.card ι + Fintype.card κ - 1`
nonzero entries. -/
theorem exists_isOptimalCoupling_isAcyclic_and_nnz_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ) (hne : (couplingRegion a b).Nonempty) :
    ∃ P : Matrix ι κ ℝ,
      IsOptimalCoupling a b C P ∧
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      (primaryBipartiteGraph P).IsAcyclic ∧
      P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 := by
  obtain ⟨P, hOpt, hExt⟩ := exists_isOptimalCoupling_mem_extremePoints C hne
  exact ⟨P, hOpt, hExt,
    isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion hExt,
    nnz_le_of_mem_extremePoints_couplingRegion hExt⟩

end OptimalVertexExistence

/-! ### 3. Indicator Pattern Matrix `optimalPatternMatrix` and Chordal Gram Sparsity -/

section OptimalPatternChordality

/-- The binary positivity indicator matrix `Matrix.of (fun i j ↦ if 0 < P i j then 1 else 0)`
representing the limiting interior-point scaling sparsity pattern $\hat{\mathcal{V}}$ of a coupling
matrix `P`. -/
noncomputable def optimalPatternMatrix {ι κ : Type*} (P : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if 0 < P i j then 1 else 0

/-- Definitional expansion of `optimalPatternMatrix`. -/
theorem optimalPatternMatrix_def {ι κ : Type*} (P : Matrix ι κ ℝ) :
    optimalPatternMatrix P = Matrix.of fun i j ↦ if 0 < P i j then 1 else 0 := rfl

@[simp, grind =]
theorem optimalPatternMatrix_apply {ι κ : Type*} (P : Matrix ι κ ℝ) (i : ι) (j : κ) :
    optimalPatternMatrix P i j = if 0 < P i j then 1 else 0 := rfl

/-- Transposition commutes with `optimalPatternMatrix`. -/
@[simp, grind =]
theorem optimalPatternMatrix_transpose {ι κ : Type*} (P : Matrix ι κ ℝ) :
    (optimalPatternMatrix P)ᵀ = optimalPatternMatrix Pᵀ := by
  ext j i; rfl

/-- Every entry of `optimalPatternMatrix P` is nonnegative. -/
theorem optimalPatternMatrix_nonneg {ι κ : Type*} (P : Matrix ι κ ℝ) (i : ι) (j : κ) :
    0 ≤ optimalPatternMatrix P i j := by
  rw [optimalPatternMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of `optimalPatternMatrix P` is at most `1`. -/
theorem optimalPatternMatrix_le_one {ι κ : Type*} (P : Matrix ι κ ℝ) (i : ι) (j : κ) :
    optimalPatternMatrix P i j ≤ 1 := by
  rw [optimalPatternMatrix_apply]; split_ifs <;> norm_num

/-- An entry of `optimalPatternMatrix P` is nonzero if and only if `0 < P i j`. -/
@[grind =]
theorem optimalPatternMatrix_ne_zero_iff {ι κ : Type*} {P : Matrix ι κ ℝ} {i : ι} {j : κ} :
    optimalPatternMatrix P i j ≠ 0 ↔ 0 < P i j := by
  rw [optimalPatternMatrix_apply]
  split_ifs with h <;> simp [h]

/-- For an entrywise nonnegative matrix `P`, `optimalPatternMatrix P` has the exact same
`supportPattern` as `P`. -/
theorem optimalPatternMatrix_supportPattern_of_nonneg {ι κ : Type*} {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    (optimalPatternMatrix P).supportPattern = P.supportPattern := by
  ext ⟨i, j⟩
  rw [Matrix.mem_supportPattern_iff, Matrix.mem_supportPattern_iff,
    optimalPatternMatrix_ne_zero_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hP i j) (Ne.symm hne)⟩

/-- For an entrywise nonnegative matrix `P`, `(optimalPatternMatrix P).nnz = P.nnz`. -/
theorem optimalPatternMatrix_nnz_of_nonneg {ι κ : Type*} {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    (optimalPatternMatrix P).nnz = P.nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def, optimalPatternMatrix_supportPattern_of_nonneg hP]

/-- For an entrywise nonnegative matrix `P`, `primaryBipartiteGraph (optimalPatternMatrix P)`
coincides with `primaryBipartiteGraph P`. -/
theorem primaryBipartiteGraph_optimalPatternMatrix_of_nonneg {ι κ : Type*} {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    primaryBipartiteGraph (optimalPatternMatrix P) = primaryBipartiteGraph P :=
  primaryBipartiteGraph_congr_supportPattern (optimalPatternMatrix_supportPattern_of_nonneg hP)

/-- For an entrywise nonnegative matrix `P`, `secondaryGraph (optimalPatternMatrix P)` coincides
with `secondaryGraph P`. -/
theorem secondaryGraph_optimalPatternMatrix_of_nonneg {ι κ : Type*} {P : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    secondaryGraph (optimalPatternMatrix P) = secondaryGraph P := by
  have hentry (i : ι) (j : κ) : optimalPatternMatrix P i j ≠ 0 ↔ P i j ≠ 0 := by
    simpa [Matrix.mem_supportPattern_iff] using
      Set.ext_iff.mp (optimalPatternMatrix_supportPattern_of_nonneg hP) (i, j)
  ext i₁ i₂
  simp only [secondaryGraph_adj, hentry]

/-- For any entrywise nonnegative matrix `V`, the undirected off-diagonal sparsity graph of
`optimalPatternMatrix V * (optimalPatternMatrix V)ᵀ` equals `matrixSparsityGraph (V * Vᵀ)`. -/
theorem matrixSparsityGraph_optimalPatternMatrix_mul_transpose_of_nonneg {ι κ : Type*} [Fintype κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) :
    matrixSparsityGraph (optimalPatternMatrix V * (optimalPatternMatrix V)ᵀ) =
      matrixSparsityGraph (V * Vᵀ) := by
  rw [matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_nonneg (optimalPatternMatrix_nonneg V),
    matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_nonneg hV,
    secondaryGraph_optimalPatternMatrix_of_nonneg hV]

/-- For any entrywise nonnegative matrix `V`, the undirected off-diagonal sparsity graph of
`(optimalPatternMatrix V)ᵀ * optimalPatternMatrix V` equals `matrixSparsityGraph (Vᵀ * V)`. -/
theorem matrixSparsityGraph_transpose_optimalPatternMatrix_mul_of_nonneg {ι κ : Type*} [Fintype ι]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) :
    matrixSparsityGraph ((optimalPatternMatrix V)ᵀ * optimalPatternMatrix V) =
      matrixSparsityGraph (Vᵀ * V) := by
  have hVT : ∀ j i, 0 ≤ Vᵀ j i := fun j i ↦ hV i j
  simpa only [optimalPatternMatrix_transpose, Matrix.transpose_transpose] using
    matrixSparsityGraph_optimalPatternMatrix_mul_transpose_of_nonneg hVT

/-- **Chordal Sparsity of $\hat{\mathcal{V}}\hat{\mathcal{V}}^T$ under Acyclic Primary Support**:
if `P : Matrix ι κ ℝ` is entrywise nonnegative and `primaryBipartiteGraph P` is acyclic, then
`optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ` has chordal sparsity pattern. -/
theorem hasChordalSparsity_optimalPatternMatrix_mul_transpose_of_isAcyclic
    {ι κ : Type*} [Fintype κ] {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hAc : (primaryBipartiteGraph P).IsAcyclic) :
    HasChordalSparsity (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ) := by
  have hAcV : (primaryBipartiteGraph (optimalPatternMatrix P)).IsAcyclic := by
    rwa [primaryBipartiteGraph_optimalPatternMatrix_of_nonneg hP]
  exact hasChordalSparsity_mul_transpose_of_isAcyclic hAcV

/-- **Chordal Sparsity of $\hat{\mathcal{V}}^T\hat{\mathcal{V}}$ under Acyclic Primary Support**:
if `P : Matrix ι κ ℝ` is entrywise nonnegative and `primaryBipartiteGraph P` is acyclic, then
`(optimalPatternMatrix P)ᵀ * optimalPatternMatrix P` has chordal sparsity pattern. -/
theorem hasChordalSparsity_transpose_optimalPatternMatrix_mul_of_isAcyclic
    {ι κ : Type*} [Fintype ι] {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hAc : (primaryBipartiteGraph P).IsAcyclic) :
    HasChordalSparsity ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P) := by
  have hAcV : (primaryBipartiteGraph (optimalPatternMatrix P)).IsAcyclic := by
    rwa [primaryBipartiteGraph_optimalPatternMatrix_of_nonneg hP]
  exact hasChordalSparsity_transpose_mul_of_isAcyclic hAcV

/-- At any extreme point `P` of `couplingRegion a b`, both `P * Pᵀ` and `Pᵀ * P` have chordal
sparsity patterns. -/
theorem hasChordalSparsity_gram_of_mem_extremePoints
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    HasChordalSparsity (P * Pᵀ) ∧ HasChordalSparsity (Pᵀ * P) := by
  have hAc := isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion hP
  exact ⟨hasChordalSparsity_mul_transpose_of_isAcyclic hAc,
    hasChordalSparsity_transpose_mul_of_isAcyclic hAc⟩

/-- **Chordal Gram Sparsity at Any Coupling Polytope Vertex**: for every extreme point
`P ∈ (couplingRegion a b).extremePoints ℝ`, both
`optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ` and
`(optimalPatternMatrix P)ᵀ * optimalPatternMatrix P` have chordal sparsity patterns. -/
theorem hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    HasChordalSparsity (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ) ∧
      HasChordalSparsity ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P) := by
  obtain ⟨hPmem, hAc⟩ := mem_extremePoints_couplingRegion_iff.mp hP
  have hnn := nonneg_of_mem_couplingRegion hPmem
  exact ⟨hasChordalSparsity_optimalPatternMatrix_mul_transpose_of_isAcyclic hnn hAc,
    hasChordalSparsity_transpose_optimalPatternMatrix_mul_of_isAcyclic hnn hAc⟩

/-- **Existence of an Optimal Coupling with Chordal Limiting Schur-Complement Patterns**:
whenever `couplingRegion a b` is nonempty, for any cost matrix `C` there exists an optimal coupling
`P` that is an extreme point of `couplingRegion a b`, has acyclic primary bipartite graph, satisfies
`P.nnz ≤ Fintype.card ι + Fintype.card κ - 1`, and has chordal sparsity patterns for both
`optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ` and
`(optimalPatternMatrix P)ᵀ * optimalPatternMatrix P`. -/
theorem exists_isOptimalCoupling_hasChordalSparsity_optimalPatternMatrix
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (C : Matrix ι κ ℝ) (hne : (couplingRegion a b).Nonempty) :
    ∃ P : Matrix ι κ ℝ,
      IsOptimalCoupling a b C P ∧
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      (primaryBipartiteGraph P).IsAcyclic ∧
      P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 ∧
      HasChordalSparsity (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ) ∧
      HasChordalSparsity ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P) := by
  obtain ⟨P, hOpt, hExt, hAc, hNnz⟩ := exists_isOptimalCoupling_isAcyclic_and_nnz_le C hne
  obtain ⟨hCh1, hCh2⟩ := hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints hExt
  exact ⟨P, hOpt, hExt, hAc, hNnz, hCh1, hCh2⟩

/-- **Zero-Fill-In Cholesky Factorization over $\hat{\mathcal{V}}\hat{\mathcal{V}}^T$**: at any
extreme point `P` of `couplingRegion a b` with strictly positive source marginals `∀ i, 0 < a i`,
every positive definite matrix `A : Matrix ι ι ℝ` supported within
`(optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ).supportPattern` admits a symmetric
permutation `σ` with zero Cholesky fill-in. -/
theorem exists_hasZeroFillInCholesky_optimalPatternMatrix_mul_transpose
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (ha : ∀ i, 0 < a i) (hP : P ∈ (couplingRegion a b).extremePoints ℝ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hSub : A.supportPattern ⊆
      (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ).supportPattern) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι,
      HasZeroFillInCholesky
        (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ).supportPattern hA σ := by
  set V := optimalPatternMatrix P
  have hPmem : P ∈ couplingRegion a b := extremePoints_subset hP
  have hSymmMat : (V * Vᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSymm : ∀ i₁ i₂, (i₁, i₂) ∈ (V * Vᵀ).supportPattern →
      (i₂, i₁) ∈ (V * Vᵀ).supportPattern := by
    intro i₁ i₂ h
    rw [Matrix.mem_supportPattern_iff] at h ⊢
    rwa [hSymmMat.apply i₁ i₂]
  have hDiag : ∀ i, (i, i) ∈ (V * Vᵀ).supportPattern := by
    intro i
    rw [Matrix.mem_supportPattern_iff, Matrix.mul_apply]
    have hrow_ne : ∑ j, P i j ≠ 0 := by rw [row_sum_of_mem_couplingRegion hPmem i]; exact (ha i).ne'
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrow_ne
    have hPpos : 0 < P i j₀ :=
      lt_of_le_of_ne (nonneg_of_mem_couplingRegion hPmem i j₀) (Ne.symm hj₀)
    have hV1 : V i j₀ * Vᵀ j₀ i = 1 := by simp [V, optimalPatternMatrix_apply, hPpos]
    have hle : V i j₀ * Vᵀ j₀ i ≤ ∑ j : κ, V i j * Vᵀ j i :=
      Finset.single_le_sum (f := fun j ↦ V i j * Vᵀ j i)
        (fun j _ ↦ mul_nonneg (optimalPatternMatrix_nonneg P i j)
          (optimalPatternMatrix_nonneg P i j))
        (Finset.mem_univ j₀)
    linarith
  have hChordal : IsChordalPattern (V * Vᵀ).supportPattern :=
    hasChordalSparsity_iff_isChordalPattern.mp
      (hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints hP).1
  exact (isChordalPattern_iff_forall_posDef_subset_zeroFillIn hSymm hDiag).mp hChordal A hA hSub

/-- **Zero-Fill-In Cholesky Factorization over $\hat{\mathcal{V}}^T\hat{\mathcal{V}}$**: at any
extreme point `P` of `couplingRegion a b` with strictly positive target marginals `∀ j, 0 < b j`,
every positive definite matrix `A : Matrix κ κ ℝ` supported within
`((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P).supportPattern` admits a symmetric
permutation `σ` with zero Cholesky fill-in. -/
theorem exists_hasZeroFillInCholesky_transpose_optimalPatternMatrix_mul
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hb : ∀ j, 0 < b j) (hP : P ∈ (couplingRegion a b).extremePoints ℝ)
    {A : Matrix κ κ ℝ} (hA : A.PosDef)
    (hSub : A.supportPattern ⊆
      ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P).supportPattern) :
    ∃ σ : Fin (Fintype.card κ) ≃ κ,
      HasZeroFillInCholesky
        ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P).supportPattern hA σ := by
  obtain ⟨hPmem, hAc⟩ := mem_extremePoints_couplingRegion_iff.mp hP
  have hPT_mem : Pᵀ ∈ couplingRegion b a := by
    rw [mem_couplingRegion_iff_sum]
    exact ⟨fun j i ↦ nonneg_of_mem_couplingRegion hPmem i j,
      fun j ↦ col_sum_of_mem_couplingRegion hPmem j,
      fun i ↦ row_sum_of_mem_couplingRegion hPmem i⟩
  have hPT_ac : (primaryBipartiteGraph Pᵀ).IsAcyclic :=
    (primaryBipartiteGraph_transpose_iso P).isAcyclic_iff.mpr hAc
  have hPT_ext : Pᵀ ∈ (couplingRegion b a).extremePoints ℝ :=
    mem_extremePoints_couplingRegion_iff.mpr ⟨hPT_mem, hPT_ac⟩
  have heq : (optimalPatternMatrix P)ᵀ * optimalPatternMatrix P =
      optimalPatternMatrix Pᵀ * (optimalPatternMatrix Pᵀ)ᵀ := by
    rw [optimalPatternMatrix_transpose, optimalPatternMatrix_transpose, Matrix.transpose_transpose]
  rw [heq] at hSub ⊢
  exact exists_hasZeroFillInCholesky_optimalPatternMatrix_mul_transpose hb hPT_ext hA hSub

end OptimalPatternChordality

/-! ### 4. Pixel-Grid Sparsity Scaling and Non-Unique Optimal Face Sharpness Witness -/

section PixelGridAndSharpness

/-- Every vertex coupling on `PixelGrid res` has at most `2 * res ^ 2 - 1` nonzero entries. -/
theorem nnz_le_of_mem_extremePoints_pixelGrid {res : ℕ}
    {a b : PixelGrid res → ℝ} {P : Matrix (PixelGrid res) (PixelGrid res) ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    P.nnz ≤ 2 * res ^ 2 - 1 := by
  have h := nnz_le_of_mem_extremePoints_couplingRegion hP
  rwa [card_pixelGrid, ← two_mul] at h

/-- On `PixelGrid res`, whenever `couplingRegion a b` is nonempty, there exists an optimal vertex
coupling `P` with `P.nnz ≤ 2 * res ^ 2 - 1` and chordal Gram indicator sparsity patterns. -/
theorem exists_isOptimalCoupling_pixelGrid_nnz_le {res : ℕ}
    {a b : PixelGrid res → ℝ} (C : Matrix (PixelGrid res) (PixelGrid res) ℝ)
    (hne : (couplingRegion a b).Nonempty) :
    ∃ P : Matrix (PixelGrid res) (PixelGrid res) ℝ,
      IsOptimalCoupling a b C P ∧
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      (primaryBipartiteGraph P).IsAcyclic ∧
      P.nnz ≤ 2 * res ^ 2 - 1 ∧
      HasChordalSparsity (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ) ∧
      HasChordalSparsity ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P) := by
  obtain ⟨P, hOpt, hExt, hAc, _, hCh1, hCh2⟩ :=
    exists_isOptimalCoupling_hasChordalSparsity_optimalPatternMatrix C hne
  exact ⟨P, hOpt, hExt, hAc, nnz_le_of_mem_extremePoints_pixelGrid hExt, hCh1, hCh2⟩

/-- Doubling image side resolution multiplies the number of pixels by `4`. -/
theorem card_pixelGrid_two_mul (res : ℕ) :
    Fintype.card (PixelGrid (2 * res)) = 4 * Fintype.card (PixelGrid res) := by
  rw [card_pixelGrid, card_pixelGrid]; ring

/-- Doubling image side resolution multiplies the number of Kantorovich LP variables by `16`. -/
theorem card_pixelGrid_vars_two_mul (res : ℕ) :
    Fintype.card (PixelGrid (2 * res) × PixelGrid (2 * res)) =
      16 * Fintype.card (PixelGrid res × PixelGrid res) := by
  rw [card_pixelGrid_vars, card_pixelGrid_vars]; ring

/-- Doubling image side resolution multiplies the number of Kantorovich LP constraints by `4`. -/
theorem card_pixelGrid_constraints_two_mul (res : ℕ) :
    Fintype.card (PixelGrid (2 * res) ⊕ PixelGrid (2 * res)) =
      4 * Fintype.card (PixelGrid res ⊕ PixelGrid res) := by
  rw [card_pixelGrid_constraints, card_pixelGrid_constraints]; ring

/-- For `0 < res`, the relative nonzero density `P.nnz / res ^ 4` of any vertex coupling `P` on
`PixelGrid res` is bounded above by `2 / res ^ 2`. -/
theorem nnz_div_vars_le_of_mem_extremePoints_pixelGrid {res : ℕ} (hres : 0 < res)
    {a b : PixelGrid res → ℝ} {P : Matrix (PixelGrid res) (PixelGrid res) ℝ}
    (hP : P ∈ (couplingRegion a b).extremePoints ℝ) :
    (P.nnz : ℝ) / (Fintype.card (PixelGrid res × PixelGrid res) : ℝ) ≤
      2 / ((res : ℝ) ^ 2) := by
  have hnnz_nat : P.nnz ≤ 2 * res ^ 2 :=
    (nnz_le_of_mem_extremePoints_pixelGrid hP).trans (Nat.sub_le _ _)
  have hnnz : (P.nnz : ℝ) ≤ 2 * (res : ℝ) ^ 2 := by exact_mod_cast hnnz_nat
  have hr2 : (0 : ℝ) < (res : ℝ) ^ 2 := by positivity
  have hr4 : (res : ℝ) ^ 4 = (res : ℝ) ^ 2 * (res : ℝ) ^ 2 := by ring
  rw [card_pixelGrid_vars, Nat.cast_pow]
  calc
    (P.nnz : ℝ) / (res : ℝ) ^ 4 ≤ (2 * (res : ℝ) ^ 2) / ((res : ℝ) ^ 2 * (res : ℝ) ^ 2) := by
      rw [hr4]
      exact div_le_div_of_nonneg_right hnnz (by positivity)
    _ = 2 / (res : ℝ) ^ 2 := mul_div_mul_right 2 ((res : ℝ) ^ 2) hr2.ne'

private lemma isAcyclic_primaryBipartiteGraph_one (n : Type*) [DecidableEq n] :
    (primaryBipartiteGraph (1 : Matrix n n ℝ)).IsAcyclic := by
  intro u c hc
  let swap : n ⊕ n → n ⊕ n := Sum.elim Sum.inr Sum.inl
  have hadj_swap : ∀ {x y : n ⊕ n},
      (primaryBipartiteGraph (1 : Matrix n n ℝ)).Adj x y → y = swap x := by
    intro x y hadj
    cases x with
    | inl i =>
      cases y with
      | inl _ => exact hadj.elim
      | inr j =>
        rw [primaryBipartiteGraph_adj_inl_inr, Matrix.one_apply] at hadj
        split_ifs at hadj with hij
        · subst hij; rfl
        · exact (hadj rfl).elim
    | inr j =>
      cases y with
      | inl i =>
        rw [primaryBipartiteGraph_adj_inr_inl, Matrix.one_apply] at hadj
        split_ifs at hadj with hij
        · subst hij; rfl
        · exact (hadj rfl).elim
      | inr _ => exact hadj.elim
  have hswap_inv : ∀ x : n ⊕ n, swap (swap x) = x := by rintro (i | j) <;> rfl
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ y _ h₁ q =>
    cases q with
    | nil => simp at hlen
    | @cons _ z _ h₂ r =>
      have hy : y = swap u := hadj_swap h₁
      have hz : z = u := (hadj_swap h₂).trans (hy.symm ▸ hswap_inv u)
      subst hz
      have hnodup := hc.isTrail.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, Sym2.eq_swap, List.nodup_cons, List.mem_cons,
        true_or, not_true_eq_false, false_and] at hnodup

/-- Non-vertex feasible coupling on `Fin 4 × Fin 4` assigning weight `1 / 2` along the `8`-cycle
`j = i ∨ j = i + 1` of `K_{4, 4}`, with uniform row and column sums equal to `onesVec (Fin 4)`. -/
noncomputable def eightCycleCoupling : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0

/-- Definitional expansion of `eightCycleCoupling`. -/
theorem eightCycleCoupling_def :
    eightCycleCoupling =
      Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0 := rfl

@[simp, grind =]
theorem eightCycleCoupling_apply (i j : Fin 4) :
    eightCycleCoupling i j = if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0 := rfl

private lemma optimalPatternMatrix_eightCycleCoupling_apply (i j : Fin 4) :
    optimalPatternMatrix eightCycleCoupling i j = if j = i ∨ j = i + 1 then 1 else 0 := by
  rw [optimalPatternMatrix_apply, eightCycleCoupling_apply]
  split_ifs with h1 h2 h2 <;> linarith

/-- **Multiple-Optima Sharpness on `Fin 4 × Fin 4`**: for uniform marginals `onesVec (Fin 4)` and
zero cost matrix `0`, the optimal face contains both:
1. the vertex coupling `P = 1`, which belongs to `(couplingRegion a b).extremePoints ℝ`, has acyclic
   primary bipartite graph with `P.nnz = 4 ≤ 7`, and satisfies `HasChordalSparsity` for both
   `optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ` and
   `(optimalPatternMatrix P)ᵀ * optimalPatternMatrix P`; and
2. the non-vertex optimal coupling `eightCycleCoupling`, which has `eightCycleCoupling.nnz = 8`,
   cyclic primary bipartite graph, and non-chordal `cycleGraph 4` sparsity for both
   `optimalPatternMatrix eightCycleCoupling * (optimalPatternMatrix eightCycleCoupling)ᵀ` and
   `(optimalPatternMatrix eightCycleCoupling)ᵀ * optimalPatternMatrix eightCycleCoupling`. -/
theorem optimal_face_chordal_and_non_chordal_fin_four :
    let a : Fin 4 → ℝ := onesVec (Fin 4)
    let b : Fin 4 → ℝ := onesVec (Fin 4)
    let C : Matrix (Fin 4) (Fin 4) ℝ := 0
    let P : Matrix (Fin 4) (Fin 4) ℝ := 1
    IsOptimalCoupling a b C P ∧
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      (primaryBipartiteGraph P).IsAcyclic ∧
      P.nnz = 4 ∧
      HasChordalSparsity (optimalPatternMatrix P * (optimalPatternMatrix P)ᵀ) ∧
      HasChordalSparsity ((optimalPatternMatrix P)ᵀ * optimalPatternMatrix P) ∧
      IsOptimalCoupling a b C eightCycleCoupling ∧
      eightCycleCoupling ∉ (couplingRegion a b).extremePoints ℝ ∧
      ¬ (primaryBipartiteGraph eightCycleCoupling).IsAcyclic ∧
      eightCycleCoupling.nnz = 8 ∧
      ¬ HasChordalSparsity
        (optimalPatternMatrix eightCycleCoupling *
          (optimalPatternMatrix eightCycleCoupling)ᵀ) ∧
      ¬ HasChordalSparsity
        ((optimalPatternMatrix eightCycleCoupling)ᵀ *
          optimalPatternMatrix eightCycleCoupling) := by
  intro a b C P
  have hP_mem : P ∈ couplingRegion a b := by
    rw [mem_couplingRegion_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> norm_num [Fin.sum_univ_four, P, a]
    · fin_cases j <;> norm_num [Fin.sum_univ_four, P, b]
  have hP_opt : IsOptimalCoupling a b C P :=
    isOptimalCoupling_iff.mpr ⟨hP_mem, fun Q _ ↦ by simp [C]⟩
  have hP_ac : (primaryBipartiteGraph P).IsAcyclic := isAcyclic_primaryBipartiteGraph_one (Fin 4)
  have hP_ext : P ∈ (couplingRegion a b).extremePoints ℝ :=
    mem_extremePoints_couplingRegion_iff.mpr ⟨hP_mem, hP_ac⟩
  have hP_nnz : P.nnz = 4 := by
    have heq : P.supportPattern =
        (({(0, 0), (1, 1), (2, 2), (3, 3)} : Finset (Fin 4 × Fin 4)) : Set (Fin 4 × Fin 4)) := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff]
      fin_cases i <;> fin_cases j <;> simp [P]
    rw [Matrix.nnz_def, heq, Set.ncard_coe_finset]
    decide
  obtain ⟨hP_ch1, hP_ch2⟩ := hasChordalSparsity_optimalPatternMatrix_of_mem_extremePoints hP_ext
  have hQ_mem : eightCycleCoupling ∈ couplingRegion a b := by
    rw [mem_couplingRegion_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [eightCycleCoupling_apply]; split_ifs <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_four, eightCycleCoupling_apply, a]
    · fin_cases j <;> norm_num [Fin.sum_univ_four, eightCycleCoupling_apply, b]
  have hQ_opt : IsOptimalCoupling a b C eightCycleCoupling :=
    isOptimalCoupling_iff.mpr ⟨hQ_mem, fun Q _ ↦ by simp [C]⟩
  have hQ_nnz : eightCycleCoupling.nnz = 8 := by
    have heq : eightCycleCoupling.supportPattern =
        (({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 0)} :
          Finset (Fin 4 × Fin 4)) : Set (Fin 4 × Fin 4)) := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff]
      fin_cases i <;> fin_cases j <;> simp [eightCycleCoupling_apply]
    rw [Matrix.nnz_def, heq, Set.ncard_coe_finset]
    decide
  have hQ_notAc : ¬ (primaryBipartiteGraph eightCycleCoupling).IsAcyclic := by
    intro hAc
    have hle := nnz_le_of_isAcyclic_primaryBipartiteGraph hAc
    rw [hQ_nnz, Fintype.card_fin] at hle
    omega
  have hQ_notExt : eightCycleCoupling ∉ (couplingRegion a b).extremePoints ℝ :=
    fun hExt ↦ hQ_notAc (isAcyclic_primaryBipartiteGraph_of_mem_extremePoints_couplingRegion hExt)
  have hcg (x y : Fin 4) :
      (SimpleGraph.cycleGraph 4).Adj x y ↔ (y = x + 1 ∨ x = y + 1) :=
    ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj,
      fun h ↦ h.elim (fun hy ↦ hy ▸ TauCeti.cycleGraph_adj_add_one (by omega) x)
        (fun hx ↦ (hx ▸ TauCeti.cycleGraph_adj_add_one (by omega) y).symm)⟩
  have hQ_notCh1 :
      ¬ HasChordalSparsity
        (optimalPatternMatrix eightCycleCoupling *
          (optimalPatternMatrix eightCycleCoupling)ᵀ) := by
    rw [hasChordalSparsity_iff, SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    push Not
    refine ⟨4, le_rfl, ⟨⟨Equiv.refl (Fin 4), ?_⟩⟩⟩
    intro i j
    change (matrixSparsityGraph
      (optimalPatternMatrix eightCycleCoupling *
        (optimalPatternMatrix eightCycleCoupling)ᵀ)).Adj i j ↔
      (SimpleGraph.cycleGraph 4).Adj i j
    have hSymm :
        (optimalPatternMatrix eightCycleCoupling *
          (optimalPatternMatrix eightCycleCoupling)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [matrixSparsityGraph_adj_of_isSymm hSymm, hcg]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, optimalPatternMatrix_eightCycleCoupling_apply]
  have hQ_notCh2 :
      ¬ HasChordalSparsity
        ((optimalPatternMatrix eightCycleCoupling)ᵀ *
          optimalPatternMatrix eightCycleCoupling) := by
    have heq_gram :
        (optimalPatternMatrix eightCycleCoupling)ᵀ *
          optimalPatternMatrix eightCycleCoupling =
        optimalPatternMatrix eightCycleCoupling *
          (optimalPatternMatrix eightCycleCoupling)ᵀ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_four,
          optimalPatternMatrix_eightCycleCoupling_apply]
    rwa [heq_gram]
  exact ⟨hP_opt, hP_ext, hP_ac, hP_nnz, hP_ch1, hP_ch2,
    hQ_opt, hQ_notExt, hQ_notAc, hQ_nnz, hQ_notCh1, hQ_notCh2⟩

end PixelGridAndSharpness

end Papers.arxiv_2206_11009
