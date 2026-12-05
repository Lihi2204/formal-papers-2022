/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01438.SignCore

/-!
# Sign Dependency Digraph, Stabilization, and Sign-Difference Vector

This module formalizes the structure of the sign dependency digraph $G_A^{sd}$, stabilization of
the sign transition operator $\mathcal{V}$, weakly connected component criteria via the terminal
sign map $f(t)$, the auxiliary sign-ratio vector $d(t)$, and equality of depths between $G_A$ and
$G_A^{sd}$ from `signAnalysis.tex` (lines 15 and 74–247) of
Morozov, Smirnov, and Zamarashkin, *On the optimal rank-1 approximation of matrices in the
Chebyshev norm*, building on `Papers.arxiv_2212_01438.SignCore`.

## Main declarations

* `Matrix.existsUnique_in_edge_signDepDigraph`, `Matrix.exists_isLoopVertex_signDepDigraph`,
  `Matrix.isAcyclicApartFromLoops_signDepDigraph`,
  `Matrix.exists_isLoopVertex_reachable_signDepDigraph`, `Matrix.absColRowProcess`,
  `Matrix.depth_signDepDigraph_eq_sSup_absColRowProcess`:
  in-degree, loop-vertex existence, acyclicity apart from loops, loop reachability, and alternating
  column-row maximum depth characterization of $G_A^{sd}$.
* `Matrix.existsUnique_out_edge_signTransitionDigraph`,
  `Matrix.stabilizes_of_adj_signTransitionDigraph`, `Matrix.stabilizedSign`,
  `Matrix.isAcyclicApartFromLoops_signTransitionDigraph`,
  `Matrix.depth_signTransitionDigraph_le_depth_signDepDigraph`,
  `Matrix.depth_signDepDigraph_sub_one_le_min`,
  `Matrix.toSignVec_altMinV_eq_stabilizedSign_of_min_le`,
  `Matrix.toSignVec_altMinU_eq_of_min_lt`, `Matrix.chebyshevSign_altMinU_eq_of_min_lt`:
  out-degree, trajectory stabilization, terminal sign map $f(t)$, acyclicity apart from loops of
  $G_A$, and explicit stabilization bounds $\min(m, n)$ for $v^{(k)}$ and $u^{(k)}$.
* `Matrix.reachable_signTransitionDigraph_iff`, `Matrix.eq_of_isLoopVertex_of_eq_on_loopCols`,
  `Matrix.div_eq_div_of_isLoopVertex_of_reachable`, `Matrix.signDiffVec`,
  `Matrix.signDiffVec_signMapV_apply`,
  `Matrix.isLoopVertex_signTransitionDigraph_iff_signDiffVec_eq_one`,
  `Matrix.depth_signTransitionDigraph_eq_depth_signDepDigraph`:
  characterization of weakly connected components and loop vertices of $G_A$, transition law for
  $d(t)$, and equality of depths between $G_A$ and $G_A^{sd}$.

## Source correspondence

*  (`signAnalysis.tex:74–100`):
  `Matrix.existsUnique_in_edge_signDepDigraph`,
  `Matrix.isLoopVertex_signDepDigraph_iff`, `Matrix.isLoopVertex_signDepDigraph_iff_abs_eq_norm`,
  `Matrix.exists_isLoopVertex_signDepDigraph`,
  `Matrix.sign_altMinV_eq_of_isLoopVertex_signDepDigraph`,
  `Matrix.norm_col_lt_of_rowDomIdx_colDomIdx_ne`,
  `Matrix.isAcyclicApartFromLoops_signDepDigraph`,
  `Matrix.exists_isLoopVertex_reachable_signDepDigraph`,
  `Matrix.existsUnique_isLoopVertex_reachable_signDepDigraph`,
  `Matrix.absColRowProcess`,
  `Matrix.depth_signDepDigraph_eq_sSup_absColRowProcess`.
* , terminal sign map $f(t)$, and $\min(m, n)$ stabilization bound
  (`signAnalysis.tex:15, 122–139`):
  `Matrix.existsUnique_out_edge_signTransitionDigraph`,
  `Matrix.stabilizes_of_adj_signTransitionDigraph`,
  `Matrix.exists_stabilizes_of_adj_signTransitionDigraph`,
  `Matrix.isAcyclicApartFromLoops_signTransitionDigraph`,
  `Matrix.depth_signTransitionDigraph_le_depth_signDepDigraph`,
  `Matrix.stabilizedSign`, `Matrix.isLoopVertex_stabilizedSign`,
  `Matrix.toSignVec_altMinV_eq_stabilizedSign`, `Matrix.depth_signDepDigraph_sub_one_le_min`,
  `Matrix.toSignVec_altMinV_eq_stabilizedSign_of_min_le`,
  `Matrix.toSignVec_altMinU_eq_of_min_lt`, `Matrix.chebyshevSign_altMinU_eq_of_min_lt`.
*  (`signAnalysis.tex:141–191`):
  `Matrix.reachable_signTransitionDigraph_iff`,
  `Matrix.connectedComponentMk_signTransitionDigraph_eq_iff`,
  `Matrix.eq_of_isLoopVertex_of_eq_on_loopCols`,
  `Matrix.div_eq_div_of_isLoopVertex_of_reachable`.
* Sign-ratio vector $d(t)$ and  (`signAnalysis.tex:193–204`):
  `Matrix.signDiffVec`, `Matrix.signDiffVec_signMapV_apply`,
  `Matrix.signDiffVec_apply_of_isLoopVertex_signDepDigraph`,
  `Matrix.isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign`,
  `Matrix.isLoopVertex_signTransitionDigraph_iff_signDiffVec_eq_one`,
  `Matrix.mem_range_signDiffVec_iff`.
*  (, `signAnalysis.tex:219, 245`):
  `Matrix.depth_signTransitionDigraph_eq_depth_signDepDigraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01438

open _root_.Matrix _root_.Digraph
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

namespace Matrix

open _root_.Papers.arxiv_2212_01438.Digraph

/-! ### Part 1: Properties of the sign dependency digraph $G_A^{sd}$ -/

section SignDepDigraph

variable {m n : ℕ}

private lemma sign_mul_self_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x * Real.sign x = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num

/-- Every vertex of `signDepDigraph A` has a unique incoming directed edge. -/
theorem existsUnique_in_edge_signDepDigraph [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (l : Fin n) : ∃! k : Fin n, (signDepDigraph A).Adj k l :=
  ⟨rowDomIdx A (colDomIdx A l), (signDepDigraph_adj A _ l).mpr rfl,
    fun _ hk ↦ (signDepDigraph_adj A _ l).mp hk⟩

/-- A column `j` is a loop vertex of `signDepDigraph A` iff `rowDomIdx A (colDomIdx A j) = j`. -/
theorem isLoopVertex_signDepDigraph_iff [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : IsLoopVertex (signDepDigraph A) j ↔ rowDomIdx A (colDomIdx A j) = j := by
  rw [Digraph.isLoopVertex_def, signDepDigraph_adj, eq_comm]

/-- For `1 < n` and `A ∈ PC_{m,n}`, a column `j` is a loop vertex of `signDepDigraph A` iff the
column-dominant entry `A (colDomIdx A j) j` also attains the row Chebyshev norm
`‖A (colDomIdx A j)‖`. -/
theorem isLoopVertex_signDepDigraph_iff_abs_eq_norm [NeZero m] [NeZero n] (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) :
    IsLoopVertex (signDepDigraph A) j ↔ |A (colDomIdx A j) j| = ‖A (colDomIdx A j)‖ := by
  rw [Digraph.isLoopVertex_def, signDepDigraph_adj, rowDomIdx_def,
    ← (hA.row_isAlternanceFree hn (colDomIdx A j)).abs_eq_norm_iff j]

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, `signDepDigraph A` contains at least one loop
vertex. -/
theorem exists_isLoopVertex_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    ∃ j : Fin n, IsLoopVertex (signDepDigraph A) j := by
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i₀, j₀⟩, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun p : Fin m × Fin n ↦ |A p.1 p.2|) hne
  have hcol_norm : |A i₀ j₀| = ‖Aᵀ j₀‖ := by
    apply le_antisymm
    · simpa only [Real.norm_eq_abs, transpose_apply] using norm_le_pi_norm (Aᵀ j₀) i₀
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i
      simpa only [Real.norm_eq_abs, transpose_apply] using hmax (i, j₀) (Finset.mem_univ _)
  have hrow_norm : |A i₀ j₀| = ‖A i₀‖ := by
    apply le_antisymm
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A i₀) j₀
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro j
      simpa only [Real.norm_eq_abs] using hmax (i₀, j) (Finset.mem_univ _)
  have hi₀ : i₀ = colDomIdx A j₀ := by
    rw [colDomIdx_def]
    exact ((hA.col_isAlternanceFree hm j₀).abs_eq_norm_iff i₀).mp hcol_norm
  have hj₀ : j₀ = rowDomIdx A i₀ := by
    rw [rowDomIdx_def]
    exact ((hA.row_isAlternanceFree hn i₀).abs_eq_norm_iff j₀).mp hrow_norm
  exact ⟨j₀, by rw [Digraph.isLoopVertex_def, signDepDigraph_adj, ← hi₀, ← hj₀]⟩

theorem signMapV_apply_of_isLoopVertex_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n)
    {j : Fin n} (hj : IsLoopVertex (signDepDigraph A) j) :
    (signMapV A t) j = t j := by
  have hj' := (isLoopVertex_signDepDigraph_iff A j).mp hj
  have hne : A (colDomIdx A j) j ≠ 0 := abs_pos.mp (abs_colDomIdx_pos hm hA j)
  rw [signMapV_apply hm hn hA t j, hj', sign_mul_self_of_ne_zero hne, one_mul]

/-- If `j` is a loop vertex of `signDepDigraph A`, the sign of `altMinV A v₀ k j` is invariant
across all iterations `k, l ∈ ℕ`. -/
theorem sign_altMinV_eq_of_isLoopVertex_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) {j : Fin n} (hj : IsLoopVertex (signDepDigraph A) j) (k l : ℕ) :
    Real.sign (altMinV A v₀ k j) = Real.sign (altMinV A v₀ l j) := by
  have hj' := (isLoopVertex_signDepDigraph_iff A j).mp hj
  have hne : A (colDomIdx A j) j ≠ 0 := abs_pos.mp (abs_colDomIdx_pos hm hA j)
  suffices h0 : ∀ s : ℕ, Real.sign (altMinV A v₀ s j) = Real.sign (v₀ j) by rw [h0 k, h0 l]
  intro s
  induction s with
  | zero => rw [altMinV_zero]
  | succ s ih =>
    rw [sign_altMinV_succ_transition hm hn hA hv₀ s j, hj', sign_mul_self_of_ne_zero hne, one_mul,
      ih]

/-- Strict column norm increase `‖Aᵀ j‖ < ‖Aᵀ (rowDomIdx A (colDomIdx A j))‖` whenever
`rowDomIdx A (colDomIdx A j) ≠ j`. -/
theorem norm_col_lt_of_rowDomIdx_colDomIdx_ne [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {j : Fin n}
    (hj : rowDomIdx A (colDomIdx A j) ≠ j) :
    ‖Aᵀ j‖ < ‖Aᵀ (rowDomIdx A (colDomIdx A j))‖ := by
  set i₀ := colDomIdx A j
  have h1 : ‖Aᵀ j‖ = |A i₀ j| := by
    simpa only [transpose_apply, i₀, colDomIdx_def] using
      (hA.col_isAlternanceFree hm j).abs_maxAbsIdx_eq_norm.symm
  have h2 : |A i₀ j| < |A i₀ (rowDomIdx A i₀)| := by
    rw [rowDomIdx_def]
    exact (hA.row_isAlternanceFree hn i₀).abs_lt_of_ne (by simpa [rowDomIdx_def] using hj.symm)
  have h3 : |A i₀ (rowDomIdx A i₀)| ≤ ‖Aᵀ (rowDomIdx A i₀)‖ := by
    simpa only [Real.norm_eq_abs, transpose_apply] using norm_le_pi_norm (Aᵀ (rowDomIdx A i₀)) i₀
  linarith

private lemma norm_col_le_of_reflTransGen_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {u v : Fin n}
    (h : Relation.ReflTransGen (signDepDigraph A).Adj u v) : ‖Aᵀ v‖ ≤ ‖Aᵀ u‖ := by
  induction h with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    rw [signDepDigraph_adj] at hxy
    rcases eq_or_ne x y with rfl | hne
    · exact ih
    · have hlt : ‖Aᵀ y‖ < ‖Aᵀ x‖ := by
        rw [hxy]
        exact norm_col_lt_of_rowDomIdx_colDomIdx_ne hm hn hA (hxy ▸ hne)
      exact hlt.le.trans ih

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, the sign dependency digraph `signDepDigraph A` is
acyclic apart from loops. -/
theorem isAcyclicApartFromLoops_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    IsAcyclicApartFromLoops (signDepDigraph A) := by
  rw [Digraph.isAcyclicApartFromLoops_def]
  intro u v huv hvu
  rw [signDepDigraph_adj] at huv
  by_contra hne
  have hlt : ‖Aᵀ v‖ < ‖Aᵀ u‖ := by
    rw [huv]
    exact norm_col_lt_of_rowDomIdx_colDomIdx_ne hm hn hA (huv ▸ hne)
  exact not_le_of_gt hlt (norm_col_le_of_reflTransGen_signDepDigraph hm hn hA hvu)

private lemma reflTransGen_iterate_rowDomIdx_colDomIdx [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) (j : Fin n) :
    Relation.ReflTransGen (signDepDigraph A).Adj
      ((fun l ↦ rowDomIdx A (colDomIdx A l))^[s] j) j := by
  induction s with
  | zero => exact Relation.ReflTransGen.refl
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.head ((signDepDigraph_adj A _ _).mpr rfl) ih

private lemma exists_iterate_of_reflTransGen_signDepDigraph [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {u v : Fin n}
    (h : Relation.ReflTransGen (signDepDigraph A).Adj u v) :
    ∃ s : ℕ, u = (fun l ↦ rowDomIdx A (colDomIdx A l))^[s] v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨s, rfl⟩ := ih
    rw [signDepDigraph_adj] at hxy
    exact ⟨s + 1, by rw [Function.iterate_succ_apply, ← hxy]⟩

private lemma iterate_eq_of_isLoopVertex_signDepDigraph [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {l : Fin n} (hl : IsLoopVertex (signDepDigraph A) l) (d : ℕ) :
    (fun x ↦ rowDomIdx A (colDomIdx A x))^[d] l = l := by
  have hl' := (isLoopVertex_signDepDigraph_iff A l).mp hl
  exact Function.iterate_fixed hl' d

/-- Iterating `l ↦ rowDomIdx A (colDomIdx A l)` at least `depth (signDepDigraph A) - 1` times from
any column `j` reaches a loop vertex of `signDepDigraph A`. -/
theorem isLoopVertex_iterate_rowDomIdx_colDomIdx [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) {k : ℕ}
    (hk : depth (signDepDigraph A) - 1 ≤ k) :
    IsLoopVertex (signDepDigraph A) ((fun l ↦ rowDomIdx A (colDomIdx A l))^[k] j) := by
  set g : Fin n → Fin n := fun l ↦ rowDomIdx A (colDomIdx A l)
  by_contra hnot
  have hnot_le : ∀ s ≤ k, g (g^[s] j) ≠ g^[s] j := by
    intro s hs heq
    have hloop : IsLoopVertex (signDepDigraph A) (g^[s] j) :=
      (isLoopVertex_signDepDigraph_iff A (g^[s] j)).mpr heq
    have hk_eq : g^[k] j = g^[s] j := by
      have hk_add : k = (k - s) + s := (Nat.sub_add_cancel hs).symm
      rw [hk_add, Function.iterate_add_apply]
      exact iterate_eq_of_isLoopVertex_signDepDigraph hloop (k - s)
    exact hnot (hk_eq ▸ hloop)
  have hnorm_lt : ∀ a b : ℕ, a < b → b ≤ k + 1 → ‖Aᵀ (g^[a] j)‖ < ‖Aᵀ (g^[b] j)‖ := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep : ‖Aᵀ (g^[b] j)‖ < ‖Aᵀ (g^[b + 1] j)‖ := by
        rw [Function.iterate_succ_apply']
        exact norm_col_lt_of_rowDomIdx_colDomIdx_ne hm hn hA (hnot_le b (by omega))
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep
      · exact (ih hlt (by omega)).trans hstep
  let l : List (Fin n) := List.ofFn (fun r : Fin (k + 2) ↦ g^[k + 1 - r.1] j)
  have hnd : l.Nodup := by
    rw [List.nodup_ofFn]
    intro r₁ r₂ hr
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hnorm_lt (k + 1 - r₂.1) (k + 1 - r₁.1) (by omega) (by omega)
      dsimp only at hr; rw [hr] at this; exact lt_irrefl _ this
    · have := hnorm_lt (k + 1 - r₁.1) (k + 1 - r₂.1) (by omega) (by omega)
      dsimp only at hr; rw [hr] at this; exact lt_irrefl _ this
  have hch : l.IsChain (signDepDigraph A).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn, signDepDigraph_adj]
    have hsub : k + 1 - i = (k + 1 - (i + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
  have hle := Digraph.length_le_depth_of_nodup_isChain hnd hch
  rw [List.length_ofFn] at hle
  omega

/-- Starting from any column `j`, iterating `l ↦ rowDomIdx A (colDomIdx A l)` reaches a loop
vertex of `signDepDigraph A` in strictly fewer than `n` steps (`n - 1 < n`). -/
theorem exists_iterate_lt_isLoopVertex_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) :
    ∃ s < n,
      IsLoopVertex (signDepDigraph A) ((fun l ↦ rowDomIdx A (colDomIdx A l))^[s] j) ∧
      Relation.ReflTransGen (signDepDigraph A).Adj
        ((fun l ↦ rowDomIdx A (colDomIdx A l))^[s] j) j := by
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  refine ⟨n - 1, by omega,
    isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j (by omega),
    reflTransGen_iterate_rowDomIdx_colDomIdx A (n - 1) j⟩

/-- Every vertex `j` of `signDepDigraph A` is reachable from some loop vertex `l`, witnessed both
by `Relation.ReflTransGen` and by an explicit nonempty directed vertex chain `j₁ → ⋯ → j_k = j`. -/
theorem exists_isLoopVertex_reachable_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) :
    ∃ l : Fin n, IsLoopVertex (signDepDigraph A) l ∧
      Relation.ReflTransGen (signDepDigraph A).Adj l j ∧
      ∃ p : List (Fin n), p ≠ [] ∧ p.IsChain (signDepDigraph A).Adj ∧
        p.head? = some l ∧ p.getLast? = some j := by
  set g : Fin n → Fin n := fun x ↦ rowDomIdx A (colDomIdx A x)
  obtain ⟨s, -, hloop, hreach⟩ := exists_iterate_lt_isLoopVertex_signDepDigraph hm hn hA j
  let p : List (Fin n) := List.ofFn (fun r : Fin (s + 1) ↦ g^[s - r.1] j)
  have hp_ne : p ≠ [] := by simp [p]
  have hp_ch : p.IsChain (signDepDigraph A).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn, signDepDigraph_adj]
    have hsub : s - i = (s - (i + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply']
  have hp_head : p.head? = some (g^[s] j) := by
    rw [List.head?_eq_some_head hp_ne]
    simp [p]
  have hp_last : p.getLast? = some j := by
    rw [List.getLast?_eq_some_getLast hp_ne, List.getLast_eq_getElem]
    have hplen : p.length = s + 1 := List.length_ofFn
    congr 1
    have hlt : p.length - 1 < p.length := by omega
    calc p[p.length - 1]'hlt = g^[s - (p.length - 1)] j := by
          dsimp only [p]; rw [List.getElem_ofFn]
      _ = j := by rw [hplen]; simp
  exact ⟨g^[s] j, hloop, hreach, p, hp_ne, hp_ch, hp_head, hp_last⟩

/-- Every vertex `j` of `signDepDigraph A` is reachable from a *unique* loop vertex `l`. -/
theorem existsUnique_isLoopVertex_reachable_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) :
    ∃! l : Fin n, IsLoopVertex (signDepDigraph A) l ∧
      Relation.ReflTransGen (signDepDigraph A).Adj l j := by
  obtain ⟨l₀, hl₀, hreach₀, -⟩ := exists_isLoopVertex_reachable_signDepDigraph hm hn hA j
  refine ⟨l₀, ⟨hl₀, hreach₀⟩, fun l ⟨hl, hreach⟩ ↦ ?_⟩
  obtain ⟨s₀, rfl⟩ := exists_iterate_of_reflTransGen_signDepDigraph hreach₀
  obtain ⟨s, rfl⟩ := exists_iterate_of_reflTransGen_signDepDigraph hreach
  rcases le_total s s₀ with hle | hle
  · have hadd : s₀ = (s₀ - s) + s := (Nat.sub_add_cancel hle).symm
    rw [hadd, Function.iterate_add_apply, iterate_eq_of_isLoopVertex_signDepDigraph hl (s₀ - s)]
  · have hadd : s = (s - s₀) + s₀ := (Nat.sub_add_cancel hle).symm
    rw [hadd, Function.iterate_add_apply, iterate_eq_of_isLoopVertex_signDepDigraph hl₀ (s - s₀)]

private lemma maxAbsIdx_abs_vec {k : ℕ} [NeZero k] (a : Fin k → ℝ) :
    maxAbsIdx (fun i ↦ |a i|) = maxAbsIdx a := by
  set b : Fin k → ℝ := fun i ↦ |a i|
  have hnorm : ‖b‖ = ‖a‖ := by
    simp only [Pi.norm_def, Real.nnNorm_abs, b]
  have habs : ∀ i : Fin k, |b i| = |a i| := fun i ↦ abs_abs (a i)
  have haf_iff : IsAlternanceFree b ↔ IsAlternanceFree a := by
    simp only [isAlternanceFree_def, habs, hnorm]
  by_cases ha : IsAlternanceFree a
  · have hb : IsAlternanceFree b := haf_iff.mpr ha
    exact ((hb.abs_eq_norm_iff (maxAbsIdx a)).mp
      (by rw [habs, ha.abs_maxAbsIdx_eq_norm, hnorm])).symm
  · have hb : ¬ IsAlternanceFree b := mt haf_iff.mp ha
    classical
    rw [maxAbsIdx_def, maxAbsIdx_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hb),
      dite_eq_right_iff.mpr (fun h ↦ absurd h ha)]

/-- Alternating column-row-column maximum process on the elementwise absolute value matrix `|A|`
starting from column `j₀`. -/
noncomputable def absColRowProcess [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (j₀ : Fin n) : ℕ → Fin n
  | 0 => j₀
  | s + 1 =>
    maxAbsIdx ((Matrix.of fun i j ↦ |A i j|)
      (maxAbsIdx ((Matrix.of fun i j ↦ |A i j|)ᵀ (absColRowProcess A j₀ s))))

@[simp, grind =]
theorem absColRowProcess_zero [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (j₀ : Fin n) :
    absColRowProcess A j₀ 0 = j₀ := by rfl

/-- Each step of `absColRowProcess A j₀` applies `l ↦ rowDomIdx A (colDomIdx A l)`. -/
@[simp, grind =]
theorem absColRowProcess_succ [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (j₀ : Fin n)
    (s : ℕ) :
    absColRowProcess A j₀ (s + 1) = rowDomIdx A (colDomIdx A (absColRowProcess A j₀ s)) := by
  change maxAbsIdx ((Matrix.of fun i j ↦ |A i j|)
      (maxAbsIdx ((Matrix.of fun i j ↦ |A i j|)ᵀ (absColRowProcess A j₀ s)))) = _
  have hcol : ((Matrix.of fun i j ↦ |A i j|)ᵀ (absColRowProcess A j₀ s)) =
      fun i ↦ |(Aᵀ (absColRowProcess A j₀ s)) i| := by ext i; simp
  rw [hcol, maxAbsIdx_abs_vec]
  have hrow : ((Matrix.of fun i j ↦ |A i j|) (maxAbsIdx (Aᵀ (absColRowProcess A j₀ s)))) =
      fun j ↦ |A (colDomIdx A (absColRowProcess A j₀ s)) j| := by
    ext j
    rw [of_apply, colDomIdx_def]
  rw [hrow, maxAbsIdx_abs_vec, rowDomIdx_def]

theorem absColRowProcess_eq_iterate [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (j₀ : Fin n) (s : ℕ) :
    absColRowProcess A j₀ s = (fun l ↦ rowDomIdx A (colDomIdx A l))^[s] j₀ := by
  induction s with
  | zero => rfl
  | succ s ih => rw [absColRowProcess_succ, ih, Function.iterate_succ_apply']

/-- The depth of `signDepDigraph A` equals the maximum number of distinct columns visited by
`absColRowProcess A j₀` over all initial columns `j₀ : Fin n` and step horizons `K : ℕ`. -/
theorem depth_signDepDigraph_eq_sSup_absColRowProcess [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    depth (signDepDigraph A) =
      sSup {c : ℕ | ∃ (j₀ : Fin n) (K : ℕ),
        ((Finset.range K).image (absColRowProcess A j₀)).card = c} := by
  set S : Set ℕ := {c : ℕ | ∃ (j₀ : Fin n) (K : ℕ),
    ((Finset.range K).image (absColRowProcess A j₀)).card = c}
  have hS_ne : S.Nonempty := ⟨0, ⟨0, by omega⟩, 0, by simp⟩
  have hS_bdd : BddAbove S := ⟨n, by
    rintro c ⟨j₀, K, rfl⟩
    simpa only [Fintype.card_fin] using
      Finset.card_le_univ ((Finset.range K).image (absColRowProcess A j₀))⟩
  apply le_antisymm
  · obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth (signDepDigraph A)
    have hp_pos : 1 ≤ depth (signDepDigraph A) := one_le_depth (signDepDigraph A)
    have hl_ne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    let p := l.length
    let j₀ : Fin n := l[p - 1]'(by omega)
    have hget : ∀ s : ℕ, (hs : s < p) → absColRowProcess A j₀ s = l[p - 1 - s]'(by omega) := by
      intro s hs
      induction s with
      | zero => simp [j₀]
      | succ s ih =>
        rw [absColRowProcess_succ, ih (by omega)]
        have hstep := List.isChain_iff_getElem.mp hch (p - 1 - (s + 1)) (by omega)
        have hidx : p - 1 - (s + 1) + 1 = p - 1 - s := by omega
        simp only [hidx, signDepDigraph_adj] at hstep
        exact hstep.symm
    have hcard : ((Finset.range p).image (absColRowProcess A j₀)).card = p := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      rw [hget a ha, hget b hb] at hab
      have heq := (hnd.getElem_inj_iff).mp hab
      omega
    rw [← hlen]
    exact le_csSup hS_bdd ⟨j₀, p, hcard⟩
  · refine csSup_le hS_ne ?_
    rintro c ⟨j₀, K, rfl⟩
    set g : Fin n → Fin n := fun l ↦ rowDomIdx A (colDomIdx A l)
    have hex : ∃ r : ℕ, IsLoopVertex (signDepDigraph A) (g^[r] j₀) :=
      ⟨n - 1, isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j₀
        (by have := depth_le_card (signDepDigraph A); simp at this; omega)⟩
    classical
    let r₀ := Nat.find hex
    have hr₀_loop : IsLoopVertex (signDepDigraph A) (g^[r₀] j₀) := Nat.find_spec hex
    have hr₀_min : ∀ s < r₀, ¬ IsLoopVertex (signDepDigraph A) (g^[s] j₀) :=
      fun s hs ↦ Nat.find_min hex hs
    let q := min K (r₀ + 1)
    have himg : (Finset.range K).image (absColRowProcess A j₀) ⊆
        (Finset.range q).image (absColRowProcess A j₀) := by
      intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨s, hsK, rfl⟩ := hx
      rw [Finset.mem_range] at hsK
      by_cases hs : s < r₀ + 1
      · exact ⟨s, Finset.mem_range.mpr (lt_min hsK hs), rfl⟩
      · refine ⟨r₀, Finset.mem_range.mpr (lt_min (by omega) (by omega)), ?_⟩
        rw [absColRowProcess_eq_iterate, absColRowProcess_eq_iterate]
        have hadd : s = (s - r₀) + r₀ := by omega
        rw [hadd, Function.iterate_add_apply,
          iterate_eq_of_isLoopVertex_signDepDigraph hr₀_loop (s - r₀)]
    have hcard_le : ((Finset.range K).image (absColRowProcess A j₀)).card ≤ q :=
      (Finset.card_le_card himg).trans ((Finset.card_image_le).trans (by simp))
    rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hq_pos
    · omega
    · have hnorm_lt : ∀ a b : ℕ, a < b → b < q → ‖Aᵀ (g^[a] j₀)‖ < ‖Aᵀ (g^[b] j₀)‖ := by
        intro a b hab hb
        induction b with
        | zero => omega
        | succ b ih =>
          have hb_lt : b < r₀ := by omega
          have hne : g (g^[b] j₀) ≠ g^[b] j₀ :=
            mt (isLoopVertex_signDepDigraph_iff A (g^[b] j₀)).mpr (hr₀_min b hb_lt)
          have hstep : ‖Aᵀ (g^[b] j₀)‖ < ‖Aᵀ (g^[b + 1] j₀)‖ := by
            rw [Function.iterate_succ_apply']
            exact norm_col_lt_of_rowDomIdx_colDomIdx_ne hm hn hA hne
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
          · exact hstep
          · exact (ih hlt (by omega)).trans hstep
      let l : List (Fin n) := List.ofFn (fun r : Fin q ↦ g^[q - 1 - r.1] j₀)
      have hnd : l.Nodup := by
        rw [List.nodup_ofFn]
        intro r₁ r₂ hr
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hnorm_lt (q - 1 - r₂.1) (q - 1 - r₁.1) (by omega) (by omega)
          dsimp only at hr; rw [hr] at this; exact lt_irrefl _ this
        · have := hnorm_lt (q - 1 - r₁.1) (q - 1 - r₂.1) (by omega) (by omega)
          dsimp only at hr; rw [hr] at this; exact lt_irrefl _ this
      have hch : l.IsChain (signDepDigraph A).Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        rw [List.length_ofFn] at hi
        rw [List.getElem_ofFn, List.getElem_ofFn, signDepDigraph_adj]
        have hsub : q - 1 - i = (q - 1 - (i + 1)) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply']
      have hq_le : q ≤ depth (signDepDigraph A) := by
        have := Digraph.length_le_depth_of_nodup_isChain hnd hch
        simpa [l] using this
      exact hcard_le.trans hq_le

end SignDepDigraph

/-! ### Part 2: Stabilization of `signMapV`, `stabilizedSign`, and $G_A$ -/

section SignTransitionBasic

variable {m n : ℕ}

/-- Every vertex of `signTransitionDigraph A` has a unique outgoing directed edge. -/
theorem existsUnique_out_edge_signTransitionDigraph (A : Matrix (Fin m) (Fin n) ℝ)
    (t₁ : SignVec n) : ∃! t₂ : SignVec n, (signTransitionDigraph A).Adj t₁ t₂ :=
  ⟨signMapV A t₁, (signTransitionDigraph_adj A t₁ _).mpr rfl,
    fun _ h ↦ ((signTransitionDigraph_adj A t₁ _).mp h).symm⟩

private lemma iterate_signMapV_congr [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (k : ℕ) (t₁ t₂ : SignVec n)
    (j : Fin n)
    (heq : t₁ ((fun l ↦ rowDomIdx A (colDomIdx A l))^[k] j) =
      t₂ ((fun l ↦ rowDomIdx A (colDomIdx A l))^[k] j)) :
    ((signMapV A)^[k] t₁) j = ((signMapV A)^[k] t₂) j := by
  induction k generalizing j with
  | zero => exact heq
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      signMapV_apply hm hn hA ((signMapV A)^[k] t₁) j,
      signMapV_apply hm hn hA ((signMapV A)^[k] t₂) j]
    rw [ih (rowDomIdx A (colDomIdx A j))]
    simpa only [Function.iterate_succ_apply] using heq

private lemma iterate_signMapV_succ_eq_self_of_ge [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) {k : ℕ}
    (hk : depth (signDepDigraph A) - 1 ≤ k) :
    (signMapV A)^[k + 1] t = (signMapV A)^[k] t := by
  ext j
  rw [Function.iterate_succ_apply]
  refine iterate_signMapV_congr hm hn hA k (signMapV A t) t j ?_
  exact signMapV_apply_of_isLoopVertex_signDepDigraph hm hn hA t
    (isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j hk)

private lemma iterate_signMapV_eq_of_ge [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) {k : ℕ}
    (hk : depth (signDepDigraph A) - 1 ≤ k) :
    (signMapV A)^[k] t = (signMapV A)^[depth (signDepDigraph A) - 1] t := by
  induction k with
  | zero =>
    have h0 : depth (signDepDigraph A) - 1 = 0 := by omega
    rw [h0]
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h_eq | h_lt
    · rw [← h_eq]
    · rw [iterate_signMapV_succ_eq_self_of_ge hm hn hA t (by omega), ih (by omega)]

/-- Every infinite directed walk `tSeq` in `signTransitionDigraph A` is constant from step
`depth (signDepDigraph A) - 1` onward. -/
theorem stabilizes_of_adj_signTransitionDigraph [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {tSeq : ℕ → SignVec n}
    (hadj : ∀ k : ℕ, (signTransitionDigraph A).Adj (tSeq k) (tSeq (k + 1))) {k : ℕ}
    (hk : depth (signDepDigraph A) - 1 ≤ k) :
    tSeq k = tSeq (depth (signDepDigraph A) - 1) := by
  have hiter : ∀ s : ℕ, tSeq s = (signMapV A)^[s] (tSeq 0) := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact ((signTransitionDigraph_adj A _ _).mp (hadj s)).symm
  rw [hiter k, hiter (depth (signDepDigraph A) - 1)]
  exact iterate_signMapV_eq_of_ge hm hn hA (tSeq 0) hk

/-- Existential stabilization corollary for directed sequences in `signTransitionDigraph A`. -/
theorem exists_stabilizes_of_adj_signTransitionDigraph (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {tSeq : ℕ → SignVec n}
    (hadj : ∀ k : ℕ, (signTransitionDigraph A).Adj (tSeq k) (tSeq (k + 1))) :
    ∃ N : ℕ, ∀ k ≥ N, tSeq k = tSeq N := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  exact ⟨depth (signDepDigraph A) - 1,
    fun _ hk ↦ stabilizes_of_adj_signTransitionDigraph hm hn hA hadj hk⟩

/-- The stabilized terminal sign vector $f(t) = \mathcal{V}^n(t) \in \{-1, 1\}^n$. -/
noncomputable def stabilizedSign (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) : SignVec n :=
  (signMapV A)^[n] t

theorem stabilizedSign_def (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) :
    stabilizedSign A t = (signMapV A)^[n] t := by rfl

/-- `stabilizedSign A t` already equals `(signMapV A)^[depth (signDepDigraph A) - 1] t`. -/
theorem stabilizedSign_eq_iterate_depth_sub_one [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) :
    stabilizedSign A t = (signMapV A)^[depth (signDepDigraph A) - 1] t := by
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  exact iterate_signMapV_eq_of_ge hm hn hA t (by omega)

/-- For every `k ≥ depth (signDepDigraph A) - 1`, `(signMapV A)^[k] t = stabilizedSign A t`. -/
theorem iterate_signMapV_eq_stabilizedSign [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) {k : ℕ}
    (hk : depth (signDepDigraph A) - 1 ≤ k) :
    (signMapV A)^[k] t = stabilizedSign A t :=
  (iterate_signMapV_eq_of_ge hm hn hA t hk).trans
    (stabilizedSign_eq_iterate_depth_sub_one hm hn hA t).symm

/-- Every vertex `t` reaches `stabilizedSign A t` by a directed walk in
`signTransitionDigraph A`. -/
theorem reflTransGen_stabilizedSign (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) :
    Relation.ReflTransGen (signTransitionDigraph A).Adj t (stabilizedSign A t) := by
  suffices h : ∀ s : ℕ,
      Relation.ReflTransGen (signTransitionDigraph A).Adj t ((signMapV A)^[s] t) from h n
  intro s
  induction s with
  | zero => exact Relation.ReflTransGen.refl
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail ((signTransitionDigraph_adj A _ _).mpr rfl)

/-- `stabilizedSign A t` is a loop vertex of `signTransitionDigraph A`. -/
theorem isLoopVertex_stabilizedSign (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) :
    IsLoopVertex (signTransitionDigraph A) (stabilizedSign A t) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  rw [Digraph.isLoopVertex_def, signTransitionDigraph_adj, stabilizedSign_def,
    ← Function.iterate_succ_apply' (signMapV A) n t,
    iterate_signMapV_succ_eq_self_of_ge hm hn hA t (by omega)]

/-- `stabilizedSign A` is invariant under one step of `signMapV A`. -/
theorem stabilizedSign_signMapV (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) :
    stabilizedSign A (signMapV A t) = stabilizedSign A t := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  rw [stabilizedSign_def, ← Function.iterate_succ_apply (signMapV A) n t,
    iterate_signMapV_succ_eq_self_of_ge hm hn hA t (by omega), stabilizedSign_def]

/-- `stabilizedSign A` commutes with negation. -/
theorem stabilizedSign_neg {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (t : SignVec n) : stabilizedSign A (-t) = -stabilizedSign A t := by
  suffices h : ∀ s : ℕ, (signMapV A)^[s] (-t) = -(signMapV A)^[s] t from h n
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, signMapV_neg hA]

theorem stabilizedSign_apply_of_isLoopVertex_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n)
    {j : Fin n} (hj : IsLoopVertex (signDepDigraph A) j) :
    (stabilizedSign A t) j = t j := by
  suffices h : ∀ s : ℕ, ((signMapV A)^[s] t) j = t j from h n
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply',
      signMapV_apply_of_isLoopVertex_signDepDigraph hm hn hA _ hj, ih]

/-- For `k ≥ depth (signDepDigraph A) - 1`, the sign vector of `altMinV A v₀ k` equals
`stabilizedSign A hv₀.toSignVec`. -/
theorem toSignVec_altMinV_eq_stabilizedSign [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : depth (signDepDigraph A) - 1 ≤ k) :
    (hA.isChebyshevVec_altMinV hv₀ k).toSignVec = stabilizedSign A hv₀.toSignVec := by
  rw [toSignVec_altMinV_eq_iterate_signMapV hm hn hA hv₀ k,
    iterate_signMapV_eq_stabilizedSign hm hn hA hv₀.toSignVec hk]

private lemma exists_iterate_of_reflTransGen_signTransitionDigraph {A : Matrix (Fin m) (Fin n) ℝ}
    {t₁ t₂ : SignVec n} (h : Relation.ReflTransGen (signTransitionDigraph A).Adj t₁ t₂) :
    ∃ s : ℕ, t₂ = (signMapV A)^[s] t₁ := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨s, rfl⟩ := ih
    rw [signTransitionDigraph_adj] at hxy
    exact ⟨s + 1, by rw [Function.iterate_succ_apply', hxy]⟩

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, `signTransitionDigraph A` is acyclic apart from
loops. -/
theorem isAcyclicApartFromLoops_signTransitionDigraph (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    IsAcyclicApartFromLoops (signTransitionDigraph A) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [Digraph.isAcyclicApartFromLoops_def]
  intro u v huv hvu
  rw [signTransitionDigraph_adj] at huv
  obtain ⟨r, hr⟩ := exists_iterate_of_reflTransGen_signTransitionDigraph hvu
  have hper : (signMapV A)^[r + 1] u = u := by
    rw [Function.iterate_succ_apply, huv, ← hr]
  have hper_n : (signMapV A)^[(r + 1) * n] u = u := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hper n
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  have hge : depth (signDepDigraph A) - 1 ≤ (r + 1) * n := by
    have : 1 * n ≤ (r + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hu_eq : stabilizedSign A u = u :=
    (iterate_signMapV_eq_stabilizedSign hm hn hA u hge).symm.trans hper_n
  have hloop : signMapV A u = u := by
    have := isLoopVertex_stabilizedSign hm hn hA u
    rwa [Digraph.isLoopVertex_def, signTransitionDigraph_adj, hu_eq] at this
  exact (huv.symm.trans hloop).symm

/-- The depth of `signTransitionDigraph A` does not exceed the depth of `signDepDigraph A`. -/
theorem depth_signTransitionDigraph_le_depth_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    depth (signTransitionDigraph A) ≤ depth (signDepDigraph A) := by
  obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth (signTransitionDigraph A)
  set p := depth (signDepDigraph A)
  have hp_pos : 1 ≤ p := one_le_depth (signDepDigraph A)
  by_contra hgt
  push Not at hgt
  have hl_len : p + 1 ≤ l.length := by omega
  have hget : ∀ k : ℕ, (hk : k < l.length) → l[k] = (signMapV A)^[k] (l[0]'(by omega)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep := List.isChain_iff_getElem.mp hch k (by omega)
      rw [signTransitionDigraph_adj] at hstep
      rw [Function.iterate_succ_apply', ← ih (by omega), hstep]
  have heq : l[p - 1]'(by omega) = l[p]'(by omega) := by
    rw [hget (p - 1) (by omega), hget p (by omega),
      iterate_signMapV_eq_stabilizedSign hm hn hA _ (le_refl (p - 1)),
      iterate_signMapV_eq_stabilizedSign hm hn hA _ (by omega)]
  have hinj := (hnd.getElem_inj_iff).mp heq
  omega

end SignTransitionBasic

/-! ### Part 3: Connected components of $G_A$, $d(t)$, and depth bounds -/

section SignTransitionComponents

variable {m n : ℕ}

/-- Two sign vectors belong to the same `Quiver.WeaklyConnectedComponent` of
`signTransitionDigraph A` iff they are reachable in `toSimpleGraphInclusive`. -/
theorem weaklyConnectedComponent_signTransitionDigraph_mk_eq_mk_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (t₁ t₂ : SignVec n) :
    @Quiver.WeaklyConnectedComponent.mk (SignVec n) ⟨(signTransitionDigraph A).AdjHom⟩ t₁ =
        @Quiver.WeaklyConnectedComponent.mk (SignVec n) ⟨(signTransitionDigraph A).AdjHom⟩ t₂ ↔
      (signTransitionDigraph A).toSimpleGraphInclusive.Reachable t₁ t₂ :=
  Digraph.weaklyConnectedComponent_mk_eq_mk_iff

private lemma reachable_toSimpleGraphInclusive_of_reflTransGen {V : Type*} {G : Digraph V}
    {u v : V} (h : Relation.ReflTransGen G.Adj u v) : G.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail x y _ hxy ih =>
    rcases eq_or_ne x y with rfl | hne
    · exact ih
    · exact ih.trans (SimpleGraph.Adj.reachable ⟨hne, Or.inl hxy⟩)

/-- Two vertices `t₁, t₂` belong to the same weakly connected component of
`signTransitionDigraph A` iff `stabilizedSign A t₁ = stabilizedSign A t₂`. -/
theorem reachable_signTransitionDigraph_iff (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t₁ t₂ : SignVec n) :
    (signTransitionDigraph A).toSimpleGraphInclusive.Reachable t₁ t₂ ↔
      stabilizedSign A t₁ = stabilizedSign A t₂ := by
  constructor
  · intro hreach
    refine hreach.elim fun w ↦ ?_
    induction w with
    | nil => rfl
    | @cons x y z hxy w' ih =>
      rcases hxy.2 with hxy_dir | hyx_dir
      · rw [signTransitionDigraph_adj] at hxy_dir
        have hw' := ih (SimpleGraph.Walk.reachable w')
        rw [← hxy_dir, stabilizedSign_signMapV hm hn hA x] at hw'
        exact hw'
      · rw [signTransitionDigraph_adj] at hyx_dir
        have hw' := ih (SimpleGraph.Walk.reachable w')
        rw [← hyx_dir, stabilizedSign_signMapV hm hn hA y]
        exact hw'
  · intro hstab
    have hr₁ := reachable_toSimpleGraphInclusive_of_reflTransGen (reflTransGen_stabilizedSign A t₁)
    have hr₂ := reachable_toSimpleGraphInclusive_of_reflTransGen (reflTransGen_stabilizedSign A t₂)
    exact hr₁.trans (hstab ▸ hr₂.symm)

theorem connectedComponentMk_signTransitionDigraph_eq_iff (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t₁ t₂ : SignVec n) :
    (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk t₁ =
        (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk t₂ ↔
      stabilizedSign A t₁ = stabilizedSign A t₂ := by
  rw [SimpleGraph.ConnectedComponent.eq, reachable_signTransitionDigraph_iff hm hn hA]

private lemma eq_stabilizedSign_of_isLoopVertex {A : Matrix (Fin m) (Fin n) ℝ} {t : SignVec n}
    (ht : IsLoopVertex (signTransitionDigraph A) t) : t = stabilizedSign A t := by
  rw [Digraph.isLoopVertex_def, signTransitionDigraph_adj] at ht
  exact (Function.iterate_fixed ht n).symm

/-- Two loop vertices of `signTransitionDigraph A` that coincide on all loop vertices of
`signDepDigraph A` are equal. -/
theorem eq_of_isLoopVertex_of_eq_on_loopCols [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {t₁ t₂ : SignVec n}
    (ht₁ : IsLoopVertex (signTransitionDigraph A) t₁)
    (ht₂ : IsLoopVertex (signTransitionDigraph A) t₂)
    (heq : ∀ l : Fin n, IsLoopVertex (signDepDigraph A) l → t₁ l = t₂ l) :
    t₁ = t₂ := by
  rw [eq_stabilizedSign_of_isLoopVertex ht₁, eq_stabilizedSign_of_isLoopVertex ht₂]
  ext j
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  exact iterate_signMapV_congr hm hn hA n t₁ t₂ j
    (heq _ (isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j (by omega)))

/-- If `t₁, t₂` are loop vertices of `signTransitionDigraph A`, `l` is a loop vertex of
`signDepDigraph A`, and `j` is reachable from `l` in `signDepDigraph A`, then
`t₁ l / t₁ j = t₂ l / t₂ j`. -/
theorem div_eq_div_of_isLoopVertex_of_reachable [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {t₁ t₂ : SignVec n}
    (ht₁ : IsLoopVertex (signTransitionDigraph A) t₁)
    (ht₂ : IsLoopVertex (signTransitionDigraph A) t₂) {l j : Fin n}
    (hl : IsLoopVertex (signDepDigraph A) l)
    (hreach : Relation.ReflTransGen (signDepDigraph A).Adj l j) :
    t₁ l / t₁ j = t₂ l / t₂ j := by
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  have hl_eq : (fun x ↦ rowDomIdx A (colDomIdx A x))^[n] j = l := by
    have huniq := existsUnique_isLoopVertex_reachable_signDepDigraph hm hn hA j
    exact huniq.unique
      ⟨isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j (by omega),
        reflTransGen_iterate_rowDomIdx_colDomIdx A n j⟩
      ⟨hl, hreach⟩
  let t₂' : SignVec n := if t₁ l = t₂ l then t₂ else -t₂
  have ht₂'_loop : IsLoopVertex (signTransitionDigraph A) t₂' := by
    dsimp only [t₂']
    split_ifs
    · exact ht₂
    · rw [Digraph.isLoopVertex_def, signTransitionDigraph_adj, signMapV_neg hA]
      rw [Digraph.isLoopVertex_def, signTransitionDigraph_adj] at ht₂
      rw [ht₂]
  have htl : t₁ l = t₂' l := by
    dsimp only [t₂']
    split_ifs with h
    · exact h
    · rcases t₁.apply_eq_neg_one_or_one l with h1 | h1 <;>
        rcases t₂.apply_eq_neg_one_or_one l with h2 | h2
      · exact absurd (h1.trans h2.symm) h
      · rw [SignVec.neg_apply, h1, h2]
      · rw [SignVec.neg_apply, h1, h2]; ring
      · exact absurd (h1.trans h2.symm) h
  have htj : t₁ j = t₂' j := by
    have hs₁ := congrArg (fun x : SignVec n ↦ x j) (eq_stabilizedSign_of_isLoopVertex ht₁)
    have hs₂ := congrArg (fun x : SignVec n ↦ x j) (eq_stabilizedSign_of_isLoopVertex ht₂'_loop)
    rw [hs₁, hs₂, stabilizedSign_def, stabilizedSign_def]
    exact iterate_signMapV_congr hm hn hA n t₁ t₂' j (hl_eq ▸ htl)
  rw [htl, htj]
  dsimp only [t₂']
  split_ifs
  · rfl
  · rw [SignVec.neg_apply, SignVec.neg_apply, neg_div_neg_eq]

/-- Auxiliary sign ratio vector $d(t)_i = t_i / f(t)_i \in \{-1, 1\}^n$ comparing `t` against its
terminal sign vector `stabilizedSign A t`. -/
noncomputable def signDiffVec (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) : SignVec n :=
  ⟨fun i ↦ t i / (stabilizedSign A t) i, fun i ↦ by
    have h1 := t.apply_eq_neg_one_or_one i
    have h2 := (stabilizedSign A t).apply_eq_neg_one_or_one i
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · right; dsimp only; rw [h1, h2]; norm_num
    · left; dsimp only; rw [h1, h2]; norm_num
    · left; dsimp only; rw [h1, h2]; norm_num
    · right; dsimp only; rw [h1, h2]; norm_num⟩

theorem signDiffVec_def (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) :
    (signDiffVec A t : Fin n → ℝ) = fun i ↦ t i / (stabilizedSign A t) i := by rfl

@[simp, grind =]
theorem signDiffVec_apply (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) (i : Fin n) :
    (signDiffVec A t) i = t i / (stabilizedSign A t) i := by rfl

/-- Transition identity $d(\mathcal{V}(t))_j = d(t)_{\mathfrak{j}(\mathfrak{i}(j))}$ for
`signDiffVec`. -/
theorem signDiffVec_signMapV_apply [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) (j : Fin n) :
    (signDiffVec A (signMapV A t)) j = (signDiffVec A t) (rowDomIdx A (colDomIdx A j)) := by
  have hstab_loop : signMapV A (stabilizedSign A t) = stabilizedSign A t :=
    (signTransitionDigraph_adj A _ _).mp
      ((Digraph.isLoopVertex_def _ _).mp (isLoopVertex_stabilizedSign hm hn hA t))
  rw [signDiffVec_apply, signDiffVec_apply, stabilizedSign_signMapV hm hn hA t]
  conv_lhs => rw [← hstab_loop]
  rw [signMapV_apply hm hn hA t j, signMapV_apply hm hn hA (stabilizedSign A t) j]
  have hc_ne : Real.sign (A (colDomIdx A j) j) *
      Real.sign (A (colDomIdx A j) (rowDomIdx A (colDomIdx A j))) ≠ 0 :=
    mul_ne_zero (Real.sign_eq_zero_iff.not.mpr (abs_pos.mp (abs_colDomIdx_pos hm hA j)))
      (Real.sign_eq_zero_iff.not.mpr (abs_pos.mp (abs_rowDomIdx_pos hn hA (colDomIdx A j))))
  exact mul_div_mul_left _ _ hc_ne

/-- On every loop vertex `j` of `signDepDigraph A`, `(signDiffVec A t) j = 1`. -/
theorem signDiffVec_apply_of_isLoopVertex_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n)
    {j : Fin n} (hj : IsLoopVertex (signDepDigraph A) j) :
    (signDiffVec A t) j = 1 := by
  rw [signDiffVec_apply, stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t hj,
    SignVec.div_self_apply]

/-- A sign vector `t` is a loop vertex of `signTransitionDigraph A` iff `t = stabilizedSign A t`. -/
theorem isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) :
    IsLoopVertex (signTransitionDigraph A) t ↔ t = stabilizedSign A t :=
  ⟨eq_stabilizedSign_of_isLoopVertex, fun ht ↦ ht.symm ▸ isLoopVertex_stabilizedSign hm hn hA t⟩

/-- A sign vector `t` is a loop vertex of `signTransitionDigraph A` iff `signDiffVec A t = 1`. -/
theorem isLoopVertex_signTransitionDigraph_iff_signDiffVec_eq_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) :
    IsLoopVertex (signTransitionDigraph A) t ↔ signDiffVec A t = 1 := by
  rw [isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign hm hn hA t]
  constructor
  · intro ht
    ext i
    rw [signDiffVec_apply, ← ht, SignVec.div_self_apply, SignVec.one_apply]
  · intro hd
    ext i
    have hdi := congrArg (fun x : SignVec n ↦ x i) hd
    rw [signDiffVec_apply, SignVec.one_apply,
      div_eq_one_iff_eq ((stabilizedSign A t).apply_ne_zero i)] at hdi
    exact hdi

/-- A component root `f` can reconstruct any preimage `t` with `signDiffVec A t = d` via the
coordinatewise product `t_i = f_i * d_i`. -/
private def mulSignVec (f d : SignVec n) : SignVec n :=
  ⟨fun i ↦ f i * d i, fun i ↦ by
    rcases f.apply_eq_neg_one_or_one i with h1 | h1 <;>
      rcases d.apply_eq_neg_one_or_one i with h2 | h2 <;>
      simp [h1, h2]⟩

private lemma mulSignVec_apply (f d : SignVec n) (i : Fin n) : (mulSignVec f d) i = f i * d i :=
  by rfl

private lemma stabilizedSign_mulSignVec_of_eq_one_on_loopCols [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    {f d : SignVec n} (hf : IsLoopVertex (signTransitionDigraph A) f)
    (hd : ∀ l : Fin n, IsLoopVertex (signDepDigraph A) l → d l = 1) :
    stabilizedSign A (mulSignVec f d) = f := by
  have hdepth : depth (signDepDigraph A) ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  conv_rhs => rw [eq_stabilizedSign_of_isLoopVertex hf]
  rw [stabilizedSign_def, stabilizedSign_def]
  ext j
  refine iterate_signMapV_congr hm hn hA n (mulSignVec f d) f j ?_
  have hloop := isLoopVertex_iterate_rowDomIdx_colDomIdx hm hn hA j (k := n) (by omega)
  rw [mulSignVec_apply, hd _ hloop, mul_one]

/-- Map sending each `t : SignVec n` to `(stabilizedSign A t, signDiffVec A t)`, injective on
`SignVec n`. -/
private lemma signDiffVec_injOn_component (A : Matrix (Fin m) (Fin n) ℝ) {t₁ t₂ : SignVec n}
    (hstab : stabilizedSign A t₁ = stabilizedSign A t₂)
    (hdiff : signDiffVec A t₁ = signDiffVec A t₂) : t₁ = t₂ := by
  ext i
  have hdi : (signDiffVec A t₁) i = (signDiffVec A t₂) i := by rw [hdiff]
  rw [signDiffVec_apply, signDiffVec_apply, hstab] at hdi
  exact (div_left_inj₀ ((stabilizedSign A t₂).apply_ne_zero i)).mp hdi

/-- Exact characterization of the image of `signDiffVec A`: a vector `d : SignVec n` arises as
`signDiffVec A t` iff `d l = 1` for all loop vertices `l` of `signDepDigraph A`. -/
theorem mem_range_signDiffVec_iff [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (d : SignVec n) :
    d ∈ Set.range (signDiffVec A) ↔ ∀ l : Fin n, IsLoopVertex (signDepDigraph A) l → d l = 1 := by
  constructor
  · rintro ⟨t, rfl⟩ l hl
    exact signDiffVec_apply_of_isLoopVertex_signDepDigraph hm hn hA t hl
  · intro hd
    let f : SignVec n := stabilizedSign A 1
    have hf : IsLoopVertex (signTransitionDigraph A) f := isLoopVertex_stabilizedSign hm hn hA 1
    refine ⟨mulSignVec f d, ?_⟩
    have hstab : stabilizedSign A (mulSignVec f d) = f :=
      stabilizedSign_mulSignVec_of_eq_one_on_loopCols hm hn hA hf hd
    ext i
    rw [signDiffVec_apply, hstab, mulSignVec_apply, mul_div_cancel_left₀ _ (f.apply_ne_zero i)]

/-- On any fixed component root `f` (loop vertex of `signTransitionDigraph A`), `signDiffVec A`
maps the component `{t | stabilizedSign A t = f}` bijectively onto `{d | ∀ l ∈ F, d l = 1}`. -/
private lemma exists_mem_component_signDiffVec_eq [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {f d : SignVec n}
    (hf : IsLoopVertex (signTransitionDigraph A) f)
    (hd : ∀ l : Fin n, IsLoopVertex (signDepDigraph A) l → d l = 1) :
    ∃ t : SignVec n, stabilizedSign A t = f ∧ signDiffVec A t = d := by
  refine ⟨mulSignVec f d, stabilizedSign_mulSignVec_of_eq_one_on_loopCols hm hn hA hf hd, ?_⟩
  ext i
  rw [signDiffVec_apply, stabilizedSign_mulSignVec_of_eq_one_on_loopCols hm hn hA hf hd,
    mulSignVec_apply, mul_div_cancel_left₀ _ (f.apply_ne_zero i)]

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, the depth of `signTransitionDigraph A` equals the
depth of `signDepDigraph A`. -/
theorem depth_signTransitionDigraph_eq_depth_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    depth (signTransitionDigraph A) = depth (signDepDigraph A) := by
  apply le_antisymm (depth_signTransitionDigraph_le_depth_signDepDigraph hm hn hA)
  obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth (signDepDigraph A)
  set p := depth (signDepDigraph A)
  have hp_pos : 1 ≤ p := one_le_depth (signDepDigraph A)
  have hl_len' : l.length = p := hlen
  have hhead_loop : IsLoopVertex (signDepDigraph A) (l[0]'(hl_len' ▸ hp_pos)) := by
    by_contra hnot
    set g0 : Fin n := rowDomIdx A (colDomIdx A (l[0]'(hl_len' ▸ hp_pos)))
    have hg0_ne : g0 ≠ l[0]'(hl_len' ▸ hp_pos) :=
      mt (isLoopVertex_signDepDigraph_iff A _).mpr hnot
    have hg0_notMem : g0 ∉ l := by
      intro hmem
      obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hmem
      have hreach : Relation.ReflTransGen (signDepDigraph A).Adj
          (l[0]'(hl_len' ▸ hp_pos)) (l[r]'hr) := by
        have hchain : ∀ k : ℕ, (hk : k ≤ r) →
            Relation.ReflTransGen (signDepDigraph A).Adj
              (l[0]'(hl_len' ▸ hp_pos)) (l[k]'(by omega)) := by
          intro k hk
          induction k with
          | zero => exact Relation.ReflTransGen.refl
          | succ k ih =>
            have hstep := List.isChain_iff_getElem.mp hch k (by omega)
            exact (ih (by omega)).tail hstep
        exact hchain r le_rfl
      have hlt : ‖Aᵀ (l[0]'(hl_len' ▸ hp_pos))‖ < ‖Aᵀ g0‖ :=
        norm_col_lt_of_rowDomIdx_colDomIdx_ne hm hn hA hg0_ne
      have hle : ‖Aᵀ (l[r]'hr)‖ ≤ ‖Aᵀ (l[0]'(hl_len' ▸ hp_pos))‖ :=
        norm_col_le_of_reflTransGen_signDepDigraph hm hn hA hreach
      rw [hreq] at hle
      linarith
    let l' := g0 :: l
    have hl'_nd : l'.Nodup := List.nodup_cons.mpr ⟨hg0_notMem, hnd⟩
    have hl'_ch : l'.IsChain (signDepDigraph A).Adj := by
      cases l with
      | nil => simp at hlen; omega
      | cons x xs =>
        rw [List.isChain_cons_cons]
        exact ⟨by rw [signDepDigraph_adj]; rfl, hch⟩
    have hle := Digraph.length_le_depth_of_nodup_isChain hl'_nd hl'_ch
    simp only [l', List.length_cons, hl_len'] at hle
    omega
  have hnonloop : ∀ r : ℕ, (hr : 1 ≤ r) → (hrp : r < p) →
      ¬ IsLoopVertex (signDepDigraph A) (l[r]'(hl_len' ▸ hrp)) := by
    intro r hr hrp hloop
    have hstep := List.isChain_iff_getElem.mp hch (r - 1) (by omega)
    have hr1 : r - 1 + 1 = r := by omega
    simp only [hr1, signDepDigraph_adj] at hstep
    rw [isLoopVertex_signDepDigraph_iff] at hloop
    have heq : l[r - 1]'(hl_len' ▸ by omega) = l[r]'(hl_len' ▸ hrp) := hstep.trans hloop
    have hinj := (hnd.getElem_inj_iff).mp heq
    omega
  let d₀ : SignVec n :=
    ⟨fun j ↦ if IsLoopVertex (signDepDigraph A) j then 1 else -1,
      fun j ↦ by by_cases h : IsLoopVertex (signDepDigraph A) j <;> simp [h]⟩
  have hd₀_loop : ∀ x : Fin n, IsLoopVertex (signDepDigraph A) x → d₀ x = 1 := by
    intro x hx
    change (if IsLoopVertex (signDepDigraph A) x then (1 : ℝ) else -1) = 1
    simp [hx]
  have hd₀_nonloop : ∀ x : Fin n, ¬ IsLoopVertex (signDepDigraph A) x → d₀ x = -1 := by
    intro x hx
    change (if IsLoopVertex (signDepDigraph A) x then (1 : ℝ) else -1) = -1
    simp [hx]
  let f : SignVec n := stabilizedSign A 1
  have hf : IsLoopVertex (signTransitionDigraph A) f := isLoopVertex_stabilizedSign hm hn hA 1
  obtain ⟨t₀, _, hdiff₀⟩ := exists_mem_component_signDiffVec_eq hm hn hA hf hd₀_loop
  let chain : List (SignVec n) := List.ofFn (fun k : Fin p ↦ (signMapV A)^[k.1] t₀)
  have hchain_ch : chain.IsChain (signTransitionDigraph A).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen_c : chain.length = p := List.length_ofFn
    have hi1 : i + 1 < p := hlen_c ▸ hi
    have hi0 : i < p := by omega
    have hc1 : chain[i] = (signMapV A)^[i] t₀ := by simp [chain]
    have hc2 : chain[i + 1] = (signMapV A)^[i + 1] t₀ := by simp [chain]
    rw [hc1, hc2, signTransitionDigraph_adj, Function.iterate_succ_apply']
  have hchain_nd : chain.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    by_contra hne
    have hab_lt_or : a.1 < b.1 ∨ b.1 < a.1 :=
      lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    suffices hcontra : ∀ (i j : Fin p), i.1 < j.1 →
        (signMapV A)^[i.1] t₀ ≠ (signMapV A)^[j.1] t₀ by
      rcases hab_lt_or with hlt | hlt
      · exact hcontra a b hlt hab
      · exact hcontra b a hlt hab.symm
    intro a' b' hlt' hab'
    have hdiff_iter : ∀ s : ℕ, ∀ j : Fin n,
        (signDiffVec A ((signMapV A)^[s] t₀)) j =
          d₀ ((fun x ↦ rowDomIdx A (colDomIdx A x))^[s] j) := by
      intro s j
      induction s generalizing j with
      | zero => simp [hdiff₀]
      | succ s ih =>
        rw [Function.iterate_succ_apply', signDiffVec_signMapV_apply hm hn hA,
          ih (rowDomIdx A (colDomIdx A j)), Function.iterate_succ_apply]
    have hg_step : ∀ r s : ℕ, (hrs : r + s < l.length) →
        (fun x ↦ rowDomIdx A (colDomIdx A x))^[s] (l[r + s]'hrs) =
          l[r]'(Nat.lt_of_le_of_lt (Nat.le_add_right r s) hrs) := by
      intro r s hrs
      induction s generalizing r with
      | zero => simp
      | succ s ih =>
        rw [Function.iterate_succ_apply]
        have hrs1 : r + s + 1 < l.length := by omega
        have hstep := List.isChain_iff_getElem.mp hch (r + s) hrs1
        simp only [signDepDigraph_adj] at hstep
        have heq1 : l[r + (s + 1)]'hrs = l[r + s + 1]'hrs1 := by congr 1
        rw [heq1, ← hstep]
        exact ih r (by omega)
    have hb_lt_l : b'.1 < l.length := by rw [hl_len']; exact b'.2
    let j_target : Fin n := l[b'.1]'hb_lt_l
    have hEqDiff : (signDiffVec A ((signMapV A)^[a'.1] t₀)) j_target =
        (signDiffVec A ((signMapV A)^[b'.1] t₀)) j_target :=
      congrArg (fun v : SignVec n ↦ (signDiffVec A v) j_target) hab'
    rw [hdiff_iter a'.1 j_target, hdiff_iter b'.1 j_target] at hEqDiff
    have hba_lt : b'.1 - a'.1 < l.length := by omega
    have hleft_idx : (fun x ↦ rowDomIdx A (colDomIdx A x))^[a'.1] j_target =
        l[b'.1 - a'.1]'hba_lt := by
      have h1 := hg_step (b'.1 - a'.1) a'.1 (by rw [Nat.sub_add_cancel hlt'.le]; exact hb_lt_l)
      have hidx : l[b'.1 - a'.1 + a'.1]'(by rw [Nat.sub_add_cancel hlt'.le]; exact hb_lt_l) =
          j_target := by
        congr 1; omega
      rwa [hidx] at h1
    have h0_lt : 0 < l.length := hl_len' ▸ hp_pos
    have hright_idx : (fun x ↦ rowDomIdx A (colDomIdx A x))^[b'.1] j_target = l[0]'h0_lt := by
      have h1 := hg_step 0 b'.1 (by rw [zero_add]; exact hb_lt_l)
      have hidx : l[0 + b'.1]'(by rw [zero_add]; exact hb_lt_l) = j_target := by
        congr 1; omega
      rwa [hidx] at h1
    rw [hleft_idx, hright_idx, hd₀_loop _ hhead_loop,
      hd₀_nonloop _ (hnonloop (b'.1 - a'.1) (by omega) (by omega))] at hEqDiff
    norm_num at hEqDiff
  have hle := Digraph.length_le_depth_of_nodup_isChain hchain_nd hchain_ch
  simpa [chain] using hle

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, the stabilization horizon
`depth (signDepDigraph A) - 1` is at most `min m (n - 1)`. -/
theorem depth_signDepDigraph_sub_one_le_min [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    depth (signDepDigraph A) - 1 ≤ min m (n - 1) := by
  set p := depth (signDepDigraph A)
  have hp_n : p ≤ n := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  refine le_min ?_ (by omega)
  obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth (signDepDigraph A)
  have hstep_eq : ∀ s : ℕ, (hs : s + 1 < l.length) →
      l[s]'(by omega) = rowDomIdx A (colDomIdx A (l[s + 1]'hs)) := fun s hs ↦
    (signDepDigraph_adj A _ _).mp (List.isChain_iff_getElem.mp hch s hs)
  have hrow_bounds : ∀ s : ℕ, (hs : s + 1 < l.length) →
      ‖Aᵀ (l[s + 1]'hs)‖ < ‖A (colDomIdx A (l[s + 1]'hs))‖ ∧
      ‖A (colDomIdx A (l[s + 1]'hs))‖ ≤ ‖Aᵀ (l[s]'(by omega))‖ := by
    intro s hs
    set i_s := colDomIdx A (l[s + 1]'hs)
    have hne : l[s + 1]'hs ≠ rowDomIdx A i_s := by
      intro heq
      have hinj := (hnd.getElem_inj_iff).mp ((hstep_eq s hs).trans heq.symm)
      omega
    have hcol_norm : ‖Aᵀ (l[s + 1]'hs)‖ = |A i_s (l[s + 1]'hs)| := by
      simpa only [transpose_apply, i_s, colDomIdx_def] using
        (hA.col_isAlternanceFree hm (l[s + 1]'hs)).abs_maxAbsIdx_eq_norm.symm
    have hrow_norm : ‖A i_s‖ = |A i_s (l[s]'(by omega))| := by
      rw [hstep_eq s hs, rowDomIdx_def]
      exact (hA.row_isAlternanceFree hn i_s).abs_maxAbsIdx_eq_norm.symm
    have hlt : |A i_s (l[s + 1]'hs)| < |A i_s (rowDomIdx A i_s)| := by
      rw [rowDomIdx_def]
      exact (hA.row_isAlternanceFree hn i_s).abs_lt_of_ne (by simpa [rowDomIdx_def] using hne)
    have hle : |A i_s (l[s]'(by omega))| ≤ ‖Aᵀ (l[s]'(by omega))‖ := by
      simpa only [Real.norm_eq_abs, transpose_apply] using
        norm_le_pi_norm (Aᵀ (l[s]'(by omega))) i_s
    refine ⟨?_, ?_⟩
    · rw [hcol_norm, hrow_norm, hstep_eq s hs]
      exact hlt
    · rw [hrow_norm]
      exact hle
  have hcol_anti : ∀ u v : ℕ, (huv : u ≤ v) → (hv : v < l.length) →
      ‖Aᵀ (l[v]'hv)‖ ≤ ‖Aᵀ (l[u]'(by omega))‖ := by
    intro u v huv hv
    induction v with
    | zero =>
      have hu0 : u = 0 := by omega
      subst hu0; exact le_rfl
    | succ v ih =>
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · have hbounds := hrow_bounds v hv
        exact (hbounds.1.le.trans hbounds.2).trans (ih (by omega) (by omega))
  let f : Fin (p - 1) → Fin m := fun r ↦ colDomIdx A (l[r.1 + 1]'(by omega))
  have hf_strict : ∀ a b : Fin (p - 1), a.1 < b.1 → ‖A (f b)‖ < ‖A (f a)‖ := by
    intro a b hab
    have hb_le : ‖A (f b)‖ ≤ ‖Aᵀ (l[b.1]'(by omega))‖ := (hrow_bounds b.1 (by omega)).2
    have hmid : ‖Aᵀ (l[b.1]'(by omega))‖ ≤ ‖Aᵀ (l[a.1 + 1]'(by omega))‖ :=
      hcol_anti (a.1 + 1) b.1 (by omega) (by omega)
    have ha_lt : ‖Aᵀ (l[a.1 + 1]'(by omega))‖ < ‖A (f a)‖ := (hrow_bounds a.1 (by omega)).1
    exact (hb_le.trans hmid).trans_lt ha_lt
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hf_strict a b hlt).ne (congrArg (fun i ↦ ‖A i‖) hab.symm)
    · exact (hf_strict b a hgt).ne (congrArg (fun i ↦ ‖A i‖) hab)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj

/-- For `1 < m`, `1 < n`, `A ∈ PC_{m,n}`, and any initial Chebyshev vector `v₀`, the sign vector
of `altMinV A v₀ k` equals `stabilizedSign A hv₀.toSignVec` for every `k ≥ min m n`. -/
theorem toSignVec_altMinV_eq_stabilizedSign_of_min_le (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : min m n ≤ k) :
    (hA.isChebyshevVec_altMinV hv₀ k).toSignVec = stabilizedSign A hv₀.toSignVec := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdepth := depth_signDepDigraph_sub_one_le_min hm hn hA
  exact toSignVec_altMinV_eq_stabilizedSign hm hn hA hv₀ (by omega)

/-- For `1 < m`, `1 < n`, `A ∈ PC_{m,n}`, and any initial Chebyshev vector `v₀`, the coordinatewise
signs of `altMinU A v₀ k` stabilize to `signMapT A (stabilizedSign A hv₀.toSignVec)` for every
`k > min m n`. -/
theorem chebyshevSign_altMinU_eq_of_min_lt (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : min m n < k) :
    chebyshevSign (altMinU A v₀ k) = signMapT A (stabilizedSign A hv₀.toSignVec) := by
  set s := stabilizedSign A hv₀.toSignVec
  have hv_eq : chebyshevSign (altMinV A v₀ (k - 1)) = chebyshevSign (s : Fin n → ℝ) := by
    rw [chebyshevSign_coe_signVec, ← (hA.isChebyshevVec_altMinV hv₀ (k - 1)).coe_toSignVec]
    exact congrArg Subtype.val
      (toSignVec_altMinV_eq_stabilizedSign_of_min_le hm hn hA hv₀ (k := k - 1) (by omega))
  rw [altMinU_def, coe_signMapT_of_preservesChebyshev hA s]
  exact chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq hn hA
    (hA.isChebyshevVec_altMinV hv₀ (k - 1)) s.isChebyshevVec hv_eq

/-- Bundled `SignVec` form of `chebyshevSign_altMinU_eq_of_min_lt`: for every `k > min m n`, the
sign vector of `altMinU A v₀ k` equals `signMapT A (stabilizedSign A hv₀.toSignVec)`. -/
theorem toSignVec_altMinU_eq_of_min_lt (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : min m n < k) :
    (hA.isChebyshevVec_altMinU hv₀ k).toSignVec = signMapT A (stabilizedSign A hv₀.toSignVec) :=
  SignVec.coe_inj.mp ((hA.isChebyshevVec_altMinU hv₀ k).coe_toSignVec.trans
    (chebyshevSign_altMinU_eq_of_min_lt hm hn hA hv₀ hk))

end SignTransitionComponents

end Matrix
end Papers.arxiv_2212_01438
end
