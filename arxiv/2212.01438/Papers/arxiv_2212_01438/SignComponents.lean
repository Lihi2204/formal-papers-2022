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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2212_01438.SignAnalysis

/-!
# Tree Components of $G_A$, Convex Components of $\mathrm{PC}_{m,n}$, and Benchmarks

This module completes the formalization of the sign transition graph decomposition, the convex
connected components of $\mathrm{PC}_{m,n}$ (including the characterization and one-step sign
stabilization of components containing rank-1 matrices), and nonsingular $3 \times 3$ benchmark
matrices from `signAnalysis.tex` (lines 205–300) of Morozov,
Smirnov, and Zamarashkin, *On the optimal rank-1 approximation of matrices in the Chebyshev norm*,
building on `Papers.arxiv_2212_01438.SignAnalysis`.

## Main declarations

* `Matrix.loopCols`, `Matrix.mem_loopCols_iff_exists_abs_eq_col_and_row_norm`,
  `Matrix.reachable_signTransitionDigraph_iff_eq_on_loopCols`,
  `Matrix.connectedComponentMk_signTransitionDigraph_eq_iff_eq_on_loopCols`,
  `Matrix.connectedComponentSignTransitionEquiv`,
  `Matrix.card_connectedComponents_signTransitionDigraph`,
  `Matrix.card_connectedComponent_signTransitionDigraph`,
  `Matrix.connectedComponent_toSimpleGraph_isTree`,
  `Matrix.existsUnique_isLoopVertex_mem_connectedComponent`:
  loop-column set $F$, restriction criterion, component count $2^{|F|}$ and size $2^{n - |F|}$,
  tree structure, and uniqueness of the loop vertex per component.
* `Matrix.existsUnique_mem_connectedComponent_signDiffVec_eq`,
  `Matrix.connectedComponentSignDiffEquiv`,
  `Matrix.eq_connectedComponentSignDiffEquiv_of_signDiffVec_eq`,
  `Matrix.induce_signTransitionDigraph_adj_connectedComponentSignDiffEquiv_iff`,
  `Matrix.connectedComponent_iso_signTransitionDigraph`,
  `Matrix.depth_induce_connectedComponent_signTransitionDigraph`,
  `Matrix.depth_induce_connectedComponent_eq_depth_signDepDigraph`:
  canonical $d$-preserving bijection between components of $G_A$, directed/undirected induced
  graph isomorphism, and equality of component depth with the depths of $G_A$ and $G_A^{sd}$.
* `Matrix.SameDomPattern`, `Matrix.domRegion`, `Matrix.isOpen_domRegion`,
  `Matrix.convex_domRegion`, `Matrix.connectedComponentIn_preservesChebyshevSet_eq_domRegion`,
  `Matrix.convex_connectedComponentIn_preservesChebyshevSet`,
  `Matrix.connectedComponent_preservesChebyshevSet_iff`,
  `Matrix.signTransitionDigraph_eq_of_connectedComponentIn_eq`,
  `Matrix.exists_rank_one_mem_connectedComponentIn_iff`,
  `Matrix.depth_signDepDigraph_eq_two_of_exists_rank_one`,
  `Matrix.depth_signTransitionDigraph_eq_two_of_exists_rank_one`,
  `Matrix.card_loopCols_eq_one_of_exists_rank_one`,
  `Matrix.card_connectedComponents_eq_two_of_exists_rank_one`,
  `Matrix.natCard_isLoopVertex_eq_two_of_exists_rank_one`,
  `Matrix.chebyshevSign_altMinV_eq_of_exists_rank_one`,
  `Matrix.chebyshevSign_altMinU_succ_eq_of_exists_rank_one`:
  open convex connected components of $\mathrm{PC}_{m,n}$, invariance of $G_A$, and rank-1
  component characterization and one-step sign stabilization.
* `Matrix.signBenchmarkMatrix3`, `Matrix.fourCompBenchmarkMatrix3`:
  nonsingular $3 \times 3$ benchmark matrices in $\mathrm{PC}_{3,3}$.

## Source correspondence

*  (`signAnalysis.tex:205–247`):
  `Matrix.loopCols`, `Matrix.mem_loopCols_iff_exists_abs_eq_col_and_row_norm`,
  `Matrix.reachable_signTransitionDigraph_iff_eq_on_loopCols`,
  `Matrix.connectedComponentMk_signTransitionDigraph_eq_iff_eq_on_loopCols`,
  `Matrix.card_connectedComponent_signTransitionDigraph`,
  `Matrix.card_connectedComponents_signTransitionDigraph`,
  `Matrix.natCard_weaklyConnectedComponent_signTransitionDigraph`,
  `Matrix.connectedComponent_toSimpleGraph_isTree`,
  `Matrix.existsUnique_isLoopVertex_mem_connectedComponent`,
  `Matrix.existsUnique_mem_connectedComponent_signDiffVec_eq`,
  `Matrix.connectedComponentSignDiffEquiv`,
  `Matrix.eq_connectedComponentSignDiffEquiv_of_signDiffVec_eq`,
  `Matrix.induce_signTransitionDigraph_adj_connectedComponentSignDiffEquiv_iff`,
  `Matrix.connectedComponent_iso_signTransitionDigraph`,
  `Matrix.depth_induce_connectedComponent_signTransitionDigraph`,
  `Matrix.depth_induce_connectedComponent_eq_depth_signDepDigraph`.
* `Remark` on connected components of $\mathrm{PC}_{m,n}$ and rank-1 components
  (`signAnalysis.tex:288–300`):
  `Matrix.SameDomPattern`, `Matrix.domRegion`, `Matrix.isOpen_domRegion`, `Matrix.convex_domRegion`,
  `Matrix.connectedComponentIn_preservesChebyshevSet_eq_domRegion`,
  `Matrix.convex_connectedComponentIn_preservesChebyshevSet`,
  `Matrix.connectedComponent_preservesChebyshevSet_iff`,
  `Matrix.signTransitionDigraph_eq_of_sameDomPattern`,
  `Matrix.signTransitionDigraph_eq_of_connectedComponentIn_eq`,
  `Matrix.exists_rank_one_mem_connectedComponentIn_iff`,
  `Matrix.depth_signDepDigraph_eq_two_of_exists_rank_one`,
  `Matrix.depth_signTransitionDigraph_eq_two_of_exists_rank_one`,
  `Matrix.card_loopCols_eq_one_of_exists_rank_one`,
  `Matrix.card_connectedComponents_eq_two_of_exists_rank_one`,
  `Matrix.natCard_isLoopVertex_eq_two_of_exists_rank_one`,
  `Matrix.chebyshevSign_altMinV_eq_of_exists_rank_one`,
  `Matrix.chebyshevSign_altMinU_eq_of_exists_rank_one`,
  `Matrix.chebyshevSign_altMinU_succ_eq_of_exists_rank_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01438

open _root_.Matrix _root_.Digraph
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

namespace Matrix

open _root_.Papers.arxiv_2212_01438.Digraph

/-! ### Part 1: Component count, tree structure, component isomorphisms, and induced depth -/

section TreeComponents

variable {m n : ℕ}

/-- The set $F \subseteq \mathrm{Fin}\, n$ of loop columns of `signDepDigraph A`. -/
@[expose]
noncomputable def loopCols [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin n) :=
  @Finset.univ (Fin n) _ |>.filter (fun j ↦ @decide (IsLoopVertex (signDepDigraph A) j)
    (Classical.propDecidable _))

theorem loopCols_def [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    loopCols A = Finset.univ.filter (fun j ↦ @decide (IsLoopVertex (signDepDigraph A) j)
      (Classical.propDecidable _)) := by rfl

@[simp, grind =]
theorem mem_loopCols_iff [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    j ∈ loopCols A ↔ IsLoopVertex (signDepDigraph A) j := by
  simp [loopCols]

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, a column `j` belongs to `loopCols A` iff there is a
row `i` whose entry `A i j` simultaneously attains the column norm `‖Aᵀ j‖` and the row norm
`‖A i‖`. -/
theorem mem_loopCols_iff_exists_abs_eq_col_and_row_norm [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (j : Fin n) :
    j ∈ loopCols A ↔ ∃ i : Fin m, |A i j| = ‖Aᵀ j‖ ∧ |A i j| = ‖A i‖ := by
  rw [mem_loopCols_iff, isLoopVertex_signDepDigraph_iff_abs_eq_norm hn hA]
  refine ⟨fun hrow ↦ ⟨colDomIdx A j, ?_, hrow⟩, fun ⟨i, hcol, hrow⟩ ↦ ?_⟩
  · simpa only [transpose_apply, colDomIdx_def] using
      (hA.col_isAlternanceFree hm j).abs_maxAbsIdx_eq_norm
  · have hi : i = colDomIdx A j := by
      rw [colDomIdx_def]
      exact ((hA.col_isAlternanceFree hm j).abs_eq_norm_iff i).mp
        (by simpa only [transpose_apply] using hcol)
    rwa [← hi]

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, `loopCols A` is nonempty. -/
theorem loopCols_nonempty [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) : (loopCols A).Nonempty := by
  obtain ⟨j, hj⟩ := exists_isLoopVertex_signDepDigraph hm hn hA
  exact ⟨j, (mem_loopCols_iff A j).mpr hj⟩

/-- Two sign vectors belong to the same weakly connected component of `signTransitionDigraph A` iff
they agree on all loop columns `l ∈ loopCols A`. -/
theorem reachable_signTransitionDigraph_iff_eq_on_loopCols [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (t₁ t₂ : SignVec n) :
    (signTransitionDigraph A).toSimpleGraphInclusive.Reachable t₁ t₂ ↔
      ∀ l ∈ loopCols A, t₁ l = t₂ l := by
  rw [reachable_signTransitionDigraph_iff hm hn hA]
  constructor
  · intro hstab l hl
    have hloop : IsLoopVertex (signDepDigraph A) l := (mem_loopCols_iff A l).mp hl
    rw [← stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t₁ hloop,
      ← stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t₂ hloop, hstab]
  · intro heq
    refine eq_of_isLoopVertex_of_eq_on_loopCols hm hn hA
      (isLoopVertex_stabilizedSign hm hn hA t₁) (isLoopVertex_stabilizedSign hm hn hA t₂)
      fun l hl ↦ ?_
    rw [stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t₁ hl,
      stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t₂ hl]
    exact heq l ((mem_loopCols_iff A l).mpr hl)

/-- Two sign vectors determine the same connected component of
`(signTransitionDigraph A).toSimpleGraphInclusive` iff they agree on all `l ∈ loopCols A`. -/
theorem connectedComponentMk_signTransitionDigraph_eq_iff_eq_on_loopCols [NeZero m] [NeZero n]
    (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (t₁ t₂ : SignVec n) :
    (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk t₁ =
        (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk t₂ ↔
      ∀ l ∈ loopCols A, t₁ l = t₂ l := by
  rw [SimpleGraph.ConnectedComponent.eq,
    reachable_signTransitionDigraph_iff_eq_on_loopCols hm hn hA]

private noncomputable def componentRoot (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) : SignVec n :=
  c.lift (stabilizedSign A) fun t₁ t₂ p _ ↦
    (reachable_signTransitionDigraph_iff hm hn hA t₁ t₂).mp p.reachable

private lemma isLoopVertex_componentRoot (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    IsLoopVertex (signTransitionDigraph A) (componentRoot hm hn hA c) :=
  c.ind fun t ↦ isLoopVertex_stabilizedSign hm hn hA t

private lemma stabilizedSign_componentRoot (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    stabilizedSign A (componentRoot hm hn hA c) = componentRoot hm hn hA c :=
  ((isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign hm hn hA _).mp
    (isLoopVertex_componentRoot hm hn hA c)).symm

private lemma mem_connectedComponent_iff_stabilizedSign_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) (t : SignVec n) :
    t ∈ c ↔ stabilizedSign A t = componentRoot hm hn hA c := by
  refine c.ind fun t₀ ↦ ?_
  dsimp only [componentRoot, SimpleGraph.ConnectedComponent.lift_mk]
  exact connectedComponentMk_signTransitionDigraph_eq_iff hm hn hA t t₀

private lemma componentRoot_mem (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    componentRoot hm hn hA c ∈ c :=
  (mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c _).mpr
    (stabilizedSign_componentRoot hm hn hA c)

private noncomputable def signVecOfBoolPred (P : Fin n → Prop) [DecidablePred P] (f : SignVec n)
    (b : {j : Fin n // P j} → Bool) : SignVec n :=
  ⟨fun j ↦ if hj : P j then (if b ⟨j, hj⟩ then 1 else -1) else f j, fun j ↦ by
    by_cases hj : P j
    · cases hb : b ⟨j, hj⟩
      · left; dsimp only; simp [hj, hb]
      · right; dsimp only; simp [hj, hb]
    · dsimp only; simp only [hj, ↓reduceDIte]; exact f.apply_eq_neg_one_or_one j⟩

/-- Equivalence between `SimpleGraph.ConnectedComponent` of `signTransitionDigraph A` and
`loopCols A → Bool`. -/
noncomputable def connectedComponentSignTransitionEquiv [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent ≃ (loopCols A → Bool) := by
  classical
  exact
    { toFun := fun C j ↦ @decide ((componentRoot hm hn hA C) j.1 = 1) (Classical.propDecidable _)
      invFun := fun b ↦ (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk
        (signVecOfBoolPred (· ∈ loopCols A) 1 b)
      left_inv := fun C ↦ C.ind fun t ↦ by
        rw [connectedComponentMk_signTransitionDigraph_eq_iff_eq_on_loopCols hm hn hA]
        intro l hl
        have hl_loop : IsLoopVertex (signDepDigraph A) l := (mem_loopCols_iff A l).mp hl
        change (if hj : l ∈ loopCols A then
            (if @decide ((stabilizedSign A t) l = 1) (Classical.propDecidable _) then (1 : ℝ)
             else -1) else 1) = t l
        simp only [hl, ↓reduceDIte,
          stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA t hl_loop]
        rcases t.apply_eq_neg_one_or_one l with h1 | h1 <;> rw [h1] <;> norm_num
      right_inv := fun b ↦ by
        ext ⟨j, hj⟩
        have hj_loop : IsLoopVertex (signDepDigraph A) j := (mem_loopCols_iff A j).mp hj
        let s₀ := signVecOfBoolPred (· ∈ loopCols A) 1 b
        have hval : (stabilizedSign A s₀) j = if b ⟨j, hj⟩ then 1 else -1 := by
          rw [stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA s₀ hj_loop]
          change (if h : j ∈ loopCols A then (if b ⟨j, h⟩ then (1 : ℝ) else -1) else 1) = _
          simp [hj]
        change @decide ((stabilizedSign A s₀) j = 1) (Classical.propDecidable _) = b ⟨j, hj⟩
        simp only [hval]
        cases hb : b ⟨j, hj⟩ <;> norm_num }

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, the number of weakly connected components of
`signTransitionDigraph A` is `2 ^ (loopCols A).card`. -/
theorem card_connectedComponents_signTransitionDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    Fintype.card (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent =
      2 ^ (loopCols A).card := by
  classical
  rw [Fintype.card_congr (connectedComponentSignTransitionEquiv hm hn hA), Fintype.card_fun,
    Fintype.card_coe, Fintype.card_bool]

/-- Cardinality `2 ^ (loopCols A).card` of `Quiver.WeaklyConnectedComponent` of
`signTransitionDigraph A`. -/
theorem natCard_weaklyConnectedComponent_signTransitionDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    Nat.card (@Quiver.WeaklyConnectedComponent (SignVec n)
      ⟨(signTransitionDigraph A).AdjHom⟩) = 2 ^ (loopCols A).card := by
  classical
  let e : @Quiver.WeaklyConnectedComponent (SignVec n) ⟨(signTransitionDigraph A).AdjHom⟩ ≃
      (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent :=
    { toFun := Quotient.lift (fun t ↦
        (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk t)
        (fun t₁ t₂ h ↦ SimpleGraph.ConnectedComponent.eq.mpr
          ((weaklyConnectedComponent_signTransitionDigraph_mk_eq_mk_iff A t₁ t₂).mp
            (Quotient.sound h)))
      invFun := SimpleGraph.ConnectedComponent.lift
        (fun t ↦ @Quiver.WeaklyConnectedComponent.mk (SignVec n)
          ⟨(signTransitionDigraph A).AdjHom⟩ t)
        (fun t₁ t₂ p _ ↦
          (weaklyConnectedComponent_signTransitionDigraph_mk_eq_mk_iff A t₁ t₂).mpr p.reachable)
      left_inv := fun c ↦ Quotient.inductionOn c (fun _ ↦ rfl)
      right_inv := fun c ↦ c.ind (fun _ ↦ rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact card_connectedComponents_signTransitionDigraph hm hn hA

/-- Every connected component `c` of `signTransitionDigraph A` has `2 ^ (n - (loopCols A).card)`
vertices. -/
theorem card_connectedComponent_signTransitionDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    Nat.card c = 2 ^ (n - (loopCols A).card) := by
  classical
  let f : SignVec n := componentRoot hm hn hA c
  have hf_stab : stabilizedSign A f = f := stabilizedSign_componentRoot hm hn hA c
  have hmem : ∀ t : SignVec n, t ∈ c ↔ stabilizedSign A t = f :=
    mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c
  let e : c ≃ ({j : Fin n // j ∉ loopCols A} → Bool) :=
    { toFun := fun x j ↦ @decide (x.1 j.1 = 1) (Classical.propDecidable _)
      invFun := fun b ↦ ⟨signVecOfBoolPred (· ∉ loopCols A) f b, by
        rw [hmem]
        have hreach : (signTransitionDigraph A).toSimpleGraphInclusive.Reachable
            (signVecOfBoolPred (· ∉ loopCols A) f b) f := by
          rw [reachable_signTransitionDigraph_iff_eq_on_loopCols hm hn hA]
          intro l hl
          change (if hj : l ∉ loopCols A then _ else f l) = f l
          simp [hl]
        exact ((reachable_signTransitionDigraph_iff hm hn hA _ f).mp hreach).trans hf_stab⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; ext j
        change (if hj : j ∉ loopCols A then
          (if @decide (x.1 j = 1) (Classical.propDecidable _) then (1 : ℝ) else -1) else f j) =
          x.1 j
        by_cases hj : j ∈ loopCols A
        · simp only [hj, not_true_eq_false, ↓reduceDIte, ← (hmem x.1).mp x.2,
            stabilizedSign_apply_of_isLoopVertex_signDepDigraph hm hn hA x.1
              ((mem_loopCols_iff A j).mp hj)]
        · simp only [hj, not_false_eq_true, ↓reduceDIte]
          rcases x.1.apply_eq_neg_one_or_one j with h1 | h1 <;> rw [h1] <;> norm_num
      right_inv := fun b ↦ by
        ext ⟨j, hj⟩
        have hval : (signVecOfBoolPred (· ∉ loopCols A) f b) j = if b ⟨j, hj⟩ then 1 else -1 := by
          change (if h : j ∉ loopCols A then (if b ⟨j, h⟩ then (1 : ℝ) else -1) else f j) = _
          exact dite_eq_left_of_eq_true (eq_true hj)
        change @decide ((signVecOfBoolPred (· ∉ loopCols A) f b) j = 1)
          (Classical.propDecidable _) = b ⟨j, hj⟩
        simp only [hval]
        cases hb : b ⟨j, hj⟩ <;> norm_num }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun j : Fin n ↦ j ∈ loopCols A),
    Fintype.card_fin]
  simp only [Fintype.card_coe]

private lemma isCycle_getVert_inj {G : SimpleGraph (SignVec n)} {v : SignVec n}
    {p : G.Walk v v} (hp : p.IsCycle) {i j : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ p.length)
    (hj1 : 1 ≤ j) (hjL : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  have hsupp : p.support.length = p.length + 1 := p.length_support
  have h1 : p.support.tail[i - 1]'(by simp [hsupp]; omega) = p.getVert i := by
    rw [List.getElem_tail, p.getVert_eq_support_getElem (by omega)]; congr 1; omega
  have h2 : p.support.tail[j - 1]'(by simp [hsupp]; omega) = p.getVert j := by
    rw [List.getElem_tail, p.getVert_eq_support_getElem (by omega)]; congr 1; omega
  have hinj := (hp.support_nodup.getElem_inj_iff).mp (h1.trans (heq.trans h2.symm))
  omega

private lemma false_of_isCycle_adj_one_zero (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : SignVec n}
    {p : (signTransitionDigraph A).toSimpleGraphInclusive.Walk v v} (hp : p.IsCycle)
    (h10 : (signTransitionDigraph A).Adj (p.getVert 1) (p.getVert 0)) : False := by
  have hlt3 : 3 ≤ p.length := hp.three_le_length
  have hbwd : ∀ k : ℕ, k < p.length →
      (signTransitionDigraph A).Adj (p.getVert (k + 1)) (p.getVert k) := by
    intro k
    induction k with
    | zero => intro _; exact h10
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rcases (p.adj_getVert_succ (i := k + 1) hk).2 with h_bad | h_good
      · rw [signTransitionDigraph_adj] at hprev h_bad
        have heq := hprev.symm.trans h_bad
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · rw [show p.getVert 0 = p.getVert p.length by simp] at heq
          have := isCycle_getVert_inj hp (by omega) le_rfl (by omega) (by omega) heq
          omega
        · have := isCycle_getVert_inj hp hk_pos (by omega) (by omega) (by omega) heq
          omega
      · exact h_good
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ p.length →
      Relation.ReflTransGen (signTransitionDigraph A).Adj (p.getVert k) (p.getVert 1) := by
    intro k hk hkl
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · injection heq with hk0; subst hk0; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (hbwd k (by omega)) (ih (by omega) (by omega))
  have hacyc_dir := isAcyclicApartFromLoops_signTransitionDigraph hm hn hA
  rw [Digraph.isAcyclicApartFromLoops_def] at hacyc_dir
  exact (p.adj_getVert_succ (i := 0) (by omega)).1.symm
    (hacyc_dir (p.getVert 1) (p.getVert 0) h10 (by simpa using hchain p.length (by omega) le_rfl))

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, every weakly connected component of
`(signTransitionDigraph A).toSimpleGraphInclusive` is a tree (`SimpleGraph.IsTree`). -/
theorem connectedComponent_toSimpleGraph_isTree (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    c.toSimpleGraph.IsTree := by
  have hacyc : (signTransitionDigraph A).toSimpleGraphInclusive.IsAcyclic := by
    intro v p hp
    have hlt3 : 3 ≤ p.length := hp.three_le_length
    rcases (p.adj_getVert_succ (i := 0) (by omega)).2 with h01 | h10
    · have hrev : (signTransitionDigraph A).Adj (p.reverse.getVert 1) (p.reverse.getVert 0) := by
        rw [show p.reverse.getVert 0 = v by simp, p.getVert_reverse 1]
        rcases (p.adj_getVert_succ (i := p.length - 1) (by omega)).2 with hL0 | h0L
        · rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hL0
        · rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h0L
          rw [p.getVert_zero] at h01
          rw [signTransitionDigraph_adj] at h01 h0L
          have := isCycle_getVert_inj hp (i := 1) (j := p.length - 1)
            (by omega) (by omega) (by omega) (by omega) (h01.symm.trans h0L)
          omega
      exact false_of_isCycle_adj_one_zero hm hn hA hp.reverse hrev
    · exact false_of_isCycle_adj_one_zero hm hn hA hp h10
  exact hacyc.isTree_connectedComponent c

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, every weakly connected component `c` of
`signTransitionDigraph A` contains a unique loop vertex. -/
theorem existsUnique_isLoopVertex_mem_connectedComponent (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    ∃! t : SignVec n, t ∈ c ∧ IsLoopVertex (signTransitionDigraph A) t := by
  refine ⟨componentRoot hm hn hA c,
    ⟨componentRoot_mem hm hn hA c, isLoopVertex_componentRoot hm hn hA c⟩,
    fun t ⟨htc, htl⟩ ↦ ?_⟩
  exact ((isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign hm hn hA t).mp htl).trans
    ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c t).mp htc)

/-- Equivalence between loop vertices of `signTransitionDigraph A` and weakly connected components
of `(signTransitionDigraph A).toSimpleGraphInclusive`. -/
noncomputable def isLoopVertexSignTransitionEquivConnectedComponent (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    {t : SignVec n // IsLoopVertex (signTransitionDigraph A) t} ≃
      (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent where
  toFun x := (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk x.1
  invFun c := ⟨componentRoot hm hn hA c, isLoopVertex_componentRoot hm hn hA c⟩
  left_inv x := by
    apply Subtype.ext
    set c := (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk x.1
    exact (existsUnique_isLoopVertex_mem_connectedComponent hm hn hA c).unique
      ⟨componentRoot_mem hm hn hA c, isLoopVertex_componentRoot hm hn hA c⟩
      ⟨SimpleGraph.ConnectedComponent.connectedComponentMk_mem, x.2⟩
  right_inv c := componentRoot_mem hm hn hA c

/-- The number of loop vertices of `signTransitionDigraph A` equals `2 ^ (loopCols A).card`. -/
theorem natCard_isLoopVertex_signTransitionDigraph [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    Nat.card {t : SignVec n // IsLoopVertex (signTransitionDigraph A) t} =
      2 ^ (loopCols A).card := by
  classical
  rw [Nat.card_congr (isLoopVertexSignTransitionEquivConnectedComponent hm hn hA),
    Nat.card_eq_fintype_card]
  exact card_connectedComponents_signTransitionDigraph hm hn hA

private lemma signDiffVec_injOn_component' (A : Matrix (Fin m) (Fin n) ℝ) {t₁ t₂ : SignVec n}
    (hstab : stabilizedSign A t₁ = stabilizedSign A t₂)
    (hdiff : signDiffVec A t₁ = signDiffVec A t₂) : t₁ = t₂ := by
  ext i
  have hdi : (signDiffVec A t₁) i = (signDiffVec A t₂) i := by rw [hdiff]
  rw [signDiffVec_apply, signDiffVec_apply, hstab] at hdi
  exact (div_left_inj₀ ((stabilizedSign A t₂).apply_ne_zero i)).mp hdi

private def mulSignVec' (f d : SignVec n) : SignVec n :=
  ⟨fun i ↦ f i * d i, fun i ↦ by
    rcases f.apply_eq_neg_one_or_one i with h1 | h1 <;>
      rcases d.apply_eq_neg_one_or_one i with h2 | h2 <;>
      simp [h1, h2]⟩

private lemma mulSignVec'_apply (f d : SignVec n) (i : Fin n) :
    (mulSignVec' f d) i = f i * d i := by rfl

private lemma stabilizedSign_mulSignVec'_signDiffVec (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) (t : SignVec n) :
    stabilizedSign A (mulSignVec' (componentRoot hm hn hA c) (signDiffVec A t)) =
      componentRoot hm hn hA c := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hreach : (signTransitionDigraph A).toSimpleGraphInclusive.Reachable
      (mulSignVec' (componentRoot hm hn hA c) (signDiffVec A t)) (componentRoot hm hn hA c) := by
    rw [reachable_signTransitionDigraph_iff_eq_on_loopCols hm hn hA]
    intro l hl
    rw [mulSignVec'_apply,
      signDiffVec_apply_of_isLoopVertex_signDepDigraph hm hn hA t ((mem_loopCols_iff A l).mp hl),
      mul_one]
  exact ((reachable_signTransitionDigraph_iff hm hn hA _ _).mp hreach).trans
    (stabilizedSign_componentRoot hm hn hA c)

private lemma signDiffVec_mulSignVec'_componentRoot (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) (t : SignVec n) :
    signDiffVec A (mulSignVec' (componentRoot hm hn hA c) (signDiffVec A t)) = signDiffVec A t := by
  ext i
  rw [signDiffVec_apply, stabilizedSign_mulSignVec'_signDiffVec hm hn hA c t, mulSignVec'_apply,
    mul_div_cancel_left₀ _ ((componentRoot hm hn hA c).apply_ne_zero i)]

/-- Canonical bijection `g : c₁ ≃ c₂` between weakly connected components of
`signTransitionDigraph A` characterized by `signDiffVec A (g x).1 = signDiffVec A x.1`. -/
noncomputable def connectedComponentSignDiffEquiv (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) : c₁ ≃ c₂ where
  toFun x := ⟨mulSignVec' (componentRoot hm hn hA c₂) (signDiffVec A x.1),
    (mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ _).mpr
      (stabilizedSign_mulSignVec'_signDiffVec hm hn hA c₂ x.1)⟩
  invFun y := ⟨mulSignVec' (componentRoot hm hn hA c₁) (signDiffVec A y.1),
    (mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₁ _).mpr
      (stabilizedSign_mulSignVec'_signDiffVec hm hn hA c₁ y.1)⟩
  left_inv x := Subtype.ext <| signDiffVec_injOn_component' A
    ((stabilizedSign_mulSignVec'_signDiffVec hm hn hA c₁ _).trans
      ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₁ x.1).mp x.2).symm)
    ((signDiffVec_mulSignVec'_componentRoot hm hn hA c₁ _).trans
      (signDiffVec_mulSignVec'_componentRoot hm hn hA c₂ x.1))
  right_inv y := Subtype.ext <| signDiffVec_injOn_component' A
    ((stabilizedSign_mulSignVec'_signDiffVec hm hn hA c₂ _).trans
      ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ y.1).mp y.2).symm)
    ((signDiffVec_mulSignVec'_componentRoot hm hn hA c₂ _).trans
      (signDiffVec_mulSignVec'_componentRoot hm hn hA c₁ y.1))

@[simp]
theorem signDiffVec_connectedComponentSignDiffEquiv (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) (x : c₁) :
    signDiffVec A (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x).1 = signDiffVec A x.1 :=
  signDiffVec_mulSignVec'_componentRoot hm hn hA c₂ x.1

/-- Given any two weakly connected components `c₁, c₂` of `signTransitionDigraph A` and any vertex
`t₁ ∈ c₁`, there exists a unique vertex `t₂ ∈ c₂` with `signDiffVec A t₂ = signDiffVec A t₁`. -/
theorem existsUnique_mem_connectedComponent_signDiffVec_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent)
    {t₁ : SignVec n} (ht₁ : t₁ ∈ c₁) :
    ∃! t₂ : SignVec n, t₂ ∈ c₂ ∧ signDiffVec A t₂ = signDiffVec A t₁ := by
  let x₂ := connectedComponentSignDiffEquiv hm hn hA c₁ c₂ ⟨t₁, ht₁⟩
  refine ⟨x₂.1, ⟨x₂.2, signDiffVec_connectedComponentSignDiffEquiv hm hn hA c₁ c₂ ⟨t₁, ht₁⟩⟩,
    fun t₂' ⟨hmem', hdiff'⟩ ↦ signDiffVec_injOn_component' A ?_
      (hdiff'.trans (signDiffVec_connectedComponentSignDiffEquiv hm hn hA c₁ c₂ ⟨t₁, ht₁⟩).symm)⟩
  exact ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ t₂').mp hmem').trans
    ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ x₂.1).mp x₂.2).symm

@[simp]
theorem connectedComponentSignDiffEquiv_symm (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    (connectedComponentSignDiffEquiv hm hn hA c₁ c₂).symm =
      connectedComponentSignDiffEquiv hm hn hA c₂ c₁ :=
  Equiv.ext fun _ ↦ rfl

/-- Any map `g : c₁ → c₂` preserving `signDiffVec A` coincides with
`connectedComponentSignDiffEquiv hm hn hA c₁ c₂`. -/
theorem eq_connectedComponentSignDiffEquiv_of_signDiffVec_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent)
    {g : c₁ → c₂} (hg : ∀ x : c₁, signDiffVec A (g x).1 = signDiffVec A x.1) :
    g = connectedComponentSignDiffEquiv hm hn hA c₁ c₂ := by
  funext x; apply Subtype.ext
  refine signDiffVec_injOn_component' A ?_
    ((hg x).trans (signDiffVec_connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x).symm)
  exact ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ (g x).1).mp (g x).2).trans
    ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ _).mp
      (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x).2).symm

@[simp]
theorem connectedComponentSignDiffEquiv_self (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    connectedComponentSignDiffEquiv hm hn hA c c = Equiv.refl c :=
  Equiv.ext fun x ↦ congrFun
    (eq_connectedComponentSignDiffEquiv_of_signDiffVec_eq hm hn hA c c
      (g := Equiv.refl c) (fun _ ↦ rfl)).symm x

private lemma adj_connectedComponentSignDiffEquiv_imp (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent)
    {x y : c₁} (hxy : (signTransitionDigraph A).Adj x.1 y.1) :
    (signTransitionDigraph A).Adj
      (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x).1
      (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ y).1 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [signTransitionDigraph_adj] at hxy ⊢
  set gx := connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x
  set gy := connectedComponentSignDiffEquiv hm hn hA c₁ c₂ y
  refine signDiffVec_injOn_component' A ?_ ?_
  · rw [stabilizedSign_signMapV hm hn hA]
    exact ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ gx.1).mp gx.2).trans
      ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ gy.1).mp gy.2).symm
  · ext j
    rw [signDiffVec_signMapV_apply hm hn hA,
      signDiffVec_connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x,
      ← signDiffVec_signMapV_apply hm hn hA, hxy,
      signDiffVec_connectedComponentSignDiffEquiv hm hn hA c₁ c₂ y]

/-- `connectedComponentSignDiffEquiv` is an isomorphism of the directed subgraphs induced on
`c₁` and `c₂` by `signTransitionDigraph A`. -/
theorem induce_signTransitionDigraph_adj_connectedComponentSignDiffEquiv_iff
    (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent)
    (x y : c₁) :
    ((signTransitionDigraph A).induce (c₁ : Set (SignVec n))).Adj x y ↔
      ((signTransitionDigraph A).induce (c₂ : Set (SignVec n))).Adj
        (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ x)
        (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ y) := by
  simp only [Digraph.induce_adj]
  refine ⟨adj_connectedComponentSignDiffEquiv_imp hm hn hA c₁ c₂, fun h ↦ ?_⟩
  have hback := adj_connectedComponentSignDiffEquiv_imp hm hn hA c₂ c₁ h
  rwa [← connectedComponentSignDiffEquiv_symm hm hn hA c₁ c₂, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at hback

/-- Any two weakly connected components of `(signTransitionDigraph A).toSimpleGraphInclusive` are
isomorphic via a graph isomorphism preserving the unique loop vertex of each component. -/
theorem connectedComponent_iso_signTransitionDigraph (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c₁ c₂ : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    ∃ φ : c₁.toSimpleGraph ≃g c₂.toSimpleGraph,
      ∀ (r₁ : c₁) (r₂ : c₂),
        IsLoopVertex (signTransitionDigraph A) r₁.1 →
        IsLoopVertex (signTransitionDigraph A) r₂.1 →
        φ r₁ = r₂ := by
  let e := connectedComponentSignDiffEquiv hm hn hA c₁ c₂
  have hadj : ∀ x y : c₁, (signTransitionDigraph A).Adj x.1 y.1 ↔
      (signTransitionDigraph A).Adj (e x).1 (e y).1 := fun x y ↦ by
    simpa only [Digraph.induce_adj] using
      induce_signTransitionDigraph_adj_connectedComponentSignDiffEquiv_iff hm hn hA c₁ c₂ x y
  let φ : c₁.toSimpleGraph ≃g c₂.toSimpleGraph :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj,
          SimpleGraph.ConnectedComponent.toSimpleGraph_adj]
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, Subtype.coe_inj,
          e.apply_eq_iff_eq, hadj] }
  refine ⟨φ, fun r₁ r₂ hr₁ hr₂ ↦ Subtype.ext <| signDiffVec_injOn_component' A ?_ ?_⟩
  · exact ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ (e r₁).1).mp (e r₁).2).trans
      ((mem_connectedComponent_iff_stabilizedSign_eq hm hn hA c₂ r₂.1).mp r₂.2).symm
  · change signDiffVec A (connectedComponentSignDiffEquiv hm hn hA c₁ c₂ r₁).1 =
      signDiffVec A r₂.1
    rw [signDiffVec_connectedComponentSignDiffEquiv,
      (isLoopVertex_signTransitionDigraph_iff_signDiffVec_eq_one hm hn hA r₁.1).mp hr₁,
      (isLoopVertex_signTransitionDigraph_iff_signDiffVec_eq_one hm hn hA r₂.1).mp hr₂]

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, every weakly connected component `c` of
`signTransitionDigraph A` has induced digraph depth equal to `depth (signTransitionDigraph A)`. -/
theorem depth_induce_connectedComponent_signTransitionDigraph (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    depth ((signTransitionDigraph A).induce (c : Set (SignVec n))) =
      depth (signTransitionDigraph A) := by
  apply le_antisymm
  · obtain ⟨l, hlen, hnd, hch⟩ :=
      exists_nodup_isChain_length_eq_depth ((signTransitionDigraph A).induce (c : Set (SignVec n)))
    let l' : List (SignVec n) := l.map Subtype.val
    have hnd' : l'.Nodup := hnd.map Subtype.val_injective
    have hch' : l'.IsChain (signTransitionDigraph A).Adj := by
      rw [List.isChain_iff_getElem]
      intro k hk; rw [List.length_map] at hk
      simpa [l'] using List.isChain_iff_getElem.mp hch k hk
    have hle := Digraph.length_le_depth_of_nodup_isChain hnd' hch'
    rwa [List.length_map, hlen] at hle
  · obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth (signTransitionDigraph A)
    have h0 : 0 < l.length := hlen ▸ one_le_depth (signTransitionDigraph A)
    let c₀ := (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk (l[0]'h0)
    have hmem₀ : ∀ (k : ℕ) (hk : k < l.length), l[k]'hk ∈ c₀ := by
      intro k hk
      change (signTransitionDigraph A).toSimpleGraphInclusive.connectedComponentMk (l[k]'hk) = c₀
      rw [connectedComponentMk_signTransitionDigraph_eq_iff hm hn hA]
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep := (signTransitionDigraph_adj A _ _).mp (List.isChain_iff_getElem.mp hch k hk)
        rw [← hstep, stabilizedSign_signMapV hm hn hA, ih (by omega)]
    let e := connectedComponentSignDiffEquiv hm hn hA c₀ c
    let lc : List ((c : Set (SignVec n))) :=
      List.ofFn (fun k : Fin l.length ↦ e ⟨l[k.1]'k.2, hmem₀ k.1 k.2⟩)
    have hlc_nd : lc.Nodup := List.nodup_ofFn.mpr fun a b hab ↦
      Fin.ext ((hnd.getElem_inj_iff).mp (congrArg Subtype.val (e.injective hab)))
    have hlc_ch : lc.IsChain ((signTransitionDigraph A).induce (c : Set (SignVec n))).Adj := by
      rw [List.isChain_iff_getElem]
      intro k hk; rw [List.length_ofFn] at hk
      simp only [lc, List.getElem_ofFn]
      exact (induce_signTransitionDigraph_adj_connectedComponentSignDiffEquiv_iff
        hm hn hA c₀ c _ _).mp (Digraph.induce_adj.mpr (List.isChain_iff_getElem.mp hch k hk))
    have hle := Digraph.length_le_depth_of_nodup_isChain hlc_nd hlc_ch
    rwa [List.length_ofFn, hlen] at hle

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, the depth of any weakly connected component `c` of
`signTransitionDigraph A` equals `depth (signDepDigraph A)`. -/
theorem depth_induce_connectedComponent_eq_depth_signDepDigraph [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (c : (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent) :
    depth ((signTransitionDigraph A).induce (c : Set (SignVec n))) =
      depth (signDepDigraph A) :=
  (depth_induce_connectedComponent_signTransitionDigraph hm hn hA c).trans
    (depth_signTransitionDigraph_eq_depth_signDepDigraph hm hn hA)

end TreeComponents

/-! ### Part 2: Convexity, connected components of $\mathrm{PC}_{m,n}$, and rank-1 components -/

section PreservesChebyshevComponents

variable {m n : ℕ}

private lemma abs_apply_le_norm' {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

/-- Equivalence relation on matrices: `A` and `B` share the same dominant row/column indices and
dominant entry signs. -/
def SameDomPattern [NeZero m] [NeZero n] (A B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i : Fin m, rowDomIdx A i = rowDomIdx B i ∧
    Real.sign (A i (rowDomIdx A i)) = Real.sign (B i (rowDomIdx B i))) ∧
  (∀ j : Fin n, colDomIdx A j = colDomIdx B j ∧
    Real.sign (A (colDomIdx A j) j) = Real.sign (B (colDomIdx B j) j))

theorem sameDomPattern_def [NeZero m] [NeZero n] (A B : Matrix (Fin m) (Fin n) ℝ) :
    SameDomPattern A B ↔
      (∀ i : Fin m, rowDomIdx A i = rowDomIdx B i ∧
        Real.sign (A i (rowDomIdx A i)) = Real.sign (B i (rowDomIdx B i))) ∧
      (∀ j : Fin n, colDomIdx A j = colDomIdx B j ∧
        Real.sign (A (colDomIdx A j) j) = Real.sign (B (colDomIdx B j) j)) := by rfl

private lemma SameDomPattern.symm [NeZero m] [NeZero n] {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : SameDomPattern A B) : SameDomPattern B A :=
  ⟨fun i ↦ ⟨(h.1 i).1.symm, (h.1 i).2.symm⟩, fun j ↦ ⟨(h.2 j).1.symm, (h.2 j).2.symm⟩⟩

private lemma SameDomPattern.trans [NeZero m] [NeZero n] {A B C : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : SameDomPattern A B) (h₂ : SameDomPattern B C) : SameDomPattern A C :=
  ⟨fun i ↦ ⟨(h₁.1 i).1.trans (h₂.1 i).1, (h₁.1 i).2.trans (h₂.1 i).2⟩,
    fun j ↦ ⟨(h₁.2 j).1.trans (h₂.2 j).1, (h₁.2 j).2.trans (h₂.2 j).2⟩⟩

/-- Open convex region of matrices `B` whose strict row-dominant and column-dominant positions
match `(rowDomIdx A, colDomIdx A)` with entry signs matching those of `A`. -/
def domRegion [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {B : Matrix (Fin m) (Fin n) ℝ |
    (∀ i : Fin m, 0 < Real.sign (A i (rowDomIdx A i)) * B i (rowDomIdx A i) ∧
      ∀ j : Fin n, j ≠ rowDomIdx A i → |B i j| < |B i (rowDomIdx A i)|) ∧
    (∀ j : Fin n, 0 < Real.sign (A (colDomIdx A j) j) * B (colDomIdx A j) j ∧
      ∀ i : Fin m, i ≠ colDomIdx A j → |B i j| < |B (colDomIdx A j) j|)}

theorem domRegion_def [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    domRegion A =
      {B : Matrix (Fin m) (Fin n) ℝ |
        (∀ i : Fin m, 0 < Real.sign (A i (rowDomIdx A i)) * B i (rowDomIdx A i) ∧
          ∀ j : Fin n, j ≠ rowDomIdx A i → |B i j| < |B i (rowDomIdx A i)|) ∧
        (∀ j : Fin n, 0 < Real.sign (A (colDomIdx A j) j) * B (colDomIdx A j) j ∧
          ∀ i : Fin m, i ≠ colDomIdx A j → |B i j| < |B (colDomIdx A j) j|)} := by rfl

@[simp, grind =]
theorem mem_domRegion_iff [NeZero m] [NeZero n] (A B : Matrix (Fin m) (Fin n) ℝ) :
    B ∈ domRegion A ↔
      (∀ i : Fin m, 0 < Real.sign (A i (rowDomIdx A i)) * B i (rowDomIdx A i) ∧
        ∀ j : Fin n, j ≠ rowDomIdx A i → |B i j| < |B i (rowDomIdx A i)|) ∧
      (∀ j : Fin n, 0 < Real.sign (A (colDomIdx A j) j) * B (colDomIdx A j) j ∧
        ∀ i : Fin m, i ≠ colDomIdx A j → |B i j| < |B (colDomIdx A j) j|) := by rfl

private lemma isAlternanceFree_of_strict {k : ℕ} {v : Fin k → ℝ} (i₀ : Fin k)
    (h : ∀ j : Fin k, j ≠ i₀ → |v j| < |v i₀|) : IsAlternanceFree v ∧ |v i₀| = ‖v‖ := by
  have hnorm : |v i₀| = ‖v‖ :=
    le_antisymm (abs_apply_le_norm' v i₀) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
      rw [Real.norm_eq_abs]; exact if hj : j = i₀ then hj ▸ le_rfl else (h j hj).le)
  exact ⟨(isAlternanceFree_def v).mpr
    ⟨i₀, hnorm, fun j hj ↦ by_contra fun hne ↦ (h j hne).ne (hj.trans hnorm.symm)⟩, hnorm⟩

/-- Every `domRegion A` is contained in `preservesChebyshevSet m n` when `1 < m` and `1 < n`. -/
theorem domRegion_subset_preservesChebyshevSet [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    domRegion A ⊆ preservesChebyshevSet m n := by
  intro B hB
  rw [mem_preservesChebyshevSet_iff, preservesChebyshev_iff_row_col_isAlternanceFree hm hn]
  exact ⟨fun i ↦ (isAlternanceFree_of_strict (rowDomIdx A i) (hB.1 i).2).1,
    fun j ↦ (isAlternanceFree_of_strict (colDomIdx A j) (hB.2 j).2).1⟩

/-- Every matrix `A ∈ PC_{m,n}` belongs to `domRegion A`. -/
theorem mem_domRegion_self [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    A ∈ domRegion A := by
  refine ⟨fun i ↦ ⟨?_, fun j hj ↦ (hA.row_isAlternanceFree hn i).abs_lt_of_ne
      (by rwa [← rowDomIdx_def])⟩,
    fun j ↦ ⟨?_, fun i hi ↦ (hA.col_isAlternanceFree hm j).abs_lt_of_ne
      (by rwa [← colDomIdx_def])⟩⟩
  · rcases lt_or_gt_of_ne (abs_pos.mp (abs_rowDomIdx_pos hn hA i)) with h | h <;>
      [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> linarith
  · rcases lt_or_gt_of_ne (abs_pos.mp (abs_colDomIdx_pos hm hA j)) with h | h <;>
      [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> linarith

/-- Every `domRegion A` is open in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isOpen_domRegion [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    IsOpen (domRegion A) := by
  have heq : domRegion A =
      (⋂ i : Fin m,
        {B : Matrix (Fin m) (Fin n) ℝ | 0 < Real.sign (A i (rowDomIdx A i)) * B i (rowDomIdx A i)} ∩
        ⋂ (j : Fin n) (_ : j ≠ rowDomIdx A i),
          {B : Matrix (Fin m) (Fin n) ℝ | |B i j| < |B i (rowDomIdx A i)|}) ∩
      (⋂ j : Fin n,
        {B : Matrix (Fin m) (Fin n) ℝ |
          0 < Real.sign (A (colDomIdx A j) j) * B (colDomIdx A j) j} ∩
        ⋂ (i : Fin m) (_ : i ≠ colDomIdx A j),
          {B : Matrix (Fin m) (Fin n) ℝ | |B i j| < |B (colDomIdx A j) j|}) := by
    ext B; simp [domRegion_def]
  rw [heq]
  have hcont : ∀ i j, Continuous (fun B : Matrix (Fin m) (Fin n) ℝ ↦ B i j) := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun i ↦ IsOpen.inter
      (isOpen_lt continuous_const (continuous_const.mul (hcont i (rowDomIdx A i))))
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_abs.comp (hcont i j))
          (continuous_abs.comp (hcont i (rowDomIdx A i)))))
    (isOpen_iInter_of_finite fun j ↦ IsOpen.inter
      (isOpen_lt continuous_const (continuous_const.mul (hcont (colDomIdx A j) j)))
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_abs.comp (hcont i j))
          (continuous_abs.comp (hcont (colDomIdx A j) j))))

private lemma convex_dom_pos {a b s xs ys : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < s * xs) (hy : 0 < s * ys) : 0 < s * (a * xs + b * ys) := by
  have hring : s * (a * xs + b * ys) = a * (s * xs) + b * (s * ys) := by ring
  rw [hring]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

private lemma convex_dom_lt {a b s xs ys xj yj : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < s * xs) (hy : 0 < s * ys) (hs : s = -1 ∨ s = 1)
    (hlt₁ : |xj| < |xs|) (hlt₂ : |yj| < |ys|) :
    |a * xj + b * yj| < |a * xs + b * ys| := by
  have hcomb := convex_dom_pos ha hb hab hx hy
  have habs : |a * xs + b * ys| = a * |xs| + b * |ys| := by
    rcases hs with rfl | rfl
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
  have hstrict : a * |xj| + b * |yj| < a * |xs| + b * |ys| := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; linarith
      · nlinarith
  calc |a * xj + b * yj|
      ≤ |a * xj| + |b * yj| := abs_add_le _ _
    _ = a * |xj| + b * |yj| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * |xs| + b * |ys| := hstrict
    _ = |a * xs + b * ys| := habs.symm

/-- Every `domRegion A` is convex in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem convex_domRegion [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (domRegion A) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab
  rw [mem_domRegion_iff]
  have hij : ∀ i j, (a • B₁ + b • B₂) i j = a * B₁ i j + b * B₂ i j :=
    fun i j ↦ by simp [smul_eq_mul]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨hpos₁, hlt₁⟩ := hB₁.1 i
    obtain ⟨hpos₂, hlt₂⟩ := hB₂.1 i
    have hs := Real.sign_apply_eq_of_ne_zero (A i (rowDomIdx A i)) fun h0 ↦ by
      rw [h0, Real.sign_zero, zero_mul] at hpos₁; exact lt_irrefl 0 hpos₁
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hij i (rowDomIdx A i)]; exact convex_dom_pos ha hb hab hpos₁ hpos₂
    · rw [hij i j, hij i (rowDomIdx A i)]
      exact convex_dom_lt ha hb hab hpos₁ hpos₂ hs (hlt₁ j hj) (hlt₂ j hj)
  · obtain ⟨hpos₁, hlt₁⟩ := hB₁.2 j
    obtain ⟨hpos₂, hlt₂⟩ := hB₂.2 j
    have hs := Real.sign_apply_eq_of_ne_zero (A (colDomIdx A j) j) fun h0 ↦ by
      rw [h0, Real.sign_zero, zero_mul] at hpos₁; exact lt_irrefl 0 hpos₁
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hij (colDomIdx A j) j]; exact convex_dom_pos ha hb hab hpos₁ hpos₂
    · rw [hij i j, hij (colDomIdx A j) j]
      exact convex_dom_lt ha hb hab hpos₁ hpos₂ hs (hlt₁ i hi) (hlt₂ i hi)

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, a matrix `B` belongs to `domRegion A` iff
`B ∈ PC_{m,n}` and `SameDomPattern A B`. -/
theorem mem_domRegion_iff_sameDomPattern [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (B : Matrix (Fin m) (Fin n) ℝ) :
    B ∈ domRegion A ↔ PreservesChebyshev B ∧ SameDomPattern A B := by
  constructor
  · intro hB_dom
    have hB : PreservesChebyshev B :=
      mem_preservesChebyshevSet_iff.mp (domRegion_subset_preservesChebyshevSet hm hn A hB_dom)
    refine ⟨hB, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hr : rowDomIdx A i = rowDomIdx B i := by
        rw [rowDomIdx_def (A := B)]
        exact ((hB.row_isAlternanceFree hn i).abs_eq_norm_iff (rowDomIdx A i)).mp
          (isAlternanceFree_of_strict (rowDomIdx A i) (hB_dom.1 i).2).2
      refine ⟨hr, ?_⟩
      rw [← hr]
      have hpos := (hB_dom.1 i).1
      rcases lt_or_gt_of_ne (abs_pos.mp (abs_rowDomIdx_pos hn hA i)) with hlt | hgt
      · rw [Real.sign_of_neg hlt] at hpos ⊢; exact (Real.sign_of_neg (by linarith)).symm
      · rw [Real.sign_of_pos hgt] at hpos ⊢; exact (Real.sign_of_pos (by linarith)).symm
    · have hc : colDomIdx A j = colDomIdx B j := by
        rw [colDomIdx_def (A := B)]
        exact ((hB.col_isAlternanceFree hm j).abs_eq_norm_iff (colDomIdx A j)).mp
          (isAlternanceFree_of_strict (colDomIdx A j) (hB_dom.2 j).2).2
      refine ⟨hc, ?_⟩
      rw [← hc]
      have hpos := (hB_dom.2 j).1
      rcases lt_or_gt_of_ne (abs_pos.mp (abs_colDomIdx_pos hm hA j)) with hlt | hgt
      · rw [Real.sign_of_neg hlt] at hpos ⊢; exact (Real.sign_of_neg (by linarith)).symm
      · rw [Real.sign_of_pos hgt] at hpos ⊢; exact (Real.sign_of_pos (by linarith)).symm
  · rintro ⟨hB, hr, hc⟩
    have hBB := mem_domRegion_self hm hn hB
    exact ⟨fun i ↦ by rw [(hr i).2, (hr i).1]; exact hBB.1 i,
      fun j ↦ by rw [(hc j).2, (hc j).1]; exact hBB.2 j⟩

/-- For `1 < m`, `1 < n`, and `A ∈ PC_{m,n}`, the connected component of `A` inside
`preservesChebyshevSet m n` equals `domRegion A`. -/
theorem connectedComponentIn_preservesChebyshevSet_eq_domRegion [NeZero m] [NeZero n]
    (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    connectedComponentIn (preservesChebyshevSet m n) A = domRegion A := by
  apply Set.Subset.antisymm
  · let U := domRegion A
    let V := ⋃ X ∈ preservesChebyshevSet m n \ U, domRegion X
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro Y hYU hYV
      obtain ⟨X, ⟨hX_pc, hX_notU⟩, hYX⟩ := Set.mem_iUnion₂.mp hYV
      have hX' : PreservesChebyshev X := mem_preservesChebyshevSet_iff.mp hX_pc
      exact hX_notU ((mem_domRegion_iff_sameDomPattern hm hn hA X).mpr
        ⟨hX', ((mem_domRegion_iff_sameDomPattern hm hn hA Y).mp hYU).2.trans
          ((mem_domRegion_iff_sameDomPattern hm hn hX' Y).mp hYX).2.symm⟩)
    have hcover : connectedComponentIn (preservesChebyshevSet m n) A ⊆ U ∪ V := fun X hX ↦ by
      have hX_pc : X ∈ preservesChebyshevSet m n := connectedComponentIn_subset _ _ hX
      by_cases hXU : X ∈ U
      · exact Or.inl hXU
      · exact Or.inr (Set.mem_iUnion₂.mpr
          ⟨X, ⟨hX_pc, hXU⟩, mem_domRegion_self hm hn (mem_preservesChebyshevSet_iff.mp hX_pc)⟩)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_domRegion A) (isOpen_biUnion fun X _ ↦ isOpen_domRegion X) hdisj hcover
      ⟨A, mem_connectedComponentIn (mem_preservesChebyshevSet_iff.mpr hA),
        mem_domRegion_self hm hn hA⟩
  · exact (convex_domRegion A).isPreconnected.subset_connectedComponentIn
      (mem_domRegion_self hm hn hA) (domRegion_subset_preservesChebyshevSet hm hn A)

/-- For `1 < m`, `1 < n`, and `A ∈ preservesChebyshevSet m n`, the connected component of `A` in
`preservesChebyshevSet m n` is convex. -/
theorem convex_connectedComponentIn_preservesChebyshevSet (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n) :
    Convex ℝ (connectedComponentIn (preservesChebyshevSet m n) A) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [connectedComponentIn_preservesChebyshevSet_eq_domRegion hm hn
    (mem_preservesChebyshevSet_iff.mp hA)]
  exact convex_domRegion A

/-- Two matrices `A, B ∈ preservesChebyshevSet m n` belong to the same connected component of
`preservesChebyshevSet m n` iff `SameDomPattern A B` holds. -/
theorem connectedComponent_preservesChebyshevSet_iff [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ∈ preservesChebyshevSet m n) (hB : B ∈ preservesChebyshevSet m n) :
    connectedComponentIn (preservesChebyshevSet m n) A =
        connectedComponentIn (preservesChebyshevSet m n) B ↔
      SameDomPattern A B := by
  have hA' : PreservesChebyshev A := mem_preservesChebyshevSet_iff.mp hA
  have hB' : PreservesChebyshev B := mem_preservesChebyshevSet_iff.mp hB
  constructor
  · intro hcomp
    have hB_mem : B ∈ domRegion A := by
      rw [← connectedComponentIn_preservesChebyshevSet_eq_domRegion hm hn hA', hcomp]
      exact mem_connectedComponentIn hB
    exact ((mem_domRegion_iff_sameDomPattern hm hn hA' B).mp hB_mem).2
  · intro hpat
    have hB_mem : B ∈ connectedComponentIn (preservesChebyshevSet m n) A := by
      rw [connectedComponentIn_preservesChebyshevSet_eq_domRegion hm hn hA']
      exact (mem_domRegion_iff_sameDomPattern hm hn hA' B).mpr ⟨hB', hpat⟩
    exact connectedComponentIn_eq hB_mem

/-- On any matrix pair in `PC_{m,n}` satisfying `SameDomPattern A B`, the sign transition digraphs
`signTransitionDigraph A` and `signTransitionDigraph B` coincide. -/
theorem signTransitionDigraph_eq_of_sameDomPattern [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A B : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (hB : PreservesChebyshev B)
    (hpat : SameDomPattern A B) :
    signTransitionDigraph A = signTransitionDigraph B := by
  have heqV : signMapV A = signMapV B := by
    ext t j
    rw [signMapV_apply hm hn hA t j, signMapV_apply hm hn hB t j]
    obtain ⟨hr, hc⟩ := hpat
    have hcj := (hc j).1
    have hri : rowDomIdx A (colDomIdx A j) = rowDomIdx B (colDomIdx B j) :=
      hcj ▸ (hr (colDomIdx A j)).1
    have hrs : Real.sign (A (colDomIdx A j) (rowDomIdx A (colDomIdx A j))) =
        Real.sign (B (colDomIdx B j) (rowDomIdx B (colDomIdx B j))) := by
      rw [← hcj]; exact (hr (colDomIdx A j)).2
    rw [(hc j).2, hrs, hri]
  ext t₁ t₂
  simp only [signTransitionDigraph_adj, heqV]

/-- If `A` and `B` belong to the same connected component of `preservesChebyshevSet m n`, their
sign transition digraphs `signTransitionDigraph A` and `signTransitionDigraph B` coincide. -/
theorem signTransitionDigraph_eq_of_connectedComponentIn_eq (hm : 1 < m) (hn : 1 < n)
    {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ∈ preservesChebyshevSet m n) (hB : B ∈ preservesChebyshevSet m n)
    (hcomp : connectedComponentIn (preservesChebyshevSet m n) A =
      connectedComponentIn (preservesChebyshevSet m n) B) :
    signTransitionDigraph A = signTransitionDigraph B := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  exact signTransitionDigraph_eq_of_sameDomPattern hm hn
    (mem_preservesChebyshevSet_iff.mp hA) (mem_preservesChebyshevSet_iff.mp hB)
    ((connectedComponent_preservesChebyshevSet_iff hm hn hA hB).mp hcomp)

private lemma isAlternanceFree_of_smul {k : ℕ} {c : ℝ} (hc : c ≠ 0) {w : Fin k → ℝ}
    (hw : IsAlternanceFree (c • w)) : IsAlternanceFree w := by
  obtain ⟨i₀, hnorm, huniq⟩ := (isAlternanceFree_def _).mp hw
  have hnorm_w : |w i₀| = ‖w‖ := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs] at hnorm
    exact mul_left_cancel₀ (abs_ne_zero.mpr hc) hnorm
  refine (isAlternanceFree_def w).mpr ⟨i₀, hnorm_w, fun i hi ↦ huniq i ?_⟩
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, hi, norm_smul, Real.norm_eq_abs]

private lemma sign_sq_and_abs {x : ℝ} (hx : x ≠ 0) :
    Real.sign x * Real.sign x = 1 ∧ |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num

private lemma abs_unit_mul_entry {s₁ s₂ s₃ a b : ℝ} (h₁ : |s₁| = 1) (h₂ : |s₂| = 1)
    (h₃ : |s₃| = 1) : |s₁ * a * (s₂ * s₃ * b)| = |a| * |b| := by
  calc |s₁ * a * (s₂ * s₃ * b)|
      = |s₁| * |a| * (|s₂| * |s₃| * |b|) := by rw [abs_mul, abs_mul, abs_mul, abs_mul]
    _ = 1 * |a| * (1 * 1 * |b|) := by rw [h₁, h₂, h₃]
    _ = |a| * |b| := by ring

/-- For `1 < m`, `1 < n`, and `A ∈ preservesChebyshevSet m n`, the connected component of `A` in
`preservesChebyshevSet m n` contains a rank-1 matrix iff all rows of `A` share the same dominant
column index and all columns of `A` share the same dominant row index. -/
theorem exists_rank_one_mem_connectedComponentIn_iff [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n) :
    (∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) ↔
      (∀ i₁ i₂ : Fin m, rowDomIdx A i₁ = rowDomIdx A i₂) ∧
      (∀ j₁ j₂ : Fin n, colDomIdx A j₁ = colDomIdx A j₂) := by
  have hA' : PreservesChebyshev A := mem_preservesChebyshevSet_iff.mp hA
  rw [connectedComponentIn_preservesChebyshevSet_eq_domRegion hm hn hA']
  constructor
  · rintro ⟨R, hR, hrank⟩
    obtain ⟨hR_pc, hsame⟩ := (mem_domRegion_iff_sameDomPattern hm hn hA' R).mp hR
    have hR_ne0 : R ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hrank; omega
    obtain ⟨u, v, huv⟩ :
        ∃ (u : Fin m → ℝ) (v : Fin n → ℝ), R = Matrix.of (fun i j ↦ u i * v j) := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_eq_one_iff'] at hrank
      obtain ⟨⟨c, _⟩, _, hc_span⟩ := hrank
      refine ⟨c, fun j ↦ Classical.choose (hc_span ⟨R.col j, Submodule.subset_span ⟨j, rfl⟩⟩), ?_⟩
      ext i j
      have hspec := Classical.choose_spec (hc_span ⟨R.col j, Submodule.subset_span ⟨j, rfl⟩⟩)
      simpa [Matrix.col_apply, mul_comm] using
        (congrArg (fun x : Submodule.span ℝ (Set.range R.col) ↦ x.1 i) hspec).symm
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hR_ne0 (by ext i j; rw [huv]; simp [h0 j])
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, u i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hR_ne0 (by ext i j; rw [huv]; simp [h0 i])
    have hu_af : IsAlternanceFree u := isAlternanceFree_of_smul hj₀ (by
      have hcol := hR_pc.col_isAlternanceFree hm j₀
      rwa [show Rᵀ j₀ = v j₀ • u by ext i; rw [transpose_apply, huv]; simp [mul_comm]] at hcol)
    have hv_af : IsAlternanceFree v := isAlternanceFree_of_smul hi₀ (by
      have hrow := hR_pc.row_isAlternanceFree hn i₀
      rwa [show R i₀ = u i₀ • v by ext j; rw [huv]; simp] at hrow)
    have hrow_R : ∀ i : Fin m, rowDomIdx R i = maxAbsIdx v := fun i ↦ by
      rw [rowDomIdx_def]
      refine (((hR_pc.row_isAlternanceFree hn i).abs_eq_norm_iff (maxAbsIdx v)).mp ?_).symm
      rw [show R i = u i • v by ext j; rw [huv]; simp, Pi.smul_apply, smul_eq_mul, abs_mul,
        hv_af.abs_maxAbsIdx_eq_norm, norm_smul, Real.norm_eq_abs]
    have hcol_R : ∀ j : Fin n, colDomIdx R j = maxAbsIdx u := fun j ↦ by
      rw [colDomIdx_def]
      refine (((hR_pc.col_isAlternanceFree hm j).abs_eq_norm_iff (maxAbsIdx u)).mp ?_).symm
      rw [show Rᵀ j = v j • u by ext i; rw [transpose_apply, huv]; simp [mul_comm],
        Pi.smul_apply, smul_eq_mul, abs_mul, hu_af.abs_maxAbsIdx_eq_norm, norm_smul,
        Real.norm_eq_abs]
    exact ⟨fun i₁ i₂ ↦ by rw [(hsame.1 i₁).1, (hsame.1 i₂).1, hrow_R i₁, hrow_R i₂],
      fun j₁ j₂ ↦ by rw [(hsame.2 j₁).1, (hsame.2 j₂).1, hcol_R j₁, hcol_R j₂]⟩
  · rintro ⟨hrow_const, hcol_const⟩
    let j_star : Fin n := rowDomIdx A ⟨0, by omega⟩
    let i_star : Fin m := colDomIdx A ⟨0, by omega⟩
    have hj_eq : ∀ i : Fin m, rowDomIdx A i = j_star := fun i ↦ hrow_const i ⟨0, by omega⟩
    have hi_eq : ∀ j : Fin n, colDomIdx A j = i_star := fun j ↦ hcol_const j ⟨0, by omega⟩
    let sr : Fin m → ℝ := fun i ↦ Real.sign (A i j_star)
    let sc : Fin n → ℝ := fun j ↦ Real.sign (A i_star j)
    let s_star : ℝ := Real.sign (A i_star j_star)
    have hsr : ∀ i : Fin m, sr i * sr i = 1 ∧ |sr i| = 1 := fun i ↦
      sign_sq_and_abs (hj_eq i ▸ abs_pos.mp (abs_rowDomIdx_pos hn hA' i))
    have hsc : ∀ j : Fin n, sc j * sc j = 1 ∧ |sc j| = 1 := fun j ↦
      sign_sq_and_abs (hi_eq j ▸ abs_pos.mp (abs_colDomIdx_pos hm hA' j))
    let u : Fin m → ℝ := fun i ↦ sr i * (if i = i_star then 2 else 1)
    let v : Fin n → ℝ := fun j ↦ s_star * sc j * (if j = j_star then 2 else 1)
    let R : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j ↦ u i * v j)
    have hR_mem : R ∈ domRegion A := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hj_eq i]
        refine ⟨?_, fun j hj ↦ ?_⟩
        · change 0 < sr i * (u i * v j_star)
          dsimp only [u, v]; simp only [↓reduceIte]
          have hpos_if : 0 < (if i = i_star then (2 : ℝ) else 1) := by split_ifs <;> norm_num
          have hring : sr i * (sr i * (if i = i_star then (2 : ℝ) else 1) *
              (s_star * sc j_star * 2)) =
              (sr i * sr i) * (sr i_star * sr i_star) *
                ((if i = i_star then (2 : ℝ) else 1) * 2) := by dsimp only [s_star, sr, sc]; ring
          rw [hring, (hsr i).1, (hsr i_star).1]; linarith
        · dsimp only [R, of_apply, u, v]
          rw [abs_unit_mul_entry (hsr i).2 (hsr i_star).2 (hsc j).2,
            abs_unit_mul_entry (hsr i).2 (hsr i_star).2 (hsc j_star).2]
          exact mul_lt_mul_of_pos_left (by simp [hj]) (by split_ifs <;> norm_num)
      · rw [hi_eq j]
        refine ⟨?_, fun i hi ↦ ?_⟩
        · change 0 < sc j * (u i_star * v j)
          dsimp only [u, v]; simp only [↓reduceIte]
          have hpos_if : 0 < (if j = j_star then (2 : ℝ) else 1) := by split_ifs <;> norm_num
          have hring : sc j * ((sr i_star * 2) *
              (s_star * sc j * (if j = j_star then (2 : ℝ) else 1))) =
              (sr i_star * sr i_star) * (sc j * sc j) *
                (2 * (if j = j_star then (2 : ℝ) else 1)) := by dsimp only [s_star, sr]; ring
          rw [hring, (hsr i_star).1, (hsc j).1]; linarith
        · dsimp only [R, of_apply, u, v]
          rw [abs_unit_mul_entry (hsr i).2 (hsr i_star).2 (hsc j).2,
            abs_unit_mul_entry (hsr i_star).2 (hsr i_star).2 (hsc j).2]
          exact mul_lt_mul_of_pos_right (by simp [hi]) (by split_ifs <;> norm_num)
    have hR_rank : R.rank = 1 := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_eq_one_iff']
      have hu_ne0 : u ≠ 0 := fun h0 ↦ by
        have h := congrFun h0 i_star; have hsq := (hsr i_star).1
        dsimp only [u] at h; simp only [↓reduceIte, Pi.zero_apply] at h; nlinarith
      have hv_star_ne : v j_star ≠ 0 := fun h0 ↦ by
        have hsq := (hsr i_star).1
        dsimp only [v, s_star, sr, sc] at h0 hsq; simp only [↓reduceIte] at h0; nlinarith
      have hu_mem : u ∈ Submodule.span ℝ (Set.range R.col) := by
        have hcol_eq : (v j_star)⁻¹ • R.col j_star = u := by
          ext i
          rw [Pi.smul_apply, col_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hv_star_ne]
          dsimp only [R, of_apply]; ring
        exact hcol_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j_star, rfl⟩)
      refine ⟨⟨u, hu_mem⟩, Subtype.coe_ne_coe.mp hu_ne0, fun ⟨w, hw⟩ ↦ ?_⟩
      have hspan_le : Submodule.span ℝ (Set.range R.col) ≤ Submodule.span ℝ {u} := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨v j, by ext i; simp [R, mul_comm]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_le hw)
      exact ⟨c, Subtype.ext hc⟩
    exact ⟨R, hR_mem, hR_rank⟩

private lemma rowDomIdx_colDomIdx_eq_of_exists_rank_one [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) :
    (∀ i : Fin m, rowDomIdx A i = rowDomIdx A ⟨0, by omega⟩) ∧
    (∀ j : Fin n, rowDomIdx A (colDomIdx A j) = rowDomIdx A ⟨0, by omega⟩) := by
  obtain ⟨hrow, _⟩ := (exists_rank_one_mem_connectedComponentIn_iff hm hn hA).mp hrank
  exact ⟨fun i ↦ hrow i ⟨0, by omega⟩, fun j ↦ hrow (colDomIdx A j) ⟨0, by omega⟩⟩

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
`loopCols A` has cardinality `1`. -/
theorem card_loopCols_eq_one_of_exists_rank_one [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) :
    (loopCols A).card = 1 := by
  obtain ⟨_, hconst⟩ := rowDomIdx_colDomIdx_eq_of_exists_rank_one hm hn hA hrank
  have hset : loopCols A = {rowDomIdx A ⟨0, by omega⟩} := by
    ext j
    rw [mem_loopCols_iff, isLoopVertex_signDepDigraph_iff, hconst j, Finset.mem_singleton, eq_comm]
  rw [hset, Finset.card_singleton]

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
`signTransitionDigraph A` has exactly `2` weakly connected components. -/
theorem card_connectedComponents_eq_two_of_exists_rank_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) :
    Fintype.card (signTransitionDigraph A).toSimpleGraphInclusive.ConnectedComponent = 2 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [card_connectedComponents_signTransitionDigraph hm hn (mem_preservesChebyshevSet_iff.mp hA),
    card_loopCols_eq_one_of_exists_rank_one hm hn hA hrank, pow_one]

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
`signTransitionDigraph A` has exactly `2` loop vertices. -/
theorem natCard_isLoopVertex_eq_two_of_exists_rank_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) :
    Nat.card {t : SignVec n // IsLoopVertex (signTransitionDigraph A) t} = 2 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [natCard_isLoopVertex_signTransitionDigraph hm hn (mem_preservesChebyshevSet_iff.mp hA),
    card_loopCols_eq_one_of_exists_rank_one hm hn hA hrank, pow_one]

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
`signDepDigraph A` has depth `2`. -/
theorem depth_signDepDigraph_eq_two_of_exists_rank_one [NeZero m] [NeZero n] (hm : 1 < m)
    (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) :
    depth (signDepDigraph A) = 2 := by
  obtain ⟨_, hconst⟩ := rowDomIdx_colDomIdx_eq_of_exists_rank_one hm hn hA hrank
  let j_star : Fin n := rowDomIdx A ⟨0, by omega⟩
  apply le_antisymm
  · obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth (signDepDigraph A)
    by_contra hgt; push Not at hgt
    have h01 := (signDepDigraph_adj A _ _).mp (List.isChain_iff_getElem.mp hch 0 (by omega))
    have h12 := (signDepDigraph_adj A _ _).mp (List.isChain_iff_getElem.mp hch 1 (by omega))
    rw [hconst] at h01 h12
    have hinj := (hnd.getElem_inj_iff).mp (h01.trans h12.symm)
    omega
  · let j₁ : Fin n := if j_star = ⟨0, by omega⟩ then ⟨1, hn⟩ else ⟨0, by omega⟩
    have hj_ne : j_star ≠ j₁ := by
      dsimp only [j₁]; split_ifs with h <;> [exact h ▸ Fin.ne_of_val_ne (by norm_num); exact h]
    let l : List (Fin n) := [j_star, j₁]
    have hnd : l.Nodup := by simp [l, hj_ne]
    have hch : l.IsChain (signDepDigraph A).Adj :=
      List.isChain_cons_cons.mpr
        ⟨(signDepDigraph_adj A j_star j₁).mpr (hconst j₁).symm, List.isChain_singleton j₁⟩
    simpa [l] using Digraph.length_le_depth_of_nodup_isChain hnd hch

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
`signTransitionDigraph A` has depth `2`. -/
theorem depth_signTransitionDigraph_eq_two_of_exists_rank_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1) :
    depth (signTransitionDigraph A) = 2 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [depth_signTransitionDigraph_eq_depth_signDepDigraph hm hn
    (mem_preservesChebyshevSet_iff.mp hA)]
  exact depth_signDepDigraph_eq_two_of_exists_rank_one hm hn hA hrank

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
the signs of `altMinV A v₀ k` stabilize after one iteration (`chebyshevSign (altMinV A v₀ k) =
chebyshevSign (altMinV A v₀ 1)` for all `1 ≤ k`). -/
theorem chebyshevSign_altMinV_eq_of_exists_rank_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1)
    {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevSign (altMinV A v₀ k) = chebyshevSign (altMinV A v₀ 1) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hA' : PreservesChebyshev A := mem_preservesChebyshevSet_iff.mp hA
  have hdepth := depth_signDepDigraph_eq_two_of_exists_rank_one hm hn hA hrank
  have h1 := toSignVec_altMinV_eq_stabilizedSign hm hn hA' hv₀ (k := k) (by omega)
  have h2 := toSignVec_altMinV_eq_stabilizedSign hm hn hA' hv₀ (k := 1) (by omega)
  rw [← (hA'.isChebyshevVec_altMinV hv₀ k).coe_toSignVec,
    ← (hA'.isChebyshevVec_altMinV hv₀ 1).coe_toSignVec]
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
the signs of `altMinU A v₀ k` stabilize from the first iteration onward
(`chebyshevSign (altMinU A v₀ k) = chebyshevSign (altMinU A v₀ 1)` for all `1 ≤ k`). -/
theorem chebyshevSign_altMinU_eq_of_exists_rank_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1)
    {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevSign (altMinU A v₀ k) = chebyshevSign (altMinU A v₀ 1) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hA' : PreservesChebyshev A := mem_preservesChebyshevSet_iff.mp hA
  obtain ⟨hrow, hconst⟩ := rowDomIdx_colDomIdx_eq_of_exists_rank_one hm hn hA hrank
  let j_star : Fin n := rowDomIdx A ⟨0, by omega⟩
  have hj_loop : IsLoopVertex (signDepDigraph A) j_star :=
    (isLoopVertex_signDepDigraph_iff A j_star).mpr (hconst j_star)
  ext i
  rw [show k = (k - 1) + 1 by omega, chebyshevSign_apply, chebyshevSign_apply,
    sign_altMinU_succ_eq hn hA' hv₀ (k - 1) i, sign_altMinU_succ_eq hn hA' hv₀ 0 i,
    hrow i, sign_altMinV_eq_of_isLoopVertex_signDepDigraph hm hn hA' hv₀ hj_loop (k - 1) 0]

/-- When the connected component of `A ∈ preservesChebyshevSet m n` contains a rank-1 matrix,
`chebyshevSign (altMinU A v₀ (k + 1)) = chebyshevSign (altMinU A v₀ 2)` for every `1 ≤ k`. -/
theorem chebyshevSign_altMinU_succ_eq_of_exists_rank_one (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ preservesChebyshevSet m n)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1)
    {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevSign (altMinU A v₀ (k + 1)) = chebyshevSign (altMinU A v₀ 2) :=
  (chebyshevSign_altMinU_eq_of_exists_rank_one hm hn hA hrank hv₀ (by omega)).trans
    (chebyshevSign_altMinU_eq_of_exists_rank_one hm hn hA hrank hv₀ (by omega)).symm

end PreservesChebyshevComponents

/-! ### Part 3: Canonical $3 \times 3$ nonsingular benchmarks -/

section Benchmarks

/-- Concrete nonsingular $3 \times 3$ matrix with unique loop column `0` (`loopCols = {0}`), chain
`0 → 1 → 2` in `signDepDigraph`, and depth `3` (`3 > 2`). -/
def signBenchmarkMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 10 | 0, 1 => 8 | 0, 2 => 1
    | 1, 0 => 1  | 1, 1 => 7 | 1, 2 => 5
    | 2, 0 => 1  | 2, 1 => 1 | 2, 2 => 4

/-- Concrete nonsingular $3 \times 3$ matrix with two loop columns `{0, 1}` (`4` components in
$G_A$) and a chain `0 → 2` of length `2`. -/
def fourCompBenchmarkMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 10 | 0, 1 => 1 | 0, 2 => 3
    | 1, 0 => 1  | 1, 1 => 9 | 1, 2 => 1
    | 2, 0 => 2  | 2, 1 => 1 | 2, 2 => 1

private lemma rowDomIdx_eq_of_strict {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : PreservesChebyshev A)
    (i j₀ : Fin 3) (h : ∀ j : Fin 3, j ≠ j₀ → |A i j| < |A i j₀|) :
    rowDomIdx A i = j₀ := by
  rw [rowDomIdx_def]
  exact (((hA.row_isAlternanceFree (by decide) i).abs_eq_norm_iff j₀).mp
    (isAlternanceFree_of_strict j₀ h).2).symm

private lemma colDomIdx_eq_of_strict {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : PreservesChebyshev A)
    (j i₀ : Fin 3) (h : ∀ i : Fin 3, i ≠ i₀ → |A i j| < |A i₀ j|) :
    colDomIdx A j = i₀ := by
  rw [colDomIdx_def]
  exact (((hA.col_isAlternanceFree (by decide) j).abs_eq_norm_iff i₀).mp
    (isAlternanceFree_of_strict (v := Aᵀ j) i₀ h).2).symm

private lemma isAlternanceFree_strict {v : Fin 3 → ℝ} (i₀ : Fin 3)
    (h : ∀ j : Fin 3, j ≠ i₀ → |v j| < |v i₀|) : IsAlternanceFree v :=
  (isAlternanceFree_of_strict i₀ h).1

/-- `signBenchmarkMatrix3` belongs to $\mathrm{PC}_{3,3}$. -/
theorem signBenchmarkMatrix3_preservesChebyshev : PreservesChebyshev signBenchmarkMatrix3 := by
  rw [preservesChebyshev_iff_row_col_isAlternanceFree (by decide) (by decide)]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;>
      [apply isAlternanceFree_strict 0;
       apply isAlternanceFree_strict 1;
       apply isAlternanceFree_strict 2] <;>
      intro j hj <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [signBenchmarkMatrix3]
  · fin_cases j <;>
      [apply isAlternanceFree_strict 0;
       apply isAlternanceFree_strict 0;
       apply isAlternanceFree_strict 1] <;>
      intro i hi <;> fin_cases i <;> first | exact absurd rfl hi | norm_num [signBenchmarkMatrix3]

/-- The determinant of `signBenchmarkMatrix3` equals `232`. -/
theorem signBenchmarkMatrix3_det : signBenchmarkMatrix3.det = 232 := by
  rw [Matrix.det_fin_three]; simp [signBenchmarkMatrix3]; norm_num

/-- `signBenchmarkMatrix3` is nonsingular (`det ≠ 0`). -/
theorem signBenchmarkMatrix3_det_ne_zero : signBenchmarkMatrix3.det ≠ 0 := by
  rw [signBenchmarkMatrix3_det]; norm_num

/-- In `signBenchmarkMatrix3`, `signDepDigraph` has chain `0 → 1 → 2` and depth `3`. -/
theorem signBenchmarkMatrix3_depth_eq_three :
    depth (signDepDigraph signBenchmarkMatrix3) = 3 := by
  have hPC := signBenchmarkMatrix3_preservesChebyshev
  have hrow0 := rowDomIdx_eq_of_strict hPC 0 0 fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [signBenchmarkMatrix3]
  have hrow1 := rowDomIdx_eq_of_strict hPC 1 1 fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [signBenchmarkMatrix3]
  have hcol1 := colDomIdx_eq_of_strict hPC 1 0 fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | norm_num [signBenchmarkMatrix3]
  have hcol2 := colDomIdx_eq_of_strict hPC 2 1 fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | norm_num [signBenchmarkMatrix3]
  apply le_antisymm (by simpa using depth_le_card (signDepDigraph signBenchmarkMatrix3))
  let l : List (Fin 3) := [0, 1, 2]
  have hnd : l.Nodup := by decide
  have hch : l.IsChain (signDepDigraph signBenchmarkMatrix3).Adj := by
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨by rw [signDepDigraph_adj, hcol1, hrow0],
      by rw [signDepDigraph_adj, hcol2, hrow1], List.isChain_singleton _⟩
  simpa [l] using Digraph.length_le_depth_of_nodup_isChain hnd hch

/-- `fourCompBenchmarkMatrix3` belongs to $\mathrm{PC}_{3,3}$. -/
theorem fourCompBenchmarkMatrix3_preservesChebyshev :
    PreservesChebyshev fourCompBenchmarkMatrix3 := by
  rw [preservesChebyshev_iff_row_col_isAlternanceFree (by decide) (by decide)]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;>
      [apply isAlternanceFree_strict 0;
       apply isAlternanceFree_strict 1;
       apply isAlternanceFree_strict 0] <;>
      intro j hj <;> fin_cases j <;>
      first | exact absurd rfl hj | norm_num [fourCompBenchmarkMatrix3]
  · fin_cases j <;>
      [apply isAlternanceFree_strict 0;
       apply isAlternanceFree_strict 1;
       apply isAlternanceFree_strict 0] <;>
      intro i hi <;> fin_cases i <;>
      first | exact absurd rfl hi | norm_num [fourCompBenchmarkMatrix3]

/-- The determinant of `fourCompBenchmarkMatrix3` equals `30`. -/
theorem fourCompBenchmarkMatrix3_det : fourCompBenchmarkMatrix3.det = 30 := by
  rw [Matrix.det_fin_three]; simp [fourCompBenchmarkMatrix3]; norm_num

/-- `fourCompBenchmarkMatrix3` is nonsingular (`det ≠ 0`). -/
theorem fourCompBenchmarkMatrix3_det_ne_zero : fourCompBenchmarkMatrix3.det ≠ 0 := by
  rw [fourCompBenchmarkMatrix3_det]; norm_num

/-- `fourCompBenchmarkMatrix3` has `loopCols = {0, 1}` and therefore `4` connected components
in `signTransitionDigraph`. -/
theorem fourCompBenchmarkMatrix3_card_components :
    Fintype.card
      (signTransitionDigraph fourCompBenchmarkMatrix3).toSimpleGraphInclusive.ConnectedComponent =
      4 := by
  have hPC := fourCompBenchmarkMatrix3_preservesChebyshev
  have hrow0 := rowDomIdx_eq_of_strict hPC 0 0 fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [fourCompBenchmarkMatrix3]
  have hrow1 := rowDomIdx_eq_of_strict hPC 1 1 fun j hj ↦ by
    fin_cases j <;> first | exact absurd rfl hj | norm_num [fourCompBenchmarkMatrix3]
  have hcol0 := colDomIdx_eq_of_strict hPC 0 0 fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | norm_num [fourCompBenchmarkMatrix3]
  have hcol1 := colDomIdx_eq_of_strict hPC 1 1 fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | norm_num [fourCompBenchmarkMatrix3]
  have hcol2 := colDomIdx_eq_of_strict hPC 2 0 fun i hi ↦ by
    fin_cases i <;> first | exact absurd rfl hi | norm_num [fourCompBenchmarkMatrix3]
  have hloopCols : loopCols fourCompBenchmarkMatrix3 = {0, 1} := by
    ext j
    rw [mem_loopCols_iff, isLoopVertex_signDepDigraph_iff]
    fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue]
    · exact iff_of_true (by change rowDomIdx _ (colDomIdx _ 0) = 0; rw [hcol0, hrow0])
        (Or.inl rfl)
    · exact iff_of_true (by change rowDomIdx _ (colDomIdx _ 1) = 1; rw [hcol1, hrow1])
        (Or.inr rfl)
    · change rowDomIdx _ (colDomIdx _ 2) = 2 ↔ _
      rw [hcol2, hrow0]; decide
  rw [card_connectedComponents_signTransitionDigraph (by decide) (by decide) hPC, hloopCols]
  decide

end Benchmarks

end Matrix
end Papers.arxiv_2212_01438
end
