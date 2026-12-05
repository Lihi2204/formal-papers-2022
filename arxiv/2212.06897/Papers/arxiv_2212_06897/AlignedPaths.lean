module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Kostochka, Ruth Luo, Grace
   McCourt, "On a property of $2$-connected graphs and Dirac's Theorem", arXiv:2212.06897 (v2),
   https://arxiv.org/abs/2212.06897. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06897.Defs
public import PaperLib.Combinatorics.SimpleGraph.TwoConnectedPaths

/-!
# Aligned Paths, Whitney's Theorem, and Cut-Vertex-Free Repairs

This module recalls the `2`-vertex-connected aligned-paths theorem, Whitney's characterization of
`2`-vertex-connected graphs, and both `2`-vertex-connected and component-sharp cut-vertex-free
forms of Dirac's aligned-paths lemma and prescribed-neighbor corollary into
`Papers.arxiv_2212_06897` under standard Lean axioms. It also establishes compiling disproofs of
the unguarded cut-vertex-free formulations on `K₂` and `K₂ ⊔ K₃` as well as an unconditional
non-vacuity witness on `K₄`.

## Main declarations and source correspondence

* `diracnote4.tex`, Theorem 1 (`\label{wh}`, lines 82–84):
  `Papers.arxiv_2212_06897.whitney_isVertexConnected_two_iff`.
* `diracnote4.tex`, Lemma 2 (`\label{dirl2}`, lines 94–97):
  `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_2connected`,
  `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex`.
* `diracnote4.tex`, Corollary 3 (`\label{dirl21}`, lines 101–105):
  `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_mem_2connected`,
  `Papers.arxiv_2212_06897.exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex`.
* `diracnote4.tex`, Lemma 5 (`\label{ndirl2}`, lines 116–123;
  aligned paths defined at line 90) and Section 2.1 (lines 188–206):
  `Papers.arxiv_2212_06897.exists_aligned_internallyDisjoint_paths`.
* Counterexamples and non-vacuity witness in `Papers.arxiv_2212_06897`:
  `exists_path_not_exists_two_paths_top_fin_two`,
  `exists_path_not_exists_two_paths_sum_fin_two_fin_three`,
  `nonvacuity_aligned_paths_and_whitney`.

## Formalization notes

In `diracnote4.tex` (`arXiv:2212.06897v2`), Lemma 2 (`\label{dirl2}`,
lines 94–97) and Corollary 3 (`\label{dirl21}`, lines 101–105) assume only `∀ v, ¬G.IsCutVertex v`,
`x ≠ y`, and an `x`–`y` path `W` (plus `z ∈ W.support` and `G.Adj x z` in Corollary 3). Both fail
when the connected component of `x` and `y` is `K₂`, as proved on `K₂`
(`exists_path_not_exists_two_paths_top_fin_two`) and on `K₂ ⊔ K₃`
(`exists_path_not_exists_two_paths_sum_fin_two_fin_three`, even with `3 ≤ ENat.card V`). Requiring
`∃ u, u ≠ x ∧ u ≠ y ∧ G.Reachable x u` (or `G.IsVertexConnected 2`) provides the sharp repair.
-/

public section

namespace Papers.arxiv_2212_06897

open SimpleGraph
open scoped List

/-! ### Whitney's characterization and aligned-paths existence theorems -/

/-- **Whitney's characterization of `2`-vertex-connected graphs.** A simple graph `G` on at least
three vertices is `2`-vertex-connected if and only if every pair of distinct vertices `u ≠ v` is
joined by two distinct internally disjoint paths. -/
theorem whitney_isVertexConnected_two_iff {V : Type*} {G : SimpleGraph V}
    (hcard : 3 ≤ ENat.card V) :
    G.IsVertexConnected 2 ↔ ∀ u v : V, u ≠ v →
      ∃ P₁ P₂ : G.Walk u v, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧ P₁.InternallyDisjoint P₂ :=
  SimpleGraph.whitney_isVertexConnected_two_iff hcard

/-- Given any path `P` from `x` to `y` in a `2`-vertex-connected simple graph `G` and any vertex
`z : V`, there exist an `x`–`z` path `P₁` and an `x`–`y` path `P₂` that are internally disjoint
and both aligned with `P`. -/
theorem exists_aligned_internallyDisjoint_paths {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {x y : V} {P : G.Walk x y} (hP : P.IsPath) (z : V) :
    ∃ (P₁ : G.Walk x z) (P₂ : G.Walk x y),
      P₁.IsPath ∧ P₂.IsPath ∧ AreInternallyDisjoint P₁ P₂ ∧
        IsAlignedWith P₁ P ∧ IsAlignedWith P₂ P :=
  hG.exists_aligned_internallyDisjoint_paths hP z

/-- **Dirac's aligned-paths lemma (`2`-vertex-connected form).** For any path `W` between distinct
vertices `x ≠ y` in a `2`-vertex-connected graph `G`, there exist two distinct internally disjoint
`x`–`y` paths `P₁` and `P₂`, each aligned with `W`. -/
theorem exists_two_aligned_internallyDisjoint_paths_2connected {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {x y : V} (hxy : x ≠ y) {W : G.Walk x y} (hW : W.IsPath) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ IsAlignedWith P₁ W ∧ IsAlignedWith P₂ W :=
  hG.exists_two_aligned_internallyDisjoint_paths hxy hW

/-- **Dirac's aligned-paths lemma (component-sharp cut-vertex-free form).** In a graph `G` without
cut vertices, if `W` is a path between distinct vertices `x ≠ y` whose connected component contains
at least one further vertex `u ∉ {x, y}`, then `G` contains two distinct internally disjoint
`x`–`y` paths, each aligned with `W`. -/
theorem exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex {V : Type*}
    {G : SimpleGraph V} (hcut : ∀ v, ¬G.IsCutVertex v) {x y : V} (hxy : x ≠ y)
    {W : G.Walk x y} (hW : W.IsPath) (hcomp : ∃ u : V, u ≠ x ∧ u ≠ y ∧ G.Reachable x u) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ IsAlignedWith P₁ W ∧ IsAlignedWith P₂ W :=
  SimpleGraph.exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex hcut hxy hW hcomp

/-- **Dirac's prescribed-neighbor corollary (`2`-vertex-connected form).** If `W` is a path between
distinct vertices `x ≠ y` in a `2`-vertex-connected graph `G` and `G.Adj x z`, then `G` contains
two distinct internally disjoint `x`–`y` paths `P₁` and `P₂`, both aligned with `W`, with
`z ∈ P₁.support`. -/
theorem exists_two_aligned_internallyDisjoint_paths_mem_2connected {V : Type*}
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2) {x y z : V} (hxy : x ≠ y)
    {W : G.Walk x y} (hW : W.IsPath) (hxz : G.Adj x z) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ IsAlignedWith P₁ W ∧ IsAlignedWith P₂ W ∧ z ∈ P₁.support :=
  hG.exists_two_aligned_internallyDisjoint_paths_mem hxy hW hxz

/-- **Dirac's prescribed-neighbor corollary (component-sharp cut-vertex-free form).** In a graph
`G` without cut vertices, if `W` is a path between distinct vertices `x ≠ y`, `G.Adj x z`, and the
connected component of `x` contains at least one further vertex `u ∉ {x, y}`, then `G` contains two
distinct internally disjoint `x`–`y` paths `P₁` and `P₂`, both aligned with `W`, with
`z ∈ P₁.support`. -/
theorem exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex {V : Type*}
    {G : SimpleGraph V} (hcut : ∀ v, ¬G.IsCutVertex v) {x y z : V} (hxy : x ≠ y)
    {W : G.Walk x y} (hW : W.IsPath) (hxz : G.Adj x z)
    (hcomp : ∃ u : V, u ≠ x ∧ u ≠ y ∧ G.Reachable x u) :
    ∃ P₁ P₂ : G.Walk x y, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      P₁.InternallyDisjoint P₂ ∧ IsAlignedWith P₁ W ∧ IsAlignedWith P₂ W ∧ z ∈ P₁.support :=
  SimpleGraph.exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex
    hcut hxy hW hxz hcomp

/-! ### Counterexamples to unguarded cut-vertex-free statements -/

private lemma eq_adj_toWalk_of_unique_neighbor {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (hx : ∀ a, G.Adj x a → a = y) (hy : ∀ b, G.Adj y b → b = x)
    {P : G.Walk x y} (hP : P.IsPath) : P = hxy.toWalk := by
  cases P with
  | nil => exact (hxy.ne rfl).elim
  | @cons _ a _ hxa P' =>
    obtain rfl := hx a hxa; cases P' with
    | nil => rfl
    | @cons _ b _ hyb P'' =>
      obtain rfl := hy b hyb
      exact (((Walk.cons_isPath_iff hxa _).mp hP).2 (by simp)).elim

/-- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), no vertex is a cut vertex, `0 ≠ 1`, and the single edge
forms a `0`–`1` path `W` with `1 ∈ W.support` and `Adj 0 1`, yet no two distinct `0`–`1` paths
exist. -/
theorem exists_path_not_exists_two_paths_top_fin_two :
    (∀ v : Fin 2, ¬(⊤ : SimpleGraph (Fin 2)).IsCutVertex v) ∧ (0 : Fin 2) ≠ 1 ∧
    ∃ W : (⊤ : SimpleGraph (Fin 2)).Walk 0 1,
      W.IsPath ∧ (1 : Fin 2) ∈ W.support ∧ (⊤ : SimpleGraph (Fin 2)).Adj 0 1 ∧
      ¬∃ P₁ P₂ : (⊤ : SimpleGraph (Fin 2)).Walk 0 1, P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath := by
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  have h0 : ∀ a : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj 0 a → a = 1 := fun a ha ↦ by
    fin_cases a; exacts [(ha.ne rfl).elim, rfl]
  have h1 : ∀ b : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj 1 b → b = 0 := fun b hb ↦ by
    fin_cases b; exacts [rfl, (hb.ne rfl).elim]
  refine ⟨fun v hv ↦ ?_, by decide, hadj.toWalk, hadj.isPath_toWalk, by simp, hadj,
    fun ⟨P₁, P₂, hne, hP₁, hP₂⟩ ↦ hne ((eq_adj_toWalk_of_unique_neighbor hadj h0 h1 hP₁).trans
      (eq_adj_toWalk_of_unique_neighbor hadj h0 h1 hP₂).symm)⟩
  obtain ⟨u, w, huv, hwv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  have huw : u = w := by fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all
  subst huw; exact huv (List.mem_singleton.mp (hall Walk.nil)).symm

private lemma not_isCutVertex_top_sum_top {α β : Type*} (v : α ⊕ β) :
    ¬((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)).IsCutVertex v := fun hv ↦ by
  obtain ⟨u, w, huv, hwv, hreach, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  obtain rfl | huw := eq_or_ne u w
  · exact huv (List.mem_singleton.mp (hall Walk.nil)).symm
  · have hadj : ((⊤ : SimpleGraph α) ⊕g (⊤ : SimpleGraph β)).Adj u w := by
      cases u <;> cases w
      exacts [by simp_all, (not_reachable_sum_inl_inr _ _ hreach).elim,
        (not_reachable_sum_inl_inr _ _ hreach.symm).elim, by simp_all]
    rcases List.mem_cons.mp (hall hadj.toWalk) with rfl | hmem
    · exact huv rfl
    · rw [Walk.support_nil, List.mem_singleton] at hmem; exact hwv hmem.symm

/-- On `K₂ ⊔ K₃` (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))`), the graph has `5 ≥ 3`
vertices and no cut vertices, `Sum.inl 0 ≠ Sum.inl 1`, and the edge between `Sum.inl 0` and
`Sum.inl 1` is a path `W` with `Sum.inl 1 ∈ W.support` and `Adj (Sum.inl 0) (Sum.inl 1)`, yet no
two distinct `Sum.inl 0`–`Sum.inl 1` paths exist. -/
theorem exists_path_not_exists_two_paths_sum_fin_two_fin_three :
    3 ≤ ENat.card (Fin 2 ⊕ Fin 3) ∧
    (∀ v : Fin 2 ⊕ Fin 3, ¬((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsCutVertex v) ∧
    (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1 ∧
    ∃ W : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Walk (Sum.inl 0) (Sum.inl 1),
      W.IsPath ∧ (Sum.inl 1 : Fin 2 ⊕ Fin 3) ∈ W.support ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj (Sum.inl 0) (Sum.inl 1) ∧
      ¬∃ P₁ P₂ :
          ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Walk (Sum.inl 0) (Sum.inl 1),
        P₁ ≠ P₂ ∧ P₁.IsPath ∧ P₂.IsPath := by
  let G' := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))
  have hadj : G'.Adj (Sum.inl 0) (Sum.inl 1) := by simp [G']
  have h0 : ∀ a, G'.Adj (Sum.inl 0) a → a = Sum.inl 1 := by
    rintro (a | w) ha
    · fin_cases a; exacts [(ha.ne rfl).elim, rfl]
    · exact (not_adj_sum_inl_inr _ _ ha).elim
  have h1 : ∀ b, G'.Adj (Sum.inl 1) b → b = Sum.inl 0 := by
    rintro (b | w) hb
    · fin_cases b; exacts [rfl, (hb.ne rfl).elim]
    · exact (not_adj_sum_inl_inr _ _ hb).elim
  exact ⟨by rw [ENat.card_eq_coe_fintype_card]; decide, not_isCutVertex_top_sum_top, by decide,
    hadj.toWalk, hadj.isPath_toWalk, by simp, hadj, fun ⟨P₁, P₂, hne, hP₁, hP₂⟩ ↦
      hne ((eq_adj_toWalk_of_unique_neighbor hadj h0 h1 hP₁).trans
        (eq_adj_toWalk_of_unique_neighbor hadj h0 h1 hP₂).symm)⟩

/-! ### Non-vacuity witness on `K₄` -/

private lemma not_isCutVertex_top {α : Type*} (v : α) : ¬(⊤ : SimpleGraph α).IsCutVertex v :=
  fun hv ↦ by
    obtain ⟨a, b, hav, hbv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    obtain rfl | hab := eq_or_ne a b
    · exact hav (List.mem_singleton.mp (hall Walk.nil)).symm
    · have hadj : (⊤ : SimpleGraph α).Adj a b := hab
      rcases List.mem_cons.mp (hall hadj.toWalk) with rfl | hmem
      · exact hav rfl
      · rw [Walk.support_nil, List.mem_singleton] at hmem; exact hbv hmem.symm

/-- Unconditional non-vacuity witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`): the graph has at least
three vertices, is `2`-vertex-connected, has no cut vertices, and admits the path `W = 0 → 1 → 3`
with `0 ≠ 3`, `1 ∈ W.support`, `Adj 0 1`, and a third vertex `2 ∉ {0, 3}` reachable from `0`. -/
theorem nonvacuity_aligned_paths_and_whitney :
    3 ≤ ENat.card (Fin 4) ∧
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 ∧
    (∀ v : Fin 4, ¬(⊤ : SimpleGraph (Fin 4)).IsCutVertex v) ∧
    (0 : Fin 4) ≠ 3 ∧
    ∃ W : (⊤ : SimpleGraph (Fin 4)).Walk 0 3,
      W.IsPath ∧ (1 : Fin 4) ∈ W.support ∧ (⊤ : SimpleGraph (Fin 4)).Adj 0 1 ∧
      ∃ u : Fin 4, u ≠ 0 ∧ u ≠ 3 ∧ (⊤ : SimpleGraph (Fin 4)).Reachable 0 u := by
  have hcard : 3 ≤ ENat.card (Fin 4) := by rw [ENat.card_eq_coe_fintype_card]; decide
  have hG2 : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 := by
    refine (whitney_isVertexConnected_two_iff hcard).mpr fun u v huv ↦ ?_
    obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by fin_cases u <;> fin_cases v <;> decide
    have huv' : (⊤ : SimpleGraph (Fin 4)).Adj u v := huv
    have huw : (⊤ : SimpleGraph (Fin 4)).Adj u w := hwu.symm
    have hwv' : (⊤ : SimpleGraph (Fin 4)).Adj w v := hwv
    let P₁ : (⊤ : SimpleGraph (Fin 4)).Walk u v := huv'.toWalk
    let P₂ : (⊤ : SimpleGraph (Fin 4)).Walk u v := Walk.cons huw hwv'.toWalk
    refine ⟨P₁, P₂, fun h ↦ by simpa [P₁, P₂] using congrArg Walk.length h,
      huv'.isPath_toWalk, ?_, ?_⟩
    · rw [Walk.isPath_def]; simp [P₂, huv, hwu.symm, hwv]
    · refine Walk.internallyDisjoint_def.mpr fun t ht₁ ht₂ ↦ ?_
      simp only [P₁, P₂, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht₁ ht₂
      rcases ht₁ with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  let W : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
    Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 3).toWalk
  have hW : W.IsPath := by rw [Walk.isPath_def]; simp [W]
  have h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  have hcomp : ∃ u : Fin 4, u ≠ 0 ∧ u ≠ 3 ∧ (⊤ : SimpleGraph (Fin 4)).Reachable 0 u :=
    ⟨2, by decide, by decide, ⟨(by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2).toWalk⟩⟩
  have : _ := exists_aligned_internallyDisjoint_paths hG2 hW 2
  have : _ := exists_two_aligned_internallyDisjoint_paths_2connected hG2 h03 hW
  have : _ :=
    exists_two_aligned_internallyDisjoint_paths_of_not_isCutVertex
      not_isCutVertex_top h03 hW hcomp
  have : _ := exists_two_aligned_internallyDisjoint_paths_mem_2connected hG2 h03 hW h01
  have : _ :=
    exists_two_aligned_internallyDisjoint_paths_mem_of_not_isCutVertex
      not_isCutVertex_top h03 hW h01 hcomp
  exact ⟨hcard, hG2, not_isCutVertex_top, h03, W, hW, by simp [W], h01, hcomp⟩

end Papers.arxiv_2212_06897
