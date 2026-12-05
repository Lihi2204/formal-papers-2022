module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741
   (v1), https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith

/-!
# Threshold Graph Structure, Universal Vertices, and Inductive Constructibility

This module formalizes the core threshold-graph structure theory underlying Section 3 of Arunkumar,
Cameron, Kavaskar, and Tamizh Chelvam (*Induced subgraphs of zero-divisor graphs*,
arXiv:2207.11741v1):

1. **Weight threshold inequalities, complementation, and forbidden-subgraph necessities**:
   non-strict integer and finite real weight realizations, unconditional splitness and
   `{C₄, P₄, 2K₂}`-freeness (`isSplit_of_isThresholdGraph`,
   `isEmpty_cycleGraph_four_embedding_of_isThresholdGraph`, `isCograph_of_isThresholdGraph`,
   `isEmpty_twoK2Graph_embedding_of_isThresholdGraph`, `isEmpty_forbidden_of_isThresholdGraph`),
   and complementation (`isThresholdGraph_compl_of_isThresholdGraph`, `isThresholdGraph_compl`).
2. **Universal vertices and dismantling**: `Papers.arxiv_2207_11741.IsUniversalVertex`,
   complement duality with `SimpleGraph.IsIsolated`, and
   `exists_isIsolated_or_isUniversalVertex_of_isEmpty_c4_p4_twoK2`.
3. **Inductive threshold construction**: `Papers.arxiv_2207_11741.IsThresholdConstructible`
   (`of_isEmpty`, `addIsolated`, `addUniversal`, `of_iso`) and
   `isThresholdConstructible_compl`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `isThresholdGraph_of_adj_iff_le_add_int`, `isThresholdGraph_of_adj_iff_le_add_nat`,
  `isThresholdGraph_of_adj_iff_le_add`, `isThresholdGraph_compl_of_isThresholdGraph`,
  `isThresholdGraph_compl`, `isSplit_of_isThresholdGraph`, `isSplit_iff_isSplitGraph`,
  `not_isThresholdGraph_twoK2Graph`, `isEmpty_cycleGraph_four_embedding_of_isThresholdGraph`,
  `isCograph_of_isThresholdGraph`, `isEmpty_twoK2Graph_embedding_of_isThresholdGraph`,
  `isEmpty_forbidden_of_isThresholdGraph`
* `IsUniversalVertex`, `isUniversalVertex_def`, `isUniversalVertex_iff`,
  `isUniversalVertex_iff_isIsolated_compl`, `iso_isUniversalVertex_iff`,
  `isIsolated_or_isUniversalVertex_of_subsingleton`,
  `exists_isIsolated_or_isUniversalVertex_of_isEmpty_c4_p4_twoK2`,
  `exists_induce_isIsolated_or_isUniversalVertex_of_isEmpty_forbidden`
* `IsThresholdConstructible`, `iso_isThresholdConstructible_iff`,
  `IsThresholdConstructible.finite`, `isThresholdConstructible_of_subsingleton`,
  `IsThresholdConstructible.compl`, `isThresholdConstructible_compl`,
  `isThresholdConstructible_of_forall_induce_isIsolated_or_isUniversalVertex`,
  `isThresholdConstructible_of_isEmpty_forbidden`

## Source correspondence

`main.tex` (`arXiv:2207.11741v1`, Section 3), all in
`namespace Papers.arxiv_2207_11741`:
* Definition (threshold graphs, lines 255–257): `isThresholdGraph_of_adj_iff_le_add_nat`,
  `isThresholdGraph_of_adj_iff_le_add`
* Forbidden-subgraph and split necessities (lines 272–283): `isSplit_of_isThresholdGraph`,
  `isEmpty_cycleGraph_four_embedding_of_isThresholdGraph`, `isCograph_of_isThresholdGraph`,
  `isEmpty_twoK2Graph_embedding_of_isThresholdGraph`, `isEmpty_forbidden_of_isThresholdGraph`
* Dismantling and inductive threshold construction (lines 272–283): `IsUniversalVertex`,
  `exists_isIsolated_or_isUniversalVertex_of_isEmpty_c4_p4_twoK2`,
  `exists_induce_isIsolated_or_isUniversalVertex_of_isEmpty_forbidden`,
  `IsThresholdConstructible`, `isThresholdConstructible_of_isEmpty_forbidden`

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2207_11741

open SimpleGraph

/-! ### 1. Weight Inequalities, Complements, and Forbidden-Subgraph Necessities -/

section ThresholdWeightAndNecessity

variable {V : Type*} {G : SimpleGraph V}

/-- Every simple graph `G` whose distinct-vertex adjacency is characterized by `T ≤ w u + w v` for
integer weights `w : V → ℤ` and threshold `T : ℤ` is a threshold graph. -/
theorem isThresholdGraph_of_adj_iff_le_add_int (w : V → ℤ) (T : ℤ)
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ T ≤ w u + w v)) : G.IsThresholdGraph := by
  refine ⟨fun v ↦ (w v : ℝ), (T : ℝ) - 1 / 2, ?_⟩
  ext u v
  rw [weightedThresholdGraph_adj]
  by_cases huv : u = v
  · subst huv; simp
  · rw [hadj huv, and_iff_right huv]
    constructor
    · intro h
      have hr : (T : ℝ) ≤ (w u : ℝ) + (w v : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      by_contra! hlt
      have h1 : w u + w v + 1 ≤ T := Int.lt_iff_add_one_le.mp hlt
      have h1r : (w u : ℝ) + (w v : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast h1
      linarith

/-- Every simple graph `G` whose distinct-vertex adjacency is characterized by `T ≤ w u + w v` for
natural-number weights `w : V → ℕ` and threshold `T : ℕ` is a threshold graph. -/
theorem isThresholdGraph_of_adj_iff_le_add_nat (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ T ≤ w u + w v)) : G.IsThresholdGraph :=
  isThresholdGraph_of_adj_iff_le_add_int (fun v ↦ (w v : ℤ)) (T : ℤ) fun _ _ huv ↦
    (hadj huv).trans (by exact_mod_cast Iff.rfl)

/-- On a finite vertex type, any simple graph `G` whose distinct-vertex adjacency is characterized
by `t ≤ w u + w v` for real weights `w : V → ℝ` and threshold `t : ℝ` is a threshold graph. -/
theorem isThresholdGraph_of_adj_iff_le_add [Finite V] (w : V → ℝ) (t : ℝ)
    (hadj : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ t ≤ w u + w v)) : G.IsThresholdGraph := by
  cases nonempty_fintype V
  classical
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ w p.1 + w p.2 < t
  by_cases hS : S.Nonempty
  · let m : ℝ := S.sup' hS (fun p ↦ w p.1 + w p.2)
    have hm_lt : m < t := (Finset.sup'_lt_iff hS).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.2
    refine ⟨w, (m + t) / 2, ?_⟩
    ext u v; rw [weightedThresholdGraph_adj]
    by_cases huv : u = v
    · subst huv; simp
    · rw [hadj huv, and_iff_right huv]
      by_cases hle : t ≤ w u + w v
      · exact iff_of_true hle (by linarith)
      · have hle_m : w u + w v ≤ m := Finset.le_sup' (fun p : V × V ↦ w p.1 + w p.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv, not_le.mp hle⟩)
        exact iff_of_false hle (by linarith)
  · refine ⟨w, t - 1, ?_⟩
    ext u v; rw [weightedThresholdGraph_adj]
    by_cases huv : u = v
    · subst huv; simp
    · rw [hadj huv, and_iff_right huv]
      have hle : t ≤ w u + w v := not_lt.mp fun hlt ↦
        hS ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩⟩
      exact iff_of_true hle (by linarith)

/-- Every threshold graph (on an arbitrary, possibly infinite, vertex type) is a split graph. -/
theorem isSplit_of_isThresholdGraph (hG : G.IsThresholdGraph) : G.IsSplit := by
  rw [isThresholdGraph_iff] at hG
  rcases hG with ⟨w, t, rfl⟩
  rw [isSplit_iff_exists_isClique_isIndepSet_compl]
  refine ⟨{x : V | t / 2 < w x}, fun x hx y hy hxy ↦ ?_, fun x hx y hy _ hadj ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hx hy; exact weightedThresholdGraph_adj.mpr ⟨hxy, by linarith⟩
  · rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx hy
    rw [weightedThresholdGraph_adj] at hadj; linarith

/-- Equivalence between `SimpleGraph.IsSplit` and `SimpleGraph.IsSplitGraph`. -/
theorem isSplit_iff_isSplitGraph : G.IsSplit ↔ G.IsSplitGraph :=
  isSplit_iff_exists_isClique_isIndepSet_compl.trans isSplitGraph_iff.symm

/-- The four-vertex disjoint-edge graph `twoK2Graph` is not a threshold graph. -/
theorem not_isThresholdGraph_twoK2Graph : ¬ twoK2Graph.IsThresholdGraph := by
  rw [isThresholdGraph_iff]
  rintro ⟨w, t, h⟩
  have h01 : t < w (.inl 0) + w (.inl 1) :=
    (weightedThresholdGraph_adj.mp (h ▸ (by decide : twoK2Graph.Adj (.inl 0) (.inl 1)))).2
  have h23 : t < w (.inr 0) + w (.inr 1) :=
    (weightedThresholdGraph_adj.mp (h ▸ (by decide : twoK2Graph.Adj (.inr 0) (.inr 1)))).2
  have hn02 : ¬ (t < w (.inl 0) + w (.inr 0)) := fun hlt ↦
    not_twoK2Graph_adj_inl_inr 0 0 (h.symm ▸ ⟨by decide, hlt⟩)
  have hn13 : ¬ (t < w (.inl 1) + w (.inr 1)) := fun hlt ↦
    not_twoK2Graph_adj_inl_inr 1 1 (h.symm ▸ ⟨by decide, hlt⟩)
  linarith

/-- Every threshold graph contains no induced `4`-cycle (`cycleGraph 4`). -/
theorem isEmpty_cycleGraph_four_embedding_of_isThresholdGraph (hG : G.IsThresholdGraph) :
    IsEmpty (cycleGraph 4 ↪g G) :=
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG.isChordal) 4 le_rfl

/-- Every threshold graph is a cograph (`P₄`-free). -/
theorem isCograph_of_isThresholdGraph (hG : G.IsThresholdGraph) : G.IsCograph :=
  isCograph_iff.mpr ⟨fun f ↦ not_isThresholdGraph_pathGraph_four (f.isThresholdGraph hG)⟩

/-- Every threshold graph contains no induced copy of `twoK2Graph`. -/
theorem isEmpty_twoK2Graph_embedding_of_isThresholdGraph (hG : G.IsThresholdGraph) :
    IsEmpty (twoK2Graph ↪g G) :=
  ⟨fun f ↦ not_isThresholdGraph_twoK2Graph (f.isThresholdGraph hG)⟩

/-- Every threshold graph avoids induced copies of `cycleGraph 4`, `pathGraph 4`, and
`twoK2Graph`. -/
theorem isEmpty_forbidden_of_isThresholdGraph (hG : G.IsThresholdGraph) :
    IsEmpty (cycleGraph 4 ↪g G) ∧ G.IsCograph ∧ IsEmpty (twoK2Graph ↪g G) :=
  ⟨isEmpty_cycleGraph_four_embedding_of_isThresholdGraph hG,
    isCograph_of_isThresholdGraph hG,
    isEmpty_twoK2Graph_embedding_of_isThresholdGraph hG⟩

/-- The complement `Gᶜ` of a finite threshold graph `G` is a threshold graph. -/
theorem isThresholdGraph_compl_of_isThresholdGraph [Finite V] (hG : G.IsThresholdGraph) :
    Gᶜ.IsThresholdGraph := by
  rw [isThresholdGraph_iff] at hG
  rcases hG with ⟨w, t, rfl⟩
  refine isThresholdGraph_of_adj_iff_le_add (fun v ↦ -w v) (-t) fun {u v} huv ↦ ?_
  rw [compl_adj, weightedThresholdGraph_adj, and_iff_right huv, not_and, not_lt]
  exact ⟨fun h ↦ by linarith [h huv], fun h _ ↦ by linarith⟩

/-- A finite graph's complement `Gᶜ` is a threshold graph if and only if `G` is a threshold
graph. -/
theorem isThresholdGraph_compl [Finite V] : Gᶜ.IsThresholdGraph ↔ G.IsThresholdGraph :=
  ⟨fun h ↦ compl_compl G ▸ isThresholdGraph_compl_of_isThresholdGraph h,
    isThresholdGraph_compl_of_isThresholdGraph⟩

end ThresholdWeightAndNecessity

/-! ### 2. Universal Vertices and Dismantling of `{C₄, P₄, 2K₂}`-Free Graphs -/

section UniversalAndDismantling

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` of a simple graph `G` is *universal* if it is adjacent to every other vertex of
`G`. -/
def IsUniversalVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w : V, v ≠ w → G.Adj v w

/-- Definitional expansion of `Papers.arxiv_2207_11741.IsUniversalVertex`. -/
theorem isUniversalVertex_def (G : SimpleGraph V) (v : V) :
    IsUniversalVertex G v = (∀ w : V, v ≠ w → G.Adj v w) := rfl

/-- Logical characterization of `Papers.arxiv_2207_11741.IsUniversalVertex`. -/
@[simp, grind =]
theorem isUniversalVertex_iff {v : V} : IsUniversalVertex G v ↔ ∀ w : V, v ≠ w → G.Adj v w :=
  Iff.rfl

/-- A vertex `v` is universal in `G` if and only if it is isolated in `Gᶜ`. -/
theorem isUniversalVertex_iff_isIsolated_compl {v : V} :
    IsUniversalVertex G v ↔ Gᶜ.IsIsolated v := by
  simp only [isUniversalVertex_iff, IsIsolated, compl_adj, not_and, not_not]

/-- Graph isomorphisms preserve and reflect universal vertices. -/
theorem iso_isUniversalVertex_iff (e : G ≃g H) {v : V} :
    IsUniversalVertex H (e v) ↔ IsUniversalVertex G v := by
  simp only [isUniversalVertex_iff]
  refine ⟨fun h w hvw ↦ e.map_rel_iff.mp (h (e w) (e.injective.ne hvw)), fun h w' hvw' ↦ ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective w'
  exact e.map_rel_iff.mpr (h w fun heq ↦ hvw' (congrArg e heq))

/-- On a subsingleton vertex type, every vertex is both isolated and universal. -/
theorem isIsolated_or_isUniversalVertex_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (v : V) : G.IsIsolated v ∨ IsUniversalVertex G v :=
  Or.inl fun w hadj ↦ hadj.ne (Subsingleton.elim v w)

private def twoK2GraphEmbeddingOfEdges {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) :
    twoK2Graph ↪g G where
  toFun
    | .inl 0 => a
    | .inl 1 => b
    | .inr 0 => c
    | .inr 1 => d
  inj' := by
    have hac_ne : a ≠ c := fun h ↦ had (h ▸ hcd); have had_ne : a ≠ d := fun h ↦ hac (h ▸ hcd.symm)
    have hbc_ne : b ≠ c := fun h ↦ hbd (h ▸ hcd); have hbd_ne : b ≠ d := fun h ↦ hbc (h ▸ hcd.symm)
    rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;> dsimp only at heq <;>
      first | rfl | exact absurd heq (by first
        | exact hab.ne | exact hab.ne.symm | exact hcd.ne | exact hcd.ne.symm
        | exact hac_ne | exact hac_ne.symm | exact had_ne | exact had_ne.symm
        | exact hbc_ne | exact hbc_ne.symm | exact hbd_ne | exact hbd_ne.symm)
  map_rel_iff' {x y} := by
    have hba := hab.symm; have hdc := hcd.symm
    have hca : ¬ G.Adj c a := fun h ↦ hac h.symm; have hda : ¬ G.Adj d a := fun h ↦ had h.symm
    have hcb : ¬ G.Adj c b := fun h ↦ hbc h.symm; have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
    have haa := G.loopless.irrefl a; have hbb := G.loopless.irrefl b
    have hcc := G.loopless.irrefl c; have hdd := G.loopless.irrefl d
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk] <;>
      first
        | exact iff_of_true (by assumption) (by decide)
        | exact iff_of_false (by assumption) (by decide)

private def cycleFourEmbeddingOfEdges {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    cycleGraph 4 ↪g G where
  toFun := ![v₀, v₁, v₂, v₃]
  inj' i j heq := by
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq <;>
      first | rfl | exact absurd heq (by first
        | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
        | exact h23.ne | exact h23.ne.symm | exact h30.ne | exact h30.ne.symm
        | exact hne02 | exact hne02.symm | exact hne13 | exact hne13.symm)
  map_rel_iff' {i j} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h03 := h30.symm
    have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm; have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
    have haa := G.loopless.irrefl v₀; have hbb := G.loopless.irrefl v₁
    have hcc := G.loopless.irrefl v₂; have hdd := G.loopless.irrefl v₃
    fin_cases i <;> fin_cases j <;>
      dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first
        | exact iff_of_true (by assumption) (by decide)
        | exact iff_of_false (by assumption) (by decide)

/-- Every nonempty finite `{C₄, P₄, 2K₂}`-free simple graph possesses either an isolated vertex
or a universal vertex. -/
theorem exists_isIsolated_or_isUniversalVertex_of_isEmpty_c4_p4_twoK2 [Finite V] [Nonempty V]
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) (hP4 : G.IsCograph) (h2K2 : IsEmpty (twoK2Graph ↪g G)) :
    ∃ v : V, G.IsIsolated v ∨ IsUniversalVertex G v := by
  cases nonempty_fintype V
  classical
  by_contra! hneither
  obtain ⟨v, _, hv_max⟩ :=
    Finset.exists_max_image Finset.univ (fun w : V ↦ G.degree w) Finset.univ_nonempty
  have hv_not_univ := (hneither v).2
  rw [isUniversalVertex_iff] at hv_not_univ; push Not at hv_not_univ
  obtain ⟨x, hvx, hnadj_vx⟩ := hv_not_univ
  have hx_not_iso := (hneither x).1
  rw [IsIsolated] at hx_not_iso; push Not at hx_not_iso
  obtain ⟨y, hadj_xy⟩ := hx_not_iso
  have hadj_vy : G.Adj v y := by
    by_contra hnadj_vy
    have hnot_sub : ¬ (G.neighborFinset v ⊆ G.neighborFinset x) := fun hsub ↦ by
      have hyx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj_xy
      have hyv : y ∉ G.neighborFinset v := fun h ↦ hnadj_vy ((G.mem_neighborFinset v y).mp h)
      have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hyx, hsub⟩)
      rw [Finset.card_insert_of_notMem hyv, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at hcard
      have := hv_max x (Finset.mem_univ x); omega
    obtain ⟨z, hzv, hzx⟩ := Finset.not_subset.mp hnot_sub
    have hadj_vz := (G.mem_neighborFinset v z).mp hzv
    have hnadj_xz : ¬ G.Adj x z := fun h ↦ hzx ((G.mem_neighborFinset x z).mpr h)
    by_cases hadj_zy : G.Adj z y
    · exact isCograph_iff_forall_not_isInducedP4.mp hP4
        ⟨hadj_vz, hadj_zy, hadj_xy.symm, hnadj_vy, fun h ↦ hnadj_xz h.symm, hnadj_vx⟩
    · exact h2K2.false (twoK2GraphEmbeddingOfEdges hadj_vz hadj_xy hnadj_vx hnadj_vy
        (fun h ↦ hnadj_xz h.symm) hadj_zy)
  let A : Finset V := (G.neighborFinset v).erase y
  have hy_in_v : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hadj_vy
  have hnot_sub_y : ¬ (A ⊆ G.neighborFinset y) := fun hsub ↦ by
    have hx_not_A : x ∉ A := fun h ↦
      hnadj_vx ((G.mem_neighborFinset v x).mp (Finset.mem_of_mem_erase h))
    have hv_not_A : v ∉ A := fun h ↦
      G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_of_mem_erase h))
    have hv_not_ins : v ∉ insert x A := by simp [hvx, hv_not_A]
    have hsub' : insert v (insert x A) ⊆ G.neighborFinset y :=
      Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset y v).mpr hadj_vy.symm,
        Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset y x).mpr hadj_xy.symm, hsub⟩⟩
    have hcard := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem hv_not_ins, Finset.card_insert_of_notMem hx_not_A,
      Finset.card_erase_of_mem hy_in_v, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at hcard
    have hdeg_pos : 0 < G.degree v :=
      card_neighborFinset_eq_degree (G := G) v ▸ Finset.card_pos.mpr ⟨y, hy_in_v⟩
    have := hv_max y (Finset.mem_univ y); omega
  obtain ⟨z, hzA, hzny⟩ := Finset.not_subset.mp hnot_sub_y
  have hzy := Finset.ne_of_mem_erase hzA
  have hadj_vz := (G.mem_neighborFinset v z).mp (Finset.mem_of_mem_erase hzA)
  have hnadj_yz : ¬ G.Adj y z := fun h ↦ hzny ((G.mem_neighborFinset y z).mpr h)
  by_cases hadj_xz : G.Adj x z
  · exact hC4.false (cycleFourEmbeddingOfEdges hvx hzy.symm
      hadj_vy hadj_xy.symm hadj_xz hadj_vz.symm hnadj_vx hnadj_yz)
  · exact isCograph_iff_forall_not_isInducedP4.mp hP4
      ⟨hadj_vz.symm, hadj_vy, hadj_xy.symm, fun h ↦ hnadj_yz h.symm, hnadj_vx,
        fun h ↦ hadj_xz h.symm⟩

/-- Every nonempty induced subgraph of a finite `{C₄, P₄, 2K₂}`-free simple graph possesses either
an isolated vertex or a universal vertex. -/
theorem exists_induce_isIsolated_or_isUniversalVertex_of_isEmpty_forbidden [Finite V]
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) (hP4 : G.IsCograph) (h2K2 : IsEmpty (twoK2Graph ↪g G))
    {S : Set V} (hS : S.Nonempty) :
    ∃ v : S, (G.induce S).IsIsolated v ∨ IsUniversalVertex (G.induce S) v := by
  have : Nonempty S := hS.to_subtype
  refine exists_isIsolated_or_isUniversalVertex_of_isEmpty_c4_p4_twoK2 ?_ (hP4.induce S) ?_
  · exact ⟨fun f ↦ hC4.false ((Embedding.induce S).comp f)⟩
  · exact ⟨fun f ↦ h2K2.false ((Embedding.induce S).comp f)⟩

end UniversalAndDismantling

/-! ### 3. Inductive Threshold Construction (`IsThresholdConstructible`) -/

section ThresholdConstructible

/-- Universe-polymorphic inductive predicate generating *threshold-constructible* simple graphs
in `Type u`: the smallest isomorphism-closed class containing all graphs on empty vertex types and
closed under adding an isolated vertex (`G ⊕g ⊥`) or a universal vertex (`G.join ⊥`). -/
inductive IsThresholdConstructible : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_isEmpty {V : Type u} [IsEmpty V] (G : SimpleGraph V) : IsThresholdConstructible G
  | addIsolated {V : Type u} (G : SimpleGraph V) :
      IsThresholdConstructible G →
      IsThresholdConstructible (G ⊕g (⊥ : SimpleGraph PUnit.{u + 1}))
  | addUniversal {V : Type u} (G : SimpleGraph V) :
      IsThresholdConstructible G →
      IsThresholdConstructible (G.join (⊥ : SimpleGraph PUnit.{u + 1}))
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsThresholdConstructible G → IsThresholdConstructible H

/-- Graph isomorphisms within the same universe preserve and reflect `IsThresholdConstructible`. -/
theorem iso_isThresholdConstructible_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsThresholdConstructible G ↔ IsThresholdConstructible H :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- Every threshold-constructible graph has a finite vertex type. -/
theorem IsThresholdConstructible.finite {V : Type u} {G : SimpleGraph V}
    (h : IsThresholdConstructible G) : Finite V := by
  induction h with
  | of_isEmpty _ => exact inferInstance
  | addIsolated _ _ ih => have := ih; exact inferInstance
  | addUniversal _ _ ih => have := ih; exact inferInstance
  | of_iso e _ ih => have := ih; exact Finite.of_equiv _ e.toEquiv

/-- Every simple graph on a subsingleton vertex type is threshold-constructible. -/
theorem isThresholdConstructible_of_subsingleton {V : Type u} [Subsingleton V]
    (G : SimpleGraph V) : IsThresholdConstructible G := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · exact .of_isEmpty G
  · obtain ⟨v₀⟩ := hNonempty
    let e : (⊥ : SimpleGraph PEmpty.{u + 1}) ⊕g (⊥ : SimpleGraph PUnit.{u + 1}) ≃g G :=
      { toFun := fun
          | .inl x => PEmpty.elim x
          | .inr _ => v₀
        invFun := fun _ ↦ Sum.inr PUnit.unit
        left_inv := fun
          | .inl x => PEmpty.elim x
          | .inr PUnit.unit => rfl
        right_inv := fun x ↦ Subsingleton.elim v₀ x
        map_rel_iff' := by
          rintro (x | _) (y | _)
          · exact PEmpty.elim x
          · exact PEmpty.elim x
          · exact PEmpty.elim y
          · simp }
    exact .of_iso e (.addIsolated (⊥ : SimpleGraph PEmpty.{u + 1}) (.of_isEmpty _))

private lemma compl_bot_punit :
    ((⊥ : SimpleGraph PUnit.{u + 1})ᶜ : SimpleGraph PUnit.{u + 1}) = ⊥ := by
  ext x y; simp [Subsingleton.elim x y]

/-- Threshold constructibility is closed under graph complementation. -/
theorem IsThresholdConstructible.compl {V : Type u} {G : SimpleGraph V}
    (h : IsThresholdConstructible G) : IsThresholdConstructible Gᶜ := by
  induction h with
  | of_isEmpty G => exact .of_isEmpty Gᶜ
  | addIsolated G _ ih =>
    rw [compl_sum_eq_join_compl, compl_bot_punit]
    exact .addUniversal Gᶜ ih
  | addUniversal G _ ih =>
    rw [compl_join_eq_sum_compl, compl_bot_punit]
    exact .addIsolated Gᶜ ih
  | of_iso e _ ih => exact .of_iso e.compl ih

/-- A graph's complement `Gᶜ` is threshold-constructible if and only if `G` is
threshold-constructible. -/
@[simp]
theorem isThresholdConstructible_compl {V : Type u} {G : SimpleGraph V} :
    IsThresholdConstructible Gᶜ ↔ IsThresholdConstructible G :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsThresholdConstructible.compl⟩

private def sumComplSingletonEquiv {V : Type u} (v : V) [DecidableEq V] :
    ({v}ᶜ : Set V) ⊕ PUnit.{u + 1} ≃ V where
  toFun
    | .inl x => x.1
    | .inr _ => v
  invFun x := if hx : x = v then .inr PUnit.unit else .inl ⟨x, hx⟩
  left_inv
    | .inl ⟨x, hx⟩ => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      simp [hx]
    | .inr PUnit.unit => by simp
  right_inv x := by by_cases hx : x = v <;> simp [hx]

private lemma isThresholdConstructible_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      Nat.card V = n →
      (∀ S : Set V, S.Nonempty →
        ∃ v : S, (G.induce S).IsIsolated v ∨ IsUniversalVertex (G.induce S) v) →
      IsThresholdConstructible G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard h
    rcases isEmpty_or_nonempty V with hEmpty | hNonempty
    · exact .of_isEmpty G
    · cases nonempty_fintype V
      classical
      obtain ⟨⟨v, _⟩, hv⟩ := h Set.univ Set.univ_nonempty
      have hv' : G.IsIsolated v ∨ IsUniversalVertex G v := by
        rcases hv with hvIso | hvUniv
        · exact Or.inl fun w hadj ↦ hvIso ⟨w, Set.mem_univ w⟩ hadj
        · exact Or.inr fun w hvw ↦ hvUniv ⟨w, Set.mem_univ w⟩ (Subtype.coe_ne_coe.mp hvw)
      let S : Set V := {v}ᶜ
      let H : SimpleGraph S := G.induce S
      have hcard_lt : Nat.card S < n := by
        have hS_card : Fintype.card S = Fintype.card V - 1 := by
          change Fintype.card {x // x ≠ v} = Fintype.card V - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hH_her : ∀ T : Set S, T.Nonempty →
          ∃ w : T, (H.induce T).IsIsolated w ∨ IsUniversalVertex (H.induce T) w := by
        intro T hT
        let T' : Set V := Subtype.val '' T
        have hT' : T'.Nonempty := hT.image Subtype.val
        obtain ⟨⟨w', hw'⟩, hw⟩ := h T' hT'
        obtain ⟨w, hwT, rfl⟩ := hw'
        refine ⟨⟨w, hwT⟩, ?_⟩
        rcases hw with hwIso | hwUniv
        · exact Or.inl fun z hadj ↦ hwIso ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩ hadj
        · exact Or.inr fun z hne ↦ hwUniv ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
            (fun heq ↦ hne (Subtype.ext (Subtype.ext (congrArg (Subtype.val : T' → V) heq))))
      have hH : IsThresholdConstructible H := ih (Nat.card S) hcard_lt H rfl hH_her
      rcases hv' with hvIso | hvUniv
      · let eIso : H ⊕g (⊥ : SimpleGraph PUnit.{u + 1}) ≃g G :=
          { toEquiv := sumComplSingletonEquiv v
            map_rel_iff' := by
              rintro (x | _) (y | _)
              · rfl
              · simp only [sumComplSingletonEquiv, Equiv.coe_fn_mk]
                exact iff_of_false (fun hadj ↦ hvIso x.1 hadj.symm) (by simp)
              · simp only [sumComplSingletonEquiv, Equiv.coe_fn_mk]
                exact iff_of_false (fun hadj ↦ hvIso y.1 hadj) (by simp)
              · simp [sumComplSingletonEquiv] }
        exact .of_iso eIso (.addIsolated H hH)
      · let eJoin : H.join (⊥ : SimpleGraph PUnit.{u + 1}) ≃g G :=
          { toEquiv := sumComplSingletonEquiv v
            map_rel_iff' := by
              rintro (x | _) (y | _)
              · rfl
              · simp only [sumComplSingletonEquiv, Equiv.coe_fn_mk, join_adj_inl_inr, iff_true]
                exact (hvUniv x.1 (fun h ↦ x.2 (Set.mem_singleton_iff.mpr h.symm))).symm
              · simp only [sumComplSingletonEquiv, Equiv.coe_fn_mk, join_adj_inr_inl, iff_true]
                exact hvUniv y.1 (fun h ↦ y.2 (Set.mem_singleton_iff.mpr h.symm))
              · simp [sumComplSingletonEquiv] }
        exact .of_iso eJoin (.addUniversal H hH)

/-- Every finite graph whose nonempty induced subgraphs all have an isolated or universal vertex is
threshold-constructible. -/
theorem isThresholdConstructible_of_forall_induce_isIsolated_or_isUniversalVertex {V : Type u}
    [Finite V] {G : SimpleGraph V}
    (h : ∀ S : Set V, S.Nonempty →
      ∃ v : S, (G.induce S).IsIsolated v ∨ IsUniversalVertex (G.induce S) v) :
    IsThresholdConstructible G :=
  isThresholdConstructible_aux (Nat.card V) G rfl h

/-- Every finite `{C₄, P₄, 2K₂}`-free simple graph is threshold-constructible. -/
theorem isThresholdConstructible_of_isEmpty_forbidden {V : Type u} [Finite V] {G : SimpleGraph V}
    (hC4 : IsEmpty (cycleGraph 4 ↪g G)) (hP4 : G.IsCograph) (h2K2 : IsEmpty (twoK2Graph ↪g G)) :
    IsThresholdConstructible G :=
  isThresholdConstructible_of_forall_induce_isIsolated_or_isUniversalVertex fun _ hS ↦
    exists_induce_isIsolated_or_isUniversalVertex_of_isEmpty_forbidden hC4 hP4 h2K2 hS

end ThresholdConstructible

end Papers.arxiv_2207_11741
