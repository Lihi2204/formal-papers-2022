module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Péter Frankl, "Turán graphs with
   bounded matching number", arXiv:2210.15076, https://arxiv.org/abs/2210.15076, DOI:
   https://doi.org/10.1016/j.jctb.2023.12.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15076.Defs

import PaperLib.Combinatorics.EdgeColoring.Vizing

/-!
# Color-Critical Turán Extension with Bounded Matching Number

This module formalizes Section 3 of Noga Alon and Péter Frankl, *Turán graphs with bounded matching
number* (`arXiv:2210.15076`), extending the bounded-matching extremal problem from cliques to
arbitrary finite color-critical forbidden subgraphs $H$ of chromatic number $k + 1 > 2$ in the
asymptotic regime $s > s_0(H)$ and $n > n_0(s)$ (`n₀ s = 3 * s ^ 2 + s`).

Following the Tutte–Berge-free proof in Section 3, we establish:
1. A greedy neighbor-selection bound showing at most $s$ vertices can have degree strictly exceeding
   $2s$ when $\nu(G) \le s$;
2. A sharp Vizing proper-edge-coloring bound `#G.edgeFinset ≤ (d + 1) * s` for graphs of maximum
   degree at most $d$ and matching number at most $s$;
3. Independence of the low-degree complement $Y = V \setminus X$ whenever `#X = s` and every
   vertex in $X$ has degree strictly exceeding $2s$;
4. Exact asymptotic optimality of the Alon–Frankl split-Turán edge count `alonFranklEdgeCount n k s`
   among $n$-vertex $H$-free graphs with matching number at most $s$, together with `[Nontrivial]`
   instantiations on odd cycles (`cycleGraph (2 * m + 3)` and the pentagon `cycleGraph 5`) and a
   tight Vizing witness on `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- **Greedy high-degree matching bound and complement independence**:
  - `card_filter_two_mul_maxMatchingSize_lt_degree_le`,
    `card_filter_two_mul_lt_degree_le`,
    `isIndepSet_compl_of_card_eq_of_two_mul_lt_degree`.
- **Vizing bounded-degree and bounded-matching edge bound**:
  - `card_edgeFinset_le_add_one_mul_maxMatchingSize`,
    `card_edgeFinset_le_add_one_mul_of_forall_degree_le`.
- **Asymptotic extremal edge count for color-critical forbidden subgraphs**:
  - `exists_card_edgeFinset_le_alonFranklEdgeCount`,
    `exists_isGreatest_ncard_edgeSet_of_three_mul_sq_add_lt`,
    `exists_isGreatest_ncard_edgeSet_free_and_maxMatchingSize_le`.
- **Concrete `[Nontrivial]` odd-cycle and Vizing tightness witnesses**:
  - `exists_isGreatest_ncard_edgeSet_free_cycleGraph_odd_and_maxMatchingSize_le`,
    `exists_isGreatest_ncard_edgeSet_free_cycleGraph_five_and_maxMatchingSize_le`,
    `vizing_matching_bound_tight_top_fin3`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{p31}`, lines 312–393):
- Greedy high-degree vertex count bound (`|X| ≤ s`, lines 347–357):
  `card_filter_two_mul_maxMatchingSize_lt_degree_le`,
  `card_filter_two_mul_lt_degree_le`.
- Vizing edge-coloring bound on `G[Y]` (lines 357–360, bounding the induced edge count by
  $(2s + 1)s$):
  `card_edgeFinset_le_add_one_mul_maxMatchingSize`,
  `card_edgeFinset_le_add_one_mul_of_forall_degree_le`.
- Independence of `Y = V \ X` when `|X| = s` (lines 369–374):
  `isIndepSet_compl_of_card_eq_of_two_mul_lt_degree`.
- Asymptotic extremal theorem `\label{p31}` (lines 326–392):
  `exists_card_edgeFinset_le_alonFranklEdgeCount`,
  `exists_isGreatest_ncard_edgeSet_of_three_mul_sq_add_lt`,
  `exists_isGreatest_ncard_edgeSet_free_and_maxMatchingSize_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15076

open SimpleGraph Finset

/-! ### 1. Greedy High-Degree Matching Bound and Complement Independence -/

section GreedyHighDegree

variable {V : Type*}

/-- Inserting an edge whose endpoints are both uncovered by `M` preserves `IsMatchingSet`. -/
private lemma isMatchingSet_insert_of_notMem_edgeMatchingVerts [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) {a b : V} (hab : G.Adj a b)
    (ha : a ∉ edgeMatchingVerts M) (hb : b ∉ edgeMatchingVerts M) :
    s(a, b) ∉ M ∧ G.IsMatchingSet ((insert s(a, b) M : Finset (Sym2 V)) : Set (Sym2 V)) := by
  refine ⟨fun hmem ↦ ha (mem_edgeMatchingVerts_iff.mpr ⟨s(a, b), hmem, Sym2.mem_mk_left a b⟩),
    fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heM
    · exact hab
    · exact hM.1 heM
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | he₁M <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | he₂M
    · exact hne rfl
    · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact ha (mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂M, hv₂⟩)
      · exact hb (mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂M, hv₂⟩)
    · rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
      · exact ha (mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁M, hv₁⟩)
      · exact hb (mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁M, hv₁⟩)
    · exact Set.disjoint_left.mp (hM.2 he₁M he₂M hne) hv₁ hv₂

/-- Greedy matching construction: given `S ⊆ U` in `G` such that every `x ∈ S` has degree strictly
exceeding `#(U.erase x) + (#S - 1)`, one can match all vertices of `S` to distinct fresh neighbors
outside `U`. -/
private lemma exists_greedy_matching_of_degree_gt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} (S : Finset V) (hSU : S ⊆ U)
    (hdeg : ∀ x ∈ S, #(U.erase x) + (#S - 1) < G.degree x) :
    ∃ Y : Finset V, ∃ M : Finset (Sym2 V),
      Disjoint Y U ∧ #Y = #S ∧ #M = #S ∧
        G.IsMatchingSet (M : Set (Sym2 V)) ∧ edgeMatchingVerts M ⊆ S ∪ Y := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, ∅, Finset.disjoint_empty_left U, rfl, rfl, by simp, by simp [edgeMatchingVerts_def]⟩
  | insert a S' ha ih =>
    have hS'U : S' ⊆ U := (Finset.subset_insert a S').trans hSU
    have hcard_ins : #(insert a S') = #S' + 1 := Finset.card_insert_of_notMem ha
    obtain ⟨Y', M', hdisjY', hcardY', hcardM', hM', hverts'⟩ := ih hS'U fun x hx ↦ by
      have hx_ins : x ∈ insert a S' := Finset.mem_insert_of_mem hx
      have hdeg_x := hdeg x hx_ins
      omega
    have hforb_lt : #(U.erase a ∪ Y') < #(G.neighborFinset a) := by
      rw [G.card_neighborFinset_eq_degree a]
      have hdeg_a := hdeg a (Finset.mem_insert_self a S')
      have hunion_le : #(U.erase a ∪ Y') ≤ #(U.erase a) + #Y' := Finset.card_union_le _ _
      omega
    have hnot_sub : ¬ G.neighborFinset a ⊆ U.erase a ∪ Y' :=
      fun hsub ↦ (Finset.card_le_card hsub).not_gt hforb_lt
    obtain ⟨y, hy_nb, hy_not⟩ := Finset.not_subset.mp hnot_sub
    have hay : G.Adj a y := (G.mem_neighborFinset a y).mp hy_nb
    have hyU : y ∉ U := fun hy_in ↦
      hy_not (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hay.ne', hy_in⟩))
    have hyY' : y ∉ Y' := fun hy_in ↦ hy_not (Finset.mem_union_right _ hy_in)
    have haU : a ∈ U := hSU (Finset.mem_insert_self a S')
    have ha_not_verts : a ∉ edgeMatchingVerts M' := fun hav ↦ by
      rcases Finset.mem_union.mp (hverts' hav) with haS' | haY'
      · exact ha haS'
      · exact Finset.disjoint_left.mp hdisjY' haY' haU
    have hy_not_verts : y ∉ edgeMatchingVerts M' := fun hyv ↦ by
      rcases Finset.mem_union.mp (hverts' hyv) with hyS' | hyY'_in
      · exact hyU (hS'U hyS')
      · exact hyY' hyY'_in
    obtain ⟨hnotM', hM_ins⟩ :=
      isMatchingSet_insert_of_notMem_edgeMatchingVerts hM' hay ha_not_verts hy_not_verts
    refine ⟨insert y Y', insert s(a, y) M', Finset.disjoint_insert_left.mpr ⟨hyU, hdisjY'⟩,
      by rw [Finset.card_insert_of_notMem hyY', hcardY', hcard_ins],
      by rw [Finset.card_insert_of_notMem hnotM', hcardM', hcard_ins], hM_ins, fun v hv ↦ ?_⟩
    obtain ⟨e, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
    rcases Finset.mem_insert.mp he with rfl | heM'
    · rcases Sym2.mem_iff.mp hve with hva | hvy
      · rw [hva]
        exact Finset.mem_union_left _ (Finset.mem_insert_self a S')
      · rw [hvy]
        exact Finset.mem_union_right _ (Finset.mem_insert_self y Y')
    · rcases Finset.mem_union.mp (hverts' (mem_edgeMatchingVerts_iff.mpr ⟨e, heM', hve⟩)) with
        hvS' | hvY'
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hvS')
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hvY')

/-- Any finite simple graph `G` has at most `G.maxMatchingSize` vertices whose degree strictly
exceeds `2 * G.maxMatchingSize`. -/
theorem card_filter_two_mul_maxMatchingSize_lt_degree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(Finset.univ.filter fun v : V ↦ 2 * G.maxMatchingSize < G.degree v) ≤ G.maxMatchingSize := by
  classical
  by_contra! hgt
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  obtain ⟨_, M, -, -, hM_card, hM, -⟩ :=
    exists_greedy_matching_of_degree_gt (G := G) (U := S) S Subset.rfl fun x hx ↦ by
      have hx_deg : 2 * G.maxMatchingSize < G.degree x := (Finset.mem_filter.mp (hS_sub hx)).2
      have herase : #(S.erase x) = G.maxMatchingSize := by
        rw [Finset.card_erase_of_mem hx, hS_card]; omega
      omega
  have hle := hM.card_le_maxMatchingSize
  omega

/-- If `G.maxMatchingSize ≤ s`, then `G` contains at most `s` vertices of degree strictly exceeding
`2 * s`. -/
theorem card_filter_two_mul_lt_degree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : G.maxMatchingSize ≤ s) :
    #(Finset.univ.filter fun v : V ↦ 2 * s < G.degree v) ≤ s := by
  have hsub : (Finset.univ.filter fun v : V ↦ 2 * s < G.degree v) ⊆
      Finset.univ.filter fun v : V ↦ 2 * G.maxMatchingSize < G.degree v := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, by omega⟩
  exact (Finset.card_le_card hsub).trans
    ((card_filter_two_mul_maxMatchingSize_lt_degree_le G).trans hs)

/-- If `G.maxMatchingSize ≤ s`, `X : Finset V` has cardinality `s`, and every vertex in `X` has
degree strictly exceeding `2 * s`, then `(X : Set V)ᶜ` is an independent set in `G`. -/
theorem isIndepSet_compl_of_card_eq_of_two_mul_lt_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {s : ℕ} (hs : G.maxMatchingSize ≤ s) (hX : #X = s)
    (hdeg : ∀ x ∈ X, 2 * s < G.degree x) :
    G.IsIndepSet (X : Set V)ᶜ := by
  classical
  intro z₁ hz₁ z₂ hz₂ hne hadj
  have hz₁X : z₁ ∉ X := hz₁
  have hz₂X : z₂ ∉ X := hz₂
  let U : Finset V := X ∪ {z₁, z₂}
  have hdisj : Disjoint X ({z₁, z₂} : Finset V) := by
    rw [Finset.disjoint_right]
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw₂
    · exact hz₁X
    · rw [Finset.mem_singleton] at hw₂
      exact hw₂ ▸ hz₂X
  have hU_card : #U = s + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hX, Finset.card_pair hne]
  obtain ⟨Y, M, hdisjYU, -, hM_card, hM, hverts⟩ :=
    exists_greedy_matching_of_degree_gt (G := G) (U := U) X Finset.subset_union_left fun x hx ↦ by
      have hs_pos : 1 ≤ s := hX ▸ Finset.card_pos.mpr ⟨x, hx⟩
      have hxU : x ∈ U := Finset.mem_union_left _ hx
      have herase : #(U.erase x) = s + 1 := by
        rw [Finset.card_erase_of_mem hxU, hU_card]; omega
      have hdeg_x := hdeg x hx
      omega
  have hz₁_not : z₁ ∉ edgeMatchingVerts M := fun hz ↦ by
    rcases Finset.mem_union.mp (hverts hz) with hzX | hzY
    · exact hz₁X hzX
    · exact Finset.disjoint_left.mp hdisjYU hzY (Finset.mem_union_right _ (by simp))
  have hz₂_not : z₂ ∉ edgeMatchingVerts M := fun hz ↦ by
    rcases Finset.mem_union.mp (hverts hz) with hzX | hzY
    · exact hz₂X hzX
    · exact Finset.disjoint_left.mp hdisjYU hzY (Finset.mem_union_right _ (by simp))
  obtain ⟨hnotM, hM_ins⟩ :=
    isMatchingSet_insert_of_notMem_edgeMatchingVerts hM hadj hz₁_not hz₂_not
  have hle := hM_ins.card_le_maxMatchingSize
  rw [Finset.card_insert_of_notMem hnotM, hM_card, hX] at hle
  omega

end GreedyHighDegree

/-! ### 2. Vizing Bounded-Degree and Bounded-Matching Edge Bound -/

section VizingEdgeBound

variable {V : Type*}

/-- **Vizing bounded-degree matching bound**: any finite simple graph `G` whose vertex degrees are
all at most `d` satisfies `#G.edgeFinset ≤ (d + 1) * G.maxMatchingSize`, proved by partitioning
`G.edgeFinset` into `d + 1` matchings via Vizing's `(d + 1)`-edge-coloring theorem. -/
theorem card_edgeFinset_le_add_one_mul_maxMatchingSize [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) :
    #G.edgeFinset ≤ (d + 1) * G.maxMatchingSize := by
  classical
  obtain ⟨c⟩ := G.colorable_lineGraph_add_one_of_forall_degree_le d hdeg
  let col : {e // e ∈ G.edgeFinset} → Fin (d + 1) :=
    fun e ↦ c ⟨e.1, G.mem_edgeFinset.mp e.2⟩
  have hpart : #G.edgeFinset =
      ∑ i : Fin (d + 1), #(G.edgeFinset.attach.filter fun e ↦ col e = i) := by
    rw [← Finset.card_attach,
      Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ)
        (fun e _ ↦ Finset.mem_univ (col e))]
  rw [hpart]
  calc
    (∑ i : Fin (d + 1), #(G.edgeFinset.attach.filter fun e ↦ col e = i))
        ≤ ∑ _i : Fin (d + 1), G.maxMatchingSize := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let M : Finset (Sym2 V) :=
            (G.edgeFinset.attach.filter fun e ↦ col e = i).map
              ⟨Subtype.val, Subtype.val_injective⟩
          have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
            refine ⟨fun e he ↦ ?_,
              fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
            · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨a, -, rfl⟩
              exact G.mem_edgeFinset.mp a.2
            · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨a₁, ha₁, rfl⟩
              rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨a₂, ha₂, rfl⟩
              have hc₁ : c ⟨a₁.1, G.mem_edgeFinset.mp a₁.2⟩ = i := (Finset.mem_filter.mp ha₁).2
              have hc₂ : c ⟨a₂.1, G.mem_edgeFinset.mp a₂.2⟩ = i := (Finset.mem_filter.mp ha₂).2
              have hne_edge : (⟨a₁.1, G.mem_edgeFinset.mp a₁.2⟩ : G.edgeSet) ≠
                  ⟨a₂.1, G.mem_edgeFinset.mp a₂.2⟩ :=
                fun heq ↦ hne (congrArg (Subtype.val : G.edgeSet → Sym2 V) heq)
              have hadj : G.lineGraph.Adj ⟨a₁.1, G.mem_edgeFinset.mp a₁.2⟩
                  ⟨a₂.1, G.mem_edgeFinset.mp a₂.2⟩ :=
                lineGraph_adj_iff_exists.mpr ⟨hne_edge, v, hv₁, hv₂⟩
              exact c.valid hadj (hc₁.trans hc₂.symm)
          simpa [M] using hM.card_le_maxMatchingSize
    _ = (d + 1) * G.maxMatchingSize := by simp

/-- If every vertex of `G` has degree at most `d` and `G.maxMatchingSize ≤ s`, then
`#G.edgeFinset ≤ (d + 1) * s`. -/
theorem card_edgeFinset_le_add_one_mul_of_forall_degree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d s : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    (hmatch : G.maxMatchingSize ≤ s) :
    #G.edgeFinset ≤ (d + 1) * s :=
  (card_edgeFinset_le_add_one_mul_maxMatchingSize G hdeg).trans
    (Nat.mul_le_mul_left (d + 1) hmatch)

end VizingEdgeBound

/-! ### 3. Asymptotic Extremal Edge Count for Color-Critical Forbidden Subgraphs -/

section ColorCriticalExtension

variable {V : Type*}

/-- Every vertex in an induced subgraph `G.induce S` has degree at most its degree in `G`. -/
private lemma degree_induce_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : (S : Set V)) :
    (G.induce (S : Set V)).degree u ≤ G.degree u.1 := by
  classical
  let F := G.induce (S : Set V)
  rw [← F.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree u.1]
  have hsub : (F.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset u.1 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact (G.mem_neighborFinset u.1 w.1).mpr ((F.mem_neighborFinset u w).mp hw)
  simpa using Finset.card_le_card hsub

/-- Taking an induced subgraph does not increase `maxMatchingSize`. -/
private lemma maxMatchingSize_induce_le [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    (G.induce (S : Set V)).maxMatchingSize ≤ G.maxMatchingSize := by
  classical
  rw [maxMatchingSize_le_iff]
  intro M hM
  let emb : Sym2 (S : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let M' : Finset (Sym2 V) := M.map emb
  have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨a, ha, rfl⟩
      induction a using Sym2.ind with | _ x y =>
      exact hM.1 ha
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨a₂, ha₂, rfl⟩
      have hne_a : a₁ ≠ a₂ := fun h ↦ hne (congrArg emb h)
      obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hv₁
      obtain ⟨u₂, hu₂, hval⟩ := Sym2.mem_map.mp hv₂
      have hu_eq : u₁ = u₂ := Subtype.ext hval.symm
      exact Set.disjoint_left.mp (hM.2 ha₁ ha₂ hne_a) hu₁ (hu_eq ▸ hu₂)
  simpa [M'] using hM'.card_le_maxMatchingSize

/-- Edge-partition upper bound splitting `G.edgeFinset` into edges inside `Y = Finset.univ \ X` and
edges incident to `X`. -/
private lemma card_edgeFinset_le_induce_sdiff_add_mul [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    #G.edgeFinset ≤
      #(G.induce ((Finset.univ \ X : Finset V) : Set V)).edgeFinset + #X * Fintype.card V := by
  let Y : Finset V := Finset.univ \ X
  let emb : Sym2 (Y : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hcov : G.edgeFinset ⊆
      (G.induce (Y : Set V)).edgeFinset.map emb ∪ X.biUnion (fun x ↦ G.incidenceFinset x) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    by_cases huX : u ∈ X
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, huX, G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_left u v⟩⟩)
    · by_cases hvX : v ∈ X
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hvX,
            G.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_right u v⟩⟩)
      · have huY : u ∈ (Y : Set V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩
        have hvY : v ∈ (Y : Set V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
        refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(⟨u, huY⟩, ⟨v, hvY⟩), ?_, rfl⟩)
        exact (G.induce (Y : Set V)).mem_edgeFinset.mpr huv
  have hinc : #(X.biUnion fun x ↦ G.incidenceFinset x) ≤ #X * Fintype.card V := by
    calc
      #(X.biUnion fun x ↦ G.incidenceFinset x)
          ≤ ∑ x ∈ X, #(G.incidenceFinset x) := Finset.card_biUnion_le
      _ = ∑ x ∈ X, G.degree x :=
          Finset.sum_congr rfl fun x _ ↦ G.card_incidenceFinset_eq_degree x
      _ ≤ ∑ _x ∈ X, Fintype.card V :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [← G.card_neighborFinset_eq_degree x]
            exact Finset.card_le_univ _
      _ = #X * Fintype.card V := by simp
  calc
    #G.edgeFinset
        ≤ #((G.induce (Y : Set V)).edgeFinset.map emb ∪
            X.biUnion fun x ↦ G.incidenceFinset x) := Finset.card_le_card hcov
    _ ≤ #((G.induce (Y : Set V)).edgeFinset.map emb) +
          #(X.biUnion fun x ↦ G.incidenceFinset x) := Finset.card_union_le _ _
    _ = #(G.induce (Y : Set V)).edgeFinset +
          #(X.biUnion fun x ↦ G.incidenceFinset x) := by rw [Finset.card_map]
    _ ≤ #(G.induce (Y : Set V)).edgeFinset + #X * Fintype.card V :=
          Nat.add_le_add_left hinc _

/-- When `(X : Set V)ᶜ` is independent, every edge of `G` either lies in `G.induce (X ∪ Z)` or
joins `(Finset.univ \ X) \ Z` to `X`. -/
private lemma card_edgeFinset_le_induce_union_add_mul_of_isIndepSet_compl [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
    (hind : G.IsIndepSet (X : Set V)ᶜ) (Z : Finset V) :
    #G.edgeFinset ≤
      #(G.induce ((X ∪ Z : Finset V) : Set V)).edgeFinset +
        #X * #((Finset.univ \ X) \ Z) := by
  let U : Finset V := X ∪ Z
  let R : Finset V := (Finset.univ \ X) \ Z
  let emb : Sym2 (U : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hcov : G.edgeFinset ⊆
      (G.induce (U : Set V)).edgeFinset.map emb ∪ (X ×ˢ R).image (fun p ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(⟨u, huU⟩, ⟨v, hvU⟩), ?_, rfl⟩)
      exact (G.induce (U : Set V)).mem_edgeFinset.mpr huv
    · have hvX : v ∉ X := fun hv_in ↦ hvU (Finset.mem_union_left _ hv_in)
      have hvZ : v ∉ Z := fun hv_in ↦ hvU (Finset.mem_union_right _ hv_in)
      have hvR : v ∈ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩, hvZ⟩
      have huX : u ∈ X := by
        by_contra hu_notX
        exact hind hu_notX hvX huv.ne huv
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huX, hvR⟩, rfl⟩)
    · have huX : u ∉ X := fun hu_in ↦ huU (Finset.mem_union_left _ hu_in)
      have huZ : u ∉ Z := fun hu_in ↦ huU (Finset.mem_union_right _ hu_in)
      have huR : u ∈ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩, huZ⟩
      have hvX : v ∈ X := by
        by_contra hv_notX
        exact hind huX hv_notX huv.ne huv
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hvX, huR⟩, Sym2.eq_swap⟩)
    · have huX : u ∉ X := fun hu_in ↦ huU (Finset.mem_union_left _ hu_in)
      have hvX : v ∉ X := fun hv_in ↦ hvU (Finset.mem_union_left _ hv_in)
      exact False.elim (hind huX hvX huv.ne huv)
  have hprod : #((X ×ˢ R).image fun p ↦ s(p.1, p.2)) ≤ #X * #R :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  calc
    #G.edgeFinset
        ≤ #((G.induce (U : Set V)).edgeFinset.map emb ∪
            (X ×ˢ R).image fun p ↦ s(p.1, p.2)) := Finset.card_le_card hcov
    _ ≤ #((G.induce (U : Set V)).edgeFinset.map emb) +
          #((X ×ˢ R).image fun p ↦ s(p.1, p.2)) := Finset.card_union_le _ _
    _ = #(G.induce (U : Set V)).edgeFinset +
          #((X ×ˢ R).image fun p ↦ s(p.1, p.2)) := by rw [Finset.card_map]
    _ ≤ #(G.induce (U : Set V)).edgeFinset + #X * #R := Nat.add_le_add_left hprod _

/-- **Asymptotic edge-count upper bound for color-critical forbidden subgraphs**: if `H` is a finite
color-critical simple graph with chromatic number `k + 1` (`2 ≤ k`), there exists `s₀ : ℕ` such
that for every `s > s₀` and every finite vertex type `V` with `3 * s ^ 2 + s < Fintype.card V`, any
`H`-free graph `G : SimpleGraph V` with `G.maxMatchingSize ≤ s` satisfies
`#G.edgeFinset ≤ alonFranklEdgeCount (Fintype.card V) k s`. -/
theorem exists_card_edgeFinset_le_alonFranklEdgeCount
    {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsColorCritical) (hk : 2 ≤ k)
    (hχ : H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ s₀ : ℕ, ∀ {s : ℕ}, s₀ < s →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        3 * s ^ 2 + s < Fintype.card V → H.Free G → G.maxMatchingSize ≤ s →
        #G.edgeFinset ≤ alonFranklEdgeCount (Fintype.card V) k s := by
  obtain ⟨N₀, hSim⟩ := hH.exists_card_edgeFinset_le_turanGraph (by omega) hχ
  refine ⟨N₀, fun {s} hs {V} _ G _ hn hfree hmatch ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hs_pos : 1 ≤ s := by omega
  have hs_le_sq : s ≤ s ^ 2 := by nlinarith
  have hs_le_n : s ≤ n := by omega
  let X : Finset V := Finset.univ.filter fun v : V ↦ 2 * s < G.degree v
  have hX_le : #X ≤ s := card_filter_two_mul_lt_degree_le G hmatch
  rcases lt_or_eq_of_le hX_le with hX_lt | hX_eq
  · let Y : Finset V := Finset.univ \ X
    have hdegY : ∀ u : (Y : Set V), (G.induce (Y : Set V)).degree u ≤ 2 * s := fun u ↦ by
      have hu_notX : u.1 ∉ X := (Finset.mem_sdiff.mp u.2).2
      have hdeg_u : G.degree u.1 ≤ 2 * s := by
        simpa [X] using hu_notX
      exact (degree_induce_le G Y u).trans hdeg_u
    have hmatchY : (G.induce (Y : Set V)).maxMatchingSize ≤ s :=
      (maxMatchingSize_induce_le G Y).trans hmatch
    have hY_edges : #(G.induce (Y : Set V)).edgeFinset ≤ (2 * s + 1) * s :=
      card_edgeFinset_le_add_one_mul_of_forall_degree_le (G.induce (Y : Set V)) hdegY hmatchY
    have hG_split : #G.edgeFinset ≤ (2 * s + 1) * s + #X * n :=
      (card_edgeFinset_le_induce_sdiff_add_mul G X).trans
        (Nat.add_le_add_right hY_edges (#X * n))
    have hstrict : (2 * s + 1) * s + #X * n < s * (n - s) := by
      have hX_mul : #X * n ≤ (s - 1) * n := Nat.mul_le_mul_right n (by omega)
      have h2s : (2 * s + 1) * s = 2 * s ^ 2 + s := by ring
      have hsn : (s - 1) * n + n = s * n := by
        calc
          (s - 1) * n + n = ((s - 1) + 1) * n := by ring
          _ = s * n := by rw [Nat.sub_add_cancel hs_pos]
      have hsub : s * (n - s) + s ^ 2 = s * n := by
        calc
          s * (n - s) + s ^ 2 = s * (n - s) + s * s := by ring
          _ = s * (n - s + s) := (Nat.mul_add s (n - s) s).symm
          _ = s * n := by rw [Nat.sub_add_cancel hs_le_n]
      omega
    rw [alonFranklEdgeCount_eq_turan_add hk hs_le_n]
    omega
  · have hind : G.IsIndepSet (X : Set V)ᶜ :=
      isIndepSet_compl_of_card_eq_of_two_mul_lt_degree hmatch hX_eq fun x hx ↦
        (Finset.mem_filter.mp hx).2
    let Y : Finset V := Finset.univ \ X
    have hY_card : #Y = n - s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ X),
        Finset.card_univ, hX_eq]
    set m : ℕ := s / (k - 1)
    have hm_le_s : m ≤ s := Nat.div_le_self s (k - 1)
    have hm_le_Y : m ≤ #Y := by omega
    obtain ⟨Z, hZY, hZ_card⟩ := Finset.exists_subset_card_eq hm_le_Y
    have hdisjXZ : Disjoint X Z :=
      Finset.disjoint_right.mpr fun z hz ↦ (Finset.mem_sdiff.mp (hZY hz)).2
    let U : Finset V := X ∪ Z
    have hU_card : Fintype.card (U : Set V) = s + m := by
      change Fintype.card U = s + m
      rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisjXZ, hX_eq, hZ_card]
    have hfreeU : H.Free (G.induce (U : Set V)) :=
      fun hcont ↦ hfree (hcont.trans ⟨Copy.induce G (U : Set V)⟩)
    have hU_edges : #(G.induce (U : Set V)).edgeFinset ≤ #(turanGraph (s + m) k).edgeFinset := by
      have hsimU := (hSim (G.induce (U : Set V)) (by rw [hU_card]; omega) hfreeU).1
      rwa [hU_card] at hsimU
    have hR_card : #(Y \ Z) = n - s - m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZY, hY_card, hZ_card]
    have hG_bound := card_edgeFinset_le_induce_union_add_mul_of_isIndepSet_compl hind Z
    change #G.edgeFinset ≤ #(G.induce (U : Set V)).edgeFinset + #X * #(Y \ Z) at hG_bound
    rw [hX_eq, hR_card] at hG_bound
    have hsn_m : s + m ≤ n := by omega
    rw [alonFranklEdgeCount_eq_turan_add_sub hk hsn_m]
    exact hG_bound.trans (Nat.add_le_add_right hU_edges (s * (n - s - m)))

/-- **Universe-polymorphic color-critical Turán-matching theorem (explicit quadratic threshold)**:
for every finite color-critical graph `H` of chromatic number `k + 1` (`2 ≤ k`), there exists
`s₀ : ℕ` such that for all `s > s₀` and every finite vertex type `V` with
`3 * s ^ 2 + s < Fintype.card V`, the maximum number of edges among `H`-free graphs on `V` with
`maxMatchingSize ≤ s` is `alonFranklEdgeCount (Fintype.card V) k s`. -/
theorem exists_isGreatest_ncard_edgeSet_of_three_mul_sq_add_lt
    {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsColorCritical) (hk : 2 ≤ k)
    (hχ : H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ s₀ : ℕ, ∀ {s : ℕ}, s₀ < s →
      ∀ {V : Type*} [Fintype V], 3 * s ^ 2 + s < Fintype.card V →
        IsGreatest
          (Set.image (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
            {G | H.Free G ∧ G.maxMatchingSize ≤ s})
          (alonFranklEdgeCount (Fintype.card V) k s) := by
  obtain ⟨s₀, hub⟩ := exists_card_edgeFinset_le_alonFranklEdgeCount hH hk hχ
  refine ⟨s₀, fun {s} hs {V} _ hn ↦ ⟨?_, ?_⟩⟩
  · classical
    set n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G₀ : SimpleGraph V := (alonFranklGraph n k s).map e.symm.toEmbedding
    let φ : alonFranklGraph n k s ≃g G₀ := Iso.map e.symm (alonFranklGraph n k s)
    have hχ_lt : (k : ℕ∞) < H.chromaticNumber := by
      rw [hχ]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
    have hfree₀ : H.Free (alonFranklGraph n k s) :=
      free_alonFranklGraph_of_chromaticNumber n s (by omega) hχ_lt
    refine ⟨G₀, ⟨fun hcont ↦ hfree₀ (hcont.trans ⟨φ.symm.toCopy⟩), ?_⟩, ?_⟩
    · rw [← maxMatchingSize_congr φ]
      exact maxMatchingSize_alonFranklGraph_le n k s
    · dsimp only
      rw [ncard_edgeSet_eq_card_edgeFinset G₀, ← φ.card_edgeFinset_eq, ← alonFranklEdgeCount_def]
  · rintro _ ⟨G, ⟨hfree, hmatch⟩, rfl⟩
    classical
    dsimp only
    rw [ncard_edgeSet_eq_card_edgeFinset G]
    exact hub hs G hn hfree hmatch

/-- **Alon–Frankl Color-Critical Extension**: for every finite color-critical simple graph `H` of
chromatic number `k + 1` (`2 ≤ k`), there exist `s₀ : ℕ` (depending on `H`) and `n₀ : ℕ → ℕ`
(depending only on `s`) such that whenever `s₀ < s` and `n₀ s < n`, the maximum number of edges
among `H`-free graphs on `Fin n` with `maxMatchingSize ≤ s` is `alonFranklEdgeCount n k s`. -/
theorem exists_isGreatest_ncard_edgeSet_free_and_maxMatchingSize_le
    {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsColorCritical) (hk : 2 ≤ k)
    (hχ : H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ s₀ : ℕ, ∃ n₀ : ℕ → ℕ, ∀ ⦃s : ℕ⦄, s₀ < s → ∀ ⦃n : ℕ⦄, n₀ s < n →
      IsGreatest
        (Set.image (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard)
          {G | H.Free G ∧ G.maxMatchingSize ≤ s})
        (alonFranklEdgeCount n k s) := by
  obtain ⟨s₀, hgreat⟩ := exists_isGreatest_ncard_edgeSet_of_three_mul_sq_add_lt hH hk hχ
  refine ⟨s₀, fun s ↦ 3 * s ^ 2 + s, fun s hs n hn ↦ ?_⟩
  simpa [Fintype.card_fin] using hgreat hs (V := Fin n) (by simpa [Fintype.card_fin] using hn)

end ColorCriticalExtension

/-! ### 4. Concrete `[Nontrivial]` Odd-Cycle and Vizing Tightness Witnesses -/

section Witnesses

/-- **Odd-cycle Turán-matching theorem (`cycleGraph (2 * m + 3)`)**: for every `m : ℕ`, there exist
`s₀ : ℕ` and `n₀ : ℕ → ℕ` such that for all `s > s₀` and `n > n₀ s`, the maximum number of edges of
a `C_{2m + 3}`-free graph on `Fin n` with matching number at most `s` is
`alonFranklEdgeCount n 2 s`. -/
theorem exists_isGreatest_ncard_edgeSet_free_cycleGraph_odd_and_maxMatchingSize_le (m : ℕ) :
    ∃ s₀ : ℕ, ∃ n₀ : ℕ → ℕ, ∀ ⦃s : ℕ⦄, s₀ < s → ∀ ⦃n : ℕ⦄, n₀ s < n →
      IsGreatest
        (Set.image (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard)
          {G | (cycleGraph (2 * m + 3)).Free G ∧ G.maxMatchingSize ≤ s})
        (alonFranklEdgeCount n 2 s) :=
  exists_isGreatest_ncard_edgeSet_free_and_maxMatchingSize_le
    (isColorCritical_cycleGraph_odd m) le_rfl
    (chromaticNumber_cycleGraph_of_odd (2 * m + 3) (by omega) ⟨m + 1, by omega⟩)

/-- **Pentagon (`C₅`) Turán-matching witness**: `cycleGraph 5` is a `[Nontrivial]` non-clique
color-critical graph of chromatic number `3 = 2 + 1`, and for all `s > s₀` and `n > n₀ s` the
maximum number of edges of a `C₅`-free graph on `Fin n` with matching number at most `s` is
`alonFranklEdgeCount n 2 s` (`s * (n - s)`). -/
theorem exists_isGreatest_ncard_edgeSet_free_cycleGraph_five_and_maxMatchingSize_le :
    ∃ s₀ : ℕ, ∃ n₀ : ℕ → ℕ, ∀ ⦃s : ℕ⦄, s₀ < s → ∀ ⦃n : ℕ⦄, n₀ s < n →
      IsGreatest
        (Set.image (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard)
          {G | (cycleGraph 5).Free G ∧ G.maxMatchingSize ≤ s})
        (alonFranklEdgeCount n 2 s) :=
  exists_isGreatest_ncard_edgeSet_free_cycleGraph_odd_and_maxMatchingSize_le 1

/-- **Tightness witness for the Vizing matching bound on `K₃` (`Fin 3`)**: every vertex of
`⊤ : SimpleGraph (Fin 3)` has degree `2`, its matching number is `1`, and its `3` edges attain
`(2 + 1) * 1 = 3` with equality. -/
theorem vizing_matching_bound_tight_top_fin3 :
    (∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 2) ∧
      (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 ∧
      #(⊤ : SimpleGraph (Fin 3)).edgeFinset = (2 + 1) * 1 := by
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 2 := by decide
  have hle : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize ≤ 1 :=
    maxMatchingSize_le_of_card_le (s := 1) (by simp)
  have hge : 1 ≤ (⊤ : SimpleGraph (Fin 3)).maxMatchingSize := by
    let M : Finset (Sym2 (Fin 3)) := {s(0, 1)}
    have hM : (⊤ : SimpleGraph (Fin 3)).IsMatchingSet (M : Set (Sym2 (Fin 3))) :=
      ⟨fun e he ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at he
        subst he
        decide,
       fun e₁ he₁ e₂ he₂ hne ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at he₁ he₂
        exact False.elim (hne (he₁.trans he₂.symm))⟩
    simpa [M] using hM.card_le_maxMatchingSize
  exact ⟨hdeg, le_antisymm hle hge, by decide⟩

end Witnesses

end Papers.arxiv_2210_15076
