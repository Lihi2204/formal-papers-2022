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
public import PaperLib.Combinatorics.SimpleGraph.DiracLongCycle

/-!
# Optimal Lollipops, Dirac's Long Cycle Theorem, and Sharpness Benchmarks

This module specializes the paper-independent lollipop extremality theory and Dirac's 1952 long
cycle theorem from `PaperLib.Combinatorics.SimpleGraph.DiracLongCycle` to the setting of
Kostochka, Luo, and McCourt (`arXiv:2212.06897v2`, `diracnote4.tex`:
Section 2.2, lines 211–264, Figure 3 `\label{lollipop}` lines 220–225, and Section 1, Theorem 4
`\label{dirt}` lines 109–111), and establishes two five-vertex sharpness benchmarks together with a
joint non-vacuity witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06897.exists_not_betterThan_lollipop`: existence of a lexicographically
  optimal lollipop (`Lollipop.BetterThan`, `diracnote4.tex`, Section 2.2, lines 216–225, Figure 3
  `\label{lollipop}`) in every finite `2`-vertex-connected simple graph.
* `Papers.arxiv_2212_06897.dirac_exists_isCycle_min_card_two_mul_le_length`,
  `Papers.arxiv_2212_06897.dirac_exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard`,
  `Papers.arxiv_2212_06897.dirac_exists_isCycle_min_card_two_mul_minDegree_le_length`,
  `Papers.arxiv_2212_06897.dirac_exists_isCycle_min_natCard_two_mul_le_length`: Dirac's long
  cycle theorem (`arXiv:2212.06897v2`, `diracnote4.tex`, Theorem 4 `\label{dirt}`, lines 109–111,
  and Section 2.2, lines 211–264).
* `Papers.arxiv_2212_06897.isVertexConnected_two_completeBipartiteGraph_fin_two_three`,
  `Papers.arxiv_2212_06897.minDegree_completeBipartiteGraph_fin_two_three`,
  `Papers.arxiv_2212_06897.length_eq_four_of_isCycle_completeBipartiteGraph_fin_two_three`,
  `Papers.arxiv_2212_06897.length_le_four_of_isCycle_completeBipartiteGraph_fin_two_three`,
  `Papers.arxiv_2212_06897.exists_isCycle_length_eq_four_completeBipartiteGraph_fin_two_three`:
  non-Hamiltonian sharpness benchmark on `K_{2,3}`.
* `Papers.arxiv_2212_06897.connected_bowtieFiveGraph`,
  `Papers.arxiv_2212_06897.minDegree_bowtieFiveGraph`,
  `Papers.arxiv_2212_06897.isCutVertex_bowtieFiveGraph_zero`,
  `Papers.arxiv_2212_06897.not_isVertexConnected_two_bowtieFiveGraph`,
  `Papers.arxiv_2212_06897.length_eq_three_of_isCycle_bowtieFiveGraph`: cut-vertex sharpness
  benchmark on `bowtieFiveGraph` showing `2`-vertex-connectivity is indispensable.
* `Papers.arxiv_2212_06897.nonvacuity_dirac_and_lollipop`: joint non-vacuity, optimal lollipop
  existence, and lollipop comparison witness on `completeBipartiteGraph (Fin 2) (Fin 3)`.
-/

public section

namespace Papers.arxiv_2212_06897

open SimpleGraph
open scoped List

/-! ### Optimal lollipops and Dirac's long cycle theorem -/

/-- Every `2`-vertex-connected simple graph on a finite vertex type admits a lexicographically
optimal lollipop (`arXiv:2212.06897v2`, Section 2.2, Figure 3 `\label{lollipop}`,
`diracnote4.tex:220-225`). -/
theorem exists_not_betterThan_lollipop {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) :
    ∃ L : Lollipop G, ∀ L' : Lollipop G, ¬Lollipop.BetterThan L' L :=
  hG.exists_not_betterThan_lollipop

/-- **Dirac's long cycle theorem (`minDegree` threshold form, Theorem 4 `\label{dirt}`).** Any
finite `2`-vertex-connected simple graph `G` with `k ≤ G.minDegree` contains a cycle of length at
least `min (Fintype.card V) (2 * k)`. Note that `k ≤ G.minDegree` in a `2`-vertex-connected finite
graph automatically ensures `k < Fintype.card V` and strictly generalizes `n > k ≥ 2` (for `k < 2`,
every cycle has length at least `3 ≥ 2 * k`). -/
theorem dirac_exists_isCycle_min_card_two_mul_le_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexConnected 2) {k : ℕ}
    (hk : k ≤ G.minDegree) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ min (Fintype.card V) (2 * k) ≤ C.length :=
  hG.exists_isCycle_min_card_two_mul_le_length hk

/-- **Dirac's long cycle theorem (`ncard` form).** Any finite `2`-vertex-connected simple graph
`G` in which every vertex has at least `k` neighbors contains a cycle of length at least
`min (Fintype.card V) (2 * k)`. -/
theorem dirac_exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {k : ℕ}
    (hdeg : ∀ v : V, k ≤ (G.neighborSet v).ncard) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ min (Fintype.card V) (2 * k) ≤ C.length :=
  hG.exists_isCycle_min_card_two_mul_le_length_of_forall_le_ncard hdeg

/-- **Dirac's long cycle theorem (parameter-free `minDegree` form).** Every finite
`2`-vertex-connected simple graph `G` contains a cycle of length at least
`min (Fintype.card V) (2 * G.minDegree)`. -/
theorem dirac_exists_isCycle_min_card_two_mul_minDegree_le_length
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexConnected 2) :
    ∃ (u : V) (C : G.Walk u u),
      C.IsCycle ∧ min (Fintype.card V) (2 * G.minDegree) ≤ C.length :=
  hG.exists_isCycle_min_card_two_mul_minDegree_le_length

/-- **Dirac's long cycle theorem (`Nat.card` form).** Any `2`-vertex-connected simple graph `G`
on a finite vertex type `V` in which every vertex has at least `k` neighbors contains a cycle of
length at least `min (Nat.card V) (2 * k)`. -/
theorem dirac_exists_isCycle_min_natCard_two_mul_le_length
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {k : ℕ}
    (hdeg : ∀ v : V, k ≤ (G.neighborSet v).ncard) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ min (Nat.card V) (2 * k) ≤ C.length :=
  hG.exists_isCycle_min_natCard_two_mul_le_length hdeg

/-! ### Sharpness benchmarks and joint non-vacuity witness -/

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 3)` (`K_{2,3}`) is
`2`-vertex-connected. -/
theorem isVertexConnected_two_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsVertexConnected 2 := by
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  refine isVertexConnected_iff.mpr ⟨by rw [ENat.card_eq_coe_fintype_card]; decide, fun s hs ↦ ?_⟩
  have hs1 : s.encard ≤ 1 := Order.le_of_lt_add_one hs
  have ha : ∃ a : Fin 2, (Sum.inl a : Fin 2 ⊕ Fin 3) ∉ s := by
    by_contra! hall
    have heq := Set.encard_le_one_iff.mp hs1 _ _ (hall 0) (hall 1)
    exact (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1) heq
  have hb : ∃ b : Fin 3, (Sum.inr b : Fin 2 ⊕ Fin 3) ∉ s := by
    by_contra! hall
    have heq := Set.encard_le_one_iff.mp hs1 _ _ (hall 0) (hall 1)
    exact (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inr 1) heq
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hreach_a : ∀ u : ↑(sᶜ : Set (Fin 2 ⊕ Fin 3)), (K.induce sᶜ).Reachable ⟨Sum.inl a, ha⟩ u := by
    rintro ⟨x | y, hu⟩
    · obtain rfl | hne := eq_or_ne x a
      · exact .rfl
      · have h₁ : (K.induce sᶜ).Adj ⟨Sum.inl a, ha⟩ ⟨Sum.inr b, hb⟩ := by simp [K]
        have h₂ : (K.induce sᶜ).Adj ⟨Sum.inr b, hb⟩ ⟨Sum.inl x, hu⟩ := by simp [K]
        exact h₁.reachable.trans h₂.reachable
    · have h₁ : (K.induce sᶜ).Adj ⟨Sum.inl a, ha⟩ ⟨Sum.inr y, hu⟩ := by simp [K]
      exact h₁.reachable
  exact fun u v ↦ (hreach_a u).symm.trans (hreach_a v)

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 3)` has minimum degree `2`. -/
theorem minDegree_completeBipartiteGraph_fin_two_three :
    let _ := Classical.decRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
    (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree = 2 := by
  let _ := Classical.decRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  have hdeg_inl : ∀ a : Fin 2, K.degree (Sum.inl a) = 3 := fun a ↦ by
    have h : K.neighborFinset (Sum.inl a) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y) <;> simp [K, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ b : Fin 3, K.degree (Sum.inr b) = 2 := fun b ↦ by
    have h : K.neighborFinset (Sum.inr b) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y) <;> simp [K, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine le_antisymm ?_ (K.le_minDegree_of_forall_le_degree 2 ?_)
  · have h := K.minDegree_le_degree (Sum.inr 0)
    rw [hdeg_inr 0] at h
    exact h
  · rintro (a | b)
    · rw [hdeg_inl a]
      decide
    · rw [hdeg_inr b]

/-- Every cycle in `completeBipartiteGraph (Fin 2) (Fin 3)` has length exactly `4`. -/
theorem length_eq_four_of_isCycle_completeBipartiteGraph_fin_two_three
    {u : Fin 2 ⊕ Fin 3} {C : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk u u} (hC : C.IsCycle) :
    C.length = 4 := by
  have h3 : 3 ≤ C.length := hC.three_le_length
  have h5 : C.length ≤ 5 := by
    have hle : C.support.tail.length ≤ Fintype.card (Fin 2 ⊕ Fin 3) :=
      hC.support_nodup.length_le_card
    have hcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
    simpa [hcard] using hle
  obtain ⟨m, hm⟩ : Even C.length :=
    ((CompleteBipartiteGraph.bicoloring (Fin 2) (Fin 3)).even_length_iff_congr C).mpr Iff.rfl
  omega

/-- Every cycle in `completeBipartiteGraph (Fin 2) (Fin 3)` has length at most `4` (in particular,
`K_{2,3}` is non-Hamiltonian despite being `2`-vertex-connected of order `5` and minimum degree
`2`). -/
theorem length_le_four_of_isCycle_completeBipartiteGraph_fin_two_three
    {u : Fin 2 ⊕ Fin 3} {C : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk u u} (hC : C.IsCycle) :
    C.length ≤ 4 :=
  (length_eq_four_of_isCycle_completeBipartiteGraph_fin_two_three hC).le

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin 3)` contains a cycle of
length `4 = min 5 (2 * 2)`, witnessing tightness of the `min (Fintype.card V) (2 * k)` bound. -/
theorem exists_isCycle_length_eq_four_completeBipartiteGraph_fin_two_three :
    ∃ (u : Fin 2 ⊕ Fin 3) (C : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk u u),
      C.IsCycle ∧ C.length = 4 := by
  classical
  obtain ⟨u, C, hC, -⟩ :=
    isVertexConnected_two_completeBipartiteGraph_fin_two_three
      |>.exists_isCycle_min_card_two_mul_minDegree_le_length
  exact ⟨u, C, hC, length_eq_four_of_isCycle_completeBipartiteGraph_fin_two_three hC⟩

/-- The bowtie graph `bowtieFiveGraph` is connected. -/
theorem connected_bowtieFiveGraph : bowtieFiveGraph.Connected := by
  have h0 : ∀ v : Fin 5, bowtieFiveGraph.Reachable 0 v := fun v ↦ by
    obtain rfl | hne := eq_or_ne v 0
    · exact .rfl
    · have hadj : bowtieFiveGraph.Adj 0 v := by
        rw [bowtieFiveGraph_adj]
        fin_cases v <;> simp_all
      exact hadj.reachable
  exact (connected_iff _).mpr ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨0⟩⟩

/-- The bowtie graph `bowtieFiveGraph` has minimum degree `2`. -/
theorem minDegree_bowtieFiveGraph [DecidableRel bowtieFiveGraph.Adj] :
    bowtieFiveGraph.minDegree = 2 := by
  have hdeg : ∀ v : Fin 5, 2 ≤ bowtieFiveGraph.degree v ∧ (v ≠ 0 → bowtieFiveGraph.degree v = 2) :=
    fun v ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : bowtieFiveGraph.neighborFinset v =
          Finset.univ.filter fun w : Fin 5 ↦ v ≠ w ∧
            ((v ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ w ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
             (v ∈ ({0, 3, 4} : Finset (Fin 5)) ∧ w ∈ ({0, 3, 4} : Finset (Fin 5)))) := by
        ext w
        simp only [mem_neighborFinset, bowtieFiveGraph_adj, Finset.mem_filter, Finset.mem_univ,
          true_and]
      rw [hset]
      fin_cases v <;> decide
  refine le_antisymm ?_
    (bowtieFiveGraph.le_minDegree_of_forall_le_degree 2 fun v ↦ (hdeg v).1)
  calc bowtieFiveGraph.minDegree ≤ bowtieFiveGraph.degree 1 := bowtieFiveGraph.minDegree_le_degree 1
    _ = 2 := (hdeg 1).2 (by decide)

private lemma zero_mem_support_of_walk_bowtieFiveGraph {a b : Fin 5}
    (ha : a ∈ ({1, 2} : Finset (Fin 5))) (hb : b ∈ ({3, 4} : Finset (Fin 5)))
    (p : bowtieFiveGraph.Walk a b) : (0 : Fin 5) ∈ p.support := by
  induction p with
  | @nil u => exfalso; fin_cases u <;> simp_all
  | @cons u v _ hadj q ih =>
    obtain rfl | hv0 := eq_or_ne v 0
    · exact List.mem_cons_of_mem _ q.start_mem_support
    · have hvL : v ∈ ({1, 2} : Finset (Fin 5)) := by
        rw [bowtieFiveGraph_adj] at hadj
        fin_cases u <;> fin_cases v <;> simp_all
      exact List.mem_cons_of_mem _ (ih hvL hb)

/-- Vertex `0` is a cut-vertex of `bowtieFiveGraph`. -/
theorem isCutVertex_bowtieFiveGraph_zero : bowtieFiveGraph.IsCutVertex 0 :=
  isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨1, 3, by decide, by decide, connected_bowtieFiveGraph.preconnected 1 3,
      zero_mem_support_of_walk_bowtieFiveGraph (by decide) (by decide)⟩

/-- The bowtie graph `bowtieFiveGraph` is not `2`-vertex-connected. -/
theorem not_isVertexConnected_two_bowtieFiveGraph : ¬bowtieFiveGraph.IsVertexConnected 2 :=
  fun h ↦ (isVertexConnected_two_iff.mp h).2.2 0 isCutVertex_bowtieFiveGraph_zero

/-- Every cycle in `bowtieFiveGraph` has length `3 < min 5 (2 * 2) = 4`, showing that
`2`-vertex-connectivity cannot be weakened to connectedness in Dirac's long cycle theorem. -/
theorem length_eq_three_of_isCycle_bowtieFiveGraph {u : Fin 5} {C : bowtieFiveGraph.Walk u u}
    (hC : C.IsCycle) : C.length = 3 := by
  have h3 : 3 ≤ C.length := hC.three_le_length
  have hside : (∀ x ∈ C.support, x ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
      (∀ x ∈ C.support, x ∈ ({0, 3, 4} : Finset (Fin 5))) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨a, haC, haNotL⟩, ⟨b, hbC, hbNotR⟩⟩ := hnot
    have haR : a ∈ ({3, 4} : Finset (Fin 5)) := by fin_cases a <;> simp_all
    have hbL : b ∈ ({1, 2} : Finset (Fin 5)) := by fin_cases b <;> simp_all
    have ha0 : a ≠ 0 := by fin_cases a <;> simp_all
    have hb0 : b ≠ 0 := by fin_cases b <;> simp_all
    let s₀ : Set C.toSubgraph.verts := {z : C.toSubgraph.verts | z.1 = 0}
    have hs₀ : s₀.encard < 2 := by
      refine (Set.encard_le_one_iff.mpr fun z₁ z₂ h₁ h₂ ↦ ?_).trans_lt (by decide)
      exact Subtype.ext ((Set.mem_ofPred_eq.mp h₁).trans (Set.mem_ofPred_eq.mp h₂).symm)
    obtain ⟨p, hp0⟩ := isVertexReachable_iff_exists_walk.mp
      (hC.isVertexConnected_two_toSubgraph.isVertexReachable
        ⟨b, C.mem_verts_toSubgraph.mpr hbC⟩ ⟨a, C.mem_verts_toSubgraph.mpr haC⟩)
      hs₀ (by simpa [s₀] using hb0) (by simpa [s₀] using ha0)
    let q := p.map C.toSubgraph.hom
    have h0_mem : (0 : Fin 5) ∈ q.support :=
      zero_mem_support_of_walk_bowtieFiveGraph (by simpa using hbL) (by simpa using haR) q
    rw [Walk.support_map, List.mem_map] at h0_mem
    obtain ⟨z, hz, hz0⟩ := h0_mem
    exact hp0 z hz hz0
  have hle : C.length ≤ 3 := by
    have hcard : C.support.tail.toFinset.card = C.length := by
      rw [List.toFinset_card_of_nodup hC.support_nodup, List.length_tail,
        Walk.length_support, Nat.add_sub_cancel]
    rw [← hcard]
    rcases hside with hL | hR
    · refine (Finset.card_le_card fun x hx ↦ hL x ?_).trans (by decide)
      exact List.mem_of_mem_tail (List.mem_toFinset.mp hx)
    · refine (Finset.card_le_card fun x hx ↦ hR x ?_).trans (by decide)
      exact List.mem_of_mem_tail (List.mem_toFinset.mp hx)
  omega

/-- Joint non-vacuity and lollipop-comparison witness on `completeBipartiteGraph (Fin 2) (Fin 3)`:
instantiates `dirac_exists_isCycle_min_card_two_mul_le_length` with `k = 2`, invokes
`exists_not_betterThan_lollipop`, and constructs two explicit nontrivial lollipops `L₀` (`4`-cycle
with `0`-edge stem) and `L₁` (`4`-cycle with `1`-edge stem) satisfying `L₁.BetterThan L₀`. -/
theorem nonvacuity_dirac_and_lollipop :
    let K := completeBipartiteGraph (Fin 2) (Fin 3)
    (∃ (u : Fin 2 ⊕ Fin 3) (C : K.Walk u u),
      C.IsCycle ∧ min (Fintype.card (Fin 2 ⊕ Fin 3)) (2 * 2) ≤ C.length) ∧
    (∃ L₀ L₁ : Lollipop K,
      L₀.cycle.length = 4 ∧ L₀.stem.length = 0 ∧
      L₁.cycle.length = 4 ∧ L₁.stem.length = 1 ∧
      Lollipop.BetterThan L₁ L₀) ∧
    (∃ Lopt : Lollipop K, ∀ L' : Lollipop K, ¬Lollipop.BetterThan L' Lopt) := by
  classical
  dsimp only
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  let v₀ : Fin 2 ⊕ Fin 3 := Sum.inl 0
  let w₀ : Fin 2 ⊕ Fin 3 := Sum.inr 0
  let v₁ : Fin 2 ⊕ Fin 3 := Sum.inl 1
  let w₁ : Fin 2 ⊕ Fin 3 := Sum.inr 1
  let w₂ : Fin 2 ⊕ Fin 3 := Sum.inr 2
  let C₄ : K.Walk v₀ v₀ :=
    Walk.cons (v := w₀) (by simp [K, v₀, w₀]) <|
      Walk.cons (v := v₁) (by simp [K, w₀, v₁]) <|
        Walk.cons (v := w₁) (by simp [K, v₁, w₁]) <|
          Walk.cons (v := v₀) (by simp [K, w₁, v₀]) .nil
  have hC₄ : C₄.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    refine ⟨?_, by simp [C₄]⟩
    simp [C₄, v₀, w₀, v₁, w₁]
  let S₁ : K.Walk v₀ w₂ := Walk.cons (by simp [K, v₀, w₂]) .nil
  have hS₁ : S₁.IsPath := by
    rw [Walk.isPath_def]
    simp [S₁, v₀, w₂]
  have hinter : ∀ ⦃x : Fin 2 ⊕ Fin 3⦄, x ∈ C₄.support → x ∈ S₁.support → x = v₀ := by
    intro x hxC hxS
    simp only [C₄, S₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, v₀, w₀, v₁, w₁, w₂] at hxC hxS
    rcases hxS with rfl | rfl
    · rfl
    · simp at hxC
  let L₀ : Lollipop K :=
    ⟨v₀, v₀, C₄, .nil, hC₄, .nil, fun _ _ hx ↦ List.mem_singleton.mp hx⟩
  let L₁ : Lollipop K := ⟨v₀, w₂, C₄, S₁, hC₄, hS₁, hinter⟩
  have hdirac := dirac_exists_isCycle_min_card_two_mul_le_length
    isVertexConnected_two_completeBipartiteGraph_fin_two_three (k := 2)
    minDegree_completeBipartiteGraph_fin_two_three.ge
  have hopt := exists_not_betterThan_lollipop
    isVertexConnected_two_completeBipartiteGraph_fin_two_three
  refine ⟨hdirac, ⟨L₀, L₁, by simp [L₀, C₄], rfl, by simp [L₁, C₄], rfl, ?_⟩, hopt⟩
  exact Lollipop.betterThan_def.mpr (.inr ⟨rfl, by simp [L₀, L₁, S₁]⟩)

end Papers.arxiv_2212_06897
