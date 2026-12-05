module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Reduction
public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# ETH Hardness of `k`-Median and `k`-Means (Section 4)

Formalizes Section 4 (`main.tex:800-891`) of Fomin, Golovach, Inamdar, Purohit, and Saurabh,
*Exact Exponential Algorithms for Clustering Problems* (`arXiv:2208.06847`):

* **Proposition 1 (`proposition:EthlowerboundforDom`, `main.tex:814-816`, Lokshtanov et al. 2011)**:
  Linear-size polynomial-time reduction `threeSATToDomSet` from `3`-SAT to `DominatingSet`
  (`Cslib.Complexity.DominatingSet`), proving both the unconditional subexponential-time transfer
  and `ETH → ¬DecidableInSubexpTime DominatingSet encDominatingSet domSetNumVertices`.
* **Observation 1 (`obs:domset-metric`, `main.tex:833-838`)**:
  Shortest-path metric properties `edist_self`, `edist_eq_one_iff`, `two_le_edist_iff` on any
  `SimpleGraph`, together with the finite shortest-path metric properties on connected graphs and
  the `{0, 1, 2}`-capped shortest-path metric (`domMetric`) on arbitrary (possibly disconnected)
  graphs.
* **Theorem 2 (`thm:k-median-eth`, `main.tex:823-825`)**:
  Vertex-preserving polynomial-time reduction `domSetToKMedian` from `DominatingSet` to
  `MetricKMedian` (and simultaneously `KMedian`, `MetricKMeans`, `KMeans`), proving both the
  unconditional subexponential-time transfers and the conditional ETH lower bounds.
  All proofs proceed directly through the reductions without using `CountingNativeEndpoint.not_ETH`.
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib.Complexity Cslib.Logic.PL Finset SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Proposition 1: Linear-Size Reduction from 3-SAT to Dominating Set (`main.tex:814-816`) -/

/-- Number of distinct declared vertices in a `DominatingSetInstance`. -/
@[expose] def domSetNumVertices (x : DominatingSetInstance) : ℕ :=
  x.graph.distinctVertices.length

/-- Variable-triangle gadget vertices for a list of variables `vs`: `4v` (true), `4v + 1` (false),
and `4v + 2` (guard) for each `v ∈ vs`. -/
@[expose] def satDomVarVerts (vs : List ℕ) : List ℕ :=
  vs.flatMap fun v ↦ [4 * v, 4 * v + 1, 4 * v + 2]

/-- Clause vertices `4j + 3` for `j ∈ 0 .. φ.length - 1`. -/
@[expose] def satDomClauseVerts (φ : CNF ℕ) : List ℕ :=
  (List.range φ.length).map fun j ↦ 4 * j + 3

/-- Variable-triangle edges connecting `4v`, `4v + 1`, and `4v + 2` for each `v ∈ vs`. -/
@[expose] def satDomVarEdges (vs : List ℕ) : List (ℕ × ℕ) :=
  vs.flatMap fun v ↦ [(4 * v, 4 * v + 1), (4 * v, 4 * v + 2), (4 * v + 1, 4 * v + 2)]

/-- Literal vertex for `(v, b)`: `4v` if `b = true`, `4v + 1` if `b = false`. -/
@[expose] def litVertex (l : Literal ℕ) : ℕ :=
  if l.2 then 4 * l.1 else 4 * l.1 + 1

/-- Clause-literal incidence edges connecting clause vertex `4j + 3` to `litVertex l` for each
literal `l` in clause `j`. -/
@[expose] def satDomClauseEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range φ.length).flatMap fun j ↦
    (φ.getD j []).map fun l ↦ (4 * j + 3, litVertex l)

/-- Linear-size polynomial-time reduction from `3`-SAT to `DominatingSet`: creates a 3-vertex
triangle `(4v, 4v+1, 4v+2)` for each distinct variable `v` and one vertex `4j+3` per clause,
with target dominating-set size equal to the number of distinct variables. -/
@[expose] def threeSATToDomSet (φ : CNF ℕ) : DominatingSetInstance :=
  let vs := φ.distinctVars
  ⟨⟨satDomVarVerts vs ++ satDomClauseVerts φ, satDomVarEdges vs ++ satDomClauseEdges φ⟩,
    vs.length⟩

private theorem mem_satDomVarVerts {vs : List ℕ} {w : ℕ} :
    w ∈ satDomVarVerts vs ↔ ∃ v ∈ vs, w = 4 * v ∨ w = 4 * v + 1 ∨ w = 4 * v + 2 := by
  simp only [satDomVarVerts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem mem_satDomClauseVerts {φ : CNF ℕ} {w : ℕ} :
    w ∈ satDomClauseVerts φ ↔ ∃ j < φ.length, 4 * j + 3 = w := by
  simp only [satDomClauseVerts, List.mem_map, List.mem_range]

private theorem mem_satDomVarEdges {vs : List ℕ} {a b : ℕ} :
    (a, b) ∈ satDomVarEdges vs ↔
      ∃ v ∈ vs, (a = 4 * v ∧ b = 4 * v + 1) ∨ (a = 4 * v ∧ b = 4 * v + 2) ∨
        (a = 4 * v + 1 ∧ b = 4 * v + 2) := by
  simp only [satDomVarEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]

private theorem mem_satDomClauseEdges {φ : CNF ℕ} {a b : ℕ} :
    (a, b) ∈ satDomClauseEdges φ ↔
      ∃ j < φ.length, ∃ l ∈ φ.getD j [], a = 4 * j + 3 ∧ b = litVertex l := by
  simp only [satDomClauseEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, l, hl, rfl, rfl⟩; exact ⟨j, hj, l, hl, rfl, rfl⟩
  · rintro ⟨j, hj, l, hl, rfl, rfl⟩; exact ⟨j, hj, l, hl, rfl, rfl⟩

private theorem mem_distinctVars_of_mem_clause {φ : CNF ℕ} {j : ℕ} (hj : j < φ.length)
    {l : Literal ℕ} (hl : l ∈ φ.getD j []) : l.1 ∈ φ.distinctVars := by
  rw [CNF.mem_distinctVars, CNF.mem_vars]
  rw [List.getD_eq_getElem _ _ hj] at hl
  exact ⟨φ[j], List.getElem_mem hj, l.2, hl⟩

private theorem satDom_adj_guard_iff {φ : CNF ℕ} {v s : ℕ} (hv : v ∈ φ.distinctVars) :
    (threeSATToDomSet φ).graph.toSimpleGraph.Adj (4 * v + 2) s ↔
      s = 4 * v ∨ s = 4 * v + 1 := by
  rw [Graph.toSimpleGraph_adj]
  simp only [threeSATToDomSet, List.mem_append, mem_satDomVarEdges, mem_satDomClauseEdges]
  constructor
  · rintro ⟨-, (⟨u, _, h⟩ | ⟨j, _, l, _, ha, _⟩) | (⟨u, _, h⟩ | ⟨j, _, l, _, _, hb⟩)⟩
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · omega
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · left; omega
      · right; omega
    · unfold litVertex at hb
      split_ifs at hb <;> omega
  · rintro (rfl | rfl)
    · exact ⟨by omega, Or.inr (Or.inl ⟨v, hv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩
    · exact ⟨by omega, Or.inr (Or.inl ⟨v, hv, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)⟩

private theorem satDom_adj_clause_iff {φ : CNF ℕ} {j s : ℕ} (hj : j < φ.length) :
    (threeSATToDomSet φ).graph.toSimpleGraph.Adj (4 * j + 3) s ↔
      ∃ l ∈ φ.getD j [], s = litVertex l := by
  rw [Graph.toSimpleGraph_adj]
  simp only [threeSATToDomSet, List.mem_append, mem_satDomVarEdges, mem_satDomClauseEdges]
  constructor
  · rintro ⟨-, (⟨u, _, h⟩ | ⟨j', hj', l, hl, ha, hb⟩) | (⟨u, _, h⟩ | ⟨j', _, l, _, _, hb⟩)⟩
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · have : j' = j := by omega
      subst this
      exact ⟨l, hl, hb⟩
    · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · unfold litVertex at hb; split_ifs at hb <;> omega
  · rintro ⟨l, hl, rfl⟩
    refine ⟨?_, Or.inl (Or.inr ⟨j, hj, l, hl, rfl, rfl⟩)⟩
    unfold litVertex
    split_ifs <;> omega

/-- Correctness of the linear-size reduction `threeSATToDomSet`: `threeSATToDomSet φ` has a
dominating set of size `φ.distinctVars.length` iff `φ` is satisfiable. -/
theorem threeSATToDomSet_mem_iff (φ : CNF ℕ) :
    threeSATToDomSet φ ∈ DominatingSet ↔ φ ∈ SAT := by
  classical
  set G := (threeSATToDomSet φ).graph
  set vs := φ.distinctVars
  have hmem_iff : threeSATToDomSet φ ∈ DominatingSet ↔
      ∃ S : Finset ℕ, (∀ w ∈ S, w ∈ G.vertices) ∧
        (∀ w ∈ G.vertices, w ∈ S ∨ ∃ s ∈ S, G.toSimpleGraph.Adj w s) ∧ S.card = vs.length :=
    mem_DominatingSet_iff
  rw [hmem_iff, mem_SAT, CNF.Satisfiable]
  constructor
  · rintro ⟨S, -, hdom, hScard⟩
    -- Each variable triangle `T v = {4v, 4v+1, 4v+2}` must intersect `S`.
    let T (v : ℕ) : Finset ℕ := {4 * v, 4 * v + 1, 4 * v + 2}
    have hTdisj : (vs.toFinset : Set ℕ).PairwiseDisjoint (fun v ↦ S ∩ T v) := by
      intro v₁ _ v₂ _ hne
      change Disjoint (S ∩ T v₁) (S ∩ T v₂)
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hw1 := (Finset.mem_inter.mp h1).2
      have hw2 := (Finset.mem_inter.mp h2).2
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h <;> omega
    have hTge1 : ∀ v ∈ vs.toFinset, 1 ≤ (S ∩ T v).card := fun v hv ↦ by
      have hv' : v ∈ vs := List.mem_toFinset.mp hv
      have hgv : 4 * v + 2 ∈ G.vertices := by
        simp only [G, threeSATToDomSet, List.mem_append, mem_satDomVarVerts]
        exact Or.inl ⟨v, hv', Or.inr (Or.inr rfl)⟩
      rcases hdom (4 * v + 2) hgv with h2S | ⟨s, hsS, hadj⟩
      · exact Finset.card_pos.mpr ⟨4 * v + 2, Finset.mem_inter.mpr ⟨h2S, by simp [T]⟩⟩
      · rcases (satDom_adj_guard_iff hv').mp hadj with rfl | rfl
        · exact Finset.card_pos.mpr ⟨4 * v, Finset.mem_inter.mpr ⟨hsS, by simp [T]⟩⟩
        · exact Finset.card_pos.mpr ⟨4 * v + 1, Finset.mem_inter.mpr ⟨hsS, by simp [T]⟩⟩
    have hbi_sub : vs.toFinset.biUnion (fun v ↦ S ∩ T v) ⊆ S :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
    have hvs_card : vs.toFinset.card = vs.length :=
      List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)
    have hsum_le : ∑ v ∈ vs.toFinset, (S ∩ T v).card ≤ vs.toFinset.card := by
      rw [← Finset.card_biUnion hTdisj, hvs_card, ← hScard]
      exact Finset.card_le_card hbi_sub
    have hTeq1 : ∀ v ∈ vs.toFinset, (S ∩ T v).card = 1 := fun v hv ↦ by
      by_contra hne
      have hge2 : 2 ≤ (S ∩ T v).card := by have := hTge1 v hv; omega
      have hsplit := Finset.add_sum_erase vs.toFinset (fun u ↦ (S ∩ T u).card) hv
      have hrest : (vs.toFinset.erase v).card ≤
          ∑ u ∈ vs.toFinset.erase v, (S ∩ T u).card := by
        simpa using Finset.sum_le_sum fun u hu ↦ hTge1 u (Finset.mem_of_mem_erase hu)
      have her := Finset.card_erase_add_one hv
      omega
    have hbi_eq : vs.toFinset.biUnion (fun v ↦ S ∩ T v) = S := by
      refine Finset.eq_of_subset_of_card_le hbi_sub ?_
      rw [Finset.card_biUnion hTdisj, hScard, ← hvs_card]
      simpa using Finset.sum_le_sum fun v hv ↦ hTge1 v hv
    -- Define the satisfying assignment `σ v := decide (4 * v ∈ S)`.
    let σ : ℕ → Bool := fun v ↦ decide (4 * v ∈ S)
    refine ⟨σ, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hcj_mem : 4 * j + 3 ∈ G.vertices := by
      simp only [G, threeSATToDomSet, List.mem_append, mem_satDomClauseVerts]
      exact Or.inr ⟨j, hj, rfl⟩
    have hcj_notS : 4 * j + 3 ∉ S := by
      intro hmem
      rw [← hbi_eq, Finset.mem_biUnion] at hmem
      obtain ⟨v, -, hv⟩ := hmem
      have hvT := (Finset.mem_inter.mp hv).2
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with h | h | h <;> omega
    obtain ⟨s, hsS, hadj⟩ := (hdom (4 * j + 3) hcj_mem).resolve_left hcj_notS
    obtain ⟨l, hl, rfl⟩ := (satDom_adj_clause_iff hj).mp hadj
    rw [List.getD_eq_getElem _ _ hj] at hl
    rw [Clause.eval_eq_true_iff]
    refine ⟨l, hl, ?_⟩
    cases hb : l.2 with
    | true =>
      have h4 : 4 * l.1 ∈ S := by simpa only [litVertex, hb, ↓reduceIte] using hsS
      simp only [σ, h4, decide_true]
    | false =>
      have h41 : 4 * l.1 + 1 ∈ S := by
        simpa only [litVertex, hb, Bool.false_eq_true, ↓reduceIte] using hsS
      have hl_var : l.1 ∈ vs.toFinset := List.mem_toFinset.mpr
        (mem_distinctVars_of_mem_clause hj (by rwa [List.getD_eq_getElem _ _ hj]))
      have hnot4 : 4 * l.1 ∉ S := by
        intro h4
        have h1 : 4 * l.1 ∈ S ∩ T l.1 := Finset.mem_inter.mpr ⟨h4, by simp [T]⟩
        have h2 : 4 * l.1 + 1 ∈ S ∩ T l.1 := Finset.mem_inter.mpr ⟨h41, by simp [T]⟩
        have heq := Finset.card_le_one.mp (hTeq1 l.1 hl_var).le (4 * l.1) h1 (4 * l.1 + 1) h2
        omega
      simp only [σ, hnot4, decide_false]
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    let chooseV (v : ℕ) : ℕ := if σ v then 4 * v else 4 * v + 1
    let S : Finset ℕ := vs.toFinset.image chooseV
    have hinj : Function.Injective chooseV := fun v₁ v₂ h ↦ by
      dsimp only [chooseV] at h
      split_ifs at h <;> omega
    refine ⟨S, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hv' : v ∈ vs := List.mem_toFinset.mp hv
      simp only [G, threeSATToDomSet, List.mem_append, mem_satDomVarVerts]
      left
      refine ⟨v, hv', ?_⟩
      dsimp only [chooseV]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro w hw
      simp only [G, threeSATToDomSet, List.mem_append, mem_satDomVarVerts,
        mem_satDomClauseVerts] at hw
      rcases hw with ⟨v, hv, rfl | rfl | rfl⟩ | ⟨j, hj, rfl⟩
      · by_cases hsv : σ v = true
        · left
          exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, by simp [chooseV, hsv]⟩
        · right
          refine ⟨4 * v + 1, Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, by
            simp [chooseV, hsv]⟩, ?_⟩
          rw [Graph.toSimpleGraph_adj]
          exact ⟨by omega, Or.inl (List.mem_append_left _ (mem_satDomVarEdges.mpr
            ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩))⟩
      · by_cases hsv : σ v = true
        · right
          refine ⟨4 * v, Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, by
            simp [chooseV, hsv]⟩, ?_⟩
          rw [Graph.toSimpleGraph_adj]
          exact ⟨by omega, Or.inr (List.mem_append_left _ (mem_satDomVarEdges.mpr
            ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩))⟩
        · left
          exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, by simp [chooseV, hsv]⟩
      · right
        refine ⟨chooseV v, Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩, ?_⟩
        rw [satDom_adj_guard_iff hv]
        dsimp only [chooseV]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · right
        have hc : Clause.eval σ φ[j] = true := hσ φ[j] (List.getElem_mem hj)
        obtain ⟨l, hl, hleval⟩ := (Clause.eval_eq_true_iff σ φ[j]).mp hc
        have hl' : l ∈ φ.getD j [] := by rwa [List.getD_eq_getElem _ _ hj]
        have hlv : l.1 ∈ vs := mem_distinctVars_of_mem_clause hj hl'
        have hlit : litVertex l = chooseV l.1 := by
          dsimp only [litVertex, chooseV]
          rw [hleval]
        refine ⟨litVertex l, Finset.mem_image.mpr ⟨l.1, List.mem_toFinset.mpr hlv, hlit.symm⟩, ?_⟩
        exact (satDom_adj_clause_iff hj).mpr ⟨l, hl', rfl⟩
    · rw [Finset.card_image_of_injective _ hinj,
        List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]

/-- Linear vertex-count bound for `threeSATToDomSet` on `3`-CNF formulas: at most `10 * m`
distinct vertices. -/
theorem domSetNumVertices_threeSATToDomSet_le {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    domSetNumVertices (threeSATToDomSet φ) ≤ 10 * φ.length := by
  have hvars_le : φ.distinctVars.length ≤ 3 * φ.length := by
    have h1 : φ.distinctVars.length ≤ φ.vars.length := by
      calc φ.distinctVars.length
          = φ.distinctVars.toFinset.card :=
              (List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)).symm
        _ ≤ φ.vars.toFinset.card := Finset.card_le_card fun v hv ↦
            List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
        _ ≤ φ.vars.length := List.toFinset_card_le _
    have h2 : φ.vars.length ≤ 3 * φ.length := by
      have hsum : φ.vars.length = (φ.map List.length).sum := by
        unfold CNF.vars
        simp [List.length_flatten, Function.comp_def]
      rw [hsum]
      clear h1 hsum
      induction φ with
      | nil => simp
      | cons c cs ih =>
        have hc : c.length ≤ 3 := h3 c (List.mem_cons_self ..)
        have hcs : ∀ c' ∈ cs, c'.length ≤ 3 := fun c' hc' ↦ h3 c' (List.mem_cons_of_mem _ hc')
        have := ih hcs
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    exact h1.trans h2
  have hlen : (threeSATToDomSet φ).graph.vertices.length =
      3 * φ.distinctVars.length + φ.length := by
    simp only [threeSATToDomSet, satDomVarVerts, satDomClauseVerts, List.length_append,
      List.length_flatMap, List.length_map, List.length_range]
    have h3m : (φ.distinctVars.map fun v ↦ ([4 * v, 4 * v + 1, 4 * v + 2] : List ℕ).length).sum =
        3 * φ.distinctVars.length := by
      simp [List.map_const', List.sum_replicate, mul_comm]
    rw [h3m]
  calc domSetNumVertices (threeSATToDomSet φ)
      = (threeSATToDomSet φ).graph.vertices.toFinset.card :=
          Graph.length_distinctVertices _
    _ ≤ (threeSATToDomSet φ).graph.vertices.length := List.toFinset_card_le _
    _ = 3 * φ.distinctVars.length + φ.length := hlen
    _ ≤ 10 * φ.length := by omega

private theorem computableInPolyTime_satDomVarVerts :
    ComputableInPolyTime satDomVarVerts (encList encNat) (encList encNat) := by
  unfold satDomVarVerts
  fun_prop

private theorem computableInPolyTime_satDomClauseVerts :
    ComputableInPolyTime satDomClauseVerts encCNF (encList encNat) := by
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length (by fun_prop)
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.length) encCNF
      (encList encUnary) :=
    ComputableInPolyTime.unary_range' hlen
  have hmap : ComputableInPolyTime (fun l : List ℕ ↦ l.map fun j ↦ 4 * j + 3)
      (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (const 4) ComputableInPolyTime.unary_to_binary)
        (const 3))
  exact (hmap.comp hrange).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_satDomVarEdges :
    ComputableInPolyTime satDomVarEdges (encList encNat) (encList (encPair encNat encNat)) := by
  unfold satDomVarEdges
  fun_prop

private theorem computableInPolyTime_litVertex :
    ComputableInPolyTime litVertex (encPair encNat encBool) encNat := by
  unfold litVertex
  fun_prop

private theorem computableInPolyTime_satDomClauseEdges :
    ComputableInPolyTime satDomClauseEdges encCNF (encList (encPair encNat encNat)) := by
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length (by fun_prop)
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.length) encCNF
      (encList encUnary) :=
    ComputableInPolyTime.unary_range' hlen
  have hstep : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ (p.1.getD p.2 []).map fun l ↦ (4 * p.2 + 3, litVertex l))
      (encPair encCNF encUnary) (encList (encPair encNat encNat)) := by
    have hclause : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.getD p.2 [])
        (encPair encCNF encUnary) (encList (encPair encNat encBool)) := by
      fun_prop
    refine ComputableInPolyTime.mapWithInput hclause ?_
    have hfst : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × Literal ℕ ↦ 4 * q.1.2 + 3)
        (encPair (encPair encCNF encUnary) (encPair encNat encBool)) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (const 4)
          (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
        (const 3)
    have hsnd : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × Literal ℕ ↦ litVertex q.2)
        (encPair (encPair encCNF encUnary) (encPair encNat encBool)) encNat :=
      computableInPolyTime_litVertex.comp (ComputableInPolyTime.snd _ _)
    exact hfst.prod hsnd
  exact (ComputableInPolyTime.flatMapWithInput hrange hstep).of_enc_eq fun _ ↦ rfl

/-- The reduction `threeSATToDomSet` is polynomial-time computable. -/
theorem computableInPolyTime_threeSATToDomSet :
    ComputableInPolyTime threeSATToDomSet encCNF encDominatingSet := by
  have hvs := SAT.computableInPolyTime_distinctVars
  have hV : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ satDomVarVerts φ.distinctVars ++ satDomClauseVerts φ)
      encCNF (encList encNat) :=
    ComputableInPolyTime.listAppend'
      (computableInPolyTime_satDomVarVerts.comp hvs)
      computableInPolyTime_satDomClauseVerts
  have hE : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ satDomVarEdges φ.distinctVars ++ satDomClauseEdges φ)
      encCNF (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend'
      (computableInPolyTime_satDomVarEdges.comp hvs)
      computableInPolyTime_satDomClauseEdges
  have hk : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp hvs)
  exact encDominatingSet_mk_polyTime (encGraph_mk_polyTime hV hE) hk

/-- **Proposition 1 (`proposition:EthlowerboundforDom`, `main.tex:814-816`, Lokshtanov et al.
2011)**: Assuming ETH, `DominatingSet` cannot be decided in subexponential time `2^{o(n)}`, where
`n` is the number of distinct vertices of the input graph. -/
theorem dominatingSet_not_subexp_of_ETH (hETH : ETH) :
    ¬ DecidableInSubexpTime DominatingSet encDominatingSet domSetNumVertices :=
  hETH.not_decidableInSubexpTime_of_reduction computableInPolyTime_threeSATToDomSet
    (fun φ _ ↦ threeSATToDomSet_mem_iff φ) (k := 10)
    (fun _ h3 ↦ (domSetNumVertices_threeSATToDomSet_le h3).trans (Nat.le_add_right _ _))

/-! ### Observation 1: Shortest-Path Metric Properties (`main.tex:833-838`) -/

/-- **Observation 1 (`obs:domset-metric`, `main.tex:833-838`)** for the extended shortest-path
distance `G.edist` on any simple graph `G`:
* `G.edist u u = 0` for all `u`,
* for distinct `u ≠ v`, `G.edist u v = 1 ↔ G.Adj u v` and `2 ≤ G.edist u v ↔ ¬ G.Adj u v`. -/
theorem obs_domset_edist {V : Type*} (G : SimpleGraph V) :
    (∀ u : V, G.edist u u = 0) ∧
      (∀ u v : V, u ≠ v → (G.edist u v = 1 ↔ G.Adj u v) ∧
        (2 ≤ G.edist u v ↔ ¬ G.Adj u v)) := by
  refine ⟨fun u ↦ G.edist_self, fun u v hne ↦ ⟨SimpleGraph.edist_eq_one_iff_adj, ?_⟩⟩
  constructor
  · intro h2 hadj
    have h1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1] at h2
    exact absurd h2 (by decide)
  · intro hnadj
    cases h : G.edist u v with
    | top => exact le_top
    | coe m =>
      have hm0 : m ≠ 0 :=
        fun h0 ↦ hne (SimpleGraph.edist_eq_zero_iff.mp (h.trans (by simp [h0])))
      have hm1 : m ≠ 1 :=
        fun h1 ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp (h.trans (by simp [h1])))
      exact_mod_cast (by omega : 2 ≤ m)

/-- **Observation 1 (`obs:domset-metric`, `main.tex:833-838`)** for the finite shortest-path
metric `G.dist` on any connected simple graph `G`. -/
theorem obs_domset_dist_connected {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) :
    (∀ u : V, G.dist u u = 0) ∧
      (∀ u v : V, u ≠ v → (G.dist u v = 1 ↔ G.Adj u v) ∧
        (2 ≤ G.dist u v ↔ ¬ G.Adj u v)) := by
  refine ⟨fun u ↦ G.dist_self, fun u v hne ↦ ?_⟩
  have hreach : G.Reachable u v := hconn u v
  have hed : (G.dist u v : ℕ∞) = G.edist u v := hreach.coe_dist_eq_edist
  have hobs := (obs_domset_edist G).2 u v hne
  constructor
  · rw [← hobs.1, ← hed]
    exact_mod_cast Iff.rfl
  · rw [← hobs.2, ← hed]
    exact_mod_cast Iff.rfl

/-- The `{0, 1, 2}`-capped shortest-path distance matrix of an encoded graph `G` on its distinct
vertices (`0` on diagonal, `1` on edges, `2` on non-adjacent distinct pairs). Equals
`min (G.edist u v) 2` on all graphs (connected or disconnected), defines a genuine finite metric,
and satisfies Observation 1 verbatim. -/
@[expose] def domMetricMatrix (G : Graph) : List (List ℕ) :=
  let vs := G.distinctVertices
  vs.map fun u ↦ vs.map fun v ↦
    if u = v then 0 else if G.adjBool u v then 1 else 2

/-- Entry formula for `domMetricMatrix G`. -/
theorem matDist_domMetricMatrix (G : Graph) {i j : ℕ}
    (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length) :
    matDist (domMetricMatrix G) i j =
      if i = j then 0
      else if G.adjBool G.distinctVertices[i] G.distinctVertices[j] then 1 else 2 := by
  rw [matDist_eq_getD]; unfold domMetricMatrix
  dsimp only
  have hi' : i < (G.distinctVertices.map fun u ↦ G.distinctVertices.map fun v ↦
      if u = v then 0 else if G.adjBool u v = true then 1 else 2).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
  have hj' : j < (G.distinctVertices.map fun v ↦
      if G.distinctVertices[i] = v then 0
      else if G.adjBool G.distinctVertices[i] v = true then 1 else 2).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
  have hnd := G.nodup_distinctVertices
  have heq : (G.distinctVertices[i] = G.distinctVertices[j]) ↔ i = j :=
    hnd.getElem_inj_iff
  by_cases hij : i = j
  · subst hij; simp
  · have hne : G.distinctVertices[i] ≠ G.distinctVertices[j] := fun h ↦ hij (heq.mp h)
    simp only [hij, hne, ↓reduceIte]

/-- `domMetricMatrix G` is a genuine finite metric (`IsMetricDist`) for every graph `G`. -/
theorem isMetricDist_domMetricMatrix (G : Graph) : IsMetricDist (domMetricMatrix G) := by
  have hlen : (domMetricMatrix G).length = G.distinctVertices.length := by
    simp [domMetricMatrix]
  rw [isMetricDist_iff, isValidDist_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro row hrow
    simp only [domMetricMatrix, List.mem_map] at hrow
    obtain ⟨u, -, rfl⟩ := hrow
    simp [hlen]
  · intro i hi
    rw [hlen] at hi
    rw [matDist_domMetricMatrix G hi hi]
    simp
  · intro i hi j hj
    rw [hlen] at hi hj
    rw [matDist_domMetricMatrix G hi hj, matDist_domMetricMatrix G hj hi]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hsym : G.adjBool G.distinctVertices[i] G.distinctVertices[j] =
          G.adjBool G.distinctVertices[j] G.distinctVertices[i] := by
        rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
        exact G.toSimpleGraph.adj_comm _ _
      simp only [hij, hji, ↓reduceIte, hsym]
  · intro i hi j hj hne
    rw [hlen] at hi hj
    rw [matDist_domMetricMatrix G hi hj]
    simp only [hne, ↓reduceIte]
    split_ifs <;> omega
  · intro i hi j hj l hl
    rw [hlen] at hi hj hl
    rw [matDist_domMetricMatrix G hi hl, matDist_domMetricMatrix G hi hj,
      matDist_domMetricMatrix G hj hl]
    by_cases hil : i = l
    · subst hil; simp
    · by_cases hij : i = j
      · subst hij; simp
      · by_cases hjl : j = l
        · subst hjl; simp
        · simp only [hil, hij, hjl, ↓reduceIte]
          split_ifs <;> omega

/-! ### Theorem 2: ETH Hardness of `k`-Median and `k`-Means (`main.tex:823-891`) -/

/-- Vertex-preserving polynomial-time reduction from `DominatingSet` to `MetricKMedian` (and
`MetricKMeans`): maps `(G, k)` with `1 ≤ k ≤ n` to `(domMetricMatrix G, k, n - k)`, and edge
cases to fixed `≤ 2`-point metric YES/NO instances (`main.tex:828-891`). -/
@[expose] def domSetToKMedian (x : DominatingSetInstance) : KMedianInstance :=
  let n := x.graph.distinctVertices.length
  if 1 ≤ x.bound ∧ x.bound ≤ n then
    ⟨domMetricMatrix x.graph, x.bound, n - x.bound⟩
  else if n = 0 ∧ x.bound = 0 then
    ⟨[[0]], 1, 0⟩
  else
    ⟨[[0, 2], [2, 0]], 1, 0⟩

/-- `domSetToKMedian x` always has a genuine finite metric distance matrix. -/
theorem isMetricDist_domSetToKMedian (x : DominatingSetInstance) :
    IsMetricDist (domSetToKMedian x).dist := by
  unfold domSetToKMedian
  dsimp only
  split_ifs
  · exact isMetricDist_domMetricMatrix x.graph
  · rw [← isMetricDistBool_eq_true_iff]; decide
  · rw [← isMetricDistBool_eq_true_iff]; decide

/-- Point count of `domSetToKMedian x` is at most `domSetNumVertices x + 2` (and equals
`domSetNumVertices x` whenever `1 ≤ x.bound ≤ n`). -/
theorem numPoints_domSetToKMedian_le (x : DominatingSetInstance) :
    (domSetToKMedian x).numPoints ≤ domSetNumVertices x + 2 := by
  rw [KMedianInstance.numPoints_eq]; unfold domSetToKMedian domSetNumVertices
  dsimp only
  split_ifs
  · simp [domMetricMatrix]
  · simp
  · simp

/-- Core equivalence (`main.tex:840-844`) parameterized by any `f : ℕ → ℕ` with `f 0 = 0`,
`f 1 = 1`, and `f 2 ≥ 2` (covering both `k`-median `f = id` and `k`-means `f = (·^2)`). -/
private theorem domSet_iff_clustering_cost {G : Graph} {k : ℕ}
    (hkn : k ≤ G.distinctVertices.length)
    (f : ℕ → ℕ) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf2 : 2 ≤ f 2) :
    (⟨G, k⟩ : DominatingSetInstance) ∈ DominatingSet ↔
      ∃ cl : KClustering (Fin (domMetricMatrix G).length) k,
        cl.cost (fun i j ↦ f (matDist (domMetricMatrix G) i j)) ≤
          G.distinctVertices.length - k := by
  classical
  have hlen : (domMetricMatrix G).length = G.distinctVertices.length := by
    simp [domMetricMatrix]
  set n := G.distinctVertices.length
  rw [mem_DominatingSet_iff]
  constructor
  · rintro ⟨S, hSV, hSdom, hScard⟩
    -- Map `S` into `Fin (domMetricMatrix G).length` via `G.distinctVertices`.
    let idxOf (i : Fin (domMetricMatrix G).length) : ℕ :=
      G.distinctVertices[i.1]'(lt_of_lt_of_eq i.2 hlen)
    let C : Finset (Fin (domMetricMatrix G).length) :=
      Finset.univ.filter fun i ↦ idxOf i ∈ S
    have hCcard : C.card = k := by
      rw [← hScard]
      refine Finset.card_bij (fun i _ ↦ idxOf i) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.mp h)
      · intro v hv
        have hv' : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr (hSV v hv)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
        exact ⟨⟨i, lt_of_lt_of_eq hi hlen.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hassign_ex : ∀ i : Fin (domMetricMatrix G).length,
        ∃ c ∈ C, (i = c ∨ G.toSimpleGraph.Adj (idxOf i) (idxOf c)) := by
      intro i
      have hiV : idxOf i ∈ G.vertices :=
        Graph.mem_distinctVertices.mp (List.getElem_mem (lt_of_lt_of_eq i.2 hlen))
      rcases hSdom (idxOf i) hiV with hmem | ⟨s, hsS, hadj⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, Or.inl rfl⟩
      · have hsV : s ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr (hSV s hsS)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hsV
        exact ⟨⟨j, lt_of_lt_of_eq hj hlen.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsS⟩,
          Or.inr hadj⟩
    let assign : Fin (domMetricMatrix G).length → Fin (domMetricMatrix G).length := fun i ↦
      if i ∈ C then i else (hassign_ex i).choose
    let cl : KClustering (Fin (domMetricMatrix G).length) k :=
      ⟨C, hCcard, assign, fun i ↦ by
        dsimp only [assign]
        split_ifs with hi
        · exact hi
        · exact (hassign_ex i).choose_spec.1,
        fun c hc ↦ by simp [assign, hc]⟩
    refine ⟨cl, ?_⟩
    rw [KClustering.cost_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
    have hC0 : ∑ i ∈ Finset.univ.filter (· ∈ C),
        f (matDist (domMetricMatrix G) (cl.assign i) i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hiC : i ∈ C := (Finset.mem_filter.mp hi).2
        have hass : cl.assign i = i := cl.assign_center i hiC
        rw [hass, matDist_domMetricMatrix G (lt_of_lt_of_eq i.2 hlen) (lt_of_lt_of_eq i.2 hlen)]
        simp [hf0]
    have hnotC : ∑ i ∈ Finset.univ.filter (· ∉ C),
        f (matDist (domMetricMatrix G) (cl.assign i) i) ≤ n - k := by
      have hterm : ∀ i ∈ Finset.univ.filter (· ∉ C),
          f (matDist (domMetricMatrix G) (cl.assign i) i) = 1 := by
        intro i hi
        have hiC : i ∉ C := (Finset.mem_filter.mp hi).2
        have hass : cl.assign i = (hassign_ex i).choose := by simp [cl, assign, hiC]
        have hspec := (hassign_ex i).choose_spec
        have hne : cl.assign i ≠ i := fun h ↦ hiC (h ▸ hass ▸ hspec.1)
        have hadj : G.toSimpleGraph.Adj (idxOf (cl.assign i)) (idxOf i) := by
          rw [hass]
          exact (hspec.2.resolve_left (fun h ↦ hiC (h ▸ hspec.1))).symm
        have hadjB : G.adjBool (idxOf (cl.assign i)) (idxOf i) = true :=
          (Graph.adjBool_eq_true_iff G _ _).mpr hadj
        rw [matDist_domMetricMatrix G (lt_of_lt_of_eq (cl.assign i).2 hlen)
          (lt_of_lt_of_eq i.2 hlen)]
        have hne' : (cl.assign i).1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
        simp only [hne', ↓reduceIte]
        change f (if G.adjBool (idxOf (cl.assign i)) (idxOf i) = true then 1 else 2) = 1
        rw [hadjB]
        simp [hf1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      have hsum_f := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ C)
      have hCin : (Finset.univ.filter (· ∈ C)).card = C.card := by
        congr 1; ext x; simp
      rw [hCin, Finset.card_univ, Fintype.card_fin, hCcard] at hsum_f
      omega
    rw [hC0, zero_add]
    exact hnotC
  · rintro ⟨cl, hcost⟩
    let idxOf (i : Fin (domMetricMatrix G).length) : ℕ :=
      G.distinctVertices[i.1]'(lt_of_lt_of_eq i.2 hlen)
    let S : Finset ℕ := cl.centers.image idxOf
    have hinj : Function.Injective idxOf := fun i₁ i₂ h ↦
      Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.mp h)
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, cl.card_centers]
    -- Show every non-center `i ∉ cl.centers` has `d(assign i, i) = 1`, hence is adjacent to
    -- `assign i`.
    have hnotC_card : (Finset.univ.filter (· ∉ cl.centers)).card = n - k := by
      have hsum_f := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ cl.centers)
      have hCin : (Finset.univ.filter (· ∈ cl.centers)).card = cl.centers.card := by
        congr 1; ext x; simp
      rw [hCin, Finset.card_univ, Fintype.card_fin, cl.card_centers] at hsum_f
      omega
    have hge1 : ∀ i ∈ Finset.univ.filter (· ∉ cl.centers),
        1 ≤ f (matDist (domMetricMatrix G) (cl.assign i) i) := by
      intro i hi
      have hiC : i ∉ cl.centers := (Finset.mem_filter.mp hi).2
      have hne : (cl.assign i).1 ≠ i.1 := fun h ↦ hiC (Fin.ext h ▸ cl.assign_mem i)
      rw [matDist_domMetricMatrix G (lt_of_lt_of_eq (cl.assign i).2 hlen)
        (lt_of_lt_of_eq i.2 hlen)]
      simp only [hne, ↓reduceIte]
      split_ifs <;> omega
    have hsum_notC : ∑ i ∈ Finset.univ.filter (· ∉ cl.centers),
        f (matDist (domMetricMatrix G) (cl.assign i) i) ≤ n - k := by
      have hsub := Finset.sum_le_sum_of_subset (Finset.filter_subset (· ∉ cl.centers) Finset.univ)
        (f := fun i ↦ f (matDist (domMetricMatrix G) (cl.assign i) i))
      exact hsub.trans hcost
    have heq1 : ∀ i ∈ Finset.univ.filter (· ∉ cl.centers),
        f (matDist (domMetricMatrix G) (cl.assign i) i) = 1 := by
      intro i hi
      by_contra hne
      have hge2 : 2 ≤ f (matDist (domMetricMatrix G) (cl.assign i) i) := by
        have := hge1 i hi; omega
      have hsplit := Finset.add_sum_erase (Finset.univ.filter (· ∉ cl.centers))
        (fun x ↦ f (matDist (domMetricMatrix G) (cl.assign x) x)) hi
      have hrest : ((Finset.univ.filter (· ∉ cl.centers)).erase i).card ≤
          ∑ x ∈ (Finset.univ.filter (· ∉ cl.centers)).erase i,
            f (matDist (domMetricMatrix G) (cl.assign x) x) := by
        simpa using Finset.sum_le_sum fun x hx ↦ hge1 x (Finset.mem_of_mem_erase hx)
      have her := Finset.card_erase_add_one hi
      omega
    refine ⟨S, ?_, ?_, hScard⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact Graph.mem_distinctVertices.mp (List.getElem_mem (lt_of_lt_of_eq i.2 hlen))
    · intro v hv
      have hv' : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
      let fi : Fin (domMetricMatrix G).length := ⟨i, lt_of_lt_of_eq hi hlen.symm⟩
      by_cases hmem : fi ∈ cl.centers
      · exact Or.inl (Finset.mem_image.mpr ⟨fi, hmem, rfl⟩)
      · right
        have h1 := heq1 fi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hne : (cl.assign fi).1 ≠ fi.1 := fun h ↦ hmem (Fin.ext h ▸ cl.assign_mem fi)
        rw [matDist_domMetricMatrix G (lt_of_lt_of_eq (cl.assign fi).2 hlen)
          (lt_of_lt_of_eq fi.2 hlen)] at h1
        simp only [hne, ↓reduceIte] at h1
        split_ifs at h1 with hadjB
        · have hadj : G.toSimpleGraph.Adj (idxOf (cl.assign fi)) G.distinctVertices[i] :=
            (Graph.adjBool_eq_true_iff G _ _).mp hadjB
          exact ⟨idxOf (cl.assign fi), Finset.mem_image.mpr ⟨cl.assign fi, cl.assign_mem fi, rfl⟩,
            hadj.symm⟩
        · omega

/-- Exact reduction equivalence `domSetToKMedian` for `MetricKMedian`, `KMedian`, `MetricKMeans`,
and `KMeans`. -/
theorem domSetToKMedian_mem_iff (x : DominatingSetInstance) :
    (x ∈ DominatingSet ↔ domSetToKMedian x ∈ MetricKMedian) ∧
    (x ∈ DominatingSet ↔ domSetToKMedian x ∈ KMedian) ∧
    (x ∈ DominatingSet ↔ domSetToKMedian x ∈ MetricKMeans) ∧
    (x ∈ DominatingSet ↔ domSetToKMedian x ∈ KMeans) := by
  obtain ⟨G, k⟩ := x
  have hmetric := isMetricDist_domSetToKMedian ⟨G, k⟩
  have hiff_sub :
      (domSetToKMedian ⟨G, k⟩ ∈ MetricKMedian ↔ domSetToKMedian ⟨G, k⟩ ∈ KMedian) ∧
      (domSetToKMedian ⟨G, k⟩ ∈ MetricKMeans ↔ domSetToKMedian ⟨G, k⟩ ∈ KMeans) := by
    simp only [mem_metricKMedian_iff, mem_kMedian_iff, mem_metricKMeans_iff, mem_kMeans_iff]
    exact ⟨⟨fun ⟨_, h⟩ ↦ ⟨hmetric.isValidDist, h⟩, fun ⟨_, h⟩ ↦ ⟨hmetric, h⟩⟩,
           ⟨fun ⟨_, h⟩ ↦ ⟨hmetric.isValidDist, h⟩, fun ⟨_, h⟩ ↦ ⟨hmetric, h⟩⟩⟩
  suffices h : (⟨G, k⟩ ∈ DominatingSet ↔ domSetToKMedian ⟨G, k⟩ ∈ MetricKMedian) ∧
      (⟨G, k⟩ ∈ DominatingSet ↔ domSetToKMedian ⟨G, k⟩ ∈ MetricKMeans) by
    exact ⟨h.1, h.1.trans hiff_sub.1, h.2, h.2.trans hiff_sub.2⟩
  unfold domSetToKMedian
  dsimp only
  split_ifs with hrange hzero
  · have hlen : (domMetricMatrix G).length = G.distinctVertices.length := by simp [domMetricMatrix]
    have hmetG := isMetricDist_domMetricMatrix G
    constructor
    · simp only [mem_metricKMedian_iff, hmetG, hrange.1, hlen, hrange.2, true_and]
      exact domSet_iff_clustering_cost hrange.2 id rfl rfl (by decide)
    · simp only [mem_metricKMeans_iff, hmetG, hrange.1, hlen, hrange.2, true_and]
      exact domSet_iff_clustering_cost hrange.2 (fun t ↦ t * t) rfl rfl (by decide)
  · obtain ⟨hn0, hk0⟩ := hzero
    have hdom_yes : (⟨G, k⟩ : DominatingSetInstance) ∈ DominatingSet := by
      rw [mem_DominatingSet_iff]
      refine ⟨∅, by simp, fun v hv ↦ ?_, by simp [hk0]⟩
      have : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
      rw [List.length_eq_zero_iff.mp hn0] at this
      simp at this
    let hcl1 : KClustering (Fin ([[0]] : List (List ℕ)).length) 1 :=
      ⟨{0}, by decide, fun _ ↦ 0, fun _ ↦ by simp, fun c hc ↦ by
        simp only [Finset.mem_singleton] at hc; exact hc.symm⟩
    have hmet1 : IsMetricDist [[0]] := by rw [← isMetricDistBool_eq_true_iff]; decide
    constructor
    · rw [mem_metricKMedian_iff]
      refine ⟨fun _ ↦ ⟨hmet1, by decide, by decide, hcl1, ?_⟩, fun _ ↦ hdom_yes⟩
      simp [hcl1, KClustering.cost_eq_sum, matDist_eq_getD]
    · rw [mem_metricKMeans_iff]
      refine ⟨fun _ ↦ ⟨hmet1, by decide, by decide, hcl1, ?_⟩, fun _ ↦ hdom_yes⟩
      simp [hcl1, KClustering.cost_eq_sum, sqDist_eq_mul, matDist_eq_getD]
  · have hdom_no : (⟨G, k⟩ : DominatingSetInstance) ∉ DominatingSet := by
      intro hmem
      obtain ⟨S, hSV, hSdom, hScard⟩ := mem_DominatingSet_iff.mp hmem
      have hSle : S.card ≤ G.distinctVertices.length := by
        rw [Graph.length_distinctVertices]
        exact Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
      by_cases hk0 : k = 0
      · have hSemp : S = ∅ := Finset.card_eq_zero.mp (hScard.trans hk0)
        have hn_pos : 0 < G.distinctVertices.length := by omega
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hn_pos
        have := hSdom v (Graph.mem_distinctVertices.mp hv)
        simp [hSemp] at this
      · omega
    have hno_med : (⟨[[0, 2], [2, 0]], 1, 0⟩ : KMedianInstance) ∉ MetricKMedian := by
      rw [mem_metricKMedian_iff]
      rintro ⟨-, -, -, cl, hcost⟩
      change cl.cost (fun i j ↦ matDist [[0, 2], [2, 0]] i j) ≤ 0 at hcost
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp cl.card_centers
      have hassign : ∀ x : Fin 2, cl.assign x = c := fun x ↦
        Finset.mem_singleton.mp (hc ▸ cl.assign_mem x)
      have hval : cl.cost (fun i j ↦ matDist [[0, 2], [2, 0]] i j) = 2 := by
        rw [KClustering.cost_eq_sum]
        fin_cases c <;> simp [Fin.sum_univ_two, hassign, matDist_eq_getD]
      omega
    have hno_means : (⟨[[0, 2], [2, 0]], 1, 0⟩ : KMedianInstance) ∉ MetricKMeans := by
      rw [mem_metricKMeans_iff]
      rintro ⟨-, -, -, cl, hcost⟩
      change cl.cost (fun i j ↦ sqDist [[0, 2], [2, 0]] i j) ≤ 0 at hcost
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp cl.card_centers
      have hassign : ∀ x : Fin 2, cl.assign x = c := fun x ↦
        Finset.mem_singleton.mp (hc ▸ cl.assign_mem x)
      have hval : cl.cost (fun i j ↦ sqDist [[0, 2], [2, 0]] i j) = 4 := by
        rw [KClustering.cost_eq_sum]
        fin_cases c <;> simp [Fin.sum_univ_two, hassign, sqDist_eq_mul, matDist_eq_getD]
      omega
    exact ⟨⟨fun h ↦ absurd h hdom_no, fun h ↦ absurd h hno_med⟩,
           ⟨fun h ↦ absurd h hdom_no, fun h ↦ absurd h hno_means⟩⟩

private theorem computableInPolyTime_domMetricMatrix :
    ComputableInPolyTime domMetricMatrix encGraph (encList (encList encNat)) := by
  have hrow : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ p.1.distinctVertices.map fun v ↦
        if p.2 = v then 0 else if p.1.adjBool p.2 v then 1 else 2)
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have heq : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 = q.2))
        (encPair (encPair encGraph encNat) encNat) encBool := by fun_prop
    have hadj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.adjBool q.1.2 q.2)
        (encPair (encPair encGraph encNat) encNat) encBool := Graph.computableInPolyTime_adjBool
    have hite : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦
          if decide (q.1.2 = q.2) then 0 else if q.1.1.adjBool q.1.2 q.2 then 1 else 2)
        (encPair (encPair encGraph encNat) encNat) encNat :=
      ComputableInPolyTime.ite' heq (const 0) (ComputableInPolyTime.ite' hadj (const 1) (const 2))
    refine hite.of_enc_eq fun q ↦ congrArg encNat ?_
    simp only [decide_eq_true_eq]
  exact (ComputableInPolyTime.mapWithInput (by fun_prop) hrow).of_enc_eq fun _ ↦ rfl

/-- `domSetToKMedian` is computable in polynomial time. -/
theorem computableInPolyTime_domSetToKMedian :
    ComputableInPolyTime domSetToKMedian encDominatingSet encKMedian := by
  have hlenU : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.length)
      encDominatingSet encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hlenB : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.length)
      encDominatingSet encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenU
  have hcond1 : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        decide (1 ≤ x.bound) && decide (x.bound ≤ x.graph.distinctVertices.length))
      encDominatingSet encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_le' (const 1) (by fun_prop))
      (ComputableInPolyTime.binary_le' (by fun_prop) hlenB)
  have hcond2 : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        decide (x.graph.distinctVertices.length = 0) && decide (x.bound = 0))
      encDominatingSet encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_eq' hlenB (const 0))
      (ComputableInPolyTime.decide_eq' (by fun_prop) (const 0))
  have hmain : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        KMedianInstance.mk (domMetricMatrix x.graph) x.bound
          (x.graph.distinctVertices.length - x.bound))
      encDominatingSet encKMedian :=
    encKMedian_mk_polyTime
      (computableInPolyTime_domMetricMatrix.comp (by fun_prop))
      (by fun_prop)
      (ComputableInPolyTime.binary_sub' hlenB (by fun_prop))
  have hfull : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        if decide (1 ≤ x.bound) && decide (x.bound ≤ x.graph.distinctVertices.length) then
          KMedianInstance.mk (domMetricMatrix x.graph) x.bound
            (x.graph.distinctVertices.length - x.bound)
        else if decide (x.graph.distinctVertices.length = 0) && decide (x.bound = 0) then
          (⟨[[0]], 1, 0⟩ : KMedianInstance)
        else (⟨[[0, 2], [2, 0]], 1, 0⟩ : KMedianInstance))
      encDominatingSet encKMedian :=
    ComputableInPolyTime.ite' hcond1 hmain
      (ComputableInPolyTime.ite' hcond2
        (const (⟨[[0]], 1, 0⟩ : KMedianInstance))
        (const (⟨[[0, 2], [2, 0]], 1, 0⟩ : KMedianInstance)))
  refine hfull.of_enc_eq fun x ↦ congrArg encKMedian ?_
  unfold domSetToKMedian
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Unconditional subexponential-time transfer from `MetricKMedian` to `DominatingSet`
(`main.tex:888-891`). -/
theorem dominatingSet_subexp_of_metricKMedian_subexp
    (h : DecidableInSubexpTime MetricKMedian encKMedian KMedianInstance.numPoints) :
    DecidableInSubexpTime DominatingSet encDominatingSet domSetNumVertices :=
  h.of_reduction computableInPolyTime_domSetToKMedian
    (fun x ↦ (domSetToKMedian_mem_iff x).1) (c := 2)
    (fun x ↦ by have := numPoints_domSetToKMedian_le x; omega)

/-- Unconditional subexponential-time transfer from `MetricKMeans` to `DominatingSet`. -/
theorem dominatingSet_subexp_of_metricKMeans_subexp
    (h : DecidableInSubexpTime MetricKMeans encKMedian KMedianInstance.numPoints) :
    DecidableInSubexpTime DominatingSet encDominatingSet domSetNumVertices :=
  h.of_reduction computableInPolyTime_domSetToKMedian
    (fun x ↦ (domSetToKMedian_mem_iff x).2.2.1) (c := 2)
    (fun x ↦ by have := numPoints_domSetToKMedian_le x; omega)

/-- **Theorem 2 (`thm:k-median-eth`, `main.tex:823-825`)**: Assuming ETH, metric `$k$-median`
cannot be solved in subexponential time `2^{o(n)}`, where `n` is the number of points in `X`. -/
theorem metricKMedian_not_subexp_of_ETH (hETH : ETH) :
    ¬ DecidableInSubexpTime MetricKMedian encKMedian KMedianInstance.numPoints :=
  fun h ↦ dominatingSet_not_subexp_of_ETH hETH (dominatingSet_subexp_of_metricKMedian_subexp h)

/-- **Theorem 2 (`thm:k-median-eth`) for general `$k$-median`**: Assuming ETH, `$k$-median`
cannot be solved in subexponential time `2^{o(n)}`. -/
theorem kMedian_not_subexp_of_ETH (hETH : ETH) :
    ¬ DecidableInSubexpTime KMedian encKMedian KMedianInstance.numPoints :=
  fun h ↦ dominatingSet_not_subexp_of_ETH hETH
    (h.of_reduction computableInPolyTime_domSetToKMedian
      (fun x ↦ (domSetToKMedian_mem_iff x).2.1) (c := 2)
      (fun x ↦ by have := numPoints_domSetToKMedian_le x; omega))

/-- **Theorem 2 (`thm:k-median-eth`) for metric `$k$-means`** (`main.tex:441, 801`): Assuming ETH,
metric `$k$-means` cannot be solved in subexponential time `2^{o(n)}`. -/
theorem metricKMeans_not_subexp_of_ETH (hETH : ETH) :
    ¬ DecidableInSubexpTime MetricKMeans encKMedian KMedianInstance.numPoints :=
  fun h ↦ dominatingSet_not_subexp_of_ETH hETH (dominatingSet_subexp_of_metricKMeans_subexp h)

/-- **Theorem 2 (`thm:k-median-eth`) for general `$k$-means`**. -/
theorem kMeans_not_subexp_of_ETH (hETH : ETH) :
    ¬ DecidableInSubexpTime KMeans encKMedian KMedianInstance.numPoints :=
  fun h ↦ dominatingSet_not_subexp_of_ETH hETH
    (h.of_reduction computableInPolyTime_domSetToKMedian
      (fun x ↦ (domSetToKMedian_mem_iff x).2.2.2) (c := 2)
      (fun x ↦ by have := numPoints_domSetToKMedian_le x; omega))

/-- Non-degenerate concrete witness for `domSetToKMedian`: on the 3-vertex path `0 - 1 - 2` with
`k = 1`, `{1}` dominates the path and the reduced metric instance belongs to both `MetricKMedian`
and `MetricKMeans` (while the 3-vertex edgeless graph with `k = 1` lies outside both). -/
theorem witness_domSetToKMedian_nondegenerate :
    let P3 : DominatingSetInstance := ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 1⟩
    let E3 : DominatingSetInstance := ⟨⟨[0, 1, 2], []⟩, 1⟩
    domSetToKMedian P3 ∈ MetricKMedian ∧ domSetToKMedian P3 ∈ MetricKMeans ∧
      domSetToKMedian E3 ∉ MetricKMedian ∧ domSetToKMedian E3 ∉ MetricKMeans := by
  intro P3 E3
  have hP3 : P3 ∈ DominatingSet := by
    rw [mem_DominatingSet_iff]
    refine ⟨{1}, ?_, ?_, by decide⟩
    · intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv; simp
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · right; exact ⟨1, by simp, by rw [Graph.toSimpleGraph_adj]; simp⟩
      · left; simp
      · right; exact ⟨1, by simp, by rw [Graph.toSimpleGraph_adj]; simp⟩
  have hE3 : E3 ∉ DominatingSet := by
    rw [mem_DominatingSet_iff]
    rintro ⟨S, -, hdom, hcard⟩
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
    have h0 : (0 : ℕ) ∈ ({c} : Finset ℕ) := by
      rcases hdom 0 (by simp) with h | ⟨s, _, hadj⟩
      · exact h
      · rw [Graph.toSimpleGraph_adj] at hadj; simp at hadj
    have h1 : (1 : ℕ) ∈ ({c} : Finset ℕ) := by
      rcases hdom 1 (by simp) with h | ⟨s, _, hadj⟩
      · exact h
      · rw [Graph.toSimpleGraph_adj] at hadj; simp at hadj
    simp only [Finset.mem_singleton] at h0 h1
    omega
  exact ⟨(domSetToKMedian_mem_iff P3).1.mp hP3,
    (domSetToKMedian_mem_iff P3).2.2.1.mp hP3,
    fun h ↦ hE3 ((domSetToKMedian_mem_iff E3).1.mpr h),
    fun h ↦ hE3 ((domSetToKMedian_mem_iff E3).2.2.1.mpr h)⟩

end Papers.arxiv_2208_06847
