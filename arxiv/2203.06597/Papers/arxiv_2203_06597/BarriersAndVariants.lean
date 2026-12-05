module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, "Distributed Subgraph
   Finding: Progress and Challenges", arXiv:2203.06597, https://arxiv.org/abs/2203.06597.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2203_06597.CongestedClique
public import Papers.arxiv_2203_06597.FourCycleLower
public import Papers.arxiv_2203_06597.FourCycleUpper

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 2-Party Triangle Barrier, Arboricity Bounds, Open Problems & Non-Vacuity Witnesses

This module completes the formalization of Keren Censor-Hillel, *Distributed Subgraph Finding:
Progress and Challenges* (`arXiv:2203.06597`) by proving:

1. **The 2-party communication barrier for triangle detection (`main.tex:224`)**: for any vertex
   bipartition `side : V → Bool` and any 2-party graph family `G : α → β → SimpleGraph V` in which
   each player knows all edges incident to their own vertices, every triangle has at least two
   vertices (hence all three edges) owned by a single player. Consequently, 2-party triangle
   detection has deterministic communication complexity at most `2` bits
   (`triangle_detection_two_party_ecomplexity_le_two`), nullifying any 2-party vertex-partition
   communication lower bound for distributed triangle detection.
2. **Graph arboricity bounds and star-graph separation (`main.tex:115`, fn. 2)**: defining
   `graphArboricity G` as the minimum number of forests covering `G`, we prove
   `graphArboricity_le_maxDegree` (`A ≤ Δ`), `card_edgeFinset_le_arboricity_mul`
   (`|E(G)| ≤ A * (|V| - 1)`), and exhibit `starGraph m` with maximum degree `m` and arboricity `1`
   (`starGraph_maxDegree`, `starGraph_arboricity`).
3. **Formal statements of the 7 Open Problems (`main.tex:100, 160, 169, 188, 199, 213, 231`)** as
   transparent `Prop` definitions over `NetworkProtocol`, `congestRandomizedCost`, and
   `cliqueRandomizedCost`, together with `congest_implies_clique_detection` and
   `fourCycle_congest_det_upper`.
4. **Non-degenerate joint non-vacuity witnesses** on `erdosC4FreeGraph 3`, `disjointnessGraph`,
   `starGraph 5`, `cycleGraph 4`, `pathGraph 4`, and `⊤ : SimpleGraph (Fin 4)`.
-/

public section

namespace Papers.arxiv_2203_06597

open SimpleGraph Cslib.Communication

/-! ### Part 1: 2-Party Communication Barrier for Triangle Detection (`main.tex:224`) -/

section TriangleBarrier

/-- Pigeonhole on a triangle (`main.tex:224`): for any vertex bipartition `side : V → Bool` and any
3-element vertex set `s`, at least one player owns at least 2 vertices of `s`. -/
theorem triangle_two_vertices_in_one_side {V : Type*} (side : V → Bool) (s : Finset V)
    (hs : s.card = 3) :
    2 ≤ (s.filter fun v ↦ side v = false).card ∨ 2 ≤ (s.filter fun v ↦ side v = true).card := by
  classical
  have hpart : (s.filter fun v ↦ side v = false).card + (s.filter fun v ↦ side v = true).card =
      s.card := by
    have hdisj : Disjoint (s.filter fun v ↦ side v = false) (s.filter fun v ↦ side v = true) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hf := (Finset.mem_filter.mp h1).2
      have ht := (Finset.mem_filter.mp h2).2
      rw [hf] at ht
      exact Bool.noConfusion ht
    have hunion : (s.filter fun v ↦ side v = false) ∪ (s.filter fun v ↦ side v = true) = s := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      cases side v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- If player `b : Bool` owns at least 2 of the 3 vertices of `s`, then every pair of distinct
vertices in `s` has at least one endpoint owned by `b` (`main.tex:224`). -/
theorem triangle_all_edges_incident_to_owner {V : Type*} (side : V → Bool) (s : Finset V)
    (hs : s.card = 3) (b : Bool) (hown : 2 ≤ (s.filter fun v ↦ side v = b).card)
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
    side u = b ∨ side v = b := by
  classical
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hsu, hsv⟩
  have hsub : {u, v} ⊆ s.filter (fun w ↦ ¬ (side w = b)) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_filter]
    rcases hw with rfl | rfl
    · exact ⟨hu, hsu⟩
    · exact ⟨hv, hsv⟩
  have htwo : 2 ≤ (s.filter fun w ↦ ¬ (side w = b)).card := by
    have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    rw [← hpair]
    exact Finset.card_le_card hsub
  have hdisj : Disjoint (s.filter fun w ↦ side w = b) (s.filter fun w ↦ ¬ (side w = b)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : (s.filter fun w ↦ side w = b) ∪ (s.filter fun w ↦ ¬ (side w = b)) = s := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : side w = b <;> simp [h]
  have hsum : (s.filter fun w ↦ side w = b).card + (s.filter fun w ↦ ¬ (side w = b)).card =
      s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- Predicate asserting that Alice (`side = false`) locally sees a triangle in `G x y` for all
possible Bob inputs `y` because at least 2 of the triangle's vertices lie on Alice's side. -/
@[expose]
def aliceHasTriangle {V α β : Type*} (G : α → β → SimpleGraph V) (side : V → Bool) (x : α) : Prop :=
  ∃ t : Finset V, 2 ≤ (t.filter fun v ↦ side v = false).card ∧ ∀ y : β, (G x y).IsNClique 3 t

/-- Predicate asserting that Bob (`side = true`) locally sees a triangle in `G x y` for all
possible Alice inputs `x` because at least 2 of the triangle's vertices lie on Bob's side. -/
@[expose]
def bobHasTriangle {V α β : Type*} (G : α → β → SimpleGraph V) (side : V → Bool) (y : β) : Prop :=
  ∃ t : Finset V, 2 ≤ (t.filter fun v ↦ side v = true).card ∧ ∀ x : α, (G x y).IsNClique 3 t

/-- **Triangle locality decomposition under any 2-party vertex bipartition** (`main.tex:224`):
if every edge incident to an Alice vertex (`side = false`) depends only on Alice's input `x` and
every edge incident to a Bob vertex (`side = true`) depends only on Bob's input `y`, then `G x y`
contains a triangle iff either Alice alone (`aliceHasTriangle G side x`) or Bob alone
(`bobHasTriangle G side y`) already detects one. -/
theorem triangle_iff_alice_or_bob {V α β : Type*}
    (G : α → β → SimpleGraph V) (side : V → Bool)
    (hAlice : ∀ x y₁ y₂ u v, (side u = false ∨ side v = false) →
      ((G x y₁).Adj u v ↔ (G x y₂).Adj u v))
    (hBob : ∀ x₁ x₂ y u v, (side u = true ∨ side v = true) →
      ((G x₁ y).Adj u v ↔ (G x₂ y).Adj u v))
    (x : α) (y : β) :
    ¬ (G x y).CliqueFree 3 ↔ aliceHasTriangle G side x ∨ bobHasTriangle G side y := by
  constructor
  · intro hnotfree
    simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hnotfree
    obtain ⟨t, ht⟩ := hnotfree
    rcases triangle_two_vertices_in_one_side side t ht.2 with hA | hB
    · left
      refine ⟨t, hA, fun y' ↦ ⟨?_, ht.2⟩⟩
      intro u hu v hv huv
      have hinc := triangle_all_edges_incident_to_owner side t ht.2 false hA hu hv huv
      exact (hAlice x y y' u v hinc).mp (ht.1 hu hv huv)
    · right
      refine ⟨t, hB, fun x' ↦ ⟨?_, ht.2⟩⟩
      intro u hu v hv huv
      have hinc := triangle_all_edges_incident_to_owner side t ht.2 true hB hu hv huv
      exact (hBob x x' y u v hinc).mp (ht.1 hu hv huv)
  · rintro (⟨t, _, ht⟩ | ⟨t, _, ht⟩)
    · intro hfree
      exact hfree t (ht y)
    · intro hfree
      exact hfree t (ht x)

/-- Explicit 2-bit deterministic 2-party `Cslib.Communication.Protocol` solving triangle detection
on any vertex-bipartitioned graph construction: Alice sends 1 bit reporting `aliceHasTriangle`,
and if `false` Bob sends 1 bit reporting `bobHasTriangle` (`main.tex:224`). -/
noncomputable def triangleTwoPartyProtocol {V α β : Type*}
    (G : α → β → SimpleGraph V) (side : V → Bool) : Protocol α β Bool := by
  classical
  exact Protocol.alice (fun x ↦ decide (aliceHasTriangle G side x))
    (Protocol.bob (fun y ↦ decide (bobHasTriangle G side y))
      (Protocol.output false) (Protocol.output true))
    (Protocol.output true)

/-- The protocol `triangleTwoPartyProtocol` exchanges at most `2` bits (and only `1` bit from Alice
to Bob for Bob to know the answer). -/
theorem triangleTwoPartyProtocol_depth_le {V α β : Type*}
    (G : α → β → SimpleGraph V) (side : V → Bool) :
    (triangleTwoPartyProtocol G side).depth ≤ 2 := by
  unfold triangleTwoPartyProtocol
  simp [Protocol.depth]

/-- Exact correctness of `triangleTwoPartyProtocol` on every vertex-partitioned 2-party graph
family (`main.tex:224`). -/
theorem triangleTwoPartyProtocol_run {V α β : Type*}
    (G : α → β → SimpleGraph V) (side : V → Bool)
    (hAlice : ∀ x y₁ y₂ u v, (side u = false ∨ side v = false) →
      ((G x y₁).Adj u v ↔ (G x y₂).Adj u v))
    (hBob : ∀ x₁ x₂ y u v, (side u = true ∨ side v = true) →
      ((G x₁ y).Adj u v ↔ (G x₂ y).Adj u v))
    (x : α) (y : β) :
    (triangleTwoPartyProtocol G side).run x y = true ↔ ¬ (G x y).CliqueFree 3 := by
  classical
  unfold triangleTwoPartyProtocol
  simp only [Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
  rw [triangle_iff_alice_or_bob G side hAlice hBob x y]
  by_cases ha : aliceHasTriangle G side x
  · simp [ha]
  · by_cases hb : bobHasTriangle G side y
    · simp [ha, hb]
    · simp [ha, hb]

/-- **2-party communication complexity barrier for triangle detection** (`main.tex:224`):
for *any* vertex bipartition `side : V → Bool` and *any* 2-party graph construction
`G : α → β → SimpleGraph V` in which each player knows the edges incident to their vertices,
the deterministic 2-party communication complexity of triangle detection is at most `2` bits. -/
theorem triangle_detection_two_party_ecomplexity_le_two {V α β : Type*}
    (G : α → β → SimpleGraph V) (side : V → Bool)
    (hAlice : ∀ x y₁ y₂ u v, (side u = false ∨ side v = false) →
      ((G x y₁).Adj u v ↔ (G x y₂).Adj u v))
    (hBob : ∀ x₁ x₂ y u v, (side u = true ∨ side v = true) →
      ((G x₁ y).Adj u v ↔ (G x₂ y).Adj u v)) :
    Protocol.ecomplexity
      (fun x y b ↦ (b = true ↔ ¬ (G x y).CliqueFree 3))
      Set.univ Set.univ ≤ 2 := by
  have hle : Protocol.ecomplexity
      (fun x y b ↦ (b = true ↔ ¬ (G x y).CliqueFree 3))
      Set.univ Set.univ ≤ (triangleTwoPartyProtocol G side).depth := by
    apply Protocol.ecomplexity_le_depth
    intro x _ y _
    exact triangleTwoPartyProtocol_run G side hAlice hBob x y
  exact hle.trans (by exact_mod_cast triangleTwoPartyProtocol_depth_le G side)

end TriangleBarrier

/-! ### Part 2: Arboricity Bounds & Star Graph Separation (`main.tex:115`, fn. 2) -/

section Arboricity

/-- A graph `G` is `k`-forest-coverable if its edges are covered by `k` acyclic subgraphs
(forests) of `G` (`main.tex:115`, fn. 2). -/
@[expose]
def ForestCoverable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V, (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i) = G

/-- The **arboricity** of a graph `G` (`main.tex:115`, fn. 2): the minimum number of forests that
contain all of its edges. -/
@[expose]
noncomputable def graphArboricity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ForestCoverable G k}

/-- Every finite graph `G` with `G.maxDegree ≤ d` is `d`-forest-coverable, proved by repeatedly
peeling off a maximal spanning forest (`SimpleGraph.exists_isAcyclic_reachable_eq_le`). -/
theorem forestCoverable_of_maxDegree_le {V : Type*} [Fintype V] (d : ℕ) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ d → ForestCoverable G d := by
  induction d with
  | zero =>
    intro G _ hmax
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    rw [iSup_of_empty]
    ext u v
    simp only [SimpleGraph.bot_adj, false_iff]
    intro hadj
    have hpos : 0 < G.degree u := hadj.degree_pos_left
    have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    omega
  | succ d ih =>
    intro G _ hmax
    classical
    obtain ⟨F, hFG, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
    let H : SimpleGraph V := G \ F
    have hHG : H ≤ G := sdiff_le
    have hHmax : H.maxDegree ≤ d := by
      apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro u
      by_cases hHdeg : H.degree u = 0
      · omega
      · have hHpos : 0 < H.degree u := Nat.pos_of_ne_zero hHdeg
        have hnb : (H.neighborFinset u).Nonempty :=
          Finset.card_pos.mp (by rwa [H.card_neighborFinset_eq_degree])
        obtain ⟨v, hv⟩ := hnb
        have huv : H.Adj u v := (H.mem_neighborFinset u v).mp hv
        have hGuv : G.Adj u v := hHG huv
        have hne : u ≠ v := G.ne_of_adj hGuv
        have hreach : F.Reachable u v := by
          rw [hFreach]
          exact hGuv.reachable
        obtain ⟨w⟩ := hreach
        have hFpos : 0 < F.degree u := by
          cases w with
          | nil => exact absurd rfl hne
          | cons hadj _ => exact hadj.degree_pos_left
        have hsub : F.neighborFinset u ⊆ G.neighborFinset u := by
          intro x hx
          exact (G.mem_neighborFinset u x).mpr (hFG ((F.mem_neighborFinset u x).mp hx))
        have hcard : (H.neighborFinset u).card =
            (G.neighborFinset u).card - (F.neighborFinset u).card := by
          change ((G \ F).neighborFinset u).card = _
          rw [SimpleGraph.neighborFinset_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have hHdeg_eq : H.degree u = G.degree u - F.degree u := by
          simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hcard
        have hGle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
        omega
    obtain ⟨Fs, hFs_acyc, hFs_le, hFs_sup⟩ := ih H hHmax
    let F' : Fin (d + 1) → SimpleGraph V := Fin.cons F Fs
    refine ⟨F', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hFacyc hFs_acyc i
    · intro i
      refine Fin.cases hFG (fun j ↦ (hFs_le j).trans hHG) i
    · apply le_antisymm
      · refine iSup_le fun i ↦ Fin.cases hFG (fun j ↦ (hFs_le j).trans hHG) i
      · intro u v hadj
        by_cases hFuv : F.Adj u v
        · exact (le_iSup F' (0 : Fin (d + 1))) hFuv
        · have hHuv : H.Adj u v := ⟨hadj, hFuv⟩
          rw [← hFs_sup] at hHuv
          rw [SimpleGraph.iSup_adj] at hHuv
          obtain ⟨j, hj⟩ := hHuv
          exact (le_iSup F' j.succ) hj

/-- **Arboricity is bounded above by the maximum degree** (`main.tex:115`, fn. 2):
for every finite graph `G`, `graphArboricity G ≤ G.maxDegree`. -/
theorem graphArboricity_le_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphArboricity G ≤ G.maxDegree :=
  Nat.sInf_le (forestCoverable_of_maxDegree_le G.maxDegree G le_rfl)

/-- Every finite graph `G` has at most `graphArboricity G * (|V| - 1)` edges (since each covering
forest on `V` has at most `|V| - 1` edges, `main.tex:115`). -/
theorem card_edgeFinset_le_arboricity_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ graphArboricity G * (Fintype.card V - 1) := by
  classical
  have hne : {k : ℕ | ForestCoverable G k}.Nonempty :=
    ⟨G.maxDegree, forestCoverable_of_maxDegree_le G.maxDegree G le_rfl⟩
  have hcov : ForestCoverable G (graphArboricity G) := Nat.sInf_mem hne
  obtain ⟨F, hFacyc, _, hFsup⟩ := hcov
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin (graphArboricity G) ↦
      (F i).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      change G.Adj u v at he
      rw [← hFsup, SimpleGraph.iSup_adj] at he
      obtain ⟨i, hi⟩ := he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        (SimpleGraph.mem_edgeFinset (G := F i)).mpr hi⟩
  calc G.edgeFinset.card
      ≤ (Finset.univ.biUnion fun i : Fin (graphArboricity G) ↦ (F i).edgeFinset).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin (graphArboricity G), (F i).edgeFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin (graphArboricity G), (Fintype.card V - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hV : Nonempty V
        · have hnc := (hFacyc i).ncard_edgeSet_add_one_le_card
          have hedge : (F i).edgeSet.ncard = (F i).edgeFinset.card := by
            rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
          have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
          omega
        · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
          have hemp : (F i).edgeFinset = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            induction e using Sym2.ind with
            | _ u _ => exact fun _ ↦ hEmpty.false u
          simp [hemp]
    _ = graphArboricity G * (Fintype.card V - 1) := by
        simp [Finset.sum_const, Finset.card_univ]

/-- The **star graph** `K_{1, m}` on `m + 1` vertices (`main.tex:115`, fn. 2): center vertex `0` is
adjacent to every leaf `i ≠ 0`, and there are no edges between leaves. -/
@[expose]
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Decidability of adjacency in `starGraph m`. -/
instance instDecidableRelStarGraphAdj (m : ℕ) : DecidableRel (starGraph m).Adj :=
  fun u v ↦ by dsimp only [starGraph]; infer_instance

/-- Every star graph `starGraph m` is a tree (`IsTree`), hence acyclic (`main.tex:115`, fn. 2). -/
theorem starGraph_isTree (m : ℕ) : (starGraph m).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ w : Fin (m + 1), (starGraph m).Reachable 0 w := fun w ↦ by
      by_cases hw : w = 0
      · subst hw; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
    exact (h0 u).symm.trans (h0 v)
  · have hedges : (starGraph m).edgeFinset =
        (Finset.univ.erase (0 : Fin (m + 1))).image fun i ↦ s((0 : Fin (m + 1)), i) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, Sym2.eq_iff]
        change ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)) ↔ _
        constructor
        · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
          · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, hi⟩
          · exact Or.inr ⟨rfl, hi⟩
    have hinj : Function.Injective (fun i : Fin (m + 1) ↦ s((0 : Fin (m + 1)), i)) := by
      intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    have hcard : (starGraph m).edgeFinset.card = m := by
      rw [hedges, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hnat : Nat.card (starGraph m).edgeSet = (starGraph m).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    rw [hnat, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every star graph `starGraph m` is acyclic (`main.tex:115`, fn. 2). -/
theorem starGraph_isAcyclic (m : ℕ) : (starGraph m).IsAcyclic :=
  (starGraph_isTree m).isAcyclic

/-- For `m ≥ 1`, the star graph `starGraph m` on `m + 1` vertices has maximum degree `m`
(`main.tex:115`, fn. 2: linear maximum degree). -/
theorem starGraph_maxDegree {m : ℕ} (hm : 1 ≤ m) : (starGraph m).maxDegree = m := by
  have hdeg0 : (starGraph m).degree 0 = m := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (starGraph m).neighborFinset 0 = Finset.univ.erase 0 := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      change ((0 = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ (0 : Fin (m + 1)) ≠ 0)) ↔ v ≠ 0
      simp
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hdeg_le : ∀ v : Fin (m + 1), (starGraph m).degree v ≤ m := by
    intro v
    by_cases hv : v = 0
    · subst hv; omega
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : (starGraph m).neighborFinset v = {0} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        change ((v = 0 ∧ w ≠ 0) ∨ (w = 0 ∧ v ≠ 0)) ↔ w = 0
        simp [hv]
      rw [hnb, Finset.card_singleton]
      exact hm
  apply le_antisymm
  · exact (starGraph m).maxDegree_le_of_forall_degree_le m hdeg_le
  · calc m = (starGraph m).degree 0 := hdeg0.symm
      _ ≤ (starGraph m).maxDegree := (starGraph m).degree_le_maxDegree 0

/-- For `m ≥ 1`, the star graph `starGraph m` has arboricity `1` (`main.tex:115`, fn. 2),
separating arboricity `A = 1` from linear maximum degree `Δ = m`. -/
theorem starGraph_arboricity {m : ℕ} (hm : 1 ≤ m) : graphArboricity (starGraph m) = 1 := by
  have hcov1 : ForestCoverable (starGraph m) 1 := by
    refine ⟨fun _ ↦ starGraph m, fun _ ↦ starGraph_isAcyclic m, fun _ ↦ le_rfl, ?_⟩
    exact ciSup_const
  have hnot0 : ¬ ForestCoverable (starGraph m) 0 := by
    rintro ⟨F, _, _, hsup⟩
    rw [iSup_of_empty] at hsup
    have hadj : (starGraph m).Adj 0 ⟨1, by omega⟩ := Or.inl ⟨rfl, by intro h; cases h⟩
    rw [← hsup] at hadj
    exact hadj
  have hle : graphArboricity (starGraph m) ≤ 1 := Nat.sInf_le hcov1
  have hmem : graphArboricity (starGraph m) ∈ {k : ℕ | ForestCoverable (starGraph m) k} :=
    Nat.sInf_mem ⟨1, hcov1⟩
  have hne0 : graphArboricity (starGraph m) ≠ 0 := fun h ↦ hnot0 (h ▸ hmem)
  omega

end Arboricity

/-! ### Part 3: Formal Complexity Predicates & the 7 Open Problems (`main.tex:100–234`) -/

section OpenProblems

/-- Standard `O(log n)` bandwidth schedule `c * (Nat.clog 2 n + 1)` bits per message. -/
@[expose]
def logBandwidth (c n : ℕ) : ℕ :=
  c * (Nat.clog 2 n + 1)

/-- Deterministic `CONGEST` `H`-detection within round bound `f : ℕ → ℝ` (with `O(log n)`-bit
messages for all `n ≥ 2`). -/
@[expose]
def HasDetCongestDetection {W : Type*} (H : SimpleGraph W) (f : ℕ → ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ 2,
    ∃ (R : ℕ) (S : Type) (P : NetworkProtocol (Fin n) S (Cslib.BitString (logBandwidth c n)) Bool),
      (R : ℝ) ≤ C * f n + C ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesDetection H G (P.runCongest G R)

/-- Public-coin randomized `CONGEST` `H`-detection with error at most `1 / 3` within round bound
`f : ℕ → ℝ` (with `O(log n)`-bit messages for all `n ≥ 2`). -/
@[expose]
def HasRandCongestDetection {W : Type*} (H : SimpleGraph W) (f : ℕ → ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ 2,
    ∃ (R : ℕ) (S : Type) (μ : PublicCoinCongest (Fin n) S Bool (logBandwidth c n)),
      (R : ℝ) ≤ C * f n + C ∧
      Cslib.Probability.PMF.maxCost (·.rounds) μ ≤ R ∧
      (congestRandomizedCost (Fin n) S (Cslib.BitString (logBandwidth c n)) Bool).Solves
        μ (1 / 3) (SolvesDetection H) Set.univ

/-- Deterministic `CONGESTED CLIQUE` `H`-detection within round bound `f : ℕ → ℝ`. -/
@[expose]
def HasDetCliqueDetection {W : Type*} (H : SimpleGraph W) (f : ℕ → ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ 2,
    ∃ (R : ℕ) (S : Type) (P : NetworkProtocol (Fin n) S (Cslib.BitString (logBandwidth c n)) Bool),
      (R : ℝ) ≤ C * f n + C ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesDetection H G (P.runClique G R)

/-- Public-coin randomized `CONGESTED CLIQUE` `H`-detection with error at most `1 / 3` within round
bound `f : ℕ → ℝ`. -/
@[expose]
def HasRandCliqueDetection {W : Type*} (H : SimpleGraph W) (f : ℕ → ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ 2,
    ∃ (R : ℕ) (S : Type) (μ : PublicCoinCongest (Fin n) S Bool (logBandwidth c n)),
      (R : ℝ) ≤ C * f n + C ∧
      Cslib.Probability.PMF.maxCost (·.rounds) μ ≤ R ∧
      (cliqueRandomizedCost (Fin n) S (Cslib.BitString (logBandwidth c n)) Bool).Solves
        μ (1 / 3) (SolvesDetection H) Set.univ

/-- Deterministic `CONGEST` `p`-clique listing within round bound `f : ℕ → ℝ`. -/
@[expose]
def HasDetCongestCliqueListing (p : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ 2,
    ∃ (R : ℕ) (S : Type)
      (P : NetworkProtocol (Fin n) S
        (Cslib.BitString (logBandwidth c n)) (Finset (Finset (Fin n)))),
      (R : ℝ) ≤ C * f n + C ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SolvesCliqueListing p G (P.runCongest G R)

/-- Any deterministic `CONGEST` `H`-detection upper bound transfers directly to `CONGESTED CLIQUE`
with identical round complexity and bandwidth (`main.tex:154`). -/
theorem congest_implies_clique_detection {W : Type*} (H : SimpleGraph W) (f : ℕ → ℝ)
    (h : HasDetCongestDetection H f) : HasDetCliqueDetection H f := by
  obtain ⟨c, C, hC, hall⟩ := h
  refine ⟨c, C, hC, fun n hn ↦ ?_⟩
  obtain ⟨R, S, P, hR, hP⟩ := hall n hn
  refine ⟨R, Finset (Fin n) × S, P.simulateInClique, hR, fun G _ ↦ ?_⟩
  have heq : P.simulateInClique.runClique G R = P.runCongest G R := by
    funext u
    exact P.simulateInClique_runClique G R u
  rw [heq]
  exact hP G

/-- **Summary of tight `4`-cycle detection in `CONGEST`** (`main.tex:220, 222`):
deterministic `CONGEST` detects `cycleGraph 4` in `O(√n)` rounds (`HasDetCongestDetection`),
while every deterministic `CONGEST` protocol with `B`-bit messages on `N = 4 * p²` vertices
requires `Nat.sqrt N ≤ 8 * R * B` rounds. -/
theorem fourCycle_congest_det_upper :
    HasDetCongestDetection (cycleGraph 4) (fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  refine ⟨1, 5, by norm_num, fun n hn ↦ ?_⟩
  have hbw : Nat.clog 2 (n + 1) ≤ logBandwidth 1 n := by
    unfold logBandwidth
    rw [one_mul]
    have hle : n + 1 ≤ 2 * n := by omega
    calc Nat.clog 2 (n + 1) ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 hle
      _ ≤ Nat.clog 2 n + 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide)]
        have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
        rw [pow_succ']
        omega
  -- Pad messages from `Nat.clog 2 (n + 1)` bits to `logBandwidth 1 n` bits.
  let P0 := (fourCycleCongestProtocol n).toNetworkProtocol
  let P : NetworkProtocol (Fin n) (FourCycleState n) (Cslib.BitString (logBandwidth 1 n)) Bool := {
    init := P0.init
    send r u s v := fun j ↦
      if h : j.val < Nat.clog 2 (n + 1) then P0.send r u s v ⟨j.val, h⟩ else false
    recv r u s incoming :=
      P0.recv r u s fun w ↦ (incoming w).map fun bs i ↦ bs ⟨i.val, lt_of_lt_of_le i.isLt hbw⟩
    output := P0.output
  }
  have hstate : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) (u : Fin n),
      P.stateCongest G r u = P0.stateCongest G r u := by
    intro G _ r
    induction r with
    | zero => intro u; rfl
    | succ r ih =>
      intro u
      rw [NetworkProtocol.stateCongest_succ, NetworkProtocol.stateCongest_succ]
      change P0.recv r u (P.stateCongest G r u)
          (fun w ↦ (if G.Adj u w then some (P.send r w (P.stateCongest G r w) u) else none).map
            fun bs i ↦ bs ⟨i.val, lt_of_lt_of_le i.isLt hbw⟩) =
        P0.recv r u (P0.stateCongest G r u)
          (fun w ↦ if G.Adj u w then some (P0.send r w (P0.stateCongest G r w) u) else none)
      rw [ih u]
      congr 1
      funext w
      by_cases hadj : G.Adj u w
      · simp only [hadj, ↓reduceIte, Option.map_some, ih w]
        congr 1
        funext i
        change (if h : i.val < Nat.clog 2 (n + 1) then
          P0.send r w (P0.stateCongest G r w) u ⟨i.val, h⟩ else false) =
          P0.send r w (P0.stateCongest G r w) u i
        have hi : i.val < Nat.clog 2 (n + 1) := i.isLt
        simp only [hi, ↓reduceDIte]
      · simp only [hadj, ↓reduceIte, Option.map_none]
  refine ⟨2 * heavyThreshold n + 1, FourCycleState n, P, ?_, fun G _ ↦ ?_⟩
  · have hsqrt : ((Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le n
      have hnn : (0 : ℝ) ≤ (Nat.sqrt n : ℕ) := Nat.cast_nonneg _
      calc ((Nat.sqrt n : ℕ) : ℝ) = (((Nat.sqrt n : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
            norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
    rw [fourCycleCongest_rounds_eq]
    push_cast
    linarith
  · have hrun : P.runCongest G (2 * heavyThreshold n + 1) =
        P0.runCongest G (2 * heavyThreshold n + 1) := by
      funext u
      simp only [NetworkProtocol.runCongest_eq, P, hstate G]
    rw [hrun]
    exact fourCycleCongest_solves n G

/-- **Open Problem 1a** (`main.tex:100-103`, ):
is there a randomized `CLIQUE` algorithm for triangle detection faster than `O(n^{0.158})` rounds
(i.e. `O(n^{0.158 - ε})` for some `ε > 0`)? -/
@[expose]
def OpenProblem1_TriangleDetectionCliqueFaster : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    HasRandCliqueDetection (completeGraph (Fin 3)) (fun n ↦ (n : ℝ) ^ ((158 : ℝ) / 1000 - ε))

/-- **Open Problem 1b** (`main.tex:100-103, 105`, ):
does triangle detection in `CLIQUE` require super-constant rounds (i.e. no `O(1)`-round randomized
`CLIQUE` algorithm exists)? -/
@[expose]
def OpenProblem1_TriangleDetectionCliqueSuperConstantLowerBound : Prop :=
  ¬ HasRandCliqueDetection (completeGraph (Fin 3)) (fun _ ↦ 1)

/-- **Open Problem 2** (`main.tex:160-163`, ):
can deterministic triangle listing in `CONGEST` be solved in optimal `O(n^{1/3} polylog n)`
rounds, matching the randomized complexity? -/
@[expose]
def OpenProblem2_OptimalDetTriangleListingCongest : Prop :=
  ∃ k : ℕ, HasDetCongestCliqueListing 3
    (fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ k)

/-- **Open Problem 3** (`main.tex:169-172`, ):
can triangle detection in `CONGEST` be solved in sub-polynomial (`O(n^α)` for every `α > 0`)
rounds (randomized or deterministic)? -/
@[expose]
def OpenProblem3_SubPolynomialTriangleDetectionCongest : Prop :=
  ∀ α : ℝ, 0 < α → HasRandCongestDetection (completeGraph (Fin 3)) (fun n ↦ (n : ℝ) ^ α)

/-- **Open Problem 4** (`main.tex:188-191`, ):
for `p ≥ 4`, can `p`-clique detection in `CLIQUE` be solved in `O(1)` rounds (or more generally,
what is its exact randomized/deterministic complexity)? -/
@[expose]
def OpenProblem4_CliqueDetectionCliqueConstant (p : ℕ) : Prop :=
  4 ≤ p → HasRandCliqueDetection (completeGraph (Fin p)) (fun _ ↦ 1)

/-- **Open Problem 5** (`main.tex:199-202`, ):
for `p > 4`, can `p`-clique detection in `CONGEST` match the `Õ(n^{1/2})` lower bound of
Czumaj–Konrad (strictly faster than `n^{1-2/p}` listing)? -/
@[expose]
def OpenProblem5_CliqueDetectionCongestSqrt (p : ℕ) : Prop :=
  4 < p → ∃ k : ℕ, HasRandCongestDetection (completeGraph (Fin p))
    (fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ k)

/-- **Open Problem 6** (`main.tex:213-216`, ):
for odd `p ≥ 3`, is there a constant-round (`O(1)`) `p`-cycle detection algorithm in `CLIQUE`? -/
@[expose]
def OpenProblem6_OddCycleConstantRoundClique (p : ℕ) : Prop :=
  Odd p → 3 ≤ p → HasRandCliqueDetection (cycleGraph p) (fun _ ↦ 1)

/-- **Open Problem 7** (`main.tex:231-234`, ):
for even `p ≥ 6`, can `p`-cycle detection in `CONGEST` be solved in `Õ(n^{1/2})` rounds,
matching the `Ω̃(n^{1/2})` lower bound? -/
@[expose]
def OpenProblem7_EvenCycleOptimalCongest (p : ℕ) : Prop :=
  Even p → 6 ≤ p → ∃ k : ℕ, HasRandCongestDetection (cycleGraph p)
    (fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ k)

end OpenProblems

/-! ### Part 4: Non-Degenerate Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-degenerate witness for `erdosC4FreeGraph`: at prime `p = 3`, the affine-plane
graph has `18` vertices, `27` edges, and is `C₄`-free. -/
theorem witness_erdosC4FreeGraph_prime3 :
    Fintype.card (AffinePlaneVertex 3) = 18 ∧
      (erdosC4FreeGraph 3).edgeFinset.card = 27 ∧
      (cycleGraph 4).Free (erdosC4FreeGraph 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨by rw [erdosC4FreeGraph_card_vertices]; norm_num,
    by rw [erdosC4FreeGraph_card_edges]; norm_num,
    erdosC4FreeGraph_free_c4 3⟩

/-- Concrete non-degenerate witness for `disjointnessGraph_contains_c4_iff` and
`triangle_detection_two_party_ecomplexity_le_two`: on `erdosC4FreeGraph 3` (`18` vertices, `27`
edges), the reduction graph contains `C₄` on overlapping inputs `x = y = 1^{27}`, is `C₄`-free on
disjoint inputs `(1^{27}, 0^{27})`, AND satisfies the 2-party triangle barrier (communication
complexity `≤ 2`). -/
theorem witness_disjointnessGraph_c4_and_triangle_barrier :
    let G := erdosC4FreeGraph 3
    let idx : Fin 27 ≃ G.edgeFinset := (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, erdosC4FreeGraph_card_edges]; norm_num)).symm
    (cycleGraph 4 ⊑ disjointnessGraph G idx (fun _ ↦ true) (fun _ ↦ true)) ∧
    ((cycleGraph 4).Free (disjointnessGraph G idx (fun _ ↦ true) (fun _ ↦ false))) ∧
    (Protocol.ecomplexity
      (fun (x y : Cslib.BitString 27) b ↦
        (b = true ↔ ¬ (disjointnessGraph G idx x y).CliqueFree 3))
      Set.univ Set.univ ≤ 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro G idx
  have hfree : (cycleGraph 4).Free G := erdosC4FreeGraph_free_c4 3
  refine ⟨?_, ?_, ?_⟩
  · rw [disjointnessGraph_contains_c4_iff G hfree idx]
    decide
  · intro hc4
    have hfalse := (disjointnessGraph_contains_c4_iff G hfree idx _ _).mp hc4
    have htrue : Cslib.Communication.disjointness
        (fun _ : Fin 27 ↦ true) (fun _ : Fin 27 ↦ false) = true := by decide
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · let side : AffinePlaneVertex 3 ⊕ AffinePlaneVertex 3 → Bool := fun w ↦
      match w with | Sum.inl _ => false | Sum.inr _ => true
    refine triangle_detection_two_party_ecomplexity_le_two (disjointnessGraph G idx) side ?_ ?_
    · intro x y₁ y₂ u v huv
      cases u <;> cases v <;> simp only [side, reduceCtorEq, or_self] at huv <;> rfl
    · intro x₁ x₂ y u v huv
      cases u <;> cases v <;> simp only [side, reduceCtorEq, or_self] at huv <;> rfl

/-- Concrete non-degenerate witness for the star-graph arboricity vs. maximum-degree separation:
`starGraph 5` on `6` vertices has maximum degree `5` and arboricity `1`. -/
theorem witness_starGraph_separation :
    (starGraph 5).maxDegree = 5 ∧ graphArboricity (starGraph 5) = 1 :=
  ⟨starGraph_maxDegree (by decide), starGraph_arboricity (by decide)⟩

/-- Concrete non-degenerate witness for `fourCycleCongestProtocol`: on `cycleGraph 4` some node
outputs `true` after `13` rounds, while on `pathGraph 4` every node outputs `false`. -/
theorem witness_fourCycleCongestProtocol :
    (∃ u : Fin 4,
      (fourCycleCongestProtocol 4).toNetworkProtocol.runCongest (cycleGraph 4) 13 u = true) ∧
    (∀ u : Fin 4,
      (fourCycleCongestProtocol 4).toNetworkProtocol.runCongest (pathGraph 4) 13 u = false) := by
  have hsqrt4 : Nat.sqrt 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.sqrt_eq]
  have hR : 2 * heavyThreshold 4 + 1 = 13 := by
    rw [fourCycleCongest_rounds_eq, hsqrt4]
  have hc4_sol := fourCycleCongest_solves 4 (cycleGraph 4)
  have hp4_sol := fourCycleCongest_solves 4 (pathGraph 4)
  rw [hR] at hc4_sol hp4_sol
  refine ⟨hc4_sol.2 ⟨SimpleGraph.Copy.id (cycleGraph 4)⟩, hp4_sol.1 ?_⟩
  exact SimpleGraph.isAcyclic_iff_free_cycleGraph.mp
    (SimpleGraph.isAcyclic_pathGraph 4) 4 (by decide)

end Witnesses

end Papers.arxiv_2203_06597
