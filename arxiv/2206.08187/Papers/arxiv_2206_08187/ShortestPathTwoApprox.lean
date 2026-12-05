module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2206_08187.ShortestPathDP
public import Papers.arxiv_2206_08187.SpecificGraphs

import Mathlib.Data.Fintype.BigOperators

/-!
# Two-Approximation Subroutine and Weight Rounding for Robust Shortest Path (Section 3.2)

This module formalizes the first two stages of the FPTAS proof in Section 3.2 (`main.tex:1052,
1062-1074`) of Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- **Path degree bound and `2`-approximation (`main.tex:1062`)**:
  - `isPath_degree_le_two` and `costMax_path_le_two_mul_robustCost` combine with
    `cor_ratio_paths_cycles` (Corollary 3) to show `c^{max}(P) ≤ 2 c(P)` for every simple path.
  - `twoApproxPathM` precomputes pairwise `dmax` edge weights in `n ^ 2 * σ ^ 2` ticks, runs
    Bellman-Ford on `(G, dmax)` in `O(n ^ 3)` ticks, bypasses cycles to obtain a simple `s-t` path
    `P_A`, and computes `A = c(P_A)` in `O(n * σ ^ 2)` ticks (`twoApproxPathM_spec`).
- **Weight rounding observations (`main.tex:1052, 1063-1074`)**:
  - `nearestRoundedDist_not_triangle`: nearest-multiple rounding violates the triangle inequality
    even on `ℝ`.
  - `dist_le_roundedDist`, `roundedDist_le_dist_add`, `robustCost_le_rounded`, and
    `rounded_le_robustCost_add`: ceiling rounding `d'(x, y) = ⌈d(x, y) / δ⌉₊ · δ` satisfies
    `d ≤ d' ≤ d + δ` and `c(P) ≤ c'(P) ≤ c(P) + n δ` for every simple path `P`.
-/

public section

namespace Papers.arxiv_2206_08187

open Cslib.Algorithms.Lean

/-- Universe-polymorphic sequential composition for `TimeM ℕ`. -/
private def taBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) : TimeM ℕ β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

/-- Universe-polymorphic tick prefix for `TimeM ℕ`. -/
private def taTick {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

/-- Agreement between `weightRobustCost dist dist_comm` and `robustCost`. -/
theorem weightRobustCost_dist_eq_robustCost {V M : Type*} [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) (G : SimpleGraph V) :
    weightRobustCost dist dist_comm U G = robustCost U G := by
  apply le_antisymm
  · rw [weightRobustCost_le_iff dist_comm hU]
    intro u hu
    have heq : weightCost dist dist_comm u G = graphCost u G := by
      classical
      rw [weightCost_eq_sum, graphCost_eq_sum]
    rw [heq]
    exact graphCost_le_robustCost hu G
  · rw [robustCost_le_iff hU]
    intro u hu
    have heq : graphCost u G = weightCost dist dist_comm u G := by
      classical
      rw [weightCost_eq_sum, graphCost_eq_sum]
    rw [heq]
    exact weightCost_le_weightRobustCost dist_comm hu G

/-! ### 1. Degree Bound for Simple Paths and `2`-Approximation via `dmax` Shortest Path -/

section TwoApproxPath

variable {V M : Type*}

/-- Classical adjacency finset of a vertex `v` in a graph `H`. -/
private noncomputable def adjFinset [Fintype V] (H : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (H.Adj v)

private theorem mem_adjFinset [Fintype V] (H : SimpleGraph V) (v w : V) :
    w ∈ adjFinset H v ↔ H.Adj v w := by
  classical
  simp [adjFinset]

/-- Structural degree invariant for any simple path `P : G.Walk i t`: vertices outside `P.support`
have no neighbors in `P.toSubgraph.spanningCoe`, the start vertex `i` has degree at most `1`, and
every vertex has degree at most `2`. -/
private theorem isPath_adjFinset_card [Fintype V] {G : SimpleGraph V} {i t : V}
    {P : G.Walk i t} (hP : P.IsPath) :
    (∀ v, v ∉ P.support → adjFinset P.toSubgraph.spanningCoe v = ∅) ∧
      (adjFinset P.toSubgraph.spanningCoe i).card ≤ 1 ∧
      (∀ v, (adjFinset P.toSubgraph.spanningCoe v).card ≤ 2) := by
  classical
  induction P with
  | nil =>
    rename_i a
    have hemp :
        ∀ v, adjFinset (SimpleGraph.Walk.nil : G.Walk a a).toSubgraph.spanningCoe v = ∅ := by
      intro v; ext w
      rw [mem_adjFinset]
      simp [SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Walk.toSubgraph]
    exact ⟨fun v _ ↦ hemp v, by rw [hemp]; simp, fun v ↦ by rw [hemp]; simp⟩
  | cons hadj P' ih =>
    rename_i a b c
    have hcons := (SimpleGraph.Walk.cons_isPath_iff hadj P').mp hP
    have hP' : P'.IsPath := hcons.1
    have ha_not : a ∉ P'.support := hcons.2
    obtain ⟨hout', hstart', hall'⟩ := ih hP'
    have hadj_iff : ∀ u v, (SimpleGraph.Walk.cons hadj P').toSubgraph.spanningCoe.Adj u v ↔
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ P'.toSubgraph.spanningCoe.Adj u v := by
      intro u v
      simp only [SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.Walk.toSubgraph,
        SimpleGraph.Subgraph.sup_adj, SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff]
      exact ⟨by rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h) <;> tauto,
        by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h) <;> tauto⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hva : v ≠ a := fun h ↦ hv (by simp [h])
      have hvP' : v ∉ P'.support := fun h ↦ hv (by simp [h])
      have hvb : v ≠ b := fun h ↦ hvP' (h ▸ P'.start_mem_support)
      ext w
      rw [mem_adjFinset, hadj_iff]
      simp only [hva, hvb, false_and, false_or, Finset.notMem_empty, iff_false]
      intro hw
      have hmem : w ∈ adjFinset P'.toSubgraph.spanningCoe v := (mem_adjFinset _ _ _).mpr hw
      rw [hout' v hvP'] at hmem
      exact Finset.notMem_empty w hmem
    · have hsub : adjFinset (SimpleGraph.Walk.cons hadj P').toSubgraph.spanningCoe a ⊆ {b} := by
        intro w hw
        rw [mem_adjFinset, hadj_iff] at hw
        rcases hw with ⟨_, rfl⟩ | ⟨hab, _⟩ | hP'w
        · simp
        · exact absurd hab hadj.ne
        · have hmem : w ∈ adjFinset P'.toSubgraph.spanningCoe a := (mem_adjFinset _ _ _).mpr hP'w
          rw [hout' a ha_not] at hmem
          exact absurd hmem (Finset.notMem_empty w)
      exact (Finset.card_le_card hsub).trans (by simp)
    · intro v
      by_cases hva : v = a
      · subst hva
        have hsub : adjFinset (SimpleGraph.Walk.cons hadj P').toSubgraph.spanningCoe v ⊆ {b} := by
          intro w hw
          rw [mem_adjFinset, hadj_iff] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨hvb, _⟩ | hP'w
          · simp
          · exact absurd hvb hadj.ne
          · have hmem : w ∈ adjFinset P'.toSubgraph.spanningCoe v := (mem_adjFinset _ _ _).mpr hP'w
            rw [hout' v ha_not] at hmem
            exact absurd hmem (Finset.notMem_empty w)
        exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases hvb : v = b
        · subst hvb
          have hsub : adjFinset (SimpleGraph.Walk.cons hadj P').toSubgraph.spanningCoe v ⊆
              insert a (adjFinset P'.toSubgraph.spanningCoe v) := by
            intro w hw
            rw [mem_adjFinset, hadj_iff] at hw
            rcases hw with ⟨hba, _⟩ | ⟨_, rfl⟩ | hP'w
            · exact absurd hba hadj.ne.symm
            · exact Finset.mem_insert_self w _
            · exact Finset.mem_insert_of_mem ((mem_adjFinset _ _ _).mpr hP'w)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        · have hsub : adjFinset (SimpleGraph.Walk.cons hadj P').toSubgraph.spanningCoe v ⊆
              adjFinset P'.toSubgraph.spanningCoe v := by
            intro w hw
            rw [mem_adjFinset, hadj_iff] at hw
            rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | hP'w
            · exact absurd h hva
            · exact absurd h hvb
            · exact (mem_adjFinset _ _ _).mpr hP'w
          exact (Finset.card_le_card hsub).trans (hall' v)

/-- Every vertex in the induced subgraph of a simple path `P` has degree at most `2`. -/
theorem isPath_degree_le_two [Fintype V] {G : SimpleGraph V} {i t : V} {P : G.Walk i t}
    (hP : P.IsPath) [DecidableRel P.toSubgraph.spanningCoe.Adj] (v : V) :
    P.toSubgraph.spanningCoe.degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : P.toSubgraph.spanningCoe.neighborFinset v = adjFinset P.toSubgraph.spanningCoe v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, mem_adjFinset]
  rw [heq]
  exact (isPath_adjFinset_card hP).2.2 v

/-- Applying Corollary 3 (`cor_ratio_paths_cycles`) to a simple path: `c^{max}(P) ≤ 2 c(P)`. -/
theorem costMax_path_le_two_mul_robustCost [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (hU : ∀ v, (U v).Nonempty) {G : SimpleGraph V} {i t : V}
    {P : G.Walk i t} (hP : P.IsPath) :
    costMax U P.toSubgraph.spanningCoe ≤ 2 * robustCost U P.toSubgraph.spanningCoe := by
  classical
  exact cor_ratio_paths_cycles hU P.toSubgraph.spanningCoe (isPath_degree_le_two hP)

/-- Monotonicity of `walkEdgeCost` under `SimpleGraph.Walk.bypass` for any non-negative edge weight
function `w : V → V → ℝ`. -/
private theorem walkEdgeCost_bypass_le [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ a b, 0 ≤ w a b) {i t : V} (p : G.Walk i t) :
    walkEdgeCost w id p.bypass ≤ walkEdgeCost w id p := by
  have hwalk_append : ∀ {a b c : V} (w₁ : G.Walk a b) (w₂ : G.Walk b c),
      walkEdgeCost w id (w₁.append w₂) = walkEdgeCost w id w₁ + walkEdgeCost w id w₂ := by
    intro a b c w₁ w₂
    induction w₁ with
    | nil => simp
    | cons hadj w₁' ih => simp [ih, add_assoc]
  have hwalk_nonneg : ∀ {a b : V} (q : G.Walk a b), 0 ≤ walkEdgeCost w id q := by
    intro a b q
    induction q with
    | nil => rw [walkEdgeCost_nil]
    | cons hadj q' ih =>
      rw [walkEdgeCost_cons]
      exact add_nonneg (hw_nonneg _ _) ih
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | cons hadj p' ih =>
    rename_i a b c
    rw [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hsplit := congrArg (walkEdgeCost w id) (p'.bypass.take_spec hs)
      rw [hwalk_append] at hsplit
      have h1 : walkEdgeCost w id (p'.bypass.dropUntil a hs) ≤ walkEdgeCost w id p'.bypass := by
        linarith [hwalk_nonneg (p'.bypass.takeUntil a hs)]
      rw [walkEdgeCost_cons, id_eq, id_eq]
      linarith [hw_nonneg a b]
    · simp only [walkEdgeCost_cons, id_eq]
      linarith

/-- Compute `dmax (locFinset loc) i j` in `σ ^ 2` ticks. -/
private noncomputable def dmaxPairM [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (i j : V) : TimeM ℕ ℝ :=
  let rec go : List (Fin σ) → ℝ → TimeM ℕ ℝ
    | [], acc => ⟨acc, 0⟩
    | ℓ :: rest, acc =>
        taBind (profileMaxM hσ fun ℓ' ↦ dist (loc i ℓ) (loc j ℓ')) fun v ↦
          go rest (max acc v)
  go (List.finRange σ) 0

private theorem dmaxPairM_spec [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (i j : V) :
    (dmaxPairM hσ loc i j).ret = dmax (locFinset loc) i j ∧
      (dmaxPairM hσ loc i j).time = σ ^ 2 := by
  have hgo : ∀ (l : List (Fin σ)) (acc : ℝ),
      (dmaxPairM.go hσ loc i j l acc).time = l.length * σ ∧
      acc ≤ (dmaxPairM.go hσ loc i j l acc).ret ∧
      (∀ ℓ ∈ l, ∀ ℓ' : Fin σ, dist (loc i ℓ) (loc j ℓ') ≤ (dmaxPairM.go hσ loc i j l acc).ret) ∧
      ((dmaxPairM.go hσ loc i j l acc).ret = acc ∨
        ∃ ℓ ∈ l, ∃ ℓ' : Fin σ,
          (dmaxPairM.go hσ loc i j l acc).ret = dist (loc i ℓ) (loc j ℓ')) := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨by simp [dmaxPairM.go], le_rfl, fun _ h ↦ absurd h List.not_mem_nil, Or.inl rfl⟩
    | cons ℓ rest ih =>
      intro acc
      have hpm := profileMaxM_spec hσ (fun ℓ' ↦ dist (loc i ℓ) (loc j ℓ'))
      obtain ⟨ht, hacc, hall, heq⟩ :=
        ih (max acc (profileMaxM hσ (fun ℓ' ↦ dist (loc i ℓ) (loc j ℓ'))).ret)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [dmaxPairM.go, taBind, hpm.2, ht, List.length_cons]; ring
      · exact (le_max_left _ _).trans hacc
      · intro k hk ℓ'
        rcases List.mem_cons.mp hk with rfl | hk'
        · have hle : dist (loc i k) (loc j ℓ') ≤
              (profileMaxM hσ (fun ℓ' ↦ dist (loc i k) (loc j ℓ'))).ret := by
            rw [hpm.1]
            exact le_profileMax hσ (fun ℓ' ↦ dist (loc i k) (loc j ℓ')) ℓ'
          exact hle.trans ((le_max_right _ _).trans hacc)
        · exact hall k hk' ℓ'
      · rcases heq with hm | ⟨k, hk, ℓ', hkeq⟩
        · rcases max_choice acc (profileMaxM hσ (fun ℓ' ↦ dist (loc i ℓ) (loc j ℓ'))).ret with
            h | h
          · exact Or.inl (hm.trans h)
          · obtain ⟨ℓ', hℓ'⟩ := exists_profileMax_attained hσ (fun k ↦ dist (loc i ℓ) (loc j k))
            refine Or.inr ⟨ℓ, List.mem_cons_self, ℓ', ?_⟩
            dsimp only [dmaxPairM.go, taBind]
            rw [hm, h, hpm.1, ← hℓ']
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, ℓ', hkeq⟩
  obtain ⟨ht, _, hall, heq⟩ := hgo (List.finRange σ) 0
  refine ⟨le_antisymm ?_ ?_, by simp [dmaxPairM, ht, sq]⟩
  · rcases heq with hzero | ⟨ℓ, _, ℓ', hdist⟩
    · rw [dmaxPairM, hzero]; exact dmax_nonneg _ _ _
    · rw [dmaxPairM, hdist]
      exact dist_le_dmax ((mem_locFinset_iff loc).mpr ⟨ℓ, rfl⟩)
        ((mem_locFinset_iff loc).mpr ⟨ℓ', rfl⟩)
  · rw [dmax_le_iff (locFinset_nonempty hσ loc i) (locFinset_nonempty hσ loc j)]
    intro x hx y hy
    obtain ⟨ℓ, rfl⟩ := (mem_locFinset_iff loc).mp hx
    obtain ⟨ℓ', rfl⟩ := (mem_locFinset_iff loc).mp hy
    exact hall ℓ (List.mem_finRange ℓ) ℓ'

/-- Precompute one row `j ↦ dmax (locFinset loc) i j` in `n * σ ^ 2` ticks. -/
private noncomputable def precomputeDmaxRowM [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (i : V) : List V → (V → ℝ) → TimeM ℕ (V → ℝ)
  | [], acc => ⟨acc, 0⟩
  | j :: rest, acc => by
      classical
      exact taBind (dmaxPairM hσ loc i j) fun val ↦
        precomputeDmaxRowM hσ loc i rest (Function.update acc j val)

private theorem precomputeDmaxRowM_spec [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (i : V) (l : List V) (acc : V → ℝ) :
    (precomputeDmaxRowM hσ loc i l acc).time = l.length * σ ^ 2 ∧
      (∀ j ∈ l, (precomputeDmaxRowM hσ loc i l acc).ret j = dmax (locFinset loc) i j) ∧
      (∀ j ∉ l, (precomputeDmaxRowM hσ loc i l acc).ret j = acc j) := by
  classical
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [precomputeDmaxRowM], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | cons j rest ih =>
    have hp := dmaxPairM_spec hσ loc i j
    obtain ⟨ht, hmem, hnot⟩ := ih (Function.update acc j (dmaxPairM hσ loc i j).ret)
    refine ⟨by simp only [precomputeDmaxRowM, taBind, hp.2, ht, List.length_cons]; ring, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · by_cases hkr : k ∈ rest
        · exact hmem k hkr
        · simp only [precomputeDmaxRowM, taBind]
          rw [hnot k hkr, Function.update_self, hp.1]
      · exact hmem k hk'
    · intro k hk
      have hkne : k ≠ j := fun h ↦ hk (h ▸ List.mem_cons_self)
      have hkr : k ∉ rest := fun h ↦ hk (List.mem_cons_of_mem _ h)
      simp only [precomputeDmaxRowM, taBind]
      rw [hnot k hkr, Function.update_of_ne hkne]

/-- Precompute the full `V × V` matrix of `dmax` edge weights in `n ^ 2 * σ ^ 2` ticks. -/
private noncomputable def precomputeDmaxM [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) : TimeM ℕ (V → V → ℝ) := by
  classical
  let rec goAll : List V → (V → V → ℝ) → TimeM ℕ (V → V → ℝ)
    | [], acc => ⟨acc, 0⟩
    | i :: rest, acc =>
        taBind (precomputeDmaxRowM hσ loc i (Finset.univ : Finset V).toList (fun _ ↦ 0)) fun row ↦
          goAll rest (Function.update acc i row)
  exact goAll (Finset.univ : Finset V).toList (fun _ _ ↦ 0)

private theorem precomputeDmaxM_spec [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) :
    (precomputeDmaxM hσ loc).ret = dmax (locFinset loc) ∧
      (precomputeDmaxM hσ loc).time = Fintype.card V ^ 2 * σ ^ 2 := by
  classical
  have hall : ∀ (l : List V) (acc : V → V → ℝ),
      (precomputeDmaxM.goAll hσ loc l acc).time = l.length * (Fintype.card V * σ ^ 2) ∧
      (∀ i ∈ l, ∀ j, (precomputeDmaxM.goAll hσ loc l acc).ret i j = dmax (locFinset loc) i j) ∧
      (∀ i ∉ l, (precomputeDmaxM.goAll hσ loc l acc).ret i = acc i) := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨by simp [precomputeDmaxM.goAll], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
    | cons i rest ih =>
      intro acc
      obtain ⟨htr, hmemr, _⟩ :=
        precomputeDmaxRowM_spec hσ loc i (Finset.univ : Finset V).toList (fun _ ↦ 0)
      have hlen_u : (Finset.univ : Finset V).toList.length = Fintype.card V := by
        rw [Finset.length_toList, Finset.card_univ]
      rw [hlen_u] at htr
      obtain ⟨ht, hmem, hnot⟩ := ih (Function.update acc i
        (precomputeDmaxRowM hσ loc i (Finset.univ : Finset V).toList (fun _ ↦ 0)).ret)
      refine ⟨by simp only [precomputeDmaxM.goAll, taBind, htr, ht, List.length_cons]; ring,
        ?_, ?_⟩
      · intro k hk j
        rcases List.mem_cons.mp hk with rfl | hk'
        · by_cases hkr : k ∈ rest
          · exact hmem k hkr j
          · simp only [precomputeDmaxM.goAll, taBind]
            rw [hnot k hkr, Function.update_self]
            exact hmemr j (Finset.mem_toList.mpr (Finset.mem_univ j))
        · exact hmem k hk' j
      · intro k hk
        have hkne : k ≠ i := fun h ↦ hk (h ▸ List.mem_cons_self)
        have hkr : k ∉ rest := fun h ↦ hk (List.mem_cons_of_mem _ h)
        simp only [precomputeDmaxM.goAll, taBind]
        rw [hnot k hkr, Function.update_of_ne hkne]
  obtain ⟨ht, hmem, _⟩ := hall (Finset.univ : Finset V).toList (fun _ _ ↦ 0)
  have hlen_u : (Finset.univ : Finset V).toList.length = Fintype.card V := by
    rw [Finset.length_toList, Finset.card_univ]
  refine ⟨funext fun i ↦ funext fun j ↦ hmem i (Finset.mem_toList.mpr (Finset.mem_univ i)) j, ?_⟩
  simp only [precomputeDmaxM, ht, hlen_u]; ring

/-- Entry of the deterministic Bellman-Ford table on `(G, w)` at layer `κ` and vertex `i`. -/
private structure BFEntry (G : SimpleGraph V) (w : V → V → ℝ) (t i : V) (κ : ℕ) where
  cost : ℝ
  walk : G.Walk i t
  walk_length_le : walk.length ≤ κ
  cost_eq : walkEdgeCost w id walk = cost

/-- Pick the lower-cost `BFEntry` between an optional accumulator and a new candidate. -/
private noncomputable def bfChoose {G : SimpleGraph V} {w : V → V → ℝ} {t i : V} {κ : ℕ}
    (acc : Option (BFEntry G w t i κ)) (cand : BFEntry G w t i κ) :
    Option (BFEntry G w t i κ) := by
  classical
  exact match acc with
  | none => some cand
  | some cur => if cand.cost < cur.cost then some cand else some cur

private theorem bfChoose_le_cand {G : SimpleGraph V} {w : V → V → ℝ} {t i : V} {κ : ℕ}
    (acc : Option (BFEntry G w t i κ)) (cand : BFEntry G w t i κ) :
    ∃ e, bfChoose acc cand = some e ∧ e.cost ≤ cand.cost := by
  classical
  cases acc with
  | none => exact ⟨cand, rfl, le_rfl⟩
  | some cur =>
    simp only [bfChoose]
    split_ifs with hlt
    · exact ⟨cand, rfl, le_rfl⟩
    · exact ⟨cur, rfl, not_lt.mp hlt⟩

private theorem bfChoose_le_acc {G : SimpleGraph V} {w : V → V → ℝ} {t i : V} {κ : ℕ}
    {acc : Option (BFEntry G w t i κ)} {e₀ : BFEntry G w t i κ} (hacc : acc = some e₀)
    (cand : BFEntry G w t i κ) :
    ∃ e, bfChoose acc cand = some e ∧ e.cost ≤ e₀.cost := by
  classical
  subst hacc
  simp only [bfChoose]
  split_ifs with hlt
  · exact ⟨cand, rfl, hlt.le⟩
  · exact ⟨e₀, rfl, le_rfl⟩

/-- Relax all neighbors `j ∈ l` of vertex `i` in Bellman-Ford round `κ + 1`. -/
private noncomputable def bfRelaxNbrsM (G : SimpleGraph V) (w : V → V → ℝ) (t : V) (κ : ℕ)
    (prev : ∀ j : V, Option (BFEntry G w t j κ)) (i : V) :
    List V → Option (BFEntry G w t i (κ + 1)) → TimeM ℕ (Option (BFEntry G w t i (κ + 1)))
  | [], acc => ⟨acc, 0⟩
  | j :: rest, acc => by
      classical
      exact taTick 1 <|
        if hadj : G.Adj i j then
          match prev j with
          | none => bfRelaxNbrsM G w t κ prev i rest acc
          | some ej =>
              let cand : BFEntry G w t i (κ + 1) := {
                cost := w i j + ej.cost
                walk := SimpleGraph.Walk.cons hadj ej.walk
                walk_length_le := Nat.succ_le_succ ej.walk_length_le
                cost_eq := by rw [walkEdgeCost_cons, id_eq, id_eq, ej.cost_eq]
              }
              bfRelaxNbrsM G w t κ prev i rest (bfChoose acc cand)
        else
          bfRelaxNbrsM G w t κ prev i rest acc

private theorem bfRelaxNbrsM_spec (G : SimpleGraph V) (w : V → V → ℝ) (t : V) (κ : ℕ)
    (prev : ∀ j : V, Option (BFEntry G w t j κ)) (i : V) (l : List V)
    (acc : Option (BFEntry G w t i (κ + 1))) :
    (bfRelaxNbrsM G w t κ prev i l acc).time = l.length ∧
      (∀ e₀, acc = some e₀ →
        ∃ e, (bfRelaxNbrsM G w t κ prev i l acc).ret = some e ∧ e.cost ≤ e₀.cost) ∧
      (∀ j ∈ l, G.Adj i j → ∀ (ej : BFEntry G w t j κ), prev j = some ej →
        ∃ e, (bfRelaxNbrsM G w t κ prev i l acc).ret = some e ∧
          e.cost ≤ w i j + ej.cost) := by
  classical
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [bfRelaxNbrsM], fun e₀ h ↦ ⟨e₀, h, le_rfl⟩,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons j rest ih =>
    simp only [bfRelaxNbrsM, taTick]
    split_ifs with hadj
    · cases hpj : prev j with
      | none =>
        obtain ⟨htr, haccr, hmemr⟩ := ih acc
        refine ⟨by rw [htr, List.length_cons]; omega, haccr, fun j' hj' hadj' ej' hpj' ↦ ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hj''
        · rw [hpj] at hpj'; cases hpj'
        · exact hmemr j' hj'' hadj' ej' hpj'
      | some ej =>
        let cand : BFEntry G w t i (κ + 1) := {
          cost := w i j + ej.cost
          walk := SimpleGraph.Walk.cons hadj ej.walk
          walk_length_le := Nat.succ_le_succ ej.walk_length_le
          cost_eq := by rw [walkEdgeCost_cons, id_eq, id_eq, ej.cost_eq]
        }
        obtain ⟨htr, haccr, hmemr⟩ := ih (bfChoose acc cand)
        refine ⟨by rw [htr, List.length_cons]; omega, ?_, ?_⟩
        · intro e₀ he₀
          obtain ⟨e1, he1, hle1⟩ := bfChoose_le_acc he₀ cand
          obtain ⟨e, he, hle⟩ := haccr e1 he1
          exact ⟨e, he, hle.trans hle1⟩
        · intro j' hj' hadj' ej' hpj'
          rcases List.mem_cons.mp hj' with rfl | hj''
          · rw [hpj] at hpj'
            have hej_eq : ej = ej' := Option.some.inj hpj'
            subst hej_eq
            obtain ⟨e1, he1, hle1⟩ := bfChoose_le_cand acc cand
            obtain ⟨e, he, hle⟩ := haccr e1 he1
            exact ⟨e, he, hle.trans hle1⟩
          · exact hmemr j' hj'' hadj' ej' hpj'
    · obtain ⟨htr, haccr, hmemr⟩ := ih acc
      refine ⟨by rw [htr, List.length_cons]; omega, haccr, fun j' hj' hadj' ej' hpj' ↦ ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hj''
      · exact absurd hadj' hadj
      · exact hmemr j' hj'' hadj' ej' hpj'

/-- Lift an optional `BFEntry` from length bound `κ` to `κ + 1`. -/
private def bfLiftOption {G : SimpleGraph V} {w : V → V → ℝ} {t i : V} {κ : ℕ}
    (o : Option (BFEntry G w t i κ)) : Option (BFEntry G w t i (κ + 1)) :=
  o.map fun e ↦ {
    cost := e.cost
    walk := e.walk
    walk_length_le := Nat.le_succ_of_le e.walk_length_le
    cost_eq := e.cost_eq
  }

/-- Compute one full Bellman-Ford relaxation round across all vertices `l : List V`. -/
private noncomputable def bfLayerM [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (t : V)
    (κ : ℕ) (prev : ∀ j : V, Option (BFEntry G w t j κ)) :
    List V → (∀ i : V, Option (BFEntry G w t i (κ + 1))) →
    TimeM ℕ (∀ i : V, Option (BFEntry G w t i (κ + 1)))
  | [], acc => ⟨acc, 0⟩
  | i :: rest, acc => by
      classical
      exact taBind (bfRelaxNbrsM G w t κ prev i (Finset.univ : Finset V).toList
          (bfLiftOption (prev i))) fun res ↦
        bfLayerM G w t κ prev rest (Function.update acc i res)

private theorem bfLayerM_spec [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (t : V) (κ : ℕ)
    (prev : ∀ j : V, Option (BFEntry G w t j κ))
    (hopt_prev : ∀ (i : V) (p : G.Walk i t), p.length ≤ κ →
      ∃ e : BFEntry G w t i κ, prev i = some e ∧ e.cost ≤ walkEdgeCost w id p)
    (l : List V) (acc : ∀ i : V, Option (BFEntry G w t i (κ + 1))) :
    (bfLayerM G w t κ prev l acc).time = l.length * Fintype.card V ∧
      (∀ i ∈ l, ∀ p : G.Walk i t, p.length ≤ κ + 1 →
        ∃ e : BFEntry G w t i (κ + 1), (bfLayerM G w t κ prev l acc).ret i = some e ∧
          e.cost ≤ walkEdgeCost w id p) ∧
      (∀ i ∉ l, (bfLayerM G w t κ prev l acc).ret i = acc i) := by
  classical
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [bfLayerM], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | cons i rest ih =>
    obtain ⟨htn, haccn, hmemn⟩ :=
      bfRelaxNbrsM_spec G w t κ prev i (Finset.univ : Finset V).toList (bfLiftOption (prev i))
    have hlen_u : (Finset.univ : Finset V).toList.length = Fintype.card V := by
      rw [Finset.length_toList, Finset.card_univ]
    rw [hlen_u] at htn
    obtain ⟨htr, hmemr, hnotr⟩ := ih (Function.update acc i
      (bfRelaxNbrsM G w t κ prev i (Finset.univ : Finset V).toList (bfLiftOption (prev i))).ret)
    refine ⟨by simp only [bfLayerM, taBind, htn, htr, List.length_cons]; ring, ?_, ?_⟩
    · intro v hv p hplen
      rcases List.mem_cons.mp hv with rfl | hv'
      · by_cases hvr : v ∈ rest
        · exact hmemr v hvr p hplen
        · simp only [bfLayerM, taBind]
          rw [hnotr v hvr, Function.update_self]
          by_cases hle : p.length ≤ κ
          · obtain ⟨ep, hep_eq, hep_le⟩ := hopt_prev v p hle
            have hinit_eq : bfLiftOption (prev v) = some {
                cost := ep.cost, walk := ep.walk,
                walk_length_le := Nat.le_succ_of_le ep.walk_length_le,
                cost_eq := ep.cost_eq } := by
              simp [bfLiftOption, hep_eq]
            obtain ⟨e, he, hle'⟩ := haccn _ hinit_eq
            exact ⟨e, he, hle'.trans hep_le⟩
          · cases p with
            | nil => simp at hle
            | cons hadj p' =>
              rename_i j
              have hp'len : p'.length ≤ κ := by simp at hplen; omega
              obtain ⟨ej, hej_eq, hej_le⟩ := hopt_prev j p' hp'len
              obtain ⟨e, he, hle'⟩ :=
                hmemn j (Finset.mem_toList.mpr (Finset.mem_univ j)) hadj ej hej_eq
              refine ⟨e, he, hle'.trans ?_⟩
              simp only [walkEdgeCost_cons, id_eq]
              linarith
      · exact hmemr v hv' p hplen
    · intro v hv
      have hvne : v ≠ i := fun h ↦ hv (h ▸ List.mem_cons_self)
      have hvr : v ∉ rest := fun h ↦ hv (List.mem_cons_of_mem _ h)
      simp only [bfLayerM, taBind]
      rw [hnotr v hvr, Function.update_of_ne hvne]

/-- Bellman-Ford shortest `i → t` walk DP on `(G, w)` over `κ` edge-relaxation rounds. -/
private noncomputable def bellmanFordM [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (t : V) :
    ∀ κ : ℕ, TimeM ℕ (∀ i : V, Option (BFEntry G w t i κ))
  | 0 => by
      classical
      exact taTick (Fintype.card V) ⟨fun i ↦
        if hit : i = t then
          some {
            cost := 0
            walk := hit ▸ SimpleGraph.Walk.nil
            walk_length_le := by subst hit; exact le_rfl
            cost_eq := by subst hit; exact walkEdgeCost_nil w id i
          }
        else none, 0⟩
  | κ + 1 => by
      classical
      exact taBind (bellmanFordM G w t κ) fun prev ↦
        bfLayerM G w t κ prev (Finset.univ : Finset V).toList (fun _ ↦ none)

private theorem bellmanFordM_spec [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (t : V)
    (κ : ℕ) :
    (bellmanFordM G w t κ).time = Fintype.card V + κ * Fintype.card V ^ 2 ∧
      ∀ i : V, ∀ p : G.Walk i t, p.length ≤ κ →
        ∃ e : BFEntry G w t i κ, (bellmanFordM G w t κ).ret i = some e ∧
          e.cost ≤ walkEdgeCost w id p := by
  classical
  induction κ with
  | zero =>
    refine ⟨by simp [bellmanFordM, taTick], fun i p hlen ↦ ?_⟩
    cases p with
    | nil =>
      let e0 : BFEntry G w t t 0 := {
        cost := 0
        walk := .nil
        walk_length_le := le_rfl
        cost_eq := walkEdgeCost_nil w id t
      }
      refine ⟨e0, ?_, ?_⟩
      · simp [bellmanFordM, taTick, e0]
      · simp [e0, walkEdgeCost_nil]
    | cons _ _ => simp at hlen
  | succ κ ih =>
    obtain ⟨ht_prev, hopt_prev⟩ := ih
    obtain ⟨htall, hmemall, _⟩ := bfLayerM_spec G w t κ (bellmanFordM G w t κ).ret hopt_prev
      (Finset.univ : Finset V).toList (fun _ ↦ none)
    have hlen_u : (Finset.univ : Finset V).toList.length = Fintype.card V := by
      rw [Finset.length_toList, Finset.card_univ]
    refine ⟨?_, fun i p hplen ↦ hmemall i (Finset.mem_toList.mpr (Finset.mem_univ i)) p hplen⟩
    simp only [bellmanFordM, taBind, ht_prev, htall, hlen_u]
    ring

/-- Evaluate `walkProfile hσ d loc w` along a walk `w` in `w.length * σ ^ 2` ticks. -/
private noncomputable def walkProfileM {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) {G : SimpleGraph V} :
    ∀ {i t : V}, G.Walk i t → TimeM ℕ (Fin σ → ℝ)
  | _, _, .nil => ⟨fun _ ↦ 0, 0⟩
  | i, _, .cons (v := j) _ w =>
      taBind (walkProfileM hσ d loc w) fun p' ↦ profileExtendM hσ d loc i j p'

private theorem walkProfileM_spec {σ : ℕ} (hσ : 0 < σ) (d : M → M → ℝ)
    (loc : V → Fin σ → M) {G : SimpleGraph V} {i t : V} (w : G.Walk i t) :
    (walkProfileM hσ d loc w).ret = walkProfile hσ d loc w ∧
      (walkProfileM hσ d loc w).time = w.length * σ ^ 2 := by
  induction w with
  | nil => exact ⟨(walkProfile_nil hσ d loc _).symm, by simp [walkProfileM]⟩
  | cons hadj w' ih =>
    rename_i a b c
    have hext := profileExtendM_spec hσ d loc a b (walkProfile hσ d loc w')
    refine ⟨?_, ?_⟩
    · simp only [walkProfileM, taBind, ih.1, walkProfile_cons]
      exact hext.1
    · have hext' := profileExtendM_spec hσ d loc a b (walkProfileM hσ d loc w').ret
      simp only [walkProfileM, taBind, ih.2, hext'.2, SimpleGraph.Walk.length_cons]
      ring

/-- Executable `2`-approximation subroutine for `ROBUST-Δ-SP` (`main.tex:1062`): precomputes
`dmax`, computes a `dmax`-shortest `s-t` path `P_A` via Bellman-Ford + `Walk.bypass`, and computes
its exact robust cost `A = c(P_A)`. -/
noncomputable def twoApproxPathM [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) :
    TimeM ℕ (Option ({ P : G.Walk s t // P.IsPath } × ℝ)) := by
  classical
  exact taBind (precomputeDmaxM hσ loc) fun wDmax ↦
    taBind (bellmanFordM G wDmax t (Fintype.card V - 1)) fun table ↦
      match table s with
      | none => ⟨none, 0⟩
      | some e =>
          let P : { P : G.Walk s t // P.IsPath } := ⟨e.walk.bypass, e.walk.bypass_isPath⟩
          taTick ((e.walk.length + 1) ^ 2) <|
            taBind (walkProfileM hσ dist loc P.1) fun prof ↦
              taBind (profileMaxM hσ prof) fun A ↦ ⟨some (P, A), 0⟩

/-- Correctness and `O(n ^ 3 * σ ^ 2)` runtime of `twoApproxPathM` (`main.tex:1062`):
returns a simple `s-t` path `P_A` with `A = c(P_A)` satisfying `A ≤ 2 * c(P)` for every simple
`s-t` path `P`, in at most `4 * n ^ 3 * σ ^ 2` ticks. -/
theorem twoApproxPathM_spec [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) :
    (twoApproxPathM hσ loc G s t).time ≤ 4 * Fintype.card V ^ 3 * σ ^ 2 ∧
      ((G.Reachable s t →
          ∃ P_A : { P : G.Walk s t // P.IsPath }, ∃ A : ℝ,
            (twoApproxPathM hσ loc G s t).ret = some (P_A, A) ∧
            A = robustCost (locFinset loc) P_A.1.toSubgraph.spanningCoe ∧
            ∀ P : G.Walk s t, P.IsPath →
              A ≤ 2 * robustCost (locFinset loc) P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (twoApproxPathM hσ loc G s t).ret = none)) := by
  classical
  have hdmax := precomputeDmaxM_spec hσ loc
  set wDmax := (precomputeDmaxM hσ loc).ret
  have hbf := bellmanFordM_spec G wDmax t (Fintype.card V - 1)
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hσ_ge : 1 ≤ σ := hσ
  have hσsq_ge : 1 ≤ σ ^ 2 := Nat.one_le_pow 2 σ hσ_ge
  have hbase_time : Fintype.card V ^ 2 * σ ^ 2 +
      (Fintype.card V + (Fintype.card V - 1) * Fintype.card V ^ 2) ≤
      2 * (Fintype.card V ^ 3 * σ ^ 2) := by
    set n := Fintype.card V
    have h1 : n ^ 2 * σ ^ 2 ≤ n ^ 3 * σ ^ 2 := by
      have : n ^ 2 ≤ n ^ 3 := by
        calc n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn_pos
          _ = n ^ 3 := by ring
      exact Nat.mul_le_mul_right _ this
    have h2 : n + (n - 1) * n ^ 2 ≤ n ^ 3 := by
      cases hn : n with
      | zero => omega
      | succ k =>
        have hk : k + 1 + k * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
        simpa using hk
    have h3 : n + (n - 1) * n ^ 2 ≤ n ^ 3 * σ ^ 2 := by
      calc n + (n - 1) * n ^ 2 ≤ n ^ 3 := h2
        _ = n ^ 3 * 1 := (Nat.mul_one _).symm
        _ ≤ n ^ 3 * σ ^ 2 := Nat.mul_le_mul_left _ hσsq_ge
    calc n ^ 2 * σ ^ 2 + (n + (n - 1) * n ^ 2)
        ≤ n ^ 3 * σ ^ 2 + n ^ 3 * σ ^ 2 := Nat.add_le_add h1 h3
      _ = 2 * (n ^ 3 * σ ^ 2) := by ring
  cases htab : (bellmanFordM G wDmax t (Fintype.card V - 1)).ret s with
  | none =>
    refine ⟨?_, ?_, fun _ ↦ by simp [twoApproxPathM, taBind, wDmax, htab]⟩
    · simp only [twoApproxPathM, taBind, wDmax, htab, hdmax.2, hbf.1, add_zero]
      calc Fintype.card V ^ 2 * σ ^ 2 +
            (Fintype.card V + (Fintype.card V - 1) * Fintype.card V ^ 2)
          ≤ 2 * (Fintype.card V ^ 3 * σ ^ 2) := hbase_time
        _ ≤ 4 * (Fintype.card V ^ 3 * σ ^ 2) := by omega
        _ = 4 * Fintype.card V ^ 3 * σ ^ 2 := by ring
    · intro hreach
      obtain ⟨w⟩ := hreach
      have hPlen : w.bypass.length ≤ Fintype.card V - 1 := by
        have := w.bypass_isPath.length_lt; omega
      obtain ⟨e, he, _⟩ := hbf.2 s w.bypass hPlen
      rw [htab] at he
      cases he
  | some e =>
    set P_A : { P : G.Walk s t // P.IsPath } := ⟨e.walk.bypass, e.walk.bypass_isPath⟩
    have hwp := walkProfileM_spec hσ dist loc P_A.1
    have hpm := profileMaxM_spec hσ (walkProfileM hσ dist loc P_A.1).ret
    have htime : (twoApproxPathM hσ loc G s t).time ≤ 4 * Fintype.card V ^ 3 * σ ^ 2 := by
      have hLHS : (twoApproxPathM hσ loc G s t).time =
          Fintype.card V ^ 2 * σ ^ 2 +
            (Fintype.card V + (Fintype.card V - 1) * Fintype.card V ^ 2 +
              ((e.walk.length + 1) ^ 2 + (P_A.1.length * σ ^ 2 + σ))) := by
        dsimp only [twoApproxPathM, taBind, taTick]
        rw [show (precomputeDmaxM hσ loc).ret = wDmax from rfl, hdmax.2, hbf.1, htab]
        dsimp only [taBind, taTick]
        rw [show e.walk.bypass = P_A.1 from rfl, hwp.2, hpm.2, add_zero]
      rw [hLHS]
      have hwalk_le : e.walk.length + 1 ≤ Fintype.card V := by have := e.walk_length_le; omega
      have hsq : (e.walk.length + 1) ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hwalk_le 2
      have hsq_le : (e.walk.length + 1) ^ 2 ≤ Fintype.card V ^ 3 * σ ^ 2 := by
        calc (e.walk.length + 1) ^ 2 ≤ Fintype.card V ^ 2 := hsq
          _ ≤ Fintype.card V ^ 3 := by
              calc Fintype.card V ^ 2 = Fintype.card V ^ 2 * 1 := (Nat.mul_one _).symm
                _ ≤ Fintype.card V ^ 2 * Fintype.card V := Nat.mul_le_mul_left _ hn_pos
                _ = Fintype.card V ^ 3 := by ring
          _ = Fintype.card V ^ 3 * 1 := (Nat.mul_one _).symm
          _ ≤ Fintype.card V ^ 3 * σ ^ 2 := Nat.mul_le_mul_left _ hσsq_ge
      have hPlen : P_A.1.length ≤ Fintype.card V - 1 := by have := P_A.2.length_lt; omega
      have hprof_le : P_A.1.length * σ ^ 2 + σ ≤ Fintype.card V ^ 3 * σ ^ 2 := by
        have hσ_le : σ ≤ σ ^ 2 := by nlinarith
        have h1 : P_A.1.length * σ ^ 2 + σ ≤ (Fintype.card V - 1) * σ ^ 2 + σ ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hPlen) hσ_le
        have h2 : (Fintype.card V - 1) * σ ^ 2 + σ ^ 2 = Fintype.card V * σ ^ 2 := by
          cases hn : Fintype.card V with
          | zero => omega
          | succ k => simp; ring
        have h3 : Fintype.card V ≤ Fintype.card V ^ 3 := by
          calc Fintype.card V = Fintype.card V * 1 := (Nat.mul_one _).symm
            _ ≤ Fintype.card V * Fintype.card V ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (Fintype.card V) hn_pos)
            _ = Fintype.card V ^ 3 := by ring
        calc P_A.1.length * σ ^ 2 + σ ≤ Fintype.card V * σ ^ 2 := h2 ▸ h1
          _ ≤ Fintype.card V ^ 3 * σ ^ 2 := Nat.mul_le_mul_right _ h3
      calc Fintype.card V ^ 2 * σ ^ 2 +
            (Fintype.card V + (Fintype.card V - 1) * Fintype.card V ^ 2 +
              ((e.walk.length + 1) ^ 2 + (P_A.1.length * σ ^ 2 + σ)))
          = (Fintype.card V ^ 2 * σ ^ 2 +
              (Fintype.card V + (Fintype.card V - 1) * Fintype.card V ^ 2)) +
              (e.walk.length + 1) ^ 2 + (P_A.1.length * σ ^ 2 + σ) := by ring
        _ ≤ 2 * (Fintype.card V ^ 3 * σ ^ 2) +
              Fintype.card V ^ 3 * σ ^ 2 + Fintype.card V ^ 3 * σ ^ 2 :=
            Nat.add_le_add (Nat.add_le_add hbase_time hsq_le) hprof_le
        _ = 4 * Fintype.card V ^ 3 * σ ^ 2 := by ring
    refine ⟨htime, ?_, fun hnot ↦ absurd ⟨e.walk⟩ hnot⟩
    intro _
    set A := (profileMaxM hσ (walkProfileM hσ dist loc P_A.1).ret).ret
    have hAeq : A = robustCost (locFinset loc) P_A.1.toSubgraph.spanningCoe := by
      calc A = profileMax hσ (walkProfileM hσ dist loc P_A.1).ret := hpm.1
        _ = profileMax hσ (walkProfile hσ dist loc P_A.1) := by rw [hwp.1]
        _ = weightRobustCost dist dist_comm (locFinset loc) P_A.1.toSubgraph.spanningCoe :=
            profileMax_walkProfile_eq_weightRobustCost_of_isPath hσ dist dist_comm loc P_A.2
        _ = robustCost (locFinset loc) P_A.1.toSubgraph.spanningCoe :=
            weightRobustCost_dist_eq_robustCost (locFinset_nonempty hσ loc) _
    refine ⟨P_A, A, by simp [twoApproxPathM, taBind, taTick, wDmax, htab, P_A, A], hAeq, ?_⟩
    intro P hP
    have hPlen : P.length ≤ Fintype.card V - 1 := by have := hP.length_lt; omega
    obtain ⟨e', he', he'_le⟩ := hbf.2 s P hPlen
    rw [htab] at he'
    have he_eq : e = e' := Option.some.inj he'
    subst he_eq
    have hcostMax_eq : ∀ (Q : G.Walk s t), Q.IsPath →
        walkEdgeCost (dmax (locFinset loc)) id Q =
          costMax (locFinset loc) Q.toSubgraph.spanningCoe := by
      intro Q hQ
      rw [walkEdgeCost_eq_weightCost_of_isPath (dmax (locFinset loc)) (dmax_comm _) id hQ,
        costMax_eq_sum, weightCost_eq_sum]
      refine Finset.sum_congr rfl fun e_s _ ↦ ?_
      induction e_s using Sym2.ind with
      | _ x y => simp [sym2Weight_mk]
    have hw_eq : wDmax = dmax (locFinset loc) := hdmax.1
    have hPA_costMax : costMax (locFinset loc) P_A.1.toSubgraph.spanningCoe ≤
        costMax (locFinset loc) P.toSubgraph.spanningCoe := by
      rw [← hcostMax_eq P_A.1 P_A.2, ← hcostMax_eq P hP]
      have h1 : walkEdgeCost (dmax (locFinset loc)) id e.walk.bypass ≤
          walkEdgeCost (dmax (locFinset loc)) id e.walk :=
        walkEdgeCost_bypass_le (dmax_nonneg (locFinset loc)) e.walk
      have h2 : walkEdgeCost (dmax (locFinset loc)) id e.walk = e.cost := by
        rw [← hw_eq]; exact e.cost_eq
      have h3 : e.cost ≤ walkEdgeCost (dmax (locFinset loc)) id P := by
        rw [← hw_eq]; exact he'_le
      exact h1.trans (h2.trans_le h3)
    calc A = robustCost (locFinset loc) P_A.1.toSubgraph.spanningCoe := hAeq
      _ ≤ costMax (locFinset loc) P_A.1.toSubgraph.spanningCoe :=
          robustCost_le_costMax (locFinset_nonempty hσ loc) _
      _ ≤ costMax (locFinset loc) P.toSubgraph.spanningCoe := hPA_costMax
      _ ≤ 2 * robustCost (locFinset loc) P.toSubgraph.spanningCoe :=
          costMax_path_le_two_mul_robustCost (locFinset_nonempty hσ loc) hP

end TwoApproxPath

/-! ### 2. Weight Rounding and the Four Observations (`main.tex:1052, 1063-1074`) -/

section RoundingObservations

variable {V M : Type*} [PseudoMetricSpace M]

/-- Nearest-multiple rounding (`main.tex:1052`), rounding `dist x y` to the closest integer
multiple of `δ`. -/
noncomputable def nearestRoundedDist (δ : ℝ) (x y : M) : ℝ :=
  (Nat.floor (dist x y / δ + 1 / 2) : ℝ) * δ

/-- **Observation (`main.tex:1052, 1070`)**: rounding distances to the nearest multiple of `δ` can
violate the triangle inequality even on `ℝ` (`x = 0, y = 2/5, z = 4/5, δ = 1`). -/
theorem nearestRoundedDist_not_triangle :
    nearestRoundedDist 1 (0 : ℝ) (2 / 5 : ℝ) + nearestRoundedDist 1 (2 / 5 : ℝ) (4 / 5 : ℝ) <
      nearestRoundedDist 1 (0 : ℝ) (4 / 5 : ℝ) := by
  unfold nearestRoundedDist
  have h1 : dist (0 : ℝ) (2 / 5 : ℝ) / 1 + 1 / 2 = 9 / 10 := by
    rw [Real.dist_eq]; norm_num
  have h2 : dist (2 / 5 : ℝ) (4 / 5 : ℝ) / 1 + 1 / 2 = 9 / 10 := by
    rw [Real.dist_eq]; norm_num
  have h3 : dist (0 : ℝ) (4 / 5 : ℝ) / 1 + 1 / 2 = 13 / 10 := by
    rw [Real.dist_eq]; norm_num
  have hf1 : Nat.floor (9 / 10 : ℝ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hf2 : Nat.floor (13 / 10 : ℝ) = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [h1, h2, h3, hf1, hf2]
  norm_num

/-- Integer ceiling-rounded weight `⌈dist x y / δ⌉₊` (`main.tex:1063`). -/
noncomputable def roundNatWeight (δ : ℝ) (x y : M) : ℕ :=
  Nat.ceil (dist x y / δ)

/-- Real ceiling-rounded weight `d'(x, y) = ⌈dist x y / δ⌉₊ · δ` (`main.tex:1063`). -/
noncomputable def roundedDist (δ : ℝ) (x y : M) : ℝ :=
  (roundNatWeight δ x y : ℝ) * δ

/-- Function-level identification of `roundedDist` with `δ`-scaled `roundNatWeight`. -/
theorem roundedDist_eq_scale (δ : ℝ) :
    roundedDist δ = fun x y : M ↦ (roundNatWeight δ x y : ℝ) * δ := by
  rfl

/-- Symmetry of `roundNatWeight`. -/
theorem roundNatWeight_symm (δ : ℝ) (x y : M) : roundNatWeight δ x y = roundNatWeight δ y x := by
  simp [roundNatWeight, dist_comm]

/-- Symmetry of `roundedDist`. -/
theorem roundedDist_symm (δ : ℝ) (x y : M) : roundedDist δ x y = roundedDist δ y x := by
  simp [roundedDist, roundNatWeight_symm]

/-- Nonnegativity of `roundedDist` for `0 ≤ δ`. -/
theorem roundedDist_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x y : M) : 0 ≤ roundedDist δ x y :=
  mul_nonneg (Nat.cast_nonneg _) hδ

/-- **Observation (`main.tex:1071`, lower bound)**: `dist x y ≤ roundedDist δ x y` for `0 < δ`. -/
theorem dist_le_roundedDist {δ : ℝ} (hδ : 0 < δ) (x y : M) :
    dist x y ≤ roundedDist δ x y := by
  unfold roundedDist roundNatWeight
  have h := Nat.le_ceil (dist x y / δ)
  rwa [div_le_iff₀ hδ] at h

/-- **Observation (`main.tex:1071`, upper bound)**: `roundedDist δ x y ≤ dist x y + δ` for `0 < δ`.
-/
theorem roundedDist_le_dist_add {δ : ℝ} (hδ : 0 < δ) (x y : M) :
    roundedDist δ x y ≤ dist x y + δ := by
  unfold roundedDist roundNatWeight
  have hlt : (Nat.ceil (dist x y / δ) : ℝ) < dist x y / δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg dist_nonneg hδ.le)
  have hmul := mul_le_mul_of_nonneg_right hlt.le hδ.le
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hmul
  exact hmul

/-- **Observation (`main.tex:1072`, lower bound)**: for every walk `P`, `c(P) ≤ c'(P)`. -/
theorem robustCost_le_rounded [Fintype V] {δ : ℝ} (hδ : 0 < δ) {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) {G : SimpleGraph V} {i t : V} (P : G.Walk i t) :
    robustCost U P.toSubgraph.spanningCoe ≤
      weightRobustCost (roundedDist δ) (roundedDist_symm δ) U P.toSubgraph.spanningCoe := by
  rw [robustCost_le_iff hU]
  intro u hu
  have hstep : graphCost u P.toSubgraph.spanningCoe ≤
      weightCost (roundedDist δ) (roundedDist_symm δ) u P.toSubgraph.spanningCoe := by
    classical
    rw [graphCost_eq_sum, weightCost_eq_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      simp only [sym2Weight_mk]
      exact dist_le_roundedDist hδ (u a) (u b)
  exact hstep.trans (weightCost_le_weightRobustCost (roundedDist_symm δ) hu _)

/-- **Observation (`main.tex:1072-1073`, upper bound)**: for every simple path `P`,
`c'(P) ≤ c(P) + n * δ` (hence `OPT(I') ≤ OPT(I) + n * δ`). -/
theorem rounded_le_robustCost_add [Fintype V] {δ : ℝ} (hδ : 0 < δ) {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) {G : SimpleGraph V} {i t : V} {P : G.Walk i t} (hP : P.IsPath) :
    weightRobustCost (roundedDist δ) (roundedDist_symm δ) U P.toSubgraph.spanningCoe ≤
      robustCost U P.toSubgraph.spanningCoe + (Fintype.card V : ℝ) * δ := by
  rw [weightRobustCost_le_iff (roundedDist_symm δ) hU]
  intro u hu
  classical
  have hcard_le : P.toSubgraph.spanningCoe.edgeFinset.card ≤ Fintype.card V := by
    have hnodup : P.edges.Nodup := P.edges_nodup_of_support_nodup hP.support_nodup
    have hfin : P.toSubgraph.spanningCoe.edgeFinset = P.edges.toFinset := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.Subgraph.edgeSet_spanningCoe,
        SimpleGraph.Walk.mem_edges_toSubgraph, List.mem_toFinset]
    rw [hfin, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_edges]
    exact hP.length_lt.le
  have hstep : weightCost (roundedDist δ) (roundedDist_symm δ) u P.toSubgraph.spanningCoe ≤
      graphCost u P.toSubgraph.spanningCoe +
        (P.toSubgraph.spanningCoe.edgeFinset.card : ℝ) * δ := by
    rw [weightCost_eq_sum, graphCost_eq_sum]
    calc ∑ e ∈ P.toSubgraph.spanningCoe.edgeFinset,
            sym2Weight (roundedDist δ) (roundedDist_symm δ) u e
        ≤ ∑ e ∈ P.toSubgraph.spanningCoe.edgeFinset, (sym2Weight dist dist_comm u e + δ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            simp only [sym2Weight_mk]
            exact roundedDist_le_dist_add hδ (u a) (u b)
      _ = (∑ e ∈ P.toSubgraph.spanningCoe.edgeFinset, sym2Weight dist dist_comm u e) +
            (P.toSubgraph.spanningCoe.edgeFinset.card : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h1 : graphCost u P.toSubgraph.spanningCoe ≤ robustCost U P.toSubgraph.spanningCoe :=
    graphCost_le_robustCost hu _
  have h2 : (P.toSubgraph.spanningCoe.edgeFinset.card : ℝ) * δ ≤ (Fintype.card V : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hδ.le
  linarith

end RoundingObservations

end Papers.arxiv_2206_08187
