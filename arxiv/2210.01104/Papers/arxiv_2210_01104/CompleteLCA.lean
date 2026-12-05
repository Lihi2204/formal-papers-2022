module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.LCASimulation
public import Papers.arxiv_2210_01104.Shattering
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-MIS Corollary and Complete MIS LCA (Corollary 2.15 and Theorem 2.16)

Formalizes Section 2.5 (`subsec:completeLCA`, `main.tex:555-572`):

* **Corollary 2.15 (`corollary_2_15_near_mis_lca`, `crl:LCA`)**: combines `lemma_2_3_lca_simulation`
  and `lemma_2_14_shattering` for `nearMISLCA`.
* **Lexicographic greedy MIS** (`greedyMISFromAdj`, `greedyMIS`) and the globally consistent
  **complete MIS** (`completeMIS`), proven unconditionally to be a maximal independent set
  (`maximal_isIndepSet_completeMIS`) for every random tape `ρ`.
* **Operational BFS LCA** (`bfsCompLCA`, `completeMISLCA`): determines membership in `completeMIS`
  using only `queryAdj` and `queryRand` oracle calls, with zero direct dependence on `G` or `ρ`,
  returning the exact Boolean `decide (v ∈ completeMIS G cfg ρ)` (`eval_completeMISLCA`) in at most
  `nearMISQueryBound cfg + |C_H(v)| * (Δ + Δ * nearMISQueryBound cfg)` queries
  (`totalQueries_completeMISLCA_le`).
* **Theorem 2.16 (`theorem_2_16_complete_lca`, `main.tex:563-565`)**: deterministic maximal
  independent set, exact operational LCA agreement, w.h.p. `poly(Δ) log n` query complexity for all
  vertices simultaneously, per-vertex `ε`-bound `poly(Δ) log(1/ε)` with probability `≥ 1 - ε`, and
  expected per-vertex query complexity `poly(Δ)`.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Corollary 2.15 (`crl:LCA`) -/

section NearMISCorollary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Corollary 2.15 (`crl:LCA`, `main.tex:555-557`)**:
There is an operational LCA `nearMISLCA cfg v` that deterministically determines whether
`v ∈ I`, `v ∈ Γ(I)`, or `v ∈ H = V \ (I ∪ Γ(I))` in at most `nearMISQueryBound cfg` queries
(`poly(Δ)` for `K = O(1)` and `T = O(log Δ)`), while the residual subgraph `G[H]` shatters:
1. Per-vertex `ε`-bound: `Pr[|C_H(v)| ≤ Nat.clog 2 ⌈ε⁻¹⌉ * (Δ + 1)⁴] ≥ 1 - ε`.
2. All-vertices w.h.p. bound: for `2 ≤ n`,
   `Pr[∀ v, |C_H(v)| ≤ (c + 1) * Nat.clog 2 n * (Δ + 1)⁴] ≥ 1 - n⁻ᶜ`.
3. Expected component size: `𝔼[|C_H(v)|] ≤ (Δ + 1)⁴`. -/
theorem corollary_2_15_near_mis_lca (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds) :
    (∀ (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V),
      ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inI ↔
          v ∈ localIndepSet G cfg ρ) ∧
      ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inGammaI ↔
          v ∉ localIndepSet G cfg ρ ∧ v ∈ graphNbrhd G (localIndepSet G cfg ρ)) ∧
      ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.uncovered ↔
          v ∈ uncoveredSet G cfg ρ) ∧
      (nearMISLCA cfg v).totalQueries O.lookup ρ ≤ nearMISQueryBound cfg) ∧
    (∀ (v : V) {ε : ℝ}, 0 < ε →
      1 - ε ≤ prob (tapePMF V cfg)
        {ρ | (inducedComp G (uncoveredSet G cfg ρ) v).card ≤
          Nat.clog 2 (Nat.ceil ε⁻¹) * (cfg.maxDeg + 1) ^ 4}) ∧
    (∀ (c : ℕ), 2 ≤ Fintype.card V →
      1 - ((Fintype.card V : ℝ) ^ c)⁻¹ ≤ prob (tapePMF V cfg)
        {ρ | ∀ v : V, (inducedComp G (uncoveredSet G cfg ρ) v).card ≤
          ((c + 1) * Nat.clog 2 (Fintype.card V)) * (cfg.maxDeg + 1) ^ 4}) ∧
    (∀ v : V,
      expect (tapePMF V cfg)
        (fun ρ => ((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ)) ≤
        ((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 4) := by
  have hshat := lemma_2_14_shattering G cfg hΔ hK hT
  exact ⟨fun O ρ v => lemma_2_3_lca_simulation cfg hΔ O ρ v, hshat.1, hshat.2.1, hshat.2.2⟩

end NearMISCorollary

/-! ### 2. Lexicographic Greedy MIS and Globally Consistent Complete MIS -/

section GreedyMIS

variable {V : Type*}

/-- Greedy independent-set scan over a list of vertices using an adjacency-list map `adjMap`. -/
def greedyMISFold [DecidableEq V] (adjMap : V → Finset V) : List V → Finset V → Finset V
  | [], acc => acc
  | u :: us, acc =>
      if ∃ w ∈ acc, w ∈ adjMap u then greedyMISFold adjMap us acc
      else greedyMISFold adjMap us (insert u acc)

theorem greedyMISFold_congr [DecidableEq V] {adj₁ adj₂ : V → Finset V} {l : List V}
    (h : ∀ u ∈ l, adj₁ u = adj₂ u) (acc : Finset V) :
    greedyMISFold adj₁ l acc = greedyMISFold adj₂ l acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons u us ih =>
    simp only [greedyMISFold]
    rw [h u List.mem_cons_self]
    split_ifs
    · exact ih (fun x hx => h x (List.mem_cons_of_mem u hx)) acc
    · exact ih (fun x hx => h x (List.mem_cons_of_mem u hx)) (insert u acc)

theorem subset_greedyMISFold [DecidableEq V] (adjMap : V → Finset V) (l : List V)
    (acc : Finset V) : acc ⊆ greedyMISFold adjMap l acc := by
  induction l generalizing acc with
  | nil => exact Finset.Subset.refl acc
  | cons u us ih =>
    simp only [greedyMISFold]
    split_ifs
    · exact ih acc
    · exact (Finset.subset_insert u acc).trans (ih (insert u acc))

theorem greedyMISFold_subset [DecidableEq V] (adjMap : V → Finset V) (l : List V)
    (acc : Finset V) : greedyMISFold adjMap l acc ⊆ acc ∪ l.toFinset := by
  induction l generalizing acc with
  | nil => simp [greedyMISFold]
  | cons u us ih =>
    simp only [greedyMISFold, List.toFinset_cons]
    split_ifs
    · exact (ih acc).trans (Finset.union_subset_union_right (Finset.subset_insert u _))
    · refine (ih (insert u acc)).trans ?_
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto

theorem isIndepSet_greedyMISFold [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) {acc : Finset V} (hacc : G.IsIndepSet (acc : Set V)) :
    G.IsIndepSet (greedyMISFold (fun u => G.neighborFinset u) l acc : Set V) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons u us ih =>
    simp only [greedyMISFold]
    split_ifs with h
    · exact ih hacc
    · refine ih ?_
      intro x hx y hy hne hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · exact hne rfl
      · exact h ⟨y, hy', (G.mem_neighborFinset x y).mpr hadj⟩
      · exact h ⟨x, hx', (G.mem_neighborFinset y x).mpr hadj.symm⟩
      · exact hacc hx' hy' hne hadj

theorem mem_or_adj_greedyMISFold [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (acc : Finset V) :
    ∀ u ∈ l, u ∈ greedyMISFold (fun x => G.neighborFinset x) l acc ∨
      ∃ w ∈ greedyMISFold (fun x => G.neighborFinset x) l acc, G.Adj u w := by
  induction l generalizing acc with
  | nil => intro u hu; simp at hu
  | cons a us ih =>
    intro u hu
    simp only [greedyMISFold]
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · split_ifs with h
      · obtain ⟨w, hw, hadj⟩ := h
        exact Or.inr ⟨w, subset_greedyMISFold _ us acc hw, (G.mem_neighborFinset u w).mp hadj⟩
      · exact Or.inl (subset_greedyMISFold _ us (insert u acc) (Finset.mem_insert_self u acc))
    · split_ifs
      · exact ih acc u hu'
      · exact ih (insert a acc) u hu'

/-- Lexicographically-first greedy MIS on a finite vertex set `C` computed purely from a revealed
adjacency map `adjMap` (`main.tex:571`). -/
def greedyMISFromAdj [LinearOrder V] (adjMap : V → Finset V) (C : Finset V) : Finset V :=
  greedyMISFold adjMap (C.sort (· ≤ ·)) ∅

/-- Lexicographically-first greedy MIS on the induced subgraph `G[C]`. -/
def greedyMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : Finset V :=
  greedyMISFromAdj (fun u => G.neighborFinset u) C

theorem greedyMISFromAdj_eq_greedyMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {adjMap : V → Finset V} {C : Finset V}
    (hadj : ∀ u ∈ C, adjMap u = G.neighborFinset u) :
    greedyMISFromAdj adjMap C = greedyMIS G C := by
  unfold greedyMISFromAdj greedyMIS
  exact greedyMISFold_congr (fun u hu => hadj u ((Finset.mem_sort _).mp hu)) ∅

theorem greedyMIS_subset [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : greedyMIS G C ⊆ C := by
  unfold greedyMIS greedyMISFromAdj
  refine (greedyMISFold_subset _ _ _).trans ?_
  intro x hx
  simp only [Finset.empty_union, List.mem_toFinset, Finset.mem_sort] at hx
  exact hx

theorem isIndepSet_greedyMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : G.IsIndepSet (greedyMIS G C : Set V) := by
  unfold greedyMIS greedyMISFromAdj
  refine isIndepSet_greedyMISFold G _ ?_
  intro x hx; simp at hx

theorem mem_or_adj_greedyMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) {u : V} (hu : u ∈ C) :
    u ∈ greedyMIS G C ∨ ∃ w ∈ greedyMIS G C, G.Adj u w := by
  unfold greedyMIS greedyMISFromAdj
  exact mem_or_adj_greedyMISFold G (C.sort (· ≤ ·)) ∅ u ((Finset.mem_sort _).mpr hu)

/-- Globally consistent complete MIS `I'` augmenting the near-MIS `I` with the lexicographically
first greedy MIS on every connected component of the residual subgraph `G[H]` (`main.tex:571`). -/
noncomputable def completeMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) : Finset V :=
  localIndepSet G cfg ρ ∪
    (uncoveredSet G cfg ρ).filter fun v =>
      v ∈ greedyMIS G (inducedComp G (uncoveredSet G cfg ρ) v)

theorem mem_completeMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) {v : V} :
    v ∈ completeMIS G cfg ρ ↔
      v ∈ localIndepSet G cfg ρ ∨
        (v ∈ uncoveredSet G cfg ρ ∧ v ∈ greedyMIS G (inducedComp G (uncoveredSet G cfg ρ) v)) := by
  unfold completeMIS
  simp only [Finset.mem_union, Finset.mem_filter]

/-- Deterministic maximality and independence: for **every** graph `G`, configuration `cfg`, and
random tape `ρ`, `completeMIS G cfg ρ` is a maximal independent set of `G`. -/
theorem maximal_isIndepSet_completeMIS [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig) (ρ : RandTape V cfg) :
    Maximal G.IsIndepSet (completeMIS G cfg ρ : Set V) := by
  have hindep : G.IsIndepSet (completeMIS G cfg ρ : Set V) := by
    intro u hu w hw hne hadj
    rw [Finset.mem_coe, mem_completeMIS] at hu hw
    rcases hu with huI | ⟨huH, huG⟩ <;> rcases hw with hwI | ⟨hwH, hwG⟩
    · exact isIndepSet_localIndepSet G cfg ρ huI hwI hne hadj
    · have hwNotNbr : w ∉ graphNbrhd G (localIndepSet G cfg ρ) :=
        ((mem_uncoveredSet G cfg ρ w).mp hwH).2
      exact hwNotNbr ((mem_graphNbrhd G _ w).mpr ⟨u, huI, hadj.symm⟩)
    · have huNotNbr : u ∉ graphNbrhd G (localIndepSet G cfg ρ) :=
        ((mem_uncoveredSet G cfg ρ u).mp huH).2
      exact huNotNbr ((mem_graphNbrhd G _ u).mpr ⟨w, hwI, hadj⟩)
    · have hwComp : w ∈ inducedComp G (uncoveredSet G cfg ρ) u :=
        (mem_inducedComp G).mpr (reachableIn_step G (reachableIn_self G huH) hadj hwH)
      rw [inducedComp_eq_of_mem G hwComp] at hwG
      exact isIndepSet_greedyMIS G (inducedComp G (uncoveredSet G cfg ρ) u) huG hwG hne hadj
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨hindep, fun S hS hsub v hvS => ?_⟩
  rw [Finset.mem_coe, mem_completeMIS]
  by_cases hvI : v ∈ localIndepSet G cfg ρ
  · exact Or.inl hvI
  · by_cases hvN : v ∈ graphNbrhd G (localIndepSet G cfg ρ)
    · obtain ⟨w, hwI, hadj⟩ := (mem_graphNbrhd G _ v).mp hvN
      have hwS : w ∈ S := hsub ((mem_completeMIS G cfg ρ).mpr (Or.inl hwI))
      exact absurd hadj (hS hvS hwS hadj.ne)
    · have hvH : v ∈ uncoveredSet G cfg ρ := (mem_uncoveredSet G cfg ρ v).mpr ⟨hvI, hvN⟩
      refine Or.inr ⟨hvH, ?_⟩
      rcases mem_or_adj_greedyMIS G (inducedComp G (uncoveredSet G cfg ρ) v)
          (self_mem_inducedComp G hvH) with hvG | ⟨w, hwG, hadj⟩
      · exact hvG
      · have hwComp : w ∈ inducedComp G (uncoveredSet G cfg ρ) v :=
          greedyMIS_subset G _ hwG
        have hwH : w ∈ uncoveredSet G cfg ρ := inducedComp_subset G _ v hwComp
        have hwCompEq : inducedComp G (uncoveredSet G cfg ρ) w =
            inducedComp G (uncoveredSet G cfg ρ) v := inducedComp_eq_of_mem G hwComp
        have hwS : w ∈ S := hsub ((mem_completeMIS G cfg ρ).mpr
          (Or.inr ⟨hwH, hwCompEq.symm ▸ hwG⟩))
        exact absurd hadj (hS hvS hwS hadj.ne)

end GreedyMIS

/-! ### 3. Operational BFS LCA (`bfsCompLCA`, `completeMISLCA`) and Theorem 2.16 -/

section CompleteMISLCA

variable {V : Type*}

/-- Fuel-bounded BFS query tree exploring the connected component of a starting uncovered vertex
in `G[H]` using only `queryAllAdj` and `nearMISLCA` oracle calls (`main.tex:569`). -/
noncomputable def bfsCompLCA [DecidableEq V] (cfg : LocalConfig) :
    ℕ → Finset V → Finset V → List V → (V → Finset V) →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Finset V × (V → Finset V))
  | 0, _, visited, _, adjMap => LCAQueryTree.ret (visited, adjMap)
  | _, _, visited, [], adjMap => LCAQueryTree.ret (visited, adjMap)
  | fuel + 1, expanded, visited, u :: rest, adjMap =>
      (LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
        (B := cfg.precBits) u).bind fun rawNbrs =>
        let nbrs := rawNbrs.toFinset
        let cand := (nbrs \ visited).toList
        (LCAQueryTree.sequence (cand.map fun w =>
          (nearMISLCA cfg w).bind fun st =>
            LCAQueryTree.ret (w, st == LCAQueryTree.NearMISStatus.uncovered))).bind fun res =>
          let newH := ((res.filter fun p => p.2).map Prod.fst).toFinset
          let adjMap' := fun x => if x = u then nbrs else adjMap x
          bfsCompLCA cfg fuel (insert u expanded) (visited ∪ newH)
            (rest ++ newH.toList) adjMap'

/-- Operational complete MIS LCA (`main.tex:567-571`): runs `nearMISLCA` on `v`; if `v` is
uncovered, explores `C_H(v)` via `bfsCompLCA` with `fuel` steps and evaluates the deterministic
lexicographic greedy MIS on the revealed component using zero additional queries. -/
noncomputable def completeMISLCA [LinearOrder V] (cfg : LocalConfig) (fuel : ℕ) (v : V) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits Bool :=
  (nearMISLCA cfg v).bind fun st =>
    match st with
    | .inI => LCAQueryTree.ret true
    | .inGammaI => LCAQueryTree.ret false
    | .uncovered =>
        (bfsCompLCA cfg fuel ∅ {v} [v] (fun _ => ∅)).bind fun res =>
          LCAQueryTree.ret (decide (v ∈ greedyMISFromAdj res.2 res.1))

/-- Query cost per explored BFS vertex: at most `Δ + Δ * nearMISQueryBound cfg`. -/
def bfsStepQueryBound (cfg : LocalConfig) : ℕ :=
  cfg.maxDeg + cfg.maxDeg * nearMISQueryBound cfg

/-- Query multiplier `(Δ + 1) * (nearMISQueryBound cfg + 1)` cleanly upper-bounding both the
initial `nearMISLCA` call and every BFS step (`poly(Δ)` for `K = O(1)` and `T = O(log Δ)`). -/
def completeMISQueryFactor (cfg : LocalConfig) : ℕ :=
  (cfg.maxDeg + 1) * (nearMISQueryBound cfg + 1)

theorem completeMISQueryFactor_eq (cfg : LocalConfig) :
    completeMISQueryFactor cfg = (cfg.maxDeg + 1) * (nearMISQueryBound cfg + 1) := by
  rfl

theorem completeMISQueryFactor_ge (cfg : LocalConfig) :
    nearMISQueryBound cfg ≤ completeMISQueryFactor cfg ∧
    bfsStepQueryBound cfg ≤ completeMISQueryFactor cfg := by
  unfold completeMISQueryFactor bfsStepQueryBound
  constructor
  · nlinarith
  · nlinarith

private structure BFSInv [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (v : V) (expanded visited : Finset V) (queue : List V)
    (adjMap : V → Finset V) : Prop where
  exp_sub : expanded ⊆ visited
  vis_sub : visited ⊆ inducedComp G H v
  root_mem : v ∈ visited
  nodup : queue.Nodup
  queue_iff : ∀ x, x ∈ queue ↔ x ∈ visited ∧ x ∉ expanded
  adj_eq : ∀ x ∈ expanded, adjMap x = G.neighborFinset x
  closed : ∀ x ∈ expanded, ∀ y ∈ G.neighborFinset x, y ∈ H → y ∈ visited

private theorem bfsCompLCA_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cfg : LocalConfig) (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) {v : V} :
    ∀ (fuel : ℕ) (expanded visited : Finset V) (queue : List V) (adjMap : V → Finset V),
      BFSInv G (uncoveredSet G cfg ρ) v expanded visited queue adjMap →
      (inducedComp G (uncoveredSet G cfg ρ) v).card - expanded.card ≤ fuel →
      let t := bfsCompLCA cfg fuel expanded visited queue adjMap
      let res := t.eval O.lookup ρ
      res.1 = inducedComp G (uncoveredSet G cfg ρ) v ∧
      (∀ x ∈ inducedComp G (uncoveredSet G cfg ρ) v, res.2 x = G.neighborFinset x) ∧
      t.totalQueries O.lookup ρ ≤
        ((inducedComp G (uncoveredSet G cfg ρ) v).card - expanded.card) *
          bfsStepQueryBound cfg := by
  intro fuel
  induction fuel with
  | zero =>
    intro expanded visited queue adjMap hinv hfuel
    have hsubC : expanded ⊆ inducedComp G (uncoveredSet G cfg ρ) v :=
      hinv.exp_sub.trans hinv.vis_sub
    have hcard_le : (inducedComp G (uncoveredSet G cfg ρ) v).card ≤ expanded.card := by omega
    have hexp_eq : expanded = inducedComp G (uncoveredSet G cfg ρ) v :=
      Finset.eq_of_subset_of_card_le hsubC hcard_le
    have hvis_eq : visited = inducedComp G (uncoveredSet G cfg ρ) v :=
      Finset.Subset.antisymm hinv.vis_sub (hexp_eq ▸ hinv.exp_sub)
    simp only [bfsCompLCA, LCAQueryTree.eval_ret, LCAQueryTree.totalQueries_ret, zero_le,
      and_true]
    refine ⟨hvis_eq, fun x hx => hinv.adj_eq x (hexp_eq.symm ▸ hx)⟩
  | succ fuel ih =>
    intro expanded visited queue adjMap hinv hfuel
    cases queue with
    | nil =>
      have hvis_sub_exp : visited ⊆ expanded := fun x hx => by
        by_contra hxE
        have hq := (hinv.queue_iff x).mpr ⟨hx, hxE⟩
        simp at hq
      have hvis_eq_exp : visited = expanded := Finset.Subset.antisymm hvis_sub_exp hinv.exp_sub
      have hvis_eq : visited = inducedComp G (uncoveredSet G cfg ρ) v := by
        by_contra hne
        obtain ⟨x, hxV, y, hy, hadj⟩ :=
          exists_cut_edge_of_ssubset_inducedComp G hinv.root_mem hinv.vis_sub hne
        rw [Finset.mem_sdiff] at hy
        have hxE : x ∈ expanded := hvis_eq_exp ▸ hxV
        have hyH : y ∈ uncoveredSet G cfg ρ := inducedComp_subset G _ v hy.1
        have hyV : y ∈ visited := hinv.closed x hxE y ((G.mem_neighborFinset x y).mpr hadj) hyH
        exact hy.2 hyV
      have hexp_eq : expanded = inducedComp G (uncoveredSet G cfg ρ) v :=
        hvis_eq_exp.symm.trans hvis_eq
      simp only [bfsCompLCA, LCAQueryTree.eval_ret, LCAQueryTree.totalQueries_ret, zero_le,
        and_true]
      exact ⟨hvis_eq, fun x hx => hinv.adj_eq x (hexp_eq.symm ▸ hx)⟩
    | cons u rest =>
      have hu_mem : u ∈ visited ∧ u ∉ expanded := (hinv.queue_iff u).mp List.mem_cons_self
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hinv.nodup).2
      have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hinv.nodup).1
      -- Identify the exact oracle outputs of this BFS expansion step
      set rawNbrs := (LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
        (B := cfg.precBits) u).eval O.lookup ρ
      have hnbrs_eq : rawNbrs.toFinset = G.neighborFinset u := by
        ext w
        rw [List.mem_toFinset, LCAQueryTree.mem_eval_queryAllAdj, SimpleGraph.mem_neighborFinset]
      set cand := (rawNbrs.toFinset \ visited).toList
      set seqTree := LCAQueryTree.sequence (cand.map fun w =>
        (nearMISLCA cfg w).bind fun st =>
          LCAQueryTree.ret (w, st == LCAQueryTree.NearMISStatus.uncovered))
      set resList := seqTree.eval O.lookup ρ
      set newH := ((resList.filter fun p => p.2).map Prod.fst).toFinset
      set adjMap' := fun x => if x = u then rawNbrs.toFinset else adjMap x
      have hmem_newH : ∀ w, w ∈ newH ↔
          w ∈ G.neighborFinset u ∧ w ∉ visited ∧ w ∈ uncoveredSet G cfg ρ := by
        intro w
        simp only [newH, resList, seqTree, LCAQueryTree.eval_sequence, List.mem_toFinset,
          List.mem_map, List.mem_filter, List.map_map, Function.comp_def,
          LCAQueryTree.eval_bind, LCAQueryTree.eval_ret]
        constructor
        · rintro ⟨⟨x, b⟩, ⟨⟨y, hy, hEq⟩, hb⟩, hxw⟩
          injection hEq with hyx hbEq
          subst hyx; subst hxw; subst hbEq
          have hy' : y ∈ G.neighborFinset u ∧ y ∉ visited := by
            simpa only [cand, hnbrs_eq, Finset.mem_toList, Finset.mem_sdiff] using hy
          have hst : (nearMISLCA cfg y).eval O.lookup ρ = LCAQueryTree.NearMISStatus.uncovered :=
            beq_iff_eq.mp hb
          exact ⟨hy'.1, hy'.2, (eval_nearMISLCA_uncovered_iff cfg O ρ y).mp hst⟩
        · rintro ⟨hwN, hwV, hwH⟩
          have hw_cand : w ∈ cand := by
            simpa only [cand, hnbrs_eq, Finset.mem_toList, Finset.mem_sdiff] using ⟨hwN, hwV⟩
          have hst : (nearMISLCA cfg w).eval O.lookup ρ = LCAQueryTree.NearMISStatus.uncovered :=
            (eval_nearMISLCA_uncovered_iff cfg O ρ w).mpr hwH
          refine ⟨(w, true), ⟨⟨w, hw_cand, ?_⟩, rfl⟩, rfl⟩
          simp [hst]
      -- Verify BFS invariant for the next state
      have hinv' : BFSInv G (uncoveredSet G cfg ρ) v (insert u expanded) (visited ∪ newH)
          (rest ++ newH.toList) adjMap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset (Finset.mem_union_left newH hu_mem.1)
            (hinv.exp_sub.trans Finset.subset_union_left)
        · refine Finset.union_subset hinv.vis_sub fun w hw => ?_
          obtain ⟨hwN, _, hwH⟩ := (hmem_newH w).mp hw
          have huC := (mem_inducedComp G).mp (hinv.vis_sub hu_mem.1)
          exact (mem_inducedComp G).mpr
            (reachableIn_step G huC ((G.mem_neighborFinset u w).mp hwN) hwH)
        · exact Finset.mem_union_left newH hinv.root_mem
        · rw [List.nodup_append]
          refine ⟨hrest_nodup, Finset.nodup_toList newH, fun x hx y hy heq => ?_⟩
          subst heq
          have hxV : x ∈ visited :=
            ((hinv.queue_iff x).mp (List.mem_cons_of_mem u hx)).1
          have hxNotV : x ∉ visited := ((hmem_newH x).mp (Finset.mem_toList.mp hy)).2.1
          exact hxNotV hxV
        · intro x
          rw [List.mem_append, Finset.mem_toList, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (hxR | hxN)
            · have hxQ := (hinv.queue_iff x).mp (List.mem_cons_of_mem u hxR)
              have hxu : x ≠ u := fun h => hu_not_rest (h ▸ hxR)
              exact ⟨Or.inl hxQ.1, fun h => h.elim hxu hxQ.2⟩
            · have hxNotV : x ∉ visited := ((hmem_newH x).mp hxN).2.1
              have hxu : x ≠ u := fun h => hxNotV (h ▸ hu_mem.1)
              have hxNotE : x ∉ expanded := fun h => hxNotV (hinv.exp_sub h)
              exact ⟨Or.inr hxN, fun h => h.elim hxu hxNotE⟩
          · rintro ⟨hxV | hxN, hxNotE⟩
            · have hxu : x ≠ u := fun h => hxNotE (Or.inl h)
              have hxNotE' : x ∉ expanded := fun h => hxNotE (Or.inr h)
              have hxQ := (hinv.queue_iff x).mpr ⟨hxV, hxNotE'⟩
              rcases List.mem_cons.mp hxQ with rfl | hxR
              · exact absurd rfl hxu
              · exact Or.inl hxR
            · exact Or.inr hxN
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxE
          · simp [adjMap', hnbrs_eq]
          · have hxu : x ≠ u := fun h => hu_mem.2 (h ▸ hxE)
            simp [adjMap', hxu, hinv.adj_eq x hxE]
        · intro x hx y hyN hyH
          rcases Finset.mem_insert.mp hx with rfl | hxE
          · by_cases hyV : y ∈ visited
            · exact Finset.mem_union_left newH hyV
            · exact Finset.mem_union_right visited ((hmem_newH y).mpr ⟨hyN, hyV, hyH⟩)
          · exact Finset.mem_union_left newH (hinv.closed x hxE y hyN hyH)
      -- Cardinality progress: `expanded` grows strictly by 1
      have hexp_card : (insert u expanded).card = expanded.card + 1 :=
        Finset.card_insert_of_notMem hu_mem.2
      have hexp_lt : expanded.card < (inducedComp G (uncoveredSet G cfg ρ) v).card := by
        have hsub' : insert u expanded ⊆ inducedComp G (uncoveredSet G cfg ρ) v :=
          Finset.insert_subset (hinv.vis_sub hu_mem.1) (hinv.exp_sub.trans hinv.vis_sub)
        have hle := Finset.card_le_card hsub'
        omega
      have hfuel' :
          (inducedComp G (uncoveredSet G cfg ρ) v).card - (insert u expanded).card ≤ fuel := by
        omega
      obtain ⟨hres1, hres2, hrecQ⟩ :=
        ih (insert u expanded) (visited ∪ newH) (rest ++ newH.toList) adjMap' hinv' hfuel'
      -- Step query bound
      have hstepQ :
          (LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
            (B := cfg.precBits) u).totalQueries O.lookup ρ +
          seqTree.totalQueries O.lookup ρ ≤ bfsStepQueryBound cfg := by
        have hq1 :
            (LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
              (B := cfg.precBits) u).totalQueries O.lookup ρ = cfg.maxDeg := by
          rw [LCAQueryTree.totalQueries_eq, LCAQueryTree.graphQueries_queryAllAdj,
            LCAQueryTree.randQueries_queryAllAdj, add_zero]
        have hcand_len : cand.length ≤ cfg.maxDeg := by
          calc cand.length = (rawNbrs.toFinset \ visited).card := Finset.length_toList _
            _ ≤ rawNbrs.toFinset.card := Finset.card_le_card Finset.sdiff_subset
            _ = (G.neighborFinset u).card := by rw [hnbrs_eq]
            _ = G.degree u := G.card_neighborFinset_eq_degree u
            _ ≤ cfg.maxDeg := hΔ u
        have hq2 : seqTree.totalQueries O.lookup ρ ≤ cfg.maxDeg * nearMISQueryBound cfg := by
          rw [show seqTree.totalQueries O.lookup ρ =
              (cand.map fun w => ((nearMISLCA cfg w).bind fun st =>
                LCAQueryTree.ret (w, st == LCAQueryTree.NearMISStatus.uncovered)).totalQueries
                O.lookup ρ).sum by
            simp only [seqTree, LCAQueryTree.totalQueries_sequence, List.map_map,
              Function.comp_def]]
          calc (cand.map fun w => ((nearMISLCA cfg w).bind fun st =>
                LCAQueryTree.ret (w, st == LCAQueryTree.NearMISStatus.uncovered)).totalQueries
                O.lookup ρ).sum
              ≤ (cand.map fun _ => nearMISQueryBound cfg).sum := by
                refine List.sum_le_sum fun w _ => ?_
                rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero]
                exact (lemma_2_3_lca_simulation cfg hΔ O ρ w).2.2.2
            _ = cand.length * nearMISQueryBound cfg := by simp
            _ ≤ cfg.maxDeg * nearMISQueryBound cfg := Nat.mul_le_mul_right _ hcand_len
        unfold bfsStepQueryBound
        omega
      refine ⟨?_, ?_, ?_⟩
      · simpa only [bfsCompLCA, LCAQueryTree.eval_bind] using hres1
      · intro x hx
        simpa only [bfsCompLCA, LCAQueryTree.eval_bind] using hres2 x hx
      · simp only [bfsCompLCA, LCAQueryTree.totalQueries_bind]
        have hrem :
            (inducedComp G (uncoveredSet G cfg ρ) v).card - expanded.card =
              ((inducedComp G (uncoveredSet G cfg ρ) v).card - (insert u expanded).card) + 1 := by
          omega
        rw [hrem, Nat.add_mul, one_mul]
        dsimp only [seqTree, resList, newH, adjMap', cand, rawNbrs] at hstepQ hrecQ
        omega

/-- Exact operational agreement of `completeMISLCA` with `completeMIS` for every `fuel ≥ |C_H(v)|`
(in particular for `fuel = Fintype.card V`). -/
theorem eval_completeMISLCA [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) {fuel : ℕ}
    (hfuel : (inducedComp G (uncoveredSet G cfg ρ) v).card ≤ fuel) :
    (completeMISLCA cfg fuel v).eval O.lookup ρ = decide (v ∈ completeMIS G cfg ρ) := by
  unfold completeMISLCA
  rw [LCAQueryTree.eval_bind]
  cases hst : (nearMISLCA cfg v).eval O.lookup ρ with
  | inI =>
    have hvI : v ∈ localIndepSet G cfg ρ := (eval_nearMISLCA_inI_iff cfg O ρ v).mp hst
    have hvC : v ∈ completeMIS G cfg ρ := (mem_completeMIS G cfg ρ).mpr (Or.inl hvI)
    simp [hvC]
  | inGammaI =>
    have ⟨hvNotI, hvN⟩ := (eval_nearMISLCA_inGammaI_iff cfg O ρ v).mp hst
    have hvNotH : v ∉ uncoveredSet G cfg ρ := fun h => ((mem_uncoveredSet G cfg ρ v).mp h).2 hvN
    have hvNotC : v ∉ completeMIS G cfg ρ := by
      rw [mem_completeMIS]
      rintro (h | ⟨h, _⟩)
      · exact hvNotI h
      · exact hvNotH h
    simp [hvNotC]
  | uncovered =>
    have hvH : v ∈ uncoveredSet G cfg ρ := (eval_nearMISLCA_uncovered_iff cfg O ρ v).mp hst
    have hvNotI : v ∉ localIndepSet G cfg ρ := ((mem_uncoveredSet G cfg ρ v).mp hvH).1
    have hinv0 : BFSInv G (uncoveredSet G cfg ρ) v ∅ {v} [v] (fun _ => ∅) := by
      refine ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (self_mem_inducedComp G hvH),
        Finset.mem_singleton_self v, List.nodup_singleton v, ?_, ?_, ?_⟩
      · intro x; simp
      · intro x hx; simp at hx
      · intro x hx; simp at hx
    obtain ⟨hres1, hres2, _⟩ :=
      bfsCompLCA_spec cfg hΔ O ρ fuel ∅ {v} [v] (fun _ => ∅) hinv0 (by simpa using hfuel)
    simp only [LCAQueryTree.eval_bind, LCAQueryTree.eval_ret]
    rw [hres1, greedyMISFromAdj_eq_greedyMIS G hres2]
    have hiff : v ∈ completeMIS G cfg ρ ↔
        v ∈ greedyMIS G (inducedComp G (uncoveredSet G cfg ρ) v) := by
      rw [mem_completeMIS]
      simp [hvNotI, hvH]
    exact decide_eq_decide.mpr hiff.symm

/-- Deterministic per-instance query complexity bound for `completeMISLCA`: at most
`(1 + |C_H(v)|) * completeMISQueryFactor cfg` total oracle queries (independent of `fuel`). -/
theorem totalQueries_completeMISLCA_le [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cfg : LocalConfig) (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) {fuel : ℕ}
    (hfuel : (inducedComp G (uncoveredSet G cfg ρ) v).card ≤ fuel) :
    (completeMISLCA cfg fuel v).totalQueries O.lookup ρ ≤
      ((inducedComp G (uncoveredSet G cfg ρ) v).card + 1) * completeMISQueryFactor cfg := by
  have ⟨hF1, hF2⟩ := completeMISQueryFactor_ge cfg
  have hq0 := (lemma_2_3_lca_simulation cfg hΔ O ρ v).2.2.2
  unfold completeMISLCA
  rw [LCAQueryTree.totalQueries_bind]
  cases hst : (nearMISLCA cfg v).eval O.lookup ρ with
  | inI =>
    simp only [LCAQueryTree.totalQueries_ret, add_zero]
    calc (nearMISLCA cfg v).totalQueries O.lookup ρ
        ≤ completeMISQueryFactor cfg := hq0.trans hF1
      _ = 1 * completeMISQueryFactor cfg := (one_mul _).symm
      _ ≤ ((inducedComp G (uncoveredSet G cfg ρ) v).card + 1) * completeMISQueryFactor cfg :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)
  | inGammaI =>
    simp only [LCAQueryTree.totalQueries_ret, add_zero]
    calc (nearMISLCA cfg v).totalQueries O.lookup ρ
        ≤ completeMISQueryFactor cfg := hq0.trans hF1
      _ = 1 * completeMISQueryFactor cfg := (one_mul _).symm
      _ ≤ ((inducedComp G (uncoveredSet G cfg ρ) v).card + 1) * completeMISQueryFactor cfg :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)
  | uncovered =>
    have hvH : v ∈ uncoveredSet G cfg ρ := (eval_nearMISLCA_uncovered_iff cfg O ρ v).mp hst
    have hinv0 : BFSInv G (uncoveredSet G cfg ρ) v ∅ {v} [v] (fun _ => ∅) := by
      refine ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (self_mem_inducedComp G hvH),
        Finset.mem_singleton_self v, List.nodup_singleton v, ?_, ?_, ?_⟩
      · intro x; simp
      · intro x hx; simp at hx
      · intro x hx; simp at hx
    obtain ⟨_, _, hbfsQ⟩ :=
      bfsCompLCA_spec cfg hΔ O ρ fuel ∅ {v} [v] (fun _ => ∅) hinv0 (by simpa using hfuel)
    simp only [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero,
      Finset.card_empty, Nat.sub_zero] at hbfsQ ⊢
    calc (nearMISLCA cfg v).totalQueries O.lookup ρ +
          (bfsCompLCA cfg fuel ∅ {v} [v] fun _ => ∅).totalQueries O.lookup ρ
        ≤ completeMISQueryFactor cfg +
            (inducedComp G (uncoveredSet G cfg ρ) v).card * bfsStepQueryBound cfg :=
          Nat.add_le_add (hq0.trans hF1) hbfsQ
      _ ≤ completeMISQueryFactor cfg +
            (inducedComp G (uncoveredSet G cfg ρ) v).card * completeMISQueryFactor cfg :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hF2) _
      _ = ((inducedComp G (uncoveredSet G cfg ρ) v).card + 1) * completeMISQueryFactor cfg := by
          ring

/-- **Theorem 2.16 (`main.tex:563-565`, Complete LCA Algorithm for MIS)**:
Setting `fuel = Fintype.card V`, the operational LCA `completeMISLCA cfg (Fintype.card V) v`
computes a globally consistent maximal independent set `I' = completeMIS G cfg ρ` with:
1. **Deterministic MIS**: `Maximal G.IsIndepSet (completeMIS G cfg ρ : Set V)` for every `ρ`.
2. **Exact operational faithfulness**: `(completeMISLCA cfg n v).eval O.lookup ρ =
   decide (v ∈ completeMIS G cfg ρ)` for every oracle `O`, tape `ρ`, and vertex `v`.
3. **All-vertices w.h.p. query bound**: for every `c : ℕ` and `2 ≤ n`, with probability at least
   `1 - n⁻ᶜ`, EVERY vertex `v` is answered in at most
   `((c + 1) * Nat.clog 2 n * (Δ + 1)⁴ + 1) * completeMISQueryFactor cfg` (`poly(Δ) log n`) queries.
4. **Per-vertex `ε`-bound**: for every `v` and `ε > 0`, with probability at least `1 - ε`, `v` is
   answered in at most `(Nat.clog 2 ⌈ε⁻¹⌉ * (Δ + 1)⁴ + 1) * completeMISQueryFactor cfg`
   (`poly(Δ) log(1/ε)`) queries.
5. **Expected query complexity**: for every `v`,
   `𝔼[totalQueries] ≤ ((Δ + 1)⁴ + 1) * completeMISQueryFactor cfg` (`poly(Δ)`). -/
theorem theorem_2_16_complete_lca [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cfg : LocalConfig)
    (hΔ : ∀ u, G.degree u ≤ cfg.maxDeg) (hK : threshKConst ≤ cfg.threshK)
    (hT : localRoundsConst * (Nat.clog 2 (cfg.maxDeg + 2) + 1) ≤ cfg.rounds)
    (O : AdjListOracle G cfg.maxDeg) :
    (∀ ρ : RandTape V cfg, Maximal G.IsIndepSet (completeMIS G cfg ρ : Set V)) ∧
    (∀ (ρ : RandTape V cfg) (v : V),
      (completeMISLCA cfg (Fintype.card V) v).eval O.lookup ρ =
        decide (v ∈ completeMIS G cfg ρ)) ∧
    (∀ (c : ℕ), 2 ≤ Fintype.card V →
      1 - ((Fintype.card V : ℝ) ^ c)⁻¹ ≤ prob (tapePMF V cfg)
        {ρ | ∀ v : V, (completeMISLCA cfg (Fintype.card V) v).totalQueries O.lookup ρ ≤
          (((c + 1) * Nat.clog 2 (Fintype.card V)) * (cfg.maxDeg + 1) ^ 4 + 1) *
            completeMISQueryFactor cfg}) ∧
    (∀ (v : V) {ε : ℝ}, 0 < ε →
      1 - ε ≤ prob (tapePMF V cfg)
        {ρ | (completeMISLCA cfg (Fintype.card V) v).totalQueries O.lookup ρ ≤
          (Nat.clog 2 (Nat.ceil ε⁻¹) * (cfg.maxDeg + 1) ^ 4 + 1) *
            completeMISQueryFactor cfg}) ∧
    (∀ v : V,
      expect (tapePMF V cfg)
        (fun ρ => ((completeMISLCA cfg (Fintype.card V) v).totalQueries O.lookup ρ : ℝ)) ≤
        (((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 4 + 1) * (completeMISQueryFactor cfg : ℝ)) := by
  have hshat := lemma_2_14_shattering G cfg hΔ hK hT
  refine ⟨fun ρ => maximal_isIndepSet_completeMIS G cfg ρ,
    fun ρ v => eval_completeMISLCA cfg hΔ O ρ v (Finset.card_le_univ _), ?_, ?_, ?_⟩
  · -- Part 3: All-vertices w.h.p. query complexity
    intro c hn2
    refine (hshat.2.1 c hn2).trans (prob_mono (tapePMF V cfg) fun ρ hρ v => ?_)
    have hq := totalQueries_completeMISLCA_le cfg hΔ O ρ v (Finset.card_le_univ _)
    exact hq.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hρ v) 1))
  · -- Part 4: Per-vertex `ε`-bound
    intro v ε hε
    refine (hshat.1 v hε).trans (prob_mono (tapePMF V cfg) fun ρ hρ => ?_)
    have hq := totalQueries_completeMISLCA_le cfg hΔ O ρ v (Finset.card_le_univ _)
    exact hq.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hρ 1))
  · -- Part 5: Expected per-vertex query complexity
    intro v
    have hpt : ∀ ρ : RandTape V cfg,
        ((completeMISLCA cfg (Fintype.card V) v).totalQueries O.lookup ρ : ℝ) ≤
          (((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ) + 1) *
            (completeMISQueryFactor cfg : ℝ) := fun ρ => by
      exact_mod_cast totalQueries_completeMISLCA_le cfg hΔ O ρ v (Finset.card_le_univ _)
    calc expect (tapePMF V cfg)
          (fun ρ => ((completeMISLCA cfg (Fintype.card V) v).totalQueries O.lookup ρ : ℝ))
        ≤ expect (tapePMF V cfg) (fun ρ =>
            (completeMISQueryFactor cfg : ℝ) *
              (((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ) + 1)) :=
          expect_mono _ fun ρ => (hpt ρ).trans_eq (mul_comm _ _)
      _ = (completeMISQueryFactor cfg : ℝ) *
            (expect (tapePMF V cfg)
              (fun ρ => ((inducedComp G (uncoveredSet G cfg ρ) v).card : ℝ)) + 1) := by
          rw [expect_const_mul, expect_add, expect_const]
      _ ≤ (completeMISQueryFactor cfg : ℝ) * (((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 4 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hshat.2.2 v]) (Nat.cast_nonneg _)
      _ = (((cfg.maxDeg + 1 : ℕ) : ℝ) ^ 4 + 1) * (completeMISQueryFactor cfg : ℝ) :=
          mul_comm _ _

end CompleteMISLCA

end Papers.arxiv_2210_01104
