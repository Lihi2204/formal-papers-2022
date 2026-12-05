module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03398.ProofBounds
public import Papers.arxiv_2209_03398.ILP
public import Papers.arxiv_2209_03398.ForestEstimate

import Mathlib.Tactic.Linarith

/-!
# Running Examples, Non-Optimality Witness, and Non-Degenerate Inhabitation Witnesses

This module formalizes all concrete examples from Flatt et al.,
*Small Proofs from Congruence Closure* (`arXiv:2209.03398`), together with unconditional
non-degenerate witnesses for every main structure and theorem:

## Main definitions

* `Papers.arxiv_2209_03398.ExampleLang`, `runningExampleG`, `runningExampleTerm`: the Section 2
  running example `f(a + 0, g(a + 0, 2 + 2)) = f(a, g(a, 4))` (`main.tex:708-730, 781-816`).
* `Papers.arxiv_2209_03398.triangleG` and `triangleSpanTree`: the Section 3.1 triangle c-graph
  vs. spanning tree (`main.tex:941-943`).
* `Papers.arxiv_2209_03398.fig2G`: the Figure 2 `a + 0 + 0 = a` c-graph (`main.tex:978-986`).
* `Papers.arxiv_2209_03398.fig5Forest` and `fig5RootedForest`: the Figure 5 reduced spanning
  forest with an on-root-path congruence edge (`main.tex:1381-1388, 1478-1488`).

## Main results

* `Papers.arxiv_2209_03398.runningExample_termSound` and `runningExample_dag_lt_tree`:
  first-order semantic soundness and strict DAG-vs-tree size gap (`2 < 3`) on the Section 2
  running example.
* `Papers.arxiv_2209_03398.triangle_cgraph_vs_spanningTree`: exact size separation (`1 < 2`)
  between c-graph and spanning tree plus a non-degenerate `RepairedILPSolution`.
* `Papers.arxiv_2209_03398.fig2_example`: Figure 2 (`minDagSize = 1`, `minTreeSize = 2`,
  `optimalTreeSize = 2`, plus optimal `RepairedILPSolution` of objective `2`).
* `Papers.arxiv_2209_03398.greedy_not_optimal`: concrete valid c-graph witnessing that Figure 5
  `greedy` with reduced-forest estimates is strictly suboptimal for both tree size and DAG size
  (`1 < 2`, `main.tex:1279-1280`).
* `Papers.arxiv_2209_03398.fig5_forestEstimate_exact`: non-degenerate witness of `RootedForest`
  and repaired Figure 6 `estimateAll` computing exact tree size `2` on Figure 5 without divergence.
-/

public section

namespace Papers.arxiv_2209_03398

/-! ### Section 2 Running Example: `f(a + 0, g(a + 0, 2 + 2)) = f(a, g(a, 4))` -/

/-- First-order signature for the Section 2 running example (`main.tex:708-730`): constants
`a, 0, 2, 4` and binary function symbols `+, f, g`. -/
def ExampleLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Fin 4
    | 2 => Fin 3
    | _ => Empty
  Relations _ := Empty

private abbrev exConst (i : Fin 4) : ExampleLang.Term Empty :=
  FirstOrder.Language.Term.func (l := 0) i Fin.elim0

private abbrev exBin (i : Fin 3) (t₁ t₂ : ExampleLang.Term Empty) : ExampleLang.Term Empty :=
  FirstOrder.Language.Term.func (l := 2) i (fun k ↦ match k with | 0 => t₁ | 1 => t₂)

/-- Term interpretation of the 11 vertices in the Section 2 running example (`main.tex:708-730,
781-816`):
`0: a`, `1: a+0`, `2: 2+2`, `3: 4`,
`4: g(a+0, 2+2)`, `5: g(a+0, 4)`, `6: g(a, 4)`,
`7: f(a+0, g(a+0, 2+2))`, `8: f(a, g(a+0, 2+2))`, `9: f(a, g(a+0, 4))`, `10: f(a, g(a, 4))`. -/
def runningExampleTerm : Fin 11 → ExampleLang.Term Empty
  | 0 => exConst 0
  | 1 => exBin 0 (exConst 0) (exConst 1)
  | 2 => exBin 0 (exConst 2) (exConst 2)
  | 3 => exConst 3
  | 4 => exBin 2 (exBin 0 (exConst 0) (exConst 1)) (exBin 0 (exConst 2) (exConst 2))
  | 5 => exBin 2 (exBin 0 (exConst 0) (exConst 1)) (exConst 3)
  | 6 => exBin 2 (exConst 0) (exConst 3)
  | 7 => exBin 1 (exBin 0 (exConst 0) (exConst 1))
      (exBin 2 (exBin 0 (exConst 0) (exConst 1)) (exBin 0 (exConst 2) (exConst 2)))
  | 8 => exBin 1 (exConst 0)
      (exBin 2 (exBin 0 (exConst 0) (exConst 1)) (exBin 0 (exConst 2) (exConst 2)))
  | 9 => exBin 1 (exConst 0) (exBin 2 (exBin 0 (exConst 0) (exConst 1)) (exConst 3))
  | 10 => exBin 1 (exConst 0) (exBin 2 (exConst 0) (exConst 3))

/-- The input equality set `{ a + 0 = a, 2 + 2 = 4 }` (`main.tex:708-709`). -/
def runningExampleAxioms : Set (ExampleLang.Term Empty × ExampleLang.Term Empty) :=
  {(runningExampleTerm 1, runningExampleTerm 0), (runningExampleTerm 2, runningExampleTerm 3)}

/-- C-graph for the Section 2 running example (`main.tex:781-816`):
- `e₀`: axiom `a + 0 = a` (`1 — 0`)
- `e₁`: axiom `2 + 2 = 4` (`2 — 3`)
- `e₂`: congruence `g(a+0, 2+2) = g(a+0, 4)` (`4 — 5`, justified by `2 — 3`)
- `e₃`: congruence `g(a+0, 4) = g(a, 4)` (`5 — 6`, justified by `1 — 0`)
- `e₄`: congruence `f(a+0, g(a+0, 2+2)) = f(a, g(a+0, 2+2))` (`7 — 8`, justified by `1 — 0`)
- `e₅`: congruence `f(a, g(a+0, 2+2)) = f(a, g(a+0, 4))` (`8 — 9`, justified by `4 — 5`)
- `e₆`: congruence `f(a, g(a+0, 4)) = f(a, g(a, 4))` (`9 — 10`, justified by `5 — 6`). -/
def runningExampleG : CGraph (Fin 11) (Fin 7) where
  edges := Finset.univ
  fst := fun e ↦ match e with
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 8 | 6 => 9
  snd := fun e ↦ match e with
    | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 8 | 5 => 9 | 6 => 10
  just := fun e ↦ match e with
    | 0 => .eq | 1 => .eq
    | 2 => .cong 2 3 | 3 => .cong 1 0
    | 4 => .cong 1 0 | 5 => .cong 4 5 | 6 => .cong 5 6

/-- **First-order term soundness** of the Section 2 running example
(`main.tex:708-730, 781-816`). -/
theorem runningExample_termSound :
    runningExampleG.TermSound runningExampleAxioms runningExampleTerm := by
  rw [CGraph.termSound_iff]
  constructor
  · intro e _ hj
    fin_cases e
    · left; exact Or.inl rfl
    · left; exact Or.inr rfl
    all_goals simp [runningExampleG] at hj
  · intro e _ c₁ c₂ hj
    fin_cases e
    · simp [runningExampleG] at hj
    · simp [runningExampleG] at hj
    · simp only [runningExampleG, Justification.cong.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      refine ⟨2, (2 : Fin 3), _, _, 1, rfl, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro i hi; fin_cases i
      · rfl
      · exact absurd rfl hi
    · simp only [runningExampleG, Justification.cong.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      refine ⟨2, (2 : Fin 3), _, _, 0, rfl, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro i hi; fin_cases i
      · exact absurd rfl hi
      · rfl
    · simp only [runningExampleG, Justification.cong.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      refine ⟨2, (1 : Fin 3), _, _, 0, rfl, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro i hi; fin_cases i
      · exact absurd rfl hi
      · rfl
    · simp only [runningExampleG, Justification.cong.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      refine ⟨2, (1 : Fin 3), _, _, 1, rfl, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro i hi; fin_cases i
      · rfl
      · exact absurd rfl hi
    · simp only [runningExampleG, Justification.cong.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      refine ⟨2, (1 : Fin 3), _, _, 1, rfl, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro i hi; fin_cases i
      · rfl
      · exact absurd rfl hi

/-- **Section 2 running example (`main.tex:781-816`)**: `runningExampleG` is valid, connects
`f(a+0, g(a+0, 2+2))` (vertex `7`) to `f(a, g(a, 4))` (vertex `10`), satisfies semantic equality in
every model of `{a+0 = a, 2+2 = 4}`, and strictly separates DAG size (`2`) from tree size (`3`). -/
theorem runningExample_dag_lt_tree :
    runningExampleG.IsValidCGraph ∧
    runningExampleG.EConnected 7 10 ∧
    runningExampleG.minDagSize 7 10 = 2 ∧
    runningExampleG.minTreeSize 7 10 = 3 ∧
    runningExampleG.optimalTreeSize 7 10 = 3 ∧
    ∀ (M : Type) [ExampleLang.Structure M] (val : Empty → M),
      (∀ p ∈ runningExampleAxioms, p.1.realize val = p.2.realize val) →
      (runningExampleTerm 7).realize val = (runningExampleTerm 10).realize val := by
  have hlink : ∀ (e : Fin 7) (u v : Fin 11),
      runningExampleG.fst e = u → runningExampleG.snd e = v → runningExampleG.Links e u v :=
    fun e u v h1 h2 ↦ CGraph.Links.mk (Finset.mem_univ e) (Or.inl ⟨h1, h2⟩)
  have hvalid : runningExampleG.IsValidCGraph := by
    rw [CGraph.isValidCGraph_iff]
    intro e _
    fin_cases e
    · exact runningExampleG.validEdge_of_eq (Finset.mem_univ _) rfl
    · exact runningExampleG.validEdge_of_eq (Finset.mem_univ _) rfl
    · rw [runningExampleG.validEdge_cong_iff (c₁ := 2) (c₂ := 3) rfl]
      refine ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 2 3).mpr ⟨?_⟩⟩
      exact .eqEdge 1 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl
    · rw [runningExampleG.validEdge_cong_iff (c₁ := 1) (c₂ := 0) rfl]
      refine ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 1 0).mpr ⟨?_⟩⟩
      exact .eqEdge 0 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl
    · rw [runningExampleG.validEdge_cong_iff (c₁ := 1) (c₂ := 0) rfl]
      refine ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 1 0).mpr ⟨?_⟩⟩
      exact .eqEdge 0 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl
    · rw [runningExampleG.validEdge_cong_iff (c₁ := 4) (c₂ := 5) rfl]
      refine ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 4 5).mpr ⟨?_⟩⟩
      exact .congEdge 2 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl
        (.eqEdge 1 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl)
    · rw [runningExampleG.validEdge_cong_iff (c₁ := 5) (c₂ := 6) rfl]
      refine ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 5 6).mpr ⟨?_⟩⟩
      exact .congEdge 3 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl
        (.eqEdge 0 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl)
  -- Concrete 3-step proof tree matching `main.tex:785-802` (uses `e₀` twice and `e₁` once).
  have hl0 : runningExampleG.Links 0 1 0 := hlink 0 1 0 rfl rfl
  have hl1 : runningExampleG.Links 1 2 3 := hlink 1 2 3 rfl rfl
  have hl2 : runningExampleG.Links 2 4 5 := hlink 2 4 5 rfl rfl
  have hl3 : runningExampleG.Links 3 5 6 := hlink 3 5 6 rfl rfl
  have hl4 : runningExampleG.Links 4 7 8 := hlink 4 7 8 rfl rfl
  have hl5 : runningExampleG.Links 5 8 9 := hlink 5 8 9 rfl rfl
  have hl6 : runningExampleG.Links 6 9 10 := hlink 6 9 10 rfl rfl
  have hj0 : runningExampleG.just 0 = .eq := rfl
  have hj1 : runningExampleG.just 1 = .eq := rfl
  have hj2 : runningExampleG.just 2 = .cong 2 3 := rfl
  have hj3 : runningExampleG.just 3 = .cong 1 0 := rfl
  have hj4 : runningExampleG.just 4 = .cong 1 0 := rfl
  have hj5 : runningExampleG.just 5 = .cong 4 5 := rfl
  have hj6 : runningExampleG.just 6 = .cong 5 6 := rfl
  let p0 : ProofTree runningExampleG 1 0 := .eqEdge 0 hl0 hj0
  let p1 : ProofTree runningExampleG 2 3 := .eqEdge 1 hl1 hj1
  let p2 : ProofTree runningExampleG 4 5 := .congEdge 2 hl2 hj2 p1
  let p3 : ProofTree runningExampleG 5 6 := .congEdge 3 hl3 hj3 p0
  let p4 : ProofTree runningExampleG 7 8 := .congEdge 4 hl4 hj4 p0
  let p5 : ProofTree runningExampleG 8 9 := .congEdge 5 hl5 hj5 p2
  let p6 : ProofTree runningExampleG 9 10 := .congEdge 6 hl6 hj6 p3
  let pMain : ProofTree runningExampleG 7 10 := (p4.trans p5).trans p6
  have hec : runningExampleG.EConnected 7 10 :=
    (CGraph.eConnected_iff_nonempty_proofTree _ 7 10).mpr ⟨pMain⟩
  -- Lower bound helper: potential `φ` on `Fin 11` with `7↦0, 8↦1, 9↦2, 10↦3` and `0↦1, 1↦0, 2↦0,
  -- 3↦1, 4↦0, 5↦1, 6↦2` satisfies `|φ b - φ a| ≤ q.treeSize` for every `ProofTree runningExampleG`.
  have htree_eq : runningExampleG.minTreeSize 7 10 = 3 := by
    refine le_antisymm ?_ ?_
    · have hpMain : pMain.treeSize = 3 := by
        dsimp only [pMain, p4, p5, p6, p2, p3, p0, p1]
        rw [ProofTree.treeSize_trans, ProofTree.treeSize_trans, ProofTree.treeSize_congEdge,
          ProofTree.treeSize_congEdge, ProofTree.treeSize_congEdge, ProofTree.treeSize_congEdge,
          ProofTree.treeSize_congEdge, ProofTree.treeSize_eqEdge, ProofTree.treeSize_eqEdge]
      exact (runningExampleG.minTreeSize_le pMain).trans_eq (by rw [hpMain]; rfl)
    · rw [CGraph.le_minTreeSize_iff]
      intro q
      let φ : Fin 11 → ℕ := fun x ↦ match x with
        | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1
        | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 2 | 10 => 3
      have hlip : ∀ {a b : Fin 11} (r : ProofTree runningExampleG a b),
          (φ b : ℤ) - (φ a : ℤ) ≤ (r.treeSize : ℤ) ∧
          (φ a : ℤ) - (φ b : ℤ) ≤ (r.treeSize : ℤ) := by
        intro a b r
        induction r with
        | refl _ => simp
        | eqEdge e hl hj =>
          fin_cases e
          · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [φ, runningExampleG]
          · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [φ, runningExampleG]
          all_goals simp [runningExampleG] at hj
        | congEdge e hl hj sub ih =>
          simp only [ProofTree.treeSize_congEdge]
          fin_cases e
          · simp [runningExampleG] at hj
          · simp [runningExampleG] at hj
          all_goals
            simp only [runningExampleG, Justification.cong.injEq] at hj
            rcases hj with ⟨rfl, rfl⟩
            rcases ih with ⟨ih1, ih2⟩
            simp only [φ, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at ih1 ih2
            have hsub1 : 1 ≤ sub.treeSize := by
              exact_mod_cast (by linarith : (1 : ℤ) ≤ (sub.treeSize : ℤ))
            rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simpa [φ, runningExampleG] using hsub1
        | trans _ _ ih1 ih2 =>
          simp only [ProofTree.treeSize_trans, Nat.cast_add]
          exact ⟨by linarith, by linarith⟩
      have h710 := (hlip q).1
      simp only [φ, Nat.cast_ofNat, Nat.cast_zero] at h710
      have hle : 3 ≤ q.treeSize := by omega
      exact_mod_cast hle
  have hdag_eq : runningExampleG.minDagSize 7 10 = 2 := by
    refine le_antisymm ?_ ?_
    · have hdagG : runningExampleG.dagSize = 2 := by
        rw [CGraph.dagSize_eq_card_nonCongEdges]
        have hset : runningExampleG.nonCongEdges = {0, 1} := by
          ext e; rw [CGraph.mem_nonCongEdges]; fin_cases e <;> simp [runningExampleG]
        rw [hset]; decide
      have hsubSelf : (runningExampleG.withEdges runningExampleG.edges).IsSubCGraph
          runningExampleG := by
        rw [CGraph.withEdges_self, CGraph.isSubCGraph_iff]
        exact ⟨CGraph.edgeSubset_refl _, hvalid⟩
      have hecSelf : (runningExampleG.withEdges runningExampleG.edges).EConnected 7 10 := by
        rw [CGraph.withEdges_self]; exact hec
      exact (runningExampleG.minDagSize_le hsubSelf hecSelf).trans_eq
        (by rw [CGraph.withEdges_self, hdagG]; rfl)
    · rw [CGraph.le_minDagSize_iff]
      intro S hsub hecH
      let H := runningExampleG.withEdges S
      obtain ⟨pH⟩ := (CGraph.eConnected_iff_nonempty_proofTree H 7 10).mp hecH
      have hmem0 : (0 : Fin 7) ∈ H.edges := by
        by_contra hno0
        have hkeep : ∀ {a b : Fin 11} (r : ProofTree H a b),
            (a = 1 ↔ b = 1) ∧ (a = 7 ↔ b = 7) := by
          intro a b r
          induction r with
          | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
          | eqEdge e hl hj =>
            have hje : runningExampleG.just e = .eq := hj
            have hend : (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) ∨
                (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) := hl.endpoints
            fin_cases e
            · exact absurd hl.edge_mem hno0
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
            all_goals simp [runningExampleG] at hje
          | congEdge e hl hj _ ih =>
            have hje : runningExampleG.just e = .cong _ _ := hj
            have hend : (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) ∨
                (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) := hl.endpoints
            fin_cases e
            · simp [runningExampleG] at hje
            · simp [runningExampleG] at hje
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
            · simp only [runningExampleG, Justification.cong.injEq] at hje
              rcases hje with ⟨rfl, rfl⟩
              exact absurd (ih.1.mp rfl) (by decide)
            · simp only [runningExampleG, Justification.cong.injEq] at hje
              rcases hje with ⟨rfl, rfl⟩
              exact absurd (ih.1.mp rfl) (by decide)
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
          | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
        exact absurd ((hkeep pH).2.mp rfl) (by decide)
      have hmem1 : (1 : Fin 7) ∈ H.edges := by
        by_contra hno1
        have hkeep : ∀ {a b : Fin 11} (r : ProofTree H a b),
            (a = 2 ↔ b = 2) ∧ (a = 4 ↔ b = 4) ∧ ((a = 7 ∨ a = 8) ↔ (b = 7 ∨ b = 8)) := by
          intro a b r
          induction r with
          | refl _ => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
          | eqEdge e hl hj =>
            have hje : runningExampleG.just e = .eq := hj
            have hend : (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) ∨
                (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) := hl.endpoints
            fin_cases e
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
            · exact absurd hl.edge_mem hno1
            all_goals simp [runningExampleG] at hje
          | congEdge e hl hj _ ih =>
            have hje : runningExampleG.just e = .cong _ _ := hj
            have hend : (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) ∨
                (runningExampleG.fst e = _ ∧ runningExampleG.snd e = _) := hl.endpoints
            fin_cases e
            · simp [runningExampleG] at hje
            · simp [runningExampleG] at hje
            · simp only [runningExampleG, Justification.cong.injEq] at hje
              rcases hje with ⟨rfl, rfl⟩
              exact absurd (ih.1.mp rfl) (by decide)
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
            · simp only [runningExampleG, Justification.cong.injEq] at hje
              rcases hje with ⟨rfl, rfl⟩
              exact absurd (ih.2.1.mp rfl) (by decide)
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [runningExampleG]
          | trans _ _ ih1 ih2 =>
            exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1, ih1.2.2.trans ih2.2.2⟩
        have hbad := (hkeep pH).2.2.mp (Or.inl rfl)
        revert hbad; decide
      have hsub_nc : ({0, 1} : Finset (Fin 7)) ⊆ H.nonCongEdges := by
        intro e he
        rw [CGraph.mem_nonCongEdges]
        rcases Finset.mem_insert.mp he with rfl | h1
        · exact ⟨hmem0, rfl⟩
        · rw [Finset.mem_singleton] at h1; subst h1
          exact ⟨hmem1, rfl⟩
      have hcard : 2 ≤ H.dagSize := by
        rw [CGraph.dagSize_eq_card_nonCongEdges]
        exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 7)).card).trans (Finset.card_le_card hsub_nc)
      exact ENat.natCast_le_natCast.mpr hcard
  refine ⟨hvalid, hec, hdag_eq, htree_eq,
    (runningExampleG.optimalTreeSize_eq_minTreeSize 7 10).trans htree_eq, ?_⟩
  intro M _ val hA
  exact runningExample_termSound.realize_eq_of_eConnected hA hec

/-! ### Section 3.1 Triangle Example (`main.tex:941-943`) -/

/-- Triangle c-graph with edges `a = b`, `b = c`, `a = c` (`main.tex:941-943`). -/
def triangleG : CGraph (Fin 3) (Fin 3) where
  edges := Finset.univ
  fst := fun e ↦ match e with | 0 => 0 | 1 => 1 | 2 => 0
  snd := fun e ↦ match e with | 0 => 1 | 1 => 2 | 2 => 2
  just := fun _ ↦ .eq

/-- Spanning tree `{a = b, b = c}` discarding the shortcut `a = c` (`main.tex:942-943`). -/
def triangleSpanTree : CGraph (Fin 3) (Fin 3) :=
  triangleG.withEdges ({0, 1} : Finset (Fin 3))

/-- **Section 3.1 triangle separation (`main.tex:941-943`)**: the full c-graph admits a proof of
`a = c` of size `1` (together with an optimal `RepairedILPSolution` of objective `2`), whereas the
spanning tree forces size `2`. -/
theorem triangle_cgraph_vs_spanningTree :
    triangleG.minTreeSize 0 2 = 1 ∧
    triangleG.minDagSize 0 2 = 1 ∧
    triangleSpanTree.minTreeSize 0 2 = 2 ∧
    triangleSpanTree.minDagSize 0 2 = 2 ∧
    ∃ sol : RepairedILPSolution triangleG 0 2, sol.objective = 2 := by
  have hts_G : triangleG.minTreeSize 0 2 = 1 := by
    refine le_antisymm ?_ ?_
    · have hl : triangleG.Links 2 0 2 := CGraph.Links.mk (Finset.mem_univ 2) (Or.inl ⟨rfl, rfl⟩)
      have hp : (ProofTree.eqEdge 2 hl rfl).treeSize = 1 := ProofTree.treeSize_eqEdge 2 hl rfl
      exact (triangleG.minTreeSize_le (.eqEdge 2 hl rfl)).trans_eq (by rw [hp]; rfl)
    · rw [CGraph.le_minTreeSize_iff]
      intro p
      have hne : p.treeSize ≠ 0 := by
        intro h0
        have : ∀ {a b : Fin 3} (q : ProofTree triangleG a b), q.treeSize = 0 → a = b := by
          intro a b q hq
          induction q with
          | refl _ => rfl
          | eqEdge _ _ _ => simp at hq
          | congEdge e _ hj _ _ => simp [triangleG] at hj
          | trans _ _ ih1 ih2 =>
            simp only [ProofTree.treeSize_trans, Nat.add_eq_zero_iff] at hq
            exact (ih1 hq.1).trans (ih2 hq.2)
        exact absurd (this p h0) (by decide)
      exact ENat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero hne)
  let G1 := triangleG.withEdges ({2} : Finset (Fin 3))
  have hsub1 : G1.IsSubCGraph triangleG := by
    rw [CGraph.isSubCGraph_iff]
    refine ⟨triangleG.withEdges_edgeSubset (Finset.subset_univ _), ?_⟩
    rw [CGraph.isValidCGraph_iff]
    intro e he; exact G1.validEdge_of_eq he rfl
  have hec1 : G1.EConnected 0 2 :=
    (CGraph.eConnected_iff_nonempty_proofTree G1 0 2).mpr
      ⟨.eqEdge 2 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl⟩
  have hdag1 : G1.dagSize = 1 := by
    rw [CGraph.dagSize_eq_card_nonCongEdges]
    have hset : G1.nonCongEdges = {2} := by
      ext e; rw [CGraph.mem_nonCongEdges]; fin_cases e <;> simp [G1, triangleG]
    rw [hset]; decide
  have hmin1 : triangleG.IsMinDagSize G1 0 2 := by
    rw [CGraph.isMinDagSize_iff]
    refine ⟨hsub1, hec1, fun H hsubH hecH ↦ ?_⟩
    rw [hdag1]
    by_contra hlt
    have h0 : H.dagSize = 0 := by omega
    have hnc : H.nonCongEdges = ∅ :=
      Finset.card_eq_zero.mp (by rw [← CGraph.dagSize_eq_card_nonCongEdges]; exact h0)
    obtain ⟨p⟩ := (CGraph.eConnected_iff_nonempty_proofTree H 0 2).mp hecH
    have : ∀ {a b : Fin 3} (q : ProofTree H a b), a = b := by
      intro a b q
      induction q with
      | refl _ => rfl
      | eqEdge e hl hj =>
        have : e ∈ H.nonCongEdges := CGraph.mem_nonCongEdges.mpr ⟨hl.edge_mem, hj⟩
        rw [hnc] at this; cases this
      | congEdge e hl hj _ _ =>
        have hje := (hsubH.edgeSubset.just_eq hl.edge_mem).symm.trans hj
        simp [triangleG] at hje
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact absurd (this p) (by decide)
  have hdag_G : triangleG.minDagSize 0 2 = 1 := by
    refine le_antisymm ((triangleG.minDagSize_le hsub1 hec1).trans_eq (by rw [hdag1]; rfl)) ?_
    rw [CGraph.le_minDagSize_iff]
    intro S hsubH hecH
    have hle := hmin1.le_dagSize hsubH hecH
    rw [hdag1] at hle
    exact ENat.natCast_le_natCast.mpr hle
  obtain ⟨⟨sol, hsol⟩, _⟩ := repairedILP_minObjective_eq hmin1
  rw [hdag1] at hsol
  have hts_T : triangleSpanTree.minTreeSize 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have hl0 : triangleSpanTree.Links 0 0 1 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hl1 : triangleSpanTree.Links 1 1 2 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hj0 : triangleSpanTree.just 0 = .eq := rfl
      have hj1 : triangleSpanTree.just 1 = .eq := rfl
      let pT : ProofTree triangleSpanTree 0 2 :=
        (ProofTree.eqEdge 0 hl0 hj0).trans (.eqEdge 1 hl1 hj1)
      have hpT : pT.treeSize = 2 := by
        dsimp only [pT]
        rw [ProofTree.treeSize_trans, ProofTree.treeSize_eqEdge, ProofTree.treeSize_eqEdge]
      exact (triangleSpanTree.minTreeSize_le pT).trans_eq (by rw [hpT]; rfl)
    · rw [CGraph.le_minTreeSize_iff]
      intro p
      have hlip : ∀ {a b : Fin 3} (q : ProofTree triangleSpanTree a b),
          (b.1 : ℤ) - (a.1 : ℤ) ≤ (q.treeSize : ℤ) ∧
          (a.1 : ℤ) - (b.1 : ℤ) ≤ (q.treeSize : ℤ) := by
        intro a b q
        induction q with
        | refl _ => simp
        | eqEdge e hl _ =>
          have he := hl.edge_mem
          fin_cases e
          · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [triangleSpanTree, triangleG]
          · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [triangleSpanTree, triangleG]
          · exfalso; revert he; decide
        | congEdge e _ hj _ _ => simp [triangleSpanTree, triangleG] at hj
        | trans _ _ ih1 ih2 =>
          simp only [ProofTree.treeSize_trans, Nat.cast_add]
          exact ⟨by linarith, by linarith⟩
      have h02 := (hlip p).1
      simp at h02
      exact ENat.natCast_le_natCast.mpr (by omega)
  have hdag_T : triangleSpanTree.minDagSize 0 2 = 2 := by
    refine le_antisymm ((triangleSpanTree.minDagSize_le_minTreeSize 0 2).trans hts_T.le) ?_
    rw [CGraph.le_minDagSize_iff]
    intro S hsubH hecH
    let H := triangleSpanTree.withEdges S
    obtain ⟨p⟩ := (CGraph.eConnected_iff_nonempty_proofTree H 0 2).mp hecH
    have h0in : (0 : Fin 3) ∈ H.edges := by
      by_contra hno
      have : ∀ {a b : Fin 3} (q : ProofTree H a b), a = 0 ↔ b = 0 := by
        intro a b q
        induction q with
        | refl _ => exact Iff.rfl
        | eqEdge e hl _ =>
          have heT := hsubH.edgeSubset.edges_subset hl.edge_mem
          have hend : (triangleG.fst e = _ ∧ triangleG.snd e = _) ∨
              (triangleG.fst e = _ ∧ triangleG.snd e = _) := hl.endpoints
          fin_cases e
          · exact absurd hl.edge_mem hno
          · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [triangleG]
          · exfalso; revert heT; decide
        | congEdge e hl hj _ _ =>
          simp [H, triangleSpanTree, triangleG] at hj
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact absurd ((this p).mp rfl) (by decide)
    have h1in : (1 : Fin 3) ∈ H.edges := by
      by_contra hno
      have : ∀ {a b : Fin 3} (q : ProofTree H a b), a = 2 ↔ b = 2 := by
        intro a b q
        induction q with
        | refl _ => exact Iff.rfl
        | eqEdge e hl _ =>
          have heT := hsubH.edgeSubset.edges_subset hl.edge_mem
          have hend : (triangleG.fst e = _ ∧ triangleG.snd e = _) ∨
              (triangleG.fst e = _ ∧ triangleG.snd e = _) := hl.endpoints
          fin_cases e
          · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [triangleG]
          · exact absurd hl.edge_mem hno
          · exfalso; revert heT; decide
        | congEdge e hl hj _ _ =>
          simp [H, triangleSpanTree, triangleG] at hj
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact absurd ((this p).mpr rfl) (by decide)
    have hsub_nc : ({0, 1} : Finset (Fin 3)) ⊆ H.nonCongEdges := by
      intro e he
      rw [CGraph.mem_nonCongEdges]
      rcases Finset.mem_insert.mp he with rfl | h1
      · exact ⟨h0in, rfl⟩
      · rw [Finset.mem_singleton] at h1; subst h1
        exact ⟨h1in, rfl⟩
    have hcard : 2 ≤ H.dagSize := by
      rw [CGraph.dagSize_eq_card_nonCongEdges]
      exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub_nc)
    exact ENat.natCast_le_natCast.mpr hcard
  exact ⟨hts_G, hdag_G, hts_T, hdag_T, sol, hsol⟩

/-! ### Figure 2 Example: `a + 0 + 0 = a` (`main.tex:978-986`) -/

/-- Figure 2 c-graph proving `a + 0 + 0 = a` (`main.tex:978-986`): vertices `0: a+0+0`, `1: a+0`,
`2: a`, axiom edge `e₁ : 1 — 2`, and congruence edge `e₀ : 0 — 1` justified by `(1, 2)`. -/
def fig2G : CGraph (Fin 3) (Fin 2) where
  edges := Finset.univ
  fst := fun e ↦ match e with | 0 => 0 | 1 => 1
  snd := fun e ↦ match e with | 0 => 1 | 1 => 2
  just := fun e ↦ match e with | 0 => .cong 1 2 | 1 => .eq

/-- **Figure 2 (`main.tex:978-986`)**: `fig2G` is valid, connects `a + 0 + 0` (`0`) to `a` (`2`),
has `minDagSize = 1`, `minTreeSize = optimalTreeSize = 2`, and admits an optimal
`RepairedILPSolution` of objective `2`. -/
theorem fig2_example :
    fig2G.IsValidCGraph ∧
    fig2G.EConnected 0 2 ∧
    fig2G.minDagSize 0 2 = 1 ∧
    fig2G.minTreeSize 0 2 = 2 ∧
    fig2G.optimalTreeSize 0 2 = 2 ∧
    ∃ sol : RepairedILPSolution fig2G 0 2, sol.objective = 2 := by
  have hvalid : fig2G.IsValidCGraph := by
    rw [CGraph.isValidCGraph_iff]
    intro e _
    fin_cases e
    · rw [fig2G.validEdge_cong_iff (c₁ := 1) (c₂ := 2) rfl]
      exact ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 1 2).mpr
        ⟨.eqEdge 1 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl⟩⟩
    · exact fig2G.validEdge_of_eq (Finset.mem_univ _) rfl
  have hl0 : fig2G.Links 0 0 1 := CGraph.Links.mk (Finset.mem_univ 0) (Or.inl ⟨rfl, rfl⟩)
  have hl1 : fig2G.Links 1 1 2 := CGraph.Links.mk (Finset.mem_univ 1) (Or.inl ⟨rfl, rfl⟩)
  have hj0 : fig2G.just 0 = .cong 1 2 := rfl
  have hj1 : fig2G.just 1 = .eq := rfl
  let pMain : ProofTree fig2G 0 2 :=
    (ProofTree.congEdge 0 hl0 hj0 (.eqEdge 1 hl1 hj1)).trans (.eqEdge 1 hl1 hj1)
  have hec : fig2G.EConnected 0 2 := (CGraph.eConnected_iff_nonempty_proofTree _ 0 2).mpr ⟨pMain⟩
  have hdag1 : fig2G.dagSize = 1 := by
    rw [CGraph.dagSize_eq_card_nonCongEdges]
    have hset : fig2G.nonCongEdges = {1} := by
      ext e; rw [CGraph.mem_nonCongEdges]; fin_cases e <;> simp [fig2G]
    rw [hset]; decide
  have hmin : fig2G.IsMinDagSize fig2G 0 2 := by
    rw [CGraph.isMinDagSize_iff, CGraph.isSubCGraph_iff]
    refine ⟨⟨CGraph.edgeSubset_refl _, hvalid⟩, hec, fun H hsubH hecH ↦ ?_⟩
    rw [hdag1]
    by_contra hlt
    have h0 : H.dagSize = 0 := by omega
    have hnc : H.nonCongEdges = ∅ :=
      Finset.card_eq_zero.mp (by rw [← CGraph.dagSize_eq_card_nonCongEdges]; exact h0)
    obtain ⟨p⟩ := (CGraph.eConnected_iff_nonempty_proofTree H 0 2).mp hecH
    have : ∀ {a b : Fin 3} (q : ProofTree H a b), a = b := by
      intro a b q
      induction q with
      | refl _ => rfl
      | eqEdge e hl hj =>
        have : e ∈ H.nonCongEdges := CGraph.mem_nonCongEdges.mpr ⟨hl.edge_mem, hj⟩
        rw [hnc] at this; cases this
      | congEdge e hl hj _ ih =>
        have hje := (hsubH.edgeSubset.just_eq hl.edge_mem).symm.trans hj
        fin_cases e
        · simp only [fig2G, Justification.cong.injEq] at hje
          rcases hje with ⟨rfl, rfl⟩
          exact absurd ih (by decide)
        · simp [fig2G] at hje
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact absurd (this p) (by decide)
  have hdag_eq : fig2G.minDagSize 0 2 = 1 := by
    have hsubSelf : (fig2G.withEdges fig2G.edges).IsSubCGraph fig2G := by
      rw [CGraph.withEdges_self]; exact hmin.isSubCGraph
    have hecSelf : (fig2G.withEdges fig2G.edges).EConnected 0 2 := by
      rw [CGraph.withEdges_self]; exact hec
    refine le_antisymm
      ((fig2G.minDagSize_le hsubSelf hecSelf).trans_eq (by rw [CGraph.withEdges_self, hdag1]; rfl))
      ?_
    rw [CGraph.le_minDagSize_iff]
    intro S hsubH hecH
    have := hmin.le_dagSize hsubH hecH
    rw [hdag1] at this
    exact ENat.natCast_le_natCast.mpr this
  have hts_eq : fig2G.minTreeSize 0 2 = 2 := by
    have hpMain : pMain.treeSize = 2 := by
      dsimp only [pMain]
      rw [ProofTree.treeSize_trans, ProofTree.treeSize_congEdge, ProofTree.treeSize_eqEdge]
    refine le_antisymm ((fig2G.minTreeSize_le pMain).trans_eq (by rw [hpMain]; rfl)) ?_
    rw [CGraph.le_minTreeSize_iff]
    intro q
    have hlip : ∀ {a b : Fin 3} (r : ProofTree fig2G a b),
        (b.1 : ℤ) - (a.1 : ℤ) ≤ (r.treeSize : ℤ) ∧
        (a.1 : ℤ) - (b.1 : ℤ) ≤ (r.treeSize : ℤ) := by
      intro a b r
      induction r with
      | refl _ => simp
      | eqEdge e hl hj =>
        fin_cases e
        · simp [fig2G] at hj
        · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fig2G]
      | congEdge e hl hj sub ih =>
        simp only [ProofTree.treeSize_congEdge]
        fin_cases e
        · simp only [fig2G, Justification.cong.injEq] at hj
          rcases hj with ⟨rfl, rfl⟩
          rcases ih with ⟨ih1, ih2⟩
          simp only [Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one] at ih1 ih2
          have hsub1 : 1 ≤ sub.treeSize := by exact_mod_cast (by linarith : (1 : ℤ) ≤ sub.treeSize)
          rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [fig2G] using hsub1
        · simp [fig2G] at hj
      | trans _ _ ih1 ih2 =>
        simp only [ProofTree.treeSize_trans, Nat.cast_add]
        exact ⟨by linarith, by linarith⟩
    have h02 := (hlip q).1
    simp at h02
    exact ENat.natCast_le_natCast.mpr (by omega)
  obtain ⟨⟨sol, hsol⟩, _⟩ := repairedILP_minObjective_eq hmin
  rw [hdag1] at hsol
  exact ⟨hvalid, hec, hdag_eq, hts_eq, (fig2G.optimalTreeSize_eq_minTreeSize 0 2).trans hts_eq,
    sol, hsol⟩

/-! ### Section 5.1 Non-Optimality of Greedy with Reduced-Forest Estimates (`main.tex:1279-1280`) -/

private def nonOptG : CGraph (Fin 7) (Fin 7) where
  edges := Finset.univ
  fst := fun e ↦ match e with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 6
  snd := fun e ↦ match e with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 4
  just := fun e ↦ match e with | 0 => .cong 3 4 | _ => .eq

private def nonOptF : CGraph (Fin 7) (Fin 7) :=
  nonOptG.withEdges ({1, 2, 4, 5, 6} : Finset (Fin 7))

/-- **Non-optimality of Figure 5 `greedy` with reduced-forest estimates** (`main.tex:1279-1280`):
there exists a finite valid c-graph `G`, a valid acyclic reduced spanning forest `F` of `G` with
the same connected components, and vertices `s, t` such that under the forest size estimates `wF`,
EVERY shortest-path oracle causes `greedy` (for EVERY fuel `T`) to output a proof with strictly
larger tree size AND strictly larger DAG size than optimal (`1 < 2`). -/
theorem greedy_not_optimal :
    ∃ (G F : CGraph (Fin 7) (Fin 7)) (s t : Fin 7),
      G.IsValidCGraph ∧
      F.IsSubCGraph G ∧
      (∀ u v, G.EConnected u v → F.EConnected u v) ∧
      F.congEdges = ∅ ∧
      let wF : Fin 7 → ℕ∞ := fun e ↦
        match G.just e with
        | .eq => 1
        | .cong l r => F.minTreeSize l r
      G.minTreeSize s t = 1 ∧
      G.minDagSize s t = 1 ∧
      ∀ (sp : (a b : Fin 7) → Option (CWalk G a b))
        (unopt : (a b : Fin 7) → Option (ProofTree G a b))
        (T : ℕ),
        (∀ a b, G.EConnected a b →
          ∃ w, sp a b = some w ∧ w.weight wF = G.weightedDist wF a b) →
        let res := greedy G sp unopt s t T
        (G.withEdges res.usedEdges).minTreeSize s t = 2 ∧
        (G.withEdges res.usedEdges).minDagSize s t = 2 := by
  refine ⟨nonOptG, nonOptF, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CGraph.isValidCGraph_iff]
    intro e _
    fin_cases e
    · rw [nonOptG.validEdge_cong_iff (c₁ := 3) (c₂ := 4) rfl]
      exact ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 3 4).mpr
        ⟨.eqEdge 3 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl⟩⟩
    all_goals exact nonOptG.validEdge_of_eq (Finset.mem_univ _) rfl
  · rw [CGraph.isSubCGraph_iff]
    refine ⟨nonOptG.withEdges_edgeSubset (Finset.subset_univ _), ?_⟩
    rw [CGraph.isValidCGraph_iff]
    intro e he
    fin_cases e
    · exfalso; revert he; decide
    all_goals exact nonOptF.validEdge_of_eq he rfl
  · intro u v huv
    have hedge_F : ∀ e : Fin 7, nonOptF.EConnected (nonOptG.fst e) (nonOptG.snd e) := by
      intro e
      have hl1 : nonOptF.Links 1 0 2 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hl2 : nonOptF.Links 2 2 1 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hl4 : nonOptF.Links 4 3 5 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hl5 : nonOptF.Links 5 5 6 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hl6 : nonOptF.Links 6 6 4 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      rw [CGraph.eConnected_iff_nonempty_proofTree]
      fin_cases e
      · exact ⟨(ProofTree.eqEdge 1 hl1 rfl).trans (.eqEdge 2 hl2 rfl)⟩
      · exact ⟨.eqEdge 1 hl1 rfl⟩
      · exact ⟨.eqEdge 2 hl2 rfl⟩
      · exact ⟨((ProofTree.eqEdge 4 hl4 rfl).trans (.eqEdge 5 hl5 rfl)).trans (.eqEdge 6 hl6 rfl)⟩
      · exact ⟨.eqEdge 4 hl4 rfl⟩
      · exact ⟨.eqEdge 5 hl5 rfl⟩
      · exact ⟨.eqEdge 6 hl6 rfl⟩
    obtain ⟨p⟩ := (CGraph.eConnected_iff_nonempty_proofTree nonOptG u v).mp huv
    clear huv
    induction p with
    | refl a => exact nonOptF.eConnected_refl a
    | eqEdge e hl _ =>
      rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge_F e
      · exact (hedge_F e).symm
    | congEdge e hl _ _ _ =>
      rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hedge_F e
      · exact (hedge_F e).symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · ext e
    rw [CGraph.mem_congEdges]
    fin_cases e <;> decide
  · refine le_antisymm ?_ ?_
    · have hl0 : nonOptG.Links 0 0 1 := CGraph.Links.mk (Finset.mem_univ 0) (Or.inl ⟨rfl, rfl⟩)
      have hl3 : nonOptG.Links 3 3 4 := CGraph.Links.mk (Finset.mem_univ 3) (Or.inl ⟨rfl, rfl⟩)
      have hj0 : nonOptG.just 0 = .cong 3 4 := rfl
      have hj3 : nonOptG.just 3 = .eq := rfl
      have hp : (ProofTree.congEdge 0 hl0 hj0 (.eqEdge 3 hl3 hj3)).treeSize = 1 := by
        rw [ProofTree.treeSize_congEdge, ProofTree.treeSize_eqEdge]
      exact (nonOptG.minTreeSize_le (.congEdge 0 hl0 hj0 (.eqEdge 3 hl3 hj3))).trans_eq
        (by rw [hp]; rfl)
    · rw [CGraph.le_minTreeSize_iff]
      intro p
      have hne : p.treeSize ≠ 0 := by
        intro h0
        have : ∀ {a b : Fin 7} (q : ProofTree nonOptG a b), q.treeSize = 0 → a = b := by
          intro a b q hq
          induction q with
          | refl _ => rfl
          | eqEdge _ _ _ => simp at hq
          | congEdge e _ hj _ ih =>
            simp only [ProofTree.treeSize_congEdge] at hq
            have hlr := ih hq
            fin_cases e
            · simp only [nonOptG] at hj
              injection hj with h1 h2; subst h1; subst h2; exact absurd hlr (by decide)
            all_goals simp [nonOptG] at hj
          | trans _ _ ih1 ih2 =>
            simp only [ProofTree.treeSize_trans, Nat.add_eq_zero_iff] at hq
            exact (ih1 hq.1).trans (ih2 hq.2)
        exact absurd (this p h0) (by decide)
      exact ENat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero hne)
  · refine le_antisymm ?_ ?_
    · let G' := nonOptG.withEdges ({0, 3} : Finset (Fin 7))
      have hsub : G'.IsSubCGraph nonOptG := by
        rw [CGraph.isSubCGraph_iff]
        refine ⟨nonOptG.withEdges_edgeSubset (Finset.subset_univ _), ?_⟩
        rw [CGraph.isValidCGraph_iff]
        intro e he
        fin_cases e
        · rw [G'.validEdge_cong_iff (c₁ := 3) (c₂ := 4) rfl]
          exact ⟨he, (CGraph.eConnected_iff_nonempty_proofTree _ 3 4).mpr
            ⟨.eqEdge 3 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl⟩⟩
        · exfalso; revert he; decide
        · exfalso; revert he; decide
        · exact G'.validEdge_of_eq he rfl
        · exfalso; revert he; decide
        · exfalso; revert he; decide
        · exfalso; revert he; decide
      have hec : G'.EConnected 0 1 :=
        (CGraph.eConnected_iff_nonempty_proofTree _ 0 1).mpr
          ⟨.congEdge 0 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl
            (.eqEdge 3 (CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)) rfl)⟩
      have hdag : G'.dagSize = 1 := by
        rw [CGraph.dagSize_eq_card_nonCongEdges]
        have hset : G'.nonCongEdges = {3} := by
          ext e; rw [CGraph.mem_nonCongEdges]; fin_cases e <;> simp [G', nonOptG]
        rw [hset]; decide
      exact (nonOptG.minDagSize_le hsub hec).trans_eq (by rw [hdag]; rfl)
    · rw [CGraph.le_minDagSize_iff]
      intro S hsub hec
      let G' := nonOptG.withEdges S
      have hne : G'.dagSize ≠ 0 := by
        intro h0
        have hnc : G'.nonCongEdges = ∅ :=
          Finset.card_eq_zero.mp (by rw [← CGraph.dagSize_eq_card_nonCongEdges]; exact h0)
        obtain ⟨p⟩ := (CGraph.eConnected_iff_nonempty_proofTree G' 0 1).mp hec
        have : ∀ {a b : Fin 7} (q : ProofTree G' a b), a = b := by
          intro a b q
          induction q with
          | refl _ => rfl
          | eqEdge e hl hj =>
            have : e ∈ G'.nonCongEdges := CGraph.mem_nonCongEdges.mpr ⟨hl.edge_mem, hj⟩
            rw [hnc] at this; cases this
          | congEdge e hl hj _ ih =>
            have hje : nonOptG.just e = .cong _ _ := hj
            fin_cases e
            · simp only [nonOptG] at hje
              injection hje with h1 h2; subst h1; subst h2; exact absurd ih (by decide)
            all_goals simp [nonOptG] at hje
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        exact absurd (this p) (by decide)
      exact ENat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero hne)
  · intro sp unopt T hsp
    dsimp only
    set wF : Fin 7 → ℕ∞ := fun e ↦
      match nonOptG.just e with
      | .eq => 1
      | .cong l r => nonOptF.minTreeSize l r
    set res := greedy nonOptG sp unopt 0 1 T
    have hF34 : nonOptF.minTreeSize 3 4 = 3 := by
      refine le_antisymm ?_ ?_
      · have hl4 : nonOptF.Links 4 3 5 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
        have hl5 : nonOptF.Links 5 5 6 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
        have hl6 : nonOptF.Links 6 6 4 := CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
        have hj4 : nonOptF.just 4 = .eq := rfl
        have hj5 : nonOptF.just 5 = .eq := rfl
        have hj6 : nonOptF.just 6 = .eq := rfl
        let pF : ProofTree nonOptF 3 4 :=
          ((ProofTree.eqEdge 4 hl4 hj4).trans (.eqEdge 5 hl5 hj5)).trans (.eqEdge 6 hl6 hj6)
        have hpF : pF.treeSize = 3 := by
          dsimp only [pF]
          rw [ProofTree.treeSize_trans, ProofTree.treeSize_trans, ProofTree.treeSize_eqEdge,
            ProofTree.treeSize_eqEdge, ProofTree.treeSize_eqEdge]
        exact (nonOptF.minTreeSize_le pF).trans_eq (by rw [hpF]; rfl)
      · rw [CGraph.le_minTreeSize_iff]
        intro p
        let φ : Fin 7 → ℕ := fun x ↦ match x with | 4 => 3 | 5 => 1 | 6 => 2 | _ => 0
        have hlip : ∀ {a b : Fin 7} (q : ProofTree nonOptF a b),
            (φ b : ℤ) - (φ a : ℤ) ≤ (q.treeSize : ℤ) ∧
            (φ a : ℤ) - (φ b : ℤ) ≤ (q.treeSize : ℤ) := by
          intro a b q
          induction q with
          | refl _ => simp
          | eqEdge e hl _ =>
            have he := hl.edge_mem
            fin_cases e
            · exfalso; revert he; decide
            · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [φ, nonOptF, nonOptG]
            · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [φ, nonOptF, nonOptG]
            · exfalso; revert he; decide
            · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [φ, nonOptF, nonOptG]
            · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [φ, nonOptF, nonOptG]
            · rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [φ, nonOptF, nonOptG]
          | congEdge e hl hj _ _ =>
            have he := hl.edge_mem
            fin_cases e
            · exfalso; revert he; decide
            all_goals simp [nonOptF, nonOptG] at hj
          | trans _ _ ih1 ih2 =>
            simp only [ProofTree.treeSize_trans, Nat.cast_add]
            exact ⟨by linarith, by linarith⟩
        have h34 := (hlip p).1
        simp only [φ, Nat.cast_ofNat, Nat.cast_zero] at h34
        have hle : 3 ≤ p.treeSize := by omega
        exact_mod_cast hle
    have hwF0 : wF 0 = 3 := by simp [wF, nonOptG, hF34]
    have hwF_ne : ∀ e : Fin 7, e ≠ 0 → wF e = 1 := by
      intro e he
      fin_cases e
      · exact absurd rfl he
      all_goals simp [wF, nonOptG]
    have hdist01 : nonOptG.weightedDist wF 0 1 = 2 := by
      refine le_antisymm ?_ ?_
      · have hl1 : nonOptG.Links 1 0 2 := CGraph.Links.mk (Finset.mem_univ 1) (Or.inl ⟨rfl, rfl⟩)
        have hl2 : nonOptG.Links 2 2 1 := CGraph.Links.mk (Finset.mem_univ 2) (Or.inl ⟨rfl, rfl⟩)
        have h := nonOptG.weightedDist_le wF (.cons 1 hl1 (.cons 2 hl2 (.nil 1)))
        have hwt : (CWalk.cons 1 hl1 (.cons 2 hl2 (.nil 1))).weight wF = 2 := by
          rw [CWalk.weight_cons, CWalk.weight_cons, CWalk.weight_nil,
            hwF_ne 1 (by decide), hwF_ne 2 (by decide)]
          rfl
        exact h.trans_eq hwt
      · rw [CGraph.le_weightedDist_iff]
        intro w
        let ψ : Fin 7 → ℕ := fun x ↦ match x with | 1 => 2 | 2 => 1 | _ => 0
        have hwalk_lb : ∀ {a b : Fin 7} (q : CWalk nonOptG a b),
            (3 : ℕ∞) ≤ q.weight wF ∨
            ((ψ b : ℤ) - (ψ a : ℤ) ≤ (q.weight wF).toNat ∧ q.weight wF ≠ ⊤) := by
          intro a b q
          induction q with
          | nil _ => exact Or.inr ⟨by simp, by simp⟩
          | @cons x y z e hl rest ih =>
            by_cases he0 : e = 0
            · subst he0; left; simp only [CWalk.weight_cons, hwF0]; exact le_self_add
            · have hwe : wF e = 1 := hwF_ne e he0
              rcases ih with hbig | ⟨hdiff, hne⟩
              · left; simp only [CWalk.weight_cons, hwe]; exact hbig.trans le_add_self
              · right
                have hne' : (CWalk.cons e hl rest).weight wF ≠ ⊤ := by
                  simp [CWalk.weight_cons, hwe, hne]
                have htoNat : ((CWalk.cons e hl rest).weight wF).toNat =
                    1 + (rest.weight wF).toNat := by
                  cases hr : rest.weight wF with
                  | top => exact absurd hr hne
                  | coe m => simp [CWalk.weight_cons, hwe, hr]
                have hstep : (ψ y : ℤ) - (ψ x : ℤ) ≤ 1 := by
                  fin_cases e
                  · exact absurd rfl he0
                  all_goals rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ψ, nonOptG]
                refine ⟨?_, hne'⟩
                rw [htoNat]; omega
        rcases hwalk_lb w with hbig | ⟨hdiff, hne⟩
        · exact (by decide : (2 : ℕ∞) ≤ 3).trans hbig
        · cases hw : w.weight wF with
          | top => exact absurd hw hne
          | coe m =>
            rw [hw] at hdiff
            simp only [ψ, ENat.toNat_natCast, Nat.cast_ofNat, Nat.cast_zero] at hdiff
            have hle : 2 ≤ m := by omega
            exact_mod_cast hle
    have hec01 : nonOptG.EConnected 0 1 := by
      have hl1 : nonOptG.Links 1 0 2 := CGraph.Links.mk (Finset.mem_univ 1) (Or.inl ⟨rfl, rfl⟩)
      have hl2 : nonOptG.Links 2 2 1 := CGraph.Links.mk (Finset.mem_univ 2) (Or.inl ⟨rfl, rfl⟩)
      exact (CGraph.eConnected_iff_nonempty_proofTree _ 0 1).mpr
        ⟨(ProofTree.eqEdge 1 hl1 rfl).trans (.eqEdge 2 hl2 rfl)⟩
    obtain ⟨w, hw_eq, hw_wt⟩ := hsp 0 1 hec01
    rw [hdist01] at hw_wt
    have hno0 : ∀ e ∈ w.edgeList, e ≠ 0 := by
      have hmem_le : ∀ {a b : Fin 7} (q : CWalk nonOptG a b) (e : Fin 7),
          e ∈ q.edgeList → wF e ≤ q.weight wF := by
        intro a b q e he
        induction q with
        | nil _ => simp at he
        | cons e' _ r ihr =>
          rw [CWalk.edgeList_cons, List.mem_cons] at he
          rw [CWalk.weight_cons]
          rcases he with rfl | hr
          · exact le_self_add
          · exact (ihr hr).trans le_add_self
      intro e he h0
      subst h0
      have := (hmem_le w 0 he).trans_eq hw_wt
      rw [hwF0] at this
      exact absurd this (by decide)
    have hproc_eq : ∀ {a b : Fin 7} (q : CWalk nonOptG a b) (st : GreedyState nonOptG),
        (∀ e ∈ q.edgeList, e ≠ 0) →
        greedyProcessWalk nonOptG unopt q st =
          { st with usedEdges := st.usedEdges ∪ q.edgeList.toFinset } := by
      intro a b q st hne0
      induction q generalizing st with
      | nil _ =>
        rw [greedyProcessWalk_nil]
        simp
      | cons e hl r ihr =>
        have he0 : e ≠ 0 := hne0 e (by simp)
        have hjeq : nonOptG.just e = .eq := by
          fin_cases e
          · exact absurd rfl he0
          all_goals rfl
        rw [greedyProcessWalk_cons_eq nonOptG unopt hl r st hjeq]
        rw [ihr _ (fun e' he' ↦ hne0 e' (by simp [he']))]
        simp only [CWalk.edgeList_cons, List.toFinset_cons]
        congr 1; ext x; simp
    have hres_edges : res.usedEdges = w.edgeList.toFinset := by
      change (greedy nonOptG sp unopt 0 1 T).usedEdges = _
      rw [greedy_eq_greedyLoop, greedyLoop_cons nonOptG sp unopt _ rfl]
      simp only [hw_eq]
      rw [hproc_eq w _ hno0, greedyLoop_nil nonOptG sp unopt _ rfl]
      simp
    have h0_not_in : (0 : Fin 7) ∉ res.usedEdges := by
      rw [hres_edges, List.mem_toFinset]
      exact fun h0 ↦ hno0 0 h0 rfl
    have hw_len : w.edgeList.length = 2 := by
      have hlen_wt : ∀ {a b : Fin 7} (q : CWalk nonOptG a b),
          (∀ e ∈ q.edgeList, e ≠ 0) → q.weight wF = (q.edgeList.length : ℕ∞) := by
        intro a b q hne0
        induction q with
        | nil _ => simp
        | cons e _ r ihr =>
          have he0 : e ≠ 0 := hne0 e (by simp)
          simp only [CWalk.weight_cons, hwF_ne e he0, CWalk.edgeList_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          rw [ihr (fun e' he' ↦ hne0 e' (by simp [he'])), add_comm]
      exact ENat.natCast_inj.mp ((hlen_wt w hno0).symm.trans hw_wt)
    have hwalk_in : ∀ {a b : Fin 7} (q : CWalk nonOptG a b),
        (∀ e ∈ q.edgeList, e ≠ 0) → (∀ e ∈ q.edgeList, e ∈ res.usedEdges) →
        ∃ p : ProofTree (nonOptG.withEdges res.usedEdges) a b, p.treeSize = q.edgeList.length := by
      intro a b q hne0 hmem
      induction q with
      | nil u => exact ⟨.refl u, by simp⟩
      | cons e hl r ihr =>
        have he0 : e ≠ 0 := hne0 e (by simp)
        have hjeq : (nonOptG.withEdges res.usedEdges).just e = .eq := by
          rw [CGraph.withEdges_just]
          fin_cases e
          · exact absurd rfl he0
          all_goals rfl
        obtain ⟨pr, hpr⟩ := ihr (fun e' he' ↦ hne0 e' (by simp [he']))
          (fun e' he' ↦ hmem e' (by simp [he']))
        have hl' : (nonOptG.withEdges res.usedEdges).Links e _ _ :=
          CGraph.Links.mk (hmem e (by simp)) hl.endpoints
        refine ⟨(ProofTree.eqEdge e hl' hjeq).trans pr, ?_⟩
        rw [ProofTree.treeSize_trans, ProofTree.treeSize_eqEdge, hpr, CWalk.edgeList_cons,
          List.length_cons, Nat.add_comm]
    obtain ⟨pw, hpw⟩ := hwalk_in w hno0 (fun e he ↦ by rw [hres_edges, List.mem_toFinset]; exact he)
    rw [hw_len] at hpw
    have hts_res : (nonOptG.withEdges res.usedEdges).minTreeSize 0 1 = 2 := by
      refine le_antisymm (by simpa [hpw] using (nonOptG.withEdges res.usedEdges).minTreeSize_le pw)
        ?_
      rw [CGraph.le_minTreeSize_iff]
      intro p
      let ψ : Fin 7 → ℕ := fun x ↦ match x with | 1 => 2 | 2 => 1 | _ => 0
      have hlip : ∀ {a b : Fin 7} (q : ProofTree (nonOptG.withEdges res.usedEdges) a b),
          (ψ b : ℤ) - (ψ a : ℤ) ≤ (q.treeSize : ℤ) ∧
          (ψ a : ℤ) - (ψ b : ℤ) ≤ (q.treeSize : ℤ) := by
        intro a b q
        induction q with
        | refl _ => simp
        | eqEdge e hl _ =>
          have he0 : e ≠ 0 := fun h0 ↦ h0_not_in (h0 ▸ hl.edge_mem)
          fin_cases e
          · exact absurd rfl he0
          all_goals rcases hl.endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ψ, nonOptG]
        | congEdge e hl hj _ _ =>
          have he0 : e ≠ 0 := fun h0 ↦ h0_not_in (h0 ▸ hl.edge_mem)
          fin_cases e
          · exact absurd rfl he0
          all_goals simp [nonOptG] at hj
        | trans _ _ ih1 ih2 =>
          simp only [ProofTree.treeSize_trans, Nat.cast_add]
          exact ⟨by linarith, by linarith⟩
      have h01 := (hlip p).1
      simp only [ψ, Nat.cast_ofNat, Nat.cast_zero] at h01
      have hle : 2 ≤ p.treeSize := by omega
      exact_mod_cast hle
    refine ⟨hts_res, le_antisymm
      (((nonOptG.withEdges res.usedEdges).minDagSize_le_minTreeSize 0 1).trans hts_res.le) ?_⟩
    rw [CGraph.le_minDagSize_iff]
    intro S hsub hec
    let H := (nonOptG.withEdges res.usedEdges).withEdges S
    obtain ⟨pH⟩ := (CGraph.eConnected_iff_nonempty_proofTree H 0 1).mp hec
    have h1in : (1 : Fin 7) ∈ H.edges := by
      by_contra hno
      have : ∀ {a b : Fin 7} (q : ProofTree H a b), a = 0 ↔ b = 0 := by
        intro a b q
        induction q with
        | refl _ => exact Iff.rfl
        | eqEdge e hl _ =>
          have he0 : e ≠ 0 := fun h0 ↦ h0_not_in (h0 ▸ hsub.edgeSubset.edges_subset hl.edge_mem)
          have hend : (nonOptG.fst e = _ ∧ nonOptG.snd e = _) ∨
              (nonOptG.fst e = _ ∧ nonOptG.snd e = _) := hl.endpoints
          fin_cases e
          · exact absurd rfl he0
          · exact absurd hl.edge_mem hno
          all_goals rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [nonOptG]
        | congEdge e hl hj _ _ =>
          have he0 : e ≠ 0 := fun h0 ↦ h0_not_in (h0 ▸ hsub.edgeSubset.edges_subset hl.edge_mem)
          have hje : nonOptG.just e = .cong _ _ := hj
          fin_cases e
          · exact absurd rfl he0
          all_goals simp [nonOptG] at hje
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact absurd ((this pH).mp rfl) (by decide)
    have h2in : (2 : Fin 7) ∈ H.edges := by
      by_contra hno
      have : ∀ {a b : Fin 7} (q : ProofTree H a b), a = 1 ↔ b = 1 := by
        intro a b q
        induction q with
        | refl _ => exact Iff.rfl
        | eqEdge e hl _ =>
          have he0 : e ≠ 0 := fun h0 ↦ h0_not_in (h0 ▸ hsub.edgeSubset.edges_subset hl.edge_mem)
          have hend : (nonOptG.fst e = _ ∧ nonOptG.snd e = _) ∨
              (nonOptG.fst e = _ ∧ nonOptG.snd e = _) := hl.endpoints
          fin_cases e
          · exact absurd rfl he0
          · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [nonOptG]
          · exact absurd hl.edge_mem hno
          all_goals rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [nonOptG]
        | congEdge e hl hj _ _ =>
          have he0 : e ≠ 0 := fun h0 ↦ h0_not_in (h0 ▸ hsub.edgeSubset.edges_subset hl.edge_mem)
          have hje : nonOptG.just e = .cong _ _ := hj
          fin_cases e
          · exact absurd rfl he0
          all_goals simp [nonOptG] at hje
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact absurd ((this pH).mpr rfl) (by decide)
    have hsub_nc : ({1, 2} : Finset (Fin 7)) ⊆ H.nonCongEdges := by
      intro e he
      rw [CGraph.mem_nonCongEdges]
      rcases Finset.mem_insert.mp he with rfl | h2
      · exact ⟨h1in, rfl⟩
      · rw [Finset.mem_singleton] at h2; subst h2
        exact ⟨h2in, rfl⟩
    have hcard : 2 ≤ H.dagSize := by
      rw [CGraph.dagSize_eq_card_nonCongEdges]
      exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 7)).card).trans (Finset.card_le_card hsub_nc)
    exact ENat.natCast_le_natCast.mpr hcard

/-! ### Section 5.2 / Figure 5 Reduced-Forest Example (`main.tex:1381-1388, 1478-1488`) -/

/-- Figure 5 reduced spanning forest (`main.tex:1381-1388, 1478-1488`): vertices `0: v₁`, `1: v₂`,
`2: v₃`, `3: v₄` (root), with axioms `v₁ — v₂` (`e₀`) and `v₃ — v₂` (`e₁`), and congruence edge
`v₂ — v₄` (`e₂`) justified by `(v₁, v₃)` lying on the path to root `v₄`. -/
def fig5Forest : CGraph (Fin 4) (Fin 3) where
  edges := Finset.univ
  fst := fun e ↦ match e with | 0 => 0 | 1 => 2 | 2 => 1
  snd := fun e ↦ match e with | 0 => 1 | 1 => 1 | 2 => 3
  just := fun e ↦ match e with | 0 => .eq | 1 => .eq | 2 => .cong 0 2

/-- Explicit `RootedForest` structure on `fig5Forest` rooted at `v₄` (vertex `3`). -/
def fig5RootedForest : RootedForest fig5Forest where
  valid := by
    rw [CGraph.isValidCGraph_iff]
    intro e _
    fin_cases e
    · exact fig5Forest.validEdge_of_eq (Finset.mem_univ _) rfl
    · exact fig5Forest.validEdge_of_eq (Finset.mem_univ _) rfl
    · rw [fig5Forest.validEdge_cong_iff (c₁ := 0) (c₂ := 2) rfl]
      refine ⟨Finset.mem_univ _, (CGraph.eConnected_iff_nonempty_proofTree _ 0 2).mpr ⟨?_⟩⟩
      have hl0 : (fig5Forest.eraseEdge 2).Links 0 0 1 :=
        CGraph.Links.mk (by decide) (Or.inl ⟨rfl, rfl⟩)
      have hl1 : (fig5Forest.eraseEdge 2).Links 1 1 2 :=
        CGraph.Links.mk (by decide) (Or.inr ⟨rfl, rfl⟩)
      exact (ProofTree.eqEdge 0 hl0 rfl).trans (.eqEdge 1 hl1 rfl)
  parent := fun v ↦ match v with | 0 => 1 | 1 => 3 | 2 => 1 | 3 => 3
  depth := fun v ↦ match v with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 0
  depth_zero_iff := by intro v; fin_cases v <;> decide
  depth_parent := by intro v hv; fin_cases v <;> simp_all
  parentEdge := fun v hv ↦ match v with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => (hv rfl).elim
  parentEdge_links := by
    intro v hv
    fin_cases v
    · exact CGraph.Links.mk (Finset.mem_univ 0) (Or.inl ⟨rfl, rfl⟩)
    · exact CGraph.Links.mk (Finset.mem_univ 2) (Or.inl ⟨rfl, rfl⟩)
    · exact CGraph.Links.mk (Finset.mem_univ 1) (Or.inl ⟨rfl, rfl⟩)
    · exact (hv rfl).elim
  edges_eq_parentEdges := by
    intro e _
    fin_cases e
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  parentEdge_injective := by
    intro u v hu hv heq
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl hu | exact absurd rfl hv | simp_all

/-- **Figure 5 reduced-forest estimation witness (`main.tex:1381-1388, 1478-1488`)**:
`fig5RootedForest` is an acyclic valid rooted forest with `lca(v₁, v₃) = v₂`, exact forest tree
sizes `treeSize(v₁, v₃) = 2` and `treeSize(v₂, v₄) = 2`, and repaired Figure 6 `estimateAll`
computes both exact sizes without divergence while linking at most `3` edges. -/
theorem fig5_forestEstimate_exact :
    fig5Forest.toSimpleGraph.IsAcyclic ∧
    fig5RootedForest.lca 0 2 = 1 ∧
    fig5RootedForest.treeSize 0 2 = 2 ∧
    fig5RootedForest.treeSize 1 3 = 2 ∧
    (fig5RootedForest.estimateAll [(0, 2), (1, 3)]).treeSize (0, 2) = some 2 ∧
    (fig5RootedForest.estimateAll [(0, 2), (1, 3)]).treeSize (1, 3) = some 2 ∧
    (fig5RootedForest.estimateAll [(0, 2), (1, 3)]).unionCount ≤ 3 := by
  have hdepth0 : ∀ w : Fin 4, fig5RootedForest.depth w = 0 → w = 3 := by
    intro w hw; fin_cases w <;> simp_all [fig5RootedForest]
  have hroot : ∀ v : Fin 4, fig5RootedForest.root v = 3 :=
    fun v ↦ hdepth0 _ (fig5RootedForest.depth_root v)
  have hlca02 : fig5RootedForest.lca 0 2 = 1 := by
    have h1_anc0 : fig5RootedForest.IsAncestor 1 0 := fig5RootedForest.isAncestor_parent 0
    have h1_anc2 : fig5RootedForest.IsAncestor 1 2 := fig5RootedForest.isAncestor_parent 2
    have h1_le := (fig5RootedForest.isAncestor_lca h1_anc0 h1_anc2).depth_le
    have hl_anc0 := fig5RootedForest.lca_isAncestor_left (a := 0) (b := 2) (by simp [hroot])
    have hl_anc2 := fig5RootedForest.lca_isAncestor_right (a := 0) (b := 2) (by simp [hroot])
    generalize h : fig5RootedForest.lca 0 2 = w at h1_le hl_anc0 hl_anc2
    fin_cases w
    · have hit := hl_anc2.iterate_eq
      simp [fig5RootedForest] at hit
    · rfl
    · have hit := hl_anc0.iterate_eq
      simp [fig5RootedForest] at hit
    · simp [fig5RootedForest] at h1_le
  have hlca13 : fig5RootedForest.lca 1 3 = 3 := by
    have hle := (fig5RootedForest.lca_isAncestor_right (a := 1) (b := 3) (by simp [hroot])).depth_le
    exact hdepth0 _ (Nat.eq_zero_of_le_zero hle)
  have hest := fig5RootedForest.estimateAll_correct [(0, 2), (1, 3)] (by
    intro ab hab
    rcases List.mem_cons.mp hab with rfl | h2
    · simp [hroot]
    · simp only [List.mem_singleton] at h2; subst h2; simp [hroot])
  have hts02 : fig5RootedForest.treeSize 0 2 = 2 := by
    rw [fig5RootedForest.treeSize_eq, hlca02]
    have h0 : fig5RootedForest.upTreeSize 0 1 = 1 := by
      have h1 := fig5RootedForest.upTreeSize_parent (v := 0) (by decide)
      have h2 := fig5RootedForest.edgeSize_eq (e := 0) (Finset.mem_univ 0) rfl
      exact h1.trans h2
    have h2 : fig5RootedForest.upTreeSize 2 1 = 1 := by
      have h1 := fig5RootedForest.upTreeSize_parent (v := 2) (by decide)
      have h2 := fig5RootedForest.edgeSize_eq (e := 1) (Finset.mem_univ 1) rfl
      exact h1.trans h2
    omega
  have hts13 : fig5RootedForest.treeSize 1 3 = 2 := by
    rw [fig5RootedForest.treeSize_eq, hlca13, fig5RootedForest.upTreeSize_self, Nat.add_zero]
    have h1 := fig5RootedForest.upTreeSize_parent (v := 1) (by decide)
    have h2 := (fig5RootedForest.edgeSize_cong (e := 2) (Finset.mem_univ 2) rfl).2
    exact h1.trans (h2.trans hts02)
  have hcache02 := (hest.2.1 (0, 2) (by simp)).1
  have hcache13 := (hest.2.1 (1, 3) (by simp)).1
  rw [hts02] at hcache02
  rw [hts13] at hcache13
  exact ⟨fig5RootedForest.isAcyclic, hlca02, hts02, hts13, hcache02, hcache13, hest.2.2.1⟩

end Papers.arxiv_2209_03398
