module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2209_14286.AlexanderDuality
public import Papers.arxiv_2209_14286.CliqueDenseBetti
public import Papers.arxiv_2209_14286.CliqueDensity
public import Papers.arxiv_2209_14286.CoChordalHomology
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# NP-Hardness of Clique-Dense Homology and Multiplicative Betti Approximation (Section 4, Thm. 2(b))

Formalizes **Theorem 2(b)** of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum
Algorithms for Topological Data Analysis* (`arXiv:2209.14286`, `main.tex:189-192,425,430-461`):
the decision problem **Homology** (`β_k(Cl(G); ℂ) > 0`) remains NP-hard when restricted to
clique-dense complexes (`IsCliqueDenseAt 64 0`, i.e., `ζ_k ≥ 1/64`), proved unconditionally under
standard Lean axioms.

Given a co-chordal graph `G₀` on `n₀` vertices and target dimension `1 ≤ k ≤ n₀ - 3`:
1. We pad `G₀` with `5 n₀ + 12` isolated vertices to form a co-chordal graph `G₁ = padIsolatedGraph
   G₀` on `n₁ = 6 (n₀ + 2)` vertices with identical `β_k` (`k ≥ 1`) and `m₁ ≥ (5 n₀ + 12)(5 n₀ + 11)
   / 2` non-edges.
2. We construct the concrete Alexander co-bipartite graph `H̄ = coBipGraphOf G₁` on `n₁ + m₁`
   vertices isomorphic to `alexanderCoBipartiteGraph`. By Combinatorial Alexander Duality and the
   co-bipartite suspension isomorphism (`AlexanderDuality.lean`), `β_{n₁ - k - 2}(Cl(H̄); ℂ) =
   β_k(Cl(G₀); ℂ)`.
3. Because the right side of `H̄` is an `m₁`-clique with `2 (n₀ + 2) n₁ ≤ m₁`, Bernoulli's
   inequality gives `ζ_{n₁ - k - 2}(Cl(H̄)) ≥ (1/2)^6 = 1/64`, establishing `IsCliqueDenseAt 64 0`
   in full rigor.

We also formalize:
* The exact edge-density identity (`main.tex:452`) `γ = |E(H̄)| / N^2 = (1/2)(1 - (5N - 4n)/N^2) >
  (1/2)(1 - 5/N)` for `alexanderCoBipartiteGraph`.
* Multiplicative approximation hardness (`main.tex:192`): any `ε`-multiplicative approximation
  (`0 ≤ ε < 1`) to **Betti** (or clique-dense **Betti**) decides **Homology** (resp. clique-dense
  **Homology**).
* Concrete counterexamples documenting the boundary shift by `1` in the unreduced form of eq. (445)
  at `k = 0` and `k = n - 2` (`## Formalization Notes`), and unconditional non-degenerate
  non-vacuity witnesses for all restricted problem domains.

## Main definitions

* `Papers.arxiv_2209_14286.CliqueDenseHomologyInstance`,
  `Papers.arxiv_2209_14286.encCliqueDenseHomologyInstance`,
  `Papers.arxiv_2209_14286.cliqueDenseHomologyProblem`.
* `Papers.arxiv_2209_14286.padIsolatedGraph`, `Papers.arxiv_2209_14286.coBipNonEdges`,
  `Papers.arxiv_2209_14286.coBipGraphOf`.
* `Papers.arxiv_2209_14286.IsMulApprox`.

## Main results

* `Papers.arxiv_2209_14286.alexanderCoBipartiteGraph_edgeCount`,
  `Papers.arxiv_2209_14286.alexanderCoBipartiteGraph_edgeDensity_eq`,
  `Papers.arxiv_2209_14286.alexanderCoBipartiteGraph_edgeDensity_gt`: exact eq. (452).
* `Papers.arxiv_2209_14286.coChordal_to_cliqueDense_correct`: isolated padding + Alexander
  co-bipartite map preserves co-chordality, preserves `β_k`, and guarantees `IsCliqueDenseAt 64 0`.
* `Papers.arxiv_2209_14286.cliqueDenseHomology_npHard`: **Theorem 2(b)** (`main.tex:425`).
* `Papers.arxiv_2209_14286.mulApprox_betti_npHard`,
  `Papers.arxiv_2209_14286.mulApprox_cliqueDenseBetti_npHard`: multiplicative approximation
  hardness (`main.tex:192`).
* `Papers.arxiv_2209_14286.alexanderCoBipartite_unreduced_counterexample_zero`,
  `Papers.arxiv_2209_14286.alexanderCoBipartite_unreduced_counterexample_top`: `## Formalization
  Notes` counterexamples for unreduced eq. (445) at `k = 0` and `k = n - 2`.
-/

public section

namespace Papers.arxiv_2209_14286

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Clique-Dense Homology problem definition (`main.tex:425`) -/

/-- Instances of **Homology** restricted to clique-dense clique complexes (`IsCliqueDenseAt C d`,
`main.tex:309,425`). -/
abbrev CliqueDenseHomologyInstance (C d : ℕ) :=
  CliqueDenseBettiInstance C d

/-- Binary encoding of `CliqueDenseHomologyInstance C d`. -/
abbrev encCliqueDenseHomologyInstance (C d : ℕ) :
    CliqueDenseHomologyInstance C d ↪ List Bool :=
  encCliqueDenseBettiInstance C d

/-- The decision problem **Homology** restricted to clique-dense complexes (`main.tex:425`). -/
@[expose] def cliqueDenseHomologyProblem (C d : ℕ) : Set (CliqueDenseHomologyInstance C d) :=
  {x | x.1 ∈ homologyProblem}

/-! ### Exact edge count and edge density of `alexanderCoBipartiteGraph` (`main.tex:452`) -/

/-- **Exact edge count of `H̄`** (`main.tex:452`): for any graph `G` on `Fin n` with `m` non-edges
and `N = n + m`, `2 |E(H̄)| = N (N - 1) - 4 m`. -/
theorem alexanderCoBipartiteGraph_edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    let m := Nat.card (NonEdge G)
    let N := n + m
    2 * Nat.card (alexanderCoBipartiteGraph G).edgeSet = N * (N - 1) - 4 * m := by
  classical
  let Hbar := alexanderCoBipartiteGraph G
  have hm_eq : Nat.card (NonEdge G) = Fintype.card (NonEdge G) := Nat.card_eq_fintype_card
  have hE_eq : Nat.card Hbar.edgeSet = Hbar.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  dsimp only
  rw [hm_eq, hE_eq]
  set m := Fintype.card (NonEdge G)
  set N := n + m
  have hcardV : Fintype.card (Fin n ⊕ NonEdge G) = N := by
    simp [N, m]
  let adjPairs := (Finset.univ : Finset (Fin n ⊕ NonEdge G)).offDiag.filter
    fun p => Hbar.Adj p.1 p.2
  let nonAdjPairs := (Finset.univ : Finset (Fin n ⊕ NonEdge G)).offDiag.filter
    fun p => ¬Hbar.Adj p.1 p.2
  have hpart : adjPairs.card + nonAdjPairs.card = N * (N - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n ⊕ NonEdge G)).offDiag) (p := fun p => Hbar.Adj p.1 p.2)
    have h2 : (Finset.univ : Finset (Fin n ⊕ NonEdge G)).offDiag.card = N * (N - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, hcardV]
      cases N with
      | zero => simp
      | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.succ_sub_one]
    exact h1.trans h2
  have hadj_eq : adjPairs.card = 2 * Hbar.edgeFinset.card := by
    have hdeg := SimpleGraph.sum_degrees_eq_twice_card_edges Hbar
    rw [← hdeg]
    have hsum : adjPairs.card = ∑ v : Fin n ⊕ NonEdge G, (Hbar.neighborFinset v).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset ..).mpr hadj⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
      · intro ⟨u, v⟩ hv
        have hadj : Hbar.Adj u v :=
          (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_sigma.mp hv).2
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hadj.ne⟩, hadj⟩, rfl⟩
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hsum
  have hnonAdj_eq : nonAdjPairs.card = 4 * m := by
    rw [mul_comm, show m * 4 = Fintype.card (NonEdge G × Fin 4) by simp [m]]
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (p : NonEdge G × Fin 4) _ =>
        match p.2 with
        | ⟨0, _⟩ => (Sum.inl p.1.1.1, Sum.inr p.1)
        | ⟨1, _⟩ => (Sum.inl p.1.1.2, Sum.inr p.1)
        | ⟨2, _⟩ => (Sum.inr p.1, Sum.inl p.1.1.1)
        | ⟨3, _⟩ => (Sum.inr p.1, Sum.inl p.1.1.2)) ?_ ?_ ?_
    · rintro ⟨e, ⟨i, hi⟩⟩ _
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          by simp⟩, by
            simp [Hbar, alexanderCoBipartiteGraph_adj_inl_inr,
              alexanderCoBipartiteGraph_adj_inr_inl]⟩
    · rintro ⟨e₁, ⟨i₁, hi₁⟩⟩ _ ⟨e₂, ⟨i₂, hi₂⟩⟩ _ hEq
      have h1 : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 := by omega
      have h2 : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 := by omega
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at hEq
      · exact Prod.ext hEq.2 rfl
      · rcases hEq with ⟨h, rfl⟩; exact (ne_of_lt e₁.2.1 h).elim
      · rcases hEq with ⟨h, rfl⟩; exact (ne_of_lt e₁.2.1 h.symm).elim
      · exact Prod.ext hEq.2 rfl
      · exact Prod.ext hEq.1 rfl
      · rcases hEq with ⟨rfl, h⟩; exact (ne_of_lt e₁.2.1 h).elim
      · rcases hEq with ⟨rfl, h⟩; exact (ne_of_lt e₁.2.1 h.symm).elim
      · exact Prod.ext hEq.1 rfl
    · intro ⟨x, y⟩ hxy
      obtain ⟨hoff, hnadj⟩ := Finset.mem_filter.mp hxy
      have hne : x ≠ y := (Finset.mem_offDiag.mp hoff).2.2
      cases x with
      | inl u =>
        cases y with
        | inl v => exact (hnadj (fun h => hne (congrArg Sum.inl h))).elim
        | inr e =>
          simp only [Hbar, alexanderCoBipartiteGraph_adj_inl_inr, not_and, not_not] at hnadj
          by_cases hu1 : u = e.1.1
          · exact ⟨(e, ⟨0, by omega⟩), Finset.mem_univ _, by simp [hu1]⟩
          · exact ⟨(e, ⟨1, by omega⟩), Finset.mem_univ _, by simp [hnadj hu1]⟩
      | inr e =>
        cases y with
        | inl u =>
          simp only [Hbar, alexanderCoBipartiteGraph_adj_inr_inl, not_and, not_not] at hnadj
          by_cases hu1 : u = e.1.1
          · exact ⟨(e, ⟨2, by omega⟩), Finset.mem_univ _, by simp [hu1]⟩
          · exact ⟨(e, ⟨3, by omega⟩), Finset.mem_univ _, by simp [hnadj hu1]⟩
        | inr e' => exact (hnadj (fun h => hne (congrArg Sum.inr h))).elim
  omega

/-- **Exact edge-density formula eq. (452)** (`main.tex:452`): for `N = n + m ≥ 1`,
`γ = |E(H̄)| / N^2 = (1/2) (1 - (5N - 4n) / N^2)`. -/
theorem alexanderCoBipartiteGraph_edgeDensity_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (hN : 1 ≤ n + Nat.card (NonEdge G)) :
    let N := n + Nat.card (NonEdge G)
    (Nat.card (alexanderCoBipartiteGraph G).edgeSet : ℝ) / (N : ℝ) ^ 2 =
      (1 / 2 : ℝ) * (1 - (5 * (N : ℝ) - 4 * (n : ℝ)) / (N : ℝ) ^ 2) := by
  classical
  set m := Nat.card (NonEdge G)
  set N := n + m
  have hcnt := alexanderCoBipartiteGraph_edgeCount G
  change 2 * Nat.card (alexanderCoBipartiteGraph G).edgeSet = N * (N - 1) - 4 * m at hcnt
  have hge : 4 * m ≤ N * (N - 1) := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm_pos : 0 < Fintype.card (NonEdge G) := by
        have hm_eq : m = Fintype.card (NonEdge G) := Nat.card_eq_fintype_card
        omega
      have hn2 : 2 ≤ n := by
        obtain ⟨e⟩ := Fintype.card_pos_iff.mp hm_pos
        have := e.1.2.2; have := e.2.1; omega
      have hN1 : 1 ≤ N := by omega
      have hN_eq : N = n + m := rfl
      zify [hN1]
      nlinarith [sq_nonneg ((m : ℤ) - 1)]
  have hcntR : (2 : ℝ) * (Nat.card (alexanderCoBipartiteGraph G).edgeSet : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) - 4 * (m : ℝ) := by
    have h1 : (2 * Nat.card (alexanderCoBipartiteGraph G).edgeSet : ℝ) =
        ((N * (N - 1) - 4 * m : ℕ) : ℝ) := by exact_mod_cast hcnt
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub hN] at h1
    push_cast at h1
    linarith
  have hmR : (m : ℝ) = (N : ℝ) - (n : ℝ) := by
    have : (N : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast (rfl : N = n + m)
    linarith
  have hNpos : (N : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- **Strict lower bound on edge density** (`main.tex:452`): for every graph `G` on `n ≥ 1`
vertices, `γ = |E(H̄)| / N^2 > (1/2) (1 - 5 / N)`. -/
theorem alexanderCoBipartiteGraph_edgeDensity_gt {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    let N := n + Nat.card (NonEdge G)
    (1 / 2 : ℝ) * (1 - 5 / (N : ℝ)) <
      (Nat.card (alexanderCoBipartiteGraph G).edgeSet : ℝ) / (N : ℝ) ^ 2 := by
  set N := n + Nat.card (NonEdge G)
  have hN1 : 1 ≤ N := by omega
  have heq := alexanderCoBipartiteGraph_edgeDensity_eq G hN1
  dsimp only at heq ⊢
  rw [heq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : (5 * (N : ℝ) - 4 * (n : ℝ)) / (N : ℝ) ^ 2 < 5 / (N : ℝ) := by
    rw [div_lt_div_iff₀ (pow_pos hNpos 2) hNpos]
    nlinarith
  linarith

/-! ### Isolated-vertex padding (`padIsolatedGraph`) preserving `β_k` and co-chordality -/

/-- Canonical graph isomorphism between `G.induced.comap G.vertexEquiv` and `G.induced`. -/
def comapVertexEquivIso (G : Graph) :
    (G.induced.comap G.vertexEquiv) ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' := Iff.rfl

/-- Pad any graph `G` (with `n = G.distinctVertices.length`) with `5 n + 12` isolated vertices on
canonical vertex list `0 .. 6 n + 11`. -/
def padIsolatedGraph (G : Graph) : Graph :=
  let vs := G.distinctVertices.zipIdx
  let n := G.distinctVertices.length
  let edges :=
    vs.flatMap fun ui =>
      (vs.filter fun vj => decide (ui.2 < vj.2) && G.adjBool ui.1 vj.1).map fun vj => (ui.2, vj.2)
  ⟨List.range (6 * n + 12), edges⟩

/-- Vertex count of `padIsolatedGraph G` is `6 * (G.distinctVertices.length + 2)`. -/
theorem length_distinctVertices_padIsolatedGraph (G : Graph) :
    (padIsolatedGraph G).distinctVertices.length = 6 * G.distinctVertices.length + 12 := by
  rw [Graph.length_distinctVertices, padIsolatedGraph,
    List.toFinset_card_of_nodup List.nodup_range, List.length_range]

/-- Adjacency characterization for `padIsolatedGraph G`. -/
theorem padIsolatedGraph_adj_iff (G : Graph) (u v : {w // w ∈ (padIsolatedGraph G).vertices}) :
    (padIsolatedGraph G).induced.Adj u v ↔
      ∃ (hu : u.1 < G.distinctVertices.length) (hv : v.1 < G.distinctVertices.length),
        G.induced.Adj (G.vertexEquiv ⟨u.1, hu⟩) (G.vertexEquiv ⟨v.1, hv⟩) := by
  set n := G.distinctVertices.length
  have hmem : ∀ a b : ℕ, (a, b) ∈ (padIsolatedGraph G).edges ↔
      ∃ (ha : a < n) (hb : b < n), a < b ∧
        G.adjBool (G.distinctVertices[a]'ha) (G.distinctVertices[b]'hb) = true := by
    intro a b
    simp only [padIsolatedGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨x, ia⟩, hx, ⟨y, ib⟩, ⟨hy, hlt, hadj⟩, rfl, rfl⟩
      simp only [List.getElem?_eq_some_iff] at hx hy
      obtain ⟨ha, rfl⟩ := hx; obtain ⟨hb, rfl⟩ := hy
      exact ⟨ha, hb, hlt, hadj⟩
    · rintro ⟨ha, hb, hlt, hadj⟩
      exact ⟨(G.distinctVertices[a], a), by simp,
        (G.distinctVertices[b], b), ⟨by simp, hlt, hadj⟩, rfl, rfl⟩
  have hget : ∀ (i : Fin n), (G.vertexEquiv i).1 = G.distinctVertices[i.1] := fun i => by
    rw [Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ i.2]
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨hne, hab | hba⟩
    · obtain ⟨ha, hb, _, hadj⟩ := (hmem u.1 v.1).mp hab
      refine ⟨ha, hb, ?_⟩
      rw [Graph.induced_adj, hget, hget]
      exact (Graph.adjBool_eq_true_iff _ _ _).mp hadj
    · obtain ⟨hb, ha, _, hadj⟩ := (hmem v.1 u.1).mp hba
      refine ⟨ha, hb, ?_⟩
      rw [Graph.induced_adj, hget, hget]
      exact ((Graph.adjBool_eq_true_iff _ _ _).mp hadj).symm
  · rintro ⟨hu, hv, hadj⟩
    have hne : u.1 ≠ v.1 := fun h => hadj.ne (congrArg G.vertexEquiv (Fin.ext h))
    refine ⟨hne, ?_⟩
    have hadj' : G.toSimpleGraph.Adj (G.distinctVertices[u.1]'hu) (G.distinctVertices[v.1]'hv) := by
      simpa [Graph.induced_adj, hget] using hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      exact (hmem u.1 v.1).mpr ⟨hu, hv, hlt, (Graph.adjBool_eq_true_iff _ _ _).mpr hadj'⟩
    · right
      exact (hmem v.1 u.1).mpr ⟨hv, hu, hgt, (Graph.adjBool_eq_true_iff _ _ _).mpr hadj'.symm⟩

/-- Adding isolated vertices preserves co-chordality
(`Gᶜ.IsChordal → (padIsolatedGraph G)ᶜ.IsChordal`). -/
theorem isChordal_padIsolatedGraph_compl (G : Graph) (hG : G.inducedᶜ.IsChordal) :
    (padIsolatedGraph G).inducedᶜ.IsChordal := by
  set n := G.distinctVertices.length
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination] at hG ⊢
  obtain ⟨σ₀, hσ₀⟩ := hG
  rw [SimpleGraph.isPerfectElimination_iff] at hσ₀
  have hcard0 : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  have hcard1 : Fintype.card {v // v ∈ (padIsolatedGraph G).vertices} = 6 * n + 12 := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices,
      length_distinctVertices_padIsolatedGraph]
  -- Order `0 .. n - 1` by `σ₀` (transferred via `G.vertexEquiv.symm`), followed by `n .. 6n + 11`.
  let peoFin : Fin (6 * n + 12) ≃ {v // v ∈ (padIsolatedGraph G).vertices} :=
    { toFun := fun i =>
        if hi : i.1 < n then
          ⟨(G.vertexEquiv.symm (σ₀ ⟨i.1, by omega⟩)).1,
            List.mem_range.mpr (by have := (G.vertexEquiv.symm (σ₀ ⟨i.1, by omega⟩)).2; omega)⟩
        else ⟨i.1, List.mem_range.mpr i.2⟩
      invFun := fun v =>
        if hv : v.1 < n then
          ⟨(σ₀.symm (G.vertexEquiv ⟨v.1, hv⟩)).1,
            by have := (σ₀.symm (G.vertexEquiv ⟨v.1, hv⟩)).2; omega⟩
        else ⟨v.1, List.mem_range.mp v.2⟩
      left_inv := fun i => by
        by_cases hi : i.1 < n
        · simp only [hi, ↓reduceDIte]
          have hlt : (G.vertexEquiv.symm (σ₀ ⟨i.1, by omega⟩)).1 < n :=
            (G.vertexEquiv.symm (σ₀ ⟨i.1, by omega⟩)).2
          simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        · simp only [hi, ↓reduceDIte]
      right_inv := fun v => by
        by_cases hv : v.1 < n
        · simp only [hv, ↓reduceDIte]
          have hlt : (σ₀.symm (G.vertexEquiv ⟨v.1, hv⟩)).1 < n := by
            have := (σ₀.symm (G.vertexEquiv ⟨v.1, hv⟩)).2; omega
          simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte] }
  let σ : Fin (Fintype.card {v // v ∈ (padIsolatedGraph G).vertices}) ≃
      {v // v ∈ (padIsolatedGraph G).vertices} :=
    (Fin.castOrderIso hcard1).toEquiv.trans peoFin
  refine ⟨σ, ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk hadj1 hadj2
  have hne : σ j ≠ σ k := fun h => hjk (σ.injective h)
  refine ⟨hne, fun hadj => ?_⟩
  obtain ⟨hj_lt, hk_lt, hadjG⟩ := (padIsolatedGraph_adj_iff G (σ j) (σ k)).mp hadj
  have hj_n : j.1 < n := by
    by_contra hjge
    have hval : (σ j).1 = j.1 := by simp [σ, peoFin, hjge]
    omega
  have hk_n : k.1 < n := by
    by_contra hkge
    have hval : (σ k).1 = k.1 := by simp [σ, peoFin, hkge]
    omega
  have hi_n : i.1 < n := lt_trans hij hj_n
  have hσ_eq : ∀ (x : Fin (Fintype.card {v // v ∈ (padIsolatedGraph G).vertices})) (hx : x.1 < n),
      G.vertexEquiv ⟨(σ x).1, by simp [σ, peoFin, hx]⟩ = σ₀ ⟨x.1, by omega⟩ := by
    intro x hx
    change G.vertexEquiv ⟨(peoFin (Fin.cast hcard1 x)).1, _⟩ = σ₀ ⟨x.1, by omega⟩
    simp only [peoFin, Equiv.coe_fn_mk, Fin.val_cast, hx, ↓reduceDIte, Fin.eta,
      Equiv.apply_symm_apply]
  have h1 : G.inducedᶜ.Adj (σ₀ ⟨i.1, by omega⟩) (σ₀ ⟨j.1, by omega⟩) := by
    refine ⟨fun h => (ne_of_lt hij) (Fin.ext (congrArg
        (Fin.val : Fin (Fintype.card {v // v ∈ G.vertices}) → ℕ) (σ₀.injective h))), fun ha => ?_⟩
    exact hadj1.2 ((padIsolatedGraph_adj_iff G (σ i) (σ j)).mpr
      ⟨by simp [σ, peoFin, hi_n], hj_lt, by rwa [hσ_eq i hi_n, hσ_eq j hj_n]⟩)
  have h2 : G.inducedᶜ.Adj (σ₀ ⟨i.1, by omega⟩) (σ₀ ⟨k.1, by omega⟩) := by
    refine ⟨fun h => (ne_of_lt hik) (Fin.ext (congrArg
        (Fin.val : Fin (Fintype.card {v // v ∈ G.vertices}) → ℕ) (σ₀.injective h))), fun ha => ?_⟩
    exact hadj2.2 ((padIsolatedGraph_adj_iff G (σ i) (σ k)).mpr
      ⟨by simp [σ, peoFin, hi_n], hk_lt, by rwa [hσ_eq i hi_n, hσ_eq k hk_n]⟩)
  have hjk' : (⟨j.1, by omega⟩ : Fin (Fintype.card {v // v ∈ G.vertices})) ≠ ⟨k.1, by omega⟩ :=
    fun h => hjk (Fin.ext (congrArg (Fin.val : Fin (Fintype.card {v // v ∈ G.vertices}) → ℕ) h))
  have hadj_jk := hσ₀ (show (⟨i.1, by omega⟩ : Fin _) < ⟨j.1, by omega⟩ from hij)
    (show (⟨i.1, by omega⟩ : Fin _) < ⟨k.1, by omega⟩ from hik) hjk' h1 h2
  rw [hσ_eq j hj_n, hσ_eq k hk_n] at hadjG
  exact hadj_jk.2 hadjG

/-- Adding isolated vertices preserves `β_k(Cl(G); ℂ)` for all `k ≥ 1`. -/
theorem bettiProblem_padIsolatedGraph (G : Graph) {k : ℕ} (hk : 1 ≤ k) :
    bettiProblem (padIsolatedGraph G, k) = bettiProblem (G, k) := by
  set n := G.distinctVertices.length
  rw [bettiProblem_eq, bettiProblem_eq]
  by_cases hn0 : n = 0
  · have hG0 : simplicialBettiNumber (cliqueComplex G.induced) ℂ k = 0 := by
      refine simplicialBettiNumber_eq_zero_of_card_le _ ℂ ?_
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
      dsimp only [n] at hn0; omega
    have hP0 : simplicialBettiNumber (cliqueComplex (padIsolatedGraph G).induced) ℂ k = 0 := by
      have hsc : simplexCount
          (cliqueComplex (padIsolatedGraph G).induced).toPreAbstractSimplicialComplex k = 0 := by
        rw [simplexCount_eq_card_kSimplices, Finset.card_eq_zero]
        ext s
        simp only [mem_kSimplices_iff, Finset.notMem_empty, iff_false, not_and]
        intro hs hcard
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        have hadj := (mem_cliqueComplex_iff.mp hs).2 hu hv huv
        obtain ⟨hlt, _, _⟩ := (padIsolatedGraph_adj_iff G u v).mp hadj
        dsimp only [n] at hn0; omega
      exact Nat.eq_zero_of_le_zero ((simplicialBettiNumber_le_simplexCount _ ℂ k).trans hsc.le)
    rw [hG0, hP0]
  · have hV1ne : Nonempty {v // v ∈ G.vertices} := ⟨G.vertexEquiv ⟨0, by omega⟩⟩
    have hV2ne : Nonempty (Fin (5 * n + 12)) := ⟨⟨0, by omega⟩⟩
    let e : {w // w ∈ (padIsolatedGraph G).vertices} ≃
        {v // v ∈ G.vertices} ⊕ Fin (5 * n + 12) :=
      { toFun := fun w =>
          if hw : w.1 < n then Sum.inl (G.vertexEquiv ⟨w.1, hw⟩)
          else Sum.inr ⟨w.1 - n, by have := List.mem_range.mp w.2; omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl v =>
            ⟨(G.vertexEquiv.symm v).1,
              List.mem_range.mpr (by have := (G.vertexEquiv.symm v).2; omega)⟩
          | Sum.inr i => ⟨n + i.1, List.mem_range.mpr (by omega)⟩
        left_inv := fun w => by
          by_cases hw : w.1 < n
          · simp only [hw, ↓reduceDIte, Equiv.symm_apply_apply]
          · simp only [hw, ↓reduceDIte]
            exact Subtype.ext (by change n + (w.1 - n) = w.1; omega)
        right_inv := fun s => by
          cases s with
          | inl v =>
            have hv : (G.vertexEquiv.symm v).1 < n := (G.vertexEquiv.symm v).2
            simp only [hv, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
          | inr i =>
            have hge : ¬n + i.1 < n := by omega
            simp only [hge, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (by change n + i.1 - n = i.1; omega)) }
    have heL : ∀ v, (e.symm (Sum.inl v)).1 = (G.vertexEquiv.symm v).1 := fun _ => rfl
    have heR : ∀ i, (e.symm (Sum.inr i)).1 = n + i.1 := fun _ => rfl
    have hsplit := simplicialBettiNumber_cliqueComplex_disjointSum (padIsolatedGraph G).induced
      G.induced (⊥ : SimpleGraph (Fin (5 * n + 12))) e
      (fun u i hadj => by
        obtain ⟨_, hv, _⟩ := (padIsolatedGraph_adj_iff G _ _).mp hadj
        rw [heR] at hv; omega)
      (fun u v => by
        rw [padIsolatedGraph_adj_iff]
        have hu : (e.symm (Sum.inl u)).1 < n := by rw [heL]; exact (G.vertexEquiv.symm u).2
        have hv : (e.symm (Sum.inl v)).1 < n := by rw [heL]; exact (G.vertexEquiv.symm v).2
        have hu' : G.vertexEquiv ⟨(e.symm (Sum.inl u)).1, hu⟩ = u := by
          simp only [heL, Fin.eta, Equiv.apply_symm_apply]
        have hv' : G.vertexEquiv ⟨(e.symm (Sum.inl v)).1, hv⟩ = v := by
          simp only [heL, Fin.eta, Equiv.apply_symm_apply]
        constructor
        · rintro ⟨_, _, h⟩; rwa [hu', hv'] at h
        · intro h; exact ⟨hu, hv, by rwa [hu', hv']⟩)
      (fun i j => by
        rw [padIsolatedGraph_adj_iff]
        constructor
        · rintro ⟨hu, _, _⟩; rw [heR] at hu; omega
        · intro h; exact h.elim)
      k
    have hbot0 : simplicialBettiNumber
        (cliqueComplex (⊥ : SimpleGraph (Fin (5 * n + 12)))) ℂ k = 0 := by
      have hsc : simplexCount
          (cliqueComplex (⊥ : SimpleGraph (Fin (5 * n + 12)))).toPreAbstractSimplicialComplex
          k = 0 := by
        rw [simplexCount_eq_card_kSimplices, Finset.card_eq_zero]
        ext s
        simp only [mem_kSimplices_iff, Finset.notMem_empty, iff_false, not_and]
        intro hs hcard
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        exact (mem_cliqueComplex_iff.mp hs).2 hu hv huv
      exact Nat.eq_zero_of_le_zero ((simplicialBettiNumber_le_simplexCount _ ℂ k).trans hsc.le)
    rw [hsplit, hbot0, add_zero]

/-- `padIsolatedGraph G` is never complete (it has `5 n + 12 ≥ 12` isolated vertices). -/
theorem nonComplete_padIsolatedGraph (G : Graph) :
    Finset.univ ∉ cliqueComplex
      ((padIsolatedGraph G).induced.comap (padIsolatedGraph G).vertexEquiv) := by
  set n := G.distinctVertices.length
  set G₁ := padIsolatedGraph G
  have hn1 : G₁.distinctVertices.length = 6 * n + 12 := length_distinctVertices_padIsolatedGraph G
  let u : Fin G₁.distinctVertices.length := G₁.vertexEquiv.symm ⟨n, List.mem_range.mpr (by omega)⟩
  let v : Fin G₁.distinctVertices.length :=
    G₁.vertexEquiv.symm ⟨n + 1, List.mem_range.mpr (by omega)⟩
  have huv : u ≠ v := fun h => by
    have := congrArg (fun x => (G₁.vertexEquiv x).1) h
    simp [u, v] at this
  intro hmem
  have hadj := (mem_cliqueComplex_iff.mp hmem).2 (Finset.mem_univ u) (Finset.mem_univ v) huv
  change G₁.induced.Adj (G₁.vertexEquiv u) (G₁.vertexEquiv v) at hadj
  simp only [u, v, Equiv.apply_symm_apply] at hadj
  obtain ⟨hlt, _, _⟩ := (padIsolatedGraph_adj_iff G _ _).mp hadj
  dsimp only at hlt
  omega

/-- Polymorphic non-edge lower bound from a set of isolated vertices. -/
private theorem two_mul_card_nonEdge_ge_of_isolated {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS : ∀ a ∈ S, ∀ b : Fin n, ¬G.Adj a b) :
    S.card * (S.card - 1) ≤ 2 * Nat.card (NonEdge G) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let ltPairs := S.offDiag.filter fun q => q.1 < q.2
  let gtPairs := S.offDiag.filter fun q => q.2 < q.1
  have hgt_eq : gtPairs.card = ltPairs.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hoff, hgt⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hgt⟩
    · intro q₁ _ q₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hlt⟩,
        rfl⟩
  have hsplit : ltPairs.card + gtPairs.card = S.card * (S.card - 1) := by
    have hunion : ltPairs ∪ gtPairs = S.offDiag := by
      ext q
      simp only [ltPairs, gtPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨h1, h2, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
        · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card]
    cases S.card with
    | zero => simp
    | succ q => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.succ_sub_one]
  have hinj : ltPairs.card ≤ Fintype.card (NonEdge G) := by
    let img : Finset (NonEdge G) :=
      ltPairs.attach.image fun q =>
        have hq := Finset.mem_filter.mp (show q.1 ∈ S.offDiag.filter fun p => p.1 < p.2 from q.2)
        ⟨q.1, hq.2, hS q.1.1 (Finset.mem_offDiag.mp hq.1).1 q.1.2⟩
    have hcard_img : img.card = ltPairs.card := by
      refine (Finset.card_image_of_injective _ ?_).trans Finset.card_attach
      intro a b h
      exact Subtype.ext (congrArg (Subtype.val : NonEdge G → Fin n × Fin n) h)
    rw [← hcard_img]
    exact Finset.card_le_univ img
  omega

/-- Lower bound on the number of non-edges of `padIsolatedGraph G`:
`2 * |NonEdge(padIsolatedGraph G)| ≥ (5 n + 12) * (5 n + 11)`. -/
theorem two_mul_card_nonEdge_padIsolatedGraph_ge (G : Graph) :
    let G₁ := padIsolatedGraph G
    let n := G.distinctVertices.length
    (5 * n + 12) * (5 * n + 11) ≤
      2 * Nat.card (NonEdge (G₁.induced.comap G₁.vertexEquiv)) := by
  set G₁ := padIsolatedGraph G
  set n := G.distinctVertices.length
  set p := 5 * n + 12
  let isoSet : Finset (Fin G₁.distinctVertices.length) :=
    (Finset.range p).attach.image fun j =>
      G₁.vertexEquiv.symm ⟨n + j.1, List.mem_range.mpr (by have := Finset.mem_range.mp j.2; omega)⟩
  have hiso_card : isoSet.card = p := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      have := congrArg (fun x => (G₁.vertexEquiv x).1) h
      simp only [Equiv.apply_symm_apply] at this
      exact Subtype.ext (by omega)
  have hiso_nadj : ∀ a ∈ isoSet, ∀ b : Fin G₁.distinctVertices.length,
      ¬(G₁.induced.comap G₁.vertexEquiv).Adj a b := by
    intro a ha b hadj
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    change G₁.induced.Adj (G₁.vertexEquiv (G₁.vertexEquiv.symm _)) (G₁.vertexEquiv b) at hadj
    rw [Equiv.apply_symm_apply] at hadj
    obtain ⟨hlt, _, _⟩ := (padIsolatedGraph_adj_iff G _ _).mp hadj
    dsimp only at hlt
    omega
  have hle := two_mul_card_nonEdge_ge_of_isolated (G₁.induced.comap G₁.vertexEquiv) isoSet hiso_nadj
  rw [hiso_card] at hle
  simpa only [p, show 5 * n + 12 - 1 = 5 * n + 11 by omega] using hle

/-! ### Concrete Alexander co-bipartite `Graph` (`coBipGraphOf`) -/

/-- Ordered list of non-edges `(a, b)` (`a < b < n`) of `G` indexed by `G.distinctVertices`. -/
def coBipNonEdges (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices.zipIdx
  vs.flatMap fun ui =>
    (vs.filter fun vj => decide (ui.2 < vj.2) && !G.adjBool ui.1 vj.1).map fun vj => (ui.2, vj.2)

/-- Concrete `Graph` realizing the dense Alexander co-bipartite graph `H̄(G)` (`main.tex:441`) on
`n + m` vertices (`n = G.distinctVertices.length`, `m = (coBipNonEdges G).length`). -/
def coBipGraphOf (G : Graph) : Graph :=
  let n := G.distinctVertices.length
  let ne := coBipNonEdges G
  let m := ne.length
  let leftClique :=
    (List.range n).flatMap fun i =>
      ((List.range n).filter fun j => decide (i < j)).map fun j => (i, j)
  let rightClique :=
    (List.range m).flatMap fun a =>
      ((List.range m).filter fun b => decide (a < b)).map fun b => (n + a, n + b)
  let crossEdges :=
    ne.zipIdx.flatMap fun ej =>
      ((List.range n).filter fun i => decide (i ≠ ej.1.1) && decide (i ≠ ej.1.2)).map
        fun i => (i, n + ej.2)
  ⟨List.range (n + m), leftClique ++ rightClique ++ crossEdges⟩

/-- Membership characterization of `coBipNonEdges G`. -/
theorem mem_coBipNonEdges_iff (G : Graph) (a b : ℕ) :
    (a, b) ∈ coBipNonEdges G ↔
      ∃ (ha : a < G.distinctVertices.length) (hb : b < G.distinctVertices.length),
        a < b ∧ ¬(G.induced.comap G.vertexEquiv).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  set n := G.distinctVertices.length
  have hget : ∀ (i : Fin n), (G.vertexEquiv i).1 = G.distinctVertices[i.1] := fun i => by
    rw [Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ i.2]
  simp only [coBipNonEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨x, ia⟩, hx, ⟨y, ib⟩, ⟨hy, hlt, hnadj⟩, rfl, rfl⟩
    simp only [List.getElem?_eq_some_iff] at hx hy
    obtain ⟨ha, rfl⟩ := hx; obtain ⟨hb, rfl⟩ := hy
    refine ⟨ha, hb, hlt, ?_⟩
    change ¬G.induced.Adj (G.vertexEquiv ⟨ia, ha⟩) (G.vertexEquiv ⟨ib, hb⟩)
    rw [Graph.induced_adj, hget, hget]
    exact (Graph.adjBool_eq_false_iff _ _ _).mp hnadj
  · rintro ⟨ha, hb, hlt, hnadj⟩
    have hnadj' : G.adjBool (G.distinctVertices[a]'ha) (G.distinctVertices[b]'hb) = false :=
      (Graph.adjBool_eq_false_iff _ _ _).mpr (by simpa [Graph.induced_adj, hget] using hnadj)
    exact ⟨(G.distinctVertices[a], a), by simp [ha],
      (G.distinctVertices[b], b), ⟨by simp [hb], hlt, hnadj'⟩, rfl, rfl⟩

/-- `coBipNonEdges G` has no duplicate entries. -/
theorem nodup_coBipNonEdges (G : Graph) : (coBipNonEdges G).Nodup := by
  unfold coBipNonEdges
  have hvs_nodup : G.distinctVertices.zipIdx.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij hEq
    have h := congrArg Prod.snd hEq
    simp only [List.getElem_zipIdx] at h
    omega
  have hsnd_inj : ∀ p q : ℕ × ℕ, p ∈ G.distinctVertices.zipIdx → q ∈ G.distinctVertices.zipIdx →
      p.2 = q.2 → p = q := by
    intro ⟨x, i⟩ ⟨y, j⟩ hp hq hij
    simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp hq
    obtain ⟨hi, rfl⟩ := hp; obtain ⟨hj, rfl⟩ := hq
    dsimp only at hij; subst hij; rfl
  refine List.nodup_flatMap.mpr ⟨fun ui _ => ?_, ?_⟩
  · refine (hvs_nodup.filter _).map_on fun p hp q hq hEq => ?_
    exact hsnd_inj p q (List.mem_of_mem_filter hp) (List.mem_of_mem_filter hq) (Prod.mk.inj hEq).2
  · refine hvs_nodup.imp_of_mem fun {ui₁ ui₂} h1 h2 hne => ?_
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx₂
    exact hne (hsnd_inj ui₁ ui₂ h1 h2 (Prod.mk.inj hEq).1.symm)

/-- Bijection between positions in `coBipNonEdges G` and `NonEdge (G.induced.comap G.vertexEquiv)`.
-/
noncomputable def coBipNonEdgeEquiv (G : Graph) :
    Fin (coBipNonEdges G).length ≃ NonEdge (G.induced.comap G.vertexEquiv) := by
  classical
  refine Equiv.ofBijective
    (fun j =>
      have hmem : (coBipNonEdges G)[j.1] ∈ coBipNonEdges G := List.getElem_mem j.2
      have hspec := (mem_coBipNonEdges_iff G _ _).mp hmem
      ⟨(⟨((coBipNonEdges G)[j.1]).1, hspec.choose⟩,
        ⟨((coBipNonEdges G)[j.1]).2, hspec.choose_spec.choose⟩),
        hspec.choose_spec.choose_spec.1, hspec.choose_spec.choose_spec.2⟩)
    ⟨?_, ?_⟩
  · intro j₁ j₂ hEq
    have hval := congrArg (fun e : NonEdge _ => (e.1.1.1, e.1.2.1)) hEq
    dsimp only at hval
    have hpair : (coBipNonEdges G)[j₁.1] = (coBipNonEdges G)[j₂.1] := Prod.ext (Prod.mk.inj hval).1
      (Prod.mk.inj hval).2
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_coBipNonEdges G)).mp hpair)
  · intro e
    have hmem : (e.1.1.1, e.1.2.1) ∈ coBipNonEdges G :=
      (mem_coBipNonEdges_iff G _ _).mpr ⟨e.1.1.2, e.1.2.2, e.2.1, e.2.2⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · exact congrArg Prod.fst hget
    · exact congrArg Prod.snd hget

/-- Concrete graph isomorphism `(coBipGraphOf G).induced ≃g
alexanderCoBipartiteGraph (G.induced.comap G.vertexEquiv)`. -/
noncomputable def coBipGraphOfIso (G : Graph) :
    (coBipGraphOf G).induced ≃g alexanderCoBipartiteGraph (G.induced.comap G.vertexEquiv) := by
  let n := G.distinctVertices.length
  let ne := coBipNonEdges G
  let m := ne.length
  let eNE := coBipNonEdgeEquiv G
  have heNE_val : ∀ j : Fin m, (eNE j).1.1.1 = (ne[j.1]).1 ∧ (eNE j).1.2.1 = (ne[j.1]).2 :=
    fun _ => ⟨rfl, rfl⟩
  refine
    { toFun := fun v =>
        if hv : v.1 < n then Sum.inl ⟨v.1, hv⟩
        else Sum.inr (eNE ⟨v.1 - n, by have := List.mem_range.mp v.2; omega⟩)
      invFun := fun x =>
        match x with
        | Sum.inl i => ⟨i.1, List.mem_range.mpr (by omega)⟩
        | Sum.inr e => ⟨n + (eNE.symm e).1, List.mem_range.mpr (by omega)⟩
      left_inv := fun v => by
        by_cases hv : v.1 < n
        · simp [hv]
        · simp only [hv, ↓reduceDIte, Equiv.symm_apply_apply]
          exact Subtype.ext (by change n + (v.1 - n) = v.1; omega)
      right_inv := fun x => by
        cases x with
        | inl i =>
          have hi : i.1 < n := i.2
          simp only [hi, ↓reduceDIte, Fin.eta]
        | inr e =>
          simp only [show ¬(n + (eNE.symm e).1 < n) by omega, ↓reduceDIte,
            show n + (eNE.symm e).1 - n = (eNE.symm e).1 by omega, Fin.eta,
            Equiv.apply_symm_apply]
      map_rel_iff' := by
        intro u v
        have hu : u.1 < n + m := List.mem_range.mp u.2
        have hv : v.1 < n + m := List.mem_range.mp v.2
        have hmemE : ∀ a b : ℕ, (a, b) ∈ (coBipGraphOf G).edges ↔
            (a < n ∧ b < n ∧ a < b) ∨
            (n ≤ a ∧ a < n + m ∧ n ≤ b ∧ b < n + m ∧ a < b) ∨
            (a < n ∧ ∃ hb1 : n ≤ b, ∃ hb2 : b < n + m,
              a ≠ (ne[b - n]'(by omega)).1 ∧ a ≠ (ne[b - n]'(by omega)).2) := by
          intro a b
          have hne_len : (coBipNonEdges G).length = m := rfl
          simp only [coBipGraphOf, List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq,
            List.mem_zipIdx_iff_getElem?]
          constructor
          · rintro ((⟨i, hi, j, ⟨hj, hlt⟩, rfl, rfl⟩ | ⟨x, hx, y, ⟨hy, hlt⟩, rfl, rfl⟩) |
              ⟨⟨e, idx⟩, hidx, i, ⟨hi, hne1, hne2⟩, rfl, rfl⟩)
            · left; exact ⟨hi, hj, hlt⟩
            · right; left; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
            · right; right
              simp only [List.getElem?_eq_some_iff] at hidx
              obtain ⟨hidx_lt, rfl⟩ := hidx
              refine ⟨hi, by omega, by omega, ?_, ?_⟩
              · simpa [show G.distinctVertices.length + idx - n = idx by dsimp only [n]; omega]
                  using hne1
              · simpa [show G.distinctVertices.length + idx - n = idx by dsimp only [n]; omega]
                  using hne2
          · rintro (⟨ha, hb, hlt⟩ | ⟨ha1, ha2, hb1, hb2, hlt⟩ | ⟨ha, hb1, hb2, hne1, hne2⟩)
            · left; left; exact ⟨a, ha, b, ⟨hb, hlt⟩, rfl, rfl⟩
            · left; right; exact ⟨a - n, by omega, b - n, ⟨by omega, by omega⟩, by omega, by omega⟩
            · right
              exact ⟨(ne[b - n]'(by omega), b - n),
                by simp only [ne, List.getElem?_eq_getElem (by omega : b - n < m)],
                a, ⟨ha, hne1, hne2⟩, rfl, by omega⟩
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        change (alexanderCoBipartiteGraph (G.induced.comap G.vertexEquiv)).Adj
            (if hv : u.1 < n then Sum.inl ⟨u.1, hv⟩ else Sum.inr (eNE ⟨u.1 - n, _⟩))
            (if hv : v.1 < n then Sum.inl ⟨v.1, hv⟩ else Sum.inr (eNE ⟨v.1 - n, _⟩)) ↔
          u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ (coBipGraphOf G).edges ∨ (v.1, u.1) ∈ (coBipGraphOf G).edges)
        simp only [hmemE]
        by_cases hu_lt : u.1 < n <;> by_cases hv_lt : v.1 < n
        · conv_lhs => simp only [hu_lt, hv_lt, ↓reduceDIte]
          simp only [alexanderCoBipartiteGraph_adj_inl_inl, ne_eq, Fin.ext_iff]
          constructor
          · intro hne; refine ⟨hne, ?_⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl (Or.inl ⟨hu_lt, hv_lt, hlt⟩)
            · exact Or.inr (Or.inl ⟨hv_lt, hu_lt, hgt⟩)
          · exact fun h => h.1
        · conv_lhs => simp only [hu_lt, hv_lt, ↓reduceDIte]
          simp only [alexanderCoBipartiteGraph_adj_inl_inr, ne_eq, Fin.ext_iff,
            (heNE_val ⟨v.1 - n, by omega⟩).1, (heNE_val ⟨v.1 - n, by omega⟩).2]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨hu_lt, by omega, hv, h1, h2⟩))⟩
          · rintro ⟨_, h | h⟩
            · rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h1, h2⟩
              · omega
              · omega
              · exact ⟨h1, h2⟩
            · rcases h with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> omega
        · conv_lhs => simp only [hu_lt, hv_lt, ↓reduceDIte]
          simp only [alexanderCoBipartiteGraph_adj_inr_inl, ne_eq, Fin.ext_iff,
            (heNE_val ⟨u.1 - n, by omega⟩).1, (heNE_val ⟨u.1 - n, by omega⟩).2]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨hv_lt, by omega, hu, h1, h2⟩))⟩
          · rintro ⟨_, h | h⟩
            · rcases h with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> omega
            · rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h1, h2⟩
              · omega
              · omega
              · exact ⟨h1, h2⟩
        · conv_lhs => simp only [hu_lt, hv_lt, ↓reduceDIte]
          simp only [alexanderCoBipartiteGraph_adj_inr_inr, ne_eq, Equiv.apply_eq_iff_eq,
            Fin.ext_iff]
          constructor
          · intro hne
            have hne' : u.1 ≠ v.1 := fun h => hne (by omega)
            refine ⟨hne', ?_⟩
            rcases lt_or_gt_of_ne hne' with hlt | hgt
            · exact Or.inl (Or.inr (Or.inl ⟨by omega, hu, by omega, hv, hlt⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, hv, by omega, hu, hgt⟩))
          · rintro ⟨hne, _⟩; omega }

/-- Homology equivalence for `coBipGraphOf G` (`main.tex:445`): for any non-complete graph `G` on
`n = G.distinctVertices.length` vertices and any `1 ≤ k` with `k + 3 ≤ n`,
`β_k(Cl(G); ℂ) = β_{n - k - 2}(Cl(coBipGraphOf G); ℂ)`. -/
theorem bettiProblem_coBipGraphOf (G : Graph)
    (hG : Finset.univ ∉ cliqueComplex (G.induced.comap G.vertexEquiv))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 3 ≤ G.distinctVertices.length) :
    bettiProblem (coBipGraphOf G, G.distinctVertices.length - k - 2) = bettiProblem (G, k) := by
  classical
  let _ := coBipLinearOrder (G.induced.comap G.vertexEquiv)
  rw [bettiProblem_eq, bettiProblem_eq]
  rw [simplicialBettiNumber_congr_iso (coBipGraphOfIso G) ℂ _,
    ← simplicialBettiNumber_eq_alexanderCoBipartite (by omega)
      (G.induced.comap G.vertexEquiv) hG ℂ hk1 hkn,
    simplicialBettiNumber_congr_iso (comapVertexEquivIso G) ℂ k]

/-! ### Clique density of `coBipGraphOf (padIsolatedGraph G₀)` (`IsCliqueDenseAt 64 0`) -/

/-- Elementary binomial ratio bound: whenever `r ≤ 6 * b` and `2 * b * (6 * b) ≤ m`,
`choose (6 * b + m) r ≤ 64 * choose m r`. -/
private theorem choose_add_le_64_mul_choose {b m r : ℕ} (hb : 1 ≤ b) (hr : r ≤ 6 * b)
    (hm : 2 * b * (6 * b) ≤ m) :
    Nat.choose (6 * b + m) r ≤ 64 * Nat.choose m r := by
  set n := 6 * b
  have hmn : n < m := by dsimp only [n] at *; nlinarith
  have hstep : ∀ j ≤ n, Nat.choose (n + m) j * (m - n) ^ j ≤ Nat.choose m j * m ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have h1 : (j + 1) * Nat.choose (n + m) (j + 1) = (n + m - j) * Nat.choose (n + m) j := by
        simpa [Nat.mul_comm] using Nat.choose_succ_right_eq (n + m) j
      have h2 : (j + 1) * Nat.choose m (j + 1) = (m - j) * Nat.choose m j := by
        simpa [Nat.mul_comm] using Nat.choose_succ_right_eq m j
      have hineq : (n + m - j) * (m - n) ≤ (m - j) * m := by
        zify [show j ≤ m by omega, show j ≤ n + m by omega, le_of_lt hmn]
        nlinarith
      have hmul :
          (j + 1) * (Nat.choose (n + m) (j + 1) * (m - n) ^ (j + 1)) ≤
            (j + 1) * (Nat.choose m (j + 1) * m ^ (j + 1)) := by
        calc (j + 1) * (Nat.choose (n + m) (j + 1) * (m - n) ^ (j + 1))
            = ((j + 1) * Nat.choose (n + m) (j + 1)) * ((m - n) * (m - n) ^ j) := by
              rw [pow_succ']; ring
          _ = ((n + m - j) * (m - n)) * (Nat.choose (n + m) j * (m - n) ^ j) := by
              rw [h1]; ring
          _ ≤ ((m - j) * m) * (Nat.choose m j * m ^ j) :=
              Nat.mul_le_mul hineq hprev
          _ = ((j + 1) * Nat.choose m (j + 1)) * (m * m ^ j) := by rw [h2]; ring
          _ = (j + 1) * (Nat.choose m (j + 1) * m ^ (j + 1)) := by rw [pow_succ']; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
  have hbern : m ^ r ≤ 64 * (m - n) ^ r := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsub : (1 : ℝ) - (n : ℝ) / m = ((m - n : ℕ) : ℝ) / m := by
      rw [Nat.cast_sub (le_of_lt hmn)]
      field_simp
    have hbase_nn : (0 : ℝ) ≤ 1 - (n : ℝ) / m := by
      rw [hsub]; positivity
    have hbase_le1 : (1 : ℝ) - (n : ℝ) / m ≤ 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
      linarith
    have h1 : (1 : ℝ) / 2 ≤ (1 - (n : ℝ) / m) ^ b := by
      have hge : (-2 : ℝ) ≤ -((n : ℝ) / m) := by
        have : (n : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast le_of_lt hmn)
        linarith
      have hpow : (1 : ℝ) - (b : ℝ) * ((n : ℝ) / m) ≤ (1 - (n : ℝ) / m) ^ b := by
        simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hge b
      have hbn : (b : ℝ) * ((n : ℝ) / m) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hm_pos]
        have hmR : (2 : ℝ) * (b : ℝ) * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      linarith
    have h6 : ((1 : ℝ) / 2) ^ 6 ≤ (1 - (n : ℝ) / m) ^ n := by
      calc ((1 : ℝ) / 2) ^ 6
          ≤ ((1 - (n : ℝ) / m) ^ b) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
        _ = (1 - (n : ℝ) / m) ^ (b * 6) := (pow_mul _ b 6).symm
        _ = (1 - (n : ℝ) / m) ^ n := by rw [mul_comm]
    have hrpow : (1 - (n : ℝ) / m) ^ n ≤ (1 - (n : ℝ) / m) ^ r :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hr
    have hcombR : (1 : ℝ) / 64 ≤ (((m - n : ℕ) : ℝ) / m) ^ r := by
      rw [← hsub]
      calc (1 : ℝ) / 64 = ((1 : ℝ) / 2) ^ 6 := by norm_num
        _ ≤ (1 - (n : ℝ) / m) ^ n := h6
        _ ≤ (1 - (n : ℝ) / m) ^ r := hrpow
    rw [div_pow, le_div_iff₀ (pow_pos hm_pos r)] at hcombR
    have h4 : (m : ℝ) ^ r ≤ 64 * ((m - n : ℕ) : ℝ) ^ r := by linarith
    exact_mod_cast h4
  have hcomb : Nat.choose (n + m) r * m ^ r ≤ 64 * Nat.choose m r * m ^ r := by
    calc Nat.choose (n + m) r * m ^ r
        ≤ Nat.choose (n + m) r * (64 * (m - n) ^ r) := Nat.mul_le_mul_left _ hbern
      _ = 64 * (Nat.choose (n + m) r * (m - n) ^ r) := by ring
      _ ≤ 64 * (Nat.choose m r * m ^ r) := Nat.mul_le_mul_left 64 (hstep r hr)
      _ = 64 * Nat.choose m r * m ^ r := by ring
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega : 0 < m))

/-- Polymorphic right-clique simplex-count lower bound for any graph isomorphic to
`alexanderCoBipartiteGraph G`. -/
private theorem choose_le_simplexCount_of_iso_coBip {V : Type} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (G : SimpleGraph (Fin n))
    (e : H ≃g alexanderCoBipartiteGraph G) (k' : ℕ) :
    Nat.choose (Nat.card (NonEdge G)) (k' + 1) ≤
      simplexCount (cliqueComplex H).toPreAbstractSimplicialComplex k' := by
  classical
  rw [Nat.card_eq_fintype_card]
  let f : Finset (NonEdge G) → Finset V := fun s =>
    s.map ⟨fun x => e.symm (Sum.inr x), fun _ _ h => Sum.inr.inj (e.symm.injective h)⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ h => Finset.map_injective _ h
  have hcard_pow :
      ((Finset.univ : Finset (NonEdge G)).powersetCard (k' + 1)).card =
        Nat.choose (Fintype.card (NonEdge G)) (k' + 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [← hcard_pow, simplexCount_eq_card_kSimplices]
  refine Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun _ _ _ _ h => hf_inj h)
  obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
  refine mem_kSimplices_iff.mpr ⟨?_, by rw [Finset.card_map, hscard]⟩
  refine mem_cliqueComplex_iff.mpr ⟨Finset.card_pos.mp (by rw [Finset.card_map, hscard]; omega),
    fun x hx y hy hxy => ?_⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
  have hab : a ≠ b := fun h => hxy (by subst h; rfl)
  exact (e.symm.map_rel_iff).mpr hab

/-- **Clique-density guarantee for `coBipGraphOf (padIsolatedGraph G₀)`**: for every graph `G₀` and
every `k` with `k + 2 ≤ 6 * (G₀.distinctVertices.length + 2)`, `coBipGraphOf (padIsolatedGraph G₀)`
is clique-dense at dimension `6 * (G₀.distinctVertices.length + 2) - k - 2` with constant `1/64`
(`IsCliqueDenseAt 64 0`). -/
theorem isCliqueDenseAt_coBipGraphOf_padIsolated (G₀ : Graph) {k : ℕ}
    (hk : k + 2 ≤ 6 * G₀.distinctVertices.length + 12) :
    IsCliqueDenseAt 64 0 (coBipGraphOf (padIsolatedGraph G₀))
      (6 * G₀.distinctVertices.length + 12 - k - 2) := by
  classical
  set n₀ := G₀.distinctVertices.length
  set G₁ := padIsolatedGraph G₀
  set n₁ := 6 * n₀ + 12
  set m₁ := Nat.card (NonEdge (G₁.induced.comap G₁.vertexEquiv))
  set k' := n₁ - k - 2
  rw [isCliqueDenseAt_iff]
  simp only [pow_zero, mul_one]
  have hn1 : G₁.distinctVertices.length = n₁ := length_distinctVertices_padIsolatedGraph G₀
  have hcard : Fintype.card {v // v ∈ (coBipGraphOf G₁).vertices} = n₁ + m₁ := by
    have h1 := Fintype.card_congr (coBipGraphOfIso G₁).toEquiv
    rw [Fintype.card_sum, Fintype.card_fin] at h1
    have hm_eq : Fintype.card (NonEdge (G₁.induced.comap G₁.vertexEquiv)) = m₁ :=
      (Nat.card_eq_fintype_card).symm
    omega
  rw [hcard]
  have hm_ge : 2 * (n₀ + 2) * n₁ ≤ m₁ := by
    have h2 := two_mul_card_nonEdge_padIsolatedGraph_ge G₀
    change (5 * n₀ + 12) * (5 * n₀ + 11) ≤ 2 * m₁ at h2
    have hpoly : 2 * (2 * (n₀ + 2) * n₁) ≤ (5 * n₀ + 12) * (5 * n₀ + 11) := by
      dsimp [n₁]; nlinarith
    omega
  have hchoose : Nat.choose (n₁ + m₁) (k' + 1) ≤ 64 * Nat.choose m₁ (k' + 1) := by
    have hEq : n₁ = 6 * (n₀ + 2) := by omega
    rw [hEq]
    exact choose_add_le_64_mul_choose (b := n₀ + 2) (by omega) (by omega) (by rwa [← hEq])
  have hclique : Nat.choose m₁ (k' + 1) ≤
      simplexCount (cliqueComplex (coBipGraphOf G₁).induced).toPreAbstractSimplicialComplex k' :=
    choose_le_simplexCount_of_iso_coBip (coBipGraphOf G₁).induced
      (G₁.induced.comap G₁.vertexEquiv) (coBipGraphOfIso G₁) k'
  exact hchoose.trans (Nat.mul_le_mul_left 64 hclique)

/-- **Co-chordal to clique-dense reduction summary** (`main.tex:430-461`):
for any co-chordal graph `G₀` and dimension `k` with `1 ≤ k` and `k + 3 ≤ 6 * n₀ + 12`,
`G₁ = padIsolatedGraph G₀` stays co-chordal and `H̄ = coBipGraphOf G₁` has the same Betti number
at dimension `6 * n₀ + 12 - k - 2` while satisfying `IsCliqueDenseAt 64 0`. -/
theorem coChordal_to_cliqueDense_correct (G₀ : Graph) (hG₀ : G₀.inducedᶜ.IsChordal) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 3 ≤ 6 * G₀.distinctVertices.length + 12) :
    (padIsolatedGraph G₀).inducedᶜ.IsChordal ∧
      bettiProblem (coBipGraphOf (padIsolatedGraph G₀),
          6 * G₀.distinctVertices.length + 12 - k - 2) = bettiProblem (G₀, k) ∧
      IsCliqueDenseAt 64 0 (coBipGraphOf (padIsolatedGraph G₀))
        (6 * G₀.distinctVertices.length + 12 - k - 2) := by
  refine ⟨isChordal_padIsolatedGraph_compl G₀ hG₀, ?_,
    isCliqueDenseAt_coBipGraphOf_padIsolated G₀ (by omega)⟩
  have h1 := bettiProblem_coBipGraphOf (padIsolatedGraph G₀) (nonComplete_padIsolatedGraph G₀)
    hk1 (by rw [length_distinctVertices_padIsolatedGraph]; exact hkn)
  rw [length_distinctVertices_padIsolatedGraph] at h1
  exact h1.trans (bettiProblem_padIsolatedGraph G₀ hk1)

/-! ### Polynomial-time computability and Theorem 2(b) (`main.tex:425`) -/

/-- `padIsolatedGraph` is computable in polynomial time. -/
theorem computableInPolyTime_padIsolatedGraph :
    ComputableInPolyTime padIsolatedGraph encGraph encGraph := by
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hdv
  have hn1 : ComputableInPolyTime (fun G : Graph => 6 * G.distinctVertices.length + 12)
      encGraph encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hn)
      (ComputableInPolyTime.const 12)
  have hverts : ComputableInPolyTime
      (fun G : Graph => List.range (6 * G.distinctVertices.length + 12))
      encGraph (encList encNat) := by
    have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.unary_range' hn1)
    simpa [List.map_id] using h
  have hvs : ComputableInPolyTime (fun G : Graph => G.distinctVertices.zipIdx)
      encGraph (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hdv
  have hedges : ComputableInPolyTime (fun G : Graph => (padIsolatedGraph G).edges)
      encGraph (encList (encPair encNat encNat)) := by
    unfold padIsolatedGraph
    dsimp only
    refine ComputableInPolyTime.flatMapWithInput hvs ?_
    have hvs' : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.zipIdx)
        (encPair encGraph (encPair encNat encUnary)) (encList (encPair encNat encUnary)) :=
      hvs.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput hvs' ?_) ?_
    · have hG : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
          encGraph :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hu1 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary)) encNat :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hu2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hv1 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary)) encNat :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hv2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_lt' hu2 hv2)
        (Graph.computableInPolyTime_adjBool_comp hG hu1 hv1)
    · have hu2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hv2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
          (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      exact (ComputableInPolyTime.unary_to_binary.comp hu2).prod
        (ComputableInPolyTime.unary_to_binary.comp hv2)
  exact computableInPolyTime_of_enc_eq (hverts.prod hedges) fun _ => rfl

/-- `coBipNonEdges` is computable in polynomial time (with unary indices). -/
private theorem computableInPolyTime_coBipNonEdges :
    ComputableInPolyTime coBipNonEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hvs : ComputableInPolyTime (fun G : Graph => G.distinctVertices.zipIdx)
      encGraph (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp Graph.computableInPolyTime_distinctVertices
  unfold coBipNonEdges
  refine ComputableInPolyTime.flatMapWithInput hvs ?_
  have hvs' : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.zipIdx)
      (encPair encGraph (encPair encNat encUnary)) (encList (encPair encNat encUnary)) :=
    hvs.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput hvs' ?_) ?_
  · have hG : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
        encGraph :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hu1 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary)) encNat :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hu2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hv1 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary)) encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hv2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hu2 hv2)
      (ComputableInPolyTime.bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hu1 hv1))
  · have hu2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hv2 : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        (encPair (encPair encGraph (encPair encNat encUnary)) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact hu2.prod hv2

/-- `coBipGraphOf` is computable in polynomial time. -/
theorem computableInPolyTime_coBipGraphOf :
    ComputableInPolyTime coBipGraphOf encGraph encGraph := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hm : ComputableInPolyTime (fun G : Graph => (coBipNonEdges G).length) encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      computableInPolyTime_coBipNonEdges
  have hverts : ComputableInPolyTime
      (fun G : Graph => List.range (G.distinctVertices.length + (coBipNonEdges G).length))
      encGraph (encList encNat) := by
    have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_add' hn hm))
    simpa [List.map_id] using h
  have hleft : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          ((List.range G.distinctVertices.length).filter fun j => decide (i < j)).map
            fun j => (i, j))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range' (hn.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.unary_lt'
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))) ?_
    have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.unary_to_binary.comp hi).prod
      (ComputableInPolyTime.unary_to_binary.comp hj)
  have hright : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (coBipNonEdges G).length).flatMap fun a =>
          ((List.range (coBipNonEdges G).length).filter fun b => decide (a < b)).map
            fun b => (G.distinctVertices.length + a, G.distinctVertices.length + b))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hm) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range' (hm.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.unary_lt'
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))) ?_
    have hn' : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.length)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have ha : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hb : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hn' ha)).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hn' hb))
  have hcross : ComputableInPolyTime
      (fun G : Graph =>
        (coBipNonEdges G).zipIdx.flatMap fun ej =>
          ((List.range G.distinctVertices.length).filter fun i =>
            decide (i ≠ ej.1.1) && decide (i ≠ ej.1.2)).map
            fun i => (i, G.distinctVertices.length + ej.2))
      encGraph (encList (encPair encNat encNat)) := by
    have hEz : ComputableInPolyTime (fun G : Graph => (coBipNonEdges G).zipIdx)
        encGraph (encList (encPair (encPair encUnary encUnary) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp
        computableInPolyTime_coBipNonEdges
    refine ComputableInPolyTime.flatMapWithInput hEz ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range' (hn.comp (ComputableInPolyTime.fst _ _))) ?_) ?_
    · have hi : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.2)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        ComputableInPolyTime.snd _ _
      have he1 : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.1.2.1.1)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
      have he2 : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.1.2.1.2)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_ne hi he1)
        (ComputableInPolyTime.decide_ne hi he2)
    · have hi : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.2)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        ComputableInPolyTime.snd _ _
      have hn' : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.1.1.distinctVertices.length)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hj : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.1.2.2)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact (ComputableInPolyTime.unary_to_binary.comp hi).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hn' hj))
  have hedges : ComputableInPolyTime (fun G : Graph => (coBipGraphOf G).edges)
      encGraph (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hleft hright) hcross
  exact computableInPolyTime_of_enc_eq (hverts.prod hedges) fun _ => rfl

/-- Polynomial-time reduction from `IndependentSet` to `CliqueDenseHomologyInstance 64 0`,
factoring through the co-chordal reduction `indepSetToCoChordal`, isolated-vertex padding, and the
Alexander co-bipartite construction. -/
def indepSetToCliqueDenseHomology (x : IndependentSetInstance) :
    CliqueDenseHomologyInstance 64 0 :=
  ⟨(coBipGraphOf (padIsolatedGraph (indepSetToCoChordal x).1.1),
      6 * (indepSetToCoChordal x).1.1.distinctVertices.length + 12 -
        (indepSetToCoChordal x).1.2 - 2),
    isCliqueDenseAt_coBipGraphOf_padIsolated (indepSetToCoChordal x).1.1
      (by have := indepSetToCoChordal_dim_bounds x; omega)⟩

/-- **Theorem 2(b)** (`main.tex:425`): **Homology** remains NP-hard when restricted to clique-dense
complexes (`IsCliqueDenseAt 64 0`, i.e., `ζ_k ≥ 1/64`). -/
theorem cliqueDenseHomology_npHard :
    NPHard (encCliqueDenseHomologyInstance 64 0) (cliqueDenseHomologyProblem 64 0) := by
  refine IndependentSet_npHard.trans ⟨indepSetToCliqueDenseHomology, ?_, ?_⟩
  · have hy : ComputableInPolyTime (fun x : IndependentSetInstance => (indepSetToCoChordal x).1)
        encIndependentSetInstance encBettiInstance :=
      computableInPolyTime_of_enc_eq computableInPolyTime_indepSetToCoChordal fun _ => rfl
    have hG0 : ComputableInPolyTime (fun x : IndependentSetInstance => (indepSetToCoChordal x).1.1)
        encIndependentSetInstance encGraph :=
      (ComputableInPolyTime.fst encGraph encNat).comp hy
    have hk0 : ComputableInPolyTime (fun x : IndependentSetInstance => (indepSetToCoChordal x).1.2)
        encIndependentSetInstance encNat :=
      (ComputableInPolyTime.snd encGraph encNat).comp hy
    have hHbar : ComputableInPolyTime
        (fun x : IndependentSetInstance =>
          coBipGraphOf (padIsolatedGraph (indepSetToCoChordal x).1.1))
        encIndependentSetInstance encGraph :=
      computableInPolyTime_coBipGraphOf.comp (computableInPolyTime_padIsolatedGraph.comp hG0)
    have hn1_u : ComputableInPolyTime
        (fun x : IndependentSetInstance =>
          6 * (indepSetToCoChordal x).1.1.distinctVertices.length + 12)
        encIndependentSetInstance encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
          (((ComputableInPolyTime.length_list encNat).comp
            Graph.computableInPolyTime_distinctVertices).comp hG0))
        (ComputableInPolyTime.const 12)
    have hk' : ComputableInPolyTime
        (fun x : IndependentSetInstance =>
          6 * (indepSetToCoChordal x).1.1.distinctVertices.length + 12 -
            (indepSetToCoChordal x).1.2 - 2)
        encIndependentSetInstance encNat :=
      ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.unary_to_binary.comp hn1_u) hk0)
        (ComputableInPolyTime.const 2)
    exact computableInPolyTime_of_enc_eq (hHbar.prod hk') fun _ => rfl
  · intro x
    have hbd := indepSetToCoChordal_dim_bounds x
    have hcorr := coChordal_to_cliqueDense_correct (indepSetToCoChordal x).1.1
      (indepSetToCoChordal x).2 hbd.1 hbd.2
    change x ∈ IndependentSet ↔
      0 < bettiProblem (coBipGraphOf (padIsolatedGraph (indepSetToCoChordal x).1.1),
        6 * (indepSetToCoChordal x).1.1.distinctVertices.length + 12 -
          (indepSetToCoChordal x).1.2 - 2)
    rw [hcorr.2.1]
    exact (indepSetToCoChordal_mem_iff x).symm

/-! ### Multiplicative approximation hardness (`main.tex:192`) -/

/-- A real-valued estimator `f` is an `ε`-multiplicative approximation to a natural-valued function
`g` if `|f(x) - g(x)| ≤ ε · g(x)` for every input `x` (`main.tex:192`). -/
def IsMulApprox {α : Type*} (ε : ℝ) (f : α → ℝ) (g : α → ℕ) : Prop :=
  ∀ x, |f x - (g x : ℝ)| ≤ ε * (g x : ℝ)

/-- Every `ε`-multiplicative approximation (`ε < 1`) preserves strict positivity:
`f(x) > 0 ↔ g(x) > 0`. -/
theorem mulApprox_pos_iff {α : Type*} {ε : ℝ} (hε1 : ε < 1)
    {f : α → ℝ} {g : α → ℕ} (hf : IsMulApprox ε f g) (x : α) :
    0 < f x ↔ 0 < g x := by
  have hx := hf x
  rw [abs_le] at hx
  constructor
  · intro hpos
    by_contra h0
    have hgx : g x = 0 := Nat.eq_zero_of_not_pos h0
    rw [hgx, Nat.cast_zero, mul_zero, sub_zero] at hx
    linarith
  · intro hpos
    have hgx : (1 : ℝ) ≤ (g x : ℝ) := by exact_mod_cast hpos
    nlinarith

/-- **Multiplicative approximation hardness for general clique complexes** (`main.tex:192`):
for any `ε < 1` and any `ε`-multiplicative approximation `f` to `bettiProblem`, the threshold
language `{x | 0 < f x}` coincides with `homologyProblem` and is NP-hard. -/
theorem mulApprox_betti_npHard {ε : ℝ} (hε1 : ε < 1)
    {f : HomologyInstance → ℝ} (hf : IsMulApprox ε f bettiProblem) :
    NPHard encHomologyInstance {x | 0 < f x} := by
  have hEq : ({x : HomologyInstance | 0 < f x} : Set HomologyInstance) = homologyProblem := by
    ext x
    exact mulApprox_pos_iff hε1 hf x
  rw [hEq]
  exact homology_npHard

/-- **Multiplicative approximation hardness for clique-dense complexes** (`main.tex:192,425`):
for any `ε < 1` and any `ε`-multiplicative approximation `f` to `cliqueDenseBettiProblem 64 0`,
the threshold language `{x | 0 < f x}` coincides with `cliqueDenseHomologyProblem 64 0` and is
NP-hard. -/
theorem mulApprox_cliqueDenseBetti_npHard {ε : ℝ} (hε1 : ε < 1)
    {f : CliqueDenseHomologyInstance 64 0 → ℝ}
    (hf : IsMulApprox ε f (cliqueDenseBettiProblem 64 0)) :
    NPHard (encCliqueDenseHomologyInstance 64 0) {x | 0 < f x} := by
  have hEq :
      ({x : CliqueDenseHomologyInstance 64 0 | 0 < f x} : Set (CliqueDenseHomologyInstance 64 0)) =
        cliqueDenseHomologyProblem 64 0 := by
    ext x
    exact mulApprox_pos_iff hε1 hf x
  rw [hEq]
  exact cliqueDenseHomology_npHard

/-! ### Formalization-Notes counterexamples (`main.tex:445,447`) & non-vacuity witnesses -/

/-- **Counterexample to unreduced eq. (445) at `k = 0`** (`## Formalization Notes` for
`main.tex:445,447`): for the empty graph `⊥` on `Fin 3`, `β_0(Cl(⊥)) = 3 ≠ 2 = β_1(Cl(H̄))`. -/
theorem alexanderCoBipartite_unreduced_counterexample_zero :
    let _ := coBipLinearOrder (⊥ : SimpleGraph (Fin 3))
    simplicialBettiNumber (cliqueComplex (⊥ : SimpleGraph (Fin 3))) ℂ 0 ≠
      simplicialBettiNumber
        (cliqueComplex (alexanderCoBipartiteGraph (⊥ : SimpleGraph (Fin 3)))) ℂ (3 - 0 - 2) := by
  let _ := coBipLinearOrder (⊥ : SimpleGraph (Fin 3))
  have hnc : Finset.univ ∉ cliqueComplex (⊥ : SimpleGraph (Fin 3)) := by
    intro h
    have hadj := (mem_cliqueComplex_iff.mp h).2 (Finset.mem_univ (0 : Fin 3))
      (Finset.mem_univ (1 : Fin 3)) (by decide)
    exact hadj
  have h := simplicialBettiNumber_zero_alexanderCoBipartite (by omega)
    (⊥ : SimpleGraph (Fin 3)) hnc ℂ
  change simplicialBettiNumber (cliqueComplex (⊥ : SimpleGraph (Fin 3))) ℂ 0 ≠
    simplicialBettiNumber
      (cliqueComplex (alexanderCoBipartiteGraph (⊥ : SimpleGraph (Fin 3)))) ℂ (3 - 2)
  omega

/-- **Counterexample to unreduced eq. (445) at `k = n - 2`** (`## Formalization Notes` for
`main.tex:445,447`): for the empty graph `⊥` on `Fin 3`, `β_1(Cl(⊥)) = 0 ≠ 1 = β_0(Cl(H̄))`. -/
theorem alexanderCoBipartite_unreduced_counterexample_top :
    let _ := coBipLinearOrder (⊥ : SimpleGraph (Fin 3))
    simplicialBettiNumber (cliqueComplex (⊥ : SimpleGraph (Fin 3))) ℂ (3 - 2) ≠
      simplicialBettiNumber
        (cliqueComplex (alexanderCoBipartiteGraph (⊥ : SimpleGraph (Fin 3)))) ℂ 0 := by
  let _ := coBipLinearOrder (⊥ : SimpleGraph (Fin 3))
  have hnc : Finset.univ ∉ cliqueComplex (⊥ : SimpleGraph (Fin 3)) := by
    intro h
    have hadj := (mem_cliqueComplex_iff.mp h).2 (Finset.mem_univ (0 : Fin 3))
      (Finset.mem_univ (1 : Fin 3)) (by decide)
    exact hadj
  have h := simplicialBettiNumber_sub_two_alexanderCoBipartite (by omega)
    (⊥ : SimpleGraph (Fin 3)) hnc ℂ
  omega

/-- Unconditional non-degenerate witness for `CliqueDenseBettiInstance 2 0`: the quadratically
padded Figure 1 graph at `k = 0` is clique-dense (`ζ_0 ≥ 1/2`) and has `β_0 ≥ 1` on `≥ 100`
vertices. -/
theorem nonvacuity_cliqueDenseBetti :
    ∃ x : CliqueDenseBettiInstance 2 0,
      1 ≤ cliqueDenseBettiProblem 2 0 x ∧ 100 ≤ Fintype.card {v // v ∈ x.1.1.vertices} := by
  have hN : 3 * figure1Formula.numVars + figure1Formula.length = 8 := by
    have h1 : figure1Formula.numVars = 2 := by decide
    have h2 : figure1Formula.length = 2 := rfl
    omega
  refine ⟨⟨(paddedSatCliqueGraph figure1Formula, 0),
    isCliqueDenseAt_paddedSatCliqueGraph figure1Formula (by omega)⟩, ?_, ?_⟩
  · change 1 ≤ bettiProblem (paddedSatCliqueGraph figure1Formula, 0)
    rw [bettiProblem_paddedSatCliqueGraph]
    simp only [↓reduceIte]
    omega
  · rw [card_vertices_paddedSatCliqueGraph, hN]
    omega

/-- Unconditional non-degenerate witness for `CoChordalHomologyInstance`: `(c4Graph, 1)` is a
4-vertex co-chordal YES-instance (`β_1 = 1 > 0`). -/
theorem nonvacuity_coChordalHomology :
    ∃ x : CoChordalHomologyInstance,
      x ∈ coChordalHomologyProblem ∧ Fintype.card {v // v ∈ x.1.1.vertices} = 4 := by
  refine ⟨⟨(c4Graph, 1), isChordal_c4Graph_compl⟩, ?_, ?_⟩
  · change 0 < bettiProblem (c4Graph, 1)
    rw [bettiProblem_c4Graph_one]
    exact Nat.zero_lt_one
  · rw [Graph.card_vertexSubtype]
    change c4Graph.vertices.toFinset.card = 4
    decide

/-- Unconditional non-degenerate witness for `CliqueDenseHomologyInstance 64 0`: the image of the
`C_4` YES-instance under isolated padding and the Alexander co-bipartite construction is a
clique-dense (`ζ_k ≥ 1/64`) YES-instance on `≥ 100` vertices (`β_{33} = 1 > 0`). -/
theorem nonvacuity_cliqueDenseHomology :
    ∃ x : CliqueDenseHomologyInstance 64 0,
      x ∈ cliqueDenseHomologyProblem 64 0 ∧ 100 ≤ Fintype.card {v // v ∈ x.1.1.vertices} := by
  classical
  let x := indepSetToCliqueDenseHomology ⟨c4Graph, 0⟩
  have hmem : x ∈ cliqueDenseHomologyProblem 64 0 := by
    have hbd := indepSetToCoChordal_dim_bounds ⟨c4Graph, 0⟩
    have hcorr := coChordal_to_cliqueDense_correct (indepSetToCoChordal ⟨c4Graph, 0⟩).1.1
      (indepSetToCoChordal ⟨c4Graph, 0⟩).2 hbd.1 hbd.2
    change 0 < bettiProblem (coBipGraphOf (padIsolatedGraph (indepSetToCoChordal ⟨c4Graph, 0⟩).1.1),
      6 * (indepSetToCoChordal ⟨c4Graph, 0⟩).1.1.distinctVertices.length + 12 -
        (indepSetToCoChordal ⟨c4Graph, 0⟩).1.2 - 2)
    rw [hcorr.2.1, indepSetToCoChordal_of_m_eq_zero ⟨c4Graph, 0⟩ rfl, bettiProblem_c4Graph_one]
    exact Nat.zero_lt_one
  refine ⟨x, hmem, ?_⟩
  have hG0 : (indepSetToCoChordal ⟨c4Graph, 0⟩).1.1 = c4Graph :=
    congrArg Prod.fst (indepSetToCoChordal_of_m_eq_zero ⟨c4Graph, 0⟩ rfl)
  have hn0 : c4Graph.distinctVertices.length = 4 := by
    rw [Graph.length_distinctVertices]; decide
  have hcard : Fintype.card {v // v ∈ x.1.1.vertices} =
      (padIsolatedGraph c4Graph).distinctVertices.length +
        Fintype.card (NonEdge ((padIsolatedGraph c4Graph).induced.comap
          (padIsolatedGraph c4Graph).vertexEquiv)) := by
    have h1 := Fintype.card_congr (coBipGraphOfIso (padIsolatedGraph c4Graph)).toEquiv
    rw [Fintype.card_sum, Fintype.card_fin] at h1
    simpa [x, indepSetToCliqueDenseHomology, hG0] using h1
  have hne := two_mul_card_nonEdge_padIsolatedGraph_ge c4Graph
  dsimp only at hne
  rw [Nat.card_eq_fintype_card, hn0] at hne
  have hlen := length_distinctVertices_padIsolatedGraph c4Graph
  rw [hn0] at hlen
  rw [hcard]
  omega

end Papers.arxiv_2209_14286
