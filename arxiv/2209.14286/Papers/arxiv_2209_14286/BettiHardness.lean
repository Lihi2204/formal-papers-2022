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
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2209_14286.CombinatorialHomology
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card

/-!
# #P-Hardness of Exact Betti Number Computation (Section 3, Theorem 1)

Formalizes Section 3 of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum
Algorithms for Topological Data Analysis* (`arXiv:2209.14286`, `main.tex:336-415`):

* **Theorem 1(a)** (`main.tex:339`): `Betti` is `#P`-hard under polynomial-time counting Turing
  reductions (`betti_countingTuringHard`), via the `3n + s`-vertex clique-complex reduction from
  `#SAT` (`satCliqueGraph`) and Euler-Poincaré (`euler_poincare`).

## Main definitions

* `Papers.arxiv_2209_14286.BettiInstance`, `Papers.arxiv_2209_14286.encBettiInstance`,
  `Papers.arxiv_2209_14286.bettiProblem`.
* `Papers.arxiv_2209_14286.IsCliqueDenseAt`,
  `Papers.arxiv_2209_14286.CliqueDenseBettiInstance`,
  `Papers.arxiv_2209_14286.cliqueDenseBettiProblem`.
* `Papers.arxiv_2209_14286.satCliqueGraph`.

## Main results

* `Papers.arxiv_2209_14286.eulerChar_satCliqueGraph`: universal identity
  `χ(Cl(G(φ))) = 1 - (-1)^n · #SAT(φ)` (`main.tex:385`).
* `Papers.arxiv_2209_14286.betti_countingTuringHard`: **Theorem 1(a)** (`main.tex:339`). -/

public section

namespace Papers.arxiv_2209_14286

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Problem definitions -/

/-- An instance `(G, k)` of the **Betti** problem (`main.tex:183,339`): a graph `G` specifying a
clique complex `Cl(G)` and a homology dimension `k : ℕ`. -/
abbrev BettiInstance := Graph × ℕ

/-- Binary encoding of `BettiInstance`. -/
abbrev encBettiInstance : BettiInstance ↪ List Bool :=
  encPair encGraph encNat

/-- The counting function **Betti**: `(G, k) ↦ β_k(Cl(G); ℂ)`. -/
@[expose] noncomputable def bettiProblem (x : BettiInstance) : ℕ :=
  simplicialBettiNumber (cliqueComplex x.1.induced) ℂ x.2

/-- Evaluation formula for `bettiProblem` on `(G, k)`. -/
theorem bettiProblem_eq (G : Graph) (k : ℕ) :
    bettiProblem (G, k) = simplicialBettiNumber (cliqueComplex G.induced) ℂ k :=
  rfl

/-- Polynomial clique-density condition at dimension `k` (`main.tex:309`):
`choose |V| (k + 1) ≤ C * (|V| + 1)^d * |S_k(Cl(G))|` (equivalently `ζ_k⁻¹ ≤ C (|V| + 1)^d`). -/
@[expose] def IsCliqueDenseAt (C d : ℕ) (G : Graph) (k : ℕ) : Prop :=
  Nat.choose (Fintype.card {v // v ∈ G.vertices}) (k + 1) ≤
    C * (Fintype.card {v // v ∈ G.vertices} + 1) ^ d *
      simplexCount (cliqueComplex G.induced).toPreAbstractSimplicialComplex k

/-- Characterization of `IsCliqueDenseAt C d G k`. -/
theorem isCliqueDenseAt_iff (C d : ℕ) (G : Graph) (k : ℕ) :
    IsCliqueDenseAt C d G k ↔
      Nat.choose (Fintype.card {v // v ∈ G.vertices}) (k + 1) ≤
        C * (Fintype.card {v // v ∈ G.vertices} + 1) ^ d *
          simplexCount (cliqueComplex G.induced).toPreAbstractSimplicialComplex k :=
  Iff.rfl

/-- Instances of **Betti** restricted to `(C, d)`-clique-dense inputs (`main.tex:309,339`). -/
abbrev CliqueDenseBettiInstance (C d : ℕ) :=
  {x : BettiInstance // IsCliqueDenseAt C d x.1 x.2}

/-- Encoding of `CliqueDenseBettiInstance C d` inherited from `encBettiInstance`. -/
@[expose] def encCliqueDenseBettiInstance (C d : ℕ) : CliqueDenseBettiInstance C d ↪ List Bool :=
  ⟨fun x => encBettiInstance x.1, fun _ _ h => Subtype.ext (encBettiInstance.injective h)⟩

/-- Evaluation of `encCliqueDenseBettiInstance C d` via `encBettiInstance`. -/
theorem encCliqueDenseBettiInstance_eq (C d : ℕ) (x : CliqueDenseBettiInstance C d) :
    encCliqueDenseBettiInstance C d x = encBettiInstance x.1 :=
  rfl

/-- **Betti** restricted to `(C, d)`-clique-dense complexes. -/
@[expose] noncomputable def cliqueDenseBettiProblem (C d : ℕ)
    (x : CliqueDenseBettiInstance C d) : ℕ :=
  bettiProblem x.1

/-- Evaluation of `cliqueDenseBettiProblem C d` via `bettiProblem`. -/
theorem cliqueDenseBettiProblem_eq (C d : ℕ) (x : CliqueDenseBettiInstance C d) :
    cliqueDenseBettiProblem C d x = bettiProblem x.1 :=
  rfl

/-! ### SAT-to-clique-complex graph construction (`main.tex:370-375`) -/

/-- Edge list of the `3n + s`-vertex graph `G(φ)` (`main.tex:370-375`) for a CNF formula `φ` with
`n = φ.numVars` distinct variables and `s = φ.length` clauses:
- `3*i`, `3*i + 1`, `3*i + 2` represent `t_i`, `f_i`, `p_i` for the `i`-th distinct variable;
- `3*n + j` represents clause `c_j` (`0 ≤ j < s`). -/
@[expose] def satCliqueEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let n := φ.numVars
  let s := φ.length
  let varPairs :=
    (List.range n).flatMap fun i =>
      ((List.range n).filter fun j => decide (i ≠ j)).flatMap fun j =>
        (List.range 3).flatMap fun a =>
          (List.range 3).map fun b => (3 * i + a, 3 * j + b)
  let clausePairs :=
    (List.range s).flatMap fun j₁ =>
      ((List.range s).filter fun j₂ => decide (j₁ ≠ j₂)).map fun j₂ =>
        (3 * n + j₁, 3 * n + j₂)
  let placeholderClause :=
    (List.range n).flatMap fun i =>
      (List.range s).map fun j => (3 * i + 2, 3 * n + j)
  let posLitClause :=
    φ.distinctVars.zipIdx.flatMap fun vi =>
      (φ.zipIdx.filter fun cj => !cj.1.contains (vi.1, true)).map fun cj =>
        (3 * vi.2, 3 * n + cj.2)
  let negLitClause :=
    φ.distinctVars.zipIdx.flatMap fun vi =>
      (φ.zipIdx.filter fun cj => !cj.1.contains (vi.1, false)).map fun cj =>
        (3 * vi.2 + 1, 3 * n + cj.2)
  varPairs ++ clausePairs ++ placeholderClause ++ posLitClause ++ negLitClause

/-- The `3n + s`-vertex graph `G(φ)` from Section 3 (`main.tex:370-375`). -/
@[expose] def satCliqueGraph (φ : CNF ℕ) : Graph :=
  ⟨List.range (3 * φ.numVars + φ.length), satCliqueEdges φ⟩

/-- Number of vertices of `satCliqueGraph φ` equals `3 * φ.numVars + φ.length`. -/
theorem card_vertices_satCliqueGraph (φ : CNF ℕ) :
    Fintype.card {v // v ∈ (satCliqueGraph φ).vertices} = 3 * φ.numVars + φ.length := by
  rw [Graph.card_vertexSubtype, satCliqueGraph,
    List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private theorem list_contains_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

/-- Helper: membership of `(u, v)` in `satCliqueEdges φ` when `u < 3n + s` and `v < 3n + s`. -/
private theorem mem_satCliqueEdges_iff {φ : CNF ℕ} {u v : ℕ} :
    (u, v) ∈ satCliqueEdges φ ↔
      (u < 3 * φ.numVars ∧ v < 3 * φ.numVars ∧ u / 3 ≠ v / 3) ∨
      (3 * φ.numVars ≤ u ∧ u < 3 * φ.numVars + φ.length ∧
        3 * φ.numVars ≤ v ∧ v < 3 * φ.numVars + φ.length ∧ u ≠ v) ∨
      (u < 3 * φ.numVars ∧ u % 3 = 2 ∧
        3 * φ.numVars ≤ v ∧ v < 3 * φ.numVars + φ.length) ∨
      (∃ (hi : u / 3 < φ.distinctVars.length) (hj : v - 3 * φ.numVars < φ.length),
        u % 3 = 0 ∧ 3 * φ.numVars ≤ v ∧
          (φ.distinctVars[u / 3], true) ∉ φ[v - 3 * φ.numVars]) ∨
      (∃ (hi : u / 3 < φ.distinctVars.length) (hj : v - 3 * φ.numVars < φ.length),
        u % 3 = 1 ∧ 3 * φ.numVars ≤ v ∧
          (φ.distinctVars[u / 3], false) ∉ φ[v - 3 * φ.numVars]) := by
  set n := φ.numVars
  set s := φ.length
  have hlen : φ.distinctVars.length = n := CNF.length_distinctVars φ
  unfold satCliqueEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq, Bool.not_eq_true', list_contains_eq_false_iff,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ((((⟨i, hi, j, ⟨hj, hij⟩, a, ha, b, hb, hu_eq, hv_eq⟩ |
      ⟨j₁, hj₁, j₂, ⟨hj₂, hne⟩, hu_eq, hv_eq⟩) |
      ⟨i, hi, j, hj, hu_eq, hv_eq⟩) |
      ⟨⟨x, i⟩, hx, ⟨C, j⟩, ⟨hC, hnot⟩, hu_eq, hv_eq⟩) |
      ⟨⟨x, i⟩, hx, ⟨C, j⟩, ⟨hC, hnot⟩, hu_eq, hv_eq⟩)
    · left; exact ⟨by omega, by omega, by omega⟩
    · right; left; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · right; right; left; exact ⟨by omega, by omega, by omega, by omega⟩
    · right; right; right; left
      simp only [List.getElem?_eq_some_iff] at hx hC
      obtain ⟨hi, rfl⟩ := hx; obtain ⟨hj, rfl⟩ := hC
      refine ⟨by simpa [show u / 3 = i by omega] using hi,
        by simpa [show v - 3 * n = j by omega] using hj, by omega, by omega, ?_⟩
      simpa [show u / 3 = i by omega, show v - 3 * n = j by omega] using hnot
    · right; right; right; right
      simp only [List.getElem?_eq_some_iff] at hx hC
      obtain ⟨hi, rfl⟩ := hx; obtain ⟨hj, rfl⟩ := hC
      refine ⟨by simpa [show u / 3 = i by omega] using hi,
        by simpa [show v - 3 * n = j by omega] using hj, by omega, by omega, ?_⟩
      simpa [show u / 3 = i by omega, show v - 3 * n = j by omega] using hnot
  · rintro (⟨hu, hv, hne⟩ | ⟨hu1, hu2, hv1, hv2, hne⟩ | ⟨hu, hmod, hv1, hv2⟩ |
      ⟨hi, hj, hmod, hv1, hnot⟩ | ⟨hi, hj, hmod, hv1, hnot⟩)
    · left; left; left; left
      exact ⟨u / 3, by omega, v / 3, ⟨by omega, hne⟩, u % 3, by omega, v % 3, by omega,
        by omega, by omega⟩
    · left; left; left; right
      exact ⟨u - 3 * n, by omega, v - 3 * n, ⟨by omega, by omega⟩, by omega, by omega⟩
    · left; left; right
      exact ⟨u / 3, by omega, v - 3 * n, by omega, by omega, by omega⟩
    · left; right
      refine ⟨(φ.distinctVars[u / 3], u / 3), by simp [hi],
        (φ[v - 3 * n], v - 3 * n), ⟨by simp [hj], hnot⟩, by omega, by omega⟩
    · right
      refine ⟨(φ.distinctVars[u / 3], u / 3), by simp [hi],
        (φ[v - 3 * n], v - 3 * n), ⟨by simp [hj], hnot⟩, by omega, by omega⟩

/-- Exact adjacency characterization in `(satCliqueGraph φ).induced`. -/
theorem satCliqueGraph_adj_iff (φ : CNF ℕ) {u v : {w // w ∈ (satCliqueGraph φ).vertices}} :
    (satCliqueGraph φ).induced.Adj u v ↔
      u.1 ≠ v.1 ∧
        (if h0 : u.1 < 3 * φ.numVars ∧ v.1 < 3 * φ.numVars then
          u.1 / 3 ≠ v.1 / 3
        else if h1 : u.1 < 3 * φ.numVars then
          have hi : u.1 / 3 < φ.distinctVars.length := by
            rw [CNF.length_distinctVars]; omega
          have hj : v.1 - 3 * φ.numVars < φ.length := by
            have hv := List.mem_range.mp v.2; omega
          (u.1 % 3 = 0 → (φ.distinctVars[u.1 / 3], true) ∉ φ[v.1 - 3 * φ.numVars]) ∧
          (u.1 % 3 = 1 → (φ.distinctVars[u.1 / 3], false) ∉ φ[v.1 - 3 * φ.numVars])
        else if h2 : v.1 < 3 * φ.numVars then
          have hi : v.1 / 3 < φ.distinctVars.length := by
            rw [CNF.length_distinctVars]; omega
          have hj : u.1 - 3 * φ.numVars < φ.length := by
            have hu := List.mem_range.mp u.2; omega
          (v.1 % 3 = 0 → (φ.distinctVars[v.1 / 3], true) ∉ φ[u.1 - 3 * φ.numVars]) ∧
          (v.1 % 3 = 1 → (φ.distinctVars[v.1 / 3], false) ∉ φ[u.1 - 3 * φ.numVars])
        else True) := by
  have hu : u.1 < 3 * φ.numVars + φ.length := List.mem_range.mp u.2
  have hv : v.1 < 3 * φ.numVars + φ.length := List.mem_range.mp v.2
  have hlen : φ.distinctVars.length = φ.numVars := CNF.length_distinctVars φ
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ satCliqueEdges φ ∨ (v.1, u.1) ∈ satCliqueEdges φ) ↔ _
  rw [mem_satCliqueEdges_iff, mem_satCliqueEdges_iff]
  refine and_congr_right fun hne => ?_
  by_cases hu3 : u.1 < 3 * φ.numVars <;> by_cases hv3 : v.1 < 3 * φ.numVars
  · conv_rhs => simp only [hu3, hv3, and_self, ↓reduceDIte]
    constructor
    · rintro ((⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩) |
        (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩))
      · exact h
      · omega
      · omega
      · omega
      · omega
      · exact h.symm
      · omega
      · omega
      · omega
      · omega
    · intro h; exact Or.inl (Or.inl ⟨hu3, hv3, h⟩)
  · conv_rhs => simp only [hu3, hv3, and_false, ↓reduceDIte]
    constructor
    · rintro ((⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h2, _, _⟩ | ⟨hi, hj, h0, _, hnot⟩ |
        ⟨hi, hj, h1, _, hnot⟩) |
        (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨hi, _, _, _, _⟩ | ⟨hi, _, _, _, _⟩))
      · omega
      · omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hnot, by omega⟩
      · exact ⟨by omega, fun _ => hnot⟩
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro ⟨h0, h1⟩
      rcases (show u.1 % 3 = 0 ∨ u.1 % 3 = 1 ∨ u.1 % 3 = 2 by omega) with hm0 | hm1 | hm2
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hm0, by omega, h0 hm0⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hm1, by omega, h1 hm1⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hu3, hm2, by omega, hv⟩)))
  · conv_rhs => simp only [hu3, hv3, false_and, ↓reduceDIte]
    constructor
    · rintro ((⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨hi, _, _, _, _⟩ | ⟨hi, _, _, _, _⟩) |
        (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h2, _, _⟩ | ⟨hi, hj, h0, _, hnot⟩ | ⟨hi, hj, h1, _, hnot⟩))
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact ⟨by omega, by omega⟩
      · exact ⟨fun _ => hnot, by omega⟩
      · exact ⟨by omega, fun _ => hnot⟩
    · rintro ⟨h0, h1⟩
      rcases (show v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 by omega) with hm0 | hm1 | hm2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hm0, by omega, h0 hm0⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hm1, by omega, h1 hm1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv3, hm2, by omega, hu⟩)))
  · conv_rhs => simp only [hu3, hv3, and_self, ↓reduceDIte]
    simp only [iff_true]
    exact Or.inl (Or.inr (Or.inl ⟨by omega, hu, by omega, hv, hne⟩))

private theorem satCliqueGraph_adj_var_var (φ : CNF ℕ)
    {u v : {w // w ∈ (satCliqueGraph φ).vertices}}
    (hu : u.1 < 3 * φ.numVars) (hv : v.1 < 3 * φ.numVars) :
    (satCliqueGraph φ).induced.Adj u v ↔ u.1 / 3 ≠ v.1 / 3 := by
  rw [satCliqueGraph_adj_iff]
  simp only [hu, hv, and_self, ↓reduceDIte]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private theorem satCliqueGraph_adj_var_clause (φ : CNF ℕ)
    {u v : {w // w ∈ (satCliqueGraph φ).vertices}}
    (hu : u.1 < 3 * φ.numVars) (hv : 3 * φ.numVars ≤ v.1) :
    (satCliqueGraph φ).induced.Adj u v ↔
      have hi : u.1 / 3 < φ.distinctVars.length := by rw [CNF.length_distinctVars]; omega
      have hj : v.1 - 3 * φ.numVars < φ.length := by have := List.mem_range.mp v.2; omega
      (u.1 % 3 = 0 → (φ.distinctVars[u.1 / 3], true) ∉ φ[v.1 - 3 * φ.numVars]) ∧
      (u.1 % 3 = 1 → (φ.distinctVars[u.1 / 3], false) ∉ φ[v.1 - 3 * φ.numVars]) := by
  rw [satCliqueGraph_adj_iff]
  have hnv : ¬v.1 < 3 * φ.numVars := by omega
  simp only [hu, hnv, and_false, ↓reduceDIte]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private theorem satCliqueGraph_adj_clause_clause (φ : CNF ℕ)
    {u v : {w // w ∈ (satCliqueGraph φ).vertices}}
    (hu : 3 * φ.numVars ≤ u.1) (hv : 3 * φ.numVars ≤ v.1) :
    (satCliqueGraph φ).induced.Adj u v ↔ u.1 ≠ v.1 := by
  rw [satCliqueGraph_adj_iff]
  have hnu : ¬u.1 < 3 * φ.numVars := by omega
  have hnv : ¬v.1 < 3 * φ.numVars := by omega
  simp only [hnu, hnv, and_self, ↓reduceDIte, and_true]

/-- **Universal Euler-characteristic identity for `satCliqueGraph φ`** (`main.tex:385`):
for EVERY CNF formula `φ` (including `n = 0` or `s = 0`),
`χ(Cl(G(φ))) = 1 - (-1)^n · #SAT(φ)`. -/
theorem eulerChar_satCliqueGraph (φ : CNF ℕ) :
    eulerChar (cliqueComplex (satCliqueGraph φ).induced).toPreAbstractSimplicialComplex =
      1 - (-1 : ℤ) ^ φ.numVars * (SharpSAT φ : ℤ) := by
  classical
  set V := {w // w ∈ (satCliqueGraph φ).vertices}
  set G := (satCliqueGraph φ).induced
  set K := (cliqueComplex G).toPreAbstractSimplicialComplex
  set n := φ.numVars
  set s := φ.length
  have hlen : φ.distinctVars.length = n := CNF.length_distinctVars φ
  let mkV : ∀ w, w < 3 * n + s → V := fun w hw => ⟨w, List.mem_range.mpr hw⟩
  -- Define all cliques `F` (including `∅`).
  let F : Finset (Finset V) := Finset.univ.filter fun c => G.IsClique (c : Set V)
  have hF_sum : ∑ c ∈ F, (-1 : ℤ) ^ c.card = 1 - eulerChar K := by
    rw [eulerChar_eq_sum_faces]
    have hsplit : F = insert ∅ (allFaces K) := by
      ext c
      simp only [F, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        mem_allFaces_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_cliqueComplex_iff]
      constructor
      · intro hcl
        by_cases hne : c.Nonempty
        · exact Or.inr ⟨hne, hcl⟩
        · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
      · rintro (rfl | ⟨_, hcl⟩)
        · simp [SimpleGraph.isClique_iff]
        · exact hcl
    have hnot : (∅ : Finset V) ∉ allFaces K := by
      simp [K, mem_allFaces_iff, mem_cliqueComplex_iff]
    rw [hsplit, Finset.sum_insert hnot]
    simp only [Finset.card_empty, pow_zero]
    have hneg : ∑ c ∈ allFaces K, (-1 : ℤ) ^ c.card =
        - ∑ c ∈ allFaces K, (-1 : ℤ) ^ (c.card - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hpos : 1 ≤ c.card :=
        Finset.card_pos.mpr (K.isRelLowerSet_faces (mem_allFaces_iff.mp hc)).1
      conv_lhs => rw [show c.card = (c.card - 1) + 1 by omega, pow_succ]
      ring
    rw [hneg]
    ring
  -- Truth assignment extracted from a clique `c`: `σ_c(v) = true` iff `t_i ∈ c` for `v = vs[i]`.
  let isFullA : Finset V → Prop := fun c =>
    ∀ i : Fin n, mkV (3 * i.1) (by omega) ∈ c ∨ mkV (3 * i.1 + 1) (by omega) ∈ c
  let assignOf : Finset V → (ℕ → Bool) := fun c v =>
    if h : v ∈ φ.distinctVars then
      decide (mkV (3 * φ.distinctVars.idxOf v) (by
        have := List.idxOf_lt_length_iff.mpr h; omega) ∈ c)
    else false
  -- Fixed points `Γ`: full-A cliques whose truth assignment satisfies `φ` and with no `B`-vertices.
  let Γ : Finset (Finset V) := F.filter fun c =>
    isFullA c ∧ φ.eval (assignOf c) = true ∧ ∀ x ∈ c, x.1 < 3 * n ∧ x.1 % 3 ≠ 2
  -- Step 1: Every `c ∈ F \ Γ` has a canonical toggle vertex in `B` (`p_i` or `c_j`).
  have hB_toggle : ∀ c ∈ F, c ∉ Γ →
      ∃ b : V, (¬(b.1 < 3 * n ∧ b.1 % 3 ≠ 2)) ∧
        ∀ x ∈ c, x ≠ b → G.Adj x b := by
    intro c hcF hcG
    have hcl : G.IsClique (c : Set V) := (Finset.mem_filter.mp hcF).2
    by_cases hfull : isFullA c
    · have hnot_p : ∀ i : Fin n, mkV (3 * i.1 + 2) (by omega) ∉ c := by
        intro i hp
        rcases hfull i with ht | hf
        · have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega)
            (by dsimp [mkV]; omega)).mp
            (hcl ht hp (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega))
          dsimp [mkV] at hadj; omega
        · have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega)
            (by dsimp [mkV]; omega)).mp
            (hcl hf hp (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega))
          dsimp [mkV] at hadj; omega
      have hnot_both : ∀ i : Fin n,
          ¬(mkV (3 * i.1) (by omega) ∈ c ∧ mkV (3 * i.1 + 1) (by omega) ∈ c) := by
        rintro i ⟨ht, hf⟩
        have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega)
          (by dsimp [mkV]; omega)).mp
          (hcl ht hf (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega))
        dsimp [mkV] at hadj; omega
      have hunsat : φ.eval (assignOf c) = false := by
        by_contra hsat
        have hsat' : φ.eval (assignOf c) = true := Bool.eq_true_of_not_eq_false hsat
        apply hcG
        refine Finset.mem_filter.mpr ⟨hcF, hfull, hsat', fun x hx => ?_⟩
        by_cases hx3 : x.1 < 3 * n
        · refine ⟨hx3, fun h2 => ?_⟩
          have hi : x.1 / 3 < n := by omega
          have hx_eq : x = mkV (3 * (x.1 / 3) + 2) (by omega) := Subtype.ext (by dsimp [mkV]; omega)
          exact hnot_p ⟨x.1 / 3, hi⟩ (hx_eq ▸ hx)
        · exfalso
          have hj : x.1 - 3 * n < s := by have := List.mem_range.mp x.2; omega
          have hC : φ[x.1 - 3 * n].eval (assignOf c) = true :=
            (CNF.eval_eq_true_iff _ _).mp hsat' _ (List.getElem_mem hj)
          obtain ⟨⟨v, b⟩, hvb_mem, hvb_eval⟩ := (Clause.eval_eq_true_iff _ _).mp hC
          have hv_vars : v ∈ φ.distinctVars := by
            rw [CNF.mem_distinctVars]
            exact CNF.mem_vars.mpr ⟨φ[x.1 - 3 * n], List.getElem_mem hj, b, hvb_mem⟩
          set idx := φ.distinctVars.idxOf v
          have hidx : idx < n := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv_vars
          have hv_get : φ.distinctVars[idx]'(by omega) = v :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv_vars)
          have hval : decide (mkV (3 * idx) (by omega) ∈ c) = b := by
            simpa [assignOf, hv_vars, idx] using hvb_eval
          cases b with
          | true =>
            have ht : mkV (3 * idx) (by omega) ∈ c := of_decide_eq_true hval
            have hadj := (satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega)
              (by omega)).mp (hcl ht hx fun h => by
                have := congrArg Subtype.val h; dsimp [mkV] at this; omega)
            have h0 := hadj.1 (by dsimp [mkV]; omega)
            simp only [mkV, show 3 * idx / 3 = idx by omega, hv_get] at h0
            exact h0 hvb_mem
          | false =>
            have hnt : mkV (3 * idx) (by omega) ∉ c := of_decide_eq_false hval
            have hf : mkV (3 * idx + 1) (by omega) ∈ c := (hfull ⟨idx, hidx⟩).resolve_left hnt
            have hadj := (satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega)
              (by omega)).mp (hcl hf hx fun h => by
                have := congrArg Subtype.val h; dsimp [mkV] at this; omega)
            have h1 := hadj.2 (by dsimp [mkV]; omega)
            simp only [mkV, show (3 * idx + 1) / 3 = idx by omega, hv_get] at h1
            exact h1 hvb_mem
      have hex_false : ∃ j : Fin s, φ[j.1].eval (assignOf c) = false := by
        by_contra hall
        push Not at hall
        have htrue : φ.eval (assignOf c) = true := by
          rw [CNF.eval_eq_true_iff]
          intro C hC
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
          exact Bool.eq_true_of_not_eq_false (hall ⟨j, hj⟩)
        rw [htrue] at hunsat; exact Bool.noConfusion hunsat
      obtain ⟨⟨j, hj⟩, hj_false⟩ := hex_false
      refine ⟨mkV (3 * n + j) (by omega), by simp [mkV], fun x hx hne => ?_⟩
      by_cases hx3 : x.1 < 3 * n
      · rw [satCliqueGraph_adj_var_clause φ hx3 (by dsimp [mkV]; omega)]
        have hi : x.1 / 3 < n := by omega
        have hv_mem : φ.distinctVars[x.1 / 3]'(by omega) ∈ φ.distinctVars :=
          List.getElem_mem (by omega)
        have hidx_eq : φ.distinctVars.idxOf (φ.distinctVars[x.1 / 3]'(by omega)) = x.1 / 3 :=
          List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) (x.1 / 3) (by omega)
        refine ⟨fun h0 hlit => ?_, fun h1 hlit => ?_⟩
        · have hx_eq : x = mkV (3 * (x.1 / 3)) (by omega) := Subtype.ext (by dsimp [mkV]; omega)
          have ht : mkV (3 * (x.1 / 3)) (by omega) ∈ c := hx_eq ▸ hx
          have hlit_t : assignOf c (φ.distinctVars[x.1 / 3]'(by omega)) = true := by
            simp [assignOf, hv_mem, hidx_eq, ht]
          have hCt : φ[j].eval (assignOf c) = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨(φ.distinctVars[x.1 / 3]'(by omega), true),
              by simpa [mkV, show 3 * n + j - 3 * φ.numVars = j by omega] using hlit, hlit_t⟩
          rw [hCt] at hj_false; exact Bool.noConfusion hj_false
        · have hx_eq : x = mkV (3 * (x.1 / 3) + 1) (by omega) := Subtype.ext (by dsimp [mkV]; omega)
          have hf : mkV (3 * (x.1 / 3) + 1) (by omega) ∈ c := hx_eq ▸ hx
          have hnt : mkV (3 * (x.1 / 3)) (by omega) ∉ c := fun ht =>
            hnot_both ⟨x.1 / 3, hi⟩ ⟨ht, hf⟩
          have hlit_t : assignOf c (φ.distinctVars[x.1 / 3]'(by omega)) = false := by
            simp [assignOf, hv_mem, hidx_eq, hnt]
          have hCt : φ[j].eval (assignOf c) = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨(φ.distinctVars[x.1 / 3]'(by omega), false),
              by simpa [mkV, show 3 * n + j - 3 * φ.numVars = j by omega] using hlit, hlit_t⟩
          rw [hCt] at hj_false; exact Bool.noConfusion hj_false
      · rw [satCliqueGraph_adj_clause_clause φ (by omega) (by dsimp [mkV]; omega)]
        exact fun h => hne (Subtype.ext h)
    · simp only [isFullA, not_forall, not_or] at hfull
      obtain ⟨⟨i, hi⟩, hnt, hnf⟩ := hfull
      refine ⟨mkV (3 * i + 2) (by omega), by dsimp [mkV]; omega, fun x hx hne => ?_⟩
      by_cases hx3 : x.1 < 3 * n
      · rw [satCliqueGraph_adj_var_var φ hx3 (by dsimp [mkV]; omega)]
        dsimp only [mkV]
        intro hdiv
        rcases (show x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 by omega) with hm0 | hm1 | hm2
        · exact hnt ((show x = mkV (3 * i) (by omega) from
            Subtype.ext (by dsimp [mkV]; omega)) ▸ hx)
        · exact hnf ((show x = mkV (3 * i + 1) (by omega) from
            Subtype.ext (by dsimp [mkV]; omega)) ▸ hx)
        · exact hne (Subtype.ext (by dsimp [mkV]; omega))
      · exact ((satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega) (by omega)).mpr
          ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩).symm
  -- Step 2: Canonical involution on `F \ Γ` picking the minimum `b ∈ B` adjacent to `c ∩ A`!
  let isA : V → Prop := fun x => x.1 < 3 * n ∧ x.1 % 3 ≠ 2
  let goodB : Finset V → Finset V := fun c =>
    Finset.univ.filter fun b : V => ¬isA b ∧ ∀ x ∈ c, isA x → G.Adj x b
  have hgoodB_ne : ∀ c ∈ F \ Γ, (goodB c).Nonempty := by
    intro c hc
    obtain ⟨hcF, hcG⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨b, hbB, hbadj⟩ := hB_toggle c hcF hcG
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbB, fun x hx hxA => ?_⟩⟩
    exact hbadj x hx (fun h => hbB (h ▸ hxA))
  let toggle : Finset V → Finset V := fun c =>
    if h : (goodB c).Nonempty then
      let b := (goodB c).min' h
      if b ∈ c then c.erase b else insert b c
    else c
  have hB_clique : ∀ u v : V, ¬isA u → ¬isA v → u ≠ v → G.Adj u v := by
    intro u v huB hvB huv
    by_cases hu3 : u.1 < 3 * n <;> by_cases hv3 : v.1 < 3 * n
    · rw [satCliqueGraph_adj_var_var φ hu3 hv3]
      have hum : u.1 % 3 = 2 := by by_contra h; exact huB ⟨hu3, h⟩
      have hvm : v.1 % 3 = 2 := by by_contra h; exact hvB ⟨hv3, h⟩
      intro hdiv; exact huv (Subtype.ext (by omega))
    · rw [satCliqueGraph_adj_var_clause φ hu3 (by omega)]
      have hum : u.1 % 3 = 2 := by by_contra h; exact huB ⟨hu3, h⟩
      exact ⟨by omega, by omega⟩
    · exact ((satCliqueGraph_adj_var_clause φ hv3 (by omega)).mpr
        (by have hvm : v.1 % 3 = 2 := by by_contra h; exact hvB ⟨hv3, h⟩
            exact ⟨by omega, by omega⟩)).symm
    · rw [satCliqueGraph_adj_clause_clause φ (by omega) (by omega)]
      exact fun h => huv (Subtype.ext h)
  have htoggle_sameA : ∀ c (h : (goodB c).Nonempty),
      ∀ x : V, isA x → (x ∈ toggle c ↔ x ∈ c) := by
    intro c h x hxA
    have hbB : ¬isA ((goodB c).min' h) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
    have hxb : x ≠ (goodB c).min' h := fun hEq => hbB (hEq ▸ hxA)
    simp only [toggle, h, ↓reduceDIte]
    split_ifs <;> simp [hxb]
  have htoggle_goodB : ∀ c (h : (goodB c).Nonempty), goodB (toggle c) = goodB c := by
    intro c h
    ext b
    simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => forall_congr' fun x => ?_
    exact ⟨fun h1 hx hxA => h1 ((htoggle_sameA c h x hxA).mpr hx) hxA,
      fun h1 hx hxA => h1 ((htoggle_sameA c h x hxA).mp hx) hxA⟩
  have htoggle_mem : ∀ c ∈ F \ Γ, toggle c ∈ F \ Γ := by
    intro c hc
    have hne := hgoodB_ne c hc
    obtain ⟨hcF, hcG⟩ := Finset.mem_sdiff.mp hc
    have hcl : G.IsClique (c : Set V) := (Finset.mem_filter.mp hcF).2
    let b := (goodB c).min' hne
    have hb_spec := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hcl' : G.IsClique ((toggle c : Finset V) : Set V) := by
      simp only [toggle, hne, ↓reduceDIte]
      split_ifs with hbc
      · exact hcl.subset (Finset.erase_subset b c)
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxc <;> rcases hy with rfl | hyc
        · exact (hxy rfl).elim
        · by_cases hyA : isA y
          · exact (hb_spec.2 y hyc hyA).symm
          · exact hB_clique b y hb_spec.1 hyA hxy
        · by_cases hxA : isA x
          · exact hb_spec.2 x hxc hxA
          · exact hB_clique x b hxA hb_spec.1 hxy
        · exact hcl hxc hyc hxy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl'⟩, fun hΓ => ?_⟩
    -- If `toggle c ∈ Γ`, then `toggle c` has no `B`-vertices, so `b ∉ toggle c`, hence `b ∈ c`,
    -- and `c ∩ A = (toggle c) ∩ A`, contradicting `b` being adjacent to all of `c ∩ A`!
    obtain ⟨_, hfull', hsat', hAllA'⟩ := Finset.mem_filter.mp hΓ
    have hA_eq : ∀ x : V, isA x → (x ∈ toggle c ↔ x ∈ c) := htoggle_sameA c hne
    have hfull_c : isFullA c := fun i =>
      (hfull' i).imp (hA_eq _ ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩).mp
        (hA_eq _ ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩).mp
    have hassign_eq : assignOf (toggle c) = assignOf c := by
      funext v
      simp only [assignOf]
      split_ifs with hv
      · simp only [decide_eq_decide]
        exact hA_eq _ ⟨by dsimp [mkV]; have := List.idxOf_lt_length_iff.mpr hv; omega,
          by dsimp [mkV]; omega⟩
      · rfl
    have hsat_c : φ.eval (assignOf c) = true := hassign_eq ▸ hsat'
    have hnb_adj : ¬∀ x ∈ c, isA x → G.Adj x b := by
      intro hall
      by_cases hb3 : b.1 < 3 * n
      · have hbm : b.1 % 3 = 2 := by by_contra h; exact hb_spec.1 ⟨hb3, h⟩
        set i := b.1 / 3
        have hi : i < n := by omega
        rcases hfull_c ⟨i, hi⟩ with ht | hf
        · have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega) hb3).mp
            (hall _ ht ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
          dsimp [mkV] at hadj; omega
        · have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega) hb3).mp
            (hall _ hf ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
          dsimp [mkV] at hadj; omega
      · have hj : b.1 - 3 * n < s := by have := List.mem_range.mp b.2; omega
        have hC : φ[b.1 - 3 * n].eval (assignOf c) = true :=
          (CNF.eval_eq_true_iff _ _).mp hsat_c _ (List.getElem_mem hj)
        obtain ⟨⟨v, val⟩, hvb_mem, hvb_eval⟩ := (Clause.eval_eq_true_iff _ _).mp hC
        have hv_vars : v ∈ φ.distinctVars := by
          rw [CNF.mem_distinctVars]
          exact CNF.mem_vars.mpr ⟨φ[b.1 - 3 * n], List.getElem_mem hj, val, hvb_mem⟩
        set idx := φ.distinctVars.idxOf v
        have hidx : idx < n := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv_vars
        have hv_get : φ.distinctVars[idx]'(by omega) = v :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv_vars)
        have hval : decide (mkV (3 * idx) (by omega) ∈ c) = val := by
          simpa [assignOf, hv_vars, idx] using hvb_eval
        cases val with
        | true =>
          have ht : mkV (3 * idx) (by omega) ∈ c := of_decide_eq_true hval
          have hadj := (satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega) (by omega)).mp
            (hall _ ht ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
          have h0 := hadj.1 (by dsimp [mkV]; omega)
          simp only [mkV, show 3 * idx / 3 = idx by omega, hv_get] at h0
          exact h0 hvb_mem
        | false =>
          have hnt : mkV (3 * idx) (by omega) ∉ c := of_decide_eq_false hval
          have hf : mkV (3 * idx + 1) (by omega) ∈ c := (hfull_c ⟨idx, hidx⟩).resolve_left hnt
          have hadj := (satCliqueGraph_adj_var_clause φ (by dsimp [mkV]; omega) (by omega)).mp
            (hall _ hf ⟨by dsimp [mkV]; omega, by dsimp [mkV]; omega⟩)
          have h1 := hadj.2 (by dsimp [mkV]; omega)
          simp only [mkV, show (3 * idx + 1) / 3 = idx by omega, hv_get] at h1
          exact h1 hvb_mem
    exact hnb_adj hb_spec.2
  have htoggle_invol : ∀ c ∈ F \ Γ, toggle (toggle c) = c := by
    intro c hc
    have hne := hgoodB_ne c hc
    have hgb := htoggle_goodB c hne
    have hne' : (goodB (toggle c)).Nonempty := hgb ▸ hne
    let b := (goodB c).min' hne
    have hmin : (goodB (toggle c)).min' hne' = b := by congr 1
    have h1 : toggle (toggle c) =
        if b ∈ toggle c then (toggle c).erase b else insert b (toggle c) := by
      simp only [toggle, hne', ↓reduceDIte, hmin]
    have h2 : toggle c = if b ∈ c then c.erase b else insert b c := by
      simp only [toggle, hne, ↓reduceDIte, b]
    rw [h1, h2]
    split_ifs with hbc hbc' hbc'
    · exact (Finset.notMem_erase b c hbc').elim
    · exact Finset.insert_erase hbc
    · exact Finset.erase_insert hbc
    · exact (hbc' (Finset.mem_insert_self b c)).elim
  have htoggle_sign : ∀ c ∈ F \ Γ, (-1 : ℤ) ^ (toggle c).card = -((-1 : ℤ) ^ c.card) := by
    intro c hc
    have hne := hgoodB_ne c hc
    simp only [toggle, hne, ↓reduceDIte]
    split_ifs with hbc
    · have hpos : 1 ≤ c.card := Finset.card_pos.mpr ⟨_, hbc⟩
      rw [Finset.card_erase_of_mem hbc]
      conv_rhs => rw [show c.card = (c.card - 1) + 1 by omega, pow_succ]
      ring
    · rw [Finset.card_insert_of_notMem hbc, pow_succ]
      ring
  have hcancel : ∑ c ∈ F \ Γ, (-1 : ℤ) ^ c.card = 0 := by
    have hEq : ∑ c ∈ F \ Γ, (-1 : ℤ) ^ c.card =
        ∑ c ∈ F \ Γ, (-1 : ℤ) ^ (toggle c).card := by
      refine Finset.sum_bij (fun c _ => toggle c) htoggle_mem
        (fun c₁ hc₁ c₂ hc₂ h => by rw [← htoggle_invol c₁ hc₁, ← htoggle_invol c₂ hc₂, h])
        (fun c hc => ⟨toggle c, htoggle_mem c hc, htoggle_invol c hc⟩)
        (fun c hc => by rw [htoggle_invol c hc])
    have hNeg : ∑ c ∈ F \ Γ, (-1 : ℤ) ^ (toggle c).card =
        - ∑ c ∈ F \ Γ, (-1 : ℤ) ^ c.card := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c hc => htoggle_sign c hc
    omega
  -- Step 3: Every `c ∈ Γ` has cardinality `n`, and `Γ.card = SharpSAT φ`!
  have hΓ_card_elem : ∀ c ∈ Γ, c.card = n := by
    intro c hc
    obtain ⟨hcF, hfull, _, hAllA⟩ := Finset.mem_filter.mp hc
    have hcl : G.IsClique (c : Set V) := (Finset.mem_filter.mp hcF).2
    let f : Fin n → V := fun i =>
      if mkV (3 * i.1) (by omega) ∈ c then mkV (3 * i.1) (by omega)
      else mkV (3 * i.1 + 1) (by omega)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hdiv : (f i).1 / 3 = (f j).1 / 3 := congrArg (fun x : V => x.1 / 3) hij
      have h1 : (f i).1 / 3 = i.1 := by dsimp [f]; split_ifs <;> (dsimp only [mkV]; omega)
      have h2 : (f j).1 / 3 = j.1 := by dsimp [f]; split_ifs <;> (dsimp only [mkV]; omega)
      exact Fin.ext (by omega)
    have hEq : c = Finset.univ.image f := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        obtain ⟨hx3, hx2⟩ := hAllA x hx
        have hi : x.1 / 3 < n := by omega
        refine ⟨⟨x.1 / 3, hi⟩, ?_⟩
        dsimp only [f]
        have hmod : x.1 % 3 = 0 ∨ x.1 % 3 = 1 := by omega
        rcases hmod with h0 | h1
        · have hx_eq : mkV (3 * (x.1 / 3)) (by omega) = x := Subtype.ext (by dsimp [mkV]; omega)
          rw [hx_eq]; simp only [hx, ↓reduceIte]
        · have hx_eq : mkV (3 * (x.1 / 3) + 1) (by omega) = x :=
            Subtype.ext (by dsimp [mkV]; omega)
          have hnt : mkV (3 * (x.1 / 3)) (by omega) ∉ c := by
            intro ht
            have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega) hx3).mp
              (hcl ht hx (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega))
            dsimp [mkV] at hadj; omega
          simp only [hnt, ↓reduceIte, hx_eq]
      · rintro ⟨i, rfl⟩
        dsimp only [f]
        split_ifs with ht
        · exact ht
        · exact (hfull i).resolve_left ht
    rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hΓ_count : Γ.card = SharpSAT φ := by
    rw [SharpSAT]
    symm
    rw [show Γ.card = (Finset.univ.filter fun c => c ∈ Γ).card by congr 1; ext c; simp]
    refine CNF.modelCount_eq_card_filter
      (fun σ => Finset.univ.image fun i : Fin n =>
        if σ (φ.distinctVars[i.1]'(by omega)) then mkV (3 * i.1) (by omega)
        else mkV (3 * i.1 + 1) (by omega))
      (fun c => c ∈ Γ)
      (fun σ τ _ _ => ?_) (fun c => ?_)
    · constructor
      · intro hEq v hv
        have hv' : v ∈ φ.distinctVars := (CNF.mem_distinctVars).mpr hv
        set idx := φ.distinctVars.idxOf v
        have hidx : idx < n := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv'
        have hget : φ.distinctVars[idx]'(by omega) = v :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv')
        have hmem : (if σ v then mkV (3 * idx) (by omega) else mkV (3 * idx + 1) (by omega)) ∈
            Finset.univ.image fun i : Fin n =>
              if τ (φ.distinctVars[i.1]'(by omega)) then mkV (3 * i.1) (by omega)
              else mkV (3 * i.1 + 1) (by omega) := by
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, by simp [hget]⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
        have hval := congrArg Subtype.val hj
        dsimp only [mkV] at hval
        cases hτ : τ (φ.distinctVars[j.1]'(by omega)) <;> cases hσ : σ v <;>
          simp only [hτ, hσ, ↓reduceIte, Bool.false_eq_true] at hval
        · have hj_eq : j.1 = idx := by omega
          simp only [hj_eq, hget] at hτ
          exact hτ.symm
        · omega
        · omega
        · have hj_eq : j.1 = idx := by omega
          simp only [hj_eq, hget] at hτ
          exact hτ.symm
      · intro hagree
        refine Finset.image_congr fun i _ => ?_
        have hv : φ.distinctVars[i.1]'(by omega) ∈ φ.vars :=
          (CNF.mem_distinctVars).mp (List.getElem_mem (by omega))
        rw [hagree _ hv]
    · constructor
      · intro hcΓ
        refine ⟨assignOf c, (Finset.mem_filter.mp hcΓ).2.2.1, ?_⟩
        obtain ⟨hcF, hfull, _, hAllA⟩ := Finset.mem_filter.mp hcΓ
        have hcl : G.IsClique (c : Set V) := (Finset.mem_filter.mp hcF).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hv : φ.distinctVars[i.1]'(by omega) ∈ φ.distinctVars := List.getElem_mem (by omega)
          have hidx : φ.distinctVars.idxOf (φ.distinctVars[i.1]'(by omega)) = i.1 :=
            List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) i.1 (by omega)
          simp only [assignOf, hv, ↓reduceDIte, hidx, decide_eq_true_eq]
          split_ifs with ht
          · exact ht
          · exact (hfull i).resolve_left ht
        · intro hx
          obtain ⟨hx3, hx2⟩ := hAllA x hx
          have hi : x.1 / 3 < n := by omega
          refine ⟨⟨x.1 / 3, hi⟩, ?_⟩
          have hv : φ.distinctVars[x.1 / 3]'(by omega) ∈ φ.distinctVars :=
            List.getElem_mem (by omega)
          have hidx : φ.distinctVars.idxOf (φ.distinctVars[x.1 / 3]'(by omega)) = x.1 / 3 :=
            List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) (x.1 / 3) (by omega)
          simp only [assignOf, hv, ↓reduceDIte, hidx, decide_eq_true_eq]
          have hmod : x.1 % 3 = 0 ∨ x.1 % 3 = 1 := by omega
          rcases hmod with h0 | h1
          · have hx_eq : mkV (3 * (x.1 / 3)) (by omega) = x := Subtype.ext (by dsimp [mkV]; omega)
            rw [hx_eq]; simp only [hx, ↓reduceIte]
          · have hx_eq : mkV (3 * (x.1 / 3) + 1) (by omega) = x :=
              Subtype.ext (by dsimp [mkV]; omega)
            have hnt : mkV (3 * (x.1 / 3)) (by omega) ∉ c := by
              intro ht
              have hadj := (satCliqueGraph_adj_var_var φ (by dsimp [mkV]; omega) hx3).mp
                (hcl ht hx (by intro h; have := congrArg Subtype.val h; dsimp [mkV] at this; omega))
              dsimp [mkV] at hadj; omega
            simp only [hnt, ↓reduceIte, hx_eq]
      · rintro ⟨σ, hσ, rfl⟩
        set c := Finset.univ.image fun i : Fin n =>
          if σ (φ.distinctVars[i.1]'(by omega)) then mkV (3 * i.1) (by omega)
          else mkV (3 * i.1 + 1) (by omega)
        have hcF : c ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy hxy => ?_⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
          have hij : i ≠ j := fun h => hxy (by subst h; rfl)
          rw [satCliqueGraph_adj_var_var φ
            (by split_ifs <;> dsimp [mkV] <;> omega)
            (by split_ifs <;> dsimp [mkV] <;> omega)]
          split_ifs <;> dsimp [mkV] <;> omega
        have hfull : isFullA c := fun i => by
          cases hσi : σ (φ.distinctVars[i.1]'(by omega))
          · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hσi]⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hσi]⟩)
        have hassign : ∀ v ∈ φ.vars, assignOf c v = σ v := by
          intro v hv
          have hv' : v ∈ φ.distinctVars := (CNF.mem_distinctVars).mpr hv
          set idx := φ.distinctVars.idxOf v
          have hidx : idx < n := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv'
          have hget : φ.distinctVars[idx]'(by omega) = v :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv')
          cases hσv : σ v
          · simp only [assignOf, hv', ↓reduceDIte, decide_eq_false_iff_not]
            intro hmem
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
            have hval := congrArg Subtype.val hj
            split_ifs at hval with hτ
            · dsimp only [mkV] at hval
              have hj_eq : j.1 = idx := by omega
              simp only [hj_eq, hget, hσv] at hτ
              exact Bool.false_ne_true hτ
            · dsimp only [mkV] at hval
              omega
          · simp only [assignOf, hv', ↓reduceDIte, decide_eq_true_eq]
            exact Finset.mem_image.mpr
              ⟨⟨idx, hidx⟩, Finset.mem_univ _, by simp [idx, hget, hσv]⟩
        refine Finset.mem_filter.mpr ⟨hcF, hfull,
          (CNF.eval_congr hassign).trans hσ, fun x hx => ?_⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        split_ifs <;> (dsimp only [mkV]; omega)
  have hΓ_sub : Γ ⊆ F := Finset.filter_subset _ F
  have hsum_split : ∑ c ∈ F, (-1 : ℤ) ^ c.card =
      ∑ c ∈ Γ, (-1 : ℤ) ^ c.card + ∑ c ∈ F \ Γ, (-1 : ℤ) ^ c.card :=
    (Finset.sum_sdiff hΓ_sub).symm.trans (add_comm _ _)
  have hsum_Γ : ∑ c ∈ Γ, (-1 : ℤ) ^ c.card = (-1 : ℤ) ^ n * (SharpSAT φ : ℤ) := by
    rw [Finset.sum_congr rfl (fun c hc => by rw [hΓ_card_elem c hc]), Finset.sum_const,
      hΓ_count, nsmul_eq_mul, mul_comm]
  rw [hF_sum, hcancel, add_zero, hsum_Γ] at hsum_split
  omega

/-! ### Polynomial-time computability and Theorem 1(a) (`main.tex:339`) -/

/-- Transport `ComputableInPolyTime` between output types whose encodings agree pointwise. -/
theorem computableInPolyTime_of_enc_eq {α β γ : Type*}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encIn encB) (h : ∀ a, encC (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encC := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun a => by rw [h a]; exact htm a⟩

/-- Every edge endpoint in `satCliqueEdges φ` lies in `[0, 3 * φ.numVars + φ.length)`. -/
theorem mem_satCliqueEdges_lt {φ : CNF ℕ} {u v : ℕ} (h : (u, v) ∈ satCliqueEdges φ) :
    u < 3 * φ.numVars + φ.length ∧ v < 3 * φ.numVars + φ.length := by
  have hlen : φ.distinctVars.length = φ.numVars := CNF.length_distinctVars φ
  rcases (mem_satCliqueEdges_iff).mp h with
    ⟨hu, hv, _⟩ | ⟨_, hu, _, hv, _⟩ | ⟨hu, _, _, hv⟩ |
    ⟨hi, hj, _, hv, _⟩ | ⟨hi, hj, _, hv, _⟩ <;> omega

/-- Polynomial-time computability of `List.range` with binary natural outputs. -/
theorem computableInPolyTime_range_bin {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => List.range (m a)) enc (encList encNat) := by
  have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
    (ComputableInPolyTime.unary_range' hm)
  simpa only [Function.comp_def, List.map_id'] using h

/-- `satCliqueGraph` is computable in polynomial time. -/
theorem computableInPolyTime_satCliqueGraph :
    ComputableInPolyTime satCliqueGraph encCNF encGraph := by
  have hn : ComputableInPolyTime (CNF.numVars (V := ℕ)) encCNF encUnary :=
    SAT.computableInPolyTime_numVars
  have hs : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have h3n : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars) encCNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars + φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add' h3n hs
  have hverts :
      ComputableInPolyTime (fun φ : CNF ℕ => List.range (3 * φ.numVars + φ.length))
        encCNF (encList encNat) :=
    computableInPolyTime_range_bin hN
  have hedges : ComputableInPolyTime satCliqueEdges encCNF (encList (encPair encNat encNat)) := by
    unfold satCliqueEdges
    have h_varPairs :
        ComputableInPolyTime
          (fun φ : CNF ℕ =>
            (List.range φ.numVars).flatMap fun i =>
              ((List.range φ.numVars).filter fun j => decide (i ≠ j)).flatMap fun j =>
                (List.range 3).flatMap fun a =>
                  (List.range 3).map fun b => (3 * i + a, 3 * j + b))
          encCNF (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) ?_
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.unary_range' (hn.comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.decide_ne
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))) ?_
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
      have hi : ComputableInPolyTime
          (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
          (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hj : ComputableInPolyTime
          (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
          (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have ha : ComputableInPolyTime
          (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
          (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hb : ComputableInPolyTime
          (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2)
          (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
          encUnary :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi) ha)).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hj) hb))
    have h_clausePairs :
        ComputableInPolyTime
          (fun φ : CNF ℕ =>
            (List.range φ.length).flatMap fun j₁ =>
              ((List.range φ.length).filter fun j₂ => decide (j₁ ≠ j₂)).map fun j₂ =>
                (3 * φ.numVars + j₁, 3 * φ.numVars + j₂))
          encCNF (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hs) ?_
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.unary_range' (hs.comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.decide_ne
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))) ?_
      have h3n' : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 3 * p.1.1.numVars)
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
        h3n.comp ((ComputableInPolyTime.fst encCNF encUnary).comp
          (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
      have hj1 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2)
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd encCNF encUnary).comp
          (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)
      have hj2 := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
      exact (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' h3n' hj1)).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' h3n' hj2))
    have h_ph :
        ComputableInPolyTime
          (fun φ : CNF ℕ =>
            (List.range φ.numVars).flatMap fun i =>
              (List.range φ.length).map fun j => (3 * i + 2, 3 * φ.numVars + j))
          encCNF (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) ?_
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.unary_range' (hs.comp (ComputableInPolyTime.fst _ _))) ?_
      have h3n' : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 3 * p.1.1.numVars)
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
        h3n.comp ((ComputableInPolyTime.fst encCNF encUnary).comp
          (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary))
      have hi : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2)
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd encCNF encUnary).comp
          (ComputableInPolyTime.fst (encPair encCNF encUnary) encUnary)
      have hj := ComputableInPolyTime.snd (encPair encCNF encUnary) encUnary
      exact (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi)
            (ComputableInPolyTime.const 2))).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' h3n' hj))
    have h_lit : ∀ pol : Bool,
        ComputableInPolyTime
          (fun φ : CNF ℕ =>
            φ.distinctVars.zipIdx.flatMap fun vi =>
              (φ.zipIdx.filter fun cj => !cj.1.contains (vi.1, pol)).map fun cj =>
                (3 * vi.2 + (if pol then 0 else 1), 3 * φ.numVars + cj.2))
          encCNF (encList (encPair encNat encNat)) := by
      intro pol
      have hdv : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.zipIdx)
          encCNF (encList (encPair encNat encUnary)) :=
        (ComputableInPolyTime.zipIdx encNat).comp SAT.computableInPolyTime_distinctVars
      have hφz : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) => p.1.zipIdx)
          (encPair encCNF (encPair encNat encUnary))
          (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
        (ComputableInPolyTime.zipIdx _).comp (ComputableInPolyTime.fst _ _)
      refine ComputableInPolyTime.flatMapWithInput hdv ?_
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.filterWithInput hφz ?_) ?_
      · have hcl : ComputableInPolyTime
            (fun q : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => q.2.1)
            (encPair (encPair encCNF (encPair encNat encUnary))
              (encPair (encList (encPair encNat encBool)) encUnary))
            (encList (encPair encNat encBool)) :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
        have hlit : ComputableInPolyTime
            (fun q : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => (q.1.2.1, pol))
            (encPair (encPair encCNF (encPair encNat encUnary))
              (encPair (encList (encPair encNat encBool)) encUnary))
            (encPair encNat encBool) :=
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.const pol)
        exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.contains hcl hlit)
      · have h3n' : ComputableInPolyTime
            (fun q : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => 3 * q.1.1.numVars)
            (encPair (encPair encCNF (encPair encNat encUnary))
              (encPair (encList (encPair encNat encBool)) encUnary)) encUnary :=
          h3n.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        have hvi : ComputableInPolyTime
            (fun q : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => q.1.2.2)
            (encPair (encPair encCNF (encPair encNat encUnary))
              (encPair (encList (encPair encNat encBool)) encUnary)) encUnary :=
          (ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        have hcj : ComputableInPolyTime
            (fun q : (CNF ℕ × (ℕ × ℕ)) × (Clause ℕ × ℕ) => q.2.2)
            (encPair (encPair encCNF (encPair encNat encUnary))
              (encPair (encList (encPair encNat encBool)) encUnary)) encUnary :=
          (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
        exact (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hvi)
              (ComputableInPolyTime.const (if pol then 0 else 1)))).prod
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' h3n' hcj))
    have h_pos := h_lit true
    simp only [↓reduceIte, add_zero] at h_pos
    have h_neg := h_lit false
    simp only [Bool.false_eq_true, ↓reduceIte] at h_neg
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' h_varPairs h_clausePairs) h_ph) h_pos) h_neg
  exact computableInPolyTime_of_enc_eq (hverts.prod hedges) fun _ => rfl

/-- Sum of even-indexed entries of a binary-encoded list of natural numbers is polytime. -/
theorem computableInPolyTime_evenSum :
    ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        ((p.2.zipIdx.filter fun q => decide (q.2 % 2 = 0)).map Prod.fst).sum)
      (encPair encCNF (encList encNat)) encNat := by
  refine ComputableInPolyTime.binary_sum.comp ?_
  have hzip : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.2.zipIdx)
      (encPair encCNF (encList encNat)) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.snd _ _)
  have hfilt : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ => p.2.zipIdx.filter fun q => decide (q.2 % 2 = 0))
      (encPair encCNF (encList encNat)) (encList (encPair encNat encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hq2 : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) => q.2.2)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hmod := ComputableInPolyTime.unary_mod' hq2 (ComputableInPolyTime.const 2)
    have hbeq := ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 0)
    have hfun : (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) => (q.2.2 % 2 == 0)) =
        (fun q => decide (q.2.2 % 2 = 0)) := funext fun q => by
      cases h : (q.2.2 % 2 == 0) <;> simp_all [beq_iff_eq]
    rwa [hfun] at hbeq
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encUnary)).comp hfilt

/-- Sum of odd-indexed entries of a binary-encoded list of natural numbers is polytime. -/
theorem computableInPolyTime_oddSum :
    ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        ((p.2.zipIdx.filter fun q => decide (q.2 % 2 ≠ 0)).map Prod.fst).sum)
      (encPair encCNF (encList encNat)) encNat := by
  refine ComputableInPolyTime.binary_sum.comp ?_
  have hzip : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.2.zipIdx)
      (encPair encCNF (encList encNat)) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.snd _ _)
  have hfilt : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ => p.2.zipIdx.filter fun q => decide (q.2 % 2 ≠ 0))
      (encPair encCNF (encList encNat)) (encList (encPair encNat encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hq2 : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) => q.2.2)
        (encPair (encPair encCNF (encList encNat)) (encPair encNat encUnary)) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hmod := ComputableInPolyTime.unary_mod' hq2 (ComputableInPolyTime.const 2)
    have hbeq := ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 0)
    have hfun : (fun q : (CNF ℕ × List ℕ) × (ℕ × ℕ) => (q.2.2 % 2 == 0)) =
        (fun q => decide (q.2.2 % 2 = 0)) := funext fun q => by
      cases h : (q.2.2 % 2 == 0) <;> simp_all [beq_iff_eq]
    rw [hfun] at hbeq
    exact ComputableInPolyTime.decide_not hbeq
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encUnary)).comp hfilt

/-- Checking whether `φ.numVars` is even is computable in polynomial time. -/
theorem computableInPolyTime_numVarsEven :
    ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.1.numVars % 2 == 0)
      (encPair encCNF (encList encNat)) encBool := by
  have hn : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.1.numVars)
      (encPair encCNF (encList encNat)) encUnary :=
    SAT.computableInPolyTime_numVars.comp (ComputableInPolyTime.fst _ _)
  have hmod := ComputableInPolyTime.unary_mod' hn (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 0)

/-- Alternating-sum recovery of `SharpSAT φ` from the list of Betti numbers `[β_0, …, β_{N-1}]`. -/
private def combineBettiToSharpSAT (p : CNF ℕ × List ℕ) : ℕ :=
  let evenSum := ((p.2.zipIdx.filter fun q => decide (q.2 % 2 = 0)).map Prod.fst).sum
  let oddSum := ((p.2.zipIdx.filter fun q => decide (q.2 % 2 ≠ 0)).map Prod.fst).sum
  if p.1.numVars % 2 == 0 then (1 + oddSum) - evenSum else evenSum - (1 + oddSum)

private theorem computableInPolyTime_combineBettiToSharpSAT :
    ComputableInPolyTime combineBettiToSharpSAT (encPair encCNF (encList encNat)) encNat := by
  unfold combineBettiToSharpSAT
  exact ComputableInPolyTime.ite computableInPolyTime_numVarsEven
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
        computableInPolyTime_oddSum)
      computableInPolyTime_evenSum)
    (ComputableInPolyTime.binary_sub' computableInPolyTime_evenSum
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
        computableInPolyTime_oddSum))

/-- Alternating integer sum of a list equals `(evenSum : ℤ) - (oddSum : ℤ)`. -/
theorem alternating_sum_eq_even_sub_odd (N : ℕ) (f : ℕ → ℕ) :
    let l := (List.range N).map f
    (((l.zipIdx.filter fun q => decide (q.2 % 2 = 0)).map Prod.fst).sum : ℤ) -
        (((l.zipIdx.filter fun q => decide (q.2 % 2 ≠ 0)).map Prod.fst).sum : ℤ) =
      ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (f k : ℤ) := by
  dsimp only
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append,
      List.length_map, List.length_range, zero_add, List.zipIdx_cons, List.zipIdx_nil,
      List.filter_append, List.filter_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, Nat.cast_add, Nat.cast_add, Finset.sum_range_succ]
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
    · have hpow : (-1 : ℤ) ^ N = 1 := by
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        rw [pow_mul, neg_one_sq, one_pow]
      have hf1 : ([(f N, N)].filter fun q => decide (q.2 % 2 = 0)) = [(f N, N)] := by
        simp [h0]
      have hf2 : ([(f N, N)].filter fun q => decide (q.2 % 2 ≠ 0)) = [] := by
        simp [h0]
      rw [hf1, hf2, hpow]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_zero, one_mul]
      omega
    · have hpow : (-1 : ℤ) ^ N = -1 := by
        rw [show N = 2 * (N / 2) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
      have hf1 : ([(f N, N)].filter fun q => decide (q.2 % 2 = 0)) = [] := by
        simp [h1]
      have hf2 : ([(f N, N)].filter fun q => decide (q.2 % 2 ≠ 0)) = [(f N, N)] := by
        simp [h1]
      rw [hf1, hf2, hpow]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_zero]
      omega

/-- Bit-length bound for `bettiProblem`: for any graph `G` on `N` distinct vertices and any `k`,
`(bettiProblem (G, k)).size ≤ N + 1`. -/
theorem size_bettiProblem_le (G : Graph) (k : ℕ) :
    (bettiProblem (G, k)).size ≤ Fintype.card {v // v ∈ G.vertices} + 1 := by
  set N := Fintype.card {v // v ∈ G.vertices}
  have h1 : bettiProblem (G, k) ≤ Nat.choose N (k + 1) :=
    (simplicialBettiNumber_le_simplexCount (cliqueComplex G.induced) ℂ k).trans
      (simplexCount_le_choose _ k)
  have h2 : Nat.choose N (k + 1) ≤ 2 ^ N := by
    calc Nat.choose N (k + 1)
        ≤ ∑ i ∈ Finset.range (N + 1), Nat.choose N i := by
          by_cases hk : k + 1 ≤ N
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ N := Nat.sum_range_choose N
  have hlt : bettiProblem (G, k) < 2 ^ (N + 1) :=
    lt_of_le_of_lt (h1.trans h2) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))
  exact Nat.size_le.mpr hlt

/-- **Theorem 1(a)** (`main.tex:339`): exact Betti number computation (`Betti`) is `#P`-hard under
polynomial-time counting Turing reductions. -/
theorem betti_countingTuringHard :
    CountingTuringHard encBettiInstance bettiProblem := by
  refine CookLevin.SharpSAT_sharpPHard.trans_countingTuring ?_
  let queries : CNF ℕ → List BettiInstance := fun φ =>
    (List.range (3 * φ.numVars + φ.length)).map fun k => (satCliqueGraph φ, k)
  let bound : CNF ℕ → ℕ := fun φ => 3 * φ.numVars + φ.length + 1
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.numVars + φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
        SAT.computableInPolyTime_numVars)
      (SAT.computableInPolyTime_length ComputableInPolyTime.id')
  have hqueries : ComputableInPolyTime queries encCNF (encList encBettiInstance) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hN) ?_
    exact (computableInPolyTime_satCliqueGraph.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hbound : ComputableInPolyTime bound encCNF encUnary :=
    ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)
  refine PolyTimeOracleProgram.of_batchNatBits queries bound combineBettiToSharpSAT
    hqueries hbound computableInPolyTime_combineBettiToSharpSAT ?_ ?_
  · intro φ b hb
    simp only [queries, List.mem_map, List.mem_range] at hb
    obtain ⟨k, _, rfl⟩ := hb
    have hsz := size_bettiProblem_le (satCliqueGraph φ) k
    rwa [card_vertices_satCliqueGraph] at hsz
  · intro φ
    have hmap : (queries φ).map bettiProblem =
        (List.range (3 * φ.numVars + φ.length)).map
          fun k => bettiProblem (satCliqueGraph φ, k) := by
      simp [queries, List.map_map]
    rw [combineBettiToSharpSAT, hmap]
    have halt := alternating_sum_eq_even_sub_odd (3 * φ.numVars + φ.length)
      (fun k => bettiProblem (satCliqueGraph φ, k))
    have hep := euler_poincare (cliqueComplex (satCliqueGraph φ).induced) ℂ
    rw [card_vertices_satCliqueGraph, eulerChar_satCliqueGraph] at hep
    change (1 - (-1 : ℤ) ^ φ.numVars * (SharpSAT φ : ℤ)) =
      ∑ k ∈ Finset.range (3 * φ.numVars + φ.length),
        (-1 : ℤ) ^ k * (bettiProblem (satCliqueGraph φ, k) : ℤ) at hep
    rw [← hep] at halt
    rcases Nat.mod_two_eq_zero_or_one φ.numVars with h0 | h1
    · have hpow : (-1 : ℤ) ^ φ.numVars = 1 := by
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
        rw [hm, pow_mul, neg_one_sq, one_pow]
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [hpow, one_mul] at halt
      omega
    · have hpow : (-1 : ℤ) ^ φ.numVars = -1 := by
        rw [show φ.numVars = 2 * (φ.numVars / 2) + 1 by omega, pow_succ, pow_mul,
          neg_one_sq, one_pow]
        ring
      simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [hpow] at halt
      omega

end Papers.arxiv_2209_14286
