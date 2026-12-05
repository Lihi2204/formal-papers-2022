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
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2209_14286.BettiHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# NP-Hardness of Homology and Co-Chordal Homology (Section 4, Theorem 2(a))

Formalizes **Theorem 2(a)** of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum
Algorithms for Topological Data Analysis* (`arXiv:2209.14286`, `main.tex:189-191,424-429`): the
decision problem **Homology** (`β_k(Cl(G); ℂ) > 0`) is NP-hard, even when restricted to co-chordal
graphs (`Gᶜ.IsChordal`, Adamaszek–Stacho 2016), proved unconditionally under standard Lean axioms.

Given an **Independent Set** instance `(H, m)` on `n = |H.distinctVertices|` vertices (`n ≥ 2`,
`1 ≤ m ≤ n`, vertex-cover size `r = n - m`), we construct a `(7n + |E(H)|)`-vertex chordal graph
`F` consisting of a clique `C` of edge vertices `7n + j` together with `n` 7-vertex parity-split
gadgets `{ℓ_i, a_i, a'_i, b_i, b'_i, s_i, w_i}` (`7i + 0..6`):
* Triangles `{ℓ_i, s_i, w_i}`, `{a_i, a'_i, s_i}`, `{b_i, b'_i, s_i}`;
* Cross edges `w_i ~ c_j` whenever vertex `i` is an endpoint of edge `e_j`.

The identity ordering on `Fin (7n + |E|)` is a perfect elimination ordering of `F` (so `F` is
chordal and `G = Fᶜ` is co-chordal). Iterated simplicial elimination on `ℓ_i` yields the exact
identity `β_{n + 2r - 1}(Cl(Fᶜ); ℂ) = #{vertex covers S of H of size r}`, hence
`β_{n + 2r - 1}(Cl(Fᶜ); ℂ) > 0 ↔ (H, m) ∈ IndependentSet`.

## Main definitions

* `Papers.arxiv_2209_14286.HomologyInstance`, `Papers.arxiv_2209_14286.encHomologyInstance`,
  `Papers.arxiv_2209_14286.homologyProblem`.
* `Papers.arxiv_2209_14286.CoChordalHomologyInstance`,
  `Papers.arxiv_2209_14286.encCoChordalHomologyInstance`,
  `Papers.arxiv_2209_14286.coChordalHomologyProblem`.
* `Papers.arxiv_2209_14286.coChordalGadgetGraph`,
  `Papers.arxiv_2209_14286.indepSetToCoChordal`.

## Main results

* `Papers.arxiv_2209_14286.isChordal_coChordalGadgetGraph_compl`: the gadget complement is
  chordal.
* `Papers.arxiv_2209_14286.coChordalHomology_npHard`: **Homology** restricted to co-chordal
  graphs is NP-hard (`main.tex:429`).
* `Papers.arxiv_2209_14286.homology_npHard`: **Theorem 2(a)** (`main.tex:190,425`).
-/

public section

namespace Papers.arxiv_2209_14286

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Problem definitions (`main.tex:419-429`) -/

/-- An instance `(G, k)` of the decision problem **Homology** (`main.tex:419`). -/
abbrev HomologyInstance := BettiInstance

/-- Binary encoding of `HomologyInstance`. -/
abbrev encHomologyInstance : HomologyInstance ↪ List Bool :=
  encBettiInstance

/-- The decision problem **Homology**: `(G, k) ∈ homologyProblem ↔ β_k(Cl(G); ℂ) > 0`
(`main.tex:420`). -/
@[expose] def homologyProblem : Set HomologyInstance :=
  {x | 0 < bettiProblem x}

/-- Instances of **Homology** whose underlying graph is co-chordal (`Gᶜ` is chordal,
`main.tex:429`). -/
abbrev CoChordalHomologyInstance :=
  {x : HomologyInstance // x.1.inducedᶜ.IsChordal}

/-- Binary encoding of `CoChordalHomologyInstance` inherited from `encHomologyInstance`. -/
@[expose] def encCoChordalHomologyInstance : CoChordalHomologyInstance ↪ List Bool :=
  ⟨fun x => encHomologyInstance x.1, fun _ _ h => Subtype.ext (encHomologyInstance.injective h)⟩

/-- **Homology** restricted to co-chordal graphs (`main.tex:429`). -/
@[expose] def coChordalHomologyProblem : Set CoChordalHomologyInstance :=
  {x | x.1 ∈ homologyProblem}

/-! ### Constant YES (`C_4`) and NO (`K_1`) co-chordal instances -/

/-- The 4-cycle `C_4` on vertices `0, 1, 2, 3`, whose complement `2 K_2` is chordal and whose
clique complex has `β_1(Cl(C_4); ℂ) = 1 > 0`. -/
@[expose] def c4Graph : Graph :=
  ⟨List.range 4, [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 0), (0, 3)]⟩

/-- The single-vertex graph `K_1`, whose complement is chordal and whose clique complex has
`β_1(Cl(K_1); ℂ) = 0`. -/
@[expose] def k1Graph : Graph :=
  ⟨[0], []⟩

/-- `c4Graph` is co-chordal (`c4Graph.inducedᶜ ≃ 2 K_2` has identity PEO). -/
theorem isChordal_c4Graph_compl : c4Graph.inducedᶜ.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  have hcard : Fintype.card {v // v ∈ c4Graph.vertices} = 4 := by
    rw [Graph.card_vertexSubtype, c4Graph]
    decide
  let σ : Fin (Fintype.card {v // v ∈ c4Graph.vertices}) ≃ {v // v ∈ c4Graph.vertices} :=
    { toFun := fun i => ⟨i.1, List.mem_range.mpr (by omega)⟩
      invFun := fun v => ⟨v.1, by have := List.mem_range.mp v.2; omega⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun v => Subtype.ext rfl }
  refine ⟨σ, ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk hadj1 hadj2
  have hdec : ∀ a b : Fin 4,
      c4Graph.inducedᶜ.Adj ⟨a.1, List.mem_range.mpr a.2⟩ ⟨b.1, List.mem_range.mpr b.2⟩ ↔
        (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) ∨
        (a.1 = 1 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 1) := by
    intro a b
    rw [SimpleGraph.compl_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
    fin_cases a <;> fin_cases b <;> decide
  have h1 := (hdec ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).mp hadj1
  have h2 := (hdec ⟨i.1, by omega⟩ ⟨k.1, by omega⟩).mp hadj2
  dsimp only at h1 h2
  have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  rcases h1 with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;>
    rcases h2 with ⟨hi2, hk2⟩ | ⟨hi2, hk2⟩ | ⟨hi2, hk2⟩ | ⟨hi2, hk2⟩ <;> omega

/-- `k1Graph` is co-chordal (`k1Graph.inducedᶜ` on 1 vertex is vacuously chordal). -/
theorem isChordal_k1Graph_compl : k1Graph.inducedᶜ.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  have hcard : Fintype.card {v // v ∈ k1Graph.vertices} = 1 := by
    rw [Graph.card_vertexSubtype, k1Graph]; decide
  let σ : Fin (Fintype.card {v // v ∈ k1Graph.vertices}) ≃ {v // v ∈ k1Graph.vertices} :=
    { toFun := fun _ => ⟨0, by simp [k1Graph]⟩
      invFun := fun _ => ⟨0, by omega⟩
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun v => Subtype.ext (List.mem_singleton.mp v.2).symm }
  refine ⟨σ, ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik _ _ _
  omega

/-- `β_1(Cl(c4Graph); ℂ) = 1`. -/
theorem bettiProblem_c4Graph_one : bettiProblem (c4Graph, 1) = 1 := by
  classical
  rw [bettiProblem_eq]
  let F : SimpleGraph (Fin 4) :=
    { Adj := fun a b => (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) ∨
        (a.1 = 1 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 1)
      symm := ⟨by intro a b h; omega⟩
      loopless := ⟨by intro a h; omega⟩ }
  let e : c4Graph.induced ≃g Fᶜ :=
    { toFun := fun v => ⟨v.1, List.mem_range.mp v.2⟩
      invFun := fun i => ⟨i.1, List.mem_range.mpr i.2⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun i => Fin.ext rfl
      map_rel_iff' := by
        intro u v
        have h1 : ∀ a b : Fin 4,
            c4Graph.induced.Adj ⟨a.1, List.mem_range.mpr a.2⟩ ⟨b.1, List.mem_range.mpr b.2⟩ ↔
              Fᶜ.Adj a b := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp [c4Graph, F, Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact (h1 ⟨u.1, List.mem_range.mp u.2⟩ ⟨v.1, List.mem_range.mp v.2⟩).symm }
  rw [simplicialBettiNumber_congr_iso e ℂ 1,
    ← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber (cliqueComplex Fᶜ) ℂ 0]
  have hEqC : (cliqueComplex Fᶜ).toPreAbstractSimplicialComplex = indepOn F Finset.univ := by
    refine SetLike.ext fun s => ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff,
      mem_indepOn_iff]
    simp only [Finset.mem_univ, implies_true, true_and, SimpleGraph.isClique_iff,
      SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, SimpleGraph.compl_adj, ne_eq]
    refine and_congr_right fun _ =>
      ⟨fun h x hx y hy hxy => (h hx hy hxy).2, fun h x hx y hy hxy => ⟨hxy, h hx hy hxy⟩⟩
  rw [hEqC]
  have hstep1 := reducedBettiNumber_indepOn_of_simplicial F Finset.univ (v := (0 : Fin 4))
    (Finset.mem_univ _) (by
      intro x _ y _ hx hy hne
      dsimp [F] at hx hy
      exact (hne (Fin.ext (by omega))).elim) ℂ 1
  have hfilt1 : (Finset.univ : Finset (Fin 4)).filter (fun u => F.Adj 0 u) = {2} := by
    ext u; fin_cases u <;> simp [F]
  rw [hfilt1, Finset.sum_singleton] at hstep1
  have hrem1 : (Finset.univ : Finset (Fin 4)).filter
      (fun x => x ≠ 0 ∧ ¬F.Adj 0 x ∧ x ≠ 2 ∧ ¬F.Adj 2 x) = {1, 3} := by
    ext x; fin_cases x <;> simp [F]
  rw [hrem1] at hstep1
  have hstep2 := reducedBettiNumber_indepOn_of_simplicial F ({1, 3} : Finset (Fin 4))
    (v := (1 : Fin 4)) (by simp) (by
      intro x hx y hy hx' hy' hne
      dsimp [F] at hx' hy'
      exact (hne (Fin.ext (by omega))).elim) ℂ 0
  have hfilt2 : ({1, 3} : Finset (Fin 4)).filter (fun u => F.Adj 1 u) = {3} := by
    ext u; fin_cases u <;> simp [F]
  rw [hfilt2, Finset.sum_singleton] at hstep2
  have hrem2 : ({1, 3} : Finset (Fin 4)).filter
      (fun x => x ≠ 1 ∧ ¬F.Adj 1 x ∧ x ≠ 3 ∧ ¬F.Adj 3 x) = ∅ := by
    ext x; fin_cases x <;> simp [F]
  rw [hrem2] at hstep2
  have hbot : indepOn F (∅ : Finset (Fin 4)) = ⊥ := by
    refine SetLike.ext fun s => ?_
    rw [mem_indepOn_iff]
    constructor
    · rintro ⟨⟨v, hv⟩, hsub, _⟩; exact (Finset.notMem_empty v (hsub v hv)).elim
    · exact False.elim
  rw [hstep1, hstep2, hbot, reducedBettiNumber_bot_zero]

/-- `β_1(Cl(k1Graph); ℂ) = 0`. -/
theorem bettiProblem_k1Graph_one : bettiProblem (k1Graph, 1) = 0 := by
  rw [bettiProblem_eq]
  refine simplicialBettiNumber_eq_zero_of_card_le _ ℂ ?_
  rw [Graph.card_vertexSubtype, k1Graph]
  decide

/-! ### 7-Vertex Parity-Split Chordal Gadget (`main.tex:429`) -/

/-- The 18 ordered intra-gadget edges of the 7-vertex chordal gadget on residues `0..6`:
triangles `{0, 5, 6}`, `{1, 2, 5}`, `{3, 4, 5}`. -/
@[expose] def gadgetTriEdges : List (ℕ × ℕ) :=
  [(0, 5), (5, 0), (0, 6), (6, 0), (5, 6), (6, 5),
   (1, 2), (2, 1), (1, 5), (5, 1), (2, 5), (5, 2),
   (3, 4), (4, 3), (3, 5), (5, 3), (4, 5), (5, 4)]

/-- Ordered list of undirected edges `(a, b)` (`a < b < n`) of `H` indexed by `H.distinctVertices`.
-/
def indexedEdges (H : Graph) : List (ℕ × ℕ) :=
  let vs := H.distinctVertices.zipIdx
  vs.flatMap fun ui =>
    (vs.filter fun vj => decide (ui.2 < vj.2) && H.adjBool ui.1 vj.1).map fun vj => (ui.2, vj.2)

/-- The abstract `(7n + |E|)`-vertex chordal gadget graph `F(n, E)`. -/
def chordalGadgetSimpleGraph (n : ℕ) (E : List (ℕ × ℕ)) :
    SimpleGraph (Fin (7 * n + E.length)) where
  Adj u v :=
    u ≠ v ∧
    ((u.1 < 7 * n ∧ v.1 < 7 * n ∧ u.1 / 7 = v.1 / 7 ∧ (u.1 % 7, v.1 % 7) ∈ gadgetTriEdges) ∨
     (7 * n ≤ u.1 ∧ 7 * n ≤ v.1) ∨
     (u.1 < 7 * n ∧ 7 * n ≤ v.1 ∧ u.1 % 7 = 6 ∧
       ∃ h : v.1 - 7 * n < E.length, E[v.1 - 7 * n].1 = u.1 / 7 ∨ E[v.1 - 7 * n].2 = u.1 / 7) ∨
     (7 * n ≤ u.1 ∧ v.1 < 7 * n ∧ v.1 % 7 = 6 ∧
       ∃ h : u.1 - 7 * n < E.length, E[u.1 - 7 * n].1 = v.1 / 7 ∨ E[u.1 - 7 * n].2 = v.1 / 7))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv, hdiv, htri⟩ | ⟨hu, hv⟩ | ⟨hu, hv, hm, hj, hor⟩ | ⟨hu, hv, hm, hj, hor⟩
    · left
      refine ⟨hv, hu, hdiv.symm, ?_⟩
      have hsym : ∀ a b : ℕ, (a, b) ∈ gadgetTriEdges → (b, a) ∈ gadgetTriEdges := by
        intro a b hab
        simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hab ⊢
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> simp
      exact hsym _ _ htri
    · right; left; exact ⟨hv, hu⟩
    · right; right; right; exact ⟨hv, hu, hm, hj, hor⟩
    · right; right; left; exact ⟨hv, hu, hm, hj, hor⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- `chordalGadgetSimpleGraph n E` is chordal: the identity ordering `Equiv.refl` is a perfect
elimination ordering! -/
theorem isChordal_chordalGadgetSimpleGraph (n : ℕ) (E : List (ℕ × ℕ)) :
    (chordalGadgetSimpleGraph n E).IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  let σ : Fin (Fintype.card (Fin (7 * n + E.length))) ≃ Fin (7 * n + E.length) :=
    { toFun := fun i =>
        ⟨i.1, by have h := i.2; have h2 := Fintype.card_fin (7 * n + E.length); omega⟩
      invFun := fun i => ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  refine ⟨σ, ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk ⟨_, h1⟩ ⟨_, h2⟩
  refine ⟨fun h => hjk (σ.injective h), ?_⟩
  have hlt1 : (σ i).1 < (σ j).1 := hij
  have hlt2 : (σ i).1 < (σ k).1 := hik
  have hne : (σ j).1 ≠ (σ k).1 := fun h => hjk (Fin.ext h)
  have htri_peo : ∀ a b c : Fin 7, a.1 < b.1 → a.1 < c.1 → b.1 ≠ c.1 →
      (a.1, b.1) ∈ gadgetTriEdges → (a.1, c.1) ∈ gadgetTriEdges →
        (b.1, c.1) ∈ gadgetTriEdges := by decide
  by_cases hi : (σ i).1 < 7 * n
  · rcases h1 with ⟨_, hj, hdiv1, htri1⟩ | ⟨hge, _⟩ | ⟨_, hj, hm1, _, _⟩ | ⟨hge, _⟩
    · rcases h2 with ⟨_, hk, hdiv2, htri2⟩ | ⟨hge, _⟩ | ⟨_, hk, hm2, _, _⟩ | ⟨hge, _⟩
      · left
        refine ⟨hj, hk, hdiv1.symm.trans hdiv2, ?_⟩
        exact htri_peo ⟨(σ i).1 % 7, by omega⟩ ⟨(σ j).1 % 7, by omega⟩ ⟨(σ k).1 % 7, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) htri1 htri2
      · omega
      · omega
      · omega
    · omega
    · rcases h2 with ⟨_, hk, hdiv2, _⟩ | ⟨hge, _⟩ | ⟨_, hk, _, _, _⟩ | ⟨hge, _⟩
      · omega
      · omega
      · right; left; exact ⟨hj, hk⟩
      · omega
    · omega
  · right; left; exact ⟨by omega, by omega⟩

/-- Subset of `Fin (7n + |E|)` consisting of the first `m` gadgets (`< 7m`) plus `T ⊆ C`. -/
private def gadgetSet {n : ℕ} {E : List (ℕ × ℕ)} (m : ℕ)
    (T : Finset (Fin (7 * n + E.length))) : Finset (Fin (7 * n + E.length)) :=
  (Finset.univ.filter fun x : Fin (7 * n + E.length) => x.1 < 7 * m) ∪ T

/-- One-step simplicial elimination on gadget `m` (`m < n`): eliminates `ℓ_m`, producing the `s_m`
branch (degree `d`) plus the `w_m` branch (degree `d - 2` if `2 ≤ d`, else `0`). -/
private theorem reducedBettiNumber_gadgetSet_succ {n : ℕ} {E : List (ℕ × ℕ)}
    [DecidableRel (chordalGadgetSimpleGraph n E).Adj]
    {m : ℕ} (hm : m < n) {T : Finset (Fin (7 * n + E.length))}
    (hT : ∀ c ∈ T, 7 * n ≤ c.1) (d : ℕ) :
    let F := chordalGadgetSimpleGraph n E
    let w : Fin (7 * n + E.length) := ⟨7 * m + 6, by omega⟩
    reducedBettiNumber (indepOn F (gadgetSet (m + 1) T)) ℂ (d + 1) =
      reducedBettiNumber (indepOn F (gadgetSet m T)) ℂ d +
        if 2 ≤ d then
          reducedBettiNumber (indepOn F (gadgetSet m (T.filter fun c => ¬F.Adj w c))) ℂ (d - 2)
        else 0 := by
  set F := chordalGadgetSimpleGraph n E
  let ℓ : Fin (7 * n + E.length) := ⟨7 * m, by omega⟩
  let a : Fin (7 * n + E.length) := ⟨7 * m + 1, by omega⟩
  let a' : Fin (7 * n + E.length) := ⟨7 * m + 2, by omega⟩
  let b : Fin (7 * n + E.length) := ⟨7 * m + 3, by omega⟩
  let b' : Fin (7 * n + E.length) := ⟨7 * m + 4, by omega⟩
  let s : Fin (7 * n + E.length) := ⟨7 * m + 5, by omega⟩
  let w : Fin (7 * n + E.length) := ⟨7 * m + 6, by omega⟩
  have hℓ_adj : ∀ x : Fin (7 * n + E.length), F.Adj ℓ x ↔ x = s ∨ x = w := by
    intro x
    simp only [F, chordalGadgetSimpleGraph, ℓ, s, w, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, hx, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, _, hm0, _⟩ | ⟨hge, _⟩⟩
      · simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, show 7 * m % 7 = 0 by omega] at htri
        rcases htri with ⟨_, h5⟩ | ⟨h0, _⟩ | ⟨_, h6⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      · omega
      · omega
      · omega
    · rintro (hx | hx)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show 7 * m % 7 = 0 by omega, show x.1 % 7 = 5 by omega]
        simp [gadgetTriEdges]
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show 7 * m % 7 = 0 by omega, show x.1 % 7 = 6 by omega]
        simp [gadgetTriEdges]
  have hs_adj : ∀ x : Fin (7 * n + E.length),
      F.Adj s x ↔ x = ℓ ∨ x = a ∨ x = a' ∨ x = b ∨ x = b' ∨ x = w := by
    intro x
    simp only [F, chordalGadgetSimpleGraph, ℓ, a, a', b, b', s, w, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, hx, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, _, hm0, _⟩ | ⟨hge, _⟩⟩
      · have : x.1 / 7 = m := by omega
        omega
      · omega
      · omega
      · omega
    · rintro (hx | hx | hx | hx | hx | hx)
      all_goals
        refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 5) % 7 = 5 by omega]
        have hrem : x.1 % 7 = 0 ∨ x.1 % 7 = 1 ∨ x.1 % 7 = 2 ∨ x.1 % 7 = 3 ∨
            x.1 % 7 = 4 ∨ x.1 % 7 = 6 := by omega
        rcases hrem with h | h | h | h | h | h <;> rw [h] <;> simp [gadgetTriEdges]
  have ha_adj : ∀ x : Fin (7 * n + E.length), F.Adj a x ↔ x = a' ∨ x = s := by
    intro x
    simp only [F, chordalGadgetSimpleGraph, a, a', s, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, hx, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, _, hm0, _⟩ | ⟨hge, _⟩⟩
      · simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, show (7 * m + 1) % 7 = 1 by omega] at htri
        rcases htri with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩ |
          ⟨h0, _⟩ | ⟨_, h5⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      · omega
      · omega
      · omega
    · rintro (hx | hx)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 1) % 7 = 1 by omega, show x.1 % 7 = 2 by omega]; simp [gadgetTriEdges]
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 1) % 7 = 1 by omega, show x.1 % 7 = 5 by omega]; simp [gadgetTriEdges]
  have ha'_adj : ∀ x : Fin (7 * n + E.length), F.Adj a' x ↔ x = a ∨ x = s := by
    intro x
    simp only [F, chordalGadgetSimpleGraph, a, a', s, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, hx, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, _, hm0, _⟩ | ⟨hge, _⟩⟩
      · simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, show (7 * m + 2) % 7 = 2 by omega] at htri
        rcases htri with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h5⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      · omega
      · omega
      · omega
    · rintro (hx | hx)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 2) % 7 = 2 by omega, show x.1 % 7 = 1 by omega]; simp [gadgetTriEdges]
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 2) % 7 = 2 by omega, show x.1 % 7 = 5 by omega]; simp [gadgetTriEdges]
  have hb_adj : ∀ x : Fin (7 * n + E.length), F.Adj b x ↔ x = b' ∨ x = s := by
    intro x
    simp only [F, chordalGadgetSimpleGraph, b, b', s, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, hx, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, _, hm0, _⟩ | ⟨hge, _⟩⟩
      · simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, show (7 * m + 3) % 7 = 3 by omega] at htri
        rcases htri with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h4⟩ | ⟨h0, _⟩ | ⟨_, h5⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      · omega
      · omega
      · omega
    · rintro (hx | hx)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 3) % 7 = 3 by omega, show x.1 % 7 = 4 by omega]; simp [gadgetTriEdges]
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 3) % 7 = 3 by omega, show x.1 % 7 = 5 by omega]; simp [gadgetTriEdges]
  have hb'_adj : ∀ x : Fin (7 * n + E.length), F.Adj b' x ↔ x = b ∨ x = s := by
    intro x
    simp only [F, chordalGadgetSimpleGraph, b, b', s, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, hx, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, _, hm0, _⟩ | ⟨hge, _⟩⟩
      · simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, show (7 * m + 4) % 7 = 4 by omega] at htri
        rcases htri with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h3⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨_, h5⟩ | ⟨h0, _⟩ <;> omega
      · omega
      · omega
      · omega
    · rintro (hx | hx)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 4) % 7 = 4 by omega, show x.1 % 7 = 3 by omega]; simp [gadgetTriEdges]
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 4) % 7 = 4 by omega, show x.1 % 7 = 5 by omega]; simp [gadgetTriEdges]
  have hw_adj_lt : ∀ x : Fin (7 * n + E.length), x.1 < 7 * n → (F.Adj w x ↔ x = ℓ ∨ x = s) := by
    intro x hx
    simp only [F, chordalGadgetSimpleGraph, ℓ, s, w, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, ⟨_, _, hdiv, htri⟩ | ⟨hge, _⟩ | ⟨_, hge, _⟩ | ⟨hge, _⟩⟩
      · simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, show (7 * m + 6) % 7 = 6 by omega] at htri
        rcases htri with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h5⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
          ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
      · omega
      · omega
      · omega
    · rintro (hx | hx)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 6) % 7 = 6 by omega, show x.1 % 7 = 0 by omega]; simp [gadgetTriEdges]
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, ?_⟩⟩
        rw [show (7 * m + 6) % 7 = 6 by omega, show x.1 % 7 = 5 by omega]; simp [gadgetTriEdges]
  -- Apply simplicial elimination at `ℓ`.
  have hstepℓ := reducedBettiNumber_indepOn_of_simplicial F (gadgetSet (m + 1) T) (v := ℓ)
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ℓ]; omega⟩))
    (by
      intro x _ y _ hx hy hne
      rcases (hℓ_adj x).mp hx with rfl | rfl <;> rcases (hℓ_adj y).mp hy with rfl | rfl
      · exact (hne rfl).elim
      · exact (hs_adj w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact ((hs_adj w).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).symm
      · exact (hne rfl).elim)
    ℂ d
  have hNℓ : (gadgetSet (m + 1) T).filter (fun u => F.Adj ℓ u) = {s, w} := by
    ext u
    simp only [Finset.mem_filter, hℓ_adj, Finset.mem_insert, Finset.mem_singleton,
      and_iff_right_iff_imp]
    rintro (rfl | rfl)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [s]; omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [w]; omega⟩)
  rw [hNℓ, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [s, w] at this; omega)]
    at hstepℓ
  -- Identify the `s` branch: `gadgetSet (m + 1) T \ (N[ℓ] ∪ N[s]) = gadgetSet m T`.
  have hSs : (gadgetSet (m + 1) T).filter
      (fun x => x ≠ ℓ ∧ ¬F.Adj ℓ x ∧ x ≠ s ∧ ¬F.Adj s x) = gadgetSet m T := by
    ext x
    simp only [gadgetSet, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      hℓ_adj, hs_adj, ne_eq, Fin.ext_iff, ℓ, a, a', b, b', s, w]
    constructor
    · rintro ⟨hxlt | hxT, h1, h2, h3, h4⟩
      · left; push Not at h2 h4; omega
      · right; exact hxT
    · rintro (hxlt | hxT)
      · refine ⟨Or.inl (by omega), by omega, by omega, by omega, by omega⟩
      · have hge := hT x hxT
        refine ⟨Or.inr hxT, by omega, by omega, by omega, by omega⟩
  -- Identify the `w` branch: `Sw = gadgetSet m T' ∪ {a, a', b, b'}`.
  set T' := T.filter fun c => ¬F.Adj w c
  let Sw : Finset (Fin (7 * n + E.length)) := gadgetSet m T' ∪ {a, a', b, b'}
  have hSw : (gadgetSet (m + 1) T).filter
      (fun x => x ≠ ℓ ∧ ¬F.Adj ℓ x ∧ x ≠ w ∧ ¬F.Adj w x) = Sw := by
    ext x
    simp only [Sw, T', gadgetSet, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hℓ_adj]
    constructor
    · rintro ⟨hxlt | hxT, h1, h2, h3, h4⟩
      · by_cases hx7m : x.1 < 7 * m
        · exact Or.inl (Or.inl hx7m)
        · right
          push Not at h2
          have h1' : x.1 ≠ 7 * m := fun h => h1 (Fin.ext h)
          have h2' : x.1 ≠ 7 * m + 5 := fun h => h2.1 (Fin.ext h)
          have h3' : x.1 ≠ 7 * m + 6 := fun h => h3 (Fin.ext h)
          rcases (show x.1 = 7 * m + 1 ∨ x.1 = 7 * m + 2 ∨ x.1 = 7 * m + 3 ∨
              x.1 = 7 * m + 4 by omega) with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      · exact Or.inl (Or.inr ⟨hxT, h4⟩)
    · rintro ((hxlt | ⟨hxT, h4⟩) | (rfl | rfl | rfl | rfl))
      · have hnw : ¬F.Adj w x := by
          rw [hw_adj_lt x (by omega)]
          simp [ℓ, s, Fin.ext_iff]; omega
        refine ⟨Or.inl (by omega), by intro h; have := congrArg Fin.val h; dsimp [ℓ] at this; omega,
          by simp [s, w, Fin.ext_iff]; omega,
          by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega, hnw⟩
      · have hge := hT x hxT
        refine ⟨Or.inr hxT, by intro h; have := congrArg Fin.val h; dsimp [ℓ] at this; omega,
          by simp [s, w, Fin.ext_iff]; omega,
          by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega, h4⟩
      all_goals
        refine ⟨Or.inl (by dsimp [a, a', b, b']; omega),
          by intro h; have := congrArg Fin.val h; dsimp [ℓ, a, a', b, b'] at this; omega,
          by simp [s, w, a, a', b, b', Fin.ext_iff],
          by intro h; have := congrArg Fin.val h; dsimp [w, a, a', b, b'] at this; omega, ?_⟩
        rw [hw_adj_lt _ (by dsimp [a, a', b, b']; omega)]
        simp [ℓ, s, a, a', b, b', Fin.ext_iff]
  rw [hSs, hSw] at hstepℓ
  dsimp only
  rw [hstepℓ]
  congr 1
  -- Reduce `Sw` by eliminating `a` and `b`!
  cases d with
  | zero =>
    simp only [show ¬(2 ≤ 0) by omega, ↓reduceIte]
    exact reducedBettiNumber_zero_of_singleton_mem (mem_indepOn_iff.mpr
      ⟨Finset.singleton_nonempty a, fun y hy => by
        rw [Finset.mem_singleton.mp hy]; exact Finset.mem_union_right _ (by simp),
        by simp [SimpleGraph.isIndepSet_iff]⟩) ℂ
  | succ d' =>
    have hstepa := reducedBettiNumber_indepOn_of_simplicial F Sw (v := a)
      (Finset.mem_union_right _ (by simp))
      (by
        intro x hx y hy hx' hy' hne
        have hns : s ∉ Sw := by
          simp only [Sw, gadgetSet, T', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨⟨by dsimp [s]; omega, fun h => by have := hT s h.1; dsimp [s] at this; omega⟩,
            by simp [s, a, a', b, b', Fin.ext_iff]⟩
        have hxa' : x = a' := ((ha_adj x).mp hx').resolve_right (fun h => hns (h ▸ hx))
        have hya' : y = a' := ((ha_adj y).mp hy').resolve_right (fun h => hns (h ▸ hy))
        exact (hne (hxa'.trans hya'.symm)).elim) ℂ d'
    have hNa : Sw.filter (fun u => F.Adj a u) = {a'} := by
      ext u
      simp only [Finset.mem_filter, ha_adj, Finset.mem_singleton]
      constructor
      · rintro ⟨huSw, rfl | rfl⟩
        · rfl
        · exfalso
          simp only [Sw, gadgetSet, T', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton] at huSw
          rcases huSw with (h | h) | h
          · dsimp [s] at h; omega
          · have := hT s h.1; dsimp [s] at this; omega
          · simp [s, a, a', b, b', Fin.ext_iff] at h
      · rintro rfl; exact ⟨Finset.mem_union_right _ (by simp), Or.inl rfl⟩
    let Sw1 : Finset (Fin (7 * n + E.length)) := gadgetSet m T' ∪ {b, b'}
    have hSw1 : Sw.filter (fun x => x ≠ a ∧ ¬F.Adj a x ∧ x ≠ a' ∧ ¬F.Adj a' x) = Sw1 := by
      ext x
      simp only [Sw, Sw1, gadgetSet, T', Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton, ha_adj, ha'_adj]
      constructor
      · rintro ⟨(h | (rfl | rfl | rfl | rfl)), h1, _, h3, _⟩
        · exact Or.inl h
        · exact (h1 rfl).elim
        · exact (h3 rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro ((hxlt | ⟨hxT, h4⟩) | (rfl | rfl))
        · refine ⟨Or.inl (Or.inl hxlt),
            by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega,
            by simp [a', s, Fin.ext_iff]; omega,
            by intro h; have := congrArg Fin.val h; dsimp [a'] at this; omega,
            by simp [a, s, Fin.ext_iff]; omega⟩
        · have hge := hT x hxT
          refine ⟨Or.inl (Or.inr ⟨hxT, h4⟩),
            by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega,
            by simp [a', s, Fin.ext_iff]; omega,
            by intro h; have := congrArg Fin.val h; dsimp [a'] at this; omega,
            by simp [a, s, Fin.ext_iff]; omega⟩
        all_goals
          refine ⟨Or.inr (by simp),
            by intro h; have := congrArg Fin.val h; dsimp [a, b, b'] at this; omega,
            by simp [a', s, b, b', Fin.ext_iff],
            by intro h; have := congrArg Fin.val h; dsimp [a', b, b'] at this; omega,
            by simp [a, s, b, b', Fin.ext_iff]⟩
    rw [hNa, Finset.sum_singleton, hSw1] at hstepa
    rw [hstepa]
    cases d' with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceIte]
      exact reducedBettiNumber_zero_of_singleton_mem (mem_indepOn_iff.mpr
        ⟨Finset.singleton_nonempty b, fun y hy => by
          rw [Finset.mem_singleton.mp hy]; exact Finset.mem_union_right _ (by simp),
          by simp [SimpleGraph.isIndepSet_iff]⟩) ℂ
    | succ d'' =>
      simp only [show 2 ≤ d'' + 1 + 1 by omega, ↓reduceIte, show d'' + 1 + 1 - 2 = d'' by omega]
      have hstepb := reducedBettiNumber_indepOn_of_simplicial F Sw1 (v := b)
        (Finset.mem_union_right _ (by simp))
        (by
          intro x hx y hy hx' hy' hne
          have hns : s ∉ Sw1 := by
            simp only [Sw1, gadgetSet, T', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨⟨by dsimp [s]; omega, fun h => by have := hT s h.1; dsimp [s] at this; omega⟩,
              by simp [s, b, b', Fin.ext_iff]⟩
          have hxb' : x = b' := ((hb_adj x).mp hx').resolve_right (fun h => hns (h ▸ hx))
          have hyb' : y = b' := ((hb_adj y).mp hy').resolve_right (fun h => hns (h ▸ hy))
          exact (hne (hxb'.trans hyb'.symm)).elim) ℂ d''
      have hNb : Sw1.filter (fun u => F.Adj b u) = {b'} := by
        ext u
        simp only [Finset.mem_filter, hb_adj, Finset.mem_singleton]
        constructor
        · rintro ⟨huSw, rfl | rfl⟩
          · rfl
          · exfalso
            simp only [Sw1, gadgetSet, T', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton] at huSw
            rcases huSw with (h | h) | h
            · dsimp [s] at h; omega
            · have := hT s h.1; dsimp [s] at this; omega
            · simp [s, b, b', Fin.ext_iff] at h
        · rintro rfl; exact ⟨Finset.mem_union_right _ (by simp), Or.inl rfl⟩
      have hSw2 : Sw1.filter (fun x => x ≠ b ∧ ¬F.Adj b x ∧ x ≠ b' ∧ ¬F.Adj b' x) =
          gadgetSet m T' := by
        ext x
        simp only [Sw1, gadgetSet, T', Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, hb_adj, hb'_adj]
        constructor
        · rintro ⟨h | (rfl | rfl), h1, _, h3, _⟩
          · exact h
          · exact (h1 rfl).elim
          · exact (h3 rfl).elim
        · rintro (hxlt | ⟨hxT, h4⟩)
          · refine ⟨Or.inl (Or.inl hxlt),
              by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega,
              by simp [b', s, Fin.ext_iff]; omega,
              by intro h; have := congrArg Fin.val h; dsimp [b'] at this; omega,
              by simp [b, s, Fin.ext_iff]; omega⟩
          · have hge := hT x hxT
            refine ⟨Or.inl (Or.inr ⟨hxT, h4⟩),
              by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega,
              by simp [b', s, Fin.ext_iff]; omega,
              by intro h; have := congrArg Fin.val h; dsimp [b'] at this; omega,
              by simp [b, s, Fin.ext_iff]; omega⟩
      rw [hNb, Finset.sum_singleton, hSw2] at hstepb
      convert hstepb using 2
      congr 1
      ext c
      simp [gadgetSet, T', F, w]

/-- Vanishing below degree `m`: for all `m ≤ n`, `T ⊆ C`, and `t < m`,
`reducedBettiNumber (indepOn F (gadgetSet m T)) ℂ t = 0`. -/
private theorem reducedBettiNumber_gadgetSet_eq_zero_of_lt {n : ℕ} {E : List (ℕ × ℕ)} :
    ∀ m ≤ n, ∀ (T : Finset (Fin (7 * n + E.length))), (∀ c ∈ T, 7 * n ≤ c.1) →
      ∀ t < m, reducedBettiNumber (indepOn (chordalGadgetSimpleGraph n E) (gadgetSet m T)) ℂ t =
        0 := by
  classical
  intro m
  induction m with
  | zero => intro _ _ _ t ht; omega
  | succ m ih =>
    intro hm T hT t ht
    cases t with
    | zero =>
      let v : Fin (7 * n + E.length) := ⟨7 * m, by omega⟩
      exact reducedBettiNumber_zero_of_singleton_mem (mem_indepOn_iff.mpr
        ⟨Finset.singleton_nonempty v, fun y hy => by
          rw [Finset.mem_singleton.mp hy]
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v]; omega⟩),
          by simp [SimpleGraph.isIndepSet_iff]⟩) ℂ
    | succ d =>
      rw [reducedBettiNumber_gadgetSet_succ (by omega) hT d]
      rw [ih (by omega) T hT d (by omega)]
      split_ifs with hd
      · rw [ih (by omega) _ (fun c hc => hT c (Finset.mem_filter.mp hc).1) (d - 2) (by omega)]
      · rfl

/-- Exact vertex-cover counting theorem for `chordalGadgetSimpleGraph n E`:
for every `m ≤ n`, `T ⊆ C`, and `r : ℕ`,
`reducedBettiNumber (indepOn F (gadgetSet m T)) ℂ (m + 2 * r)` equals the number of `r`-subsets
`S ⊆ Fin m` covering every `c ∈ T` via `w_i ~ c`. -/
private theorem reducedBettiNumber_gadgetSet_eq_card_covers {n : ℕ} {E : List (ℕ × ℕ)}
    [DecidableRel (chordalGadgetSimpleGraph n E).Adj] :
    ∀ (m : ℕ) (hm : m ≤ n) (T : Finset (Fin (7 * n + E.length))), (∀ c ∈ T, 7 * n ≤ c.1) →
      ∀ r : ℕ,
        reducedBettiNumber (indepOn (chordalGadgetSimpleGraph n E) (gadgetSet m T)) ℂ (m + 2 * r) =
          ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
            S.card = r ∧ ∀ c ∈ T, ∃ i ∈ S,
              (chordalGadgetSimpleGraph n E).Adj ⟨7 * i.1 + 6, by omega⟩ c).card := by
  let F := chordalGadgetSimpleGraph n E
  intro m
  induction m with
  | zero =>
    intro _ T hT r
    have hG0 : gadgetSet 0 T = T := by
      ext x; simp [gadgetSet]
    rw [hG0, zero_add]
    have hcl : F.IsClique (T : Set (Fin (7 * n + E.length))) := fun x hx y hy hxy =>
      ⟨hxy, Or.inr (Or.inl ⟨hT x hx, hT y hy⟩)⟩
    cases r with
    | zero =>
      rw [mul_zero, (reducedBettiNumber_indepOn_of_isClique hcl ℂ).1]
      by_cases hTe : T = ∅
      · subst hTe
        simp only [↓reduceIte, Finset.notMem_empty, false_implies, implies_true, and_true]
        have hEq : (Finset.univ : Finset (Finset (Fin 0))).filter (fun S => S.card = 0) = {∅} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              fun S _ => Finset.eq_empty_of_isEmpty S⟩
        rw [hEq, Finset.card_singleton]
      · simp only [hTe, ↓reduceIte]
        have hEq : ((Finset.univ : Finset (Finset (Fin 0))).filter fun S =>
            S.card = 0 ∧ ∀ c ∈ T, ∃ i ∈ S, F.Adj ⟨7 * i.1 + 6, by omega⟩ c) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, hcov⟩
          obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
          obtain ⟨i, _, _⟩ := hcov c hc
          exact i.elim0
        rw [hEq, Finset.card_empty]
    | succ r' =>
      rw [show 2 * (r' + 1) = (2 * r') + 2 by omega,
        (reducedBettiNumber_indepOn_of_isClique hcl ℂ).2 (2 * r')]
      have hEq : ((Finset.univ : Finset (Finset (Fin 0))).filter fun S =>
          S.card = r' + 1 ∧ ∀ c ∈ T, ∃ i ∈ S, F.Adj ⟨7 * i.1 + 6, by omega⟩ c) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hc, _⟩
        rw [Finset.eq_empty_of_isEmpty S] at hc
        simp at hc
      rw [hEq, Finset.card_empty]
  | succ m ih =>
    intro hm T hT r
    rw [show m + 1 + 2 * r = (m + 2 * r) + 1 by omega,
      reducedBettiNumber_gadgetSet_succ (by omega) hT (m + 2 * r)]
    rw [ih (by omega) T hT r]
    let CAll := (Finset.univ : Finset (Finset (Fin (m + 1)))).filter fun S =>
      S.card = r ∧ ∀ c ∈ T, ∃ i ∈ S, F.Adj ⟨7 * i.1 + 6, by omega⟩ c
    let CNo := CAll.filter fun S => Fin.last m ∉ S
    let CYes := CAll.filter fun S => Fin.last m ∈ S
    have hsplit : CAll.card = CNo.card + CYes.card := by
      have := Finset.card_filter_add_card_filter_not (s := CAll) (p := fun S => Fin.last m ∈ S)
      dsimp [CNo, CYes]
      omega
    have hNo : ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
        S.card = r ∧ ∀ c ∈ T, ∃ i ∈ S, F.Adj ⟨7 * i.1 + 6, by omega⟩ c).card = CNo.card := by
      refine Finset.card_bij (fun S _ => S.map (Fin.castSuccEmb)) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hcard, hcov⟩ := (Finset.mem_filter.mp hS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Finset.card_map]; exact hcard, fun c hc => ?_⟩, ?_⟩
        · obtain ⟨i, hi, hadj⟩ := hcov c hc
          exact ⟨Fin.castSucc i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, hadj⟩
        · simp [Finset.mem_map, Fin.castSucc_ne_last]
      · intro S₁ _ S₂ _ h
        exact Finset.map_injective Fin.castSuccEmb h
      · intro S hS
        obtain ⟨hSall, hnotLast⟩ := Finset.mem_filter.mp hS
        obtain ⟨hcard, hcov⟩ := (Finset.mem_filter.mp hSall).2
        let S0 : Finset (Fin m) := S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
        have hmap : S0.map Fin.castSuccEmb = S := by
          ext i
          simp only [Finset.mem_map, S0, Finset.mem_preimage, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hi
            have hne : i ≠ Fin.last m := fun h => hnotLast (h ▸ hi)
            exact ⟨⟨i.1, by have := i.2; have : i.1 ≠ m := fun h => hne (Fin.ext h); omega⟩,
              hi, Fin.ext rfl⟩
        refine ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun c hc => ?_⟩, hmap⟩
        · rw [← Finset.card_map Fin.castSuccEmb, hmap]; exact hcard
        · obtain ⟨i, hi, hadj⟩ := hcov c hc
          rw [← hmap, Finset.mem_map] at hi
          obtain ⟨j, hj, rfl⟩ := hi
          exact ⟨j, hj, hadj⟩
    trans (CNo.card + CYes.card)
    · rw [hNo]
      congr 1
      cases r with
      | zero =>
        have hYes0 : CYes.card = 0 := by
          rw [Finset.card_eq_zero]
          ext S
          simp only [CYes, CAll, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨hcard, _⟩, hmem⟩
          have := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        rw [hYes0]
        split_ifs with h2
        · exact reducedBettiNumber_gadgetSet_eq_zero_of_lt m (by omega) _
            (fun c hc => hT c (Finset.mem_filter.mp hc).1) (m + 2 * 0 - 2) (by omega)
        · rfl
      | succ r' =>
        simp only [show 2 ≤ m + 2 * (r' + 1) by omega, ↓reduceIte,
          show m + 2 * (r' + 1) - 2 = m + 2 * r' by omega]
        rw [ih (by omega) _ (fun c hc => hT c (Finset.mem_filter.mp hc).1) r']
        refine Finset.card_bij (fun S _ => insert (Fin.last m) (S.map Fin.castSuccEmb)) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hcard, hcov⟩ := (Finset.mem_filter.mp hS).2
          have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by
            simp [Finset.mem_map, Fin.castSucc_ne_last]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard], fun c hc => ?_⟩,
            Finset.mem_insert_self _ _⟩
          by_cases hadj : F.Adj ⟨7 * m + 6, by omega⟩ c
          · exact ⟨Fin.last m, Finset.mem_insert_self _ _, hadj⟩
          · obtain ⟨i, hi, hadji⟩ := hcov c (Finset.mem_filter.mpr ⟨hc, hadj⟩)
            exact ⟨Fin.castSucc i, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩),
              hadji⟩
        · intro S₁ _ S₂ _ hEq
          have hnot1 : Fin.last m ∉ S₁.map Fin.castSuccEmb := by
            simp [Finset.mem_map, Fin.castSucc_ne_last]
          have hnot2 : Fin.last m ∉ S₂.map Fin.castSuccEmb := by
            simp [Finset.mem_map, Fin.castSucc_ne_last]
          have hmap : S₁.map Fin.castSuccEmb = S₂.map Fin.castSuccEmb := by
            have := congrArg (fun s => Finset.erase s (Fin.last m)) hEq
            rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
          exact Finset.map_injective Fin.castSuccEmb hmap
        · intro S hS
          obtain ⟨hSall, hlast⟩ := Finset.mem_filter.mp hS
          obtain ⟨hcard, hcov⟩ := (Finset.mem_filter.mp hSall).2
          let S0 : Finset (Fin m) := (S.erase (Fin.last m)).preimage Fin.castSucc
            (Fin.castSucc_injective m).injOn
          have hmap : S0.map Fin.castSuccEmb = S.erase (Fin.last m) := by
            ext i
            simp only [Finset.mem_map, S0, Finset.mem_preimage, Fin.castSuccEmb_apply,
              Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · rintro ⟨hne, hi⟩
              exact ⟨⟨i.1, by have := i.2; have : i.1 ≠ m := fun h => hne (Fin.ext h); omega⟩,
                ⟨hne, hi⟩, Fin.ext rfl⟩
          have hins : insert (Fin.last m) (S0.map Fin.castSuccEmb) = S := by
            rw [hmap, Finset.insert_erase hlast]
          refine ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun c hc => ?_⟩, hins⟩
          · have h1 := Finset.card_erase_of_mem hlast
            rw [← Finset.card_map Fin.castSuccEmb, hmap, h1, hcard]
            omega
          · obtain ⟨hcT, hnadj⟩ := Finset.mem_filter.mp hc
            obtain ⟨i, hi, hadji⟩ := hcov c hcT
            have hne : i ≠ Fin.last m := fun h => by subst h; exact hnadj hadji
            have himem : i ∈ S0.map Fin.castSuccEmb := by
              rw [hmap]; exact Finset.mem_erase.mpr ⟨hne, hi⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp himem
            exact ⟨j, hj, hadji⟩
    · exact hsplit.symm

/-! ### Concrete `Graph` representation and polynomial-time reduction -/

/-- Edge list of the co-chordal complement graph `F(n, E)ᶜ` (`O(n^3)` edges):
* Intra-gadget non-edges among `0 .. 7n - 1`, and
* Cross non-edges between `0 .. 7n - 1` and `7n + j` (`j < |E|`).
There are no edges inside `C = {7n + j}` since `C` is a clique in `F`. -/
@[expose] def coChordalGadgetEdges (H : Graph) : List (ℕ × ℕ) :=
  let n := H.distinctVertices.length
  let E := indexedEdges H
  let leftPairs :=
    (List.range (7 * n)).flatMap fun u =>
      ((List.range (7 * n)).filter fun v =>
        decide (u ≠ v) && !(decide (u / 7 = v / 7) && gadgetTriEdges.contains (u % 7, v % 7))).map
        fun v => (u, v)
  let crossPairs :=
    E.zipIdx.flatMap fun ej =>
      ((List.range (7 * n)).filter fun u =>
        decide (u % 7 ≠ 6) || (decide (u / 7 ≠ ej.1.1) && decide (u / 7 ≠ ej.1.2))).map
        fun u => (u, 7 * n + ej.2)
  leftPairs ++ crossPairs

/-- Concrete co-chordal `Graph` `G(H) = F(H)ᶜ` on `7n + |E(H)|` vertices. -/
@[expose] def coChordalGadgetGraph (H : Graph) : Graph :=
  ⟨List.range (7 * H.distinctVertices.length + (indexedEdges H).length), coChordalGadgetEdges H⟩

/-- Graph isomorphism `(coChordalGadgetGraph H).induced ≃g (chordalGadgetSimpleGraph n E)ᶜ`. -/
def coChordalGadgetIso (H : Graph) :
    (coChordalGadgetGraph H).induced ≃g
      (chordalGadgetSimpleGraph H.distinctVertices.length (indexedEdges H))ᶜ where
  toFun v := ⟨v.1, List.mem_range.mp v.2⟩
  invFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  left_inv v := Subtype.ext rfl
  right_inv i := Fin.ext rfl
  map_rel_iff' := by
    intro u v
    set n := H.distinctVertices.length
    set E := indexedEdges H
    have hu : u.1 < 7 * n + E.length := List.mem_range.mp u.2
    have hv : v.1 < 7 * n + E.length := List.mem_range.mp v.2
    have hmem : ∀ a b : ℕ, (a, b) ∈ coChordalGadgetEdges H ↔
        (a < 7 * n ∧ b < 7 * n ∧ a ≠ b ∧
          ¬(a / 7 = b / 7 ∧ (a % 7, b % 7) ∈ gadgetTriEdges)) ∨
        (a < 7 * n ∧ ∃ (_ : 7 * n ≤ b) (_ : b < 7 * n + E.length),
          a % 7 ≠ 6 ∨ (a / 7 ≠ (E[b - 7 * n]'(by omega)).1 ∧
            a / 7 ≠ (E[b - 7 * n]'(by omega)).2)) := by
      intro a b
      unfold coChordalGadgetEdges
      dsimp only
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, List.mem_zipIdx_iff_getElem?]
      have hcont : ∀ p : ℕ × ℕ, gadgetTriEdges.contains p = false ↔ p ∉ gadgetTriEdges := by
        intro p; rw [← Bool.not_eq_true, List.contains_iff_mem]
      constructor
      · rintro (⟨x, hx, y, ⟨hy, hne, hnt⟩, rfl, rfl⟩ |
          ⟨⟨e, j⟩, hj, x, ⟨hx, hcond⟩, rfl, rfl⟩)
        · left
          refine ⟨hx, hy, hne, fun ⟨hd, htri⟩ => ?_⟩
          rw [Bool.and_eq_false_iff] at hnt
          rcases hnt with h | h
          · simp [hd] at h
          · exact (hcont _).mp h htri
        · right
          simp only [List.getElem?_eq_some_iff] at hj
          obtain ⟨hjlt, rfl⟩ := hj
          change j < E.length at hjlt
          refine ⟨hx, by omega, by omega, ?_⟩
          simpa [show 7 * H.distinctVertices.length + j - 7 * n = j by omega] using hcond
      · rintro (⟨ha, hb, hne, hnt⟩ | ⟨ha, hb1, hb2, hcond⟩)
        · left
          refine ⟨a, ha, b, ⟨hb, hne, ?_⟩, rfl, rfl⟩
          rw [Bool.and_eq_false_iff]
          by_cases hd : a / 7 = b / 7
          · right; exact (hcont _).mpr fun htri => hnt ⟨hd, htri⟩
          · left; simp [hd]
        · right
          refine ⟨(E[b - 7 * n]'(by omega), b - 7 * n),
            by simp [E, List.getElem?_eq_getElem (show b - 7 * n < E.length by omega)],
            a, ⟨ha, hcond⟩, rfl, by omega⟩
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    change (⟨u.1, hu⟩ : Fin _) ≠ ⟨v.1, hv⟩ ∧
        ¬(chordalGadgetSimpleGraph n E).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ ↔
      u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ coChordalGadgetEdges H ∨ (v.1, u.1) ∈ coChordalGadgetEdges H)
    have hne_iff : (⟨u.1, hu⟩ : Fin (7 * n + E.length)) ≠ ⟨v.1, hv⟩ ↔ u.1 ≠ v.1 := by
      simp [Fin.ext_iff]
    rw [hne_iff, hmem, hmem]
    refine and_congr_right fun hne => ?_
    have hneF : (⟨u.1, hu⟩ : Fin (7 * n + E.length)) ≠ ⟨v.1, hv⟩ := hne_iff.mpr hne
    dsimp only [chordalGadgetSimpleGraph]
    constructor
    · intro h
      have h' : ¬((u.1 < 7 * n ∧ v.1 < 7 * n ∧ u.1 / 7 = v.1 / 7 ∧
            (u.1 % 7, v.1 % 7) ∈ gadgetTriEdges) ∨
          (7 * n ≤ u.1 ∧ 7 * n ≤ v.1) ∨
          (u.1 < 7 * n ∧ 7 * n ≤ v.1 ∧ u.1 % 7 = 6 ∧
            ∃ h : v.1 - 7 * n < E.length,
              E[v.1 - 7 * n].1 = u.1 / 7 ∨ E[v.1 - 7 * n].2 = u.1 / 7) ∨
          (7 * n ≤ u.1 ∧ v.1 < 7 * n ∧ v.1 % 7 = 6 ∧
            ∃ h : u.1 - 7 * n < E.length,
              E[u.1 - 7 * n].1 = v.1 / 7 ∨ E[u.1 - 7 * n].2 = v.1 / 7)) :=
        fun hor => h ⟨hneF, hor⟩
      by_cases hu7 : u.1 < 7 * n <;> by_cases hv7 : v.1 < 7 * n
      · left; left
        exact ⟨hu7, hv7, hne, fun ⟨hd, htri⟩ => h' (Or.inl ⟨hu7, hv7, hd, htri⟩)⟩
      · left; right
        refine ⟨hu7, by omega, hv, ?_⟩
        by_cases hm6 : u.1 % 7 = 6
        · right
          refine ⟨fun heq => h' (Or.inr (Or.inr (Or.inl ⟨hu7, by omega, hm6, by omega,
              Or.inl heq.symm⟩))),
            fun heq => h' (Or.inr (Or.inr (Or.inl ⟨hu7, by omega, hm6, by omega,
              Or.inr heq.symm⟩)))⟩
        · exact Or.inl hm6
      · right; right
        refine ⟨hv7, by omega, hu, ?_⟩
        by_cases hm6 : v.1 % 7 = 6
        · right
          refine ⟨fun heq => h' (Or.inr (Or.inr (Or.inr ⟨by omega, hv7, hm6, by omega,
              Or.inl heq.symm⟩))),
            fun heq => h' (Or.inr (Or.inr (Or.inr ⟨by omega, hv7, hm6, by omega,
              Or.inr heq.symm⟩)))⟩
        · exact Or.inl hm6
      · exfalso; exact h' (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · rintro ((⟨hu7, hv7, _, hnt⟩ | ⟨hu7, hv1, _, hcond⟩) |
        (⟨hv7, hu7, _, hnt⟩ | ⟨hv7, hu1, _, hcond⟩)) ⟨_, hor⟩
      · rcases hor with ⟨_, _, hd, ht⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
        · exact hnt ⟨hd, ht⟩
        · omega
        · omega
        · omega
      · rcases hor with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, hm6, _, hE⟩ | ⟨h, _⟩
        · omega
        · omega
        · rcases hcond with h | ⟨h1, h2⟩
          · exact h hm6
          · exact hE.elim (fun h => h1 h.symm) (fun h => h2 h.symm)
        · omega
      · rcases hor with ⟨_, _, hd, ht⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
        · have hsym : ∀ a b : ℕ, (a, b) ∈ gadgetTriEdges → (b, a) ∈ gadgetTriEdges := by
            intro a b hab
            simp only [gadgetTriEdges, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at hab ⊢
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ <;> simp
          exact hnt ⟨hd.symm, hsym _ _ ht⟩
        · omega
        · omega
        · omega
      · rcases hor with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, hm6, _, hE⟩
        · omega
        · omega
        · omega
        · rcases hcond with h | ⟨h1, h2⟩
          · exact h hm6
          · exact hE.elim (fun h => h1 h.symm) (fun h => h2 h.symm)

/-- `(coChordalGadgetGraph H).induced` is co-chordal (`(coChordalGadgetGraph H).inducedᶜ` is
chordal). -/
theorem isChordal_coChordalGadgetGraph_compl (H : Graph) :
    (coChordalGadgetGraph H).inducedᶜ.IsChordal := by
  let e : (coChordalGadgetGraph H).inducedᶜ ≃g
      chordalGadgetSimpleGraph H.distinctVertices.length (indexedEdges H) :=
    { toEquiv := (coChordalGadgetIso H).toEquiv
      map_rel_iff' := by
        intro u v
        have h := (coChordalGadgetIso H).map_rel_iff (a := u) (b := v)
        simp only [SimpleGraph.compl_adj] at h ⊢
        constructor
        · intro hadj
          exact ⟨fun heq => hadj.ne (by subst heq; rfl), fun hadj' => (h.mpr hadj').2 hadj⟩
        · rintro ⟨hne, hnadj⟩
          by_contra hnF
          exact hnadj (h.mp ⟨fun heq => hne ((coChordalGadgetIso H).injective heq), hnF⟩) }
  exact (SimpleGraph.Iso.isChordal_iff e).mpr
    (isChordal_chordalGadgetSimpleGraph H.distinctVertices.length (indexedEdges H))

/-- Exact Betti-number equivalence for `coChordalGadgetGraph H`: when `2 ≤ n` and `1 ≤ m ≤ n`,
`β_{3n - 2m - 1}(Cl(coChordalGadgetGraph H); ℂ) > 0 ↔ ⟨H, m⟩ ∈ IndependentSet`. -/
theorem bettiProblem_coChordalGadgetGraph_pos_iff (H : Graph) {m : ℕ}
    (hn2 : 2 ≤ H.distinctVertices.length) (hm1 : 1 ≤ m)
    (hmn : m ≤ H.distinctVertices.length) :
    0 < bettiProblem (coChordalGadgetGraph H,
        3 * H.distinctVertices.length - 2 * m - 1) ↔
      (⟨H, m⟩ : IndependentSetInstance) ∈ IndependentSet := by
  classical
  set n := H.distinctVertices.length
  set E := indexedEdges H
  set r := n - m
  have hk : 3 * n - 2 * m - 1 = (n + 2 * r - 2) + 1 := by omega
  have hkr : (n + 2 * r - 2) + 2 = n + 2 * r := by omega
  rw [bettiProblem_eq]
  rw [simplicialBettiNumber_congr_iso (coChordalGadgetIso H) ℂ _, hk,
    ← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber, hkr]
  have hEqC : (cliqueComplex (chordalGadgetSimpleGraph n E)ᶜ).toPreAbstractSimplicialComplex =
      indepOn (chordalGadgetSimpleGraph n E) Finset.univ := by
    refine SetLike.ext fun s => ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff,
      mem_indepOn_iff]
    simp only [Finset.mem_univ, implies_true, true_and, SimpleGraph.isClique_iff,
      SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, SimpleGraph.compl_adj, ne_eq]
    refine and_congr_right fun _ =>
      ⟨fun h x hx y hy hxy => (h hx hy hxy).2, fun h x hx y hy hxy => ⟨hxy, h hx hy hxy⟩⟩
  let C : Finset (Fin (7 * n + E.length)) := Finset.univ.filter fun c => 7 * n ≤ c.1
  have hU : Finset.univ = gadgetSet n C := by
    ext x
    simp only [gadgetSet, C, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    omega
  rw [hEqC, hU, reducedBettiNumber_gadgetSet_eq_card_covers n le_rfl C
    (fun c hc => (Finset.mem_filter.mp hc).2) r, Finset.card_pos]
  -- Translate vertex cover `S ⊆ Fin n` of size `r` into independent set `I = Sᶜ` of size `m`.
  have hmemE : ∀ a b : ℕ, (a, b) ∈ E ↔
      ∃ (ha : a < n) (hb : b < n), a < b ∧ H.adjBool (H.distinctVertices[a]'ha)
        (H.distinctVertices[b]'hb) = true := by
    intro a b
    simp only [E, indexedEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨u, ia⟩, hu, ⟨v, ib⟩, ⟨hv, hlt, hadj⟩, rfl, rfl⟩
      simp only [List.getElem?_eq_some_iff] at hu hv
      obtain ⟨ha, rfl⟩ := hu; obtain ⟨hb, rfl⟩ := hv
      exact ⟨ha, hb, hlt, hadj⟩
    · rintro ⟨ha, hb, hlt, hadj⟩
      exact ⟨(H.distinctVertices[a], a), by simp,
        (H.distinctVertices[b], b), ⟨by simp, hlt, hadj⟩, rfl, rfl⟩
  have hadj_w : ∀ (p : Fin n) (c : Fin (7 * n + E.length)) (hc : 7 * n ≤ c.1),
      (chordalGadgetSimpleGraph n E).Adj ⟨7 * p.1 + 6, by omega⟩ c ↔
        (E[c.1 - 7 * n]'(by omega)).1 = p.1 ∨ (E[c.1 - 7 * n]'(by omega)).2 = p.1 := by
    intro p c hc
    simp only [chordalGadgetSimpleGraph]
    constructor
    · rintro ⟨_, ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, hor⟩ | ⟨h, _⟩⟩
      · omega
      · omega
      · simpa [show (7 * p.1 + 6) / 7 = p.1 by omega] using hor
      · omega
    · intro hor
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
        Or.inr (Or.inr (Or.inl ⟨by omega, hc, by omega, by omega,
          by simpa [show (7 * p.1 + 6) / 7 = p.1 by omega] using hor⟩))⟩
  have hget_eq : ∀ p : Fin n, (H.vertexEquiv p).1 = H.distinctVertices[p.1] := by
    intro p
    rw [Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ p.2]
  have hcov_iff : ∀ S : Finset (Fin n),
      (∀ c ∈ C, ∃ i ∈ S, (chordalGadgetSimpleGraph n E).Adj ⟨7 * i.1 + 6, by omega⟩ c) ↔
        (∀ i j : Fin n, H.induced.Adj (H.vertexEquiv i) (H.vertexEquiv j) → i ∈ S ∨ j ∈ S) := by
    intro S
    constructor
    · intro hcov i j hadj
      have hne : i.1 ≠ j.1 := fun h => hadj.ne (congrArg H.vertexEquiv (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hEij : (i.1, j.1) ∈ E := (hmemE i.1 j.1).mpr
          ⟨i.2, j.2, hlt, (Graph.adjBool_eq_true_iff _ _ _).mpr (by
            simpa [Graph.induced_adj, hget_eq] using hadj)⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hEij
        let c : Fin (7 * n + E.length) := ⟨7 * n + idx, by omega⟩
        have hcC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [c]; omega⟩
        obtain ⟨p, hpS, hp_adj⟩ := hcov c hcC
        have hor := (hadj_w p c (by dsimp [c]; omega)).mp hp_adj
        have hidx_eq : c.1 - 7 * n = idx := by dsimp [c]; omega
        simp only [hidx_eq, hget] at hor
        rcases hor with h1 | h2
        · exact Or.inl (Fin.ext h1 ▸ hpS)
        · exact Or.inr (Fin.ext h2 ▸ hpS)
      · have hEji : (j.1, i.1) ∈ E := (hmemE j.1 i.1).mpr
          ⟨j.2, i.2, hgt, (Graph.adjBool_eq_true_iff _ _ _).mpr (by
            simpa [Graph.induced_adj, hget_eq] using hadj.symm)⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hEji
        let c : Fin (7 * n + E.length) := ⟨7 * n + idx, by omega⟩
        have hcC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [c]; omega⟩
        obtain ⟨p, hpS, hp_adj⟩ := hcov c hcC
        have hor := (hadj_w p c (by dsimp [c]; omega)).mp hp_adj
        have hidx_eq : c.1 - 7 * n = idx := by dsimp [c]; omega
        simp only [hidx_eq, hget] at hor
        rcases hor with h1 | h2
        · exact Or.inr (Fin.ext h1 ▸ hpS)
        · exact Or.inl (Fin.ext h2 ▸ hpS)
    · intro hvc c hcC
      have hc : 7 * n ≤ c.1 := (Finset.mem_filter.mp hcC).2
      have he_mem : E[c.1 - 7 * n]'(by omega) ∈ E := List.getElem_mem (by omega)
      obtain ⟨ha, hb, _, hadj⟩ := (hmemE _ _).mp he_mem
      set a := (E[c.1 - 7 * n]'(by omega)).1
      set b := (E[c.1 - 7 * n]'(by omega)).2
      have hadj' : H.induced.Adj (H.vertexEquiv ⟨a, ha⟩) (H.vertexEquiv ⟨b, hb⟩) := by
        rw [Graph.induced_adj, hget_eq, hget_eq]
        exact (Graph.adjBool_eq_true_iff _ _ _).mp hadj
      rcases hvc ⟨a, ha⟩ ⟨b, hb⟩ hadj' with haS | hbS
      · exact ⟨⟨a, ha⟩, haS, (hadj_w ⟨a, ha⟩ c hc).mpr (Or.inl rfl)⟩
      · exact ⟨⟨b, hb⟩, hbS, (hadj_w ⟨b, hb⟩ c hc).mpr (Or.inr rfl)⟩
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hcard, hcov⟩ := (Finset.mem_filter.mp hS).2
    refine ⟨Sᶜ.map H.vertexEquiv.toEmbedding, ?_, ?_⟩
    · intro x hx y hy hxy hadj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
      rcases (hcov_iff S).mp hcov i j hadj with hiS | hjS
      · exact (Finset.mem_compl.mp hi) hiS
      · exact (Finset.mem_compl.mp hj) hjS
    · rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, hcard]
      dsimp only [n, r] at *
      omega
  · rintro ⟨I, hI_indep, hI_card⟩
    refine ⟨(I.map H.vertexEquiv.symm.toEmbedding)ᶜ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, hI_card]
    · refine (hcov_iff _).mpr fun i j hadj => ?_
      by_contra hnot
      push Not at hnot
      simp only [Finset.mem_compl, not_not, Finset.mem_map, Equiv.coe_toEmbedding] at hnot
      obtain ⟨⟨x, hxI, hxi⟩, ⟨y, hyI, hyj⟩⟩ := hnot
      have hxe : H.vertexEquiv i = x := by rw [← hxi, Equiv.apply_symm_apply]
      have hye : H.vertexEquiv j = y := by rw [← hyj, Equiv.apply_symm_apply]
      rw [hxe, hye] at hadj
      exact hI_indep hxI hyI hadj.ne hadj

/-- Polynomial-time reduction from `IndependentSet` to `CoChordalHomologyInstance`. -/
@[expose] def indepSetToCoChordal (x : IndependentSetInstance) : CoChordalHomologyInstance :=
  let n := x.graph.distinctVertices.length
  if x.m = 0 then ⟨(c4Graph, 1), isChordal_c4Graph_compl⟩
  else if n < x.m then ⟨(k1Graph, 1), isChordal_k1Graph_compl⟩
  else if n < 2 then ⟨(c4Graph, 1), isChordal_c4Graph_compl⟩
  else ⟨(coChordalGadgetGraph x.graph, (n + n + n) - (x.m + x.m) - 1),
    isChordal_coChordalGadgetGraph_compl x.graph⟩

/-- `indexedEdges` is computable in polynomial time (with unary vertex indices). -/
private theorem computableInPolyTime_indexedEdges :
    ComputableInPolyTime indexedEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hvs : ComputableInPolyTime (fun H : Graph => H.distinctVertices.zipIdx)
      encGraph (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp Graph.computableInPolyTime_distinctVertices
  unfold indexedEdges
  refine ComputableInPolyTime.flatMapWithInput hvs ?_
  have hvs' : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.zipIdx)
      (encPair encGraph (encPair encNat encUnary)) (encList (encPair encNat encUnary)) :=
    hvs.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput hvs' ?_) ?_
  · have hH : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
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
      (Graph.computableInPolyTime_adjBool_comp hH hu1 hv1)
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

/-- `coChordalGadgetGraph` is computable in polynomial time. -/
theorem computableInPolyTime_coChordalGadgetGraph :
    ComputableInPolyTime coChordalGadgetGraph encGraph encGraph := by
  have hn : ComputableInPolyTime (fun H : Graph => H.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have h7n : ComputableInPolyTime (fun H : Graph => 7 * H.distinctVertices.length)
      encGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hn
  have hElen : ComputableInPolyTime (fun H : Graph => (indexedEdges H).length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      computableInPolyTime_indexedEdges
  have hverts : ComputableInPolyTime
      (fun H : Graph => List.range (7 * H.distinctVertices.length + (indexedEdges H).length))
      encGraph (encList encNat) := by
    have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_add' h7n hElen))
    simpa [List.map_id] using h
  have hleft : ComputableInPolyTime
      (fun H : Graph =>
        (List.range (7 * H.distinctVertices.length)).flatMap fun u =>
          ((List.range (7 * H.distinctVertices.length)).filter fun v =>
            decide (u ≠ v) &&
              !(decide (u / 7 = v / 7) && gadgetTriEdges.contains (u % 7, v % 7))).map
            fun v => (u, v))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' h7n) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range' (h7n.comp (ComputableInPolyTime.fst _ _))) ?_) ?_
    · have hu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hu7 := (ComputableInPolyTime.unary_div_const 7).comp hu
      have hv7 := (ComputableInPolyTime.unary_div_const 7).comp hv
      have hum := ComputableInPolyTime.unary_mod' hu (ComputableInPolyTime.const 7)
      have hvm := ComputableInPolyTime.unary_mod' hv (ComputableInPolyTime.const 7)
      have htri : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => gadgetTriEdges)
          (encPair (encPair encGraph encUnary) encUnary)
          (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.const (encOut := encList (encPair encUnary encUnary)) gadgetTriEdges
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_ne hu hv)
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.decide_eq' hu7 hv7)
            (ComputableInPolyTime.contains htri (hum.prod hvm))))
    · have hu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.unary_to_binary.comp hu).prod
        (ComputableInPolyTime.unary_to_binary.comp hv)
  have hcross : ComputableInPolyTime
      (fun H : Graph =>
        (indexedEdges H).zipIdx.flatMap fun ej =>
          ((List.range (7 * H.distinctVertices.length)).filter fun u =>
            decide (u % 7 ≠ 6) ||
              (decide (u / 7 ≠ ej.1.1) && decide (u / 7 ≠ ej.1.2))).map
            fun u => (u, 7 * H.distinctVertices.length + ej.2))
      encGraph (encList (encPair encNat encNat)) := by
    have hEz : ComputableInPolyTime (fun H : Graph => (indexedEdges H).zipIdx)
        encGraph (encList (encPair (encPair encUnary encUnary) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp
        computableInPolyTime_indexedEdges
    refine ComputableInPolyTime.flatMapWithInput hEz ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.unary_range' (h7n.comp (ComputableInPolyTime.fst _ _))) ?_) ?_
    · have hu : ComputableInPolyTime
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
      have hu7 := (ComputableInPolyTime.unary_div_const 7).comp hu
      have hum := ComputableInPolyTime.unary_mod' hu (ComputableInPolyTime.const 7)
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_ne hum (ComputableInPolyTime.const 6))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_ne hu7 he1)
          (ComputableInPolyTime.decide_ne hu7 he2))
    · have hu : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.2)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        ComputableInPolyTime.snd _ _
      have h7n' : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => 7 * q.1.1.distinctVertices.length)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        h7n.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hj : ComputableInPolyTime
          (fun q : (Graph × ((ℕ × ℕ) × ℕ)) × ℕ => q.1.2.2)
          (encPair (encPair encGraph (encPair (encPair encUnary encUnary) encUnary)) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact (ComputableInPolyTime.unary_to_binary.comp hu).prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' h7n' hj))
  have hedges :
      ComputableInPolyTime coChordalGadgetEdges encGraph (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend' hleft hcross
  exact computableInPolyTime_of_enc_eq (hverts.prod hedges) fun _ => rfl

/-- `indepSetToCoChordal` is computable in polynomial time. -/
theorem computableInPolyTime_indepSetToCoChordal :
    ComputableInPolyTime indepSetToCoChordal
      encIndependentSetInstance encCoChordalHomologyInstance := by
  have hG : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph)
      encIndependentSetInstance encGraph :=
    encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hm : ComputableInPolyTime (fun x : IndependentSetInstance => x.m)
      encIndependentSetInstance encNat :=
    encIndependentSetInstance_m_polyTime ComputableInPolyTime.id'
  have hn_u :
      ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
        encIndependentSetInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp
      Graph.computableInPolyTime_distinctVertices).comp hG
  have hn_b :
      ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
        encIndependentSetInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hk : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (x.graph.distinctVertices.length + x.graph.distinctVertices.length +
            x.graph.distinctVertices.length) - (x.m + x.m) - 1)
      encIndependentSetInstance encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' hn_b hn_b) hn_b)
        (ComputableInPolyTime.binary_add' hm hm))
      (ComputableInPolyTime.const 1)
  have hmain : ComputableInPolyTime
      (fun x : IndependentSetInstance => (indepSetToCoChordal x).1)
      encIndependentSetInstance encBettiInstance := by
    have hfun : (fun x : IndependentSetInstance => (indepSetToCoChordal x).1) =
        fun x =>
          if decide (x.m = 0) then (c4Graph, 1)
          else if decide (x.graph.distinctVertices.length < x.m) then (k1Graph, 1)
          else if decide (x.graph.distinctVertices.length < 2) then (c4Graph, 1)
          else (coChordalGadgetGraph x.graph,
            (x.graph.distinctVertices.length + x.graph.distinctVertices.length +
              x.graph.distinctVertices.length) - (x.m + x.m) - 1) := by
      funext x
      simp only [indepSetToCoChordal, decide_eq_true_eq]
      split_ifs <;> rfl
    rw [hfun]
    exact ComputableInPolyTime.ite
      (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encBettiInstance) (c4Graph, 1))
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.binary_lt' hn_b hm)
        (ComputableInPolyTime.const (encOut := encBettiInstance) (k1Graph, 1))
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_lt' hn_u (ComputableInPolyTime.const 2))
          (ComputableInPolyTime.const (encOut := encBettiInstance) (c4Graph, 1))
          ((computableInPolyTime_coChordalGadgetGraph.comp hG).prod hk)))
  exact computableInPolyTime_of_enc_eq hmain fun _ => rfl

/-- Correctness of `indepSetToCoChordal`:
`indepSetToCoChordal x ∈ coChordalHomologyProblem ↔ x ∈ IndependentSet`. -/
theorem indepSetToCoChordal_mem_iff (x : IndependentSetInstance) :
    indepSetToCoChordal x ∈ coChordalHomologyProblem ↔ x ∈ IndependentSet := by
  set n := x.graph.distinctVertices.length
  unfold indepSetToCoChordal coChordalHomologyProblem homologyProblem
  dsimp only [Set.mem_ofPred_eq]
  split_ifs with hm0 hnm hn2
  · simp only [bettiProblem_c4Graph_one, Nat.zero_lt_one, true_iff]
    exact ⟨∅, by simp [hm0, SimpleGraph.isNIndepSet_iff]⟩
  · simp only [bettiProblem_k1Graph_one, lt_self_iff_false, false_iff]
    rintro ⟨I, _, hIcard⟩
    have hle : I.card ≤ Fintype.card {v // v ∈ x.graph.vertices} := Finset.card_le_univ I
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices, hIcard] at hle
    omega
  · simp only [bettiProblem_c4Graph_one, Nat.zero_lt_one, true_iff]
    have hm1 : x.m = 1 := by omega
    have hn1 : n = 1 := by omega
    let v : {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv ⟨0, by omega⟩
    exact ⟨{v}, by simp [hm1, SimpleGraph.isNIndepSet_iff]⟩
  · have hEq : (n + n + n) - (x.m + x.m) - 1 = 3 * n - 2 * x.m - 1 := by omega
    rw [hEq]
    exact bettiProblem_coChordalGadgetGraph_pos_iff x.graph (by omega) (by omega) (by omega)

/-- **Co-chordal Homology NP-hardness** (`main.tex:429`, Adamaszek–Stacho 2016):
deciding `β_k(Cl(G); ℂ) > 0` for co-chordal graphs `G` is NP-hard. -/
theorem coChordalHomology_npHard :
    NPHard encCoChordalHomologyInstance coChordalHomologyProblem :=
  IndependentSet_npHard.trans
    ⟨indepSetToCoChordal, computableInPolyTime_indepSetToCoChordal,
      fun x => (indepSetToCoChordal_mem_iff x).symm⟩

/-- **Theorem 2(a)** (`main.tex:190,425`): the decision problem **Homology** is NP-hard. -/
theorem homology_npHard :
    NPHard encHomologyInstance homologyProblem := by
  refine coChordalHomology_npHard.trans ?_
  refine ⟨Subtype.val, ?_, fun _ => Iff.rfl⟩
  exact ComputableInPolyTime.of_eq fun _ => rfl

/-- On instances with `x.m = 0`, `indepSetToCoChordal x` maps to `(c4Graph, 1)`. -/
theorem indepSetToCoChordal_of_m_eq_zero (x : IndependentSetInstance) (hm : x.m = 0) :
    (indepSetToCoChordal x).1 = (c4Graph, 1) := by
  simp [indepSetToCoChordal, hm]

/-- Every instance produced by `indepSetToCoChordal x` satisfies `1 ≤ k` and
`k + 3 ≤ 6 * n₀ + 12`. -/
theorem indepSetToCoChordal_dim_bounds (x : IndependentSetInstance) :
    1 ≤ (indepSetToCoChordal x).1.2 ∧
      (indepSetToCoChordal x).1.2 + 3 ≤
        6 * (indepSetToCoChordal x).1.1.distinctVertices.length + 12 := by
  unfold indepSetToCoChordal; dsimp only; split_ifs with hm0 hnm hn2 <;> dsimp only
  · have h : c4Graph.distinctVertices.length = 4 := by rw [Graph.length_distinctVertices]; decide
    rw [h]; omega
  · have h : k1Graph.distinctVertices.length = 1 := by rw [Graph.length_distinctVertices]; decide
    rw [h]; omega
  · have h : c4Graph.distinctVertices.length = 4 := by rw [Graph.length_distinctVertices]; decide
    rw [h]; omega
  · have hlen : (coChordalGadgetGraph x.graph).distinctVertices.length =
        7 * x.graph.distinctVertices.length + (indexedEdges x.graph).length := by
      rw [Graph.length_distinctVertices, coChordalGadgetGraph,
        List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    rw [hlen]; omega

end Papers.arxiv_2209_14286
