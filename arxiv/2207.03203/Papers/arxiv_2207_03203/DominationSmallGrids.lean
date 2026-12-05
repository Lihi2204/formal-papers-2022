module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, "Thresholds for the monochromatic clique transversal game", arXiv:2207.03203v1,
   https://arxiv.org/abs/2207.03203, DOI: https://doi.org/10.1016/j.exmath.2022.11.001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Grid.RectGrid

/-!
# Domination Bounds on Small Cylinder and Grid Graphs

Formalization of the domination-number classifications for cylinder graphs $C_n \mathbin{\square}
P_m$ and rectangular grid graphs $P_n \mathbin{\square} P_m$ from Section 4 of Csilla Bujtás,
Pakanun Dokyeesun, and Sandi Klavžar,
*Thresholds for the monochromatic clique transversal game* (`arXiv:2207.03203v1`).

Rather than importing external enumerative tables, we prove all lower bounds from first principles
in Lean under standard Lean axioms via closed-neighborhood counting, layer-projection bounds across
$C_n$- and $P_m$-fibers, degree-4 forcing on $P_3 \mathbin{\square} P_5$, corner-neighborhood
analysis on $P_3 \mathbin{\square} P_4$, and explicit dominating finsets of cardinality at most $3$
for every positive parameter pair.

## Main declarations

- **Closed-neighborhood and maximum-degree domination bounds**:
  `Papers.arxiv_2207_03203.card_closedNeighborFinset_eq_degree_add_one`,
  `Papers.arxiv_2207_03203.card_closedNeighborFinset_le_degree_add_one`,
  `Papers.arxiv_2207_03203.card_closedNeighborFinset_le_maxDegree_add_one`,
  `Papers.arxiv_2207_03203.card_univ_le_sum_card_closedNeighborFinset_of_isDominatingSet`,
  `Papers.arxiv_2207_03203.card_univ_le_mul_dominationNumber`,
  `Papers.arxiv_2207_03203.dominationNumber_anti`,
  `Papers.arxiv_2207_03203.dominationNumber_right_le_boxProd`,
  `Papers.arxiv_2207_03203.dominationNumber_left_le_boxProd`,
  `Papers.arxiv_2207_03203.dominationNumber_boxProd_pathGraph_mono_right`,
  `Papers.arxiv_2207_03203.dominationNumber_pathGraph_boxProd_mono_left`.
- **Degrees and closed neighborhoods in `cycleGraph`, `pathGraph`, and box products**:
  `Papers.arxiv_2207_03203.instDecidableRelCycleGraphBoxProdPathGraphAdj`,
  `Papers.arxiv_2207_03203.instDecidableRelPathGraphBoxProdPathGraphAdj`,
  `Papers.arxiv_2207_03203.degree_cycleGraph_le_two`,
  `Papers.arxiv_2207_03203.maxDegree_cycleGraph_le_two`,
  `Papers.arxiv_2207_03203.degree_pathGraph_le_two`,
  `Papers.arxiv_2207_03203.maxDegree_pathGraph_le_two`,
  `Papers.arxiv_2207_03203.degree_pathGraph_one`,
  `Papers.arxiv_2207_03203.maxDegree_pathGraph_one`,
  `Papers.arxiv_2207_03203.degree_pathGraph_two`,
  `Papers.arxiv_2207_03203.maxDegree_pathGraph_two`,
  `Papers.arxiv_2207_03203.maxDegree_boxProd_le`,
  `Papers.arxiv_2207_03203.maxDegree_cycleGraph_boxProd_pathGraph_le_four`,
  `Papers.arxiv_2207_03203.maxDegree_cycleGraph_boxProd_pathGraph_two_le_three`,
  `Papers.arxiv_2207_03203.maxDegree_cycleGraph_boxProd_pathGraph_one_le_two`,
  `Papers.arxiv_2207_03203.maxDegree_pathGraph_boxProd_pathGraph_le_four`,
  `Papers.arxiv_2207_03203.maxDegree_pathGraph_two_boxProd_pathGraph_le_three`,
  `Papers.arxiv_2207_03203.maxDegree_pathGraph_one_boxProd_pathGraph_le_two`.
- **Analytic domination lower bounds (`3 < dominationNumber`)**:
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_one`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_pathGraph_one_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_pathGraph_two_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_of_four_le`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_pathGraph_boxProd_pathGraph_of_four_le`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph_four`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph`.
- **Dominating witnesses and exact classifications**:
  `Papers.arxiv_2207_03203.dominationNumber_cycleGraph_four_boxProd_pathGraph_three_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_cycleGraph_five_boxProd_pathGraph_two_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_pathGraph_one_boxProd_pathGraph_nine_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_cycleGraph_boxProd_pathGraph_one_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_pathGraph_two_boxProd_pathGraph_five_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_pathGraph_three_boxProd_pathGraph_three_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_cycleGraph_boxProd_pathGraph_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_pathGraph_boxProd_pathGraph_le_three`,
  `Papers.arxiv_2207_03203.dominationNumber_rectGridGraph_le_three`.

## Source correspondence

- `main.tex`:
  -  (Section 4.2, lines 591–599):
    `Papers.arxiv_2207_03203.dominationNumber_cycleGraph_boxProd_pathGraph_le_three`.
  -  (Section 4.3, lines 695–703):
    `Papers.arxiv_2207_03203.dominationNumber_pathGraph_boxProd_pathGraph_le_three`,
    `Papers.arxiv_2207_03203.dominationNumber_rectGridGraph_le_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph
open scoped Papers.arxiv_2207_03203

/-! ### 1. General Closed-Neighborhood Counting Lower Bounds -/

section GeneralCounting

variable {V : Type*} [Fintype V]

/-- The cardinality of the closed neighborhood finset `G.closedNeighborFinset v` equals
`G.degree v + 1`. -/
theorem card_closedNeighborFinset_eq_degree_add_one [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.closedNeighborFinset v).card = G.degree v + 1 := by
  rw [G.closedNeighborFinset_def v, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree v]

/-- Every vertex's closed neighborhood finset has cardinality at most `G.degree v + 1`. -/
theorem card_closedNeighborFinset_le_degree_add_one [DecidableEq V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.closedNeighborFinset v).card ≤ G.degree v + 1 :=
  (card_closedNeighborFinset_eq_degree_add_one G v).le

/-- Every vertex's closed neighborhood finset has cardinality at most `G.maxDegree + 1`. -/
theorem card_closedNeighborFinset_le_maxDegree_add_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.closedNeighborFinset v).card ≤ G.maxDegree + 1 :=
  (card_closedNeighborFinset_le_degree_add_one G v).trans (Nat.add_le_add_right
    (G.degree_le_maxDegree v) 1)

/-- If a finset `X` dominates `G`, the number of vertices of `G` is bounded above by the sum of
closed-neighborhood cardinalities over `X`. -/
theorem card_univ_le_sum_card_closedNeighborFinset_of_isDominatingSet [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} (hX : G.IsDominatingSet (X : Set V)) :
    Fintype.card V ≤ ∑ v ∈ X, (G.closedNeighborFinset v).card := by
  have huniv := (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ X).mp hX
  rw [G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset X] at huniv
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (X.biUnion G.closedNeighborFinset).card := by rw [huniv]
    _ ≤ ∑ v ∈ X, (G.closedNeighborFinset v).card := Finset.card_biUnion_le

/-- Covering lower bound on the domination number: `|V| ≤ (Δ(G) + 1) * γ(G)`. -/
theorem card_univ_le_mul_dominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ (G.maxDegree + 1) * G.dominationNumber := by
  classical
  obtain ⟨X, hX, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  calc Fintype.card V ≤ ∑ v ∈ X, (G.closedNeighborFinset v).card :=
        card_univ_le_sum_card_closedNeighborFinset_of_isDominatingSet hX
    _ ≤ ∑ _v ∈ X, (G.maxDegree + 1) :=
        Finset.sum_le_sum fun v _ ↦ card_closedNeighborFinset_le_maxDegree_add_one G v
    _ = X.card * (G.maxDegree + 1) := by simp
    _ = (G.maxDegree + 1) * G.dominationNumber := by rw [hcard, Nat.mul_comm]

/-- Subgraph monotonicity for the domination number: if `G ≤ H`, then `H.dominationNumber ≤
G.dominationNumber`. -/
theorem dominationNumber_anti {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact (H.dominationNumber_le_of_isDominatingSet (hS.of_le hGH)).trans_eq hcard

/-- Embedding projection monotonicity: if `G` is a nonempty graph and `H` is any finite graph,
projecting a dominating set of `G □ H` onto the second factor yields `H.dominationNumber ≤
(G □ H).dominationNumber`. -/
theorem dominationNumber_right_le_boxProd {W : Type*} [Fintype W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨S, hS, hcard⟩ := (G □ H).exists_isDominatingSet_card_eq_dominationNumber
  have hdom : H.IsDominatingSet ((S.image Prod.snd : Finset W) : Set W) := by
    intro w hw
    have hw' : (v₀, w) ∉ (S : Set (V × W)) := fun hmem ↦
      hw (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hmem))
    obtain ⟨⟨v, w'⟩, hvw, hadj⟩ := hS (v₀, w) hw'
    rw [boxProd_adj] at hadj
    dsimp only at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨hadjH, _⟩
    · exact absurd (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hvw)) hw
    · exact ⟨w', Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hvw), hadjH⟩
  calc H.dominationNumber ≤ (S.image Prod.snd).card := H.dominationNumber_le_of_isDominatingSet hdom
    _ ≤ S.card := Finset.card_image_le
    _ = (G □ H).dominationNumber := hcard

/-- Projecting a dominating set of `G □ H` onto the first factor when `H` is nonempty yields
`G.dominationNumber ≤ (G □ H).dominationNumber`. -/
theorem dominationNumber_left_le_boxProd {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.dominationNumber ≤ (G □ H).dominationNumber :=
  (dominationNumber_right_le_boxProd H G).trans_eq (boxProdComm H G).dominationNumber_eq

/-- Induced-strip monotonicity on `G □ pathGraph m`: for `m ≤ m'`,
`(G □ pathGraph m).dominationNumber ≤ (G □ pathGraph m').dominationNumber`. -/
theorem dominationNumber_boxProd_pathGraph_mono_right {m m' : ℕ} (G : SimpleGraph V)
    (hm : m ≤ m') :
    (G □ pathGraph m).dominationNumber ≤ (G □ pathGraph m').dominationNumber := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have : IsEmpty (V × Fin 0) := inferInstance
    simp
  · obtain ⟨S, hS, hcard⟩ := (G □ pathGraph m').exists_isDominatingSet_card_eq_dominationNumber
    let clamp : Fin m' → Fin m := fun j ↦ ⟨min j.val (m - 1), by omega⟩
    let T : Finset (V × Fin m) := S.image fun x ↦ (x.1, clamp x.2)
    have hdom : (G □ pathGraph m).IsDominatingSet (T : Set (V × Fin m)) := by
      intro ⟨u, j⟩ huj
      have hin : (u, (⟨j.val, by omega⟩ : Fin m')) ∉ (S : Set (V × Fin m')) := by
        intro hmem
        apply huj
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨(u, ⟨j.val, by omega⟩), hmem, ?_⟩
        ext
        · rfl
        · dsimp [clamp]; omega
      obtain ⟨⟨v, k⟩, hvk, hadj⟩ := hS (u, ⟨j.val, by omega⟩) hin
      rw [boxProd_adj, pathGraph_adj] at hadj
      dsimp only at hadj
      rcases hadj with ⟨hadjG, hk⟩ | ⟨hadjP, rfl⟩
      · have hk' : clamp k = j := by
          ext; simp only [clamp]; have : j.val = k.val := congrArg Fin.val hk; omega
        refine ⟨(v, clamp k), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvk), ?_⟩
        rw [boxProd_adj]
        exact Or.inl ⟨hadjG, hk'.symm⟩
      · by_cases hkj : clamp k = j
        · exact absurd (hkj ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem
            (fun x : V × Fin m' ↦ (x.1, clamp x.2)) hvk)) huj
        · refine ⟨(u, clamp k), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvk), ?_⟩
          rw [boxProd_adj, pathGraph_adj]
          right
          refine ⟨?_, rfl⟩
          have hne : j.val ≠ min k.val (m - 1) := fun heq ↦ hkj (Fin.ext heq.symm)
          dsimp [clamp] at hadjP ⊢
          omega
    calc (G □ pathGraph m).dominationNumber ≤ T.card :=
          (G □ pathGraph m).dominationNumber_le_of_isDominatingSet hdom
      _ ≤ S.card := Finset.card_image_le
      _ = (G □ pathGraph m').dominationNumber := hcard

/-- Induced-strip monotonicity on `pathGraph n □ H`: for `n ≤ n'`,
`(pathGraph n □ H).dominationNumber ≤ (pathGraph n' □ H).dominationNumber`. -/
theorem dominationNumber_pathGraph_boxProd_mono_left {n n' : ℕ} (H : SimpleGraph V)
    (hn : n ≤ n') :
    (pathGraph n □ H).dominationNumber ≤ (pathGraph n' □ H).dominationNumber := by
  rw [(boxProdComm (pathGraph n) H).dominationNumber_eq,
    (boxProdComm (pathGraph n') H).dominationNumber_eq]
  exact dominationNumber_boxProd_pathGraph_mono_right H hn

end GeneralCounting

/-! ### 2. Degrees and Maximum Degrees of Cycle, Path, Cylinder, and Grid Graphs -/

section Degrees

/-- Decidability of adjacency in `cycleGraph n □ pathGraph m`. -/
scoped instance instDecidableRelCycleGraphBoxProdPathGraphAdj (n m : ℕ) :
    DecidableRel (cycleGraph n □ pathGraph m).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (pathGraph m).Adj x.2 y.2 ∧ x.1 = y.1))

/-- Decidability of adjacency in `pathGraph n □ pathGraph m`. -/
scoped instance instDecidableRelPathGraphBoxProdPathGraphAdj (n m : ℕ) :
    DecidableRel (pathGraph n □ pathGraph m).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((pathGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (pathGraph m).Adj x.2 y.2 ∧ x.1 = y.1))

/-- Every vertex in `cycleGraph n` has degree at most `2`. -/
theorem degree_cycleGraph_le_two {n : ℕ} (v : Fin n) : (cycleGraph n).degree v ≤ 2 := by
  match n with
  | 0 => exact v.elim0
  | 1 => simp [cycleGraph_one_eq_bot]
  | 2 =>
    have hsub : (cycleGraph 2).neighborFinset v ⊆ {v - 1, v + 1} := by
      rw [cycleGraph_neighborFinset]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  | n + 3 => exact (cycleGraph_degree_three_le (n := n) (v := v)).le

/-- The maximum degree of `cycleGraph n` is at most `2`. -/
theorem maxDegree_cycleGraph_le_two (n : ℕ) : (cycleGraph n).maxDegree ≤ 2 :=
  (cycleGraph n).maxDegree_le_of_forall_degree_le 2 degree_cycleGraph_le_two

/-- Every vertex in `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two {n : ℕ} (v : Fin n) : (pathGraph n).degree v ≤ 2 :=
  ((pathGraph n).degree_le_of_le pathGraph_le_cycleGraph).trans (degree_cycleGraph_le_two v)

/-- The maximum degree of `pathGraph n` is at most `2`. -/
theorem maxDegree_pathGraph_le_two (n : ℕ) : (pathGraph n).maxDegree ≤ 2 :=
  (pathGraph n).maxDegree_le_of_forall_degree_le 2 degree_pathGraph_le_two

/-- Every vertex in `pathGraph 1` has degree `0`. -/
theorem degree_pathGraph_one (v : Fin 1) : (pathGraph 1).degree v = 0 :=
  degree_eq_zero_of_subsingleton v

/-- The maximum degree of `pathGraph 1` is `0`. -/
theorem maxDegree_pathGraph_one : (pathGraph 1).maxDegree = 0 :=
  maxDegree_of_subsingleton _

/-- Every vertex in `pathGraph 2` has degree `1`. -/
theorem degree_pathGraph_two (v : Fin 2) : (pathGraph 2).degree v = 1 := by
  fin_cases v <;> decide

/-- The maximum degree of `pathGraph 2` is `1`. -/
theorem maxDegree_pathGraph_two : (pathGraph 2).maxDegree = 1 := by decide

/-- The maximum degree of a Cartesian box product `G □ H` is bounded by `G.maxDegree +
H.maxDegree`. -/
theorem maxDegree_boxProd_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree ≤ G.maxDegree + H.maxDegree :=
  (G □ H).maxDegree_le_of_forall_degree_le _ fun x ↦ by
    rw [degree_boxProd]
    exact Nat.add_le_add (G.degree_le_maxDegree x.1) (H.degree_le_maxDegree x.2)

/-- For all `n, m`, the cylinder graph `cycleGraph n □ pathGraph m` has maximum degree at most
`4`. -/
theorem maxDegree_cycleGraph_boxProd_pathGraph_le_four (n m : ℕ) :
    (cycleGraph n □ pathGraph m).maxDegree ≤ 4 :=
  (maxDegree_boxProd_le (cycleGraph n) (pathGraph m)).trans
    (Nat.add_le_add (maxDegree_cycleGraph_le_two n) (maxDegree_pathGraph_le_two m))

/-- For all `n`, the prism graph `cycleGraph n □ pathGraph 2` has maximum degree at most `3`. -/
theorem maxDegree_cycleGraph_boxProd_pathGraph_two_le_three (n : ℕ) :
    (cycleGraph n □ pathGraph 2).maxDegree ≤ 3 :=
  (maxDegree_boxProd_le (cycleGraph n) (pathGraph 2)).trans
    (by have := maxDegree_cycleGraph_le_two n; rw [maxDegree_pathGraph_two]; omega)

/-- For all `n`, `cycleGraph n □ pathGraph 1` has maximum degree at most `2`. -/
theorem maxDegree_cycleGraph_boxProd_pathGraph_one_le_two (n : ℕ) :
    (cycleGraph n □ pathGraph 1).maxDegree ≤ 2 :=
  (maxDegree_boxProd_le (cycleGraph n) (pathGraph 1)).trans
    (by have := maxDegree_cycleGraph_le_two n; rw [maxDegree_pathGraph_one]; omega)

/-- For all `n, m`, the grid graph `pathGraph n □ pathGraph m` has maximum degree at most `4`. -/
theorem maxDegree_pathGraph_boxProd_pathGraph_le_four (n m : ℕ) :
    (pathGraph n □ pathGraph m).maxDegree ≤ 4 :=
  (maxDegree_boxProd_le (pathGraph n) (pathGraph m)).trans
    (Nat.add_le_add (maxDegree_pathGraph_le_two n) (maxDegree_pathGraph_le_two m))

/-- For all `m`, the ladder graph `pathGraph 2 □ pathGraph m` has maximum degree at most `3`. -/
theorem maxDegree_pathGraph_two_boxProd_pathGraph_le_three (m : ℕ) :
    (pathGraph 2 □ pathGraph m).maxDegree ≤ 3 :=
  (maxDegree_boxProd_le (pathGraph 2) (pathGraph m)).trans
    (by have := maxDegree_pathGraph_le_two m; rw [maxDegree_pathGraph_two]; omega)

/-- For all `m`, `pathGraph 1 □ pathGraph m` has maximum degree at most `2`. -/
theorem maxDegree_pathGraph_one_boxProd_pathGraph_le_two (m : ℕ) :
    (pathGraph 1 □ pathGraph m).maxDegree ≤ 2 :=
  (maxDegree_boxProd_le (pathGraph 1) (pathGraph m)).trans
    (by have := maxDegree_pathGraph_le_two m; rw [maxDegree_pathGraph_one]; omega)

end Degrees

/-! ### 3. Layer-Counting and Corner-Analysis Domination Lower Bounds -/

section LowerBounds

/-- When `10 ≤ n`, `cycleGraph n □ pathGraph 1` has domination number strictly greater than `3`. -/
theorem three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_one {n : ℕ} (hn : 10 ≤ n) :
    3 < (cycleGraph n □ pathGraph 1).dominationNumber := by
  have hcard := card_univ_le_mul_dominationNumber (cycleGraph n □ pathGraph 1)
  have hdeg := maxDegree_cycleGraph_boxProd_pathGraph_one_le_two n
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_one] at hcard
  have hmul : (cycleGraph n □ pathGraph 1).maxDegree + 1 ≤ 3 := by omega
  have hle : n ≤ 3 * (cycleGraph n □ pathGraph 1).dominationNumber :=
    hcard.trans (Nat.mul_le_mul_right _ hmul)
  omega

/-- When `10 ≤ m`, `pathGraph 1 □ pathGraph m` has domination number strictly greater than `3`. -/
theorem three_lt_dominationNumber_pathGraph_one_boxProd_pathGraph {m : ℕ} (hm : 10 ≤ m) :
    3 < (pathGraph 1 □ pathGraph m).dominationNumber := by
  have hcard := card_univ_le_mul_dominationNumber (pathGraph 1 □ pathGraph m)
  have hdeg := maxDegree_pathGraph_one_boxProd_pathGraph_le_two m
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul] at hcard
  have hmul : (pathGraph 1 □ pathGraph m).maxDegree + 1 ≤ 3 := by omega
  have hle : m ≤ 3 * (pathGraph 1 □ pathGraph m).dominationNumber :=
    hcard.trans (Nat.mul_le_mul_right _ hmul)
  omega

/-- In `G □ H`, the closed neighborhood of `(u, w)` restricted to fiber `j : W` has size
`(G.closedNeighborFinset u).card` when `j = w`, size `1` when `H.Adj w j`, and size `0`
otherwise. -/
private lemma card_closedNeighborFinset_boxProd_filter_snd {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (x : V × W) (j : W) :
    (((G □ H).closedNeighborFinset x).filter fun y ↦ y.2 = j).card ≤
      if x.2 = j then (G.closedNeighborFinset x.1).card else if H.Adj x.2 j then 1 else 0 := by
  split_ifs with hxj hadj
  · subst hxj
    have hsub : (((G □ H).closedNeighborFinset x).filter fun y ↦ y.2 = x.2) ⊆
        (G.closedNeighborFinset x.1).map
          ⟨fun v ↦ (v, x.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      intro ⟨v, w⟩ hy
      simp only [Finset.mem_filter, mem_closedNeighborFinset, boxProd_adj, Prod.ext_iff,
        Finset.mem_map] at hy ⊢
      refine ⟨v, ?_, rfl, hy.2.symm⟩
      rcases hy.1 with ⟨rfl, _⟩ | ⟨hadjG, _⟩ | ⟨hadjH, _⟩
      · exact Or.inl rfl
      · exact Or.inr hadjG
      · exact absurd (hy.2 ▸ hadjH) (H.loopless.irrefl x.2)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
  · have hsub : (((G □ H).closedNeighborFinset x).filter fun y ↦ y.2 = j) ⊆ {(x.1, j)} := by
      intro ⟨v, w⟩ hy
      simp only [Finset.mem_filter, mem_closedNeighborFinset, boxProd_adj, Prod.ext_iff,
        Finset.mem_singleton] at hy ⊢
      rcases hy.1 with ⟨rfl, rfl⟩ | ⟨_, hwx⟩ | ⟨_, hvx⟩
      · exact absurd hy.2 hxj
      · exact absurd (hwx.trans hy.2) hxj
      · exact ⟨hvx.symm, hy.2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨v, w⟩ hy
    simp only [Finset.mem_filter, mem_closedNeighborFinset, boxProd_adj, Prod.ext_iff] at hy
    rcases hy.1 with ⟨rfl, rfl⟩ | ⟨_, hwx⟩ | ⟨hadjH, _⟩
    · exact hxj hy.2
    · exact hxj (hwx.trans hy.2)
    · exact hadj (hy.2 ▸ hadjH)

/-- Fiber-covering inequality for `G □ H`: if `X` dominates `G □ H` and every vertex in `G` has
degree at most `2`, then for every `j : W`, `|V|` is at most `3` times the number of vertices of
`X` in layer `j` plus the number of vertices of `X` in adjacent layers `k` (`H.Adj k j`). -/
private lemma card_le_layer_count_of_isDominatingSet {V W : Type*} [Fintype V] [Finite W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hdegG : ∀ v : V, G.degree v ≤ 2)
    {X : Finset (V × W)} (hX : (G □ H).IsDominatingSet (X : Set (V × W))) (j : W) :
    Fintype.card V ≤
      3 * (X.filter fun x ↦ x.2 = j).card + (X.filter fun x ↦ H.Adj x.2 j).card := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have huniv := ((G □ H).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ X).mp hX
  rw [(G □ H).finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset X] at huniv
  have hlayer : (Finset.univ : Finset V).map
      ⟨fun v ↦ (v, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ⊆
      (Finset.univ : Finset (V × W)).filter fun y ↦ y.2 = j := by
    intro y hy
    simp only [Finset.mem_map] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcardV : Fintype.card V ≤
      (((X.biUnion (G □ H).closedNeighborFinset).filter fun y ↦ y.2 = j)).card := by
    rw [huniv]
    calc Fintype.card V = ((Finset.univ : Finset V).map
          ⟨fun v ↦ (v, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := by simp
      _ ≤ ((Finset.univ : Finset (V × W)).filter fun y ↦ y.2 = j).card :=
          Finset.card_le_card hlayer
  rw [Finset.filter_biUnion] at hcardV
  have hsum : (X.biUnion fun x ↦
      ((G □ H).closedNeighborFinset x).filter fun y ↦ y.2 = j).card ≤
      ∑ x ∈ X, (if x.2 = j then 3 else if H.Adj x.2 j then 1 else 0) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ ↦ ?_)
    refine (card_closedNeighborFinset_boxProd_filter_snd G H x j).trans ?_
    split_ifs with hxj
    · exact (card_closedNeighborFinset_le_degree_add_one G x.1).trans
        (Nat.add_le_add_right (hdegG x.1) 1)
    · exact le_rfl
    · exact le_rfl
  have hrhs : ∑ x ∈ X, (if x.2 = j then 3 else if H.Adj x.2 j then 1 else 0) =
      3 * (X.filter fun x ↦ x.2 = j).card + (X.filter fun x ↦ H.Adj x.2 j).card := by
    have hsplit : ∀ x : V × W,
        (if x.2 = j then 3 else if H.Adj x.2 j then 1 else 0) =
          (if x.2 = j then 3 else 0) + (if H.Adj x.2 j then 1 else 0) := by
      intro x
      split_ifs with h1 h2
      · exact absurd (h1 ▸ h2) (H.loopless.irrefl j)
      · rfl
      · rfl
      · rfl
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm _ 3, mul_one]
  exact hcardV.trans (hsum.trans_eq hrhs)

/-- Layer-counting lower bound on `cycleGraph n □ pathGraph 2`: for all `n ≥ 6`,
`3 < (cycleGraph n □ pathGraph 2).dominationNumber`. -/
theorem three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 6 ≤ n) :
    3 < (cycleGraph n □ pathGraph 2).dominationNumber := by
  classical
  obtain ⟨X, hX, hcard⟩ :=
    (cycleGraph n □ pathGraph 2).exists_isDominatingSet_card_eq_dominationNumber
  by_contra hle
  have hXle : X.card ≤ 3 := by omega
  let a := (X.filter fun x ↦ x.2 = (0 : Fin 2)).card
  let b := (X.filter fun x ↦ x.2 = (1 : Fin 2)).card
  have hab : a + b = X.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
      rw [h0] at h1; exact Fin.zero_ne_one h1)]
    congr 1; ext ⟨i, j⟩; fin_cases j <;> simp
  have hb_eq : (X.filter fun x ↦ (pathGraph 2).Adj x.2 (0 : Fin 2)).card = b := by
    congr 1; ext ⟨i, j⟩; fin_cases j <;> simp [pathGraph_adj]
  have ha_eq : (X.filter fun x ↦ (pathGraph 2).Adj x.2 (1 : Fin 2)).card = a := by
    congr 1; ext ⟨i, j⟩; fin_cases j <;> simp [pathGraph_adj]
  have h0 := card_le_layer_count_of_isDominatingSet degree_cycleGraph_le_two hX (0 : Fin 2)
  have h1 := card_le_layer_count_of_isDominatingSet degree_cycleGraph_le_two hX (1 : Fin 2)
  rw [Fintype.card_fin, hb_eq] at h0
  rw [Fintype.card_fin, ha_eq] at h1
  change n ≤ 3 * a + b at h0
  change n ≤ 3 * b + a at h1
  omega

/-- Layer-counting lower bound on `pathGraph 2 □ pathGraph m`: for all `m ≥ 6`,
`3 < (pathGraph 2 □ pathGraph m).dominationNumber`. -/
theorem three_lt_dominationNumber_pathGraph_two_boxProd_pathGraph {m : ℕ} (hm : 6 ≤ m) :
    3 < (pathGraph 2 □ pathGraph m).dominationNumber := by
  have hsub : pathGraph m □ pathGraph 2 ≤ cycleGraph m □ pathGraph 2 := by
    intro x y hadj
    rw [boxProd_adj] at hadj ⊢
    exact hadj.imp (fun h ↦ ⟨pathGraph_le_cycleGraph h.1, h.2⟩) id
  calc 3 < (cycleGraph m □ pathGraph 2).dominationNumber :=
        three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_two hm
    _ ≤ (pathGraph m □ pathGraph 2).dominationNumber := dominationNumber_anti hsub
    _ = (pathGraph 2 □ pathGraph m).dominationNumber :=
        (boxProdComm (pathGraph m) (pathGraph 2)).dominationNumber_eq

/-- Layer-counting lower bound on `cycleGraph n □ pathGraph 3`: for all `n ≥ 5`,
`3 < (cycleGraph n □ pathGraph 3).dominationNumber`. -/
theorem three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_three {n : ℕ} (hn : 5 ≤ n) :
    3 < (cycleGraph n □ pathGraph 3).dominationNumber := by
  classical
  obtain ⟨X, hX, hcard⟩ :=
    (cycleGraph n □ pathGraph 3).exists_isDominatingSet_card_eq_dominationNumber
  by_contra hle
  have hXle : X.card ≤ 3 := by omega
  let a := (X.filter fun x ↦ x.2 = (0 : Fin 3)).card
  let b := (X.filter fun x ↦ x.2 = (1 : Fin 3)).card
  let c := (X.filter fun x ↦ x.2 = (2 : Fin 3)).card
  have habc : a + b + c = X.card := by
    have hd01 : Disjoint (X.filter fun x ↦ x.2 = (0 : Fin 3))
        (X.filter fun x ↦ x.2 = (1 : Fin 3)) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
        have : (0 : Fin 3) ≠ 1 := by decide
        exact this (h0.symm.trans h1)
    have hd012 : Disjoint ((X.filter fun x ↦ x.2 = (0 : Fin 3)) ∪
        (X.filter fun x ↦ x.2 = (1 : Fin 3))) (X.filter fun x ↦ x.2 = (2 : Fin 3)) := by
      rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ ?_,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ?_⟩
      · have : (0 : Fin 3) ≠ 2 := by decide
        exact this (h0.symm.trans h2)
      · have : (1 : Fin 3) ≠ 2 := by decide
        exact this (h1.symm.trans h2)
    have hunion : (X.filter fun x ↦ x.2 = (0 : Fin 3)) ∪
        (X.filter fun x ↦ x.2 = (1 : Fin 3)) ∪ (X.filter fun x ↦ x.2 = (2 : Fin 3)) = X := by
      ext ⟨i, j⟩; fin_cases j <;> simp
    calc a + b + c = ((X.filter fun x ↦ x.2 = (0 : Fin 3)) ∪
          (X.filter fun x ↦ x.2 = (1 : Fin 3))).card + c := by
          rw [Finset.card_union_of_disjoint hd01]
      _ = ((X.filter fun x ↦ x.2 = (0 : Fin 3)) ∪
          (X.filter fun x ↦ x.2 = (1 : Fin 3)) ∪
          (X.filter fun x ↦ x.2 = (2 : Fin 3))).card := by
          rw [Finset.card_union_of_disjoint hd012]
      _ = X.card := by rw [hunion]
  have hb0 : (X.filter fun x ↦ (pathGraph 3).Adj x.2 (0 : Fin 3)).card = b := by
    congr 1; ext ⟨i, j⟩; fin_cases j <;> simp [pathGraph_adj]
  have hb2 : (X.filter fun x ↦ (pathGraph 3).Adj x.2 (2 : Fin 3)).card = b := by
    congr 1; ext ⟨i, j⟩; fin_cases j <;> simp [pathGraph_adj]
  have h0 := card_le_layer_count_of_isDominatingSet degree_cycleGraph_le_two hX (0 : Fin 3)
  have h2 := card_le_layer_count_of_isDominatingSet degree_cycleGraph_le_two hX (2 : Fin 3)
  rw [Fintype.card_fin, hb0] at h0
  rw [Fintype.card_fin, hb2] at h2
  change n ≤ 3 * a + b at h0
  change n ≤ 3 * c + b at h2
  omega

/-- Maximum-degree counting lower bound on `cycleGraph n □ pathGraph m`: for `4 ≤ n` and `4 ≤ m`,
`3 < (cycleGraph n □ pathGraph m).dominationNumber`. -/
theorem three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_of_four_le {n m : ℕ}
    (hn : 4 ≤ n) (hm : 4 ≤ m) :
    3 < (cycleGraph n □ pathGraph m).dominationNumber := by
  have hcard := card_univ_le_mul_dominationNumber (cycleGraph n □ pathGraph m)
  have hdeg := maxDegree_cycleGraph_boxProd_pathGraph_le_four n m
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have h16 : 16 ≤ n * m := Nat.mul_le_mul hn hm
  have hmul : (cycleGraph n □ pathGraph m).maxDegree + 1 ≤ 5 := by omega
  have hle : 16 ≤ 5 * (cycleGraph n □ pathGraph m).dominationNumber :=
    h16.trans (hcard.trans (Nat.mul_le_mul_right _ hmul))
  omega

/-- Maximum-degree counting lower bound on `pathGraph n □ pathGraph m`: for `4 ≤ n` and `4 ≤ m`,
`3 < (pathGraph n □ pathGraph m).dominationNumber`. -/
theorem three_lt_dominationNumber_pathGraph_boxProd_pathGraph_of_four_le {n m : ℕ}
    (hn : 4 ≤ n) (hm : 4 ≤ m) :
    3 < (pathGraph n □ pathGraph m).dominationNumber := by
  have hsub : pathGraph n □ pathGraph m ≤ cycleGraph n □ pathGraph m := by
    intro x y hadj
    rw [boxProd_adj] at hadj ⊢
    exact hadj.imp (fun h ↦ ⟨pathGraph_le_cycleGraph h.1, h.2⟩) id
  exact (three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_of_four_le hn hm).trans_le
    (dominationNumber_anti hsub)

/-- Corner-neighborhood analysis on `pathGraph 3 □ pathGraph 4`: no `3`-element vertex subset
dominates all `12` vertices, so `3 < (pathGraph 3 □ pathGraph 4).dominationNumber`. -/
theorem three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph_four :
    3 < (pathGraph 3 □ pathGraph 4).dominationNumber := by
  classical
  obtain ⟨X, hX, hcard⟩ :=
    (pathGraph 3 □ pathGraph 4).exists_isDominatingSet_card_eq_dominationNumber
  by_contra hle
  have hXle : X.card ≤ 3 := by omega
  have hcov : ∀ u : Fin 3 × Fin 4, ∃ x ∈ X, (pathGraph 3 □ pathGraph 4).Adj u x ∨ u = x := by
    intro u
    by_cases hu : u ∈ X
    · exact ⟨u, hu, Or.inr rfl⟩
    · obtain ⟨x, hx, hadj⟩ := hX u hu
      exact ⟨x, hx, Or.inl hadj⟩
  let v10 : Fin 3 × Fin 4 := (1, 0)
  let v13 : Fin 3 × Fin 4 := (1, 3)
  have hN00 : ∀ x : Fin 3 × Fin 4,
      ((pathGraph 3 □ pathGraph 4).Adj (0, 0) x ∨ (0, 0) = x) →
        (x = (0, 0) ∨ x = (0, 1)) ∨ x = (1, 0) := by
    rintro ⟨i, j⟩ h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  have hN20 : ∀ x : Fin 3 × Fin 4,
      ((pathGraph 3 □ pathGraph 4).Adj (2, 0) x ∨ (2, 0) = x) →
        (x = (2, 0) ∨ x = (2, 1)) ∨ x = (1, 0) := by
    rintro ⟨i, j⟩ h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  have hN03 : ∀ x : Fin 3 × Fin 4,
      ((pathGraph 3 □ pathGraph 4).Adj (0, 3) x ∨ (0, 3) = x) →
        (x = (0, 3) ∨ x = (0, 2)) ∨ x = (1, 3) := by
    rintro ⟨i, j⟩ h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  have hN23 : ∀ x : Fin 3 × Fin 4,
      ((pathGraph 3 □ pathGraph 4).Adj (2, 3) x ∨ (2, 3) = x) →
        (x = (2, 3) ∨ x = (2, 2)) ∨ x = (1, 3) := by
    rintro ⟨i, j⟩ h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  obtain ⟨x00, hx00, hc00⟩ := hcov (0, 0)
  obtain ⟨x20, hx20, hc20⟩ := hcov (2, 0)
  obtain ⟨x03, hx03, hc03⟩ := hcov (0, 3)
  obtain ⟨x23, hx23, hc23⟩ := hcov (2, 3)
  have m00 := hN00 x00 hc00
  have m20 := hN20 x20 hc20
  have m03 := hN03 x03 hc03
  have m23 := hN23 x23 hc23
  by_cases h10 : v10 ∈ X <;> by_cases h13 : v13 ∈ X
  · -- Both `(1, 0)` and `(1, 3)` belong to `X`: the remaining at-most-one vertex in `X` cannot
    -- simultaneously cover `(0, 1)`, `(0, 2)`, and `(2, 1)`.
    have hrem : (X.erase v10 |>.erase v13).card ≤ 1 := by
      have hne : v13 ≠ v10 := by decide
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, h13⟩),
        Finset.card_erase_of_mem h10]
      omega
    have hex : ∀ u : Fin 3 × Fin 4,
        u ∈ ({(0, 1), (0, 2), (2, 1)} : Finset (Fin 3 × Fin 4)) →
        ∃ z ∈ (X.erase v10 |>.erase v13), (pathGraph 3 □ pathGraph 4).Adj u z ∨ u = z := by
      intro u hu
      obtain ⟨x, hx, hux⟩ := hcov u
      refine ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx⟩⟩, hux⟩
      · rintro rfl
        rcases u with ⟨ui, uj⟩
        fin_cases ui <;> fin_cases uj <;> revert hu hux <;> decide
      · rintro rfl
        rcases u with ⟨ui, uj⟩
        fin_cases ui <;> fin_cases uj <;> revert hu hux <;> decide
    obtain ⟨z, hz, hz01⟩ := hex (0, 1) (by decide)
    have hzeq : ∀ w ∈ (X.erase v10 |>.erase v13), w = z := fun w hw ↦
      Finset.card_le_one.mp hrem w hw z hz
    obtain ⟨z2, hz2, hz02⟩ := hex (0, 2) (by decide)
    obtain ⟨z3, hz3, hz21⟩ := hex (2, 1) (by decide)
    rw [hzeq z2 hz2] at hz02
    rw [hzeq z3 hz3] at hz21
    rcases z with ⟨zi, zj⟩
    fin_cases zi <;> fin_cases zj <;> revert hz01 hz02 hz21 <;> decide
  · -- `v10 ∈ X` and `v13 ∉ X`: `X` must equal `{v10, x03, x23}`.
    have hx03' : x03 = (0, 3) ∨ x03 = (0, 2) := m03.resolve_right fun h ↦ by
      rcases h; exact h13 hx03
    have hx23' : x23 = (2, 3) ∨ x23 = (2, 2) := m23.resolve_right fun h ↦ by
      rcases h; exact h13 hx23
    have hsub : {v10, x03, x23} ⊆ X := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard3 : ({v10, x03, x23} : Finset (Fin 3 × Fin 4)).card = 3 := by
      rcases hx03' with rfl | rfl <;> rcases hx23' with rfl | rfl <;> decide
    have hXeq : X = {v10, x03, x23} :=
      (Finset.eq_of_subset_of_card_le hsub (hXle.trans_eq hcard3.symm)).symm
    obtain ⟨⟨yi01, yj01⟩, hy01, hc01⟩ := hcov (0, 1)
    obtain ⟨⟨yi21, yj21⟩, hy21, hc21⟩ := hcov (2, 1)
    obtain ⟨⟨yi13, yj13⟩, hy13, hc13⟩ := hcov (1, 3)
    rw [hXeq] at hy01 hy21 hy13
    rcases hx03' with rfl | rfl <;> rcases hx23' with rfl | rfl
    · fin_cases yi01 <;> fin_cases yj01 <;> revert hy01 hc01 <;> decide
    · fin_cases yi01 <;> fin_cases yj01 <;> revert hy01 hc01 <;> decide
    · fin_cases yi21 <;> fin_cases yj21 <;> revert hy21 hc21 <;> decide
    · fin_cases yi13 <;> fin_cases yj13 <;> revert hy13 hc13 <;> decide
  · -- `v10 ∉ X` and `v13 ∈ X`: `X` must equal `{v13, x00, x20}`.
    have hx00' : x00 = (0, 0) ∨ x00 = (0, 1) := m00.resolve_right fun h ↦ by
      rcases h; exact h10 hx00
    have hx20' : x20 = (2, 0) ∨ x20 = (2, 1) := m20.resolve_right fun h ↦ by
      rcases h; exact h10 hx20
    have hsub : {v13, x00, x20} ⊆ X := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard3 : ({v13, x00, x20} : Finset (Fin 3 × Fin 4)).card = 3 := by
      rcases hx00' with rfl | rfl <;> rcases hx20' with rfl | rfl <;> decide
    have hXeq : X = {v13, x00, x20} :=
      (Finset.eq_of_subset_of_card_le hsub (hXle.trans_eq hcard3.symm)).symm
    obtain ⟨⟨yi02, yj02⟩, hy02, hc02⟩ := hcov (0, 2)
    obtain ⟨⟨yi22, yj22⟩, hy22, hc22⟩ := hcov (2, 2)
    obtain ⟨⟨yi10, yj10⟩, hy10, hc10⟩ := hcov (1, 0)
    rw [hXeq] at hy02 hy22 hy10
    rcases hx00' with rfl | rfl <;> rcases hx20' with rfl | rfl
    · fin_cases yi02 <;> fin_cases yj02 <;> revert hy02 hc02 <;> decide
    · fin_cases yi02 <;> fin_cases yj02 <;> revert hy02 hc02 <;> decide
    · fin_cases yi22 <;> fin_cases yj22 <;> revert hy22 hc22 <;> decide
    · fin_cases yi10 <;> fin_cases yj10 <;> revert hy10 hc10 <;> decide
  · -- Neither `v10` nor `v13` belongs to `X`: `x00, x20, x03, x23` give `4` distinct vertices.
    have hx00' : x00 = (0, 0) ∨ x00 = (0, 1) := m00.resolve_right fun h ↦ by
      rcases h; exact h10 hx00
    have hx20' : x20 = (2, 0) ∨ x20 = (2, 1) := m20.resolve_right fun h ↦ by
      rcases h; exact h10 hx20
    have hx03' : x03 = (0, 3) ∨ x03 = (0, 2) := m03.resolve_right fun h ↦ by
      rcases h; exact h13 hx03
    have hx23' : x23 = (2, 3) ∨ x23 = (2, 2) := m23.resolve_right fun h ↦ by
      rcases h; exact h13 hx23
    have hsub : {x00, x20, x03, x23} ⊆ X := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({x00, x20, x03, x23} : Finset (Fin 3 × Fin 4)).card = 4 := by
      rcases hx00' with rfl | rfl <;> rcases hx20' with rfl | rfl <;>
        rcases hx03' with rfl | rfl <;> rcases hx23' with rfl | rfl <;> decide
    have h4le : 4 ≤ X.card := by
      calc 4 = ({x00, x20, x03, x23} : Finset (Fin 3 × Fin 4)).card := hcard4.symm
        _ ≤ X.card := Finset.card_le_card hsub
    omega

/-- Degree-4 forcing on `pathGraph 3 □ pathGraph 5`: only `(1, 1), (1, 2), (1, 3)` have closed
neighborhood of size `5`, so any dominating set of size `≤ 3` for the `15` vertices must equal
`{(1, 1), (1, 2), (1, 3)}`, which misses `(0, 0)`. Thus
`3 < (pathGraph 3 □ pathGraph 5).dominationNumber`. -/
theorem three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph_five :
    3 < (pathGraph 3 □ pathGraph 5).dominationNumber := by
  classical
  obtain ⟨X, hX, hcard⟩ :=
    (pathGraph 3 □ pathGraph 5).exists_isDominatingSet_card_eq_dominationNumber
  by_contra hle
  have hXle : X.card ≤ 3 := by omega
  have hsum : 15 ≤ ∑ v ∈ X, ((pathGraph 3 □ pathGraph 5).closedNeighborFinset v).card := by
    simpa using card_univ_le_sum_card_closedNeighborFinset_of_isDominatingSet hX
  have hdeg5 : ∀ v : Fin 3 × Fin 5,
      ((pathGraph 3 □ pathGraph 5).closedNeighborFinset v).card ≤ 5 := fun v ↦
    (card_closedNeighborFinset_le_maxDegree_add_one (pathGraph 3 □ pathGraph 5) v).trans
      (Nat.add_le_add_right (maxDegree_pathGraph_boxProd_pathGraph_le_four 3 5) 1)
  have hdeg4_outside : ∀ v : Fin 3 × Fin 5,
      v ∉ ({(1, 1), (1, 2), (1, 3)} : Finset (Fin 3 × Fin 5)) →
        ((pathGraph 3 □ pathGraph 5).closedNeighborFinset v).card ≤ 4 := by
    rintro ⟨i, j⟩ hv
    rw [card_closedNeighborFinset_eq_degree_add_one]
    fin_cases i <;> fin_cases j <;> revert hv <;> decide
  have hsub : X ⊆ {(1, 1), (1, 2), (1, 3)} := by
    intro v hv
    by_contra hvnot
    have hsplit := Finset.add_sum_erase X
      (fun x ↦ ((pathGraph 3 □ pathGraph 5).closedNeighborFinset x).card) hv
    have herase_card : (X.erase v).card ≤ 2 := by
      rw [Finset.card_erase_of_mem hv]; omega
    have herase_sum : ∑ x ∈ X.erase v,
        ((pathGraph 3 □ pathGraph 5).closedNeighborFinset x).card ≤ 10 :=
      (Finset.sum_le_sum fun x _ ↦ hdeg5 x).trans (by simp; omega)
    have hv4 := hdeg4_outside v hvnot
    omega
  have hnot00 : ((0 : Fin 3), (0 : Fin 5)) ∉ (X : Set (Fin 3 × Fin 5)) := fun h00 ↦ by
    have := hsub h00; revert this; decide
  obtain ⟨⟨wi, wj⟩, hw, hadj⟩ := hX (0, 0) hnot00
  have hw' := hsub hw
  fin_cases wi <;> fin_cases wj <;> revert hw' hadj <;> decide

/-- For all `m ≥ 4`, `3 < (pathGraph 3 □ pathGraph m).dominationNumber`. -/
theorem three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph {m : ℕ} (hm : 4 ≤ m) :
    3 < (pathGraph 3 □ pathGraph m).dominationNumber :=
  three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph_four.trans_le
    (dominationNumber_boxProd_pathGraph_mono_right (pathGraph 3) hm)

end LowerBounds

/-! ### 4. Explicit Dominating Witnesses and Exact Small-Grid Classifications -/

section Classifications

/-- Explicit `3`-vertex dominating set `{(0, 1), (2, 0), (2, 2)}` showing
`(cycleGraph 4 □ pathGraph 3).dominationNumber ≤ 3`. -/
theorem dominationNumber_cycleGraph_four_boxProd_pathGraph_three_le_three :
    (cycleGraph 4 □ pathGraph 3).dominationNumber ≤ 3 := by
  let S : Finset (Fin 4 × Fin 3) := {(0, 1), (2, 0), (2, 2)}
  have hdom : (cycleGraph 4 □ pathGraph 3).IsDominatingSet (S : Set (Fin 4 × Fin 3)) := by
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact ⟨(2, 0), by simp [S], by decide⟩
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact ⟨(2, 2), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(2, 0), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(2, 0), by simp [S], by decide⟩
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact ⟨(2, 2), by simp [S], by decide⟩
  exact ((cycleGraph 4 □ pathGraph 3).dominationNumber_le_of_isDominatingSet hdom).trans
    (by decide)

/-- Explicit `3`-vertex dominating set `{(0, 0), (1, 0), (3, 1)}` showing
`(cycleGraph 5 □ pathGraph 2).dominationNumber ≤ 3`. -/
theorem dominationNumber_cycleGraph_five_boxProd_pathGraph_two_le_three :
    (cycleGraph 5 □ pathGraph 2).dominationNumber ≤ 3 := by
  let S : Finset (Fin 5 × Fin 2) := {(0, 0), (1, 0), (3, 1)}
  have hdom : (cycleGraph 5 □ pathGraph 2).IsDominatingSet (S : Set (Fin 5 × Fin 2)) := by
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 0), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(1, 0), by simp [S], by decide⟩
    · exact ⟨(1, 0), by simp [S], by decide⟩
    · exact ⟨(3, 1), by simp [S], by decide⟩
    · exact ⟨(3, 1), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 0), by simp [S], by decide⟩
    · exact ⟨(3, 1), by simp [S], by decide⟩
  exact ((cycleGraph 5 □ pathGraph 2).dominationNumber_le_of_isDominatingSet hdom).trans
    (by decide)

/-- Explicit `3`-vertex dominating set `{(0, 1), (0, 4), (0, 7)}` showing
`(pathGraph 1 □ pathGraph 9).dominationNumber ≤ 3`. -/
theorem dominationNumber_pathGraph_one_boxProd_pathGraph_nine_le_three :
    (pathGraph 1 □ pathGraph 9).dominationNumber ≤ 3 := by
  let S : Finset (Fin 1 × Fin 9) := {(0, 1), (0, 4), (0, 7)}
  have hdom : (pathGraph 1 □ pathGraph 9).IsDominatingSet (S : Set (Fin 1 × Fin 9)) := by
    rintro ⟨i, j⟩ hij
    fin_cases i
    fin_cases j
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact ⟨(0, 4), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 4), by simp [S], by decide⟩
    · exact ⟨(0, 7), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 7), by simp [S], by decide⟩
  exact ((pathGraph 1 □ pathGraph 9).dominationNumber_le_of_isDominatingSet hdom).trans
    (by decide)

/-- For `1 ≤ n ≤ 9`, `(cycleGraph n □ pathGraph 1).dominationNumber ≤ 3`. -/
theorem dominationNumber_cycleGraph_boxProd_pathGraph_one_le_three {n : ℕ}
    (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    (cycleGraph n □ pathGraph 1).dominationNumber ≤ 3 := by
  have hsub : pathGraph n □ pathGraph 1 ≤ cycleGraph n □ pathGraph 1 := by
    intro x y hadj
    rw [boxProd_adj] at hadj ⊢
    exact hadj.imp (fun h ↦ ⟨pathGraph_le_cycleGraph h.1, h.2⟩) id
  have _ : NeZero n := ⟨by omega⟩
  calc (cycleGraph n □ pathGraph 1).dominationNumber
      ≤ (pathGraph n □ pathGraph 1).dominationNumber := dominationNumber_anti hsub
    _ = (pathGraph 1 □ pathGraph n).dominationNumber :=
        (boxProdComm (pathGraph n) (pathGraph 1)).dominationNumber_eq
    _ ≤ (pathGraph 1 □ pathGraph 9).dominationNumber :=
        dominationNumber_boxProd_pathGraph_mono_right (pathGraph 1) hn9
    _ ≤ 3 := dominationNumber_pathGraph_one_boxProd_pathGraph_nine_le_three

/-- Explicit `3`-vertex dominating set `{(0, 0), (1, 2), (0, 4)}` showing
`(pathGraph 2 □ pathGraph 5).dominationNumber ≤ 3`. -/
theorem dominationNumber_pathGraph_two_boxProd_pathGraph_five_le_three :
    (pathGraph 2 □ pathGraph 5).dominationNumber ≤ 3 := by
  let S : Finset (Fin 2 × Fin 5) := {(0, 0), (1, 2), (0, 4)}
  have hdom : (pathGraph 2 □ pathGraph 5).IsDominatingSet (S : Set (Fin 2 × Fin 5)) := by
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 0), by simp [S], by decide⟩
    · exact ⟨(1, 2), by simp [S], by decide⟩
    · exact ⟨(0, 4), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 0), by simp [S], by decide⟩
    · exact ⟨(1, 2), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(1, 2), by simp [S], by decide⟩
    · exact ⟨(0, 4), by simp [S], by decide⟩
  exact ((pathGraph 2 □ pathGraph 5).dominationNumber_le_of_isDominatingSet hdom).trans
    (by decide)

/-- Explicit `3`-vertex dominating set `{(0, 1), (1, 1), (2, 1)}` showing
`(pathGraph 3 □ pathGraph 3).dominationNumber ≤ 3`. -/
theorem dominationNumber_pathGraph_three_boxProd_pathGraph_three_le_three :
    (pathGraph 3 □ pathGraph 3).dominationNumber ≤ 3 := by
  let S : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 1), (2, 1)}
  have hdom : (pathGraph 3 □ pathGraph 3).IsDominatingSet (S : Set (Fin 3 × Fin 3)) := by
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(0, 1), by simp [S], by decide⟩
    · exact ⟨(1, 1), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(1, 1), by simp [S], by decide⟩
    · exact ⟨(2, 1), by simp [S], by decide⟩
    · exact absurd (by simp [S]) hij
    · exact ⟨(2, 1), by simp [S], by decide⟩
  exact ((pathGraph 3 □ pathGraph 3).dominationNumber_le_of_isDominatingSet hdom).trans
    (by decide)

/-- Classification of cylinder graphs `cycleGraph n □ pathGraph m` (`n ≥ 4`, `m ≥ 1`) with
domination number at most `3`:
`(cycleGraph n □ pathGraph m).dominationNumber ≤ 3` if and only if `(n = 4 ∧ 1 ≤ m ∧ m ≤ 3)`,
`(n = 5 ∧ 1 ≤ m ∧ m ≤ 2)`, or `(6 ≤ n ∧ n ≤ 9 ∧ m = 1)`. -/
theorem dominationNumber_cycleGraph_boxProd_pathGraph_le_three {n m : ℕ}
    (hn : 4 ≤ n) (hm : 1 ≤ m) :
    (cycleGraph n □ pathGraph m).dominationNumber ≤ 3 ↔
      (n = 4 ∧ 1 ≤ m ∧ m ≤ 3) ∨ (n = 5 ∧ 1 ≤ m ∧ m ≤ 2) ∨ (6 ≤ n ∧ n ≤ 9 ∧ m = 1) := by
  refine ⟨fun hle ↦ ?_, fun hcond ↦ ?_⟩
  · by_cases hm4 : 4 ≤ m
    · exact absurd (three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_of_four_le hn hm4)
        (by omega)
    · have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm_cases with rfl | rfl | rfl
      · by_cases hn10 : 10 ≤ n
        · exact absurd (three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_one hn10) (by omega)
        · omega
      · by_cases hn6 : 6 ≤ n
        · exact absurd (three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_two hn6) (by omega)
        · omega
      · by_cases hn5 : 5 ≤ n
        · exact absurd (three_lt_dominationNumber_cycleGraph_boxProd_pathGraph_three hn5) (by omega)
        · omega
  · rcases hcond with ⟨rfl, _, hm3⟩ | ⟨rfl, _, hm2⟩ | ⟨hn6, hn9, rfl⟩
    · exact (dominationNumber_boxProd_pathGraph_mono_right (cycleGraph 4) hm3).trans
        dominationNumber_cycleGraph_four_boxProd_pathGraph_three_le_three
    · exact (dominationNumber_boxProd_pathGraph_mono_right (cycleGraph 5) hm2).trans
        dominationNumber_cycleGraph_five_boxProd_pathGraph_two_le_three
    · exact dominationNumber_cycleGraph_boxProd_pathGraph_one_le_three (by omega) hn9

/-- Classification of rectangular grid graphs `pathGraph n □ pathGraph m` (`1 ≤ n ≤ m`) with
domination number at most `3`:
`(pathGraph n □ pathGraph m).dominationNumber ≤ 3` if and only if `(n = 1 ∧ 1 ≤ m ∧ m ≤ 9)`,
`(n = 2 ∧ 2 ≤ m ∧ m ≤ 5)`, or `(n = 3 ∧ m = 3)`. -/
theorem dominationNumber_pathGraph_boxProd_pathGraph_le_three {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) :
    (pathGraph n □ pathGraph m).dominationNumber ≤ 3 ↔
      (n = 1 ∧ 1 ≤ m ∧ m ≤ 9) ∨ (n = 2 ∧ 2 ≤ m ∧ m ≤ 5) ∨ (n = 3 ∧ m = 3) := by
  refine ⟨fun hle ↦ ?_, fun hcond ↦ ?_⟩
  · by_cases hn4 : 4 ≤ n
    · exact absurd (three_lt_dominationNumber_pathGraph_boxProd_pathGraph_of_four_le hn4
        (hn4.trans hnm)) (by omega)
    · have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn_cases with rfl | rfl | rfl
      · by_cases hm10 : 10 ≤ m
        · exact absurd (three_lt_dominationNumber_pathGraph_one_boxProd_pathGraph hm10) (by omega)
        · omega
      · by_cases hm6 : 6 ≤ m
        · exact absurd (three_lt_dominationNumber_pathGraph_two_boxProd_pathGraph hm6) (by omega)
        · omega
      · by_cases hm4 : 4 ≤ m
        · exact absurd (three_lt_dominationNumber_pathGraph_three_boxProd_pathGraph hm4) (by omega)
        · omega
  · rcases hcond with ⟨rfl, _, hm9⟩ | ⟨rfl, _, hm5⟩ | ⟨rfl, rfl⟩
    · exact (dominationNumber_boxProd_pathGraph_mono_right (pathGraph 1) hm9).trans
        dominationNumber_pathGraph_one_boxProd_pathGraph_nine_le_three
    · exact (dominationNumber_boxProd_pathGraph_mono_right (pathGraph 2) hm5).trans
        dominationNumber_pathGraph_two_boxProd_pathGraph_five_le_three
    · exact dominationNumber_pathGraph_three_boxProd_pathGraph_three_le_three

/-- Equivalent statement of `dominationNumber_pathGraph_boxProd_pathGraph_le_three` directly on
`Combinatorics.Grid.rectGridGraph n m` (`1 ≤ n ≤ m`). -/
theorem dominationNumber_rectGridGraph_le_three {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (Combinatorics.Grid.rectGridGraph n m).dominationNumber ≤ 3 ↔
      (n = 1 ∧ 1 ≤ m ∧ m ≤ 9) ∨ (n = 2 ∧ 2 ≤ m ∧ m ≤ 5) ∨ (n = 3 ∧ m = 3) := by
  rw [(Combinatorics.Grid.rectGridIsoBoxProd n m).dominationNumber_eq]
  exact dominationNumber_pathGraph_boxProd_pathGraph_le_three hn hnm

end Classifications

end Papers.arxiv_2207_03203
