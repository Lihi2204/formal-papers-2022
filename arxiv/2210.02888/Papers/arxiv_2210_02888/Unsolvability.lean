module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Arauza Rivera, Matt McClinton, David
   Smith, "A Mathematical Foundation for the Numberlink Game", arXiv:2210.02888 (v1),
   https://arxiv.org/abs/2210.02888. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02888.Configurations

/-!
# Unsolvability Criteria and Small-Grid Solution Classifications

This module formalizes the unsolvability criteria and concrete small-grid examples of Andrea Arauza
Rivera, Matt McClinton, and David Smith, *A Mathematical Foundation for the Numberlink Game*
(`arXiv:2210.02888v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_02888.unsolvable_of_isolated_node`,
  `Papers.arxiv_2210_02888.unsolvable_of_isolated_node_of_two_le_card`,
  `Papers.arxiv_2210_02888.unsolvable_of_odd_sum_magn`,
  `Papers.arxiv_2210_02888.unsolvable_of_neighbor_magn_sum_lt`,
  `Papers.arxiv_2210_02888.unsolvable_of_all_completions_disconnected`,
  `Papers.arxiv_2210_02888.unsolvable_of_magn_gt_mul_k`,
  `Papers.arxiv_2210_02888.unsolvable_of_incompatible_nodes`,
  `Papers.arxiv_2210_02888.unsolvable_of_proposition`:
  sufficient conditions guaranteeing that a numbered $k$-grid has no solution.
- `Papers.arxiv_2210_02888.isolatedExampleGrid`,
  `Papers.arxiv_2210_02888.oddSumExampleGrid`,
  `Papers.arxiv_2210_02888.neighborSumLtExampleGrid`,
  `Papers.arxiv_2210_02888.bottleneckLineGrid`,
  `Papers.arxiv_2210_02888.incompatibleExampleGrid`,
  `Papers.arxiv_2210_02888.incompatibleExampleGrid_isInitial`:
  concrete non-degenerate `IsInitial` witness grids covering all six parts of the proposition.
- `Papers.arxiv_2210_02888.twoByTwoNodes`, `Papers.arxiv_2210_02888.twoByTwoGrid`,
  `Papers.arxiv_2210_02888.twoByTwoGrid_isInitial`,
  `Papers.arxiv_2210_02888.twoByTwoCycleGrid`,
  `Papers.arxiv_2210_02888.solves_twoByTwoGrid_iff`:
  complete classification of solutions to uniform $2 \times 2$ numbered $k$-grids, together with the
  specialized solvability, unsolvability, unique-solution, two-solution, and three-solution theorems
  for $m \in \{2, 3, 4\}$ and $k \in \{1, 2, 3\}$.
- `Papers.arxiv_2210_02888.example1Grid`, `Papers.arxiv_2210_02888.example1Solution`,
  `Papers.arxiv_2210_02888.example1Grid_isSolvable`:
  the $3 \times 3$ punctured $2$-grid puzzle and its explicit verified solution.

## Source correspondence
- `main.tex`:
  - Figure 2 (`main.tex:243-248`, `pics/example1.png`): `example1Grid`, `example1Solution`,
    `example1Solution_solves`, `example1Grid_isSolvable`
  - Section 2.1 & Figure 3 (`main.tex:336-346`, `pics/kex_solutions.png`):
    `twoByTwoNodes`, `twoByTwoGrid`, `twoByTwoGrid_isInitial`,
    `twoByTwoGrid_m2_k1_isUniquelySolved`, `twoByTwoGrid_m2_k2_isUniquelySolved`,
    `twoByTwoGrid_m3_k1_not_isSolvable`, `twoByTwoGrid_m4_k1_not_isSolvable`,
    `twoByTwoGrid_m3_k2_two_solutions`, `twoByTwoGrid_m4_k2_isUniquelySolved`,
    `twoByTwoGrid_m4_k3_three_solutions`
  - Section 2.1 Proposition (`main.tex:350-394`): `unsolvable_of_isolated_node`,
    `unsolvable_of_isolated_node_of_two_le_card`, `unsolvable_of_odd_sum_magn`,
    `unsolvable_of_neighbor_magn_sum_lt`, `unsolvable_of_all_completions_disconnected`,
    `unsolvable_of_magn_gt_mul_k`, `unsolvable_of_incompatible_nodes`,
    `unsolvable_of_incompatible_nodes_intermediate`, `unsolvable_of_proposition`,
    `isolatedExampleGrid_not_isSolvable`, `oddSumExampleGrid_not_isSolvable`,
    `neighborSumLtExampleGrid_not_isSolvable`, `incompatibleExampleGrid_isInitial`,
    `incompatibleExampleGrid_not_isSolvable`, `bottleneckLineGrid_completion_exists`,
    `bottleneckLineGrid_local_config_exists`, `bottleneckLineGrid_not_isSolvable`

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2210_02888

open Set
open scoped Graph Sym2

/-! ### Graph Reachability and Walk Cut Helpers -/

private theorem reachable_of_mult_pos {S : NumberedGrid} {u v : ℕ × ℕ}
    (hm : 0 < S.mult s(u, v)) : S.toGraph.Reachable u v := by
  obtain ⟨hu, hv, hnbr⟩ := S.mult_support u v (Nat.ne_of_gt hm)
  have hne : u ≠ v := fun h ↦ by subst h; exact areNeighbors_irrefl S.nodes u hnbr
  have hlink : S.toGraph.IsLink (s(u, v), 0) u v := ⟨hu, hv, hne, rfl, hm⟩
  exact hlink.reachable

private theorem connected_of_reachable_from_base {S : NumberedGrid} {x₀ : ℕ × ℕ}
    (hx₀ : x₀ ∈ S.nodes) (hreach : ∀ y ∈ S.nodes, S.toGraph.Reachable x₀ y) :
    S.toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ ?_⟩
  exact (hreach x hx).symm.trans (hreach y hy)

private theorem mem_of_walk_of_mult_zero {S : NumberedGrid} {A : Set (ℕ × ℕ)}
    (hcut : ∀ u v, u ∈ A → v ∉ A → S.mult s(u, v) = 0)
    {x y : ℕ × ℕ} (p : S.toGraph.Walk x y) (hx : x ∈ A) : y ∈ A := by
  induction p with
  | nil => exact hx
  | @cons a b _ e hlink _ ih =>
    apply ih
    by_contra hb
    have hzero := hcut a b hx hb
    have hlt : e.2 < S.mult s(a, b) := ((S.isLink_toGraph_iff e a b).mp hlink).2.2.2.2
    omega

private theorem not_connected_of_cut_zero {S : NumberedGrid} {A : Set (ℕ × ℕ)}
    {x y : ℕ × ℕ} (hxS : x ∈ S.nodes) (hyS : y ∈ S.nodes) (hxA : x ∈ A) (hyA : y ∉ A)
    (hcut : ∀ u v, u ∈ A → v ∉ A → S.mult s(u, v) = 0) :
    ¬ S.toGraph.Connected := by
  intro hconn
  have hr : S.toGraph.Reachable x y := hconn.reachable hxS hyS
  exact hr.elim fun p ↦ hyA (mem_of_walk_of_mult_zero hcut p hxA)

/-! ### Added-Connection Conservation and Unsolvability Criteria -/

/-- In any solution `S` of `Γ`, the sum of newly added connections `S.mult s(p, q) - Γ.mult s(p, q)`
over all neighbors `q` of `p` equals the remaining magnitude `Γ.magn p`. -/
theorem sum_sub_mult_eq_magn_of_solves {S Γ : NumberedGrid} (hS : S.Solves Γ)
    {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) :
    ∑ q ∈ neighborFinset Γ.nodes p, (S.mult s(p, q) - Γ.mult s(p, q)) = Γ.magn p := by
  obtain ⟨_, hSn, hmult, _, hdeg, _, _⟩ := (S.solves_iff Γ).mp hS
  have hdeg_p := hdeg p hp
  rw [S.incidenceCount_toGraph_eq_sum_neighbors p,
    Γ.incidenceCount_toGraph_eq_sum_neighbors p, hSn] at hdeg_p
  have hsplit :
      ∑ q ∈ neighborFinset Γ.nodes p, S.mult s(p, q) =
        ∑ q ∈ neighborFinset Γ.nodes p, Γ.mult s(p, q) +
          ∑ q ∈ neighborFinset Γ.nodes p, (S.mult s(p, q) - Γ.mult s(p, q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (Nat.add_sub_of_le (hmult s(p, q))).symm
  omega

/-- In any solution `S` of `Γ`, the number of newly added connections along a neighbor pair
`{p, q}` is bounded by `Γ.magn q`. -/
theorem sub_mult_le_magn_of_solves {S Γ : NumberedGrid} (hS : S.Solves Γ)
    {p q : ℕ × ℕ} (hq : q ∈ neighborFinset Γ.nodes p) :
    S.mult s(p, q) - Γ.mult s(p, q) ≤ Γ.magn q := by
  have hnbr : AreNeighbors Γ.nodes p q := hq
  have hq_mem : q ∈ Γ.nodes := hnbr.mem.2
  have hp_in_q : p ∈ neighborFinset Γ.nodes q := areNeighbors_comm.mp hnbr
  rw [← sum_sub_mult_eq_magn_of_solves hS hq_mem, Sym2.eq_swap]
  exact Finset.single_le_sum (f := fun r ↦ S.mult s(q, r) - Γ.mult s(q, r))
    (fun _ _ ↦ Nat.zero_le _) hp_in_q

/-- A numbered $k$-grid having a node of positive magnitude with no neighbors is unsolvable. -/
theorem unsolvable_of_isolated_node {Γ : NumberedGrid}
    (h : ∃ p ∈ Γ.nodes, 0 < Γ.magn p ∧ neighborFinset Γ.nodes p = ∅) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  rcases h with ⟨p, hp, hpos, hempty⟩
  have hsum := sum_sub_mult_eq_magn_of_solves hS hp
  rw [hempty, Finset.sum_empty] at hsum
  omega

/-- On an initial numbered $k$-grid, any node with no neighbors renders the grid unsolvable. -/
theorem NumberedGrid.IsInitial.unsolvable_of_isolated_node {Γ : NumberedGrid}
    (hinit : Γ.IsInitial) (h : ∃ p ∈ Γ.nodes, neighborFinset Γ.nodes p = ∅) :
    ¬ Γ.IsSolvable := by
  rcases h with ⟨p, hp, hempty⟩
  exact Papers.arxiv_2210_02888.unsolvable_of_isolated_node
    ⟨p, hp, ((NumberedGrid.isInitial_def Γ).mp hinit).2 p hp, hempty⟩

/-- On any grid with at least two nodes, an isolated node renders the grid unsolvable by
connectivity even without assuming positive magnitude at that node. -/
theorem unsolvable_of_isolated_node_of_two_le_card {Γ : NumberedGrid}
    (hcard : 2 ≤ Γ.nodes.card) (h : ∃ p ∈ Γ.nodes, neighborFinset Γ.nodes p = ∅) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  rcases h with ⟨p, hp, hempty⟩
  obtain ⟨_, hSn, _, _, _, _, hconn⟩ := (S.solves_iff Γ).mp hS
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hcard) p
  refine not_connected_of_cut_zero (S := S) (A := {p}) (x := p) (y := q)
    (hSn ▸ hp) (hSn ▸ hq) rfl hqp ?_ hconn
  intro u v hu hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu
  by_contra hnz
  have hnbr : v ∈ neighborFinset Γ.nodes u := hSn ▸ (S.mult_support u v hnz).2.2
  rw [hempty] at hnbr
  exact Finset.notMem_empty v hnbr

/-- A numbered $k$-grid whose node magnitudes sum to an odd integer is unsolvable. -/
theorem unsolvable_of_odd_sum_magn {Γ : NumberedGrid}
    (h : Odd (∑ p ∈ Γ.nodes, Γ.magn p)) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  obtain ⟨_, hSn, _, _, hdeg, _, _⟩ := (S.solves_iff Γ).mp hS
  have hsum :
      ∑ p ∈ Γ.nodes, S.toGraph.incidenceCount p =
        (∑ p ∈ Γ.nodes, Γ.toGraph.incidenceCount p) + ∑ p ∈ Γ.nodes, Γ.magn p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ hdeg p hp
  have hevenS : Even (∑ p ∈ Γ.nodes, S.toGraph.incidenceCount p) := by
    simpa only [hSn] using S.even_sum_incidenceCount_toGraph
  have hodd_rhs :
      Odd ((∑ p ∈ Γ.nodes, Γ.toGraph.incidenceCount p) + ∑ p ∈ Γ.nodes, Γ.magn p) :=
    Γ.even_sum_incidenceCount_toGraph.add_odd h
  rw [← hsum] at hodd_rhs
  exact (Nat.not_odd_iff_even.mpr hevenS) hodd_rhs

/-- A numbered $k$-grid having a node whose magnitude exceeds the sum of the magnitudes of its
neighbors is unsolvable. -/
theorem unsolvable_of_neighbor_magn_sum_lt {Γ : NumberedGrid}
    (h : ∃ p ∈ Γ.nodes, ∑ q ∈ neighborFinset Γ.nodes p, Γ.magn q < Γ.magn p) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  rcases h with ⟨p, hp, hlt⟩
  have hle :
      ∑ q ∈ neighborFinset Γ.nodes p, (S.mult s(p, q) - Γ.mult s(p, q)) ≤
        ∑ q ∈ neighborFinset Γ.nodes p, Γ.magn q :=
    Finset.sum_le_sum fun q hq ↦ sub_mult_le_magn_of_solves hS hq
  rw [sum_sub_mult_eq_magn_of_solves hS hp] at hle
  omega

/-- If at some node `p` every builder-valid, non-crossing local configuration `ω ∈ nodePhi Γ p`
yields a nonempty proper completed subset `U ⊂ Γ.nodes` with empty edge cut in
`applyBuilder Γ p ω`, then `Γ` is unsolvable. -/
theorem unsolvable_of_all_completions_disconnected {Γ : NumberedGrid}
    (h : ∃ p ∈ Γ.nodes, ∀ ω ∈ nodePhi Γ p,
      BuilderValid Γ p ω → (applyBuilder Γ p ω).IsNonCrossing →
      ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
        (∀ u ∈ U, (applyBuilder Γ p ω).magn u = 0) ∧
        (applyBuilder Γ p ω).toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  rcases h with ⟨p, hp, hdisc⟩
  have hfc_mem := mem_phiFeasible_iff.mp (solutionConfig_mem_phiFeasible hS hp)
  have hfc := (feasibleConfig_iff Γ p (solutionConfig Γ S p)).mp hfc_mem
  exact hfc.2.2.2.2.1 (hdisc (solutionConfig Γ S p) hfc.2.1 hfc_mem.builderValid hfc.2.2.2.1)

/-- If some node `p` has magnitude strictly exceeding `r * k`, where `r` is the number of neighbors
of `p`, then `Γ` is unsolvable. -/
theorem unsolvable_of_magn_gt_mul_k {Γ : NumberedGrid}
    (h : ∃ p ∈ Γ.nodes, Γ.neighborCount p * Γ.k < Γ.magn p) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  rcases h with ⟨p, hp, hlt⟩
  obtain ⟨hSk, _, _, _, _, _, _⟩ := (S.solves_iff Γ).mp hS
  have hle :
      ∑ q ∈ neighborFinset Γ.nodes p, (S.mult s(p, q) - Γ.mult s(p, q)) ≤
        ∑ _q ∈ neighborFinset Γ.nodes p, Γ.k := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hm : S.mult s(p, q) ≤ Γ.k := hSk ▸ S.mult_le_k s(p, q)
    omega
  rw [sum_sub_mult_eq_magn_of_solves hS hp, Finset.sum_const, smul_eq_mul,
    ← Γ.neighborCount_def] at hle
  omega

/-- Incompatible-nodes unsolvability criterion for general (possibly partially connected) grids:
if the total target degree `Γ.toGraph.incidenceCount p + Γ.magn p` at `p` is `(r - 1) * k + j`
while a neighbor `q` satisfies `Γ.mult s(p, q) + Γ.magn q ≤ j - 1` (`1 ≤ j`), then `Γ` is
unsolvable. -/
theorem unsolvable_of_incompatible_nodes_intermediate {Γ : NumberedGrid}
    {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) {j : ℕ} (hj : 1 ≤ j)
    (htarget : Γ.toGraph.incidenceCount p + Γ.magn p = (Γ.neighborCount p - 1) * Γ.k + j)
    {q : ℕ × ℕ} (hq : q ∈ neighborFinset Γ.nodes p)
    (hq_cap : Γ.mult s(p, q) + Γ.magn q ≤ j - 1) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  obtain ⟨hSk, hSn, hmult, _, hdeg, _, _⟩ := (S.solves_iff Γ).mp hS
  have hdeg_p : S.toGraph.incidenceCount p = (Γ.neighborCount p - 1) * Γ.k + j :=
    (hdeg p hp).trans htarget
  rw [S.incidenceCount_toGraph_eq_sum_neighbors p, hSn, ← Finset.add_sum_erase _ _ hq] at hdeg_p
  have hsub := sub_mult_le_magn_of_solves hS hq
  have hle_pq : S.mult s(p, q) ≤ j - 1 := by
    have hm := hmult s(p, q)
    omega
  have herase :
      ∑ x ∈ (neighborFinset Γ.nodes p).erase q, S.mult s(p, x) ≤
        (Γ.neighborCount p - 1) * Γ.k := by
    calc
      ∑ x ∈ (neighborFinset Γ.nodes p).erase q, S.mult s(p, x)
          ≤ ∑ _x ∈ (neighborFinset Γ.nodes p).erase q, Γ.k :=
            Finset.sum_le_sum fun x _ ↦ hSk ▸ S.mult_le_k s(p, x)
      _ = ((neighborFinset Γ.nodes p).erase q).card * Γ.k := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (Γ.neighborCount p - 1) * Γ.k := by
            rw [Finset.card_erase_of_mem hq, Γ.neighborCount_def]
  omega

/-- Incompatible-nodes property: if `p` has `r` neighbors and magnitude `(r - 1) * k + j` with
`1 ≤ j` (in particular for `1 < k` and `2 ≤ j ≤ k`), and some neighbor `q` of `p` has magnitude at
most `j - 1`, then `Γ` is unsolvable. -/
theorem unsolvable_of_incompatible_nodes {Γ : NumberedGrid}
    {p : ℕ × ℕ} (hp : p ∈ Γ.nodes) {j : ℕ} (hj : 1 ≤ j)
    (hmagn_p : Γ.magn p = (Γ.neighborCount p - 1) * Γ.k + j)
    {q : ℕ × ℕ} (hq : q ∈ neighborFinset Γ.nodes p)
    (hmagn_q : Γ.magn q ≤ j - 1) :
    ¬ Γ.IsSolvable := by
  rw [NumberedGrid.isSolvable_iff]
  rintro ⟨S, hS⟩
  obtain ⟨hSk, _, _, _, _, _, _⟩ := (S.solves_iff Γ).mp hS
  have hsum := sum_sub_mult_eq_magn_of_solves hS hp
  rw [hmagn_p, ← Finset.add_sum_erase _ _ hq] at hsum
  have hle_pq : S.mult s(p, q) - Γ.mult s(p, q) ≤ j - 1 :=
    (sub_mult_le_magn_of_solves hS hq).trans hmagn_q
  have herase :
      ∑ x ∈ (neighborFinset Γ.nodes p).erase q, (S.mult s(p, x) - Γ.mult s(p, x)) ≤
        (Γ.neighborCount p - 1) * Γ.k := by
    calc
      ∑ x ∈ (neighborFinset Γ.nodes p).erase q, (S.mult s(p, x) - Γ.mult s(p, x))
          ≤ ∑ _x ∈ (neighborFinset Γ.nodes p).erase q, Γ.k := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hm : S.mult s(p, x) ≤ Γ.k := hSk ▸ S.mult_le_k s(p, x)
            omega
      _ = ((neighborFinset Γ.nodes p).erase q).card * Γ.k := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (Γ.neighborCount p - 1) * Γ.k := by
            rw [Finset.card_erase_of_mem hq, Γ.neighborCount_def]
  omega

/-- Combined proposition collecting all six sufficient criteria for unsolvability of a numbered
$k$-grid `Γ`. -/
theorem unsolvable_of_proposition {Γ : NumberedGrid}
    (h : (∃ p ∈ Γ.nodes, 0 < Γ.magn p ∧ neighborFinset Γ.nodes p = ∅) ∨
      Odd (∑ p ∈ Γ.nodes, Γ.magn p) ∨
      (∃ p ∈ Γ.nodes, ∑ q ∈ neighborFinset Γ.nodes p, Γ.magn q < Γ.magn p) ∨
      (∃ p ∈ Γ.nodes, ∀ ω ∈ nodePhi Γ p,
        BuilderValid Γ p ω → (applyBuilder Γ p ω).IsNonCrossing →
        ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
          (∀ u ∈ U, (applyBuilder Γ p ω).magn u = 0) ∧
          (applyBuilder Γ p ω).toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅) ∨
      (∃ p ∈ Γ.nodes, Γ.neighborCount p * Γ.k < Γ.magn p) ∨
      (1 < Γ.k ∧ ∃ p ∈ Γ.nodes, ∃ j, 2 ≤ j ∧ j ≤ Γ.k ∧
        Γ.magn p = (Γ.neighborCount p - 1) * Γ.k + j ∧
        ∃ q ∈ neighborFinset Γ.nodes p, Γ.magn q ≤ j - 1)) :
    ¬ Γ.IsSolvable := by
  rcases h with h1 | h2 | h3 | h4 | h5 | ⟨_, p, hp, j, hj_lo, _, hmp, q, hq, hmq⟩
  · exact unsolvable_of_isolated_node h1
  · exact unsolvable_of_odd_sum_magn h2
  · exact unsolvable_of_neighbor_magn_sum_lt h3
  · exact unsolvable_of_all_completions_disconnected h4
  · exact unsolvable_of_magn_gt_mul_k h5
  · exact unsolvable_of_incompatible_nodes hp (by omega) hmp hq hmq

/-- Combined six-part unsolvability proposition specialized to initial numbered $k$-grids. -/
theorem NumberedGrid.IsInitial.unsolvable_of_proposition {Γ : NumberedGrid} (hinit : Γ.IsInitial)
    (h : (∃ p ∈ Γ.nodes, neighborFinset Γ.nodes p = ∅) ∨
      Odd (∑ p ∈ Γ.nodes, Γ.magn p) ∨
      (∃ p ∈ Γ.nodes, ∑ q ∈ neighborFinset Γ.nodes p, Γ.magn q < Γ.magn p) ∨
      (∃ p ∈ Γ.nodes, ∀ ω ∈ nodePhi Γ p,
        BuilderValid Γ p ω → (applyBuilder Γ p ω).IsNonCrossing →
        ∃ U : Finset (ℕ × ℕ), U.Nonempty ∧ U ⊂ Γ.nodes ∧
          (∀ u ∈ U, (applyBuilder Γ p ω).magn u = 0) ∧
          (applyBuilder Γ p ω).toGraph.edgeCut (U : Set (ℕ × ℕ)) = ∅) ∨
      (∃ p ∈ Γ.nodes, Γ.neighborCount p * Γ.k < Γ.magn p) ∨
      (1 < Γ.k ∧ ∃ p ∈ Γ.nodes, ∃ j, 2 ≤ j ∧ j ≤ Γ.k ∧
        Γ.magn p = (Γ.neighborCount p - 1) * Γ.k + j ∧
        ∃ q ∈ neighborFinset Γ.nodes p, Γ.magn q ≤ j - 1)) :
    ¬ Γ.IsSolvable := by
  rcases h with h1 | hrest
  · exact hinit.unsolvable_of_isolated_node h1
  · exact Papers.arxiv_2210_02888.unsolvable_of_proposition (Or.inr hrest)

/-! ### Uniform $2 \times 2$ Grid Family and Complete Solution Classification -/

/-- The four nodes `{(0, 0), (1, 0), (0, 1), (1, 1)}` of a $2 \times 2$ grid. -/
def twoByTwoNodes : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (0, 1), (1, 1)}

/-- Definitional unfolding of `twoByTwoNodes`. -/
theorem twoByTwoNodes_def :
    twoByTwoNodes = {(0, 0), (1, 0), (0, 1), (1, 1)} := by rfl

/-- Membership characterization for `twoByTwoNodes`. -/
@[simp] theorem mem_twoByTwoNodes {p : ℕ × ℕ} :
    p ∈ twoByTwoNodes ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
  simp [twoByTwoNodes]

private theorem neighborFinset_twoByTwo_00 :
    neighborFinset twoByTwoNodes (0, 0) = {(0, 1), (1, 0)} := by decide

private theorem neighborFinset_twoByTwo_10 :
    neighborFinset twoByTwoNodes (1, 0) = {(1, 1), (0, 0)} := by decide

private theorem neighborFinset_twoByTwo_01 :
    neighborFinset twoByTwoNodes (0, 1) = {(1, 1), (0, 0)} := by decide

private theorem neighborFinset_twoByTwo_11 :
    neighborFinset twoByTwoNodes (1, 1) = {(1, 0), (0, 1)} := by decide

private theorem areNeighbors_twoByTwo_iff {u v : ℕ × ℕ} :
    AreNeighbors twoByTwoNodes u v ↔
      s(u, v) = s((0, 0), (1, 0)) ∨ s(u, v) = s((1, 0), (1, 1)) ∨
      s(u, v) = s((0, 1), (1, 1)) ∨ s(u, v) = s((0, 0), (0, 1)) := by
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := h.mem
    rw [mem_twoByTwoNodes] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      revert h <;> decide
  · intro h
    rw [Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem isNonCrossing_of_nodes_twoByTwo {S : NumberedGrid}
    (hnodes : S.nodes = twoByTwoNodes) : S.IsNonCrossing := by
  rw [NumberedGrid.isNonCrossing_def]
  intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
  obtain ⟨hu₁, hv₁, _⟩ := S.mult_support u₁ v₁ (Nat.ne_of_gt hm₁)
  obtain ⟨hu₂, hv₂, _⟩ := S.mult_support u₂ v₂ (Nat.ne_of_gt hm₂)
  rw [hnodes, mem_twoByTwoNodes] at hu₁ hv₁ hu₂ hv₂
  have hx₁ : u₁.1 ≤ 1 ∧ v₁.1 ≤ 1 := by
    constructor
    · rcases hu₁ with rfl | rfl | rfl | rfl <;> decide
    · rcases hv₁ with rfl | rfl | rfl | rfl <;> decide
  have hx₂ : u₂.1 ≤ 1 ∧ v₂.1 ≤ 1 := by
    constructor
    · rcases hu₂ with rfl | rfl | rfl | rfl <;> decide
    · rcases hv₂ with rfl | rfl | rfl | rfl <;> decide
  rcases hcross with ⟨_, _, hlo, hhi, _, _⟩ | ⟨_, _, hlo, hhi, _, _⟩ <;> omega

/-- Initial $2 \times 2$ numbered $k$-grid in which all four nodes have uniform magnitude `m`
and zero initial connections. -/
def twoByTwoGrid (k m : ℕ) (hk : 0 < k) : NumberedGrid where
  k := k
  k_pos := hk
  nodes := twoByTwoNodes
  magn := fun p ↦ if p ∈ twoByTwoNodes then m else 0
  magn_support := fun _ hp ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hp
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le k
  mult_support := fun _ _ h ↦ absurd rfl h

@[simp] theorem twoByTwoGrid_k (k m : ℕ) (hk : 0 < k) :
    (twoByTwoGrid k m hk).k = k := by rfl

@[simp] theorem twoByTwoGrid_nodes (k m : ℕ) (hk : 0 < k) :
    (twoByTwoGrid k m hk).nodes = twoByTwoNodes := by rfl

@[simp] theorem twoByTwoGrid_magn_of_mem {k m : ℕ} {hk : 0 < k} {p : ℕ × ℕ}
    (hp : p ∈ twoByTwoNodes) :
    (twoByTwoGrid k m hk).magn p = m := by
  change (if p ∈ twoByTwoNodes then m else 0) = m
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

@[simp] theorem twoByTwoGrid_mult (k m : ℕ) (hk : 0 < k) (e : Sym2 (ℕ × ℕ)) :
    (twoByTwoGrid k m hk).mult e = 0 := by rfl

@[simp] theorem twoByTwoGrid_incidenceCount_toGraph (k m : ℕ) (hk : 0 < k) (p : ℕ × ℕ) :
    (twoByTwoGrid k m hk).toGraph.incidenceCount p = 0 := by
  rw [(twoByTwoGrid k m hk).incidenceCount_toGraph_eq_sum_neighbors]
  simp

/-- When `0 < m`, `twoByTwoGrid k m hk` is an initial numbered $k$-grid. -/
theorem twoByTwoGrid_isInitial {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    (twoByTwoGrid k m hk).IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  rw [twoByTwoGrid_magn_of_mem (by simpa using hp)]
  exact hm

/-- Completed $2 \times 2$ numbered $k$-grid placing multiplicity `a` on both horizontal edges
`s((0, 0), (1, 0))`, `s((0, 1), (1, 1))` and multiplicity `b` on both vertical edges
`s((0, 0), (0, 1))`, `s((1, 0), (1, 1))`. -/
def twoByTwoCycleGrid (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) : NumberedGrid where
  k := k
  k_pos := hk
  nodes := twoByTwoNodes
  magn := fun _ ↦ 0
  magn_support := fun _ _ ↦ rfl
  mult := fun e ↦
    if e = s((0, 0), (1, 0)) ∨ e = s((0, 1), (1, 1)) then a
    else if e = s((0, 0), (0, 1)) ∨ e = s((1, 0), (1, 1)) then b
    else 0
  mult_le_k := fun e ↦ by
    split_ifs
    · exact ha
    · exact hb
    · exact Nat.zero_le k
  mult_support := fun u v hne ↦ by
    have hor : s(u, v) = s((0, 0), (1, 0)) ∨ s(u, v) = s((1, 0), (1, 1)) ∨
        s(u, v) = s((0, 1), (1, 1)) ∨ s(u, v) = s((0, 0), (0, 1)) := by
      by_contra hnot
      apply hne
      split_ifs with h1 h2
      · exfalso; tauto
      · exfalso; tauto
      · rfl
    have hnbr : AreNeighbors twoByTwoNodes u v := areNeighbors_twoByTwo_iff.mpr hor
    exact ⟨hnbr.mem.1, hnbr.mem.2, hnbr⟩

@[simp] theorem twoByTwoCycleGrid_k (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (twoByTwoCycleGrid k a b hk ha hb).k = k := by rfl

@[simp] theorem twoByTwoCycleGrid_nodes (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (twoByTwoCycleGrid k a b hk ha hb).nodes = twoByTwoNodes := by rfl

@[simp] theorem twoByTwoCycleGrid_magn (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k)
    (p : ℕ × ℕ) :
    (twoByTwoCycleGrid k a b hk ha hb).magn p = 0 := by rfl

@[simp] theorem twoByTwoCycleGrid_mult_bottom (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (twoByTwoCycleGrid k a b hk ha hb).mult s((0, 0), (1, 0)) = a := by
  simp [twoByTwoCycleGrid]

@[simp] theorem twoByTwoCycleGrid_mult_top (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (twoByTwoCycleGrid k a b hk ha hb).mult s((0, 1), (1, 1)) = a := by
  simp [twoByTwoCycleGrid]

@[simp] theorem twoByTwoCycleGrid_mult_left (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (twoByTwoCycleGrid k a b hk ha hb).mult s((0, 0), (0, 1)) = b := by
  dsimp only [twoByTwoCycleGrid]
  split_ifs with h1 h2
  · exfalso; revert h1; decide
  · rfl
  · exfalso; exact h2 (Or.inl rfl)

@[simp] theorem twoByTwoCycleGrid_mult_right (k a b : ℕ) (hk : 0 < k) (ha : a ≤ k) (hb : b ≤ k) :
    (twoByTwoCycleGrid k a b hk ha hb).mult s((1, 0), (1, 1)) = b := by
  dsimp only [twoByTwoCycleGrid]
  split_ifs with h1 h2
  · exfalso; revert h1; decide
  · rfl
  · exfalso; exact h2 (Or.inr rfl)

private theorem twoByTwoCycleGrid_solves {k m a b : ℕ} {hk : 0 < k}
    (ha_pos : 1 ≤ a) (hb_pos : 1 ≤ b) (ha : a ≤ k) (hb : b ≤ k) (hab : a + b = m) :
    (twoByTwoCycleGrid k a b hk ha hb).Solves (twoByTwoGrid k m hk) := by
  let S := twoByTwoCycleGrid k a b hk ha hb
  rw [NumberedGrid.solves_iff]
  refine ⟨rfl, rfl, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, ?_,
    isNonCrossing_of_nodes_twoByTwo rfl, ?_⟩
  · intro p hp
    rw [twoByTwoGrid_nodes] at hp
    rw [S.incidenceCount_toGraph_eq_sum_neighbors p, twoByTwoCycleGrid_nodes,
      twoByTwoGrid_incidenceCount_toGraph, zero_add, twoByTwoGrid_magn_of_mem hp]
    rw [mem_twoByTwoNodes] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [neighborFinset_twoByTwo_00, Finset.sum_pair (by decide)]
      rw [twoByTwoCycleGrid_mult_left, twoByTwoCycleGrid_mult_bottom]; omega
    · rw [neighborFinset_twoByTwo_10, Finset.sum_pair (by decide)]
      have hswap : s((1, 0), (0, 0)) = s((0, 0), (1, 0)) := Sym2.eq_swap
      rw [hswap, twoByTwoCycleGrid_mult_right, twoByTwoCycleGrid_mult_bottom]; omega
    · rw [neighborFinset_twoByTwo_01, Finset.sum_pair (by decide)]
      have hswap : s((0, 1), (0, 0)) = s((0, 0), (0, 1)) := Sym2.eq_swap
      rw [hswap, twoByTwoCycleGrid_mult_top, twoByTwoCycleGrid_mult_left]; omega
    · rw [neighborFinset_twoByTwo_11, Finset.sum_pair (by decide)]
      have hswap₁ : s((1, 1), (1, 0)) = s((1, 0), (1, 1)) := Sym2.eq_swap
      have hswap₂ : s((1, 1), (0, 1)) = s((0, 1), (1, 1)) := Sym2.eq_swap
      rw [hswap₁, hswap₂, twoByTwoCycleGrid_mult_right, twoByTwoCycleGrid_mult_top]; omega
  · refine connected_of_reachable_from_base (x₀ := (0, 0)) (by simp) ?_
    have r10 : S.toGraph.Reachable (0, 0) (1, 0) :=
      reachable_of_mult_pos (by simp [S]; omega)
    have r01 : S.toGraph.Reachable (0, 0) (0, 1) :=
      reachable_of_mult_pos (by simp [S]; omega)
    have r11 : S.toGraph.Reachable (1, 0) (1, 1) :=
      reachable_of_mult_pos (by simp [S]; omega)
    intro y hy
    rw [twoByTwoCycleGrid_nodes, mem_twoByTwoNodes] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Graph.Reachable.refl (by simp)
    · exact r10
    · exact r01
    · exact r10.trans r11

/-- Complete classification of solutions to `twoByTwoGrid k m hk`: a numbered grid `S` solves
`twoByTwoGrid k m hk` if and only if `S = twoByTwoCycleGrid k a b hk ha hb` for positive integers
`1 ≤ a ≤ k` and `1 ≤ b ≤ k` with `a + b = m`. -/
theorem solves_twoByTwoGrid_iff {S : NumberedGrid} {k m : ℕ} {hk : 0 < k} :
    S.Solves (twoByTwoGrid k m hk) ↔
      ∃ (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k),
        1 ≤ a ∧ 1 ≤ b ∧ a + b = m ∧ S = twoByTwoCycleGrid k a b hk ha hb := by
  constructor
  · intro hS
    obtain ⟨hSk, hSn, _, hSm, hdeg, _, hconn⟩ := (S.solves_iff _).mp hS
    rw [twoByTwoGrid_k] at hSk
    rw [twoByTwoGrid_nodes] at hSn
    let a := S.mult s((0, 0), (1, 0))
    let b := S.mult s((0, 0), (0, 1))
    have ha : a ≤ k := hSk ▸ S.mult_le_k _
    have hb : b ≤ k := hSk ▸ S.mult_le_k _
    have deg_eq :
        ∀ p ∈ twoByTwoNodes, ∑ q ∈ neighborFinset twoByTwoNodes p, S.mult s(p, q) = m := by
      intro p hp
      have hd := hdeg p (by simpa using hp)
      rw [S.incidenceCount_toGraph_eq_sum_neighbors, hSn, twoByTwoGrid_incidenceCount_toGraph,
        zero_add, twoByTwoGrid_magn_of_mem hp] at hd
      exact hd
    have hd00 := deg_eq (0, 0) (by simp)
    rw [neighborFinset_twoByTwo_00, Finset.sum_pair (by decide)] at hd00
    have hd10 := deg_eq (1, 0) (by simp)
    rw [neighborFinset_twoByTwo_10, Finset.sum_pair (by decide),
      show s((1, 0), (0, 0)) = s((0, 0), (1, 0)) from Sym2.eq_swap] at hd10
    have hd01 := deg_eq (0, 1) (by simp)
    rw [neighborFinset_twoByTwo_01, Finset.sum_pair (by decide),
      show s((0, 1), (0, 0)) = s((0, 0), (0, 1)) from Sym2.eq_swap] at hd01
    have hright : S.mult s((1, 0), (1, 1)) = b := by omega
    have htop : S.mult s((0, 1), (1, 1)) = a := by omega
    have ha_pos : 1 ≤ a := by
      by_contra! ha0
      have ha_zero : a = 0 := by omega
      refine not_connected_of_cut_zero (A := {p | p.1 = 0}) (x := (0, 0)) (y := (1, 0))
        (by simp [hSn]) (by simp [hSn]) rfl (by decide) ?_ hconn
      intro u v hu hv
      by_contra hnz
      obtain ⟨_, _, hnbr⟩ := S.mult_support u v hnz
      rw [hSn, areNeighbors_twoByTwo_iff] at hnbr
      rcases hnbr with he | he | he | he
      · rw [he] at hnz; exact hnz ha_zero
      · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hu
      · rw [he] at hnz; exact hnz (htop.trans ha_zero)
      · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv
    have hb_pos : 1 ≤ b := by
      by_contra! hb0
      have hb_zero : b = 0 := by omega
      refine not_connected_of_cut_zero (A := {p | p.2 = 0}) (x := (0, 0)) (y := (0, 1))
        (by simp [hSn]) (by simp [hSn]) rfl (by decide) ?_ hconn
      intro u v hu hv
      by_contra hnz
      obtain ⟨_, _, hnbr⟩ := S.mult_support u v hnz
      rw [hSn, areNeighbors_twoByTwo_iff] at hnbr
      rcases hnbr with he | he | he | he
      · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv
      · rw [he] at hnz; exact hnz (hright.trans hb_zero)
      · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hu
      · rw [he] at hnz; exact hnz hb_zero
    refine ⟨a, b, ha, hb, ha_pos, hb_pos, by omega, ?_⟩
    ext1
    · exact hSk
    · exact hSn
    · ext p
      by_cases hp : p ∈ twoByTwoNodes
      · exact hSm p hp
      · exact S.magn_support p (hSn ▸ hp)
    · ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      by_cases hor : s(u, v) = s((0, 0), (1, 0)) ∨ s(u, v) = s((0, 1), (1, 1))
      · rcases hor with he | he <;> rw [he]
        · exact (twoByTwoCycleGrid_mult_bottom k a b hk ha hb).symm
        · exact htop.trans (twoByTwoCycleGrid_mult_top k a b hk ha hb).symm
      · by_cases hver : s(u, v) = s((0, 0), (0, 1)) ∨ s(u, v) = s((1, 0), (1, 1))
        · rcases hver with he | he <;> rw [he]
          · exact (twoByTwoCycleGrid_mult_left k a b hk ha hb).symm
          · exact hright.trans (twoByTwoCycleGrid_mult_right k a b hk ha hb).symm
        · have hnot : ¬ AreNeighbors S.nodes u v := by
            rw [hSn, areNeighbors_twoByTwo_iff]
            tauto
          rw [S.mult_eq_zero_of_not_areNeighbors hnot]
          dsimp only [twoByTwoCycleGrid]
          rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hor),
            ite_eq_right_iff.mpr (fun h2 ↦ absurd h2 hver)]
  · rintro ⟨a, b, ha, hb, ha_pos, hb_pos, hab, rfl⟩
    exact twoByTwoCycleGrid_solves ha_pos hb_pos ha hb hab

/-! ### Specializations of the $2 \times 2$ Grid Family (`m ∈ {2, 3, 4}`, `k ∈ {1, 2, 3}`) -/

/-- For every capacity `k ≥ 1`, the uniform $2 \times 2$ grid of magnitude `2` is uniquely solved
by the single-connection $4$-cycle. -/
theorem twoByTwoGrid_m2_isUniquelySolved (k : ℕ) (hk : 0 < k) :
    (twoByTwoGrid k 2 hk).IsUniquelySolved := by
  rw [NumberedGrid.isUniquelySolved_iff]
  refine ⟨twoByTwoCycleGrid k 1 1 hk hk hk,
    twoByTwoCycleGrid_solves le_rfl le_rfl hk hk rfl, ?_⟩
  intro S hS
  obtain ⟨a, b, ha, hb, ha_pos, hb_pos, hab, rfl⟩ := solves_twoByTwoGrid_iff.mp hS
  have ha1 : a = 1 := by omega
  have hb1 : b = 1 := by omega
  subst ha1; subst hb1
  rfl

/-- For `m = 2, k = 1`, the $2 \times 2$ grid is uniquely solved. -/
theorem twoByTwoGrid_m2_k1_isUniquelySolved :
    (twoByTwoGrid 1 2 Nat.one_pos).IsUniquelySolved :=
  twoByTwoGrid_m2_isUniquelySolved 1 Nat.one_pos

/-- For `m = 2, k = 2`, the $2 \times 2$ grid remains uniquely solved by the single-connection
$4$-cycle, because placing `2` connections along an edge disconnects the graph. -/
theorem twoByTwoGrid_m2_k2_isUniquelySolved :
    (twoByTwoGrid 2 2 (by decide)).IsUniquelySolved :=
  twoByTwoGrid_m2_isUniquelySolved 2 (by decide)

/-- For `m = 2, k = 3`, the $2 \times 2$ grid still has the same unique solution. -/
theorem twoByTwoGrid_m2_k3_isUniquelySolved :
    (twoByTwoGrid 3 2 (by decide)).IsUniquelySolved :=
  twoByTwoGrid_m2_isUniquelySolved 3 (by decide)

/-- For `m = 3, k = 1`, the $2 \times 2$ grid is unsolvable (`3 > 2 * 1`). -/
theorem twoByTwoGrid_m3_k1_not_isSolvable :
    ¬ (twoByTwoGrid 1 3 Nat.one_pos).IsSolvable := by
  apply unsolvable_of_magn_gt_mul_k
  refine ⟨(0, 0), by simp, ?_⟩
  rw [NumberedGrid.neighborCount_def, twoByTwoGrid_nodes, neighborFinset_twoByTwo_00]
  decide

/-- For `m = 4, k = 1`, the $2 \times 2$ grid is unsolvable (`4 > 2 * 1`). -/
theorem twoByTwoGrid_m4_k1_not_isSolvable :
    ¬ (twoByTwoGrid 1 4 Nat.one_pos).IsSolvable := by
  apply unsolvable_of_magn_gt_mul_k
  refine ⟨(0, 0), by simp, ?_⟩
  rw [NumberedGrid.neighborCount_def, twoByTwoGrid_nodes, neighborFinset_twoByTwo_00]
  decide

/-- For `m = 4, k = 2`, the $2 \times 2$ grid is uniquely solved by placing `2` connections on all
four edges of the $4$-cycle. -/
theorem twoByTwoGrid_m4_k2_isUniquelySolved :
    (twoByTwoGrid 2 4 (by decide)).IsUniquelySolved := by
  rw [NumberedGrid.isUniquelySolved_iff]
  refine ⟨twoByTwoCycleGrid 2 2 2 (by decide) le_rfl le_rfl,
    twoByTwoCycleGrid_solves (by decide) (by decide) le_rfl le_rfl rfl, ?_⟩
  intro S hS
  obtain ⟨a, b, ha, hb, ha_pos, hb_pos, hab, rfl⟩ := solves_twoByTwoGrid_iff.mp hS
  have ha2 : a = 2 := by omega
  have hb2 : b = 2 := by omega
  subst ha2; subst hb2
  rfl

/-- For every capacity `k ≥ 2`, the uniform $2 \times 2$ grid of magnitude `3` has exactly two
distinct solutions, alternating multiplicities `(1, 2, 1, 2)` and `(2, 1, 2, 1)` around the
$4$-cycle. -/
theorem twoByTwoGrid_m3_two_solutions (k : ℕ) (hk : 0 < k) (hk2 : 2 ≤ k) :
    ∃ S₁ S₂ : NumberedGrid,
      S₁.Solves (twoByTwoGrid k 3 hk) ∧
      S₂.Solves (twoByTwoGrid k 3 hk) ∧
      S₁ ≠ S₂ ∧
      ∀ S : NumberedGrid, S.Solves (twoByTwoGrid k 3 hk) ↔ S = S₁ ∨ S = S₂ := by
  have hk1 : 1 ≤ k := by omega
  let S₁ := twoByTwoCycleGrid k 1 2 hk hk1 hk2
  let S₂ := twoByTwoCycleGrid k 2 1 hk hk2 hk1
  have hS₁ : S₁.Solves (twoByTwoGrid k 3 hk) :=
    twoByTwoCycleGrid_solves le_rfl (by decide) hk1 hk2 rfl
  have hS₂ : S₂.Solves (twoByTwoGrid k 3 hk) :=
    twoByTwoCycleGrid_solves (by decide) le_rfl hk2 hk1 rfl
  have hne : S₁ ≠ S₂ := fun h ↦ by
    have hm := congrArg (fun G ↦ G.mult s((0, 0), (1, 0))) h; simp [S₁, S₂] at hm
  refine ⟨S₁, S₂, hS₁, hS₂, hne, fun S ↦ ⟨?_, fun h ↦ h.elim (· ▸ hS₁) (· ▸ hS₂)⟩⟩
  intro hS
  obtain ⟨a, b, ha, hb, ha_pos, hb_pos, hab, rfl⟩ := solves_twoByTwoGrid_iff.mp hS
  rcases (by omega : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For `m = 3, k = 2`, the $2 \times 2$ grid has exactly two distinct solutions, alternating
multiplicities `(1, 2, 1, 2)` and `(2, 1, 2, 1)` around the $4$-cycle. -/
theorem twoByTwoGrid_m3_k2_two_solutions :
    ∃ S₁ S₂ : NumberedGrid,
      S₁.Solves (twoByTwoGrid 2 3 (by decide)) ∧
      S₂.Solves (twoByTwoGrid 2 3 (by decide)) ∧
      S₁ ≠ S₂ ∧
      ∀ S : NumberedGrid, S.Solves (twoByTwoGrid 2 3 (by decide)) ↔ S = S₁ ∨ S = S₂ :=
  twoByTwoGrid_m3_two_solutions 2 (by decide) le_rfl

/-- For `m = 3, k = 3`, no new solutions appear beyond the two alternating $4$-cycle solutions. -/
theorem twoByTwoGrid_m3_k3_two_solutions :
    ∃ S₁ S₂ : NumberedGrid,
      S₁.Solves (twoByTwoGrid 3 3 (by decide)) ∧
      S₂.Solves (twoByTwoGrid 3 3 (by decide)) ∧
      S₁ ≠ S₂ ∧
      ∀ S : NumberedGrid, S.Solves (twoByTwoGrid 3 3 (by decide)) ↔ S = S₁ ∨ S = S₂ :=
  twoByTwoGrid_m3_two_solutions 3 (by decide) (by decide)

/-- For `m = 4, k = 3`, the $2 \times 2$ grid has exactly three pairwise distinct solutions,
corresponding to cycle multiplicities `(2, 2, 2, 2)`, `(1, 3, 1, 3)`, and `(3, 1, 3, 1)`. -/
theorem twoByTwoGrid_m4_k3_three_solutions :
    ∃ S₁ S₂ S₃ : NumberedGrid,
      S₁.Solves (twoByTwoGrid 3 4 (by decide)) ∧
      S₂.Solves (twoByTwoGrid 3 4 (by decide)) ∧
      S₃.Solves (twoByTwoGrid 3 4 (by decide)) ∧
      S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
      ∀ S : NumberedGrid,
        S.Solves (twoByTwoGrid 3 4 (by decide)) ↔ S = S₁ ∨ S = S₂ ∨ S = S₃ := by
  let S₁ := twoByTwoCycleGrid 3 2 2 (by decide) (by decide) (by decide)
  let S₂ := twoByTwoCycleGrid 3 1 3 (by decide) (by decide) (by decide)
  let S₃ := twoByTwoCycleGrid 3 3 1 (by decide) (by decide) (by decide)
  have hS₁ : S₁.Solves (twoByTwoGrid 3 4 (by decide)) :=
    twoByTwoCycleGrid_solves (by decide) (by decide) (by decide) (by decide) rfl
  have hS₂ : S₂.Solves (twoByTwoGrid 3 4 (by decide)) :=
    twoByTwoCycleGrid_solves (by decide) (by decide) (by decide) (by decide) rfl
  have hS₃ : S₃.Solves (twoByTwoGrid 3 4 (by decide)) :=
    twoByTwoCycleGrid_solves (by decide) (by decide) (by decide) (by decide) rfl
  have h12 : S₁ ≠ S₂ := fun h ↦ by
    have hm := congrArg (fun G ↦ G.mult s((0, 0), (1, 0))) h; simp [S₁, S₂] at hm
  have h13 : S₁ ≠ S₃ := fun h ↦ by
    have hm := congrArg (fun G ↦ G.mult s((0, 0), (1, 0))) h; simp [S₁, S₃] at hm
  have h23 : S₂ ≠ S₃ := fun h ↦ by
    have hm := congrArg (fun G ↦ G.mult s((0, 0), (1, 0))) h; simp [S₂, S₃] at hm
  refine ⟨S₁, S₂, S₃, hS₁, hS₂, hS₃, h12, h13, h23, fun S ↦ ⟨?_, ?_⟩⟩
  · intro hS
    obtain ⟨a, b, ha, hb, ha_pos, hb_pos, hab, rfl⟩ := solves_twoByTwoGrid_iff.mp hS
    have hcases : (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact hS₁
    · exact hS₂
    · exact hS₃

/-! ### Incompatible-Nodes Concrete Witness ($k = 2$, Magnitude $8$ with Neighbor $1$) -/

/-- Five-node cross $2$-grid in which the center node `(1, 1)` has four neighbors and magnitude
`8 = (4 - 1) * 2 + 2` while its top neighbor `(1, 2)` has magnitude `1`. -/
def incompatibleExampleGrid : NumberedGrid where
  k := 2
  k_pos := by decide
  nodes := {(1, 1), (1, 2), (2, 1), (1, 0), (0, 1)}
  magn := fun p ↦
    if p = (1, 1) then 8
    else if p = (1, 2) then 1
    else if p = (2, 1) ∨ p = (1, 0) ∨ p = (0, 1) then 3
    else 0
  magn_support := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    push Not at hp
    rcases hp with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5]
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 2
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `incompatibleExampleGrid` is a valid initial $2$-grid. -/
theorem incompatibleExampleGrid_isInitial : incompatibleExampleGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  simp only [incompatibleExampleGrid, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The five-node cross $2$-grid with center magnitude `8` and top-neighbor magnitude `1` is
unsolvable by the incompatible-nodes criterion (`r = 4`, `k = 2`, `j = 2`). -/
theorem incompatibleExampleGrid_not_isSolvable :
    ¬ incompatibleExampleGrid.IsSolvable := by
  refine unsolvable_of_incompatible_nodes (p := (1, 1)) (q := (1, 2)) (j := 2)
    (by decide) (by decide) ?_ (by decide) (by decide)
  have hcard : incompatibleExampleGrid.neighborCount (1, 1) = 4 := by
    rw [NumberedGrid.neighborCount_def]
    decide
  rw [hcard]
  rfl

/-! ### Disconnected-Completion Witness ($k = 2$, Four-Node Bottleneck Line) -/

/-- Node set of the four-node bottleneck line grid `{(0, 0), (1, 0), (2, 0), (3, 0)}`. -/
def bottleneckLineNodes : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (3, 0)}

/-- Four-node initial $2$-grid with uniform magnitude `2`, where every valid completion splits into
two disconnected pairs `{0, 1}` and `{2, 3}` (Proposition Part 4). -/
def bottleneckLineGrid : NumberedGrid where
  k := 2
  k_pos := by decide
  nodes := bottleneckLineNodes
  magn := fun p ↦ if p ∈ bottleneckLineNodes then 2 else 0
  magn_support := fun _ hp ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hp
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 2
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `bottleneckLineGrid` is a valid initial $2$-grid. -/
theorem bottleneckLineGrid_isInitial : bottleneckLineGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  change p ∈ bottleneckLineNodes at hp
  change 0 < if p ∈ bottleneckLineNodes then 2 else 0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  decide

private theorem areNeighbors_bottleneckLine_iff {u v : ℕ × ℕ} :
    AreNeighbors bottleneckLineNodes u v ↔
      s(u, v) = s((0, 0), (1, 0)) ∨ s(u, v) = s((1, 0), (2, 0)) ∨
      s(u, v) = s((2, 0), (3, 0)) := by
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := h.mem
    simp only [bottleneckLineNodes, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      revert h <;> decide
  · intro h
    rw [Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Explicit non-crossing degree-balanced completion of `bottleneckLineGrid` (necessarily
disconnected; see `bottleneckLineGrid_local_config_exists` for non-vacuity of Proposition
Part 4). -/
theorem bottleneckLineGrid_completion_exists :
    ∃ S : NumberedGrid,
      S.k = bottleneckLineGrid.k ∧
      S.nodes = bottleneckLineGrid.nodes ∧
      (∀ e, bottleneckLineGrid.mult e ≤ S.mult e) ∧
      (∀ q ∈ bottleneckLineGrid.nodes, S.magn q = 0) ∧
      (∀ q ∈ bottleneckLineGrid.nodes,
        S.toGraph.incidenceCount q =
          bottleneckLineGrid.toGraph.incidenceCount q + bottleneckLineGrid.magn q) ∧
      S.IsNonCrossing := by
  let S : NumberedGrid :=
    { k := 2
      k_pos := by decide
      nodes := bottleneckLineNodes
      magn := fun _ ↦ 0
      magn_support := fun _ _ ↦ rfl
      mult := fun e ↦ if e = s((0, 0), (1, 0)) ∨ e = s((2, 0), (3, 0)) then 2 else 0
      mult_le_k := fun e ↦ by split_ifs <;> decide
      mult_support := fun u v hne ↦ by
        have hor : s(u, v) = s((0, 0), (1, 0)) ∨ s(u, v) = s((1, 0), (2, 0)) ∨
            s(u, v) = s((2, 0), (3, 0)) := by
          by_contra hnot
          apply hne
          split_ifs with h
          · exfalso; rcases h with h | h <;> tauto
          · rfl
        have hnbr := areNeighbors_bottleneckLine_iff.mpr hor
        exact ⟨hnbr.mem.1, hnbr.mem.2, hnbr⟩ }
  refine ⟨S, rfl, rfl, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, fun q hq ↦ ?_, ?_⟩
  · rw [S.incidenceCount_toGraph_eq_sum_neighbors,
      bottleneckLineGrid.incidenceCount_toGraph_eq_sum_neighbors]
    have hzero :
        ∑ v ∈ neighborFinset bottleneckLineGrid.nodes q, bottleneckLineGrid.mult s(q, v) = 0 := by
      simp [bottleneckLineGrid]
    rw [hzero, zero_add]
    change q ∈ bottleneckLineNodes at hq
    change ∑ v ∈ neighborFinset bottleneckLineNodes q, S.mult s(q, v) =
      if q ∈ bottleneckLineNodes then 2 else 0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
    simp only [bottleneckLineNodes, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · rw [NumberedGrid.isNonCrossing_def]
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    obtain ⟨hu₁, _, _⟩ := S.mult_support u₁ v₁ (Nat.ne_of_gt hm₁)
    obtain ⟨hu₂, _, _⟩ := S.mult_support u₂ v₂ (Nat.ne_of_gt hm₂)
    change u₁ ∈ bottleneckLineNodes at hu₁
    change u₂ ∈ bottleneckLineNodes at hu₂
    have hy₁ : u₁.2 = 0 := by
      simp only [bottleneckLineNodes, Finset.mem_insert, Finset.mem_singleton] at hu₁
      rcases hu₁ with rfl | rfl | rfl | rfl <;> rfl
    have hy₂ : u₂.2 = 0 := by
      simp only [bottleneckLineNodes, Finset.mem_insert, Finset.mem_singleton] at hu₂
      rcases hu₂ with rfl | rfl | rfl | rfl <;> rfl
    rcases hcross with ⟨_, _, _, _, hlo, _⟩ | ⟨_, _, _, _, hlo, _⟩ <;> omega

/-- Explicit local configuration `ω = {.right, .right}` at `(0, 0)` of `bottleneckLineGrid`
satisfying `nodePhi`, `BuilderValid`, and `IsNonCrossing` (non-vacuity of Proposition Part 4). -/
theorem bottleneckLineGrid_local_config_exists :
    ∃ ω ∈ nodePhi bottleneckLineGrid (0, 0),
      BuilderValid bottleneckLineGrid (0, 0) ω ∧
      (applyBuilder bottleneckLineGrid (0, 0) ω).IsNonCrossing := by
  refine ⟨Multiset.replicate 2 .right, ?_, ?_, ?_⟩
  · rw [mem_nodePhi_iff]
    have hm00 : bottleneckLineGrid.magn (0, 0) = 2 := by decide
    rw [hm00]
    refine ⟨by simp, fun d ↦ ?_⟩
    cases d <;> decide
  · rw [builderValid_iff]
    refine ⟨by decide, by decide, fun d hpos ↦ ?_⟩
    cases d
    · simp at hpos
    · exact ⟨(1, 0), by decide, by decide, by decide⟩
    · simp at hpos
    · simp at hpos
  · rw [NumberedGrid.isNonCrossing_def]
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    obtain ⟨hu₁, _, _⟩ :=
      (applyBuilder bottleneckLineGrid (0, 0) (Multiset.replicate 2 .right)).mult_support
        u₁ v₁ (Nat.ne_of_gt hm₁)
    obtain ⟨hu₂, _, _⟩ :=
      (applyBuilder bottleneckLineGrid (0, 0) (Multiset.replicate 2 .right)).mult_support
        u₂ v₂ (Nat.ne_of_gt hm₂)
    rw [applyBuilder_nodes] at hu₁ hu₂
    change u₁ ∈ bottleneckLineNodes at hu₁
    change u₂ ∈ bottleneckLineNodes at hu₂
    have hy₁ : u₁.2 = 0 := by
      simp only [bottleneckLineNodes, Finset.mem_insert, Finset.mem_singleton] at hu₁
      rcases hu₁ with rfl | rfl | rfl | rfl <;> rfl
    have hy₂ : u₂.2 = 0 := by
      simp only [bottleneckLineNodes, Finset.mem_insert, Finset.mem_singleton] at hu₂
      rcases hu₂ with rfl | rfl | rfl | rfl <;> rfl
    rcases hcross with ⟨_, _, _, _, hlo, _⟩ | ⟨_, _, _, _, hlo, _⟩ <;> omega

/-- `bottleneckLineGrid` is unsolvable by Proposition Part 4
(`unsolvable_of_all_completions_disconnected`), while all other five proposition parts do not
apply. -/
theorem bottleneckLineGrid_not_isSolvable :
    ¬ bottleneckLineGrid.IsSolvable := by
  refine unsolvable_of_all_completions_disconnected ⟨(0, 0), by decide, fun ω hphi hvalid _ ↦ ?_⟩
  obtain ⟨hcard, _⟩ := mem_nodePhi_iff.mp hphi
  have hvalid' := (builderValid_iff _ _ _).mp hvalid
  have hmag00 : bottleneckLineGrid.magn (0, 0) = 2 := by decide
  have hmag10 : bottleneckLineGrid.magn (1, 0) = 2 := by decide
  rw [hmag00] at hcard
  have htop : ω.count .top = 0 := by
    by_contra hnz
    obtain ⟨q, hq, _⟩ := hvalid'.2.2 .top (Nat.pos_of_ne_zero hnz)
    have hnone : neighbor? bottleneckLineNodes (0, 0) .top = none := by decide
    change neighbor? bottleneckLineNodes (0, 0) .top = some q at hq
    simp [hnone] at hq
  have hbot : ω.count .bottom = 0 := by
    by_contra hnz
    obtain ⟨q, hq, _⟩ := hvalid'.2.2 .bottom (Nat.pos_of_ne_zero hnz)
    have hnone : neighbor? bottleneckLineNodes (0, 0) .bottom = none := by decide
    change neighbor? bottleneckLineNodes (0, 0) .bottom = some q at hq
    simp [hnone] at hq
  have hleft : ω.count .left = 0 := by
    by_contra hnz
    obtain ⟨q, hq, _⟩ := hvalid'.2.2 .left (Nat.pos_of_ne_zero hnz)
    have hnone : neighbor? bottleneckLineNodes (0, 0) .left = none := by decide
    change neighbor? bottleneckLineNodes (0, 0) .left = some q at hq
    simp [hnone] at hq
  have hsum := card_dir_multiset_eq_sum_counts ω
  have hright : ω.count .right = 2 := by omega
  refine ⟨{(0, 0), (1, 0)}, ⟨(0, 0), by simp⟩, by decide, ?_, ?_⟩
  · intro u hu
    rw [applyBuilder_magn hvalid]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · simp [hcard, hmag00]
    · have hne : ((1, 0) : ℕ × ℕ) ≠ (0, 0) := by decide
      simp only [hne, ↓reduceIte]
      have hnbr : neighbor? bottleneckLineNodes (0, 0) .right = some (1, 0) := by decide
      change bottleneckLineGrid.magn (1, 0) - dirCountTo bottleneckLineNodes (0, 0) (1, 0) ω = 0
      rw [dirCountTo_of_neighbor? hnbr, hmag10, hright]
  · ext e
    simp only [Graph.mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro u v hlink hu hv
    rw [NumberedGrid.isLink_toGraph_iff] at hlink
    rcases hlink with ⟨_, _, _, _, hlt⟩
    rw [applyBuilder_mult hvalid] at hlt
    have hzero : bottleneckLineGrid.mult s(u, v) = 0 := rfl
    rw [hzero, zero_add] at hlt
    have hdel : edgeDelta bottleneckLineNodes (0, 0) ω s(u, v) = 0 := by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      push Not at hv
      rcases hu with rfl | rfl
      · rw [edgeDelta_mk_left]
        refine dirCountTo_eq_zero_of_not_mem_neighborFinset ?_ ω
        have hnbr00 : neighborFinset bottleneckLineNodes (0, 0) = {(1, 0)} := by decide
        rw [hnbr00, Finset.mem_singleton]
        exact hv.2
      · exact edgeDelta_eq_zero_of_ne (by decide) hv.1 ω
    change edgeDelta bottleneckLineNodes (0, 0) ω s(u, v) = 0 at hdel
    change e.2 < edgeDelta bottleneckLineNodes (0, 0) ω s(u, v) at hlt
    omega

/-! ### Initial-Grid Witnesses for Proposition Parts 1–3 -/

/-- Two-node initial $2$-grid with diagonally placed nodes `{(0, 0), (1, 1)}` having no neighbors
(Proposition Part 1). -/
def isolatedExampleGrid : NumberedGrid where
  k := 2
  k_pos := by decide
  nodes := {(0, 0), (1, 1)}
  magn := fun p ↦ if p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) then 2 else 0
  magn_support := fun _ hp ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hp
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 2
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `isolatedExampleGrid` is a valid initial $2$-grid. -/
theorem isolatedExampleGrid_isInitial : isolatedExampleGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  change p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) at hp
  change 0 < if p ∈ ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) then 2 else 0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  decide

/-- `isolatedExampleGrid` is unsolvable by Proposition Part 1 (`unsolvable_of_isolated_node`). -/
theorem isolatedExampleGrid_not_isSolvable : ¬ isolatedExampleGrid.IsSolvable :=
  unsolvable_of_isolated_node ⟨(0, 0), by decide, by decide, by decide⟩

/-- Two-node initial $3$-grid on `{(0, 0), (1, 0)}` with magnitudes `1` and `2`, whose sum `3` is
odd (Proposition Part 2). -/
def oddSumExampleGrid : NumberedGrid where
  k := 3
  k_pos := by decide
  nodes := {(0, 0), (1, 0)}
  magn := fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then 2 else 0
  magn_support := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    push Not at hp
    simp [hp.1, hp.2]
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 3
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `oddSumExampleGrid` is a valid initial $3$-grid. -/
theorem oddSumExampleGrid_isInitial : oddSumExampleGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  simp only [oddSumExampleGrid, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- `oddSumExampleGrid` is unsolvable by Proposition Part 2 (`unsolvable_of_odd_sum_magn`). -/
theorem oddSumExampleGrid_not_isSolvable : ¬ oddSumExampleGrid.IsSolvable := by
  refine unsolvable_of_odd_sum_magn ?_
  have hsum : (∑ p ∈ oddSumExampleGrid.nodes, oddSumExampleGrid.magn p) = 3 := by decide
  rw [hsum]
  exact ⟨1, rfl⟩

/-- Two-node initial $4$-grid on `{(0, 0), (1, 0)}` with magnitudes `1` and `3`, where `(1, 0)`
exceeds the magnitude sum of its neighbors (Proposition Part 3). -/
def neighborSumLtExampleGrid : NumberedGrid where
  k := 4
  k_pos := by decide
  nodes := {(0, 0), (1, 0)}
  magn := fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then 3 else 0
  magn_support := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    push Not at hp
    simp [hp.1, hp.2]
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 4
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `neighborSumLtExampleGrid` is a valid initial $4$-grid. -/
theorem neighborSumLtExampleGrid_isInitial : neighborSumLtExampleGrid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  simp only [neighborSumLtExampleGrid, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- `neighborSumLtExampleGrid` is unsolvable by Proposition Part 3
(`unsolvable_of_neighbor_magn_sum_lt` at `(1, 0)`). -/
theorem neighborSumLtExampleGrid_not_isSolvable : ¬ neighborSumLtExampleGrid.IsSolvable :=
  unsolvable_of_neighbor_magn_sum_lt ⟨(1, 0), by decide, by decide⟩

/-! ### Punctured $3 \times 3$ Numberlink Example ($k = 2$) and Explicit Solution -/

/-- Node set of the punctured $3 \times 3$ grid (`3 × 3` minus the center `(1, 1)`). -/
def example1Nodes : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (0, 2), (1, 2), (2, 2)}

/-- Definitional unfolding of `example1Nodes`. -/
theorem example1Nodes_def :
    example1Nodes = {(0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (0, 2), (1, 2), (2, 2)} := by rfl

/-- Initial magnitudes of the punctured $3 \times 3$ $2$-grid puzzle. -/
def example1Magn (p : ℕ × ℕ) : ℕ :=
  if p = (0, 2) then 3
  else if p = (1, 2) then 5
  else if p = (2, 2) then 3
  else if p = (0, 1) then 4
  else if p = (2, 1) then 2
  else if p = (0, 0) then 4
  else if p = (1, 0) then 6
  else if p = (2, 0) then 3
  else 0

/-- Initial punctured $3 \times 3$ numbered $2$-grid puzzle. -/
def example1Grid : NumberedGrid where
  k := 2
  k_pos := by decide
  nodes := example1Nodes
  magn := example1Magn
  magn_support := fun p hp ↦ by
    simp only [example1Nodes, Finset.mem_insert, Finset.mem_singleton] at hp
    push Not at hp
    rcases hp with ⟨h00, h10, h20, h01, h21, h02, h12, h22⟩
    simp [example1Magn, h00, h10, h20, h01, h21, h02, h12, h22]
  mult := fun _ ↦ 0
  mult_le_k := fun _ ↦ Nat.zero_le 2
  mult_support := fun _ _ h ↦ absurd rfl h

/-- `example1Grid` is a valid initial $2$-grid. -/
theorem example1Grid_isInitial : example1Grid.IsInitial := by
  rw [NumberedGrid.isInitial_def]
  refine ⟨fun _ ↦ rfl, fun p hp ↦ ?_⟩
  simp only [example1Grid, example1Nodes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Edge multiplicities of the full solution to `example1Grid`, including the double vertical
connection `s((1, 2), (1, 0))` across the missing center `(1, 1)`. -/
def example1SolMult (e : Sym2 (ℕ × ℕ)) : ℕ :=
  if e = s((0, 2), (1, 2)) ∨ e = s((2, 2), (2, 1)) ∨ e = s((2, 1), (2, 0)) then 1
  else if e = s((1, 2), (2, 2)) ∨ e = s((0, 2), (0, 1)) ∨ e = s((1, 2), (1, 0)) ∨
      e = s((0, 1), (0, 0)) ∨ e = s((0, 0), (1, 0)) ∨ e = s((1, 0), (2, 0)) then 2
  else 0

private theorem example1SolMult_active_cases {u v : ℕ × ℕ}
    (h : example1SolMult s(u, v) ≠ 0) :
    s(u, v) = s((0, 2), (1, 2)) ∨ s(u, v) = s((2, 2), (2, 1)) ∨
    s(u, v) = s((2, 1), (2, 0)) ∨ s(u, v) = s((1, 2), (2, 2)) ∨
    s(u, v) = s((0, 2), (0, 1)) ∨ s(u, v) = s((1, 2), (1, 0)) ∨
    s(u, v) = s((0, 1), (0, 0)) ∨ s(u, v) = s((0, 0), (1, 0)) ∨
    s(u, v) = s((1, 0), (2, 0)) := by
  by_contra hnot
  apply h
  dsimp only [example1SolMult]
  split_ifs with h1 h2
  · exfalso; tauto
  · exfalso; tauto
  · rfl

private theorem example1SolMult_horiz_unit {u v : ℕ × ℕ}
    (h : 0 < example1SolMult s(u, v)) (hy : u.2 = v.2) :
    max u.1 v.1 ≤ min u.1 v.1 + 1 := by
  have hac := example1SolMult_active_cases (Nat.ne_of_gt h)
  rcases hac with he | he | he | he | he | he | he | he | he <;>
    rw [Sym2.eq_iff] at he <;>
    (rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [skip; skip]) <;>
    revert hy <;> decide

/-- Explicit completed $2$-grid solving `example1Grid`. -/
def example1Solution : NumberedGrid where
  k := 2
  k_pos := by decide
  nodes := example1Nodes
  magn := fun _ ↦ 0
  magn_support := fun _ _ ↦ rfl
  mult := example1SolMult
  mult_le_k := fun e ↦ by
    dsimp only [example1SolMult]
    split_ifs <;> decide
  mult_support := fun u v hne ↦ by
    have hac := example1SolMult_active_cases hne
    have hnbr : AreNeighbors example1Nodes u v := by
      rcases hac with he | he | he | he | he | he | he | he | he <;>
        rw [Sym2.eq_iff] at he <;>
        (rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    exact ⟨hnbr.mem.1, hnbr.mem.2, hnbr⟩

/-- `example1Solution` solves `example1Grid`. -/
theorem example1Solution_solves : example1Solution.Solves example1Grid := by
  rw [NumberedGrid.solves_iff]
  refine ⟨rfl, rfl, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro p hp
    rw [example1Solution.incidenceCount_toGraph_eq_sum_neighbors p,
      example1Grid.incidenceCount_toGraph_eq_sum_neighbors p]
    have hzero : ∑ q ∈ neighborFinset example1Grid.nodes p, example1Grid.mult s(p, q) = 0 := by
      simp [example1Grid]
    rw [hzero, zero_add]
    simp only [example1Grid, example1Solution, example1Nodes, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [NumberedGrid.isNonCrossing_def]
    intro u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    rcases hcross with ⟨hy, _, hlo, hhi, _, _⟩ | ⟨hy, _, hlo, hhi, _, _⟩ <;>
      [have hunit := example1SolMult_horiz_unit hm₁ hy;
       have hunit := example1SolMult_horiz_unit hm₂ hy] <;> omega
  · refine connected_of_reachable_from_base (x₀ := (0, 0))
      (by simp [example1Solution, example1Nodes]) ?_
    have r10 := reachable_of_mult_pos (S := example1Solution) (u := (0, 0)) (v := (1, 0))
      (by decide)
    have r20 := r10.trans (reachable_of_mult_pos (v := (2, 0)) (by decide))
    have r21 := r20.trans (reachable_of_mult_pos (v := (2, 1)) (by decide))
    have r22 := r21.trans (reachable_of_mult_pos (v := (2, 2)) (by decide))
    have r12 := r22.trans (reachable_of_mult_pos (v := (1, 2)) (by decide))
    have r02 := r12.trans (reachable_of_mult_pos (v := (0, 2)) (by decide))
    have r01 := r02.trans (reachable_of_mult_pos (v := (0, 1)) (by decide))
    intro y hy
    simp only [example1Solution, example1Nodes, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Graph.Reachable.refl (by simp [example1Solution, example1Nodes])
    · exact r10
    · exact r20
    · exact r01
    · exact r21
    · exact r02
    · exact r12
    · exact r22

/-- The punctured $3 \times 3$ $2$-grid puzzle is solvable. -/
theorem example1Grid_isSolvable : example1Grid.IsSolvable :=
  (NumberedGrid.isSolvable_iff example1Grid).mpr ⟨example1Solution, example1Solution_solves⟩

end Papers.arxiv_2210_02888
