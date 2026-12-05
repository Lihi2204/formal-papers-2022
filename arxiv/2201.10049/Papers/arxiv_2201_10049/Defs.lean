module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng,
   Kun He, "An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem",
   arXiv:2201.10049, https://arxiv.org/abs/2201.10049. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Problem Formulation and KM Definitions (`arXiv:2201.10049`, Sections 3 and 5.1)

Core definitions and foundational properties for the Partitioning Min-Max Weighted Matching (PMMWM)
problem and the Kuhn–Munkres (KM) bipartite matching framework from Wang, Xie, Zheng, and He,
*An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem*
(`arXiv:2201.10049`), built directly on the bipartite matching and weighted-matching duality
carriers of `CslibFrontier.Algorithms.Lean.MaxFlow`.

## Main definitions

* `PMMWMInstance`, `BoundedPartition`, `IsUSaturatingMatching`, `partitionWeight`,
  `pmmwmObjective`, `IsOptimalPMMWMSolution`: combinatorial formulation of PMMWM (Section 3,
  `main.tex:301-308`).
* `IsFeasiblePMMWMILP`, `ilpObjective`, `IsLiteralPMMWMILP`: binary integer linear programming
  formulation of PMMWM (Section 3, `main.tex:314-350`), separating the repaired constraints
  (1), (2), (4) from the literal constraint (3) (`main.tex:325`).
* `IsAlternatingPath`, `IsAlternatingVertexPath`, `IsAugmentingPath`: alternating and augmenting
  paths on bipartite graphs (Definitions 5.1–5.2, `main.tex:469-475`), linked directly to
  `Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath`.
* `IsFeasibleLabel`, `equivalenceSubgraph`: vertex labels and equivalence (equality) subgraphs
  (Definitions 5.3–5.4, `main.tex:477-483`), linked by sign negation to
  `Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential`.
* `matchingWeight`, `IsMaxWeightPerfectMatching`: maximum-weight perfect matchings and primal-dual
  complementary slackness optimality (`main.tex:656-660`).

## Main results

* `IsUSaturatingMatching.isMaxMatching`: every `U`-saturating matching is a maximum matching.
* `pmmwmObjective_one`, `isOptimalPMMWMSolution_one_iff`: single-partition (`m = 1`) reduction to
  minimum-weight maximum matching (`main.tex:292`).
* `pmmwm_ilp_equiv_combinatorial`: exact equivalence between combinatorial PMMWM solutions and the
  repaired binary ILP (`main.tex:314-350`).
* `literalPMMWMILP_infeasible_of_deg_ge_two`, `literalPMMWMILP_infeasible_K22`: infeasibility
  witness for literal constraint (3) (`main.tex:325`) whenever some vertex in `U` has degree `≥ 2`.
* `isAugmentingPath_iff_alternating_ends_free`: augmenting paths are alternating paths with both
  endpoints unmatched.
* `isMaxWeightPerfectMatching_of_equivalenceSubgraph`: primal-dual complementary slackness
  optimality theorem (`main.tex:658-660`).
-/

public section

namespace Papers.arxiv_2201_10049

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Section 3: Partitioning Min-Max Weighted Matching (PMMWM) Formulation -/

section PMMWM

variable {L R α : Type*}

/-- A weighted bipartite graph instance of the Partitioning Min-Max Weighted Matching (PMMWM)
problem (`main.tex:301-308`): bipartite graph `G = (L, R, adj)` with nonnegative edge costs
`cost : L × R → α`, number of partitions `numParts > 0`, and partition cardinality bound
`partCap`. -/
@[ext]
structure PMMWMInstance (L R α : Type*) [Zero α] [LE α] where
  /-- Edge indicator of the bipartite graph `G = (L, R, E)`. -/
  adj : L × R → Bool
  /-- Nonnegative edge weight `c_{uv}` associated with each pair `(u, v)`. -/
  cost : L × R → α
  /-- Number of disjoint partitions `m` of `L`. -/
  numParts : ℕ
  /-- Upper bound `ū` on the cardinality of each partition `U_k`. -/
  partCap : ℕ
  /-- At least one partition (`m ≥ 1`). -/
  numParts_pos : 0 < numParts
  /-- Nonnegativity of edge weights (`c_{uv} ∈ ℚ⁺₀`). -/
  cost_nonneg : ∀ e, adj e = true → 0 ≤ cost e

/-- A partition `𝒫 = (U₁, …, U_m)` of a finite vertex set `L` into `m` disjoint (possibly empty)
subsets, each containing at most `cap` vertices (`main.tex:307`). -/
@[ext]
structure BoundedPartition (L : Type*) [Fintype L] (m cap : ℕ) where
  /-- Partition index assigned to each vertex `u ∈ L`. -/
  assign : L → Fin m
  /-- Each partition has cardinality at most `cap`. -/
  card_le : ∀ k : Fin m, (Finset.univ.filter fun u => assign u = k).card ≤ cap

/-- The `k`-th part `U_k = {u ∈ L | assign u = k}` of a bounded partition. -/
@[expose] def BoundedPartition.part [Fintype L] {m cap : ℕ}
    (P : BoundedPartition L m cap) (k : Fin m) : Finset L :=
  Finset.univ.filter fun u => P.assign u = k

@[simp]
theorem BoundedPartition.mem_part [Fintype L] {m cap : ℕ}
    (P : BoundedPartition L m cap) (k : Fin m) (u : L) :
    u ∈ P.part k ↔ P.assign u = k := by
  simp [BoundedPartition.part]

/-- Every part of a `BoundedPartition` has cardinality at most `cap`. -/
theorem BoundedPartition.card_part_le [Fintype L] {m cap : ℕ}
    (P : BoundedPartition L m cap) (k : Fin m) : (P.part k).card ≤ cap :=
  P.card_le k

/-- Distinct parts of a `BoundedPartition` are pairwise disjoint. -/
theorem BoundedPartition.pairwiseDisjoint_part [Fintype L] {m cap : ℕ}
    (P : BoundedPartition L m cap) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m)) P.part := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [BoundedPartition.mem_part] at hu₁ hu₂
  exact hne (hu₁.symm.trans hu₂)

/-- The parts of a `BoundedPartition` cover the entire vertex set `L`. -/
theorem BoundedPartition.biUnion_part [Fintype L] [DecidableEq L] {m cap : ℕ}
    (P : BoundedPartition L m cap) :
    Finset.univ.biUnion P.part = Finset.univ := by
  ext u
  simp

/-- The cardinalities of the parts sum to `|L|`. -/
theorem BoundedPartition.sum_card_part [Fintype L] {m cap : ℕ}
    (P : BoundedPartition L m cap) :
    ∑ k : Fin m, (P.part k).card = Fintype.card L := by
  classical
  rw [← Finset.card_biUnion (fun k₁ _ k₂ _ h => P.pairwiseDisjoint_part trivial trivial h),
    P.biUnion_part, Finset.card_univ]

/-- A `U`-saturating matching of `G`: a matching covering every left vertex `u ∈ L`
(`|Π| = |L|`, `main.tex:307`). -/
@[expose] def IsUSaturatingMatching [DecidableEq L] [Fintype L]
    (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧ matchedLeft M = Finset.univ

/-- Any `U`-saturating matching has cardinality `|L|`. -/
theorem IsUSaturatingMatching.card_eq [DecidableEq L] [Fintype L]
    {G : L × R → Bool} {M : Finset (L × R)} (hM : IsUSaturatingMatching G M) :
    M.card = Fintype.card L := by
  rw [← card_matchedLeft hM.1, hM.2, Finset.card_univ]

/-- Every `U`-saturating matching is a maximum-cardinality matching of `G` (`main.tex:307`). -/
theorem IsUSaturatingMatching.isMaxMatching [DecidableEq L] [Fintype L]
    {G : L × R → Bool} {M : Finset (L × R)} (hM : IsUSaturatingMatching G M) :
    IsMaxMatching G M := by
  refine ⟨hM.1, fun M' hM' => ?_⟩
  rw [hM.card_eq, ← card_matchedLeft hM']
  exact Finset.card_le_univ (matchedLeft M')

/-- When `|L| = |R|`, a `U`-saturating matching is precisely a perfect matching. -/
theorem isUSaturatingMatching_iff_isPerfectMatching_of_card_eq
    [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    (hcard : Fintype.card L = Fintype.card R) (G : L × R → Bool) (M : Finset (L × R)) :
    IsUSaturatingMatching G M ↔ IsPerfectMatching G M := by
  constructor
  · intro hM
    refine ⟨hM.1, hM.2, Finset.eq_univ_of_card _ ?_⟩
    rw [card_matchedRight hM.1, hM.card_eq, hcard]
  · exact fun hM => ⟨hM.1, hM.2.1⟩

/-- The weight of the `k`-th partition `U_k` under matching `M`:
`∑_{u ∈ U_k, (u, v) ∈ M} c_{uv}` (`main.tex:307`). -/
@[expose] def partitionWeight [Fintype L] [AddCommMonoid α] {m cap : ℕ}
    (c : L × R → α) (P : BoundedPartition L m cap) (M : Finset (L × R)) (k : Fin m) : α :=
  ∑ e ∈ M.filter (fun e => P.assign e.1 = k), c e

/-- Each partition weight equals the matching cost of the edges incident to that partition. -/
theorem partitionWeight_eq_matchingCost_filter [Fintype L] [AddCommMonoid α] {m cap : ℕ}
    (c : L × R → α) (P : BoundedPartition L m cap) (M : Finset (L × R)) (k : Fin m) :
    partitionWeight c P M k = matchingCost c (M.filter (fun e => P.assign e.1 = k)) :=
  rfl

/-- The PMMWM evaluation function
`f(𝒫, Π) := max_{k ∈ {1, …, m}} { ∑_{u ∈ U_k, (u, v) ∈ Π} c_{uv} }` (`main.tex:307`). -/
def pmmwmObjective [Fintype L] [AddCommMonoid α] [LinearOrder α] {m cap : ℕ}
    (c : L × R → α) (hm : 0 < m) (P : BoundedPartition L m cap) (M : Finset (L × R)) : α :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (partitionWeight c P M)

/-- Every partition's weight is at most the PMMWM objective value. -/
theorem partitionWeight_le_pmmwmObjective [Fintype L] [AddCommMonoid α] [LinearOrder α]
    {m cap : ℕ} (c : L × R → α) (hm : 0 < m) (P : BoundedPartition L m cap)
    (M : Finset (L × R)) (k : Fin m) :
    partitionWeight c P M k ≤ pmmwmObjective c hm P M :=
  Finset.le_sup' (partitionWeight c P M) (Finset.mem_univ k)

/-- The PMMWM objective is at most `B` iff every partition has weight at most `B`. -/
theorem pmmwmObjective_le_iff [Fintype L] [AddCommMonoid α] [LinearOrder α]
    {m cap : ℕ} (c : L × R → α) (hm : 0 < m) (P : BoundedPartition L m cap)
    (M : Finset (L × R)) (B : α) :
    pmmwmObjective c hm P M ≤ B ↔ ∀ k : Fin m, partitionWeight c P M k ≤ B :=
  ⟨fun h k => (partitionWeight_le_pmmwmObjective c hm P M k).trans h,
   fun h => Finset.sup'_le _ _ fun k _ => h k⟩

/-- The partition weights sum to the total matching cost. -/
theorem sum_partitionWeight_eq_matchingCost [Fintype L] [AddCommMonoid α]
    {m cap : ℕ} (c : L × R → α) (P : BoundedPartition L m cap) (M : Finset (L × R)) :
    ∑ k : Fin m, partitionWeight c P M k = matchingCost c M := by
  unfold partitionWeight matchingCost
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : L × R => P.assign e.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

/-- Optimality of a feasible pair `(P, M)` for a PMMWM instance (`main.tex:307`). -/
def IsOptimalPMMWMSolution [DecidableEq L] [Fintype L]
    [AddCommMonoid α] [LinearOrder α]
    (inst : PMMWMInstance L R α)
    (P : BoundedPartition L inst.numParts inst.partCap) (M : Finset (L × R)) : Prop :=
  IsUSaturatingMatching inst.adj M ∧
    ∀ (P' : BoundedPartition L inst.numParts inst.partCap) (M' : Finset (L × R)),
      IsUSaturatingMatching inst.adj M' →
        pmmwmObjective inst.cost inst.numParts_pos P M ≤
          pmmwmObjective inst.cost inst.numParts_pos P' M'

/-- When `m = 1`, the PMMWM objective equals the total matching cost (`main.tex:292`). -/
theorem pmmwmObjective_one [Fintype L] [AddCommMonoid α] [LinearOrder α] {cap : ℕ}
    (c : L × R → α) (P : BoundedPartition L 1 cap) (M : Finset (L × R)) :
    pmmwmObjective c Nat.zero_lt_one P M = matchingCost c M := by
  have hsum := sum_partitionWeight_eq_matchingCost c P M
  rw [Fin.sum_univ_one] at hsum
  rw [← hsum]
  apply le_antisymm
  · rw [pmmwmObjective_le_iff]
    intro k
    rw [Fin.eq_zero k]
  · exact partitionWeight_le_pmmwmObjective c Nat.zero_lt_one P M 0

/-- Reduction of PMMWM with `m = 1` partition to the minimum-weight `U`-saturating matching
(assignment) problem (`main.tex:292`). -/
theorem isOptimalPMMWMSolution_one_iff [DecidableEq L] [Fintype L]
    [AddCommMonoid α] [LinearOrder α]
    (inst : PMMWMInstance L R α) (hm1 : inst.numParts = 1)
    (P : BoundedPartition L inst.numParts inst.partCap) (M : Finset (L × R)) :
    IsOptimalPMMWMSolution inst P M ↔
      IsUSaturatingMatching inst.adj M ∧
        ∀ M' : Finset (L × R), IsUSaturatingMatching inst.adj M' →
          matchingCost inst.cost M ≤ matchingCost inst.cost M' := by
  cases inst with
  | mk adj cost numParts partCap numParts_pos cost_nonneg =>
    dsimp only at hm1
    subst hm1
    simp only [IsOptimalPMMWMSolution, pmmwmObjective_one]
    exact ⟨fun ⟨hM, hopt⟩ => ⟨hM, fun M' hM' => hopt P M' hM'⟩,
      fun ⟨hM, hopt⟩ => ⟨hM, fun _ M' hM' => hopt M' hM'⟩⟩

/-! #### Binary ILP formulation (Section 3, `main.tex:314-350`) -/

/-- Repaired binary ILP feasibility for PMMWM (`main.tex:314-350`, constraints (1), (2), and (4)
for binary variables `z_{uvk} ∈ {0, 1}` supported on edges of `G`). -/
structure IsFeasiblePMMWMILP [Fintype L] [Fintype R]
    (G : L × R → Bool) (m cap : ℕ) (z : L × R × Fin m → ℕ) : Prop where
  /-- Each variable is binary (`z_{uvk} ∈ {0, 1}`). -/
  binary : ∀ u v k, z (u, v, k) ≤ 1
  /-- Variables vanish on non-edges (`e_{uv} ∉ E`). -/
  support : ∀ u v k, G (u, v) = false → z (u, v, k) = 0
  /-- Constraint (1): every `u ∈ U` is matched to one `v ∈ V` and placed in one partition. -/
  left_eq_one : ∀ u : L, ∑ k : Fin m, ∑ v : R, z (u, v, k) = 1
  /-- Constraint (2): every `v ∈ V` is matched at most once. -/
  right_le_one : ∀ v : R, ∑ k : Fin m, ∑ u : L, z (u, v, k) ≤ 1
  /-- Constraint (4): every partition `U_k` has cardinality at most `cap`. -/
  cap_le : ∀ k : Fin m, ∑ u : L, ∑ v : R, z (u, v, k) ≤ cap

/-- Weight of partition `k` in the binary ILP formulation: `∑_u ∑_v c_{uv} z_{uvk}`. -/
def ilpPartitionWeight [Fintype L] [Fintype R] [AddCommMonoid α] {m : ℕ}
    (c : L × R → α) (z : L × R × Fin m → ℕ) (k : Fin m) : α :=
  ∑ u : L, ∑ v : R, z (u, v, k) • c (u, v)

/-- Objective value of a binary ILP solution: `max_{k ∈ Fin m} ∑_u ∑_v c_{uv} z_{uvk}`. -/
def ilpObjective [Fintype L] [Fintype R] [AddCommMonoid α] [LinearOrder α] {m : ℕ}
    (c : L × R → α) (hm : 0 < m) (z : L × R × Fin m → ℕ) : α :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (ilpPartitionWeight c z)

/-- Indicator encoding `z_{uvk} = 1` iff `u ∈ U_k` and `(u, v) ∈ M` (`main.tex:314`). -/
def pmmwmIndicator [Fintype L] [DecidableEq L] [DecidableEq R] {m cap : ℕ}
    (P : BoundedPartition L m cap) (M : Finset (L × R)) : L × R × Fin m → ℕ :=
  fun x => if P.assign x.1 = x.2.2 ∧ (x.1, x.2.1) ∈ M then 1 else 0

private theorem sum_ite_one_zero_eq_card_filter {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    (∑ i : ι, if p i then (1 : ℕ) else 0) = (Finset.univ.filter p).card := by
  simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- Every combinatorial PMMWM feasible pair `(P, M)` defines a feasible repaired binary ILP
solution with the exact same partition weights and objective value. -/
theorem isFeasiblePMMWMILP_pmmwmIndicator [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : L × R → Bool} {m cap : ℕ}
    (P : BoundedPartition L m cap) {M : Finset (L × R)}
    (hM : IsUSaturatingMatching G M) :
    IsFeasiblePMMWMILP G m cap (pmmwmIndicator P M) := by
  refine ⟨fun u v k => ?_, fun u v k hG => ?_, fun u => ?_, fun v => ?_, fun k => ?_⟩
  · unfold pmmwmIndicator
    split_ifs <;> omega
  · unfold pmmwmIndicator
    split_ifs with h
    · exact absurd (hM.1.1 (u, v) h.2) (by simp [hG])
    · rfl
  · obtain ⟨v₀, hv₀⟩ := mem_matchedLeft.mp (hM.2 ▸ Finset.mem_univ u)
    have hinner : ∀ k : Fin m, ∑ v : R, pmmwmIndicator P M (u, v, k) =
        if P.assign u = k then 1 else 0 := by
      intro k
      by_cases hk : P.assign u = k
      · rw [ite_eq_left hk, Finset.sum_eq_single v₀]
        · simp [pmmwmIndicator, hk, hv₀]
        · intro v _ hne
          simp only [pmmwmIndicator, hk, true_and, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hv
          exact hne (hM.1.2.1 u v v₀ hv hv₀)
        · intro hv; exact absurd (Finset.mem_univ v₀) hv
      · rw [ite_eq_right hk]
        exact Finset.sum_eq_zero fun v _ => by simp [pmmwmIndicator, hk]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq Finset.univ (P.assign u) (fun _ => 1), ite_eq_left (Finset.mem_univ _)]
  · by_cases hv : v ∈ matchedRight M
    · obtain ⟨u₀, hu₀⟩ := mem_matchedRight.mp hv
      have hinner : ∀ k : Fin m, ∑ u : L, pmmwmIndicator P M (u, v, k) =
          if P.assign u₀ = k then 1 else 0 := by
        intro k
        rw [Finset.sum_eq_single u₀]
        · simp [pmmwmIndicator, hu₀]
        · intro u _ hne
          simp only [pmmwmIndicator, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro _ hu
          exact hne (hM.1.2.2 u u₀ v hu hu₀)
        · intro hu; exact absurd (Finset.mem_univ u₀) hu
      simp_rw [hinner]
      rw [Finset.sum_ite_eq Finset.univ (P.assign u₀) (fun _ => 1),
        ite_eq_left (Finset.mem_univ _)]
    · have hzero : ∀ k : Fin m, ∑ u : L, pmmwmIndicator P M (u, v, k) = 0 := by
        intro k
        refine Finset.sum_eq_zero fun u _ => ?_
        simp only [pmmwmIndicator, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro _ hu
        exact hv (mem_matchedRight.mpr ⟨u, hu⟩)
      simp_rw [hzero]
      simp
  · have hrow : ∀ u : L, ∑ v : R, pmmwmIndicator P M (u, v, k) =
        if P.assign u = k then 1 else 0 := by
      intro u
      obtain ⟨v₀, hv₀⟩ := mem_matchedLeft.mp (hM.2 ▸ Finset.mem_univ u)
      by_cases hk : P.assign u = k
      · rw [ite_eq_left hk, Finset.sum_eq_single v₀]
        · simp [pmmwmIndicator, hk, hv₀]
        · intro v _ hne
          simp only [pmmwmIndicator, hk, true_and, ite_eq_right_iff, one_ne_zero, imp_false]
          intro hv
          exact hne (hM.1.2.1 u v v₀ hv hv₀)
        · intro hv; exact absurd (Finset.mem_univ v₀) hv
      · rw [ite_eq_right hk]
        exact Finset.sum_eq_zero fun v _ => by simp [pmmwmIndicator, hk]
    simp_rw [hrow, sum_ite_one_zero_eq_card_filter]
    exact P.card_le k

/-- The binary indicator of `(P, M)` has the exact same per-partition weight as `(P, M)`. -/
theorem ilpPartitionWeight_pmmwmIndicator [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [AddCommMonoid α] {m cap : ℕ}
    (c : L × R → α) (P : BoundedPartition L m cap) (M : Finset (L × R)) (k : Fin m) :
    ilpPartitionWeight c (pmmwmIndicator P M) k = partitionWeight c P M k := by
  unfold ilpPartitionWeight partitionWeight
  rw [← Fintype.sum_prod_type']
  have hterm : ∀ e : L × R, pmmwmIndicator P M (e.1, e.2, k) • c e =
      if e ∈ M.filter (fun e => P.assign e.1 = k) then c e else 0 := by
    intro ⟨u, v⟩
    simp only [pmmwmIndicator, Finset.mem_filter]
    by_cases h : P.assign u = k ∧ (u, v) ∈ M
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, one_nsmul]
    · rw [ite_eq_right h, ite_eq_right (fun ⟨h1, h2⟩ => h ⟨h2, h1⟩), zero_nsmul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact correspondence between combinatorial PMMWM feasible solutions and repaired binary ILP
feasible solutions (`main.tex:314-350`), preserving the PMMWM objective value. -/
theorem pmmwm_ilp_equiv_combinatorial [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [AddCommMonoid α] [LinearOrder α]
    {G : L × R → Bool} {m cap : ℕ} (c : L × R → α) (hm : 0 < m) :
    (∀ (P : BoundedPartition L m cap) (M : Finset (L × R)),
      IsUSaturatingMatching G M →
        IsFeasiblePMMWMILP G m cap (pmmwmIndicator P M) ∧
          ilpObjective c hm (pmmwmIndicator P M) = pmmwmObjective c hm P M) ∧
    (∀ z : L × R × Fin m → ℕ, IsFeasiblePMMWMILP G m cap z →
      ∃ (P : BoundedPartition L m cap) (M : Finset (L × R)),
        IsUSaturatingMatching G M ∧
          pmmwmIndicator P M = z ∧
          pmmwmObjective c hm P M = ilpObjective c hm z) := by
  refine ⟨fun P M hM => ⟨isFeasiblePMMWMILP_pmmwmIndicator P hM, ?_⟩, fun z hz => ?_⟩
  · unfold ilpObjective pmmwmObjective
    congr 1
    funext k
    exact ilpPartitionWeight_pmmwmIndicator c P M k
  · have hex : ∀ u : L, ∃! vk : R × Fin m, z (u, vk.1, vk.2) = 1 := by
      intro u
      have hsum : ∑ vk : R × Fin m, z (u, vk.1, vk.2) = 1 := by
        rw [Fintype.sum_prod_type_right]
        exact hz.left_eq_one u
      obtain ⟨vk, _, hvk_pos⟩ : ∃ vk ∈ (Finset.univ : Finset (R × Fin m)),
          0 < z (u, vk.1, vk.2) := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ vk : R × Fin m, z (u, vk.1, vk.2) = 0 :=
          Finset.sum_eq_zero fun vk _ => Nat.eq_zero_of_le_zero (hnone vk (Finset.mem_univ _))
        omega
      have hvk_one : z (u, vk.1, vk.2) = 1 := by
        have := hz.binary u vk.1 vk.2
        omega
      refine ⟨vk, hvk_one, fun vk' hvk' => ?_⟩
      by_contra hne
      have hle : z (u, vk.1, vk.2) + z (u, vk'.1, vk'.2) ≤
          ∑ p : R × Fin m, z (u, p.1, p.2) := by
        have hsub : ({vk, vk'} : Finset (R × Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset (f := fun p : R × Fin m => z (u, p.1, p.2)) hsub
        rwa [Finset.sum_pair (Ne.symm hne)] at this
      omega
    choose f hf_one hf_uniq using hex
    have hz_eq : ∀ u v k, z (u, v, k) = if f u = (v, k) then 1 else 0 := by
      intro u v k
      by_cases h : f u = (v, k)
      · rw [ite_eq_left h]
        have h1 : z (u, (f u).1, (f u).2) = 1 := hf_one u
        rwa [h] at h1
      · rw [ite_eq_right h]
        have hle := hz.binary u v k
        by_contra hne
        have h1 : z (u, v, k) = 1 := by omega
        exact h (hf_uniq u (v, k) h1).symm
    let P : BoundedPartition L m cap :=
      { assign := fun u => (f u).2
        card_le := fun k => by
          have hcap := hz.cap_le k
          have hrow : ∀ u : L, ∑ v : R, z (u, v, k) = if (f u).2 = k then 1 else 0 := by
            intro u
            by_cases hk : (f u).2 = k
            · rw [ite_eq_left hk, Finset.sum_eq_single (f u).1]
              · have heq : f u = ((f u).1, k) := Prod.ext rfl hk
                rw [hz_eq, ite_eq_left heq]
              · intro v _ hne
                rw [hz_eq, ite_eq_right (fun heq => hne (congrArg Prod.fst heq).symm)]
              · intro hv; exact absurd (Finset.mem_univ _) hv
            · rw [ite_eq_right hk]
              refine Finset.sum_eq_zero fun v _ => ?_
              rw [hz_eq, ite_eq_right (fun heq => hk (congrArg Prod.snd heq))]
          simp_rw [hrow, sum_ite_one_zero_eq_card_filter] at hcap
          exact hcap }
    let M : Finset (L × R) := Finset.univ.image fun u => (u, (f u).1)
    have hmemM : ∀ u v, (u, v) ∈ M ↔ (f u).1 = v := by
      intro u v
      simp only [M, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨u', hu', hv'⟩ => hu' ▸ hv', fun hv => ⟨u, rfl, hv⟩⟩
    have hM : IsUSaturatingMatching G M := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro ⟨u, v⟩ huv
        rw [hmemM] at huv
        by_contra hG
        have hGf : G (u, v) = false := Bool.eq_false_iff.mpr hG
        have h0 := hz.support u v (f u).2 hGf
        have h1 : z (u, (f u).1, (f u).2) = 1 := hf_one u
        rw [huv] at h1
        omega
      · intro u v₁ v₂ h₁ h₂
        rw [hmemM] at h₁ h₂
        exact h₁.symm.trans h₂
      · intro u₁ u₂ v h₁ h₂
        rw [hmemM] at h₁ h₂
        by_contra hne
        have hle := hz.right_le_one v
        have hsum_eq : ∑ k : Fin m, ∑ u : L, z (u, v, k) =
            ∑ u : L, ∑ k : Fin m, z (u, v, k) := Finset.sum_comm
        rw [hsum_eq] at hle
        have hcol : ∀ u : L, (f u).1 = v → ∑ k : Fin m, z (u, v, k) = 1 := by
          intro u hu
          rw [Finset.sum_eq_single (f u).2]
          · have heq : f u = (v, (f u).2) := Prod.ext hu rfl
            rw [hz_eq, ite_eq_left heq]
          · intro k _ hkn
            rw [hz_eq, ite_eq_right (fun heq => hkn (congrArg Prod.snd heq).symm)]
          · intro hk; exact absurd (Finset.mem_univ _) hk
        have hpair : (∑ k : Fin m, z (u₁, v, k)) + (∑ k : Fin m, z (u₂, v, k)) ≤
            ∑ u : L, ∑ k : Fin m, z (u, v, k) := by
          have := Finset.sum_le_sum_of_subset
            (f := fun u : L => ∑ k : Fin m, z (u, v, k))
            (Finset.subset_univ ({u₁, u₂} : Finset L))
          rwa [Finset.sum_pair hne] at this
        rw [hcol u₁ h₁, hcol u₂ h₂] at hpair
        omega
      · refine Finset.eq_univ_of_forall fun u => ?_
        exact mem_matchedLeft.mpr ⟨(f u).1, (hmemM u (f u).1).mpr rfl⟩
    have hind : pmmwmIndicator P M = z := by
      funext ⟨u, v, k⟩
      rw [hz_eq u v k]
      simp only [pmmwmIndicator, P, hmemM]
      by_cases h : (f u).2 = k ∧ (f u).1 = v
      · rw [ite_eq_left h, ite_eq_left (Prod.ext h.2 h.1)]
      · rw [ite_eq_right h,
          ite_eq_right (fun heq => h ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩)]
    refine ⟨P, M, hM, hind, ?_⟩
    rw [← hind]
    unfold ilpObjective pmmwmObjective
    congr 1
    funext k
    exact (ilpPartitionWeight_pmmwmIndicator c P M k).symm

/-- The literal binary ILP of `main.tex:323-326`, which additionally includes constraint (3):
`∑_{k=1}^m z_{uvk} = 1` for every edge `e_{uv} ∈ E` (`main.tex:325`). -/
structure IsLiteralPMMWMILP [Fintype L] [Fintype R]
    (G : L × R → Bool) (m cap : ℕ) (z : L × R × Fin m → ℕ) : Prop
    extends IsFeasiblePMMWMILP G m cap z where
  /-- Literal constraint (3) (`main.tex:325`): `∑_k z_{uvk} = 1` for every edge `(u, v) ∈ E`. -/
  edge_eq_one : ∀ u v, G (u, v) = true → ∑ k : Fin m, z (u, v, k) = 1

/-- **Formalization note witness (Section 3, `main.tex:325`)**: whenever some vertex `u ∈ L` has at
least two incident edges in `G`, literal constraint (3) contradicts constraint (1), so the literal
ILP feasible set is empty. -/
theorem literalPMMWMILP_infeasible_of_deg_ge_two [Fintype L] [Fintype R]
    {G : L × R → Bool} {m cap : ℕ} {u : L} {v₁ v₂ : R}
    (hne : v₁ ≠ v₂) (h₁ : G (u, v₁) = true) (h₂ : G (u, v₂) = true)
    (z : L × R × Fin m → ℕ) :
    ¬ IsLiteralPMMWMILP G m cap z := by
  intro hz
  classical
  have hsum : ∑ v : R, ∑ k : Fin m, z (u, v, k) = 1 := by
    rw [Finset.sum_comm]
    exact hz.left_eq_one u
  have hpair : (∑ k : Fin m, z (u, v₁, k)) + (∑ k : Fin m, z (u, v₂, k)) ≤
      ∑ v : R, ∑ k : Fin m, z (u, v, k) := by
    have := Finset.sum_le_sum_of_subset
      (f := fun v : R => ∑ k : Fin m, z (u, v, k))
      (Finset.subset_univ ({v₁, v₂} : Finset R))
    rwa [Finset.sum_pair hne] at this
  rw [hz.edge_eq_one u v₁ h₁, hz.edge_eq_one u v₂ h₂] at hpair
  omega

/-- Concrete `K_{2,2}` counterexample witnessing both the infeasibility of literal constraint (3)
(`main.tex:325`) and the non-emptiness of the repaired ILP (`IsFeasiblePMMWMILP`). -/
theorem literalPMMWMILP_infeasible_K22 :
    (∀ z : Fin 2 × Fin 2 × Fin 2 → ℕ, ¬ IsLiteralPMMWMILP (fun _ => true) 2 2 z) ∧
      ∃ z : Fin 2 × Fin 2 × Fin 2 → ℕ, IsFeasiblePMMWMILP (fun _ => true) 2 2 z := by
  refine ⟨fun z => literalPMMWMILP_infeasible_of_deg_ge_two (u := (0 : Fin 2))
    (v₁ := (0 : Fin 2)) (v₂ := (1 : Fin 2)) (by decide) rfl rfl z, ?_⟩
  let P : BoundedPartition (Fin 2) 2 2 :=
    { assign := id
      card_le := by decide }
  let M : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  refine ⟨pmmwmIndicator P M, isFeasiblePMMWMILP_pmmwmIndicator P ?_⟩
  refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩ <;> decide

end PMMWM

/-! ### Section 5.1: Alternating Paths, Augmenting Paths, Feasible Labels & Equivalence Subgraphs -/

section KMDefinitions

variable {L R α : Type*}

/-- **Definition 5.1 (Alternating Path, `main.tex:469-471`)** — vertex-sequence formulation on
`L ⊕ R` covering both odd-length and even-length paths: a simple path starting from an unmatched
vertex that traverses unmatched edges of `G` and matched edges of `M` alternately. -/
def IsAlternatingVertexPath [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (M : Finset (L × R)) (vs : List (L ⊕ R)) : Prop :=
  vs.Nodup ∧
    match vs with
    | [] => False
    | v₀ :: _ =>
      (match v₀ with
       | Sum.inl u => u ∉ matchedLeft M
       | Sum.inr v => v ∉ matchedRight M) ∧
      ∀ (i : ℕ) (h : i + 1 < vs.length),
        match vs[i]'(by omega), vs[i + 1]'h with
        | Sum.inl u, Sum.inr v =>
          if i % 2 = 0 then G (u, v) = true ∧ (u, v) ∉ M else (u, v) ∈ M
        | Sum.inr v, Sum.inl u =>
          if i % 2 = 0 then G (u, v) = true ∧ (u, v) ∉ M else (u, v) ∈ M
        | _, _ => False

/-- **Definition 5.1 (Alternating Path, `main.tex:469-471`)** — edge-pair formulation for
odd-length alternating paths starting from an unmatched vertex `u₀ ∈ L` and alternating
non-matching edges `(u_i, v_i) ∈ E \ M` with matching edges `(u_{i+1}, v_i) ∈ M`. -/
structure IsAlternatingPath [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (M : Finset (L × R)) (p : List (L × R)) : Prop where
  /-- The path contains at least one edge. -/
  ne_nil : p ≠ []
  /-- Every non-matching edge belongs to `G`. -/
  edge : ∀ e ∈ p, G e = true
  /-- None of the listed forward edges belongs to `M`. -/
  not_mem : ∀ e ∈ p, e ∉ M
  /-- Left vertices along the path are pairwise distinct. -/
  nodup_left : (p.map Prod.fst).Nodup
  /-- Right vertices along the path are pairwise distinct. -/
  nodup_right : (p.map Prod.snd).Nodup
  /-- The starting vertex `u₀` is unmatched. -/
  head_free : ∀ e ∈ p.head?, e.1 ∉ matchedLeft M
  /-- Consecutive forward edges are joined by matching edges `(u_{i+1}, v_i) ∈ M`. -/
  chain : p.IsChain fun a b => (b.1, a.2) ∈ M

/-- **Definition 5.2 (Augmenting Path, `main.tex:473-475`)**: directly references the canonical
bipartite augmenting path predicate `Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath`. -/
public abbrev IsAugmentingPath := @Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath

/-- Every forward edge on a `Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath` of a valid matching
lies outside the matching. -/
theorem IsAugmentingPath.not_mem [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)} {p : List (L × R)}
    (hM : IsMatching G M) (hp : IsAugmentingPath G M p) :
    ∀ e ∈ p, e ∉ M := by
  have htail : ∀ (u : L × R) (s : List (L × R)),
      ((u :: s).map Prod.snd).Nodup →
      (u :: s).IsChain (fun x y => (y.1, x.2) ∈ M) →
      ∀ x ∈ s, x ∉ M := by
    intro u s
    induction s generalizing u with
    | nil => intro _ _ _ hx; simp at hx
    | cons y s' ihs =>
      intro hnds hchs x hx hxm
      rw [List.isChain_cons_cons] at hchs
      rw [List.map_cons, List.nodup_cons] at hnds
      rcases List.mem_cons.mp hx with rfl | hx'
      · have heq : u.2 = x.2 := hM.2.1 x.1 u.2 x.2 hchs.1 hxm
        exact hnds.1 (heq ▸ List.mem_map.mpr ⟨x, List.mem_cons_self, rfl⟩)
      · exact ihs y hnds.2 hchs.2 x hx' hxm
  cases p with
  | nil => intro _ he; simp at he
  | cons a t =>
    intro e he hmem
    rcases List.mem_cons.mp he with rfl | he'
    · exact hp.head_free e rfl (mem_matchedLeft.mpr ⟨e.2, hmem⟩)
    · exact htail a t hp.nodup_right hp.chain e he' hmem

/-- **Definition 5.2 characterization (`main.tex:473-475`)**: for any valid matching `M`, an
augmenting path is precisely an alternating path whose ending vertex is also unmatched. -/
theorem isAugmentingPath_iff_alternating_ends_free [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)} (hM : IsMatching G M) (p : List (L × R)) :
    IsAugmentingPath G M p ↔
      IsAlternatingPath G M p ∧ ∀ e ∈ p.getLast?, e.2 ∉ matchedRight M := by
  constructor
  · intro hp
    exact ⟨⟨hp.ne_nil, hp.edge, hp.not_mem hM, hp.nodup_left, hp.nodup_right,
      hp.head_free, hp.chain⟩, hp.last_free⟩
  · rintro ⟨hp, hlast⟩
    exact ⟨hp.ne_nil, hp.edge, hp.nodup_left, hp.nodup_right, hp.head_free, hlast, hp.chain⟩

/-- **Definition 5.3 (Feasible Label, `main.tex:477-479`)**: vertex label assignment
`(exU, exV)` on `L` and `R` satisfying `ex_u + ex_v ≥ w_{uv}` for every edge `e_{uv} ∈ E`. -/
@[expose] def IsFeasibleLabel [Add α] [LE α]
    (G : L × R → Bool) (w : L × R → α) (exU : L → α) (exV : R → α) : Prop :=
  ∀ u v, G (u, v) = true → w (u, v) ≤ exU u + exV v

/-- Sign-negation duality between the paper's maximization feasible labels (`IsFeasibleLabel`) and
`Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential`. -/
theorem isFeasibleLabel_iff_isFeasiblePotential_neg
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    (G : L × R → Bool) (w : L × R → α) (exU : L → α) (exV : R → α) :
    IsFeasibleLabel G w exU exV ↔
      IsFeasiblePotential G (fun e => -w e) (fun u => -exU u) (fun v => -exV v) := by
  constructor <;> intro h u v hG
  · have hle := h u v hG
    rw [← neg_add]
    exact neg_le_neg hle
  · have hle := h u v hG
    rw [← neg_add] at hle
    exact neg_le_neg_iff.mp hle

/-- Sign-negation duality for nonnegative costs `c` negated to `-c` (`main.tex:467`). -/
theorem isFeasibleLabel_neg_iff_isFeasiblePotential
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    (G : L × R → Bool) (c : L × R → α) (exU : L → α) (exV : R → α) :
    IsFeasibleLabel G (fun e => -c e) exU exV ↔
      IsFeasiblePotential G c (fun u => -exU u) (fun v => -exV v) := by
  rw [isFeasibleLabel_iff_isFeasiblePotential_neg]
  simp only [neg_neg]

/-- **Definition 5.4 (Equivalence Subgraph, `main.tex:481-483`)**: the spanning subgraph on
`(L, R)` containing precisely those edges of `G` with `ex_u + ex_v = w_{uv}`. -/
@[expose] def equivalenceSubgraph [Add α] [DecidableEq α]
    (G : L × R → Bool) (w : L × R → α) (exU : L → α) (exV : R → α) : L × R → Bool :=
  fun e => G e && decide (exU e.1 + exV e.2 = w e)

/-- Edge membership characterization of the equivalence subgraph. -/
theorem equivalenceSubgraph_eq_true_iff [Add α] [DecidableEq α]
    (G : L × R → Bool) (w : L × R → α) (exU : L → α) (exV : R → α) (e : L × R) :
    equivalenceSubgraph G w exU exV e = true ↔
      G e = true ∧ exU e.1 + exV e.2 = w e := by
  simp [equivalenceSubgraph]

/-- The equivalence subgraph is a spanning subgraph of `G`. -/
theorem adj_of_equivalenceSubgraph [Add α] [DecidableEq α]
    {G : L × R → Bool} {w : L × R → α} {exU : L → α} {exV : R → α} {e : L × R}
    (he : equivalenceSubgraph G w exU exV e = true) :
    G e = true :=
  ((equivalenceSubgraph_eq_true_iff G w exU exV e).mp he).1

/-- Any matching of the equivalence subgraph is a matching of `G`. -/
theorem isMatching_of_equivalenceSubgraph [Add α] [DecidableEq α]
    {G : L × R → Bool} {w : L × R → α} {exU : L → α} {exV : R → α} {M : Finset (L × R)}
    (hM : IsMatching (equivalenceSubgraph G w exU exV) M) :
    IsMatching G M :=
  ⟨fun e he => adj_of_equivalenceSubgraph (hM.1 e he), hM.2.1, hM.2.2⟩

/-- Any perfect matching of the equivalence subgraph is a perfect matching of `G`. -/
theorem isPerfectMatching_of_equivalenceSubgraph [DecidableEq L] [DecidableEq R]
    [Fintype L] [Fintype R] [Add α] [DecidableEq α]
    {G : L × R → Bool} {w : L × R → α} {exU : L → α} {exV : R → α} {M : Finset (L × R)}
    (hM : IsPerfectMatching (equivalenceSubgraph G w exU exV) M) :
    IsPerfectMatching G M :=
  ⟨isMatching_of_equivalenceSubgraph hM.1, hM.2.1, hM.2.2⟩

/-- Total weight of a matching `M` (same sum as `Cslib.Algorithms.Lean.MaxFlow.matchingCost`). -/
public abbrev matchingWeight := @Cslib.Algorithms.Lean.MaxFlow.matchingCost

/-- Negating all edge weights negates the matching weight. -/
theorem matchingWeight_neg [AddCommGroup α] (c : L × R → α) (M : Finset (L × R)) :
    matchingWeight (fun e => -c e) M = -matchingCost c M := by
  simp only [matchingWeight, matchingCost, Finset.sum_neg_distrib]

/-- A maximum-weight perfect matching of `G` with respect to edge weights `w`
(`main.tex:658-660`). -/
@[expose] def IsMaxWeightPerfectMatching [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommMonoid α] [LE α] (G : L × R → Bool) (w : L × R → α) (M : Finset (L × R)) : Prop :=
  IsPerfectMatching G M ∧
    ∀ M' : Finset (L × R), IsPerfectMatching G M' → matchingWeight w M' ≤ matchingWeight w M

/-- Sign-negation duality between `IsMaxWeightPerfectMatching` and
`Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching` (`main.tex:467`). -/
theorem isMaxWeightPerfectMatching_neg_iff_isMinCostPerfectMatching
    [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    (G : L × R → Bool) (c : L × R → α) (M : Finset (L × R)) :
    IsMaxWeightPerfectMatching G (fun e => -c e) M ↔ IsMinCostPerfectMatching G c M := by
  constructor <;> rintro ⟨hM, hopt⟩ <;> refine ⟨hM, fun M' hM' => ?_⟩
  · have h := hopt M' hM'
    simp only [matchingWeight, matchingCost, Finset.sum_neg_distrib, neg_le_neg_iff] at h
    exact h
  · have h := hopt M' hM'
    simp only [matchingWeight, matchingCost, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact h

/-- **Weak duality (maximization form, `main.tex:656-658`)**: for any feasible label `(exU, exV)`
and any perfect matching `M`, the matching weight is at most `∑ exU + ∑ exV`. -/
theorem matchingWeight_le_label_sum
    [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {exU : L → α} {exV : R → α} {M : Finset (L × R)}
    (hM : IsPerfectMatching G M) (hf : IsFeasibleLabel G w exU exV) :
    matchingWeight w M ≤ ∑ u : L, exU u + ∑ v : R, exV v := by
  have hpot := hM.potential_le_cost
    ((isFeasibleLabel_iff_isFeasiblePotential_neg G w exU exV).mp hf)
  simp only [matchingCost, Finset.sum_neg_distrib, ← neg_add, neg_le_neg_iff] at hpot
  exact hpot

/-- **Complementary slackness (`main.tex:658`)**: weak duality holds with equality iff `M` is a
perfect matching in the equivalence subgraph of `(exU, exV)`. -/
theorem matchingWeight_eq_label_sum_iff
    [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] [DecidableEq α]
    {G : L × R → Bool} {w : L × R → α} {exU : L → α} {exV : R → α} {M : Finset (L × R)}
    (hM : IsPerfectMatching G M) (hf : IsFeasibleLabel G w exU exV) :
    matchingWeight w M = ∑ u : L, exU u + ∑ v : R, exV v ↔
      IsPerfectMatching (equivalenceSubgraph G w exU exV) M := by
  have hcs := hM.potential_eq_cost_iff
    ((isFeasibleLabel_iff_isFeasiblePotential_neg G w exU exV).mp hf)
  have hcs' : ∑ u : L, exU u + ∑ v : R, exV v = matchingWeight w M ↔
      ∀ e ∈ M, exU e.1 + exV e.2 = w e := by
    simpa only [matchingWeight, matchingCost, Finset.sum_neg_distrib, ← neg_add, neg_inj] using hcs
  rw [eq_comm, hcs']
  constructor
  · intro ht
    refine ⟨⟨fun e he => (equivalenceSubgraph_eq_true_iff G w exU exV e).mpr
      ⟨hM.1.1 e he, ht e he⟩, hM.1.2.1, hM.1.2.2⟩, hM.2.1, hM.2.2⟩
  · intro hMeq e he
    exact ((equivalenceSubgraph_eq_true_iff G w exU exV e).mp (hMeq.1.1 e he)).2

/-- **Primal-dual optimality (`main.tex:658-660`)**: any perfect matching in the equivalence
subgraph of a feasible label `(exU, exV)` is a maximum-weight perfect matching of `(G, w)`. -/
theorem isMaxWeightPerfectMatching_of_equivalenceSubgraph
    [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] [DecidableEq α]
    {G : L × R → Bool} {w : L × R → α} {exU : L → α} {exV : R → α} {M : Finset (L × R)}
    (hf : IsFeasibleLabel G w exU exV)
    (hMeq : IsPerfectMatching (equivalenceSubgraph G w exU exV) M) :
    IsMaxWeightPerfectMatching G w M ∧
      matchingWeight w M = ∑ u : L, exU u + ∑ v : R, exV v := by
  have hM : IsPerfectMatching G M := isPerfectMatching_of_equivalenceSubgraph hMeq
  have heq : matchingWeight w M = ∑ u : L, exU u + ∑ v : R, exV v :=
    (matchingWeight_eq_label_sum_iff hM hf).mpr hMeq
  refine ⟨⟨hM, fun M' hM' => ?_⟩, heq⟩
  rw [heq]
  exact matchingWeight_le_label_sum hM' hf

end KMDefinitions

end Papers.arxiv_2201_10049
