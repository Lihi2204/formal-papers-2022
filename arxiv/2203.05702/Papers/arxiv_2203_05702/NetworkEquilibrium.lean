module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Mengyuan Wang, Mehran Mesbahi, Ufuk
   Topcu, "Vertiport Selection in Hybrid Air-Ground Transportation Networks via Mathematical
   Programs with Equilibrium Constraints", arXiv:2203.05702 (v2),
   https://arxiv.org/abs/2203.05702. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Static Traffic Equilibria in Hybrid Air-Ground Transportation Networks

This module formalizes the hybrid air-ground transportation network topology, demand and flow
conservation constraints, link and vertiport capacity and congestion/delay complementarity laws,
static traffic equilibrium linear program, Lagrangian dual linear program, primal-dual optimality
characterizations, Wardrop route-equilibrium principle, and an explicit counterexample to the
untransposed vertiport delay term under standard Lean axioms.

## Main declarations

- **Hybrid network topology and incidence matrices**:
  `HybridNetwork`, `HybridNetwork.linkEndpoints`, `IsWellFormedNetwork`,
  `HybridNetwork.incidenceMatrix`, `HybridNetwork.vertiportIncidenceMatrix`,
  `sum_col_incidenceMatrix_eq_zero`,
  `incidenceMatrix_air_ne_zero_imp_mem_range_vertiportNode`,
  `vertiportIncidenceMatrix_ground_eq_zero`, `vertiportIncidenceMatrix_air_eq_one_iff`.
- **Demand, flow conservation, and benchmark network**:
  `IsDemandMatrix`, `sum_col_eq_zero_of_isDemandMatrix`, `IsFlowConserving`,
  `sum_col_eq_zero_of_isFlowConserving`, `exists_pos_outflow_of_pos_demand`,
  `example1Network`, `example1Dest`, `example1S`, `example1X`,
  `isWellFormedNetwork_example1`, `isDemandMatrix_example1S`, `isFlowConserving_example1`.
- **Capacity and delay complementarity laws**:
  `linkTotalFlow`, `IsLinkCapacityFeasible`, `IsLinkCongestionLaw`,
  `IsVertiportCapacityFeasible`, `IsVertiportDelayLaw`.
- **Static traffic equilibrium LP, Lagrangian, and dual LP**:
  `flowPrimalObj`, `IsFlowLPFeasible`, `IsStaticEquilibrium`,
  `flowLagrangian`, `equilibriumLinkTime`, `flowDualObj`,
  `flowLagrangian_eq`, `bddBelow_flowLagrangian_iff`,
  `IsFlowDualFeasible`, `IsFlowDualOptimal`,
  `IsPrimalDualFeasible`, `IsComplementarySlack`, `IsZeroDualityGap`,
  `flow_duality_gap_eq`, `flow_weak_duality`,
  `isComplementarySlack_iff_isZeroDualityGap`,
  `isStaticEquilibrium_iff_exists_primalDual`,
  `isStaticEquilibrium_iff_complementarySlack`,
  `isStaticEquilibrium_iff_zeroDualityGap`,
  `exists_isStaticEquilibrium_of_feasible`.
- **Route vectors, Wardrop equilibrium principle, and untransposed discrepancy witness**:
  `routeVectors`, `equilibriumLinkTime_dotProduct_routeVector`,
  `equilibriumLinkTime_dotProduct_active_routeVector`,
  `wardrop_equilibrium_principle`,
  `wardrop_untransposed_Dq_counterexample`.

## Source correspondence

Formalizes Section III (`nesterov/nesterov.tex`, `nesterov/network.tex`) and Appendices A--B
(`appendix/appendix.tex`) of `arXiv:2203.05702v2`:
- Section III-A.1--2, Eqs. (1)--(2): `HybridNetwork`, `IsWellFormedNetwork`,
  `HybridNetwork.incidenceMatrix`, `HybridNetwork.vertiportIncidenceMatrix`.
- Section III-A.3--4, Eq. (3), Example 1, Fig. 1: `IsDemandMatrix`, `IsFlowConserving`,
  `example1Network`, `example1S`,
  `example1X`.
- Section III-A.5, Eqs. (4)--(7): `linkTotalFlow`, `IsLinkCapacityFeasible`,
  `IsLinkCongestionLaw`, `IsVertiportCapacityFeasible`, `IsVertiportDelayLaw`.
- Section III-B, Definition 1 (, Eq. (8) ),
  Proposition 1 (, Eqs. (9)--(11)), and Appendix A
  (, Eqs. (26)--(28)): `IsStaticEquilibrium`, `flowLagrangian`,
  `equilibriumLinkTime`, `IsFlowDualFeasible`, `IsPrimalDualFeasible`, `IsComplementarySlack`,
  `IsZeroDualityGap`, `isStaticEquilibrium_iff_exists_primalDual`.
- Section III-B, Eq. (12), Corollary 1 (, Eq. (13)), and Appendix B
  (Eqs. (29)--(30)): `routeVectors`, `wardrop_equilibrium_principle`.

## Formalization Notes

1. **Missing transpose on `D` in `c + p + D^\top q` (`arXiv:2203.05702v2`, Corollary 1, Appendix A
   Eq. (28) , and Section IV-A.2 Eq. (15))**: Proposition 1 Eq. (9b) and the final MILP Eq. (23)
   correctly write the
   dual link travel-time vector as `c + p + D^\top q ∈ ℝ^{n_l}` (since `D ∈ ℝ^{n_v × n_l}` and
   `q ∈ ℝ^{n_v}`). In Corollary 1 (`\overline{c} := c + p + Dq`) and Appendix A line 32 / Eq. (28),
   the transpose on `D` is omitted. Even when `n_v = n_l` so `D *ᵥ q` is dimensionally defined,
   replacing `D^\top q` by `Dq` falsifies the Wardrop inequality of Corollary 1 on a well-formed
   2-node, 2-vertiport, 1-ground-link, 1-air-link hybrid network
   (`wardrop_untransposed_Dq_counterexample`).
2. **Routine notation conventions**: Definition 1 and Proposition 1 write `X ∈ ℝ^{n_l × n_v}` in
   prose where `EX = S` (`S ∈ ℝ^{n_n × n_d}`) and `X 1_d` determine `X ∈ ℝ^{n_l × n_d}`; Corollary 1
   writes `[S]_{i, s(j)} > 0` for positive origin-destination demand `[S]_{ij} > 0` (and Appendix B
   writes `[u]_j` for `[u]_k` in the summation index). Both are formalized with the intended types
   and indices.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2203_05702

/-! ### 1. Hybrid air-ground network topology and incidence matrices -/

/-- Topology of a hybrid air-ground transportation network with `n_n` nodes, `n_v` candidate
vertiport locations, `n_g` ground links, and `n_a` air links. Ground links connect arbitrary node
pairs in `Fin n_n`, whereas air links connect candidate vertiport indices in `Fin n_v` mapped into
`Fin n_n` via `vertiportNode`. -/
structure HybridNetwork (n_n n_v n_g n_a : ℕ) where
  /-- Embedding `v : Fin n_v → Fin n_n` of candidate vertiports into network nodes. -/
  vertiportNode : Fin n_v → Fin n_n
  /-- Tail and head endpoints `(i, j)` of each ground link in `Fin n_g`. -/
  groundLink : Fin n_g → Fin n_n × Fin n_n
  /-- Tail and head candidate-vertiport indices of each air link in `Fin n_a`. -/
  airLink : Fin n_a → Fin n_v × Fin n_v

section HybridTopology
variable {n_n n_v n_g n_a : ℕ}

/-- Tail and head node endpoints in `Fin n_n × Fin n_n` of link `k : Fin (n_g + n_a)`, splitting
via `Fin.addCases` into ground links (`k < n_g`) and air links (`n_g ≤ k`). -/
def HybridNetwork.linkEndpoints (net : HybridNetwork n_n n_v n_g n_a) :
    Fin (n_g + n_a) → Fin n_n × Fin n_n :=
  Fin.addCases net.groundLink fun k ↦
    (net.vertiportNode (net.airLink k).1, net.vertiportNode (net.airLink k).2)

lemma HybridNetwork.linkEndpoints_def (net : HybridNetwork n_n n_v n_g n_a) :
    net.linkEndpoints = Fin.addCases net.groundLink (fun k ↦
      (net.vertiportNode (net.airLink k).1, net.vertiportNode (net.airLink k).2)) := by rfl

@[simp, grind =] lemma HybridNetwork.linkEndpoints_castAdd (net : HybridNetwork n_n n_v n_g n_a)
    (k : Fin n_g) : net.linkEndpoints (Fin.castAdd n_a k) = net.groundLink k := by
  simp [HybridNetwork.linkEndpoints]

@[simp, grind =] lemma HybridNetwork.linkEndpoints_natAdd (net : HybridNetwork n_n n_v n_g n_a)
    (k : Fin n_a) :
    net.linkEndpoints (Fin.natAdd n_g k) =
      (net.vertiportNode (net.airLink k).1, net.vertiportNode (net.airLink k).2) := by
  simp [HybridNetwork.linkEndpoints]

/-- Well-formedness of a hybrid air-ground network: candidate vertiport nodes are distinct, and
every ground link and air link connects distinct tail and head endpoints (no self-loops). -/
def IsWellFormedNetwork (net : HybridNetwork n_n n_v n_g n_a) : Prop :=
  Function.Injective net.vertiportNode ∧
    (∀ k, (net.groundLink k).1 ≠ (net.groundLink k).2) ∧
    (∀ k, (net.airLink k).1 ≠ (net.airLink k).2)

lemma isWellFormedNetwork_def (net : HybridNetwork n_n n_v n_g n_a) :
    IsWellFormedNetwork net =
      (Function.Injective net.vertiportNode ∧
        (∀ k, (net.groundLink k).1 ≠ (net.groundLink k).2) ∧
        (∀ k, (net.airLink k).1 ≠ (net.airLink k).2)) := by rfl

@[grind =] lemma isWellFormedNetwork_iff {net : HybridNetwork n_n n_v n_g n_a} :
    IsWellFormedNetwork net ↔
      Function.Injective net.vertiportNode ∧
        (∀ k, (net.groundLink k).1 ≠ (net.groundLink k).2) ∧
        (∀ k, (net.airLink k).1 ≠ (net.airLink k).2) := .rfl

/-- Every link in a well-formed hybrid network has distinct tail and head nodes in `Fin n_n`. -/
theorem IsWellFormedNetwork.linkEndpoints_fst_ne_snd {net : HybridNetwork n_n n_v n_g n_a}
    (hnet : IsWellFormedNetwork net) (k : Fin (n_g + n_a)) :
    (net.linkEndpoints k).1 ≠ (net.linkEndpoints k).2 :=
  Fin.addCases (fun kg ↦ by simpa using hnet.2.1 kg)
    (fun ka ↦ by simpa using hnet.1.ne (hnet.2.2 ka)) k

/-- Signed node-link incidence matrix `E ∈ ℝ^{n_n × (n_g + n_a)}` of a hybrid network, with entry
`1` at the link tail, `-1` at the link head (when distinct from the tail), and `0` otherwise. -/
def HybridNetwork.incidenceMatrix (net : HybridNetwork n_n n_v n_g n_a) :
    Matrix (Fin n_n) (Fin (n_g + n_a)) ℝ :=
  Matrix.of fun i k ↦
    if i = (net.linkEndpoints k).1 then 1 else if i = (net.linkEndpoints k).2 then -1 else 0

lemma HybridNetwork.incidenceMatrix_def (net : HybridNetwork n_n n_v n_g n_a) :
    net.incidenceMatrix = Matrix.of fun i k ↦
      if i = (net.linkEndpoints k).1 then 1 else if i = (net.linkEndpoints k).2 then -1 else 0 :=
  by rfl

@[grind =] lemma HybridNetwork.incidenceMatrix_apply (net : HybridNetwork n_n n_v n_g n_a)
    (i : Fin n_n) (k : Fin (n_g + n_a)) :
    net.incidenceMatrix i k =
      if i = (net.linkEndpoints k).1 then 1 else if i = (net.linkEndpoints k).2 then -1 else 0 :=
  by rfl

/-- Each column of `net.incidenceMatrix` sums to zero on any well-formed hybrid network. -/
theorem sum_col_incidenceMatrix_eq_zero {net : HybridNetwork n_n n_v n_g n_a}
    (hnet : IsWellFormedNetwork net) (k : Fin (n_g + n_a)) :
    ∑ i : Fin n_n, net.incidenceMatrix i k = 0 := by
  have hne := hnet.linkEndpoints_fst_ne_snd k
  have hsplit : ∀ i : Fin n_n, net.incidenceMatrix i k =
      (if i = (net.linkEndpoints k).1 then (1 : ℝ) else 0) +
        (if i = (net.linkEndpoints k).2 then (-1 : ℝ) else 0) := fun i ↦ by
    simp only [HybridNetwork.incidenceMatrix_apply]
    by_cases hit : i = (net.linkEndpoints k).1
    · subst hit; simp [hne]
    · by_cases hih : i = (net.linkEndpoints k).2
      · subst hih; simp [hit]
      · simp [hit, hih]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp

/-- For any air link `k` (`n_g ≤ k.val`), `net.incidenceMatrix i k ≠ 0` implies that `i` belongs to
the candidate vertiport set `Set.range net.vertiportNode`. -/
theorem incidenceMatrix_air_ne_zero_imp_mem_range_vertiportNode
    (net : HybridNetwork n_n n_v n_g n_a) {i : Fin n_n} {k : Fin (n_g + n_a)}
    (hk : n_g ≤ k.val) (hne : net.incidenceMatrix i k ≠ 0) :
    i ∈ Set.range net.vertiportNode := by
  obtain ⟨ka, rfl⟩ : ∃ ka : Fin n_a, k = Fin.natAdd n_g ka :=
    ⟨⟨k.val - n_g, by omega⟩, Fin.ext (by simp; omega)⟩
  simp only [HybridNetwork.incidenceMatrix_apply, HybridNetwork.linkEndpoints_natAdd] at hne
  by_cases h1 : i = net.vertiportNode (net.airLink ka).1
  · exact ⟨(net.airLink ka).1, h1.symm⟩
  · by_cases h2 : i = net.vertiportNode (net.airLink ka).2
    · exact ⟨(net.airLink ka).2, h2.symm⟩
    · simp [h1, h2] at hne

/-- Unsigned vertiport-air-link incidence matrix `D ∈ ℝ^{n_v × (n_g + n_a)}`, with entry `1` if `k`
is an air link (`n_g ≤ k.val`) incident to `net.vertiportNode i`, and `0` otherwise. -/
noncomputable def HybridNetwork.vertiportIncidenceMatrix (net : HybridNetwork n_n n_v n_g n_a) :
    Matrix (Fin n_v) (Fin (n_g + n_a)) ℝ :=
  Matrix.of fun i k ↦
    if n_g ≤ k.val ∧ net.incidenceMatrix (net.vertiportNode i) k ≠ 0 then 1 else 0

lemma HybridNetwork.vertiportIncidenceMatrix_def (net : HybridNetwork n_n n_v n_g n_a) :
    net.vertiportIncidenceMatrix = Matrix.of fun i k ↦
      if n_g ≤ k.val ∧ net.incidenceMatrix (net.vertiportNode i) k ≠ 0 then 1 else 0 := by rfl

@[grind =] lemma HybridNetwork.vertiportIncidenceMatrix_apply
    (net : HybridNetwork n_n n_v n_g n_a) (i : Fin n_v) (k : Fin (n_g + n_a)) :
    net.vertiportIncidenceMatrix i k =
      if n_g ≤ k.val ∧ net.incidenceMatrix (net.vertiportNode i) k ≠ 0 then 1 else 0 := by rfl

/-- Every entry of `net.vertiportIncidenceMatrix` on a ground link (`k < n_g`) vanishes. -/
theorem vertiportIncidenceMatrix_ground_eq_zero (net : HybridNetwork n_n n_v n_g n_a)
    (i : Fin n_v) (k : Fin n_g) :
    net.vertiportIncidenceMatrix i (Fin.castAdd n_a k) = 0 := by
  rw [HybridNetwork.vertiportIncidenceMatrix_apply net i (Fin.castAdd n_a k)]
  simp

/-- On a well-formed hybrid network, the entry of `net.vertiportIncidenceMatrix` at vertiport `i`
and air link `ka` equals `1` iff `i` is either the tail or the head vertiport of `ka` (and `0`
otherwise). -/
theorem vertiportIncidenceMatrix_air_apply {net : HybridNetwork n_n n_v n_g n_a}
    (hnet : IsWellFormedNetwork net) (i : Fin n_v) (ka : Fin n_a) :
    net.vertiportIncidenceMatrix i (Fin.natAdd n_g ka) =
      if i = (net.airLink ka).1 ∨ i = (net.airLink ka).2 then 1 else 0 := by
  have hk : n_g ≤ (Fin.natAdd n_g ka).val := Nat.le_add_right n_g ka.val
  simp only [HybridNetwork.vertiportIncidenceMatrix_apply, hk, true_and,
    HybridNetwork.incidenceMatrix_apply, HybridNetwork.linkEndpoints_natAdd, hnet.1.eq_iff]
  by_cases h1 : i = (net.airLink ka).1
  · simp [h1]
  · by_cases h2 : i = (net.airLink ka).2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Characterization of unit entries in `net.vertiportIncidenceMatrix` on air links of a
well-formed network. -/
theorem vertiportIncidenceMatrix_air_eq_one_iff {net : HybridNetwork n_n n_v n_g n_a}
    (hnet : IsWellFormedNetwork net) (i : Fin n_v) (ka : Fin n_a) :
    net.vertiportIncidenceMatrix i (Fin.natAdd n_g ka) = 1 ↔
      i = (net.airLink ka).1 ∨ i = (net.airLink ka).2 := by
  rw [vertiportIncidenceMatrix_air_apply hnet]; split_ifs with h <;> simp [h]

end HybridTopology

/-! ### 2. Demand matrix, flow conservation, and benchmark hybrid network -/

/-- A matrix `S ∈ ℝ^{n_n × n_d}` is a valid origin-destination demand matrix with destination map
`dest : Fin n_d → Fin n_n` if off-destination entries are nonnegative and each destination entry
equals the negated sum of off-destination demands in its column. -/
def IsDemandMatrix {n_n n_d : ℕ} (dest : Fin n_d → Fin n_n)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) : Prop :=
  (∀ i j, i ≠ dest j → 0 ≤ S i j) ∧ ∀ j, S (dest j) j = -∑ i ∈ Finset.univ.erase (dest j), S i j

lemma isDemandMatrix_def {n_n n_d : ℕ} (dest : Fin n_d → Fin n_n)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) :
    IsDemandMatrix dest S =
      ((∀ i j, i ≠ dest j → 0 ≤ S i j) ∧
        ∀ j, S (dest j) j = -∑ i ∈ Finset.univ.erase (dest j), S i j) := by rfl

@[grind =] lemma isDemandMatrix_iff {n_n n_d : ℕ} {dest : Fin n_d → Fin n_n}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} :
    IsDemandMatrix dest S ↔
      (∀ i j, i ≠ dest j → 0 ≤ S i j) ∧
        ∀ j, S (dest j) j = -∑ i ∈ Finset.univ.erase (dest j), S i j := .rfl

/-- Every column of a demand matrix `S` sums to zero. -/
theorem sum_col_eq_zero_of_isDemandMatrix {n_n n_d : ℕ} {dest : Fin n_d → Fin n_n}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} (hS : IsDemandMatrix dest S) (j : Fin n_d) :
    ∑ i : Fin n_n, S i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (dest j)), hS.2 j, neg_add_cancel]

/-- Flow conservation and nonnegativity (`E * X = S` and `0 ≤ X k j` entrywise). -/
def IsFlowConserving {n_n n_l n_d : ℕ} (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop :=
  E * X = S ∧ ∀ k j, 0 ≤ X k j

lemma isFlowConserving_def {n_n n_l n_d : ℕ} (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsFlowConserving E S X = (E * X = S ∧ ∀ k j, 0 ≤ X k j) := by rfl

@[grind =] lemma isFlowConserving_iff {n_n n_l n_d : ℕ} {E : Matrix (Fin n_n) (Fin n_l) ℝ}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} {X : Matrix (Fin n_l) (Fin n_d) ℝ} :
    IsFlowConserving E S X ↔ E * X = S ∧ ∀ k j, 0 ≤ X k j := .rfl

/-- If every column of `E` sums to zero and `IsFlowConserving E S X` holds, then every column of
`S` necessarily sums to zero. -/
theorem sum_col_eq_zero_of_isFlowConserving {n_n n_l n_d : ℕ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {X : Matrix (Fin n_l) (Fin n_d) ℝ} (hE : ∀ k, ∑ i, E i k = 0)
    (hflow : IsFlowConserving E S X) (j : Fin n_d) :
    ∑ i : Fin n_n, S i j = 0 := by
  rw [← hflow.1]; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hE, zero_mul, Finset.sum_const_zero]

/-- Positive demand `0 < S i j` under flow conservation `E * X = S` and `X ≥ 0` forces at least one
incident link `k` with `0 < E i k` and strictly positive flow `0 < X k j`. -/
theorem exists_pos_outflow_of_pos_demand {n_n n_l n_d : ℕ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {S : Matrix (Fin n_n) (Fin n_d) ℝ}
    {X : Matrix (Fin n_l) (Fin n_d) ℝ} (hflow : IsFlowConserving E S X)
    {i : Fin n_n} {j : Fin n_d} (hpos : 0 < S i j) :
    ∃ k : Fin n_l, 0 < E i k ∧ 0 < X k j := by
  have hsum : 0 < ∑ k : Fin n_l, E i k * X k j := by rw [← Matrix.mul_apply, hflow.1]; exact hpos
  by_contra! hno
  refine hsum.not_ge (Finset.sum_nonpos fun k _ ↦ ?_)
  have hX := hflow.2 k j
  rcases hX.eq_or_lt with hX0 | hXpos
  · simp [← hX0]
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun hEpos ↦ (hno k hEpos).not_gt hXpos) hX

/-- The 4-node, 2-vertiport, 4-ground-link, 2-air-link hybrid network from the benchmark diagram:
nodes `{0, 1, 2, 3}` (representing `{1, 2, 3, 4}`), candidate vertiports at `{1, 2}` (representing
`{2, 3}`), ground links `(0, 1), (0, 2), (1, 3), (2, 3)`, and air links `(1, 2), (2, 1)` between
the two candidate vertiports. -/
def example1Network : HybridNetwork 4 2 4 2 where
  vertiportNode := ![1, 2]
  groundLink := ![(0, 1), (0, 2), (1, 3), (2, 3)]
  airLink := ![(0, 1), (1, 0)]

/-- Destination nodes `s(0) = 1` and `s(1) = 3` (representing nodes `2` and `4`) for the benchmark
4-node example. -/
def example1Dest : Fin 2 → Fin 4 := ![1, 3]

/-- Demand matrix `S ∈ ℝ^{4 × 2}` for the benchmark 4-node example. -/
def example1S : Matrix (Fin 4) (Fin 2) ℝ := !![5, 10; -5, 0; 0, 0; 0, -10]

/-- Link flow matrix `X ∈ ℝ^{6 × 2}` for the benchmark 4-node example. -/
def example1X : Matrix (Fin 6) (Fin 2) ℝ := !![5, 3; 0, 7; 0, 7; 0, 3; 0, 0; 0, 4]

/-- The benchmark 4-node hybrid network is well-formed. -/
theorem isWellFormedNetwork_example1 : IsWellFormedNetwork example1Network := by
  rw [isWellFormedNetwork_iff]
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [example1Network] at hab ⊢
  · fin_cases k <;> decide
  · fin_cases k <;> decide

/-- Explicit matrix identity for `example1Network.incidenceMatrix`. -/
theorem example1Network_incidenceMatrix_eq :
    example1Network.incidenceMatrix =
      !![(1 : ℝ), 1, 0, 0, 0, 0; -1, 0, 1, 0, 1, -1; 0, -1, 0, 1, -1, 1; 0, 0, -1, -1, 0, 0] := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [example1Network, HybridNetwork.incidenceMatrix, HybridNetwork.linkEndpoints, Fin.addCases]

/-- Explicit matrix identity for `example1Network.vertiportIncidenceMatrix`. -/
theorem example1Network_vertiportIncidenceMatrix_eq :
    example1Network.vertiportIncidenceMatrix =
      !![(0 : ℝ), 0, 0, 0, 1, 1; 0, 0, 0, 0, 1, 1] := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [example1Network, HybridNetwork.vertiportIncidenceMatrix, HybridNetwork.incidenceMatrix,
      HybridNetwork.linkEndpoints, Fin.addCases]

/-- `example1S` is a valid origin-destination demand matrix for `example1Dest`. -/
theorem isDemandMatrix_example1S : IsDemandMatrix example1Dest example1S := by
  rw [isDemandMatrix_iff]
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [example1Dest, example1S] at hij ⊢
  · fin_cases j <;> norm_num [example1Dest, example1S, Fin.sum_univ_four, Finset.sum_erase_eq_sub]

/-- `example1X` satisfies flow conservation and nonnegativity for `example1Network` and
`example1S`. -/
theorem isFlowConserving_example1 :
    IsFlowConserving example1Network.incidenceMatrix example1S example1X := by
  rw [isFlowConserving_iff, example1Network_incidenceMatrix_eq]
  refine ⟨?_, fun k j ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [example1S, example1X, Matrix.mul_apply, Fin.sum_univ_six]
  · fin_cases k <;> fin_cases j <;> norm_num [example1X]

/-! ### 3. Link and vertiport capacities and delay complementarity laws -/

/-- Total link flow vector `X *ᵥ 1 ∈ ℝ^{n_l}` aggregating flow across all destinations. -/
def linkTotalFlow {n_l n_d : ℕ} (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Fin n_l → ℝ := X *ᵥ 1

lemma linkTotalFlow_def {n_l n_d : ℕ} (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    linkTotalFlow X = X *ᵥ 1 := by rfl

@[simp, grind =] lemma linkTotalFlow_apply {n_l n_d : ℕ} (X : Matrix (Fin n_l) (Fin n_d) ℝ)
    (k : Fin n_l) : linkTotalFlow X k = ∑ j : Fin n_d, X k j := by
  simp [linkTotalFlow, Matrix.mulVec, dotProduct]

/-- Link capacity feasibility: total flow on each link `k` does not exceed capacity `f k`. -/
def IsLinkCapacityFeasible {n_l n_d : ℕ} (f : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop := ∀ k, linkTotalFlow X k ≤ f k

lemma isLinkCapacityFeasible_def {n_l n_d : ℕ} (f : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsLinkCapacityFeasible f X = (∀ k, linkTotalFlow X k ≤ f k) := by rfl

@[grind =] lemma isLinkCapacityFeasible_iff {n_l n_d : ℕ} {f : Fin n_l → ℝ}
    {X : Matrix (Fin n_l) (Fin n_d) ℝ} :
    IsLinkCapacityFeasible f X ↔ ∀ k, linkTotalFlow X k ≤ f k := .rfl

/-- Nesterov--de Palma link congestion law: travel time `c_tilde k` equals free travel time `c k`
when link `k` is below capacity, and is at least `c k` when link `k` reaches capacity. -/
def IsLinkCongestionLaw {n_l n_d : ℕ} (c f c_tilde : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop :=
  (∀ k, linkTotalFlow X k < f k → c_tilde k = c k) ∧
    (∀ k, linkTotalFlow X k = f k → c k ≤ c_tilde k)

lemma isLinkCongestionLaw_def {n_l n_d : ℕ} (c f c_tilde : Fin n_l → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsLinkCongestionLaw c f c_tilde X =
      ((∀ k, linkTotalFlow X k < f k → c_tilde k = c k) ∧
        (∀ k, linkTotalFlow X k = f k → c k ≤ c_tilde k)) := by rfl

@[grind =] lemma isLinkCongestionLaw_iff {n_l n_d : ℕ} {c f c_tilde : Fin n_l → ℝ}
    {X : Matrix (Fin n_l) (Fin n_d) ℝ} :
    IsLinkCongestionLaw c f c_tilde X ↔
      (∀ k, linkTotalFlow X k < f k → c_tilde k = c k) ∧
        (∀ k, linkTotalFlow X k = f k → c k ≤ c_tilde k) := .rfl

/-- Vertiport capacity feasibility: total incoming and outgoing air traffic `(D *ᵥ linkTotalFlow X)`
at each vertiport `i` does not exceed capacity `g i`. -/
def IsVertiportCapacityFeasible {n_v n_l n_d : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (g : Fin n_v → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop :=
  ∀ i, (D *ᵥ linkTotalFlow X) i ≤ g i

lemma isVertiportCapacityFeasible_def {n_v n_l n_d : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (g : Fin n_v → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsVertiportCapacityFeasible D g X = (∀ i, (D *ᵥ linkTotalFlow X) i ≤ g i) := by rfl

@[grind =] lemma isVertiportCapacityFeasible_iff {n_v n_l n_d : ℕ}
    {D : Matrix (Fin n_v) (Fin n_l) ℝ} {g : Fin n_v → ℝ} {X : Matrix (Fin n_l) (Fin n_d) ℝ} :
    IsVertiportCapacityFeasible D g X ↔ ∀ i, (D *ᵥ linkTotalFlow X) i ≤ g i := .rfl

/-- Expanded double-sum formula for vertiport air-traffic load `(D *ᵥ linkTotalFlow X) i`. -/
theorem mulVec_linkTotalFlow_apply {n_v n_l n_d : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (i : Fin n_v) :
    (D *ᵥ linkTotalFlow X) i = ∑ k : Fin n_l, ∑ j : Fin n_d, D i k * X k j := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Double-sum equivalence for `IsVertiportCapacityFeasible`. -/
theorem isVertiportCapacityFeasible_iff_sum {n_v n_l n_d : ℕ}
    {D : Matrix (Fin n_v) (Fin n_l) ℝ} {g : Fin n_v → ℝ} {X : Matrix (Fin n_l) (Fin n_d) ℝ} :
    IsVertiportCapacityFeasible D g X ↔
      ∀ i, (∑ k : Fin n_l, ∑ j : Fin n_d, D i k * X k j) ≤ g i := by
  simp [isVertiportCapacityFeasible_iff, mulVec_linkTotalFlow_apply]

/-- Vertiport flight-delay complementarity law: average delay `e_tilde i` vanishes when vertiport
`i` is strictly below capacity, and is nonnegative when vertiport `i` reaches capacity. -/
def IsVertiportDelayLaw {n_v n_l n_d : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (g e_tilde : Fin n_v → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop :=
  (∀ i, (D *ᵥ linkTotalFlow X) i < g i → e_tilde i = 0) ∧
    (∀ i, (D *ᵥ linkTotalFlow X) i = g i → 0 ≤ e_tilde i)

lemma isVertiportDelayLaw_def {n_v n_l n_d : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (g e_tilde : Fin n_v → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsVertiportDelayLaw D g e_tilde X =
      ((∀ i, (D *ᵥ linkTotalFlow X) i < g i → e_tilde i = 0) ∧
        (∀ i, (D *ᵥ linkTotalFlow X) i = g i → 0 ≤ e_tilde i)) := by rfl

@[grind =] lemma isVertiportDelayLaw_iff {n_v n_l n_d : ℕ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {g e_tilde : Fin n_v → ℝ} {X : Matrix (Fin n_l) (Fin n_d) ℝ} :
    IsVertiportDelayLaw D g e_tilde X ↔
      (∀ i, (D *ᵥ linkTotalFlow X) i < g i → e_tilde i = 0) ∧
        (∀ i, (D *ᵥ linkTotalFlow X) i = g i → 0 ≤ e_tilde i) := .rfl

/-! ### 4. Static traffic equilibrium LP, Lagrangian, and dual optimality -/

section StaticEquilibriumLP

/-- Free-travel-time primal objective `c ⬝ᵥ linkTotalFlow X` (`c^\top X 1_d`) of the static traffic
equilibrium linear program. -/
def flowPrimalObj {n_l n_d : ℕ} (c : Fin n_l → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) : ℝ :=
  c ⬝ᵥ linkTotalFlow X

lemma flowPrimalObj_def {n_l n_d : ℕ} (c : Fin n_l → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    flowPrimalObj c X = c ⬝ᵥ linkTotalFlow X := by rfl

@[simp, grind =]
lemma flowPrimalObj_eq_sum {n_l n_d : ℕ} (c : Fin n_l → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    flowPrimalObj c X = ∑ k : Fin n_l, c k * ∑ j : Fin n_d, X k j := by
  simp [flowPrimalObj, dotProduct]

/-- Effective equilibrium link travel-time vector `c + p + Dᵀ *ᵥ q ∈ ℝ^{n_l}` combining free travel
time `c`, link congestion delay `p`, and incident vertiport embarkation/disembarkation delays
`Dᵀ *ᵥ q`. -/
def equilibriumLinkTime {n_v n_l : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : Fin n_l → ℝ :=
  c + p + Dᵀ *ᵥ q

lemma equilibriumLinkTime_def {n_v n_l : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    equilibriumLinkTime D c p q = c + p + Dᵀ *ᵥ q := by rfl

@[grind =]
lemma equilibriumLinkTime_apply {n_v n_l : ℕ} (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c p : Fin n_l → ℝ) (q : Fin n_v → ℝ) (k : Fin n_l) :
    equilibriumLinkTime D c p q k = c k + p k + (Dᵀ *ᵥ q) k := by rfl

/-- Dual objective `(Vᵀ * S).trace - f ⬝ᵥ p - g ⬝ᵥ q` of the static traffic equilibrium LP. -/
def flowDualObj {n_n n_v n_l n_d : ℕ}
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : ℝ :=
  (Vᵀ * S).trace - f ⬝ᵥ p - g ⬝ᵥ q

lemma flowDualObj_def {n_n n_v n_l n_d : ℕ}
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    flowDualObj S f g V p q = (Vᵀ * S).trace - f ⬝ᵥ p - g ⬝ᵥ q := by rfl

@[grind =]
lemma flowDualObj_eq {n_n n_v n_l n_d : ℕ}
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (V : Matrix (Fin n_n) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    flowDualObj S f g V p q = (Vᵀ * S).trace - f ⬝ᵥ p - g ⬝ᵥ q := by rfl

variable {n_n n_v n_l n_d : ℕ}

/-- Primal feasibility of flow matrix `X` for the static traffic equilibrium linear program:
flow conservation `E * X = S`, nonnegativity `0 ≤ X k j`, link capacity `linkTotalFlow X ≤ f`, and
vertiport capacity `D *ᵥ linkTotalFlow X ≤ g`. -/
def IsFlowLPFeasible (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop :=
  E * X = S ∧ (∀ k j, 0 ≤ X k j) ∧ linkTotalFlow X ≤ f ∧ D *ᵥ linkTotalFlow X ≤ g

lemma isFlowLPFeasible_def (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsFlowLPFeasible S E D f g X =
      (E * X = S ∧ (∀ k j, 0 ≤ X k j) ∧ linkTotalFlow X ≤ f ∧ D *ᵥ linkTotalFlow X ≤ g) := by rfl

/-- Static equilibrium flow matrix `X` associated with `{S, E, D, c, f, g}`: `X` is feasible for the
traffic LP and minimizes `flowPrimalObj c` over all feasible flow matrices. -/
def IsStaticEquilibrium (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) : Prop :=
  IsFlowLPFeasible S E D f g X ∧
    ∀ X', IsFlowLPFeasible S E D f g X' → flowPrimalObj c X ≤ flowPrimalObj c X'

lemma isStaticEquilibrium_def (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    IsStaticEquilibrium S E D c f g X =
      (IsFlowLPFeasible S E D f g X ∧
        ∀ X', IsFlowLPFeasible S E D f g X' → flowPrimalObj c X ≤ flowPrimalObj c X') := by rfl

/-- Lagrangian `L(X, U, V, p, q)` of the static traffic equilibrium linear program. -/
def flowLagrangian (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : ℝ :=
  c ⬝ᵥ linkTotalFlow X - (Vᵀ * E * X).trace + (Vᵀ * S).trace - (Uᵀ * X).trace +
    p ⬝ᵥ (linkTotalFlow X - f) + q ⬝ᵥ (D *ᵥ linkTotalFlow X - g)

lemma flowLagrangian_def (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    flowLagrangian S E D c f g X U V p q =
      c ⬝ᵥ linkTotalFlow X - (Vᵀ * E * X).trace + (Vᵀ * S).trace - (Uᵀ * X).trace +
        p ⬝ᵥ (linkTotalFlow X - f) + q ⬝ᵥ (D *ᵥ linkTotalFlow X - g) := by rfl

/-- Feasibility of `(U, V, p, q)` for the dual static traffic equilibrium linear program:
`(c + p + Dᵀ q) 1_d^\top = Eᵀ V + U` with `U ≥ 0`, `p ≥ 0`, and `q ≥ 0`. -/
def IsFlowDualFeasible (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c : Fin n_l → ℝ) (U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : Prop :=
  Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U ∧
    (∀ k j, 0 ≤ U k j) ∧ 0 ≤ p ∧ 0 ≤ q

lemma isFlowDualFeasible_def (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (c : Fin n_l → ℝ) (U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    IsFlowDualFeasible E D c U V p q =
      (Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U ∧
        (∀ k j, 0 ≤ U k j) ∧ 0 ≤ p ∧ 0 ≤ q) := by rfl

/-- Optimality of `(U, V, p, q)` for the dual static traffic equilibrium linear program. -/
def IsFlowDualOptimal (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : Prop :=
  IsFlowDualFeasible E D c U V p q ∧
    ∀ U' V' p' q', IsFlowDualFeasible E D c U' V' p' q' →
      flowDualObj S f g V' p' q' ≤ flowDualObj S f g V p q

lemma isFlowDualOptimal_def (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    IsFlowDualOptimal S E D c f g U V p q =
      (IsFlowDualFeasible E D c U V p q ∧
        ∀ U' V' p' q', IsFlowDualFeasible E D c U' V' p' q' →
          flowDualObj S f g V' p' q' ≤ flowDualObj S f g V p q) := by rfl

/-- Joint primal-dual feasibility of `(X, U, V, p, q)` for the static traffic equilibrium LP. -/
def IsPrimalDualFeasible (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : Prop :=
  IsFlowLPFeasible S E D f g X ∧ IsFlowDualFeasible E D c U V p q

lemma isPrimalDualFeasible_def (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    IsPrimalDualFeasible S E D c f g X U V p q =
      (IsFlowLPFeasible S E D f g X ∧ IsFlowDualFeasible E D c U V p q) := by rfl

/-- Complementary slackness conditions `(Xᵀ * U).trace = 0`, `p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p`, and
`q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q` for the static traffic equilibrium LP. -/
def IsComplementarySlack (D : Matrix (Fin n_v) (Fin n_l) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : Prop :=
  (Xᵀ * U).trace = 0 ∧ p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p ∧ q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q

lemma isComplementarySlack_def (D : Matrix (Fin n_v) (Fin n_l) ℝ) (f : Fin n_l → ℝ)
    (g : Fin n_v → ℝ) (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    IsComplementarySlack D f g X U p q =
      ((Xᵀ * U).trace = 0 ∧ p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p ∧
        q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q) := by rfl

/-- Zero-duality-gap condition `flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q = (Vᵀ * S).trace` (equivalently
`flowPrimalObj c X = flowDualObj S f g V p q`). -/
def IsZeroDualityGap (S : Matrix (Fin n_n) (Fin n_d) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) : Prop :=
  flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q = (Vᵀ * S).trace

lemma isZeroDualityGap_def (S : Matrix (Fin n_n) (Fin n_d) ℝ) (c f : Fin n_l → ℝ)
    (g : Fin n_v → ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    IsZeroDualityGap S c f g X V p q =
      (flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q = (Vᵀ * S).trace) := by rfl

variable {S : Matrix (Fin n_n) (Fin n_d) ℝ} {E : Matrix (Fin n_n) (Fin n_l) ℝ}
  {D : Matrix (Fin n_v) (Fin n_l) ℝ} {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
  {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
  {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}

@[grind =] lemma isFlowLPFeasible_iff :
    IsFlowLPFeasible S E D f g X ↔
      E * X = S ∧ (∀ k j, 0 ≤ X k j) ∧ linkTotalFlow X ≤ f ∧ D *ᵥ linkTotalFlow X ≤ g := .rfl

@[grind =] lemma isStaticEquilibrium_iff :
    IsStaticEquilibrium S E D c f g X ↔
      IsFlowLPFeasible S E D f g X ∧
        ∀ X', IsFlowLPFeasible S E D f g X' → flowPrimalObj c X ≤ flowPrimalObj c X' := .rfl

@[grind =] lemma isFlowDualFeasible_iff :
    IsFlowDualFeasible E D c U V p q ↔
      Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U ∧
        (∀ k j, 0 ≤ U k j) ∧ 0 ≤ p ∧ 0 ≤ q := .rfl

@[grind =] lemma isFlowDualOptimal_iff :
    IsFlowDualOptimal S E D c f g U V p q ↔
      IsFlowDualFeasible E D c U V p q ∧
        ∀ U' V' p' q', IsFlowDualFeasible E D c U' V' p' q' →
          flowDualObj S f g V' p' q' ≤ flowDualObj S f g V p q := .rfl

@[grind =] lemma isPrimalDualFeasible_iff :
    IsPrimalDualFeasible S E D c f g X U V p q ↔
      IsFlowLPFeasible S E D f g X ∧ IsFlowDualFeasible E D c U V p q := .rfl

@[grind =] lemma isComplementarySlack_iff :
    IsComplementarySlack D f g X U p q ↔
      (Xᵀ * U).trace = 0 ∧ p ⬝ᵥ linkTotalFlow X = f ⬝ᵥ p ∧
        q ⬝ᵥ (D *ᵥ linkTotalFlow X) = g ⬝ᵥ q := .rfl

@[grind =] lemma isZeroDualityGap_iff :
    IsZeroDualityGap S c f g X V p q ↔
      flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q = (Vᵀ * S).trace := .rfl

/-- Exact rearrangement of `flowLagrangian` separating the dual objective constant from the linear
pairing with `X` against `(equilibriumLinkTime D c p q) 1_d^\top - (Eᵀ * V + U)`. -/
theorem flowLagrangian_eq
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (X U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    flowLagrangian S E D c f g X U V p q =
      flowDualObj S f g V p q +
        ∑ k : Fin n_l, ∑ j : Fin n_d,
          (equilibriumLinkTime D c p q k - (Eᵀ * V + U) k j) * X k j := by
  have hc : c ⬝ᵥ linkTotalFlow X = ∑ k : Fin n_l, ∑ j : Fin n_d, c k * X k j := by
    simp [dotProduct, Finset.mul_sum]
  have hp : p ⬝ᵥ (linkTotalFlow X - f) =
      (∑ k : Fin n_l, ∑ j : Fin n_d, p k * X k j) - f ⬝ᵥ p := by
    rw [dotProduct_sub, dotProduct_comm p f]; congr 1; simp [dotProduct, Finset.mul_sum]
  have hq : q ⬝ᵥ (D *ᵥ linkTotalFlow X - g) =
      (∑ k : Fin n_l, ∑ j : Fin n_d, (Dᵀ *ᵥ q) k * X k j) - g ⬝ᵥ q := by
    rw [dotProduct_sub, dotProduct_comm q g, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    congr 1; simp [dotProduct, Finset.mul_sum]
  have hUX : (Uᵀ * X).trace = ∑ k : Fin n_l, ∑ j : Fin n_d, U k j * X k j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hVEX : (Vᵀ * E * X).trace = ∑ k : Fin n_l, ∑ j : Fin n_d, (Eᵀ * V) k j * X k j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (V i j) (E i k)
  rw [flowLagrangian_def, flowDualObj_def, hc, hp, hq, hUX, hVEX]
  have hsum :
      (∑ k : Fin n_l, ∑ j : Fin n_d,
        (equilibriumLinkTime D c p q k - (Eᵀ * V + U) k j) * X k j) =
      (∑ k, ∑ j, c k * X k j) + (∑ k, ∑ j, p k * X k j) +
        (∑ k, ∑ j, (Dᵀ *ᵥ q) k * X k j) -
        (∑ k, ∑ j, (Eᵀ * V) k j * X k j) - (∑ k, ∑ j, U k j * X k j) := by
    simp only [equilibriumLinkTime_apply, Matrix.add_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- Under dual stationarity `Matrix.vecMulVec (equilibriumLinkTime D c p q) 1 = Eᵀ * V + U`, the
Lagrangian is independent of `X` and equals `flowDualObj S f g V p q`. -/
theorem flowLagrangian_eq_flowDualObj_of_vecMulVec_eq
    (hstat : Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U)
    (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    flowLagrangian S E D c f g X U V p q = flowDualObj S f g V p q := by
  rw [flowLagrangian_eq]
  have hzero : ∀ k j, equilibriumLinkTime D c p q k - (Eᵀ * V + U) k j = 0 := fun k j ↦ by
    have hkj := congr_arg (fun M ↦ M k j) hstat
    simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one] at hkj
    exact sub_eq_zero.mpr hkj
  simp_rw [hzero, zero_mul, Finset.sum_const_zero, add_zero]

/-- The Lagrangian `X ↦ flowLagrangian S E D c f g X U V p q` is bounded below on all matrices
`X : Matrix (Fin n_l) (Fin n_d) ℝ` if and only if the dual stationarity equation
`Matrix.vecMulVec (equilibriumLinkTime D c p q) 1 = Eᵀ * V + U` holds. -/
theorem bddBelow_flowLagrangian_iff
    (S : Matrix (Fin n_n) (Fin n_d) ℝ) (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (c f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (U : Matrix (Fin n_l) (Fin n_d) ℝ) (V : Matrix (Fin n_n) (Fin n_d) ℝ)
    (p : Fin n_l → ℝ) (q : Fin n_v → ℝ) :
    BddBelow (Set.range fun X ↦ flowLagrangian S E D c f g X U V p q) ↔
      Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hstat ↦ ⟨flowDualObj S f g V p q, ?_⟩⟩
  · ext k₀ j₀
    simp only [Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
    by_contra hne
    set δ := equilibriumLinkTime D c p q k₀ - (Eᵀ * V + U) k₀ j₀
    have hδ_pos : 0 < δ ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    let t : ℝ := (|flowDualObj S f g V p q - B| + 1) / δ ^ 2
    let X₀ : Matrix (Fin n_l) (Fin n_d) ℝ :=
      Matrix.of fun k j ↦ if k = k₀ ∧ j = j₀ then -t * δ else 0
    have hle := hB ⟨X₀, rfl⟩
    change B ≤ flowLagrangian S E D c f g X₀ U V p q at hle
    rw [flowLagrangian_eq] at hle
    have hsingle : (∑ k : Fin n_l, ∑ j : Fin n_d,
        (equilibriumLinkTime D c p q k - (Eᵀ * V + U) k j) * X₀ k j) = -t * δ ^ 2 := by
      rw [Finset.sum_eq_single k₀, Finset.sum_eq_single j₀]
      · simp only [X₀, Matrix.of_apply, and_self, ↓reduceIte]; ring
      · intro j _ hj; simp [X₀, hj]
      · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))
      · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [X₀, hk]
      · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
    rw [hsingle] at hle
    have ht : t * δ ^ 2 = |flowDualObj S f g V p q - B| + 1 := div_mul_cancel₀ _ hδ_pos.ne'
    have habs : flowDualObj S f g V p q - B ≤ |flowDualObj S f g V p q - B| := le_abs_self _
    linarith
  · rintro _ ⟨X, rfl⟩
    exact (flowLagrangian_eq_flowDualObj_of_vecMulVec_eq hstat X).ge

/-- `IsZeroDualityGap` is equivalent to equality of primal and dual objective values
`flowPrimalObj c X = flowDualObj S f g V p q`. -/
theorem isZeroDualityGap_iff_flowPrimalObj_eq_flowDualObj :
    IsZeroDualityGap S c f g X V p q ↔ flowPrimalObj c X = flowDualObj S f g V p q := by
  rw [isZeroDualityGap_iff, flowDualObj_def]; constructor <;> intro h <;> linarith

/-- Fundamental algebraic duality-gap identity: whenever `E * X = S` and
`Matrix.vecMulVec (equilibriumLinkTime D c p q) 1 = Eᵀ * V + U`, the duality gap decomposes as the
sum of the three complementarity pairings. -/
theorem flow_duality_gap_eq (f : Fin n_l → ℝ) (g : Fin n_v → ℝ) (hEX : E * X = S)
    (hstat : Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U) :
    flowPrimalObj c X + f ⬝ᵥ p + g ⬝ᵥ q - (Vᵀ * S).trace =
      (Xᵀ * U).trace + p ⬝ᵥ (f - linkTotalFlow X) + q ⬝ᵥ (g - D *ᵥ linkTotalFlow X) := by
  have hL := flowLagrangian_eq_flowDualObj_of_vecMulVec_eq (S := S) (f := f) (g := g) hstat X
  rw [flowLagrangian_def, flowDualObj_def, Matrix.mul_assoc, hEX, ← flowPrimalObj_def] at hL
  have htr : (Uᵀ * X).trace = (Xᵀ * U).trace := by
    rw [← Matrix.trace_transpose (Uᵀ * X), Matrix.transpose_mul, Matrix.transpose_transpose]
  have hp : p ⬝ᵥ (linkTotalFlow X - f) = -(p ⬝ᵥ (f - linkTotalFlow X)) := by
    rw [← dotProduct_neg, neg_sub]
  have hq : q ⬝ᵥ (D *ᵥ linkTotalFlow X - g) = -(q ⬝ᵥ (g - D *ᵥ linkTotalFlow X)) := by
    rw [← dotProduct_neg, neg_sub]
  rw [htr, hp, hq] at hL; linarith

/-- Weak duality for the static traffic equilibrium linear program: for any primal feasible `X` and
dual feasible `(U, V, p, q)`, `flowDualObj S f g V p q ≤ flowPrimalObj c X`. -/
theorem flow_weak_duality
    (hP : IsFlowLPFeasible S E D f g X) (hD : IsFlowDualFeasible E D c U V p q) :
    flowDualObj S f g V p q ≤ flowPrimalObj c X := by
  have hgap := flow_duality_gap_eq f g hP.1 hD.1
  have hXU : 0 ≤ (Xᵀ * U).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hP.2.1 k j) (hD.2.1 k j)
  have hp : 0 ≤ p ⬝ᵥ (f - linkTotalFlow X) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hD.2.2.1 k) (sub_nonneg.mpr (hP.2.2.1 k))
  have hq : 0 ≤ q ⬝ᵥ (g - D *ᵥ linkTotalFlow X) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD.2.2.2 i) (sub_nonneg.mpr (hP.2.2.2 i))
  rw [flowDualObj_def]; linarith

/-- Under `IsPrimalDualFeasible`, complementary slackness (`IsComplementarySlack`) is equivalent to
zero duality gap (`IsZeroDualityGap`). -/
theorem isComplementarySlack_iff_isZeroDualityGap
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q) :
    IsComplementarySlack D f g X U p q ↔ IsZeroDualityGap S c f g X V p q := by
  obtain ⟨hP, hD⟩ := hPD
  have hgap := flow_duality_gap_eq f g hP.1 hD.1
  have hXU : 0 ≤ (Xᵀ * U).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hP.2.1 k j) (hD.2.1 k j)
  have hp_nonneg : 0 ≤ p ⬝ᵥ (f - linkTotalFlow X) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hD.2.2.1 k) (sub_nonneg.mpr (hP.2.2.1 k))
  have hq_nonneg : 0 ≤ q ⬝ᵥ (g - D *ᵥ linkTotalFlow X) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD.2.2.2 i) (sub_nonneg.mpr (hP.2.2.2 i))
  have hp_eq : p ⬝ᵥ (f - linkTotalFlow X) = f ⬝ᵥ p - p ⬝ᵥ linkTotalFlow X := by
    rw [dotProduct_sub, dotProduct_comm p f]
  have hq_eq : q ⬝ᵥ (g - D *ᵥ linkTotalFlow X) = g ⬝ᵥ q - q ⬝ᵥ (D *ᵥ linkTotalFlow X) := by
    rw [dotProduct_sub, dotProduct_comm q g]
  rw [isComplementarySlack_iff, isZeroDualityGap_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ by linarith, fun h0 ↦ ?_⟩
  have hsum0 :
      (Xᵀ * U).trace + p ⬝ᵥ (f - linkTotalFlow X) + q ⬝ᵥ (g - D *ᵥ linkTotalFlow X) = 0 := by
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Pointwise flow-slack complementarity `X k j * U k j = 0` from `(Xᵀ * U).trace = 0` under
entrywise nonnegativity of `X` and `U`. -/
theorem mul_eq_zero_of_trace_transpose_mul_eq_zero
    (hX : ∀ k j, 0 ≤ X k j) (hU : ∀ k j, 0 ≤ U k j)
    (htr : (Xᵀ * U).trace = 0) (k : Fin n_l) (j : Fin n_d) :
    X k j * U k j = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] at htr
  have hj : ∑ k' : Fin n_l, X k' j * U k' j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hX k' j') (hU k' j')).mp htr j (Finset.mem_univ j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ mul_nonneg (hX k' j) (hU k' j)).mp hj
    k (Finset.mem_univ k)

/-- Pointwise link-capacity complementarity `p k * (f k - linkTotalFlow X k) = 0` under
primal-dual feasibility and complementary slackness. -/
theorem link_slack_mul_eq_zero_of_isComplementarySlack
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hCS : IsComplementarySlack D f g X U p q) (k : Fin n_l) :
    p k * (f k - linkTotalFlow X k) = 0 := by
  have hsum : ∑ k' : Fin n_l, p k' * (f k' - linkTotalFlow X k') = 0 := by
    change p ⬝ᵥ (f - linkTotalFlow X) = 0
    rw [dotProduct_sub, dotProduct_comm p f, hCS.2.1, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
    mul_nonneg (hPD.2.2.2.1 k') (sub_nonneg.mpr (hPD.1.2.2.1 k'))).mp hsum k (Finset.mem_univ k)

/-- Pointwise vertiport-capacity complementarity `q i * (g i - (D *ᵥ linkTotalFlow X) i) = 0` under
primal-dual feasibility and complementary slackness. -/
theorem vertiport_slack_mul_eq_zero_of_isComplementarySlack
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hCS : IsComplementarySlack D f g X U p q) (i : Fin n_v) :
    q i * (g i - (D *ᵥ linkTotalFlow X) i) = 0 := by
  have hsum : ∑ i' : Fin n_v, q i' * (g i' - (D *ᵥ linkTotalFlow X) i') = 0 := by
    change q ⬝ᵥ (g - D *ᵥ linkTotalFlow X) = 0
    rw [dotProduct_sub, dotProduct_comm q g, hCS.2.2, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    mul_nonneg (hPD.2.2.2.2 i') (sub_nonneg.mpr (hPD.1.2.2.2 i'))).mp hsum i (Finset.mem_univ i)

/-- Every primal-dual optimal certificate `(X, U, V, p, q)` satisfies flow conservation, link and
vertiport capacity constraints, the Nesterov--de Palma link congestion law with `c_tilde = c + p`,
and the vertiport flight-delay law with `e_tilde = q`. -/
theorem congestion_and_delay_laws_of_primalDual
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hCS : IsComplementarySlack D f g X U p q) :
    IsFlowConserving E S X ∧
      IsLinkCapacityFeasible f X ∧
      IsVertiportCapacityFeasible D g X ∧
      IsLinkCongestionLaw c f (c + p) X ∧
      IsVertiportDelayLaw D g q X := by
  refine ⟨⟨hPD.1.1, hPD.1.2.1⟩, hPD.1.2.2.1, hPD.1.2.2.2, ⟨fun k hlt ↦ ?_, fun k _ ↦ ?_⟩,
    ⟨fun i hlt ↦ ?_, fun i _ ↦ hPD.2.2.2.2 i⟩⟩
  · have hmul := link_slack_mul_eq_zero_of_isComplementarySlack hPD hCS k
    have hpk : p k = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hlt.ne')
    simp [hpk]
  · exact le_add_of_nonneg_right (hPD.2.2.2.1 k)
  · have hmul := vertiport_slack_mul_eq_zero_of_isComplementarySlack hPD hCS i
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hlt.ne')

private def flowStdMatrix (E : Matrix (Fin n_n) (Fin n_l) ℝ) (D : Matrix (Fin n_v) (Fin n_l) ℝ) :
    Matrix ((Fin n_n × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v)
      ((Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl (i, j), .inl (k, j') => if j = j' then E i k else 0
    | .inl _, .inr _ => 0
    | .inr (.inl k), .inl (k', _) => if k = k' then 1 else 0
    | .inr (.inl k), .inr (.inl k') => if k = k' then 1 else 0
    | .inr (.inl _), .inr (.inr _) => 0
    | .inr (.inr i), .inl (k, _) => D i k
    | .inr (.inr _), .inr (.inl _) => 0
    | .inr (.inr i), .inr (.inr i') => if i = i' then 1 else 0

private def flowStdRHS (S : Matrix (Fin n_n) (Fin n_d) ℝ) (f : Fin n_l → ℝ) (g : Fin n_v → ℝ) :
    (Fin n_n × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ :=
  Sum.elim (fun ij ↦ S ij.1 ij.2) (Sum.elim f g)

private def flowStdCost (c : Fin n_l → ℝ) :
    (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ :=
  Sum.elim (fun kj ↦ c kj.1) 0

private def toFlowStdVar (f : Fin n_l → ℝ) (g : Fin n_v → ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ) (X : Matrix (Fin n_l) (Fin n_d) ℝ) :
    (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ :=
  Sum.elim (fun kj ↦ X kj.1 kj.2)
    (Sum.elim (f - linkTotalFlow X) (g - D *ᵥ linkTotalFlow X))

private lemma flowStdCost_dotProduct (c : Fin n_l → ℝ)
    (z : (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) :
    flowStdCost c ⬝ᵥ z = flowPrimalObj c (Matrix.of fun k j ↦ z (.inl (k, j))) := by
  simp [flowStdCost, flowPrimalObj, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.mul_sum]

private lemma flowStdMatrix_mulVec_inl (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (z : (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) (i : Fin n_n) (j : Fin n_d) :
    (flowStdMatrix E D *ᵥ z) (.inl (i, j)) =
      (E * Matrix.of fun k j' ↦ z (.inl (k, j'))) i j := by
  simp only [flowStdMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma flowStdMatrix_mulVec_inr_inl (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (z : (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) (k : Fin n_l) :
    (flowStdMatrix E D *ᵥ z) (.inr (.inl k)) =
      linkTotalFlow (Matrix.of fun k' j' ↦ z (.inl (k', j'))) k + z (.inr (.inl k)) := by
  simp only [flowStdMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma flowStdMatrix_mulVec_inr_inr (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (z : (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) (i : Fin n_v) :
    (flowStdMatrix E D *ᵥ z) (.inr (.inr i)) =
      (D *ᵥ linkTotalFlow (Matrix.of fun k' j' ↦ z (.inl (k', j')))) i + z (.inr (.inr i)) := by
  rw [mulVec_linkTotalFlow_apply]
  simp only [flowStdMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma flowStdMatrix_transpose_mulVec_inl (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (y : (Fin n_n × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) (k : Fin n_l) (j : Fin n_d) :
    ((flowStdMatrix E D)ᵀ *ᵥ y) (.inl (k, j)) =
      (Eᵀ * Matrix.of fun i j' ↦ y (.inl (i, j'))) k j + y (.inr (.inl k)) +
        ∑ i : Fin n_v, D i k * y (.inr (.inr i)) := by
  simp only [flowStdMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, add_assoc]

private lemma flowStdMatrix_transpose_mulVec_inr_inl (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (y : (Fin n_n × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) (k : Fin n_l) :
    ((flowStdMatrix E D)ᵀ *ᵥ y) (.inr (.inl k)) = y (.inr (.inl k)) := by
  simp [flowStdMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma flowStdMatrix_transpose_mulVec_inr_inr (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (D : Matrix (Fin n_v) (Fin n_l) ℝ)
    (y : (Fin n_n × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ) (i : Fin n_v) :
    ((flowStdMatrix E D)ᵀ *ᵥ y) (.inr (.inr i)) = y (.inr (.inr i)) := by
  simp [flowStdMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma isPrimalFeasible_toFlowStdVar (hX : IsFlowLPFeasible S E D f g X) :
    LinearProgramming.IsPrimalFeasible (flowStdMatrix E D) (flowStdRHS S f g)
      (toFlowStdVar f g D X) := by
  have hX_id : (Matrix.of fun k' j' ↦ toFlowStdVar f g D X (.inl (k', j'))) = X := by
    ext k' j'; rfl
  refine ⟨funext fun row ↦ ?_, ?_⟩
  · rcases row with ⟨i, j⟩ | (k | i)
    · rw [flowStdMatrix_mulVec_inl, hX_id, hX.1]; rfl
    · rw [flowStdMatrix_mulVec_inr_inl, hX_id]
      simp [toFlowStdVar, flowStdRHS]
    · rw [flowStdMatrix_mulVec_inr_inr, hX_id]
      simp [toFlowStdVar, flowStdRHS]
  · rintro (⟨k, j⟩ | (k | i))
    · exact hX.2.1 k j
    · exact sub_nonneg.mpr (hX.2.2.1 k)
    · exact sub_nonneg.mpr (hX.2.2.2 i)

private lemma isFlowLPFeasible_of_flowStd
    {z : (Fin n_l × Fin n_d) ⊕ Fin n_l ⊕ Fin n_v → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (flowStdMatrix E D) (flowStdRHS S f g) z) :
    IsFlowLPFeasible S E D f g (Matrix.of fun k j ↦ z (.inl (k, j))) := by
  refine ⟨Matrix.ext fun i j ↦ ?_, fun k j ↦ hz.2 (.inl (k, j)), fun k ↦ ?_, fun i ↦ ?_⟩
  · have hij := congrFun hz.1 (.inl (i, j))
    rwa [flowStdMatrix_mulVec_inl] at hij
  · have hk := congrFun hz.1 (.inr (.inl k))
    rw [flowStdMatrix_mulVec_inr_inl] at hk
    have hnn := hz.2 (.inr (.inl k))
    change _ ≤ f k; change _ = f k at hk; linarith
  · have hi := congrFun hz.1 (.inr (.inr i))
    rw [flowStdMatrix_mulVec_inr_inr] at hi
    have hnn := hz.2 (.inr (.inr i))
    change _ ≤ g i; change _ = g i at hi; linarith

private theorem exists_dual_of_isStaticEquilibrium
    (hOpt : IsStaticEquilibrium S E D c f g X) :
    ∃ V U p q, IsPrimalDualFeasible S E D c f g X U V p q ∧
      IsZeroDualityGap S c f g X V p q := by
  have hStdOpt : LinearProgramming.IsPrimalOptimal (flowStdMatrix E D) (flowStdRHS S f g)
      (flowStdCost c) (toFlowStdVar f g D X) := by
    refine ⟨isPrimalFeasible_toFlowStdVar hOpt.1, fun z hz ↦ ?_⟩
    rw [flowStdCost_dotProduct, flowStdCost_dotProduct]
    simpa [toFlowStdVar] using hOpt.2 _ (isFlowLPFeasible_of_flowStd hz)
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hStdOpt
  let V : Matrix (Fin n_n) (Fin n_d) ℝ := Matrix.of fun i j ↦ y (.inl (i, j))
  let p : Fin n_l → ℝ := fun k ↦ -y (.inr (.inl k))
  let q : Fin n_v → ℝ := fun i ↦ -y (.inr (.inr i))
  let U : Matrix (Fin n_l) (Fin n_d) ℝ :=
    Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) - Eᵀ * V
  have hp : 0 ≤ p := fun k ↦ by
    have hk := hy.le (.inr (.inl k))
    rw [flowStdMatrix_transpose_mulVec_inr_inl] at hk
    exact neg_nonneg.mpr hk
  have hq : 0 ≤ q := fun i ↦ by
    have hi := hy.le (.inr (.inr i))
    rw [flowStdMatrix_transpose_mulVec_inr_inr] at hi
    exact neg_nonneg.mpr hi
  have hU : ∀ k j, 0 ≤ U k j := fun k j ↦ by
    have hkj := hy.le (.inl (k, j))
    rw [flowStdMatrix_transpose_mulVec_inl] at hkj
    have hDq : ∑ i : Fin n_v, D i k * y (.inr (.inr i)) = -((Dᵀ *ᵥ q) k) := by
      simp [q, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    change _ ≤ c k at hkj
    rw [hDq] at hkj
    change 0 ≤ equilibriumLinkTime D c p q k * 1 - (Eᵀ * V) k j
    simp only [equilibriumLinkTime_apply, p, mul_one]
    linarith
  have hstat : Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U := by
    simp [U]
  have hGap : IsZeroDualityGap S c f g X V p q := by
    rw [flowStdCost_dotProduct] at hEq
    have hX_id : (Matrix.of fun k j ↦ toFlowStdVar f g D X (.inl (k, j))) = X := by
      ext k j; rfl
    rw [hX_id] at hEq
    have hby : flowStdRHS S f g ⬝ᵥ y = (Vᵀ * S).trace - f ⬝ᵥ p - g ⬝ᵥ q := by
      simp only [flowStdRHS, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Sum.elim_inl, Sum.elim_inr, p, q, mul_neg, Finset.sum_neg_distrib]
      have hVS : (∑ i : Fin n_n, ∑ j : Fin n_d, S i j * y (.inl (i, j))) = (Vᵀ * S).trace := by
        simp only [V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hVS]; ring
    rw [hby] at hEq
    rw [isZeroDualityGap_iff]
    linarith
  exact ⟨V, U, p, q, ⟨hOpt.1, hstat, hU, hp, hq⟩, hGap⟩

/-- Primal-dual optimality characterization via complementary slackness: `X` is a static
equilibrium flow matrix if and only if there exist `V`, `U`, `p`, `q` satisfying primal-dual
feasibility and complementary slackness. -/
theorem isStaticEquilibrium_iff_complementarySlack :
    IsStaticEquilibrium S E D c f g X ↔
      ∃ V U p q, IsPrimalDualFeasible S E D c f g X U V p q ∧
        IsComplementarySlack D f g X U p q := by
  refine ⟨fun hOpt ↦ ?_, fun ⟨V, U, p, q, hPD, hCS⟩ ↦ ⟨hPD.1, fun X' hX' ↦ ?_⟩⟩
  · obtain ⟨V, U, p, q, hPD, hGap⟩ := exists_dual_of_isStaticEquilibrium hOpt
    exact ⟨V, U, p, q, hPD, (isComplementarySlack_iff_isZeroDualityGap hPD).mpr hGap⟩
  · have hGap := (isComplementarySlack_iff_isZeroDualityGap hPD).mp hCS
    have hEq := isZeroDualityGap_iff_flowPrimalObj_eq_flowDualObj.mp hGap
    exact hEq.trans_le (flow_weak_duality hX' hPD.2)

/-- Primal-dual optimality characterization via zero duality gap: `X` is a static equilibrium flow
matrix if and only if there exist `V`, `U`, `p`, `q` satisfying primal-dual feasibility and zero
duality gap. -/
theorem isStaticEquilibrium_iff_zeroDualityGap :
    IsStaticEquilibrium S E D c f g X ↔
      ∃ V U p q, IsPrimalDualFeasible S E D c f g X U V p q ∧
        IsZeroDualityGap S c f g X V p q := by
  refine ⟨exists_dual_of_isStaticEquilibrium,
    fun ⟨V, U, p, q, hPD, hGap⟩ ↦ ⟨hPD.1, fun X' hX' ↦ ?_⟩⟩
  have hEq := isZeroDualityGap_iff_flowPrimalObj_eq_flowDualObj.mp hGap
  exact hEq.trans_le (flow_weak_duality hX' hPD.2)

/-- Full primal-dual optimality characterization: `X` is a static equilibrium flow matrix if and
only if there exist `V`, `U`, `p`, `q` satisfying primal-dual feasibility and either complementary
slackness or zero duality gap. -/
theorem isStaticEquilibrium_iff_exists_primalDual :
    IsStaticEquilibrium S E D c f g X ↔
      ∃ V U p q, IsPrimalDualFeasible S E D c f g X U V p q ∧
        (IsComplementarySlack D f g X U p q ∨ IsZeroDualityGap S c f g X V p q) := by
  rw [isStaticEquilibrium_iff_zeroDualityGap]
  refine ⟨fun ⟨V, U, p, q, hPD, hGap⟩ ↦ ⟨V, U, p, q, hPD, .inr hGap⟩,
    fun ⟨V, U, p, q, hPD, hDisj⟩ ↦ ⟨V, U, p, q, hPD, ?_⟩⟩
  rcases hDisj with hCS | hGap
  · exact (isComplementarySlack_iff_isZeroDualityGap hPD).mp hCS
  · exact hGap

/-- Every primal-dual certificate `(X, U, V, p, q)` with zero duality gap is also optimal for the
dual static traffic equilibrium LP. -/
theorem isFlowDualOptimal_of_isZeroDualityGap
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hGap : IsZeroDualityGap S c f g X V p q) :
    IsFlowDualOptimal S E D c f g U V p q := by
  have hEq := isZeroDualityGap_iff_flowPrimalObj_eq_flowDualObj.mp hGap
  exact ⟨hPD.2, fun _ _ _ _ hD' ↦ (flow_weak_duality hPD.1 hD').trans_eq hEq⟩

/-- Existence of a static traffic equilibrium whenever the flow LP is feasible: boundedness of link
flows in `[0, f k]` bounds the primal objective below, yielding attainment via strong LP duality. -/
theorem exists_isStaticEquilibrium_of_feasible
    (hfeas : ∃ X, IsFlowLPFeasible S E D f g X) :
    ∃ X, IsStaticEquilibrium S E D c f g X := by
  obtain ⟨X₀, hX₀⟩ := hfeas
  let M : ℝ := ∑ k : Fin n_l, -|c k| * f k
  have hbdd : BddBelow
      ((flowStdCost c ⬝ᵥ ·) ''
        {z | LinearProgramming.IsPrimalFeasible (flowStdMatrix E D) (flowStdRHS S f g) z}) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change M ≤ flowStdCost c ⬝ᵥ z
    rw [flowStdCost_dotProduct]
    have hXz := isFlowLPFeasible_of_flowStd hz
    set Xz := Matrix.of fun k j ↦ z (.inl (k, j))
    rw [flowPrimalObj_def, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hflow_nn : 0 ≤ linkTotalFlow Xz k := by
      rw [linkTotalFlow_apply]; exact Finset.sum_nonneg fun j _ ↦ hXz.2.1 k j
    calc -|c k| * f k
        ≤ -|c k| * linkTotalFlow Xz k :=
          mul_le_mul_of_nonpos_left (hXz.2.2.1 k) (neg_nonpos.mpr (abs_nonneg (c k)))
      _ ≤ c k * linkTotalFlow Xz k :=
          mul_le_mul_of_nonneg_right (neg_abs_le (c k)) hflow_nn
  obtain ⟨z, _, hzOpt, -, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
      ⟨toFlowStdVar f g D X₀, isPrimalFeasible_toFlowStdVar hX₀⟩ hbdd
  refine ⟨Matrix.of fun k j ↦ z (.inl (k, j)), isFlowLPFeasible_of_flowStd hzOpt.1,
    fun X' hX' ↦ ?_⟩
  have hle := hzOpt.2 (toFlowStdVar f g D X') (isPrimalFeasible_toFlowStdVar hX')
  rw [flowStdCost_dotProduct, flowStdCost_dotProduct] at hle
  simpa [toFlowStdVar] using hle

end StaticEquilibriumLP

/-! ### 5. Route vectors, Wardrop equilibrium principle, and untransposed `Dq` counterexample -/

section WardropEquilibrium

/-- Set of `{0, 1}`-valued route vectors `u ∈ ℝ^{n_l}` connecting origin `orig` to destination
`destNode` under node-link incidence matrix `E`: `(E *ᵥ u) orig = 1`, `(E *ᵥ u) destNode = -1`, and
`(E *ᵥ u) v = 0` at every intermediate node `v ∉ {orig, destNode}`. -/
def routeVectors {n_n n_l : ℕ} (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (orig destNode : Fin n_n) : Set (Fin n_l → ℝ) :=
  {u | (∀ k, u k = 0 ∨ u k = 1) ∧
    (E *ᵥ u) orig = 1 ∧ (E *ᵥ u) destNode = -1 ∧
    ∀ v, v ≠ orig → v ≠ destNode → (E *ᵥ u) v = 0}

lemma routeVectors_def {n_n n_l : ℕ} (E : Matrix (Fin n_n) (Fin n_l) ℝ)
    (orig destNode : Fin n_n) :
    routeVectors E orig destNode =
      {u | (∀ k, u k = 0 ∨ u k = 1) ∧
        (E *ᵥ u) orig = 1 ∧ (E *ᵥ u) destNode = -1 ∧
        ∀ v, v ≠ orig → v ≠ destNode → (E *ᵥ u) v = 0} := by rfl

@[grind =]
lemma mem_routeVectors_iff {n_n n_l : ℕ} {E : Matrix (Fin n_n) (Fin n_l) ℝ}
    {orig destNode : Fin n_n} {u : Fin n_l → ℝ} :
    u ∈ routeVectors E orig destNode ↔
      (∀ k, u k = 0 ∨ u k = 1) ∧
        (E *ᵥ u) orig = 1 ∧ (E *ᵥ u) destNode = -1 ∧
        ∀ v, v ≠ orig → v ≠ destNode → (E *ᵥ u) v = 0 := .rfl

/-- Any nonempty route vector forces `orig ≠ destNode` (since `(E *ᵥ u) orig = 1 ≠ -1`). -/
theorem orig_ne_destNode_of_mem_routeVectors {n_n n_l : ℕ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {orig destNode : Fin n_n} {u : Fin n_l → ℝ}
    (hu : u ∈ routeVectors E orig destNode) : orig ≠ destNode := by
  intro hEq
  have h1 := hu.2.1
  have h2 := hu.2.2.1
  rw [hEq] at h1
  linarith

/-- Every entry of a route vector `u ∈ routeVectors E orig destNode` is nonnegative. -/
theorem nonneg_of_mem_routeVectors {n_n n_l : ℕ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {orig destNode : Fin n_n} {u : Fin n_l → ℝ}
    (hu : u ∈ routeVectors E orig destNode) (k : Fin n_l) : 0 ≤ u k := by
  rcases hu.1 k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Route-potential decomposition for any dual-stationary `(U, V, p, q)` and any route vector
`u ∈ routeVectors E i destNode`:
`equilibriumLinkTime D c p q ⬝ᵥ u = V i j - V destNode j + ∑ k, u k * U k j`. -/
theorem equilibriumLinkTime_dotProduct_routeVector {n_n n_v n_l n_d : ℕ}
    {E : Matrix (Fin n_n) (Fin n_l) ℝ} {D : Matrix (Fin n_v) (Fin n_l) ℝ}
    {c p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    {U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    (hstat : Matrix.vecMulVec (equilibriumLinkTime D c p q) (1 : Fin n_d → ℝ) = Eᵀ * V + U)
    {i destNode : Fin n_n} (j : Fin n_d)
    {u : Fin n_l → ℝ} (hu : u ∈ routeVectors E i destNode) :
    equilibriumLinkTime D c p q ⬝ᵥ u =
      V i j - V destNode j + ∑ k : Fin n_l, u k * U k j := by
  have hne := orig_ne_destNode_of_mem_routeVectors hu
  have hbar : ∀ k, equilibriumLinkTime D c p q k = (Eᵀ * V) k j + U k j := fun k ↦ by
    have hkj := congr_arg (fun M ↦ M k j) hstat
    simpa [Matrix.vecMulVec_apply] using hkj
  have hdot : equilibriumLinkTime D c p q ⬝ᵥ u =
      (∑ k : Fin n_l, u k * (Eᵀ * V) k j) + ∑ k : Fin n_l, u k * U k j := by
    rw [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hbar k]; ring
  have hEV : (∑ k : Fin n_l, u k * (Eᵀ * V) k j) = (E *ᵥ u) ⬝ᵥ fun v ↦ V v j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hEuV : ((E *ᵥ u) ⬝ᵥ fun v ↦ V v j) = V i j - V destNode j := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ destNode⟩),
      hu.2.1, hu.2.2.1]
    have hrest : ∑ v ∈ (Finset.univ.erase i).erase destNode, (E *ᵥ u) v * V v j = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hv1 : v ≠ destNode := (Finset.mem_erase.mp hv).1
        have hv2 : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        rw [hu.2.2.2 v hv2 hv1, zero_mul]
    rw [hrest]; ring
  rw [hdot, hEV, hEuV]

/-- On an active route `u_star ∈ routeVectors E i destNode` carrying strictly positive flow
`0 < X k j` on every used link (`u_star k = 1`), complementary slackness forces `U k j = 0` along
`u_star`, so `equilibriumLinkTime D c p q ⬝ᵥ u_star = V i j - V destNode j`. -/
theorem equilibriumLinkTime_dotProduct_active_routeVector {n_n n_v n_l n_d : ℕ}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} {E : Matrix (Fin n_n) (Fin n_l) ℝ}
    {D : Matrix (Fin n_v) (Fin n_l) ℝ} {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hCS : IsComplementarySlack D f g X U p q)
    {i destNode : Fin n_n} {j : Fin n_d} {u_star : Fin n_l → ℝ}
    (hu_star : u_star ∈ routeVectors E i destNode)
    (hactive : ∀ k, u_star k = 1 → 0 < X k j) :
    equilibriumLinkTime D c p q ⬝ᵥ u_star = V i j - V destNode j := by
  rw [equilibriumLinkTime_dotProduct_routeVector hPD.2.1 j hu_star]
  have hsum0 : ∑ k : Fin n_l, u_star k * U k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rcases hu_star.1 k with h0 | h1
      · simp [h0]
      · have hXpos := hactive k h1
        have hXU := mul_eq_zero_of_trace_transpose_mul_eq_zero hPD.1.2.1 hPD.2.2.1 hCS.1 k j
        have hU0 : U k j = 0 := (mul_eq_zero.mp hXU).resolve_left hXpos.ne'
        simp [hU0]
  rw [hsum0, add_zero]

/-- **Wardrop equilibrium principle**: at any primal-dual optimal equilibrium `(X, U, V, p, q)`,
every active route `u_star ∈ routeVectors E i destNode` with strictly positive flow `0 < X k j` on
all used links achieves the minimum accumulated travel time `equilibriumLinkTime D c p q` among all
routes `u ∈ routeVectors E i destNode`. -/
theorem wardrop_equilibrium_principle {n_n n_v n_l n_d : ℕ}
    {S : Matrix (Fin n_n) (Fin n_d) ℝ} {E : Matrix (Fin n_n) (Fin n_l) ℝ}
    {D : Matrix (Fin n_v) (Fin n_l) ℝ} {c f : Fin n_l → ℝ} {g : Fin n_v → ℝ}
    {X U : Matrix (Fin n_l) (Fin n_d) ℝ} {V : Matrix (Fin n_n) (Fin n_d) ℝ}
    {p : Fin n_l → ℝ} {q : Fin n_v → ℝ}
    (hPD : IsPrimalDualFeasible S E D c f g X U V p q)
    (hCS : IsComplementarySlack D f g X U p q)
    {i destNode : Fin n_n} {j : Fin n_d} {u_star u : Fin n_l → ℝ}
    (hu_star : u_star ∈ routeVectors E i destNode)
    (hactive : ∀ k, u_star k = 1 → 0 < X k j)
    (hu : u ∈ routeVectors E i destNode) :
    equilibriumLinkTime D c p q ⬝ᵥ u_star ≤ equilibriumLinkTime D c p q ⬝ᵥ u := by
  rw [equilibriumLinkTime_dotProduct_active_routeVector hPD hCS hu_star hactive,
    equilibriumLinkTime_dotProduct_routeVector hPD.2.1 j hu]
  exact le_add_of_nonneg_right <|
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (nonneg_of_mem_routeVectors hu k) (hPD.2.2.1 k j)

/-- Concrete 2-node, 2-vertiport, 1-ground-link, 1-air-link hybrid network (`n_v = n_l = 2`) where
both `Dᵀ *ᵥ q` and the untransposed `D *ᵥ q` are well-typed, demonstrating that omitting the
transpose on `D` violates the Wardrop route inequality on an active equilibrium route. -/
theorem wardrop_untransposed_Dq_counterexample :
    ∃ (net : HybridNetwork 2 2 1 1) (dest : Fin 1 → Fin 2)
      (S : Matrix (Fin 2) (Fin 1) ℝ) (c f : Fin 2 → ℝ) (g : Fin 2 → ℝ)
      (X U : Matrix (Fin 2) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (p : Fin 2 → ℝ) (q : Fin 2 → ℝ) (u_star u : Fin 2 → ℝ),
      let E := net.incidenceMatrix
      let D := net.vertiportIncidenceMatrix
      IsWellFormedNetwork net ∧
      IsDemandMatrix dest S ∧
      (0 : Fin 2) ≠ dest 0 ∧
      0 < S 0 0 ∧
      IsStaticEquilibrium S E D c f g X ∧
      IsPrimalDualFeasible S E D c f g X U V p q ∧
      IsComplementarySlack D f g X U p q ∧
      u_star ∈ routeVectors E 0 (dest 0) ∧
      u ∈ routeVectors E 0 (dest 0) ∧
      (∀ k, u_star k = 1 → 0 < X k 0) ∧
      (c + p + D *ᵥ q) ⬝ᵥ u < (c + p + D *ᵥ q) ⬝ᵥ u_star := by
  let net : HybridNetwork 2 2 1 1 :=
    { vertiportNode := ![0, 1]
      groundLink := ![(0, 1)]
      airLink := ![(0, 1)] }
  let dest : Fin 1 → Fin 2 := ![1]
  let S : Matrix (Fin 2) (Fin 1) ℝ := !![2; -2]
  let c : Fin 2 → ℝ := ![10, 1]
  let f : Fin 2 → ℝ := ![10, 10]
  let g : Fin 2 → ℝ := ![1, 10]
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let U : Matrix (Fin 2) (Fin 1) ℝ := !![0; 0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![10; 0]
  let p : Fin 2 → ℝ := ![0, 0]
  let q : Fin 2 → ℝ := ![9, 0]
  let u_star : Fin 2 → ℝ := ![1, 0]
  let u : Fin 2 → ℝ := ![0, 1]
  have hE : net.incidenceMatrix = !![(1 : ℝ), 1; -1, -1] := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [net, HybridNetwork.incidenceMatrix, HybridNetwork.linkEndpoints, Fin.addCases]
  have hD : net.vertiportIncidenceMatrix = !![(0 : ℝ), 1; 0, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [net, HybridNetwork.vertiportIncidenceMatrix, HybridNetwork.incidenceMatrix,
        HybridNetwork.linkEndpoints, Fin.addCases]
  have hwf : IsWellFormedNetwork net := by
    rw [isWellFormedNetwork_iff]
    refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [net] at hab ⊢
    · fin_cases k; decide
    · fin_cases k; decide
  have hDem : IsDemandMatrix dest S := by
    rw [isDemandMatrix_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [dest, S] at hij ⊢
    · fin_cases j; norm_num [dest, S, Fin.sum_univ_two, Finset.sum_erase_eq_sub]
  have hflowX : linkTotalFlow X = ![1, 1] := by
    ext k; fin_cases k <;> norm_num [X, linkTotalFlow_apply]
  have hPD : IsPrimalDualFeasible S net.incidenceMatrix net.vertiportIncidenceMatrix
      c f g X U V p q := by
    rw [isPrimalDualFeasible_iff, isFlowLPFeasible_iff, isFlowDualFeasible_iff, hE, hD, hflowX]
    refine ⟨⟨?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩, ?_, fun k j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S, X, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases k <;> fin_cases j <;> norm_num [X]
    · fin_cases k <;> norm_num [f]
    · fin_cases i <;> simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext k j; fin_cases k <;> fin_cases j <;>
        norm_num [c, p, q, V, U, equilibriumLinkTime_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases k <;> fin_cases j <;> norm_num [U]
    · fin_cases k <;> norm_num [p]
    · fin_cases i <;> norm_num [q]
  have hCS : IsComplementarySlack net.vertiportIncidenceMatrix f g X U p q := by
    rw [isComplementarySlack_iff, hD, hflowX]
    refine ⟨?_, ?_, ?_⟩
    · simp [X, U, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [p, f, dotProduct, Fin.sum_univ_two]
    · simp [q, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hEqm : IsStaticEquilibrium S net.incidenceMatrix net.vertiportIncidenceMatrix c f g X :=
    isStaticEquilibrium_iff_complementarySlack.mpr ⟨V, U, p, q, hPD, hCS⟩
  have hu_star : u_star ∈ routeVectors net.incidenceMatrix 0 (dest 0) := by
    rw [mem_routeVectors_iff, hE]
    refine ⟨fun k ↦ ?_, ?_, ?_, fun v hv0 hv1 ↦ ?_⟩
    · fin_cases k <;> simp [u_star]
    · simp [u_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [dest, u_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases v <;> simp [dest] at hv0 hv1
  have hu : u ∈ routeVectors net.incidenceMatrix 0 (dest 0) := by
    rw [mem_routeVectors_iff, hE]
    refine ⟨fun k ↦ ?_, ?_, ?_, fun v hv0 hv1 ↦ ?_⟩
    · fin_cases k <;> simp [u]
    · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [dest, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases v <;> simp [dest] at hv0 hv1
  have hact : ∀ k, u_star k = 1 → 0 < X k 0 := fun k _ ↦ by
    fin_cases k <;> norm_num [X]
  have hviol :
      (c + p + net.vertiportIncidenceMatrix *ᵥ q) ⬝ᵥ u <
        (c + p + net.vertiportIncidenceMatrix *ᵥ q) ⬝ᵥ u_star := by
    rw [hD]
    norm_num [c, p, q, u, u_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨net, dest, S, c, f, g, X, U, V, p, q, u_star, u,
    hwf, hDem, by decide, by norm_num [S], hEqm, hPD, hCS, hu_star, hu, hact, hviol⟩

end WardropEquilibrium

end Papers.arxiv_2203_05702
