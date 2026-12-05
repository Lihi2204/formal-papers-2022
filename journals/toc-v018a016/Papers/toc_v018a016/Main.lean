module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.AdjacentAndHolant
public import Papers.toc_v018a016.AlgebraicUpperBounds
public import Papers.toc_v018a016.Branchwidth
public import Papers.toc_v018a016.CliqueUpperBound
public import Papers.toc_v018a016.ConcreteLowerBounds
public import Papers.toc_v018a016.ConvolutionUpperBounds
public import Papers.toc_v018a016.HomFormUpperBounds
public import Papers.toc_v018a016.KruskalUpperBounds
public import Papers.toc_v018a016.LowRankSubmult
public import Papers.toc_v018a016.MatMulUpperBounds
public import Papers.toc_v018a016.PaddedLowerBound
public import Papers.toc_v018a016.PermanentUpperBound

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Headline Theorems and Non-Vacuity Witnesses (`toc-v018a016`)

This module collects the headline results of *Tensor Network Complexity of Multilinear Maps*
(Austrin–Kaski–Kubjas, Theory of Computing 2022, `doi:10.4086/toc.2022.v018a016`):

* **Theorem 1.1** (compendium of tensor-network upper bounds):
  - Part 1 (`theorem_1_1_rectMatMul`): rectangular matrix multiplication `⟨n, ⌊n^h⌋, n⟩` in
    `O(n^{ω(h) + ε})` operations.
  - Part 2 (`theorem_1_1_homForm`): `P`-homomorphism-counting forms in
    `O(n^k + n^{bw(P)(ω + ε)/2})` operations (repaired with the `+ n^k` term from Lemma 5.6;
    see `theorem_1_1_homForm_counterexample_K2`).
  - Part 3 (`theorem_1_1_clique`): `v`-clique counting in `O(n^{β + ε})` operations where
    `β = ω(⌊v/3⌋, ⌊(v+1)/3⌋, ⌊(v+2)/3⌋)`.
  - Part 4 (`theorem_1_1_kruskal`): unified `ℓ`-linear Kruskal operator upper bound
    `O(max(n^{⌈ℓ/2⌉(ω + ε - 1)} r, n^{2⌈ℓ/2⌉} r^{ω + ε - 2}))`.
  - Part 5 (`theorem_1_1_dft_cyclic`, `theorem_1_1_dft_elemAbelian`): DFT on `ℤ_{2^k}` and
    `ℤ_2^k` in `O(2^k k)` operations.
  - Part 6 (`theorem_1_1_groupAlg_cyclic`, `theorem_1_1_groupAlg_elemAbelian`): group algebra
    products on `F[ℤ_{2^k}]` and `F[ℤ_2^k]` in `O(2^k k)` operations when `2` is a unit.
  - Part 7 (`theorem_1_1_semigroup_inter`, `theorem_1_1_semigroup_union`): semigroup algebra
    products on `F[({0,1}^k, ∩)]` and `F[({0,1}^k, ∪)]` in `O(2^k k)` operations.
  - Part 8 (`theorem_1_1_permanent`): permanent of an `n × n` matrix in `O(2^n n)` operations.
* **Theorem 1.2** (compendium of tensor-network lower bounds):
  - Part 1 (`theorem_1_2_homForm`, `theorem_1_2_clique`, `theorem_1_2_hyperclique`):
    `c(homFormMap F P n) ≥ n^{bw(P)}`, yielding `n^{⌈2v/3⌉}` for `v`-cliques (`v ≥ 3`) and
    `n^v` for `k`-uniform `v`-hypercliques (`v > k ≥ 3`).
  - Part 2 (`theorem_1_2_kruskal`): `c(kruskalMap F ℓ n r) ≥ max(n^ℓ, n^{⌈ℓ/2⌉} r)`.
  - Part 3 (`theorem_1_2_det`, `theorem_1_2_perm`): `c(det), c(per) ≥ n.choose ⌈n/3⌉`.
* **Theorem 1.3** (`theorem_1_3_submultiplicativity`): submultiplicativity of tensor-network cost
  in amortized execution cost (`mapCost (A.kronPow k) ≤ a(T)^{k-1} c(T)`).
* **Theorem 1.4** (`theorem_1_4_socketWidth_le_mapCost`, `theorem_1_4_padded`):
  socket-width lower bound `w(A) ≤ c(A)` (and `w(A) ≤ P.real.cost` for padded realizations).

It also provides unconditional non-degenerate joint-hypothesis witnesses for each headline family.
-/

public section

namespace Papers.toc_v018a016

open Cslib.Circuits.Frontier.Carving

universe u

/-! ### Theorem 1.1: Upper bounds on arithmetic complexity via tensor networks -/

/-- **Theorem 1.1 (Part 1)**: Rectangular matrix multiplication `⟨n, ⌊n^h⌋, n⟩` via tensor networks
in `O(n^{ω(h) + ε})` operations for all `h > 0` and `ε > 0`. -/
theorem theorem_1_1_rectMatMul (F : Type*) [Field F] {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      let r : ℕ := Nat.floor ((n : ℝ) ^ h)
      have hr : 0 < r := Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hh.le)
      ∃ (P : PaddedRealization (matMulMap F n r n (by omega) hr (by omega)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤ C * (n : ℝ) ^ (omegaRect F h + ε) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ (omegaRect F h + ε) ∧
        ((P.real.attach 0).execTreeOpCount t : ℝ) ≤ C * (n : ℝ) ^ (omegaRect F h + ε) :=
  lemma_5_3_rectMatMul F hh hε

/-- **Theorem 1.1 (Part 2)**: Homomorphism-counting `P`-linear form for any fixed nonempty
`k`-uniform pattern hypergraph `P` in `O(n^k + n^{bw(P)(ω + ε)/2})` operations (incorporating the
sharp `+ n^k` term from Lemma 5.6 needed when `bw(P) = 0`; see
`theorem_1_1_homForm_counterexample_K2`). -/
theorem theorem_1_1_homForm (F : Type*) [Field F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hk : 0 < k) (hP : P.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      let bound : ℝ :=
        C * ((n : ℝ) ^ k + (n : ℝ) ^ ((hypergraphBranchwidth P : ℝ) * (omegaRank F + ε) / 2))
      ∃ (Q : PaddedRealization (homFormMap F P hk hP n (by omega)))
        (t : BinTree (Q.real.attach 0).V),
        (Q.real.attach 0).IsLoopless ∧
        (Q.real.attach 0).IsExecTree t ∧
        (Q.real.cost : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeCost t : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ bound ∧
        ((Q.real.attach 0).execTreeArithOpCount t : ℝ) ≤ bound :=
  lemma_5_6_homForm F P hk hP hε

/-- **Theorem 1.1 (Part 3)**: Counting `v`-cliques (`v ≥ 3`) in an `n`-vertex graph via tensor
networks in `O(n^{β + ε})` operations, where `β = ω(⌊v/3⌋, ⌊(v+1)/3⌋, ⌊(v+2)/3⌋)`. -/
theorem theorem_1_1_clique (F : Type*) [Field F] {v : ℕ} (hv : 3 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
    have hP : P.edges.Nonempty := by
      refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, ?_⟩
      rw [SimpleGraph.mem_toUniformHypergraph_edges]
      exact ⟨fun _ _ _ _ hne => hne, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)⟩
    let β : ℝ := omegaTriple F (v / 3 : ℕ) ((v + 1) / 3 : ℕ) ((v + 2) / 3 : ℕ)
    omegaRank F * (v : ℝ) / 3 ≤ β ∧
    β ≤ omegaRank F * (v : ℝ) / 3 + ((v % 3 : ℕ) : ℝ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      ∃ (Q : PaddedRealization (homFormMap F P (by omega) hP n (by omega)))
        (t : BinTree (Q.real.attach 0).V),
        (Q.real.attach 0).IsLoopless ∧
        (Q.real.attach 0).IsExecTree t ∧
        (Q.real.cost : ℝ) ≤ C * (n : ℝ) ^ (β + ε) ∧
        ((Q.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ (β + ε) ∧
        ((Q.real.attach 0).execTreeOpCount t : ℝ) ≤ C * (n : ℝ) ^ (β + ε) ∧
        ((Q.real.attach 0).execTreeArithOpCount t : ℝ) ≤ C * (n : ℝ) ^ (β + ε) :=
  lemma_5_7_cliqueForm F hv hε

/-- **Theorem 1.1 (Part 4)**: Unified upper bound for the `ℓ`-linear Kruskal operator of `ℓ`
matrices of shape `n × r`: cost and arithmetic operation count
`O(max(n^{⌈ℓ/2⌉(ω + ε - 1)} r, n^{2⌈ℓ/2⌉} r^{ω + ε - 2}))`. -/
theorem theorem_1_1_kruskal (F : Type*) [Field F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, (hn : 1 ≤ n) → (hr : 1 ≤ r) →
      let bound : ℝ := C * max
        ((n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ))
        ((n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2))
      ∃ (P : PaddedRealization (kruskalMap F ℓ n r (by omega) (by omega) (by omega)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤ bound ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤ bound ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤ bound := by
  obtain ⟨C₁, hC₁, hge⟩ := lemma_5_11_kruskal_ge F hℓ hε
  obtain ⟨C₂, hC₂, hle⟩ := lemma_5_11_kruskal_le F hℓ hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n r hn hr => ?_⟩
  have hCpos : 0 ≤ max C₁ C₂ := le_trans hC₁.le (le_max_left _ _)
  by_cases hrn : n ^ ((ℓ + 1) / 2) ≤ r
  · obtain ⟨P, t, hll, ht, hc, htc, ha⟩ := hge n r hn hrn
    have hnn : 0 ≤ (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ) := by
      positivity
    have hbd : C₁ * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ) ≤
        max C₁ C₂ * max
          ((n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ))
          ((n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2)) := by
      calc _ = C₁ * ((n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ)) := by
              ring
        _ ≤ max C₁ C₂ *
              ((n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hCpos
    exact ⟨P, t, hll, ht, hc.trans hbd, htc.trans hbd, ha.trans hbd⟩
  · have hr_le : r ≤ n ^ ((ℓ + 1) / 2) := by omega
    obtain ⟨P, t, hll, ht, hc, htc, ha⟩ := hle n r hn hr hr_le
    have hnn : 0 ≤ (n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2) := by
      positivity
    have hbd : C₂ * (n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2) ≤
        max C₁ C₂ * max
          ((n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ))
          ((n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2)) := by
      calc _ = C₂ * ((n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2)) := by ring
        _ ≤ max C₁ C₂ * ((n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hCpos
    exact ⟨P, t, hll, ht, hc.trans hbd, htc.trans hbd, ha.trans hbd⟩

/-- **Theorem 1.1 (Part 5a)**: Discrete Fourier transform for `ℤ_{2^k}` in `O(2^k k)` operations. -/
theorem theorem_1_1_dft_cyclic (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) (ρ : F)
    (hneg : ρ ^ (2 ^ (k - 1)) = -1) :
    ∃ (R : Realization (dftCyclicMap F k hk ρ)) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 3 * 2 ^ k * k :=
  lemma_5_8_dft_cyclic F k hk ρ hneg

/-- **Theorem 1.1 (Part 5b)**: Discrete Fourier transform for `ℤ_2^k` in `O(2^k k)` operations. -/
theorem theorem_1_1_dft_elemAbelian (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    let A := (linearMap F 2 2 (by decide) (by decide) (hadamard2 F)).kronPow k hk
    ∃ (R : Realization A) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 2 ^ (k + 1) * k :=
  lemma_5_9_dft_elemAbelian F k hk

/-- **Theorem 1.1 (Part 6a)**: Group algebra product on `F[ℤ_{2^k}]` in `O(2^k k)` operations
whenever `2` is a unit in `F`. -/
theorem theorem_1_1_groupAlg_cyclic (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) (ρ : F)
    (hneg : ρ ^ (2 ^ (k - 1)) = -1) (h2 : IsUnit (2 : F)) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsAddCyclic k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k :=
  lemma_5_10_groupAlg_cyclic F k hk ρ hneg h2

/-- **Theorem 1.1 (Part 6b)**: Group algebra product on `F[ℤ_2^k]` in `O(2^k k)` operations
whenever `2` is a unit in `F`. -/
theorem theorem_1_1_groupAlg_elemAbelian (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (h2 : IsUnit (2 : F)) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsXor k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k :=
  lemma_5_10_groupAlg_elemAbelian F k hk h2

/-- **Theorem 1.1 (Part 7a)**: Semigroup algebra product on `F[({0,1}^k, ∩)]` in `O(2^k k)`
operations. -/
theorem theorem_1_1_semigroup_inter (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsAnd k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k :=
  semigroup_inter_product F k hk

/-- **Theorem 1.1 (Part 7b)**: Semigroup algebra product on `F[({0,1}^k, ∪)]` in `O(2^k k)`
operations. -/
theorem theorem_1_1_semigroup_union (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsOr k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k :=
  semigroup_union_product F k hk

/-- **Theorem 1.1 (Part 8)**: Permanent of an `n × n` matrix via Ryser's tensor network in
`O(2^n n)` operations. -/
theorem theorem_1_1_permanent (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    ∃ (R : Realization (permMap F n hn)) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 3 * 2 ^ n ∧
      (R.attach 0).execTreeCost t ≤ 3 * 2 ^ n ∧
      (R.attach 0).execTreeOpCount t ≤ 17 * 2 ^ n * n :=
  lemma_5_13_permanent F n hn

/-! ### Theorems 1.2, 1.3, and 1.4 -/

/-- **Theorem 1.2 (Part 1a — `v`-clique lower bound)**: For `v ≥ 3` and `n ≥ 1`, the tensor-network
cost of the `v`-clique homomorphism-counting form is at least `n^{⌈2v/3⌉}`. -/
theorem theorem_1_2_clique (F : Type*) [Field F] {v n : ℕ} (hv : 3 ≤ v) (hn : 0 < n) :
    let P := (SimpleGraph.completeGraph (Fin v)).toUniformHypergraph
    have hP : P.edges.Nonempty := by
      refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, ?_⟩
      rw [SimpleGraph.mem_toUniformHypergraph_edges]
      exact ⟨fun _ _ _ _ hne => hne, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)⟩
    n ^ ((2 * v + 2) / 3) ≤ mapCost (homFormMap F P (by omega) hP n hn) := by
  intro P hP
  have hbw : hypergraphBranchwidth P = (2 * v + 2) / 3 := branchwidth_completeGraph hv
  simpa only [hbw] using theorem_1_2_homForm F P (by omega) hP n hn

/-- **Theorem 1.3 / Theorem 5.1**: Submultiplicativity of tensor-network cost under Kronecker
powers: `c(A^{⊗ k}) ≤ a(T_D)^{k - 1} · c(T_D)`. -/
theorem theorem_1_3_submultiplicativity {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) (hll : (R.attach 0).IsLoopless)
    (t : BinTree (R.attach 0).V) (ht : (R.attach 0).IsExecTree t)
    (k : ℕ) (hk : 0 < k) :
    mapCost (A.kronPow k hk) ≤
      ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
        (R.attach 0).execTreeCost t :=
  mapCost_kronPow_le_amortized R hll t ht k hk

/-- **Theorem 1.4**: Socket-width lower bound `w(A) ≤ c(A)` for every socketed multilinear map `A`
over a field `F`. -/
theorem theorem_1_4_socketWidth_le_mapCost {F : Type*} [Field F] (A : SocketedMap.{u} F) :
    socketWidth A ≤ mapCost A :=
  socketWidth_le_mapCost A

/-- **Theorem 1.4 (Zero-padded realizations)**: Socket-width lower bound `w(A) ≤ P.real.cost` for
every zero-padded realization `P` of `A` over a field `F`. -/
theorem theorem_1_4_padded {F : Type*} [Field F] {A : SocketedMap.{u} F}
    (P : PaddedRealization A) :
    socketWidth A ≤ P.real.cost :=
  socketWidth_le_padded_cost P

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witness for Theorems 1.1(2)–(3) and 1.2(1a) on the paper's running example:
the 6-linear `K_4`-clique form over `ℚ` at `n = 2`, establishing `8 ≤ mapCost` alongside the
upper-bound realization from Theorem 1.1(3). -/
theorem nonvacuity_K4_homForm :
    let P := (SimpleGraph.completeGraph (Fin 4)).toUniformHypergraph
    have hP : P.edges.Nonempty := by
      refine ⟨{0, 1}, ?_⟩
      rw [SimpleGraph.mem_toUniformHypergraph_edges]
      exact ⟨fun _ _ _ _ hne => hne, Finset.card_pair (by decide)⟩
    8 ≤ mapCost (homFormMap ℚ P (by decide) hP 2 (by decide)) ∧
    ∃ (Q : PaddedRealization (homFormMap ℚ P (by decide) hP 2 (by decide)))
      (t : BinTree (Q.real.attach 0).V),
      (Q.real.attach 0).IsLoopless ∧ (Q.real.attach 0).IsExecTree t := by
  intro P hP
  refine ⟨?_, ?_⟩
  · simpa using theorem_1_2_clique ℚ (v := 4) (n := 2) (by decide) (by decide)
  · obtain ⟨_, _, C, _, hC⟩ := theorem_1_1_clique ℚ (v := 4) (by decide) (ε := 1) one_pos
    obtain ⟨Q, t, hll, ht, _, _, _, _⟩ := hC 2 (by decide)
    exact ⟨Q, t, hll, ht⟩

/-- Non-degenerate witness for Theorem 1.2(1b) on the complete `3`-uniform hypergraph on `4`
vertices over `ℚ` at `n = 2`: `16 ≤ mapCost`. -/
theorem nonvacuity_hyperclique_3_4 :
    let P := TauCeti.UniformHypergraph.complete 3 (Fin 4)
    have hP : P.edges.Nonempty := Finset.card_pos.mp (by
      rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide)
    16 ≤ mapCost (homFormMap ℚ P (by decide) hP 2 (by decide)) := by
  simpa using theorem_1_2_hyperclique ℚ (v := 4) (k := 3) (n := 2)
    (by decide) (by decide) (by decide)

/-- Non-degenerate witness for Theorems 1.1(8) and 1.2(3) on `3 × 3` determinant and permanent
over `ℚ`: `3 ≤ mapCost (detMap ℚ 3)`, `3 ≤ mapCost (permMap ℚ 3)`, and Ryser's tensor network
executes the `3 × 3` permanent with cost `≤ 24` and `≤ 408` operations. -/
theorem nonvacuity_det_perm_3 :
    3 ≤ mapCost (detMap ℚ 3 (by decide)) ∧
    3 ≤ mapCost (permMap ℚ 3 (by decide)) ∧
    ∃ (R : Realization (permMap ℚ 3 (by decide))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧
      R.cost ≤ 24 ∧ (R.attach 0).execTreeOpCount t ≤ 408 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using theorem_1_2_det ℚ (n := 3) (by decide)
  · simpa using theorem_1_2_perm ℚ (n := 3) (by decide)
  · obtain ⟨R, t, hll, ht, hrc, _, hop⟩ := theorem_1_1_permanent ℚ 3 (by decide)
    exact ⟨R, t, hll, ht, hrc, hop⟩

/-- Non-degenerate witness for Theorems 1.1(5)–(7) over `ZMod 5` at `k = 2` (`2^2 = 4`), where
`ρ = 2` satisfies `ρ^2 = -1` and `2` is a unit (`2 * 3 = 1`). -/
theorem nonvacuity_dft_groupAlg_ZMod5 :
    (∃ (R : Realization (dftCyclicMap (ZMod 5) 2 (by decide) (2 : ZMod 5)))
        (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 8) ∧
    (∃ (R : Realization (bitBilinearMap (ZMod 5) 2 (by decide) (bitsAddCyclic 2)))
        (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 8) ∧
    (∃ (R : Realization (bitBilinearMap (ZMod 5) 2 (by decide) (bitsAnd 2)))
        (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 8) := by
  have hneg : (2 : ZMod 5) ^ (2 ^ (2 - 1)) = -1 := by decide
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  obtain ⟨R1, t1, hll1, ht1, hc1, _, _⟩ :=
    theorem_1_1_dft_cyclic (ZMod 5) 2 (by decide) 2 hneg
  obtain ⟨R2, t2, hll2, ht2, hc2, _, _⟩ :=
    theorem_1_1_groupAlg_cyclic (ZMod 5) 2 (by decide) 2 hneg h2
  obtain ⟨R3, t3, hll3, ht3, hc3, _, _⟩ :=
    theorem_1_1_semigroup_inter (ZMod 5) 2 (by decide)
  exact ⟨⟨R1, t1, hll1, ht1, hc1⟩, ⟨R2, t2, hll2, ht2, hc2⟩, ⟨R3, t3, hll3, ht3, hc3⟩⟩

/-- Non-degenerate witness for Theorems 1.1(4) and 1.2(2) on the `2`-linear Kruskal operator over
`ℚ` with `n = 3` and `r = 4`: `12 ≤ mapCost` alongside the upper-bound padded realization. -/
theorem nonvacuity_kruskal_2_3_4 :
    12 ≤ mapCost (kruskalMap ℚ 2 3 4 (by decide) (by decide) (by decide)) ∧
    ∃ (P : PaddedRealization (kruskalMap ℚ 2 3 4 (by decide) (by decide) (by decide)))
      (t : BinTree (P.real.attach 0).V),
      (P.real.attach 0).IsLoopless ∧ (P.real.attach 0).IsExecTree t := by
  refine ⟨?_, ?_⟩
  · simpa using theorem_1_2_kruskal ℚ (ℓ := 2) (n := 3) (r := 4)
      (by decide) (by decide) (by decide)
  · obtain ⟨C, _, hC⟩ := theorem_1_1_kruskal ℚ (ℓ := 2) (by decide) (ε := 1) one_pos
    obtain ⟨P, t, hll, ht, _, _, _⟩ := hC 3 4 (by decide) (by decide)
    exact ⟨P, t, hll, ht⟩

/-- Non-degenerate witness for Theorem 1.1(1) on `2 × 2` matrix multiplication over `ℚ`. -/
theorem nonvacuity_rectMatMul_Q :
    ∃ (P : PaddedRealization (matMulMap ℚ 2 2 2 (by decide) (by decide) (by decide)))
      (t : BinTree (P.real.attach 0).V),
      (P.real.attach 0).IsLoopless ∧ (P.real.attach 0).IsExecTree t := by
  obtain ⟨C, _, hC⟩ := theorem_1_1_rectMatMul ℚ (h := 1) (ε := 1) one_pos one_pos
  obtain ⟨P, t, hll, ht, _, _, _⟩ := hC 2 (by decide)
  have hfl : Nat.floor (((2 : ℕ) : ℝ) ^ (1 : ℝ)) = 2 := by simp
  have hcast : ∀ m : ℕ, m = Nat.floor (((2 : ℕ) : ℝ) ^ (1 : ℝ)) → ∀ hm : 1 ≤ m,
      ∃ (P : PaddedRealization (matMulMap ℚ 2 m 2 (by decide) hm (by decide)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧ (P.real.attach 0).IsExecTree t := by
    rintro _ rfl _; exact ⟨P, t, hll, ht⟩
  exact hcast 2 hfl.symm (by decide)

end Papers.toc_v018a016
