module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Colucci, Stan van der Linde, Frank
   Phillipson, "Power network optimization: a quantum approach", arXiv:2212.01625 (v1),
   https://arxiv.org/abs/2212.01625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01625.ElectricitySharing
import Mathlib.Tactic

/-!
# QUBO Formulation of Graph Partitioning with Electricity Sharing

This module formalizes the QUBO penalty terms, degree-reduction penalty, sharing balancing
constant and penalty, full QUBO Hamiltonian, and exact binary variable count for graph
partitioning with electricity sharing (Section 4.2, Eqs. (24)–(33), lines 302–343) from
Colucci, van der Linde, and Phillipson (`arXiv:2212.01625v1`,
`main_v1.tex`).

## Main declarations

* `auxDegreeReductionPenalty`, `canonicalAuxA`, `canonicalAuxY`, `canonicalAuxZ`,
  `one_le_auxDegreeReductionPenalty_of_ne`: Eq. (32) auxiliary degree-reduction penalty
  $P_{\mathrm{aux}}$, canonical binary auxiliary assignments, and unit gap on violation.
* `sharingBalanceConstant`, `sharingBalancePenaltyTerm`, `sharingBalancePenalty`,
  `clusterExcess_add_linearizedFlow_le_zero_iff_exists_le_quarter`,
  `isBalancedWithSharing_iff_exists_canonical_penalty_le_quarter`: balancing constant $c$ with
  sharing, consistently scaled balancing penalty, and $\frac{1}{4}$-threshold equivalence.
* `sharingBalancePenaltyTermPrinted`, `sharingBalancePenaltyPrinted`,
  `exists_printed_sharingBalancePenalty_le_quarter_of_infeasible`: literally printed Eq. (31)
  variant and explicit 2-vertex counterexample.
* `quboHamiltonianWithSharing`, `quboHamiltonianWithSharingPrinted`,
  `quboHamiltonianWithSharing_canonical_of_isOneHot`, `sharing_qubo_var_card`: Eq. (33) QUBO
  Hamiltonian with sharing and exact variable count $P(|V| + K + |E|) + 3|E|P(P - 1)$.

## Source correspondence

* Section 4.2, Eqs. (24)–(30), (32): `auxDegreeReductionPenalty`, `canonicalAuxA`,
  `canonicalAuxY`, `canonicalAuxZ`, `one_le_auxDegreeReductionPenalty_of_ne`.
* Section 4.2, Eq. (31) & line 322: `sharingBalanceConstant`, `sharingBalancePenalty`,
  `clusterExcess_add_linearizedFlow_le_zero_iff_exists_le_quarter`,
  `isBalancedWithSharing_iff_exists_canonical_penalty_le_quarter`,
  `sharingBalancePenaltyPrinted`, `exists_printed_sharingBalancePenalty_le_quarter_of_infeasible`.
* Section 4.2, Eq. (33) & lines 337–343: `quboHamiltonianWithSharing`,
  `quboHamiltonianWithSharingPrinted`, `sharing_qubo_var_card`.

## Formalization Notes

* Eq. (31) (lines 318–322) omits $+\sum_{q \ne p} G(\bm{y}, \bm{z}; q, p)$ from the scaling
  factor $\frac{2^K - 1/2}{c}$ and writes $G(\bm{y}, \bm{z}; q, p)$ in place of
  $G(\bm{y}, \bm{z}; p, q)$; `exists_printed_sharingBalancePenalty_le_quarter_of_infeasible` gives
  an infeasible 2-vertex witness with $E_0 = 1 > 0$ and printed penalty $(\frac{9}{26})^2 \le
  \frac{1}{4}$.
* Lines 341–342 print $|\mathcal{P}| = P^2 - 1$ instead of $P(P - 1)$ (`sharing_qubo_var_card`,
  `sharing_qubo_var_card_ne_printed`).
-/

public noncomputable section

namespace Papers.arxiv_2212_01625

open Optimization Optimization.Qubo PaperLib.UnitCommitment

/-! ### 1. Auxiliary degree-reduction penalty (Eq. (32)) -/

/-- Auxiliary degree-reduction penalty $P_{\mathrm{aux}}(\bm{v},\bm{f},\bm{y},\bm{z},\bm{a})$
from Section 4.2, Eq. (32). -/
def auxDegreeReductionPenalty {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ)
    (y z a : Sym2 V → Fin P → Fin P → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, ∑ pq ∈ offDiagPartitionPairs P,
    (degReductionPenalty (v (edgeMin e) pq.1) (v (edgeMax e) pq.2) (a e pq.1 pq.2) +
      degReductionPenalty (f e pq.1) (a e pq.1 pq.2) (y e pq.1 pq.2) +
      degReductionPenalty (f e pq.1) (a e pq.2 pq.1) (z e pq.1 pq.2))

theorem auxDegreeReductionPenalty_def {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ)
    (y z a : Sym2 V → Fin P → Fin P → ℝ) :
    auxDegreeReductionPenalty G v f y z a =
      ∑ e ∈ G.edgeFinset, ∑ pq ∈ offDiagPartitionPairs P,
        (degReductionPenalty (v (edgeMin e) pq.1) (v (edgeMax e) pq.2) (a e pq.1 pq.2) +
          degReductionPenalty (f e pq.1) (a e pq.1 pq.2) (y e pq.1 pq.2) +
          degReductionPenalty (f e pq.1) (a e pq.2 pq.1) (z e pq.1 pq.2)) := by rfl

private lemma auxTriple_nonneg {V : Type*} [LinearOrder V] {P : ℕ}
    {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ} {y z a : Sym2 V → Fin P → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hf : ∀ e p, IsBinary (f e p))
    (hy : ∀ e p q, IsBinary (y e p q)) (hz : ∀ e p q, IsBinary (z e p q))
    (ha : ∀ e p q, IsBinary (a e p q)) (e : Sym2 V) (pq : Fin P × Fin P) :
    0 ≤ degReductionPenalty (v (edgeMin e) pq.1) (v (edgeMax e) pq.2) (a e pq.1 pq.2) +
      degReductionPenalty (f e pq.1) (a e pq.1 pq.2) (y e pq.1 pq.2) +
      degReductionPenalty (f e pq.1) (a e pq.2 pq.1) (z e pq.1 pq.2) := by
  have hvb := (isBinaryAssignment_iff v).mp hv
  linarith [degReductionPenalty_nonneg (hvb (edgeMin e) pq.1) (hvb (edgeMax e) pq.2)
      (ha e pq.1 pq.2),
    degReductionPenalty_nonneg (hf e pq.1) (ha e pq.1 pq.2) (hy e pq.1 pq.2),
    degReductionPenalty_nonneg (hf e pq.1) (ha e pq.2 pq.1) (hz e pq.1 pq.2)]

/-- On binary variables $\bm{v}, \bm{f}, \bm{y}, \bm{z}, \bm{a}$,
`auxDegreeReductionPenalty G v f y z a` is nonnegative. -/
theorem auxDegreeReductionPenalty_nonneg {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    {y z a : Sym2 V → Fin P → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hf : ∀ e p, IsBinary (f e p)) (hy : ∀ e p q, IsBinary (y e p q))
    (hz : ∀ e p q, IsBinary (z e p q)) (ha : ∀ e p q, IsBinary (a e p q)) :
    0 ≤ auxDegreeReductionPenalty G v f y z a := by
  rw [auxDegreeReductionPenalty_def]
  exact Finset.sum_nonneg fun e _ ↦
    Finset.sum_nonneg fun pq _ ↦ auxTriple_nonneg hv hf hy hz ha e pq

/-- On binary variables $\bm{v}, \bm{f}, \bm{y}, \bm{z}, \bm{a}$, `auxDegreeReductionPenalty`
vanishes iff every auxiliary product identity holds on $e \in E$ and $(p, q) \in \mathcal{P}$. -/
theorem auxDegreeReductionPenalty_eq_zero_iff {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    {y z a : Sym2 V → Fin P → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hf : ∀ e p, IsBinary (f e p)) (hy : ∀ e p q, IsBinary (y e p q))
    (hz : ∀ e p q, IsBinary (z e p q)) (ha : ∀ e p q, IsBinary (a e p q)) :
    auxDegreeReductionPenalty G v f y z a = 0 ↔
      ∀ e ∈ G.edgeFinset, ∀ p q : Fin P, p ≠ q →
        v (edgeMin e) p * v (edgeMax e) q = a e p q ∧
          f e p * a e p q = y e p q ∧ f e p * a e q p = z e p q := by
  have hvb := (isBinaryAssignment_iff v).mp hv
  rw [auxDegreeReductionPenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
    Finset.sum_nonneg fun pq _ ↦ auxTriple_nonneg hv hf hy hz ha e pq]
  constructor
  · intro hzero e he p q hpq
    have hsum := hzero e he
    rw [Finset.sum_eq_zero_iff_of_nonneg fun pq _ ↦ auxTriple_nonneg hv hf hy hz ha e pq] at hsum
    have hterm := hsum (p, q) ((mem_offDiagPartitionPairs_iff (p, q)).mpr hpq)
    have h1 := degReductionPenalty_nonneg (hvb (edgeMin e) p) (hvb (edgeMax e) q) (ha e p q)
    have h2 := degReductionPenalty_nonneg (hf e p) (ha e p q) (hy e p q)
    have h3 := degReductionPenalty_nonneg (hf e p) (ha e q p) (hz e p q)
    exact ⟨(degReductionPenalty_eq_zero_iff (hvb (edgeMin e) p) (hvb (edgeMax e) q)
        (ha e p q)).mp (by linarith),
      (degReductionPenalty_eq_zero_iff (hf e p) (ha e p q) (hy e p q)).mp (by linarith),
      (degReductionPenalty_eq_zero_iff (hf e p) (ha e q p) (hz e p q)).mp (by linarith)⟩
  · intro haux e he
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rcases haux e he pq.1 pq.2 ((mem_offDiagPartitionPairs_iff pq).mp hpq) with ⟨ha', hy', hz'⟩
    rw [(degReductionPenalty_eq_zero_iff (hvb (edgeMin e) pq.1) (hvb (edgeMax e) pq.2)
        (ha e pq.1 pq.2)).mpr ha',
      (degReductionPenalty_eq_zero_iff (hf e pq.1) (ha e pq.1 pq.2) (hy e pq.1 pq.2)).mpr hy',
      (degReductionPenalty_eq_zero_iff (hf e pq.1) (ha e pq.2 pq.1) (hz e pq.1 pq.2)).mpr hz']
    ring

/-- Whenever `auxDegreeReductionPenalty G v f y z a = 0` on binary variables, `partitionFlow`
coincides with `linearizedFlow`. -/
theorem partitionFlow_eq_linearizedFlow_of_auxDegreeReductionPenalty_eq_zero
    {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (wE : Sym2 V → ℝ) {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    {y z a : Sym2 V → Fin P → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hf : ∀ e p, IsBinary (f e p)) (hy : ∀ e p q, IsBinary (y e p q))
    (hz : ∀ e p q, IsBinary (z e p q)) (ha : ∀ e p q, IsBinary (a e p q))
    (haux : auxDegreeReductionPenalty G v f y z a = 0) (p q : Fin P) :
    partitionFlow G wE v f p q = linearizedFlow G wE y z p q :=
  partitionFlow_eq_linearizedFlow_of_aux_eq G wE
    ((auxDegreeReductionPenalty_eq_zero_iff G hv hf hy hz ha).mp haux) p q

/-- On binary variables, if any auxiliary degree-reduction constraint at $(e \in E, p \ne q)$
fails, then `1 ≤ auxDegreeReductionPenalty G v f y z a`. -/
theorem one_le_auxDegreeReductionPenalty_of_ne {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    {y z a : Sym2 V → Fin P → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hf : ∀ e p, IsBinary (f e p)) (hy : ∀ e p q, IsBinary (y e p q))
    (hz : ∀ e p q, IsBinary (z e p q)) (ha : ∀ e p q, IsBinary (a e p q))
    (hne : ¬ ∀ e ∈ G.edgeFinset, ∀ p q : Fin P, p ≠ q →
      v (edgeMin e) p * v (edgeMax e) q = a e p q ∧
        f e p * a e p q = y e p q ∧ f e p * a e q p = z e p q) :
    1 ≤ auxDegreeReductionPenalty G v f y z a := by
  have hvb := (isBinaryAssignment_iff v).mp hv
  push Not at hne
  rcases hne with ⟨e₀, he₀, p₀, q₀, hpq, hfail⟩
  have h1 := degReductionPenalty_nonneg (hvb (edgeMin e₀) p₀) (hvb (edgeMax e₀) q₀) (ha e₀ p₀ q₀)
  have h2 := degReductionPenalty_nonneg (hf e₀ p₀) (ha e₀ p₀ q₀) (hy e₀ p₀ q₀)
  have h3 := degReductionPenalty_nonneg (hf e₀ p₀) (ha e₀ q₀ p₀) (hz e₀ p₀ q₀)
  have hterm :
      1 ≤ degReductionPenalty (v (edgeMin e₀) p₀) (v (edgeMax e₀) q₀) (a e₀ p₀ q₀) +
        degReductionPenalty (f e₀ p₀) (a e₀ p₀ q₀) (y e₀ p₀ q₀) +
        degReductionPenalty (f e₀ p₀) (a e₀ q₀ p₀) (z e₀ p₀ q₀) := by
    by_cases ha_eq : v (edgeMin e₀) p₀ * v (edgeMax e₀) q₀ = a e₀ p₀ q₀
    · by_cases hy_eq : f e₀ p₀ * a e₀ p₀ q₀ = y e₀ p₀ q₀
      · have hz1 := one_le_degReductionPenalty_of_ne (hf e₀ p₀) (ha e₀ q₀ p₀) (hz e₀ p₀ q₀)
          (fun h ↦ hfail ha_eq hy_eq h)
        linarith
      · have hy1 := one_le_degReductionPenalty_of_ne (hf e₀ p₀) (ha e₀ p₀ q₀) (hy e₀ p₀ q₀) hy_eq
        linarith
    · have ha1 := one_le_degReductionPenalty_of_ne (hvb (edgeMin e₀) p₀) (hvb (edgeMax e₀) q₀)
        (ha e₀ p₀ q₀) ha_eq
      linarith
  have hinner := Finset.single_le_sum (fun pq _ ↦ auxTriple_nonneg hv hf hy hz ha e₀ pq)
    ((mem_offDiagPartitionPairs_iff (p₀, q₀)).mpr hpq)
  have houter := Finset.single_le_sum (fun e _ ↦
    Finset.sum_nonneg (s := offDiagPartitionPairs P) fun pq _ ↦
      auxTriple_nonneg hv hf hy hz ha e pq) he₀
  rw [auxDegreeReductionPenalty_def]
  linarith

/-- Canonical auxiliary product variable $a_{nmpq} = v_{np} v_{mq}$ from Eq. (24). -/
def canonicalAuxA {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (e : Sym2 V) (p q : Fin P) : ℝ :=
  v (edgeMin e) p * v (edgeMax e) q

theorem canonicalAuxA_def {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (e : Sym2 V) (p q : Fin P) :
    canonicalAuxA v e p q = v (edgeMin e) p * v (edgeMax e) q := by rfl

/-- Canonical auxiliary product variable $y_{nmpq} = f_{nmp} a_{nmpq}$ from Eq. (25). -/
def canonicalAuxY {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) (e : Sym2 V) (p q : Fin P) : ℝ :=
  f e p * canonicalAuxA v e p q

theorem canonicalAuxY_def {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) (e : Sym2 V) (p q : Fin P) :
    canonicalAuxY v f e p q = f e p * canonicalAuxA v e p q := by rfl

/-- Canonical auxiliary product variable $z_{nmpq} = f_{nmp} a_{nmqp}$ from Eq. (26). -/
def canonicalAuxZ {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) (e : Sym2 V) (p q : Fin P) : ℝ :=
  f e p * canonicalAuxA v e q p

theorem canonicalAuxZ_def {V : Type*} [LinearOrder V] {P : ℕ}
    (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) (e : Sym2 V) (p q : Fin P) :
    canonicalAuxZ v f e p q = f e p * canonicalAuxA v e q p := by rfl

/-- `canonicalAuxA v e p q` is binary whenever $\bm{v}$ is binary. -/
theorem isBinary_canonicalAuxA {V : Type*} [LinearOrder V] {P : ℕ}
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (e : Sym2 V) (p q : Fin P) :
    IsBinary (canonicalAuxA v e p q) := by
  have hvb := (isBinaryAssignment_iff v).mp hv
  rw [canonicalAuxA_def]
  exact (hvb (edgeMin e) p).mul (hvb (edgeMax e) q)

/-- `canonicalAuxY v f e p q` is binary whenever $\bm{v}$ and $\bm{f}$ are binary. -/
theorem isBinary_canonicalAuxY {V : Type*} [LinearOrder V] {P : ℕ}
    {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hf : ∀ e p, IsBinary (f e p)) (e : Sym2 V) (p q : Fin P) :
    IsBinary (canonicalAuxY v f e p q) := by
  rw [canonicalAuxY_def]
  exact (hf e p).mul (isBinary_canonicalAuxA hv e p q)

/-- `canonicalAuxZ v f e p q` is binary whenever $\bm{v}$ and $\bm{f}$ are binary. -/
theorem isBinary_canonicalAuxZ {V : Type*} [LinearOrder V] {P : ℕ}
    {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hf : ∀ e p, IsBinary (f e p)) (e : Sym2 V) (p q : Fin P) :
    IsBinary (canonicalAuxZ v f e p q) := by
  rw [canonicalAuxZ_def]
  exact (hf e p).mul (isBinary_canonicalAuxA hv e q p)

/-- `auxDegreeReductionPenalty` vanishes on the canonical auxiliary assignments. -/
theorem auxDegreeReductionPenalty_canonical {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → Fin P → ℝ} {f : Sym2 V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hf : ∀ e p, IsBinary (f e p)) :
    auxDegreeReductionPenalty G v f
      (canonicalAuxY v f) (canonicalAuxZ v f) (canonicalAuxA v) = 0 := by
  rw [auxDegreeReductionPenalty_eq_zero_iff G hv hf (isBinary_canonicalAuxY hv hf)
    (isBinary_canonicalAuxZ hv hf) (isBinary_canonicalAuxA hv)]
  exact fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩

/-- `linearizedFlow` on `canonicalAuxY` and `canonicalAuxZ` equals `partitionFlow`. -/
@[simp]
theorem linearizedFlow_canonical {V : Type*} [Fintype V] [LinearOrder V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (wE : Sym2 V → ℝ)
    (v : V → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ) (p q : Fin P) :
    linearizedFlow G wE (canonicalAuxY v f) (canonicalAuxZ v f) p q =
      partitionFlow G wE v f p q :=
  (partitionFlow_eq_linearizedFlow_of_aux_eq G wE (fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) p q).symm

/-! ### 2. Balancing constant and penalty with electricity sharing (Eq. (31)) -/

/-- The balancing lower-bound constant with electricity sharing from Section 4.2 (line 322):
$c = \frac{1}{2} \sum_{n \in V} (|w_n - k| - w_n + k) + \sum_{\{n,m\} \in E} w_{n,m}$. -/
def sharingBalanceConstant {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : V, (|w n - k| - w n + k) + ∑ e ∈ G.edgeFinset, wE e

theorem sharingBalanceConstant_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ) :
    sharingBalanceConstant G w wE k =
      (1 / 2 : ℝ) * ∑ n : V, (|w n - k| - w n + k) + ∑ e ∈ G.edgeFinset, wE e := by rfl

/-- Expresses `sharingBalanceConstant` in terms of `-balanceLowerBound w k` and total edge
weight. -/
theorem sharingBalanceConstant_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ) :
    sharingBalanceConstant G w wE k = -balanceLowerBound w k + ∑ e ∈ G.edgeFinset, wE e := by
  rw [sharingBalanceConstant_def, balanceLowerBound_def]
  have hsum : (1 / 2 : ℝ) * ∑ n : V, (|w n - k| - w n + k) =
      -((1 / 2 : ℝ) * ∑ n : V, (w n - k - |w n - k|)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum]

/-- When all edge weights $w_E(e)$ on $E$ are nonnegative, `sharingBalanceConstant G w wE k ≥ 0`. -/
theorem sharingBalanceConstant_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) {wE : Sym2 V → ℝ} (hwE : ∀ e ∈ G.edgeFinset, 0 ≤ wE e)
    (k : ℝ) :
    0 ≤ sharingBalanceConstant G w wE k := by
  rw [sharingBalanceConstant_eq]
  linarith [balanceLowerBound_le_zero w k, Finset.sum_nonneg hwE]

/-- When all edge weights on $E$ are nonnegative and some $n \in V$ satisfies $w_n < k$,
`0 < sharingBalanceConstant G w wE k`. -/
theorem sharingBalanceConstant_pos_of_exists_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} {wE : Sym2 V → ℝ}
    (hwE : ∀ e ∈ G.edgeFinset, 0 ≤ wE e) {k : ℝ} (h : ∃ n : V, w n < k) :
    0 < sharingBalanceConstant G w wE k := by
  rw [sharingBalanceConstant_eq]
  linarith [balanceLowerBound_lt_zero_of_exists_lt h, Finset.sum_nonneg hwE]

/-- For binary one-hot $\bm{v}$, binary $\bm{f}$, and $w_E \ge 0$, the outgoing flow from cluster
$p$ is at least $-\sum_{e \in E} w_E(e)$. -/
theorem neg_sum_edgeWeight_le_sum_partitionFlow {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {wE : Sym2 V → ℝ}
    (hwE : ∀ e ∈ G.edgeFinset, 0 ≤ wE e) {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v)
    (hoh : IsOneHot v) {f : Sym2 V → Fin P → ℝ} (hf : ∀ e p, IsBinary (f e p)) (p : Fin P) :
    -(∑ e ∈ G.edgeFinset, wE e) ≤ ∑ q ∈ Finset.univ.erase p, partitionFlow G wE v f p q := by
  simp_rw [partitionFlow_def]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have hsum_e :
      ∑ q ∈ Finset.univ.erase p, wE e * (f e p - f e q) * edgeCrossClusterWeight v p q e =
        wE e * ∑ q ∈ Finset.univ.erase p, (f e p - f e q) * edgeCrossClusterWeight v p q e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum_e]
  have h1 : -(∑ q ∈ Finset.univ.erase p, edgeCrossClusterWeight v p q e) ≤
      ∑ q ∈ Finset.univ.erase p, (f e p - f e q) * edgeCrossClusterWeight v p q e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    nlinarith [(hf e p).nonneg, (hf e q).le_one, edgeCrossClusterWeight_nonneg hv p q e]
  have hlb_e : -1 ≤ ∑ q ∈ Finset.univ.erase p, (f e p - f e q) * edgeCrossClusterWeight v p q e :=
    by linarith [hv.sum_erase_edgeCrossClusterWeight_le_one hoh p e]
  nlinarith [hwE e he]

/-- Lower bound for cluster excess plus inter-partition flow via `-sharingBalanceConstant`. -/
theorem neg_sharingBalanceConstant_le_clusterExcess_add_flow {V : Type*} [Fintype V] {P : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {wE : Sym2 V → ℝ}
    (hwE : ∀ e ∈ G.edgeFinset, 0 ≤ wE e) (k : ℝ) {v : V → Fin P → ℝ}
    (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    {f : Sym2 V → Fin P → ℝ} (hf : ∀ e p, IsBinary (f e p)) (p : Fin P) :
    -sharingBalanceConstant G w wE k ≤
      clusterExcess w k v p + ∑ q ∈ Finset.univ.erase p, partitionFlow G wE v f p q := by
  rw [sharingBalanceConstant_eq]
  linarith [balanceLowerBound_le_clusterExcess w k hv p,
    neg_sum_edgeWeight_le_sum_partitionFlow G hwE hv hoh hf p]

/-- Consistently scaled per-cluster balancing penalty term with electricity sharing for cluster
$p \in \mathrm{Fin}\,P$ and $K$-bit slack vector $\bm{x}$. -/
def sharingBalancePenaltyTerm {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (p : Fin P)
    (x : Fin K → ℝ) : ℝ :=
  (ineqScale 0 (-sharingBalanceConstant G w wE k) K *
      (sharingBalanceConstant G w wE k + clusterExcess w k v p +
        ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z p q) -
    binaryAncillaVal x) ^ 2

theorem sharingBalancePenaltyTerm_def {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (p : Fin P)
    (x : Fin K → ℝ) :
    sharingBalancePenaltyTerm G w wE k v y z p x =
      (ineqScale 0 (-sharingBalanceConstant G w wE k) K *
          (sharingBalanceConstant G w wE k + clusterExcess w k v p +
            ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z p q) -
        binaryAncillaVal x) ^ 2 := by rfl

/-- Total consistently scaled balancing penalty $P_{\mathrm{bc}}(\bm{v}, \bm{x}, \bm{y}, \bm{z})$
with electricity sharing. -/
def sharingBalancePenalty {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (x : Fin K → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, sharingBalancePenaltyTerm G w wE k v y z p (fun a ↦ x a p)

theorem sharingBalancePenalty_def {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    sharingBalancePenalty G w wE k v y z x =
      ∑ p : Fin P, sharingBalancePenaltyTerm G w wE k v y z p (fun a ↦ x a p) := by rfl

/-- The total sharing balancing penalty `sharingBalancePenalty` is always nonnegative. -/
theorem sharingBalancePenalty_nonneg {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    0 ≤ sharingBalancePenalty G w wE k v y z x := by
  rw [sharingBalancePenalty_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_nat_lt_two_pow_binaryAncillaVal :
    ∀ {K : ℕ} {z : Fin K → ℝ},
      IsBinaryVec z → ∃ m : ℕ, m < 2 ^ K ∧ binaryAncillaVal z = (m : ℝ)
  | 0, _, _ => ⟨0, by simp, by simp⟩
  | K + 1, z, hz => by
      have hsplit : binaryAncillaVal z =
          binaryAncillaVal (fun i : Fin K ↦ z i.castSucc) + (2 : ℝ) ^ K * z (Fin.last K) := by
        simp [Fin.sum_univ_castSucc]
      rcases exists_nat_lt_two_pow_binaryAncillaVal
        ((isBinaryVec_iff _).mpr fun i ↦ (isBinaryVec_iff z).mp hz i.castSucc) with
        ⟨m₀, hm₀, hsum₀⟩
      rw [hsplit, hsum₀]
      rcases (isBinaryVec_iff z).mp hz (Fin.last K) with h0 | h1
      · exact ⟨m₀, lt_of_lt_of_le hm₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)),
          by rw [h0]; ring⟩
      · exact ⟨m₀ + 2 ^ K, by rw [Nat.pow_succ]; omega, by rw [h1]; push_cast; ring⟩

/-- Single-cluster $\frac{1}{4}$-threshold equivalence for the sharing balancing penalty. -/
theorem clusterExcess_add_linearizedFlow_le_zero_iff_exists_le_quarter
    {V : Type*} [Fintype V] {P K : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (wE : Sym2 V → ℝ) (k : ℝ) (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ)
    (p : Fin P) (hc : 0 < sharingBalanceConstant G w wE k)
    (hlb : -sharingBalanceConstant G w wE k ≤
      clusterExcess w k v p + ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z p q) :
    clusterExcess w k v p + ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z p q ≤ 0 ↔
      ∃ x_p : Fin K → ℝ, IsBinaryVec x_p ∧
        sharingBalancePenaltyTerm G w wE k v y z p x_p ≤ 1 / 4 := by
  set c := sharingBalanceConstant G w wE k
  set E := clusterExcess w k v p + ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z p q
  have hnegc : -c < 0 := neg_lt_zero.mpr hc
  have hα_pos : 0 < ineqScale 0 (-c) K := ineqScale_pos hnegc K
  have hmul : ineqScale 0 (-c) K * (0 - (-c)) = (2 : ℝ) ^ K - 1 / 2 := ineqScale_mul_sub hnegc K
  have hce : c + E = E - (-c) := by ring
  have hnonneg : 0 ≤ ineqScale 0 (-c) K * (c + E) :=
    mul_nonneg (le_of_lt hα_pos) (by linarith)
  have hbounds : E ≤ 0 ↔ -1 / 2 ≤ ineqScale 0 (-c) K * (c + E) ∧
      ineqScale 0 (-c) K * (c + E) ≤ (2 : ℝ) ^ K - 1 / 2 := by
    constructor
    · intro hle
      refine ⟨by linarith, ?_⟩
      rw [← hmul, hce]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle (-c)) (le_of_lt hα_pos)
    · rintro ⟨_, hub⟩
      rw [← hmul, hce] at hub
      linarith [le_of_mul_le_mul_left hub hα_pos]
  rw [hbounds, ← exists_nat_lt_two_pow_sq_sub_le_quarter K (ineqScale 0 (-c) K * (c + E))]
  constructor
  · rintro ⟨m, hm, hsq⟩
    rcases exists_isBinaryVec_binaryAncillaVal_eq_iff.mpr hm with ⟨x_p, hx_p, hsum⟩
    refine ⟨x_p, hx_p, ?_⟩
    rw [sharingBalancePenaltyTerm_def, hsum]
    dsimp only [c, E] at hsq
    simpa only [← add_assoc] using hsq
  · rintro ⟨x_p, hx_p, hpen⟩
    rcases exists_nat_lt_two_pow_binaryAncillaVal hx_p with ⟨m, hm, hsum⟩
    rw [sharingBalancePenaltyTerm_def, hsum] at hpen
    exact ⟨m, hm, by dsimp only [c, E]; simpa only [← add_assoc] using hpen⟩

/-- Global $\frac{1}{4}$-threshold equivalence on canonical auxiliary variables: for binary one-hot
$\bm{v}$, binary $\bm{f}$, $w_E \ge 0$, and $c > 0$, `IsBalancedWithSharing` holds iff there
exists binary $\bm{x} \in \{0, 1\}^{K \times P}$ with every `sharingBalancePenaltyTerm ≤ 1 / 4`. -/
theorem isBalancedWithSharing_iff_exists_canonical_penalty_le_quarter
    {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (hc : 0 < sharingBalanceConstant G w wE k) (hwE : ∀ e ∈ G.edgeFinset, 0 ≤ wE e)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    {f : Sym2 V → Fin P → ℝ} (hf : ∀ e p, IsBinary (f e p)) :
    IsBalancedWithSharing w k (partitionFlow G wE · f) v ↔
      ∃ x : Fin K → Fin P → ℝ, (∀ a p, IsBinary (x a p)) ∧
        ∀ p : Fin P, sharingBalancePenaltyTerm G w wE k v
          (canonicalAuxY v f) (canonicalAuxZ v f) p (fun a ↦ x a p) ≤ 1 / 4 := by
  classical
  rw [isBalancedWithSharing_iff]
  have hsingle : ∀ p : Fin P, clusterExcessWithSharing w k (partitionFlow G wE · f) v p ≤ 0 ↔
      ∃ x_p : Fin K → ℝ, IsBinaryVec x_p ∧ sharingBalancePenaltyTerm G w wE k v
        (canonicalAuxY v f) (canonicalAuxZ v f) p x_p ≤ 1 / 4 := by
    intro p
    rw [clusterExcessWithSharing_of_skew w k (partitionFlow G wE · f) v
      (isSkewSymmetricFlow_partitionFlow G wE v f) p]
    have hflow : ∑ q ∈ Finset.univ.erase p,
        linearizedFlow G wE (canonicalAuxY v f) (canonicalAuxZ v f) p q =
        ∑ q ∈ Finset.univ.erase p, partitionFlow G wE v f p q :=
      Finset.sum_congr rfl fun q _ ↦ linearizedFlow_canonical G wE v f p q
    rw [← hflow]
    have hlb := neg_sharingBalanceConstant_le_clusterExcess_add_flow G w hwE k hv hoh hf p
    rw [← hflow] at hlb
    exact clusterExcess_add_linearizedFlow_le_zero_iff_exists_le_quarter
      G w wE k v (canonicalAuxY v f) (canonicalAuxZ v f) p hc hlb
  constructor
  · intro hbal
    have hchoice := fun p ↦ (hsingle p).mp (hbal p)
    exact ⟨fun a p ↦ (hchoice p).choose a,
      fun a p ↦ (isBinaryVec_iff _).mp (hchoice p).choose_spec.1 a,
      fun p ↦ (hchoice p).choose_spec.2⟩
  · rintro ⟨x, hx, hterm⟩ p
    exact (hsingle p).mpr ⟨fun a ↦ x a p, (isBinaryVec_iff _).mpr (fun a ↦ hx a p), hterm p⟩

/-! ### 3. Printed Eq. (31) variant and infeasible penalty counterexample -/

/-- Literally printed Eq. (31) per-cluster balancing penalty term in `main_v1.tex` (lines 318–320),
in which $\frac{2^K - 1/2}{c}$ only scales $c + \sum_{n=1}^N v_{n,p}(w_n - k)$ and omits the
inter-cluster flow sum $\sum_{q \ne p} G(\bm{y}, \bm{z}; q, p)$. -/
def sharingBalancePenaltyTermPrinted {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (p : Fin P)
    (x : Fin K → ℝ) : ℝ :=
  (ineqScale 0 (-sharingBalanceConstant G w wE k) K *
      (sharingBalanceConstant G w wE k + clusterExcess w k v p) +
    ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z q p -
    binaryAncillaVal x) ^ 2

theorem sharingBalancePenaltyTermPrinted_def {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (p : Fin P)
    (x : Fin K → ℝ) :
    sharingBalancePenaltyTermPrinted G w wE k v y z p x =
      (ineqScale 0 (-sharingBalanceConstant G w wE k) K *
          (sharingBalanceConstant G w wE k + clusterExcess w k v p) +
        ∑ q ∈ Finset.univ.erase p, linearizedFlow G wE y z q p -
        binaryAncillaVal x) ^ 2 := by rfl

/-- Total literally printed Eq. (31) balancing penalty summed over all clusters
$p \in \mathrm{Fin}\,P$. -/
def sharingBalancePenaltyPrinted {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (x : Fin K → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, sharingBalancePenaltyTermPrinted G w wE k v y z p (fun a ↦ x a p)

theorem sharingBalancePenaltyPrinted_def {V : Type*} [Fintype V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ) (k : ℝ)
    (v : V → Fin P → ℝ) (y z : Sym2 V → Fin P → Fin P → ℝ) (x : Fin K → Fin P → ℝ) :
    sharingBalancePenaltyPrinted G w wE k v y z x =
      ∑ p : Fin P, sharingBalancePenaltyTermPrinted G w wE k v y z p (fun a ↦ x a p) := by rfl

/-- Counterexample showing that the literally printed parenthesization of Eq. (31) can assign
penalty at most $\frac{1}{4}$ to an infeasible assignment: on $K_2$ with $w = (0, 6)$, $w_E = 7$,
$k = 6$, $K = 4$, $v = \mathrm{assignmentOfPartition}(\mathrm{id})$, and
$f_{e,p} = \mathbf{1}_{p = 1}$, the canonical auxiliary variables give $P_{\mathrm{aux}} = 0$,
$c = 13 > 0$, cluster $0$ violates balance with $E_0 = 1 > 0$, and
`¬ IsBalancedWithSharing w k (partitionFlow G wE · f) v`, yet $x_0 = \mathbf{1}$ yields printed
penalty $(\frac{9}{26})^2 \le \frac{1}{4}$ (and cluster $1$ simultaneously attains
$\frac{1}{4}$). -/
theorem exists_printed_sharingBalancePenalty_le_quarter_of_infeasible :
    ∃ (w : Fin 2 → ℝ) (wE : Sym2 (Fin 2) → ℝ) (k : ℝ)
      (v : Fin 2 → Fin 2 → ℝ) (f : Sym2 (Fin 2) → Fin 2 → ℝ)
      (y z a : Sym2 (Fin 2) → Fin 2 → Fin 2 → ℝ) (x : Fin 4 → Fin 2 → ℝ),
      (∀ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset, 0 ≤ wE e) ∧
      IsBinaryAssignment v ∧ IsOneHot v ∧
      (∀ e p, IsBinary (f e p)) ∧
      (∀ e p q, IsBinary (y e p q)) ∧
      (∀ e p q, IsBinary (z e p q)) ∧
      (∀ e p q, IsBinary (a e p q)) ∧
      (∀ b p, IsBinary (x b p)) ∧
      0 < sharingBalanceConstant (⊤ : SimpleGraph (Fin 2)) w wE k ∧
      auxDegreeReductionPenalty (⊤ : SimpleGraph (Fin 2)) v f y z a = 0 ∧
      0 < clusterExcess w k v 0 +
        ∑ q ∈ Finset.univ.erase 0, linearizedFlow (⊤ : SimpleGraph (Fin 2)) wE y z q 0 ∧
      ¬ IsBalancedWithSharing w k (partitionFlow (⊤ : SimpleGraph (Fin 2)) wE · f) v ∧
      sharingBalancePenaltyTermPrinted (⊤ : SimpleGraph (Fin 2)) w wE k v y z 0
        (fun b ↦ x b 0) = (9 / 26) ^ 2 ∧
      ∀ p : Fin 2, sharingBalancePenaltyTermPrinted (⊤ : SimpleGraph (Fin 2)) w wE k v y z p
        (fun b ↦ x b p) ≤ 1 / 4 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Fin 2 → ℝ := ![0, 6]
  let wE : Sym2 (Fin 2) → ℝ := fun _ ↦ 7
  let k : ℝ := 6
  let v : Fin 2 → Fin 2 → ℝ := assignmentOfPartition id
  let f : Sym2 (Fin 2) → Fin 2 → ℝ := fun _ p ↦ if p = 1 then 1 else 0
  let y := canonicalAuxY v f
  let z := canonicalAuxZ v f
  let a := canonicalAuxA v
  let x : Fin 4 → Fin 2 → ℝ := fun b p ↦ if p = 0 then 1 else binaryAncillaOfNat 4 8 b
  have hv : IsBinaryAssignment v := isBinaryAssignment_assignmentOfPartition id
  have hoh : IsOneHot v := isOneHot_assignmentOfPartition id
  have hf : ∀ e p, IsBinary (f e p) := fun _ p ↦ isBinary_ite (p = 1)
  have hx : ∀ b p, IsBinary (x b p) := fun b p ↦ by
    by_cases hp : p = 0 <;> simp only [x, hp, ↓reduceIte]
    · exact isBinary_one
    · exact (isBinaryVec_iff _).mp (isBinaryVec_binaryAncillaOfNat 4 8) b
  have hedge : G.edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, G, Finset.mem_singleton]
      fin_cases i <;> fin_cases j <;> simp [Sym2.eq_swap]
  have hc : sharingBalanceConstant G w wE k = 13 := by
    rw [sharingBalanceConstant_def, hedge, Fin.sum_univ_two, Finset.sum_singleton]
    dsimp [w, wE, k]; norm_num
  have hex0 : clusterExcess w k v 0 = -6 := by
    rw [clusterExcess_def, Fin.sum_univ_two]
    simp only [w, k, v, assignmentOfPartition_apply, id_eq]; norm_num
  have hex1 : clusterExcess w k v 1 = 0 := by
    rw [clusterExcess_def, Fin.sum_univ_two]
    simp only [w, k, v, assignmentOfPartition_apply, id_eq]; norm_num
  have hflow10 : partitionFlow G wE v f 1 0 = 7 := by
    rw [partitionFlow_def, hedge, Finset.sum_singleton, edgeCrossClusterWeight_mk]
    simp only [wE, f, v, assignmentOfPartition_apply, id_eq]; norm_num
  have hflow01 : partitionFlow G wE v f 0 1 = -7 := by rw [partitionFlow_swap, hflow10]
  have hlin10 : linearizedFlow G wE y z 1 0 = 7 := by
    dsimp [y, z]; rw [linearizedFlow_canonical, hflow10]
  have hlin01 : linearizedFlow G wE y z 0 1 = -7 := by
    dsimp [y, z]; rw [linearizedFlow_canonical, hflow01]
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hE0 :
      clusterExcess w k v 0 + ∑ q ∈ Finset.univ.erase 0, linearizedFlow G wE y z q 0 = 1 := by
    rw [herase0, Finset.sum_singleton, hex0, hlin10]; norm_num
  have hnot_bal : ¬ IsBalancedWithSharing w k (partitionFlow G wE · f) v := by
    intro hbal
    have h1 := (isBalancedWithSharing_iff w k (partitionFlow G wE · f) v).mp hbal 1
    rw [clusterExcessWithSharing_of_skew w k (partitionFlow G wE · f) v
      (isSkewSymmetricFlow_partitionFlow G wE v f) 1,
      herase1, Finset.sum_singleton, hex1, hflow10] at h1
    norm_num at h1
  have hanc0 : binaryAncillaVal (fun b ↦ x b 0) = 15 := by
    have hvec : (fun b : Fin 4 ↦ x b 0) = 1 := funext fun b ↦ by simp [x]
    rw [hvec, binaryAncillaVal_one]; norm_num
  have hanc1 : binaryAncillaVal (fun b ↦ x b 1) = 8 := by
    have hvec : (fun b : Fin 4 ↦ x b 1) = binaryAncillaOfNat 4 8 :=
      funext fun b ↦ by simp [x]
    rw [hvec, binaryAncillaVal_binaryAncillaOfNat (by norm_num : 8 < 2 ^ 4)]; norm_num
  have hterm0 : sharingBalancePenaltyTermPrinted G w wE k v y z 0
      (fun b ↦ x b 0) = (9 / 26) ^ 2 := by
    rw [sharingBalancePenaltyTermPrinted_def, hc, hex0, herase0, Finset.sum_singleton, hlin10,
      hanc0, ineqScale_def]
    norm_num
  have hterm1 : sharingBalancePenaltyTermPrinted G w wE k v y z 1
      (fun b ↦ x b 1) = 1 / 4 := by
    rw [sharingBalancePenaltyTermPrinted_def, hc, hex1, herase1, Finset.sum_singleton, hlin01,
      hanc1, ineqScale_def]
    norm_num
  refine ⟨w, wE, k, v, f, y, z, a, x, fun _ _ ↦ by norm_num [wE], hv, hoh, hf,
    isBinary_canonicalAuxY hv hf, isBinary_canonicalAuxZ hv hf, isBinary_canonicalAuxA hv,
    hx, by linarith, auxDegreeReductionPenalty_canonical G hv hf, by linarith, hnot_bal,
    hterm0, fun p ↦ ?_⟩
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · rw [hterm0]; norm_num
  · exact hterm1.le

/-! ### 4. Full QUBO Hamiltonians with electricity sharing and variable count (Eq. (33)) -/

/-- Full QUBO Hamiltonian with electricity sharing from Section 4.2, Eq. (33) using the consistently
scaled balancing penalty `sharingBalancePenalty`:
$H(\bm{v}) + \lambda_{\mathrm{oh}} P_{\mathrm{oh}}(\bm{v}) +
\lambda_{\mathrm{bc}} P_{\mathrm{bc}}(\bm{v}, \bm{x}, \bm{y}, \bm{z}; K) +
\lambda_{\mathrm{aux}} P_{\mathrm{aux}}(\bm{v}, \bm{f}, \bm{y}, \bm{z}, \bm{a})$. -/
def quboHamiltonianWithSharing {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ)
    (α β k lam_oh lam_bc lam_aux : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ)
    (y z a : Sym2 V → Fin P → Fin P → ℝ) : ℝ :=
  partitionObjective G α β v +
    lam_oh * oneHotPenalty v +
    lam_bc * sharingBalancePenalty G w wE k v y z x +
    lam_aux * auxDegreeReductionPenalty G v f y z a

theorem quboHamiltonianWithSharing_def {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ)
    (α β k lam_oh lam_bc lam_aux : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ)
    (y z a : Sym2 V → Fin P → Fin P → ℝ) :
    quboHamiltonianWithSharing G w wE α β k lam_oh lam_bc lam_aux v x f y z a =
      partitionObjective G α β v +
        lam_oh * oneHotPenalty v +
        lam_bc * sharingBalancePenalty G w wE k v y z x +
        lam_aux * auxDegreeReductionPenalty G v f y z a := by rfl

/-- Full QUBO Hamiltonian with electricity sharing using the literally printed Eq. (31)
balancing penalty `sharingBalancePenaltyPrinted`. -/
def quboHamiltonianWithSharingPrinted {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ)
    (α β k lam_oh lam_bc lam_aux : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ)
    (y z a : Sym2 V → Fin P → Fin P → ℝ) : ℝ :=
  partitionObjective G α β v +
    lam_oh * oneHotPenalty v +
    lam_bc * sharingBalancePenaltyPrinted G w wE k v y z x +
    lam_aux * auxDegreeReductionPenalty G v f y z a

theorem quboHamiltonianWithSharingPrinted_def {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ)
    (α β k lam_oh lam_bc lam_aux : ℝ)
    (v : V → Fin P → ℝ) (x : Fin K → Fin P → ℝ) (f : Sym2 V → Fin P → ℝ)
    (y z a : Sym2 V → Fin P → Fin P → ℝ) :
    quboHamiltonianWithSharingPrinted G w wE α β k lam_oh lam_bc lam_aux v x f y z a =
      partitionObjective G α β v +
        lam_oh * oneHotPenalty v +
        lam_bc * sharingBalancePenaltyPrinted G w wE k v y z x +
        lam_aux * auxDegreeReductionPenalty G v f y z a := by rfl

/-- On a binary one-hot assignment $\bm{v}$, binary flow controls $\bm{f}$, and canonical auxiliary
variables (`canonicalAuxY`, `canonicalAuxZ`, `canonicalAuxA`), both the one-hot penalty and the
auxiliary degree-reduction penalty vanish, and the sharing balancing penalty evaluates directly in
terms of `clusterExcessWithSharing`. -/
theorem quboHamiltonianWithSharing_canonical_of_isOneHot
    {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ)
    (α β k lam_oh lam_bc lam_aux : ℝ)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (x : Fin K → Fin P → ℝ)
    {f : Sym2 V → Fin P → ℝ} (hf : ∀ e p, IsBinary (f e p)) :
    quboHamiltonianWithSharing G w wE α β k lam_oh lam_bc lam_aux v x f
        (canonicalAuxY v f) (canonicalAuxZ v f) (canonicalAuxA v) =
      partitionObjective G α β v +
        lam_bc * ∑ p : Fin P,
          (ineqScale 0 (-sharingBalanceConstant G w wE k) K *
              (sharingBalanceConstant G w wE k +
                clusterExcessWithSharing w k (partitionFlow G wE · f) v p) -
            binaryAncillaVal (fun a ↦ x a p)) ^ 2 := by
  rw [quboHamiltonianWithSharing_def, (oneHotPenalty_eq_zero_iff v).mpr hoh,
    auxDegreeReductionPenalty_canonical G hv hf, sharingBalancePenalty_def]
  have hsum :
      (∑ p : Fin P, sharingBalancePenaltyTerm G w wE k v
          (canonicalAuxY v f) (canonicalAuxZ v f) p (fun a ↦ x a p)) =
        ∑ p : Fin P,
          (ineqScale 0 (-sharingBalanceConstant G w wE k) K *
              (sharingBalanceConstant G w wE k +
                clusterExcessWithSharing w k (partitionFlow G wE · f) v p) -
            binaryAncillaVal (fun a ↦ x a p)) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sharingBalancePenaltyTerm_def,
      clusterExcessWithSharing_of_skew w k (partitionFlow G wE · f) v
        (isSkewSymmetricFlow_partitionFlow G wE v f) p]
    have hflow :
        ∑ q ∈ Finset.univ.erase p,
          linearizedFlow G wE (canonicalAuxY v f) (canonicalAuxZ v f) p q =
          ∑ q ∈ Finset.univ.erase p, partitionFlow G wE v f p q :=
      Finset.sum_congr rfl fun q _ ↦ linearizedFlow_canonical G wE v f p q
    rw [hflow, add_assoc]
  rw [hsum]
  ring

/-- When $\alpha, \beta, \lambda_{\mathrm{oh}}, \lambda_{\mathrm{bc}}, \lambda_{\mathrm{aux}}$
are nonnegative, $\bm{v}$ is binary and one-hot, and $\bm{f}, \bm{y}, \bm{z}, \bm{a}$ are
binary, `quboHamiltonianWithSharing` is nonnegative. -/
theorem quboHamiltonianWithSharing_nonneg
    {V : Type*} [Fintype V] [LinearOrder V] {P K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (wE : Sym2 V → ℝ)
    {α β k lam_oh lam_bc lam_aux : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hoh_nonneg : 0 ≤ lam_oh)
    (hbc : 0 ≤ lam_bc) (haux_nonneg : 0 ≤ lam_aux)
    {v : V → Fin P → ℝ} (hv : IsBinaryAssignment v) (hoh : IsOneHot v)
    (x : Fin K → Fin P → ℝ) {f : Sym2 V → Fin P → ℝ} (hf : ∀ e p, IsBinary (f e p))
    {y z a : Sym2 V → Fin P → Fin P → ℝ}
    (hy : ∀ e p q, IsBinary (y e p q)) (hz : ∀ e p q, IsBinary (z e p q))
    (ha : ∀ e p q, IsBinary (a e p q)) :
    0 ≤ quboHamiltonianWithSharing G w wE α β k lam_oh lam_bc lam_aux v x f y z a := by
  rw [quboHamiltonianWithSharing_def]
  have h1 := partitionObjective_nonneg G hα hβ hv hoh
  have h2 := mul_nonneg hoh_nonneg (oneHotPenalty_nonneg v)
  have h3 := mul_nonneg hbc (sharingBalancePenalty_nonneg G w wE k v y z x)
  have h4 := mul_nonneg haux_nonneg (auxDegreeReductionPenalty_nonneg G hv hf hy hz ha)
  linarith

/-- Total binary variable count in the QUBO formulation with electricity sharing (Section 4.2,
lines 337–343): the combined decision and auxiliary space for $(\bm{v}, \bm{x}, \bm{f}, \bm{a},
\bm{y}, \bm{z})$ indexed over $E \times \mathcal{P}$ has cardinality
$P(|V| + K + |E|) + 3 |E| P(P - 1)$. -/
theorem sharing_qubo_var_card (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P K : ℕ) :
    Fintype.card ((V × Fin P) ⊕ (Fin K × Fin P) ⊕ (G.edgeFinset × Fin P) ⊕
      (G.edgeFinset × offDiagPartitionPairs P) ⊕
      (G.edgeFinset × offDiagPartitionPairs P) ⊕
      (G.edgeFinset × offDiagPartitionPairs P)) =
      P * (Fintype.card V + K + G.edgeFinset.card) + 3 * G.edgeFinset.card * (P * (P - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    card_offDiagPartitionPairs]
  ring

/-- For $P \ge 2$ and nonempty edge set $E$, the exact QUBO variable count differs from the
printed count $P(|V| + K + |E|) + 3 |E| (P^2 - 1)$ in `main_v1.tex` (line 342). -/
theorem sharing_qubo_var_card_ne_printed (V : Type*) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : ℕ} (hP : 2 ≤ P)
    (hE : G.edgeFinset.Nonempty) (K : ℕ) :
    Fintype.card ((V × Fin P) ⊕ (Fin K × Fin P) ⊕ (G.edgeFinset × Fin P) ⊕
      (G.edgeFinset × offDiagPartitionPairs P) ⊕
      (G.edgeFinset × offDiagPartitionPairs P) ⊕
      (G.edgeFinset × offDiagPartitionPairs P)) ≠
      P * (Fintype.card V + K + G.edgeFinset.card) + 3 * G.edgeFinset.card * (P ^ 2 - 1) := by
  rw [sharing_qubo_var_card, ← card_offDiagPartitionPairs]
  have hne := card_offDiagPartitionPairs_ne_sq_sub_one hP
  have hcard : 0 < G.edgeFinset.card := Finset.card_pos.mpr hE
  intro heq
  have hmul : 3 * G.edgeFinset.card * (offDiagPartitionPairs P).card =
      3 * G.edgeFinset.card * (P ^ 2 - 1) := by omega
  have hpos : 0 < 3 * G.edgeFinset.card := by omega
  exact hne (Nat.eq_of_mul_eq_mul_left hpos hmul)

end Papers.arxiv_2212_01625

end
