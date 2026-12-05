module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2201_02481.UnpolarizedMonomialBasis
public import Papers.arxiv_2201_02481.WeightedEdgeHilbert

/-!
# Main Dual Rogers-Ramanujan Partition Identities and Bidirectional Equivalence

This module completes the Section 2.3 proof chain of Zahraa Mohsen and Hussein Mourtada,
*Neighborly partitions and the numerators of Rogers-Ramanujan identities* (`arXiv:2201.02481v1`),
synthesizing the weighted edge-ideal Hilbert-Poincaré identity, infinite monomial polarization,
the standard monomial basis of $R_i$, Euler-product cancellation, and the Rogers-Ramanujan
identities:

1. **Rational Hilbert-Poincaré comparison and Rogers-Ramanujan-free fundamental identity**:
   Equating the two expressions for $\mathcal{HP}_{\mathcal{P}_i}(q)$ yields
   $$\frac{\sum_{\lambda \in \mathcal{N}_i} \delta(\lambda) q^{|\lambda|}}{\prod_{j \ge 3 - i}
   (1 - q^j)^2} = \frac{\mathcal{HP}_{R_i}(q)}{\prod_{j \ge 3 - i} (1 - q^j)},$$
   and cancelling one Euler factor together with $\mathcal{HP}_{R_i}(q) = \sum_{h \ge 0}
   |\mathcal{T}_i(h)| q^h$ gives the Rogers-Ramanujan-free identity
   $$\sum_{n \ge 0} \left(\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda)\right) q^n =
   \left(\sum_{h \ge 0} |\mathcal{T}_i(h)| q^h\right) \prod_{j \ge 3 - i} (1 - q^j).$$
2. **Bidirectional equivalence with the Rogers-Ramanujan identities**:
   Without invoking the Rogers-Ramanujan identities in the proof of the equivalence, the dual
   generating-series identity and the dual partition identity for $n > 0$ are proved equivalent to
   each other and equivalent to the combinatorial Rogers-Ramanujan identity
   $\forall n > 0,\, |\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$.
3. **Unconditional dual Rogers-Ramanujan generating-series and partition theorems**:
   Combining the algebraic bridge with the formal Rogers-Ramanujan $q$-series identities proves
   both generating-series identities and the main partition theorem
   $$\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda) =
   \sum_{\lambda \in \mathcal{R}_i(n)} (-1)^{\mathrm{size}(\lambda)}$$
   for every $i \in \{1, 2\}$ and every $n > 0$ (as well as $n = 0$), together with concrete
   intended-domain dimension checks on $\mathcal{P}_i$ at degree $6$.

## Main declarations

* `Papers.arxiv_2201_02481.neighborly_mul_invOfUnit_sq_eq_unpolarized_mul_invOfUnit`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborly_mul_invOfUnit_sq_eq_unpolarized`:
  rational Hilbert-Poincaré equality comparing the neighborly and unpolarized series.
* `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_mk_card_T_mul_infiniteEulerFactor`,
  `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_mk_card_rogersRamanujanT_mul_tprod`:
  Rogers-Ramanujan-free fundamental identity relating $\mathcal{N}_i$ and $\mathcal{T}_i$.
* `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_iff_one_add_tsum_pos_eq_tprod`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborly_eq_tprod_iff_rogersRamanujan`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_sum_rogersRamanujanR_iff_rogersRamanujan`:
  Rogers-Ramanujan-free bidirectional equivalences between the dual partition theorem, its
  generating-series corollary, and the combinatorial Rogers-Ramanujan theorem.
* `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_tprod`,
  `Papers.arxiv_2201_02481.tsum_neighborlySignature_eq_tprod`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborlySignature_eq_tprod`:
  unconditional dual Rogers-Ramanujan numerator generating-series identities.
* `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_sum_rogersRamanujanR_of_pos`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_sum_rogersRamanujanR`:
  main dual Rogers-Ramanujan partition identities for positive integers $n > 0$ and all $n \ge 0$.

## Source correspondence

* Section 1, Theorem 4 (, `main.tex` lines 132–136):
  `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_sum_rogersRamanujanR_of_pos`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_sum_rogersRamanujanR`.
* Section 1, Corollary 6 (, `main.tex` lines 200–205) and lines 208–210:
  `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_tprod`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborlySignature_eq_tprod`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_iff_one_add_tsum_pos_eq_tprod`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborly_eq_tprod_iff_rogersRamanujan`,
  `Papers.arxiv_2201_02481.sum_neighborlySignature_eq_sum_rogersRamanujanR_iff_rogersRamanujan`.
* Section 2.3, Equation (5) (, `main.tex` lines 387–407):
  `Papers.arxiv_2201_02481.neighborly_mul_invOfUnit_sq_eq_unpolarized_mul_invOfUnit`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_neighborly_mul_invOfUnit_sq_eq_unpolarized`,
  `Papers.arxiv_2201_02481.posNeighborly_mul_invOfUnit_sq_ne_unpolarized_mul_invOfUnit`,
  `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_eq_mk_card_rogersRamanujanT_mul_tprod`,
  `Papers.arxiv_2201_02481.neighborlyGeneratingSeries_mul_invOfUnit_eq_tprod_mul_invOfUnit`.

## Formalization Notes

* In Section 2.3, Equation (5) (, `main.tex` line 389), the numerator
  $\sum_{\lambda \in \mathcal{N}_i} \delta(\lambda) q^{|\lambda|}$ inherits the definition
  $\mathcal{N}_i = \bigcup_{n \in \mathbf{N}_{>0}} \mathcal{N}_i(n)$ (`main.tex` line 200). Because
  $\mathcal{HP}_{R_i}(q) / \prod_{j \ge 3 - i} (1 - q^j)$ has constant term
  $\dim_{\mathbf{K}} (R_i)_0 = 1$, omitting $n = 0$ makes the left-hand side of Equation (5) have
  constant term $0 \ne 1$ (`posNeighborly_mul_invOfUnit_sq_ne_unpolarized_mul_invOfUnit`), whereas
  including the empty partition $n = 0$ (equivalently $1 + \sum_{n > 0}$) yields exact equality at
  all degrees (`neighborly_mul_invOfUnit_sq_eq_unpolarized_mul_invOfUnit`,
  `one_add_tsum_pos_neighborly_mul_invOfUnit_sq_eq_unpolarized`).
-/

public section

namespace Papers.arxiv_2201_02481

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Rational Hilbert-Poincaré comparison and Rogers-Ramanujan-free bridge -/

/-- Rational Hilbert-Poincaré comparison over any field `K` and Hausdorff commutative ring `R`
(proved without invoking the Rogers-Ramanujan identities): for $i \in \{1, 2\}$,
$$\frac{\sum_{n \ge 0} (\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda)) X^n}{\prod_{j \ge 3-i}
(1 - X^j)^2} = \frac{\mathcal{HP}_{R_i}(X)}{\prod_{j \ge 3-i} (1 - X^j)}.$$ -/
theorem neighborly_mul_invOfUnit_sq_eq_unpolarized_mul_invOfUnit
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) *
        PowerSeries.invOfUnit
          (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 =
      hilbertPoincareSeries K R (unpolarizedGrading K i) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) 1 :=
  (hilbertPoincareSeries_polarized_eq_neighborly_mul_invOfUnit K R hi).symm.trans
    (hilbertPoincareSeries_polarized_eq_mul_invOfUnit K R (by omega))

/-- Positive-`n` `1 + tsum` form of the rational Hilbert-Poincaré comparison over any field `K`
and Hausdorff commutative ring `R` for $i \in \{1, 2\}$ (proved without invoking the
Rogers-Ramanujan identities). -/
theorem one_add_tsum_pos_neighborly_mul_invOfUnit_sq_eq_unpolarized
    (K : Type*) [Field K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (1 + ∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ (q.1 : ℕ)) *
        PowerSeries.invOfUnit
          (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 =
      hilbertPoincareSeries K R (unpolarizedGrading K i) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) 1 :=
  (hilbertPoincareSeries_polarized_eq_one_add_tsum_pos_neighborly_mul_invOfUnit K R hi).symm.trans
    (hilbertPoincareSeries_polarized_eq_mul_invOfUnit K R (by omega))

/-- Constant-term discrepancy witness over $K = \mathbb{Q}$ and $R = \mathbb{Z}$: omitting $n = 0$
from the neighborly numerator gives constant term $0$, whereas $\mathcal{HP}_{R_i}(X) /
\prod_{j \ge 3 - i} (1 - X^j)$ has constant term $1$, so the two series in
$\mathbb{Z}\llbracket X \rrbracket$ are unequal for $i \in \{1, 2\}$. -/
theorem posNeighborly_mul_invOfUnit_sq_ne_unpolarized_mul_invOfUnit {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) *
        PowerSeries.invOfUnit
          (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + (3 - i))) ^ 2) 1 ≠
      hilbertPoincareSeries ℚ ℤ (unpolarizedGrading ℚ i) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + (3 - i)))) 1 := by
  rw [← hilbertPoincareSeries_polarized_eq_mul_invOfUnit ℚ ℤ (by omega)]
  exact (hilbertPoincareSeries_polarized_ne_posNeighborly_mul_invOfUnit hi).symm

/-- Topology-free identity equating the neighborly generating series with
$\mathcal{HP}_{R_i}(X) \cdot \prod_{j \ge 3 - i} (1 - X^j)$ over any field `K` and commutative ring
`R` for $i \in \{1, 2\}$ (proved without invoking the Rogers-Ramanujan identities). -/
theorem neighborlyGeneratingSeries_eq_unpolarized_mul_infiniteEulerFactor
    (K : Type*) [Field K] (R : Type*) [CommRing R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) =
      hilbertPoincareSeries K R (unpolarizedGrading K i) * infiniteEulerFactor R i := by
  rw [← hilbertPoincareSeries_polarized_mul_infiniteEulerFactor_sq K R hi, sq, ← mul_assoc,
    hilbertPoincareSeries_polarized_mul_infiniteEulerFactor K R (by omega)]

/-- Topology-free Rogers-Ramanujan-free fundamental identity over any commutative ring `R`: for
$i \in \{1, 2\}$, the signed neighborly partition generating series equals
$\left(\sum_{h \ge 0} |\mathcal{T}_i(h)| X^h\right) \cdot \mathrm{infiniteEulerFactor}\ R\ i$. -/
theorem neighborlyGeneratingSeries_eq_mk_card_T_mul_infiniteEulerFactor
    (R : Type*) [CommRing R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) =
      PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : R)) * infiniteEulerFactor R i := by
  rw [neighborlyGeneratingSeries_eq_unpolarized_mul_infiniteEulerFactor ℚ R hi,
    hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT ℚ R hi]

/-- Infinite-product (`tprod`) form of the Rogers-Ramanujan-free fundamental identity over any
Hausdorff commutative ring `R` for $i \in \{1, 2\}$:
$$\sum_{n \ge 0} \left(\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda)\right) X^n =
\left(\sum_{h \ge 0} |\mathcal{T}_i(h)| X^h\right) \prod_{j \ge 3 - i} (1 - X^j).$$ -/
theorem neighborlyGeneratingSeries_eq_mk_card_rogersRamanujanT_mul_tprod
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) =
      PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : R)) *
        (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) := by
  rw [(hasProd_one_sub_X_pow_shift R i).tprod_eq,
    neighborlyGeneratingSeries_eq_mk_card_T_mul_infiniteEulerFactor R hi]

/-! ### 2. Bidirectional equivalences (proved without the Rogers-Ramanujan identities) -/

private lemma forall_pos_card_rogersRamanujanT_eq_iff (i : ℕ) :
    (∀ n : ℕ, 0 < n → #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) ↔
      (∀ n : ℕ, #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) := by
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hT : rogersRamanujanT i 0 = {default} := by
      ext p; simp [Subsingleton.elim p default, isRogersRamanujanT_def]
    have hE : rogersRamanujanE i 0 = {default} := by
      ext p; simp [Subsingleton.elim p default, isRogersRamanujanE_def]
    rw [hT, hE]
  · exact h n hpos

/-- Equivalence between the positive-integer dual partition identity and the repaired positive-`n`
generating-series identity for $i \in \{1, 2\}$ (proved without invoking the Rogers-Ramanujan
identities). -/
theorem sum_neighborlySignature_eq_iff_one_add_tsum_pos_eq_tprod {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (∀ n : ℕ, 0 < n →
        ∑ p ∈ neighborlyPartitions i n, neighborlySignature p =
          ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p) ↔
      1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
          PowerSeries.C (neighborlySignature q.2.1) * (PowerSeries.X : ℤ⟦X⟧) ^ (q.1 : ℕ)) =
        ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ j else 1 := by
  have hlhs : 1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1) * (PowerSeries.X : ℤ⟦X⟧) ^ (q.1 : ℕ)) =
      PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, neighborlySignature p := by
    simpa only [Int.cast_id] using
      (one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne ℤ hi).trans
        (neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne ℤ hi).symm
  rw [hlhs, ← mk_sum_rogersRamanujanR_eq_tprod (R := ℤ) hi]
  refine ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩
  · ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · exact h n hpos
  · simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h

/-- **Bidirectional Equivalence (Generating-Series Form)**: for $i \in \{1, 2\}$, without invoking
the Rogers-Ramanujan identities in the proof of the equivalence, the neighborly generating-series
numerator identity holds if and only if the combinatorial Rogers-Ramanujan identity
$\forall n > 0,\, |\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$ holds. -/
theorem neighborlyGeneratingSeries_eq_tprod_iff_rogersRamanujan {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    ((PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) =
        ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ j else 1) ↔
      (∀ n : ℕ, 0 < n → #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) := by
  have hcast : (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) =
      PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : ℤ)) *
        (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + (3 - i)))) := by
    simpa only [Int.cast_id] using
      neighborlyGeneratingSeries_eq_mk_card_rogersRamanujanT_mul_tprod ℤ hi
  rw [hcast, ← forall_card_rogersRamanujanT_eq_iff_mk_mul_tprod hi,
    forall_pos_card_rogersRamanujanT_eq_iff]

/-- **Bidirectional Equivalence (Repaired Positive-`n` `tsum` Form)**: for $i \in \{1, 2\}$,
without invoking the Rogers-Ramanujan identities in the proof of the equivalence, the repaired
positive-`n` neighborly numerator identity holds if and only if
$\forall n > 0,\, |\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$. -/
theorem one_add_tsum_pos_neighborly_eq_tprod_iff_rogersRamanujan {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
          PowerSeries.C (neighborlySignature q.2.1) * (PowerSeries.X : ℤ⟦X⟧) ^ (q.1 : ℕ)) =
        ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ j else 1) ↔
      (∀ n : ℕ, 0 < n → #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) := by
  have hlhs : 1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1) * (PowerSeries.X : ℤ⟦X⟧) ^ (q.1 : ℕ)) =
      PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, neighborlySignature p := by
    simpa only [Int.cast_id] using
      (one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne ℤ hi).trans
        (neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne ℤ hi).symm
  rw [hlhs, neighborlyGeneratingSeries_eq_tprod_iff_rogersRamanujan hi]

/-- **Bidirectional Equivalence (Partition-Identity Form)**: for $i \in \{1, 2\}$, without invoking
the Rogers-Ramanujan identities in the proof of the equivalence, a proof of the dual neighborly
partition identity $\forall n > 0,\, \sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda) =
\sum_{\lambda \in \mathcal{R}_i(n)} (-1)^{\mathrm{size}(\lambda)}$ is equivalent to a proof of the
combinatorial Rogers-Ramanujan identity $\forall n > 0,\, |\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$.
-/
theorem sum_neighborlySignature_eq_sum_rogersRamanujanR_iff_rogersRamanujan {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (∀ n : ℕ, 0 < n →
        ∑ p ∈ neighborlyPartitions i n, neighborlySignature p =
          ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p) ↔
      (∀ n : ℕ, 0 < n → #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) :=
  (sum_neighborlySignature_eq_iff_one_add_tsum_pos_eq_tprod hi).trans
    (one_add_tsum_pos_neighborly_eq_tprod_iff_rogersRamanujan hi)

/-! ### 3. Unconditional dual Rogers-Ramanujan generating-series and partition identities -/

/-- Quotient-of-products intermediate identity over a Hausdorff commutative ring `R` for
$i \in \{1, 2\}$:
$$\frac{\sum_{n \ge 0} (\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda)) X^n}{\prod_{j \ge 3-i}
(1 - X^j)} = \frac{\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - X^j)}{\prod_{j \ge 3-i}
(1 - X^j)}.$$ -/
theorem neighborlyGeneratingSeries_mul_invOfUnit_eq_tprod_mul_invOfUnit
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) 1 =
      (∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : R⟦X⟧) ^ j else 1) *
        PowerSeries.invOfUnit (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + (3 - i)))) 1 := by
  rw [neighborlyGeneratingSeries_eq_mk_card_rogersRamanujanT_mul_tprod R hi,
    mk_card_rogersRamanujanT_mul_tprod hi]

/-- **Dual Rogers-Ramanujan Numerator Generating-Series Identity (`PowerSeries.mk` Form)**: over any
Hausdorff commutative ring `R`, for $i \in \{1, 2\}$,
$$\sum_{n \ge 0} \left(\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda)\right) X^n =
\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - X^j).$$ -/
theorem neighborlyGeneratingSeries_eq_tprod
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦ ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R)) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : R⟦X⟧) ^ j else 1 :=
  (neighborlyGeneratingSeries_eq_mk_card_rogersRamanujanT_mul_tprod R hi).trans
    (mk_card_rogersRamanujanT_mul_tprod hi)

/-- **Dual Rogers-Ramanujan Numerator Generating-Series Identity (`tsum` Form over `n ≥ 0`)**: over
any Hausdorff commutative ring `R`, for $i \in \{1, 2\}$, the unconditional `tsum` of
$\delta(\lambda) X^{|\lambda|}$ over all `(n, p)` with `n : ℕ` and `p ∈ neighborlyPartitions i n`
equals $\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - X^j)$. -/
theorem tsum_neighborlySignature_eq_tprod
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∑' q : (n : ℕ) × {p : n.Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ q.1) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : R⟦X⟧) ^ j else 1 := by
  rw [(hasSum_neighborlySignature_eq_weightedSubgraphEvalNegOne R hi).tsum_eq,
    ← neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne R hi,
    neighborlyGeneratingSeries_eq_tprod R hi]

/-- **Dual Rogers-Ramanujan Numerator Generating-Series Identity (Repaired Positive-`n` Form)**:
over any Hausdorff commutative ring `R`, for $i \in \{1, 2\}$, adding the degree-`0` constant term
`1` to the positive-integer `tsum` over `(n : ℕ+) × {p // p ∈ neighborlyPartitions i n}` yields
$\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - X^j)$. -/
theorem one_add_tsum_pos_neighborlySignature_eq_tprod
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        PowerSeries.C (neighborlySignature q.2.1 : R) * (PowerSeries.X : R⟦X⟧) ^ (q.1 : ℕ)) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : R⟦X⟧) ^ j else 1 := by
  rw [one_add_tsum_pos_neighborlySignature_eq_weightedSubgraphEvalNegOne R hi,
    ← neighborlyGeneratingSeries_eq_weightedSubgraphEvalNegOne R hi,
    neighborlyGeneratingSeries_eq_tprod R hi]

/-- **Main Dual Rogers-Ramanujan Partition Theorem (All `n : ℕ`)**: for $i \in \{1, 2\}$ and every
natural number $n$,
$$\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda) =
\sum_{\lambda \in \mathcal{R}_i(n)} (-1)^{\mathrm{size}(\lambda)}.$$ -/
theorem sum_neighborlySignature_eq_sum_rogersRamanujanR {i : ℕ} (hi : i = 1 ∨ i = 2) (n : ℕ) :
    ∑ p ∈ neighborlyPartitions i n, neighborlySignature p =
      ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p := by
  have hser : (PowerSeries.mk fun m ↦ ∑ p ∈ neighborlyPartitions i m, neighborlySignature p) =
      PowerSeries.mk fun m ↦ ∑ p ∈ rogersRamanujanR i m, (-1 : ℤ) ^ partSize p := by
    have hlhs : (PowerSeries.mk fun m ↦ ∑ p ∈ neighborlyPartitions i m, neighborlySignature p) =
        ∏' j : ℕ, if isNumeratorResidue i j then 1 - (PowerSeries.X : ℤ⟦X⟧) ^ j else 1 := by
      simpa only [Int.cast_id] using neighborlyGeneratingSeries_eq_tprod ℤ hi
    exact hlhs.trans (mk_sum_rogersRamanujanR_eq_tprod (R := ℤ) hi).symm
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) hser

/-- **Main Dual Rogers-Ramanujan Partition Theorem (`0 < n`)**: for every positive integer $n > 0$
and $i \in \{1, 2\}$,
$$\sum_{\lambda \in \mathcal{N}_i(n)} \delta(\lambda) =
\sum_{\lambda \in \mathcal{R}_i(n)} (-1)^{\mathrm{size}(\lambda)}.$$ -/
theorem sum_neighborlySignature_eq_sum_rogersRamanujanR_of_pos {n : ℕ} (_hn : 0 < n) {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    ∑ p ∈ neighborlyPartitions i n, neighborlySignature p =
      ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p :=
  sum_neighborlySignature_eq_sum_rogersRamanujanR hi n

/-- Scalar-extended form of the dual Rogers-Ramanujan partition identity over any commutative ring
`R` for $i \in \{1, 2\}$ and $n \in \mathbb{N}$. -/
theorem sum_neighborlySignature_cast_eq_sum_rogersRamanujanR (R : Type*) [CommRing R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) (n : ℕ) :
    ∑ p ∈ neighborlyPartitions i n, (neighborlySignature p : R) =
      ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p := by
  have h := congrArg (Int.cast (R := R)) (sum_neighborlySignature_eq_sum_rogersRamanujanR hi n)
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-! ### 4. Concrete intended-domain non-vacuity checks on $\mathcal{P}_i$ -/

private lemma rogersRamanujanT_one_one_eq_empty : rogersRamanujanT 1 1 = ∅ := by
  ext p
  simp only [mem_rogersRamanujanT, isRogersRamanujanT_one_iff_two_le, Finset.notMem_empty,
    iff_false, not_and]
  intro _ _ h2
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun h0 ↦ by
    have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
  have ha2 := h2 a ha
  have hle := Multiset.le_sum_of_mem ha
  rw [p.parts_sum] at hle; omega

private lemma card_rogersRamanujanT_one_two : #(rogersRamanujanT 1 2) = 1 := by
  have huniq : rogersRamanujanT 1 2 = {Nat.Partition.indiscrete 2} := by
    ext p
    simp only [mem_rogersRamanujanT, isRogersRamanujanT_one_iff_two_le, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, h2⟩ ↦ ?_, ?_⟩
    · ext1
      have hsum := p.parts_sum
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun h0 ↦ by
        rw [h0, Multiset.sum_zero] at hsum; omega
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
      rw [ht, Multiset.sum_cons] at hsum
      have ha2 := h2 a ha
      have ht0 : t = 0 := by
        by_contra hne
        obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (s := t) hne
        have hb2 := h2 b (ht ▸ Multiset.mem_cons_of_mem hb)
        have hle := Multiset.le_sum_of_mem hb
        omega
      have ha_eq : a = 2 := by subst ht0; simp at hsum; omega
      rw [ht, ht0, ha_eq]; simp [Nat.Partition.indiscrete_parts]
    · rintro rfl
      rw [Nat.Partition.indiscrete_parts (by decide)]
      refine ⟨fun a ↦ ?_, by simp, by simp⟩
      exact Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_singleton 2) a
  rw [huniq]; rfl

private lemma card_rogersRamanujanT_two_one : #(rogersRamanujanT 2 1) = 1 := by
  have huniq : rogersRamanujanT 2 1 = {Nat.Partition.indiscrete 1} := by
    ext p
    have hall : p = Nat.Partition.indiscrete 1 := Subsingleton.elim p _
    subst hall
    simp only [mem_rogersRamanujanT, isRogersRamanujanT_two_iff, Finset.mem_singleton, iff_true,
      Nat.Partition.indiscrete_parts (n := 1) (by decide)]
    exact ⟨fun a ↦ Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_singleton 1) a, by simp⟩
  rw [huniq]; rfl

/-- Concrete intended-domain check over `ℚ`: $\dim_{\mathbb{Q}} \mathcal{P}_{1, 1} = 0$, since all
variables $x_j, y_j$ in $\mathcal{P}_1$ have weight $j \ge 2$. -/
theorem finrank_polarizedGrading_one_one :
    Module.finrank ℚ (polarizedGrading ℚ 1 1) = 0 := by
  have hpol := congrArg (PowerSeries.coeff 1)
    (hilbertPoincareSeries_polarized_mul_infiniteEulerFactor ℚ ℤ (i := 1) (by decide))
  rw [hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT ℚ ℤ (.inl rfl),
    PowerSeries.coeff_mk, rogersRamanujanT_one_one_eq_empty, Finset.card_empty, Nat.cast_zero,
    PowerSeries.coeff_mul] at hpol
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, Nat.reduceAdd, coeff_hilbertPoincareSeries, coeff_infiniteEulerFactor,
    finrank_polarizedGrading_zero ℚ (i := 1) (by decide), show 3 - 1 = 2 from rfl] at hpol
  have hc0 : PowerSeries.coeff 0
      (∏ j ∈ Finset.range 1, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 2))) = 1 := by simp
  have hc1 : PowerSeries.coeff 1
      (∏ j ∈ Finset.range 2, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 2))) = 0 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    have hring : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * (1 - PowerSeries.X ^ 3) =
        1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by ring
    rw [hring]; simp
  rw [hc0, hc1] at hpol; omega

/-- Concrete intended-domain check over `ℚ`: $\dim_{\mathbb{Q}} \mathcal{P}_{1, 2} = 2$ (spanned by
$x_2$ and $y_2$). -/
theorem finrank_polarizedGrading_one_two :
    Module.finrank ℚ (polarizedGrading ℚ 1 2) = 2 := by
  have hpol := congrArg (PowerSeries.coeff 2)
    (hilbertPoincareSeries_polarized_mul_infiniteEulerFactor ℚ ℤ (i := 1) (by decide))
  rw [hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT ℚ ℤ (.inl rfl),
    PowerSeries.coeff_mk, card_rogersRamanujanT_one_two, Nat.cast_one,
    PowerSeries.coeff_mul] at hpol
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, Nat.reduceAdd, coeff_hilbertPoincareSeries, coeff_infiniteEulerFactor,
    finrank_polarizedGrading_zero ℚ (i := 1) (by decide), finrank_polarizedGrading_one_one,
    show 3 - 1 = 2 from rfl] at hpol
  have hc0 : PowerSeries.coeff 0
      (∏ j ∈ Finset.range 1, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 2))) = 1 := by simp
  have hc2 : PowerSeries.coeff 2
      (∏ j ∈ Finset.range 3, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 2))) = -1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    have hring : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * (1 - PowerSeries.X ^ 3) *
        (1 - PowerSeries.X ^ 4) = 1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 +
        PowerSeries.X ^ 5 + PowerSeries.X ^ 6 + PowerSeries.X ^ 7 - PowerSeries.X ^ 9 := by ring
    rw [hring]; simp
  rw [hc0, hc2] at hpol; omega

/-- Concrete intended-domain check over `ℚ`: $\dim_{\mathbb{Q}} \mathcal{P}_{2, 1} = 2$ (spanned by
$x_1$ and $y_1$). -/
theorem finrank_polarizedGrading_two_one :
    Module.finrank ℚ (polarizedGrading ℚ 2 1) = 2 := by
  have hpol := congrArg (PowerSeries.coeff 1)
    (hilbertPoincareSeries_polarized_mul_infiniteEulerFactor ℚ ℤ (i := 2) (by decide))
  rw [hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT ℚ ℤ (.inr rfl),
    PowerSeries.coeff_mk, card_rogersRamanujanT_two_one, Nat.cast_one,
    PowerSeries.coeff_mul] at hpol
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add, Nat.reduceAdd, coeff_hilbertPoincareSeries, coeff_infiniteEulerFactor,
    finrank_polarizedGrading_zero ℚ (i := 2) (by decide), show 3 - 2 = 1 from rfl] at hpol
  have hc0 : PowerSeries.coeff 0
      (∏ j ∈ Finset.range 1, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) = 1 := by simp
  have hc1 : PowerSeries.coeff 1
      (∏ j ∈ Finset.range 2, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1))) = -1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    have hring : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 1) * (1 - PowerSeries.X ^ 2) =
        1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by ring
    rw [hring]; simp
  rw [hc0, hc1] at hpol; omega

end Papers.arxiv_2201_02481

end
