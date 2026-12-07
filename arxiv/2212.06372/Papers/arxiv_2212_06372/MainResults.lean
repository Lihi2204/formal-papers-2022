module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v2), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2212_06372.Balancing

import Papers.arxiv_2212_06372.BoundReduction
import Papers.arxiv_2212_06372.MatveevBound

/-!
# Complete Solution Classifications for Sums of Two Balancing Numbers as Powers of $2$

This module assembles the main Diophantine classifications and corollaries from Kisan Bhoi and
Prasanta Kumar Ray,
*On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$*
(`arXiv:2212.06372v2`, Communications in Mathematics 31 (2023), no. 1, 375--389).

All declarations are isolated inside `namespace Papers.arxiv_2212_06372`.

Combining the absolute upper bound $n_1 < 79 \cdot 10^{58}$ from
`Papers.arxiv_2212_06372.MatveevBound` (which depends on Matveev's linear-forms-in-logarithms
megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` in
`PaperLib.NumberTheory.DiophantineApproximation.Matveev`, via
`PaperLib.Real.matveev_linearForm_log` in
`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`) with the two-pass
Baker--Davenport reduction in `Papers.arxiv_2212_06372.BoundReduction` and the small-range
classifications in `Papers.arxiv_2212_06372.Balancing`, we establish:

1. **End-to-end index bounds and the three-power classification**: every non-negative integer
   solution $(n_1, n_2, a_1, a_2, a_3)$ to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with
   $n_2 \le n_1$ and $a_3 \le a_2 \le a_1$ satisfies $n_1 \le 15$ (hence $n_1 < 86$ and $n_1 \le 3$)
   and belongs to the explicit $10$-element solution set (with $5$ positive-integer solutions).
2. **Two-power corollary**: all ordered non-negative integer solutions $(n_1, n_2, a_1, a_2)$ to
   $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$ are $(1, 1, 0, 0)$, $(2, 0, 2, 1)$, $(2, 2, 3, 2)$, and
   $(3, 1, 5, 2)$.
3. **Single-power corollary and statement discrepancy**: all ordered non-negative integer solutions
   $(n_1, n_2, a_1)$ to $B_{n_1} + B_{n_2} = 2^{a_1}$ are $(1, 0, 0)$ and $(1, 1, 1)$,
   accompanied by a direct refutation under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`) of the literal printed set $\{(1, 1, 0), (1, 1, 1)\}$.

## Axioms

* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_fifteen`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_eighty_six`,
  `Papers.arxiv_2212_06372.isBalancingThreePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_three`,
  `Papers.arxiv_2212_06372.balancing_add_eq_three_two_pow_iff`,
  `Papers.arxiv_2212_06372.balancing_add_eq_three_two_pow_pos_iff`,
  `Papers.arxiv_2212_06372.isBalancingTwoPowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_two_pow_iff`,
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_pow_iff`, and their `ℤ` counterparts
  `Papers.arxiv_2212_06372.int_balancing_add_eq_*` depend on the registered `PaperLib`
  megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`
  (`PaperLib.NumberTheory.DiophantineApproximation.Matveev`, via
  `PaperLib.Real.matveev_linearForm_log` in
  `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).
* The discrepancy verification declarations
  `Papers.arxiv_2212_06372.not_isBalancingOnePowTwoSol_one_one_zero`,
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_one_zero_zero`, and
  `Papers.arxiv_2212_06372.not_forall_balancing_add_eq_two_pow_iff_printed` use standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`) alone.

## Main declarations

* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_fifteen`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_eighty_six`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_three`: global upper bounds
  $n_1 \le 15$, $n_1 < 86$, and $n_1 \le 3$ for ordered solutions of
  $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$.
* `Papers.arxiv_2212_06372.isBalancingThreePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_three_two_pow_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_three_two_pow_iff`: complete classification of
  ordered non-negative integer solutions to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$
  over `ℕ` and `ℤ`.
* `Papers.arxiv_2212_06372.balancing_add_eq_three_two_pow_pos_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_three_two_pow_pos_iff`: classification of ordered
  positive integer solutions to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ over `ℕ` and `ℤ`.
* `Papers.arxiv_2212_06372.isBalancingTwoPowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_two_pow_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_two_two_pow_iff`: complete classification of
  ordered non-negative integer solutions to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$
  over `ℕ` and `ℤ`.
* `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_pow_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_two_pow_iff`: complete classification of ordered
  non-negative integer solutions to $B_{n_1} + B_{n_2} = 2^{a_1}$ over `ℕ` and `ℤ`.
* `Papers.arxiv_2212_06372.not_isBalancingOnePowTwoSol_one_one_zero`,
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_one_zero_zero`,
  `Papers.arxiv_2212_06372.not_forall_balancing_add_eq_two_pow_iff_printed`: verification under
  standard Lean axioms that $(1, 1, 0)$ is not a solution to $B_{n_1} + B_{n_2} = 2^{a_1}$,
  $(1, 0, 0)$ is a solution, and the literal printed biconditional in Section 3 does not hold.

## Source correspondence

* Abstract, positive-integer equation (lines 31--36):
  `Papers.arxiv_2212_06372.balancing_add_eq_three_two_pow_pos_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_three_two_pow_pos_iff`.
* Section 1, Theorem 1 and proof outline, and Section 3.2 conclusion (lines 78--93, 142, and
  768--770): `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_fifteen`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_eighty_six`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_three`,
  `Papers.arxiv_2212_06372.isBalancingThreePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_three_two_pow_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_three_two_pow_iff`.
* Section 3, Theorem 3 (first unlabelled corollary theorem, lines 774--784):
  `Papers.arxiv_2212_06372.isBalancingTwoPowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_two_pow_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_two_two_pow_iff`.
* Section 3, Theorem 4 (second unlabelled corollary theorem, lines 785--794):
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_pow_iff`,
  `Papers.arxiv_2212_06372.int_balancing_add_eq_two_pow_iff`,
  `Papers.arxiv_2212_06372.not_isBalancingOnePowTwoSol_one_one_zero`,
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_one_zero_zero`,
  `Papers.arxiv_2212_06372.not_forall_balancing_add_eq_two_pow_iff_printed`.

## Formalization notes

* **Statement discrepancy in Section 3, Theorem 4 (second unlabelled corollary theorem,
  lines 785--794 of `arXiv:2212.06372v2`)**: the solution set for $B_{n_1} + B_{n_2} = 2^{a_1}$ with
  $n_1 \ge n_2 \ge 0$ and $a_1 \ge 0$ is printed as $\{(1, 1, 0), (1, 1, 1)\}$. Since
  $B_1 + B_1 = 2 \ne 1 = 2^0$
  (`Papers.arxiv_2212_06372.not_isBalancingOnePowTwoSol_one_one_zero`), the literal printed
  characterization is refuted in
  `Papers.arxiv_2212_06372.not_forall_balancing_add_eq_two_pow_iff_printed`, whereas $(1, 0, 0)$
  satisfies $B_1 + B_0 = 1 + 0 = 2^0$
  (`Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_one_zero_zero`). The repaired characterization
  with $\{(1, 0, 0), (1, 1, 1)\}$ is proved in
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_iff_mem_solSet`,
  `Papers.arxiv_2212_06372.balancing_add_eq_two_pow_iff`, and
  `Papers.arxiv_2212_06372.int_balancing_add_eq_two_pow_iff`.
-/

public section

namespace Papers.arxiv_2212_06372

open scoped Papers.arxiv_2212_06372

/-! ### End-to-end index bounds and main three-power classification on `ℕ` -/

/-- Every ordered non-negative integer solution $(n_1, n_2, a_1, a_2, a_3)$ to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ satisfies $n_1 \le 15$. -/
theorem IsBalancingThreePowTwoSol.first_le_fifteen {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) : n₁ ≤ 15 :=
  h.first_le_fifteen_of_lt_matveev_bound h.first_lt_matveev_bound_nat

/-- Every ordered non-negative integer solution $(n_1, n_2, a_1, a_2, a_3)$ to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ satisfies $n_1 < 86$. -/
theorem IsBalancingThreePowTwoSol.first_lt_eighty_six {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) : n₁ < 86 :=
  h.first_lt_eighty_six_of_lt_matveev_bound h.first_lt_matveev_bound_nat

/-- **Complete classification of `IsBalancingThreePowTwoSol`.** For natural numbers
$n_1, n_2, a_1, a_2, a_3$, the tuple $(n_1, n_2, a_1, a_2, a_3)$ satisfies
`IsBalancingThreePowTwoSol` if and only if it belongs to `balancingThreePowTwoSolSet`. -/
theorem isBalancingThreePowTwoSol_iff_mem_solSet {n₁ n₂ a₁ a₂ a₃ : ℕ} :
    IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃ ↔
      (n₁, n₂, a₁, a₂, a₃) ∈ balancingThreePowTwoSolSet :=
  ⟨fun h ↦ (isBalancingThreePowTwoSol_iff_of_le_fifteen h.first_le_fifteen).mp h,
    isBalancingThreePowTwoSol_of_mem_solSet⟩

/-- Every ordered non-negative integer solution $(n_1, n_2, a_1, a_2, a_3)$ to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ satisfies $n_1 \le 3$. -/
theorem IsBalancingThreePowTwoSol.first_le_three {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) : n₁ ≤ 3 := by
  have hmem := isBalancingThreePowTwoSol_iff_mem_solSet.mp h
  rw [mem_balancingThreePowTwoSolSet] at hmem
  rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem <;>
    simp only [Prod.mk.injEq] at hmem <;>
    omega

/-- **Complete classification of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ over `ℕ`.**
Natural numbers $n_1, n_2, a_1, a_2, a_3$ satisfy $n_2 \le n_1$, $a_3 \le a_2 \le a_1$, and
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ if and only if $(n_1, n_2, a_1, a_2, a_3)$ is one
of the $10$ tuples $(2, 0, 1, 1, 1)$, $(2, 0, 2, 0, 0)$, $(2, 1, 2, 1, 0)$, $(2, 2, 2, 2, 2)$,
$(2, 2, 3, 1, 1)$, $(3, 0, 5, 1, 0)$, $(3, 1, 4, 4, 2)$, $(3, 1, 5, 1, 1)$, $(3, 2, 5, 3, 0)$, or
$(3, 3, 6, 2, 1)$. -/
theorem balancing_add_eq_three_two_pow_iff {n₁ n₂ a₁ a₂ a₃ : ℕ} :
    (n₂ ≤ n₁ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
        balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) ↔
      (n₁, n₂, a₁, a₂, a₃) ∈
        ({(2, 0, 1, 1, 1), (2, 0, 2, 0, 0), (2, 1, 2, 1, 0), (2, 2, 2, 2, 2), (2, 2, 3, 1, 1),
          (3, 0, 5, 1, 0), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1), (3, 2, 5, 3, 0),
          (3, 3, 6, 2, 1)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  rw [← isBalancingThreePowTwoSol_iff, ← balancingThreePowTwoSolSet_def]
  exact isBalancingThreePowTwoSol_iff_mem_solSet

/-- **Positive-integer classification of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ over
`ℕ`.** Natural numbers $n_1, n_2, a_1, a_2, a_3$ satisfy $1 \le n_2 \le n_1$,
$1 \le a_3 \le a_2 \le a_1$, and $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ if and only if
$(n_1, n_2, a_1, a_2, a_3)$ is one of the $5$ tuples $(2, 2, 2, 2, 2)$, $(2, 2, 3, 1, 1)$,
$(3, 1, 4, 4, 2)$, $(3, 1, 5, 1, 1)$, or $(3, 3, 6, 2, 1)$. -/
theorem balancing_add_eq_three_two_pow_pos_iff {n₁ n₂ a₁ a₂ a₃ : ℕ} :
    (1 ≤ n₂ ∧ n₂ ≤ n₁ ∧ 1 ≤ a₃ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
        balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) ↔
      (n₁, n₂, a₁, a₂, a₃) ∈
        ({(2, 2, 2, 2, 2), (2, 2, 3, 1, 1), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1),
          (3, 3, 6, 2, 1)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  have hrearr :
      (1 ≤ n₂ ∧ n₂ ≤ n₁ ∧ 1 ≤ a₃ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
          balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) ↔
        1 ≤ n₂ ∧ 1 ≤ a₃ ∧ (n₂ ≤ n₁ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
          balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) := by
    tauto
  rw [hrearr, balancing_add_eq_three_two_pow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn₂, ha₃, hmem⟩
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp_all
  · rintro (h | h | h | h | h) <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp

/-! ### Two-power corollary on `ℕ` ($B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$) -/

/-- **Complete classification of `IsBalancingTwoPowTwoSol`.** For natural numbers
$n_1, n_2, a_1, a_2$, the tuple $(n_1, n_2, a_1, a_2)$ satisfies `IsBalancingTwoPowTwoSol` if
and only if it belongs to `balancingTwoPowTwoSolSet`. -/
theorem isBalancingTwoPowTwoSol_iff_mem_solSet {n₁ n₂ a₁ a₂ : ℕ} :
    IsBalancingTwoPowTwoSol n₁ n₂ a₁ a₂ ↔
      (n₁, n₂, a₁, a₂) ∈ balancingTwoPowTwoSolSet := by
  constructor
  · intro h
    have hn₁ : n₁ ≤ 15 := by
      rcases h.eq_one_or_threePowTwoSol with h1 | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
      · simp only [Prod.mk.injEq] at h1
        omega
      · exact h3.first_le_fifteen
      · exact h3.first_le_fifteen
    exact (isBalancingTwoPowTwoSol_iff_of_le_fifteen hn₁).mp h
  · intro hmem
    have hn₁ : n₁ ≤ 15 := by
      rw [mem_balancingTwoPowTwoSolSet] at hmem
      rcases hmem with hmem | hmem | hmem | hmem <;>
        simp only [Prod.mk.injEq] at hmem <;>
        omega
    exact (isBalancingTwoPowTwoSol_iff_of_le_fifteen hn₁).mpr hmem

/-- **Complete classification of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$ over `ℕ`.** Natural numbers
$n_1, n_2, a_1, a_2$ satisfy $n_2 \le n_1$, $a_2 \le a_1$, and
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$ if and only if $(n_1, n_2, a_1, a_2)$ is one of $(1, 1, 0,
0)$, $(2, 0, 2, 1)$, $(2, 2, 3, 2)$, or $(3, 1, 5, 2)$. -/
theorem balancing_add_eq_two_two_pow_iff {n₁ n₂ a₁ a₂ : ℕ} :
    (n₂ ≤ n₁ ∧ a₂ ≤ a₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂) ↔
      (n₁, n₂, a₁, a₂) ∈
        ({(1, 1, 0, 0), (2, 0, 2, 1), (2, 2, 3, 2), (3, 1, 5, 2)} :
          Finset (ℕ × ℕ × ℕ × ℕ)) := by
  rw [← isBalancingTwoPowTwoSol_iff, ← balancingTwoPowTwoSolSet_def]
  exact isBalancingTwoPowTwoSol_iff_mem_solSet

/-! ### Single-power corollary and statement discrepancy on `ℕ` ($B_{n_1} + B_{n_2} = 2^{a_1}$) -/

/-- **Complete classification of `IsBalancingOnePowTwoSol`.** For natural numbers
$n_1, n_2, a_1$, the tuple $(n_1, n_2, a_1)$ satisfies `IsBalancingOnePowTwoSol` if and only if
it belongs to `balancingOnePowTwoSolSet` (namely `{(1, 0, 0), (1, 1, 1)}`). -/
theorem isBalancingOnePowTwoSol_iff_mem_solSet {n₁ n₂ a₁ : ℕ} :
    IsBalancingOnePowTwoSol n₁ n₂ a₁ ↔
      (n₁, n₂, a₁) ∈ balancingOnePowTwoSolSet := by
  constructor
  · intro h
    rcases h.mem_solSet_or_threePowTwoSol with hmem | ⟨-, h3⟩
    · exact hmem
    · exact (isBalancingOnePowTwoSol_iff_of_le_fifteen h3.first_le_fifteen).mp h
  · intro hmem
    have hn₁ : n₁ ≤ 15 := by
      rw [mem_balancingOnePowTwoSolSet] at hmem
      rcases hmem with hmem | hmem <;>
        simp only [Prod.mk.injEq] at hmem <;>
        omega
    exact (isBalancingOnePowTwoSol_iff_of_le_fifteen hn₁).mpr hmem

/-- **Complete classification of $B_{n_1} + B_{n_2} = 2^{a_1}$ over `ℕ`.** Natural numbers
$n_1, n_2, a_1$ satisfy $n_2 \le n_1$ and $B_{n_1} + B_{n_2} = 2^{a_1}$ if and only if
$(n_1, n_2, a_1)$ is $(1, 0, 0)$ or $(1, 1, 1)$. -/
theorem balancing_add_eq_two_pow_iff {n₁ n₂ a₁ : ℕ} :
    (n₂ ≤ n₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁) ↔
      (n₁, n₂, a₁) ∈ ({(1, 0, 0), (1, 1, 1)} : Finset (ℕ × ℕ × ℕ)) := by
  rw [← isBalancingOnePowTwoSol_iff, ← balancingOnePowTwoSolSet_def]
  exact isBalancingOnePowTwoSol_iff_mem_solSet

/-- The tuple $(1, 1, 0)$ does not satisfy $B_{n_1} + B_{n_2} = 2^{a_1}$, since
$B_1 + B_1 = 2 \ne 1 = 2^0$. -/
theorem not_isBalancingOnePowTwoSol_one_one_zero :
    ¬ IsBalancingOnePowTwoSol 1 1 0 := by
  rw [isBalancingOnePowTwoSol_iff]
  decide

/-- The tuple $(1, 0, 0)$ satisfies $0 \le 1$ and $B_1 + B_0 = 1 + 0 = 2^0$. -/
theorem isBalancingOnePowTwoSol_one_zero_zero :
    IsBalancingOnePowTwoSol 1 0 0 := by
  rw [isBalancingOnePowTwoSol_iff]
  decide

/-- Refutation of the characterization equating $n_2 \le n_1 \land B_{n_1} + B_{n_2} = 2^{a_1}$ over
`ℕ` with membership in $\{(1, 1, 0), (1, 1, 1)\}$. -/
theorem not_forall_balancing_add_eq_two_pow_iff_printed :
    ¬ (∀ n₁ n₂ a₁ : ℕ,
      (n₂ ≤ n₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁) ↔
        (n₁, n₂, a₁) ∈ ({(1, 1, 0), (1, 1, 1)} : Finset (ℕ × ℕ × ℕ))) := by
  intro h
  have hbad : 1 ≤ 1 ∧ balancingNumber 1 + balancingNumber 1 = 2 ^ 0 :=
    (h 1 1 0).mpr (by simp)
  exact not_isBalancingOnePowTwoSol_one_one_zero (isBalancingOnePowTwoSol_iff.mpr hbad)

/-! ### Complete Diophantine classifications over `ℤ` -/

private lemma natCast_balancingNumber_add_eq_iff {n₁ n₂ m : ℕ} :
    (balancingNumber n₁ : ℝ) + (balancingNumber n₂ : ℝ) = (m : ℝ) ↔
      balancingNumber n₁ + balancingNumber n₂ = m := by
  rw [← Nat.cast_add]
  exact Nat.cast_inj

/-- **Complete classification of non-negative integer solutions to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$.** Integers $n_1, n_2, a_1, a_2, a_3$ satisfy
$0 \le n_2 \le n_1$, $0 \le a_3 \le a_2 \le a_1$, and
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ if and only if $(n_1, n_2, a_1, a_2, a_3)$ is one
of $(2, 0, 1, 1, 1)$, $(2, 0, 2, 0, 0)$, $(2, 1, 2, 1, 0)$, $(2, 2, 2, 2, 2)$, $(2, 2, 3, 1, 1)$,
$(3, 0, 5, 1, 0)$, $(3, 1, 4, 4, 2)$, $(3, 1, 5, 1, 1)$, $(3, 2, 5, 3, 0)$, or $(3, 3, 6, 2, 1)$. -/
theorem int_balancing_add_eq_three_two_pow_iff {n₁ n₂ a₁ a₂ a₃ : ℤ} :
    (0 ≤ n₂ ∧ n₂ ≤ n₁ ∧ 0 ≤ a₃ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
        (balancingNumber n₁.toNat : ℝ) + (balancingNumber n₂.toNat : ℝ) =
          (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃) ↔
      (n₁, n₂, a₁, a₂, a₃) ∈
        ({((2 : ℤ), 0, 1, 1, 1), (2, 0, 2, 0, 0), (2, 1, 2, 1, 0), (2, 2, 2, 2, 2),
          (2, 2, 3, 1, 1), (3, 0, 5, 1, 0), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1),
          (3, 2, 5, 3, 0), (3, 3, 6, 2, 1)} : Finset (ℤ × ℤ × ℤ × ℤ × ℤ)) := by
  by_cases hnn : 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃
  · rcases hnn with ⟨hn₁, hn₂, ha₁, ha₂, ha₃⟩
    lift n₁ to ℕ using hn₁
    lift n₂ to ℕ using hn₂
    lift a₁ to ℕ using ha₁
    lift a₂ to ℕ using ha₂
    lift a₃ to ℕ using ha₃
    have hpow : (2 : ℝ) ^ (a₁ : ℤ) + (2 : ℝ) ^ (a₂ : ℤ) + (2 : ℝ) ^ (a₃ : ℤ) =
        ((2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ : ℕ) : ℝ) := by
      push_cast
      rfl
    simp only [Int.toNat_natCast, Nat.cast_nonneg, true_and, Nat.cast_le, hpow,
      natCast_balancingNumber_add_eq_iff, balancing_add_eq_three_two_pow_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    norm_cast
  · refine iff_of_false ?_ ?_
    · rintro ⟨hn₂, hn₂₁, ha₃, ha₃₂, ha₂₁, -⟩
      exact hnn ⟨by omega, hn₂, by omega, by omega, ha₃⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h | h | h | h | h | h) <;>
        simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
        exact hnn (by decide)

/-- **Complete classification of positive integer solutions to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$.** Integers $n_1, n_2, a_1, a_2, a_3$ satisfy
$1 \le n_2 \le n_1$, $1 \le a_3 \le a_2 \le a_1$, and
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ if and only if $(n_1, n_2, a_1, a_2, a_3)$ is one
of $(2, 2, 2, 2, 2)$, $(2, 2, 3, 1, 1)$, $(3, 1, 4, 4, 2)$, $(3, 1, 5, 1, 1)$, or
$(3, 3, 6, 2, 1)$. -/
theorem int_balancing_add_eq_three_two_pow_pos_iff {n₁ n₂ a₁ a₂ a₃ : ℤ} :
    (1 ≤ n₂ ∧ n₂ ≤ n₁ ∧ 1 ≤ a₃ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
        (balancingNumber n₁.toNat : ℝ) + (balancingNumber n₂.toNat : ℝ) =
          (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃) ↔
      (n₁, n₂, a₁, a₂, a₃) ∈
        ({((2 : ℤ), 2, 2, 2, 2), (2, 2, 3, 1, 1), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1),
          (3, 3, 6, 2, 1)} : Finset (ℤ × ℤ × ℤ × ℤ × ℤ)) := by
  by_cases hnn : 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃
  · rcases hnn with ⟨hn₁, hn₂, ha₁, ha₂, ha₃⟩
    lift n₁ to ℕ using hn₁
    lift n₂ to ℕ using hn₂
    lift a₁ to ℕ using ha₁
    lift a₂ to ℕ using ha₂
    lift a₃ to ℕ using ha₃
    have hpow : (2 : ℝ) ^ (a₁ : ℤ) + (2 : ℝ) ^ (a₂ : ℤ) + (2 : ℝ) ^ (a₃ : ℤ) =
        ((2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ : ℕ) : ℝ) := by
      push_cast
      rfl
    have hone_n : (1 : ℤ) ≤ (n₂ : ℤ) ↔ 1 ≤ n₂ := by norm_cast
    have hone_a : (1 : ℤ) ≤ (a₃ : ℤ) ↔ 1 ≤ a₃ := by norm_cast
    simp only [Int.toNat_natCast, hone_n, hone_a, Nat.cast_le, hpow,
      natCast_balancingNumber_add_eq_iff, balancing_add_eq_three_two_pow_pos_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    norm_cast
  · refine iff_of_false ?_ ?_
    · rintro ⟨hn₂, hn₂₁, ha₃, ha₃₂, ha₂₁, -⟩
      exact hnn ⟨by omega, by omega, by omega, by omega, by omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h) <;>
        simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
        exact hnn (by decide)

/-- **Complete classification of non-negative integer solutions to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$.** Integers $n_1, n_2, a_1, a_2$ satisfy
$0 \le n_2 \le n_1$, $0 \le a_2 \le a_1$, and $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$ if and only if
$(n_1, n_2, a_1, a_2)$ is one of $(1, 1, 0, 0)$, $(2, 0, 2, 1)$, $(2, 2, 3, 2)$, or
$(3, 1, 5, 2)$. -/
theorem int_balancing_add_eq_two_two_pow_iff {n₁ n₂ a₁ a₂ : ℤ} :
    (0 ≤ n₂ ∧ n₂ ≤ n₁ ∧ 0 ≤ a₂ ∧ a₂ ≤ a₁ ∧
        (balancingNumber n₁.toNat : ℝ) + (balancingNumber n₂.toNat : ℝ) =
          (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂) ↔
      (n₁, n₂, a₁, a₂) ∈
        ({((1 : ℤ), 1, 0, 0), (2, 0, 2, 1), (2, 2, 3, 2), (3, 1, 5, 2)} :
          Finset (ℤ × ℤ × ℤ × ℤ)) := by
  by_cases hnn : 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂
  · rcases hnn with ⟨hn₁, hn₂, ha₁, ha₂⟩
    lift n₁ to ℕ using hn₁
    lift n₂ to ℕ using hn₂
    lift a₁ to ℕ using ha₁
    lift a₂ to ℕ using ha₂
    have hpow : (2 : ℝ) ^ (a₁ : ℤ) + (2 : ℝ) ^ (a₂ : ℤ) = ((2 ^ a₁ + 2 ^ a₂ : ℕ) : ℝ) := by
      push_cast
      rfl
    simp only [Int.toNat_natCast, Nat.cast_nonneg, true_and, Nat.cast_le, hpow,
      natCast_balancingNumber_add_eq_iff, balancing_add_eq_two_two_pow_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    norm_cast
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

/-- **Complete classification of non-negative integer solutions to $B_{n_1} + B_{n_2} = 2^{a_1}$.**
Integers $n_1, n_2, a_1$ satisfy $0 \le n_2 \le n_1$, $0 \le a_1$, and
$B_{n_1} + B_{n_2} = 2^{a_1}$ if and only if $(n_1, n_2, a_1)$ is $(1, 0, 0)$ or $(1, 1, 1)$. -/
theorem int_balancing_add_eq_two_pow_iff {n₁ n₂ a₁ : ℤ} :
    (0 ≤ n₂ ∧ n₂ ≤ n₁ ∧ 0 ≤ a₁ ∧
        (balancingNumber n₁.toNat : ℝ) + (balancingNumber n₂.toNat : ℝ) = (2 : ℝ) ^ a₁) ↔
      (n₁, n₂, a₁) ∈ ({((1 : ℤ), 0, 0), (1, 1, 1)} : Finset (ℤ × ℤ × ℤ)) := by
  by_cases hnn : 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ a₁
  · rcases hnn with ⟨hn₁, hn₂, ha₁⟩
    lift n₁ to ℕ using hn₁
    lift n₂ to ℕ using hn₂
    lift a₁ to ℕ using ha₁
    have hpow : (2 : ℝ) ^ (a₁ : ℤ) = ((2 ^ a₁ : ℕ) : ℝ) := by
      push_cast
      rfl
    simp only [Int.toNat_natCast, Nat.cast_nonneg, true_and, Nat.cast_le, hpow,
      natCast_balancingNumber_add_eq_iff, balancing_add_eq_two_pow_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    norm_cast
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

end Papers.arxiv_2212_06372
