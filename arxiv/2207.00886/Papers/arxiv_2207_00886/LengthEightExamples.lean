module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00886.Derivatives

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Self-Dual Codes of Length 8 and Balance Equation Elimination

This module formalizes Section 4.1 (*Binary Self-Dual Codes of Length 8*) of Vassil Yorgov,
*Derivatives of Complete Weight Enumerators and New Balance Principle of Binary Self-Dual Codes*
(`arXiv:2207.00886v1`):

1. **Candidate weight enumerators of binary self-dual codes of length 8**:
   every binary self-dual code $C$ of length $8$ satisfies $X K_8^T = 2^4 X$ with even weights and
   $A_0 = 1$, so its weight distribution belongs to the eight nonnegative integer solutions
   `length8Candidate a` ($a \in \{0, 1, \ldots, 7\}$), with $A_0 = A_8 = 1$, $A_6 = A_2 = a$,
   $A_4 = 14 - 2 A_2$, and $A_k = 0$ for all odd $k$.
2. **Parameterization table of $A_{k, 0}$ and $A_{k, 1}$ in terms of $y = A_{2, 0}$**:
   for any binary self-dual code $C$ of length $8$ and any coordinate $t \in \mathrm{Fin}\ 8$,
   setting $y = A_{2, 0}$ determines all values of $A_{k, 0}$ and $A_{k, 1}$:
   $A_{0, 0} = 1$, $A_{2, 0} = y$, $A_{4, 0} = \frac{1}{2} A_4 = 7 - A_2$,
   $A_{6, 0} = A_2 - y$, $A_{8, 0} = 0$, and $A_{0, 1} = 0$, $A_{2, 1} = A_2 - y$,
   $A_{4, 1} = \frac{1}{2} A_4 = 7 - A_2$, $A_{6, 1} = y$, $A_{8, 1} = 1$ (with $A_{k, \delta} = 0$
   for all odd $k$).
3. **Solving the balance equation for $y$ and eliminating six candidate weight enumerators**:
   substituting the parameterized table into the balance equation yields a linear equation in $y$
   over $\mathbb{Q}(\rho)$ whose unique solution for candidate $a \in \{0, 1, \ldots, 7\}$ is
   $y = \frac{3a}{4}$, giving the eight values
   $0, \frac{3}{4}, \frac{3}{2}, \frac{9}{4}, 3, \frac{15}{4}, \frac{9}{2}, \frac{21}{4}$.
   Since $y = A_{2, 0}$ is a nonnegative integer, only $a = 0$ ($W_a$, with $y = 0$) and $a = 4$
   ($W_b$, with $y = 3$) survive, and both are realized by the concrete self-dual codes
   `codeLength8A` and `codeLength8B`.

## Main declarations

* `Papers.arxiv_2207_00886.length8Candidate_injective`,
  `Papers.arxiv_2207_00886.exists_length8Candidate_of_isSelfDual`,
  `Papers.arxiv_2207_00886.existsUnique_length8Candidate_of_isSelfDual`:
  every binary self-dual code of length $8$ has weight distribution equal to `length8Candidate a`
  for a unique $a \in \mathrm{Fin}\ 8$.
* `Papers.arxiv_2207_00886.weightDistribution_length8_zero`,
  `Papers.arxiv_2207_00886.weightDistribution_length8_eight`,
  `Papers.arxiv_2207_00886.weightDistribution_length8_six`,
  `Papers.arxiv_2207_00886.weightDistribution_length8_four`,
  `Papers.arxiv_2207_00886.weightDistribution_length8_odd_eq_zero`:
  weight distribution relations for any binary self-dual code of length $8$.
* `Papers.arxiv_2207_00886.coordWeightDistribution_length8_zero_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_two_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_four_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_six_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_eight_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_zero_one`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_two_one`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_four_one`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_six_one`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_eight_one`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_odd_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_length8_odd_one`:
  the parameterization table of $A_{k, 0}$ and $A_{k, 1}$ in terms of $y = A_{2, 0}$.
* `Papers.arxiv_2207_00886.length8BalanceLHS`,
  `Papers.arxiv_2207_00886.length8BalanceRHS`,
  `Papers.arxiv_2207_00886.length8BalanceSolution`,
  `Papers.arxiv_2207_00886.length8BalanceSolution_values`,
  `Papers.arxiv_2207_00886.length8BalanceLHS_eq_RHS_iff`,
  `Papers.arxiv_2207_00886.length8BalanceLHS_eq_top_iff`,
  `Papers.arxiv_2207_00886.exists_nat_eq_length8BalanceSolution_iff`,
  `Papers.arxiv_2207_00886.four_mul_coordWeightDistribution_two_zero`:
  the balance equation in $y$, its eight rational solutions, and its integrality filter.
* `Papers.arxiv_2207_00886.weightDistribution_length8_isSelfDual_eq_A_or_B`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_codeLength8A_two_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_codeLength8B_two_zero`:
  elimination of all candidate weight enumerators except $W_a$ and $W_b$, and concrete realization
  of $y = 0$ and $y = 3$ on `codeLength8A` and `codeLength8B`.

## Source correspondence

* Section 4.1, lines 362–380 (Krawtchouk equation $X M = 2^4 X$ and the eight nonnegative integer
  solutions for length 8):
  `length8Candidate_injective`, `exists_length8Candidate_of_isSelfDual`,
  `existsUnique_length8Candidate_of_isSelfDual`, `weightDistribution_length8_zero`,
  `weightDistribution_length8_eight`, `weightDistribution_length8_six`,
  `weightDistribution_length8_four`, `weightDistribution_length8_odd_eq_zero`.
* Section 4.1, lines 382–391 (table of $A_{k, 0}$ and $A_{k, 1}$ in terms of $y = A_{2, 0}$):
  `coordWeightDistribution_length8_zero_zero`, `coordWeightDistribution_length8_two_zero`,
  `coordWeightDistribution_length8_two_mul_four_zero`,
  `coordWeightDistribution_length8_four_zero`, `coordWeightDistribution_length8_four_zero_eq_sub`,
  `coordWeightDistribution_length8_six_zero`, `coordWeightDistribution_length8_eight_zero`,
  `coordWeightDistribution_length8_odd_zero`, `coordWeightDistribution_length8_zero_one`,
  `coordWeightDistribution_length8_two_one`, `coordWeightDistribution_length8_two_mul_four_one`,
  `coordWeightDistribution_length8_four_one`, `coordWeightDistribution_length8_four_one_eq_sub`,
  `coordWeightDistribution_length8_six_one`, `coordWeightDistribution_length8_eight_one`,
  `coordWeightDistribution_length8_odd_one`.
* Section 4.1, lines 393–397 (solving the balance equation for $y$ across the eight candidate
  weight enumerators and eliminating all candidates except $W_a$ and $W_b$):
  `length8BalanceLHS`, `length8BalanceRHS`,
  `sum_coordWeightDistribution_one_eq_length8BalanceLHS`,
  `sum_coordWeightDistribution_zero_eq_length8BalanceRHS`,
  `length8BalanceSolution`, `length8BalanceSolution_values`,
  `length8BalanceLHS_eq_RHS_iff`, `length8BalanceLHS_eq_top_iff`,
  `exists_nat_eq_length8BalanceSolution_iff`, `four_mul_coordWeightDistribution_two_zero`,
  `weightDistribution_length8_isSelfDual_eq_A_or_B`,
  `coordWeightDistribution_codeLength8A_two_zero`,
  `coordWeightDistribution_codeLength8B_two_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Function Matrix Module TauCeti
open scoped QuadraticAlgebra

/-! ### 1. Weight distribution of a binary self-dual code of length 8 among the 8 candidates -/

/-- The candidate map `length8Candidate : Fin 8 → (Fin 9 → ℕ)` is injective because its entry at
index `2` recovers `a.1`. -/
theorem length8Candidate_injective : Function.Injective length8Candidate := by
  intro a b hab
  have h2 : length8Candidate a 2 = length8Candidate b 2 := congrFun hab 2
  exact Fin.ext h2

/-- In any binary self-dual code $C$ of length $8$, every odd weight $k$ has
$A_k = \mathrm{weightDistribution}(C, k) = 0$. -/
theorem weightDistribution_length8_odd_eq_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (k : ℕ) (hk : Odd k) :
    (C : Set (Fin 8 → ZMod 2)).weightDistribution k = 0 := by
  have heven : TauCeti.BinaryCode.IsEven C :=
    TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal
  by_contra hne
  obtain ⟨c, hc, hwt⟩ :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite (C : Set (Fin 8 → ZMod 2)))).mp hne
  have hceven : Even (hammingNorm c) := TauCeti.BinaryCode.isEven_iff.mp heven c hc
  rw [hwt] at hceven
  exact (Nat.not_even_iff_odd.mpr hk) hceven

/-- For any binary linear code $C$ of length $8$, $A_0 = 1$. -/
theorem weightDistribution_length8_zero (C : LinearCode (ZMod 2) (Fin 8)) :
    (C : Set (Fin 8 → ZMod 2)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero C.zero_mem

/-- Every binary self-dual code $C$ of length $8$ has weight distribution equal to one of the eight
nonnegative integer Krawtchouk eigenvectors `length8Candidate a` ($a \in \mathrm{Fin}\ 8$). -/
theorem exists_length8Candidate_of_isSelfDual
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    ∃ a : Fin 8,
      (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
        length8Candidate a := by
  refine (length8_even_krawtchouk_eigenvector_iff
    (X := fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1)
    (Set.weightDistribution_zero C.zero_mem)
    (fun i hi ↦ weightDistribution_length8_odd_eq_zero hC i.1 hi)).mp ?_
  exact weightDistribution_vecMul_krawtchoukMatrix_transpose C hC

/-- For any binary self-dual code $C$ of length $8$, there exists a unique $a \in \mathrm{Fin}\ 8$
such that the weight distribution of $C$ equals `length8Candidate a`. -/
theorem existsUnique_length8Candidate_of_isSelfDual
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    ∃! a : Fin 8,
      (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
        length8Candidate a := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  exact ⟨a, ha, fun b hb ↦ length8Candidate_injective (hb.symm.trans ha)⟩

/-- For any binary self-dual code $C$ of length $8$, the number $A_2$ of weight-$2$ codewords
satisfies $A_2 < 8$. -/
theorem weightDistribution_length8_two_lt_eight
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 < 8 := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  have h2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 :=
    congrFun ha 2
  rw [h2]
  exact a.2

/-- Explicit identification of the weight distribution of a binary self-dual code $C$ of length $8$
with `length8Candidate ⟨A_2, _⟩`. -/
theorem weightDistribution_eq_length8Candidate_of_isSelfDual
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
      length8Candidate
        ⟨(C : Set (Fin 8 → ZMod 2)).weightDistribution 2,
          weightDistribution_length8_two_lt_eight hC⟩ := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  have h2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 :=
    congrFun ha 2
  have ha_eq :
      (⟨(C : Set (Fin 8 → ZMod 2)).weightDistribution 2,
        weightDistribution_length8_two_lt_eight hC⟩ : Fin 8) = a :=
    Fin.ext h2
  rw [ha_eq, ha]

/-- For any binary self-dual code $C$ of length $8$, $A_8 = 1$. -/
theorem weightDistribution_length8_eight
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    (C : Set (Fin 8 → ZMod 2)).weightDistribution 8 = 1 := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  exact congrFun ha 8

/-- For any binary self-dual code $C$ of length $8$, $A_6 = A_2$. -/
theorem weightDistribution_length8_six
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    (C : Set (Fin 8 → ZMod 2)).weightDistribution 6 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  have h6 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 6 = a.1 := congrFun ha 6
  have h2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 := congrFun ha 2
  exact h6.trans h2.symm

/-- For any binary self-dual code $C$ of length $8$, $A_4 = 14 - 2 A_2$. -/
theorem weightDistribution_length8_four
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 =
      14 - 2 * (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  have h4 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 = 14 - 2 * a.1 := congrFun ha 4
  have h2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 := congrFun ha 2
  rw [h4, h2]

/-- Additive form of the relation between $A_2$ and $A_4$ for a binary self-dual code of length $8$:
$2 A_2 + A_4 = 14$. -/
theorem weightDistribution_length8_two_mul_two_add_four
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    2 * (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 +
        (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 = 14 := by
  have h4 := weightDistribution_length8_four hC
  have hlt := weightDistribution_length8_two_lt_eight hC
  omega

/-! ### 2. Parameterization table of $A_{k, 0}$ and $A_{k, 1}$ in terms of $y = A_{2, 0}$ -/

/-- For any binary self-dual code $C$ of length $8$, any coordinate $t \in \mathrm{Fin}\ 8$, and any
odd weight $k$, $A_{k, 0} = 0$. -/
theorem coordWeightDistribution_length8_odd_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) {k : ℕ} (hk : Odd k) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t k 0 = 0 := by
  have hsum := coordWeightDistribution_zero_add_one (C : Set (Fin 8 → ZMod 2)) t k
  rw [weightDistribution_length8_odd_eq_zero hC k hk] at hsum
  omega

/-- For any binary self-dual code $C$ of length $8$, any coordinate $t \in \mathrm{Fin}\ 8$, and any
odd weight $k$, $A_{k, 1} = 0$. -/
theorem coordWeightDistribution_length8_odd_one
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) {k : ℕ} (hk : Odd k) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t k 1 = 0 := by
  have hsum := coordWeightDistribution_zero_add_one (C : Set (Fin 8 → ZMod 2)) t k
  rw [weightDistribution_length8_odd_eq_zero hC k hk] at hsum
  omega

/-- Table entry $A_{0, 0} = 1$ for any binary linear code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_zero_zero
    (C : LinearCode (ZMod 2) (Fin 8)) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 0 0 = 1 :=
  coordWeightDistribution_zero_zero C.zero_mem t

/-- Table entry $A_{0, 1} = 0$ for any binary linear code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_zero_one
    (C : LinearCode (ZMod 2) (Fin 8)) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 0 1 = 0 :=
  coordWeightDistribution_zero_one (C : Set (Fin 8 → ZMod 2)) t

/-- Table entry $A_{2, 0} = A_2 - A_{2, 1}$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_two_zero
    (C : LinearCode (ZMod 2) (Fin 8)) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 -
        coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 1 := by
  have hsum := coordWeightDistribution_zero_add_one (C : Set (Fin 8 → ZMod 2)) t 2
  omega

/-- The parameter $y = A_{2, 0}$ satisfies $y \le A_2$ at every coordinate $t$. -/
theorem coordWeightDistribution_length8_two_zero_le
    (C : LinearCode (ZMod 2) (Fin 8)) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 ≤
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 := by
  have hsum := coordWeightDistribution_zero_add_one (C : Set (Fin 8 → ZMod 2)) t 2
  omega

/-- Table entry $A_{2, 1} = A_2 - y$ where $y = A_{2, 0}$. -/
theorem coordWeightDistribution_length8_two_one
    (C : LinearCode (ZMod 2) (Fin 8)) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 1 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 -
        coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 := by
  have hsum := coordWeightDistribution_zero_add_one (C : Set (Fin 8 → ZMod 2)) t 2
  omega

/-- At weight $k = 4$, complementation yields $A_{4, 1} = A_{4, 0}$. -/
theorem coordWeightDistribution_length8_four_one_eq_four_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 1 =
      coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 0 :=
  coordWeightDistribution_sub_one_eq_zero hC t (by decide : 4 ≤ 8)

/-- Table entry $2 A_{4, 0} = A_4$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_two_mul_four_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    2 * coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 0 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 := by
  have hsum := coordWeightDistribution_zero_add_one (C : Set (Fin 8 → ZMod 2)) t 4
  have heq := coordWeightDistribution_length8_four_one_eq_four_zero hC t
  omega

/-- Table entry $2 A_{4, 1} = A_4$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_two_mul_four_one
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    2 * coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 1 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 := by
  rw [coordWeightDistribution_length8_four_one_eq_four_zero hC t]
  exact coordWeightDistribution_length8_two_mul_four_zero hC t

/-- Table entry $A_{4, 0} = \frac{1}{2} A_4$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_four_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 0 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 / 2 := by
  have h := coordWeightDistribution_length8_two_mul_four_zero hC t
  omega

/-- Table entry $A_{4, 0} = 7 - A_2$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_four_zero_eq_sub
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 0 =
      7 - (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 := by
  have h2 := coordWeightDistribution_length8_two_mul_four_zero hC t
  have h4 := weightDistribution_length8_four hC
  omega

/-- Table entry $A_{4, 1} = \frac{1}{2} A_4$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_four_one
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 1 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 4 / 2 := by
  rw [coordWeightDistribution_length8_four_one_eq_four_zero hC t]
  exact coordWeightDistribution_length8_four_zero hC t

/-- Table entry $A_{4, 1} = 7 - A_2$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_four_one_eq_sub
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 4 1 =
      7 - (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 := by
  rw [coordWeightDistribution_length8_four_one_eq_four_zero hC t]
  exact coordWeightDistribution_length8_four_zero_eq_sub hC t

/-- Table entry $A_{6, 0} = A_2 - y$ where $y = A_{2, 0}$. -/
theorem coordWeightDistribution_length8_six_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 6 0 =
      (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 -
        coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 := by
  have h60 :
      coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 6 0 =
        coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 1 :=
    coordWeightDistribution_sub_zero_eq_one hC t (by decide : 2 ≤ 8)
  rw [h60, coordWeightDistribution_length8_two_one]

/-- Table entry $A_{6, 1} = y$ where $y = A_{2, 0}$. -/
theorem coordWeightDistribution_length8_six_one
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 6 1 =
      coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 :=
  coordWeightDistribution_sub_one_eq_zero hC t (by decide : 2 ≤ 8)

/-- Table entry $A_{8, 0} = 0$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_eight_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 8 0 = 0 := by
  have h80 :
      coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 8 0 =
        coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 0 1 :=
    coordWeightDistribution_sub_zero_eq_one hC t (by decide : 0 ≤ 8)
  rw [h80, coordWeightDistribution_zero_one]

/-- Table entry $A_{8, 1} = 1$ for a binary self-dual code $C$ of length $8$. -/
theorem coordWeightDistribution_length8_eight_one
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 8 1 = 1 := by
  have h81 :
      coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 8 1 =
        coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 0 0 :=
    coordWeightDistribution_sub_one_eq_zero hC t (by decide : 0 ≤ 8)
  rw [h81, coordWeightDistribution_zero_zero C.zero_mem]

/-! ### 3. Solving the balance equation for $y$ and eliminating six candidates -/

/-- The left-hand side $\sum_{k=0}^8 A_{k, 1} \rho^{k-1}$ of the length-$8$ balance equation
for candidate weight enumerator `length8Candidate a` ($A_2 = a$, $A_4 = 14 - 2a$) parameterized by
$y = A_{2, 0} \in \mathbb{Q}$:
$(a - y) \rho + (7 - a) \rho^3 + y \rho^5 + \rho^7$. -/
def length8BalanceLHS (a : Fin 8) (y : ℚ) : QSqrt2 :=
  (((a.1 : ℚ) - y : ℚ) : QSqrt2) * rho ^ (1 : ℤ) +
    ((7 - (a.1 : ℚ) : ℚ) : QSqrt2) * rho ^ (3 : ℤ) +
    (y : QSqrt2) * rho ^ (5 : ℤ) +
    (1 : QSqrt2) * rho ^ (7 : ℤ)

/-- Definitional expansion of `length8BalanceLHS`. -/
theorem length8BalanceLHS_def (a : Fin 8) (y : ℚ) :
    length8BalanceLHS a y =
      (((a.1 : ℚ) - y : ℚ) : QSqrt2) * rho ^ (1 : ℤ) +
        ((7 - (a.1 : ℚ) : ℚ) : QSqrt2) * rho ^ (3 : ℤ) +
        (y : QSqrt2) * rho ^ (5 : ℤ) +
        (1 : QSqrt2) * rho ^ (7 : ℤ) := rfl

/-- The right-hand side $\sum_{k=0}^8 A_{k, 0} \rho^{k+1}$ of the length-$8$ balance equation
for candidate weight enumerator `length8Candidate a` ($A_2 = a$, $A_4 = 14 - 2a$) parameterized by
$y = A_{2, 0} \in \mathbb{Q}$:
$\rho + y \rho^3 + (7 - a) \rho^5 + (a - y) \rho^7$. -/
def length8BalanceRHS (a : Fin 8) (y : ℚ) : QSqrt2 :=
  (1 : QSqrt2) * rho ^ (1 : ℤ) +
    (y : QSqrt2) * rho ^ (3 : ℤ) +
    ((7 - (a.1 : ℚ) : ℚ) : QSqrt2) * rho ^ (5 : ℤ) +
    (((a.1 : ℚ) - y : ℚ) : QSqrt2) * rho ^ (7 : ℤ)

/-- Definitional expansion of `length8BalanceRHS`. -/
theorem length8BalanceRHS_def (a : Fin 8) (y : ℚ) :
    length8BalanceRHS a y =
      (1 : QSqrt2) * rho ^ (1 : ℤ) +
        (y : QSqrt2) * rho ^ (3 : ℤ) +
        ((7 - (a.1 : ℚ) : ℚ) : QSqrt2) * rho ^ (5 : ℤ) +
        (((a.1 : ℚ) - y : ℚ) : QSqrt2) * rho ^ (7 : ℤ) := rfl

/-- For any binary self-dual code $C$ of length $8$ realizing `length8Candidate a` and any
coordinate $t \in \mathrm{Fin}\ 8$, the balance sum $\sum_{k=0}^8 A_{k, 1} \rho^{k-1}$ equals
`length8BalanceLHS a A_{2, 0}`. -/
theorem sum_coordWeightDistribution_one_eq_length8BalanceLHS
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (a : Fin 8)
    (ha : (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
      length8Candidate a) (t : Fin 8) :
    ∑ k ∈ Finset.range 9,
        (coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) =
      length8BalanceLHS a (coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 : ℚ) := by
  have hA2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 := congrFun ha 2
  have hle2 : coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 ≤ a.1 := by
    rw [← hA2]
    exact coordWeightDistribution_length8_two_zero_le C t
  have hle7 : a.1 ≤ 7 := Nat.lt_succ_iff.mp a.2
  have h0 := coordWeightDistribution_length8_zero_one C t
  have h1 := coordWeightDistribution_length8_odd_one hC t (k := 1) (by decide)
  have h2 := coordWeightDistribution_length8_two_one C t
  have h3 := coordWeightDistribution_length8_odd_one hC t (k := 3) (by decide)
  have h4 := coordWeightDistribution_length8_four_one_eq_sub hC t
  have h5 := coordWeightDistribution_length8_odd_one hC t (k := 5) (by decide)
  have h6 := coordWeightDistribution_length8_six_one hC t
  have h7 := coordWeightDistribution_length8_odd_one hC t (k := 7) (by decide)
  have h8 := coordWeightDistribution_length8_eight_one hC t
  rw [hA2] at h2 h4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, length8BalanceLHS_def,
    Nat.cast_sub hle2, Nat.cast_sub hle7, Nat.cast_zero, zero_mul, add_zero,
    Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
  norm_num

/-- For any binary self-dual code $C$ of length $8$ realizing `length8Candidate a` and any
coordinate $t \in \mathrm{Fin}\ 8$, the balance sum $\sum_{k=0}^8 A_{k, 0} \rho^{k+1}$ equals
`length8BalanceRHS a A_{2, 0}`. -/
theorem sum_coordWeightDistribution_zero_eq_length8BalanceRHS
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (a : Fin 8)
    (ha : (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
      length8Candidate a) (t : Fin 8) :
    ∑ k ∈ Finset.range 9,
        (coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t k 0 : QSqrt2) *
          rho ^ (k + 1) =
      length8BalanceRHS a (coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 : ℚ) := by
  have hA2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 := congrFun ha 2
  have hle2 : coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 ≤ a.1 := by
    rw [← hA2]
    exact coordWeightDistribution_length8_two_zero_le C t
  have hle7 : a.1 ≤ 7 := Nat.lt_succ_iff.mp a.2
  have h0 := coordWeightDistribution_length8_zero_zero C t
  have h1 := coordWeightDistribution_length8_odd_zero hC t (k := 1) (by decide)
  have h3 := coordWeightDistribution_length8_odd_zero hC t (k := 3) (by decide)
  have h4 := coordWeightDistribution_length8_four_zero_eq_sub hC t
  have h5 := coordWeightDistribution_length8_odd_zero hC t (k := 5) (by decide)
  have h6 := coordWeightDistribution_length8_six_zero hC t
  have h7 := coordWeightDistribution_length8_odd_zero hC t (k := 7) (by decide)
  have h8 := coordWeightDistribution_length8_eight_zero hC t
  rw [hA2] at h4 h6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h3, h4, h5, h6, h7, h8, length8BalanceRHS_def,
    Nat.cast_sub hle2, Nat.cast_sub hle7, Nat.cast_zero, zero_mul, add_zero,
    Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
  rfl

/-- The unique rational solution $y = \frac{3a}{4}$ of the length-$8$ balance equation for
candidate weight enumerator `length8Candidate a` ($a \in \mathrm{Fin}\ 8$). -/
def length8BalanceSolution (a : Fin 8) : ℚ :=
  (3 : ℚ) * (a.1 : ℚ) / 4

/-- Definitional expansion of `length8BalanceSolution`. -/
theorem length8BalanceSolution_def (a : Fin 8) :
    length8BalanceSolution a = (3 : ℚ) * (a.1 : ℚ) / 4 := rfl

/-- The eight rational values of $y$ obtained by solving the balance equation for each of the
eight candidate weight enumerators of length $8$:
$0, \frac{3}{4}, \frac{3}{2}, \frac{9}{4}, 3, \frac{15}{4}, \frac{9}{2}, \frac{21}{4}$. -/
theorem length8BalanceSolution_values :
    List.map length8BalanceSolution (List.finRange 8) =
      [0, 3 / 4, 3 / 2, 9 / 4, 3, 15 / 4, 9 / 2, 21 / 4] := by
  decide +kernel

private lemma rho_zpow_one : rho ^ (1 : ℤ) = ⟨-1, 1⟩ := by
  ext <;> simp

private lemma rho_zpow_three : rho ^ (3 : ℤ) = ⟨-7, 5⟩ := by
  change rho ^ (3 : ℕ) = ⟨-7, 5⟩
  ext <;> simp [pow_succ, rho_def] <;> norm_num

private lemma rho_zpow_five : rho ^ (5 : ℤ) = ⟨-41, 29⟩ := by
  change rho ^ (5 : ℕ) = ⟨-41, 29⟩
  ext <;> simp [pow_succ, rho_def] <;> norm_num

private lemma rho_zpow_seven : rho ^ (7 : ℤ) = ⟨-239, 169⟩ := by
  change rho ^ (7 : ℕ) = ⟨-239, 169⟩
  ext <;> simp [pow_succ, rho_def] <;> norm_num

/-- For each candidate $a \in \mathrm{Fin}\ 8$ and rational parameter $y \in \mathbb{Q}$, the
first balance equation `length8BalanceLHS a y = length8BalanceRHS a y` holds if and only if
$y = \frac{3a}{4}$ (`length8BalanceSolution a`). -/
theorem length8BalanceLHS_eq_RHS_iff (a : Fin 8) (y : ℚ) :
    length8BalanceLHS a y = length8BalanceRHS a y ↔ y = length8BalanceSolution a := by
  rw [length8BalanceLHS_def, length8BalanceRHS_def, length8BalanceSolution_def,
    rho_zpow_one, rho_zpow_three, rho_zpow_five, rho_zpow_seven, QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ratCast, QuadraticAlgebra.im_ratCast,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, Rat.cast_eq_id, id_eq]
  constructor
  · rintro ⟨hre, _⟩
    linarith
  · intro hy
    subst hy
    constructor <;> ring

private lemma sum_length8Candidate_rho_pow (a : Fin 8) :
    ∑ k : Fin 9, (length8Candidate a k : QSqrt2) * rho ^ (k : ℕ) =
      1 + (a.1 : QSqrt2) * rho ^ 2 + ((14 : QSqrt2) - 2 * (a.1 : QSqrt2)) * rho ^ 4 +
        (a.1 : QSqrt2) * rho ^ 6 + rho ^ 8 := by
  have h14 : ((14 - 2 * a.1 : ℕ) : QSqrt2) = (14 : QSqrt2) - 2 * (a.1 : QSqrt2) := by
    have hle7 : a.1 ≤ 7 := Nat.lt_succ_iff.mp a.2
    have h2a : 2 * a.1 ≤ 14 := by omega
    push_cast [Nat.cast_sub h2a]
    rfl
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last]
  change 0 + ((1 : ℕ) : QSqrt2) * rho ^ 0 +
      ((0 : ℕ) : QSqrt2) * rho ^ 1 +
      (a.1 : QSqrt2) * rho ^ 2 +
      ((0 : ℕ) : QSqrt2) * rho ^ 3 +
      ((14 - 2 * a.1 : ℕ) : QSqrt2) * rho ^ 4 +
      ((0 : ℕ) : QSqrt2) * rho ^ 5 +
      (a.1 : QSqrt2) * rho ^ 6 +
      ((0 : ℕ) : QSqrt2) * rho ^ 7 +
      ((1 : ℕ) : QSqrt2) * rho ^ 8 = _
  rw [h14]
  push_cast
  ring

/-- For each candidate $a \in \mathrm{Fin}\ 8$ and rational parameter $y \in \mathbb{Q}$, the
second balance equation
`length8BalanceLHS a y = ((1 + rho) / 4) * ∑ k : Fin 9, (length8Candidate a k) * rho ^ k`
holds if and only if $y = \frac{3a}{4}$ (`length8BalanceSolution a`). -/
theorem length8BalanceLHS_eq_top_iff (a : Fin 8) (y : ℚ) :
    length8BalanceLHS a y =
        ((1 + rho) / 4) *
          ∑ k : Fin 9, (length8Candidate a k : QSqrt2) * rho ^ (k : ℕ) ↔
      y = length8BalanceSolution a := by
  rw [sum_length8Candidate_rho_pow, length8BalanceLHS_def, length8BalanceSolution_def,
    rho_zpow_one, rho_zpow_three, rho_zpow_five, rho_zpow_seven]
  have hdiv : ((1 + rho) / 4 : QSqrt2) = ⟨0, 1 / 4⟩ := by
    ext <;> simp [rho_def, QuadraticAlgebra.norm_def]
  rw [hdiv, QuadraticAlgebra.ext_iff]
  simp only [pow_succ, pow_zero, rho_def, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat,
    one_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_ratCast, Rat.cast_eq_id, id_eq, mul_neg,
    mul_one, neg_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.im_ratCast, sub_self, mul_zero, add_zero, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat, zero_mul, one_div, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, zero_add,
    neg_zero]
  constructor
  · rintro ⟨hre, _⟩
    linarith
  · intro hy
    subst hy
    constructor <;> ring

/-- Among the eight rational solutions `length8BalanceSolution a` ($a \in \mathrm{Fin}\ 8$), only
$a = 0$ ($y = 0$) and $a = 4$ ($y = 3$) are nonnegative integers. -/
theorem exists_nat_eq_length8BalanceSolution_iff (a : Fin 8) :
    (∃ n : ℕ, (n : ℚ) = length8BalanceSolution a) ↔ a = 0 ∨ a = 4 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [length8BalanceSolution_def] at hn
    have h4 : 4 * (n : ℚ) = 3 * (a.1 : ℚ) := by linarith
    have h4n : 4 * n = 3 * a.1 := by exact_mod_cast h4
    have ha8 : a.1 < 8 := a.2
    have ha04 : a.1 = 0 ∨ a.1 = 4 := by omega
    rcases ha04 with h0 | h4
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h4)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [length8BalanceSolution_def]⟩
    · exact ⟨3, by simp [length8BalanceSolution_def]⟩

/-- For any binary self-dual code $C$ of length $8$ and any coordinate $t \in \mathrm{Fin}\ 8$,
the balance principle forces $4 A_{2, 0} = 3 A_2$. -/
theorem four_mul_coordWeightDistribution_two_zero
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) (t : Fin 8) :
    4 * coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 =
      3 * (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  have hA2 : (C : Set (Fin 8 → ZMod 2)).weightDistribution 2 = a.1 := congrFun ha 2
  have hbal := balance_principle_one_eq_zero hC t
  rw [sum_coordWeightDistribution_one_eq_length8BalanceLHS hC a ha t,
    sum_coordWeightDistribution_zero_eq_length8BalanceRHS hC a ha t,
    length8BalanceLHS_eq_RHS_iff, length8BalanceSolution_def] at hbal
  have hrat :
      (4 : ℚ) * (coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) t 2 0 : ℚ) =
        3 * (a.1 : ℚ) := by
    linarith
  rw [hA2]
  exact_mod_cast hrat

/-- **Main classification theorem of Section 4.1**:
applying the balance equation to the eight Krawtchouk candidate weight enumerators of length $8$
eliminates all candidates except $W_a = (1, 0, 0, 0, 14, 0, 0, 0, 1)$
(`length8WeightEnumeratorA`) and $W_b = (1, 0, 4, 0, 6, 0, 4, 0, 1)$
(`length8WeightEnumeratorB`). -/
theorem weightDistribution_length8_isSelfDual_eq_A_or_B
    {C : LinearCode (ZMod 2) (Fin 8)} (hC : C.IsSelfDual) :
    (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
        length8WeightEnumeratorA ∨
      (fun i : Fin 9 ↦ (C : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
        length8WeightEnumeratorB := by
  obtain ⟨a, ha⟩ := exists_length8Candidate_of_isSelfDual hC
  have hbal := balance_principle_one_eq_zero hC 0
  rw [sum_coordWeightDistribution_one_eq_length8BalanceLHS hC a ha 0,
    sum_coordWeightDistribution_zero_eq_length8BalanceRHS hC a ha 0,
    length8BalanceLHS_eq_RHS_iff] at hbal
  have ha04 : a = 0 ∨ a = 4 :=
    (exists_nat_eq_length8BalanceSolution_iff a).mp
      ⟨coordWeightDistribution (C : Set (Fin 8 → ZMod 2)) 0 2 0, hbal⟩
  rcases ha04 with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr ha

/-- At every coordinate $t \in \mathrm{Fin}\ 8$, the extended Hamming self-dual code `codeLength8A`
(realizing $W_a$) has $y = A_{2, 0} = 0$. -/
theorem coordWeightDistribution_codeLength8A_two_zero (t : Fin 8) :
    coordWeightDistribution (codeLength8A : Set (Fin 8 → ZMod 2)) t 2 0 = 0 := by
  have h4 := four_mul_coordWeightDistribution_two_zero isSelfDual_codeLength8A t
  have hA2 : (codeLength8A : Set (Fin 8 → ZMod 2)).weightDistribution 2 = 0 :=
    congrFun weightDistribution_codeLength8A 2
  rw [hA2] at h4
  omega

/-- At every coordinate $t \in \mathrm{Fin}\ 8$, the self-dual code `codeLength8B` ($i_2^4$,
realizing $W_b$) has $y = A_{2, 0} = 3$. -/
theorem coordWeightDistribution_codeLength8B_two_zero (t : Fin 8) :
    coordWeightDistribution (codeLength8B : Set (Fin 8 → ZMod 2)) t 2 0 = 3 := by
  have h4 := four_mul_coordWeightDistribution_two_zero isSelfDual_codeLength8B t
  have hA2 : (codeLength8B : Set (Fin 8 → ZMod 2)).weightDistribution 2 = 4 :=
    congrFun weightDistribution_codeLength8B 2
  rw [hA2] at h4
  omega

end Papers.arxiv_2207_00886
