module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_07071.CaseTwoReduction
public import Papers.arxiv_2201_07071.IntValuedPoly
public import Papers.arxiv_2201_07071.QOneThree

/-!
# Irreducible Characters of Degrees $1$, $q$, and $q^2$ in $U_n(\mathbf{F}_q)$, $P_{n, 2}$, and
$Q_{n, 1, 3}$

This module formalizes Sections 4, 5, and the remainder of Section 6 of Maria Loukaki's paper
(`arXiv:2201.07071v1`):

1. **Linear characters of pattern subgroups (Section 4)**: `N_1(P_{n, i}) = q^{n - 1}` for
   `i + 1 < n` (`\label{s4.3}`), the boundary count `N_1(P_{n, n}) = q^{n - 2}` for `n ≥ 2`,
   `N_1(Q_{n, i, j})` equal to `q^{n - 1}` (`i + 1 = j`) or `q^n` (`i + 1 < j`) when `j < n`
   (`\label{hg}`), together with the `j = n` boundary drop (`q^{n - 2}` / `q^{n - 1}`) witnessed on
   both `Q_{5, 2, 5}` (which satisfies the literal range `1 < i < j - 1 ≤ n - 1` of the paper) and
   `Q_{4, 1, 4}`.
2. **Degree-`q` characters of `U_n(F_q)` (Section 5)**: vanishing for `n < 3`, base values
   `N_q(U_3) = q - 1` and `N_q(U_4) = q(q - 1)(q + 1)`, the recurrence
   `N_q(U_n) = q N_q(U_{n - 1}) + q^{n - 2}(q - 1)` for `n ≥ 4` (`\label{eq.k=q}`), and exact
   agreement with `Papers.«arxiv-2201.07071».degOnePoly` and
   `Papers.«arxiv-2201.07071».degOneShiftPoly` for every `n : ℕ`.
3. **Degree-`q^2` characters of `U_n(F_q)` and degree-`q` characters of `P_{n, 2}` (Section 5)**:
   vanishing for `n < 4`, base values `N_{q^2}(U_4) = q(q - 1)` and
   `N_{q^2}(U_5) = q(q - 1)(2 q^2 + q - 1)`, the recurrence (`\label{k=q^2.rec}`) for `n ≥ 6`, exact
   agreement (`\label{k=q^2}`) with `Papers.«arxiv-2201.07071».degTwoPoly` and
   `Papers.«arxiv-2201.07071».degTwoShiftPoly` for
   every `n : ℕ`, the splitting identity (`\label{e10}`) for `n ≥ 5`, `N_q(P_{4, 2}) = q(q^2 - 1)`
   (`\label{nqp42}`), and `N_q(P_{n - 1, 2}) = q^{n - 4}(q - 1)(q^2 + (n - 5) q + 1)` for `n ≥ 6`
   (`\label{nqpn2}`).
4. **Degree-`q` characters of `Q_{n, 1, 3}` (Section 6)**: `N_q(Q_{5, 1, 3}) = q^3(q^2 - 1)`
   (`\label{nq513}`) and `N_q(Q_{n, 1, 3}) = q^{n - 2}(q - 1)(q^2 + (n - 5) q + 1)` for `n ≥ 6`
   (`\label{nq13}`).

## Main declarations

* `Papers.«arxiv-2201.07071».numIrredChar_one_trivialColSubgroup`,
  `Papers.«arxiv-2201.07071».numIrredChar_one_trivialColSubgroup_last`,
  `Papers.«arxiv-2201.07071».numIrredChar_one_qSubgroup`,
  `Papers.«arxiv-2201.07071».numIrredChar_one_qSubgroup_last`,
  `Papers.«arxiv-2201.07071».numIrredChar_one_qSubgroup_five_one_four`,
  `Papers.«arxiv-2201.07071».numIrredChar_one_qSubgroup_four_zero_three`: degree-`1` character
  counts of `P_{n, i}` and `Q_{n, i_1, i_2}` and boundary witnesses.
* `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup_of_lt_three`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup_three`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup_rec`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup_four`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup_eq_eval_degOnePoly`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_upperUnitriangularGroup_eq_degOneShiftPoly`:
  recursive and closed formulas for `N_q(U_n(F))`.
* `Papers.«arxiv-2201.07071».numIrredChar_sq_upperUnitriangularGroup_of_lt_four`,
  `Papers.«arxiv-2201.07071».numIrredChar_sq_upperUnitriangularGroup_four`,
  `Papers.«arxiv-2201.07071».numIrredChar_sq_upperUnitriangularGroup_five`,
  `Papers.«arxiv-2201.07071».numIrredChar_sq_upperUnitriangularGroup_rec`,
  `Papers.«arxiv-2201.07071».numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly`,
  `Papers.«arxiv-2201.07071».numIrredChar_sq_upperUnitriangularGroup_eq_degTwoShiftPoly`:
  recursive and closed formulas for `N_{q^2}(U_n(F))`.
* `Papers.«arxiv-2201.07071».numIrredChar_sq_eq_rec_trivialColSubgroup`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_trivialColSubgroup_four_one`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_trivialColSubgroup_pred_one`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_qSubgroup_five_zero_two`,
  `Papers.«arxiv-2201.07071».numIrredChar_card_qSubgroup_zero_two_of_six_le`:
  character-count formulas for `N_q(P_{n, 2})` and `N_q(Q_{n, 1, 3})`.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`:
  - Section 4 (`\label{s4.3}`, `\label{hg}`): `numIrredChar_one_trivialColSubgroup`,
    `numIrredChar_one_trivialColSubgroup_last`, `numIrredChar_one_qSubgroup`,
    `numIrredChar_one_qSubgroup_last`, `numIrredChar_one_qSubgroup_five_one_four`,
    `numIrredChar_one_qSubgroup_four_zero_three`.
  - Section 5 (`\label{eq.k=q}`): `numIrredChar_card_upperUnitriangularGroup_three`,
    `numIrredChar_card_upperUnitriangularGroup_four`,
    `numIrredChar_card_upperUnitriangularGroup_rec`,
    `numIrredChar_card_upperUnitriangularGroup`,
    `numIrredChar_card_upperUnitriangularGroup_eq_eval_degOnePoly`.
  - Section 5 (`\label{k=q^2.rec}`, `\label{k=q^2}`, `\label{e10}`, `\label{nqp42}`,
    `\label{nqpn2}`): `numIrredChar_sq_upperUnitriangularGroup_five`,
    `numIrredChar_sq_upperUnitriangularGroup_rec`,
    `numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly`,
    `numIrredChar_sq_eq_rec_trivialColSubgroup`,
    `numIrredChar_card_trivialColSubgroup_four_one`,
    `numIrredChar_card_trivialColSubgroup_pred_one`.
  - Section 6 (`\label{nq513}`, `\label{nq13}`):
    `numIrredChar_card_qSubgroup_five_zero_two`, `numIrredChar_card_qSubgroup_zero_two_of_six_le`.

## Formalization notes

* In `arXiv:2201.07071v1`, Section 4 (`\label{hg}`, lines 449–458), the condition
  `1 < i < j - 1 ≤ n - 1` (1-indexed) omits `i = 1` (although the formula is later applied to
  `Q_{n - 2, 1, 3}` and `Q_{n - 2, 1, 4}`) and includes the endpoint `j = n`, where the minimal
  pair `(j - 1, j + 1)` falls outside `{1, ..., n}` and the linear character count drops by `q` to
  `q^{n - 1}` (witnessed under the paper's exact condition `1 < i < j - 1 ≤ n - 1` on `Q_{5, 2, 5}`
  by `numIrredChar_one_qSubgroup_five_one_four`). The stated counts `q^{n - 1}` (`i = j - 1`) and
  `q^n` (`i < j - 1`) hold for all `1 ≤ i < j ≤ n - 1` (`numIrredChar_one_qSubgroup`), while at
  `j = n` (`n ≥ 3`) the sharp count is `q^{n - 2}` / `q^{n - 1}`
  (`numIrredChar_one_qSubgroup_last`).
-/

public section

namespace Papers.arxiv_2201_07071

open Polynomial TauCeti TauCeti.UpperUnitriangularGroup
open scoped Papers.arxiv_2201_07071

/-! ### 1. Linear Characters of $P_{n, i}$ and $Q_{n, i_1, i_2}$ (Section 4) -/

section LinearPatternCount

variable {F : Type*} [Ring F] [Fintype F]

/-- **Linear character count of `P_{n, i}`** (`\label{s4.3}`): for `i.val + 1 < n` (1-indexed
`1 ≤ i ≤ n - 1`) and any finite ring `F` of order `q`, `N_1(P_{n, i}) = q ^ (n - 1)`. -/
theorem numIrredChar_one_trivialColSubgroup {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    numIrredCharOfDegree (trivialColSubgroup n i F) 1 = Fintype.card F ^ (n - 1) := by
  rw [numIrredCharOfDegree_one_eq_index_commutator, index_commutator_trivialColSubgroup hi]

/-- **Boundary linear character count of `P_{n, n}`**: for `2 ≤ n` and `i.val + 1 = n` (1-indexed
`i = n`), `N_1(P_{n, n}) = q ^ (n - 2)`. -/
theorem numIrredChar_one_trivialColSubgroup_last {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val + 1 = n) :
    numIrredCharOfDegree (trivialColSubgroup n i F) 1 = Fintype.card F ^ (n - 2) := by
  rw [numIrredCharOfDegree_one_eq_index_commutator,
    index_commutator_trivialColSubgroup_last hn hi]

/-- **Linear character count of `Q_{n, i_1, i_2}`** (`\label{hg}`): for `i_1 < i_2` with
`i_2.val + 1 < n` (1-indexed `1 ≤ i < j ≤ n - 1`) and any finite ring `F` of order `q`,
`N_1(Q_{n, i_1, i_2}) = q ^ (n - 1)` if `i_1.val + 1 = i_2.val` and `q ^ n` otherwise. -/
theorem numIrredChar_one_qSubgroup {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) (hi₂ : i₂.val + 1 < n) :
    numIrredCharOfDegree (qSubgroup n i₁ i₂ h F) 1 =
      if i₁.val + 1 = i₂.val then Fintype.card F ^ (n - 1) else Fintype.card F ^ n := by
  rw [numIrredCharOfDegree_one_eq_index_commutator, index_commutator_qSubgroup h hi₂]

/-- **Boundary linear character count of `Q_{n, i_1, n}`**: for `3 ≤ n` and `i_2.val + 1 = n`
(1-indexed `j = n`), `N_1(Q_{n, i_1, n}) = q ^ (n - 2)` if `i_1.val + 1 = i_2.val` and
`q ^ (n - 1)` otherwise. -/
theorem numIrredChar_one_qSubgroup_last {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ < i₂) (hn : 3 ≤ n)
    (hi₂ : i₂.val + 1 = n) :
    numIrredCharOfDegree (qSubgroup n i₁ i₂ h F) 1 =
      if i₁.val + 1 = i₂.val then Fintype.card F ^ (n - 2) else Fintype.card F ^ (n - 1) := by
  rw [numIrredCharOfDegree_one_eq_index_commutator,
    index_commutator_qSubgroup_last h hn hi₂]

/-- Boundary witness for `\label{hg}` satisfying `1 < i < j - 1 ≤ n - 1` (`n = 5, i = 2, j = 5`,
0-indexed `Q_{5, 1, 4}`): for every nontrivial finite ring `F`,
`N_1(Q_{5, 2, 5}) = |F| ^ 4 ≠ |F| ^ 5`. -/
theorem numIrredChar_one_qSubgroup_five_one_four [Nontrivial F] :
    numIrredCharOfDegree
        (qSubgroup 5 ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) F) 1 =
      Fintype.card F ^ 4 ∧
    numIrredCharOfDegree
        (qSubgroup 5 ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) F) 1 ≠
      Fintype.card F ^ 5 := by
  have hval :
      numIrredCharOfDegree
          (qSubgroup 5 ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) F) 1 =
        Fintype.card F ^ 4 := by
    simpa using numIrredChar_one_qSubgroup_last (F := F) (n := 5) (i₁ := ⟨1, by decide⟩)
      (i₂ := ⟨4, by decide⟩) (by decide) (by decide) rfl
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card (by decide : 4 < 5)).ne

/-- Boundary witness for `Q_{4, 1, 4}` (0-indexed `Q_{4, 0, 3}`): for every nontrivial finite ring
`F`, `N_1(Q_{4, 1, 4}) = |F| ^ 3 ≠ |F| ^ 4`. -/
theorem numIrredChar_one_qSubgroup_four_zero_three [Nontrivial F] :
    numIrredCharOfDegree
        (qSubgroup 4 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) F) 1 =
      Fintype.card F ^ 3 ∧
    numIrredCharOfDegree
        (qSubgroup 4 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) F) 1 ≠
      Fintype.card F ^ 4 := by
  simpa only [numIrredCharOfDegree_one_eq_index_commutator] using
    index_commutator_qSubgroup_four_zero_three (F := F)

end LinearPatternCount

/-! ### 2. Degree-$q$ Irreducible Characters of $U_n(\mathbf{F}_q)$ (Section 5, $e = 1$) -/

section DegreeOne

private lemma upperUnitriangularGroup_fin_zero_subsingleton (F : Type*) [Ring F] :
    Subsingleton (upperUnitriangularGroup (Fin 0) F) where
  allEq _ _ := UpperUnitriangularGroup.ext fun _ _ _ ↦ by omega

private lemma numIrredChar_eq_zero_of_lt_three_of_ne_one {F : Type*} [Ring F] [Finite F]
    {n k : ℕ} (hn : n < 3) (hk : k ≠ 1) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k = 0 := by
  have hcomm : IsMulCommutative (upperUnitriangularGroup (Fin n) F) := by
    interval_cases n
    · have _ := upperUnitriangularGroup_fin_zero_subsingleton F
      exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · infer_instance
  exact numIrredCharOfDegree_eq_zero_of_isMulCommutative_of_ne_one hk

variable {F : Type*} [Field F] [Fintype F]

/-- For `n < 3`, `U_n(F)` is abelian and hence has no irreducible characters of degree `q`:
`N_q(U_n(F)) = 0`. -/
theorem numIrredChar_card_upperUnitriangularGroup_of_lt_three {n : ℕ} (hn : n < 3) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F) = 0 :=
  numIrredChar_eq_zero_of_lt_three_of_ne_one hn Fintype.one_lt_card.ne'

/-- For any finite field `F` of cardinality `q`, `N_q(U_3(F)) = q - 1`. -/
theorem numIrredChar_card_upperUnitriangularGroup_three :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 3) F) (Fintype.card F) =
      Fintype.card F - 1 := by
  have hsplit := numIrredChar_case1_split (F := F) (n := 3) (by decide) (Fintype.card F)
  have hz : numIrredCharOfDegree (upperUnitriangularGroup (Fin (3 - 1)) F)
      (Fintype.card F) = 0 :=
    numIrredChar_card_upperUnitriangularGroup_of_lt_three (by decide)
  have hS : (Finset.univ : Finset (Fin 2)).filter (0 < ·.val) = {Fin.last 1} := by decide
  have hterm :
      numIrredCharDiv (trivialColSubgroup 2 (Fin.last 1) F) (Fintype.card F)
          (Fintype.card F ^ (Fin.last 1).val) = 1 := by
    rw [Fin.val_last, pow_one, numIrredCharDiv_of_dvd _ dvd_rfl, Nat.div_self Fintype.card_pos,
      numIrredCharOfDegree_congr (trivialColSubgroupLastEquiv 1 F) 1]
    exact numIrredChar_one_upperUnitriangularGroup le_rfl
  rw [show (3 - 1 : ℕ) = 2 by decide] at hsplit
  rw [hsplit, hz, mul_zero, zero_add, hS, Finset.sum_singleton, hterm, mul_one]

/-- **Degree-`q` character recurrence** (`\label{eq.k=q}`): for `4 ≤ n` and any finite field `F` of
cardinality `q`, `N_q(U_n(F)) = q * N_q(U_{n - 1}(F)) + q ^ (n - 2) * (q - 1)`. -/
theorem numIrredChar_card_upperUnitriangularGroup_rec {n : ℕ} (hn : 4 ≤ n) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F) =
      Fintype.card F *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F) (Fintype.card F) +
        Fintype.card F ^ (n - 2) * (Fintype.card F - 1) := by
  have hsplit := numIrredChar_case1_split (F := F) (n := n) (by omega) (Fintype.card F)
  let S := (Finset.univ : Finset (Fin (n - 1))).filter (0 < ·.val)
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hi₁ : i₁ ∈ S := by
    simp only [S, i₁, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hsum :
      ∑ i ∈ S, numIrredCharDiv (trivialColSubgroup (n - 1) i F) (Fintype.card F)
          (Fintype.card F ^ i.val) =
        Fintype.card F ^ (n - 2) := by
    rw [← Finset.add_sum_erase S _ hi₁]
    have hrest :
        ∑ i ∈ S.erase i₁, numIrredCharDiv (trivialColSubgroup (n - 1) i F) (Fintype.card F)
            (Fintype.card F ^ i.val) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiS := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hine : i.val ≠ 1 := fun h1 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h1)
      have hge : 1 < i.val := by omega
      exact numIrredCharDiv_of_not_dvd _ (Nat.not_dvd_of_pos_of_lt Fintype.card_pos
        (by simpa only [pow_one] using Nat.pow_lt_pow_right Fintype.one_lt_card hge))
    have hmain :
        numIrredCharDiv (trivialColSubgroup (n - 1) i₁ F) (Fintype.card F)
            (Fintype.card F ^ i₁.val) =
          Fintype.card F ^ (n - 2) := by
      rw [show i₁.val = 1 by rfl, pow_one, numIrredCharDiv_of_dvd _ dvd_rfl,
        Nat.div_self Fintype.card_pos,
        numIrredChar_one_trivialColSubgroup (by change 1 + 1 < n - 1; omega),
        show n - 1 - 1 = n - 2 by omega]
    rw [hmain, hrest, add_zero]
  rw [hsplit]
  change Fintype.card F * _ + (Fintype.card F - 1) * (∑ i ∈ S, _) = _
  rw [hsum, mul_comm (Fintype.card F - 1)]

/-- For any finite field `F` of cardinality `q`, `N_q(U_4(F)) = q * (q - 1) * (q + 1)`. -/
theorem numIrredChar_card_upperUnitriangularGroup_four :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 4) F) (Fintype.card F) =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  rw [numIrredChar_card_upperUnitriangularGroup_rec (by decide : 4 ≤ 4),
    show 4 - 1 = 3 by decide, show 4 - 2 = 2 by decide,
    numIrredChar_card_upperUnitriangularGroup_three]
  ring

/-- Closed integer evaluation formula for `N_q(U_n(F))`: agrees with
`(degOnePoly n).eval (Fintype.card F : ℤ)` for every `n : ℕ`. -/
theorem numIrredChar_card_upperUnitriangularGroup_eq_eval_degOnePoly (n : ℕ) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F) : ℤ) =
      (degOnePoly n).eval (Fintype.card F : ℤ) := by
  rcases lt_or_ge n 3 with hn3 | hn3
  · rw [numIrredChar_card_upperUnitriangularGroup_of_lt_three hn3,
      degOnePoly_of_lt_three hn3, Polynomial.eval_zero, Nat.cast_zero]
  · induction n, hn3 using Nat.le_induction with
    | base =>
        rw [numIrredChar_card_upperUnitriangularGroup_three, eval_degOnePoly_three,
          Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
    | succ m _ ih =>
        have hm4 : 4 ≤ m + 1 := by omega
        have hrec := numIrredChar_card_upperUnitriangularGroup_rec (F := F) hm4
        have hz := congrArg (Nat.cast : ℕ → ℤ) hrec
        have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
          Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
        rw [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] at hz
        push_cast [hsub] at hz
        rw [hz, ih, eval_degOnePoly_recurrence hm4, Nat.add_sub_cancel,
          show m + 1 - 2 = m - 1 by omega]

/-- Explicit closed `ℕ` formula for `N_q(U_n(F))` when `3 ≤ n`:
`N_q(U_n(F)) = q ^ (n - 3) * (q - 1) * ((n - 3) * q + 1)`. -/
theorem numIrredChar_card_upperUnitriangularGroup {n : ℕ} (hn : 3 ≤ n) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F) =
      Fintype.card F ^ (n - 3) * (Fintype.card F - 1) * ((n - 3) * Fintype.card F + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [numIrredChar_card_upperUnitriangularGroup_eq_eval_degOnePoly, eval_degOnePoly hn]
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  push_cast [hsub]
  rfl

/-- Shifted polynomial evaluation formula for `N_q(U_n(F))` in `t = q - 1` for every `n : ℕ`. -/
theorem numIrredChar_card_upperUnitriangularGroup_eq_degOneShiftPoly (n : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F) =
      (degOneShiftPoly n).eval (Fintype.card F - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [numIrredChar_card_upperUnitriangularGroup_eq_eval_degOnePoly,
    eval_degOneShiftPoly_eq_eval_degOnePoly n
      (Nat.one_le_of_lt Fintype.one_lt_card)]

end DegreeOne

/-! ### 3. Degree-$q^2$ Irreducible Characters of $U_n(\mathbf{F}_q)$ and $N_q(P_{n, 2})$
(Section 5, $e = 2$) -/

section DegreeTwo

variable {F : Type*} [Field F] [Fintype F]

private lemma numIrredCharDiv_pow_of_lt {G : Type*} [Group G] [Finite G]
    (q : ℕ) (hq : 1 < q) {a b : ℕ} (hab : a < b) :
    numIrredCharDiv G (q ^ a) (q ^ b) = 0 :=
  numIrredCharDiv_of_not_dvd G
    (Nat.not_dvd_of_pos_of_lt (pow_pos (by omega) a) (Nat.pow_lt_pow_right hq hab))

private lemma numIrredCharDiv_sq_self (G : Type*) [Group G] [Finite G]
    (q : ℕ) (hq : 1 < q) :
    numIrredCharDiv G (q ^ 2) q = numIrredCharOfDegree G q := by
  rw [show numIrredCharDiv G (q ^ 2) q = numIrredCharDiv G (q ^ 2) (q ^ 1) by rw [pow_one],
    numIrredCharDiv_pow_pow G hq 2 1, ite_eq_left (by decide), show 2 - 1 = 1 by decide, pow_one]

/-- Helper: in `numIrredChar_case2_eq_s4` at `k = q ^ e` with `e ≤ 3`, the interior
`P_{n - 2, i_1} ⊓ P_{n - 2, i_2}` sum vanishes for every `n ≥ 5`. -/
theorem sum_trivialColSubgroup_inf_pow_eq_zero_of_le_three (n : ℕ) {e : ℕ} (he : e ≤ 3) :
    ∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
        (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < n - 2),
      (numIrredCharDiv
        (trivialColSubgroup (n - 2) p.1 F ⊓ trivialColSubgroup (n - 2) p.2 F : Subgroup _)
        (Fintype.card F ^ e) (Fintype.card F ^ (p.1.val + p.2.val + 1)) : ℤ) = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' := (Finset.mem_filter.mp hp).2
  have hp21 : p.2.val < p.1.val := hp'.2.1
  have hlt : e < p.1.val + p.2.val + 1 := by omega
  rw [numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card hlt, Nat.cast_zero]

/-- For `n < 4`, `N_{q^2}(U_n(F)) = 0`. -/
theorem numIrredChar_sq_upperUnitriangularGroup_of_lt_four {n : ℕ} (hn : n < 4) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 2) = 0 := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hn3 | rfl
  · exact numIrredChar_eq_zero_of_lt_three_of_ne_one hn3
      (Nat.pow_lt_pow_right Fintype.one_lt_card (by decide : 0 < 2)).ne'
  · have hsplit := numIrredChar_case1_split (F := F) (n := 3) (by decide) (Fintype.card F ^ 2)
    have hz : numIrredCharOfDegree (upperUnitriangularGroup (Fin 2) F)
        (Fintype.card F ^ 2) = 0 :=
      numIrredChar_eq_zero_of_lt_three_of_ne_one (by decide)
        (Nat.pow_lt_pow_right Fintype.one_lt_card (by decide : 0 < 2)).ne'
    have hS : (Finset.univ : Finset (Fin 2)).filter (0 < ·.val) = {Fin.last 1} := by decide
    have hterm :
        numIrredCharDiv (trivialColSubgroup 2 (Fin.last 1) F) (Fintype.card F ^ 2)
            (Fintype.card F ^ (Fin.last 1).val) = 0 := by
      rw [Fin.val_last, numIrredCharDiv_pow_pow _ Fintype.one_lt_card 2 1,
        ite_eq_left (by decide), show 2 - 1 = 1 by decide, pow_one,
        numIrredCharOfDegree_congr (trivialColSubgroupLastEquiv 1 F) (Fintype.card F)]
      exact numIrredCharOfDegree_eq_zero_of_isMulCommutative_of_ne_one
        Fintype.one_lt_card.ne'
    rw [show (3 - 1 : ℕ) = 2 by decide] at hsplit
    rw [hsplit, hz, mul_zero, zero_add, hS, Finset.sum_singleton, hterm, mul_zero]

/-- For any finite field `F` of cardinality `q`, `N_{q^2}(U_4(F)) = q * (q - 1)`. -/
theorem numIrredChar_sq_upperUnitriangularGroup_four :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 4) F) (Fintype.card F ^ 2) =
      Fintype.card F * (Fintype.card F - 1) := by
  have hs3 := numIrredChar_case2_eq_s3 (F := F) (n := 4) (by decide) (Fintype.card F ^ 2)
  rw [show (4 - 1 : ℕ) = 3 by decide, show (4 - 2 : ℕ) = 2 by decide] at hs3
  have hz3 : numIrredCharOfDegree (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 2) = 0 :=
    numIrredChar_sq_upperUnitriangularGroup_of_lt_four (by decide)
  have hd3 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 2) (Fintype.card F) = Fintype.card F - 1 := by
    rw [numIrredCharDiv_sq_self _ _ Fintype.one_lt_card,
      numIrredChar_card_upperUnitriangularGroup_three]
  have hd2 : numIrredCharDiv (upperUnitriangularGroup (Fin 2) F)
      (Fintype.card F ^ 2) (Fintype.card F) = 0 := by
    rw [numIrredCharDiv_sq_self _ _ Fintype.one_lt_card,
      numIrredChar_card_upperUnitriangularGroup_of_lt_three (by decide)]
  have hSgt : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.2 < p.1) =
      {((1 : Fin 2), (0 : Fin 2))} := by decide
  have hSlt : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by decide
  have hgt_term :
      numIrredCharDiv (trivialColSubgroup 2 (1 : Fin 2) F ⊓
          trivialColSubgroup 2 (0 : Fin 2) F : Subgroup _)
        (Fintype.card F ^ 2) (Fintype.card F ^ ((1 : Fin 2).val + (0 : Fin 2).val + 1)) = 1 := by
    have heqv :
        ((trivialColSubgroup 2 (1 : Fin 2) F ⊓ trivialColSubgroup 2 (0 : Fin 2) F : Subgroup _) :
            Type _) ≃*
          upperUnitriangularGroup (Fin 1) F := by
      have hz0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
      have hl1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [hz0, trivialColSubgroup_zero_eq_top (by decide), inf_top_eq, hl1]
      exact trivialColSubgroupLastEquiv 1 F
    rw [show (1 : Fin 2).val + (0 : Fin 2).val + 1 = 2 by decide,
      numIrredCharDiv_of_dvd _ dvd_rfl, Nat.div_self (pow_pos Fintype.card_pos 2),
      numIrredCharOfDegree_congr heqv 1]
    exact numIrredChar_one_upperUnitriangularGroup le_rfl
  have hlt_term :
      (if h : (0 : Fin 2) < (1 : Fin 2) then
        (numIrredCharDiv (qSubgroup 2 (0 : Fin 2) (1 : Fin 2) h F) (Fintype.card F ^ 2)
          (Fintype.card F ^ ((0 : Fin 2).val + (1 : Fin 2).val)) : ℤ)
      else 0) = 0 := by
    have h01 : (0 : Fin 2) < (1 : Fin 2) := by decide
    rw [dite_eq_left h01, show (0 : Fin 2).val + (1 : Fin 2).val = 1 by decide, pow_one]
    have heqv : qSubgroup 2 (0 : Fin 2) (1 : Fin 2) h01 F ≃*
        upperUnitriangularGroup (Fin 2) F :=
      (MulEquiv.subgroupCongr (qSubgroup_zero_one_eq_top (by decide) F)).trans Subgroup.topEquiv
    rw [numIrredCharDiv_congr heqv (Fintype.card F ^ 2) (Fintype.card F), hd2, Nat.cast_zero]
  rw [hz3, hd3, hd2, hSgt, hSlt, Finset.sum_singleton, Finset.sum_singleton, hgt_term,
    hlt_term] at hs3
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub] at hs3 ⊢
  rw [hs3]
  ring

/-- For any finite field `F` of cardinality `q`,
`N_{q^2}(U_5(F)) = q * (q - 1) * (2 * q^2 + q - 1)`. -/
theorem numIrredChar_sq_upperUnitriangularGroup_five :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin 5) F) (Fintype.card F ^ 2) =
      Fintype.card F * (Fintype.card F - 1) * (2 * Fintype.card F ^ 2 + Fintype.card F - 1) := by
  have hs4 := numIrredChar_case2_eq_s4 (F := F) (n := 5) (by decide) (Fintype.card F ^ 2)
  rw [show (5 - 1 : ℕ) = 4 by decide, show (5 - 2 : ℕ) = 3 by decide,
    show (5 - 3 : ℕ) = 2 by decide] at hs4
  have hSP : (Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < 3) = ∅ := by decide
  have hSQ : (Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < 3 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)) = ∅ := by decide
  have h42 : numIrredCharOfDegree (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 2) = Fintype.card F * (Fintype.card F - 1) :=
    numIrredChar_sq_upperUnitriangularGroup_four
  have hd4 : numIrredCharDiv (upperUnitriangularGroup (Fin 4) F)
      (Fintype.card F ^ 2) (Fintype.card F) =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
    rw [numIrredCharDiv_sq_self _ _ Fintype.one_lt_card,
      numIrredChar_card_upperUnitriangularGroup_four]
  have hd3 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 2) (Fintype.card F) = Fintype.card F - 1 := by
    rw [numIrredCharDiv_sq_self _ _ Fintype.one_lt_card,
      numIrredChar_card_upperUnitriangularGroup_three]
  have hd33 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ 3) = 0 :=
    numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by decide : 2 < 3)
  have hd23 : numIrredCharDiv (upperUnitriangularGroup (Fin 2) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ 3) = 0 :=
    numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by decide : 2 < 3)
  have hd32 : numIrredCharDiv (upperUnitriangularGroup (Fin 3) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ 2) = Fintype.card F ^ 2 := by
    rw [numIrredCharDiv_of_dvd _ dvd_rfl, Nat.div_self (pow_pos Fintype.card_pos 2),
      numIrredChar_one_upperUnitriangularGroup (by decide)]
  have hd22 : numIrredCharDiv (upperUnitriangularGroup (Fin 2) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ 2) = Fintype.card F := by
    rw [numIrredCharDiv_of_dvd _ dvd_rfl, Nat.div_self (pow_pos Fintype.card_pos 2),
      numIrredChar_one_upperUnitriangularGroup (by decide), show 2 - 1 = 1 by decide, pow_one]
  rw [h42, hd4, hd3, hd33, hd23, hd32, hd22, hSP, hSQ, Finset.sum_empty, Finset.sum_empty] at hs4
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hsub2 : ((2 * Fintype.card F ^ 2 + Fintype.card F - 1 : ℕ) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 1 := by
    have hge : 1 ≤ 2 * Fintype.card F ^ 2 + Fintype.card F := by
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    rw [Nat.cast_sub hge]
    push_cast
    rfl
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub] at hs4
  push_cast [hsub, hsub2]
  rw [hs4]
  ring

/-- Intermediate Case 2 recurrence for `N_{q^2}(U_n(F))` (`n ≥ 6`): simplifies `\label{eq.s4}`
to `q N_{q^2}(U_{n - 1}) + q N_q(U_{n - 1}) - q N_q(U_{n - 2}) + (q - 1)^2 N_1(Q_{n - 2, 1, 3})`.
-/
theorem numIrredChar_sq_upperUnitriangularGroup_rec_qSubgroup {n : ℕ} (hn : 6 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 2) : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
            (Fintype.card F ^ 2) +
        (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F) (Fintype.card F) -
        (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 2)) F) (Fintype.card F) +
        ((Fintype.card F : ℤ) - 1) ^ 2 *
          numIrredCharOfDegree
            (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F) 1 := by
  have hs4 := numIrredChar_case2_eq_s4 (F := F) (by omega : 5 ≤ n) (Fintype.card F ^ 2)
  have hdiv1 : ∀ m : ℕ, numIrredCharDiv (upperUnitriangularGroup (Fin m) F)
      (Fintype.card F ^ 2) (Fintype.card F) =
      numIrredCharOfDegree (upperUnitriangularGroup (Fin m) F) (Fintype.card F) :=
    fun m ↦ numIrredCharDiv_sq_self _ _ Fintype.one_lt_card
  have hn2 : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ (n - 2)) = 0 :=
    numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by omega : 2 < n - 2)
  have hn3a : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ (n - 2)) = 0 :=
    numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by omega : 2 < n - 2)
  have hn2b : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ (n - 3)) = 0 :=
    numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by omega : 2 < n - 3)
  have hn3b : numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F)
      (Fintype.card F ^ 2) (Fintype.card F ^ (n - 3)) = 0 :=
    numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by omega : 2 < n - 3)
  have hP := sum_trivialColSubgroup_inf_pow_eq_zero_of_le_three (F := F) n (by decide : 2 ≤ 3)
  let S := (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
    (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < n - 2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1))
  let p₀₂ : Fin (n - 2) × Fin (n - 2) := (⟨0, by omega⟩, ⟨2, by omega⟩)
  have hp₀₂ : p₀₂ ∈ S := by
    simp only [S, p₀₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  have hQ :
      (∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
          (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < n - 2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)),
        if h : p.1 < p.2 then
          (numIrredCharDiv (qSubgroup (n - 2) p.1 p.2 h F) (Fintype.card F ^ 2)
            (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
        else 0) =
        numIrredCharOfDegree
          (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F) 1 := by
    change (∑ p ∈ S, if h : p.1 < p.2 then _ else 0) = _
    rw [← Finset.add_sum_erase S _ hp₀₂]
    have hrest :
        (∑ p ∈ S.erase p₀₂, if h : p.1 < p.2 then
            (numIrredCharDiv (qSubgroup (n - 2) p.1 p.2 h F) (Fintype.card F ^ 2)
              (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpS := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
      have hpne : p ≠ p₀₂ := (Finset.mem_erase.mp hp).1
      split_ifs with hlt
      · have hgt : 2 < p.1.val + p.2.val := by
          have h12 : p.1.val < p.2.val := hpS.1
          have hnot01 : ¬ (p.1.val = 0 ∧ p.2.val = 1) := hpS.2.2
          have hnot02 : ¬ (p.1.val = 0 ∧ p.2.val = 2) := fun ⟨h0, h2⟩ ↦
            hpne (Prod.ext (Fin.ext h0) (Fin.ext h2))
          omega
        rw [numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card hgt, Nat.cast_zero]
      · rfl
    have h02 : p₀₂.1 < p₀₂.2 := by simp [p₀₂, Fin.lt_def]
    rw [dite_eq_left h02, hrest, add_zero]
    simp only [p₀₂, zero_add]
    rw [numIrredCharDiv_of_dvd _ dvd_rfl, Nat.div_self (pow_pos Fintype.card_pos 2)]
  rw [hs4, hdiv1 (n - 1), hdiv1 (n - 2), hn2, hn3a, hn2b, hn3b, hP, hQ]
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]

/-- **Degree-`q^2` character recurrence** (`\label{k=q^2.rec}`): for `6 ≤ n` and any finite field
`F` of cardinality `q`,
`N_{q^2}(U_n) = q N_{q^2}(U_{n - 1}) + q^{n - 4}(q - 1)(q^3 + (n - 5) q^2 - (n - 6) q - 1)`. -/
theorem numIrredChar_sq_upperUnitriangularGroup_rec {n : ℕ} (hn : 6 ≤ n) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 2) : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
            (Fintype.card F ^ 2) +
        (Fintype.card F : ℤ) ^ (n - 4) * ((Fintype.card F : ℤ) - 1) *
          ((Fintype.card F : ℤ) ^ 3 + ((n - 5 : ℕ) : ℤ) * (Fintype.card F : ℤ) ^ 2 -
            ((n - 6 : ℕ) : ℤ) * (Fintype.card F : ℤ) - 1) := by
  have hrec := numIrredChar_sq_upperUnitriangularGroup_rec_qSubgroup (F := F) hn
  have hQ := numIrredChar_one_qSubgroup (F := F) (n := n - 2) (i₁ := ⟨0, by omega⟩)
    (i₂ := ⟨2, by omega⟩) (by simp [Fin.lt_def]) (by change 2 + 1 < n - 2; omega)
  have hQ' : numIrredCharOfDegree
      (qSubgroup (n - 2) ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F) 1 =
      Fintype.card F ^ (n - 2) := by
    rwa [ite_eq_right (by decide : ¬ ((0 : ℕ) + 1 = 2))] at hQ
  rw [hrec, hQ', numIrredChar_card_upperUnitriangularGroup (by omega : 3 ≤ n - 1),
    numIrredChar_card_upperUnitriangularGroup (by omega : 3 ≤ n - 2)]
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hq2 : (Fintype.card F : ℤ) ^ (n - 2) =
      (Fintype.card F : ℤ) ^ (n - 4) * (Fintype.card F : ℤ) ^ 2 := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
  have hq1 : (Fintype.card F : ℤ) ^ (n - 1 - 3) = (Fintype.card F : ℤ) ^ (n - 4) := by
    rw [show n - 1 - 3 = n - 4 by omega]
  have hq5 : (Fintype.card F : ℤ) ^ (n - 4) =
      (Fintype.card F : ℤ) ^ (n - 5) * (Fintype.card F : ℤ) := by
    rw [show n - 4 = (n - 5) + 1 by omega, pow_succ]
  have hn5 : ((n - 1 - 3 : ℕ) : ℤ) = ((n - 5 : ℕ) : ℤ) + 1 := by omega
  have hn6 : ((n - 2 - 3 : ℕ) : ℤ) = ((n - 5 : ℕ) : ℤ) := by omega
  have hn56 : ((n - 5 : ℕ) : ℤ) = ((n - 6 : ℕ) : ℤ) + 1 := by omega
  have hq_sub5 : (Fintype.card F : ℤ) ^ (n - 2 - 3) = (Fintype.card F : ℤ) ^ (n - 5) := by
    rw [show n - 2 - 3 = n - 5 by omega]
  push_cast [hsub]
  rw [hq1, hq_sub5, hq2, hq5, hn5, hn6, hn56]
  ring

/-- **Closed polynomial formula for `N_{q^2}(U_n(F))`** (`\label{k=q^2}`): agrees with
`(degTwoPoly n).eval (Fintype.card F : ℤ)` for every `n : ℕ`. -/
theorem numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly (n : ℕ) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 2) : ℤ) =
      (degTwoPoly n).eval (Fintype.card F : ℤ) := by
  rcases lt_or_ge n 4 with hn4 | hn4
  · rw [numIrredChar_sq_upperUnitriangularGroup_of_lt_four hn4,
      degTwoPoly_of_lt_four hn4, Polynomial.eval_zero, Nat.cast_zero]
  · rcases eq_or_lt_of_le hn4 with rfl | hn5
    · rw [numIrredChar_sq_upperUnitriangularGroup_four, eval_degTwoPoly_four]
      have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
        Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
      push_cast [hsub]
      rfl
    · have h5 : 5 ≤ n := Nat.succ_le_of_lt hn5
      clear hn4 hn5
      induction n, h5 using Nat.le_induction with
      | base =>
          rw [numIrredChar_sq_upperUnitriangularGroup_five, eval_degTwoPoly_five]
          have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
            Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
          have hge : 1 ≤ 2 * Fintype.card F ^ 2 + Fintype.card F := by
            have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
            omega
          have hsub2 : ((2 * Fintype.card F ^ 2 + Fintype.card F - 1 : ℕ) : ℤ) =
              2 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 1 := by
            rw [Nat.cast_sub hge]
            push_cast
            rfl
          push_cast [hsub, hsub2]
          rfl
      | succ m _ ih =>
          have hm6 : 6 ≤ m + 1 := by omega
          rw [numIrredChar_sq_upperUnitriangularGroup_rec hm6, Nat.add_sub_cancel, ih,
            eval_degTwoPoly_recurrence hm6, Nat.add_sub_cancel]

/-- Shifted polynomial evaluation formula for `N_{q^2}(U_n(F))` in `t = q - 1` for every `n : ℕ`.
-/
theorem numIrredChar_sq_upperUnitriangularGroup_eq_degTwoShiftPoly (n : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 2) =
      (degTwoShiftPoly n).eval (Fintype.card F - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly,
    eval_degTwoShiftPoly_eq_eval_degTwoPoly n
      (Nat.one_le_of_lt Fintype.one_lt_card)]

/-- **Degree-`q^2` Case 1 splitting identity** (`\label{e10}`): for `5 ≤ n` and any finite field `F`
of cardinality `q`,
`N_{q^2}(U_n(F)) = q * N_{q^2}(U_{n - 1}(F)) + (q - 1) * (q ^ (n - 2) + N_q(P_{n - 1, 2}))`. -/
theorem numIrredChar_sq_eq_rec_trivialColSubgroup {n : ℕ} (hn : 5 ≤ n) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) (Fintype.card F ^ 2) =
      Fintype.card F *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F)
            (Fintype.card F ^ 2) +
        (Fintype.card F - 1) *
          (Fintype.card F ^ (n - 2) +
            numIrredCharOfDegree (trivialColSubgroup (n - 1) ⟨1, by omega⟩ F)
              (Fintype.card F)) := by
  have hsplit := numIrredChar_case1_split (F := F) (n := n) (by omega) (Fintype.card F ^ 2)
  let S := (Finset.univ : Finset (Fin (n - 1))).filter (0 < ·.val)
  let i₁ : Fin (n - 1) := ⟨1, by omega⟩
  let i₂ : Fin (n - 1) := ⟨2, by omega⟩
  have hi₁ : i₁ ∈ S := by simp [S, i₁]
  have hi₂ : i₂ ∈ S.erase i₁ := by
    simp only [S, i₁, i₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    omega
  have hsum :
      ∑ i ∈ S, numIrredCharDiv (trivialColSubgroup (n - 1) i F) (Fintype.card F ^ 2)
          (Fintype.card F ^ i.val) =
        Fintype.card F ^ (n - 2) +
          numIrredCharOfDegree (trivialColSubgroup (n - 1) i₁ F) (Fintype.card F) := by
    rw [← Finset.add_sum_erase S _ hi₁, ← Finset.add_sum_erase (S.erase i₁) _ hi₂]
    have hrest :
        ∑ i ∈ (S.erase i₁).erase i₂, numIrredCharDiv (trivialColSubgroup (n - 1) i F)
            (Fintype.card F ^ 2) (Fintype.card F ^ i.val) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi₂' := (Finset.mem_erase.mp hi).1
      have hi₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hiS := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2
      have hne1 : i.val ≠ 1 := fun h1 ↦ hi₁' (Fin.ext h1)
      have hne2 : i.val ≠ 2 := fun h2 ↦ hi₂' (Fin.ext h2)
      exact numIrredCharDiv_pow_of_lt _ Fintype.one_lt_card (by omega : 2 < i.val)
    have ht1 :
        numIrredCharDiv (trivialColSubgroup (n - 1) i₁ F) (Fintype.card F ^ 2)
            (Fintype.card F ^ i₁.val) =
          numIrredCharOfDegree (trivialColSubgroup (n - 1) i₁ F) (Fintype.card F) := by
      rw [show i₁.val = 1 by rfl, numIrredCharDiv_pow_pow _ Fintype.one_lt_card 2 1,
        ite_eq_left (by decide), show 2 - 1 = 1 by decide, pow_one]
    have ht2 :
        numIrredCharDiv (trivialColSubgroup (n - 1) i₂ F) (Fintype.card F ^ 2)
            (Fintype.card F ^ i₂.val) =
          Fintype.card F ^ (n - 2) := by
      rw [show i₂.val = 2 by rfl, numIrredCharDiv_of_dvd _ dvd_rfl,
        Nat.div_self (pow_pos Fintype.card_pos 2),
        numIrredChar_one_trivialColSubgroup (by change 2 + 1 < n - 1; omega),
        show n - 1 - 1 = n - 2 by omega]
    rw [ht1, ht2, hrest, add_zero, add_comm]
  rw [hsplit]
  change Fintype.card F * _ + (Fintype.card F - 1) * (∑ i ∈ S, _) = _
  rw [hsum]

/-- **Base formula for `N_q(P_{4, 2})`** (`\label{nqp42}`): for any finite field `F` of cardinality
`q`, `N_q(P_{4, 2}) = q * (q ^ 2 - 1)`. -/
theorem numIrredChar_card_trivialColSubgroup_four_one :
    numIrredCharOfDegree (trivialColSubgroup 4 ⟨1, by decide⟩ F) (Fintype.card F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  have he10 := numIrredChar_sq_eq_rec_trivialColSubgroup (F := F) (n := 5) (by decide)
  change numIrredCharOfDegree (upperUnitriangularGroup (Fin 5) F) (Fintype.card F ^ 2) =
      Fintype.card F *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin 4) F) (Fintype.card F ^ 2) +
        (Fintype.card F - 1) *
          (Fintype.card F ^ 3 +
            numIrredCharOfDegree (trivialColSubgroup 4 ⟨1, by decide⟩ F)
              (Fintype.card F)) at he10
  rw [numIrredChar_sq_upperUnitriangularGroup_five,
    numIrredChar_sq_upperUnitriangularGroup_four] at he10
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hq2 : 1 ≤ 2 * Fintype.card F ^ 2 + Fintype.card F := by omega
  have hsub2 : ((2 * Fintype.card F ^ 2 + Fintype.card F - 1 : ℕ) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) - 1 := by
    rw [Nat.cast_sub hq2]; push_cast; rfl
  have hsub3 : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hq1]; push_cast; rfl
  have hz := congrArg (Nat.cast : ℕ → ℤ) he10
  push_cast [hsub, hsub2] at hz
  have hdiff : ((Fintype.card F : ℤ) - 1) *
      (numIrredCharOfDegree (trivialColSubgroup 4 (1 : Fin 4) F) (Fintype.card F) : ℤ) =
      ((Fintype.card F : ℤ) - 1) *
        ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) ^ 2 - 1)) := by
    linear_combination -hz
  have hne : (Fintype.card F : ℤ) - 1 ≠ 0 := by omega
  have hzeq := mul_left_cancel₀ hne hdiff
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub3]
  exact hzeq

/-- **Closed formula for `N_q(P_{n - 1, 2})`** (`\label{nqpn2}`): for `6 ≤ n` and any finite
field `F` of cardinality `q`,
`N_q(P_{n - 1, 2}) = q ^ (n - 4) * (q - 1) * (q ^ 2 + (n - 5) * q + 1)`. -/
theorem numIrredChar_card_trivialColSubgroup_pred_one {n : ℕ} (hn : 6 ≤ n) :
    numIrredCharOfDegree (trivialColSubgroup (n - 1) ⟨1, by omega⟩ F) (Fintype.card F) =
      Fintype.card F ^ (n - 4) * (Fintype.card F - 1) *
        (Fintype.card F ^ 2 + (n - 5) * Fintype.card F + 1) := by
  have he10 := numIrredChar_sq_eq_rec_trivialColSubgroup (F := F) (by omega : 5 ≤ n)
  have hrec := numIrredChar_sq_upperUnitriangularGroup_rec (F := F) hn
  have hz10 := congrArg (Nat.cast : ℕ → ℤ) he10
  have hsub : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hq2 : (Fintype.card F : ℤ) ^ (n - 2) =
      (Fintype.card F : ℤ) ^ (n - 4) * (Fintype.card F : ℤ) ^ 2 := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
  push_cast [hsub] at hz10
  rw [hrec, hq2] at hz10
  have hfac :
      ((Fintype.card F : ℤ) - 1) *
          (numIrredCharOfDegree (trivialColSubgroup (n - 1) ⟨1, by omega⟩ F)
            (Fintype.card F) : ℤ) =
        ((Fintype.card F : ℤ) - 1) *
          ((Fintype.card F : ℤ) ^ (n - 4) * ((Fintype.card F : ℤ) - 1) *
            ((Fintype.card F : ℤ) ^ 2 + ((n - 5 : ℕ) : ℤ) * (Fintype.card F : ℤ) + 1)) := by
    have hn56 : ((n - 5 : ℕ) : ℤ) = ((n - 6 : ℕ) : ℤ) + 1 := by omega
    rw [hn56] at hz10 ⊢
    linear_combination -hz10
  have hne : (Fintype.card F : ℤ) - 1 ≠ 0 := by
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hzeq := mul_left_cancel₀ hne hfac
  apply Nat.cast_injective (R := ℤ)
  push_cast [hsub]
  exact hzeq

end DegreeTwo

/-! ### 4. Degree-$q$ Irreducible Characters of $Q_{n, 1, 3}$ (Section 6) -/

section QOneThreeDegreeQ

variable {F : Type*} [Field F] [Fintype F]

/-- **Base formula for `N_q(Q_{5, 1, 3})`** (`\label{nq513}`): for any finite field `F` of
cardinality `q`, `N_q(Q_{5, 1, 3}) = q ^ 3 * (q ^ 2 - 1)`. -/
theorem numIrredChar_card_qSubgroup_five_zero_two :
    numIrredCharOfDegree
        (qSubgroup 5 ⟨0, by decide⟩ ⟨2, by decide⟩ (by simp) F) (Fintype.card F) =
      Fintype.card F ^ 3 * (Fintype.card F ^ 2 - 1) := by
  have h := numIrredChar_qSubgroup_zero_two (F := F) (by decide : 4 ≤ 5)
  change numIrredCharOfDegree
      (qSubgroup 5 ⟨0, by decide⟩ ⟨2, by decide⟩ (by simp) F) (Fintype.card F) =
    Fintype.card F ^ 2 *
      numIrredCharOfDegree (trivialColSubgroup 4 ⟨1, by decide⟩ F) (Fintype.card F) at h
  rw [h, numIrredChar_card_trivialColSubgroup_four_one, ← mul_assoc, ← pow_succ]

/-- **Closed formula for `N_q(Q_{n, 1, 3})`** (`\label{nq13}`): for `6 ≤ n` and any finite field `F`
of cardinality `q`, `N_q(Q_{n, 1, 3}) = q ^ (n - 2) * (q - 1) * (q ^ 2 + (n - 5) * q + 1)`. -/
theorem numIrredChar_card_qSubgroup_zero_two_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    numIrredCharOfDegree
        (qSubgroup n ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) F) (Fintype.card F) =
      Fintype.card F ^ (n - 2) * (Fintype.card F - 1) *
        (Fintype.card F ^ 2 + (n - 5) * Fintype.card F + 1) := by
  rw [numIrredChar_qSubgroup_zero_two (by omega : 4 ≤ n),
    numIrredChar_card_trivialColSubgroup_pred_one hn, ← mul_assoc, ← mul_assoc, ← pow_add,
    show 2 + (n - 4) = n - 2 by omega]

end QOneThreeDegreeQ

end Papers.arxiv_2201_07071
