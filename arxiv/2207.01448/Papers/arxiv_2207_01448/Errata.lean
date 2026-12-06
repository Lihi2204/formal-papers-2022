module

/- Source paper attribution (adapted work):
   Adapted from: Nathan Nichols, "The Binary Enots Wolley Sequence",
   arXiv:2207.01448 (v2, 2022-10-03), https://arxiv.org/abs/2207.01448.
   Copyright (c) 2022 Nathan Nichols, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization; no endorsement
   by the original author is implied.
-/

public import Papers.arxiv_2207_01448.FirstAppearance

/-!
# Boundary-Case Counterexamples for `arXiv:2207.01448v2`

Constructs concrete counterexamples on the genuine Binary Enots Wolley sequence
`Papers.arxiv_2207_01448.binaryEnotsWolley` demonstrating why Theorem 2 (`theorem7`) and the
post-Theorem 1 weight-$2$ remark in Nathan Nichols, *The Binary Enots Wolley Sequence*
(`arXiv:2207.01448v2`) require the guard `n > 1` (equivalently `v ≥ 1`): under Definition 1,
`a(1) = 1` is the first term containing bit `0`, and it has binary weight `1` rather than `2`
(whereas `a(2) = 3 = 2 ^ 1 + 2 ^ 0` already has binary weight `2`).

Also includes `charFunLiteral_counterexample` as an auxiliary sanity check showing that omitting
`a(·)` in Definition 3 (testing `supp(k) ∩ supp(i)` rather than `supp(k) ∩ supp(a(i))`, as in v2)
fails at `k = 5, j = 2`.

## Main declarations

* `Papers.arxiv_2207_01448.firstAppearance_weight_one_zero`: counterexample to the unguarded
  weight-`2` first-appearance claim at `v = 0, n = 1`.
* `Papers.arxiv_2207_01448.firstAppearance_weight_one_one`: verification that `a(2) = 3` is the
  first term containing bit `1` and already has binary weight `2`.
* `Papers.arxiv_2207_01448.not_forall_isFirstBitAt_popcount_eq_two`: refutation of the unguarded
  literal statement of Theorem 2 (`theorem7`, `main_enots.tex:159-161`).
* `Papers.arxiv_2207_01448.not_forall_pos_two_le_popcount`: refutation of the unguarded literal
  post-Theorem 1 remark (`main_enots.tex:152`).
* `Papers.arxiv_2207_01448.charFunLiteral_counterexample`: sanity check showing that the
  non-sequence-dependent variant `charFunLiteral` fails at `k = 5, j = 2`.
-/

public section

namespace Papers.arxiv_2207_01448

/-- Counterexample for `charFunLiteral`: at `k = 5` and `j = 2`, `charFunLiteral 5 2 = 0` and
`charFunLiteral 5 3 = 1`, yet `charFunLiteral 5 2 ≠ charFun 5 2`, `supp(5)` intersects
`supp(a(2))` (`a(2) = 3`), and `5` is not a candidate for `a(4)`. -/
theorem charFunLiteral_counterexample :
    charFunLiteral 5 2 = 0 ∧
      charFunLiteral 5 3 = 1 ∧
      charFunLiteral 5 2 ≠ charFun 5 2 ∧
      ¬ Disjoint (Finset.equivBitIndices 5) (Finset.equivBitIndices (binaryEnotsWolley 2)) ∧
      ¬ IsCandidateAt 5 4 := by
  have hlit2 : charFunLiteral 5 2 = 0 := by
    rw [charFunLiteral_eq_zero_iff]
    decide
  have hlit3 : charFunLiteral 5 3 = 1 := by
    rw [charFunLiteral_eq_one_iff]
    decide
  have hndisj : ¬ Disjoint (Finset.equivBitIndices 5)
      (Finset.equivBitIndices (binaryEnotsWolley 2)) := by
    rw [binaryEnotsWolley_two]
    decide
  have hchar2 : charFun 5 2 = 1 := charFun_eq_one_iff.mpr hndisj
  have hnotcand : ¬ IsCandidateAt 5 4 := by
    intro hcand
    rw [isCandidateAt_iff, isStepCandidate_iff] at hcand
    have hdisj2 := hcand.2.2.2.2.1
    rw [show 4 - 2 = 2 from rfl] at hdisj2
    exact hndisj hdisj2
  refine ⟨hlit2, hlit3, ?_, hndisj, hnotcand⟩
  rw [hlit2, hchar2]
  decide

/-- Counterexample to the unguarded binary-weight-`2` claim at `v = 0, n = 1`: `1` is the least
positive integer whose binary support contains `0`, yet `s₂(a(1)) = 1 ≠ 2`. -/
theorem firstAppearance_weight_one_zero :
    IsFirstBitAt 0 1 ∧ (binaryEnotsWolley 1).popcount = 1 ∧
      (binaryEnotsWolley 1).popcount ≠ 2 ∧ ¬ 2 ≤ (binaryEnotsWolley 1).popcount := by
  have hpop : (binaryEnotsWolley 1).popcount = 1 := by
    rw [binaryEnotsWolley_one, Nat.popcount_def, support_one, Finset.card_singleton]
  exact ⟨isFirstBitAt_zero_one, hpop, by omega, by omega⟩

/-- At `v = 1, n = 2`, `a(2) = 3` is the least positive integer whose binary support contains
`1`, and it already has binary weight `2` (so `v = 0, n = 1` is the sole weight-`1` exception). -/
theorem firstAppearance_weight_one_one :
    IsFirstBitAt 1 2 ∧ binaryEnotsWolley 2 = 3 ∧ (binaryEnotsWolley 2).popcount = 2 := by
  have hpop : (binaryEnotsWolley 2).popcount = 2 := by
    rw [binaryEnotsWolley_two, Nat.popcount_def, show (3 : ℕ) = 2 ^ 0 + 2 ^ 1 by rfl,
      equivBitIndices_two_pow_add_two_pow (by decide), Finset.card_pair (by decide)]
  exact ⟨isFirstBitAt_one_two, binaryEnotsWolley_two, hpop⟩

/-- Refutation of the unguarded literal statement of Theorem 2 (`theorem7`,
`main_enots.tex:159-161`) without the `n > 1` (equivalently `v ≥ 1`) boundary guard. -/
theorem not_forall_isFirstBitAt_popcount_eq_two :
    ¬ ∀ v n : ℕ, IsFirstBitAt v n → (binaryEnotsWolley n).popcount = 2 := by
  intro h
  exact firstAppearance_weight_one_zero.2.2.1 (h 0 1 firstAppearance_weight_one_zero.1)

/-- Refutation of the unguarded literal post-Theorem 1 remark (`main_enots.tex:152`) claiming
every term of the sequence has binary weight at least `2`. -/
theorem not_forall_pos_two_le_popcount :
    ¬ ∀ n : ℕ, 1 ≤ n → 2 ≤ (binaryEnotsWolley n).popcount := by
  intro h
  exact firstAppearance_weight_one_zero.2.2.2 (h 1 le_rfl)

end Papers.arxiv_2207_01448
