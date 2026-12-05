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
(`arXiv:2207.01448v2`) require the guard `n > 2` (equivalently `v ≥ 2`): under Definition 1,
`a(1) = 1` and `a(2) = 2` are the first terms containing bits `0` and `1` respectively, and each
has binary weight `1` rather than `2`.

Also includes `charFunLiteral_counterexample` as an auxiliary sanity check showing that omitting
`a(·)` in Definition 3 (testing `supp(k) ∩ supp(i)` rather than `supp(k) ∩ supp(a(i))`, as in v2)
fails at `k = 3, j = 4`.

## Main declarations

* `Papers.arxiv_2207_01448.firstAppearance_weight_one_zero`: counterexample to the unguarded
  weight-`2` first-appearance claim at `v = 0, n = 1`.
* `Papers.arxiv_2207_01448.firstAppearance_weight_one_one`: counterexample to the unguarded
  weight-`2` first-appearance claim at `v = 1, n = 2`.
* `Papers.arxiv_2207_01448.charFunLiteral_counterexample`: sanity check showing that the
  non-sequence-dependent variant `charFunLiteral` fails at `k = 3, j = 4`.
-/

public section

namespace Papers.arxiv_2207_01448

/-- Counterexample for `charFunLiteral`: at `k = 3` and `j = 4`, `charFunLiteral 3 4 = 0` and
`charFunLiteral 3 5 = 1`, yet `charFunLiteral 3 4 ≠ charFun 3 4`, `supp(3)` intersects
`supp(a(4))` (`a(4) = 5`), and `3` is not a candidate for `a(6)`. -/
theorem charFunLiteral_counterexample :
    charFunLiteral 3 4 = 0 ∧
      charFunLiteral 3 5 = 1 ∧
      charFunLiteral 3 4 ≠ charFun 3 4 ∧
      ¬ Disjoint (Finset.equivBitIndices 3) (Finset.equivBitIndices (binaryEnotsWolley 4)) ∧
      ¬ IsCandidateAt 3 6 := by
  have hlit4 : charFunLiteral 3 4 = 0 := by
    rw [charFunLiteral_eq_zero_iff]
    decide
  have hlit5 : charFunLiteral 3 5 = 1 := by
    rw [charFunLiteral_eq_one_iff]
    decide
  have hndisj : ¬ Disjoint (Finset.equivBitIndices 3)
      (Finset.equivBitIndices (binaryEnotsWolley 4)) := by
    rw [binaryEnotsWolley_four]
    decide
  have hchar4 : charFun 3 4 = 1 := charFun_eq_one_iff.mpr hndisj
  have hnotcand : ¬ IsCandidateAt 3 6 := by
    intro hcand
    rw [isCandidateAt_iff, isStepCandidate_iff] at hcand
    have hdisj4 := hcand.2.2.2.2.1
    rw [show 6 - 2 = 4 from rfl] at hdisj4
    exact hndisj hdisj4
  refine ⟨hlit4, hlit5, ?_, hndisj, hnotcand⟩
  rw [hlit4, hchar4]
  decide

/-- Counterexample to the unguarded binary-weight-`2` claim at `v = 0, n = 1`: `1` is the least
positive integer whose binary support contains `0`, yet `s₂(a(1)) = 1 ≠ 2`. -/
theorem firstAppearance_weight_one_zero :
    IsFirstBitAt 0 1 ∧ (binaryEnotsWolley 1).popcount = 1 ∧
      (binaryEnotsWolley 1).popcount ≠ 2 ∧ ¬ 2 ≤ (binaryEnotsWolley 1).popcount := by
  have hpop : (binaryEnotsWolley 1).popcount = 1 := by
    rw [binaryEnotsWolley_one, Nat.popcount_def, support_one, Finset.card_singleton]
  exact ⟨isFirstBitAt_zero_one, hpop, by omega, by omega⟩

/-- Counterexample to the unguarded binary-weight-`2` claim at `v = 1, n = 2`: `2` is the least
positive integer whose binary support contains `1`, yet `s₂(a(2)) = 1 ≠ 2`. -/
theorem firstAppearance_weight_one_one :
    IsFirstBitAt 1 2 ∧ (binaryEnotsWolley 2).popcount = 1 ∧
      (binaryEnotsWolley 2).popcount ≠ 2 ∧ ¬ 2 ≤ (binaryEnotsWolley 2).popcount := by
  have hpop : (binaryEnotsWolley 2).popcount = 1 := by
    rw [binaryEnotsWolley_two, Nat.popcount_def, show (2 : ℕ) = 2 ^ 1 by rfl,
      equivBitIndices_two_pow, Finset.card_singleton]
  exact ⟨isFirstBitAt_one_two, hpop, by omega, by omega⟩

end Papers.arxiv_2207_01448
