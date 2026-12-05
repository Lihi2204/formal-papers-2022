module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.DualOptimaAndLowDist
public import Papers.arxiv_2204_06090.SmallCasesDist3
public import Papers.arxiv_2204_06090.SmallCasesDist5And6
public import Papers.arxiv_2204_06090.SmallCasesDistHigh
public import Papers.arxiv_2204_06090.ExtendingAndPuncturing

/-!
# Classification of Primal Optimum Uniqueness for `1 ≤ d ≤ n ≤ 23`

Combines the analytic uniqueness theorems (`d = 1`, `d = 2`, and the upper half
`n - d < 2 * ((d + 1) / 2)`), exact LP certificates (`d ∈ {3, 5, 7, 9, 11}`, `(18, 6)`, and
`(22, 6)`), and parity transfer `(n - 1, 2e - 1) → (n, 2e)`
(`hasUniquePrimalOptimum_even_of_pred_odd`) to completely classify `HasUniquePrimalOptimum n d`
for `1 ≤ d ≤ n ≤ 23`, and packages the `(17, 5)` vs `(18, 6)` non-converse witness for parity
transfer.

## Main declarations

- `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_iff_of_le_23`: for all `1 ≤ d ≤ n ≤ 23`,
  `HasUniquePrimalOptimum n d` holds if and only if `(n, d) ∉ {(17, 5), (21, 5), (23, 5)}`.
- `Papers.«arxiv-2204.06090».smallest_nonUniquePrimalOptimum`: `(17, 5)` is the smallest `(n, d)`
  with `1 ≤ d ≤ n` lacking primal uniqueness, followed by `(21, 5)` and `(23, 5)`.
- `Papers.«arxiv-2204.06090».not_hasUniquePrimalOptimum_17_5_and_hasUnique_18_6`: explicit
  witness that `(18, 6)` has a unique primal optimum while `(17, 5)` does not.

## Source correspondence

Formalizes the small-block-length uniqueness classification of Rupert Li, *Unique Optima of the
Delsarte Linear Program*, `arXiv:2204.06090`
(`unique_optimum_LP.tex`):

- Section 3.5 (`\label{subsection: non-unique primal}`, lines 583–592):
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_iff_of_le_23` and
  `Papers.«arxiv-2204.06090».smallest_nonUniquePrimalOptimum`.
- Section 5 (`\label{theorem: uniqueness implications}`, converse counterexample, lines 855–856):
  `Papers.«arxiv-2204.06090».not_hasUniquePrimalOptimum_17_5_and_hasUnique_18_6`.
-/

public section

namespace Papers.arxiv_2204_06090

section SmallCasesClassification

private lemma hasUniquePrimalOptimum_dist3 {n : ℕ} (hn7 : 7 ≤ n) (hn23 : n ≤ 23) :
    HasUniquePrimalOptimum n 3 := by
  interval_cases n
  · exact hasUniquePrimalOptimum_7_3
  · exact hasUniquePrimalOptimum_8_3
  · exact hasUniquePrimalOptimum_9_3
  · exact hasUniquePrimalOptimum_10_3
  · exact hasUniquePrimalOptimum_11_3
  · exact hasUniquePrimalOptimum_12_3
  · exact hasUniquePrimalOptimum_13_3
  · exact hasUniquePrimalOptimum_14_3
  · exact hasUniquePrimalOptimum_15_3
  · exact hasUniquePrimalOptimum_16_3
  · exact hasUniquePrimalOptimum_17_3
  · exact hasUniquePrimalOptimum_18_3
  · exact hasUniquePrimalOptimum_19_3
  · exact hasUniquePrimalOptimum_20_3
  · exact hasUniquePrimalOptimum_21_3
  · exact hasUniquePrimalOptimum_22_3
  · exact hasUniquePrimalOptimum_23_3

private lemma hasUniquePrimalOptimum_dist5 {n : ℕ} (hn11 : 11 ≤ n) (hn23 : n ≤ 23)
    (hne17 : n ≠ 17) (hne21 : n ≠ 21) (hne23 : n ≠ 23) : HasUniquePrimalOptimum n 5 := by
  interval_cases n
  · exact hasUniquePrimalOptimum_11_5
  · exact hasUniquePrimalOptimum_12_5
  · exact hasUniquePrimalOptimum_13_5
  · exact hasUniquePrimalOptimum_14_5
  · exact hasUniquePrimalOptimum_15_5
  · exact hasUniquePrimalOptimum_16_5
  · exact absurd rfl hne17
  · exact hasUniquePrimalOptimum_18_5
  · exact hasUniquePrimalOptimum_19_5
  · exact hasUniquePrimalOptimum_20_5
  · exact absurd rfl hne21
  · exact hasUniquePrimalOptimum_22_5
  · exact absurd rfl hne23

private lemma hasUniquePrimalOptimum_dist7 {n : ℕ} (hn15 : 15 ≤ n) (hn23 : n ≤ 23) :
    HasUniquePrimalOptimum n 7 := by
  interval_cases n
  · exact hasUniquePrimalOptimum_15_7
  · exact hasUniquePrimalOptimum_16_7
  · exact hasUniquePrimalOptimum_17_7
  · exact hasUniquePrimalOptimum_18_7
  · exact hasUniquePrimalOptimum_19_7
  · exact hasUniquePrimalOptimum_20_7
  · exact hasUniquePrimalOptimum_21_7
  · exact hasUniquePrimalOptimum_22_7
  · exact hasUniquePrimalOptimum_23_7

private lemma hasUniquePrimalOptimum_dist9 {n : ℕ} (hn19 : 19 ≤ n) (hn23 : n ≤ 23) :
    HasUniquePrimalOptimum n 9 := by
  interval_cases n
  · exact hasUniquePrimalOptimum_19_9
  · exact hasUniquePrimalOptimum_20_9
  · exact hasUniquePrimalOptimum_21_9
  · exact hasUniquePrimalOptimum_22_9
  · exact hasUniquePrimalOptimum_23_9

/-- Complete primal uniqueness classification for `1 ≤ d ≤ n ≤ 23`: the binary Delsarte linear
program has a unique primal optimum if and only if `(n, d)` is none of `(17, 5)`, `(21, 5)`, or
`(23, 5)`. -/
theorem hasUniquePrimalOptimum_iff_of_le_23 {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hn : n ≤ 23) :
    HasUniquePrimalOptimum n d ↔
      ¬ ((n = 17 ∧ d = 5) ∨ (n = 21 ∧ d = 5) ∨ (n = 23 ∧ d = 5)) := by
  constructor
  · intro huniq hbad
    rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact segment_17_5.1 huniq
    · exact segment_21_5.1 huniq
    · exact segment_23_5.1 huniq
  · intro hne
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      exact (unique_optimum_dist_one hdn).2.2.2.2.1
    · by_cases hd_eq2 : d = 2
      · subst hd_eq2
        exact (unique_optimum_dist_two hdn).2.2.2
      · by_cases hup : n - d < 2 * ((d + 1) / 2)
        · exact (unique_optimum_upper_half hd1 hdn hup).2.2.2
        · have hd_ge3 : 3 ≤ d := by omega
          have hd_le11 : d ≤ 11 := by omega
          interval_cases d
          · exact hasUniquePrimalOptimum_dist3 (by omega) hn
          · exact hasUniquePrimalOptimum_even_of_pred_odd (n := n) (e := 2) (by decide) (by omega)
              (hasUniquePrimalOptimum_dist3 (by omega) (by omega))
          · refine hasUniquePrimalOptimum_dist5 (by omega) hn ?_ ?_ ?_ <;>
              intro h <;> exact hne (by simp [h])
          · by_cases hn18 : n = 18
            · subst hn18
              exact hasUniquePrimalOptimum_18_6
            · by_cases hn22 : n = 22
              · subst hn22
                exact hasUniquePrimalOptimum_22_6
              · exact hasUniquePrimalOptimum_even_of_pred_odd (n := n) (e := 3) (by decide)
                  (by omega) (hasUniquePrimalOptimum_dist5 (by omega) (by omega) (by omega)
                    (by omega) (by omega))
          · exact hasUniquePrimalOptimum_dist7 (by omega) hn
          · exact hasUniquePrimalOptimum_even_of_pred_odd (n := n) (e := 4) (by decide) (by omega)
              (hasUniquePrimalOptimum_dist7 (by omega) (by omega))
          · exact hasUniquePrimalOptimum_dist9 (by omega) hn
          · exact hasUniquePrimalOptimum_even_of_pred_odd (n := n) (e := 5) (by decide) (by omega)
              (hasUniquePrimalOptimum_dist9 (by omega) (by omega))
          · have hn23 : n = 23 := by omega
            subst hn23
            exact hasUniquePrimalOptimum_23_11

/-- `(17, 5)` is the smallest block length `n` (with `1 ≤ d ≤ n`) for which the binary
Delsarte linear program fails to have a unique primal optimum, followed by `(21, 5)` and
`(23, 5)`. -/
theorem smallest_nonUniquePrimalOptimum :
    ¬ HasUniquePrimalOptimum 17 5 ∧
      ¬ HasUniquePrimalOptimum 21 5 ∧
      ¬ HasUniquePrimalOptimum 23 5 ∧
      ∀ n d : ℕ, 1 ≤ d → d ≤ n → ¬ HasUniquePrimalOptimum n d → 17 ≤ n := by
  refine ⟨segment_17_5.1, segment_21_5.1, segment_23_5.1, fun n d hd1 hdn hnot ↦ ?_⟩
  by_contra hn17
  refine hnot ((hasUniquePrimalOptimum_iff_of_le_23 hd1 hdn (by omega)).mpr ?_)
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> omega

/-- Witness that the converse of parity uniqueness transfer fails in general: the `(18, 6)`
Delsarte linear program has a unique primal optimum, whereas `(17, 5)` does not. -/
theorem not_hasUniquePrimalOptimum_17_5_and_hasUnique_18_6 :
    ¬ HasUniquePrimalOptimum 17 5 ∧ HasUniquePrimalOptimum 18 6 :=
  ⟨segment_17_5.1, hasUniquePrimalOptimum_18_6⟩

end SmallCasesClassification

end Papers.arxiv_2204_06090
