module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Bo Li, Kun Xu, Ze-Chun Hu, "A study on
   the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture",
   arXiv:2210.16515, https://arxiv.org/abs/2210.16515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16515.PascalCaseTwoThree
public import Papers.arxiv_2210_16515.PascalReduction

/-!
# End-to-End Pascal Infimum Corollaries for `r = 2` and `r = 3`

Combines the general Pascal-to-endpoint reduction (`PascalReduction.lean`) with the exact
endpoint minima for `r = 2` and `r = 3` (`PascalCaseTwoThree.lean`) to establish the referee's
Pascal infimum conjecture (`main.tex:220-225`, `\label{4.1}`) for `r = 2` and `r = 3`.

## Main declarations

- `Papers.«arxiv-2210.16515».sInf_shiftedPascalMeasure_two`:
  `inf_{0 < p ≤ 1} P(B^*(2, p) ≤ 2 / p) = 4 / 9`.
- `Papers.«arxiv-2210.16515».sInf_shiftedPascalMeasure_three`:
  `inf_{0 < p ≤ 1} P(B^*(3, p) ≤ 3 / p) = 27 / 64`.

## Source correspondence

- `main.tex:220-225` (`\label{4.1}`)
- `main.tex:314-318` (`\label{pro-4.1}`)
- `main.tex:375-379` (`\label{pro-4.2}`)
-/

public section

namespace Papers.arxiv_2210_16515

open MeasureTheory Set

/-- Infimum of the endpoint sequence `a_2(n)` over `n ≥ 2` is `4 / 9` (`main.tex:314-318`). -/
theorem sInf_pascalEndpointSeq_two :
    sInf {y : ℝ | ∃ n ≥ 2, y = pascalEndpointSeq 2 n} = 4 / 9 := by
  obtain ⟨h2, hmin⟩ := proposition_4_1
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨4 / 9, by rintro _ ⟨n, hn, rfl⟩; linarith [hmin n hn]⟩ ⟨2, le_rfl, h2.symm⟩
  · exact le_csInf ⟨pascalEndpointSeq 2 2, ⟨2, le_rfl, rfl⟩⟩ fun y ⟨n, hn, hy⟩ ↦ by
      linarith [hmin n hn]

/-- Infimum of `f_2(p)` over `p ∈ (0, 1]` is `4 / 9` (`main.tex:256`, `314-318`). -/
theorem sInf_pascalProbLeMean_two :
    sInf (pascalProbLeMean 2 '' Ioc (0 : ℝ) 1) = 4 / 9 := by
  rw [sInf_pascalProbLeMean_eq_sInf_pascalEndpointSeq (by omega), sInf_pascalEndpointSeq_two]

/-- Infimum of `P(B^*(2, p) ≤ 2 / p)` over `p ∈ (0, 1]` is `(2 / 3)^2 = 4 / 9`
(`main.tex:220-225`, `\label{4.1}`, `\label{pro-4.1}`). -/
theorem sInf_shiftedPascalMeasure_two :
    sInf {y : ℝ | ∃ p ∈ Ioc (0 : ℝ) 1,
      y = (shiftedPascalMeasure 2 p).real {j : ℕ | (j : ℝ) ≤ (2 : ℝ) / p}} = 4 / 9 := by
  have hset :
      {y : ℝ | ∃ p ∈ Ioc (0 : ℝ) 1,
        y = (shiftedPascalMeasure 2 p).real {j : ℕ | (j : ℝ) ≤ (2 : ℝ) / p}} =
      pascalProbLeMean 2 '' Ioc (0 : ℝ) 1 := by
    ext y
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (shiftedPascalMeasure_real_le_mean_eq (r := 2) (by omega) hp.1 hp.2).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (shiftedPascalMeasure_real_le_mean_eq (r := 2) (by omega) hp.1 hp.2).symm⟩
  rw [hset, sInf_pascalProbLeMean_two]

/-- Infimum of the endpoint sequence `a_3(n)` over `n ≥ 3` is `27 / 64` (`main.tex:375-379`). -/
theorem sInf_pascalEndpointSeq_three :
    sInf {y : ℝ | ∃ n ≥ 3, y = pascalEndpointSeq 3 n} = 27 / 64 := by
  obtain ⟨h3, hmin⟩ := proposition_4_2
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨27 / 64, by rintro _ ⟨n, hn, rfl⟩; linarith [hmin n hn]⟩ ⟨3, le_rfl, h3.symm⟩
  · exact le_csInf ⟨pascalEndpointSeq 3 3, ⟨3, le_rfl, rfl⟩⟩ fun y ⟨n, hn, hy⟩ ↦ by
      linarith [hmin n hn]

/-- Infimum of `f_3(p)` over `p ∈ (0, 1]` is `27 / 64` (`main.tex:256`, `375-379`). -/
theorem sInf_pascalProbLeMean_three :
    sInf (pascalProbLeMean 3 '' Ioc (0 : ℝ) 1) = 27 / 64 := by
  rw [sInf_pascalProbLeMean_eq_sInf_pascalEndpointSeq (by omega), sInf_pascalEndpointSeq_three]

/-- Infimum of `P(B^*(3, p) ≤ 3 / p)` over `p ∈ (0, 1]` is `(3 / 4)^3 = 27 / 64`
(`main.tex:220-225`, `\label{4.1}`, `\label{pro-4.2}`). -/
theorem sInf_shiftedPascalMeasure_three :
    sInf {y : ℝ | ∃ p ∈ Ioc (0 : ℝ) 1,
      y = (shiftedPascalMeasure 3 p).real {j : ℕ | (j : ℝ) ≤ (3 : ℝ) / p}} = 27 / 64 := by
  have hset :
      {y : ℝ | ∃ p ∈ Ioc (0 : ℝ) 1,
        y = (shiftedPascalMeasure 3 p).real {j : ℕ | (j : ℝ) ≤ (3 : ℝ) / p}} =
      pascalProbLeMean 3 '' Ioc (0 : ℝ) 1 := by
    ext y
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (shiftedPascalMeasure_real_le_mean_eq (r := 3) (by omega) hp.1 hp.2).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (shiftedPascalMeasure_real_le_mean_eq (r := 3) (by omega) hp.1 hp.2).symm⟩
  rw [hset, sInf_pascalProbLeMean_three]

end Papers.arxiv_2210_16515
