module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v1), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.PartiallyGreedy
public import Papers.arxiv_2205_06839.Separation

/-!
# Separation for `ω`-Partially Greedy Bases (Theorem 5.7)

Combines the positive and negative witnesses on Hung Viet Chu's sequence space `ChuSpace 𝕜` from
`Separation` with the `0 < ⨅ n, s n` reduction from `PartiallyGreedy` to establish Theorem 5.7
and a joint non-vacuity theorem covering Remark 5.8 sharpness on `ChuSpace 𝕜`,
in Lean with standard axioms.

## Main declarations

- `not_isSeqPartiallyGreedy_pos_iInf_chuBasis`: `chuBasis 𝕜` is not `ς`-partially greedy for any
  sequential weight `s` satisfying `0 < ⨅ n, s n`.
- `exists_isOmegaPartiallyGreedy_structured_not_isSeqPartiallyGreedy` (Theorem 5.7 `\label{m21}`):
  existence of a semi-normalized Schauder basis of a Banach space and a structured weight `ω` that
  is `ω`-partially greedy yet not `ς`-partially greedy for any sequential weight with positive
  infimum.
- `chuBasis_partial_joint_witness`: joint non-vacuity witness combining all positive and negative
  greedy-type properties of `chuBasis 𝕜`, Theorem 5.7 separation, and Remark 5.8 sharpness.

## Source correspondence

Corresponds to Section 5 of `main.tex` (lines 635–647):
- Theorem 5.7 (`\label{m21}`, lines 635–643): `not_isSeqPartiallyGreedy_pos_iInf_chuBasis`,
  `exists_isOmegaPartiallyGreedy_structured_not_isSeqPartiallyGreedy`.
- Remark 5.8 applied to `chuBasis 𝕜` (lines 645–647): `chuBasis_partial_joint_witness`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2205_06839

section Theorem57

/-- `chuBasis 𝕜` is not `ς`-partially greedy for any sequential weight `s` with
`0 < ⨅ n, s n`. -/
theorem not_isSeqPartiallyGreedy_pos_iInf_chuBasis (𝕜 : Type*) [RCLike 𝕜]
    {s : ℕ → ℝ} (hs : IsSeqWeight s) (hpos : 0 < ⨅ n : ℕ, s n) :
    ¬ IsSeqPartiallyGreedy (chuBasis 𝕜) s := by
  intro hspg
  exact not_chuBasis_isPartiallyGreedy 𝕜
    (isPartiallyGreedy_of_isSeqPartiallyGreedy_pos_iInf
      (chuBasis 𝕜) (chuBasis_isSeminormalized 𝕜) hs hpos hspg)

universe u

/-- **Theorem 5.7** (`\label{m21}`, lines 635–643): there exists a semi-normalized Schauder basis
of a Banach space over `𝕜` that is `ω`-partially greedy for some structured weight `ω` on sets, yet
not `ς`-partially greedy for any sequential weight `ς` with `0 < inf_n s(n)`. -/
theorem exists_isOmegaPartiallyGreedy_structured_not_isSeqPartiallyGreedy
    (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞),
      b.IsSeminormalized ∧ IsStructuredWeight ω ∧ IsOmegaPartiallyGreedy b ω ∧
        ∀ s : ℕ → ℝ, IsSeqWeight s → 0 < (⨅ n : ℕ, s n) → ¬ IsSeqPartiallyGreedy b s :=
  ⟨ChuSpace 𝕜, inferInstance, inferInstance, inferInstance, chuBasis 𝕜,
    chuStructuredWeight 𝕜, chuBasis_isSeminormalized 𝕜, isStructuredWeight_chuStructuredWeight 𝕜,
    chuBasis_isOmegaPartiallyGreedy 𝕜,
    fun _ hs hpos ↦ not_isSeqPartiallyGreedy_pos_iInf_chuBasis 𝕜 hs hpos⟩

/-- Extended joint witness on `ChuSpace 𝕜`, uniting `chuBasis_joint_witness` with Theorem 5.7
(`0 < inf s_n` impossibility) and Remark 5.8 (`halfSeqWeight`-partial greediness). -/
theorem chuBasis_partial_joint_witness (𝕜 : Type*) [RCLike 𝕜] :
    (chuBasis 𝕜).IsNormalized ∧
      (chuBasis 𝕜).IsSeminormalized ∧
      IsSuppressionUnconditionalWith (chuBasis 𝕜) 1 ∧
      IsStructuredWeight (chuStructuredWeight 𝕜) ∧
      IsOmegaGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) ∧
      IsOmegaPartiallyGreedy (chuBasis 𝕜) (chuStructuredWeight 𝕜) ∧
      ¬ IsDemocratic (chuBasis 𝕜) ∧
      ¬ IsAlmostGreedy (chuBasis 𝕜) ∧
      ¬ IsConservative (chuBasis 𝕜) ∧
      ¬ IsPartiallyGreedy (chuBasis 𝕜) ∧
      ¬ HasSubseqEquivalentToC0 (chuBasis 𝕜) ∧
      (∀ s : ℕ → ℝ, IsSeqWeight s → ¬ IsSeqAlmostGreedy (chuBasis 𝕜) s) ∧
      (∀ s : ℕ → ℝ, IsSeqWeight s → 0 < (⨅ n : ℕ, s n) →
        ¬ IsSeqPartiallyGreedy (chuBasis 𝕜) s) ∧
      IsSeqPartiallyGreedy (chuBasis 𝕜) halfSeqWeight := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := chuBasis_joint_witness 𝕜
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    fun _ hs hpos ↦ not_isSeqPartiallyGreedy_pos_iInf_chuBasis 𝕜 hs hpos,
    isSeqPartiallyGreedy_halfSeqWeight_of_isQuasiGreedy
      (chuBasis 𝕜) (chuBasis_isSeminormalized 𝕜) (chuBasis_isQuasiGreedy 𝕜)⟩

end Theorem57

end Papers.arxiv_2205_06839
