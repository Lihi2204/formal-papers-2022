module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Invariant
   and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane",
   arXiv:2211.16055 (v2), https://arxiv.org/abs/2211.16055. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16055.SkewFieldRatio

/-!
# Explicit Counterexamples to Errata in `arXiv:2211.16055v2`

This module formalizes concrete counterexamples on `ℝ` disproving the three false statements
recorded in `README.md#formalization-notes`, alongside references to the sharp repaired
theorems proved in `SkewFieldRatio.lean`:

1. **Erratum 1 (Section 1.4, 2-point ratio denominator product)**: `r(a : b * c) = c⁻¹ * r(a : c)`
   fails for `a = 1, b = 2, c = 3` in `ℝ`; the sharp identity is
   `ratioTwo_mul_left : ratioTwo a (b * c) = c⁻¹ * ratioTwo a b`.
2. **Erratum 2 (Section 1.4, 2-point ratio symmetry)**: `r(a : b) = r(b : a) ↔ a = b` fails for
   `a = -1, b = 1` in `ℝ`; the sharp criterion is
   `ratioTwo_eq_swap_iff : ratioTwo a b = ratioTwo b a ↔ a = b ∨ a = -b`.
3. **Erratum 3 (Section 1.5, cross-ratio of inverses for central `a`)**:
   `a ∈ Subring.center K → c_r(a, c; b, d) = c_r(a⁻¹, b⁻¹; c⁻¹, d⁻¹)` fails for
   `a = 1, b = 2, c = 3, d = 4` in `ℝ`; the sharp identity is
   `crossRatio_inv_of_mem_center`.
-/

public section

namespace Papers.arxiv_2211_16055

section ErrataCounterexamples

/-- **Counterexample to Erratum 1 (Section 1.4)**: The paper states `r(a : b * c) = c⁻¹ * r(a : c)`.
For `a = 1, b = 2, c = 3` in `ℝ`, `r(1 : 2 * 3) = 1 / 6 ≠ 1 / 9 = 3⁻¹ * r(1 : 3)`. -/
theorem erratum1_ratioTwo_mul_left_counterexample :
    ∃ a b c : ℝ, ratioTwo a (b * c) ≠ c⁻¹ * ratioTwo a c := by
  refine ⟨1, 2, 3, ?_⟩
  simp only [ratioTwo_apply]
  norm_num

/-- **Counterexample to Erratum 2 (Section 1.4)**: The paper states for `b ≠ 0` that
`r(a : b) = r(b : a) ↔ a = b`. For `a = -1, b = 1` in `ℝ`, `r(-1 : 1) = -1 = r(1 : -1)` while
`-1 ≠ 1`. -/
theorem erratum2_ratioTwo_swap_counterexample :
    ∃ a b : ℝ, b ≠ 0 ∧ ratioTwo a b = ratioTwo b a ∧ a ≠ b := by
  refine ⟨-1, 1, one_ne_zero, ?_, by norm_num⟩
  simp only [ratioTwo_apply]
  norm_num

/-- **Counterexample to Erratum 3 (Section 1.5)**: The paper states that if `a` belongs to the
center of the skew field, then `c_r(a, c; b, d) = c_r(a⁻¹, b⁻¹; c⁻¹, d⁻¹)`. Even in the
commutative field `ℝ` (where `1 ∈ Subring.center ℝ`), for `a = 1, b = 2, c = 3, d = 4` we have
`c_r(1, 3; 2, 4) = -1 / 3 ≠ 4 / 3 = c_r(1⁻¹, 2⁻¹; 3⁻¹, 4⁻¹)`. -/
theorem erratum3_crossRatio_center_inv_counterexample :
    ∃ a b c d : ℝ,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a ∈ Subring.center ℝ ∧
      crossRatio a c b d ≠ crossRatio a⁻¹ b⁻¹ c⁻¹ d⁻¹ := by
  refine ⟨1, 2, 3, 4,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Subring.one_mem (Subring.center ℝ), ?_⟩
  simp only [crossRatio_def]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2211_16055

end
