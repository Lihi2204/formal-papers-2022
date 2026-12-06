module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.Preliminaries

/-!
# Discrete Optimality and Constraint Qualification (Lemmas 1, 2, 4 & Appendix A)

This module formalizes the exact finite-support optimality and constraint-qualification lemmas
from Section 3.1 and Appendix A of `TVDistance_v2.tex` (`arXiv:2212.05820v2`):

1. **Lemma 1 (`lem_pstar`)**: Exact characterization of total variation distances on the three-point
   star family `𝒫_3^* ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]` for `σ_P, σ_Q > 0` and `m_P ≠ m_Q`, showing that
   the minimum equals `a^2 / ((σ_P + σ_Q)^2 + a^2)` and is attained.
2. **Lemma 2 (`lem_p2`) and Remark 1**: Existence, uniqueness, and exact total variation formula
   `a^2 / √((σ_Q^2 - σ_P^2)^2 + 2 a^2 (σ_P^2 + σ_Q^2) + a^4)` on `𝒫_2 ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]`,
   plus strict suboptimality of two-point pairs whenever `σ_P > 0` and `σ_Q > 0`.
3. **Lemma 4 (`lem_constraints`, Appendix A)**: Linear independence of the six moment-constraint
   gradients `{∇_{p,q,x} g_k}_{1 ≤ k ≤ 6}` on distinct active support points when `m_P ≠ m_Q` and
   `σ_P, σ_Q > 0` (together with the three-gradient independence when one variance vanishes).

## Main declarations

- `Papers.arxiv_2212_05820.mem_threePointStarSet_inter_momentPairSet_tv_cases`
- `Papers.arxiv_2212_05820.exists_mem_threePointStarSet_inter_momentPairSet_tv_eq`
- `Papers.arxiv_2212_05820.isLeast_probTvDist_threePointStarSet_inter_momentPairSet`
- `Papers.arxiv_2212_05820.twoPointMomentDenom`
- `Papers.arxiv_2212_05820.existsUnique_mem_discretePairSet_two_inter_momentPairSet`
- `Papers.arxiv_2212_05820.mem_discretePairSet_two_inter_momentPairSet_probTvDist_eq`
- `Papers.arxiv_2212_05820.twoPoint_probTvDist_gt_lowerBound_of_pos`
- `Papers.arxiv_2212_05820.momentConstraintGrad`
- `Papers.arxiv_2212_05820.momentConstraintGradients_linearIndependent`
- `Papers.arxiv_2212_05820.momentConstraintGradients_oneVar_linearIndependent`

## Source correspondence

* `TVDistance_v2.tex` (`arXiv:2212.05820v2`):
  - Section 2.2, Remark 1 (lines 128–130): `twoPoint_probTvDist_gt_lowerBound_of_pos`.
  - Section 3.1, Lemma 1 (`lem_pstar`, lines 163–231):
    `mem_threePointStarSet_inter_momentPairSet_tv_cases`,
    `exists_mem_threePointStarSet_inter_momentPairSet_tv_eq`,
    `isLeast_probTvDist_threePointStarSet_inter_momentPairSet`.
  - Section 3.1, Lemma 2 (`lem_p2`, lines 233–300):
    `twoPointMomentDenom`, `existsUnique_mem_discretePairSet_two_inter_momentPairSet`,
    `mem_discretePairSet_two_inter_momentPairSet_probTvDist_eq`.
  - Section 3.1, Lemma 4 (`lem_constraints`, line 345) and Appendix A (`pr_appendix`,
    lines 529–585):
    `momentConstraintGrad`, `momentConstraintGradients_linearIndependent`,
    `momentConstraintGradients_oneVar_linearIndependent`.

## Formalization notes

None in the statements of Lemmas 1, 2, 4, Remark 1, and Appendix A; see
`Papers/arxiv_2212_05820/README.md` (`## Formalization Notes`) for notes on Proposition 1's proof
display and Lemma 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Lemma 1: Minimum Total Variation on the Three-Point Star Family `𝒫_3^*` -/

private lemma starWeights_props {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ i, 0 ≤ (![1 - p, p, 0] : Fin 3 → ℝ) i) ∧
    (∑ i, (![1 - p, p, 0] : Fin 3 → ℝ) i = 1) ∧
    (∀ i, 0 ≤ (![1 - p, 0, p] : Fin 3 → ℝ) i) ∧
    (∑ i, (![1 - p, 0, p] : Fin 3 → ℝ) i = 1) := by
  refine ⟨?_, by simp [Fin.sum_univ_three], ?_, by simp [Fin.sum_univ_three]⟩
  · intro i; fin_cases i <;> simp [sub_nonneg.mpr hp1, hp0]
  · intro i; fin_cases i <;> simp [sub_nonneg.mpr hp1, hp0]

private lemma threePointStarSet_tv_eq {x : Fin 3 → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx12 : x 0 ≠ x 1) (hx13 : x 0 ≠ x 2) (hx23 : x 1 ≠ x 2) :
    probTvDist (finiteAtomicMeasure ![1 - p, p, 0] x)
      (finiteAtomicMeasure ![1 - p, 0, p] x) = p := by
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; first
        | exact hx12 hij | exact hx13 hij | exact hx12 hij.symm
        | exact hx23 hij | exact hx13 hij.symm | exact hx23 hij.symm)
  obtain ⟨hwp_nn, _, hwq_nn, _⟩ := starWeights_props hp0 hp1
  rw [probTvDist_finiteAtomicMeasure_of_injective hx_inj hwp_nn hwq_nn,
    Fin.sum_univ_three]
  change 1 / 2 * (|(1 - p) - (1 - p)| + |p - 0| + |0 - p|) = p
  simp only [sub_self, abs_zero, sub_zero, zero_sub, abs_neg, abs_of_nonneg hp0]
  ring

/-- **Exact TV values on `𝒫_3^* ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]` (Lemma 1)**:
when `σ_P > 0`, `σ_Q > 0`, and `m_P ≠ m_Q`, every pair `(P, Q)` in
`threePointStarSet ∩ momentPairSet mP σP mQ σQ` has total variation distance equal to either
`(m_P - m_Q)^2 / ((σ_P + σ_Q)^2 + (m_P - m_Q)^2)` or
`(m_P - m_Q)^2 / ((σ_P - σ_Q)^2 + (m_P - m_Q)^2)`, and in particular at least
`(m_P - m_Q)^2 / ((σ_P + σ_Q)^2 + (m_P - m_Q)^2)`. -/
theorem mem_threePointStarSet_inter_momentPairSet_tv_cases {mP σP mQ σQ : ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ) {P Q : Measure ℝ}
    (hmem : (P, Q) ∈ threePointStarSet ∩ momentPairSet mP σP mQ σQ) :
    (probTvDist P Q = (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∨
      probTvDist P Q = (mP - mQ) ^ 2 / ((σP - σQ) ^ 2 + (mP - mQ) ^ 2)) ∧
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ≤ probTvDist P Q := by
  rw [Set.mem_inter_iff, mem_threePointStarSet_iff, mem_momentPairSet_iff] at hmem
  rcases hmem with ⟨⟨x, p, ⟨hp0, hp1⟩, rfl, rfl⟩,
    ⟨_, _, _, _, hmP, hmQ, _, _, hvP, hvQ⟩⟩
  obtain ⟨hwp_nn, hwp_sum, hwq_nn, hwq_sum⟩ := starWeights_props hp0 hp1
  have eq1 : (1 - p) * x 0 + p * x 1 = mP := by
    rw [integral_finiteAtomicMeasure_real x hwp_nn, Fin.sum_univ_three] at hmP
    simpa using hmP
  have eq2 : (1 - p) * x 0 ^ 2 + p * x 1 ^ 2 = mP ^ 2 + σP ^ 2 := by
    rw [variance_finiteAtomicMeasure x hwp_nn hwp_sum,
      Fin.sum_univ_three, Fin.sum_univ_three] at hvP
    change (1 - p) * x 0 ^ 2 + p * x 1 ^ 2 + 0 * x 2 ^ 2 -
      ((1 - p) * x 0 + p * x 1 + 0 * x 2) ^ 2 = σP ^ 2 at hvP
    linear_combination hvP + ((1 - p) * x 0 + p * x 1 + mP) * eq1
  have eq3 : (1 - p) * x 0 + p * x 2 = mQ := by
    rw [integral_finiteAtomicMeasure_real x hwq_nn, Fin.sum_univ_three] at hmQ
    simpa using hmQ
  have eq4 : (1 - p) * x 0 ^ 2 + p * x 2 ^ 2 = mQ ^ 2 + σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure x hwq_nn hwq_sum,
      Fin.sum_univ_three, Fin.sum_univ_three] at hvQ
    change (1 - p) * x 0 ^ 2 + 0 * x 1 ^ 2 + p * x 2 ^ 2 -
      ((1 - p) * x 0 + 0 * x 1 + p * x 2) ^ 2 = σQ ^ 2 at hvQ
    linear_combination hvQ + ((1 - p) * x 0 + p * x 2 + mQ) * eq3
  have hp_ne_zero : p ≠ 0 := by
    intro hpz
    rw [hpz] at eq1 eq3
    exact hm_ne (by linarith)
  have hp_ne_one : p ≠ 1 := by
    intro hpo
    rw [hpo] at eq1 eq2
    have h1 : x 1 = mP := by linarith
    have h2 : x 1 ^ 2 = mP ^ 2 + σP ^ 2 := by linarith
    rw [h1] at h2
    nlinarith [sq_pos_of_pos hσP]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_ne_zero)
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_ne_one)
  have hdiff12_sq : (p * (1 - p)) * (x 0 - x 1) ^ 2 = σP ^ 2 := by
    have h1 : (1 - p) * x 0 ^ 2 + p * x 1 ^ 2 - mP * ((1 - p) * x 0 + p * x 1) = σP ^ 2 := by
      linear_combination eq2 - mP * eq1
    rw [← eq1] at h1
    linear_combination h1
  have hdiff13_sq : (p * (1 - p)) * (x 0 - x 2) ^ 2 = σQ ^ 2 := by
    have h1 : (1 - p) * x 0 ^ 2 + p * x 2 ^ 2 - mQ * ((1 - p) * x 0 + p * x 2) = σQ ^ 2 := by
      linear_combination eq4 - mQ * eq3
    rw [← eq3] at h1
    linear_combination h1
  have hrel12 : p * (x 0 - x 1) = x 0 - mP := by linarith
  have hrel13 : p * (x 0 - x 2) = x 0 - mQ := by linarith
  have hx12 : x 0 ≠ x 1 := by
    intro heq
    rw [heq, sub_self, zero_pow two_ne_zero, mul_zero] at hdiff12_sq
    nlinarith [sq_pos_of_pos hσP]
  have hx13 : x 0 ≠ x 2 := by
    intro heq
    rw [heq, sub_self, zero_pow two_ne_zero, mul_zero] at hdiff13_sq
    nlinarith [sq_pos_of_pos hσQ]
  have hx23 : x 1 ≠ x 2 := by
    intro heq
    rw [heq] at eq1
    exact hm_ne (by linarith)
  have htv : probTvDist (finiteAtomicMeasure ![1 - p, p, 0] x)
      (finiteAtomicMeasure ![1 - p, 0, p] x) = p :=
    threePointStarSet_tv_eq hp0 hp1 hx12 hx13 hx23
  have hsqP : (1 - p) * (x 0 - mP) ^ 2 = p * σP ^ 2 := by
    calc (1 - p) * (x 0 - mP) ^ 2
        = (1 - p) * (p * (x 0 - x 1)) ^ 2 := by rw [hrel12]
      _ = p * ((p * (1 - p)) * (x 0 - x 1) ^ 2) := by ring
      _ = p * σP ^ 2 := by rw [hdiff12_sq]
  have hsqQ : (1 - p) * (x 0 - mQ) ^ 2 = p * σQ ^ 2 := by
    calc (1 - p) * (x 0 - mQ) ^ 2
        = (1 - p) * (p * (x 0 - x 2)) ^ 2 := by rw [hrel13]
      _ = p * ((p * (1 - p)) * (x 0 - x 2) ^ 2) := by ring
      _ = p * σQ ^ 2 := by rw [hdiff13_sq]
  have hcross_sq : ((1 - p) * (x 0 - mP) * (x 0 - mQ)) ^ 2 = (p * σP * σQ) ^ 2 := by
    calc ((1 - p) * (x 0 - mP) * (x 0 - mQ)) ^ 2
        = ((1 - p) * (x 0 - mP) ^ 2) * ((1 - p) * (x 0 - mQ) ^ 2) := by ring
      _ = (p * σP ^ 2) * (p * σQ ^ 2) := by rw [hsqP, hsqQ]
      _ = (p * σP * σQ) ^ 2 := by ring
  have hcases : probTvDist (finiteAtomicMeasure ![1 - p, p, 0] x)
      (finiteAtomicMeasure ![1 - p, 0, p] x) =
      (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∨
      probTvDist (finiteAtomicMeasure ![1 - p, p, 0] x)
        (finiteAtomicMeasure ![1 - p, 0, p] x) =
        (mP - mQ) ^ 2 / ((σP - σQ) ^ 2 + (mP - mQ) ^ 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq with hpos | hneg
    · right
      have hlin : (1 - p) * (mP - mQ) ^ 2 = p * (σP - σQ) ^ 2 := by
        have hident : (1 - p) * (mP - mQ) ^ 2 =
            (1 - p) * (x 0 - mP) ^ 2 + (1 - p) * (x 0 - mQ) ^ 2 -
              2 * ((1 - p) * (x 0 - mP) * (x 0 - mQ)) := by ring
        rw [hident, hsqP, hsqQ, hpos]
        ring
      have hden_pos : 0 < (σP - σQ) ^ 2 + (mP - mQ) ^ 2 := by
        have : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
        linarith [sq_nonneg (σP - σQ)]
      rw [htv, eq_div_iff hden_pos.ne']
      linarith
    · left
      have hlin : (1 - p) * (mP - mQ) ^ 2 = p * (σP + σQ) ^ 2 := by
        have hident : (1 - p) * (mP - mQ) ^ 2 =
            (1 - p) * (x 0 - mP) ^ 2 + (1 - p) * (x 0 - mQ) ^ 2 -
              2 * ((1 - p) * (x 0 - mP) * (x 0 - mQ)) := by ring
        rw [hident, hsqP, hsqQ, hneg]
        ring
      have hden_pos : 0 < (σP + σQ) ^ 2 + (mP - mQ) ^ 2 := by positivity
      rw [htv, eq_div_iff hden_pos.ne']
      linarith
  refine ⟨hcases, ?_⟩
  rcases hcases with h1 | h2
  · exact h1.ge
  · rw [h2]
    have hd2 : 0 < (σP - σQ) ^ 2 + (mP - mQ) ^ 2 := by
      have : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
      linarith [sq_nonneg (σP - σQ)]
    have hnum : 0 ≤ (mP - mQ) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ 4 * σP * σQ := by positivity
    have hexp : (σP + σQ) ^ 2 + (mP - mQ) ^ 2 - ((σP - σQ) ^ 2 + (mP - mQ) ^ 2) = 4 * σP * σQ := by
      ring
    have hden_le : (σP - σQ) ^ 2 + (mP - mQ) ^ 2 ≤ (σP + σQ) ^ 2 + (mP - mQ) ^ 2 := by
      linarith only [h4, hexp]
    exact div_le_div_of_nonneg_left hnum hd2 hden_le

/-- **Attainment in `𝒫_3^* ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]` (Lemma 1)**:
for `σ_P > 0`, `σ_Q > 0`, and `m_P ≠ m_Q`, there exists `(P, Q) ∈ threePointStarSet ∩ momentPairSet`
attaining `probTvDist P Q = (m_P - m_Q)^2 / ((σ_P + σ_Q)^2 + (m_P - m_Q)^2)`. -/
theorem exists_mem_threePointStarSet_inter_momentPairSet_tv_eq {mP σP mQ σQ : ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ) :
    ∃ P Q : Measure ℝ, (P, Q) ∈ threePointStarSet ∩ momentPairSet mP σP mQ σQ ∧
      probTvDist P Q = (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) := by
  let a := mP - mQ
  have ha : a ≠ 0 := sub_ne_zero.mpr hm_ne
  let s := σP + σQ
  have hs : 0 < s := add_pos hσP hσQ
  let d := s ^ 2 + a ^ 2
  have hd : 0 < d := by positivity
  let p := a ^ 2 / d
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hd).mpr (by linarith [sq_nonneg s])
  let x1 := (mP * σQ + mQ * σP) / s
  let x2 := mP + σP * s / a
  let x3 := mQ - σQ * s / a
  let xs : Fin 3 → ℝ := ![x1, x2, x3]
  let P := finiteAtomicMeasure ![1 - p, p, 0] xs
  let Q := finiteAtomicMeasure ![1 - p, 0, p] xs
  obtain ⟨hwp_nn, hwp_sum, hwq_nn, hwq_sum⟩ := starWeights_props hp0 hp1
  have hx12 : x1 ≠ x2 := by
    intro heq
    have hsub : x2 - x1 = 0 := sub_eq_zero.mpr heq.symm
    have hid : x2 - x1 = σP * d / (a * s) := by
      dsimp [x1, x2, d, s, a]; field_simp [hs.ne', ha]; ring
    rw [hid] at hsub
    exact (div_ne_zero (mul_pos hσP hd).ne' (mul_ne_zero ha hs.ne')) hsub
  have hx13 : x1 ≠ x3 := by
    intro heq
    have hsub : x1 - x3 = 0 := sub_eq_zero.mpr heq
    have hid : x1 - x3 = σQ * d / (a * s) := by
      dsimp [x1, x3, d, s, a]; field_simp [hs.ne', ha]; ring
    rw [hid] at hsub
    exact (div_ne_zero (mul_pos hσQ hd).ne' (mul_ne_zero ha hs.ne')) hsub
  have hx23 : x2 ≠ x3 := by
    intro heq
    have hsub : x2 - x3 = 0 := sub_eq_zero.mpr heq
    have hid : x2 - x3 = d / a := by
      dsimp [x2, x3, d, s, a]; field_simp [ha]; ring
    rw [hid] at hsub
    exact (div_ne_zero hd.ne' ha) hsub
  have hmP : ∫ x, x ∂P = mP := by
    rw [integral_finiteAtomicMeasure_real xs hwp_nn, Fin.sum_univ_three]
    change (1 - p) * x1 + p * x2 + 0 * x3 = mP
    dsimp [p, x1, x2, d, s, a]; field_simp [hd.ne', hs.ne', ha]; ring
  have hmQ : ∫ y, y ∂Q = mQ := by
    rw [integral_finiteAtomicMeasure_real xs hwq_nn, Fin.sum_univ_three]
    change (1 - p) * x1 + 0 * x2 + p * x3 = mQ
    dsimp [p, x1, x3, d, s, a]; field_simp [hd.ne', hs.ne', ha]; ring
  have hvP : Var[id; P] = σP ^ 2 := by
    rw [variance_finiteAtomicMeasure xs hwp_nn hwp_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    change (1 - p) * x1 ^ 2 + p * x2 ^ 2 + 0 * x3 ^ 2 -
      ((1 - p) * x1 + p * x2 + 0 * x3) ^ 2 = σP ^ 2
    dsimp [p, x1, x2, d, s, a]; field_simp [hd.ne', hs.ne', ha]; ring
  have hvQ : Var[id; Q] = σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure xs hwq_nn hwq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    change (1 - p) * x1 ^ 2 + 0 * x2 ^ 2 + p * x3 ^ 2 -
      ((1 - p) * x1 + 0 * x2 + p * x3) ^ 2 = σQ ^ 2
    dsimp [p, x1, x3, d, s, a]; field_simp [hd.ne', hs.ne', ha]; ring
  refine ⟨P, Q, ⟨mem_threePointStarSet_iff.mpr ⟨xs, p, ⟨hp0, hp1⟩, rfl, rfl⟩,
    mem_momentPairSet_iff.mpr ⟨isProbabilityMeasure_finiteAtomicMeasure xs hwp_nn hwp_sum,
      isProbabilityMeasure_finiteAtomicMeasure xs hwq_nn hwq_sum,
      memLp_finiteAtomicMeasure _ xs id 2, memLp_finiteAtomicMeasure _ xs id 2,
      hmP, hmQ, hσP.le, hσQ.le, hvP, hvQ⟩⟩, ?_⟩
  exact threePointStarSet_tv_eq hp0 hp1 hx12 hx13 hx23

/-- **Least total variation distance on `𝒫_3^* ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]` (Lemma 1)**:
for `σ_P > 0`, `σ_Q > 0`, and `m_P ≠ m_Q`, `(m_P - m_Q)^2 / ((σ_P + σ_Q)^2 + (m_P - m_Q)^2)` is the
minimum (`IsLeast`) of `probTvDist P Q` over `(P, Q) ∈ threePointStarSet ∩ momentPairSet`. -/
theorem isLeast_probTvDist_threePointStarSet_inter_momentPairSet {mP σP mQ σQ : ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ) :
    IsLeast
      {t : ℝ | ∃ P Q : Measure ℝ,
        (P, Q) ∈ threePointStarSet ∩ momentPairSet mP σP mQ σQ ∧ t = probTvDist P Q}
      ((mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, Q, hmem, htv⟩ := exists_mem_threePointStarSet_inter_momentPairSet_tv_eq hσP hσQ hm_ne
    exact ⟨P, Q, hmem, htv.symm⟩
  · rintro t ⟨P, Q, hmem, rfl⟩
    exact (mem_threePointStarSet_inter_momentPairSet_tv_cases hσP hσQ hm_ne hmem).2

/-! ### Lemma 2 and Remark 1: Unique Two-Point Pair and Exact Total Variation -/

/-- Denominator `v := √((σ_Q^2 - σ_P^2)^2 + 2 a^2 (σ_P^2 + σ_Q^2) + a^4)` in Lemma 2
(`a = m_P - m_Q`). -/
@[nolint defsWithUnderscore]
def twoPointMomentDenom (mP σP mQ σQ : ℝ) : ℝ :=
  √((σQ ^ 2 - σP ^ 2) ^ 2 + 2 * (mP - mQ) ^ 2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 4)

/-- Definitional unfolding of `twoPointMomentDenom`. -/
lemma twoPointMomentDenom_def (mP σP mQ σQ : ℝ) :
    twoPointMomentDenom mP σP mQ σQ =
      √((σQ ^ 2 - σP ^ 2) ^ 2 + 2 * (mP - mQ) ^ 2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 4) := by
  rfl

/-- Positivity of `twoPointMomentDenom` whenever `mP ≠ mQ`. -/
lemma twoPointMomentDenom_pos {mP σP mQ σQ : ℝ} (hm_ne : mP ≠ mQ) :
    0 < twoPointMomentDenom mP σP mQ σQ := by
  rw [twoPointMomentDenom_def]
  refine Real.sqrt_pos.mpr ?_
  have ha : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
  have ha4 : 0 < (mP - mQ) ^ 4 := by positivity
  have h1 : 0 ≤ (σQ ^ 2 - σP ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (mP - mQ) ^ 2 * (σP ^ 2 + σQ ^ 2) := by positivity
  linarith

/-- Square of `twoPointMomentDenom`. -/
lemma twoPointMomentDenom_sq (mP σP mQ σQ : ℝ) :
    (twoPointMomentDenom mP σP mQ σQ) ^ 2 =
      (σQ ^ 2 - σP ^ 2) ^ 2 + 2 * (mP - mQ) ^ 2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 4 := by
  rw [twoPointMomentDenom_def, Real.sq_sqrt]
  have h1 : 0 ≤ (σQ ^ 2 - σP ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (mP - mQ) ^ 2 * (σP ^ 2 + σQ ^ 2) := by positivity
  have h3 : 0 ≤ (mP - mQ) ^ 4 := by positivity
  linarith

/-- Strict inequality `v < (σ_P + σ_Q)^2 + a^2` when `σ_P > 0`, `σ_Q > 0`, and `m_P ≠ m_Q`. -/
lemma twoPointMomentDenom_lt_add_sq {mP σP mQ σQ : ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ) :
    twoPointMomentDenom mP σP mQ σQ < (σP + σQ) ^ 2 + (mP - mQ) ^ 2 := by
  have hsq_lt : (twoPointMomentDenom mP σP mQ σQ) ^ 2 < ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ^ 2 := by
    rw [twoPointMomentDenom_sq]
    have hid : ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ^ 2 -
        ((σQ ^ 2 - σP ^ 2) ^ 2 + 2 * (mP - mQ) ^ 2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 4) =
        4 * σP * σQ * ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) := by ring
    have hpos : 0 < 4 * σP * σQ * ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) := by
      have : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
      positivity
    linarith
  nlinarith [twoPointMomentDenom_pos (σP := σP) (σQ := σQ) hm_ne]

/-- **Exact TV distance on `𝒫_2 ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]` (Lemma 2)**:
for any `m_P ≠ m_Q` and any `(P, Q) ∈ discretePairSet 2 ∩ momentPairSet mP σP mQ σQ`,
`probTvDist P Q = (m_P - m_Q)^2 / twoPointMomentDenom mP σP mQ σQ`. -/
theorem mem_discretePairSet_two_inter_momentPairSet_probTvDist_eq {mP σP mQ σQ : ℝ}
    (hm_ne : mP ≠ mQ) {P Q : Measure ℝ}
    (hmem : (P, Q) ∈ discretePairSet 2 ∩ momentPairSet mP σP mQ σQ) :
    probTvDist P Q = (mP - mQ) ^ 2 / twoPointMomentDenom mP σP mQ σQ := by
  rw [Set.mem_inter_iff, mem_discretePairSet_iff, mem_momentPairSet_iff] at hmem
  rcases hmem with ⟨⟨x, pvec, qvec, hp_nn, hp_sum, hq_nn, hq_sum, rfl, rfl⟩,
    ⟨_, _, _, _, hmP, hmQ, _, _, hvP, hvQ⟩⟩
  let a := mP - mQ
  have ha : a ≠ 0 := sub_ne_zero.mpr hm_ne
  let p := pvec 1
  let q := qvec 1
  have hp0 : 0 ≤ p := hp_nn 1
  have h1mp0 : 0 ≤ 1 - p := by
    have : pvec 0 + pvec 1 = 1 := by simpa [Fin.sum_univ_two] using hp_sum
    linarith [hp_nn 0]
  have hq0 : 0 ≤ q := hq_nn 1
  have h1mq0 : 0 ≤ 1 - q := by
    have : qvec 0 + qvec 1 = 1 := by simpa [Fin.sum_univ_two] using hq_sum
    linarith [hq_nn 0]
  have hpvec_eq : pvec = ![1 - p, p] := by
    ext i; fin_cases i
    · have : pvec 0 + pvec 1 = 1 := by simpa [Fin.sum_univ_two] using hp_sum
      simp [p]; linarith
    · simp [p]
  have hqvec_eq : qvec = ![1 - q, q] := by
    ext i; fin_cases i
    · have : qvec 0 + qvec 1 = 1 := by simpa [Fin.sum_univ_two] using hq_sum
      simp [q]; linarith
    · simp [q]
  have eq1 : (1 - p) * x 0 + p * x 1 = mP := by
    rw [integral_finiteAtomicMeasure_real x hp_nn, Fin.sum_univ_two, hpvec_eq] at hmP
    simpa using hmP
  have eq2 : (1 - p) * x 0 ^ 2 + p * x 1 ^ 2 = mP ^ 2 + σP ^ 2 := by
    rw [variance_finiteAtomicMeasure x hp_nn hp_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      hpvec_eq] at hvP
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hvP
    linear_combination hvP + ((1 - p) * x 0 + p * x 1 + mP) * eq1
  have eq3 : (1 - q) * x 0 + q * x 1 = mQ := by
    rw [integral_finiteAtomicMeasure_real x hq_nn, Fin.sum_univ_two, hqvec_eq] at hmQ
    simpa using hmQ
  have eq4 : (1 - q) * x 0 ^ 2 + q * x 1 ^ 2 = mQ ^ 2 + σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure x hq_nn hq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      hqvec_eq] at hvQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hvQ
    linear_combination hvQ + ((1 - q) * x 0 + q * x 1 + mQ) * eq3
  let δ := x 1 - x 0
  have hpq_δ : (p - q) * δ = a := by
    dsimp [δ, a]; linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpq_δ; exact ha hpq_δ.symm
  have hx01 : x 0 ≠ x 1 := fun h ↦ hδ_ne (sub_eq_zero.mpr h.symm)
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hx01 | exact absurd hij.symm hx01
  have hsum_x : a * (x 0 + x 1) = a * (mP + mQ) + σP ^ 2 - σQ ^ 2 := by
    have hdiff2 : (p - q) * (x 1 ^ 2 - x 0 ^ 2) = mP ^ 2 + σP ^ 2 - mQ ^ 2 - σQ ^ 2 := by linarith
    have hfac : (p - q) * (x 1 ^ 2 - x 0 ^ 2) = ((p - q) * δ) * (x 0 + x 1) := by
      dsimp [δ]; ring
    rw [hfac, hpq_δ] at hdiff2
    dsimp [a] at hdiff2 ⊢
    linear_combination hdiff2
  have hprodP : (mP - x 0) * (x 1 - mP) = σP ^ 2 := by
    have hpδ : p * (x 1 - x 0) = mP - x 0 := by linarith
    have h1mpδ : (1 - p) * (x 1 - x 0) = x 1 - mP := by linarith
    have hvar_id : p * (1 - p) * (x 1 - x 0) ^ 2 = σP ^ 2 := by
      linear_combination eq2 - ((1 - p) * x 0 + p * x 1 + mP) * eq1
    calc (mP - x 0) * (x 1 - mP)
        = (p * (x 1 - x 0)) * ((1 - p) * (x 1 - x 0)) := by rw [hpδ, h1mpδ]
      _ = p * (1 - p) * (x 1 - x 0) ^ 2 := by ring
      _ = σP ^ 2 := hvar_id
  have hδ_sq : a ^ 2 * δ ^ 2 = (twoPointMomentDenom mP σP mQ σQ) ^ 2 := by
    rw [twoPointMomentDenom_sq]
    have h2x0 : a * (2 * x 0) = a * (mP + mQ) + σP ^ 2 - σQ ^ 2 - a * δ := by
      linear_combination hsum_x
    have h2x1 : a * (2 * x 1) = a * (mP + mQ) + σP ^ 2 - σQ ^ 2 + a * δ := by
      linear_combination hsum_x
    have h4prod : (a * (2 * mP) - a * (2 * x 0)) * (a * (2 * x 1) - a * (2 * mP)) =
        4 * a ^ 2 * σP ^ 2 := by
      linear_combination 4 * a ^ 2 * hprodP
    rw [h2x0, h2x1] at h4prod
    dsimp [δ, a] at h4prod ⊢
    linear_combination h4prod
  have htv : probTvDist (finiteAtomicMeasure pvec x) (finiteAtomicMeasure qvec x) = |p - q| := by
    rw [probTvDist_finiteAtomicMeasure_of_injective hx_inj hp_nn hq_nn,
      Fin.sum_univ_two, hpvec_eq, hqvec_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : |1 - p - (1 - q)| = |p - q| := by
      rw [show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]
    rw [h0]
    ring
  rw [htv]
  have hv_pos : 0 < twoPointMomentDenom mP σP mQ σQ := twoPointMomentDenom_pos hm_ne
  have habs_δ : |a| * |δ| = twoPointMomentDenom mP σP mQ σQ := by
    have hsq : (|a| * |δ|) ^ 2 = (twoPointMomentDenom mP σP mQ σQ) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]; exact hδ_sq
    have hnn1 : 0 ≤ |a| * |δ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have habs_pq : |p - q| * |δ| = |a| := by
    rw [← abs_mul, hpq_δ]
  have hδ_abs_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  rw [eq_div_iff hv_pos.ne', ← habs_δ]
  calc |p - q| * (|a| * |δ|)
      = (|p - q| * |δ|) * |a| := by ring
    _ = |a| * |a| := by rw [habs_pq]
    _ = (mP - mQ) ^ 2 := by rw [← sq, sq_abs]

/-- **Existence and uniqueness in `𝒫_2 ∩ 𝒫[m_P, σ_P; m_Q, σ_Q]` (Lemma 2)**:
when `m_P ≠ m_Q`, `0 ≤ σ_P`, and `0 ≤ σ_Q`, there exists a unique pair `(P, Q)` of probability
measures in `discretePairSet 2 ∩ momentPairSet mP σP mQ σQ`. -/
theorem existsUnique_mem_discretePairSet_two_inter_momentPairSet {mP σP mQ σQ : ℝ}
    (hm_ne : mP ≠ mQ) (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) :
    ∃! PQ : Measure ℝ × Measure ℝ,
      PQ ∈ discretePairSet 2 ∩ momentPairSet mP σP mQ σQ := by
  let a := mP - mQ
  have ha : a ≠ 0 := sub_ne_zero.mpr hm_ne
  let v := twoPointMomentDenom mP σP mQ σQ
  have hv : 0 < v := twoPointMomentDenom_pos hm_ne
  have hv_sq : v ^ 2 = (σQ ^ 2 - σP ^ 2) ^ 2 + 2 * a ^ 2 * (σP ^ 2 + σQ ^ 2) + a ^ 4 :=
    twoPointMomentDenom_sq mP σP mQ σQ
  let δ := v / |a|
  have hδ_pos : 0 < δ := div_pos hv (abs_pos.mpr ha)
  let S := mP + mQ + (σP ^ 2 - σQ ^ 2) / a
  let x1 := (S - δ) / 2
  let x2 := (S + δ) / 2
  let p := (mP - x1) / δ
  let q := (mQ - x1) / δ
  have hdiff : x2 - x1 = δ := by dsimp [x1, x2]; ring
  have hsum : x1 + x2 = S := by dsimp [x1, x2]; ring
  have hprodP : (mP - x1) * (x2 - mP) = σP ^ 2 := by
    have h4 : (2 * mP - 2 * x1) * (2 * x2 - 2 * mP) = 4 * σP ^ 2 := by
      have hx1_2 : 2 * x1 = S - δ := by dsimp [x1]; ring
      have hx2_2 : 2 * x2 = S + δ := by dsimp [x2]; ring
      rw [hx1_2, hx2_2]
      have hδ2 : δ ^ 2 = v ^ 2 / a ^ 2 := by dsimp [δ]; rw [div_pow, sq_abs]
      have hsub_sq : (2 * mP - (S - δ)) * (S + δ - 2 * mP) = δ ^ 2 - (2 * mP - S) ^ 2 := by ring
      rw [hsub_sq, hδ2, hv_sq]
      dsimp [S, a]
      field_simp [ha]
      ring
    linarith
  have hprodQ : (mQ - x1) * (x2 - mQ) = σQ ^ 2 := by
    have h4 : (2 * mQ - 2 * x1) * (2 * x2 - 2 * mQ) = 4 * σQ ^ 2 := by
      have hx1_2 : 2 * x1 = S - δ := by dsimp [x1]; ring
      have hx2_2 : 2 * x2 = S + δ := by dsimp [x2]; ring
      rw [hx1_2, hx2_2]
      have hδ2 : δ ^ 2 = v ^ 2 / a ^ 2 := by dsimp [δ]; rw [div_pow, sq_abs]
      have hsub_sq : (2 * mQ - (S - δ)) * (S + δ - 2 * mQ) = δ ^ 2 - (2 * mQ - S) ^ 2 := by ring
      rw [hsub_sq, hδ2, hv_sq]
      dsimp [S, a]
      field_simp [ha]
      ring
    linarith
  have h1mp : 1 - p = (x2 - mP) / δ := by
    dsimp [p]; rw [one_sub_div hδ_pos.ne', ← hdiff]; ring
  have h1mq : 1 - q = (x2 - mQ) / δ := by
    dsimp [q]; rw [one_sub_div hδ_pos.ne', ← hdiff]; ring
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 := by
    have hmul : p * (1 - p) = σP ^ 2 / δ ^ 2 := by
      rw [h1mp]; dsimp [p]; rw [div_mul_div_comm, hprodP, ← sq δ]
    have hprod_nn : 0 ≤ p * (1 - p) := by rw [hmul]; positivity
    constructor
    · by_contra hlt
      have hp_neg : p < 0 := not_le.mp hlt
      have h1mp_pos : 0 < 1 - p := by linarith
      nlinarith
    · by_contra hgt
      have hp_gt : 1 < p := not_le.mp hgt
      have h1mp_neg : 1 - p < 0 := by linarith
      nlinarith
  have hq_bounds : 0 ≤ q ∧ q ≤ 1 := by
    have hmul : q * (1 - q) = σQ ^ 2 / δ ^ 2 := by
      rw [h1mq]; dsimp [q]; rw [div_mul_div_comm, hprodQ, ← sq δ]
    have hprod_nn : 0 ≤ q * (1 - q) := by rw [hmul]; positivity
    constructor
    · by_contra hlt
      have hq_neg : q < 0 := not_le.mp hlt
      have h1mq_pos : 0 < 1 - q := by linarith
      nlinarith
    · by_contra hgt
      have hq_gt : 1 < q := not_le.mp hgt
      have h1mq_neg : 1 - q < 0 := by linarith
      nlinarith
  let xs : Fin 2 → ℝ := ![x1, x2]
  let P0 := finiteAtomicMeasure ![1 - p, p] xs
  let Q0 := finiteAtomicMeasure ![1 - q, q] xs
  have hwp_nn : ∀ i, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [sub_nonneg.mpr hp_bounds.2, hp_bounds.1]
  have hwp_sum : ∑ i, (![1 - p, p] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
  have hwq_nn : ∀ i, 0 ≤ (![1 - q, q] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [sub_nonneg.mpr hq_bounds.2, hq_bounds.1]
  have hwq_sum : ∑ i, (![1 - q, q] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
  have hmP0 : ∫ x, x ∂P0 = mP := by
    rw [integral_finiteAtomicMeasure_real xs hwp_nn, Fin.sum_univ_two]
    change (1 - p) * x1 + p * x2 = mP
    dsimp [p]; field_simp [hδ_pos.ne']; linear_combination (mP - x1) * hdiff
  have hmQ0 : ∫ y, y ∂Q0 = mQ := by
    rw [integral_finiteAtomicMeasure_real xs hwq_nn, Fin.sum_univ_two]
    change (1 - q) * x1 + q * x2 = mQ
    dsimp [q]; field_simp [hδ_pos.ne']; linear_combination (mQ - x1) * hdiff
  have hvP0 : Var[id; P0] = σP ^ 2 := by
    rw [variance_finiteAtomicMeasure xs hwp_nn hwp_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 - p) * x1 ^ 2 + p * x2 ^ 2 - ((1 - p) * x1 + p * x2) ^ 2 = σP ^ 2
    have hm1 : (1 - p) * x1 + p * x2 = mP := by
      dsimp [p]; field_simp [hδ_pos.ne']; linear_combination (mP - x1) * hdiff
    rw [hm1]
    have hvar_id : (1 - p) * x1 ^ 2 + p * x2 ^ 2 - mP ^ 2 = p * (1 - p) * δ ^ 2 := by
      rw [← hdiff]
      linear_combination ((1 - p) * x1 + p * x2 + mP) * hm1
    rw [hvar_id, h1mp]
    dsimp [p]
    rw [div_mul_div_comm, ← sq δ, div_mul_cancel₀ _ (sq_pos_of_ne_zero hδ_pos.ne').ne']
    exact hprodP
  have hvQ0 : Var[id; Q0] = σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure xs hwq_nn hwq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 - q) * x1 ^ 2 + q * x2 ^ 2 - ((1 - q) * x1 + q * x2) ^ 2 = σQ ^ 2
    have hm1 : (1 - q) * x1 + q * x2 = mQ := by
      dsimp [q]; field_simp [hδ_pos.ne']; linear_combination (mQ - x1) * hdiff
    rw [hm1]
    have hvar_id : (1 - q) * x1 ^ 2 + q * x2 ^ 2 - mQ ^ 2 = q * (1 - q) * δ ^ 2 := by
      rw [← hdiff]
      linear_combination ((1 - q) * x1 + q * x2 + mQ) * hm1
    rw [hvar_id, h1mq]
    dsimp [q]
    rw [div_mul_div_comm, ← sq δ, div_mul_cancel₀ _ (sq_pos_of_ne_zero hδ_pos.ne').ne']
    exact hprodQ
  refine ⟨(P0, Q0), ⟨mem_discretePairSet_iff.mpr
      ⟨xs, ![1 - p, p], ![1 - q, q], hwp_nn, hwp_sum, hwq_nn, hwq_sum, rfl, rfl⟩,
    mem_momentPairSet_iff.mpr ⟨isProbabilityMeasure_finiteAtomicMeasure xs hwp_nn hwp_sum,
      isProbabilityMeasure_finiteAtomicMeasure xs hwq_nn hwq_sum,
      memLp_finiteAtomicMeasure _ xs id 2, memLp_finiteAtomicMeasure _ xs id 2,
      hmP0, hmQ0, hσP, hσQ, hvP0, hvQ0⟩⟩, ?_⟩
  rintro ⟨P', Q'⟩ hmem'
  rw [Set.mem_inter_iff, mem_discretePairSet_iff, mem_momentPairSet_iff] at hmem'
  rcases hmem' with ⟨⟨y, py, qy, hpy_nn, hpy_sum, hqy_nn, hqy_sum, rfl, rfl⟩,
    ⟨_, _, _, _, hmP', hmQ', _, _, hvP', hvQ'⟩⟩
  let py1 := py 1
  let qy1 := qy 1
  have hpy_eq : py = ![1 - py1, py1] := by
    ext i; fin_cases i
    · have : py 0 + py 1 = 1 := by simpa [Fin.sum_univ_two] using hpy_sum
      simp [py1]; linarith
    · simp [py1]
  have hqy_eq : qy = ![1 - qy1, qy1] := by
    ext i; fin_cases i
    · have : qy 0 + qy 1 = 1 := by simpa [Fin.sum_univ_two] using hqy_sum
      simp [qy1]; linarith
    · simp [qy1]
  have eq1' : (1 - py1) * y 0 + py1 * y 1 = mP := by
    rw [integral_finiteAtomicMeasure_real y hpy_nn, Fin.sum_univ_two, hpy_eq] at hmP'
    simpa using hmP'
  have eq2' : (1 - py1) * y 0 ^ 2 + py1 * y 1 ^ 2 = mP ^ 2 + σP ^ 2 := by
    rw [variance_finiteAtomicMeasure y hpy_nn hpy_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      hpy_eq] at hvP'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hvP'
    linear_combination hvP' + ((1 - py1) * y 0 + py1 * y 1 + mP) * eq1'
  have eq3' : (1 - qy1) * y 0 + qy1 * y 1 = mQ := by
    rw [integral_finiteAtomicMeasure_real y hqy_nn, Fin.sum_univ_two, hqy_eq] at hmQ'
    simpa using hmQ'
  have eq4' : (1 - qy1) * y 0 ^ 2 + qy1 * y 1 ^ 2 = mQ ^ 2 + σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure y hqy_nn hqy_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      hqy_eq] at hvQ'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hvQ'
    linear_combination hvQ' + ((1 - qy1) * y 0 + qy1 * y 1 + mQ) * eq3'
  let δ' := y 1 - y 0
  have hpq_δ' : (py1 - qy1) * δ' = a := by dsimp [δ', a]; linarith
  have hsum_y : a * (y 0 + y 1) = a * (mP + mQ) + σP ^ 2 - σQ ^ 2 := by
    have hdiff2 : (py1 - qy1) * (y 1 ^ 2 - y 0 ^ 2) = mP ^ 2 + σP ^ 2 - mQ ^ 2 - σQ ^ 2 := by
      linarith
    have hfac : (py1 - qy1) * (y 1 ^ 2 - y 0 ^ 2) = ((py1 - qy1) * δ') * (y 0 + y 1) := by
      dsimp [δ']; ring
    rw [hfac, hpq_δ'] at hdiff2
    dsimp [a] at hdiff2 ⊢
    linear_combination hdiff2
  have hsum_y_eq : y 0 + y 1 = S := by
    apply mul_left_cancel₀ ha
    rw [hsum_y]; dsimp [S]; field_simp [ha]; ring
  have hprodP' : (mP - y 0) * (y 1 - mP) = σP ^ 2 := by
    have hpδ : py1 * (y 1 - y 0) = mP - y 0 := by linarith
    have h1mpδ : (1 - py1) * (y 1 - y 0) = y 1 - mP := by linarith
    have hvar_id : py1 * (1 - py1) * (y 1 - y 0) ^ 2 = σP ^ 2 := by
      linear_combination eq2' - ((1 - py1) * y 0 + py1 * y 1 + mP) * eq1'
    calc (mP - y 0) * (y 1 - mP)
        = (py1 * (y 1 - y 0)) * ((1 - py1) * (y 1 - y 0)) := by rw [hpδ, h1mpδ]
      _ = py1 * (1 - py1) * (y 1 - y 0) ^ 2 := by ring
      _ = σP ^ 2 := hvar_id
  have hδ'_sq : δ' ^ 2 = δ ^ 2 := by
    apply mul_left_cancel₀ (sq_pos_of_ne_zero ha).ne'
    have h2y0 : 2 * y 0 = S - δ' := by dsimp [δ']; linarith
    have h2y1 : 2 * y 1 = S + δ' := by dsimp [δ']; linarith
    have h4prod : (2 * mP - 2 * y 0) * (2 * y 1 - 2 * mP) = 4 * σP ^ 2 := by linarith
    rw [h2y0, h2y1] at h4prod
    have hδ2 : δ ^ 2 = v ^ 2 / a ^ 2 := by dsimp [δ]; rw [div_pow, sq_abs]
    rw [hδ2, hv_sq]
    dsimp [S, a] at h4prod ⊢
    field_simp [ha] at h4prod ⊢
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδ'_sq with hδ_pos_eq | hδ_neg_eq
  · have hy0 : y 0 = x1 := by dsimp [x1, δ'] at *; linarith
    have hy1 : y 1 = x2 := by dsimp [x2, δ'] at *; linarith
    have hpy1_eq : py1 = p := by
      apply mul_left_cancel₀ hδ_pos.ne'
      have h1 : py1 * δ = mP - x1 := by
        have : py1 * δ' = mP - y 0 := by dsimp [δ']; linarith
        rwa [hδ_pos_eq, hy0] at this
      have h2 : p * δ = mP - x1 := by dsimp [p]; exact div_mul_cancel₀ _ hδ_pos.ne'
      linarith
    have hqy1_eq : qy1 = q := by
      apply mul_left_cancel₀ hδ_pos.ne'
      have h1 : qy1 * δ = mQ - x1 := by
        have : qy1 * δ' = mQ - y 0 := by dsimp [δ']; linarith
        rwa [hδ_pos_eq, hy0] at this
      have h2 : q * δ = mQ - x1 := by dsimp [q]; exact div_mul_cancel₀ _ hδ_pos.ne'
      linarith
    have hy_eq : y = xs := by
      ext i; fin_cases i <;> simp [xs, hy0, hy1]
    have hpy_full : py = ![1 - p, p] := by rw [hpy_eq, hpy1_eq]
    have hqy_full : qy = ![1 - q, q] := by rw [hqy_eq, hqy1_eq]
    rw [hy_eq, hpy_full, hqy_full]
  · have hy0 : y 0 = x2 := by dsimp [x2, δ'] at *; linarith
    have hy1 : y 1 = x1 := by dsimp [x1, δ'] at *; linarith
    have hpy1_eq : py1 = 1 - p := by
      apply mul_left_cancel₀ hδ_pos.ne'
      have h1 : py1 * (-δ) = mP - x2 := by
        have : py1 * δ' = mP - y 0 := by dsimp [δ']; linarith
        rwa [hδ_neg_eq, hy0] at this
      have h2 : (1 - p) * δ = x2 - mP := by rw [h1mp]; exact div_mul_cancel₀ _ hδ_pos.ne'
      linarith
    have hqy1_eq : qy1 = 1 - q := by
      apply mul_left_cancel₀ hδ_pos.ne'
      have h1 : qy1 * (-δ) = mQ - x2 := by
        have : qy1 * δ' = mQ - y 0 := by dsimp [δ']; linarith
        rwa [hδ_neg_eq, hy0] at this
      have h2 : (1 - q) * δ = x2 - mQ := by rw [h1mq]; exact div_mul_cancel₀ _ hδ_pos.ne'
      linarith
    have hP_swap : finiteAtomicMeasure py y = P0 := by
      dsimp [P0]
      rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_two, Fin.sum_univ_two,
        hpy_eq, hpy1_eq]
      simp only [xs, hy0, hy1, Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel]
      rw [add_comm]
    have hQ_swap : finiteAtomicMeasure qy y = Q0 := by
      dsimp [Q0]
      rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_two, Fin.sum_univ_two,
        hqy_eq, hqy1_eq]
      simp only [xs, hy0, hy1, Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel]
      rw [add_comm]
    exact Prod.ext hP_swap hQ_swap

/-- **Strict suboptimality of two-point pairs when both variances are positive (Remark 1)**:
when `m_P ≠ m_Q`, `σ_P > 0`, and `σ_Q > 0`, the unique two-point pair in
`discretePairSet 2 ∩ momentPairSet mP σP mQ σQ` has total variation distance strictly greater than
`(m_P - m_Q)^2 / ((σ_P + σ_Q)^2 + (m_P - m_Q)^2)`. -/
theorem twoPoint_probTvDist_gt_lowerBound_of_pos {mP σP mQ σQ : ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ) {P Q : Measure ℝ}
    (hmem : (P, Q) ∈ discretePairSet 2 ∩ momentPairSet mP σP mQ σQ) :
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) < probTvDist P Q := by
  rw [mem_discretePairSet_two_inter_momentPairSet_probTvDist_eq hm_ne hmem]
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne))
    (twoPointMomentDenom_pos hm_ne) (twoPointMomentDenom_lt_add_sq hσP hσQ hm_ne)

/-! ### Lemma 4 and Appendix A: Linear Independence of Moment-Constraint Gradients -/

/-- The six moment-constraint gradients `{∇_{p,q,x} g_k}_{k : Fin 6}` at `(x, p, q)` on
`Fin n × Fin 3`, where `(i, 0)` corresponds to `∂/∂p_i`, `(i, 1)` to `∂/∂q_i`, and `(i, 2)` to
`∂/∂x_i`. -/
@[nolint defsWithUnderscore]
def momentConstraintGrad {n : ℕ} (x p q : Fin n → ℝ) (k : Fin 6) : Fin n × Fin 3 → ℝ :=
  fun ij ↦ match k, ij.2 with
  | 0, 0 => 1
  | 1, 0 => x ij.1
  | 2, 0 => x ij.1 ^ 2
  | 3, 1 => 1
  | 4, 1 => x ij.1
  | 5, 1 => x ij.1 ^ 2
  | 1, 2 => p ij.1
  | 2, 2 => 2 * p ij.1 * x ij.1
  | 4, 2 => q ij.1
  | 5, 2 => 2 * q ij.1 * x ij.1
  | _, _ => 0

/-- Definitional unfolding of `momentConstraintGrad`. -/
lemma momentConstraintGrad_def {n : ℕ} (x p q : Fin n → ℝ) :
    momentConstraintGrad x p q =
      fun k ij ↦ match k, ij.2 with
      | 0, 0 => 1
      | 1, 0 => x ij.1
      | 2, 0 => x ij.1 ^ 2
      | 3, 1 => 1
      | 4, 1 => x ij.1
      | 5, 1 => x ij.1 ^ 2
      | 1, 2 => p ij.1
      | 2, 2 => 2 * p ij.1 * x ij.1
      | 4, 2 => q ij.1
      | 5, 2 => 2 * q ij.1 * x ij.1
      | _, _ => 0 := by
  rfl

private lemma quad_roots_three {a b c x1 x2 x3 : ℝ}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (he1 : a + b * x1 + c * x1 ^ 2 = 0)
    (he2 : a + b * x2 + c * x2 ^ 2 = 0)
    (he3 : a + b * x3 + c * x3 ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd12 : (x2 - x1) * (b + c * (x1 + x2)) = 0 := by
    linear_combination he2 - he1
  have hd13 : (x3 - x1) * (b + c * (x1 + x3)) = 0 := by
    linear_combination he3 - he1
  have hl12 : b + c * (x1 + x2) = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12.symm)
  have hl13 : b + c * (x1 + x3) = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13.symm)
  have hdiff23 : (x3 - x2) * c = 0 := by linear_combination hl13 - hl12
  have hc : c = 0 := (mul_eq_zero.mp hdiff23).resolve_left (sub_ne_zero.mpr h23.symm)
  have hb : b = 0 := by linear_combination hl12 - (x1 + x2) * hc
  have ha : a = 0 := by linear_combination he1 - x1 * hb - x1 ^ 2 * hc
  exact ⟨ha, hb, hc⟩

private lemma quad_root_and_deriv {a b c x1 x2 : ℝ} (h12 : x1 ≠ x2)
    (he1 : a + b * x1 + c * x1 ^ 2 = 0)
    (he2 : a + b * x2 + c * x2 ^ 2 = 0)
    (hd1 : b + 2 * c * x1 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hdiff : (x2 - x1) * (b + c * (x1 + x2)) = 0 := by linear_combination he2 - he1
  have hl : b + c * (x1 + x2) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h12.symm)
  have hdiff_c : (x2 - x1) * c = 0 := by linear_combination hl - hd1
  have hc : c = 0 := (mul_eq_zero.mp hdiff_c).resolve_left (sub_ne_zero.mpr h12.symm)
  have hb : b = 0 := by linear_combination hd1 - 2 * x1 * hc
  have ha : a = 0 := by linear_combination he1 - x1 * hb - x1 ^ 2 * hc
  exact ⟨ha, hb, hc⟩

private lemma exists_other_pos_of_var_pos {n : ℕ} {x p : Fin n → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hσ : 0 < (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2) (i0 : Fin n) :
    ∃ j ≠ i0, 0 < p j := by
  by_contra hno
  push Not at hno
  have hp_zero : ∀ j ≠ i0, p j = 0 := fun j hj ↦ le_antisymm (hno j hj) (hp_nn j)
  have hpi0 : p i0 = 1 := by
    rw [← hp_sum, Finset.sum_eq_single i0]
    · intro j _ hj; exact hp_zero j hj
    · simp
  have h1 : ∑ i, p i * x i = x i0 := by
    rw [Finset.sum_eq_single i0]
    · simp [hpi0]
    · intro j _ hj; simp [hp_zero j hj]
    · simp
  have h2 : ∑ i, p i * x i ^ 2 = x i0 ^ 2 := by
    rw [Finset.sum_eq_single i0]
    · simp [hpi0]
    · intro j _ hj; simp [hp_zero j hj]
    · simp
  rw [h1, h2, sub_self] at hσ
  exact lt_irrefl 0 hσ

/-- **Linear independence of moment-constraint gradients (Lemma 4 & Appendix A)**:
for any configuration `(x, p, q)` on `Fin n` with pairwise distinct support points
`Function.Injective x`, nonnegative unit-sum weights `p, q`, distinct means
`∑ p_i x_i ≠ ∑ q_i x_i`, and strictly positive variances, the six constraint gradients
`{∇_{p,q,x} g_k}_{k : Fin 6}` are linearly independent over `ℝ`. -/
theorem momentConstraintGradients_linearIndependent {n : ℕ} {x p q : Fin n → ℝ}
    (hx : Function.Injective x)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    (hm_ne : (∑ i, p i * x i) ≠ (∑ i, q i * x i))
    (hσP : 0 < (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2)
    (hσQ : 0 < (∑ i, q i * x i ^ 2) - (∑ i, q i * x i) ^ 2) :
    LinearIndependent ℝ (momentConstraintGrad x p q) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  have hp_eq (i : Fin n) : α 0 + α 1 * x i + α 2 * x i ^ 2 = 0 := by
    have h := congrFun hsum (i, 0)
    simp only [Finset.sum_apply, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul,
      momentConstraintGrad, Pi.zero_apply] at h
    linarith
  have hq_eq (i : Fin n) : α 3 + α 4 * x i + α 5 * x i ^ 2 = 0 := by
    have h := congrFun hsum (i, 1)
    simp only [Finset.sum_apply, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul,
      momentConstraintGrad, Pi.zero_apply] at h
    linarith
  have hx_eq (i : Fin n) :
      p i * (α 1 + 2 * α 2 * x i) + q i * (α 4 + 2 * α 5 * x i) = 0 := by
    have h := congrFun hsum (i, 2)
    simp only [Finset.sum_apply, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul,
      momentConstraintGrad, Pi.zero_apply] at h
    linarith
  have hfinish : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 ∧ α 3 = 0 ∧ α 4 = 0 ∧ α 5 = 0 →
      ∀ k : Fin 6, α k = 0 := by
    rintro ⟨h0, h1, h2, h3, h4, h5⟩ k
    fin_cases k <;> assumption
  apply hfinish
  let Npq : Finset (Fin n) := Finset.univ.filter fun i ↦ p i ≠ q i ∧ 0 < p i ∧ 0 < q i
  let Npeq : Finset (Fin n) := Finset.univ.filter fun i ↦ p i = q i ∧ 0 < p i
  let Nq0 : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < p i ∧ q i = 0
  let Np0 : Finset (Fin n) := Finset.univ.filter fun i ↦ p i = 0 ∧ 0 < q i
  by_cases h3 : 3 ≤ Npq.card
  · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at hs_card
    rcases hs_card with ⟨i1, i2, i3, h12, h13, h23, rfl⟩
    have hx12 : x i1 ≠ x i2 := hx.ne h12
    have hx13 : x i1 ≠ x i3 := hx.ne h13
    have hx23 : x i2 ≠ x i3 := hx.ne h23
    obtain ⟨h0, h1, h2⟩ := quad_roots_three hx12 hx13 hx23 (hp_eq i1) (hp_eq i2) (hp_eq i3)
    obtain ⟨h3', h4, h5⟩ := quad_roots_three hx12 hx13 hx23 (hq_eq i1) (hq_eq i2) (hq_eq i3)
    exact ⟨h0, h1, h2, h3', h4, h5⟩
  · push Not at h3
    have hle2 : Npq.card ≤ 2 := Nat.lt_succ_iff.mp h3
    interval_cases hcard : Npq.card
    · have hNpq_empty : Npq = ∅ := Finset.card_eq_zero.mp hcard
      have hp_ne_q : p ≠ q := fun heq ↦ hm_ne (by simp [heq])
      have hex_q0 : ∃ i1 ∈ Nq0, True := by
        by_contra hno
        have hle : ∀ i, p i ≤ q i := by
          intro i
          by_contra hgt
          have hgt' : q i < p i := not_le.mp hgt
          have hp_pos : 0 < p i := lt_of_le_of_lt (hq_nn i) hgt'
          rcases eq_or_lt_of_le (hq_nn i) with hqz | hq_pos
          · exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_pos, hqz.symm⟩, trivial⟩
          · have : i ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt'.ne', hp_pos, hq_pos⟩
            rw [hNpq_empty] at this; simp at this
        have heq : p = q := by
          ext i
          by_contra hne
          have hlt : p i < q i := lt_of_le_of_ne (hle i) hne
          have hsum_lt : ∑ j, p j < ∑ j, q j :=
            Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith
        exact hp_ne_q heq
      have hex_p0 : ∃ i2 ∈ Np0, True := by
        by_contra hno
        have hle : ∀ i, q i ≤ p i := by
          intro i
          by_contra hgt
          have hgt' : p i < q i := not_le.mp hgt
          have hq_pos : 0 < q i := lt_of_le_of_lt (hp_nn i) hgt'
          rcases eq_or_lt_of_le (hp_nn i) with hpz | hp_pos
          · exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpz.symm, hq_pos⟩, trivial⟩
          · have : i ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt'.ne, hp_pos, hq_pos⟩
            rw [hNpq_empty] at this; simp at this
        have heq : p = q := by
          ext i
          by_contra hne
          have hlt : q i < p i := lt_of_le_of_ne (hle i) (Ne.symm hne)
          have hsum_lt : ∑ j, q j < ∑ j, p j :=
            Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
          linarith
        exact hp_ne_q heq
      rcases hex_q0 with ⟨i1, hi1, _⟩
      rcases hex_p0 with ⟨i2, hi2, _⟩
      rcases (Finset.mem_filter.mp hi1).2 with ⟨hp1_pos, hq1_z⟩
      rcases (Finset.mem_filter.mp hi2).2 with ⟨hp2_z, hq2_pos⟩
      have hd1 : α 1 + 2 * α 2 * x i1 = 0 := by
        have h := hx_eq i1; rw [hq1_z, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hp1_pos.ne'
      have hd2 : α 4 + 2 * α 5 * x i2 = 0 := by
        have h := hx_eq i2; rw [hp2_z, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hq2_pos.ne'
      obtain ⟨i3, hi3_ne, hp3_pos⟩ := exists_other_pos_of_var_pos hp_nn hp_sum hσP i1
      obtain ⟨i4, hi4_ne, hq4_pos⟩ := exists_other_pos_of_var_pos hq_nn hq_sum hσQ i2
      obtain ⟨h0, h1, h2⟩ := quad_root_and_deriv (hx.ne hi3_ne.symm)
        (hp_eq i1) (hp_eq i3) hd1
      obtain ⟨h3', h4, h5⟩ := quad_root_and_deriv (hx.ne hi4_ne.symm)
        (hq_eq i2) (hq_eq i4) hd2
      exact ⟨h0, h1, h2, h3', h4, h5⟩
    · rw [Finset.card_eq_one] at hcard
      rcases hcard with ⟨i1, hNpq_eq⟩
      have hi1_mem : i1 ∈ Npq := by simp [hNpq_eq]
      rcases (Finset.mem_filter.mp hi1_mem).2 with ⟨hpq1_ne, hp1_pos, hq1_pos⟩
      have hnot_pq (j : Fin n) (hj : j ≠ i1) : ¬ (p j ≠ q j ∧ 0 < p j ∧ 0 < q j) := by
        intro h
        have : j ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
        rw [hNpq_eq, Finset.mem_singleton] at this
        exact hj this
      obtain ⟨i2, hi21, hp2_pos⟩ := exists_other_pos_of_var_pos hp_nn hp_sum hσP i1
      obtain ⟨i3, hi31, hq3_pos⟩ := exists_other_pos_of_var_pos hq_nn hq_sum hσQ i1
      have hp_tri : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
        rcases eq_or_lt_of_le (hq_nn i2) with hq2_z | hq2_pos
        · have hd2 : α 1 + 2 * α 2 * x i2 = 0 := by
            have h := hx_eq i2; rw [← hq2_z, zero_mul, add_zero] at h
            exact (mul_eq_zero.mp h).resolve_left hp2_pos.ne'
          exact quad_root_and_deriv (hx.ne hi21) (hp_eq i2) (hp_eq i1) hd2
        · have hpq2 : p i2 = q i2 := by
            by_contra hne; exact hnot_pq i2 hi21 ⟨hne, hp2_pos, hq2_pos⟩
          by_cases h23 : i2 = i3
          · have hex_diff : ∃ j, j ≠ i1 ∧ j ≠ i2 ∧ p j ≠ q j := by
              by_contra hno
              push Not at hno
              have heq_other : ∀ j ≠ i1, p j = q j := by
                intro j hj1
                by_cases hj2 : j = i2
                · rw [hj2]; exact hpq2
                · exact hno j hj1 hj2
              have hsum_eq : p i1 + ∑ j ∈ Finset.univ.erase i1, p j =
                  q i1 + ∑ j ∈ Finset.univ.erase i1, q j := by
                rw [Finset.add_sum_erase _ _ (Finset.mem_univ i1),
                  Finset.add_sum_erase _ _ (Finset.mem_univ i1), hp_sum, hq_sum]
              have hers_eq : ∑ j ∈ Finset.univ.erase i1, p j = ∑ j ∈ Finset.univ.erase i1, q j :=
                Finset.sum_congr rfl fun j hj ↦ heq_other j (Finset.ne_of_mem_erase hj)
              exact hpq1_ne (by linarith)
            rcases hex_diff with ⟨j, hj1, hj2, hpqj⟩
            rcases lt_trichotomy (p j) (q j) with hlt | heq | hgt
            · have hqj_pos : 0 < q j := lt_of_le_of_lt (hp_nn j) hlt
              have hpj_z : p j = 0 := by
                by_contra hpj_nz
                exact hnot_pq j hj1 ⟨hpqj, lt_of_le_of_ne (hp_nn j) (Ne.symm hpj_nz), hqj_pos⟩
              have hd_j : α 4 + 2 * α 5 * x j = 0 := by
                have h := hx_eq j; rw [hpj_z, zero_mul, zero_add] at h
                exact (mul_eq_zero.mp h).resolve_left hqj_pos.ne'
              obtain ⟨h3', h4, h5⟩ := quad_root_and_deriv (hx.ne hj1) (hq_eq j) (hq_eq i1) hd_j
              have hd1 : α 1 + 2 * α 2 * x i1 = 0 := by
                have h := hx_eq i1; simp only [h4, h5, mul_zero, add_zero, zero_mul] at h
                exact (mul_eq_zero.mp h).resolve_left hp1_pos.ne'
              exact quad_root_and_deriv (hx.ne hi21.symm) (hp_eq i1) (hp_eq i2) hd1
            · exact absurd heq hpqj
            · have hpj_pos : 0 < p j := lt_of_le_of_lt (hq_nn j) hgt
              exact quad_roots_three (hx.ne hi21.symm) (hx.ne hj1.symm) (hx.ne hj2.symm)
                (hp_eq i1) (hp_eq i2) (hp_eq j)
          · rcases eq_or_lt_of_le (hp_nn i3) with hp3_z | hp3_p
            · have hd3 : α 4 + 2 * α 5 * x i3 = 0 := by
                have h := hx_eq i3; rw [← hp3_z, zero_mul, zero_add] at h
                exact (mul_eq_zero.mp h).resolve_left hq3_pos.ne'
              obtain ⟨h3', h4, h5⟩ := quad_root_and_deriv (hx.ne hi31) (hq_eq i3) (hq_eq i1) hd3
              have hd1 : α 1 + 2 * α 2 * x i1 = 0 := by
                have h := hx_eq i1; simp only [h4, h5, mul_zero, add_zero, zero_mul] at h
                exact (mul_eq_zero.mp h).resolve_left hp1_pos.ne'
              exact quad_root_and_deriv (hx.ne hi21.symm) (hp_eq i1) (hp_eq i2) hd1
            · exact quad_roots_three (hx.ne hi21.symm) (hx.ne hi31.symm) (hx.ne h23)
                (hp_eq i1) (hp_eq i2) (hp_eq i3)
      rcases hp_tri with ⟨h0, h1, h2⟩
      have hd1 : α 4 + 2 * α 5 * x i1 = 0 := by
        have h := hx_eq i1
        have hq_mul : q i1 * (α 4 + 2 * α 5 * x i1) = 0 := by
          rw [h1, h2] at h; linarith
        exact (mul_eq_zero.mp hq_mul).resolve_left hq1_pos.ne'
      obtain ⟨h3', h4, h5⟩ := quad_root_and_deriv (hx.ne hi31.symm) (hq_eq i1) (hq_eq i3) hd1
      exact ⟨h0, h1, h2, h3', h4, h5⟩
    · rw [Finset.card_eq_two] at hcard
      rcases hcard with ⟨i1, i2, h12, hNpq_eq⟩
      have hi1_mem : i1 ∈ Npq := by simp [hNpq_eq]
      have hi2_mem : i2 ∈ Npq := by simp [hNpq_eq]
      rcases (Finset.mem_filter.mp hi1_mem).2 with ⟨hpq1_ne, hp1_pos, hq1_pos⟩
      rcases (Finset.mem_filter.mp hi2_mem).2 with ⟨hpq2_ne, hp2_pos, hq2_pos⟩
      have hx12 : x i1 ≠ x i2 := hx.ne h12
      by_cases hex_p3 : ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ 0 < p i3
      · rcases hex_p3 with ⟨i3, hi31, hi32, hp3_pos⟩
        obtain ⟨h0, h1, h2⟩ := quad_roots_three hx12 (hx.ne hi31.symm) (hx.ne hi32.symm)
          (hp_eq i1) (hp_eq i2) (hp_eq i3)
        have hd1 : α 4 + 2 * α 5 * x i1 = 0 := by
          have h := hx_eq i1
          have hq_mul : q i1 * (α 4 + 2 * α 5 * x i1) = 0 := by
            rw [h1, h2] at h; linarith
          exact (mul_eq_zero.mp hq_mul).resolve_left hq1_pos.ne'
        obtain ⟨h3', h4, h5⟩ := quad_root_and_deriv hx12 (hq_eq i1) (hq_eq i2) hd1
        exact ⟨h0, h1, h2, h3', h4, h5⟩
      · push Not at hex_p3
        have hp_zero_out : ∀ j, j ≠ i1 → j ≠ i2 → p j = 0 := fun j hj1 hj2 ↦
          le_antisymm (hex_p3 j hj1 hj2) (hp_nn j)
        by_cases hex_q3 : ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ 0 < q i3
        · rcases hex_q3 with ⟨i3, hi31, hi32, hq3_pos⟩
          obtain ⟨h3', h4, h5⟩ := quad_roots_three hx12 (hx.ne hi31.symm) (hx.ne hi32.symm)
            (hq_eq i1) (hq_eq i2) (hq_eq i3)
          have hd1 : α 1 + 2 * α 2 * x i1 = 0 := by
            have h := hx_eq i1
            have hp_mul : p i1 * (α 1 + 2 * α 2 * x i1) = 0 := by
              rw [h4, h5] at h; linarith
            exact (mul_eq_zero.mp hp_mul).resolve_left hp1_pos.ne'
          obtain ⟨h0, h1, h2⟩ := quad_root_and_deriv hx12 (hp_eq i1) (hp_eq i2) hd1
          exact ⟨h0, h1, h2, h3', h4, h5⟩
        · push Not at hex_q3
          have hq_zero_out : ∀ j, j ≠ i1 → j ≠ i2 → q j = 0 := fun j hj1 hj2 ↦
            le_antisymm (hex_q3 j hj1 hj2) (hq_nn j)
          have hp12_sum : p i1 + p i2 = 1 := by
            have hs1 : ∑ i, p i = p i1 + (p i2 + ∑ j ∈ (Finset.univ.erase i1).erase i2, p j) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)]
            have hs0 : ∑ j ∈ (Finset.univ.erase i1).erase i2, p j = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hj
              exact hp_zero_out j hj.2.1 hj.1
            linarith
          have hq12_sum : q i1 + q i2 = 1 := by
            have hs1 : ∑ i, q i = q i1 + (q i2 + ∑ j ∈ (Finset.univ.erase i1).erase i2, q j) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)]
            have hs0 : ∑ j ∈ (Finset.univ.erase i1).erase i2, q j = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hj
              exact hq_zero_out j hj.2.1 hj.1
            linarith
          have hdet_ne : p i1 * q i2 - p i2 * q i1 ≠ 0 := by
            have hid : p i1 * q i2 - p i2 * q i1 = p i1 - q i1 := by
              linear_combination p i1 * hq12_sum - q i1 * hp12_sum
            rw [hid]; exact sub_ne_zero.mpr hpq1_ne
          have hlinP : α 1 + α 2 * (x i1 + x i2) = 0 := by
            have hd : (x i2 - x i1) * (α 1 + α 2 * (x i1 + x i2)) = 0 := by
              linear_combination hp_eq i2 - hp_eq i1
            exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hx12.symm)
          have hlinQ : α 4 + α 5 * (x i1 + x i2) = 0 := by
            have hd : (x i2 - x i1) * (α 4 + α 5 * (x i1 + x i2)) = 0 := by
              linear_combination hq_eq i2 - hq_eq i1
            exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hx12.symm)
          have hsys1 : (x i1 - x i2) * (p i1 * α 2 + q i1 * α 5) = 0 := by
            linear_combination hx_eq i1 - p i1 * hlinP - q i1 * hlinQ
          have hsys2 : (x i2 - x i1) * (p i2 * α 2 + q i2 * α 5) = 0 := by
            linear_combination hx_eq i2 - p i2 * hlinP - q i2 * hlinQ
          have heq_a : p i1 * α 2 + q i1 * α 5 = 0 :=
            (mul_eq_zero.mp hsys1).resolve_left (sub_ne_zero.mpr hx12)
          have heq_b : p i2 * α 2 + q i2 * α 5 = 0 :=
            (mul_eq_zero.mp hsys2).resolve_left (sub_ne_zero.mpr hx12.symm)
          have h2 : α 2 = 0 := by
            have hmul : (p i1 * q i2 - p i2 * q i1) * α 2 = 0 := by
              linear_combination q i2 * heq_a - q i1 * heq_b
            exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
          have h5 : α 5 = 0 := by
            have hmul : (p i1 * q i2 - p i2 * q i1) * α 5 = 0 := by
              linear_combination p i1 * heq_b - p i2 * heq_a
            exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
          have h1 : α 1 = 0 := by linear_combination hlinP - (x i1 + x i2) * h2
          have h4 : α 4 = 0 := by linear_combination hlinQ - (x i1 + x i2) * h5
          have h0 : α 0 = 0 := by linear_combination hp_eq i1 - x i1 * h1 - x i1 ^ 2 * h2
          have h3' : α 3 = 0 := by linear_combination hq_eq i1 - x i1 * h4 - x i1 ^ 2 * h5
          exact ⟨h0, h1, h2, h3', h4, h5⟩

/-- **Three-gradient linear independence when `σ_Q = 0` and `σ_P > 0` (Lemma 3, line 450)**:
when `x` is injective and `p` has at least two positive entries (`0 < p i1`, `0 < p i2`, `i1 ≠ i2`),
the three constraint gradients `{∇_{p,x} g_k}_{k : Fin 3}` are linearly independent. -/
theorem momentConstraintGradients_oneVar_linearIndependent {n : ℕ} {x p : Fin n → ℝ}
    (hx : Function.Injective x)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hσP : 0 < (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2) :
    LinearIndependent ℝ (fun k : Fin 3 ↦ fun ij : Fin n × Fin 2 ↦
      momentConstraintGrad x p 0 (Fin.castAdd 3 k) (ij.1, if ij.2 = 0 then 0 else 2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  have hc0 : Fin.castAdd 3 (0 : Fin 3) = (0 : Fin 6) := rfl
  have hc1 : Fin.castAdd 3 (1 : Fin 3) = (1 : Fin 6) := rfl
  have hc2 : Fin.castAdd 3 (2 : Fin 3) = (2 : Fin 6) := rfl
  have hp_eq (i : Fin n) : α 0 + α 1 * x i + α 2 * x i ^ 2 = 0 := by
    have h := congrFun hsum (i, 0)
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      hc0, hc1, hc2, momentConstraintGrad, ↓reduceIte, Pi.zero_apply] at h
    linarith
  have hx_eq (i : Fin n) : p i * (α 1 + 2 * α 2 * x i) = 0 := by
    have h := congrFun hsum (i, 1)
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      hc0, hc1, hc2, momentConstraintGrad, one_ne_zero, ↓reduceIte, Pi.zero_apply] at h
    linarith
  have hex1 : ∃ i1, 0 < p i1 := by
    by_contra hno
    push Not at hno
    have hsum0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hp_nn i)
    linarith
  rcases hex1 with ⟨i1, hp1_pos⟩
  obtain ⟨i2, hi21, hp2_pos⟩ := exists_other_pos_of_var_pos hp_nn hp_sum hσP i1
  have hd1 : α 1 + 2 * α 2 * x i1 = 0 :=
    (mul_eq_zero.mp (hx_eq i1)).resolve_left hp1_pos.ne'
  obtain ⟨h0, h1, h2⟩ := quad_root_and_deriv (hx.ne hi21.symm) (hp_eq i1) (hp_eq i2) hd1
  intro k
  fin_cases k <;> assumption

end Papers.arxiv_2212_05820
