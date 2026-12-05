module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong
   Chen, Peide Liu, "A Monotonous Intuitionistic Fuzzy TOPSIS Method under General Linear Orders
   via Admissible Distance Measures", arXiv:2206.02567 (v1), https://arxiv.org/abs/2206.02567,
   DOI: https://doi.org/10.1109/TFUZZ.2022.3205435. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02567.Orders

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible Lexicographic Metrics and Weighted Similarity Measures

This module formalizes Section 6 (Part 1) of Wu, Zhu, Chen, Chen, and Liu (`arXiv:2206.02567v1`)
under standard Lean axioms:

1. **General lexicographic parametric metric (`lexParamMetric`)**: unifies all lexicographic
   admissible metrics on `IntuitionisticFuzzy.IFV` with primary evaluator `F` (diameter `DF > 0`),
   tie-breaking evaluator `G` (diameter `≤ 1`), and parameter `λ ≥ 1`. Proves `[0, 1]`-bounds,
   definiteness, maximal-distance characterization, symmetry, triangle inequality, admissibility
   along `lexOrder F G`, and the chain sum bound `d(b, c) + d(b, a) < 2`.
2. **Concrete admissible metrics on `IFV`**: `metricWu` ($\varrho$),
   `metricXY` ($\varrho^{(\lambda)}$), `metricZX` ($\tilde{\varrho}^{(\lambda)}$),
   `metricAgg` ($\varrho_{A,B}^{(\lambda)}$), `metricAggLit`, `linearAggDiff` ($E_\gamma$), and
   `metricLinear` ($\varrho_{K_{\gamma_1},K_{\gamma_2}}^{(\lambda)}$), with
   `metricAgg_linearAgg_eq`.
3. **Metric and admissibility theorems (`\label{Thm-metric}`, `\label{Thm-metric-1}`)**: all five
   parts for `metricWu`, `metricXY`, `metricZX`, `metricAgg` (unconditional `= 1` characterization
   and repaired Part (2) under boundary extremality), and `metricLinear`.
4. **Weighted admissible similarity measures (`weightedSimilarity`)**: induces admissible
   similarity measures on `AIFS U` with respect to `PointwiseOrder r`, specialized to `metricWu`,
   `metricXY`, `metricZX`, `metricAgg`, and `metricLinear`, plus `weightedSimilarity_add_pos`.

## Source correspondence

All references correspond to `TFS-2022-0555R2.tex`
(`arXiv:2206.02567v1`):

- Section 6, $\varrho$ and `\label{Thm-metric}` (lines 1324–1348): `metricWu`, `metricWu_*`.
- Section 6, Eqs. `\label{rho-equ}`–`\label{rho-equ-3}` (lines 1354–1412): `metricXY`, `metricZX`,
  `metricAgg`, `metricAggLit`, `linearAggDiff`, `metricLinear`, `metricAgg_linearAgg_eq`,
  `erratum_rho_equ_2_vs_3`.
- Section 6, `\label{Thm-metric-1}` (lines 1431–1447): `metricXY_*`, `metricZX_*`, `metricAgg_*`,
  `metricLinear_*`, `erratum_thm_metric_1_part2_agg`.
- Section 6, Step 4 Eqs. `\label{Eq-1}`–`\label{Eq-2-bb}` (lines 1493–1515): `weightedSimilarity`,
  `isAdmissibleSimilarityWith_weightedSimilarity`, `isXYAdmissibleSimilarity_weightedMetricXY`,
  `isAdmissibleSimilarityWith_weightedMetricZX`, `isAdmissibleSimilarityWith_weightedMetricAgg`.
-/

public section

namespace Papers.arxiv_2206_02567

open IntuitionisticFuzzy

/-! ### General lexicographic parametric metric -/

/-- General lexicographic parametric metric on `IFV` built from primary evaluator `F` (diameter
`DF`), tie-breaking evaluator `G` (diameter at most `1`), and parameter `lam`. -/
noncomputable def lexParamMetric (F G : IFV → ℝ) (DF lam : ℝ) (α β : IFV) : ℝ := by
  classical
  exact if F α ≠ F β then (1 + lam * |F α - F β|) / (1 + lam * DF)
    else |G α - G β| / (1 + lam * DF)

/-- Definitional unfolding of `lexParamMetric`. -/
lemma lexParamMetric_def (F G : IFV → ℝ) (DF lam : ℝ) (α β : IFV) [Decidable (F α ≠ F β)] :
    lexParamMetric F G DF lam α β =
      if F α ≠ F β then (1 + lam * |F α - F β|) / (1 + lam * DF)
      else |G α - G β| / (1 + lam * DF) := by
  dsimp only [lexParamMetric]
  split_ifs <;> rfl

/-- Evaluation of `lexParamMetric`. -/
@[simp, grind =] lemma lexParamMetric_apply (F G : IFV → ℝ) (DF lam : ℝ) (α β : IFV)
    [Decidable (F α ≠ F β)] :
    lexParamMetric F G DF lam α β =
      if F α ≠ F β then (1 + lam * |F α - F β|) / (1 + lam * DF)
      else |G α - G β| / (1 + lam * DF) := lexParamMetric_def F G DF lam α β

/-- `lexParamMetric` takes values in `[0, 1]`. -/
theorem lexParamMetric_mem_Icc {F G : IFV → ℝ} {DF lam : ℝ}
    (hDF : 0 < DF) (hlam : 1 ≤ lam)
    (hF : ∀ α β, |F α - F β| ≤ DF) (hG : ∀ α β, |G α - G β| ≤ 1) (α β : IFV) :
    lexParamMetric F G DF lam α β ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hlam0 : 0 ≤ lam := by linarith
  have hden : 0 < 1 + lam * DF := by nlinarith
  rw [lexParamMetric_apply]
  split_ifs
  · refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left (hF α β) hlam0]
  · refine ⟨div_nonneg (abs_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
    nlinarith [hG α β]

/-- `lexParamMetric` vanishes iff its arguments coincide when `(F, G)` is jointly injective. -/
theorem lexParamMetric_eq_zero_iff {F G : IFV → ℝ} {DF lam : ℝ}
    (hDF : 0 < DF) (hlam : 1 ≤ lam)
    (hinj : ∀ ⦃α β : IFV⦄, F α = F β → G α = G β → α = β) (α β : IFV) :
    lexParamMetric F G DF lam α β = 0 ↔ α = β := by
  classical
  have hden : 0 < 1 + lam * DF := by nlinarith
  rw [lexParamMetric_apply]
  split_ifs with hne
  · constructor
    · intro h
      have hnum : 0 < 1 + lam * |F α - F β| := by
        linarith [mul_nonneg (by linarith : 0 ≤ lam) (abs_nonneg (F α - F β))]
      exact ((div_pos hnum hden).ne' h).elim
    · rintro rfl; exact (hne rfl).elim
  · push Not at hne
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact hinj hne (sub_eq_zero.mp (abs_eq_zero.mp h))
      · exact (hden.ne' h).elim
    · rintro rfl; left; simp

/-- `lexParamMetric` attains `1` if and only if `|F α - F β| = DF`. -/
theorem lexParamMetric_eq_one_iff {F G : IFV → ℝ} {DF lam : ℝ}
    (hDF : 0 < DF) (hlam : 1 ≤ lam)
    (hG : ∀ α β, |G α - G β| ≤ 1) (α β : IFV) :
    lexParamMetric F G DF lam α β = 1 ↔ |F α - F β| = DF := by
  classical
  have hden : 0 < 1 + lam * DF := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  rw [lexParamMetric_apply]
  split_ifs with hne
  · rw [div_eq_one_iff_eq hden.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ hlam_pos.ne' (by linarith), fun h ↦ by rw [h]⟩
  · push Not at hne
    constructor
    · intro h
      have hlt : |G α - G β| / (1 + lam * DF) < 1 := (div_lt_one hden).mpr (by nlinarith [hG α β])
      exact (hlt.ne h).elim
    · intro h; rw [hne, sub_self, abs_zero] at h; exact (hDF.ne h).elim

/-- `lexParamMetric` is symmetric. -/
theorem lexParamMetric_symm (F G : IFV → ℝ) (DF lam : ℝ) (α β : IFV) :
    lexParamMetric F G DF lam α β = lexParamMetric F G DF lam β α := by
  classical
  rw [lexParamMetric_apply, lexParamMetric_apply]
  split_ifs with h1 h2 h2
  · rw [abs_sub_comm]
  · exact (h1 (not_not.mp h2).symm).elim
  · exact (h2 (not_not.mp h1).symm).elim
  · rw [abs_sub_comm]

/-- `lexParamMetric` satisfies the triangle inequality. -/
theorem lexParamMetric_triangle {F G : IFV → ℝ} {DF lam : ℝ}
    (hDF : 0 < DF) (hlam : 1 ≤ lam)
    (hG : ∀ α β, |G α - G β| ≤ 1) (α β γ : IFV) :
    lexParamMetric F G DF lam α γ ≤
      lexParamMetric F G DF lam α β + lexParamMetric F G DF lam β γ := by
  classical
  have hlam0 : 0 ≤ lam := by linarith
  have hden : 0 < 1 + lam * DF := by nlinarith
  rw [lexParamMetric_apply, lexParamMetric_apply, lexParamMetric_apply]
  split_ifs with hαγ hαβ hβγ hβγ hαβ hβγ hβγ
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    linarith [mul_le_mul_of_nonneg_left (abs_sub_le (F α) (F β) (F γ)) hlam0]
  · push Not at hβγ; rw [← add_div, hβγ]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (G β - G γ)]) hden.le
  · push Not at hαβ; rw [← add_div, hαβ]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (G α - G β)]) hden.le
  · push Not at hαβ hβγ; exact (hαγ (hαβ.trans hβγ)).elim
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have h1 : 0 ≤ lam * |F α - F β| := mul_nonneg hlam0 (abs_nonneg _)
    have h2 : 0 ≤ lam * |F β - F γ| := mul_nonneg hlam0 (abs_nonneg _)
    linarith [hG α γ]
  · push Not at hαγ hβγ; exact (hαβ (hαγ.trans hβγ.symm)).elim
  · push Not at hαγ hαβ; exact (hβγ (hαβ.symm.trans hαγ)).elim
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_sub_le (G α) (G β) (G γ)) hden.le

/-- `lexParamMetric` is admissible along chains of `lexOrder F G`. -/
theorem lexParamMetric_admissible {F G : IFV → ℝ} {DF lam : ℝ}
    (hDF : 0 < DF) (hlam : 1 ≤ lam)
    (hG : ∀ α β, |G α - G β| ≤ 1) {α β γ : IFV}
    (hαβ : lexOrder F G α β) (hβγ : lexOrder F G β γ) :
    lexParamMetric F G DF lam α β ≤ lexParamMetric F G DF lam α γ ∧
    lexParamMetric F G DF lam β γ ≤ lexParamMetric F G DF lam α γ := by
  classical
  have hlam0 : 0 ≤ lam := by linarith
  have hden : 0 < 1 + lam * DF := by nlinarith
  simp only [lexOrder_iff] at hαβ hβγ
  rw [lexParamMetric_apply, lexParamMetric_apply, lexParamMetric_apply]
  rcases hαβ with hF1 | ⟨hF1, hG1⟩ <;> rcases hβγ with hF2 | ⟨hF2, hG2⟩
  · have hF3 : F α < F γ := hF1.trans hF2
    rw [ite_eq_left_iff.mpr fun h ↦ (h hF1.ne).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hF3.ne).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hF2.ne).elim]
    have h1 : |F α - F β| ≤ |F α - F γ| := by
      rw [abs_of_neg (sub_neg.mpr hF1), abs_of_neg (sub_neg.mpr hF3)]; linarith
    have h2 : |F β - F γ| ≤ |F α - F γ| := by
      rw [abs_of_neg (sub_neg.mpr hF2), abs_of_neg (sub_neg.mpr hF3)]; linarith
    exact ⟨div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h1 hlam0]) hden.le,
      div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h2 hlam0]) hden.le⟩
  · have hF3 : F α < F γ := hF2 ▸ hF1
    rw [ite_eq_left_iff.mpr fun h ↦ (h hF1.ne).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hF3.ne).elim,
      ite_eq_right_iff.mpr fun h ↦ (h hF2).elim, hF2]
    refine ⟨le_rfl, div_le_div_of_nonneg_right ?_ hden.le⟩
    linarith [hG β γ, mul_nonneg hlam0 (abs_nonneg (F α - F γ))]
  · have hF3 : F α < F γ := hF1.symm ▸ hF2
    rw [ite_eq_right_iff.mpr fun h ↦ (h hF1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hF3.ne).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hF2.ne).elim, hF1]
    refine ⟨div_le_div_of_nonneg_right ?_ hden.le, le_rfl⟩
    linarith [hG α β, mul_nonneg hlam0 (abs_nonneg (F β - F γ))]
  · have hF3 : F α = F γ := hF1.trans hF2
    rw [ite_eq_right_iff.mpr fun h ↦ (h hF1).elim,
      ite_eq_right_iff.mpr fun h ↦ (h hF3).elim,
      ite_eq_right_iff.mpr fun h ↦ (h hF2).elim]
    have h1 : |G α - G β| ≤ |G α - G γ| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hG1), abs_of_nonpos (sub_nonpos.mpr (hG1.trans hG2))]
      linarith
    have h2 : |G β - G γ| ≤ |G α - G γ| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hG2), abs_of_nonpos (sub_nonpos.mpr (hG1.trans hG2))]
      linarith
    exact ⟨div_le_div_of_nonneg_right h1 hden.le, div_le_div_of_nonneg_right h2 hden.le⟩

/-- Along any chain `a ≤_{F,G} b ≤_{F,G} c`, `d(b, c) + d(b, a) < 2`. -/
theorem lexParamMetric_add_lt_two {F G : IFV → ℝ} {DF lam : ℝ}
    (hDF : 0 < DF) (hlam : 1 ≤ lam)
    (hF : ∀ α β, |F α - F β| ≤ DF) (hG : ∀ α β, |G α - G β| ≤ 1)
    {a b c : IFV} (hab : lexOrder F G a b) (hbc : lexOrder F G b c) :
    lexParamMetric F G DF lam b c + lexParamMetric F G DF lam b a < 2 := by
  classical
  have hlam0 : 0 ≤ lam := by linarith
  have hlamDF : 0 < lam * DF := by nlinarith
  have hden : 0 < 1 + lam * DF := by linarith
  simp only [lexOrder_iff] at hab hbc
  have hbc1 : lexParamMetric F G DF lam b c ≤ 1 := (lexParamMetric_mem_Icc hDF hlam hF hG b c).2
  have hba1 : lexParamMetric F G DF lam b a ≤ 1 := (lexParamMetric_mem_Icc hDF hlam hF hG b a).2
  by_cases h1 : F b = F c
  · have : lexParamMetric F G DF lam b c < 1 := by
      rw [lexParamMetric_apply, ite_eq_right_iff.mpr fun h ↦ (h h1).elim, div_lt_one hden]
      linarith [hG b c]
    linarith
  · by_cases h2 : F b = F a
    · have : lexParamMetric F G DF lam b a < 1 := by
        rw [lexParamMetric_apply, ite_eq_right_iff.mpr fun h ↦ (h h2).elim, div_lt_one hden]
        linarith [hG b a]
      linarith
    · have hFa : F a < F b := hab.elim id fun ⟨heq, _⟩ ↦ (h2 heq.symm).elim
      have hFc : F b < F c := hbc.elim id fun ⟨heq, _⟩ ↦ (h1 heq).elim
      rw [lexParamMetric_apply, lexParamMetric_apply,
        ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h2).elim, ← add_div, div_lt_iff₀ hden]
      have h1' : |F b - F c| = F c - F b := by rw [abs_of_neg (sub_neg.mpr hFc)]; ring
      have h2' : |F b - F a| = F b - F a := abs_of_pos (sub_pos.mpr hFa)
      have hsum : F c - F a ≤ DF := by
        simpa only [abs_of_pos (sub_pos.mpr (hFa.trans hFc))] using hF c a
      rw [h1', h2']
      linarith [mul_le_mul_of_nonneg_left hsum hlam0]

/-! ### Concrete admissible metrics on `IFV` -/

/-- Wu et al.'s admissible metric `ϱ` on `IFV` with respect to Xu–Yager's order `leXY`. -/
noncomputable def metricWu (α β : IFV) : ℝ :=
  lexParamMetric IFV.score IFV.accuracy 2 1 α β

/-- Definitional unfolding of `metricWu`. -/
lemma metricWu_def (α β : IFV) :
    metricWu α β = lexParamMetric IFV.score IFV.accuracy 2 1 α β := by rfl

/-- Explicit piecewise formula for `metricWu`. -/
@[simp, grind =] theorem metricWu_apply (α β : IFV) [Decidable (α.score ≠ β.score)] :
    metricWu α β =
      if α.score ≠ β.score then (1 + |α.score - β.score|) / 3
      else |α.accuracy - β.accuracy| / 3 := by
  rw [metricWu_def, lexParamMetric_apply]; split_ifs <;> ring

/-- Parametric Xu–Yager admissible metric `ϱ^{(λ)}` on `IFV`. -/
noncomputable def metricXY (lam : ℝ) (α β : IFV) : ℝ :=
  lexParamMetric IFV.score IFV.accuracy 2 lam α β

/-- Definitional unfolding of `metricXY`. -/
lemma metricXY_def (lam : ℝ) (α β : IFV) :
    metricXY lam α β = lexParamMetric IFV.score IFV.accuracy 2 lam α β := by rfl

/-- Explicit piecewise formula for `metricXY`. -/
@[simp, grind =] theorem metricXY_apply (lam : ℝ) (α β : IFV) [Decidable (α.score ≠ β.score)] :
    metricXY lam α β =
      if α.score ≠ β.score then (1 + lam * |α.score - β.score|) / (1 + 2 * lam)
      else |α.accuracy - β.accuracy| / (1 + 2 * lam) := by
  rw [metricXY_def, lexParamMetric_apply]; split_ifs <;> ring

/-- `metricWu` coincides with `metricXY 1`. -/
theorem metricWu_eq_metricXY_one (α β : IFV) : metricWu α β = metricXY 1 α β := by rfl

/-- Parametric Zhang–Xu admissible metric `ϱ̃^{(λ)}` on `IFV`. -/
noncomputable def metricZX (lam : ℝ) (α β : IFV) : ℝ :=
  lexParamMetric zhangXuL IFV.accuracy 1 lam α β

/-- Definitional unfolding of `metricZX`. -/
lemma metricZX_def (lam : ℝ) (α β : IFV) :
    metricZX lam α β = lexParamMetric zhangXuL IFV.accuracy 1 lam α β := by rfl

/-- Explicit piecewise formula for `metricZX`. -/
@[simp, grind =] theorem metricZX_apply (lam : ℝ) (α β : IFV)
    [Decidable (zhangXuL α ≠ zhangXuL β)] :
    metricZX lam α β =
      if zhangXuL α ≠ zhangXuL β then (1 + lam * |zhangXuL α - zhangXuL β|) / (1 + lam)
      else |α.accuracy - β.accuracy| / (1 + lam) := by
  rw [metricZX_def, lexParamMetric_apply]; split_ifs <;> ring

/-- Parametric aggregation-generated admissible metric `ϱ_{A,B}^{(λ)}` on `IFV`. -/
noncomputable def metricAgg (A B : BinaryAggregation) (lam : ℝ) (α β : IFV) : ℝ :=
  lexParamMetric (fun x ↦ (evalAgg A x : ℝ)) (fun x ↦ (evalAgg B x : ℝ)) 1 lam α β

/-- Definitional unfolding of `metricAgg`. -/
lemma metricAgg_def (A B : BinaryAggregation) (lam : ℝ) (α β : IFV) :
    metricAgg A B lam α β =
      lexParamMetric (fun x ↦ (evalAgg A x : ℝ)) (fun x ↦ (evalAgg B x : ℝ)) 1 lam α β := by rfl

/-- Explicit piecewise formula for `metricAgg`. -/
@[simp, grind =] theorem metricAgg_apply (A B : BinaryAggregation) (lam : ℝ) (α β : IFV)
    [Decidable (evalAgg A α ≠ evalAgg A β)] :
    metricAgg A B lam α β =
      if evalAgg A α ≠ evalAgg A β then
        (1 + lam * |(evalAgg A α : ℝ) - (evalAgg A β : ℝ)|) / (1 + lam)
      else |(evalAgg B α : ℝ) - (evalAgg B β : ℝ)| / (1 + lam) := by
  classical
  rw [metricAgg_def, lexParamMetric_apply]
  split_ifs with h1 h2 h2
  · simp only [mul_one]
  · exact (h2 (fun h ↦ h1 (congr_arg Subtype.val h))).elim
  · exact (h1 (Subtype.coe_ne_coe.mpr h2)).elim
  · simp only [mul_one]

/-- Literal `1/2`-normalized aggregation metric formula (`metricAgg A B 1`). -/
noncomputable def metricAggLit (A B : BinaryAggregation) (α β : IFV) : ℝ :=
  metricAgg A B 1 α β

/-- Definitional unfolding of `metricAggLit`. -/
lemma metricAggLit_def (A B : BinaryAggregation) (α β : IFV) :
    metricAggLit A B α β = metricAgg A B 1 α β := by rfl

/-- Explicit piecewise formula for `metricAggLit`. -/
@[simp, grind =] theorem metricAggLit_apply (A B : BinaryAggregation) (α β : IFV)
    [Decidable (evalAgg A α ≠ evalAgg A β)] :
    metricAggLit A B α β =
      if evalAgg A α ≠ evalAgg A β then
        (1 + |(evalAgg A α : ℝ) - (evalAgg A β : ℝ)|) / 2
      else |(evalAgg B α : ℝ) - (evalAgg B β : ℝ)| / 2 := by
  rw [metricAggLit_def, metricAgg_apply]; split_ifs <;> ring

/-- Linear aggregation discrepancy `E_γ(α, β) = |(1 - γ)(μ_α - μ_β) - γ(ν_α - ν_β)|`. -/
noncomputable def linearAggDiff (γ : unitInterval) (α β : IFV) : ℝ :=
  |(1 - (γ : ℝ)) * (α.mem - β.mem) - (γ : ℝ) * (α.nonMem - β.nonMem)|

/-- Definitional unfolding of `linearAggDiff`. -/
lemma linearAggDiff_def (γ : unitInterval) (α β : IFV) :
    linearAggDiff γ α β =
      |(1 - (γ : ℝ)) * (α.mem - β.mem) - (γ : ℝ) * (α.nonMem - β.nonMem)| := by rfl

/-- Evaluation of `linearAggDiff`. -/
@[simp, grind =] lemma linearAggDiff_apply (γ : unitInterval) (α β : IFV) :
    linearAggDiff γ α β =
      |(1 - (γ : ℝ)) * (α.mem - β.mem) - (γ : ℝ) * (α.nonMem - β.nonMem)| := by rfl

/-- `linearAggDiff γ α β` equals `|K̄_γ(α) - K̄_γ(β)|`. -/
theorem linearAggDiff_eq_abs_evalAgg_sub (γ : unitInterval) (α β : IFV) :
    linearAggDiff γ α β =
      |(evalAgg (linearAgg γ) α : ℝ) - (evalAgg (linearAgg γ) β : ℝ)| := by
  rw [linearAggDiff_apply, coe_evalAgg_linearAgg_sub]

/-- Parametric linear-aggregation metric `ϱ_{K_{γ₁},K_{γ₂}}^{(λ)}` on `IFV`. -/
noncomputable def metricLinear (γ₁ γ₂ : unitInterval) (lam : ℝ) (α β : IFV) : ℝ := by
  classical
  exact if linearAggDiff γ₁ α β ≠ 0 then (1 + lam * linearAggDiff γ₁ α β) / (1 + lam)
    else linearAggDiff γ₂ α β / (1 + lam)

/-- Definitional unfolding of `metricLinear`. -/
lemma metricLinear_def (γ₁ γ₂ : unitInterval) (lam : ℝ) (α β : IFV)
    [Decidable (linearAggDiff γ₁ α β ≠ 0)] :
    metricLinear γ₁ γ₂ lam α β =
      if linearAggDiff γ₁ α β ≠ 0 then (1 + lam * linearAggDiff γ₁ α β) / (1 + lam)
      else linearAggDiff γ₂ α β / (1 + lam) := by
  dsimp only [metricLinear]
  split_ifs <;> rfl

/-- Evaluation of `metricLinear`. -/
@[simp, grind =] lemma metricLinear_apply (γ₁ γ₂ : unitInterval) (lam : ℝ) (α β : IFV)
    [Decidable (linearAggDiff γ₁ α β ≠ 0)] :
    metricLinear γ₁ γ₂ lam α β =
      if linearAggDiff γ₁ α β ≠ 0 then (1 + lam * linearAggDiff γ₁ α β) / (1 + lam)
      else linearAggDiff γ₂ α β / (1 + lam) := metricLinear_def γ₁ γ₂ lam α β

/-- Specializing `metricAgg` to `(linearAgg γ₁, linearAgg γ₂)` yields `metricLinear γ₁ γ₂`. -/
theorem metricAgg_linearAgg_eq (γ₁ γ₂ : unitInterval) (lam : ℝ) (α β : IFV) :
    metricAgg (linearAgg γ₁) (linearAgg γ₂) lam α β = metricLinear γ₁ γ₂ lam α β := by
  classical
  rw [metricAgg_apply, metricLinear_apply, linearAggDiff_eq_abs_evalAgg_sub,
    linearAggDiff_eq_abs_evalAgg_sub]
  have hiff : evalAgg (linearAgg γ₁) α ≠ evalAgg (linearAgg γ₁) β ↔
      |(evalAgg (linearAgg γ₁) α : ℝ) - (evalAgg (linearAgg γ₁) β : ℝ)| ≠ 0 := by
    rw [ne_eq, ne_eq, abs_eq_zero, sub_eq_zero, Subtype.coe_inj]
  simp only [hiff]

/-! ### Properties of `metricXY` and `metricWu` -/

private theorem abs_score_sub_eq_two_iff (α β : IFV) :
    |α.score - β.score| = 2 ↔ (α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥) := by
  have hα := α.score_mem_Icc; have hβ := β.score_mem_Icc
  rw [abs_eq (by positivity : (0 : ℝ) ≤ 2)]
  constructor
  · rintro (h | h)
    · exact Or.inr ⟨IFV.score_eq_one_iff.mp (by linarith [hα.2, hβ.1]),
        IFV.score_eq_neg_one_iff.mp (by linarith [hα.2, hβ.1])⟩
    · exact Or.inl ⟨IFV.score_eq_neg_one_iff.mp (by linarith [hα.1, hβ.2]),
        IFV.score_eq_one_iff.mp (by linarith [hα.1, hβ.2])⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · right; simp only [IFV.score_apply, IFV.bot_mem, IFV.bot_nonMem, IFV.top_mem, IFV.top_nonMem]
      norm_num
    · left; simp only [IFV.score_apply, IFV.bot_mem, IFV.bot_nonMem, IFV.top_mem, IFV.top_nonMem]
      norm_num

/-- `metricXY lam` takes values in `[0, 1]` for `lam ≥ 1`. -/
theorem metricXY_mem_Icc {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricXY lam α β ∈ Set.Icc (0 : ℝ) 1 :=
  lexParamMetric_mem_Icc (by positivity) hlam IFV.abs_score_sub_le_two
    IFV.abs_accuracy_sub_le_one α β

/-- `metricXY lam α β = 0` iff `α = β` for `lam ≥ 1`. -/
theorem metricXY_eq_zero_iff {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricXY lam α β = 0 ↔ α = β :=
  lexParamMetric_eq_zero_iff (by positivity) hlam
    (fun _ _ hs ha ↦ IFV.eq_iff_score_and_accuracy.mpr ⟨hs, ha⟩) α β

/-- `metricXY lam α β = 1` iff `{α, β} = {⊥, ⊤}` for `lam ≥ 1`. -/
theorem metricXY_eq_one_iff {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricXY lam α β = 1 ↔ (α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥) :=
  (lexParamMetric_eq_one_iff (by positivity) hlam IFV.abs_accuracy_sub_le_one α β).trans
    (abs_score_sub_eq_two_iff α β)

/-- `metricXY lam` is symmetric. -/
theorem metricXY_symm (lam : ℝ) (α β : IFV) : metricXY lam α β = metricXY lam β α :=
  lexParamMetric_symm IFV.score IFV.accuracy 2 lam α β

/-- `metricXY lam` satisfies the triangle inequality for `lam ≥ 1`. -/
theorem metricXY_triangle {lam : ℝ} (hlam : 1 ≤ lam) (α β γ : IFV) :
    metricXY lam α γ ≤ metricXY lam α β + metricXY lam β γ :=
  lexParamMetric_triangle (by positivity) hlam IFV.abs_accuracy_sub_le_one α β γ

/-- `metricXY lam` is admissible with respect to `leXY` for `lam ≥ 1`. -/
theorem metricXY_admissible {lam : ℝ} (hlam : 1 ≤ lam) {α β γ : IFV}
    (hαβ : leXY α β) (hβγ : leXY β γ) :
    metricXY lam α β ≤ metricXY lam α γ ∧ metricXY lam β γ ≤ metricXY lam α γ := by
  rw [leXY_eq_lexOrder] at hαβ hβγ
  exact lexParamMetric_admissible (by positivity) hlam IFV.abs_accuracy_sub_le_one hαβ hβγ

/-- Along any `leXY`-chain `a ≤_{XY} b ≤_{XY} c`, `metricXY lam b c + metricXY lam b a < 2`. -/
theorem metricXY_add_lt_two {lam : ℝ} (hlam : 1 ≤ lam) {a b c : IFV}
    (hab : leXY a b) (hbc : leXY b c) : metricXY lam b c + metricXY lam b a < 2 := by
  rw [leXY_eq_lexOrder] at hab hbc
  exact lexParamMetric_add_lt_two (by positivity) hlam IFV.abs_score_sub_le_two
    IFV.abs_accuracy_sub_le_one hab hbc

/-- `metricWu` takes values in `[0, 1]`. -/
theorem metricWu_mem_Icc (α β : IFV) : metricWu α β ∈ Set.Icc (0 : ℝ) 1 :=
  metricXY_mem_Icc le_rfl α β

/-- `metricWu α β = 0` iff `α = β`. -/
theorem metricWu_eq_zero_iff (α β : IFV) : metricWu α β = 0 ↔ α = β :=
  metricXY_eq_zero_iff le_rfl α β

/-- `metricWu α β = 1` iff `{α, β} = {⊥, ⊤}`. -/
theorem metricWu_eq_one_iff (α β : IFV) :
    metricWu α β = 1 ↔ (α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥) :=
  metricXY_eq_one_iff le_rfl α β

/-- `metricWu` is symmetric. -/
theorem metricWu_symm (α β : IFV) : metricWu α β = metricWu β α :=
  metricXY_symm 1 α β

/-- `metricWu` satisfies the triangle inequality. -/
theorem metricWu_triangle (α β γ : IFV) : metricWu α γ ≤ metricWu α β + metricWu β γ :=
  metricXY_triangle le_rfl α β γ

/-- `metricWu` is admissible with respect to `leXY`. -/
theorem metricWu_admissible {α β γ : IFV} (hαβ : leXY α β) (hβγ : leXY β γ) :
    metricWu α β ≤ metricWu α γ ∧ metricWu β γ ≤ metricWu α γ :=
  metricXY_admissible le_rfl hαβ hβγ

/-- Along any `leXY`-chain `a ≤_{XY} b ≤_{XY} c`, `metricWu b c + metricWu b a < 2`. -/
theorem metricWu_add_lt_two {a b c : IFV} (hab : leXY a b) (hbc : leXY b c) :
    metricWu b c + metricWu b a < 2 :=
  metricXY_add_lt_two le_rfl hab hbc

/-! ### Properties of `metricZX` -/

private theorem abs_sub_eq_one_iff_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x - y| = 1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  rw [abs_eq (by positivity : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (h | h)
    · exact Or.inr ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩
    · exact Or.inl ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- `metricZX lam` takes values in `[0, 1]` for `lam ≥ 1`. -/
theorem metricZX_mem_Icc {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricZX lam α β ∈ Set.Icc (0 : ℝ) 1 :=
  lexParamMetric_mem_Icc zero_lt_one hlam abs_zhangXuL_sub_le_one
    IFV.abs_accuracy_sub_le_one α β

/-- `metricZX lam α β = 0` iff `α = β` for `lam ≥ 1`. -/
theorem metricZX_eq_zero_iff {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricZX lam α β = 0 ↔ α = β :=
  lexParamMetric_eq_zero_iff zero_lt_one hlam
    (fun _ _ hL ha ↦ eq_iff_zhangXuL_and_accuracy.mpr ⟨hL, ha⟩) α β

/-- `metricZX lam α β = 1` iff `{α, β} = {⊥, ⊤}` for `lam ≥ 1`. -/
theorem metricZX_eq_one_iff {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricZX lam α β = 1 ↔ (α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥) := by
  rw [metricZX_def, lexParamMetric_eq_one_iff zero_lt_one hlam IFV.abs_accuracy_sub_le_one,
    abs_sub_eq_one_iff_of_mem_Icc (zhangXuL_mem_Icc α) (zhangXuL_mem_Icc β),
    zhangXuL_eq_zero_iff, zhangXuL_eq_one_iff, zhangXuL_eq_one_iff, zhangXuL_eq_zero_iff]

/-- `metricZX lam` is symmetric. -/
theorem metricZX_symm (lam : ℝ) (α β : IFV) : metricZX lam α β = metricZX lam β α :=
  lexParamMetric_symm zhangXuL IFV.accuracy 1 lam α β

/-- `metricZX lam` satisfies the triangle inequality for `lam ≥ 1`. -/
theorem metricZX_triangle {lam : ℝ} (hlam : 1 ≤ lam) (α β γ : IFV) :
    metricZX lam α γ ≤ metricZX lam α β + metricZX lam β γ :=
  lexParamMetric_triangle zero_lt_one hlam IFV.abs_accuracy_sub_le_one α β γ

/-- `metricZX lam` is admissible with respect to `leZX` for `lam ≥ 1`. -/
theorem metricZX_admissible {lam : ℝ} (hlam : 1 ≤ lam) {α β γ : IFV}
    (hαβ : leZX α β) (hβγ : leZX β γ) :
    metricZX lam α β ≤ metricZX lam α γ ∧ metricZX lam β γ ≤ metricZX lam α γ := by
  rw [leZX_eq_lexOrder] at hαβ hβγ
  exact lexParamMetric_admissible zero_lt_one hlam IFV.abs_accuracy_sub_le_one hαβ hβγ

/-- Along any `leZX`-chain `a ≤_{ZX} b ≤_{ZX} c`, `metricZX lam b c + metricZX lam b a < 2`. -/
theorem metricZX_add_lt_two {lam : ℝ} (hlam : 1 ≤ lam) {a b c : IFV}
    (hab : leZX a b) (hbc : leZX b c) : metricZX lam b c + metricZX lam b a < 2 := by
  rw [leZX_eq_lexOrder] at hab hbc
  exact lexParamMetric_add_lt_two zero_lt_one hlam abs_zhangXuL_sub_le_one
    IFV.abs_accuracy_sub_le_one hab hbc

/-! ### Properties of `metricAgg` and `metricLinear` -/

/-- `metricAgg A B lam` takes values in `[0, 1]` for `lam ≥ 1`. -/
theorem metricAgg_mem_Icc (A B : BinaryAggregation) {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricAgg A B lam α β ∈ Set.Icc (0 : ℝ) 1 :=
  lexParamMetric_mem_Icc zero_lt_one hlam (abs_evalAgg_sub_le_one A)
    (abs_evalAgg_sub_le_one B) α β

/-- `metricAgg A B lam α β = 0` iff `α = β` when `(A, B)` is separating and `lam ≥ 1`. -/
theorem metricAgg_eq_zero_iff {A B : BinaryAggregation} (hAB : IsSeparatingPair A B)
    {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricAgg A B lam α β = 0 ↔ α = β :=
  lexParamMetric_eq_zero_iff zero_lt_one hlam
    (fun _ _ hA hB ↦ eq_of_evalAgg_eq hAB (Subtype.ext hA) (Subtype.ext hB)) α β

/-- Unconditional exact characterization of `metricAgg A B lam α β = 1` for `lam ≥ 1`. -/
theorem metricAgg_eq_one_iff_evalAgg (A B : BinaryAggregation) {lam : ℝ} (hlam : 1 ≤ lam)
    (α β : IFV) :
    metricAgg A B lam α β = 1 ↔
      (evalAgg A α = 0 ∧ evalAgg A β = 1) ∨ (evalAgg A α = 1 ∧ evalAgg A β = 0) := by
  rw [metricAgg_def, lexParamMetric_eq_one_iff zero_lt_one hlam (abs_evalAgg_sub_le_one B),
    abs_sub_eq_one_iff_of_mem_Icc (evalAgg A α).2 (evalAgg A β).2]
  have h0 (x : unitInterval) : (x : ℝ) = 0 ↔ x = 0 := by rw [Subtype.ext_iff]; rfl
  have h1 (x : unitInterval) : (x : ℝ) = 1 ↔ x = 1 := by rw [Subtype.ext_iff]; rfl
  rw [h0, h1, h1, h0]

/-- Repaired maximal-distance characterization for `metricAgg A B lam`: it equals `1` iff
`{α, β} = {⊥, ⊤}`, assuming `evalAgg A` attains `0` only at `⊥` and `1` only at `⊤`. -/
theorem metricAgg_eq_one_iff {A B : BinaryAggregation} {lam : ℝ} (hlam : 1 ≤ lam)
    (h0 : ∀ x, evalAgg A x = 0 ↔ x = ⊥) (h1 : ∀ x, evalAgg A x = 1 ↔ x = ⊤) (α β : IFV) :
    metricAgg A B lam α β = 1 ↔ (α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥) := by
  rw [metricAgg_eq_one_iff_evalAgg A B hlam, h0, h1, h1, h0]

/-- `metricAgg A B lam` is symmetric. -/
theorem metricAgg_symm (A B : BinaryAggregation) (lam : ℝ) (α β : IFV) :
    metricAgg A B lam α β = metricAgg A B lam β α :=
  lexParamMetric_symm (fun x ↦ (evalAgg A x : ℝ)) (fun x ↦ (evalAgg B x : ℝ)) 1 lam α β

/-- `metricAgg A B lam` satisfies the triangle inequality for `lam ≥ 1`. -/
theorem metricAgg_triangle (A B : BinaryAggregation) {lam : ℝ} (hlam : 1 ≤ lam) (α β γ : IFV) :
    metricAgg A B lam α γ ≤ metricAgg A B lam α β + metricAgg A B lam β γ :=
  lexParamMetric_triangle zero_lt_one hlam (abs_evalAgg_sub_le_one B) α β γ

/-- `metricAgg A B lam` is admissible with respect to `leAgg A B` for `lam ≥ 1`. -/
theorem metricAgg_admissible {A B : BinaryAggregation} {lam : ℝ} (hlam : 1 ≤ lam) {α β γ : IFV}
    (hαβ : leAgg A B α β) (hβγ : leAgg A B β γ) :
    metricAgg A B lam α β ≤ metricAgg A B lam α γ ∧
    metricAgg A B lam β γ ≤ metricAgg A B lam α γ := by
  rw [leAgg_eq_lexOrder] at hαβ hβγ
  exact lexParamMetric_admissible zero_lt_one hlam (abs_evalAgg_sub_le_one B) hαβ hβγ

/-- Along any `leAgg A B`-chain `a ≤_{A,B} b ≤_{A,B} c`,
`metricAgg A B lam b c + metricAgg A B lam b a < 2`. -/
theorem metricAgg_add_lt_two {A B : BinaryAggregation} {lam : ℝ} (hlam : 1 ≤ lam) {a b c : IFV}
    (hab : leAgg A B a b) (hbc : leAgg A B b c) :
    metricAgg A B lam b c + metricAgg A B lam b a < 2 := by
  rw [leAgg_eq_lexOrder] at hab hbc
  exact lexParamMetric_add_lt_two zero_lt_one hlam (abs_evalAgg_sub_le_one A)
    (abs_evalAgg_sub_le_one B) hab hbc

/-- `metricLinear γ₁ γ₂ lam` takes values in `[0, 1]` for `lam ≥ 1`. -/
theorem metricLinear_mem_Icc (γ₁ γ₂ : unitInterval) {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricLinear γ₁ γ₂ lam α β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← metricAgg_linearAgg_eq]; exact metricAgg_mem_Icc (linearAgg γ₁) (linearAgg γ₂) hlam α β

/-- `metricLinear γ₁ γ₂ lam α β = 0` iff `α = β` for `γ₁ ≠ γ₂` and `lam ≥ 1`. -/
theorem metricLinear_eq_zero_iff {γ₁ γ₂ : unitInterval} (hne : γ₁ ≠ γ₂) {lam : ℝ}
    (hlam : 1 ≤ lam) (α β : IFV) : metricLinear γ₁ γ₂ lam α β = 0 ↔ α = β := by
  rw [← metricAgg_linearAgg_eq]
  exact metricAgg_eq_zero_iff (isSeparatingPair_linearAgg hne) hlam α β

/-- `metricLinear γ₁ γ₂ lam α β = 1` iff `{α, β} = {⊥, ⊤}` for `0 < γ₁ < 1` and `lam ≥ 1`. -/
theorem metricLinear_eq_one_iff {γ₁ γ₂ : unitInterval} (hγ0 : 0 < (γ₁ : ℝ))
    (hγ1 : (γ₁ : ℝ) < 1) {lam : ℝ} (hlam : 1 ≤ lam) (α β : IFV) :
    metricLinear γ₁ γ₂ lam α β = 1 ↔ (α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥) := by
  rw [← metricAgg_linearAgg_eq]
  exact metricAgg_eq_one_iff hlam (fun _ ↦ evalAgg_linearAgg_eq_zero_iff hγ0 hγ1)
    (fun _ ↦ evalAgg_linearAgg_eq_one_iff hγ0 hγ1) α β

/-- `metricLinear γ₁ γ₂ lam` is symmetric. -/
theorem metricLinear_symm (γ₁ γ₂ : unitInterval) (lam : ℝ) (α β : IFV) :
    metricLinear γ₁ γ₂ lam α β = metricLinear γ₁ γ₂ lam β α := by
  rw [← metricAgg_linearAgg_eq, ← metricAgg_linearAgg_eq]
  exact metricAgg_symm (linearAgg γ₁) (linearAgg γ₂) lam α β

/-- `metricLinear γ₁ γ₂ lam` satisfies the triangle inequality for `lam ≥ 1`. -/
theorem metricLinear_triangle (γ₁ γ₂ : unitInterval) {lam : ℝ} (hlam : 1 ≤ lam) (α β γ : IFV) :
    metricLinear γ₁ γ₂ lam α γ ≤ metricLinear γ₁ γ₂ lam α β + metricLinear γ₁ γ₂ lam β γ := by
  rw [← metricAgg_linearAgg_eq, ← metricAgg_linearAgg_eq, ← metricAgg_linearAgg_eq]
  exact metricAgg_triangle (linearAgg γ₁) (linearAgg γ₂) hlam α β γ

/-- `metricLinear γ₁ γ₂ lam` is admissible with respect to `leAgg (linearAgg γ₁) (linearAgg γ₂)`
for `lam ≥ 1`. -/
theorem metricLinear_admissible {γ₁ γ₂ : unitInterval} {lam : ℝ} (hlam : 1 ≤ lam) {α β γ : IFV}
    (hαβ : leAgg (linearAgg γ₁) (linearAgg γ₂) α β)
    (hβγ : leAgg (linearAgg γ₁) (linearAgg γ₂) β γ) :
    metricLinear γ₁ γ₂ lam α β ≤ metricLinear γ₁ γ₂ lam α γ ∧
    metricLinear γ₁ γ₂ lam β γ ≤ metricLinear γ₁ γ₂ lam α γ := by
  rw [← metricAgg_linearAgg_eq, ← metricAgg_linearAgg_eq, ← metricAgg_linearAgg_eq]
  exact metricAgg_admissible hlam hαβ hβγ

/-- Along any chain `a ≤_{K_{γ₁},K_{γ₂}} b ≤_{K_{γ₁},K_{γ₂}} c`,
`metricLinear γ₁ γ₂ lam b c + metricLinear γ₁ γ₂ lam b a < 2`. -/
theorem metricLinear_add_lt_two {γ₁ γ₂ : unitInterval} {lam : ℝ} (hlam : 1 ≤ lam) {a b c : IFV}
    (hab : leAgg (linearAgg γ₁) (linearAgg γ₂) a b)
    (hbc : leAgg (linearAgg γ₁) (linearAgg γ₂) b c) :
    metricLinear γ₁ γ₂ lam b c + metricLinear γ₁ γ₂ lam b a < 2 := by
  rw [← metricAgg_linearAgg_eq, ← metricAgg_linearAgg_eq]
  exact metricAgg_add_lt_two hlam hab hbc

/-! ### Formula and boundary-condition counterexamples -/

/-- Counterexample showing that the literal `1/2`-normalized aggregation metric formula
`metricAggLit` disagrees with its linear specialization `metricLinear` for `lam = 2`:
`γ₁ = 1/2`, `γ₂ = 1`, `α = ⊥`, `β = ⟨1/2, 1/2⟩` yield `3/4 ≠ 2/3`. -/
theorem erratum_rho_equ_2_vs_3 :
    ∃ (γ₁ γ₂ : unitInterval) (lam : ℝ) (α β : IFV),
      γ₁ ≠ γ₂ ∧ 1 ≤ lam ∧
      Continuous (fun p : unitInterval × unitInterval ↦ linearAgg γ₁ p.1 p.2) ∧
      Continuous (fun p : unitInterval × unitInterval ↦ linearAgg γ₂ p.1 p.2) ∧
      IsSeparatingPair (linearAgg γ₁) (linearAgg γ₂) ∧
      metricAggLit (linearAgg γ₁) (linearAgg γ₂) α β = 3 / 4 ∧
      metricLinear γ₁ γ₂ lam α β = 2 / 3 ∧
      metricAggLit (linearAgg γ₁) (linearAgg γ₂) α β ≠ metricLinear γ₁ γ₂ lam α β := by
  let γ₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let β : IFV := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num⟩
  have hγne : γ₁ ≠ 1 := fun h ↦ by
    have := congr_arg Subtype.val h; norm_num [γ₁] at this
  have hdiff : linearAggDiff γ₁ ⊥ β = 1 / 2 := by
    rw [linearAggDiff_apply, IFV.bot_mem, IFV.bot_nonMem]
    change |(1 - (1 / 2 : ℝ)) * (0 - 1 / 2) - (1 / 2) * (1 - 1 / 2)| = 1 / 2
    norm_num
  have hlit : metricAggLit (linearAgg γ₁) (linearAgg 1) ⊥ β = 3 / 4 := by
    classical
    rw [metricAggLit_def, metricAgg_linearAgg_eq, metricLinear_apply, hdiff]; norm_num
  have hlin : metricLinear γ₁ 1 2 ⊥ β = 2 / 3 := by
    classical
    rw [metricLinear_apply, hdiff]; norm_num
  exact ⟨γ₁, 1, 2, ⊥, β, hγne, by norm_num, continuous_linearAgg γ₁, continuous_linearAgg 1,
    isSeparatingPair_linearAgg hγne, hlit, hlin, by rw [hlit, hlin]; norm_num⟩

/-- Counterexample showing that `metricAgg A B lam α β = 1 ↔ {α, β} = {⊥, ⊤}` fails for general
continuous separating pairs `(A, B)`: for every `lam ≥ 1`, `A = linearAgg 0`, `B = linearAgg 1`,
`α = ⟨0, 0⟩`, and `β = ⊤` satisfy `metricAgg A B lam α β = 1` (and `metricAggLit A B α β = 1`),
yet `α ∉ {⊥, ⊤}`. -/
theorem erratum_thm_metric_1_part2_agg {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ (A B : BinaryAggregation) (α β : IFV),
      Continuous (fun p : unitInterval × unitInterval ↦ A p.1 p.2) ∧
      Continuous (fun p : unitInterval × unitInterval ↦ B p.1 p.2) ∧
      IsSeparatingPair A B ∧
      metricAgg A B lam α β = 1 ∧
      metricAggLit A B α β = 1 ∧
      ¬ ((α = ⊥ ∧ β = ⊤) ∨ (α = ⊤ ∧ β = ⊥)) := by
  let α : IFV := ⟨0, 0, le_rfl, le_rfl, by norm_num⟩
  have h01 : (0 : unitInterval) ≠ 1 := fun h ↦ by
    have := congr_arg Subtype.val h; norm_num at this
  have hAα : evalAgg (linearAgg 0) α = 0 := Subtype.ext (by
    rw [coe_evalAgg_linearAgg]; change (1 - (0 : ℝ)) * 0 + 0 * (1 - 0) = 0; norm_num)
  have hm : metricAgg (linearAgg 0) (linearAgg 1) lam α ⊤ = 1 :=
    (metricAgg_eq_one_iff_evalAgg _ _ hlam α ⊤).mpr (Or.inl ⟨hAα, evalAgg_top _⟩)
  have hmlit : metricAggLit (linearAgg 0) (linearAgg 1) α ⊤ = 1 :=
    (metricAgg_eq_one_iff_evalAgg _ _ le_rfl α ⊤).mpr (Or.inl ⟨hAα, evalAgg_top _⟩)
  have hnot : ¬ ((α = ⊥ ∧ (⊤ : IFV) = ⊤) ∨ (α = ⊤ ∧ (⊤ : IFV) = ⊥)) := by
    rintro (⟨hbot, _⟩ | ⟨htop, _⟩)
    · have := congr_arg IFV.nonMem hbot; rw [IFV.bot_nonMem] at this
      exact zero_ne_one this
    · have := congr_arg IFV.mem htop; rw [IFV.top_mem] at this
      exact zero_ne_one this
  exact ⟨linearAgg 0, linearAgg 1, α, ⊤, continuous_linearAgg 0, continuous_linearAgg 1,
    isSeparatingPair_linearAgg h01, hm, hmlit, hnot⟩

/-! ### Induced weighted admissible similarity measures on `AIFS U` -/

/-- Weighted similarity measure `S(I₁, I₂) = 1 - ∑ u, w u * d (I₁ u) (I₂ u)` on `AIFS U`. -/
noncomputable def weightedSimilarity {U : Type*} [Fintype U]
    (d : IFV → IFV → ℝ) (w : U → ℝ) (I₁ I₂ : AIFS U) : ℝ :=
  1 - ∑ u, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u)

/-- Definitional unfolding of `weightedSimilarity`. -/
lemma weightedSimilarity_def {U : Type*} [Fintype U]
    (d : IFV → IFV → ℝ) (w : U → ℝ) (I₁ I₂ : AIFS U) :
    weightedSimilarity d w I₁ I₂ =
      1 - ∑ u, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) := by rfl

/-- Evaluation of `weightedSimilarity`. -/
@[simp, grind =] lemma weightedSimilarity_apply {U : Type*} [Fintype U]
    (d : IFV → IFV → ℝ) (w : U → ℝ) (I₁ I₂ : AIFS U) :
    weightedSimilarity d w I₁ I₂ =
      1 - ∑ u, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) := by rfl

/-- Any `[0, 1]`-valued, definite, symmetric, `r`-admissible IFV distance `d` with strictly
positive normalized weights `w` induces an admissible similarity measure on `AIFS U` for
`PointwiseOrder r`. -/
theorem isAdmissibleSimilarityWith_weightedSimilarity {U : Type*} [Fintype U]
    {r : IFV → IFV → Prop} {d : IFV → IFV → ℝ} {w : U → ℝ}
    (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1)
    (hd_Icc : ∀ α β, d α β ∈ Set.Icc (0 : ℝ) 1)
    (hd_zero : ∀ α β, d α β = 0 ↔ α = β)
    (hd_symm : ∀ α β, d α β = d β α)
    (hd_adm : ∀ ⦃α β γ⦄, r α β → r β γ → d α β ≤ d α γ ∧ d β γ ≤ d α γ) :
    IsAdmissibleSimilarityWith (PointwiseOrder r) (weightedSimilarity d w) := by
  rw [isAdmissibleSimilarityWith_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I₁ I₂
    rw [weightedSimilarity_apply]
    have h0 : 0 ≤ ∑ u : U, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw_pos u).le (hd_Icc _ _).1
    have h1 : ∑ u : U, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) ≤ 1 := by
      calc ∑ u : U, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u)
          ≤ ∑ u : U, w u := Finset.sum_le_sum fun u _ ↦
            mul_le_of_le_one_right (hw_pos u).le (hd_Icc _ _).2
        _ = 1 := hw_sum
    exact ⟨by linarith, by linarith⟩
  · intro I₁ I₂
    rw [weightedSimilarity_apply, sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg
      fun u _ ↦ mul_nonneg (hw_pos u).le (hd_Icc _ _).1]
    constructor
    · intro h
      have hpt (u : U) : IFV.ofAIFS I₁ u = IFV.ofAIFS I₂ u := (hd_zero _ _).mp
        ((mul_eq_zero.mp (h u (Finset.mem_univ u))).resolve_left (hw_pos u).ne')
      ext u
      · simpa only [IFV.mem_ofAIFS] using congr_arg IFV.mem (hpt u)
      · simpa only [IFV.nonMem_ofAIFS] using congr_arg IFV.nonMem (hpt u)
    · rintro rfl u _; rw [(hd_zero _ _).mpr rfl, mul_zero]
  · intro I₁ I₂
    rw [weightedSimilarity_apply, weightedSimilarity_apply]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [hd_symm]
  · intro I₁ I₂ I₃ h12 h23
    rw [pointwiseOrder_iff] at h12 h23
    simp only [weightedSimilarity_apply]
    have hle1 : ∑ u : U, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₂ u) ≤
        ∑ u : U, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₃ u) :=
      Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hd_adm (h12 u) (h23 u)).1 (hw_pos u).le
    have hle2 : ∑ u : U, w u * d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₃ u) ≤
        ∑ u : U, w u * d (IFV.ofAIFS I₁ u) (IFV.ofAIFS I₃ u) :=
      Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hd_adm (h12 u) (h23 u)).2 (hw_pos u).le
    exact ⟨by linarith, by linarith⟩

/-- Along any pointwise `r`-chain `I₁ ≤ I₂ ≤ I₃`, if `d b c + d b a < 2` on `r`-chains, then
`weightedSimilarity d w I₂ I₃ + weightedSimilarity d w I₂ I₁ > 0`. -/
theorem weightedSimilarity_add_pos {U : Type*} [Fintype U]
    {r : IFV → IFV → Prop} {d : IFV → IFV → ℝ} {w : U → ℝ}
    (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1)
    (hd_sum : ∀ ⦃a b c⦄, r a b → r b c → d b c + d b a < 2)
    {I₁ I₂ I₃ : AIFS U} (h12 : PointwiseOrder r I₁ I₂) (h23 : PointwiseOrder r I₂ I₃) :
    0 < weightedSimilarity d w I₂ I₃ + weightedSimilarity d w I₂ I₁ := by
  rw [pointwiseOrder_iff] at h12 h23
  have hne : (Finset.univ : Finset U).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hw_sum; norm_num at hw_sum
  have hlt : ∑ u : U, w u * (d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₃ u) +
      d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₁ u)) < ∑ u : U, w u * 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun u _ ↦
      mul_lt_mul_of_pos_left (hd_sum (h12 u) (h23 u)) (hw_pos u)
  have hrhs : ∑ u : U, w u * 2 = 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsplit : ∑ u : U, w u * (d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₃ u) +
      d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₁ u)) =
      (∑ u : U, w u * d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₃ u)) +
      (∑ u : U, w u * d (IFV.ofAIFS I₂ u) (IFV.ofAIFS I₁ u)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ mul_add _ _ _
  rw [weightedSimilarity_apply, weightedSimilarity_apply]; linarith

/-- Weighted similarity induced by `metricXY lam` is an admissible similarity measure with respect
to Xu–Yager's order `aifsLeXY`. -/
theorem isXYAdmissibleSimilarity_weightedMetricXY {U : Type*} [Fintype U]
    {lam : ℝ} (hlam : 1 ≤ lam) {w : U → ℝ} (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1) :
    IsXYAdmissibleSimilarity (weightedSimilarity (metricXY lam) w) := by
  have heq : aifsLeXY (U := U) = PointwiseOrder leXY :=
    funext fun _ ↦ funext fun _ ↦ propext (aifsLeXY_iff.trans pointwiseOrder_iff.symm)
  rw [isXYAdmissibleSimilarity_iff, heq]
  exact isAdmissibleSimilarityWith_weightedSimilarity hw_pos hw_sum
    (metricXY_mem_Icc hlam) (metricXY_eq_zero_iff hlam) (metricXY_symm lam)
    (fun _ _ _ ↦ metricXY_admissible hlam)

/-- Weighted similarity induced by `metricWu` is an admissible similarity measure with respect to
Xu–Yager's order `aifsLeXY`. -/
theorem isXYAdmissibleSimilarity_weightedMetricWu {U : Type*} [Fintype U]
    {w : U → ℝ} (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1) :
    IsXYAdmissibleSimilarity (weightedSimilarity metricWu w) := by
  have heq : metricWu = metricXY 1 := funext fun _ ↦ funext fun _ ↦ metricWu_eq_metricXY_one _ _
  rw [heq]; exact isXYAdmissibleSimilarity_weightedMetricXY le_rfl hw_pos hw_sum

/-- Weighted similarity induced by `metricZX lam` is an admissible similarity measure with respect
to Zhang–Xu's order `aifsLeZX`. -/
theorem isAdmissibleSimilarityWith_weightedMetricZX {U : Type*} [Fintype U]
    {lam : ℝ} (hlam : 1 ≤ lam) {w : U → ℝ} (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1) :
    IsAdmissibleSimilarityWith aifsLeZX (weightedSimilarity (metricZX lam) w) := by
  have heq : aifsLeZX (U := U) = PointwiseOrder leZX :=
    funext fun _ ↦ funext fun _ ↦ propext (aifsLeZX_iff.trans pointwiseOrder_iff.symm)
  rw [heq]
  exact isAdmissibleSimilarityWith_weightedSimilarity hw_pos hw_sum
    (metricZX_mem_Icc hlam) (metricZX_eq_zero_iff hlam) (metricZX_symm lam)
    (fun _ _ _ ↦ metricZX_admissible hlam)

/-- Weighted similarity induced by `metricAgg A B lam` is an admissible similarity measure with
respect to `aifsLeAgg A B`. -/
theorem isAdmissibleSimilarityWith_weightedMetricAgg {U : Type*} [Fintype U]
    {A B : BinaryAggregation} (hAB : IsSeparatingPair A B)
    {lam : ℝ} (hlam : 1 ≤ lam) {w : U → ℝ} (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1) :
    IsAdmissibleSimilarityWith (aifsLeAgg A B) (weightedSimilarity (metricAgg A B lam) w) := by
  have heq : aifsLeAgg (U := U) A B = PointwiseOrder (leAgg A B) :=
    funext fun _ ↦ funext fun _ ↦ propext (aifsLeAgg_iff.trans pointwiseOrder_iff.symm)
  rw [heq]
  exact isAdmissibleSimilarityWith_weightedSimilarity hw_pos hw_sum
    (metricAgg_mem_Icc A B hlam) (metricAgg_eq_zero_iff hAB hlam) (metricAgg_symm A B lam)
    (fun _ _ _ ↦ metricAgg_admissible hlam)

/-- Weighted similarity induced by `metricLinear γ₁ γ₂ lam` is an admissible similarity measure
with respect to `aifsLeAgg (linearAgg γ₁) (linearAgg γ₂)` for `γ₁ ≠ γ₂`. -/
theorem isAdmissibleSimilarityWith_weightedMetricLinear {U : Type*} [Fintype U]
    {γ₁ γ₂ : unitInterval} (hne : γ₁ ≠ γ₂) {lam : ℝ} (hlam : 1 ≤ lam) {w : U → ℝ}
    (hw_pos : ∀ u, 0 < w u) (hw_sum : ∑ u, w u = 1) :
    IsAdmissibleSimilarityWith (aifsLeAgg (linearAgg γ₁) (linearAgg γ₂))
      (weightedSimilarity (metricLinear γ₁ γ₂ lam) w) := by
  have heq : metricLinear γ₁ γ₂ lam = metricAgg (linearAgg γ₁) (linearAgg γ₂) lam :=
    funext fun _ ↦ funext fun _ ↦ (metricAgg_linearAgg_eq γ₁ γ₂ lam _ _).symm
  rw [heq]
  exact isAdmissibleSimilarityWith_weightedMetricAgg (isSeparatingPair_linearAgg hne) hlam
    hw_pos hw_sum

end Papers.arxiv_2206_02567
