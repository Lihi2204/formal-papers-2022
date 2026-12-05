module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.ResponsePhysicality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certification of the Four Table 3 Physical Jump Points (`F₀ = 2 / 5`)

This module formalizes Table 3 (, lines 365–389) of Jan Kyzioł and Andrzej
Okniński, *Asymmetric Duffing oscillator: jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`).

For the benchmark parameters `(γ, ζ, F, F₀) = (0.0783, 0.025, 0.1, 0.4)`, we certify all four
physical jump-point triples `(Ωᵢ, A₀ᵢ, A₁ᵢ)` satisfying `(J1)`–`(J2)`, `(1d)`–`(1e)`, and
`g(Ωᵢ, A₁ᵢ) = 0` (`steadyFnA1`) to within `< 1 / 10 ^ 8` of every printed 9-digit value in Table 3.

## Main declarations

* `Papers.arxiv_2203_05017.benchmark_table3_four_jumps`:
  `< 10⁻⁸` certification of all four physical jump-point solutions `(Ωᵢ, A₀ᵢ, A₁ᵢ)` of Table 3 at
  `F₀ = 2 / 5`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.1.1,
  Table 3, , lines 365–389):
  `Papers.arxiv_2203_05017.benchmark_table3_four_jumps`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Interval Enclosure Helper and Table 3 Certification (`F₀ = 2 / 5`) -/

private lemma abs_sub_lt_of_sq_bounds {x t ε : ℝ} (hx : 0 < x) (hε0 : 0 ≤ ε) (hε : ε ≤ t)
    (hlo : (t - ε) ^ 2 < x ^ 2) (hhi : x ^ 2 < (t + ε) ^ 2) : |x - t| < ε := by
  have h1 : t - ε < x := by
    by_contra! hle; exact absurd (pow_le_pow_left₀ hx.le hle 2) (not_le.mpr hlo)
  have h2 : x < t + ε := by
    by_contra! hle; exact absurd (pow_le_pow_left₀ (by linarith) hle 2) (not_le.mpr hhi)
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private noncomputable def benchNumBd (a_neg a_pos : ℝ) : ℝ :=
  -50 * benchmarkGamma ^ 4 * a_neg ^ 12 + 95 * benchmarkGamma ^ 3 * (2 / 5) * a_pos ^ 9 +
    (6 * benchmarkF ^ 2 * benchmarkGamma ^ 2 - 39 * benchmarkGamma ^ 2 * (2 / 5) ^ 2) *
      a_neg ^ 6 +
    (3 * benchmarkF ^ 2 * benchmarkGamma * (2 / 5) - 7 * benchmarkGamma * (2 / 5) ^ 3) *
      a_neg ^ 3 + (2 / 5) ^ 4

private noncomputable def benchDen (s a1 a2 a3 : ℝ) : ℝ :=
  2 * a1 * (s * (2 / 5 - 10 * benchmarkGamma * a2 ^ 3)) * (2 / 5 - benchmarkGamma * a3 ^ 3) ^ 2

private lemma certify_table3_lobe (posLobe : Bool) (a_lo a_hi ω_t a0_t a1_t : ℝ)
    (ha_pos : 0 < a_lo) (ha_lt : a_lo < a_hi) (hcub_hi : benchmarkGamma * a_hi ^ 3 < 2 / 5)
    (hlobe : cond posLobe (10 * benchmarkGamma * a_hi ^ 3 < 2 / 5)
      (2 / 5 < 10 * benchmarkGamma * a_lo ^ 3))
    (hcross : jumpFn a_lo benchmarkGamma benchmarkZeta benchmarkF (2 / 5) *
      jumpFn a_hi benchmarkGamma benchmarkZeta benchmarkF (2 / 5) < 0)
    (ha0_err : |a_lo - a0_t| < 1 / 10 ^ 8 ∧ |a_hi - a0_t| < 1 / 10 ^ 8)
    (hω_lo : 1 / 10 ^ 8 ≤ ω_t ∧ (ω_t - 1 / 10 ^ 8) ^ 2 <
      cond posLobe (benchNumBd a_hi a_lo / benchDen 1 a_hi a_lo a_lo)
        ((-benchNumBd a_lo a_hi) / benchDen (-1) a_hi a_hi a_lo))
    (hω_hi : cond posLobe (benchNumBd a_lo a_hi / benchDen 1 a_lo a_hi a_hi)
        ((-benchNumBd a_hi a_lo) / benchDen (-1) a_lo a_lo a_hi) < (ω_t + 1 / 10 ^ 8) ^ 2)
    (ha1_lo : 1 / 10 ^ 8 ≤ a1_t ∧ (a1_t - 1 / 10 ^ 8) ^ 2 <
      2 * (2 / 5 - benchmarkGamma * a_hi ^ 3) / (3 * benchmarkGamma * a_hi))
    (ha1_hi : 2 * (2 / 5 - benchmarkGamma * a_lo ^ 3) / (3 * benchmarkGamma * a_lo) <
      (a1_t + 1 / 10 ^ 8) ^ 2) :
    ∃ Ω > 0, ∃ A₀ > 0, ∃ A₁ > 0,
      IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        steadyFnA1 Ω A₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 ∧
        |Ω - ω_t| < 1 / 10 ^ 8 ∧ |A₀ - a0_t| < 1 / 10 ^ 8 ∧ |A₁ - a1_t| < 1 / 10 ^ 8 := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hcont : Continuous fun a ↦ jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
    simp_rw [jumpFn_eq_factored]; fun_prop
  obtain ⟨A₀, hA₀_mem, hJ⟩ : ∃ A₀ ∈ Set.Icc a_lo a_hi,
      jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 := by
    rcases mul_neg_iff.mp hcross with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' ha_lt.le hcont.continuousOn ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc ha_lt.le hcont.continuousOn ⟨hn.le, hp.le⟩
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le ha_pos hA₀_mem.1
  have ha_hi_pos : 0 < a_hi := lt_trans ha_pos ha_lt
  obtain ⟨Ω, hΩ, A₁, hA₁, hphys⟩ :=
    (exists_physicalJumpPoint_of_benchmark_pos_root
      (by norm_num : (0 : ℝ) < 2 / 5)).mpr ⟨hA₀_pos, hJ⟩
  have hsol := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF (by norm_num)).mp hphys.isJumpPoint).2.2
  have himp : ImplicitSteadyState Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) :=
    ((isPhysicalJumpPoint_iff ..).mp hphys).1
  have h1e := ((implicitSteadyState_iff ..).mp himp).2
  rw [eq1e_def] at h1e
  have hA1_sq : A₁ ^ 2 = 2 * (2 / 5 - benchmarkGamma * A₀ ^ 3) / (3 * benchmarkGamma * A₀) := by
    field_simp [hγ.ne', hA₀_pos.ne']; linarith
  have hp3 : a_lo ^ 3 ≤ A₀ ^ 3 ∧ A₀ ^ 3 ≤ a_hi ^ 3 :=
    ⟨pow_le_pow_left₀ ha_pos.le hA₀_mem.1 3, pow_le_pow_left₀ hA₀_pos.le hA₀_mem.2 3⟩
  have hp6 : a_lo ^ 6 ≤ A₀ ^ 6 ∧ A₀ ^ 6 ≤ a_hi ^ 6 :=
    ⟨pow_le_pow_left₀ ha_pos.le hA₀_mem.1 6, pow_le_pow_left₀ hA₀_pos.le hA₀_mem.2 6⟩
  have hp9 : a_lo ^ 9 ≤ A₀ ^ 9 ∧ A₀ ^ 9 ≤ a_hi ^ 9 :=
    ⟨pow_le_pow_left₀ ha_pos.le hA₀_mem.1 9, pow_le_pow_left₀ hA₀_pos.le hA₀_mem.2 9⟩
  have hp12 : a_lo ^ 12 ≤ A₀ ^ 12 ∧ A₀ ^ 12 ≤ a_hi ^ 12 :=
    ⟨pow_le_pow_left₀ ha_pos.le hA₀_mem.1 12, pow_le_pow_left₀ hA₀_pos.le hA₀_mem.2 12⟩
  have hnum_bds : benchNumBd a_hi a_lo ≤ jumpFreqNum A₀ benchmarkGamma benchmarkF (2 / 5) ∧
      jumpFreqNum A₀ benchmarkGamma benchmarkF (2 / 5) ≤ benchNumBd a_lo a_hi := by
    simp only [benchNumBd, jumpFreqNum_def, benchmarkGamma_def, benchmarkF_def]
    constructor <;> linarith only [hp3.1, hp3.2, hp6.1, hp6.2, hp9.1, hp9.2, hp12.1, hp12.2]
  have hsq2 : (2 / 5 - benchmarkGamma * a_hi ^ 3) ^ 2 ≤ (2 / 5 - benchmarkGamma * A₀ ^ 3) ^ 2 ∧
      (2 / 5 - benchmarkGamma * A₀ ^ 3) ^ 2 ≤ (2 / 5 - benchmarkGamma * a_lo ^ 3) ^ 2 := by
    have hγ3_lo : benchmarkGamma * a_lo ^ 3 ≤ benchmarkGamma * A₀ ^ 3 :=
      mul_le_mul_of_nonneg_left hp3.1 hγ.le
    have hγ3_hi : benchmarkGamma * A₀ ^ 3 ≤ benchmarkGamma * a_hi ^ 3 :=
      mul_le_mul_of_nonneg_left hp3.2 hγ.le
    exact ⟨pow_le_pow_left₀ (by linarith only [hcub_hi]) (by linarith only [hγ3_hi]) 2,
      pow_le_pow_left₀ (by linarith only [hcub_hi, hγ3_hi]) (by linarith only [hγ3_lo]) 2⟩
  have hbox : ∀ n_lo n n_hi d_lo d d_hi : ℝ, n_lo ≤ n → n ≤ n_hi → 0 < d_lo → d_lo ≤ d →
      d ≤ d_hi → (ω_t - 1 / 10 ^ 8) ^ 2 < n_lo / d_hi → n_hi / d_lo < (ω_t + 1 / 10 ^ 8) ^ 2 →
      (ω_t - 1 / 10 ^ 8) ^ 2 < n / d ∧ n / d < (ω_t + 1 / 10 ^ 8) ^ 2 := by
    intro n_lo n n_hi d_lo d d_hi hn1 hn2 hd0 hd1 hd2 hlo hhi
    have hn_nn : 0 ≤ n_lo := by
      by_contra! hneg; have : n_lo / d_hi < 0 := div_neg_of_neg_of_pos hneg (by linarith)
      linarith [sq_nonneg (ω_t - 1 / 10 ^ 8)]
    exact ⟨lt_of_lt_of_le hlo (div_le_div₀ (hn_nn.trans hn1) hn1 (lt_of_lt_of_le hd0 hd1) hd2),
      lt_of_le_of_lt (div_le_div₀ ((hn_nn.trans hn1).trans hn2) hn2 hd0 hd1) hhi⟩
  have hΩ_bds : (ω_t - 1 / 10 ^ 8) ^ 2 < Ω ^ 2 ∧ Ω ^ 2 < (ω_t + 1 / 10 ^ 8) ^ 2 := by
    rw [hsol, jumpFreqSq_def, jumpFreqDen_def]
    cases posLobe <;> simp only [Bool.cond_true, Bool.cond_false] at hlobe hω_lo hω_hi
    · have hl1 : 0 < 10 * benchmarkGamma * a_lo ^ 3 - 2 / 5 := by linarith only [hlobe]
      have hl2_le : 10 * benchmarkGamma * a_lo ^ 3 - 2 / 5 ≤
          10 * benchmarkGamma * A₀ ^ 3 - 2 / 5 := by
        have := mul_le_mul_of_nonneg_left hp3.1
          (by linarith only [hγ] : (0 : ℝ) ≤ 10 * benchmarkGamma)
        linarith only [this]
      have hl2 : 0 < 10 * benchmarkGamma * A₀ ^ 3 - 2 / 5 := lt_of_lt_of_le hl1 hl2_le
      have hl3 : 10 * benchmarkGamma * A₀ ^ 3 - 2 / 5 ≤ 10 * benchmarkGamma * a_hi ^ 3 - 2 / 5 := by
        have := mul_le_mul_of_nonneg_left hp3.2
          (by linarith only [hγ] : (0 : ℝ) ≤ 10 * benchmarkGamma)
        linarith only [this]
      have hl3_pos : 0 < 10 * benchmarkGamma * a_hi ^ 3 - 2 / 5 := lt_of_lt_of_le hl2 hl3
      have hid : jumpFreqNum A₀ benchmarkGamma benchmarkF (2 / 5) /
          (2 * A₀ * (2 / 5 - 10 * benchmarkGamma * A₀ ^ 3) *
            (2 / 5 - benchmarkGamma * A₀ ^ 3) ^ 2) =
          (-jumpFreqNum A₀ benchmarkGamma benchmarkF (2 / 5)) / benchDen (-1) A₀ A₀ A₀ := by
        rw [benchDen]
        have h1 : 2 / 5 - 10 * benchmarkGamma * A₀ ^ 3 ≠ 0 := by linarith only [hl2]
        have h2 : 2 / 5 - benchmarkGamma * A₀ ^ 3 ≠ 0 := by
          have := mul_le_mul_of_nonneg_left hp3.2 hγ.le; linarith only [hcub_hi, this]
        have hne1 : 2 * A₀ * (2 / 5 - 10 * benchmarkGamma * A₀ ^ 3) *
            (2 / 5 - benchmarkGamma * A₀ ^ 3) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA₀_pos.ne') h1) (pow_ne_zero 2 h2)
        have hne2 : 2 * A₀ * (-1 * (2 / 5 - 10 * benchmarkGamma * A₀ ^ 3)) *
            (2 / 5 - benchmarkGamma * A₀ ^ 3) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA₀_pos.ne') (by linarith only [hl2]))
            (pow_ne_zero 2 h2)
        field_simp [hne1, hne2]
      rw [hid]
      refine hbox (-benchNumBd a_lo a_hi) (-jumpFreqNum A₀ benchmarkGamma benchmarkF (2 / 5))
        (-benchNumBd a_hi a_lo) (benchDen (-1) a_lo a_lo a_hi) (benchDen (-1) A₀ A₀ A₀)
        (benchDen (-1) a_hi a_hi a_lo) (neg_le_neg hnum_bds.2) (neg_le_neg hnum_bds.1) ?_ ?_ ?_
        hω_lo.2 hω_hi <;> simp only [benchDen, neg_mul, one_mul, neg_sub]
      · exact mul_pos (mul_pos (by positivity) (by linarith only [hl1]))
          (pow_pos (sub_pos.mpr hcub_hi) 2)
      · exact mul_le_mul (mul_le_mul (by linarith only [hA₀_mem.1]) hl2_le
          (by linarith only [hl1]) (by positivity)) hsq2.1 (by positivity) (by positivity)
      · exact mul_le_mul (mul_le_mul (by linarith only [hA₀_mem.2]) hl3 (by linarith only [hl2])
          (by positivity)) hsq2.2 (by positivity) (by positivity)
    · have hl1 : 0 < 2 / 5 - 10 * benchmarkGamma * a_hi ^ 3 := by linarith only [hlobe]
      have hl2_le : 2 / 5 - 10 * benchmarkGamma * a_hi ^ 3 ≤
          2 / 5 - 10 * benchmarkGamma * A₀ ^ 3 := by
        have := mul_le_mul_of_nonneg_left hp3.2
          (by linarith only [hγ] : (0 : ℝ) ≤ 10 * benchmarkGamma)
        linarith only [this]
      have hl2 : 0 < 2 / 5 - 10 * benchmarkGamma * A₀ ^ 3 := lt_of_lt_of_le hl1 hl2_le
      have hl3 : 2 / 5 - 10 * benchmarkGamma * A₀ ^ 3 ≤
          2 / 5 - 10 * benchmarkGamma * a_lo ^ 3 := by
        have := mul_le_mul_of_nonneg_left hp3.1
          (by linarith only [hγ] : (0 : ℝ) ≤ 10 * benchmarkGamma)
        linarith only [this]
      have hl3_pos : 0 < 2 / 5 - 10 * benchmarkGamma * a_lo ^ 3 := lt_of_lt_of_le hl2 hl3
      have hid : 2 * A₀ * (2 / 5 - 10 * benchmarkGamma * A₀ ^ 3) *
          (2 / 5 - benchmarkGamma * A₀ ^ 3) ^ 2 = benchDen 1 A₀ A₀ A₀ := by rw [benchDen]; ring
      rw [hid]
      refine hbox (benchNumBd a_hi a_lo) (jumpFreqNum A₀ benchmarkGamma benchmarkF (2 / 5))
        (benchNumBd a_lo a_hi) (benchDen 1 a_lo a_hi a_hi) (benchDen 1 A₀ A₀ A₀)
        (benchDen 1 a_hi a_lo a_lo) hnum_bds.1 hnum_bds.2 ?_ ?_ ?_ hω_lo.2 hω_hi <;>
        simp only [benchDen, one_mul]
      · exact mul_pos (mul_pos (by positivity) (by linarith only [hl1]))
          (pow_pos (sub_pos.mpr hcub_hi) 2)
      · exact mul_le_mul (mul_le_mul (by linarith only [hA₀_mem.1]) hl2_le
          (by linarith only [hl1]) (by positivity)) hsq2.1 (by positivity) (by positivity)
      · exact mul_le_mul (mul_le_mul (by linarith only [hA₀_mem.2]) hl3
          (by linarith only [hl2]) (by positivity)) hsq2.2 (by positivity) (by positivity)
  have ha1_bds : (a1_t - 1 / 10 ^ 8) ^ 2 < A₁ ^ 2 ∧ A₁ ^ 2 < (a1_t + 1 / 10 ^ 8) ^ 2 := by
    rw [hA1_sq]
    have hnum_lo :
        2 * (2 / 5 - benchmarkGamma * a_hi ^ 3) ≤ 2 * (2 / 5 - benchmarkGamma * A₀ ^ 3) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hp3.2 hγ.le) _) (by norm_num)
    have hnum_hi :
        2 * (2 / 5 - benchmarkGamma * A₀ ^ 3) ≤ 2 * (2 / 5 - benchmarkGamma * a_lo ^ 3) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hp3.1 hγ.le) _) (by norm_num)
    exact ⟨lt_of_lt_of_le ha1_lo.2 (div_le_div₀ (by linarith only [hcub_hi, hnum_lo]) hnum_lo
      (by positivity) (mul_le_mul_of_nonneg_left hA₀_mem.2 (by positivity))),
      lt_of_le_of_lt (div_le_div₀ (by linarith only [hcub_hi, hnum_lo, hnum_hi]) hnum_hi
        (by positivity) (mul_le_mul_of_nonneg_left hA₀_mem.1 (by positivity))) ha1_hi⟩
  exact ⟨Ω, hΩ, A₀, hA₀_pos, A₁, hA₁, hphys, (steadyFnA1_eq_zero_iff hγ.ne').mpr ⟨A₀, himp⟩,
    abs_sub_lt_of_sq_bounds hΩ (by norm_num) hω_lo.1 hΩ_bds.1 hΩ_bds.2,
    abs_sub_lt_iff.mpr ⟨by linarith [hA₀_mem.2, (abs_sub_lt_iff.mp ha0_err.2).1],
      by linarith [hA₀_mem.1, (abs_sub_lt_iff.mp ha0_err.1).2]⟩,
    abs_sub_lt_of_sq_bounds hA₁ (by norm_num) ha1_lo.1 ha1_bds.1 ha1_bds.2⟩

/-- Certification of all four physical jump-point solutions `(Ωᵢ, A₀ᵢ, A₁ᵢ)` at the benchmark
parameters `(benchmarkGamma, benchmarkZeta, benchmarkF, 2 / 5)` to within `< 1 / 10 ^ 8` of every
printed 9-digit coordinate. -/
theorem benchmark_table3_four_jumps :
    (∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0,
      IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        steadyFnA1 Ω₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 ∧
        |Ω₁ - 576122891 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₁ - 846633527 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₁ - 1882759746 / 10 ^ 9| < 1 / 10 ^ 8) ∧
    (∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        steadyFnA1 Ω₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 ∧
        |Ω₂ - 643209846 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₂ - 755260872 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₂ - 2032001367 / 10 ^ 9| < 1 / 10 ^ 8) ∧
    (∃ Ω₃ > 0, ∃ A₀₃ > 0, ∃ A₁₃ > 0,
      IsPhysicalJumpPoint Ω₃ A₀₃ A₁₃ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        steadyFnA1 Ω₃ A₁₃ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 ∧
        |Ω₃ - 690545624 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₃ - 1583776750 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₃ - 691474188 / 10 ^ 9| < 1 / 10 ^ 8) ∧
    (∃ Ω₄ > 0, ∃ A₀₄ > 0, ∃ A₁₄ > 0,
      IsPhysicalJumpPoint Ω₄ A₀₄ A₁₄ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        steadyFnA1 Ω₄ A₁₄ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 ∧
        |Ω₄ - 711882658 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₄ - 425889574 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₄ - 2806379023 / 10 ^ 9| < 1 / 10 ^ 8) := by
  refine ⟨certify_table3_lobe false (84663352678 / 10 ^ 11) (84663352680 / 10 ^ 11)
      (576122891 / 10 ^ 9) (846633527 / 10 ^ 9) (1882759746 / 10 ^ 9)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    certify_table3_lobe true (75526087194 / 10 ^ 11) (75526087196 / 10 ^ 11)
      (643209846 / 10 ^ 9) (755260872 / 10 ^ 9) (2032001367 / 10 ^ 9)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    certify_table3_lobe false (158377674986 / 10 ^ 11) (158377674988 / 10 ^ 11)
      (690545624 / 10 ^ 9) (1583776750 / 10 ^ 9) (691474188 / 10 ^ 9)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    certify_table3_lobe true (42588957372 / 10 ^ 11) (42588957374 / 10 ^ 11)
      (711882658 / 10 ^ 9) (425889574 / 10 ^ 9) (2806379023 / 10 ^ 9)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    ((try simp only [jumpFn_eq_factored, benchNumBd, benchDen, benchmarkGamma_def,
      benchmarkZeta_def, benchmarkF_def, Bool.cond_true, Bool.cond_false]); norm_num)

/-! ### 2. Exact Four-Solution Completeness at `F₀ = 2 / 5` -/

private def lAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: lAdd xs ys

private def lScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: lScale c xs

private def lMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => lAdd (lScale x ys) (0 :: lMul xs ys)

private def lPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => lMul xs (lPow xs n)

private def lHomShift (q p r : ℤ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: cs => lAdd (lScale c (lPow [q, q] cs.length)) (lMul [p, r] (lHomShift q p r cs))

private def lEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * lEval cs x

private def lEvalHom : ℕ → List ℤ → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | n, c :: cs, u, v => (c : ℝ) * v ^ n + u * lEvalHom (n - 1) cs u v

private lemma lAdd_length (xs ys : List ℤ) : (lAdd xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [lAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd]
    | cons y ys => have := ih ys; simp only [lAdd, List.length_cons]; omega

private lemma lScale_length (c : ℤ) (xs : List ℤ) : (lScale c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lScale, ih]

private lemma lMul_pair_nonempty_length (a b : ℤ) {ys : List ℤ} (hy : ys ≠ []) :
    lMul [a, b] ys ≠ [] ∧ (lMul [a, b] ys).length ≤ ys.length + 1 := by
  cases ys with
  | nil => exact (hy rfl).elim
  | cons y ys' =>
    have h1 : lMul [a, b] (y :: ys') =
        lAdd (lScale a (y :: ys')) (0 :: lAdd (lScale b (y :: ys')) [0]) := by simp [lMul]
    have h2 : (lAdd (lScale b (y :: ys')) [0]).length ≤ ys'.length + 1 :=
      (lAdd_length _ _).trans (by rw [lScale_length]; simp)
    have h3 : (lMul [a, b] (y :: ys')).length ≤ ys'.length + 2 := by
      rw [h1]; exact (lAdd_length _ _).trans (by rw [lScale_length]; simp; omega)
    exact ⟨by rw [h1]; simp [lScale, lAdd], by simpa using h3⟩

private lemma lPow_nonempty_length (a b : ℤ) (n : ℕ) :
    lPow [a, b] n ≠ [] ∧ (lPow [a, b] n).length ≤ n + 1 := by
  induction n with
  | zero => simp [lPow]
  | succ n ih => have h := lMul_pair_nonempty_length a b ih.1; exact ⟨h.1, h.2.trans (by omega)⟩

private lemma lHomShift_nonempty_length (q p r : ℤ) (xs : List ℤ) (hxs : xs ≠ []) :
    lHomShift q p r xs ≠ [] ∧ (lHomShift q p r xs).length ≤ xs.length := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShift]
    | cons d ds =>
      have hsub := ih (by simp)
      have hm := lMul_pair_nonempty_length p r hsub.1
      have hdef : lHomShift q p r (c :: d :: ds) =
          lAdd (lScale c (lPow [q, q] (d :: ds).length))
            (lMul [p, r] (lHomShift q p r (d :: ds))) := rfl
      have hadd : (lHomShift q p r (c :: d :: ds)).length ≤ (c :: d :: ds).length := by
        rw [hdef]; refine (lAdd_length _ _).trans (max_le ?_ ?_)
        · rw [lScale_length]; exact (lPow_nonempty_length q q _).2.trans (by simp)
        · exact hm.2.trans (by simp at hsub ⊢; omega)
      have hne : lHomShift q p r (c :: d :: ds) ≠ [] := by
        rw [hdef]
        cases hP : lScale c (lPow [q, q] (d :: ds).length) with
        | nil =>
          have h0 : (lScale c (lPow [q, q] (d :: ds).length)).length = 0 := by rw [hP]; rfl
          rw [lScale_length] at h0
          exact ((lPow_nonempty_length q q _).1 (List.length_eq_zero_iff.mp h0)).elim
        | cons u us =>
          cases hQ : lMul [p, r] (lHomShift q p r (d :: ds)) with
          | nil => exact (hm.1 hQ).elim
          | cons v vs => simp [lAdd]
      exact ⟨hne, hadd⟩

private lemma lEvalHom_lAdd (n : ℕ) (xs ys : List ℤ) (u v : ℝ) :
    lEvalHom n (lAdd xs ys) u v = lEvalHom n xs u v + lEvalHom n ys u v := by
  induction xs generalizing n ys with
  | nil => simp [lAdd, lEvalHom]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd, lEvalHom]
    | cons y ys => simp [lAdd, lEvalHom, ih (n - 1) ys]; ring

private lemma lEvalHom_lScale (n : ℕ) (c : ℤ) (xs : List ℤ) (u v : ℝ) :
    lEvalHom n (lScale c xs) u v = (c : ℝ) * lEvalHom n xs u v := by
  induction xs generalizing n with
  | nil => simp [lScale, lEvalHom]
  | cons x xs ih => simp [lScale, lEvalHom, ih (n - 1)]; ring

private lemma lEvalHom_succ (k : ℕ) (ys : List ℤ) (u v : ℝ) (hlen : ys.length ≤ k + 1) :
    lEvalHom (k + 1) ys u v = v * lEvalHom k ys u v := by
  induction ys generalizing k with
  | nil => simp [lEvalHom]
  | cons y ys ih =>
    cases ys with
    | nil => simp [lEvalHom, pow_succ]; ring
    | cons y' ys' =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
        have h1 : lEvalHom (k' + 1 + 1) (y :: y' :: ys') u v =
            (y : ℝ) * v ^ (k' + 1 + 1) + u * lEvalHom (k' + 1) (y' :: ys') u v := rfl
        have h2 : lEvalHom (k' + 1) (y :: y' :: ys') u v =
            (y : ℝ) * v ^ (k' + 1) + u * lEvalHom k' (y' :: ys') u v := rfl
        rw [h1, ih k' (by simpa using hlen), h2, pow_succ]; ring

private lemma lEvalHom_lMul (n m : ℕ) (xs ys : List ℤ) (u v : ℝ)
    (hx : xs.length ≤ n + 1) (hy : ys.length ≤ m + 1) :
    lEvalHom (n + m) (lMul xs ys) u v = lEvalHom n xs u v * lEvalHom m ys u v := by
  induction xs generalizing n with
  | nil => simp [lMul, lEvalHom]
  | cons x xs ih =>
    rw [lMul, lEvalHom_lAdd, lEvalHom_lScale]
    have hs : lEvalHom (n + m) ys u v = v ^ n * lEvalHom m ys u v := by
      clear hx ih; induction n with
      | zero => simp
      | succ n' ihn => rw [Nat.succ_add, lEvalHom_succ _ ys u v (by omega), ihn, pow_succ]; ring
    cases xs with
    | nil => simp [lMul, lEvalHom, hs]; ring
    | cons x' xs' =>
      cases n with
      | zero => simp at hx
      | succ n' =>
        have htail : lEvalHom (n' + 1 + m) (0 :: lMul (x' :: xs') ys) u v =
            u * (lEvalHom n' (x' :: xs') u v * lEvalHom m ys u v) := by
          have hstep : lEvalHom (n' + 1 + m) (0 :: lMul (x' :: xs') ys) u v =
              (0 : ℝ) * v ^ (n' + 1 + m) +
                u * lEvalHom (n' + 1 + m - 1) (lMul (x' :: xs') ys) u v := by simp [lEvalHom]
          rw [hstep, show n' + 1 + m - 1 = n' + m by omega, ih n' (by simpa using hx)]; ring
        have hlhs : lEvalHom (n' + 1) (x :: x' :: xs') u v =
            (x : ℝ) * v ^ (n' + 1) + u * lEvalHom n' (x' :: xs') u v := rfl
        rw [hs, htail, hlhs]; ring

private lemma lEvalHom_lPow_add (q : ℤ) (n : ℕ) (u v : ℝ) :
    lEvalHom n (lPow [q, q] n) u v = ((q : ℝ) * (u + v)) ^ n := by
  induction n with
  | zero => simp [lPow, lEvalHom]
  | succ n ih =>
    rw [lPow, show n + 1 = 1 + n by omega,
      lEvalHom_lMul 1 n [q, q] (lPow [q, q] n) u v (by simp) (lPow_nonempty_length q q n).2, ih]
    simp only [lEvalHom, pow_succ]; ring

private lemma lEvalHom_lHomShift {q p r : ℤ} {u v : ℝ} (hne : (q : ℝ) * (u + v) ≠ 0)
    (xs : List ℤ) (hxs : xs ≠ []) :
    lEvalHom (xs.length - 1) (lHomShift q p r xs) u v =
      ((q : ℝ) * (u + v)) ^ (xs.length - 1) *
        lEval xs (((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v))) := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShift, lEvalHom, lEval]
    | cons d ds =>
      simp only [lHomShift, List.length_cons, Nat.add_sub_cancel]
      rw [lEvalHom_lAdd, lEvalHom_lScale, lEvalHom_lPow_add]
      have hmul := lEvalHom_lMul 1 ds.length [p, r] (lHomShift q p r (d :: ds)) u v (by simp)
        ((lHomShift_nonempty_length q p r (d :: ds) (by simp)).2.trans (by simp))
      rw [show 1 + ds.length = ds.length + 1 by omega] at hmul
      rw [hmul, show ds.length = (d :: ds).length - 1 by simp, ih (by simp)]
      have hpr : lEvalHom 1 [p, r] u v = (p : ℝ) * v + (r : ℝ) * u := by
        simp only [lEvalHom, pow_one]; ring
      set x : ℝ := ((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v))
      set y : ℝ := (q : ℝ) * (u + v)
      have hyx : y * x = (p : ℝ) * v + (r : ℝ) * u := mul_div_cancel₀ _ hne
      have hev : lEval (c :: d :: ds) x = (c : ℝ) + x * lEval (d :: ds) x := rfl
      rw [hpr, hev, ← hyx]
      ring

private lemma lEvalHom_pos {n : ℕ} {xs : List ℤ} {u v : ℝ}
    (hlen : xs.length = n + 1) (hpos : xs.all (· > 0) = true)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < lEvalHom n xs u v := by
  induction xs generalizing n with
  | nil => simp at hlen
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    have hc : (0 : ℝ) < c := Int.cast_pos.mpr hpos.1
    cases cs with
    | nil =>
      have hn0 : n = 0 := by simp at hlen; omega
      subst hn0; simp [lEvalHom, hc]
    | cons d ds =>
      have hlen' : (d :: ds).length = (n - 1) + 1 := by simp at hlen ⊢; omega
      have htail := ih hlen' hpos.2
      rw [lEvalHom]
      rcases hu.eq_or_lt with rfl | hu_pos
      · have hv_pos : 0 < v := by linarith
        rw [zero_mul, add_zero]; positivity
      · have h1 : 0 ≤ (c : ℝ) * v ^ n := by positivity
        have h2 : 0 < u * lEvalHom (n - 1) (d :: ds) u v := mul_pos hu_pos htail
        linarith

private lemma lEval_pos_Icc {xs : List ℤ} {p r q : ℤ} (hq : 0 < q) (hpr : p < r)
    (hxs : xs ≠ [])
    (hcert : ((lHomShift q p r xs).length == xs.length &&
      (lHomShift q p r xs).all (· > 0)) = true) :
    ∀ x ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / q), 0 < lEval xs x := by
  intro x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  have hqR : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have hprR : (p : ℝ) < r := Int.cast_lt.mpr hpr
  set u : ℝ := (q : ℝ) * x - p
  set v : ℝ := (r : ℝ) - (q : ℝ) * x
  have hu : 0 ≤ u := sub_nonneg.mpr (by
    have := (div_le_iff₀ hqR).mp hx.1; rwa [mul_comm] at this)
  have hv : 0 ≤ v := sub_nonneg.mpr (by
    have := (le_div_iff₀ hqR).mp hx.2; rwa [mul_comm])
  have huv : u + v = (r : ℝ) - p := by simp only [u, v]; ring
  have huv_pos : 0 < u + v := by linarith
  have hne : (q : ℝ) * (u + v) ≠ 0 := (mul_pos hqR huv_pos).ne'
  have hx_eq : ((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v)) = x := by
    rw [huv]; simp only [u, v]; field_simp [hqR.ne', (sub_pos.mpr hprR).ne']; ring
  have hid := lEvalHom_lHomShift (p := p) (r := r) hne xs hxs
  rw [hx_eq] at hid
  have hlen : (lHomShift q p r xs).length = (xs.length - 1) + 1 := by
    rw [hcert.1]; cases xs with
    | nil => exact (hxs rfl).elim
    | cons _ _ => simp
  have hpos := lEvalHom_pos hlen hcert.2 hu hv huv_pos
  rw [hid] at hpos
  exact (mul_pos_iff_of_pos_left (pow_pos (mul_pos hqR huv_pos) _)).mp hpos

private def table3JumpInts : List ℤ :=
  [32768000000000000000000, 0, -192430080000000000000000, -120669696000000000000000, 0,
   869899720320000000000000, 80515752192000000000000, 0, -1199123216231040000000000,
   99650426642208000000000, 0, 521598552227333280000000, -93001268438181504000000, 0,
   -90412821339384729600000, 28077419126879242200000, 0, 5530721805370175256000,
   -3687147870246783504000, 0, 0, 180439798900201967727]

private lemma lEval_table3JumpInts (a : ℝ) :
    lEval table3JumpInts a =
      4000000000000000000000000000 * jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
  rw [jumpFn_eq_factored, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
  simp only [table3JumpInts, lEval]; ring

private noncomputable def t3dJPos (a : ℝ) : ℝ :=
  let γ := benchmarkGamma; let ζ := benchmarkZeta; let F := benchmarkF; let b : ℝ := 2 / 5
  84000 * γ ^ 7 * ζ ^ 2 * a ^ 20 + 10200 * F ^ 2 * γ ^ 6 * a ^ 16 +
    358200 * γ ^ 5 * ζ ^ 2 * b ^ 2 * a ^ 14 + 9216 * F ^ 2 * γ ^ 4 * ζ ^ 2 * b * a ^ 11 +
    (396 * F ^ 4 * γ ^ 4 + 23826 * F ^ 2 * γ ^ 4 * b ^ 2) * a ^ 10 +
    29232 * γ ^ 3 * ζ ^ 2 * b ^ 4 * a ^ 8 + 288 * F ^ 4 * γ ^ 3 * b * a ^ 7 +
    3168 * γ ^ 2 * ζ ^ 2 * b ^ 5 * a ^ 5 +
    (45 * F ^ 4 * γ ^ 2 * b ^ 2 + 690 * F ^ 2 * γ ^ 2 * b ^ 4) * a ^ 4 +
    72 * F ^ 2 * γ * ζ ^ 2 * b ^ 4 * a ^ 2

private noncomputable def t3dJNeg (a : ℝ) : ℝ :=
  let γ := benchmarkGamma; let ζ := benchmarkZeta; let F := benchmarkF; let b : ℝ := 2 / 5
  288000 * γ ^ 6 * ζ ^ 2 * b * a ^ 17 + 7200 * F ^ 2 * γ ^ 5 * ζ ^ 2 * a ^ 14 +
    26880 * F ^ 2 * γ ^ 5 * b * a ^ 13 + 186144 * γ ^ 4 * ζ ^ 2 * b ^ 3 * a ^ 11 +
    648 * F ^ 2 * γ ^ 3 * ζ ^ 2 * b ^ 2 * a ^ 8 + 7824 * F ^ 2 * γ ^ 3 * b ^ 3 * a ^ 7 +
    1440 * F ^ 2 * γ ^ 2 * ζ ^ 2 * b ^ 3 * a ^ 5 + 456 * γ * ζ ^ 2 * b ^ 6 * a ^ 2 +
    12 * F ^ 2 * γ * b ^ 5 * a

private lemma deriv_jumpFn_table3 (a : ℝ) :
    deriv (fun x ↦ jumpFn x benchmarkGamma benchmarkZeta benchmarkF (2 / 5)) a =
      t3dJPos a - t3dJNeg a := by
  have hd : HasDerivAt (fun x ↦ jumpFn x benchmarkGamma benchmarkZeta benchmarkF (2 / 5))
      ((jumpPolyA0 benchmarkGamma benchmarkZeta benchmarkF (2 / 5)).derivative.eval a) a := by
    have : (fun x ↦ jumpFn x benchmarkGamma benchmarkZeta benchmarkF (2 / 5)) =
        fun x ↦ (jumpPolyA0 benchmarkGamma benchmarkZeta benchmarkF (2 / 5)).eval x :=
      funext fun x ↦ jumpFn_def x ..
    rw [this]; exact (jumpPolyA0 benchmarkGamma benchmarkZeta benchmarkF (2 / 5)).hasDerivAt a
  rw [hd.deriv, jumpPolyA0_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, Nat.cast_ofNat]
  rw [t3dJPos, t3dJNeg]; ring

private lemma t3dJ_mono {lo hi : ℝ} (hlo : 0 ≤ lo) :
    (∀ x ∈ Set.Icc lo hi, t3dJPos lo ≤ t3dJPos x ∧ t3dJPos x ≤ t3dJPos hi) ∧
      (∀ x ∈ Set.Icc lo hi, t3dJNeg lo ≤ t3dJNeg x ∧ t3dJNeg x ≤ t3dJNeg hi) := by
  have hγ : 0 ≤ benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hζ2 : 0 ≤ benchmarkZeta ^ 2 := sq_nonneg _
  have hF2 : 0 ≤ benchmarkF ^ 2 := sq_nonneg _
  have hF4 : 0 ≤ benchmarkF ^ 4 := by positivity
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩ <;>
    have hx0 : 0 ≤ x := hlo.trans hx.1 <;>
    first
    | (rw [t3dJPos, t3dJPos]; gcongr <;> first | exact hx.1 | exact hx.2)
    | (rw [t3dJNeg, t3dJNeg]; gcongr <;> first | exact hx.1 | exact hx.2)

private lemma jumpFn_table3_unique_in {lo hi r₁ r₂ : ℝ} (hlo : 0 ≤ lo) (hr₁ : r₁ ∈ Set.Icc lo hi)
    (hr₂ : r₂ ∈ Set.Icc lo hi) (h1 : jumpFn r₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0)
    (h2 : jumpFn r₂ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0)
    (hsep : t3dJPos lo > t3dJNeg hi ∨ t3dJNeg lo > t3dJPos hi) : r₁ = r₂ := by
  have hcont : Continuous fun x ↦ jumpFn x benchmarkGamma benchmarkZeta benchmarkF (2 / 5) := by
    simp_rw [jumpFn_eq_factored]; fun_prop
  rcases hsep with hp | hn
  · refine (strictMonoOn_of_deriv_pos (convex_Icc lo hi) hcont.continuousOn fun x hx ↦ ?_).injOn
      hr₁ hr₂ (h1.trans h2.symm)
    rw [deriv_jumpFn_table3]; rw [interior_Icc] at hx
    have hb := t3dJ_mono (hi := hi) hlo
    linarith [(hb.1 x ⟨hx.1.le, hx.2.le⟩).1, (hb.2 x ⟨hx.1.le, hx.2.le⟩).2]
  · refine (strictAntiOn_of_deriv_neg (convex_Icc lo hi) hcont.continuousOn fun x hx ↦ ?_).injOn
      hr₁ hr₂ (h1.trans h2.symm)
    rw [deriv_jumpFn_table3]; rw [interior_Icc] at hx
    have hb := t3dJ_mono (hi := hi) hlo
    linarith [(hb.1 x ⟨hx.1.le, hx.2.le⟩).2, (hb.2 x ⟨hx.1.le, hx.2.le⟩).1]

private lemma table3_lHom_pos {p r s : ℤ} (hpr : p < r)
    (hcert : ((lHomShift 10000 p r (table3JumpInts.map (· * s))).length ==
        (table3JumpInts.map (· * s)).length &&
      (lHomShift 10000 p r (table3JumpInts.map (· * s))).all (· > 0)) = true) :
    ∀ a ∈ Set.Icc ((p : ℝ) / 10000) ((r : ℝ) / 10000),
      jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := by
  intro a ha hz
  have hpos := lEval_pos_Icc (by decide) hpr (by simp [table3JumpInts]) hcert a ha
  have hmul : lEval (table3JumpInts.map (· * s)) a = (s : ℝ) * lEval table3JumpInts a := by
    clear hpos hcert ha hz; induction table3JumpInts with
    | nil => simp [lEval]
    | cons c cs ih => simp only [List.map_cons, lEval, Int.cast_mul, ih]; ring
  rw [hmul, lEval_table3JumpInts, hz, mul_zero, mul_zero] at hpos; linarith

private lemma table3_no_jump_1 : ∀ a ∈ Set.Icc (0 : ℝ) (4258 / 10000),
    jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  table3_lHom_pos (p := 0) (r := 4258) (s := 1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma table3_no_jump_2 : ∀ a ∈ Set.Icc (4260 / 10000 : ℝ) (7552 / 10000),
    jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  table3_lHom_pos (p := 4260) (r := 7552) (s := -1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma table3_no_jump_3 : ∀ a ∈ Set.Icc (7554 / 10000 : ℝ) (8466 / 10000),
    jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  table3_lHom_pos (p := 7554) (r := 8466) (s := 1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma table3_no_jump_4 : ∀ a ∈ Set.Icc (8467 / 10000 : ℝ) (15837 / 10000),
    jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  table3_lHom_pos (p := 8467) (r := 15837) (s := -1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma table3_no_jump_5 : ∀ a ∈ Set.Icc (15839 / 10000 : ℝ) (173 / 100),
    jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := fun a ha ↦
  table3_lHom_pos (p := 15839) (r := 17300) (s := 1) (by decide) (by decide) a
    ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma table3_no_jump_hi : ∀ a : ℝ, (173 / 100 : ℝ) ≤ a →
    jumpFn a benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ≠ 0 := by
  intro a ha hz
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have h1 : (2 / 5 : ℝ) ≤ benchmarkGamma * a ^ 3 := by
    rw [benchmarkGamma_def]
    have : (173 / 100 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
    linarith
  have ha1 : 1 ≤ a := by linarith
  have ha2 : a ≤ a ^ 2 := by nlinarith
  have h2 : 36 * benchmarkZeta ^ 2 * a ≤ 5 * benchmarkGamma * a ^ 3 + 2 / 5 := by
    rw [benchmarkGamma_def, benchmarkZeta_def]
    have : a ≤ a ^ 3 := by nlinarith
    linarith
  have hcore : 0 < 8 * benchmarkZeta ^ 2 * (5 * benchmarkGamma * a ^ 3 + 2 / 5) -
      144 * benchmarkZeta ^ 4 * a := by
    have hz2 : 0 < benchmarkZeta ^ 2 := by rw [benchmarkZeta_def]; norm_num
    have h5p : 0 < 5 * benchmarkGamma * a ^ 3 + 2 / 5 := by positivity
    nlinarith [show 144 * benchmarkZeta ^ 4 * a =
      4 * benchmarkZeta ^ 2 * (36 * benchmarkZeta ^ 2 * a) by ring]
  have hsq : 0 ≤ a * (benchmarkF ^ 2 * benchmarkGamma * a ^ 2 *
      (2 * benchmarkGamma * a ^ 3 + 2 / 5) - 12 * benchmarkZeta ^ 2 *
      (benchmarkGamma * a ^ 3 - 2 / 5) ^ 2 * (10 * benchmarkGamma * a ^ 3 - 2 / 5)) ^ 2 := by
    have : 0 ≤ a := by linarith
    positivity
  have ht1 : 0 ≤ (8 * benchmarkZeta ^ 2 * (5 * benchmarkGamma * a ^ 3 + 2 / 5) -
      144 * benchmarkZeta ^ 4 * a) * (benchmarkGamma * a ^ 3 - 2 / 5) ^ 4 *
      (10 * benchmarkGamma * a ^ 3 - 2 / 5) ^ 2 :=
    mul_nonneg (mul_nonneg hcore.le (by positivity)) (sq_nonneg _)
  have ht2 : 0 ≤ 6 * benchmarkF ^ 2 * benchmarkGamma * a ^ 2 *
      (benchmarkGamma * a ^ 3 - 2 / 5) ^ 3 * (10 * benchmarkGamma * a ^ 3 - 2 / 5) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity)
      (by nlinarith [sub_nonneg.mpr h1, sq_nonneg (benchmarkGamma * a ^ 3 - 2 / 5)])) (sq_nonneg _)
  have ht4 : 0 < 8 * benchmarkF ^ 4 * benchmarkGamma ^ 2 * a ^ 5 *
      (2 * benchmarkGamma * a ^ 3 + 2 / 5) ^ 2 := by
    have hF2 : 0 < benchmarkF ^ 4 := by rw [benchmarkF_def]; norm_num
    have hpa : 0 < a := by linarith
    positivity
  rw [jumpFn_eq_factored] at hz
  linarith only [ht1, ht2, ht4, hsq, hz]

/-- Exact completeness of the four Table 3 physical jump points at `F₀ = 2 / 5`: there exist
exactly four distinct positive jump amplitudes `A₀₁ < A₀₂ < A₀₃ < A₀₄` (matching Table 3 to within
`< 10⁻⁸`), every real `IsJumpPoint` has `A₀` equal to one of `{A₀₁, A₀₂, A₀₃, A₀₄}` and `|Ω|`
equal to the corresponding `Ωᵢ`, and every positive `IsPhysicalJumpPoint` (`Ω > 0`, `A₁ > 0`)
coincides with one of the four Table 3 triples `(Ωᵢ, A₀ᵢ, A₁ᵢ)`. -/
theorem benchmark_table3_exact_four_jumps :
    ∃ Ω₁ > 0, ∃ A₀₁ > 0, ∃ A₁₁ > 0, ∃ Ω₂ > 0, ∃ A₀₂ > 0, ∃ A₁₂ > 0,
      ∃ Ω₃ > 0, ∃ A₀₃ > 0, ∃ A₁₃ > 0, ∃ Ω₄ > 0, ∃ A₀₄ > 0, ∃ A₁₄ > 0,
        A₀₁ < A₀₂ ∧ A₀₂ < A₀₃ ∧ A₀₃ < A₀₄ ∧
        IsPhysicalJumpPoint Ω₁ A₀₁ A₁₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        IsPhysicalJumpPoint Ω₂ A₀₂ A₁₂ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        IsPhysicalJumpPoint Ω₃ A₀₃ A₁₃ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        IsPhysicalJumpPoint Ω₄ A₀₄ A₁₄ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) ∧
        |Ω₁ - 711882658 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₁ - 425889574 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₁ - 2806379023 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |Ω₂ - 643209846 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₂ - 755260872 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₂ - 2032001367 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |Ω₃ - 576122891 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₃ - 846633527 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₃ - 1882759746 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |Ω₄ - 690545624 / 10 ^ 9| < 1 / 10 ^ 8 ∧ |A₀₄ - 1583776750 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        |A₁₄ - 691474188 / 10 ^ 9| < 1 / 10 ^ 8 ∧
        (∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
          (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂) ∨
          (|Ω| = Ω₃ ∧ A₀ = A₀₃) ∨ (|Ω| = Ω₄ ∧ A₀ = A₀₄)) ∧
        (∀ Ω > 0, ∀ A₀ : ℝ, ∀ A₁ > 0,
          IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
            (Ω = Ω₁ ∧ A₀ = A₀₁ ∧ A₁ = A₁₁) ∨ (Ω = Ω₂ ∧ A₀ = A₀₂ ∧ A₁ = A₁₂) ∨
            (Ω = Ω₃ ∧ A₀ = A₀₃ ∧ A₁ = A₁₃) ∨ (Ω = Ω₄ ∧ A₀ = A₀₄ ∧ A₁ = A₁₄)) := by
  obtain ⟨hT1, hT2, hT3, hT4⟩ := benchmark_table3_four_jumps
  rcases hT4 with ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, hp₁, -, hω₁, ha₀₁, ha₁₁⟩
  rcases hT2 with ⟨Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, hp₂, -, hω₂, ha₀₂, ha₁₂⟩
  rcases hT1 with ⟨Ω₃, hΩ₃, A₀₃, hA₀₃, A₁₃, hA₁₃, hp₃, -, hω₃, ha₀₃, ha₁₃⟩
  rcases hT3 with ⟨Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄, hp₄, -, hω₄, ha₀₄, ha₁₄⟩
  have h1_mem : A₀₁ ∈ Set.Icc (4258 / 10000 : ℝ) (4260 / 10000) := by
    rw [Set.mem_Icc]; obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp ha₀₁; constructor <;> linarith
  have h2_mem : A₀₂ ∈ Set.Icc (7552 / 10000 : ℝ) (7554 / 10000) := by
    rw [Set.mem_Icc]; obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp ha₀₂; constructor <;> linarith
  have h3_mem : A₀₃ ∈ Set.Icc (8466 / 10000 : ℝ) (8467 / 10000) := by
    rw [Set.mem_Icc]; obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp ha₀₃; constructor <;> linarith
  have h4_mem : A₀₄ ∈ Set.Icc (15837 / 10000 : ℝ) (15839 / 10000) := by
    rw [Set.mem_Icc]; obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp ha₀₄; constructor <;> linarith
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hJ_of : ∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
      jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) = 0 := fun Ω A₀ hj ↦
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF (by norm_num)).mp hj).1
  have hall_jump : ∀ Ω A₀ : ℝ, IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
      (|Ω| = Ω₁ ∧ A₀ = A₀₁) ∨ (|Ω| = Ω₂ ∧ A₀ = A₀₂) ∨
      (|Ω| = Ω₃ ∧ A₀ = A₀₃) ∨ (|Ω| = Ω₄ ∧ A₀ = A₀₄) := by
    intro Ω A₀ hj
    have hA₀_pos : 0 < A₀ :=
      pos_of_steadyFn_eq_zero hγ hF (by norm_num) ((isJumpPoint_iff ..).mp hj).1
    have hJ0 := hJ_of Ω A₀ hj
    have hA₀_eq : A₀ = A₀₁ ∨ A₀ = A₀₂ ∨ A₀ = A₀₃ ∨ A₀ = A₀₄ := by
      by_cases c1 : A₀ ≤ 4258 / 10000
      · exact False.elim (table3_no_jump_1 A₀ ⟨hA₀_pos.le, c1⟩ hJ0)
      · by_cases c2 : A₀ ≤ 4260 / 10000
        · refine Or.inl (jumpFn_table3_unique_in (by norm_num) ⟨by linarith, c2⟩ h1_mem hJ0
            (hJ_of Ω₁ A₀₁ hp₁.isJumpPoint) (Or.inr ?_))
          rw [t3dJNeg, t3dJPos, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; norm_num
        · by_cases c3 : A₀ ≤ 7552 / 10000
          · exact False.elim (table3_no_jump_2 A₀ ⟨by linarith, c3⟩ hJ0)
          · by_cases c4 : A₀ ≤ 7554 / 10000
            · refine Or.inr (Or.inl (jumpFn_table3_unique_in (by norm_num) ⟨by linarith, c4⟩ h2_mem
                hJ0 (hJ_of Ω₂ A₀₂ hp₂.isJumpPoint) (Or.inl ?_)))
              rw [t3dJPos, t3dJNeg, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]; norm_num
            · by_cases c5 : A₀ ≤ 8466 / 10000
              · exact False.elim (table3_no_jump_3 A₀ ⟨by linarith, c5⟩ hJ0)
              · by_cases c6 : A₀ ≤ 8467 / 10000
                · refine Or.inr (Or.inr (Or.inl (jumpFn_table3_unique_in (by norm_num)
                    ⟨by linarith, c6⟩ h3_mem hJ0 (hJ_of Ω₃ A₀₃ hp₃.isJumpPoint) (Or.inr ?_))))
                  rw [t3dJNeg, t3dJPos, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
                  norm_num
                · by_cases c7 : A₀ ≤ 15837 / 10000
                  · exact False.elim (table3_no_jump_4 A₀ ⟨by linarith, c7⟩ hJ0)
                  · by_cases c8 : A₀ ≤ 15839 / 10000
                    · refine Or.inr (Or.inr (Or.inr (jumpFn_table3_unique_in (by norm_num)
                        ⟨by linarith, c8⟩ h4_mem hJ0 (hJ_of Ω₄ A₀₄ hp₄.isJumpPoint) (Or.inl ?_))))
                      rw [t3dJPos, t3dJNeg, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
                      norm_num
                    · by_cases c9 : A₀ ≤ 173 / 100
                      · exact False.elim (table3_no_jump_5 A₀ ⟨by linarith, c9⟩ hJ0)
                      · exact False.elim (table3_no_jump_hi A₀ (le_of_not_ge c9) hJ0)
    have hω_sq : ∀ {Ω' A₀' : ℝ}, 0 < Ω' →
        IsJumpPoint Ω' A₀' benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
        A₀ = A₀' → |Ω| = Ω' := fun {Ω' A₀'} hΩ' hp' hAeq ↦ by
      have hs1 := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF (by norm_num)).mp hj).2.2
      have hs2 := ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF (by norm_num)).mp hp').2.2
      rw [hAeq] at hs1
      have hsq : |Ω| ^ 2 = Ω' ^ 2 := by rw [sq_abs, hs1, ← hs2]
      exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp hsq).trans (abs_of_pos hΩ') |>
        fun h ↦ by rwa [abs_abs] at h
    rcases hA₀_eq with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hω_sq hΩ₁ hp₁.isJumpPoint rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hω_sq hΩ₂ hp₂.isJumpPoint rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hω_sq hΩ₃ hp₃.isJumpPoint rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hω_sq hΩ₄ hp₄.isJumpPoint rfl, rfl⟩))
  refine ⟨Ω₁, hΩ₁, A₀₁, hA₀₁, A₁₁, hA₁₁, Ω₂, hΩ₂, A₀₂, hA₀₂, A₁₂, hA₁₂, Ω₃, hΩ₃, A₀₃, hA₀₃,
    A₁₃, hA₁₃, Ω₄, hΩ₄, A₀₄, hA₀₄, A₁₄, hA₁₄,
    by linarith [h1_mem.2, h2_mem.1], by linarith [h2_mem.2, h3_mem.1],
    by linarith [h3_mem.2, h4_mem.1], hp₁, hp₂, hp₃, hp₄,
    hω₁, ha₀₁, ha₁₁, hω₂, ha₀₂, ha₁₂, hω₃, ha₀₃, ha₁₃, hω₄, ha₀₄, ha₁₄, hall_jump, ?_⟩
  intro Ω hΩ A₀ A₁ hA₁ hphys
  have hmatch : ∀ {Ω' A₀' A₁' : ℝ}, 0 < Ω' → 0 < A₁' →
      IsPhysicalJumpPoint Ω' A₀' A₁' benchmarkGamma benchmarkZeta benchmarkF (2 / 5) →
      (|Ω| = Ω' ∧ A₀ = A₀') → (Ω = Ω' ∧ A₀ = A₀' ∧ A₁ = A₁') := by
    rintro Ω' A₀' A₁' hΩ' hA₁' hp' ⟨hω, ha⟩
    subst ha
    have hω_eq : Ω = Ω' := by rwa [abs_of_pos hΩ] at hω
    have h1e1 := ((implicitSteadyState_iff ..).mp ((isPhysicalJumpPoint_iff ..).mp hphys).1).2
    have h1e2 := ((implicitSteadyState_iff ..).mp ((isPhysicalJumpPoint_iff ..).mp hp').1).2
    rw [eq1e_def] at h1e1 h1e2
    have hA0_pos :=
      pos_of_steadyFn_eq_zero hγ hF (by norm_num) ((isJumpPoint_iff ..).mp hphys.isJumpPoint).1
    have hsq : A₁ ^ 2 = A₁' ^ 2 := by
      have : (3 / 2) * benchmarkGamma * A₀ * (A₁ ^ 2 - A₁' ^ 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
    exact ⟨hω_eq, rfl, by rwa [sq_eq_sq_iff_abs_eq_abs, abs_of_pos hA₁, abs_of_pos hA₁'] at hsq⟩
  rcases hall_jump Ω A₀ hphys.isJumpPoint with h | h | h | h
  · exact Or.inl (hmatch hΩ₁ hA₁₁ hp₁ h)
  · exact Or.inr (Or.inl (hmatch hΩ₂ hA₁₂ hp₂ h))
  · exact Or.inr (Or.inr (Or.inl (hmatch hΩ₃ hA₁₃ hp₃ h)))
  · exact Or.inr (Or.inr (Or.inr (hmatch hΩ₄ hA₁₄ hp₄ h)))

end Papers.arxiv_2203_05017
