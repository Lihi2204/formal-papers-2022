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

public import Papers.arxiv_2203_05017.JumpProjection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Branch Physicality of the Jump Manifold

This module formalizes the global physicality property of Subsection 4.1.1 (, line 332)
of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold and border set*
(`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`).

We prove that under the small-damping condition `289 ζ^6 ≤ 2 γ F^2` (`γ > 0, ζ ≠ 0, F ≠ 0,
F₀ > 0`), every positive root `A₀ > 0` of `J(A₀; γ, ζ, F, F₀) = 0` yields a strictly positive
squared jump frequency `0 < jumpFreqSq A₀ γ F F₀`, and deduce that at the benchmark parameters
`(benchmarkGamma, benchmarkZeta, benchmarkF)` and any `F₀ > 0`, every positive root of `J` lifts
to a physical jump point `(Ω, A₀, A₁)` with `Ω > 0` and `A₁ > 0`.

## Main declarations

* `Papers.arxiv_2203_05017.jumpFreqSq_pos_of_small_damping`:
  global positivity `0 < jumpFreqSq A₀ γ F F₀` along `A₀ > 0` under `289 ζ^6 ≤ 2 γ F^2`.
* `Papers.arxiv_2203_05017.exists_physicalJumpPoint_of_benchmark_pos_root`:
  equivalence between positive roots of `jumpFn` and physical jump points at the benchmark
  parameters for any `F₀ > 0`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`, Subsec. 4.1.1,
  , line 332):
  `Papers.arxiv_2203_05017.jumpFreqSq_pos_of_small_damping`,
  `Papers.arxiv_2203_05017.exists_physicalJumpPoint_of_benchmark_pos_root`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Positive-Branch Physicality of the Jump Manifold (Subsection 4.1.1) -/

private lemma steadyFnX_and_deriv_eq_zero_of_jumpFn_eq_zero {A₀ γ ζ F F₀ : ℝ}
    (hden : jumpFreqDen A₀ γ F₀ ≠ 0) (hJ : jumpFn A₀ γ ζ F F₀ = 0) :
    steadyFnX (jumpFreqSq A₀ γ F F₀) A₀ γ ζ F F₀ = 0 ∧
      steadyFnDerivA0X (jumpFreqSq A₀ γ F F₀) A₀ γ ζ F F₀ = 0 := by
  set X := jumpFreqSq A₀ γ F F₀
  have hnum : jumpFreqNum A₀ γ F F₀ = jumpFreqDen A₀ γ F₀ * X := by
    have hx : X = jumpFreqNum A₀ γ F F₀ / jumpFreqDen A₀ γ F₀ := jumpFreqSq_def A₀ γ F F₀
    rw [hx, mul_div_cancel₀ _ hden]
  have hf_id :
      steadyFnX X A₀ γ ζ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2 =
        4 * A₀ ^ 3 * (γ * A₀ ^ 3 - F₀) * jumpFn A₀ γ ζ F F₀ := by
    have hpoly :
        ∀ N D : ℝ,
          ((γ * A₀ ^ 3 - F₀) *
              ((5 * γ * A₀ ^ 3 * D - 2 * A₀ * N + F₀ * D) ^ 2 + 16 * N * D * ζ ^ 2 * A₀ ^ 2) +
            6 * γ * F ^ 2 * A₀ ^ 3 * D ^ 2) =
          (γ * A₀ ^ 3 - F₀) * 4 * A₀ ^ 2 * N ^ 2 +
            (4 * A₀ * F₀ ^ 2 - 16 * A₀ ^ 2 * ζ ^ 2 * F₀ + 16 * A₀ ^ 4 * γ * F₀ +
              16 * A₀ ^ 5 * ζ ^ 2 * γ - 20 * A₀ ^ 7 * γ ^ 2) * N * D +
            (-F₀ ^ 3 - 9 * A₀ ^ 3 * γ * F₀ ^ 2 + 6 * A₀ ^ 3 * γ * F ^ 2 -
              15 * A₀ ^ 6 * γ ^ 2 * F₀ + 25 * A₀ ^ 9 * γ ^ 3) * D ^ 2 := by
      intro N D
      ring
    calc
      steadyFnX X A₀ γ ζ F F₀ * jumpFreqDen A₀ γ F₀ ^ 2
          = (γ * A₀ ^ 3 - F₀) *
              ((5 * γ * A₀ ^ 3 * jumpFreqDen A₀ γ F₀ -
                  2 * A₀ * (jumpFreqDen A₀ γ F₀ * X) + F₀ * jumpFreqDen A₀ γ F₀) ^ 2 +
                16 * (jumpFreqDen A₀ γ F₀ * X) * jumpFreqDen A₀ γ F₀ * ζ ^ 2 * A₀ ^ 2) +
              6 * γ * F ^ 2 * A₀ ^ 3 * jumpFreqDen A₀ γ F₀ ^ 2 := by
            rw [steadyFnX_def]
            ring
      _ = (γ * A₀ ^ 3 - F₀) *
              ((5 * γ * A₀ ^ 3 * jumpFreqDen A₀ γ F₀ -
                  2 * A₀ * jumpFreqNum A₀ γ F F₀ + F₀ * jumpFreqDen A₀ γ F₀) ^ 2 +
                16 * jumpFreqNum A₀ γ F F₀ * jumpFreqDen A₀ γ F₀ * ζ ^ 2 * A₀ ^ 2) +
              6 * γ * F ^ 2 * A₀ ^ 3 * jumpFreqDen A₀ γ F₀ ^ 2 := by rw [← hnum]
      _ = 4 * A₀ ^ 3 * (γ * A₀ ^ 3 - F₀) * jumpFn A₀ γ ζ F F₀ := by
            rw [hpoly, jumpFn_eq_factored, jumpFreqNum_def, jumpFreqDen_def]
            ring
  rw [hJ, mul_zero] at hf_id
  have hfX : steadyFnX X A₀ γ ζ F F₀ = 0 :=
    (mul_eq_zero.mp hf_id).resolve_right (pow_ne_zero 2 hden)
  have helim :
      4 * A₀ * (5 * γ * A₀ ^ 3 - 2 * F₀) * steadyFnX X A₀ γ ζ F F₀ -
          4 * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) * steadyFnDerivA0X X A₀ γ ζ F F₀ =
        8 * A₀ * (jumpFreqNum A₀ γ F F₀ - jumpFreqDen A₀ γ F₀ * X) := by
    rw [steadyFnX_def, steadyFnDerivA0X_def, jumpFreqNum_def, jumpFreqDen_def]
    ring
  rw [hfX, mul_zero, zero_sub, hnum, sub_self, mul_zero] at helim
  have hA0 : A₀ ≠ 0 := by
    intro h0
    rw [jumpFreqDen_def, h0] at hden
    exact hden (by ring)
  have hF0_1 : γ * A₀ ^ 3 - F₀ ≠ 0 := by
    intro h0
    have h1 : F₀ - γ * A₀ ^ 3 = 0 := by linarith
    rw [jumpFreqDen_def, h1] at hden
    exact hden (by ring)
  have hf2_ne : 4 * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA0)) hF0_1
  have hgX : steadyFnDerivA0X X A₀ γ ζ F F₀ = 0 := by
    have hprod : 4 * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) * steadyFnDerivA0X X A₀ γ ζ F F₀ = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hf2_ne
  exact ⟨hfX, hgX⟩

/-- Under the small-damping bound `289 ζ^6 ≤ 2 γ F^2` with `γ > 0`, `ζ ≠ 0`, `F ≠ 0`, and
`F₀ > 0`, every positive root `A₀ > 0` of the jump polynomial `jumpFn A₀ γ ζ F F₀ = 0` yields a
strictly positive squared jump frequency `0 < jumpFreqSq A₀ γ F F₀`. -/
theorem jumpFreqSq_pos_of_small_damping {A₀ γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hζ : ζ ≠ 0) (hF : F ≠ 0) (hF0 : 0 < F₀)
    (hdamp : 289 * ζ ^ 6 ≤ 2 * γ * F ^ 2) (hA0 : 0 < A₀)
    (hJ : jumpFn A₀ γ ζ F F₀ = 0) :
    0 < jumpFreqSq A₀ γ F F₀ := by
  have hden := jumpFreqDen_ne_zero_of_jumpFn_eq_zero hγ.ne' hζ hF hF0.ne' hJ
  have hne := jumpFreqSq_ne_zero_of_jumpFn_eq_zero hγ.ne' hζ hF hF0.ne' hJ
  obtain ⟨hfX, hgX⟩ := steadyFnX_and_deriv_eq_zero_of_jumpFn_eq_zero hden hJ
  by_contra! hle
  have hlt : jumpFreqSq A₀ γ F F₀ < 0 := lt_of_le_of_ne hle hne
  set Y := -jumpFreqSq A₀ γ F F₀
  have hY : 0 < Y := neg_pos.mpr hlt
  have hnegY : jumpFreqSq A₀ γ F F₀ = -Y := by ring
  rw [hnegY] at hfX hgX
  set W := 2 * A₀ * Y
  set u := γ * A₀ ^ 3
  have hW : 0 < W := by positivity
  have hu : 0 < u := by positivity
  have hzA : 0 < ζ ^ 2 * A₀ := by
    have : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
    positivity
  have hid_elim :
      A₀ * steadyFnDerivA0X (-Y) A₀ γ ζ F F₀ - 3 * steadyFnX (-Y) A₀ γ ζ F F₀ =
        (F₀ + 2 * u) * W ^ 2 +
          4 * (9 * u ^ 2 + (F₀ - u) ^ 2 - 2 * ζ ^ 2 * A₀ * (2 * u + F₀)) * W +
          3 * (F₀ + 5 * u) * ((F₀ - 5 / 2 * u) ^ 2 + 15 / 4 * u ^ 2) := by
    rw [steadyFnX_def, steadyFnDerivA0X_def]
    simp only [W, u]
    ring
  rw [hfX, hgX] at hid_elim
  have hW2_pos : 0 < (F₀ + 2 * u) * W ^ 2 := by positivity
  have hW0_pos : 0 < 3 * (F₀ + 5 * u) * ((F₀ - 5 / 2 * u) ^ 2 + 15 / 4 * u ^ 2) := by positivity
  have hlin_neg : (9 * u ^ 2 + (F₀ - u) ^ 2 - 2 * ζ ^ 2 * A₀ * (2 * u + F₀)) * W < 0 := by
    linarith
  have hquad_lt : 9 * u ^ 2 + (F₀ - u) ^ 2 < 2 * ζ ^ 2 * A₀ * (2 * u + F₀) := by
    by_contra! hge
    have hnn : 0 ≤ (9 * u ^ 2 + (F₀ - u) ^ 2 - 2 * ζ ^ 2 * A₀ * (2 * u + F₀)) * W :=
      mul_nonneg (sub_nonneg.mpr hge) hW.le
    linarith
  have hsq_u : 6 * ζ ^ 2 * A₀ * u ≤ 4 * u ^ 2 + 9 / 4 * ζ ^ 4 * A₀ ^ 2 := by
    have hnn := sq_nonneg (2 * u - 3 / 2 * ζ ^ 2 * A₀)
    linarith [show (2 * u - 3 / 2 * ζ ^ 2 * A₀) ^ 2 =
      4 * u ^ 2 - 6 * ζ ^ 2 * A₀ * u + 9 / 4 * ζ ^ 4 * A₀ ^ 2 by ring]
  have hsq_du : 2 * ζ ^ 2 * A₀ * (F₀ - u) ≤ 1 / 2 * (F₀ - u) ^ 2 + 2 * ζ ^ 4 * A₀ ^ 2 := by
    have hnn := sq_nonneg (F₀ - u - 2 * ζ ^ 2 * A₀)
    linarith [show (F₀ - u - 2 * ζ ^ 2 * A₀) ^ 2 =
      (F₀ - u) ^ 2 - 4 * ζ ^ 2 * A₀ * (F₀ - u) + 4 * ζ ^ 4 * A₀ ^ 2 by ring]
  have hcomb : 5 * u ^ 2 + 1 / 2 * (F₀ - u) ^ 2 < 17 / 4 * ζ ^ 4 * A₀ ^ 2 := by
    linarith [show 2 * ζ ^ 2 * A₀ * (2 * u + F₀) =
      6 * ζ ^ 2 * A₀ * u + 2 * ζ ^ 2 * A₀ * (F₀ - u) by ring]
  have hu_lt : u < ζ ^ 2 * A₀ := by
    have hu2 : u ^ 2 < (ζ ^ 2 * A₀) ^ 2 := by
      have h0 : 0 ≤ (F₀ - u) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (ζ ^ 2 * A₀) ^ 2 := sq_nonneg _
      linarith [show (ζ ^ 2 * A₀) ^ 2 = ζ ^ 4 * A₀ ^ 2 by ring]
    by_contra! hge
    have : (ζ ^ 2 * A₀) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hzA.le hge 2
    linarith
  have hdu_abs : |F₀ - u| < 3 * (ζ ^ 2 * A₀) := by
    have hdu2 : (F₀ - u) ^ 2 < (3 * (ζ ^ 2 * A₀)) ^ 2 := by
      have h0 : 0 ≤ u ^ 2 := sq_nonneg u
      have h1 : 0 ≤ ζ ^ 4 * A₀ ^ 2 := by positivity
      linarith [show (3 * (ζ ^ 2 * A₀)) ^ 2 = 9 * (ζ ^ 4 * A₀ ^ 2) by ring]
    exact abs_lt_of_sq_lt_sq' hdu2 (by positivity) |>.2 |> fun h2 ↦
      abs_lt.mpr ⟨(abs_lt_of_sq_lt_sq' hdu2 (by positivity)).1, h2⟩
  have hF0_lt : F₀ < 4 * (ζ ^ 2 * A₀) := by
    have := (abs_lt.mp hdu_abs).2
    linarith
  have hW_lt : W < 8 * (ζ ^ 2 * A₀) := by
    have hW_mul : W * ((F₀ + 2 * u) * W) < (8 * (ζ ^ 2 * A₀)) * ((F₀ + 2 * u) * W) := by
      have hnn : 0 ≤ 4 * (9 * u ^ 2 + (F₀ - u) ^ 2) * W := by positivity
      linarith [show (F₀ + 2 * u) * W ^ 2 = W * ((F₀ + 2 * u) * W) by ring,
        show 4 * (9 * u ^ 2 + (F₀ - u) ^ 2 - 2 * ζ ^ 2 * A₀ * (2 * u + F₀)) * W =
          4 * (9 * u ^ 2 + (F₀ - u) ^ 2) * W -
            (8 * (ζ ^ 2 * A₀)) * ((F₀ + 2 * u) * W) by ring]
    have hFW_pos : 0 < (F₀ + 2 * u) * W := by positivity
    exact lt_of_mul_lt_mul_right hW_mul hFW_pos.le
  have hsum_pos : 0 < 5 * u + W + F₀ := by positivity
  have hsum_lt : 5 * u + W + F₀ < 17 * (ζ ^ 2 * A₀) := by linarith
  have h8W_pos : 0 < 8 * W * ζ ^ 2 * A₀ := by positivity
  have h8W_lt : 8 * W * ζ ^ 2 * A₀ < 64 * (ζ ^ 2 * A₀) ^ 2 := by
    have := mul_lt_mul_of_pos_right hW_lt (show 0 < 8 * (ζ ^ 2 * A₀) by positivity)
    linarith [show 8 * W * ζ ^ 2 * A₀ = W * (8 * (ζ ^ 2 * A₀)) by ring,
      show 8 * (ζ ^ 2 * A₀) * (8 * (ζ ^ 2 * A₀)) = 64 * (ζ ^ 2 * A₀) ^ 2 by ring]
  have hsum_sq_lt : (5 * u + W + F₀) ^ 2 < 289 * (ζ ^ 2 * A₀) ^ 2 := by
    have hp := pow_lt_pow_left₀ hsum_lt hsum_pos.le (by norm_num : 2 ≠ 0)
    linarith [show (17 * (ζ ^ 2 * A₀)) ^ 2 = 289 * (ζ ^ 2 * A₀) ^ 2 by ring]
  have hinner_abs : |(5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀| < 289 * (ζ ^ 2 * A₀) ^ 2 := by
    rw [abs_lt]
    have h0 : 0 ≤ (5 * u + W + F₀) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (ζ ^ 2 * A₀) ^ 2 := sq_nonneg _
    constructor <;> linarith
  have hid_f :
      steadyFnX (-Y) A₀ γ ζ F F₀ =
        (u - F₀) * ((5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀) + 6 * γ * F ^ 2 * A₀ ^ 3 := by
    rw [steadyFnX_def]
    simp only [W, u]
    ring
  rw [hfX] at hid_f
  have hprod_eq :
      (F₀ - u) * ((5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀) = 6 * γ * F ^ 2 * A₀ ^ 3 := by
    linarith [show (u - F₀) * ((5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀) =
      -((F₀ - u) * ((5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀)) by ring]
  have h6_pos : 0 < 6 * γ * F ^ 2 * A₀ ^ 3 := by
    have : 0 < F ^ 2 := sq_pos_of_ne_zero hF
    positivity
  have habs_prod :
      6 * γ * F ^ 2 * A₀ ^ 3 =
        |F₀ - u| * |(5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀| := by
    rw [← abs_mul, hprod_eq, abs_of_pos h6_pos]
  have hprod_lt :
      |F₀ - u| * |(5 * u + W + F₀) ^ 2 - 8 * W * ζ ^ 2 * A₀| <
        (3 * (ζ ^ 2 * A₀)) * (289 * (ζ ^ 2 * A₀) ^ 2) :=
    mul_lt_mul'' hdu_abs hinner_abs (abs_nonneg _) (abs_nonneg _)
  have hcontra : 6 * γ * F ^ 2 * A₀ ^ 3 < 867 * ζ ^ 6 * A₀ ^ 3 := by
    linarith [show (3 * (ζ ^ 2 * A₀)) * (289 * (ζ ^ 2 * A₀) ^ 2) = 867 * ζ ^ 6 * A₀ ^ 3 by ring]
  have hA03_pos : 0 < A₀ ^ 3 := by positivity
  have hdamp3 : 867 * ζ ^ 6 * A₀ ^ 3 ≤ 6 * γ * F ^ 2 * A₀ ^ 3 := by
    have h3 : 867 * ζ ^ 6 ≤ 6 * γ * F ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right h3 hA03_pos.le
  linarith

/-- At the benchmark parameters `(benchmarkGamma, benchmarkZeta, benchmarkF)` and any `F₀ > 0`,
every positive root `A₀ > 0` of `jumpFn` lifts to a physical jump point `(Ω, A₀, A₁)` with
`Ω > 0` and `A₁ > 0`, and conversely every physical jump point has `A₀ > 0` and `jumpFn = 0`. -/
theorem exists_physicalJumpPoint_of_benchmark_pos_root {A₀ F₀ : ℝ} (hF0 : 0 < F₀) :
    (∃ Ω > 0, ∃ A₁ > 0,
        IsPhysicalJumpPoint Ω A₀ A₁ benchmarkGamma benchmarkZeta benchmarkF F₀) ↔
      0 < A₀ ∧ jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 := by
  have hγ : 0 < benchmarkGamma := by rw [benchmarkGamma_def]; norm_num
  have hζ : benchmarkZeta ≠ 0 := by rw [benchmarkZeta_def]; norm_num
  have hF : benchmarkF ≠ 0 := by rw [benchmarkF_def]; norm_num
  have hdamp : 289 * benchmarkZeta ^ 6 ≤ 2 * benchmarkGamma * benchmarkF ^ 2 := by
    rw [benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def]
    norm_num
  constructor
  · rintro ⟨Ω, -, A₁, -, hphys⟩
    have hj := hphys.isJumpPoint
    have hj' := hj
    rw [isJumpPoint_iff] at hj'
    exact ⟨pos_of_steadyFn_eq_zero hγ hF hF0 hj'.1,
      ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mp hj).1⟩
  · rintro ⟨hA0, hJ⟩
    have hden := jumpFreqDen_ne_zero_of_jumpFn_eq_zero hγ.ne' hζ hF hF0.ne' hJ
    have hsq_pos := jumpFreqSq_pos_of_small_damping hγ hζ hF hF0 hdamp hA0 hJ
    set Ω := √(jumpFreqSq A₀ benchmarkGamma benchmarkF F₀)
    have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr hsq_pos
    have hj : IsJumpPoint Ω A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ :=
      (isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mpr
        ⟨hJ, hden, Real.sq_sqrt hsq_pos.le⟩
    obtain ⟨A₁, hA1_pos, hphys⟩ :=
      (exists_pos_isPhysicalJumpPoint_iff_isJumpPoint hγ hF hF0).mpr hj
    exact ⟨Ω, hΩ_pos, A₁, hA1_pos, hphys⟩

end Papers.arxiv_2203_05017
