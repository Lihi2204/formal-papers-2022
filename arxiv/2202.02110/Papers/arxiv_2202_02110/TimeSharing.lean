module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2202_02110.GaussianFunctions

/-!
# Finite-Blocklength Time Sharing and Non-Convexity of the Achievable Rate Region

This module formalizes the finite-blocklength second-order time-sharing rate formulas, the
strict sub-convexity inequality (`main.tex:311–314`), and Theorem 3
(, `main.tex:292–294`), proving that time sharing between
second-order achievable rate pairs in the finite-blocklength regime yields a non-convex rate
region (illustrated on the symmetric GBC single-user corner rates $R_{1,0}$ and $R_{2,0}$ from
`main.tex:319–324`).

## Main declarations

- `fblSecondOrderRate`, `timeSharingRate`, `timeSharingRatePair`, `timeSharingAchievableRegion`.
- `timeSharingRate_eq_sqrt`, `timeSharingRate_le_convexComb`, `timeSharingRate_lt_convexComb`.
- `time_sharing_fbl` (`¬ Convex ℝ (timeSharingAchievableRegion ...)`).
- `singleUserCornerRate`, `time_sharing_fbl_singleUserCorners`,
  `time_sharing_nonvacuity_witness`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 5.2 (, , lines 283–334):
  `fblSecondOrderRate`, `timeSharingRate`, `timeSharingRatePair`, `timeSharingAchievableRegion`,
  `timeSharingRate_eq_sqrt`, `timeSharingRate_le_convexComb`, `time_sharing_fbl`,
  `singleUserCornerRate`, `time_sharing_fbl_singleUserCorners`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Finite-blocklength second-order time-sharing formulas -/

/-- Second-order finite-blocklength rate $R_{\mathrm{FO}} - R_{\mathrm{SO}} / \sqrt{n}$
(`main.tex:298`). -/
@[expose] def fblSecondOrderRate (R_FO R_SO n : ℝ) : ℝ :=
  R_FO - R_SO / Real.sqrt n

/-- Defining formula for `fblSecondOrderRate`. -/
theorem fblSecondOrderRate_def (R_FO R_SO n : ℝ) :
    fblSecondOrderRate R_FO R_SO n = R_FO - R_SO / Real.sqrt n := rfl

/-- Single-user rate achieved by time sharing with fraction `α ∈ [0, 1]` over sub-blocks of
lengths `α * n` and `(1 - α) * n` (`main.tex:307`). -/
@[expose] def timeSharingRate (Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n : ℝ) : ℝ :=
  α * Rtilde_FO + (1 - α) * Rhat_FO -
    α * Rtilde_SO / Real.sqrt (α * n) - (1 - α) * Rhat_SO / Real.sqrt ((1 - α) * n)

/-- Defining formula for `timeSharingRate`. -/
theorem timeSharingRate_def (Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n : ℝ) :
    timeSharingRate Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n =
      α * Rtilde_FO + (1 - α) * Rhat_FO -
        α * Rtilde_SO / Real.sqrt (α * n) - (1 - α) * Rhat_SO / Real.sqrt ((1 - α) * n) := rfl

/-- Two-user rate pair achieved by time sharing between
`Rtilde = ((R̃_FO,1, R̃_FO,2), (R̃_SO,1, R̃_SO,2))` and
`Rhat = ((R̂_FO,1, R̂_FO,2), (R̂_SO,1, R̂_SO,2))` with time-sharing parameter `α` and
blocklength `n` (`main.tex:307`). -/
@[expose] def timeSharingRatePair (Rtilde Rhat : (ℝ × ℝ) × (ℝ × ℝ)) (α n : ℝ) : ℝ × ℝ :=
  (timeSharingRate Rtilde.1.1 Rtilde.2.1 Rhat.1.1 Rhat.2.1 α n,
   timeSharingRate Rtilde.1.2 Rtilde.2.2 Rhat.1.2 Rhat.2.2 α n)

/-- Downward-closed two-user finite-blocklength rate region obtained by time sharing over
`α ∈ [0, 1]` (`main.tex:305–323`). -/
@[expose] def timeSharingAchievableRegion (Rtilde Rhat : (ℝ × ℝ) × (ℝ × ℝ)) (n : ℝ) :
    Set (ℝ × ℝ) :=
  {r | ∃ α ∈ Set.Icc (0 : ℝ) 1,
    r.1 ≤ (timeSharingRatePair Rtilde Rhat α n).1 ∧
    r.2 ≤ (timeSharingRatePair Rtilde Rhat α n).2}

/-! ### Algebraic simplification and sub-convexity inequalities (`main.tex:311–314`) -/

/-- Exact square-root simplification (`main.tex:311`): for `0 ≤ α ≤ 1` and `0 < n`,
$$R_{\mathrm{TS}}(\alpha, n) = \alpha \tilde{R}_{\mathrm{FO}} + \bar{\alpha}\hat{R}_{\mathrm{FO}}
- \frac{\sqrt{\alpha}\,\tilde{R}_{\mathrm{SO}}}{\sqrt{n}}
- \frac{\sqrt{\bar{\alpha}}\,\hat{R}_{\mathrm{SO}}}{\sqrt{n}}.$$ -/
theorem timeSharingRate_eq_sqrt (Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO : ℝ)
    {α n : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hn : 0 < n) :
    timeSharingRate Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n =
      α * Rtilde_FO + (1 - α) * Rhat_FO -
        Real.sqrt α * Rtilde_SO / Real.sqrt n -
        Real.sqrt (1 - α) * Rhat_SO / Real.sqrt n := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have h1 : α * Rtilde_SO / Real.sqrt (α * n) = Real.sqrt α * Rtilde_SO / Real.sqrt n := by
    rcases eq_or_lt_of_le hα₀ with rfl | hpos
    · simp
    · have hsa : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [Real.sqrt_mul hα₀, div_eq_div_iff (mul_ne_zero hsa hsn) hsn]
      calc α * Rtilde_SO * Real.sqrt n
          = (Real.sqrt α * Real.sqrt α) * Rtilde_SO * Real.sqrt n := by
              rw [Real.mul_self_sqrt hα₀]
        _ = Real.sqrt α * Rtilde_SO * (Real.sqrt α * Real.sqrt n) := by ring
  have h2 : (1 - α) * Rhat_SO / Real.sqrt ((1 - α) * n) =
      Real.sqrt (1 - α) * Rhat_SO / Real.sqrt n := by
    rcases eq_or_lt_of_le h1α with hzero | hpos
    · rw [← hzero]; simp
    · have hs1a : Real.sqrt (1 - α) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [Real.sqrt_mul h1α, div_eq_div_iff (mul_ne_zero hs1a hsn) hsn]
      calc (1 - α) * Rhat_SO * Real.sqrt n
          = (Real.sqrt (1 - α) * Real.sqrt (1 - α)) * Rhat_SO * Real.sqrt n := by
              rw [Real.mul_self_sqrt h1α]
        _ = Real.sqrt (1 - α) * Rhat_SO * (Real.sqrt (1 - α) * Real.sqrt n) := by ring
  rw [timeSharingRate_def, h1, h2]

/-- **Sub-convexity inequality (`main.tex:312–313`)**: for `α ∈ [0, 1]`, `n > 0`, and nonnegative
second-order coefficients `Rtilde_SO ≥ 0`, `Rhat_SO ≥ 0`, the time-sharing rate is bounded above
by the convex combination of the two endpoint rates. -/
theorem timeSharingRate_le_convexComb {Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n : ℝ}
    (hR₁ : 0 ≤ Rtilde_SO) (hR₂ : 0 ≤ Rhat_SO)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hn : 0 < n) :
    timeSharingRate Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n ≤
      α * fblSecondOrderRate Rtilde_FO Rtilde_SO n +
        (1 - α) * fblSecondOrderRate Rhat_FO Rhat_SO n := by
  rw [timeSharingRate_eq_sqrt _ _ _ _ hα₀ hα₁ hn, fblSecondOrderRate_def, fblSecondOrderRate_def]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  have ha_le : α ≤ Real.sqrt α := by
    calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα₀).symm
      _ ≤ 1 * Real.sqrt α := mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_one).mpr hα₁) (Real.sqrt_nonneg _)
      _ = Real.sqrt α := one_mul _
  have h1a_le : 1 - α ≤ Real.sqrt (1 - α) := by
    calc 1 - α = Real.sqrt (1 - α) * Real.sqrt (1 - α) := (Real.mul_self_sqrt h1α).symm
      _ ≤ 1 * Real.sqrt (1 - α) := mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_one).mpr (by linarith)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - α) := one_mul _
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have ht1 : α * Rtilde_SO / Real.sqrt n ≤ Real.sqrt α * Rtilde_SO / Real.sqrt n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le hR₁) hsn.le
  have ht2 : (1 - α) * Rhat_SO / Real.sqrt n ≤ Real.sqrt (1 - α) * Rhat_SO / Real.sqrt n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1a_le hR₂) hsn.le
  have hcomb : α * (Rtilde_FO - Rtilde_SO / Real.sqrt n) +
      (1 - α) * (Rhat_FO - Rhat_SO / Real.sqrt n) =
      α * Rtilde_FO + (1 - α) * Rhat_FO -
        α * Rtilde_SO / Real.sqrt n - (1 - α) * Rhat_SO / Real.sqrt n := by ring
  rw [hcomb]
  linarith

/-- Strict sub-convexity (`main.tex:312`) whenever `0 < α < 1` and at least one second-order
backoff is strictly positive. -/
theorem timeSharingRate_lt_convexComb {Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n : ℝ}
    (hR₁ : 0 ≤ Rtilde_SO) (hR₂ : 0 ≤ Rhat_SO) (hRpos : 0 < Rtilde_SO + Rhat_SO)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hn : 0 < n) :
    timeSharingRate Rtilde_FO Rtilde_SO Rhat_FO Rhat_SO α n <
      α * fblSecondOrderRate Rtilde_FO Rtilde_SO n +
        (1 - α) * fblSecondOrderRate Rhat_FO Rhat_SO n := by
  rw [timeSharingRate_eq_sqrt _ _ _ _ hα₀.le hα₁.le hn,
    fblSecondOrderRate_def, fblSecondOrderRate_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hsqrt_a_lt : Real.sqrt α < 1 := by
    nlinarith [Real.sq_sqrt hα₀.le, Real.sqrt_nonneg α]
  have ha_lt : α < Real.sqrt α := by
    calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα₀.le).symm
      _ < 1 * Real.sqrt α := mul_lt_mul_of_pos_right hsqrt_a_lt (Real.sqrt_pos.mpr hα₀)
      _ = Real.sqrt α := one_mul _
  have hsqrt_1a_lt : Real.sqrt (1 - α) < 1 := by
    nlinarith [Real.sq_sqrt h1α.le, Real.sqrt_nonneg (1 - α)]
  have h1a_lt : 1 - α < Real.sqrt (1 - α) := by
    calc 1 - α = Real.sqrt (1 - α) * Real.sqrt (1 - α) := (Real.mul_self_sqrt h1α.le).symm
      _ < 1 * Real.sqrt (1 - α) := mul_lt_mul_of_pos_right hsqrt_1a_lt (Real.sqrt_pos.mpr h1α)
      _ = Real.sqrt (1 - α) := one_mul _
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hcomb : α * (Rtilde_FO - Rtilde_SO / Real.sqrt n) +
      (1 - α) * (Rhat_FO - Rhat_SO / Real.sqrt n) =
      α * Rtilde_FO + (1 - α) * Rhat_FO -
        α * Rtilde_SO / Real.sqrt n - (1 - α) * Rhat_SO / Real.sqrt n := by ring
  rw [hcomb]
  rcases lt_or_eq_of_le hR₁ with hR₁_pos | rfl
  · have ht1 : α * Rtilde_SO / Real.sqrt n < Real.sqrt α * Rtilde_SO / Real.sqrt n :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ha_lt hR₁_pos) hsn
    have ht2 : (1 - α) * Rhat_SO / Real.sqrt n ≤ Real.sqrt (1 - α) * Rhat_SO / Real.sqrt n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1a_lt.le hR₂) hsn.le
    linarith
  · have hR₂_pos : 0 < Rhat_SO := by linarith
    have ht2 : (1 - α) * Rhat_SO / Real.sqrt n < Real.sqrt (1 - α) * Rhat_SO / Real.sqrt n :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1a_lt hR₂_pos) hsn
    simp only [mul_zero, zero_div]
    linarith

/-! ### Non-convexity of the finite-blocklength time-sharing region (`theorem:time_sharing_fbl`) -/

private lemma sqrt_add_sqrt_one_sub_gt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    1 < Real.sqrt α + Real.sqrt (1 - α) := by
  have hpos : 0 < Real.sqrt α + Real.sqrt (1 - α) := by positivity
  have hsq : 1 < (Real.sqrt α + Real.sqrt (1 - α)) ^ 2 := by
    calc (1 : ℝ) < 1 + 2 * (Real.sqrt α * Real.sqrt (1 - α)) := by
          have : 0 < Real.sqrt α * Real.sqrt (1 - α) :=
            mul_pos (Real.sqrt_pos.mpr hα₀) (Real.sqrt_pos.mpr (sub_pos.mpr hα₁))
          linarith
      _ = Real.sqrt α ^ 2 + Real.sqrt (1 - α) ^ 2 +
            2 * (Real.sqrt α * Real.sqrt (1 - α)) := by
          rw [Real.sq_sqrt hα₀.le, Real.sq_sqrt (sub_nonneg.mpr hα₁.le)]; ring
      _ = (Real.sqrt α + Real.sqrt (1 - α)) ^ 2 := by ring
  nlinarith

/-- **Theorem 3 (`theorem:time_sharing_fbl`, `main.tex:292–294`)**:
for any blocklength `n > 0` and any pair of single-user corner second-order operating points
`(R_FO - R_SO / √n, 0)` and `(0, R_FO - R_SO / √n)` with positive achievable rates
`0 < R_FO - R_SO / √n` and positive second-order backoff `0 < R_SO`, the finite-blocklength
time-sharing rate region is **not convex**. -/
theorem time_sharing_fbl {R_FO R_SO n : ℝ} (hR_SO : 0 < R_SO) (hn : 0 < n)
    (hR_pos : 0 < fblSecondOrderRate R_FO R_SO n) :
    ¬ Convex ℝ (timeSharingAchievableRegion ((R_FO, 0), (R_SO, 0)) ((0, R_FO), (0, R_SO)) n) := by
  intro hconv
  let Rtilde : (ℝ × ℝ) × (ℝ × ℝ) := ((R_FO, 0), (R_SO, 0))
  let Rhat : (ℝ × ℝ) × (ℝ × ℝ) := ((0, R_FO), (0, R_SO))
  let p₁ : ℝ × ℝ := (fblSecondOrderRate R_FO R_SO n, 0)
  let p₂ : ℝ × ℝ := (0, fblSecondOrderRate R_FO R_SO n)
  have hp₁ : p₁ ∈ timeSharingAchievableRegion Rtilde Rhat n := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · simp [p₁, timeSharingRatePair, Rtilde, Rhat, timeSharingRate_def, fblSecondOrderRate_def]
    · simp [p₁, timeSharingRatePair, Rtilde, Rhat, timeSharingRate_def]
  have hp₂ : p₂ ∈ timeSharingAchievableRegion Rtilde Rhat n := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp [p₂, timeSharingRatePair, Rtilde, Rhat, timeSharingRate_def]
    · simp [p₂, timeSharingRatePair, Rtilde, Rhat, timeSharingRate_def, fblSecondOrderRate_def]
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rcases hmid with ⟨α, ⟨hα₀, hα₁⟩, hle₁, hle₂⟩
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · simp [p₁, p₂, timeSharingRatePair, timeSharingRate_def] at hle₁
    linarith
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
  · simp [p₁, p₂, timeSharingRatePair, timeSharingRate_def] at hle₂
    linarith
  have heq₁ := timeSharingRate_eq_sqrt R_FO R_SO 0 0 hα_pos.le hα_lt.le hn
  have heq₂ := timeSharingRate_eq_sqrt 0 0 R_FO R_SO hα_pos.le hα_lt.le hn
  have hsum_le : (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n +
      (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n ≤
      R_FO - (Real.sqrt α + Real.sqrt (1 - α)) * R_SO / Real.sqrt n := by
    have h1 : (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n ≤
        α * R_FO - Real.sqrt α * R_SO / Real.sqrt n := by
      simpa [p₁, p₂, timeSharingRatePair, Rtilde, Rhat, heq₁] using hle₁
    have h2 : (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n ≤
        (1 - α) * R_FO - Real.sqrt (1 - α) * R_SO / Real.sqrt n := by
      simpa [p₁, p₂, timeSharingRatePair, Rtilde, Rhat, heq₂] using hle₂
    calc (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n +
          (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n
        ≤ (α * R_FO - Real.sqrt α * R_SO / Real.sqrt n) +
            ((1 - α) * R_FO - Real.sqrt (1 - α) * R_SO / Real.sqrt n) := add_le_add h1 h2
      _ = R_FO - (Real.sqrt α + Real.sqrt (1 - α)) * R_SO / Real.sqrt n := by ring
  have hsum_mid : (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n +
      (1 / 2 : ℝ) * fblSecondOrderRate R_FO R_SO n = R_FO - R_SO / Real.sqrt n := by
    rw [fblSecondOrderRate_def]; ring
  have hsqrt_gt := sqrt_add_sqrt_one_sub_gt_one hα_pos hα_lt
  have hpen : R_SO / Real.sqrt n < (Real.sqrt α + Real.sqrt (1 - α)) * R_SO / Real.sqrt n :=
    div_lt_div_of_pos_right (lt_mul_of_one_lt_left hR_SO hsqrt_gt) hsn
  linarith

/-- Single-user Gaussian second-order rate with i.i.d. Gaussian codebook (`main.tex:321`):
$R_{k,0}(\mathsf{P}, \varepsilon, n) = \mathsf{C}(\mathsf{P}) -
\sqrt{\frac{\mathsf{V}_{\mathrm{G}}(\mathsf{P})}{n}}\,Q^{-1}(\varepsilon)$. -/
@[expose] def singleUserCornerRate (P ε n : ℝ) : ℝ :=
  fblSecondOrderRate (gaussianCap P) (Real.sqrt (iidGaussianDisp P) * gaussianQInv ε) n

/-- Non-convexity of finite-blocklength time sharing between the two symmetric GBC single-user
corner points `(R_{1,0}, 0)` and `(0, R_{2,0})` for any `0 < P`, `0 < ε < 1 / 2`, and
sufficiently large blocklength `n` (`main.tex:319–324`). -/
theorem time_sharing_fbl_singleUserCorners {P ε n : ℝ} (hP : 0 < P)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hn : 0 < n)
    (hR_pos : 0 < singleUserCornerRate P ε n) :
    ¬ Convex ℝ (timeSharingAchievableRegion
      ((gaussianCap P, 0), (Real.sqrt (iidGaussianDisp P) * gaussianQInv ε, 0))
      ((0, gaussianCap P), (0, Real.sqrt (iidGaussianDisp P) * gaussianQInv ε)) n) :=
  time_sharing_fbl
    (mul_pos (Real.sqrt_pos.mpr (iidGaussianDisp_pos hP)) (gaussianQInv_pos hε₀ hε₁))
    hn hR_pos

/-- Joint non-vacuity witness for `time_sharing_fbl_singleUserCorners` (`main.tex:319–324`):
for `P = 10`, `ε = 1 / 4`, and `n = 100`, all hypotheses of `time_sharing_fbl_singleUserCorners`
hold simultaneously (`singleUserCornerRate 10 (1 / 4) 100 > 0`), yielding strict non-convexity. -/
theorem time_sharing_nonvacuity_witness :
    0 < singleUserCornerRate 10 (1 / 4) 100 ∧
      ¬ Convex ℝ (timeSharingAchievableRegion
        ((gaussianCap 10, 0), (Real.sqrt (iidGaussianDisp 10) * gaussianQInv (1 / 4), 0))
        ((0, gaussianCap 10), (0, Real.sqrt (iidGaussianDisp 10) * gaussianQInv (1 / 4))) 100) := by
  have hQ_le : gaussianQ 2 ≤ 1 / 4 := by
    have h1 := gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) ≤ 2)
    have hexp2 : Real.exp 2 > 4 := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h3
      linarith
    have hinv : Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 / 4 := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg]
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp2
    linarith
  have hQInv_le : gaussianQInv (1 / 4) ≤ 2 :=
    (gaussianQ_le_iff_gaussianQInv_le (by norm_num) (by norm_num) 2).mp hQ_le
  have hcap_gt : 3 / 2 < gaussianCap 10 := by
    rw [gaussianCap_def]
    have hlog : 3 < Real.logb 2 (1 + 10 : ℝ) := by
      have h8 : (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      rw [h8, Real.logb_lt_logb_iff one_lt_two (by positivity) (by positivity)]
      norm_num
    exact (show (3 / 2 : ℝ) = 3 / 2 by rfl) ▸ div_lt_div_of_pos_right hlog zero_lt_two
  have hlog_e_lt : Real.logb 2 (Real.exp 1) < 2 := by
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [lt_inv_comm₀ (by norm_num) hpos] at h1
      linarith
    have hexp_lt4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
      rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h4 : (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    calc Real.logb 2 (Real.exp 1)
        < Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
          (Real.logb_lt_logb_iff one_lt_two (Real.exp_pos 1) (by positivity)).mpr hexp_lt4
      _ = 2 := h4.symm
  have hdisp_lt : iidGaussianDisp 10 < 4 := by
    rw [iidGaussianDisp_def]
    have hnn : 0 ≤ Real.logb 2 (Real.exp 1) :=
      (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
    nlinarith
  have hsqrt_disp : Real.sqrt (iidGaussianDisp 10) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (iidGaussianDisp_nonneg (by norm_num)) (by linarith [hdisp_lt])
  have hR_pos : 0 < singleUserCornerRate 10 (1 / 4) 100 := by
    rw [singleUserCornerRate, fblSecondOrderRate_def]
    have hsqrt100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt100]
    have hprod_lt : Real.sqrt (iidGaussianDisp 10) * gaussianQInv (1 / 4) < 4 := by
      have h0 : 0 ≤ gaussianQInv (1 / 4) := (gaussianQInv_pos (by norm_num) (by norm_num)).le
      nlinarith [Real.sqrt_nonneg (iidGaussianDisp 10)]
    linarith
  exact ⟨hR_pos,
    time_sharing_fbl_singleUserCorners (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hR_pos⟩

end Papers.arxiv_2202_02110
