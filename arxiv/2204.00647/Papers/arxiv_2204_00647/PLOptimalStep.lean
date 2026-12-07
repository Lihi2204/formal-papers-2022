module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Abbaszadehpeivasti, Etienne de Klerk,
   Moslem Zamani, "Conditions for linear convergence of the gradient method for non-convex
   optimization", arXiv:2204.00647, https://arxiv.org/abs/2204.00647. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_00647.Defs
public import Papers.arxiv_2204_00647.PLConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Optimal Step Length for Gradient Descent under the PŁ Inequality

This module formalizes Proposition 1 and Corollary 1 in Section 2 of
`arXiv:2204.00647v1` under standard Lean axioms:

- Continuity of the piecewise worst-case contraction rate `plWorstCaseRate` across the two
  regime transitions $t = 1/L$ and $t = \mathrm{plThresholdStep}(\mu, L)$
  (`plBoundLeft_eq_plBoundMid`, `plBoundMid_eq_plBoundRight`).
- Uniqueness of the critical-point root of `plOptimalStepCubic` on
  $[1/L, \mathrm{plThresholdStep}(\mu, L)]$ (`plOptimalStepCubic_unique_root`,
  `plOptimalStep_eq_of_mem_Icc_of_root`, `pl_optimal_step_mem_Icc`).
- Global optimality of `plOptimalStep μ L μp` over $(0, 2/L)$ (`pl_optimal_step_minimizes`).
- Specialization to the convex setting $\mu = 0$ (`pl_optimal_step_convex`), recovering
  $\min\{\frac{2}{L + \sqrt{L\mu_p}}, \frac{3}{2L}\}$.

## Main declarations

- `Papers.arxiv_2204_00647.plBoundLeft_eq_plBoundMid`,
  `Papers.arxiv_2204_00647.plBoundMid_eq_plBoundRight`: boundary continuity of
  `plWorstCaseRate`.
- `Papers.arxiv_2204_00647.plOptimalStepCubic_unique_root`,
  `Papers.arxiv_2204_00647.plOptimalStep_eq_of_mem_Icc_of_root`,
  `Papers.arxiv_2204_00647.pl_optimal_step_mem_Icc`,
  `Papers.arxiv_2204_00647.pl_optimal_step_minimizes`: Proposition 1.
- `Papers.arxiv_2204_00647.pl_optimal_step_convex`: Corollary 1 (lines 472–475).

## Source correspondence

Formalizes Proposition 1 and Corollary 1 of `arXiv:2204.00647v1`
(`Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex`):
- Proposition 1 (, lines 427–437): `plOptimalStepCubic_unique_root`,
  `plOptimalStep_eq_of_mem_Icc_of_root`, `pl_optimal_step_mem_Icc`, `pl_optimal_step_minimizes`.
- Corollary 1 (lines 472–475): `pl_optimal_step_convex`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2204_00647

/-! ### Continuity Across Regime Transitions -/

/-- Continuity of `plWorstCaseRate` across the lower regime boundary $t = 1/L$:
`plBoundLeft μ L μp (1 / L) = plBoundMid μ L μp (1 / L)`. -/
theorem plBoundLeft_eq_plBoundMid {μ L μp : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) (hμpL : μp ≤ L) :
    plBoundLeft μ L μp (1 / L) = plBoundMid μ L μp (1 / L) := by
  have hLne : L ≠ 0 := hL.ne'
  have hLμ : 0 < L - μ := by linarith
  have hDne : L - μ + μp ≠ 0 := by linarith
  have hM_eq : (L + μ - μp) * (1 / L) - 2 = -(L - μ + μp) / L := by
    field_simp [hLne]
    ring
  rw [plBoundLeft_def, plBoundMid_def, hM_eq]
  have h1 : 1 - L * (1 / L) = 0 := by
    rw [mul_one_div_cancel hLne, sub_self]
  have h2 : 2 - L * (1 / L) = 1 := by
    rw [mul_one_div_cancel hLne]
    norm_num
  have hrad :
      (L - μ) * (μ - μp) * 1 * μp * (1 / L) + (L - μ) ^ 2 =
        ((L - μ) * (L - μp) / L) * (L - μ + μp) := by
    field_simp [hLne]
    ring
  rw [h1, h2, hrad]
  have hrad_nn : 0 ≤ ((L - μ) * (L - μp) / L) * (L - μ + μp) :=
    mul_nonneg (div_nonneg (mul_nonneg hLμ.le (by linarith)) hL.le) (by linarith)
  have hsq_rad :
      Real.sqrt (((L - μ) * (L - μp) / L) * (L - μ + μp)) ^ 2 =
        ((L - μ) * (L - μp) / L) * (L - μ + μp) :=
    Real.sq_sqrt hrad_nn
  have hleft :
      ((μp * 0 + Real.sqrt (((L - μ) * (L - μp) / L) * (L - μ + μp))) / (L - μ + μp)) ^ 2 =
        (L - μ) * (L - μp) / (L * (L - μ + μp)) := by
    have hzero : μp * 0 + Real.sqrt (((L - μ) * (L - μp) / L) * (L - μ + μp)) =
        Real.sqrt (((L - μ) * (L - μp) / L) * (L - μ + μp)) := by ring
    rw [hzero, div_pow, hsq_rad]
    field_simp [hLne, hDne]
  have hright :
      ((L * (1 / L) - 2) * (μ * (1 / L) - 2) * μp * (1 / L)) / (-(L - μ + μp) / L) + 1 =
        (L - μ) * (L - μp) / (L * (L - μ + μp)) := by
    field_simp [hLne, hDne]
    ring
  rw [hleft, hright]

private noncomputable def thresholdDiscr' (μ L : ℝ) : ℝ :=
  Real.sqrt (μ ^ 2 - L * μ + L ^ 2)

private lemma thresholdDiscr'_sq (μ L : ℝ) :
    thresholdDiscr' μ L ^ 2 = μ ^ 2 - L * μ + L ^ 2 := by
  refine Real.sq_sqrt ?_
  nlinarith [sq_nonneg (μ - L / 2), sq_nonneg L]

private lemma thresholdQuad_eq_zero {μ L : ℝ} (hL : 0 < L) (hμ : μ ≤ 0) :
    (L * plThresholdStep μ L - 2) * (μ * plThresholdStep μ L - 2) = 1 := by
  have hdisc_sq := thresholdDiscr'_sq μ L
  have hdisc_nn : 0 ≤ thresholdDiscr' μ L := Real.sqrt_nonneg _
  have hden : 0 < μ + L + thresholdDiscr' μ L := by
    rcases lt_or_eq_of_le hμ with hμ_neg | rfl
    · have hstrict : (μ + L) ^ 2 < thresholdDiscr' μ L ^ 2 := by
        nlinarith [mul_neg_of_neg_of_pos hμ_neg hL]
      have habs : |μ + L| < thresholdDiscr' μ L := by
        nlinarith [abs_mul_abs_self (μ + L)]
      linarith [neg_abs_le (μ + L)]
    · simp [thresholdDiscr', Real.sqrt_sq hL.le]
      linarith
  rw [plThresholdStep_def]
  change (L * (3 / (μ + L + thresholdDiscr' μ L)) - 2) *
      (μ * (3 / (μ + L + thresholdDiscr' μ L)) - 2) = 1
  have hdne : μ + L + thresholdDiscr' μ L ≠ 0 := hden.ne'
  field_simp [hdne]
  nlinarith [hdisc_sq]

/-- Continuity of `plWorstCaseRate` across the threshold step length
$t_{\mathrm{thresh}} = \mathrm{plThresholdStep}(\mu, L)$:
`plBoundMid μ L μp (plThresholdStep μ L) = plBoundRight L μp (plThresholdStep μ L)`. -/
theorem plBoundMid_eq_plBoundRight {μ L μp : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) :
    plBoundMid μ L μp (plThresholdStep μ L) = plBoundRight L μp (plThresholdStep μ L) := by
  set t := plThresholdStep μ L
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have ht0 : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hL) hthresh.1
  have ht2 : t < 2 / L := hthresh.2
  have hLt2 : L * t < 2 := by linarith [(lt_div_iff₀ hL).mp ht2]
  have hLt2_ne : L * t - 2 ≠ 0 := by linarith
  have hreg : (L * t - 2) * (μ * t - 2) = 1 := thresholdQuad_eq_zero hL hμ
  have hsq_rel : (L * t - 1) ^ 2 = ((L + μ) * t - 2) * (L * t - 2) := by nlinarith
  have hden_mid : (L + μ - μp) * t - 2 ≠ 0 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show μ - μp ≤ 0 by linarith) ht0.le]
  have hden_right_eq :
      ((L + μ) * t - 2) * (L * t - 2) + μp * t * (2 - L * t) =
        ((L + μ - μp) * t - 2) * (L * t - 2) := by ring
  rw [plBoundMid_def, plBoundRight_def]
  change ((L * t - 2) * (μ * t - 2) * μp * t) / ((L + μ - μp) * t - 2) + 1 =
    (L * t - 1) ^ 2 / ((L * t - 1) ^ 2 + μp * t * (2 - L * t))
  have hnum : (L * t - 2) * (μ * t - 2) * μp * t = μp * t := by
    calc (L * t - 2) * (μ * t - 2) * μp * t
        = ((L * t - 2) * (μ * t - 2)) * (μp * t) := by ring
      _ = 1 * (μp * t) := by rw [hreg]
      _ = μp * t := one_mul _
  have hden_right_ne : (L * t - 1) ^ 2 + μp * t * (2 - L * t) ≠ 0 := by
    rw [hsq_rel, hden_right_eq]
    exact mul_ne_zero hden_mid hLt2_ne
  rw [hnum]
  calc μp * t / ((L + μ - μp) * t - 2) + 1
      = (μp * t + ((L + μ - μp) * t - 2)) / ((L + μ - μp) * t - 2) :=
        div_add_one hden_mid
    _ = ((L + μ) * t - 2) / ((L + μ - μp) * t - 2) := by ring
    _ = (((L + μ) * t - 2) * (L * t - 2)) / (((L + μ - μp) * t - 2) * (L * t - 2)) :=
        (mul_div_mul_right _ _ hLt2_ne).symm
    _ = (L * t - 1) ^ 2 / ((L * t - 1) ^ 2 + μp * t * (2 - L * t)) := by
        rw [← hden_right_eq, ← hsq_rel]

/-! ### Monotonicity on Outer Regimes and Convexity on Middle Regime -/

private lemma plBoundLeft_ge_at_inv {μ L μp t : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) (ht1 : t ≤ 1 / L) :
    plBoundLeft μ L μp (1 / L) ≤ plBoundLeft μ L μp t := by
  have hLne : L ≠ 0 := hL.ne'
  have hLμ : 0 < L - μ := by linarith
  have hD : 0 < L - μ + μp := by linarith
  have htL : L * t ≤ 1 := by
    have := (le_div_iff₀ hL).mp ht1
    linarith
  have hprod_le : (2 - L * t) * t ≤ 1 / L := by
    have hdiff : 1 / L - (2 - L * t) * t = L * (t - 1 / L) ^ 2 := by
      field_simp [hLne]
      ring
    nlinarith [sq_nonneg (t - 1 / L)]
  have hrad_le :
      (L - μ) * (μ - μp) * (2 - L * (1 / L)) * μp * (1 / L) + (L - μ) ^ 2 ≤
        (L - μ) * (μ - μp) * (2 - L * t) * μp * t + (L - μ) ^ 2 := by
    have h1 : 2 - L * (1 / L) = 1 := by
      rw [mul_one_div_cancel hLne]
      norm_num
    rw [h1]
    have hcoeff_nonpos : (L - μ) * (μ - μp) * μp ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hLμ.le (by linarith)) hμp.le
    nlinarith
  have hsqrt_le := Real.sqrt_le_sqrt hrad_le
  have h10 : 1 - L * (1 / L) = 0 := by
    rw [mul_one_div_cancel hLne, sub_self]
  have hleft_nn :
      0 ≤ (μp * (1 - L * (1 / L)) +
        Real.sqrt ((L - μ) * (μ - μp) * (2 - L * (1 / L)) * μp * (1 / L) + (L - μ) ^ 2)) /
          (L - μ + μp) := by
    refine div_nonneg ?_ hD.le
    rw [h10]
    linarith [Real.sqrt_nonneg
      ((L - μ) * (μ - μp) * (2 - L * (1 / L)) * μp * (1 / L) + (L - μ) ^ 2)]
  have hnum_le :
      μp * (1 - L * (1 / L)) +
          Real.sqrt ((L - μ) * (μ - μp) * (2 - L * (1 / L)) * μp * (1 / L) + (L - μ) ^ 2) ≤
        μp * (1 - L * t) +
          Real.sqrt ((L - μ) * (μ - μp) * (2 - L * t) * μp * t + (L - μ) ^ 2) := by
    rw [h10]
    nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ 1 - L * t by linarith) hμp.le]
  rw [plBoundLeft_def, plBoundLeft_def]
  exact sq_le_sq₀ hleft_nn (le_trans hleft_nn (div_le_div_of_nonneg_right hnum_le hD.le))
    |>.mpr (div_le_div_of_nonneg_right hnum_le hD.le)

private lemma plBoundRight_ge_at_threshold {μ L μp t : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp)
    (ht1 : plThresholdStep μ L ≤ t) (ht2 : t < 2 / L) :
    plBoundRight L μp (plThresholdStep μ L) ≤ plBoundRight L μp t := by
  set t₀ := plThresholdStep μ L
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have ht₀_ge1 : 1 ≤ L * t₀ := by linarith [(div_le_iff₀ hL).mp hthresh.1]
  have ht₀_lt2 : L * t₀ < 2 := by linarith [(lt_div_iff₀ hL).mp hthresh.2]
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (one_div_pos.mpr hL) hthresh.1
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht1
  have ht_lt2 : L * t < 2 := by linarith [(lt_div_iff₀ hL).mp ht2]
  have ha_le : (L * t₀ - 1) ^ 2 ≤ (L * t - 1) ^ 2 := by
    nlinarith [show 0 ≤ L * t₀ - 1 by linarith, show L * t₀ - 1 ≤ L * t - 1 by nlinarith]
  have hb_le : μp * t * (2 - L * t) ≤ μp * t₀ * (2 - L * t₀) := by
    have hdiff : t₀ * (2 - L * t₀) - t * (2 - L * t) = (t - t₀) * (L * t + L * t₀ - 2) := by ring
    have hge : 0 ≤ (t - t₀) * (L * t + L * t₀ - 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hb_pos : 0 < μp * t * (2 - L * t) :=
    mul_pos (mul_pos hμp ht_pos) (by linarith)
  have hb₀_pos : 0 < μp * t₀ * (2 - L * t₀) :=
    mul_pos (mul_pos hμp ht₀_pos) (by linarith)
  rw [plBoundRight_def, plBoundRight_def]
  change (L * t₀ - 1) ^ 2 / ((L * t₀ - 1) ^ 2 + μp * t₀ * (2 - L * t₀)) ≤
    (L * t - 1) ^ 2 / ((L * t - 1) ^ 2 + μp * t * (2 - L * t))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (L * t₀ - 1), sq_nonneg (L * t - 1)]

private lemma plBoundMid_hasDerivAt {μ L μp t : ℝ} (hden : (L + μ - μp) * t - 2 ≠ 0) :
    HasDerivAt (plBoundMid μ L μp)
      (2 * μp * plOptimalStepCubic μ L μp t / ((L + μ - μp) * t - 2) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ L * s - 2) (L * 1) t :=
    ((hasDerivAt_id' t).const_mul L).sub_const 2
  have h2 : HasDerivAt (fun s : ℝ ↦ μ * s - 2) (μ * 1) t :=
    ((hasDerivAt_id' t).const_mul μ).sub_const 2
  have hnum :
      HasDerivAt (fun s : ℝ ↦ (L * s - 2) * (μ * s - 2) * μp * s)
        (((L * 1 * (μ * t - 2) + (L * t - 2) * (μ * 1)) * μp) * t +
          (L * t - 2) * (μ * t - 2) * μp * 1) t :=
    ((h1.mul h2).mul_const μp).mul (hasDerivAt_id' t)
  have hden_d : HasDerivAt (fun s : ℝ ↦ (L + μ - μp) * s - 2) ((L + μ - μp) * 1) t :=
    ((hasDerivAt_id' t).const_mul (L + μ - μp)).sub_const 2
  have hquot := (hnum.div hden_d hden).add_const 1
  have hfn :
      (fun x ↦ ((fun s ↦ (L * s - 2) * (μ * s - 2) * μp * s) /
        fun s ↦ (L + μ - μp) * s - 2) x + 1) = plBoundMid μ L μp := by
    ext s
    rw [plBoundMid_def]
    rfl
  rw [hfn] at hquot
  refine hquot.congr_deriv ?_
  rw [plOptimalStepCubic_def]
  field_simp [hden]
  ring

private lemma plBoundMid_deriv_hasDerivAt {μ L μp t : ℝ} (hden : (L + μ - μp) * t - 2 ≠ 0) :
    HasDerivAt (fun s ↦ 2 * μp * plOptimalStepCubic μ L μp s / ((L + μ - μp) * s - 2) ^ 2)
      (2 * μp * (L * μ * t * (((L + μ - μp) * t - 3) ^ 2 + 3) - 8 * μp) /
        ((L + μ - μp) * t - 2) ^ 3) t := by
  let B : ℝ := L + μ - μp
  let C : ℝ := L ^ 2 - μp * (L + μ) + 5 * L * μ + μ ^ 2
  have h3 : HasDerivAt (fun s : ℝ ↦ L * μ * B * s ^ 3) (L * μ * B * (3 * t ^ 2)) t := by
    simpa using ((hasDerivAt_pow 3 t).const_mul (L * μ * B))
  have h2 : HasDerivAt (fun s : ℝ ↦ C * s ^ 2) (C * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul C)
  have h1 : HasDerivAt (fun s : ℝ ↦ 4 * (L + μ) * s) (4 * (L + μ) * 1) t :=
    (hasDerivAt_id' t).const_mul (4 * (L + μ))
  have hcubic :
      HasDerivAt (plOptimalStepCubic μ L μp)
        (L * μ * B * (3 * t ^ 2) - C * (2 * t) + 4 * (L + μ) * 1) t := by
    have htot := ((h3.sub h2).add h1).sub_const 4
    convert htot using 1
    ext s
    simp [Pi.sub_apply, Pi.add_apply, plOptimalStepCubic_def, B, C]
  have hden_lin : HasDerivAt (fun s : ℝ ↦ B * s - 2) (B * 1) t :=
    ((hasDerivAt_id' t).const_mul B).sub_const 2
  have hden2 : HasDerivAt (fun s : ℝ ↦ (B * s - 2) ^ 2) (2 * (B * t - 2) ^ 1 * (B * 1)) t :=
    hden_lin.pow 2
  have hden2_ne : (B * t - 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hquot := (hcubic.const_mul (2 * μp)).div hden2 hden2_ne
  refine hquot.congr_deriv ?_
  rw [plOptimalStepCubic_def]
  dsimp only [B, C]
  have h3ne : ((L + μ - μp) * t - 2) ^ 3 ≠ 0 := pow_ne_zero 3 hden
  have h4ne : ((L + μ - μp) * t - 2) ^ 4 ≠ 0 := pow_ne_zero 4 hden
  field_simp [hden, h3ne, h4ne]
  ring

private lemma plBoundMid_denom_neg {μ L μp t : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) (ht0 : 0 < t) (ht2 : t < 2 / L) :
    (L + μ - μp) * t - 2 < 0 := by
  have htL : L * t < 2 := by linarith [(lt_div_iff₀ hL).mp ht2]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show μ - μp ≤ 0 by linarith) ht0.le]

private lemma plBoundMid_convexOn {μ L μp : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) :
    ConvexOn ℝ (Set.Icc (1 / L) (plThresholdStep μ L)) (plBoundMid μ L μp) := by
  set a := 1 / L
  set b := plThresholdStep μ L
  have hthresh := plThresholdStep_mem_Ico hL hμ
  let f' : ℝ → ℝ := fun t ↦ 2 * μp * plOptimalStepCubic μ L μp t / ((L + μ - μp) * t - 2) ^ 2
  let f'' : ℝ → ℝ := fun t ↦
    2 * μp * (L * μ * t * (((L + μ - μp) * t - 3) ^ 2 + 3) - 8 * μp) /
      ((L + μ - μp) * t - 2) ^ 3
  refine convexOn_of_deriv2_nonneg (convex_Icc a b) ?_ ?_ ?_ ?_
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hL) ht.1
    have ht2 : t < 2 / L := lt_of_le_of_lt ht.2 hthresh.2
    exact (plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp ht0 ht2).ne).continuousAt
      |>.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans (one_div_pos.mpr hL) ht.1
    have ht2 : t < 2 / L := lt_trans ht.2 hthresh.2
    exact (plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp ht0 ht2).ne).differentiableAt
      |>.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans (one_div_pos.mpr hL) ht.1
    have ht2 : t < 2 / L := lt_trans ht.2 hthresh.2
    have hden := plBoundMid_denom_neg hL hμ hμp ht0 ht2
    have heq : EqOn (deriv (plBoundMid μ L μp)) f' (interior (Set.Icc a b)) := by
      intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_trans (one_div_pos.mpr hL) hs.1
      have hs2 : s < 2 / L := lt_trans hs.2 hthresh.2
      exact (plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp hs0 hs2).ne).deriv
    have hd2 : HasDerivAt f' (f'' t) t := plBoundMid_deriv_hasDerivAt hden.ne
    exact (hd2.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_interior.mem_nhds
      (by rw [interior_Icc]; exact ht)))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans (one_div_pos.mpr hL) ht.1
    have ht2 : t < 2 / L := lt_trans ht.2 hthresh.2
    have hden := plBoundMid_denom_neg hL hμ hμp ht0 ht2
    have heq : EqOn (deriv (plBoundMid μ L μp)) f' (interior (Set.Icc a b)) := by
      intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_trans (one_div_pos.mpr hL) hs.1
      have hs2 : s < 2 / L := lt_trans hs.2 hthresh.2
      exact (plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp hs0 hs2).ne).deriv
    have hd2 : HasDerivAt f' (f'' t) t := plBoundMid_deriv_hasDerivAt hden.ne
    have hderiv2 : deriv (deriv (plBoundMid μ L μp)) t = f'' t :=
      (hd2.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_interior.mem_nhds
        (by rw [interior_Icc]; exact ht)))).deriv
    change 0 ≤ deriv (deriv (plBoundMid μ L μp)) t
    rw [hderiv2]
    dsimp only [f'']
    have hnum_neg : 2 * μp * (L * μ * t * (((L + μ - μp) * t - 3) ^ 2 + 3) - 8 * μp) < 0 := by
      have hLμt : L * μ * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hL.le hμ) ht0.le
      have h1 : L * μ * t * (((L + μ - μp) * t - 3) ^ 2 + 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hLμt (by positivity)
      nlinarith
    have hden3_neg : ((L + μ - μp) * t - 2) ^ 3 < 0 := Odd.pow_neg (by decide) hden
    exact div_nonneg_of_nonpos hnum_neg.le hden3_neg.le

private lemma plBoundMid_deriv_strictMonoOn {μ L μp : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) :
    StrictMonoOn (fun t ↦ 2 * μp * plOptimalStepCubic μ L μp t / ((L + μ - μp) * t - 2) ^ 2)
      (Set.Icc (1 / L) (plThresholdStep μ L)) := by
  set a := 1 / L
  set b := plThresholdStep μ L
  have hthresh := plThresholdStep_mem_Ico hL hμ
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hL) ht.1
    have ht2 : t < 2 / L := lt_of_le_of_lt ht.2 hthresh.2
    exact (plBoundMid_deriv_hasDerivAt (plBoundMid_denom_neg hL hμ hμp ht0 ht2).ne).continuousAt
      |>.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans (one_div_pos.mpr hL) ht.1
    have ht2 : t < 2 / L := lt_trans ht.2 hthresh.2
    have hden := plBoundMid_denom_neg hL hμ hμp ht0 ht2
    rw [(plBoundMid_deriv_hasDerivAt hden.ne).deriv]
    have hnum_neg : 2 * μp * (L * μ * t * (((L + μ - μp) * t - 3) ^ 2 + 3) - 8 * μp) < 0 := by
      have hLμt : L * μ * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hL.le hμ) ht0.le
      have h1 : L * μ * t * (((L + μ - μp) * t - 3) ^ 2 + 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hLμt (by positivity)
      nlinarith
    have hden3_neg : ((L + μ - μp) * t - 2) ^ 3 < 0 := Odd.pow_neg (by decide) hden
    exact div_pos_of_neg_of_neg hnum_neg hden3_neg

/-! ### Proposition 1 and Corollary 1: Global Optimality of `plOptimalStep` -/

/-- **Uniqueness of the root of `plOptimalStepCubic` on $[1/L, \mathrm{plThresholdStep}(\mu, L)]$:**
for $L > 0$, $\mu \le 0$, and $\mu_p > 0$, the cubic polynomial $r(t)$ has at most one root in
$[1/L, \mathrm{plThresholdStep}(\mu, L)]$. -/
theorem plOptimalStepCubic_unique_root {μ L μp t1 t2 : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp)
    (ht1 : t1 ∈ Set.Icc (1 / L) (plThresholdStep μ L))
    (ht2 : t2 ∈ Set.Icc (1 / L) (plThresholdStep μ L))
    (hr1 : plOptimalStepCubic μ L μp t1 = 0)
    (hr2 : plOptimalStepCubic μ L μp t2 = 0) :
    t1 = t2 := by
  have hmono := plBoundMid_deriv_strictMonoOn hL hμ hμp
  rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
  · have hstrict := hmono ht1 ht2 hlt
    simp [hr1, hr2] at hstrict
  · rfl
  · have hstrict := hmono ht2 ht1 hgt
    simp [hr1, hr2] at hstrict

/-- If $t^\star \in [1/L, \mathrm{plThresholdStep}(\mu, L)]$ is a root of `plOptimalStepCubic`,
then `plOptimalStep μ L μp = t^\star`. -/
theorem plOptimalStep_eq_of_mem_Icc_of_root {μ L μp tStar : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp)
    (ht : tStar ∈ Set.Icc (1 / L) (plThresholdStep μ L))
    (hr : plOptimalStepCubic μ L μp tStar = 0) :
    plOptimalStep μ L μp = tStar := by
  classical
  have hex : ∃ t ∈ Set.Icc (1 / L) (plThresholdStep μ L), plOptimalStepCubic μ L μp t = 0 :=
    ⟨tStar, ht, hr⟩
  rw [plOptimalStep_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact plOptimalStepCubic_unique_root hL hμ hμp (Classical.choose_spec hex).1 ht
    (Classical.choose_spec hex).2 hr

/-- **Optimal step length localization:** for $L > 0$ and $\mu \le 0$, the optimal step length
`plOptimalStep μ L μp` lies in $[1/L, \mathrm{plThresholdStep}(\mu, L)] \subseteq (0, 2/L)$. -/
theorem pl_optimal_step_mem_Icc {μ L μp : ℝ} (hL : 0 < L) (hμ : μ ≤ 0) :
    plOptimalStep μ L μp ∈ Set.Icc (1 / L) (plThresholdStep μ L) := by
  classical
  have hthresh := plThresholdStep_mem_Ico hL hμ
  rw [plOptimalStep_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · exact ⟨hthresh.1, le_rfl⟩

private lemma plBoundMid_isMinOn_of_root {μ L μp tStar : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp)
    (htStar : tStar ∈ Set.Icc (1 / L) (plThresholdStep μ L))
    (hr : plOptimalStepCubic μ L μp tStar = 0) :
    ∀ t ∈ Set.Icc (1 / L) (plThresholdStep μ L),
      plBoundMid μ L μp tStar ≤ plBoundMid μ L μp t := by
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have hconv := plBoundMid_convexOn hL hμ hμp
  have ht0 : 0 < tStar := lt_of_lt_of_le (one_div_pos.mpr hL) htStar.1
  have ht2 : tStar < 2 / L := lt_of_le_of_lt htStar.2 hthresh.2
  have hd := plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp ht0 ht2).ne
  have hderiv0 : deriv (plBoundMid μ L μp) tStar = 0 := by
    rw [hd.deriv, hr]
    ring
  intro t ht
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · have hslope := hconv.slope_le_deriv ht htStar hlt hd.differentiableAt
    rw [slope_def_field, hderiv0, div_le_iff₀ (sub_pos.mpr hlt)] at hslope
    linarith
  · exact le_rfl
  · have hslope := hconv.deriv_le_slope htStar ht hgt hd.differentiableAt
    rw [slope_def_field, hderiv0, le_div_iff₀ (sub_pos.mpr hgt)] at hslope
    linarith

private lemma plBoundMid_isMinOn_at_threshold_of_not_exists {μ L μp : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) (hμpL : μp ≤ L)
    (hno : ¬ ∃ t ∈ Set.Icc (1 / L) (plThresholdStep μ L), plOptimalStepCubic μ L μp t = 0) :
    ∀ t ∈ Set.Icc (1 / L) (plThresholdStep μ L),
      plBoundMid μ L μp (plThresholdStep μ L) ≤ plBoundMid μ L μp t := by
  set a := 1 / L
  set b := plThresholdStep μ L
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have hcubic_cont : Continuous (plOptimalStepCubic μ L μp) := by
    have hfn : plOptimalStepCubic μ L μp = fun t ↦
        L * μ * (L + μ - μp) * t ^ 3 -
          (L ^ 2 - μp * (L + μ) + 5 * L * μ + μ ^ 2) * t ^ 2 +
          4 * (L + μ) * t - 4 := by
      ext t
      exact plOptimalStepCubic_def μ L μp t
    rw [hfn]
    fun_prop
  have ha_nonpos : plOptimalStepCubic μ L μp a ≤ 0 := by
    dsimp only [a]
    rw [plOptimalStepCubic_def]
    have hLne : L ≠ 0 := hL.ne'
    have heq :
        L * μ * (L + μ - μp) * (1 / L) ^ 3 -
          (L ^ 2 - μp * (L + μ) + 5 * L * μ + μ ^ 2) * (1 / L) ^ 2 +
          4 * (L + μ) * (1 / L) - 4 = (μp - L) / L := by
      field_simp [hLne]
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  have hcubic_neg : ∀ t ∈ Set.Icc a b, plOptimalStepCubic μ L μp t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    obtain ⟨t0, ht0_mem, ht0_root⟩ :=
      intermediate_value_Icc ht.1 hcubic_cont.continuousOn ⟨ha_nonpos, hge⟩
    exact hno ⟨t0, ⟨ht0_mem.1, ht0_mem.2.trans ht.2⟩, ht0_root⟩
  have hanti : AntitoneOn (plBoundMid μ L μp) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hL) ht.1
      have ht2 : t < 2 / L := lt_of_le_of_lt ht.2 hthresh.2
      exact (plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp ht0 ht2).ne).continuousAt
        |>.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans (one_div_pos.mpr hL) ht.1
      have ht2 : t < 2 / L := lt_trans ht.2 hthresh.2
      exact (plBoundMid_hasDerivAt (plBoundMid_denom_neg hL hμ hμp ht0 ht2).ne).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans (one_div_pos.mpr hL) ht.1
      have ht2 : t < 2 / L := lt_trans ht.2 hthresh.2
      have hden := plBoundMid_denom_neg hL hμ hμp ht0 ht2
      rw [(plBoundMid_hasDerivAt hden.ne).deriv]
      have hneg := hcubic_neg t ⟨ht.1.le, ht.2.le⟩
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le)
        (sq_nonneg _)
  intro t ht
  exact hanti ht ⟨hthresh.1, le_rfl⟩ ht.2

/-- **Optimal step-length proposition:** for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with
$L > 0$, $\mu \le 0$, and $0 < \mu_p \le L$, $t^\star = \mathrm{plOptimalStep}(\mu, L, \mu_p)$
globally minimizes the worst-case contraction rate `plWorstCaseRate μ L μp` over $(0, 2/L)$. -/
theorem pl_optimal_step_minimizes {μ L μp : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (hμp : 0 < μp) (hμpL : μp ≤ L) :
    ∀ t ∈ Set.Ioo 0 (2 / L),
      plWorstCaseRate μ L μp (plOptimalStep μ L μp) ≤ plWorstCaseRate μ L μp t := by
  classical
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have hopt_mem := pl_optimal_step_mem_Icc (μp := μp) hL hμ
  have hopt_mid :
      ∀ s ∈ Set.Icc (1 / L) (plThresholdStep μ L),
        plBoundMid μ L μp (plOptimalStep μ L μp) ≤ plBoundMid μ L μp s := by
    rw [plOptimalStep_def]
    split_ifs with hex
    · exact plBoundMid_isMinOn_of_root hL hμ hμp (Classical.choose_spec hex).1
        (Classical.choose_spec hex).2
    · exact plBoundMid_isMinOn_at_threshold_of_not_exists hL hμ hμp hμpL hex
  have hopt_rate :
      plWorstCaseRate μ L μp (plOptimalStep μ L μp) =
        plBoundMid μ L μp (plOptimalStep μ L μp) :=
    plWorstCaseRate_of_mem_Icc hopt_mem.1 hopt_mem.2
  intro t ht
  rw [hopt_rate]
  by_cases hlt : t < 1 / L
  · rw [plWorstCaseRate_of_lt hlt]
    calc plBoundMid μ L μp (plOptimalStep μ L μp)
        ≤ plBoundMid μ L μp (1 / L) := hopt_mid (1 / L) ⟨le_rfl, hthresh.1⟩
      _ = plBoundLeft μ L μp (1 / L) := (plBoundLeft_eq_plBoundMid hL hμ hμp hμpL).symm
      _ ≤ plBoundLeft μ L μp t := plBoundLeft_ge_at_inv hL hμ hμp hlt.le
  push Not at hlt
  by_cases hle : t ≤ plThresholdStep μ L
  · rw [plWorstCaseRate_of_mem_Icc hlt hle]
    exact hopt_mid t ⟨hlt, hle⟩
  push Not at hle
  rw [plWorstCaseRate_of_gt hlt hle]
  calc plBoundMid μ L μp (plOptimalStep μ L μp)
      ≤ plBoundMid μ L μp (plThresholdStep μ L) :=
        hopt_mid (plThresholdStep μ L) ⟨hthresh.1, le_rfl⟩
    _ = plBoundRight L μp (plThresholdStep μ L) := plBoundMid_eq_plBoundRight hL hμ hμp
    _ ≤ plBoundRight L μp t := plBoundRight_ge_at_threshold hL hμ hμp hle.le ht.2

/-- **Convex optimal step-length corollary:** when $\mu = 0$ ($L$-smooth convex functions
satisfying the PŁ inequality with $0 < \mu_p \le L$), the optimal step length simplifies to
$\min\left\{\frac{2}{L + \sqrt{L\mu_p}}, \frac{3}{2L}\right\}$. -/
theorem pl_optimal_step_convex {L μp : ℝ} (hL : 0 < L) (hμp : 0 < μp) (hμpL : μp ≤ L) :
    plOptimalStep 0 L μp = min (2 / (L + Real.sqrt (L * μp))) (3 / (2 * L)) := by
  set s := Real.sqrt (L * μp)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hL hμp)
  have hs_sq : s ^ 2 = L * μp := Real.sq_sqrt (mul_pos hL hμp).le
  have hs_le_L : s ≤ L := by
    have hsq : s ^ 2 ≤ L ^ 2 := by nlinarith
    nlinarith
  set t0 := 2 / (L + s)
  have ht0_ge : 1 / L ≤ t0 := by
    dsimp only [t0]
    rw [div_le_div_iff₀ hL (by linarith)]
    linarith
  have hfactor : ∀ t : ℝ,
      plOptimalStepCubic 0 L μp t = (2 - (L + s) * t) * ((L - s) * t - 2) := by
    intro t
    rw [plOptimalStepCubic_def]
    nlinarith [hs_sq]
  have hr_t0 : plOptimalStepCubic 0 L μp t0 = 0 := by
    rw [hfactor]
    have h1 : 2 - (L + s) * t0 = 0 := by
      dsimp only [t0]
      have hne : L + s ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [h1, zero_mul]
  by_cases hle : t0 ≤ 3 / (2 * L)
  · have ht0_mem : t0 ∈ Set.Icc (1 / L) (plThresholdStep 0 L) := by
      rw [plThresholdStep_zero hL]
      exact ⟨ht0_ge, hle⟩
    rw [plOptimalStep_eq_of_mem_Icc_of_root hL le_rfl hμp ht0_mem hr_t0, min_eq_left hle]
  · push Not at hle
    have hno :
        ¬ ∃ t ∈ Set.Icc (1 / L) (plThresholdStep 0 L), plOptimalStepCubic 0 L μp t = 0 := by
      rintro ⟨t, ht, hr⟩
      rw [plThresholdStep_zero hL] at ht
      rw [hfactor, mul_eq_zero] at hr
      rcases hr with h1 | h2
      · have heq : t = t0 := by
          dsimp only [t0]
          have hne : L + s ≠ 0 := by linarith
          field_simp [hne]
          linarith
        linarith [ht.2]
      · have h32 : 3 / (2 * L) < 2 / L := by
          rw [div_lt_div_iff₀ (by linarith) hL]
          linarith
        have ht_lt : t < 2 / L := lt_of_le_of_lt ht.2 h32
        have hLt : L * t < 2 := by linarith [(lt_div_iff₀ hL).mp ht_lt]
        have ht_nn : 0 ≤ t := le_trans (one_div_nonneg.mpr hL.le) ht.1
        have hLs_le : L - s ≤ L := by linarith
        have hst : 0 ≤ s * t := mul_nonneg hs_pos.le ht_nn
        nlinarith
    rw [plOptimalStep_of_not_exists hno, plThresholdStep_zero hL, min_eq_right hle.le]

end Papers.arxiv_2204_00647

end
