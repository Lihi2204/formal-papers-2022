module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, R. Gallego
   Torrome, S. Gavasso, J. M. Isidro, "On the cosmological constant as a quantum operator",
   arXiv:2207.14611 (v1), https://arxiv.org/abs/2207.14611v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2207_14611.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Flat-Space Asymptotics and Small-Angle Taylor Reductions of FLRW Potentials

This module formalizes the small-$\chi$ Taylor approximations and the rigorous $R_0 \to \infty$
flat-space limits of the spherical and hyperbolic FLRW radial gravitational potentials from
*On the cosmological constant as a quantum operator* (`arXiv:2207.14611v1`), under standard Lean
axioms.

## Main declarations

* Small-angle bounds and Landau asymptotics near $0^+$:
  `Papers.arxiv_2207_14611.sin_div_lt_one`,
  `Papers.arxiv_2207_14611.one_sub_sq_div_le_sin_div`,
  `Papers.arxiv_2207_14611.cos_le_sin_div`,
  `Papers.arxiv_2207_14611.abs_mul_cot_sub_one_le`,
  `Papers.arxiv_2207_14611.mul_cot_sub_one_isBigO`,
  `Papers.arxiv_2207_14611.abs_log_sin_sub_log_le`,
  `Papers.arxiv_2207_14611.log_sin_sub_log_isBigO`,
  `Papers.arxiv_2207_14611.abs_mul_coth_sub_one_le`,
  `Papers.arxiv_2207_14611.mul_coth_sub_one_isBigO`,
  `Papers.arxiv_2207_14611.abs_log_sinh_sub_log_le`,
  `Papers.arxiv_2207_14611.log_sinh_sub_log_isBigO`.
* First-order Taylor reduction identities and linear-angle error bounds:
  `Papers.arxiv_2207_14611.spherical_firstOrder_taylor_reduction`,
  `Papers.arxiv_2207_14611.hyperbolic_firstOrder_taylor_reduction`,
  `Papers.arxiv_2207_14611.sphericalPotential_linearAngle_sub_flatPotential_eq`,
  `Papers.arxiv_2207_14611.abs_sphericalPotential_linearAngle_sub_flatPotential_le`,
  `Papers.arxiv_2207_14611.tendsto_sphericalPotential_linearAngle_atTop`,
  `Papers.arxiv_2207_14611.hyperbolicPotential_linearAngle_sub_flatPotential_eq`,
  `Papers.arxiv_2207_14611.abs_hyperbolicPotential_linearAngle_sub_flatPotential_le`,
  `Papers.arxiv_2207_14611.tendsto_hyperbolicPotential_linearAngle_atTop`.
* Exact coordinate-matched $R_0 \to \infty$ flat limits and explicit $O(R_0^{-2})$ bounds:
  `Papers.arxiv_2207_14611.sphericalPotential_sub_flatPotential_eq`,
  `Papers.arxiv_2207_14611.abs_sphericalPotential_sub_flatPotential_le`,
  `Papers.arxiv_2207_14611.sphericalPotential_sub_flatPotential_isBigO`,
  `Papers.arxiv_2207_14611.tendstoUniformlyOn_sphericalPotential_atTop`,
  `Papers.arxiv_2207_14611.tendsto_sphericalPotential_atTop`,
  `Papers.arxiv_2207_14611.hyperbolicPotential_sub_flatPotential_eq`,
  `Papers.arxiv_2207_14611.abs_hyperbolicPotential_sub_flatPotential_le`,
  `Papers.arxiv_2207_14611.hyperbolicPotential_sub_flatPotential_isBigO`,
  `Papers.arxiv_2207_14611.tendstoUniformlyOn_hyperbolicPotential_atTop`,
  `Papers.arxiv_2207_14611.tendsto_hyperbolicPotential_atTop`.

## Source correspondence

* `main.tex` (compiled lines 134--179):
  - Spherical $R_0 \to \infty$ first-order Taylor reduction to `flatPotential`:
    `spherical_firstOrder_taylor_reduction`, `abs_sphericalPotential_sub_flatPotential_le`,
    `tendsto_sphericalPotential_atTop`, `tendstoUniformlyOn_sphericalPotential_atTop`.
  - Hyperbolic $R_0 \to \infty$ first-order Taylor reduction to `flatPotential`:
    `hyperbolic_firstOrder_taylor_reduction`, `abs_hyperbolicPotential_sub_flatPotential_le`,
    `tendsto_hyperbolicPotential_atTop`, `tendstoUniformlyOn_hyperbolicPotential_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_14611

open Filter Asymptotics
open scoped Topology

/-! ### Elementary and Taylor Asymptotic Bounds near $0^+$ -/

section SmallAngleBounds

/-- For `0 < χ`, the sine ratio `Real.sin χ / χ` is strictly less than `1`. -/
theorem sin_div_lt_one {χ : ℝ} (hχ : 0 < χ) : Real.sin χ / χ < 1 :=
  (div_lt_one hχ).mpr (Real.sin_lt hχ)

/-- For `0 < χ`, `1 - χ ^ 2 / 6 ≤ Real.sin χ / χ`. -/
theorem one_sub_sq_div_le_sin_div {χ : ℝ} (hχ : 0 < χ) :
    1 - χ ^ 2 / 6 ≤ Real.sin χ / χ := by
  rw [le_div_iff₀ hχ]
  have h : χ - χ ^ 3 / 6 < Real.sin χ := Real.sin_gt_sub_cube hχ
  linarith [show (1 - χ ^ 2 / 6) * χ = χ - χ ^ 3 / 6 by ring]

private lemma mul_cos_lt_sin {χ : ℝ} (hχ₀ : 0 < χ) (hχπ : χ < Real.pi) :
    χ * Real.cos χ < Real.sin χ := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hcont : ContinuousOn g (Set.Icc 0 χ) := by fun_prop
  have hderiv : ∀ t ∈ interior (Set.Icc 0 χ), 0 < deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    have hgt : HasDerivAt g (t * Real.sin t) t := by
      convert (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
      ring
    rw [hgt.deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hχπ))
  have hmono : StrictMonoOn g (Set.Icc 0 χ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 χ) hcont hderiv
  have hg : g 0 < g χ :=
    hmono (Set.left_mem_Icc.mpr hχ₀.le) (Set.right_mem_Icc.mpr hχ₀.le) hχ₀
  simpa [g] using hg

/-- On `(0, π / 2]`, `Real.cos χ ≤ Real.sin χ / χ`. -/
theorem cos_le_sin_div {χ : ℝ} (hχ₀ : 0 < χ) (hχπ : χ ≤ Real.pi / 2) :
    Real.cos χ ≤ Real.sin χ / χ := by
  rw [le_div_iff₀ hχ₀, mul_comm]
  exact (mul_cos_lt_sin hχ₀ (hχπ.trans_lt (half_lt_self Real.pi_pos))).le

/-- On `(0, π / 4]`, `|χ * Real.cot χ - 1| ≤ (3 / 5) * χ ^ 2`. -/
theorem abs_mul_cot_sub_one_le {χ : ℝ} (hχ₀ : 0 < χ) (hχπ : χ ≤ Real.pi / 4) :
    |χ * Real.cot χ - 1| ≤ (3 / 5 : ℝ) * χ ^ 2 := by
  have hχ_le_one : χ ≤ 1 := hχπ.trans (by linarith [Real.pi_le_four])
  have hχ_lt_pi : χ < Real.pi := hχπ.trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin χ := Real.sin_pos_of_pos_of_lt_pi hχ₀ hχ_lt_pi
  have hmul_lt : χ * Real.cos χ < Real.sin χ := mul_cos_lt_sin hχ₀ hχ_lt_pi
  have hcot_lt : χ * Real.cot χ < 1 := by
    rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_lt_one hsin_pos]
    exact hmul_lt
  rw [abs_of_neg (sub_neg.mpr hcot_lt), neg_sub, Real.cot_eq_cos_div_sin, ← mul_div_assoc,
    one_sub_div hsin_pos.ne']
  have hnum : Real.sin χ - χ * Real.cos χ ≤ χ ^ 3 / 2 := by
    have h1 : Real.sin χ ≤ χ := Real.sin_le hχ₀.le
    have h2 : χ * (1 - χ ^ 2 / 2) ≤ χ * Real.cos χ :=
      mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos hχ₀.le
    linarith
  have hden : (5 / 6 : ℝ) * χ ≤ Real.sin χ := by
    have hsq : χ ^ 2 ≤ 1 := by nlinarith
    have hlb : 5 / 6 ≤ 1 - χ ^ 2 / 6 := by linarith
    exact (mul_le_mul_of_nonneg_right hlb hχ₀.le).trans
      ((le_div_iff₀ hχ₀).mp (one_sub_sq_div_le_sin_div hχ₀))
  have hdiv : (Real.sin χ - χ * Real.cos χ) / Real.sin χ ≤ (χ ^ 3 / 2) / ((5 / 6 : ℝ) * χ) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hdiv.trans_eq ?_
  field_simp [hχ₀.ne']
  ring

/-- Near `0⁺`, `χ * Real.cot χ - 1 = O(χ ^ 2)`. -/
theorem mul_cot_sub_one_isBigO :
    (fun χ : ℝ ↦ χ * Real.cot χ - 1) =O[𝓝[>] 0] fun χ ↦ χ ^ 2 := by
  refine IsBigO.of_bound (3 / 5 : ℝ) ?_
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos Real.pi_pos four_pos)))
  filter_upwards [hmem] with χ hχ
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg χ)] using
    abs_mul_cot_sub_one_le hχ.1 hχ.2.le

/-- On `(0, π / 4]`, `|Real.log (Real.sin χ) - Real.log χ| ≤ (1 / 5) * χ ^ 2`. -/
theorem abs_log_sin_sub_log_le {χ : ℝ} (hχ₀ : 0 < χ) (hχπ : χ ≤ Real.pi / 4) :
    |Real.log (Real.sin χ) - Real.log χ| ≤ (1 / 5 : ℝ) * χ ^ 2 := by
  have hχ_le_one : χ ≤ 1 := hχπ.trans (by linarith [Real.pi_le_four])
  have hχ_lt_pi : χ < Real.pi := hχπ.trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin χ := Real.sin_pos_of_pos_of_lt_pi hχ₀ hχ_lt_pi
  let y : ℝ := Real.sin χ / χ
  have hy_pos : 0 < y := div_pos hsin_pos hχ₀
  have hy_lt : y < 1 := sin_div_lt_one hχ₀
  have hy_lb : 5 / 6 ≤ y := by
    have hsq : χ ^ 2 ≤ 1 := by nlinarith
    exact (by linarith : (5 / 6 : ℝ) ≤ 1 - χ ^ 2 / 6).trans (one_sub_sq_div_le_sin_div hχ₀)
  have h1_sub_y : 1 - y ≤ χ ^ 2 / 6 := by
    linarith [one_sub_sq_div_le_sin_div hχ₀]
  rw [← Real.log_div hsin_pos.ne' hχ₀.ne', abs_of_neg (Real.log_neg hy_pos hy_lt)]
  have hlog : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos hy_pos
  have hneg_log : -Real.log y ≤ (1 - y) / y := by
    have hinv : y⁻¹ - 1 = (1 - y) / y := by field_simp [hy_pos.ne']
    linarith
  have hdiv : (1 - y) / y ≤ (χ ^ 2 / 6) / (5 / 6 : ℝ) :=
    div_le_div₀ (by positivity) h1_sub_y (by norm_num) hy_lb
  refine hneg_log.trans (hdiv.trans_eq ?_)
  ring

/-- Near `0⁺`, `Real.log (Real.sin χ) - Real.log χ = O(χ ^ 2)`. -/
theorem log_sin_sub_log_isBigO :
    (fun χ : ℝ ↦ Real.log (Real.sin χ) - Real.log χ) =O[𝓝[>] 0] fun χ ↦ χ ^ 2 := by
  refine IsBigO.of_bound (1 / 5 : ℝ) ?_
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos Real.pi_pos four_pos)))
  filter_upwards [hmem] with χ hχ
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg χ)] using
    abs_log_sin_sub_log_le hχ.1 hχ.2.le

private lemma cosh_sub_one_eq_two_mul_sinh_half_sq (x : ℝ) :
    Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [h1, h2, h3]

private lemma cosh_sub_one_le_on_unit {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ ≤ 1) :
    Real.cosh χ - 1 ≤ (3 / 5 : ℝ) * χ ^ 2 := by
  rw [cosh_sub_one_eq_two_mul_sinh_half_sq]
  have hy₀ : 0 ≤ χ / 2 := by linarith
  have hy₁ : χ / 2 ≤ 1 / 2 := by linarith
  have hsinh : Real.sinh (χ / 2) ≤ (χ / 2) * Real.exp ((χ / 2) ^ 2 / 6) :=
    Real.sinh_le_mul_exp_sq_div_six hy₀
  have hsq : (χ / 2) ^ 2 / 6 ≤ 1 / 24 := by nlinarith
  have hexp_inv : (23 / 24 : ℝ) ≤ Real.exp (-((χ / 2) ^ 2 / 6)) := by
    have hadd := Real.add_one_le_exp (-((χ / 2) ^ 2 / 6))
    linarith
  have hexp : Real.exp ((χ / 2) ^ 2 / 6) ≤ 24 / 23 := by
    rw [Real.exp_neg] at hexp_inv
    have hpos : 0 < Real.exp ((χ / 2) ^ 2 / 6) := Real.exp_pos _
    rw [inv_eq_one_div, le_div_iff₀ hpos] at hexp_inv
    linarith
  have hsinh_bd : Real.sinh (χ / 2) ≤ (χ / 2) * (24 / 23 : ℝ) :=
    hsinh.trans (mul_le_mul_of_nonneg_left hexp hy₀)
  have hsq_bd : Real.sinh (χ / 2) ^ 2 ≤ ((χ / 2) * (24 / 23 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hy₀) hsinh_bd 2
  nlinarith

/-- For `0 < χ`, `0 < χ * Real.coth χ - 1` and `χ * Real.coth χ - 1 ≤ Real.cosh χ - 1`. -/
theorem mul_coth_sub_one_le_cosh_sub_one {χ : ℝ} (hχ₀ : 0 < χ) :
    0 < χ * Real.coth χ - 1 ∧ χ * Real.coth χ - 1 ≤ Real.cosh χ - 1 := by
  have hmc : 1 < χ * Real.coth χ := by
    rw [← Real.mulCoth_of_ne_zero hχ₀.ne']
    exact Real.one_lt_mulCoth_of_ne_zero hχ₀.ne'
  refine ⟨sub_pos.mpr hmc, ?_⟩
  have hsh_pos : 0 < Real.sinh χ := Real.sinh_pos_iff.mpr hχ₀
  have hle_sh : χ ≤ Real.sinh χ := Real.self_le_sinh_iff.mpr hχ₀.le
  have hdiv : χ / Real.sinh χ ≤ 1 := (div_le_one hsh_pos).mpr hle_sh
  have hcosh_pos : 0 < Real.cosh χ := Real.cosh_pos χ
  have hmul : (χ / Real.sinh χ) * Real.cosh χ ≤ 1 * Real.cosh χ :=
    mul_le_mul_of_nonneg_right hdiv hcosh_pos.le
  rw [Real.coth_def]
  linarith [show χ * (Real.cosh χ / Real.sinh χ) = (χ / Real.sinh χ) * Real.cosh χ by ring]

/-- On `(0, 1]`, `|χ * Real.coth χ - 1| ≤ (3 / 5) * χ ^ 2`. -/
theorem abs_mul_coth_sub_one_le {χ : ℝ} (hχ₀ : 0 < χ) (hχ₁ : χ ≤ 1) :
    |χ * Real.coth χ - 1| ≤ (3 / 5 : ℝ) * χ ^ 2 := by
  obtain ⟨hpos, hle⟩ := mul_coth_sub_one_le_cosh_sub_one hχ₀
  rw [abs_of_pos hpos]
  exact hle.trans (cosh_sub_one_le_on_unit hχ₀.le hχ₁)

/-- Near `0⁺`, `χ * Real.coth χ - 1 = O(χ ^ 2)`. -/
theorem mul_coth_sub_one_isBigO :
    (fun χ : ℝ ↦ χ * Real.coth χ - 1) =O[𝓝[>] 0] fun χ ↦ χ ^ 2 := by
  refine IsBigO.of_bound (3 / 5 : ℝ) ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hmem] with χ hχ
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg χ)] using
    abs_mul_coth_sub_one_le hχ.1 hχ.2.le

/-- For all `0 < χ`, `|Real.log (Real.sinh χ) - Real.log χ| ≤ χ ^ 2 / 6`. -/
theorem abs_log_sinh_sub_log_le {χ : ℝ} (hχ₀ : 0 < χ) :
    |Real.log (Real.sinh χ) - Real.log χ| ≤ χ ^ 2 / 6 := by
  have hsh_pos : 0 < Real.sinh χ := Real.sinh_pos_iff.mpr hχ₀
  have hle_sh : χ ≤ Real.sinh χ := Real.self_le_sinh_iff.mpr hχ₀.le
  have hy_ge : 1 ≤ Real.sinh χ / χ := (one_le_div hχ₀).mpr hle_sh
  have hy_pos : 0 < Real.sinh χ / χ := div_pos hsh_pos hχ₀
  have hy_ub : Real.sinh χ / χ ≤ Real.exp (χ ^ 2 / 6) :=
    (div_le_iff₀ hχ₀).mpr (by
      simpa [mul_comm] using Real.sinh_le_mul_exp_sq_div_six hχ₀.le)
  rw [← Real.log_div hsh_pos.ne' hχ₀.ne', abs_of_nonneg (Real.log_nonneg hy_ge)]
  exact (Real.log_le_log hy_pos hy_ub).trans_eq (Real.log_exp _)

/-- Near `0⁺`, `Real.log (Real.sinh χ) - Real.log χ = O(χ ^ 2)`. -/
theorem log_sinh_sub_log_isBigO :
    (fun χ : ℝ ↦ Real.log (Real.sinh χ) - Real.log χ) =O[𝓝[>] 0] fun χ ↦ χ ^ 2 := by
  refine IsBigO.of_bound (1 / 6 : ℝ) ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hmem] with χ hχ
  have h := abs_log_sinh_sub_log_le hχ
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg χ), div_eq_inv_mul] using h

end SmallAngleBounds

/-! ### First-Order Taylor Reduction Identities and Linear-Angle Limits -/

section FirstOrderTaylorReduction

private lemma matched_log_combine {r₁ r R₀ : ℝ}
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    Real.log (r / R₀) + Real.log (R₀ / r₁) = Real.log (r / r₁) := by
  rw [← Real.log_mul (div_pos hr hR₀).ne' (div_pos hR₀ hr₁).ne']
  congr 1
  field_simp [hR₀.ne', hr₁.ne']

/-- Literal first-order Taylor reduction of the spherical FLRW potential: substituting
$\chi = r / R_0$, $\sin \chi \mapsto \chi$, $\cos \chi \mapsto 1$, $\cot \chi \mapsto \chi^{-1}$,
$\chi_1^+ = r_2 / R_0$, and $\chi_2^+ = C_0 (1 + \ln(R_0 / r_1))$ reduces $U_+(\chi)$ exactly
to the flat FLRW potential $U_0(r)$. -/
theorem spherical_firstOrder_taylor_reduction (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    C₀ * (Real.log (r / R₀) - 1) + (r₂ / R₀) * (R₀ / r) +
        C₀ * (1 + Real.log (R₀ / r₁)) =
      flatPotential C₀ r₁ r₂ r := by
  rw [flatPotential_apply]
  have hlog := matched_log_combine hr₁ hr hR₀
  have hfrac : (r₂ / R₀) * (R₀ / r) = r₂ / r := by field_simp [hR₀.ne', hr.ne']
  linear_combination C₀ * hlog + hfrac

/-- Literal first-order Taylor reduction of the hyperbolic FLRW potential: substituting
$\chi = r / R_0$, $\sinh \chi \mapsto \chi$, $\cosh \chi \mapsto 1$,
$\coth \chi \mapsto \chi^{-1}$, $\chi_1^- = r_2 / R_0$, and $\chi_2^- = C_0 (1 + \ln(R_0 / r_1))$
reduces $U_-(\chi)$ exactly to the flat FLRW potential $U_0(r)$. -/
theorem hyperbolic_firstOrder_taylor_reduction (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    C₀ * (Real.log (r / R₀) - 1) + (r₂ / R₀) * (R₀ / r) +
        C₀ * (1 + Real.log (R₀ / r₁)) =
      flatPotential C₀ r₁ r₂ r :=
  spherical_firstOrder_taylor_reduction C₀ r₁ r₂ r R₀ hr₁ hr hR₀

/-- Exact error identity for `sphericalPotential` evaluated at the first-order linear angle
$\chi = r / R_0$. -/
theorem sphericalPotential_linearAngle_sub_flatPotential_eq (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) (r / R₀) -
        flatPotential C₀ r₁ r₂ r =
      C₀ * (Real.log (Real.sin (r / R₀)) - Real.log (r / R₀)) +
        (r₂ / r - C₀) * ((r / R₀) * Real.cot (r / R₀) - 1) := by
  rw [sphericalPotential_apply, flatPotential_apply]
  have hlog := matched_log_combine hr₁ hr hR₀
  have hcot : (r₂ / R₀) * Real.cot (r / R₀) =
      (r₂ / r) * ((r / R₀) * Real.cot (r / R₀)) := by
    field_simp [hR₀.ne', hr.ne']
  linear_combination C₀ * hlog + hcot

/-- Explicit $O(R_0^{-2})$ error bound for `sphericalPotential` at the linear angle
$\chi = r / R_0 \le \pi / 4$. -/
theorem abs_sphericalPotential_linearAngle_sub_flatPotential_le (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 4 * r ≤ Real.pi * R₀) :
    |sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) (r / R₀) -
        flatPotential C₀ r₁ r₂ r| ≤
      (|C₀| / 5 + (3 / 5 : ℝ) * |r₂ / r - C₀|) * (r / R₀) ^ 2 := by
  have hR₀_pos : 0 < R₀ := by nlinarith [Real.pi_pos]
  have hχ_pos : 0 < r / R₀ := div_pos hr hR₀_pos
  have hχ_le : r / R₀ ≤ Real.pi / 4 := by
    rw [div_le_div_iff₀ hR₀_pos (by norm_num)]
    linarith
  rw [sphericalPotential_linearAngle_sub_flatPotential_eq C₀ r₁ r₂ r R₀ hr₁ hr hR₀_pos]
  have h1 := abs_log_sin_sub_log_le hχ_pos hχ_le
  have h2 := abs_mul_cot_sub_one_le hχ_pos hχ_le
  calc
    |C₀ * (Real.log (Real.sin (r / R₀)) - Real.log (r / R₀)) +
        (r₂ / r - C₀) * ((r / R₀) * Real.cot (r / R₀) - 1)|
      ≤ |C₀ * (Real.log (Real.sin (r / R₀)) - Real.log (r / R₀))| +
          |(r₂ / r - C₀) * ((r / R₀) * Real.cot (r / R₀) - 1)| := abs_add_le _ _
    _ = |C₀| * |Real.log (Real.sin (r / R₀)) - Real.log (r / R₀)| +
          |r₂ / r - C₀| * |(r / R₀) * Real.cot (r / R₀) - 1| := by
        rw [abs_mul, abs_mul]
    _ ≤ |C₀| * ((1 / 5 : ℝ) * (r / R₀) ^ 2) +
          |r₂ / r - C₀| * ((3 / 5 : ℝ) * (r / R₀) ^ 2) := by
        gcongr
    _ = (|C₀| / 5 + (3 / 5 : ℝ) * |r₂ / r - C₀|) * (r / R₀) ^ 2 := by ring

/-- Pointwise $R_0 \to \infty$ convergence of `sphericalPotential` evaluated at the linear angle
$\chi = r / R_0$ to `flatPotential`. -/
theorem tendsto_sphericalPotential_linearAngle_atTop (C₀ r₁ r₂ r : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) :
    Tendsto
      (fun R₀ ↦
        sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) (r / R₀))
      atTop (𝓝 (flatPotential C₀ r₁ r₂ r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := (|C₀| / 5 + (3 / 5 : ℝ) * |r₂ / r - C₀|) * r ^ 2
  have hK_tend : Tendsto (fun R₀ : ℝ ↦ K * (R₀⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK_tend
  filter_upwards [eventually_ge_atTop (4 * r / Real.pi), eventually_gt_atTop (0 : ℝ)] with
    R₀ hR₀ hR₀_pos
  have h4 : 4 * r ≤ Real.pi * R₀ := by
    have := mul_le_mul_of_nonneg_left hR₀ Real.pi_pos.le
    simpa [mul_div_cancel₀ _ Real.pi_ne_zero] using this
  have hbd := abs_sphericalPotential_linearAngle_sub_flatPotential_le C₀ r₁ r₂ r R₀ hr₁ hr h4
  rw [Real.norm_eq_abs]
  refine hbd.trans_eq ?_
  dsimp [K]
  ring

/-- Exact error identity for `hyperbolicPotential` evaluated at the first-order linear angle
$\chi = r / R_0$. -/
theorem hyperbolicPotential_linearAngle_sub_flatPotential_eq (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) (r / R₀) -
        flatPotential C₀ r₁ r₂ r =
      C₀ * (Real.log (Real.sinh (r / R₀)) - Real.log (r / R₀)) +
        (r₂ / r - C₀) * ((r / R₀) * Real.coth (r / R₀) - 1) := by
  rw [hyperbolicPotential_apply, flatPotential_apply]
  have hlog := matched_log_combine hr₁ hr hR₀
  have hcoth : (r₂ / R₀) * Real.coth (r / R₀) =
      (r₂ / r) * ((r / R₀) * Real.coth (r / R₀)) := by
    field_simp [hR₀.ne', hr.ne']
  linear_combination C₀ * hlog + hcoth

/-- Explicit $O(R_0^{-2})$ error bound for `hyperbolicPotential` at the linear angle
$\chi = r / R_0 \le 1$. -/
theorem abs_hyperbolicPotential_linearAngle_sub_flatPotential_le (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : r ≤ R₀) :
    |hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) (r / R₀) -
        flatPotential C₀ r₁ r₂ r| ≤
      (|C₀| / 6 + (3 / 5 : ℝ) * |r₂ / r - C₀|) * (r / R₀) ^ 2 := by
  have hR₀_pos : 0 < R₀ := hr.trans_le hR₀
  have hχ_pos : 0 < r / R₀ := div_pos hr hR₀_pos
  have hχ_le : r / R₀ ≤ 1 := (div_le_one hR₀_pos).mpr hR₀
  rw [hyperbolicPotential_linearAngle_sub_flatPotential_eq C₀ r₁ r₂ r R₀ hr₁ hr hR₀_pos]
  have h1 := abs_log_sinh_sub_log_le hχ_pos
  have h2 := abs_mul_coth_sub_one_le hχ_pos hχ_le
  calc
    |C₀ * (Real.log (Real.sinh (r / R₀)) - Real.log (r / R₀)) +
        (r₂ / r - C₀) * ((r / R₀) * Real.coth (r / R₀) - 1)|
      ≤ |C₀ * (Real.log (Real.sinh (r / R₀)) - Real.log (r / R₀))| +
          |(r₂ / r - C₀) * ((r / R₀) * Real.coth (r / R₀) - 1)| := abs_add_le _ _
    _ = |C₀| * |Real.log (Real.sinh (r / R₀)) - Real.log (r / R₀)| +
          |r₂ / r - C₀| * |(r / R₀) * Real.coth (r / R₀) - 1| := by
        rw [abs_mul, abs_mul]
    _ ≤ |C₀| * ((r / R₀) ^ 2 / 6) +
          |r₂ / r - C₀| * ((3 / 5 : ℝ) * (r / R₀) ^ 2) := by
        gcongr
    _ = (|C₀| / 6 + (3 / 5 : ℝ) * |r₂ / r - C₀|) * (r / R₀) ^ 2 := by ring

/-- Pointwise $R_0 \to \infty$ convergence of `hyperbolicPotential` evaluated at the linear angle
$\chi = r / R_0$ to `flatPotential`. -/
theorem tendsto_hyperbolicPotential_linearAngle_atTop (C₀ r₁ r₂ r : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) :
    Tendsto
      (fun R₀ ↦
        hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) (r / R₀))
      atTop (𝓝 (flatPotential C₀ r₁ r₂ r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := (|C₀| / 6 + (3 / 5 : ℝ) * |r₂ / r - C₀|) * r ^ 2
  have hK_tend : Tendsto (fun R₀ : ℝ ↦ K * (R₀⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK_tend
  filter_upwards [eventually_ge_atTop r] with R₀ hR₀
  have hbd := abs_hyperbolicPotential_linearAngle_sub_flatPotential_le C₀ r₁ r₂ r R₀ hr₁ hr hR₀
  rw [Real.norm_eq_abs]
  refine hbd.trans_eq ?_
  dsimp [K]
  ring

end FirstOrderTaylorReduction

/-! ### Exact Coordinate-Matched $R_0 \to \infty$ Flat Limits -/

section ExactRadiusLimits

/-- Exact difference identity between `sphericalPotential` at $\chi_+ = \arcsin(r / R_0)$ and
`flatPotential` for $R_0 > r > 0$. -/
theorem sphericalPotential_sub_flatPotential_eq (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : r < R₀) :
    sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arcsin (r / R₀)) - flatPotential C₀ r₁ r₂ r =
      C₀ * (1 - Real.arcsin (r / R₀) * Real.cot (Real.arcsin (r / R₀))) +
        (r₂ / r) * (Real.cos (Real.arcsin (r / R₀)) - 1) := by
  have hR₀_pos : 0 < R₀ := hr.trans hR₀
  have hratio_lt : r / R₀ < 1 := (div_lt_one hR₀_pos).mpr hR₀
  have hsin : Real.sin (Real.arcsin (r / R₀)) = r / R₀ :=
    Real.sin_arcsin (by linarith [div_pos hr hR₀_pos]) hratio_lt.le
  have hcot : Real.cot (Real.arcsin (r / R₀)) =
      Real.cos (Real.arcsin (r / R₀)) / (r / R₀) := by
    rw [Real.cot_eq_cos_div_sin, hsin]
  have hlog := matched_log_combine hr₁ hr hR₀_pos
  rw [sphericalPotential_apply, flatPotential_apply, hsin]
  have hmul_cot : (r₂ / R₀) * Real.cot (Real.arcsin (r / R₀)) =
      (r₂ / r) * Real.cos (Real.arcsin (r / R₀)) := by
    rw [hcot]
    field_simp [hR₀_pos.ne', hr.ne']
  linear_combination C₀ * hlog + hmul_cot

/-- Explicit $O(R_0^{-2})$ error bound for `sphericalPotential` at
$\chi_+ = \arcsin(r / R_0)$ when $R_0 \ge 2 r$. -/
theorem abs_sphericalPotential_sub_flatPotential_le (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 2 * r ≤ R₀) :
    |sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arcsin (r / R₀)) - flatPotential C₀ r₁ r₂ r| ≤
      (|C₀| * r ^ 2 + |r₂| * r) / R₀ ^ 2 := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_gt : r < R₀ := by linarith
  rw [sphericalPotential_sub_flatPotential_eq C₀ r₁ r₂ r R₀ hr₁ hr hR₀_gt]
  set χ : ℝ := Real.arcsin (r / R₀)
  have hratio_pos : 0 < r / R₀ := div_pos hr hR₀_pos
  have hratio_le : r / R₀ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR₀_pos two_pos]
    linarith
  have hχ_pos : 0 < χ := Real.arcsin_pos.mpr hratio_pos
  have hχ_pi6 : χ ≤ Real.pi / 6 := by
    have harc : χ ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin hratio_le
    have heq : Real.arcsin (1 / 2) = Real.pi / 6 :=
      Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact harc.trans_eq heq
  have hχ_pi4 : χ ≤ Real.pi / 4 := hχ_pi6.trans (by linarith [Real.pi_pos])
  have hχ_le_one : χ ≤ 1 := hχ_pi4.trans (by linarith [Real.pi_le_four])
  have hsin_χ : Real.sin χ = r / R₀ := Real.sin_arcsin (by linarith) (by linarith)
  have hχ_le_ratio : χ ≤ (6 / 5 : ℝ) * (r / R₀) := by
    have hsq : χ ^ 2 ≤ 1 := by nlinarith
    have h1 : (5 / 6 : ℝ) ≤ 1 - χ ^ 2 / 6 := by linarith
    have h2 : (5 / 6 : ℝ) * χ ≤ Real.sin χ :=
      (mul_le_mul_of_nonneg_right h1 hχ_pos.le).trans
        ((le_div_iff₀ hχ_pos).mp (one_sub_sq_div_le_sin_div hχ_pos))
    linarith [hsin_χ]
  have hcot_bd : |1 - χ * Real.cot χ| ≤ (r / R₀) ^ 2 := by
    rw [abs_sub_comm]
    have h35 := abs_mul_cot_sub_one_le hχ_pos hχ_pi4
    have hχsq : χ ^ 2 ≤ ((6 / 5 : ℝ) * (r / R₀)) ^ 2 :=
      pow_le_pow_left₀ hχ_pos.le hχ_le_ratio 2
    calc
      |χ * Real.cot χ - 1| ≤ (3 / 5 : ℝ) * χ ^ 2 := h35
      _ ≤ (3 / 5 : ℝ) * ((6 / 5 : ℝ) * (r / R₀)) ^ 2 := by gcongr
      _ = (108 / 125 : ℝ) * (r / R₀) ^ 2 := by ring
      _ ≤ (r / R₀) ^ 2 := by nlinarith [sq_nonneg (r / R₀)]
  have hcos_bd : |Real.cos χ - 1| ≤ (r / R₀) ^ 2 := by
    have hcos : Real.cos χ = √(1 - (r / R₀) ^ 2) := Real.cos_arcsin (r / R₀)
    have hsq_le : (r / R₀) ^ 2 ≤ 1 := by nlinarith
    have hsqrt_nonneg : 0 ≤ √(1 - (r / R₀) ^ 2) := Real.sqrt_nonneg _
    have hsqrt_le : √(1 - (r / R₀) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [sq_nonneg (r / R₀)])
    rw [hcos, abs_of_nonpos (sub_nonpos.mpr hsqrt_le), neg_sub]
    have hprod : (1 - √(1 - (r / R₀) ^ 2)) * (1 + √(1 - (r / R₀) ^ 2)) =
        (r / R₀) ^ 2 := by
      have hsq : √(1 - (r / R₀) ^ 2) ^ 2 = 1 - (r / R₀) ^ 2 :=
        Real.sq_sqrt (sub_nonneg.mpr hsq_le)
      linarith [show (1 - √(1 - (r / R₀) ^ 2)) * (1 + √(1 - (r / R₀) ^ 2)) =
        1 - √(1 - (r / R₀) ^ 2) ^ 2 by ring]
    nlinarith
  calc
    |C₀ * (1 - χ * Real.cot χ) + (r₂ / r) * (Real.cos χ - 1)|
      ≤ |C₀ * (1 - χ * Real.cot χ)| + |(r₂ / r) * (Real.cos χ - 1)| := abs_add_le _ _
    _ = |C₀| * |1 - χ * Real.cot χ| + |r₂ / r| * |Real.cos χ - 1| := by rw [abs_mul, abs_mul]
    _ ≤ |C₀| * (r / R₀) ^ 2 + |r₂ / r| * (r / R₀) ^ 2 := by gcongr
    _ = (|C₀| * r ^ 2 + |r₂| * r) / R₀ ^ 2 := by
        rw [abs_div, abs_of_pos hr]
        field_simp [hr.ne', hR₀_pos.ne']

/-- Landau asymptotic rate $O(R_0^{-2})$ for the spherical-to-flat potential convergence at fixed
radius $r > 0$. -/
theorem sphericalPotential_sub_flatPotential_isBigO (C₀ r₁ r₂ r : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) :
    (fun R₀ : ℝ ↦
      sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arcsin (r / R₀)) - flatPotential C₀ r₁ r₂ r) =O[atTop]
      fun R₀ ↦ (R₀⁻¹) ^ 2 := by
  refine IsBigO.of_bound (|C₀| * r ^ 2 + |r₂| * r) ?_
  filter_upwards [eventually_ge_atTop (2 * r)] with R₀ hR₀
  have hbd := abs_sphericalPotential_sub_flatPotential_le C₀ r₁ r₂ r R₀ hr₁ hr hR₀
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R₀⁻¹), div_eq_mul_inv, inv_pow] using hbd

/-- Uniform convergence on any compact radial interval $[r_a, r_b] \subset (0, \infty)$ of
`sphericalPotential` at $\chi_+ = \arcsin(r / R_0)$ to `flatPotential` as $R_0 \to \infty$. -/
theorem tendstoUniformlyOn_sphericalPotential_atTop (C₀ r₁ r₂ r_a r_b : ℝ)
    (hr₁ : 0 < r₁) (hra : 0 < r_a) :
    TendstoUniformlyOn
      (fun R₀ r ↦
        sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
          (Real.arcsin (r / R₀)))
      (flatPotential C₀ r₁ r₂) atTop (Set.Icc r_a r_b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := |C₀| * r_b ^ 2 + |r₂| * r_b + 1
  have hM_tend : Tendsto (fun R₀ : ℝ ↦ M * (R₀⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul M
  filter_upwards [eventually_ge_atTop (2 * r_b), hM_tend.eventually (gt_mem_nhds hε),
    eventually_gt_atTop (0 : ℝ)] with R₀ hR₀_rb hM_lt hR₀_pos r hr
  have hr_pos : 0 < r := hra.trans_le hr.1
  have hR₀_r : 2 * r ≤ R₀ := (mul_le_mul_of_nonneg_left hr.2 two_pos.le).trans hR₀_rb
  have hbd := abs_sphericalPotential_sub_flatPotential_le C₀ r₁ r₂ r R₀ hr₁ hr_pos hR₀_r
  have hnum : |C₀| * r ^ 2 + |r₂| * r ≤ M := by
    have hr_sq : r ^ 2 ≤ r_b ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
    have h1 : |C₀| * r ^ 2 ≤ |C₀| * r_b ^ 2 := mul_le_mul_of_nonneg_left hr_sq (abs_nonneg _)
    have h2 : |r₂| * r ≤ |r₂| * r_b := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
    dsimp [M]
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arcsin (r / R₀)) - flatPotential C₀ r₁ r₂ r|
      ≤ (|C₀| * r ^ 2 + |r₂| * r) / R₀ ^ 2 := hbd
    _ ≤ M / R₀ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg R₀)
    _ = M * (R₀⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    _ < ε := hM_lt

/-- Pointwise convergence of `sphericalPotential` at $\chi_+ = \arcsin(r / R_0)$ to
`flatPotential` as $R_0 \to \infty$ for every $r > 0$. -/
theorem tendsto_sphericalPotential_atTop (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) :
    Tendsto
      (fun R₀ ↦
        sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
          (Real.arcsin (r / R₀)))
      atTop (𝓝 (flatPotential C₀ r₁ r₂ r)) :=
  (tendstoUniformlyOn_sphericalPotential_atTop C₀ r₁ r₂ r r hr₁ hr).tendsto_at
    (Set.left_mem_Icc.mpr le_rfl)

/-- Exact difference identity between `hyperbolicPotential` at
$\chi_- = \mathrm{arsinh}(r / R_0)$ and `flatPotential` for all $R_0 > 0, r > 0$. -/
theorem hyperbolicPotential_sub_flatPotential_eq (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arsinh (r / R₀)) - flatPotential C₀ r₁ r₂ r =
      C₀ * (1 - Real.arsinh (r / R₀) * Real.coth (Real.arsinh (r / R₀))) +
        (r₂ / r) * (Real.cosh (Real.arsinh (r / R₀)) - 1) := by
  have hsh : Real.sinh (Real.arsinh (r / R₀)) = r / R₀ := Real.sinh_arsinh (r / R₀)
  have hcoth : Real.coth (Real.arsinh (r / R₀)) =
      Real.cosh (Real.arsinh (r / R₀)) / (r / R₀) := by
    rw [Real.coth_def, hsh]
  have hlog := matched_log_combine hr₁ hr hR₀
  rw [hyperbolicPotential_apply, flatPotential_apply, hsh]
  have hmul_coth : (r₂ / R₀) * Real.coth (Real.arsinh (r / R₀)) =
      (r₂ / r) * Real.cosh (Real.arsinh (r / R₀)) := by
    rw [hcoth]
    field_simp [hR₀.ne', hr.ne']
  linear_combination C₀ * hlog + hmul_coth

private lemma sqrt_one_add_sq_sub_one_le (t : ℝ) :
    0 ≤ √(1 + t ^ 2) - 1 ∧ √(1 + t ^ 2) - 1 ≤ t ^ 2 / 2 := by
  have hge : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
  have hprod : (√(1 + t ^ 2) - 1) * (√(1 + t ^ 2) + 1) = t ^ 2 := by
    have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show (√(1 + t ^ 2) - 1) * (√(1 + t ^ 2) + 1) = √(1 + t ^ 2) ^ 2 - 1 by ring]
  refine ⟨sub_nonneg.mpr hge, ?_⟩
  nlinarith

/-- Explicit $O(R_0^{-2})$ error bound for `hyperbolicPotential` at
$\chi_- = \mathrm{arsinh}(r / R_0)$ for all $R_0 > 0$ (and in particular $R_0 \ge r$). -/
theorem abs_hyperbolicPotential_sub_flatPotential_le (C₀ r₁ r₂ r R₀ : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) (hR₀ : 0 < R₀) :
    |hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arsinh (r / R₀)) - flatPotential C₀ r₁ r₂ r| ≤
      ((|C₀| * r ^ 2 + |r₂| * r) / 2) / R₀ ^ 2 := by
  rw [hyperbolicPotential_sub_flatPotential_eq C₀ r₁ r₂ r R₀ hr₁ hr hR₀]
  set χ : ℝ := Real.arsinh (r / R₀)
  have hχ_pos : 0 < χ := Real.arsinh_pos_iff.mpr (div_pos hr hR₀)
  have hcosh_eq : Real.cosh χ = √(1 + (r / R₀) ^ 2) := Real.cosh_arsinh (r / R₀)
  obtain ⟨hsqrt_nn, hsqrt_le⟩ := sqrt_one_add_sq_sub_one_le (r / R₀)
  have hcosh_nn : 0 ≤ Real.cosh χ - 1 := by rwa [hcosh_eq]
  have hcosh_le : Real.cosh χ - 1 ≤ (r / R₀) ^ 2 / 2 := by rwa [hcosh_eq]
  obtain ⟨hcoth_pos, hcoth_le⟩ := mul_coth_sub_one_le_cosh_sub_one hχ_pos
  have hcoth_bd : |1 - χ * Real.coth χ| ≤ (r / R₀) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_pos hcoth_pos]
    exact hcoth_le.trans hcosh_le
  have hcosh_bd : |Real.cosh χ - 1| ≤ (r / R₀) ^ 2 / 2 := by
    rwa [abs_of_nonneg hcosh_nn]
  calc
    |C₀ * (1 - χ * Real.coth χ) + (r₂ / r) * (Real.cosh χ - 1)|
      ≤ |C₀ * (1 - χ * Real.coth χ)| + |(r₂ / r) * (Real.cosh χ - 1)| := abs_add_le _ _
    _ = |C₀| * |1 - χ * Real.coth χ| + |r₂ / r| * |Real.cosh χ - 1| := by rw [abs_mul, abs_mul]
    _ ≤ |C₀| * ((r / R₀) ^ 2 / 2) + |r₂ / r| * ((r / R₀) ^ 2 / 2) := by gcongr
    _ = ((|C₀| * r ^ 2 + |r₂| * r) / 2) / R₀ ^ 2 := by
        rw [abs_div, abs_of_pos hr]
        field_simp [hr.ne', hR₀.ne']

/-- Landau asymptotic rate $O(R_0^{-2})$ for the hyperbolic-to-flat potential convergence at fixed
radius $r > 0$. -/
theorem hyperbolicPotential_sub_flatPotential_isBigO (C₀ r₁ r₂ r : ℝ)
    (hr₁ : 0 < r₁) (hr : 0 < r) :
    (fun R₀ : ℝ ↦
      hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arsinh (r / R₀)) - flatPotential C₀ r₁ r₂ r) =O[atTop]
      fun R₀ ↦ (R₀⁻¹) ^ 2 := by
  refine IsBigO.of_bound ((|C₀| * r ^ 2 + |r₂| * r) / 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R₀ hR₀
  have hbd := abs_hyperbolicPotential_sub_flatPotential_le C₀ r₁ r₂ r R₀ hr₁ hr hR₀
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R₀⁻¹), div_eq_mul_inv, inv_pow] using hbd

/-- Uniform convergence on any compact radial interval $[r_a, r_b] \subset (0, \infty)$ of
`hyperbolicPotential` at $\chi_- = \mathrm{arsinh}(r / R_0)$ to `flatPotential` as
$R_0 \to \infty$. -/
theorem tendstoUniformlyOn_hyperbolicPotential_atTop (C₀ r₁ r₂ r_a r_b : ℝ)
    (hr₁ : 0 < r₁) (hra : 0 < r_a) :
    TendstoUniformlyOn
      (fun R₀ r ↦
        hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
          (Real.arsinh (r / R₀)))
      (flatPotential C₀ r₁ r₂) atTop (Set.Icc r_a r_b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := (|C₀| * r_b ^ 2 + |r₂| * r_b) / 2 + 1
  have hM_tend : Tendsto (fun R₀ : ℝ ↦ M * (R₀⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul M
  filter_upwards [hM_tend.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with
    R₀ hM_lt hR₀_pos r hr
  have hr_pos : 0 < r := hra.trans_le hr.1
  have hbd := abs_hyperbolicPotential_sub_flatPotential_le C₀ r₁ r₂ r R₀ hr₁ hr_pos hR₀_pos
  have hnum : (|C₀| * r ^ 2 + |r₂| * r) / 2 ≤ M := by
    have hr_sq : r ^ 2 ≤ r_b ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
    have h1 : |C₀| * r ^ 2 ≤ |C₀| * r_b ^ 2 := mul_le_mul_of_nonneg_left hr_sq (abs_nonneg _)
    have h2 : |r₂| * r ≤ |r₂| * r_b := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
    dsimp [M]
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
        (Real.arsinh (r / R₀)) - flatPotential C₀ r₁ r₂ r|
      ≤ ((|C₀| * r ^ 2 + |r₂| * r) / 2) / R₀ ^ 2 := hbd
    _ ≤ M / R₀ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg R₀)
    _ = M * (R₀⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    _ < ε := hM_lt

/-- Pointwise convergence of `hyperbolicPotential` at $\chi_- = \mathrm{arsinh}(r / R_0)$ to
`flatPotential` as $R_0 \to \infty$ for every $r > 0$. -/
theorem tendsto_hyperbolicPotential_atTop (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) :
    Tendsto
      (fun R₀ ↦
        hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
          (Real.arsinh (r / R₀)))
      atTop (𝓝 (flatPotential C₀ r₁ r₂ r)) :=
  (tendstoUniformlyOn_hyperbolicPotential_atTop C₀ r₁ r₂ r r hr₁ hr).tendsto_at
    (Set.left_mem_Icc.mpr le_rfl)

end ExactRadiusLimits

end Papers.arxiv_2207_14611
