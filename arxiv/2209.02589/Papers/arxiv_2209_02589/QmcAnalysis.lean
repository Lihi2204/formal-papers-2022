module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.ProductState
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Analytic Ratio Certification and Optimal `β*` for QMC (`arXiv:2209.02589`, Section 6.2)

This module formalizes the one-dimensional analytic bounds and optimization of `β*` in Section 6.2
of Robbie King, *An Improved Approximation Algorithm for Quantum Max-Cut* (`arXiv:2209.02589`):

- The rotation multiplier `qmcFactor β x` (`main.tex:502, 539`) and auxiliary inequalities
  (`sqrt_one_sub_beta_sq_ge_linear`, `qmcFactor_le_of_nonpos`).
- The combined per-edge lower bound `qmcF β x = gpLowerBound x * qmcFactor β x`
  (`main.tex:502, 568`).
- Exact algebraic certification `qmcF_beta_39_ge` showing
  `(582 / 1000) * (1 + x) ≤ qmcF (39 / 100) x` for all `x ∈ [-1, 1]`, plus the compiling witness
  `qmc_beta_034_below_0582` documenting that the prose value `β ≈ 0.340` (`main.tex:571`) gives
  ratio strictly below `0.582` at `x = 1 / 2`.
- Existence and global optimality of `qmcOptimalBeta` (`β* = argmax_β min_x F(β; x) / (1 + x)`,
  Step 5 of Algorithm `alg_QMC`, `main.tex:503`), achieving worst-case ratio `≥ 0.582`.
-/

public section

open Topology

namespace Papers.arxiv_2209_02589

/-! ### Rotation factor `qmcFactor β x` and elementary bounds (`main.tex:502, 539-562`) -/

/-- Rotation-circuit multiplier appearing in Lemma `beta_lower_bound` (`main.tex:502, 539`):
```
qmcFactor β x = 1/2 + (1/2)(1 - β² (1 - x)²) + (2/π) β x (√(1 - β²) + (1 - √(1 - β²)) x).
``` -/
noncomputable def qmcFactor (β x : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - β ^ 2 * (1 - x) ^ 2) +
    (2 / Real.pi) * β * x * (Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x)

/-- Unfolding formula for `qmcFactor`. -/
theorem qmcFactor_eq (β x : ℝ) :
    qmcFactor β x =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - β ^ 2 * (1 - x) ^ 2) +
        (2 / Real.pi) * β * x * (Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x) := by
  rfl

/-- Concavity lower bound for `√(1 - β²(1 - x)²)` on `x ∈ [0, 1]` (`main.tex:551`). -/
theorem sqrt_one_sub_beta_sq_ge_linear {β x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x ≤
      Real.sqrt (1 - β ^ 2 * (1 - x) ^ 2) := by
  set s := Real.sqrt (1 - β ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs1 : s ≤ 1 := by
    have hle : 1 - β ^ 2 ≤ 1 := by nlinarith
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt
  have hlin0 : 0 ≤ s + (1 - s) * x := by nlinarith
  have hsq : (s + (1 - s) * x) ^ 2 ≤ 1 - β ^ 2 * (1 - x) ^ 2 := by
    have hdiff : (1 - β ^ 2 * (1 - x) ^ 2) - (s + (1 - s) * x) ^ 2 =
        2 * x * (1 - x) * (1 - s) + (1 - x) ^ 2 * (1 - β ^ 2 - s ^ 2) := by ring
    have h1 : 0 ≤ 2 * x * (1 - x) * (1 - s) :=
      mul_nonneg (by nlinarith) (by linarith)
    have h2 : (1 - x) ^ 2 * (1 - β ^ 2 - s ^ 2) = 0 := by rw [hs2]; ring
    linarith
  rw [← Real.sqrt_sq hlin0]
  exact Real.sqrt_le_sqrt hsq

/-- For `x ∈ [-1, 0]` and `β ∈ [0, 1]`, `qmcFactor β x ≤ 1/2 + (1/2)(1 - β²)` (`main.tex:562`). -/
theorem qmcFactor_le_of_nonpos {β x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx_ge : -1 ≤ x) (hx_le : x ≤ 0) :
    qmcFactor β x ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - β ^ 2) := by
  set u := -x
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  set s := Real.sqrt (1 - β ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by nlinarith)
  have hβs : 1 ≤ β + s := by
    have hsq : 1 ≤ (β + s) ^ 2 := by nlinarith [hs2, mul_nonneg hβ0 hs0]
    nlinarith
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h4pi_le : 4 / Real.pi ≤ 3 / 2 := by
    rw [div_le_iff₀ hpi_pos]
    linarith
  have h42 : 4 / Real.pi = 2 * (2 / Real.pi) := by ring
  have h2pi_pos : 0 < 2 / Real.pi := by positivity
  have hbr_0 : 0 ≤ β + (2 / Real.pi) * s := by positivity
  have hbr_1 : 0 ≤ (3 / 2 : ℝ) * β + (2 / Real.pi) * (2 * s - 1) := by
    have h1 : (4 / Real.pi) * β ≤ (3 / 2 : ℝ) * β := mul_le_mul_of_nonneg_right h4pi_le hβ0
    have h2 : 4 / Real.pi ≤ (4 / Real.pi) * (β + s) := by
      have : 0 ≤ 4 / Real.pi := by positivity
      nlinarith
    have h4 : (4 / Real.pi) * (β + s) - (2 / Real.pi) =
        (4 / Real.pi) * β + (2 / Real.pi) * (2 * s - 1) := by ring
    linarith
  have hbr : 0 ≤ (1 / 2 : ℝ) * β * (2 + u) + (2 / Real.pi) * (s - (1 - s) * u) := by
    have hlin : (1 / 2 : ℝ) * β * (2 + u) + (2 / Real.pi) * (s - (1 - s) * u) =
        (1 - u) * (β + (2 / Real.pi) * s) +
          u * ((3 / 2 : ℝ) * β + (2 / Real.pi) * (2 * s - 1)) := by ring
    rw [hlin]
    exact add_nonneg (mul_nonneg (by linarith) hbr_0) (mul_nonneg hu0 hbr_1)
  have hdiff : ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - β ^ 2)) - qmcFactor β x =
      β * u * ((1 / 2 : ℝ) * β * (2 + u) + (2 / Real.pi) * (s - (1 - s) * u)) := by
    rw [qmcFactor_eq]
    have hx_eq : x = -u := by dsimp only [u]; ring
    change _ - ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - β ^ 2 * (1 - x) ^ 2) +
      (2 / Real.pi) * β * x * (s + (1 - s) * x)) = _
    rw [hx_eq]
    ring
  have hnn : 0 ≤ ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - β ^ 2)) - qmcFactor β x := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg hβ0 hu0) hbr
  linarith

/-! ### Approximation ratio function `F(β; x)` and exact certification (`main.tex:502-574`) -/

/-- Combined per-edge lower-bound function `F(β; x) = f(x) * qmcFactor β x`
(`main.tex:502, 568`). -/
noncomputable def qmcF (β x : ℝ) : ℝ :=
  gpLowerBound x * qmcFactor β x

/-- Unfolding formula for `qmcF`. -/
theorem qmcF_eq (β x : ℝ) : qmcF β x = gpLowerBound x * qmcFactor β x := by
  rfl

/-- Continuity of `β ↦ F(β; x)` for every fixed `x : ℝ`. -/
theorem continuous_qmcF_left (x : ℝ) : Continuous fun β : ℝ ↦ qmcF β x := by
  unfold qmcF qmcFactor
  refine continuous_const.mul ?_
  have hsqrt : Continuous fun β : ℝ ↦ Real.sqrt (1 - β ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact (continuous_const.add
    (continuous_const.mul (continuous_const.sub ((continuous_id.pow 2).mul continuous_const)))).add
    (((continuous_const.mul continuous_id).mul continuous_const).mul
      (hsqrt.add ((continuous_const.sub hsqrt).mul continuous_const)))

/-- Degree-5 algebraic certificate on `u = x - 1/3 ∈ [-1/3, 2/3]` for `qmcF_beta_39_ge`. -/
private theorem qmc_poly_cert_pos {u : ℝ} (hu_lo : -(1 / 3 : ℝ) ≤ u) (hu_hi : u ≤ 2 / 3) :
    0 ≤ ((1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * (1 / 3 + u)) / 3) *
        (1 + (1 / 10) * ((1 + 2 * (1 / 3 + u)) / 3) ^ 2)) *
      (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - (1 / 3 + u)) ^ 2 +
        (2482 / 10000) * (1 / 3 + u) * ((9208 / 10000) + (1 - 9208 / 10000) * (1 / 3 + u))) -
      (582 / 1000 : ℝ) * (1 + (1 / 3 + u)) := by
  let c0 : ℝ := 1155828539 / 6834375000000
  let c1 : ℝ := -(95443970719 / 22781250000000)
  let c2 : ℝ := 490970559979 / 5062500000000
  let c3 : ℝ := 82100187427 / 12656250000000
  let c4 : ℝ := 5359803833 / 2109375000000
  let c5 : ℝ := -(83100703 / 117187500000)
  have hexp :
      ((1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * (1 / 3 + u)) / 3) *
        (1 + (1 / 10) * ((1 + 2 * (1 / 3 + u)) / 3) ^ 2)) *
      (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - (1 / 3 + u)) ^ 2 +
        (2482 / 10000) * (1 / 3 + u) * ((9208 / 10000) + (1 - 9208 / 10000) * (1 / 3 + u))) -
      (582 / 1000 : ℝ) * (1 + (1 / 3 + u)) =
      c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 := by
    dsimp only [c0, c1, c2, c3, c4, c5]
    ring
  rw [hexp]
  have hu3 : -(1 / 3 : ℝ) * u ^ 2 ≤ u ^ 3 := by
    have : u ^ 3 - (-(1 / 3 : ℝ) * u ^ 2) = u ^ 2 * (u + 1 / 3) := by ring
    have hnn : 0 ≤ u ^ 2 * (u + 1 / 3) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hu5 : u ^ 5 ≤ (8 / 27 : ℝ) * u ^ 2 := by
    have hcube : u ^ 3 ≤ 8 / 27 := by
      have hid : (8 / 27 : ℝ) - u ^ 3 = (2 / 3 - u) * ((u + 1 / 3) ^ 2 + 1 / 3) := by ring
      have hnn : 0 ≤ (2 / 3 - u) * ((u + 1 / 3) ^ 2 + 1 / 3) :=
        mul_nonneg (by linarith) (by nlinarith only [sq_nonneg (u + 1 / 3)])
      linarith
    have hid : (8 / 27 : ℝ) * u ^ 2 - u ^ 5 = u ^ 2 * (8 / 27 - u ^ 3) := by ring
    have hnn : 0 ≤ u ^ 2 * (8 / 27 - u ^ 3) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  let c2eff : ℝ := c2 - c3 * (1 / 3) + c5 * (8 / 27)
  have hge_quad : c0 + c1 * u + c2eff * u ^ 2 ≤
      c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 := by
    have hc3_pos : 0 ≤ c3 := by norm_num [c3]
    have hc4_pos : 0 ≤ c4 := by norm_num [c4]
    have hc5_neg : c5 ≤ 0 := by norm_num [c5]
    have h3 : c3 * (-(1 / 3 : ℝ) * u ^ 2) ≤ c3 * u ^ 3 := mul_le_mul_of_nonneg_left hu3 hc3_pos
    have h4 : 0 ≤ c4 * u ^ 4 := mul_nonneg hc4_pos hu4
    have h5 : c5 * ((8 / 27 : ℝ) * u ^ 2) ≤ c5 * u ^ 5 :=
      mul_le_mul_of_nonpos_left hu5 hc5_neg
    dsimp only [c2eff]
    linarith
  have hquad_pos : 0 ≤ c0 + c1 * u + c2eff * u ^ 2 := by
    have hsq : c0 + c1 * u + c2eff * u ^ 2 =
        c2eff * (u + c1 / (2 * c2eff)) ^ 2 + (4 * c0 * c2eff - c1 ^ 2) / (4 * c2eff) := by
      have hc2_ne : c2eff ≠ 0 := by norm_num [c2eff, c2, c3, c5]
      field_simp [hc2_ne]
      ring
    rw [hsq]
    have hc2_pos : 0 < c2eff := by norm_num [c2eff, c2, c3, c5]
    have hdisc_pos : 0 < (4 * c0 * c2eff - c1 ^ 2) / (4 * c2eff) := by
      norm_num [c0, c1, c2eff, c2, c3, c5]
    exact add_nonneg (mul_nonneg (le_of_lt hc2_pos) (sq_nonneg _)) (le_of_lt hdisc_pos)
  linarith

/-- Degree-3 algebraic certificate on `t = -x ∈ [0, 1/2]` for `qmcF_beta_39_ge`. -/
private theorem qmc_poly_cert_mid {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ ((1 / 2 : ℝ) + (4244 / 10000) * ((1 - 2 * t) / 3)) *
      (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 + t) ^ 2 -
        (2483 / 10000) * t * ((9209 / 10000) - (1 - 9209 / 10000) * t)) -
      (582 / 1000 : ℝ) * (1 - t) := by
  have hexp :
      ((1 / 2 : ℝ) + (4244 / 10000) * ((1 - 2 * t) / 3)) *
      (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 + t) ^ 2 -
        (2483 / 10000) * t * ((9209 / 10000) - (1 - 9209 / 10000) * t)) -
      (582 / 1000 : ℝ) * (1 - t) =
      (1602469 / 150000000 : ℝ) +
      t * (19084809661 / 250000000000 : ℝ) +
      t ^ 2 * (17886187839 / 250000000000 : ℝ) +
      t ^ 3 * (5985044767 / 375000000000 : ℝ) := by ring
  rw [hexp]
  positivity

/-- Degree-3 algebraic certificate on `t = -1/2 - x ∈ [0, 1/2]` for `qmcF_beta_39_ge`. -/
private theorem qmc_poly_cert_neg {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ ((1 / 2 : ℝ) - (4245 / 10000) * ((2 * t) / 3) * (46 / 45)) *
      (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (3 / 2 + t) ^ 2 +
        (2483 / 10000) * (-(1 / 2) - t) *
          ((9209 / 10000) + (1 - 9209 / 10000) * (-(1 / 2) - t))) -
      (582 / 1000 : ℝ) * (1 / 2 - t) := by
  have hexp :
      ((1 / 2 : ℝ) - (4245 / 10000) * ((2 * t) / 3) * (46 / 45)) *
      (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (3 / 2 + t) ^ 2 +
        (2483 / 10000) * (-(1 / 2) - t) *
          ((9209 / 10000) + (1 - 9209 / 10000) * (-(1 / 2) - t))) -
      (582 / 1000 : ℝ) * (1 / 2 - t) =
      (54987159 / 800000000 : ℝ) +
      t * (155281461341 / 1000000000000 : ℝ) +
      t ^ 2 * (4606096027 / 46875000000 : ℝ) +
      t ^ 3 * (36716924023 / 2250000000000 : ℝ) := by ring
  rw [hexp]
  positivity

/-- **Exact analytic certification (`main.tex:573-582`)**: at `β = 39 / 100`,
`(582 / 1000) * (1 + x) ≤ qmcF (39 / 100) x` holds for ALL `x ∈ [-1, 1]`. -/
theorem qmcF_beta_39_ge {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (582 / 1000 : ℝ) * (1 + x) ≤ qmcF (39 / 100) x := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have haf_lo : (4244 / 10000 : ℝ) < 4 / (3 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have haf_hi : 4 / (3 * Real.pi) < (4245 / 10000 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have haq_lo : (2482 / 10000 : ℝ) < (2 / Real.pi) * (39 / 100) := by
    have : (2 / Real.pi) * (39 / 100) = (78 / 100) / Real.pi := by ring
    rw [this, lt_div_iff₀ hpi_pos]; linarith
  have haq_hi : (2 / Real.pi) * (39 / 100) < (2483 / 10000 : ℝ) := by
    have : (2 / Real.pi) * (39 / 100) = (78 / 100) / Real.pi := by ring
    rw [this, div_lt_iff₀ hpi_pos]; linarith
  set s := Real.sqrt (1 - (39 / 100 : ℝ) ^ 2)
  have hs_lo : (9208 / 10000 : ℝ) < s := by
    rw [show (9208 / 10000 : ℝ) = Real.sqrt ((9208 / 10000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : s < (9209 / 10000 : ℝ) := by
    rw [show (9209 / 10000 : ℝ) = Real.sqrt ((9209 / 10000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_abs : |(1 + 2 * x) / 3| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hz0 : 0 ≤ ((1 + 2 * x) / 3) ^ 2 := sq_nonneg _
  have hz1 : ((1 + 2 * x) / 3) ^ 2 ≤ 1 := by
    have := abs_le.mp hr_abs; nlinarith
  have hf_ge_pos (hx_half : -(1 / 2 : ℝ) ≤ x) :
      (1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * x) / 3) *
        (1 + (1 / 10) * ((1 + 2 * x) / 3) ^ 2) ≤ gpLowerBound x := by
    rw [gpLowerBound_eq]
    have hr0 : 0 ≤ (1 + 2 * x) / 3 := by linarith
    have hF_lb : 1 + (1 / 10 : ℝ) * ((1 + 2 * x) / 3) ^ 2 ≤
        hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) := by
      have h := hyp2F1_half_ge_sum_range hz0 hz1 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, mul_one, hyp2F1HalfCoeff_zero, hyp2F1HalfCoeff_one] at h
      exact h
    have h1 : (4244 / 10000 : ℝ) * ((1 + 2 * x) / 3) ≤
        (4 / (3 * Real.pi)) * ((1 + 2 * x) / 3) :=
      mul_le_mul_of_nonneg_right (le_of_lt haf_lo) hr0
    have h2 : ((4244 / 10000 : ℝ) * ((1 + 2 * x) / 3)) *
        (1 + (1 / 10 : ℝ) * ((1 + 2 * x) / 3) ^ 2) ≤
        ((4 / (3 * Real.pi)) * ((1 + 2 * x) / 3)) *
          hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) :=
      mul_le_mul h1 hF_lb (by positivity) (by positivity)
    linarith
  have hq_ge_neg (hx0 : x ≤ 0) :
      1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
        (2483 / 10000) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x) ≤
      qmcFactor (39 / 100) x := by
    rw [qmcFactor_eq]
    change _ ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - (39 / 100) ^ 2 * (1 - x) ^ 2) +
      (2 / Real.pi) * (39 / 100) * x * (s + (1 - s) * x)
    have hlin_pos : 0 ≤ s + (1 - s) * x := by nlinarith only [hx.1, hs_lo, hs_hi]
    have hlin_le : s + (1 - s) * x ≤ (9209 / 10000 : ℝ) + (1 - 9209 / 10000) * x := by
      have hid : ((9209 / 10000 : ℝ) + (1 - 9209 / 10000) * x) - (s + (1 - s) * x) =
          (9209 / 10000 - s) * (1 - x) := by ring
      have hnn : 0 ≤ (9209 / 10000 - s) * (1 - x) := mul_nonneg (by linarith) (by linarith [hx.2])
      linarith
    have hmul : ((2 / Real.pi) * (39 / 100)) * (s + (1 - s) * x) ≤
        (2483 / 10000 : ℝ) * ((9209 / 10000) + (1 - 9209 / 10000) * x) :=
      mul_le_mul (le_of_lt haq_hi) hlin_le hlin_pos (by norm_num)
    have hneg_mul : (2483 / 10000 : ℝ) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x) ≤
        ((2 / Real.pi) * (39 / 100)) * x * (s + (1 - s) * x) := by
      have h1 := mul_le_mul_of_nonpos_right hmul hx0
      linarith
    linarith
  by_cases hx0 : 0 ≤ x
  · -- Interval 3: `x ∈ [0, 1]`
    have hf := hf_ge_pos (by linarith)
    have hq : 1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
        (2482 / 10000) * x * ((9208 / 10000) + (1 - 9208 / 10000) * x) ≤
        qmcFactor (39 / 100) x := by
      rw [qmcFactor_eq]
      change _ ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - (39 / 100) ^ 2 * (1 - x) ^ 2) +
        (2 / Real.pi) * (39 / 100) * x * (s + (1 - s) * x)
      have hlin_lb : (9208 / 10000 : ℝ) + (1 - 9208 / 10000) * x ≤ s + (1 - s) * x := by
        have hid : (s + (1 - s) * x) - ((9208 / 10000 : ℝ) + (1 - 9208 / 10000) * x) =
            (s - 9208 / 10000) * (1 - x) := by ring
        have hnn : 0 ≤ (s - 9208 / 10000) * (1 - x) := mul_nonneg (by linarith) (by linarith [hx.2])
        linarith
      have hmul : (2482 / 10000 : ℝ) * ((9208 / 10000) + (1 - 9208 / 10000) * x) ≤
          ((2 / Real.pi) * (39 / 100)) * (s + (1 - s) * x) :=
        mul_le_mul (le_of_lt haq_lo) hlin_lb (by linarith) (by positivity)
      have hmul_x := mul_le_mul_of_nonneg_right hmul hx0
      linarith
    have hf_nn : 0 ≤ (1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * x) / 3) *
        (1 + (1 / 10) * ((1 + 2 * x) / 3) ^ 2) := by
      have : 0 ≤ (1 + 2 * x) / 3 := by linarith
      positivity
    have hq_nn : 0 ≤ 1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
        (2482 / 10000) * x * ((9208 / 10000) + (1 - 9208 / 10000) * x) := by
      nlinarith only [hx0, hx.2]
    have hprod : ((1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * x) / 3) *
        (1 + (1 / 10) * ((1 + 2 * x) / 3) ^ 2)) *
        (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
          (2482 / 10000) * x * ((9208 / 10000) + (1 - 9208 / 10000) * x)) ≤
        qmcF (39 / 100) x :=
      mul_le_mul hf hq hq_nn (le_trans hf_nn hf)
    have hcert := qmc_poly_cert_pos (u := x - 1 / 3) (by linarith) (by linarith [hx.2])
    rw [show 1 / 3 + (x - 1 / 3) = x by ring] at hcert
    linarith only [hprod, hcert]
  · -- `x < 0`
    have hx_le0 : x ≤ 0 := le_of_not_ge hx0
    have hq := hq_ge_neg hx_le0
    have hq_nn : 0 ≤ 1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
        (2483 / 10000) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x) := by
      nlinarith only [hx.1, hx_le0]
    by_cases hx_half : -(1 / 2 : ℝ) ≤ x
    · -- Interval 2: `x ∈ [-1/2, 0]`
      have hf := hf_ge_pos hx_half
      have hf_nn : 0 ≤ (1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * x) / 3) *
          (1 + (1 / 10) * ((1 + 2 * x) / 3) ^ 2) := by
        have : 0 ≤ (1 + 2 * x) / 3 := by linarith
        positivity
      have hprod : ((1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * x) / 3) *
          (1 + (1 / 10) * ((1 + 2 * x) / 3) ^ 2)) *
          (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
            (2483 / 10000) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x)) ≤
          qmcF (39 / 100) x :=
        mul_le_mul hf hq hq_nn (le_trans hf_nn hf)
      have hlin_f : (1 / 2 : ℝ) + (4244 / 10000) * ((1 - 2 * (-x)) / 3) ≤
          (1 / 2 : ℝ) + (4244 / 10000) * ((1 + 2 * x) / 3) *
            (1 + (1 / 10) * ((1 + 2 * x) / 3) ^ 2) := by
        have h1 : (1 - 2 * (-x)) / 3 = (1 + 2 * x) / 3 := by ring
        rw [h1]
        have hr0 : 0 ≤ (1 + 2 * x) / 3 := by linarith
        nlinarith only [hr0, sq_nonneg ((1 + 2 * x) / 3)]
      have hmul_sub := mul_le_mul_of_nonneg_right hlin_f hq_nn
      have hcert := qmc_poly_cert_mid (t := -x) (by linarith)
      have hEq :
          ((1 / 2 : ℝ) + (4244 / 10000) * ((1 - 2 * (-x)) / 3)) *
          (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 + (-x)) ^ 2 -
            (2483 / 10000) * (-x) * ((9209 / 10000) - (1 - 9209 / 10000) * (-x))) -
          (582 / 1000 : ℝ) * (1 - (-x)) =
          ((1 / 2 : ℝ) + (4244 / 10000) * ((1 - 2 * (-x)) / 3)) *
          (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
            (2483 / 10000) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x)) -
          (582 / 1000 : ℝ) * (1 + x) := by ring
      linarith only [hprod, hmul_sub, hcert, hEq]
    · -- Interval 1: `x ∈ [-1, -1/2]`
      have hx_le_half : x ≤ -(1 / 2 : ℝ) := le_of_not_ge hx_half
      have ht_ge0 : 0 ≤ -(1 + 2 * x) / 3 := by linarith
      have ht_le : -(1 + 2 * x) / 3 ≤ 1 / 3 := by linarith [hx.1]
      have hF_ub : hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) ≤ 46 / 45 := by
        have h := hyp2F1_half_le_sum_range_add_tail hz0 hz1 1
        simp only [Finset.sum_range_one, pow_zero, pow_one, mul_one,
          hyp2F1HalfCoeff_zero] at h
        have htail : 3 * Real.pi / 8 - 1 ≤ 1 / 5 := by linarith
        have hz_le : ((1 + 2 * x) / 3) ^ 2 ≤ 1 / 9 := by nlinarith only [hx.1, hx_le_half]
        have hprod_le : ((1 + 2 * x) / 3) ^ 2 * (3 * Real.pi / 8 - 1) ≤ (1 / 9) * (1 / 5) :=
          mul_le_mul hz_le htail (by linarith) (by norm_num)
        linarith
      have hf : (1 / 2 : ℝ) - (4245 / 10000) * (-(1 + 2 * x) / 3) * (46 / 45) ≤
          gpLowerBound x := by
        rw [gpLowerBound_eq]
        have hneg : (4 / (3 * Real.pi)) * (-(1 + 2 * x) / 3) *
            hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) ≤
            (4245 / 10000 : ℝ) * (-(1 + 2 * x) / 3) * (46 / 45) := by
          have h1 : (4 / (3 * Real.pi)) * (-(1 + 2 * x) / 3) ≤
              (4245 / 10000 : ℝ) * (-(1 + 2 * x) / 3) :=
            mul_le_mul_of_nonneg_right (le_of_lt haf_hi) ht_ge0
          have hF0 : 0 ≤ hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) := by
            have h := hyp2F1_half_ge_sum_range hz0 hz1 1
            simp only [Finset.sum_range_one, pow_zero, mul_one, hyp2F1HalfCoeff_zero] at h
            linarith
          exact mul_le_mul h1 hF_ub hF0 (by positivity)
        linarith
      have hf_nn : 0 ≤ (1 / 2 : ℝ) - (4245 / 10000) * (-(1 + 2 * x) / 3) * (46 / 45) := by
        linarith
      have hprod : ((1 / 2 : ℝ) - (4245 / 10000) * (-(1 + 2 * x) / 3) * (46 / 45)) *
          (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
            (2483 / 10000) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x)) ≤
          qmcF (39 / 100) x :=
        mul_le_mul hf hq hq_nn (le_trans hf_nn hf)
      have hcert := qmc_poly_cert_neg (t := -(1 / 2 : ℝ) - x) (by linarith)
      have hEq :
          ((1 / 2 : ℝ) - (4245 / 10000) * ((2 * (-(1 / 2) - x)) / 3) * (46 / 45)) *
          (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (3 / 2 + (-(1 / 2) - x)) ^ 2 +
            (2483 / 10000) * (-(1 / 2) - (-(1 / 2) - x)) *
              ((9209 / 10000) + (1 - 9209 / 10000) * (-(1 / 2) - (-(1 / 2) - x)))) -
          (582 / 1000 : ℝ) * (1 / 2 - (-(1 / 2) - x)) =
          ((1 / 2 : ℝ) - (4245 / 10000) * (-(1 + 2 * x) / 3) * (46 / 45)) *
          (1 - (1 / 2 : ℝ) * (39 / 100) ^ 2 * (1 - x) ^ 2 +
            (2483 / 10000) * x * ((9209 / 10000) + (1 - 9209 / 10000) * x)) -
          (582 / 1000 : ℝ) * (1 + x) := by ring
      linarith only [hprod, hcert, hEq]

/-- **Formalization note witness (`main.tex:571`)**: at the prose value `β = 0.340` reported in
`main.tex:571`, the ratio `F(0.34; 1/2) / (3/2)` drops strictly below `0.582`, whereas
`β = 0.39` achieves ratio `≥ 0.582` everywhere (`qmcF_beta_39_ge`). -/
theorem qmc_beta_034_below_0582 :
    qmcF (34 / 100) (1 / 2) < (582 / 1000 : ℝ) * (1 + 1 / 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hz : ((1 + 2 * (1 / 2 : ℝ)) / 3) ^ 2 = 4 / 9 := by norm_num
  have hF_ub : hyp2F1 (1 / 2) (1 / 2) (5 / 2) (4 / 9) ≤
      1 + (1 / 10 : ℝ) * (4 / 9) + (9 / 280) * (4 / 9) ^ 2 +
        (4 / 9) ^ 3 * (3 * (3.1416 : ℝ) / 8 - (1 + 1 / 10 + 9 / 280)) := by
    have h := hyp2F1_half_le_sum_range_add_tail (z := 4 / 9) (by norm_num) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, mul_one, hyp2F1HalfCoeff_zero, hyp2F1HalfCoeff_one,
      hyp2F1HalfCoeff_two] at h
    linarith
  have hf_ub : gpLowerBound (1 / 2) <
      1 / 2 + (4 / (3 * (3.1415 : ℝ))) * (2 / 3) *
        (1 + (1 / 10 : ℝ) * (4 / 9) + (9 / 280) * (4 / 9) ^ 2 +
          (4 / 9) ^ 3 * (3 * (3.1416 : ℝ) / 8 - (1 + 1 / 10 + 9 / 280))) := by
    rw [gpLowerBound_eq, hz, show (1 + 2 * (1 / 2 : ℝ)) / 3 = 2 / 3 by norm_num]
    have hdiv : 4 / (3 * Real.pi) < 4 / (3 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h1 : (4 / (3 * Real.pi)) * (2 / 3) < (4 / (3 * (3.1415 : ℝ))) * (2 / 3) := by linarith
    have h2 : (4 / (3 * Real.pi)) * (2 / 3) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (4 / 9) ≤
        (4 / (3 * Real.pi)) * (2 / 3) *
          (1 + (1 / 10 : ℝ) * (4 / 9) + (9 / 280) * (4 / 9) ^ 2 +
            (4 / 9) ^ 3 * (3 * (3.1416 : ℝ) / 8 - (1 + 1 / 10 + 9 / 280))) :=
      mul_le_mul_of_nonneg_left hF_ub (by positivity)
    have hpos_r : (0 : ℝ) <
        1 + (1 / 10 : ℝ) * (4 / 9) + (9 / 280) * (4 / 9) ^ 2 +
          (4 / 9) ^ 3 * (3 * (3.1416 : ℝ) / 8 - (1 + 1 / 10 + 9 / 280)) := by norm_num
    have h3 := mul_lt_mul_of_pos_right h1 hpos_r
    linarith
  have hs_ub : Real.sqrt (1 - (34 / 100 : ℝ) ^ 2) < 9405 / 10000 := by
    rw [show (9405 / 10000 : ℝ) = Real.sqrt ((9405 / 10000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq_ub : qmcFactor (34 / 100) (1 / 2) <
      1 - (1 / 2 : ℝ) * (34 / 100) ^ 2 * (1 / 2) ^ 2 +
        (2 / (3.1415 : ℝ)) * (34 / 100) * (1 / 2) *
          ((9405 / 10000) + (1 - 9405 / 10000) * (1 / 2)) := by
    rw [qmcFactor_eq]
    have hdiv : 2 / Real.pi < 2 / (3.1415 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hpi_lo
    have hlin_ub : Real.sqrt (1 - (34 / 100 : ℝ) ^ 2) +
        (1 - Real.sqrt (1 - (34 / 100 : ℝ) ^ 2)) * (1 / 2) <
        (9405 / 10000 : ℝ) + (1 - 9405 / 10000) * (1 / 2) := by linarith
    have h1 : (2 / Real.pi) * (34 / 100) * (1 / 2) <
        (2 / (3.1415 : ℝ)) * (34 / 100) * (1 / 2) := by linarith
    have h2 := mul_lt_mul_of_pos_left hlin_ub
      (show 0 < (2 / Real.pi) * (34 / 100) * (1 / 2) by positivity)
    have h3 := mul_lt_mul_of_pos_right h1
      (show 0 < (9405 / 10000 : ℝ) + (1 - 9405 / 10000) * (1 / 2) by norm_num)
    linarith
  have hf_nn : 0 ≤ gpLowerBound (1 / 2) := gpLowerBound_nonneg (by norm_num)
  have hq_nn : 0 ≤ qmcFactor (34 / 100) (1 / 2) := by
    rw [qmcFactor_eq]
    have hs0 : 0 ≤ Real.sqrt (1 - (34 / 100 : ℝ) ^ 2) := Real.sqrt_nonneg _
    have hlin : 0 ≤ Real.sqrt (1 - (34 / 100 : ℝ) ^ 2) +
        (1 - Real.sqrt (1 - (34 / 100 : ℝ) ^ 2)) * (1 / 2) := by linarith
    have hterm : 0 ≤ (2 / Real.pi) * (34 / 100) * (1 / 2) *
        (Real.sqrt (1 - (34 / 100 : ℝ) ^ 2) +
          (1 - Real.sqrt (1 - (34 / 100 : ℝ) ^ 2)) * (1 / 2)) := by positivity
    linarith
  have hprod : qmcF (34 / 100) (1 / 2) <
      (1 / 2 + (4 / (3 * (3.1415 : ℝ))) * (2 / 3) *
        (1 + (1 / 10 : ℝ) * (4 / 9) + (9 / 280) * (4 / 9) ^ 2 +
          (4 / 9) ^ 3 * (3 * (3.1416 : ℝ) / 8 - (1 + 1 / 10 + 9 / 280)))) *
      (1 - (1 / 2 : ℝ) * (34 / 100) ^ 2 * (1 / 2) ^ 2 +
        (2 / (3.1415 : ℝ)) * (34 / 100) * (1 / 2) *
          ((9405 / 10000) + (1 - 9405 / 10000) * (1 / 2))) := by
    rw [qmcF_eq]
    exact mul_lt_mul'' hf_ub hq_ub hf_nn hq_nn
  linarith

/-! ### Optimal parameter `β* = argmax_β min_x F(β; x) / (1 + x)` (`main.tex:503`) -/

/-- Worst-case guaranteed approximation ratio of parameter `β ∈ [0, 1]`, defined as the supremum
of all `r` satisfying `r * (1 + x) ≤ F(β; x)` on `[-1, 1]`. -/
noncomputable def qmcWorstRatio (β : ℝ) : ℝ :=
  sSup { r : ℝ | ∀ x ∈ Set.Icc (-1 : ℝ) 1, r * (1 + x) ≤ qmcF β x }

private theorem bddAbove_qmcWorstRatio_set (β : ℝ) :
    BddAbove { r : ℝ | ∀ x ∈ Set.Icc (-1 : ℝ) 1, r * (1 + x) ≤ qmcF β x } := by
  refine ⟨qmcF β 1 / 2, fun r hr ↦ ?_⟩
  have h1 := hr 1 ⟨by norm_num, le_rfl⟩
  linarith

/-- Whenever the achievable ratio set is nonempty, `qmcWorstRatio β * (1 + x) ≤ F(β; x)`. -/
theorem qmcWorstRatio_mul_le {β : ℝ}
    (hne : { r : ℝ | ∀ x ∈ Set.Icc (-1 : ℝ) 1, r * (1 + x) ≤ qmcF β x }.Nonempty)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qmcWorstRatio β * (1 + x) ≤ qmcF β x := by
  by_cases hx0 : x = -1
  · subst hx0
    obtain ⟨r, hr⟩ := hne
    have := hr (-1) ⟨le_rfl, by norm_num⟩
    simpa using this
  · have hpos : 0 < 1 + x :=
      lt_of_le_of_ne (by linarith [hx.1]) (by intro h; exact hx0 (by linarith))
    have hle : qmcWorstRatio β ≤ qmcF β x / (1 + x) := by
      refine csSup_le hne fun r hr ↦ ?_
      rw [le_div_iff₀ hpos]
      exact hr x hx
    exact (le_div_iff₀ hpos).mp hle

/-- At `β = 39 / 100`, the worst-case ratio is at least `0.582`. -/
theorem qmcWorstRatio_beta_39_ge : (582 / 1000 : ℝ) ≤ qmcWorstRatio (39 / 100) :=
  le_csSup (bddAbove_qmcWorstRatio_set (39 / 100)) fun _ hx ↦ qmcF_beta_39_ge hx

/-- **Step 5 of Algorithm `alg_QMC` (`main.tex:503`)**: there exists a global maximizer
`β* ∈ [0, 1]` of `qmcWorstRatio β`, satisfying `0.582 ≤ qmcWorstRatio β*` and
`qmcWorstRatio β* * (1 + x) ≤ F(β*; x)` for all `x ∈ [-1, 1]`. -/
theorem exists_optimal_qmcBeta :
    ∃ β ∈ Set.Icc (0 : ℝ) 1,
      (∀ β' ∈ Set.Icc (0 : ℝ) 1, qmcWorstRatio β' ≤ qmcWorstRatio β) ∧
      (582 / 1000 : ℝ) ≤ qmcWorstRatio β ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, qmcWorstRatio β * (1 + x) ≤ qmcF β x) := by
  let T : Set ℝ := { β ∈ Set.Icc (0 : ℝ) 1 | ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ qmcF β x }
  have hT_39 : (39 / 100 : ℝ) ∈ T := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun x hx ↦ ?_⟩
    have h := qmcF_beta_39_ge hx
    have : 0 ≤ (582 / 1000 : ℝ) * (1 + x) := by linarith [hx.1]
    linarith
  have hT_closed : IsClosed T := by
    have hEq : T = Set.Icc (0 : ℝ) 1 ∩ ⋂ x : Set.Icc (-1 : ℝ) 1, { β : ℝ | 0 ≤ qmcF β x.1 } := by
      ext β
      simp [T]
    rw [hEq]
    exact isClosed_Icc.inter (isClosed_iInter fun x ↦
      isClosed_le continuous_const (continuous_qmcF_left x.1))
  have hT_compact : IsCompact T := isCompact_Icc.of_isClosed_subset hT_closed (fun _ h ↦ h.1)
  have hT_ne_set (β : ℝ) (hβ : β ∈ T) :
      { r : ℝ | ∀ x ∈ Set.Icc (-1 : ℝ) 1, r * (1 + x) ≤ qmcF β x }.Nonempty :=
    ⟨0, fun x hx ↦ by simpa using hβ.2 x hx⟩
  have hT_usc : UpperSemicontinuousOn qmcWorstRatio T := by
    intro β hβ y hy
    let y' := (qmcWorstRatio β + y) / 2
    have hy'1 : qmcWorstRatio β < y' := by dsimp only [y']; linarith
    have hy'2 : y' < y := by dsimp only [y']; linarith
    have hnot : ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, y' * (1 + x) ≤ qmcF β x := fun hall ↦
      not_lt_of_ge (le_csSup (bddAbove_qmcWorstRatio_set β) hall) hy'1
    push Not at hnot
    obtain ⟨x, hx, hlt⟩ := hnot
    have hpos : 0 < 1 + x := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 + x by linarith [hx.1]) with h0 | hpos
      · have hx1 : x = -1 := by linarith
        subst hx1
        have := hβ.2 (-1) hx
        linarith
      · exact hpos
    have hopen : IsOpen { β' : ℝ | qmcF β' x < y' * (1 + x) } :=
      isOpen_lt (continuous_qmcF_left x) continuous_const
    have hmem : { β' : ℝ | qmcF β' x < y' * (1 + x) } ∈ 𝓝 β := hopen.mem_nhds hlt
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with β' hβ'_lt hβ'_T
    have hle : qmcWorstRatio β' ≤ y' := by
      refine csSup_le (hT_ne_set β' hβ'_T) fun r hr ↦ ?_
      have hr' := hr x hx
      have : r * (1 + x) < y' * (1 + x) := lt_of_le_of_lt hr' hβ'_lt
      exact le_of_lt (lt_of_mul_lt_mul_right this (le_of_lt hpos))
    exact lt_of_le_of_lt hle hy'2
  obtain ⟨βstar, hβstar_T, hmax⟩ := hT_usc.exists_isMaxOn ⟨39 / 100, hT_39⟩ hT_compact
  have hge582 : (582 / 1000 : ℝ) ≤ qmcWorstRatio βstar :=
    le_trans qmcWorstRatio_beta_39_ge (hmax hT_39)
  refine ⟨βstar, hβstar_T.1, fun β' hβ' ↦ ?_, hge582,
    fun x hx ↦ qmcWorstRatio_mul_le (hT_ne_set βstar hβstar_T) hx⟩
  by_cases hT : β' ∈ T
  · exact hmax hT
  · have hle0 : qmcWorstRatio β' ≤ 0 := by
      by_cases hne : { r : ℝ | ∀ x ∈ Set.Icc (-1 : ℝ) 1, r * (1 + x) ≤ qmcF β' x }.Nonempty
      · refine csSup_le hne fun r hr ↦ ?_
        have hnot : ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ qmcF β' x := fun h ↦ hT ⟨hβ', h⟩
        push Not at hnot
        obtain ⟨x0, hx0, hneg⟩ := hnot
        have hr0 := hr x0 hx0
        have h1x : 0 ≤ 1 + x0 := by linarith [hx0.1]
        by_contra hrpos
        have hr0' : 0 < r := lt_of_not_ge hrpos
        have : 0 ≤ r * (1 + x0) := mul_nonneg (le_of_lt hr0') h1x
        linarith
      · unfold qmcWorstRatio
        rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    linarith

/-- Optimal rotation parameter `β* ∈ [0, 1]` from Step 5 of Algorithm `alg_QMC`
(`main.tex:503`). -/
noncomputable def qmcOptimalBeta : ℝ :=
  exists_optimal_qmcBeta.choose

/-- `qmcOptimalBeta` lies in `[0, 1]`. -/
theorem qmcOptimalBeta_mem : qmcOptimalBeta ∈ Set.Icc (0 : ℝ) 1 :=
  exists_optimal_qmcBeta.choose_spec.1

/-- `qmcOptimalBeta` maximizes `qmcWorstRatio` over `[0, 1]`. -/
theorem qmcWorstRatio_le_qmcOptimalBeta {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    qmcWorstRatio β ≤ qmcWorstRatio qmcOptimalBeta :=
  exists_optimal_qmcBeta.choose_spec.2.1 β hβ

/-- The worst-case ratio at `qmcOptimalBeta` is at least `0.582`. -/
theorem qmcWorstRatio_qmcOptimalBeta_ge : (582 / 1000 : ℝ) ≤ qmcWorstRatio qmcOptimalBeta :=
  exists_optimal_qmcBeta.choose_spec.2.2.1

/-- For every `x ∈ [-1, 1]`, `(582 / 1000) * (1 + x) ≤ F(β*; x)`. -/
theorem qmcF_qmcOptimalBeta_ge {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (582 / 1000 : ℝ) * (1 + x) ≤ qmcF qmcOptimalBeta x := by
  have h1 : qmcWorstRatio qmcOptimalBeta * (1 + x) ≤ qmcF qmcOptimalBeta x :=
    exists_optimal_qmcBeta.choose_spec.2.2.2 x hx
  have h2 := qmcWorstRatio_qmcOptimalBeta_ge
  have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
  nlinarith only [h1, h2, hx1]

end Papers.arxiv_2209_02589
