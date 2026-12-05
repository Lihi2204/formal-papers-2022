module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Han Cui, "D-optimal Approximate
   Design for Binary Regression and Quantal Response in Toxicology Studies", arXiv:2209.13191
   (v1), https://arxiv.org/abs/2209.13191. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13191.TwoParamWC
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Asymmetric Link Functions: Cox, One-Hit, and Weibull

Formalizes Sections 1.3 (`L189–195`), 2.2 (`L407–479`), and 4 (`L574–606`) of Elvis Han Cui,
*D-optimal Approximate Design for Binary Regression and Quantal Response in Toxicology Studies*
(`arXiv:2209.13191v1`), under standard Lean axioms: Cox (`coxDensity`, `coxCDF`, inverse
cloglog, `coxFisherWeight_eq`, `coxW`, `exists_cox_wcSolution`, sea-urchin `L592`/`L605`),
One-hit (`oneHitDensity`, `oneHitCDF`, `oneHitW`, `oneHitH`, `oneHitH η / η → 2 / 3`,
`oneHitH 1 ∈ (1.7, 1.8)`, `0 < oneHitH` on `(0, 1]`, `oneHitH ≠ 0` away from the pole
`2 - 2 exp(-η) - η = 0` in `(1, 2)`, `L452`), and
Weibull (`weibullPredictor`, `weibullDoseResponse`, `weibullMeasure` reductions).

## Formalization Notes (`OptimalDesign.tex`, `arXiv:2209.13191v1`)

* `L194` omits the closing parenthesis in `\exp(-\exp(\eta_i)) - \exp(-2\exp(\eta_i))`.
* `L437–443` claims `h(η) → -∞` as `η ↓ 0`, `h(1) ≈ 5.2263`, and multiple zeros near `0`
  (`exp_WC.jpeg`). Actually `h(η) / η → 2 / 3`, `h(1) ∈ (1.7, 1.8)`, `0 < h` on `(0, 1]`, and
  `h(η) ≠ 0` on `(0, ∞)` away from the unique simple pole `η₀ ∈ (1, 2)` (`2 - 2 exp(-η₀) - η₀ = 0`).
* `L467` prints the survival function `\exp(-\beta_0 - \beta_1 x^\alpha)` as the Weibull density.
-/

public section
open scoped Topology
namespace Papers.arxiv_2209_13191
open ProbabilityTheory TauCeti.Probability

/-! ### 0. Private Exponential Taylor Helpers -/

private lemma abs_exp_sub_poly5_le {r : ℝ} (hr : |r| ≤ 1) :
    |Real.exp r - (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24)| ≤ |r| ^ 5 / 100 := by
  have h := Real.exp_bound hr (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, r ^ m / (m.factorial : ℝ)) =
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  rw [hsum, show ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * (5 : ℕ))) = 1 / 100 by
    norm_num [Nat.factorial], ← mul_div_assoc, mul_one] at h
  exact h

private lemma exp_lo (x lo a r : ℝ) {ek_lo : ℝ} (hek : ek_lo ≤ Real.exp a) (hx : a + r ≤ x)
    (hlo : lo < ek_lo * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 - |r| ^ 5 / 100) := by
      norm_num) (hr : |r| ≤ 1 := by norm_num)
    (hp0 : 0 ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 - |r| ^ 5 / 100 := by norm_num) :
    lo < Real.exp x := by
  have hp : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 - |r| ^ 5 / 100 ≤ Real.exp r := by
    linarith only [(abs_sub_le_iff.mp (abs_exp_sub_poly5_le hr)).2]
  have hmul := mul_le_mul hek hp hp0 (Real.exp_pos _).le; rw [← Real.exp_add] at hmul
  exact lt_of_lt_of_le (lt_of_lt_of_le hlo hmul) (Real.exp_le_exp.mpr hx)

private lemma exp_hi (x hi a r : ℝ) {ek_hi : ℝ} (hek : Real.exp a ≤ ek_hi) (hx : x ≤ a + r)
    (hhi : ek_hi * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + |r| ^ 5 / 100) < hi := by
      norm_num) (hr : |r| ≤ 1 := by norm_num) (hek0 : 0 ≤ ek_hi := by norm_num) :
    Real.exp x < hi := by
  have hp : Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + |r| ^ 5 / 100 := by
    linarith only [(abs_sub_le_iff.mp (abs_exp_sub_poly5_le hr)).1]
  have hmul := mul_le_mul hek hp (Real.exp_pos _).le hek0; rw [← Real.exp_add] at hmul
  exact lt_of_le_of_lt ((Real.exp_le_exp.mpr hx).trans hmul) hhi

private lemma exp_neg2_bounds :
    (0.36787944116 : ℝ) ^ 2 ≤ Real.exp (-2 : ℝ) ∧
      Real.exp (-2 : ℝ) ≤ (0.3678794412 : ℝ) ^ 2 := by
  have h1 := Real.exp_neg_one_gt_d9.le; have h2 := Real.exp_neg_one_lt_d9.le
  rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add, ← sq]; exact ⟨by nlinarith, by nlinarith⟩

private lemma exp_neg3_bounds :
    (0.36787944116 : ℝ) ^ 3 ≤ Real.exp (-3 : ℝ) ∧
      Real.exp (-3 : ℝ) ≤ (0.3678794412 : ℝ) ^ 3 := by
  have h1 := Real.exp_neg_one_gt_d9.le; have h2 := Real.exp_neg_one_lt_d9.le
  have hsq := exp_neg2_bounds; rw [show (-3 : ℝ) = -2 + -1 by norm_num, Real.exp_add]
  exact ⟨by nlinarith [mul_le_mul hsq.1 h1 (by norm_num) (Real.exp_pos _).le],
    by nlinarith [mul_le_mul hsq.2 h2 (Real.exp_pos _).le (by norm_num)]⟩

/-! ### 1. Cox Regression and Complementary Log-Log Link (`L189–195`, `L423–434`, `L574–605`) -/

/-- Complementary log-log density `f(η) = exp(η - exp η)` via `gumbelPDFReal 0 1 (-η)`. -/
noncomputable def coxDensity (η : ℝ) : ℝ := gumbelPDFReal 0 1 (-η)
theorem coxDensity_def : coxDensity = fun η ↦ gumbelPDFReal 0 1 (-η) := by rfl
@[simp] theorem coxDensity_apply (η : ℝ) : coxDensity η = gumbelPDFReal 0 1 (-η) := by rfl

/-- Complementary log-log CDF `F(η) = 1 - exp(-exp η)` via `1 - cdf (gumbelMeasure 0 1) (-η)`. -/
noncomputable def coxCDF (η : ℝ) : ℝ := 1 - cdf (gumbelMeasure 0 1) (-η)
theorem coxCDF_def : coxCDF = fun η ↦ 1 - cdf (gumbelMeasure 0 1) (-η) := by rfl
@[simp] theorem coxCDF_apply (η : ℝ) : coxCDF η = 1 - cdf (gumbelMeasure 0 1) (-η) := by rfl

theorem coxDensity_eq (η : ℝ) : coxDensity η = Real.exp (η - Real.exp η) := by
  rw [coxDensity_apply, gumbelPDFReal_of_pos one_pos, show -((-η - 0) / 1) = η by ring, div_one,
    ← Real.exp_add, sub_eq_add_neg]

theorem coxDensity_pos (η : ℝ) : 0 < coxDensity η := coxDensity_eq η ▸ Real.exp_pos _

theorem coxCDF_eq (η : ℝ) : coxCDF η = 1 - Real.exp (-Real.exp η) := by
  rw [coxCDF_apply, cdf_gumbelMeasure_eq one_pos, sub_zero, div_one, neg_neg]

theorem coxCDF_mem_Ioo (η : ℝ) : coxCDF η ∈ Set.Ioo (0 : ℝ) 1 :=
  coxCDF_eq η ▸ ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos η))),
    sub_lt_self 1 (Real.exp_pos _)⟩

/-- Inverse complementary log-log link identity `F(log(-log(1 - π))) = π` for `π ∈ (0, 1)`. -/
theorem coxCDF_cloglog {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    coxCDF (Real.log (-Real.log (1 - π))) = π := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  rw [coxCDF_eq, Real.exp_log (neg_pos.mpr (Real.log_neg h1π (sub_lt_self 1 hπ0))), neg_neg,
    Real.exp_log h1π]; ring

/-- Inverse complementary log-log link identity `log(-log(1 - F(η))) = η` (`L192`). -/
theorem cloglog_coxCDF (η : ℝ) : Real.log (-Real.log (1 - coxCDF η)) = η := by
  rw [coxCDF_eq, show 1 - (1 - Real.exp (-Real.exp η)) = Real.exp (-Real.exp η) by ring,
    Real.log_exp, neg_neg, Real.log_exp]

theorem hasDerivAt_coxCDF (η : ℝ) : HasDerivAt coxCDF (coxDensity η) η := by
  rw [show coxCDF = fun s ↦ 1 - Real.exp (-Real.exp s) from funext coxCDF_eq, coxDensity_eq]
  refine ((hasDerivAt_const η (1 : ℝ)).fun_sub (Real.hasDerivAt_exp η).neg.exp).congr_deriv ?_
  simp only [Pi.neg_apply, zero_sub, mul_neg, neg_neg, ← Real.exp_add]; congr 1; ring

theorem hasDerivAt_coxDensity (η : ℝ) :
    HasDerivAt coxDensity ((1 - Real.exp η) * coxDensity η) η := by
  rw [show coxDensity = fun s ↦ Real.exp (s - Real.exp s) from funext coxDensity_eq]
  simpa [mul_comm] using ((hasDerivAt_id η).sub (Real.hasDerivAt_exp η)).exp

/-- Repaired Fisher weight (`L194`) for Cox regression (complementary log-log link). -/
theorem coxFisherWeight_eq (η : ℝ) :
    fisherWeight coxDensity coxCDF η = Real.exp (2 * η - 2 * Real.exp η) /
      (Real.exp (-Real.exp η) - Real.exp (-2 * Real.exp η)) := by
  rw [fisherWeight_apply, coxDensity_eq, coxCDF_eq,
    show (Real.exp (η - Real.exp η)) ^ 2 = Real.exp (2 * η - 2 * Real.exp η) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
  rw [show (1 - Real.exp (-Real.exp η)) * (1 - (1 - Real.exp (-Real.exp η))) =
      Real.exp (-Real.exp η) - Real.exp (-Real.exp η) * Real.exp (-Real.exp η) by ring,
    ← Real.exp_add, show -Real.exp η + -Real.exp η = -2 * Real.exp η by ring]

/-- Wong–Cui weight `W(η)` for Cox regression (complementary log-log link). -/
noncomputable def coxW (η : ℝ) : ℝ :=
  wcWeight coxDensity (fun s ↦ (1 - Real.exp s) * coxDensity s) coxCDF (fun s ↦ 1 - coxCDF s) η
theorem coxW_def : coxW = fun η ↦ wcWeight coxDensity (fun s ↦ (1 - Real.exp s) * coxDensity s)
    coxCDF (fun s ↦ 1 - coxCDF s) η := by rfl
@[simp] theorem coxW_apply (η : ℝ) : coxW η = wcWeight coxDensity
    (fun s ↦ (1 - Real.exp s) * coxDensity s) coxCDF (fun s ↦ 1 - coxCDF s) η := by rfl

theorem coxW_eq (η : ℝ) :
    coxW η = 2 - Real.exp η - Real.exp (η - Real.exp η) / (1 - Real.exp (-Real.exp η)) := by
  rw [coxW_apply, wcWeight_apply, coxDensity_eq, coxCDF_eq,
    show 2 * ((1 - Real.exp η) * Real.exp (η - Real.exp η)) / Real.exp (η - Real.exp η) =
      2 - 2 * Real.exp η by field_simp [(Real.exp_pos (η - Real.exp η)).ne'],
    show Real.exp (η - Real.exp η) / (1 - (1 - Real.exp (-Real.exp η))) = Real.exp η by
      rw [show 1 - (1 - Real.exp (-Real.exp η)) = Real.exp (-Real.exp η) by ring, ← Real.exp_sub]
      congr 1; ring]; ring

private lemma continuous_coxW : Continuous coxW := by
  rw [show coxW = fun η ↦ 2 - Real.exp η - Real.exp (η - Real.exp η) /
    (1 - Real.exp (-Real.exp η)) from funext coxW_eq]
  refine (continuous_const.sub Real.continuous_exp).sub (Continuous.div
    (Real.continuous_exp.comp (continuous_id.sub Real.continuous_exp))
    (continuous_const.sub (Real.continuous_exp.comp Real.continuous_exp.neg)) fun η ↦ ?_)
  linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos η))]

private lemma coxW_bounds_of_exp {η : ℝ} (e_lo e_hi en_lo en_hi nm_lo nm_hi w_lo w_hi : ℝ)
    (he_lo : e_lo < Real.exp η) (he_hi : Real.exp η < e_hi)
    (hen_lo : en_lo < Real.exp (-Real.exp η)) (hen_hi : Real.exp (-Real.exp η) < en_hi)
    (hnm_lo : nm_lo < Real.exp (η - Real.exp η)) (hnm_hi : Real.exp (η - Real.exp η) < nm_hi)
    (hen1 : en_hi < 1 := by norm_num)
    (hw_lo : w_lo ≤ 2 - e_hi - nm_hi / (1 - en_hi) := by norm_num)
    (hw_hi : 2 - e_lo - nm_lo / (1 - en_lo) ≤ w_hi := by norm_num) :
    w_lo < coxW η ∧ coxW η < w_hi := by
  have hd_lo : 0 < 1 - en_hi := sub_pos.mpr hen1
  have hd_act : 0 < 1 - Real.exp (-Real.exp η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos η)))
  have hrat_hi : Real.exp (η - Real.exp η) / (1 - Real.exp (-Real.exp η)) < nm_hi / (1 - en_hi) :=
    div_lt_div₀ hnm_hi (by linarith only [hen_hi]) ((Real.exp_pos _).le.trans hnm_hi.le) hd_lo
  have hrat_lo : nm_lo / (1 - en_lo) < Real.exp (η - Real.exp η) / (1 - Real.exp (-Real.exp η)) :=
    div_lt_div₀ hnm_lo (by linarith only [hen_lo]) (Real.exp_pos _).le hd_act
  rw [coxW_eq]
  exact ⟨by linarith only [he_hi, hrat_hi, hw_lo], by linarith only [he_lo, hrat_lo, hw_hi]⟩

private lemma div2_bounds_of_neg {w lo hi d_lo d_hi : ℝ} (hw : lo < w ∧ w < hi) (hhi : hi < 0)
    (hd1 : d_lo ≤ 0 := by norm_num) (h1 : 2 < d_lo * hi := by norm_num)
    (hd2 : d_hi ≤ 0 := by norm_num) (h2 : d_hi * lo < 2 := by norm_num) :
    d_lo < 2 / w ∧ 2 / w < d_hi := by
  have hw0 : w < 0 := hw.2.trans hhi
  exact ⟨(lt_div_iff_of_neg hw0).mpr (by nlinarith only [hw.2, hd1, h1]),
    (div_lt_iff_of_neg hw0).mpr (by nlinarith only [hw.1, hd2, h2])⟩

private lemma coxW_bounds_on_Icc {η : ℝ} (hlo : (975 / 1000 : ℝ) ≤ η) (hhi : η ≤ 985 / 1000) :
    (-0.882 : ℝ) < coxW η ∧ coxW η < -0.846 := by
  have he_lo := exp_lo η 2.6511 1 (-0.025) Real.exp_one_gt_d9.le (by linarith)
  have he_hi := exp_hi η 2.6779 1 (-0.015) Real.exp_one_lt_d9.le (by linarith)
  exact coxW_bounds_of_exp 2.6511 2.6779 0.0686 0.0707 0.1820 0.1891 (-0.882) (-0.846) he_lo he_hi
    (exp_lo _ 0.0686 (-3) 0.3221 exp_neg3_bounds.1 (by linarith only [he_hi]))
    (exp_hi _ 0.0707 (-3) 0.3489 exp_neg3_bounds.2 (by linarith only [he_lo]))
    (exp_lo _ 0.1820 (-2) 0.297 exp_neg2_bounds.1 (by linarith only [hlo, he_hi]))
    (exp_hi _ 0.1891 (-2) 0.334 exp_neg2_bounds.2 (by linarith only [hhi, he_lo]))

private lemma coxG_975_pos :
    0 < coxW (975 / 1000 : ℝ) + coxW (2 / coxW (975 / 1000 : ℝ) + 975 / 1000) := by
  have he_lo := exp_lo (975 / 1000) 2.6511 1 (-0.025) Real.exp_one_gt_d9.le (by norm_num)
  have he_hi := exp_hi (975 / 1000) 2.6512 1 (-0.025) Real.exp_one_lt_d9.le (by norm_num)
  have hw := coxW_bounds_of_exp 2.6511 2.6512 0.0705 0.0707 0.1870 0.1872 (-0.8527) (-0.8522)
    he_lo he_hi
    (exp_lo _ 0.0705 (-3) 0.3488 exp_neg3_bounds.1 (by linarith only [he_hi]))
    (exp_hi _ 0.0707 (-3) 0.3489 exp_neg3_bounds.2 (by linarith only [he_lo]))
    (exp_lo _ 0.1870 (-2) 0.3238 exp_neg2_bounds.1 (by linarith only [he_hi]))
    (exp_hi _ 0.1872 (-2) 0.3239 exp_neg2_bounds.2 (by linarith only [he_lo]))
  have hdiv := div2_bounds_of_neg (d_lo := -2.347) (d_hi := -2.345) hw (by norm_num)
  suffices ∀ y : ℝ, y = 2 / coxW (975 / 1000) + 975 / 1000 → 0 < coxW (975 / 1000) + coxW y from
    this _ rfl
  intro y hy_eq
  have hy : (-1.372 : ℝ) < y ∧ y < -1.370 := by rw [hy_eq]; constructor <;> linarith only [hdiv]
  have hey_lo := exp_lo y 0.2535 (-1) (-0.372) Real.exp_neg_one_gt_d9.le (by linarith only [hy.1])
  have hey_hi := exp_hi y 0.2542 (-1) (-0.370) Real.exp_neg_one_lt_d9.le (by linarith only [hy.2])
  have hwy := coxW_bounds_of_exp 0.2535 0.2542 0.7755 0.7762 0.1964 0.1973 0.8638 0.880
    hey_lo hey_hi
    (exp_lo _ 0.7755 0 (-0.2542) Real.exp_zero.ge (by linarith only [hey_hi]))
    (exp_hi _ 0.7762 0 (-0.2535) Real.exp_zero.le (by linarith only [hey_lo]))
    (exp_lo _ 0.1964 (-2) 0.3738 exp_neg2_bounds.1 (by linarith only [hy.1, hey_hi]))
    (exp_hi _ 0.1973 (-2) 0.3765 exp_neg2_bounds.2 (by linarith only [hy.2, hey_lo]))
  linarith only [hw.1, hwy.1]

private lemma coxG_985_neg :
    coxW (985 / 1000 : ℝ) + coxW (2 / coxW (985 / 1000 : ℝ) + 985 / 1000) < 0 := by
  have he_lo := exp_lo (985 / 1000) 2.6778 1 (-0.015) Real.exp_one_gt_d9.le (by norm_num)
  have he_hi := exp_hi (985 / 1000) 2.6779 1 (-0.015) Real.exp_one_lt_d9.le (by norm_num)
  have hw := coxW_bounds_of_exp 2.6778 2.6779 0.0686 0.0688 0.1839 0.1841 (-0.8757) (-0.8752)
    he_lo he_hi
    (exp_lo _ 0.0686 (-3) 0.3221 exp_neg3_bounds.1 (by linarith only [he_hi]))
    (exp_hi _ 0.0688 (-3) 0.3222 exp_neg3_bounds.2 (by linarith only [he_lo]))
    (exp_lo _ 0.1839 (-2) 0.3071 exp_neg2_bounds.1 (by linarith only [he_hi]))
    (exp_hi _ 0.1841 (-2) 0.3072 exp_neg2_bounds.2 (by linarith only [he_lo]))
  have hdiv := div2_bounds_of_neg (d_lo := -2.286) (d_hi := -2.283) hw (by norm_num)
  suffices ∀ y : ℝ, y = 2 / coxW (985 / 1000) + 985 / 1000 → coxW (985 / 1000) + coxW y < 0 from
    this _ rfl
  intro y hy_eq
  have hy : (-1.301 : ℝ) < y ∧ y < -1.298 := by rw [hy_eq]; constructor <;> linarith only [hdiv]
  have hey_lo := exp_lo y 0.2722 (-1) (-0.301) Real.exp_neg_one_gt_d9.le (by linarith only [hy.1])
  have hey_hi := exp_hi y 0.2731 (-1) (-0.298) Real.exp_neg_one_lt_d9.le (by linarith only [hy.2])
  have hwy := coxW_bounds_of_exp 0.2722 0.2731 0.7610 0.7618 0.2071 0.2082 0.850 0.8628
    hey_lo hey_hi
    (exp_lo _ 0.7610 0 (-0.2731) Real.exp_zero.ge (by linarith only [hey_hi]))
    (exp_hi _ 0.7618 0 (-0.2722) Real.exp_zero.le (by linarith only [hey_lo]))
    (exp_lo _ 0.2071 (-2) 0.4259 exp_neg2_bounds.1 (by linarith only [hy.1, hey_hi]))
    (exp_hi _ 0.2082 (-2) 0.4298 exp_neg2_bounds.2 (by linarith only [hy.2, hey_lo]))
  linarith only [hw.2, hwy.2]

/-- Existence of an asymmetric WC solution `(η₁, η₂)` for Cox regression (`L423`) with
`η₁ ∈ (0.97, 0.99)` and `η₂ ∈ (-1.42, -1.25)`. -/
theorem exists_cox_wcSolution :
    ∃ η₁ ∈ Set.Ioo (97 / 100 : ℝ) (99 / 100 : ℝ),
      ∃ η₂ ∈ Set.Ioo (-142 / 100 : ℝ) (-125 / 100 : ℝ), η₁ ≠ η₂ ∧
        wcEquation coxDensity (fun s ↦ (1 - Real.exp s) * coxDensity s)
          coxCDF (fun s ↦ 1 - coxCDF s) η₁ η₂ ∧
        wcEquation coxDensity (fun s ↦ (1 - Real.exp s) * coxDensity s)
          coxCDF (fun s ↦ 1 - coxCDF s) η₂ η₁ := by
  let g : ℝ → ℝ := fun η ↦ coxW η + coxW (2 / coxW η + η)
  have hcont : ContinuousOn g (Set.Icc (975 / 1000 : ℝ) (985 / 1000)) :=
    continuous_coxW.continuousOn.add (continuous_coxW.comp_continuousOn
      ((continuousOn_const.div continuous_coxW.continuousOn fun η hη ↦
        by linarith only [(coxW_bounds_on_Icc hη.1 hη.2).2]).add continuousOn_id))
  obtain ⟨η₁, hη₁, hg0⟩ := intermediate_value_Icc' (by norm_num) hcont
    ⟨coxG_985_neg.le, coxG_975_pos.le⟩
  have hw₁ := coxW_bounds_on_Icc hη₁.1 hη₁.2
  have hdiv := div2_bounds_of_neg (d_lo := -2.37) (d_hi := -2.26) hw₁ (by norm_num)
  let η₂ : ℝ := η₁ + 2 / coxW η₁
  have hη₁_mem : η₁ ∈ Set.Ioo (97 / 100 : ℝ) (99 / 100 : ℝ) :=
    ⟨by linarith only [hη₁.1], by linarith only [hη₁.2]⟩
  have hη₂_mem : η₂ ∈ Set.Ioo (-142 / 100 : ℝ) (-125 / 100 : ℝ) :=
    ⟨by dsimp only [η₂]; linarith only [hη₁.1, hdiv.1],
      by dsimp only [η₂]; linarith only [hη₁.2, hdiv.2]⟩
  have hη_ne : η₁ ≠ η₂ := by linarith only [hη₁_mem.1, hη₂_mem.2]
  have hwc := (asymmetric_wcEquation_iff coxDensity (fun s ↦ (1 - Real.exp s) * coxDensity s)
    coxCDF (fun s ↦ 1 - coxCDF s) hη_ne).mpr ⟨by change coxW η₁ ≠ 0; linarith only [hw₁.2], rfl,
      by change coxW η₁ = -coxW (2 / coxW η₁ + η₁); dsimp only [g] at hg0; linarith only [hg0]⟩
  exact ⟨η₁, hη₁_mem, η₂, hη₂_mem, hη_ne, hwc.1, hwc.2⟩

/-- Sea-urchin Cox design points (`L574–592`): for `β₀ = -3.7`, `β₁ = 14`, `twoParamX` maps
`-1.3378` and `0.9796` within `10⁻⁴` of `0.1687` and `0.3343`. -/
theorem seaUrchin_cox_x_approx :
    |twoParamX (-37 / 10) 14 (-13378 / 10000) - 1687 / 10000| < 1 / 10000 ∧
      |twoParamX (-37 / 10) 14 (9796 / 10000) - 3343 / 10000| < 1 / 10000 := by
  simp only [twoParamX_apply]; norm_num

/-- Sea-urchin Cox design on original concentration scale (`L605`): `1000 * twoParamX` matches
`168.7` and `334.3` within `0.1`. -/
theorem seaUrchin_cox_originalScale_approx :
    |1000 * twoParamX (-37 / 10) 14 (-13378 / 10000) - 1687 / 10| < 1 / 10 ∧
      |1000 * twoParamX (-37 / 10) 14 (9796 / 10000) - 3343 / 10| < 1 / 10 := by
  simp only [twoParamX_apply]; norm_num

/-! ### 2. One-Hit Model / Exponential Link (`L436–465`) -/

/-- One-hit (exponential regression) link density `f(η) = exp(-η)` for `η ≥ 0`, realized as
Mathlib's rate-1 exponential density `ProbabilityTheory.exponentialPDFReal 1 η`. -/
noncomputable def oneHitDensity (η : ℝ) : ℝ := exponentialPDFReal 1 η
theorem oneHitDensity_def : oneHitDensity = fun η ↦ exponentialPDFReal 1 η := by rfl
@[simp] theorem oneHitDensity_apply (η : ℝ) : oneHitDensity η = exponentialPDFReal 1 η := by rfl

/-- One-hit (exponential regression) link CDF `F(η) = 1 - exp(-η)` for `η ≥ 0`, realized as
the CDF of the rate-1 exponential measure `ProbabilityTheory.expMeasure 1`. -/
noncomputable def oneHitCDF (η : ℝ) : ℝ := cdf (expMeasure 1) η
theorem oneHitCDF_def : oneHitCDF = fun η ↦ cdf (expMeasure 1) η := by rfl
@[simp] theorem oneHitCDF_apply (η : ℝ) : oneHitCDF η = cdf (expMeasure 1) η := by rfl

theorem oneHitDensity_eq_of_nonneg {η : ℝ} (hη : 0 ≤ η) : oneHitDensity η = Real.exp (-η) := by
  rw [oneHitDensity_apply, exponentialPDFReal, gammaPDFReal,
    ite_eq_left_iff.mpr fun h ↦ (h hη).elim]; simp

theorem oneHitDensity_pos {η : ℝ} (hη : 0 < η) : 0 < oneHitDensity η :=
  (oneHitDensity_eq_of_nonneg hη.le).symm ▸ Real.exp_pos _

theorem oneHitCDF_eq_of_nonneg {η : ℝ} (hη : 0 ≤ η) : oneHitCDF η = 1 - Real.exp (-η) := by
  rw [oneHitCDF_apply, cdf_expMeasure_eq one_pos, ite_eq_left_iff.mpr fun h ↦ (h hη).elim,
    one_mul]

theorem oneHitCDF_mem_Ioo {η : ℝ} (hη : 0 < η) : oneHitCDF η ∈ Set.Ioo (0 : ℝ) 1 :=
  (oneHitCDF_eq_of_nonneg hη.le).symm ▸
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)), sub_lt_self 1 (Real.exp_pos _)⟩

theorem hasDerivAt_oneHitCDF {η : ℝ} (hη : 0 < η) :
    HasDerivAt oneHitCDF (oneHitDensity η) η := by
  rw [oneHitDensity_eq_of_nonneg hη.le]
  exact (((hasDerivAt_const η (1 : ℝ)).fun_sub (hasDerivAt_id η).neg.exp).congr_deriv
    (by simp [Pi.neg_apply])).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hη] with s hs; exact oneHitCDF_eq_of_nonneg hs.le

theorem hasDerivAt_oneHitDensity {η : ℝ} (hη : 0 < η) :
    HasDerivAt oneHitDensity (-oneHitDensity η) η := by
  rw [oneHitDensity_eq_of_nonneg hη.le]
  exact ((hasDerivAt_id η).neg.exp.congr_deriv
    (by simp [Pi.neg_apply])).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hη] with s hs; exact oneHitDensity_eq_of_nonneg hs.le

/-- Closed-form Wong–Cui weight `W(η) = -1 / (1 - exp(-η))` for the one-hit model (`L440`). -/
noncomputable def oneHitW (η : ℝ) : ℝ := -(1 / (1 - Real.exp (-η)))
theorem oneHitW_def : oneHitW = fun η ↦ -(1 / (1 - Real.exp (-η))) := by rfl
@[simp] theorem oneHitW_apply (η : ℝ) : oneHitW η = -(1 / (1 - Real.exp (-η))) := by rfl

theorem oneHit_wcWeight_eq {η : ℝ} (hη : 0 < η) :
    wcWeight oneHitDensity (fun s ↦ -oneHitDensity s)
        oneHitCDF (fun s ↦ 1 - oneHitCDF s) η = oneHitW η := by
  rw [wcWeight_apply, oneHitW_apply, oneHitDensity_eq_of_nonneg hη.le,
    oneHitCDF_eq_of_nonneg hη.le, show 1 - (1 - Real.exp (-η)) = Real.exp (-η) by ring]
  field_simp [(Real.exp_pos (-η)).ne',
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))).ne']; ring

/-- Wong–Cui reduced residual `h(η) = W(η) + W(2 / W(η) + η)` for the one-hit model (`L441`). -/
noncomputable def oneHitH (η : ℝ) : ℝ :=
  -(1 / (1 - Real.exp (-η))) - 1 / (1 - Real.exp (2 - 2 * Real.exp (-η) - η))
theorem oneHitH_def : oneHitH = fun η ↦
    -(1 / (1 - Real.exp (-η))) - 1 / (1 - Real.exp (2 - 2 * Real.exp (-η) - η)) := by rfl
@[simp] theorem oneHitH_apply (η : ℝ) : oneHitH η =
    -(1 / (1 - Real.exp (-η))) - 1 / (1 - Real.exp (2 - 2 * Real.exp (-η) - η)) := by rfl

theorem oneHitH_eq_W {η : ℝ} (hη : η ≠ 0) (hu : 2 - 2 * Real.exp (-η) - η ≠ 0) :
    1 - Real.exp (2 - 2 * Real.exp (-η) - η) ≠ 0 ∧
      oneHitH η = oneHitW η + oneHitW (2 / oneHitW η + η) := by
  have h1 : 1 - Real.exp (-η) ≠ 0 := fun h ↦ hη <| by
    have hexp : Real.exp (-η) = Real.exp 0 := by rw [Real.exp_zero]; linarith only [h]
    linarith only [Real.exp_injective hexp]
  have h2 : 1 - Real.exp (2 - 2 * Real.exp (-η) - η) ≠ 0 := fun h ↦ hu <| by
    have hexp : Real.exp (2 - 2 * Real.exp (-η) - η) = Real.exp 0 := by
      rw [Real.exp_zero]; linarith only [h]
    exact Real.exp_injective hexp
  refine ⟨h2, ?_⟩
  rw [oneHitH_apply, oneHitW_apply, oneHitW_apply, show -(2 / -(1 / (1 - Real.exp (-η))) + η) =
    2 - 2 * Real.exp (-η) - η by field_simp [h1]; ring]; ring

private lemma oneHit_u_pos_of_mem_Ioc {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) :
    0 < 2 - 2 * Real.exp (-η) - η := by
  let φ : ℝ → ℝ := fun s ↦ 2 - 2 * Real.exp (-s) - s
  have hd : ∀ s : ℝ, HasDerivAt φ (2 * Real.exp (-s) - 1) s := fun s ↦
    (((hasDerivAt_const s (2 : ℝ)).fun_sub ((hasDerivAt_id s).neg.exp.const_mul 2)).fun_sub
      (hasDerivAt_id s)).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have hlog2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rcases le_or_gt η (Real.log 2) with hle | hgt
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ _ hη.1
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) fun s _ ↦ hd s
    have hexp := hlog2 ▸ Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_lt_of_le hc.2 hle))
    rw [show φ 0 = 0 by norm_num [φ], sub_zero, sub_zero, eq_div_iff hη.1.ne'] at hceq
    nlinarith only [hη.1, hexp, hceq]
  · have hφ1 : (0 : ℝ) < φ 1 := by dsimp only [φ]; linarith only [Real.exp_neg_one_lt_d9]
    rcases eq_or_lt_of_le hη.2 with rfl | hlt1
    · exact hφ1
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ _ hlt1
        (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) fun s _ ↦ hd s
      have hexp := hlog2 ▸ Real.exp_lt_exp.mpr (neg_lt_neg (lt_trans hgt hc.1))
      rw [eq_div_iff (sub_pos.mpr hlt1).ne'] at hceq
      linarith only [hφ1, hceq ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith only [hexp])
        (sub_nonneg.mpr hlt1.le)]

private lemma oneHit_exp_u_lt {η : ℝ} (hη : 0 < η) :
    Real.exp (2 - 2 * Real.exp (-η) - η) < 2 - Real.exp (-η) := by
  let g : ℝ → ℝ := fun v ↦ Real.log (1 + v) - Real.log (1 - v) - 2 * v
  have hv : 1 - Real.exp (-η) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)), sub_lt_self 1 (Real.exp_pos _)⟩
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (1 - Real.exp (-η)),
      HasDerivAt g (1 / (1 + s) + 1 / (1 - s) - 2) s := fun s hs ↦
    (((((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)).log
      (by simp; linarith only [hs.1])).fun_sub
      (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).log
        (by simp; linarith only [lt_of_le_of_lt hs.2 hv.2]))).fun_sub
      ((hasDerivAt_id s).const_mul 2)).congr_deriv (by simp only [id_eq]; ring)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g _ hv.1
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩
  have hc_pos : 0 < 1 / (1 + c) + 1 / (1 - c) - 2 := by
    have h1p : 0 < 1 + c := by linarith only [hc.1]
    have h1m : 0 < 1 - c := by linarith only [hc.2, hv.2]
    rw [show 1 / (1 + c) + 1 / (1 - c) - 2 = 2 * c ^ 2 / ((1 + c) * (1 - c)) by
      field_simp [h1p.ne', h1m.ne']; ring]
    exact div_pos (mul_pos two_pos (sq_pos_of_ne_zero hc.1.ne')) (mul_pos h1p h1m)
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, eq_div_iff hv.1.ne'] at hceq
  have hgv : 0 < g (1 - Real.exp (-η)) := hceq ▸ mul_pos hc_pos hv.1
  dsimp only [g] at hgv
  rw [show 1 + (1 - Real.exp (-η)) = 2 - Real.exp (-η) by ring,
    show 1 - (1 - Real.exp (-η)) = Real.exp (-η) by ring, Real.log_exp] at hgv
  simpa [Real.exp_log (by linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)] :
    0 < 2 - Real.exp (-η))] using Real.exp_lt_exp.mpr (by linarith only [hgv] :
      2 - 2 * Real.exp (-η) - η < Real.log (2 - Real.exp (-η)))

private lemma oneHitH_pos_of_u_pos {η : ℝ} (hη : 0 < η) (hu : 0 < 2 - 2 * Real.exp (-η) - η) :
    0 < oneHitH η := by
  have hd1 : 0 < Real.exp (2 - 2 * Real.exp (-η) - η) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hrecip : 1 / (1 - Real.exp (-η)) < 1 / (Real.exp (2 - 2 * Real.exp (-η) - η) - 1) :=
    one_div_lt_one_div_of_lt hd1 (by linarith only [oneHit_exp_u_lt hη])
  have hneg : -(1 / (1 - Real.exp (2 - 2 * Real.exp (-η) - η))) =
      1 / (Real.exp (2 - 2 * Real.exp (-η) - η) - 1) := by rw [← div_neg]; congr 1; ring
  rw [oneHitH_apply]; linarith only [hrecip, hneg]

private lemma oneHitH_neg_of_u_neg {η : ℝ} (hη : 0 < η) (hu : 2 - 2 * Real.exp (-η) - η < 0) :
    oneHitH η < 0 := by
  have h1 : 0 < 1 / (1 - Real.exp (-η)) :=
    one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)))
  have h2 : 0 < 1 / (1 - Real.exp (2 - 2 * Real.exp (-η) - η)) :=
    one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr hu))
  rw [oneHitH_apply]; linarith only [h1, h2]

/-- Repaired positivity of `oneHitH` on `(0, 1]` (`OptimalDesign.tex` L443). -/
theorem oneHitH_pos_of_mem_Ioc {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) : 0 < oneHitH η :=
  oneHitH_pos_of_u_pos hη.1 (oneHit_u_pos_of_mem_Ioc hη)

/-- Repaired non-vanishing of `oneHitH` on `(0, ∞)` away from the pole `2 - 2 exp(-η) - η = 0`
(contra `exp_WC.jpeg` / `L443`). -/
theorem oneHitH_ne_zero {η : ℝ} (hη : 0 < η) (hu : 2 - 2 * Real.exp (-η) - η ≠ 0) :
    oneHitH η ≠ 0 := by
  rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
  · exact (oneHitH_neg_of_u_neg hη hu_neg).ne
  · exact (oneHitH_pos_of_u_pos hη hu_pos).ne'

/-- Existence of a simple pole `η₀ ∈ (1, 2)` of `oneHitH` where `2 - 2 exp(-η₀) - η₀ = 0` and
hence `1 - exp(2 - 2 exp(-η₀) - η₀) = 0` (`OptimalDesign.tex` L441). -/
theorem exists_oneHitH_pole :
    ∃ η₀ ∈ Set.Ioo (1 : ℝ) 2,
      2 - 2 * Real.exp (-η₀) - η₀ = 0 ∧
        1 - Real.exp (2 - 2 * Real.exp (-η₀) - η₀) = 0 := by
  let φ : ℝ → ℝ := fun s ↦ 2 - 2 * Real.exp (-s) - s
  have hcont : ContinuousOn φ (Set.Icc (1 : ℝ) 2) :=
    ((continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp continuous_neg))).sub continuous_id).continuousOn
  have h1 : 0 < φ 1 := by dsimp only [φ]; linarith only [Real.exp_neg_one_lt_d9]
  have h2 : φ 2 < 0 := by dsimp only [φ]; linarith only [Real.exp_pos (-2 : ℝ)]
  obtain ⟨η₀, hη₀, hφ0⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h2, h1⟩
  exact ⟨η₀, hη₀, hφ0, by
    rw [show 2 - 2 * Real.exp (-η₀) - η₀ = φ η₀ from rfl, hφ0, Real.exp_zero, sub_self]⟩

private lemma oneHit_num_bound {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2) :
    |2 - Real.exp (-η) - Real.exp (2 - 2 * Real.exp (-η) - η) - 2 / 3 * η ^ 3| ≤ 10 * η ^ 4 := by
  let u := 2 - 2 * Real.exp (-η) - η
  have hu_pos : 0 < u := oneHit_u_pos_of_mem_Ioc ⟨hη_pos, hη_le.trans (by norm_num)⟩
  have hu_lt : u < η := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hη_pos.ne'); dsimp only [u]; linarith only [this]
  have hb1 := Real.exp_bound (x := -η) (by rw [abs_neg, abs_of_pos hη_pos]; linarith only [hη_le])
    (n := 4) (by norm_num)
  have hb2 := Real.exp_bound (x := u) (by rw [abs_of_pos hu_pos]; linarith only [hu_lt, hη_le])
    (n := 4) (by norm_num)
  have hs1 : (∑ m ∈ Finset.range 4, (-η) ^ m / (m.factorial : ℝ)) =
      1 - η + η ^ 2 / 2 - η ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]; ring
  have hs2 : (∑ m ∈ Finset.range 4, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]
  have hf4 : ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hs1, hf4, abs_neg, abs_of_pos hη_pos] at hb1; rw [hs2, hf4, abs_of_pos hu_pos] at hb2
  let ε₁ := Real.exp (-η) - (1 - η + η ^ 2 / 2 - η ^ 3 / 6)
  let ε₂ := Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  let p := η - η ^ 2 + η ^ 3 / 3
  have hε₁ : |ε₁| ≤ 5 / 96 * η ^ 4 := by dsimp only [ε₁]; linarith only [hb1]
  have hε₂ : |ε₂| ≤ 5 / 96 * η ^ 4 :=
    (by dsimp only [ε₂]; linarith only [hb2] : |ε₂| ≤ 5 / 96 * u ^ 4).trans (by gcongr)
  have hp_bd : 0 ≤ p ∧ p ≤ 1 / 2 := by
    dsimp only [p]; constructor <;> nlinarith only [hη_pos, hη_le]
  let D := (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 + p + p ^ 2 / 2 + p ^ 3 / 6)
  have hPdiff : |D| ≤ 5 * |ε₁| := by
    have hfac : D = (-2 * ε₁) * (1 + (u + p) / 2 + (u ^ 2 + u * p + p ^ 2) / 6) := by
      dsimp only [D]; rw [show u = p - 2 * ε₁ by dsimp only [u, p, ε₁]; ring]; ring
    have hmid : 0 ≤ 1 + (u + p) / 2 + (u ^ 2 + u * p + p ^ 2) / 6 ∧
        1 + (u + p) / 2 + (u ^ 2 + u * p + p ^ 2) / 6 ≤ 5 / 2 :=
      ⟨by nlinarith only [hu_pos, hp_bd.1],
        by nlinarith only [hu_pos, hu_lt, hη_le, hp_bd.1, hp_bd.2]⟩
    rw [hfac, abs_mul, abs_of_nonneg hmid.1, show |-2 * ε₁| = 2 * |ε₁| by rw [abs_mul]; norm_num]
    linarith only [mul_le_mul_of_nonneg_left hmid.2 (mul_nonneg two_pos.le (abs_nonneg ε₁))]
  let R := 2 - (1 - η + η ^ 2 / 2 - η ^ 3 / 6) - (1 + p + p ^ 2 / 2 + p ^ 3 / 6) - 2 / 3 * η ^ 3
  have hpoly_bd : |R| ≤ 2 * η ^ 4 := by
    rw [show R = η ^ 4 * (-1 / 3 - 1 / 3 * η + 4 / 9 * η ^ 2 - 2 / 9 * η ^ 3 +
        1 / 18 * η ^ 4 - 1 / 162 * η ^ 5) by dsimp only [R, p]; ring,
      abs_mul, abs_of_nonneg (pow_nonneg hη_pos.le 4)]
    have hp : ∀ k : ℕ, 0 ≤ η ^ k ∧ η ^ k ≤ 1 := fun k ↦
      ⟨pow_nonneg hη_pos.le k, pow_le_one₀ hη_pos.le (hη_le.trans (by norm_num))⟩
    have hq : |-1 / 3 - 1 / 3 * η + 4 / 9 * η ^ 2 - 2 / 9 * η ^ 3 + 1 / 18 * η ^ 4 -
        1 / 162 * η ^ 5| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hη_pos, hη_le, (hp 2).1, (hp 2).2, (hp 3).1,
        (hp 3).2, (hp 4).1, (hp 4).2, (hp 5).1, (hp 5).2]
    linarith only [mul_le_mul_of_nonneg_right hq (hp 4).1]
  rw [show 2 - 2 * Real.exp (-η) - η = u from rfl, show 2 - Real.exp (-η) - Real.exp u -
    2 / 3 * η ^ 3 = R - ε₁ - D - ε₂ by dsimp only [R, D, ε₁, ε₂]; ring]
  linarith only [abs_sub (R - ε₁ - D) ε₂, abs_sub (R - ε₁) D, abs_sub R ε₁,
    hpoly_bd, hε₁, hε₂, hPdiff, pow_nonneg hη_pos.le 4]

/-- Repaired asymptotic `oneHitH η / η → 2 / 3` as `η ↓ 0` (`OptimalDesign.tex` L437, L443). -/
theorem tendsto_oneHitH_div_id :
    Filter.Tendsto (fun η ↦ oneHitH η / η) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) := by
  let u : ℝ → ℝ := fun η ↦ 2 - 2 * Real.exp (-η) - η
  let num : ℝ → ℝ := fun η ↦ 2 - Real.exp (-η) - Real.exp (u η)
  have hu_tend : Filter.Tendsto u (𝓝[>] 0) (𝓝 0) := by
    simpa [u] using ((tendsto_const_nhds.sub (((Real.continuous_exp.comp
      continuous_neg).continuousWithinAt).const_mul 2)).sub continuousWithinAt_id :
      Filter.Tendsto u (𝓝[>] 0) (𝓝 (2 - 2 * Real.exp (-0) - 0)))
  have hden1 : Filter.Tendsto (fun η : ℝ ↦ (1 - Real.exp (-η)) / η) (𝓝[>] 0) (𝓝 1) := by
    simpa [slope_def_field, div_eq_inv_mul] using
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ)).neg.exp).congr_deriv
        (by simp [Pi.neg_apply])).tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  have hu_div : Filter.Tendsto (fun η : ℝ ↦ u η / η) (𝓝[>] 0) (𝓝 1) := by
    have hlim := (hden1.const_mul 2).sub
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) _ (𝓝 1))
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    dsimp only [u]; field_simp [hη.ne']
  have hden2 : Filter.Tendsto (fun η : ℝ ↦ (Real.exp (u η) - 1) / η) (𝓝[>] 0) (𝓝 1) := by
    have hdexp : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) 1 0 :=
      ((Real.hasDerivAt_exp 0).fun_sub (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_deriv (by simp)
    have hu_mem : ∀ᶠ η in 𝓝[>] (0 : ℝ), u η ∈ Set.Ioo (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
      have hlt : u η < η := by
        dsimp only [u]; linarith only [Real.add_one_lt_exp (neg_ne_zero.mpr hη.1.ne')]
      exact ⟨oneHit_u_pos_of_mem_Ioc ⟨hη.1, hη.2.le.trans (by norm_num)⟩,
        hlt.trans (hη.2.trans (by norm_num))⟩
    have hcomp := ((by simpa [slope_def_field, div_eq_inv_mul] using hdexp.tendsto_slope_zero :
      Filter.Tendsto (fun s : ℝ ↦ (Real.exp s - 1) / s) (𝓝[≠] 0) (𝓝 1)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, hu_mem.mono fun _ h ↦ h.1.ne'⟩)).mul hu_div
    rw [one_mul] at hcomp; refine hcomp.congr' ?_
    filter_upwards [hu_mem] with η hη; dsimp only [Function.comp_apply]; field_simp [hη.1.ne']
  have hnum : Filter.Tendsto (fun η : ℝ ↦ num η / η ^ 3) (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_const_nhds.mul continuousWithinAt_id :
        Filter.Tendsto (fun η : ℝ ↦ 10 * η) (𝓝[>] 0) (𝓝 (10 * 0)))))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    rw [Real.norm_eq_abs, show num η / η ^ 3 - 2 / 3 = (num η - 2 / 3 * η ^ 3) / η ^ 3 by
      dsimp only [num]; field_simp [hη.1.ne'], abs_div, abs_of_pos (pow_pos hη.1 3),
      div_le_iff₀ (pow_pos hη.1 3)]
    linarith only [oneHit_num_bound hη.1 hη.2.le, show (10 * η) * η ^ 3 = 10 * η ^ 4 by ring]
  have hmain := hnum.div (hden1.mul hden2) (by norm_num)
  rw [show (2 / 3 : ℝ) / (1 * 1) = 2 / 3 by norm_num] at hmain; refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
  have h1 : 1 - Real.exp (-η) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη.1))).ne'
  have h2 : Real.exp (u η) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (oneHit_u_pos_of_mem_Ioc ⟨hη.1, hη.2.le.trans (by norm_num)⟩))).ne'
  have h3 : 1 - Real.exp (u η) ≠ 0 := fun h ↦ h2 (by linarith only [h])
  rw [oneHitH_apply]
  change (num η / η ^ 3) / ((1 - Real.exp (-η)) / η * ((Real.exp (u η) - 1) / η)) =
    (-(1 / (1 - Real.exp (-η))) - 1 / (1 - Real.exp (u η))) / η
  dsimp only [num]; field_simp [hη.1.ne', h1, h2, h3]; ring

/-- Repaired limit `oneHitH η → 0` as `η ↓ 0` (`OptimalDesign.tex` L437). -/
theorem tendsto_oneHitH_nhdsGT_zero : Filter.Tendsto oneHitH (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_oneHitH_div_id.mul
    (continuousWithinAt_id.tendsto : Filter.Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0))
  simp only [id_eq, mul_zero] at h; refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η); rw [div_mul_cancel₀ _ hη.ne']

/-- Repaired evaluation at `η = 1`: `oneHitH 1 ∈ (1.7, 1.8)` (and in particular `oneHitH 1 < 2`,
correcting the preprint's `5.2263` at `L443`). -/
theorem oneHitH_one_mem_Ioo : oneHitH 1 ∈ Set.Ioo (17 / 10 : ℝ) (18 / 10 : ℝ) := by
  have he1_lo := Real.exp_neg_one_gt_d9; have he1_hi := Real.exp_neg_one_lt_d9
  have heu_lo := exp_lo (1 - 2 * Real.exp (-1)) 1.3023 0 0.2642 Real.exp_zero.ge
    (by linarith only [he1_hi])
  have heu_hi := exp_hi (1 - 2 * Real.exp (-1)) 1.3026 0 0.2643 Real.exp_zero.le
    (by linarith only [he1_lo])
  have ht1 : (-1.5821 : ℝ) < -(1 / (1 - Real.exp (-1))) ∧
      -(1 / (1 - Real.exp (-1))) < -1.5819 :=
    ⟨by rw [lt_neg, div_lt_iff₀ (by linarith only [he1_hi])]; linarith only [he1_hi],
      by rw [neg_lt, lt_div_iff₀ (by linarith only [he1_hi])]; linarith only [he1_lo]⟩
  have hneg : -(1 / (1 - Real.exp (2 - 2 * Real.exp (-1) - 1))) =
      1 / (Real.exp (1 - 2 * Real.exp (-1)) - 1) := by
    rw [← div_neg, show 2 - 2 * Real.exp (-1) - 1 = 1 - 2 * Real.exp (-1) by ring]; congr 1; ring
  have ht2 : (3.304 : ℝ) < -(1 / (1 - Real.exp (2 - 2 * Real.exp (-1) - 1))) ∧
      -(1 / (1 - Real.exp (2 - 2 * Real.exp (-1) - 1))) < 3.309 :=
    ⟨by rw [hneg, lt_div_iff₀ (by linarith only [heu_lo])]; linarith only [heu_hi],
      by rw [hneg, div_lt_iff₀ (by linarith only [heu_lo])]; linarith only [heu_lo]⟩
  rw [oneHitH_apply]; exact ⟨by linarith only [ht1.1, ht2.1], by linarith only [ht1.2, ht2.2]⟩

theorem oneHitH_one_lt_two : oneHitH 1 < 2 := lt_trans oneHitH_one_mem_Ioo.2 (by norm_num)

/-- Baseline response probability at `η_low = 0.5`: `1 - exp(-0.5) ≈ 0.3935` (`L452`). -/
theorem oneHitCDF_half_approx : |oneHitCDF (1 / 2) - 3935 / 10000| < 1 / 10000 := by
  have h := Real.exp_bound (x := -1 / 2) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  rw [oneHitCDF_eq_of_nonneg (by norm_num), show -(1 / 2 : ℝ) = -1 / 2 by ring, abs_lt]
  have h' := abs_le.mp h; constructor <;> linarith only [h'.1, h'.2]

/-! ### 3. Weibull Link (`L467–479`) -/

/-- Weibull link linear-type predictor `η(x) = β₀ + β₁ * x^α` (`L467`). -/
noncomputable def weibullPredictor (β₀ β₁ α x : ℝ) : ℝ := β₀ + β₁ * x ^ α
theorem weibullPredictor_def : weibullPredictor = fun β₀ β₁ α x ↦ β₀ + β₁ * x ^ α := by rfl
@[simp] theorem weibullPredictor_apply (β₀ β₁ α x : ℝ) :
    weibullPredictor β₀ β₁ α x = β₀ + β₁ * x ^ α := by rfl

/-- Weibull dose-response probability `1 - exp(-(β₀ + β₁ * x^α))` (`L467`). -/
noncomputable def weibullDoseResponse (β₀ β₁ α x : ℝ) : ℝ :=
  1 - Real.exp (-(weibullPredictor β₀ β₁ α x))
theorem weibullDoseResponse_def :
    weibullDoseResponse = fun β₀ β₁ α x ↦ 1 - Real.exp (-(weibullPredictor β₀ β₁ α x)) := by rfl
@[simp] theorem weibullDoseResponse_apply (β₀ β₁ α x : ℝ) :
    weibullDoseResponse β₀ β₁ α x = 1 - Real.exp (-(weibullPredictor β₀ β₁ α x)) := by rfl

theorem weibullDoseResponse_eq_oneHitCDF {β₀ β₁ α x : ℝ} (hη : 0 ≤ weibullPredictor β₀ β₁ α x) :
    weibullDoseResponse β₀ β₁ α x = oneHitCDF (weibullPredictor β₀ β₁ α x) := by
  rw [weibullDoseResponse_apply, oneHitCDF_eq_of_nonneg hη]

theorem weibullDoseResponse_eq_cdf_weibullMeasure {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    weibullDoseResponse 0 1 α x = cdf (weibullMeasure α 1) x := by
  rw [weibullDoseResponse_apply, weibullPredictor_apply, zero_add, one_mul,
    cdf_weibullMeasure_eq hα one_pos, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim,
    div_one]

theorem weibullMeasure_one_one_eq_expMeasure : weibullMeasure 1 1 = expMeasure 1 := by simp

theorem weibullPDFReal_one_one_eq_oneHitDensity_of_pos {x : ℝ} (hx : 0 < x) :
    weibullPDFReal 1 1 x = oneHitDensity x := by
  rw [weibullPDFReal_of_pos one_pos one_pos hx, oneHitDensity_eq_of_nonneg hx.le, div_one,
    sub_self, Real.rpow_zero, Real.rpow_one, one_mul, one_mul, div_one]

end Papers.arxiv_2209_13191
