module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_04621.Defs
public import Papers.arxiv_2205_04621.ExampleLogDensity
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2205_04621.EntropicCLT
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# KL Divergence Rate `D(X_{(np)} || G_{n,p}) = Θ(1 / n)` for Example 2 (`eq:Den1`)

This module bridges the `K₁ + K₂ + K₃ = Θ(1 / n)` asymptotic for `logDensityExMeasure`
(`Papers.«arxiv-2205.04621».ExampleLogDensity`) to the exact Kullback--Leibler divergence
`klDiv ((betaMeasure k (n + 1 - k)).map logDensityExMeasure.quantile) (gaussianApprox ...)`
and its i.i.d. order-statistic law (`ISIT_2021_Extended_v4.tex:544, 1643`), showing that
`D(X_{(np)} || G_{n,p}) = Θ(1 / n)` even though `logDensityEx ∉ L^m` for every `m > 1`.
-/

public section

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_04621

private lemma logDensityEx_pos_of_mem {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.exp (-1)) :
    0 < logDensityEx x := by
  rw [logDensityEx_of_mem hx0 hx1]
  have hlog : Real.log x < -1 := by simpa using Real.log_lt_log hx0 hx1
  have hsq : 0 < (Real.log x) ^ 2 := sq_pos_of_neg (by linarith)
  positivity

/-- Exact KL decomposition (`eq:IntStep`) for `logDensityExMeasure` (`2 ≤ k < n`):
`D(X_{(k)} || G_{n,p}) = K₁ + K₂ + K₃`, even though `logDensityEx ∉ L²`. -/
theorem klDiv_logDensityEx_eq_klGap_sum {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map logDensityExMeasure.quantile)
        (gaussianApprox logDensityEx logDensityExMeasure n p) : EReal) =
      ((klGapK1 n k p + klGapK2 logDensityExMeasure logDensityEx n k p +
        klGapK3 logDensityExMeasure logDensityEx n k p : ℝ) : EReal) := by
  have _ : IsProbabilityMeasure logDensityExMeasure := isProbabilityMeasure_logDensityExMeasure
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ)
  set B : ℝ := 1 / beta α β
  have hB_pos : 0 < B := one_div_pos.mpr (beta_pos hk_pos hnk_pos)
  have hint_f : Integrable logDensityEx volume :=
    integrable_of_eq_withDensity logDensityExMeasure_def measurable_logDensityEx.aemeasurable
      (ae_of_all _ logDensityEx_nonneg)
  let C : ℝ := B * (max (Real.log B) 0 + 1)
  have hC_nn : 0 ≤ C := mul_nonneg hB_pos.le (by positivity)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hkn_real : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  refine klDiv_betaMeasure_quantile_eq_klGap_sum_of_upper logDensityEx_nonneg
    measurable_logDensityEx.aestronglyMeasurable logDensityExMeasure_def (by omega) hkn.le
    (r := 2) (by norm_num) (integrable_abs_rpow_logDensityExMeasure (by norm_num))
    (by linarith) (by linarith)
    hp0 hp1 (by rw [logDensityEx_comp_quantile hp0 hp1]; positivity)
    ⟨fun x ↦ C * logDensityEx x, hint_f.const_mul C, fun x ↦ mul_nonneg hC_nn
      (logDensityEx_nonneg x), ae_of_all _ fun x ↦ ?_⟩
  by_cases hx : 0 < x ∧ x < Real.exp (-1)
  · obtain ⟨hx0, hx1⟩ := hx
    have hlog_lt : Real.log x < -1 := by simpa using Real.log_lt_log hx0 hx1
    have hneg_log : 1 < -Real.log x := by linarith
    have hu0 : 0 < -1 / Real.log x := by
      rw [show (-1 : ℝ) / Real.log x = 1 / (-Real.log x) by ring]; positivity
    have hu1 : -1 / Real.log x < 1 := by
      rw [show (-1 : ℝ) / Real.log x = 1 / (-Real.log x) by ring, div_lt_one (by positivity)]
      exact hneg_log
    have hcdf : cdf logDensityExMeasure x = -1 / Real.log x := by
      rw [cdf_logDensityExMeasure_eq]; split_ifs <;> linarith
    set ρx : ℝ := betaPDFReal α β (cdf logDensityExMeasure x) * logDensityEx x
    have hpdf_eq : betaPDFReal α β (cdf logDensityExMeasure x) =
        B * (-1 / Real.log x) ^ (α - 1) * (1 - (-1 / Real.log x)) ^ (β - 1) := by
      rw [hcdf, betaPDFReal, ite_eq_left ⟨hu0, hu1⟩]
    have h1 : (-1 / Real.log x) ^ (α - 1) ≤ 1 / (-Real.log x) := by
      have ha1 : (1 : ℝ) ≤ α - 1 := by
        have : (2 : ℝ) ≤ α := Nat.cast_le.mpr hk
        linarith
      calc (-1 / Real.log x) ^ (α - 1) ≤ (-1 / Real.log x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le ha1
        _ = 1 / (-Real.log x) := by rw [Real.rpow_one]; ring
    have h2 : (1 - (-1 / Real.log x)) ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one (sub_pos.mpr hu1).le (by linarith)
        (by have : (1 : ℝ) ≤ β := Nat.one_le_cast.mpr (by omega); linarith)
    have hρ_pos : 0 < ρx :=
      mul_pos (hcdf ▸ betaPDFReal_pos hu0 hu1 hk_pos hnk_pos) (logDensityEx_pos_of_mem hx0 hx1)
    have hρ_le_cube : ρx ≤ B / (x * (-Real.log x) ^ 3) := by
      dsimp only [ρx]
      rw [hpdf_eq, logDensityEx_of_mem hx0 hx1]
      have hprod : (-1 / Real.log x) ^ (α - 1) * (1 - (-1 / Real.log x)) ^ (β - 1) ≤
          1 / (-Real.log x) * 1 :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (sub_pos.mpr hu1).le _) (by positivity)
      calc B * (-1 / Real.log x) ^ (α - 1) * (1 - (-1 / Real.log x)) ^ (β - 1) *
            (1 / (x * (Real.log x) ^ 2))
          = B * ((-1 / Real.log x) ^ (α - 1) * (1 - (-1 / Real.log x)) ^ (β - 1)) *
              (1 / (x * (Real.log x) ^ 2)) := by ring
        _ ≤ B * (1 / (-Real.log x) * 1) * (1 / (x * (Real.log x) ^ 2)) := by gcongr
        _ = B / (x * (-Real.log x) ^ 3) := by ring
    rcases le_or_gt ρx 1 with hρ1 | hρ1
    · exact (mul_nonpos_of_nonneg_of_nonpos hρ_pos.le (Real.log_nonpos hρ_pos.le hρ1)).trans
        (mul_nonneg hC_nn (logDensityEx_nonneg x))
    · have hcube_ge1 : (1 : ℝ) ≤ (-Real.log x) ^ 3 := one_le_pow₀ hneg_log.le
      have hcube_ge_sq : (Real.log x) ^ 2 ≤ (-Real.log x) ^ 3 := by
        rw [← neg_sq (Real.log x)]; nlinarith [sq_nonneg (-Real.log x)]
      have hρ_le_inv : ρx ≤ B * x⁻¹ := by
        refine hρ_le_cube.trans ?_
        have h1 : B / (x * (-Real.log x) ^ 3) ≤ B / x :=
          div_le_div_of_nonneg_left hB_pos.le hx0 (le_mul_of_one_le_right hx0.le hcube_ge1)
        exact h1.trans_eq (by dsimp [B]; ring)
      have hlog_le : Real.log ρx ≤ max (Real.log B) 0 + (-Real.log x) := by
        have h1 := Real.log_le_log hρ_pos hρ_le_inv
        rw [Real.log_mul hB_pos.ne' (inv_ne_zero hx0.ne'), Real.log_inv] at h1
        linarith [le_max_left (Real.log B) 0]
      have hlog_neg : Real.log x < 0 := by linarith
      have hcube_le_f : B / (x * (-Real.log x) ^ 3) ≤ B * logDensityEx x := by
        rw [logDensityEx_of_mem hx0 hx1, mul_one_div]
        exact div_le_div_of_nonneg_left hB_pos.le (mul_pos hx0 (sq_pos_of_neg hlog_neg))
          (mul_le_mul_of_nonneg_left hcube_ge_sq hx0.le)
      calc ρx * Real.log ρx
          ≤ (B / (x * (-Real.log x) ^ 3)) * (max (Real.log B) 0 + (-Real.log x)) :=
            mul_le_mul hρ_le_cube hlog_le (Real.log_nonneg hρ1.le) (by positivity)
        _ = (B / (x * (-Real.log x) ^ 3)) * max (Real.log B) 0 +
              B / (x * (Real.log x) ^ 2) := by
            field_simp [hx0.ne', hlog_lt.ne]; ring
        _ ≤ (B * logDensityEx x) * max (Real.log B) 0 + B * logDensityEx x := by
            gcongr; rw [logDensityEx_of_mem hx0 hx1, mul_one_div]
        _ = C * logDensityEx x := by dsimp [C]; ring
  · rw [logDensityEx_of_notMem hx, mul_zero, zero_mul]
    exact mul_nonneg hC_nn (logDensityEx_nonneg x)

/-- Real-valued KL decomposition `D(X_{(k)} || G_{n,p}).toReal = K₁ + K₂ + K₃` for
`logDensityExMeasure` (`2 ≤ k < n`). -/
theorem toReal_klDiv_logDensityEx_eq_klGap_sum {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map logDensityExMeasure.quantile)
        (gaussianApprox logDensityEx logDensityExMeasure n p)).toReal =
      klGapK1 n k p + klGapK2 logDensityExMeasure logDensityEx n k p +
        klGapK3 logDensityExMeasure logDensityEx n k p := by
  have h := klDiv_logDensityEx_eq_klGap_sum hk hkn hp0 hp1
  have hne : klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map logDensityExMeasure.quantile)
      (gaussianApprox logDensityEx logDensityExMeasure n p) ≠ ⊤ :=
    fun htop ↦ EReal.coe_ne_top _ (by rw [htop, EReal.coe_ennreal_top] at h; exact h.symm)
  rw [← EReal.coe_ennreal_toReal hne] at h
  exact EReal.coe_eq_coe_iff.mp h

/-- Example 2 (`eq:Den1`, `ISIT_2021_Extended_v4.tex:544,1643`): although `logDensityEx ∉ L^m` for
all `m > 1` (violating Theorem 1 Condition (1)), the KL divergence satisfies
`D(X_{(m * a)} || G_{m * b, a / b}) = Θ(1 / (m * b))` along rational sequences `0 < a < b`. -/
theorem klDiv_logDensityEx_toReal_isTheta_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦
      (klDiv ((betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)).map
          logDensityExMeasure.quantile)
        (gaussianApprox logDensityEx logDensityExMeasure (m * b) p)).toReal) =Θ[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) := by
  intro p
  have hb : 0 < b := lt_trans ha hab
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hp1 : p < 1 := (div_lt_one (Nat.cast_pos.mpr hb)).2 (Nat.cast_lt.mpr hab)
  have hev : (fun m : ℕ ↦
      (klDiv ((betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)).map
          logDensityExMeasure.quantile)
        (gaussianApprox logDensityEx logDensityExMeasure (m * b) p)).toReal) =ᶠ[atTop]
      (fun m : ℕ ↦ klGapK1 (m * b) (m * a) p +
        klGapK2 logDensityExMeasure logDensityEx (m * b) (m * a) p +
        klGapK3 logDensityExMeasure logDensityEx (m * b) (m * a) p) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact toReal_klDiv_logDensityEx_eq_klGap_sum (Nat.mul_le_mul hm ha)
      (Nat.mul_lt_mul_of_pos_left hab (by omega)) hp0 hp1
  have hth := klGap_sum_logDensityEx_isTheta_rational ha hab
  exact ⟨hth.1.congr' hev.symm EventuallyEq.rfl, hth.2.congr' EventuallyEq.rfl hev.symm⟩

/-- `iIndepFun` order-statistic form of Example 2 (`eq:Den1`): for `n = m * b` i.i.d. observations
with law `logDensityExMeasure`, `D(X_{(m * a)} || G_{m * b, a / b}) = Θ(1 / (m * b))`. -/
theorem klDiv_iIndepFun_logDensityEx_toReal_isTheta_rational {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X Q)
    (hlaw : ∀ i, HasLaw (X i) logDensityExMeasure Q) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦
      (klDiv
        (if h : 1 ≤ m then
          Q.map (fun ω ↦ orderStatistic
            ⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos h ha) zero_lt_one).trans
              (Nat.mul_lt_mul_of_pos_left hab h)⟩
            (fun i : Fin (m * b) ↦ X i ω))
        else 0)
        (gaussianApprox logDensityEx logDensityExMeasure (m * b) p)).toReal) =Θ[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) := by
  intro p
  have _ : IsProbabilityMeasure logDensityExMeasure := isProbabilityMeasure_logDensityExMeasure
  have hev : (fun m : ℕ ↦
      (klDiv
        (if h : 1 ≤ m then
          Q.map (fun ω ↦ orderStatistic
            ⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos h ha) zero_lt_one).trans
              (Nat.mul_lt_mul_of_pos_left hab h)⟩
            (fun i : Fin (m * b) ↦ X i ω))
        else 0)
        (gaussianApprox logDensityEx logDensityExMeasure (m * b) p)).toReal) =ᶠ[atTop]
      (fun m : ℕ ↦
        (klDiv ((betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)).map
            logDensityExMeasure.quantile)
          (gaussianApprox logDensityEx logDensityExMeasure (m * b) p)).toReal) := by
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hc1 : ((⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos hm1 ha) zero_lt_one).trans
        (Nat.mul_lt_mul_of_pos_left hab hm1)⟩ : Fin (m * b)) : ℝ) + 1 = ((m * a : ℕ) : ℝ) := by
      have hpos : 1 ≤ m * a := Nat.mul_pos hm1 ha
      simp only [Nat.cast_sub hpos, Nat.cast_one]
      ring
    have hc2 : ((m * b : ℕ) : ℝ) -
        ((⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos hm1 ha) zero_lt_one).trans
          (Nat.mul_lt_mul_of_pos_left hab hm1)⟩ : Fin (m * b)) : ℝ) =
        ((m * b + 1 - m * a : ℕ) : ℝ) := by
      have hpos : 1 ≤ m * a := Nat.mul_pos hm1 ha
      have hle : m * a ≤ m * b + 1 := (Nat.mul_le_mul_left m hab.le).trans (Nat.le_succ _)
      rw [Nat.cast_sub hle]
      simp only [Nat.cast_sub hpos, Nat.cast_one, Nat.cast_add]
      ring
    rw [dite_eq_left hm1,
      (hasLaw_orderStatistic_iid_map_betaMeasure_quantile (hindep.precomp Fin.val_injective)
        (fun i ↦ hlaw i) ⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos hm1 ha) zero_lt_one).trans
          (Nat.mul_lt_mul_of_pos_left hab hm1)⟩).map_eq, hc1, hc2]
  have hth := klDiv_logDensityEx_toReal_isTheta_rational ha hab
  exact ⟨hth.1.congr' hev.symm EventuallyEq.rfl, hth.2.congr' EventuallyEq.rfl hev.symm⟩

end Papers.arxiv_2205_04621
