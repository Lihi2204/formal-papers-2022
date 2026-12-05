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

public import Papers.arxiv_2205_04621.Defs
public import Papers.arxiv_2205_04621.MomentBounds
public import Papers.arxiv_2205_04621.QuantileCalculus

import PaperLib.Probability.Distributions.LogBeta
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Quantile Estimation MSE Error Bounds and `K₂ = O(1 / √n)`

Formalizes the quantile MSE analysis from `arXiv:2205.04621v1`:
1. Exact MSE identity for `Uniform(0, 1)` (`rem:Uni`, `ISIT_2021_Extended_v4.tex:397-412`).
2. Counterexample refuting literal `lem:term_T2` (`lem:termT2_1`) on `Uniform(0, 1)`.
3. Sharp repaired non-asymptotic MSE upper and lower bounds (`quantile_mse_le_repaired`,
   `quantile_mse_ge_repaired`) plus `O(1 / n^{3/2})` remainder (`quantile_mse_remainder_isBigO`).
4. `cor:T2asymptotic`: `klGapK2 = O(1 / √n)` (`klGapK2_isBigO_of_bounded_offset`, `_floor`,
   `_rational`).

## Source formalization notes

In `lem:termT2_1` (`ISIT_2021_Extended_v4.tex:381-390,1065-1075`), the proof absorbed
`4 * (F⁻¹(p))^2 * exp(-(n+2)(ε - p/(n+1))^2)` and `(f(F⁻¹(p)))⁻¹ ^ 2 * p^2 / (n+1)^2` into
`C_{p,ε} * O(1/n^{3/2})`. For `Uniform(0, 1)`, `C_{p,ε} = 0` on `[1/4, 3/4]`, making the literal
inequality false (`not_lem_term_T2_paper_uniform`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_04621

private lemma integrable_fun_add {f g : ℝ → ℝ} {μ : Measure ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_fun_sub {f g : ℝ → ℝ} {μ : Measure ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma orderStat_beta_props {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (0 : ℝ) < (k : ℝ) ∧ (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) ∧
      (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 ∧
      IsProbabilityMeasure (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hkn))
  exact ⟨hk_pos, hnk_pos, by rw [Nat.cast_sub (by omega : k ≤ n + 1)]; push_cast; ring,
    isProbabilityMeasureBeta hk_pos hnk_pos⟩

private lemma integrable_abs_sub_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ)
    (m : ℕ) : Integrable (fun u : ℝ ↦ |u - p| ^ m) (betaMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  refine Integrable.mono' (integrable_const ((1 + |p|) ^ m)) (by fun_prop) ?_
  filter_upwards [ae_mem_Icc_betaMeasure α β] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub u p).trans ?_) m
  gcongr; rw [abs_of_nonneg hu.1]; exact hu.2

private lemma integrable_sub_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ)
    (m : ℕ) : Integrable (fun u : ℝ ↦ (u - p) ^ m) (betaMeasure α β) :=
  (integrable_abs_sub_pow_betaMeasure hα hβ p m).mono' (by fun_prop)
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_pow])

private lemma integral_mul_le_sqrt_mul_sqrt {ν : Measure ℝ} {f g : ℝ → ℝ}
    (hf2 : Integrable (fun u ↦ f u ^ 2) ν) (hg2 : Integrable (fun u ↦ g u ^ 2) ν)
    (hfg : Integrable (fun u ↦ f u * g u) ν) :
    ∫ u, f u * g u ∂ν ≤ Real.sqrt (∫ u, f u ^ 2 ∂ν) * Real.sqrt (∫ u, g u ^ 2 ∂ν) := by
  set A := ∫ u, f u ^ 2 ∂ν; set B := ∫ u, g u ^ 2 ∂ν; set C := ∫ u, f u * g u ∂ν
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have h0 := integral_nonneg (μ := ν) fun u ↦ sq_nonneg (t * f u - g u)
    rwa [show (fun u ↦ (t * f u - g u) ^ 2) =
        fun u ↦ t ^ 2 * f u ^ 2 - 2 * t * (f u * g u) + g u ^ 2 by ext; ring,
      integral_add (integrable_fun_sub (hf2.const_mul _) (hfg.const_mul _)) hg2,
      integral_sub (hf2.const_mul _) (hfg.const_mul _), integral_const_mul,
      integral_const_mul] at h0
  rw [← Real.sqrt_mul hA]; refine Real.le_sqrt_of_sq_le ?_
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hC : C = 0 := by_contra fun hC ↦ by
      have h := hquad ((B + 1) / (2 * C))
      rw [show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp [hC], ← hA0] at h; linarith
    simp [← hA0, hC]
  · have hm := mul_le_mul_of_nonneg_right (hquad (C / A)) hA
    rw [show ((C / A) ^ 2 * A - 2 * (C / A) * C + B) * A = A * B - C ^ 2 by
      field_simp [hA_pos.ne']; ring] at hm; linarith

private lemma exp_neg_le_div_pow {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 0 < m) :
    Real.exp (-y) ≤ (m : ℝ) ^ m / y ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : (y / m) ^ m ≤ Real.exp y :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (y / m)]) m).trans_eq
      ((Real.exp_nat_mul _ m).symm.trans (by congr 1; field_simp))
  rw [div_pow, div_le_iff₀ (by positivity)] at hpow
  rw [Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos y) (by positivity), one_mul]
  linarith

/-! ### 1. Uniform `(0, 1)` Quantile Identities and Exact MSE (`rem:Uni`) -/

/-- The CDF of `uniformMeasure 0 1` equals `x` on `[0, 1]`. -/
theorem cdf_uniformMeasure_zero_one_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cdf (uniformMeasure (0 : ℝ) 1) x = x := by
  rw [cdf_uniformMeasure zero_lt_one]; split_ifs with h0 h1 <;>
    [exact (le_antisymm h0 hx.1).symm; exact (le_antisymm hx.2 h1).symm; ring]

/-- On `(0, 1)`, the quantile function of `uniformMeasure 0 1` is the identity. -/
theorem quantile_uniformMeasure_zero_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (uniformMeasure (0 : ℝ) 1).quantile u = u := by
  refine Measure.quantile_eq_of_cdf_eq (uniformMeasure (0 : ℝ) 1) (fun x hx y hy _ ↦ ?_)
    (cdf_uniformMeasure_zero_one_mem ⟨hu0.le, hu1.le⟩) ⟨hu0, hu1⟩
  have hmem : ∀ z, cdf (uniformMeasure (0 : ℝ) 1) z ∈ Ioo (0 : ℝ) 1 → z ∈ Ioo (0 : ℝ) 1 :=
    fun z hz ↦ by rw [cdf_uniformMeasure zero_lt_one] at hz; split_ifs at hz with h0 h1 <;>
      [linarith [hz.1]; linarith [hz.2]; exact ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩]
  have hx01 := hmem x hx; have hy01 := hmem y hy
  rwa [cdf_uniformMeasure_zero_one_mem ⟨hx01.1.le, hx01.2.le⟩,
    cdf_uniformMeasure_zero_one_mem ⟨hy01.1.le, hy01.2.le⟩]

/-- General bias-variance MSE decomposition for `betaMeasure α β` (`α, β > 0`). -/
theorem integral_sub_sq_eq_var_add_bias_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ) :
    ∫ u : ℝ, (u - p) ^ 2 ∂betaMeasure α β =
      Var[id; betaMeasure α β] + (α / (α + β) - p) ^ 2 := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  set m := α / (α + β); have hm_eq := integral_id_betaMeasure hα hβ
  have h2 := integrable_sub_pow_betaMeasure hα hβ m 2
  have h1 : Integrable (fun u : ℝ ↦ 2 * (m - p) * (u - m)) (betaMeasure α β) := by
    simpa only [pow_one] using (integrable_sub_pow_betaMeasure hα hβ m 1).const_mul (2 * (m - p))
  have hzero : ∫ u : ℝ, (u - m) ∂betaMeasure α β = 0 := by
    rw [integral_sub (by simpa only [pow_one] using integrable_pow_betaMeasure hα hβ 1)
      (integrable_const m), hm_eq, integral_const]; simp [m]
  rw [show (fun u : ℝ ↦ (u - p) ^ 2) =
      fun u ↦ (u - m) ^ 2 + 2 * (m - p) * (u - m) + (m - p) ^ 2 by ext; ring,
    integral_add (integrable_fun_add h2 h1) (integrable_const _), integral_add h2 h1,
    integral_const_mul, hzero, mul_zero, add_zero, integral_const,
    variance_eq_integral measurable_id.aemeasurable]
  simp [m, hm_eq]

/-- Exact uniform quantile MSE identity (`rem:Uni`, `ISIT_2021_Extended_v4.tex:397-412`). -/
theorem uniformMeasure_quantile_mse_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u : ℝ, ((uniformMeasure (0 : ℝ) 1).quantile u -
        (uniformMeasure (0 : ℝ) 1).quantile p) ^ 2
      ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
      Var[id; betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] +
        ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2 := by
  obtain ⟨hk_pos, hnk_pos, hsum, _⟩ := orderStat_beta_props hk hkn
  have hae : (fun u : ℝ ↦ ((uniformMeasure (0 : ℝ) 1).quantile u -
        (uniformMeasure (0 : ℝ) 1).quantile p) ^ 2) =ᵐ[betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)]
      fun u : ℝ ↦ (u - p) ^ 2 := by
    filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    rw [quantile_uniformMeasure_zero_one hu.1 hu.2, quantile_uniformMeasure_zero_one hp0 hp1]
  rw [integral_congr_ae hae, integral_sub_sq_eq_var_add_bias_sq hk_pos hnk_pos p, hsum]

/-- Exact bias term `p^2 / (n + 1)^2` along rational subsequences `n = m * b`, `k = m * a`
(`rem:Uni`, `ISIT_2021_Extended_v4.tex:404`). -/
theorem uniformMeasure_quantile_mse_eq_rational {a b m : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 1 ≤ m) :
    let p := (a : ℝ) / (b : ℝ); let n := m * b; let k := m * a
    ∫ u : ℝ, ((uniformMeasure (0 : ℝ) 1).quantile u -
        (uniformMeasure (0 : ℝ) 1).quantile p) ^ 2
      ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
      Var[id; betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] + p ^ 2 / ((n : ℝ) + 1) ^ 2 := by
  intro p n k; have hb : 0 < b := lt_trans ha hab
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one (by positivity)]; exact_mod_cast hab
  rw [uniformMeasure_quantile_mse_eq (Nat.mul_pos hm ha) (Nat.mul_le_mul_left m hab.le) hp0 hp1,
    show ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2 = p ^ 2 / ((n : ℝ) + 1) ^ 2 by
      dsimp [p, n, k]; push_cast
      field_simp [show (b : ℝ) ≠ 0 by positivity, show (m : ℝ) * b + 1 ≠ 0 by positivity]; ring]

/-! ### 2. Counterexample to Literal `lem:term_T2` (`lem:termT2_1`) -/

/-- Open-interval density `1_{(0, 1)}` for `Uniform(0, 1)`. -/
@[expose] noncomputable def uniformDensity (x : ℝ) : ℝ :=
  Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x

/-- Definitional characterization of `uniformDensity`. -/
theorem uniformDensity_def :
    uniformDensity = Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := rfl

/-- Value of `uniformDensity` inside `(0, 1)`. -/
@[simp] theorem uniformDensity_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    uniformDensity x = 1 := by rw [uniformDensity_def, Set.indicator_of_mem hx]

/-- Value of `uniformDensity` outside `(0, 1)`. -/
@[simp] theorem uniformDensity_of_notMem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    uniformDensity x = 0 := by rw [uniformDensity_def, Set.indicator_of_notMem hx]

private theorem uniformDensity_deriv_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt uniformDensity 0 x ∧ deriv uniformDensity x = 0 := by
  have hd : HasDerivAt uniformDensity 0 x := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ uniformDensity_of_mem hy)
  exact ⟨hd, hd.deriv⟩

/-- For every `p ∈ (0, 1)`, `uniformMeasure 0 1` with `uniformDensity` satisfies
`HasRegularQuantileDensity`. -/
theorem hasRegularQuantileDensity_uniformMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasRegularQuantileDensity (uniformMeasure (0 : ℝ) 1) uniformDensity p := by
  refine ⟨isProbabilityMeasure_uniformMeasure zero_lt_one,
    fun x ↦ by rw [uniformDensity_def]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    ?_, ?_, ?_, ?_⟩
  · rw [uniformMeasure_eq_withDensity]; refine withDensity_congr_ae ?_
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by rw [ae_iff]; simp] with x hx1
    rw [uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [uniformDensity_of_mem hx, uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]; norm_num
    · rw [uniformDensity_of_notMem hx,
        uniformPDFReal_of_notMem fun ⟨h1, h2⟩ ↦ hx ⟨h1, lt_of_le_of_ne h2 hx1⟩]
  · rw [quantile_uniformMeasure_zero_one hp0 hp1, uniformDensity_of_mem ⟨hp0, hp1⟩]
    exact one_ne_zero
  · refine ⟨Ioo (0 : ℝ) 1, isOpen_Ioo.mem_nhds ?_, fun x hx ↦
      (uniformDensity_deriv_of_mem hx).1.differentiableAt⟩
    rw [quantile_uniformMeasure_zero_one hp0 hp1]; exact ⟨hp0, hp1⟩
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) p).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with t ht
    rw [quantile_uniformMeasure_zero_one ht.1 ht.2, (uniformDensity_deriv_of_mem ht).2]

/-- On `[1 / 4, 3 / 4]`, `quantileSecondDerivSup` for `Uniform(0, 1)` vanishes identically. -/
theorem quantileSecondDerivSup_uniformMeasure_half_quarter :
    quantileSecondDerivSup (uniformMeasure (0 : ℝ) 1) uniformDensity (1 / 2) (1 / 4) = 0 := by
  rw [quantileSecondDerivSup_def]
  have himg : (fun t ↦ |deriv uniformDensity ((uniformMeasure (0 : ℝ) 1).quantile t) /
      (uniformDensity ((uniformMeasure (0 : ℝ) 1).quantile t)) ^ 3|) ''
      Icc ((1 / 2 : ℝ) - 1 / 4) ((1 / 2 : ℝ) + 1 / 4) = (fun _ : ℝ ↦ (0 : ℝ)) ''
      Icc ((1 / 2 : ℝ) - 1 / 4) ((1 / 2 : ℝ) + 1 / 4) := Set.image_congr fun t ht ↦ by
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [quantile_uniformMeasure_zero_one ht01.1 ht01.2, (uniformDensity_deriv_of_mem ht01).2,
      zero_div, abs_zero]
  have hne : (Icc ((1 / 2 : ℝ) - 1 / 4) ((1 / 2 : ℝ) + 1 / 4)).Nonempty :=
    ⟨1 / 2, by norm_num, by norm_num⟩
  rw [himg, hne.image_const (0 : ℝ), csSup_singleton]

/-- Counterexample refuting literal `lem:termT2_1` (`ISIT_2021_Extended_v4.tex:381-390`) on
`Uniform(0, 1)` at `p = 1 / 2`, `ε = 1 / 4`, `n = 2 * m`, `k = m`. -/
theorem not_lem_term_T2_paper_uniform :
    ∀ r : ℕ → ℝ, r =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) →
      ∃ m : ℕ, 1 ≤ m ∧
        4 * Real.sqrt (∫ u : ℝ, ((uniformMeasure (0 : ℝ) 1).quantile u) ^ 4
              ∂betaMeasure (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ)) *
            Real.exp (-((2 * m : ℝ) + 2) *
              (1 / 4 - (1 / 2 : ℝ) / ((2 * m : ℝ) + 1)) ^ 2) +
          Var[id; betaMeasure (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ)] /
            (uniformDensity ((uniformMeasure (0 : ℝ) 1).quantile (1 / 2))) ^ 2 +
          quantileSecondDerivSup (uniformMeasure (0 : ℝ) 1) uniformDensity (1 / 2) (1 / 4) *
            r (2 * m) <
        ∫ u : ℝ, ((uniformMeasure (0 : ℝ) 1).quantile u -
            (uniformMeasure (0 : ℝ) 1).quantile (1 / 2)) ^ 2
          ∂betaMeasure (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ) := by
  intro r _hr; refine ⟨200000000, by omega, ?_⟩
  set m : ℕ := 200000000; set ν := betaMeasure (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ)
  obtain ⟨_, _, _, _⟩ := orderStat_beta_props (n := 2 * m) (k := m) (by omega) (by omega)
  have hlhs : ∫ u : ℝ, ((uniformMeasure (0 : ℝ) 1).quantile u -
          (uniformMeasure (0 : ℝ) 1).quantile (1 / 2)) ^ 2 ∂ν =
      Var[id; ν] + 1 / (4 * (2 * (m : ℝ) + 1) ^ 2) := by
    rw [uniformMeasure_quantile_mse_eq (by omega) (by omega) (by norm_num) (by norm_num),
      show ((m : ℝ) / (((2 * m : ℕ) : ℝ) + 1) - 1 / 2) ^ 2 = 1 / (4 * (2 * (m : ℝ) + 1) ^ 2) by
        push_cast; field_simp [show 2 * (m : ℝ) + 1 ≠ 0 by positivity]; ring]
  have hae : ∀ᵐ u : ℝ ∂ν, ((uniformMeasure (0 : ℝ) 1).quantile u) ^ 4 ≤ 1 := by
    filter_upwards [ae_mem_Ioo_betaMeasure (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ)] with u hu
    rw [quantile_uniformMeasure_zero_one hu.1 hu.2]; exact pow_le_one₀ hu.1.le hu.2.le
  have hq4_le : ∫ u : ℝ, ((uniformMeasure (0 : ℝ) 1).quantile u) ^ 4 ∂ν ≤ 1 :=
    (integral_mono_ae (Integrable.mono' (integrable_const (1 : ℝ))
      ((uniformMeasure (0 : ℝ) 1).measurable_quantile.pow_const 4).aestronglyMeasurable
      (hae.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (by positivity)])) (integrable_const 1)
      hae).trans_eq (by simp)
  have hexp_le : Real.exp (-((2 * (m : ℝ)) + 2) *
        (1 / 4 - (1 / 2 : ℝ) / ((2 * (m : ℝ)) + 1)) ^ 2) ≤
      27 / ((2 * (m : ℝ) + 2) / 64) ^ 3 := by
    have hdiv : (1 / 2 : ℝ) / ((2 * (m : ℝ)) + 1) ≤ 1 / 8 :=
      (div_le_iff₀ (by positivity)).2 (by norm_num [m])
    have hsq : (1 / 64 : ℝ) ≤ (1 / 4 - (1 / 2 : ℝ) / ((2 * (m : ℝ)) + 1)) ^ 2 := by nlinarith
    simpa only [Nat.cast_ofNat, show (3 : ℝ) ^ 3 = 27 by norm_num] using
      (Real.exp_le_exp.mpr (by nlinarith : -((2 * (m : ℝ)) + 2) *
        (1 / 4 - (1 / 2 : ℝ) / ((2 * (m : ℝ)) + 1)) ^ 2 ≤ -((2 * (m : ℝ) + 2) / 64))).trans
        (exp_neg_le_div_pow (by positivity : 0 < (2 * (m : ℝ) + 2) / 64) (m := 3) (by norm_num))
  rw [hlhs, quantileSecondDerivSup_uniformMeasure_half_quarter, zero_mul, add_zero,
    quantile_uniformMeasure_zero_one (by norm_num) (by norm_num),
    uniformDensity_of_mem ⟨by norm_num, by norm_num⟩, one_pow, div_one]
  have h4exp := mul_le_mul (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hq4_le).trans_eq
    Real.sqrt_one) zero_le_four) hexp_le (Real.exp_pos _).le (by positivity)
  linarith [show 4 * (27 / ((2 * (m : ℝ) + 2) / 64) ^ 3) < 1 / (4 * (2 * (m : ℝ) + 1) ^ 2) by
    dsimp [m]; norm_num]

/-! ### 3. Sharp Repaired `lem:term_T2` -/

private lemma integrable_quantile_sub_sq {μ : Measure ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p : ℝ) (hint4 : Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 4) (betaMeasure α β)) :
    Integrable (fun u : ℝ ↦ (μ.quantile u - μ.quantile p) ^ 2) (betaMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  refine Integrable.mono'
    (integrable_fun_add (hint4.const_mul 2) (integrable_const (2 + 2 * (μ.quantile p) ^ 2)))
    ((μ.measurable_quantile.sub measurable_const).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ((μ.quantile u) ^ 2 - 1), sq_nonneg (μ.quantile u + μ.quantile p)])

private lemma sqrt_orderStat_compl_Icc_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {p ε : ℝ} (hε : 0 ≤ ε) (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε) :
    (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).real (Icc (p - ε) (p + ε))ᶜ ≤
      2 * Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) ∧
    Real.sqrt ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).real (Icc (p - ε) (p + ε))ᶜ) ≤
      2 * Real.exp (-((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) := by
  obtain ⟨hk_pos, hnk_pos, hsum, _⟩ := orderStat_beta_props hk hkn
  have h := betaMeasure_compl_Icc_le hk_pos hnk_pos hε (by rwa [hsum])
  rw [hsum, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 from by ring] at h
  refine ⟨h, (Real.sqrt_le_sqrt h).trans ?_⟩
  rw [Real.sqrt_mul zero_le_two, show -2 * ((n : ℝ) + 2) *
      (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2 =
      2 * (-((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) by ring,
    two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left zero_le_two).mpr (by norm_num))
    (Real.exp_pos _).le

private lemma quantile_sq_bounds_of_Icc {μ : Measure ℝ} {f : ℝ → ℝ} {p ε u : ℝ}
    (hg : ∀ t ∈ Icc (p - ε) (p + ε), HasDerivAt μ.quantile (1 / f (μ.quantile t)) t)
    (hg' : ∀ t ∈ Icc (p - ε) (p + ε), HasDerivAt (fun s ↦ 1 / f (μ.quantile s))
      (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t)
    (hbdd : BddAbove
      ((fun t ↦ |deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3|) '' Icc (p - ε) (p + ε)))
    (hu : u ∈ Icc (p - ε) (p + ε)) :
    (μ.quantile u - μ.quantile p) ^ 2 ≤ (f (μ.quantile p))⁻¹ ^ 2 * (u - p) ^ 2 +
        (quantileSecondDerivSup μ f p ε ^ 2 / 4) * (u - p) ^ 4 +
        quantileSecondDerivSup μ f p ε * |f (μ.quantile p)|⁻¹ * |u - p| ^ 3 ∧
    (f (μ.quantile p))⁻¹ ^ 2 * (u - p) ^ 2 -
        quantileSecondDerivSup μ f p ε * |f (μ.quantile p)|⁻¹ * |u - p| ^ 3 ≤
        (μ.quantile u - μ.quantile p) ^ 2 := by
  set c := (f (μ.quantile p))⁻¹; set M := quantileSecondDerivSup μ f p ε
  set e := μ.quantile u - μ.quantile p - c * (u - p)
  have ht : |e| ≤ M / 2 * (u - p) ^ 2 := by
    refine quantile_taylor_second_order_bound (by simpa only [one_div] using hg)
      (by simpa only [one_div] using hg') (fun s hs ↦ ?_) hu
    dsimp [M]; rw [neg_div, abs_neg, quantileSecondDerivSup_def]
    exact le_csSup hbdd ⟨s, hs, rfl⟩
  have heq : μ.quantile u - μ.quantile p = c * (u - p) + e := by dsimp [e]; ring
  have hcross : 2 * (|f (μ.quantile p)|⁻¹ * |u - p|) * (M / 2 * (u - p) ^ 2) =
      M * |f (μ.quantile p)|⁻¹ * |u - p| ^ 3 := by rw [← sq_abs (u - p)]; ring
  constructor
  · have hsq : (μ.quantile u - μ.quantile p) ^ 2 ≤ (|c| * |u - p| + M / 2 * (u - p) ^ 2) ^ 2 := by
      rw [heq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_add_le _ _).trans (by rw [abs_mul]; gcongr)) 2
    rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs, show c = (f (μ.quantile p))⁻¹ from rfl,
      abs_inv] at hsq; linarith
  · have hneg := neg_le_abs (c * (u - p) * e)
    rw [abs_mul, abs_mul, show c = (f (μ.quantile p))⁻¹ from rfl, abs_inv] at hneg
    have h1 := mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ 2 * (|f (μ.quantile p)|⁻¹ * |u - p|))
    rw [heq]; nlinarith [sq_nonneg e, show (c * (u - p)) ^ 2 = c ^ 2 * (u - p) ^ 2 by ring]

private lemma integral_compl_indicator_one {ν : Measure ℝ} (p ε : ℝ) :
    ∫ u : ℝ, (Icc (p - ε) (p + ε))ᶜ.indicator (fun _ ↦ (1 : ℝ)) u ∂ν =
      ν.real (Icc (p - ε) (p + ε))ᶜ := by
  rw [integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_abs_cube_le_rpow_four {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ) :
    ∫ u : ℝ, |u - p| ^ 3 ∂betaMeasure α β ≤
      (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure α β) ^ (3 / 4 : ℝ) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  set ν := betaMeasure α β; set I2 := ∫ u : ℝ, (u - p) ^ 2 ∂ν
  set I3 := ∫ u : ℝ, |u - p| ^ 3 ∂ν; set I4 := ∫ u : ℝ, (u - p) ^ 4 ∂ν
  have h2 := integrable_sub_pow_betaMeasure hα hβ p 2
  have h2sq : Integrable (fun u : ℝ ↦ ((u - p) ^ 2) ^ 2) ν :=
    (integrable_sub_pow_betaMeasure hα hβ p 4).congr (ae_of_all _ fun _ ↦ by ring)
  have hcs1 : I2 ≤ Real.sqrt I4 := by
    have h := integral_mul_le_sqrt_mul_sqrt (ν := ν) (f := fun u ↦ (u - p) ^ 2)
      (g := fun _ ↦ (1 : ℝ)) h2sq (by simpa only [one_pow] using integrable_const (1 : ℝ))
      (h2.congr (ae_of_all _ fun _ ↦ by ring))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at h
    simpa only [show (fun u : ℝ ↦ ((u - p) ^ 2) ^ 2) = fun u ↦ (u - p) ^ 4 by ext; ring] using h
  have hcs2 : I3 ≤ Real.sqrt I4 * Real.sqrt I2 := by
    have h := integral_mul_le_sqrt_mul_sqrt (ν := ν) (f := fun u ↦ (u - p) ^ 2)
      (g := fun u ↦ |u - p|) h2sq (h2.congr (ae_of_all _ fun u ↦ (sq_abs (u - p)).symm))
      ((integrable_abs_sub_pow_betaMeasure hα hβ p 3).congr
        (ae_of_all _ fun u ↦ by dsimp only; rw [← sq_abs (u - p)]; ring))
    rwa [show (fun u : ℝ ↦ (u - p) ^ 2 * |u - p|) = fun u ↦ |u - p| ^ 3 by
        ext u; rw [← sq_abs (u - p)]; ring,
      show (fun u : ℝ ↦ ((u - p) ^ 2) ^ 2) = fun u ↦ (u - p) ^ 4 by ext; ring,
      show (fun u : ℝ ↦ |u - p| ^ 2) = fun u ↦ (u - p) ^ 2 by ext u; rw [sq_abs]] at h
  have hnn : 0 ≤ I2 ∧ 0 ≤ I3 ∧ 0 ≤ I4 := ⟨integral_nonneg fun _ ↦ sq_nonneg _,
    integral_nonneg fun _ ↦ by positivity, integral_nonneg fun _ ↦ by positivity⟩
  have h1 := (pow_le_pow_left₀ hnn.1 hcs1 2).trans_eq (Real.sq_sqrt hnn.2.2)
  have h2' := (pow_le_pow_left₀ hnn.2.1 hcs2 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hnn.2.2, Real.sq_sqrt hnn.1])
  have hrpow := Real.rpow_le_rpow (by positivity)
    (show I3 ^ 4 ≤ I4 ^ 3 by nlinarith [sq_nonneg I4]) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast I3 4, ← Real.rpow_mul hnn.2.1, ← Real.rpow_natCast I4 3,
    ← Real.rpow_mul hnn.2.2] at hrpow; norm_num at hrpow; exact hrpow

private lemma orderStat_moments_aux {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (p : ℝ) :
    Integrable (fun u : ℝ ↦ (u - p) ^ 2) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ∧
    Integrable (fun u : ℝ ↦ |u - p| ^ 3) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ∧
    Integrable (fun u : ℝ ↦ (u - p) ^ 4) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ∧
    ∫ u : ℝ, (u - p) ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
      Var[id; betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] + ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2 ∧
    ∫ u : ℝ, |u - p| ^ 3 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
  obtain ⟨hk_pos, hnk_pos, hsum, _⟩ := orderStat_beta_props hk hkn
  refine ⟨integrable_sub_pow_betaMeasure hk_pos hnk_pos p 2,
    integrable_abs_sub_pow_betaMeasure hk_pos hnk_pos p 3,
    integrable_sub_pow_betaMeasure hk_pos hnk_pos p 4, ?_,
    integral_abs_cube_le_rpow_four hk_pos hnk_pos p⟩
  rw [← hsum]; exact integral_sub_sq_eq_var_add_bias_sq hk_pos hnk_pos p

/-- Explicit fourth-moment bound around `p` for `Beta(k, n + 1 - k)`:
`E[(U_{(k)} - p)^4] ≤ 8 * ((k / (n + 1) - p)^4 + 2 / (n + 1)^2)`. -/
theorem integral_sub_pow_four_betaMeasure_orderStat_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ) :
    ∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      8 * (((k : ℝ) / ((n : ℝ) + 1) - p) ^ 4 + 2 / ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨hk_pos, hnk_pos, hsum, _⟩ := orderStat_beta_props hk hkn
  set m := (k : ℝ) / ((n : ℝ) + 1)
  have hint_m := integrable_sub_pow_betaMeasure hk_pos hnk_pos m 4
  have h4 := integral_sub_pow_four_betaMeasure_le hk_pos hnk_pos; rw [hsum] at h4
  have hle := integral_mono (integrable_sub_pow_betaMeasure hk_pos hnk_pos p 4)
    (integrable_fun_add (hint_m.const_mul 8) (integrable_const (8 * (m - p) ^ 4))) fun u ↦ by
      have := pow_le_pow_left₀ (sq_nonneg (u - p)) (show (u - p) ^ 2 ≤ 2 * (u - m) ^ 2 +
        2 * (m - p) ^ 2 by nlinarith [sq_nonneg ((u - m) - (m - p))]) 2
      nlinarith [sq_nonneg ((u - m) ^ 2 - (m - p) ^ 2),
        show ((u - p) ^ 2) ^ 2 = (u - p) ^ 4 by ring]
  rw [integral_add (hint_m.const_mul 8) (integrable_const (8 * (m - p) ^ 4)), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hle; linarith

private lemma quantile_mse_bad_part_le {μ : Measure ℝ} {n k : ℕ} {p ε : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hint4 : Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 4)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ))) :
    ∫ u : ℝ, (Icc (p - ε) (p + ε))ᶜ.indicator (fun u ↦ (μ.quantile u - μ.quantile p) ^ 2) u
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      4 * (Real.sqrt (∫ u : ℝ, (μ.quantile u) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) +
          (μ.quantile p) ^ 2) *
        Real.exp (-((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) := by
  obtain ⟨hk_pos, hnk_pos, _, _⟩ := orderStat_beta_props hk hkn
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ); set 𝒜 := Icc (p - ε) (p + ε)
  set χ := fun u : ℝ ↦ 𝒜ᶜ.indicator (fun _ ↦ (1 : ℝ)) u
  have hint_ind : Integrable χ ν := (integrable_const (1 : ℝ)).indicator measurableSet_Icc.compl
  have hint_prod : Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 2 * χ u) ν :=
    (integrable_fun_add hint4 (integrable_const 1)).mono'
      ((μ.measurable_quantile.pow_const 2).mul
        (measurable_const.indicator measurableSet_Icc.compl)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u))]
        have hind : χ u ≤ 1 := by by_cases hu : u ∈ 𝒜ᶜ <;> simp [χ, hu]
        nlinarith [mul_le_mul_of_nonneg_left hind (sq_nonneg (μ.quantile u)),
          sq_nonneg ((μ.quantile u) ^ 2 - 1)])
  have hcs := integral_mul_le_sqrt_mul_sqrt (ν := ν) (f := fun u ↦ (μ.quantile u) ^ 2)
    (g := χ) (hint4.congr (ae_of_all _ fun _ ↦ by ring))
    (hint_ind.congr (ae_of_all _ fun u ↦ by by_cases hu : u ∈ 𝒜ᶜ <;> simp [χ, hu])) hint_prod
  rw [show (fun u : ℝ ↦ ((μ.quantile u) ^ 2) ^ 2) = fun u ↦ (μ.quantile u) ^ 4 by ext; ring,
    show ∫ u : ℝ, (χ u) ^ 2 ∂ν = ν.real 𝒜ᶜ from by
      rw [show (fun u : ℝ ↦ (χ u) ^ 2) = χ by ext u; by_cases hu : u ∈ 𝒜ᶜ <;> simp [χ, hu]]
      exact integral_compl_indicator_one p ε] at hcs
  have hint1 := integral_mono
    ((integrable_quantile_sub_sq hk_pos hnk_pos p hint4).indicator measurableSet_Icc.compl)
    (integrable_fun_add (hint_prod.const_mul 2) (hint_ind.const_mul (2 * (μ.quantile p) ^ 2)))
    (fun u ↦ by
      by_cases hu : u ∈ 𝒜ᶜ
      · rw [Set.indicator_of_mem hu]; dsimp [χ]; rw [Set.indicator_of_mem hu, mul_one]
        nlinarith [sq_nonneg (μ.quantile u + μ.quantile p)]
      · rw [Set.indicator_of_notMem hu]; dsimp [χ]; rw [Set.indicator_of_notMem hu]; norm_num)
  rw [integral_add (hint_prod.const_mul 2) (hint_ind.const_mul (2 * (μ.quantile p) ^ 2)),
    integral_const_mul, integral_const_mul, integral_compl_indicator_one] at hint1
  have htail : ν.real 𝒜ᶜ ≤ Real.sqrt (ν.real 𝒜ᶜ) :=
    (Real.sqrt_sq measureReal_nonneg).symm.trans_le (Real.sqrt_le_sqrt (by
      nlinarith [measureReal_nonneg (μ := ν) (s := 𝒜ᶜ),
        measureReal_le_one (μ := ν) (s := 𝒜ᶜ)]))
  have h1 := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * (μ.quantile p) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (sqrt_orderStat_compl_Icc_le hk hkn hε hcenter).2
    (by positivity : 0 ≤ 2 * (Real.sqrt (∫ u, (μ.quantile u) ^ 4 ∂ν) + (μ.quantile p) ^ 2))
  dsimp only [ν, 𝒜] at hcs h1 h2; linarith

/-- Sharp non-asymptotic repair of `lem:term_T2` (`lem:termT2_1`): explicit upper bound on
`E[(F⁻¹(U_{(k)}) - F⁻¹(p))^2]` retaining both `(F⁻¹(p))^2` and `(k/(n+1) - p)^2`. -/
theorem quantile_mse_le_repaired {μ : Measure ℝ} {f : ℝ → ℝ} {n k : ℕ} {p ε : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hint4 : Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 4)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)))
    (hg : ∀ t ∈ Icc (p - ε) (p + ε), HasDerivAt μ.quantile (1 / f (μ.quantile t)) t)
    (hg' : ∀ t ∈ Icc (p - ε) (p + ε), HasDerivAt (fun u ↦ 1 / f (μ.quantile u))
      (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t)
    (hbdd : BddAbove
      ((fun t ↦ |deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3|) '' Icc (p - ε) (p + ε))) :
    ∫ u : ℝ, (μ.quantile u - μ.quantile p) ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      4 * (Real.sqrt (∫ u : ℝ, (μ.quantile u) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) +
          (μ.quantile p) ^ 2) *
        Real.exp (-((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
      (f (μ.quantile p))⁻¹ ^ 2 *
        (Var[id; betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] +
          ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
      (quantileSecondDerivSup μ f p ε ^ 2 / 4) *
        ∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) +
      quantileSecondDerivSup μ f p ε * |f (μ.quantile p)|⁻¹ *
        (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
  obtain ⟨hk_pos, hnk_pos, _, _⟩ := orderStat_beta_props hk hkn
  obtain ⟨hint_2, hint_3, hint_4, hvar, hjens⟩ := orderStat_moments_aux hk hkn p
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ); set 𝒜 := Icc (p - ε) (p + ε)
  set c := (f (μ.quantile p))⁻¹; set M := quantileSecondDerivSup μ f p ε
  have hint_sq := integrable_quantile_sub_sq (μ := μ) hk_pos hnk_pos p hint4
  have hsplit : ∫ u : ℝ, (μ.quantile u - μ.quantile p) ^ 2 ∂ν =
      (∫ u : ℝ, 𝒜ᶜ.indicator (fun u ↦ (μ.quantile u - μ.quantile p) ^ 2) u ∂ν) +
        (∫ u : ℝ, 𝒜.indicator (fun u ↦ (μ.quantile u - μ.quantile p) ^ 2) u ∂ν) := by
    rw [← integral_add (hint_sq.indicator measurableSet_Icc.compl)
      (hint_sq.indicator measurableSet_Icc)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by by_cases hu : u ∈ 𝒜 <;> simp)
  have hM_nn : 0 ≤ M := quantileSecondDerivSup_nonneg μ f p ε
  have hmono := integral_mono (hint_sq.indicator measurableSet_Icc)
    (integrable_fun_add (integrable_fun_add (hint_2.const_mul (c ^ 2))
      (hint_4.const_mul (M ^ 2 / 4))) (hint_3.const_mul (M * |f (μ.quantile p)|⁻¹)))
    (fun u ↦ by
      by_cases hu : u ∈ 𝒜
      · rw [Set.indicator_of_mem hu]; exact (quantile_sq_bounds_of_Icc hg hg' hbdd hu).1
      · rw [Set.indicator_of_notMem hu]; positivity)
  rw [integral_add (integrable_fun_add (hint_2.const_mul _) (hint_4.const_mul _))
      (hint_3.const_mul _), integral_add (hint_2.const_mul _) (hint_4.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hvar] at hmono
  have hj := mul_le_mul_of_nonneg_left hjens (by positivity : 0 ≤ M * |f (μ.quantile p)|⁻¹)
  dsimp only [ν, 𝒜, c, M] at hsplit hmono hj
  linarith [quantile_mse_bad_part_le hk hkn hε hcenter hint4]

/-- Sharp non-asymptotic lower bound companion to `quantile_mse_le_repaired`. -/
theorem quantile_mse_ge_repaired {μ : Measure ℝ} {f : ℝ → ℝ} {n k : ℕ} {p ε : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 ≤ ε)
    (hcenter : |p - (k : ℝ) / ((n : ℝ) + 1)| ≤ ε)
    (hint4 : Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 4)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)))
    (hg : ∀ t ∈ Icc (p - ε) (p + ε), HasDerivAt μ.quantile (1 / f (μ.quantile t)) t)
    (hg' : ∀ t ∈ Icc (p - ε) (p + ε), HasDerivAt (fun u ↦ 1 / f (μ.quantile u))
      (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t)
    (hbdd : BddAbove
      ((fun t ↦ |deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3|) '' Icc (p - ε) (p + ε))) :
    (f (μ.quantile p))⁻¹ ^ 2 *
        (Var[id; betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] +
          ((k : ℝ) / ((n : ℝ) + 1) - p) ^ 2) -
      2 * (f (μ.quantile p))⁻¹ ^ 2 *
        Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) -
      quantileSecondDerivSup μ f p ε * |f (μ.quantile p)|⁻¹ *
        (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ^ (3 / 4 : ℝ) ≤
      ∫ u : ℝ, (μ.quantile u - μ.quantile p) ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
  obtain ⟨hk_pos, hnk_pos, _, _⟩ := orderStat_beta_props hk hkn
  obtain ⟨hint_2, hint_3, _, hvar, hjens⟩ := orderStat_moments_aux hk hkn p
  set ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ); set 𝒜 := Icc (p - ε) (p + ε)
  set c := (f (μ.quantile p))⁻¹; set M := quantileSecondDerivSup μ f p ε
  have hM_nn : 0 ≤ M := quantileSecondDerivSup_nonneg μ f p ε
  have hint_ind : Integrable (fun u : ℝ ↦ 𝒜ᶜ.indicator (fun u ↦ (u - p) ^ 2) u) ν :=
    hint_2.indicator measurableSet_Icc.compl
  have hmono := integral_mono
    (integrable_fun_sub (integrable_fun_sub (hint_2.const_mul (c ^ 2))
      (hint_ind.const_mul (c ^ 2))) (hint_3.const_mul (M * |f (μ.quantile p)|⁻¹)))
    (integrable_quantile_sub_sq (μ := μ) hk_pos hnk_pos p hint4) (fun u ↦ by
      by_cases hu : u ∈ 𝒜
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), mul_zero, sub_zero]
        exact (quantile_sq_bounds_of_Icc hg hg' hbdd hu).2
      · rw [Set.indicator_of_mem (Set.mem_compl hu)]
        have h3 : 0 ≤ M * |f (μ.quantile p)|⁻¹ * |u - p| ^ 3 := by positivity
        linarith [sq_nonneg (μ.quantile u - μ.quantile p)])
  rw [integral_sub (integrable_fun_sub (hint_2.const_mul _) (hint_ind.const_mul _))
      (hint_3.const_mul _), integral_sub (hint_2.const_mul _) (hint_ind.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hvar] at hmono
  have htail_ind : ∫ u : ℝ, 𝒜ᶜ.indicator (fun u ↦ (u - p) ^ 2) u ∂ν ≤ ν.real 𝒜ᶜ := by
    refine (integral_mono_ae hint_ind ((integrable_const 1).indicator measurableSet_Icc.compl)
      ?_).trans_eq (integral_compl_indicator_one p ε)
    filter_upwards [ae_mem_Icc_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    by_cases huA : u ∈ 𝒜ᶜ
    · rw [Set.indicator_of_mem huA, Set.indicator_of_mem huA]
      nlinarith [show -1 ≤ u - p by linarith [hu.1, hp1], show u - p ≤ 1 by linarith [hu.2, hp0]]
    · dsimp [𝒜] at huA ⊢; rw [Set.indicator_of_notMem huA, Set.indicator_of_notMem huA]
  have h2 : c ^ 2 * ∫ u : ℝ, 𝒜ᶜ.indicator (fun u ↦ (u - p) ^ 2) u ∂ν ≤
      2 * c ^ 2 * Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k : ℝ) / ((n : ℝ) + 1)|) ^ 2) :=
    (mul_le_mul_of_nonneg_left (htail_ind.trans (sqrt_orderStat_compl_Icc_le hk hkn hε hcenter).1)
      (sq_nonneg _)).trans_eq (by ring)
  have h3 := mul_le_mul_of_nonneg_left hjens (by positivity : 0 ≤ M * |f (μ.quantile p)|⁻¹)
  dsimp only [ν, 𝒜, c, M] at hmono h2 h3; linarith

private lemma eventually_orderStat_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ k n ∧ k n ≤ n ∧
      |(k n : ℝ) / ((n : ℝ) + 1) - p| ≤ (|C| + 1) / ((n : ℝ) + 1) := by
  set δ := min p (1 - p) / 2
  have hδ : 0 < δ := by have : 0 < 1 - p := sub_pos.mpr hp1; positivity
  filter_upwards [hk, eventually_ge_atTop (Nat.ceil (max ((|C| + 1) / δ) 1) + 1)] with n hkn hn
  have hC_δ : |C| + 1 ≤ δ * (n : ℝ) := by
    have : max ((|C| + 1) / δ) 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
    linarith [(div_le_iff₀ hδ).mp ((le_max_left _ _).trans this)]
  have h1δ : (1 : ℝ) ≤ δ * (n : ℝ) := by linarith [abs_nonneg C]
  have habs := abs_le.mp hkn
  have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by
    nlinarith [le_abs_self C, show 2 * δ ≤ p by dsimp [δ]; linarith [min_le_left p (1 - p)]]
  have hk_le : (k n : ℝ) ≤ (n : ℝ) := by
    nlinarith [le_abs_self C, show 2 * δ ≤ 1 - p by dsimp [δ]; linarith [min_le_right p (1 - p)]]
  refine ⟨by omega, by exact_mod_cast hk_ge1, by exact_mod_cast hk_le, ?_⟩
  rw [show (k n : ℝ) / ((n : ℝ) + 1) - p = ((k n : ℝ) - (n : ℝ) * p - p) / ((n : ℝ) + 1) by
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring,
    abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (by rw [abs_of_pos hp0]; linarith [le_abs_self C])) (by positivity)

private lemma eventually_orderStat_setup {p r ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (_hr : 0 < r)
    (hε : 0 < ε) {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 p) ∧
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ k n ∧ k n ≤ n ∧
      |(k n : ℝ) / ((n : ℝ) + 1) - p| ≤ (|C| + 1) / ((n : ℝ) + 1) ∧
      (|C| + 1) / ((n : ℝ) + 1) ≤ ε / 2 ∧
      4 / r < (k n : ℝ) ∧ 4 / r - 1 < (n : ℝ) - (k n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 p) := by
    have hsub : (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) - p) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
      IsBigO.of_bound (|C| + 1) <| by
        filter_upwards [hk, eventually_ge_atTop 1] with n hkn hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
          show (k n : ℝ) / (n : ℝ) - p = ((k n : ℝ) - (n : ℝ) * p) / (n : ℝ) by
            field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, div_eq_mul_inv, one_div]
        gcongr; linarith [le_abs_self C]
    simpa only [sub_add_cancel, zero_add] using (hsub.trans_tendsto
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).add_const p
  set M₀ := max ((|C| + 1) / (ε / 2)) (max ((4 / r + |C| + 1) / p) ((4 / r + |C| + 1) / (1 - p)))
  refine ⟨hlim, ?_⟩
  filter_upwards [eventually_orderStat_bounds hp0 hp1 hk, hk,
    eventually_ge_atTop (Nat.ceil M₀ + 1)] with n h1 hkn hn
  have hn_gt : M₀ < (n : ℝ) := (Nat.le_ceil M₀).trans_lt (by exact_mod_cast (by omega : _ < n))
  have hm1 := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
    ((le_max_left _ _).trans_lt (hn_gt.trans (lt_add_one (n : ℝ))))
  have hm2 := (div_lt_iff₀ hp0).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn_gt)
  have hm3 := (div_lt_iff₀ (sub_pos.mpr hp1)).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn_gt)
  have habs := abs_le.mp hkn
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, (div_le_iff₀ (by positivity)).mpr (by linarith),
    by linarith [le_abs_self C], by linarith [le_abs_self C]⟩

private lemma quantile_pow_four_eq (μ : Measure ℝ) (u : ℝ) :
    (μ.quantile u) ^ 4 = |μ.quantile u| ^ (4 : ℝ) := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (μ.quantile u) ^ 4), abs_pow,
    ← Real.rpow_natCast |μ.quantile u| 4]; norm_cast

private lemma integrable_quantile_pow_four {μ : Measure ℝ} [IsProbabilityMeasure μ] {n k : ℕ}
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hk_gt : 4 / r < (k : ℝ)) (hnk_gt : 4 / r - 1 < (n : ℝ) - (k : ℝ)) :
    Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 4) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
  (integrable_abs_quantile_rpow_betaMeasure (μ := μ) (q := 4) (r := r) (by norm_num) hr hint hk1
    hkn hk_gt hnk_gt).congr (ae_of_all _ fun u ↦ (quantile_pow_four_eq μ u).symm)

private lemma integral_sub_pow_four_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      ∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ) ≤
        8 * ((|C| + 1) ^ 4 + 2) / (n : ℝ) ^ 2 := by
  filter_upwards [eventually_orderStat_bounds hp0 hp1 hk] with n ⟨hn1, hk1, hkn, hbias⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbias4 : ((k n : ℝ) / ((n : ℝ) + 1) - p) ^ 4 ≤ (|C| + 1) ^ 4 / ((n : ℝ) + 1) ^ 4 := by
    rw [← div_pow, ← abs_of_nonneg (by positivity : 0 ≤ ((k n : ℝ) / ((n : ℝ) + 1) - p) ^ 4),
      abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hbias 4
  have hdiv : (|C| + 1) ^ 4 / ((n : ℝ) + 1) ^ 4 ≤ (|C| + 1) ^ 4 / ((n : ℝ) + 1) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  calc _ ≤ 8 * (((k n : ℝ) / ((n : ℝ) + 1) - p) ^ 4 + 2 / ((n : ℝ) + 1) ^ 2) :=
        integral_sub_pow_four_betaMeasure_orderStat_le hk1 hkn p
    _ ≤ 8 * ((|C| + 1) ^ 4 / ((n : ℝ) + 1) ^ 4 + 2 / ((n : ℝ) + 1) ^ 2) := by gcongr
    _ ≤ 8 * ((|C| + 1) ^ 4 / ((n : ℝ) + 1) ^ 2 + 2 / ((n : ℝ) + 1) ^ 2) := by linarith
    _ = 8 * ((|C| + 1) ^ 4 + 2) / ((n : ℝ) + 1) ^ 2 := by ring
    _ ≤ 8 * ((|C| + 1) ^ 4 + 2) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hn_pos.le (by linarith) 2)

private lemma integral_sub_pow_four_rpow_isBigO {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦
        (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)) ^ (3 / 4 : ℝ))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine IsBigO.of_bound ((8 * ((|C| + 1) ^ 4 + 2)) ^ (3 / 4 : ℝ)) ?_
  filter_upwards [integral_sub_pow_four_bound hp0 hp1 hk, eventually_ge_atTop 1] with n hn_b hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnn : 0 ≤ ∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ) :=
    integral_nonneg fun _ ↦ by positivity
  have hrpow := Real.rpow_le_rpow hnn hn_b (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat, show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num]
    at hrpow
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg (by positivity)]
  simpa only [mul_one_div] using hrpow

/-- Asymptotic order `O(1 / n^{3/2})` of the factored remainder in `quantile_mse_le_repaired`. -/
theorem quantile_mse_remainder_isBigO {μ : Measure ℝ} {f : ℝ → ℝ} {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ → ℕ} {C : ℝ}
    (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦
      (quantileSecondDerivSup μ f p ε / 4) *
          (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)) +
        |f (μ.quantile p)|⁻¹ *
          (∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)) ^
            (3 / 4 : ℝ)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h4_bigO :
      (fun n : ℕ ↦ ∫ u : ℝ, (u - p) ^ 4 ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    IsBigO.of_bound (8 * ((|C| + 1) ^ 4 + 2)) <| by
      filter_upwards [integral_sub_pow_four_bound hp0 hp1 hk, eventually_ge_atTop 1] with
        n hn_b hn1
      have hexp : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := (Real.rpow_natCast (n : ℝ) 2).symm ▸
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by norm_num)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact hn_b.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hexp).trans_eq
        (by ring))
  exact (h4_bigO.const_mul_left _).add
    ((integral_sub_pow_four_rpow_isBigO hp0 hp1 hk).const_mul_left _)

/-- Asymptotic repaired form of `lem:term_T2` under `HasRegularQuantileDensity μ f p` and a
finite `r`-th moment (`0 < r`). -/
theorem quantile_mse_le_asymptotic_repaired {μ : Measure ℝ} {f : ℝ → ℝ} {p r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    ∃ ε > 0, Icc (p - ε) (p + ε) ⊆ Ioo 0 1 ∧
      ∃ rem : ℕ → ℝ, rem =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        ∫ u : ℝ, (μ.quantile u - μ.quantile p) ^ 2
            ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ) ≤
          4 * (Real.sqrt (∫ u : ℝ, (μ.quantile u) ^ 4
                ∂betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)) +
              (μ.quantile p) ^ 2) *
            Real.exp (-((n : ℝ) + 2) * (ε - |p - (k n : ℝ) / ((n : ℝ) + 1)|) ^ 2) +
          (f (μ.quantile p))⁻¹ ^ 2 *
            (Var[id; betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)] +
              ((k n : ℝ) / ((n : ℝ) + 1) - p) ^ 2) +
          quantileSecondDerivSup μ f p ε * rem n := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  obtain ⟨ε, hε, hIcc, hderiv, hbdd3, _⟩ := exists_regular_quantile_interval hp0 hp1 hreg
  refine ⟨ε, hε, hIcc, _, quantile_mse_remainder_isBigO (μ := μ) (f := f) (ε := ε) hp0 hp1 hk, ?_⟩
  filter_upwards [(eventually_orderStat_setup hp0 hp1 hr hε hk).2] with
    n ⟨_, hk1, hkn, hbias, hε2, hk_gt, hnk_gt⟩
  refine (quantile_mse_le_repaired (μ := μ) (f := f) hk1 hkn hε.le
    (by rw [abs_sub_comm]; linarith [hbias.trans hε2])
    (integrable_quantile_pow_four (μ := μ) hr hint hk1 hkn hk_gt hnk_gt)
    (fun t ht ↦ (hderiv t ht).2.2.1) (fun t ht ↦ (hderiv t ht).2.2.2.1) hbdd3).trans_eq (by ring)

/-! ### 4. `cor:T2asymptotic` (`K₂ = O(1 / √n)`) -/

private lemma isBigO_mul_exp_neg_one_div_sqrt {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * ((n : ℝ) + 2))) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  refine IsBigO.of_bound (4 / c ^ 2) ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := (Real.sqrt_le_left hn_pos.le).mpr (by nlinarith)
  have hexp := exp_neg_le_div_pow (by positivity : 0 < c * ((n : ℝ) + 2)) (m := 2) (by norm_num)
  rw [show -(c * ((n : ℝ) + 2)) = -c * ((n : ℝ) + 2) by ring, Nat.cast_ofNat,
    show (2 : ℝ) ^ 2 = 4 by norm_num, mul_pow] at hexp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (n : ℝ) * Real.exp (-c * ((n : ℝ) + 2))
      ≤ (n : ℝ) * (4 / (c ^ 2 * ((n : ℝ) + 2) ^ 2)) := by gcongr
    _ ≤ (n : ℝ) * (4 / (c ^ 2 * (n : ℝ) ^ 2)) := by gcongr; linarith
    _ = (4 / c ^ 2) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne', hc.ne']
    _ ≤ (4 / c ^ 2) * (1 / Real.sqrt (n : ℝ)) := by gcongr

private lemma klGapK2_var_term_isBigO {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hf_ne : f (μ.quantile p) ≠ 0) {k : ℕ → ℕ} {C : ℝ}
    (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦ (1 / (2 * gaussianApproxVar f μ n p)) *
      ((f (μ.quantile p))⁻¹ ^ 2 *
        (Var[id; betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)] +
          ((k n : ℝ) / ((n : ℝ) + 1) - p) ^ 2)) - 1 / 2) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set B := (2 + (|C| + 1) + (|C| + 1) ^ 2) / (2 * p * (1 - p))
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_orderStat_bounds hp0 hp1 hk] with n ⟨hn1, hk1, hkn, hbias⟩
  set ν := betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ); set qn := (k n : ℝ) / ((n : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := (Real.sqrt_le_left hn_pos.le).mpr (by nlinarith)
  have hqn : 0 ≤ qn ∧ qn ≤ 1 := ⟨by positivity,
    (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : k n ≤ n + 1))⟩
  have hrew : (1 / (2 * gaussianApproxVar f μ n p)) *
      ((f (μ.quantile p))⁻¹ ^ 2 * (Var[id; ν] + (qn - p) ^ 2)) - 1 / 2 =
      (((n : ℝ) / ((n : ℝ) + 2) - 1) * (qn * (1 - qn)) + (qn - p) * (1 - qn - p) +
        (n : ℝ) * (qn - p) ^ 2) / (2 * p * (1 - p)) := by
    rw [gaussianApproxVar_def, variance_id_betaMeasure_orderStat hk1 hkn]; dsimp [qn]
    field_simp [hn_pos.ne', hp0.ne', h1p.ne', hf_ne, show (n : ℝ) + 1 ≠ 0 by positivity,
      show (n : ℝ) + 2 ≠ 0 by positivity]
    ring
  have hp1_bd : |((n : ℝ) / ((n : ℝ) + 2) - 1) * (qn * (1 - qn))| ≤ 2 / (n : ℝ) := by
    rw [abs_mul, show (n : ℝ) / ((n : ℝ) + 2) - 1 = -(2 / ((n : ℝ) + 2)) by
        field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring,
      abs_neg, abs_of_pos (by positivity : 0 < 2 / ((n : ℝ) + 2))]
    exact (mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by nlinarith [hqn.1, hqn.2], by nlinarith [hqn.1, hqn.2]⟩)).trans
      (div_le_div_of_nonneg_left zero_le_two hn_pos (by linarith))
  have hp2_bd : |(qn - p) * (1 - qn - p)| ≤ (|C| + 1) / (n : ℝ) :=
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hqn.1, hqn.2], by linarith [hqn.1, hqn.2]⟩)).trans
      (hbias.trans (div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith))))
  have hp3_bd : |(n : ℝ) * (qn - p) ^ 2| ≤ (|C| + 1) ^ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_pos hn_pos, abs_pow]
    have hdiv : (|C| + 1) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ (|C| + 1) ^ 2 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hn_pos.le (by linarith) 2)
    have h1 := (pow_le_pow_left₀ (abs_nonneg _) hbias 2).trans_eq (div_pow _ _ 2)
    exact (mul_le_mul_of_nonneg_left (h1.trans hdiv) hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne'])
  rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * p * (1 - p)),
    Real.norm_of_nonneg (by positivity)]
  have htri : |((n : ℝ) / ((n : ℝ) + 2) - 1) * (qn * (1 - qn)) + (qn - p) * (1 - qn - p) +
      (n : ℝ) * (qn - p) ^ 2| ≤ (2 + (|C| + 1) + (|C| + 1) ^ 2) / (n : ℝ) :=
    (abs_add_three _ _ _).trans (by linarith [show 2 / (n : ℝ) + (|C| + 1) / (n : ℝ) +
      (|C| + 1) ^ 2 / (n : ℝ) = (2 + (|C| + 1) + (|C| + 1) ^ 2) / (n : ℝ) by ring])
  exact (div_le_div_of_nonneg_right htri (by positivity)).trans
    ((le_of_eq (by dsimp [B]; ring)).trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsqrt_le) (by positivity)))

/-- General `K₂ = O(1 / √n)` convergence rate (`cor:T2asymptotic`,
`ISIT_2021_Extended_v4.tex:444-465`) for any index sequence `k n` staying within a bounded
additive offset of `n * p` (`0 < p < 1`). -/
theorem klGapK2_isBigO_of_bounded_offset {μ : Measure ℝ} {f : ℝ → ℝ} {p r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦ klGapK2 μ f n (k n) p) =O[atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  obtain ⟨ε, hε, _hIcc, hderiv, hbdd3, _⟩ := exists_regular_quantile_interval hp0 hp1 hreg
  have h1p : 0 < 1 - p := sub_pos.mpr hp1; have hf_ne := hreg.density_quantile_ne_zero
  obtain ⟨hlim, hev_setup⟩ := eventually_orderStat_setup hp0 hp1 hr hε hk
  obtain ⟨B4, _hB4_pos, hB4⟩ := Asymptotics.isBigO_iff'.mp
    (momentRatioCoeff_isBigO_of_tendsto_ratio hp0 hp1 (q := 4) (r := r) (by norm_num) hr hlim)
  set A4 := B4 * (∫ x : ℝ, |x| ^ r ∂μ) ^ (4 / r)
  set c_V := (f (μ.quantile p)) ^ 2 / (2 * p * (1 - p))
  set A := 4 * (Real.sqrt A4 + (μ.quantile p) ^ 2) * c_V; set B := 1 / (p * (1 - p))
  let ν : ℕ → Measure ℝ := fun n ↦ betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)
  let I4 : ℕ → ℝ := fun n ↦ ∫ u : ℝ, (u - p) ^ 4 ∂ν n
  set M := quantileSecondDerivSup μ f p ε
  let rem : ℕ → ℝ := fun n ↦ (M / 4) * I4 n + |f (μ.quantile p)|⁻¹ * I4 n ^ (3 / 4 : ℝ)
  set T_exp : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.exp (-((ε / 2) ^ 2) * ((n : ℝ) + 2))
  set V_term : ℕ → ℝ := fun n ↦ (1 / (2 * gaussianApproxVar f μ n p)) *
    ((f (μ.quantile p))⁻¹ ^ 2 * (Var[id; ν n] + ((k n : ℝ) / ((n : ℝ) + 1) - p) ^ 2)) - 1 / 2
  set Err : ℕ → ℝ := fun n ↦ (A + B) * T_exp n + (c_V * M) * ((n : ℝ) * rem n)
  have hsand : ∀ᶠ n : ℕ in atTop, |klGapK2 μ f n (k n) p - V_term n| ≤ Err n := by
    filter_upwards [hev_setup, hB4] with n ⟨hn1, hk1, hkn, hbias, hε2, hk_gt, hnk_gt⟩ hCn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hV_inv_eq : 1 / (2 * gaussianApproxVar f μ n p) = c_V * (n : ℝ) := by
      rw [gaussianApproxVar_def]; dsimp [c_V]; field_simp [hn_pos.ne', hp0.ne', h1p.ne', hf_ne]
    have hcV_nn : 0 ≤ 1 / (2 * gaussianApproxVar f μ n p) :=
      hV_inv_eq ▸ by dsimp [c_V]; positivity
    have hcenter : |p - (k n : ℝ) / ((n : ℝ) + 1)| ≤ ε := by
      rw [abs_sub_comm]; exact hbias.trans (hε2.trans (by linarith))
    have hgap_sq : (ε / 2) ^ 2 ≤ (ε - |p - (k n : ℝ) / ((n : ℝ) + 1)|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [abs_sub_comm]; linarith [hbias.trans hε2]) 2
    have hint4 := integrable_quantile_pow_four (μ := μ) hr hint hk1 hkn hk_gt hnk_gt
    have hmom4 : ∫ u : ℝ, (μ.quantile u) ^ 4 ∂ν n ≤ A4 := by
      have hCn' : momentRatioCoeff n (k n) 4 r ≤ B4 := by
        simpa only [Real.norm_of_nonneg (momentRatioCoeff_pos hk1 hkn hk_gt hnk_gt).le,
          norm_one, mul_one] using hCn
      rw [integral_congr_ae (ae_of_all _ (quantile_pow_four_eq μ))]
      exact (integral_abs_quantile_rpow_betaMeasure_le (μ := μ) (q := 4) (r := r) (by norm_num) hr
        hint hk1 hkn hk_gt hnk_gt).trans (mul_le_mul_of_nonneg_right hCn'
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))
    have hup := mul_le_mul_of_nonneg_left (quantile_mse_le_repaired (μ := μ) (f := f) hk1 hkn
      hε.le hcenter hint4 (fun t ht ↦ (hderiv t ht).2.2.1) (fun t ht ↦ (hderiv t ht).2.2.2.1)
      hbdd3) hcV_nn
    have hlo := mul_le_mul_of_nonneg_left (quantile_mse_ge_repaired (μ := μ) (f := f) hk1 hkn hp0
      hp1 hε.le hcenter hint4 (fun t ht ↦ (hderiv t ht).2.2.1) (fun t ht ↦ (hderiv t ht).2.2.2.1)
      hbdd3) hcV_nn
    have hterm_up : (c_V * (n : ℝ)) * (4 * (Real.sqrt (∫ u, (μ.quantile u) ^ 4 ∂ν n) +
        (μ.quantile p) ^ 2) *
        Real.exp (-((n : ℝ) + 2) * (ε - |p - (k n : ℝ) / ((n : ℝ) + 1)|) ^ 2)) ≤ A * T_exp n := by
      have hexp1 : Real.exp (-((n : ℝ) + 2) * (ε - |p - (k n : ℝ) / ((n : ℝ) + 1)|) ^ 2) ≤
          Real.exp (-((ε / 2) ^ 2) * ((n : ℝ) + 2)) := Real.exp_le_exp.mpr (by nlinarith)
      have hinner : 4 * (Real.sqrt (∫ u, (μ.quantile u) ^ 4 ∂ν n) + (μ.quantile p) ^ 2) ≤
          4 * (Real.sqrt A4 + (μ.quantile p) ^ 2) := by gcongr
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hinner hexp1 (Real.exp_pos _).le
        (by positivity)) (by dsimp [c_V]; positivity)).trans_eq (by dsimp [A, T_exp]; ring)
    have hterm_lo : (c_V * (n : ℝ)) * (2 * (f (μ.quantile p))⁻¹ ^ 2 *
        Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k n : ℝ) / ((n : ℝ) + 1)|) ^ 2)) ≤
        B * T_exp n := by
      have hexp2 : Real.exp (-2 * ((n : ℝ) + 2) * (ε - |p - (k n : ℝ) / ((n : ℝ) + 1)|) ^ 2) ≤
          Real.exp (-((ε / 2) ^ 2) * ((n : ℝ) + 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ ((n : ℝ) + 2) * (ε / 2) ^ 2 by positivity])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (by positivity))
        (by dsimp [c_V]; positivity)).trans_eq
        (by dsimp [c_V, B, T_exp]; field_simp [hf_ne, hp0.ne', h1p.ne'])
    have hI4_nn : 0 ≤ I4 n := integral_nonneg fun _ ↦ by positivity
    have hnn : 0 ≤ A * T_exp n ∧ 0 ≤ B * T_exp n ∧ 0 ≤ (c_V * M ^ 2 / 4) * ((n : ℝ) * I4 n) :=
      by dsimp [A, B, c_V, T_exp]; exact ⟨by positivity, by positivity, by positivity⟩
    have hrem_up : (c_V * (n : ℝ)) * ((M ^ 2 / 4) * I4 n) +
        (c_V * (n : ℝ)) * (M * |f (μ.quantile p)|⁻¹ * I4 n ^ (3 / 4 : ℝ)) =
        (c_V * M) * ((n : ℝ) * rem n) := by dsimp [rem]; ring
    have hrem_lo : (c_V * M) * ((n : ℝ) * rem n) -
        (c_V * (n : ℝ)) * (M * |f (μ.quantile p)|⁻¹ * I4 n ^ (3 / 4 : ℝ)) =
        (c_V * M ^ 2 / 4) * ((n : ℝ) * I4 n) := by dsimp [rem]; ring
    have hErr_eq : Err n = A * T_exp n + B * T_exp n + (c_V * M) * ((n : ℝ) * rem n) := by
      dsimp [Err]; ring
    rw [klGapK2_def]
    dsimp only [V_term, ν, I4, M] at hup hlo hterm_up hterm_lo hrem_up hrem_lo hErr_eq ⊢
    rw [hV_inv_eq, mul_add, mul_add, mul_add] at hup; rw [hV_inv_eq, mul_sub, mul_sub] at hlo
    rw [hV_inv_eq, abs_le]; constructor <;> linarith [hnn.1, hnn.2.1, hnn.2.2]
  have hscale : (fun n : ℕ ↦ (n : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) :=
    (isBigO_refl _ atTop).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.sqrt_eq_rpow, mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
      conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num) EventuallyEq.rfl
  have hTexp :=
    (isBigO_mul_exp_neg_one_div_sqrt (c := (ε / 2) ^ 2) (by positivity)).const_mul_left (A + B)
  have hrem := (((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul
    (quantile_mse_remainder_isBigO (μ := μ) (f := f) (ε := ε) hp0 hp1 hk)).trans
    hscale).const_mul_left (c_V * M)
  have hdiff_bigO : (fun n : ℕ ↦ klGapK2 μ f n (k n) p - V_term n) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hTexp.add hrem)
    filter_upwards [hsand] with n hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact hn.trans (le_abs_self _)
  exact (hdiff_bigO.add (klGapK2_var_term_isBigO hp0 hp1 hf_ne hk)).congr'
    (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl

/-- `K₂ = O(1 / √n)` for the floor quantile index `k n = ⌊n * p⌋₊` (`0 < p < 1`). -/
theorem klGapK2_isBigO_floor {μ : Measure ℝ} {f : ℝ → ℝ} {p r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun n : ℕ ↦ klGapK2 μ f n ⌊(n : ℝ) * p⌋₊ p) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  refine klGapK2_isBigO_of_bounded_offset hp0 hp1 hreg hr hint (C := 1) ?_
  filter_upwards with n
  have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0.le)
  have hlt := Nat.lt_floor_add_one ((n : ℝ) * p); rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- `K₂ = O(1 / √n)` along exact rational subsequences `n = m * b`, `k = m * a` (`0 < a < b`). -/
theorem klGapK2_isBigO_rational {μ : Measure ℝ} {f : ℝ → ℝ} {r : ℝ}
    {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hreg : HasRegularQuantileDensity μ f ((a : ℝ) / (b : ℝ)))
    (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun m : ℕ ↦ klGapK2 μ f (m * b) (m * a) ((a : ℝ) / (b : ℝ))) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt ((m * b : ℕ) : ℝ)) := by
  have hb : 0 < b := lt_trans ha hab
  have hp0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hp1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hb)).2 (Nat.cast_lt.mpr hab)
  have ht : Tendsto (fun m : ℕ ↦ m * b) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_right m hb)⟩
  refine ((klGapK2_isBigO_floor hp0 hp1 hreg hr hint).comp_tendsto ht).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  have heq : ((m * b : ℕ) : ℝ) * ((a : ℝ) / (b : ℝ)) = ((m * a : ℕ) : ℝ) := by
    push_cast; field_simp [(Nat.cast_pos.mpr hb).ne']
  dsimp only [Function.comp_apply]; rw [heq, Nat.floor_natCast]

end Papers.arxiv_2205_04621
