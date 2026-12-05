module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Onorati, Brunero Liseo, "A Random
   Number Generator for the Kolmogorov Distribution", arXiv:2208.13598 (v1),
   https://arxiv.org/abs/2208.13598. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13598.Density

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Series Truncation, Numerical Optimization, and Source Discrepancies (`arXiv:2208.13598v1`)

Formalization of Section 4 of Onorati & Liseo (`arXiv:2208.13598v1`), rigorous truncation error
bounds for `f*`, and formal disproofs and sharp repairs for two source-paper errata.

## Main declarations

* **Truncation indices and `f*`**: `kBar₁`, `kBar₁_def`, `le_kBar₁_iff`, `antitoneOn_kBar₁`,
  `kBar₂`, `kBar₂_def`, `le_kBar₂_iff`, `monotoneOn_kBar₂`, `kStar`, `kStar_def`, `kStar_eq_max`,
  `kolmogorovPDFApprox`, `kolmogorovPDFApprox_def`, `kolmogorovPDFApprox_of_nonpos`,
  `kolmogorovPDFApprox_of_pos_lt`, `kolmogorovPDFApprox_of_ge`.
* **Truncation error bounds**: `abs_kolmogorovPDF_sub_approx_ge`,
  `kolmogorovPDF_sub_approx_lt_nonneg`, `abs_kolmogorovPDF_sub_approx_lt`.
* **Numerical optimality and moments (`xBar = 745.13`)**: `kBar₁_745_13_at_1207`,
  `kBar₂_745_13_at_1207`, `kStar_745_13_at_1207`, `fifteen_le_kStar_745_13`,
  `invGamma_acceptance_rate_bounds`, `gamma_acceptance_rate_bounds`, `kolmogorovMeanFormula`,
  `kolmogorovMeanFormula_def`, `kolmogorovVarFormula`, `kolmogorovVarFormula_def`,
  `kolmogorovMeanFormula_bounds`, `kolmogorovVarFormula_bounds`.
* **Source discrepancy disproofs and sharp repairs**: `abs_derivSeriesTerm₁_succ_lt`,
  `derivSeriesTerm₁_abs_witness_at_one`, `not_derivSeriesTerm₁_abs_lt_succ`,
  `kStar_745_13_at_12065`, `sqrt_div_32_lt_of_kStar_745_13_eq_fifteen`,
  `sInf_argmin_kStar_745_13`, `not_sInf_argmin_kStar_745_13_eq_1207`.

## Source correspondence

* `main.tex`: Section 2 (`\label{sec2}`, line 189), Appendix
  (line 620), and Section 4 (`main.tex:544-594`, Eq. (10) `\label{eq10}`).

## Discrepancy notes

* `main.tex:189` (and `620`) writes `a_k(x) < a_{k+1}(x)` for `k > 1 / (x √2)`; the inequality
  is reversed (`|derivSeriesTerm₁ (k + 1) x| < |derivSeriesTerm₁ k x|` for `1 / (x √2) ≤ k`,
  witnessed at `x = 1, k = 1`).
* `main.tex:558, 572` reports `x₀* = 1.207` as `inf {argmin_{x₀ > 0} k*(x₀)}` at `xBar = 745.13`;
  `1.2065` also attains `k* = 15`, and the exact infimum is `√(2 * 745.13) / 32`.
-/

public section

open Finset Set

namespace Papers.arxiv_2208_13598

/-! ### 1. Truncation Indices and Approximate Kolmogorov Density -/

private lemma le_sqrt_iff_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ √b ↔ a ^ 2 ≤ b :=
  ⟨fun h ↦ by have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg b]) h; rwa [Real.sq_sqrt hb] at
    hsq, fun h ↦ by simpa [Real.sqrt_sq ha] using Real.sqrt_le_sqrt h⟩

/-- First series truncation index (`main.tex:549`): `kBar₁ xBar x = ⌊√(2 * xBar) / (2 * x)⌋₊`. -/
noncomputable def kBar₁ (xBar x : ℝ) : ℕ := Nat.floor (√(2 * xBar) / (2 * x))

/-- Unfolding lemma for `kBar₁`. -/
theorem kBar₁_def (xBar x : ℝ) : kBar₁ xBar x = Nat.floor (√(2 * xBar) / (2 * x)) := by rw [kBar₁]

/-- Characterization of `k ≤ kBar₁ xBar x` for `xBar ≥ 0` and `x > 0` (`main.tex:549`). -/
theorem le_kBar₁_iff {xBar x : ℝ} (hxBar : 0 ≤ xBar) (hx : 0 < x) (k : ℕ) :
    k ≤ kBar₁ xBar x ↔ 2 * (k : ℝ) ^ 2 * x ^ 2 ≤ xBar := by
  rw [kBar₁_def, Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity),
    le_sqrt_iff_sq_le (by positivity) (by positivity)]
  have hsq : ((k : ℝ) * (2 * x)) ^ 2 = 4 * (k : ℝ) ^ 2 * x ^ 2 := by ring
  constructor <;> intro h <;> linarith

/-- `kBar₁ xBar` is antitone on `(0, ∞)` (`main.tex:552`). -/
theorem antitoneOn_kBar₁ (xBar : ℝ) : AntitoneOn (kBar₁ xBar) (Ioi 0) := fun x₁ hx₁ _ _ hle ↦
  Nat.floor_mono (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    (by linarith [show (0 : ℝ) < x₁ from hx₁]) (by linarith))

/-- Second series truncation index (`main.tex:550`):
`kBar₂ xBar x = ⌊x * √(2 * xBar) / π + 1 / 2⌋₊`. -/
noncomputable def kBar₂ (xBar x : ℝ) : ℕ := Nat.floor (x * √(2 * xBar) / Real.pi + 1 / 2)

/-- Unfolding lemma for `kBar₂`. -/
theorem kBar₂_def (xBar x : ℝ) :
    kBar₂ xBar x = Nat.floor (x * √(2 * xBar) / Real.pi + 1 / 2) := by rw [kBar₂]

/-- Characterization of `k ≤ kBar₂ xBar x` for `k ≥ 1`, `xBar ≥ 0`, and `x > 0`
(`main.tex:550`). -/
theorem le_kBar₂_iff {xBar x : ℝ} (hxBar : 0 ≤ xBar) (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ kBar₂ xBar x ↔ (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (8 * x ^ 2) ≤ xBar := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h2k : 0 ≤ 2 * (k : ℝ) - 1 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [kBar₂_def, Nat.le_floor_iff (by positivity)]
  have hiff₁ : (k : ℝ) ≤ x * √(2 * xBar) / Real.pi + 1 / 2 ↔
      (2 * (k : ℝ) - 1) * Real.pi / (2 * x) ≤ √(2 * xBar) := by
    rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.pi)]
    have hL : 2 * Real.pi * (k : ℝ) = 2 * (k : ℝ) * Real.pi := by ring
    have hR : 2 * Real.pi * (x * √(2 * xBar) / Real.pi + 1 / 2) =
        2 * x * √(2 * xBar) + Real.pi := by field_simp [hpi.ne']
    rw [hL, hR]
    constructor <;> intro h <;> linarith
  rw [hiff₁, le_sqrt_iff_sq_le (by positivity) (by positivity), div_pow, mul_pow,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have hsq : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
  constructor <;> intro h <;> linarith

/-- `kBar₂ xBar` is monotone on `(0, ∞)` (`main.tex:552`). -/
theorem monotoneOn_kBar₂ (xBar : ℝ) : MonotoneOn (kBar₂ xBar) (Ioi 0) := fun _ _ _ _ hle ↦ by
  refine Nat.floor_mono ?_
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsqrt : 0 ≤ √(2 * xBar) := Real.sqrt_nonneg _
  gcongr

/-- Combined minimax truncation index `k*(x₀) = max (kBar₁ xBar x₀) (kBar₂ xBar x₀)`
(`main.tex:553-555`, Eq. (10)). -/
noncomputable def kStar (xBar x₀ : ℝ) : ℕ := max (kBar₁ xBar x₀) (kBar₂ xBar x₀)

/-- Unfolding lemma for `kStar`. -/
theorem kStar_def (xBar x₀ : ℝ) :
    kStar xBar x₀ = max (kBar₁ xBar x₀) (kBar₂ xBar x₀) := by rw [kStar]

/-- Extremal characterization of `kStar` (`main.tex:552-555`): for `x₀ > 0`, `kStar xBar x₀`
equals `max (sSup (kBar₁ xBar '' Ici x₀)) (sSup (kBar₂ xBar '' Ioc 0 x₀))`. -/
theorem kStar_eq_max {xBar x₀ : ℝ} (hx₀ : 0 < x₀) :
    kStar xBar x₀ =
      max (sSup (kBar₁ xBar '' Ici x₀)) (sSup (kBar₂ xBar '' Ioc 0 x₀)) := by
  have h1 : IsGreatest (kBar₁ xBar '' Ici x₀) (kBar₁ xBar x₀) := ⟨⟨x₀, le_rfl, rfl⟩,
    by rintro k ⟨x, hx, rfl⟩; exact antitoneOn_kBar₁ xBar hx₀ (hx₀.trans_le hx) hx⟩
  have h2 : IsGreatest (kBar₂ xBar '' Ioc 0 x₀) (kBar₂ xBar x₀) := ⟨⟨x₀, ⟨hx₀, le_rfl⟩, rfl⟩,
    by rintro k ⟨x, hx, rfl⟩; exact monotoneOn_kBar₂ xBar hx.1 hx₀ hx.2⟩
  rw [kStar_def, h1.csSup_eq, h2.csSup_eq]

/-- Truncated Kolmogorov density approximation `f*(x)` (`main.tex:563-569`), totalized to `0` for
`x ≤ 0`. -/
noncomputable def kolmogorovPDFApprox (x₀ : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x < x₀ then
    (√(2 * Real.pi) / x ^ 2) * ∑ k ∈ Finset.range K,
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  else
    8 * x * ∑ k ∈ Finset.range K,
      (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)

/-- Unfolding lemma for `kolmogorovPDFApprox`. -/
theorem kolmogorovPDFApprox_def (x₀ : ℝ) (K : ℕ) (x : ℝ) :
    kolmogorovPDFApprox x₀ K x =
      if x ≤ 0 then 0
      else if x < x₀ then
        (√(2 * Real.pi) / x ^ 2) * ∑ k ∈ Finset.range K,
          ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
      else
        8 * x * ∑ k ∈ Finset.range K,
          (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
  rw [kolmogorovPDFApprox]

/-- On `(-∞, 0]`, `kolmogorovPDFApprox` vanishes. -/
@[simp, grind =]
theorem kolmogorovPDFApprox_of_nonpos {x₀ : ℝ} (K : ℕ) {x : ℝ} (hx : x ≤ 0) :
    kolmogorovPDFApprox x₀ K x = 0 := by
  rw [kolmogorovPDFApprox_def]; split_ifs; rfl

/-- On `(0, x₀)`, `kolmogorovPDFApprox` equals the `K`-term truncation of `kolmogorovPDF₂`. -/
@[simp, grind =]
theorem kolmogorovPDFApprox_of_pos_lt {x₀ : ℝ} (K : ℕ) {x : ℝ} (hx : 0 < x) (hxx₀ : x < x₀) :
    kolmogorovPDFApprox x₀ K x =
      (√(2 * Real.pi) / x ^ 2) * ∑ k ∈ Finset.range K,
        ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  rw [kolmogorovPDFApprox_def]; split_ifs <;> first | rfl | linarith

/-- On `[x₀, ∞) ∩ (0, ∞)`, `kolmogorovPDFApprox` equals the `K`-term truncation of
`kolmogorovPDF₁`. -/
@[simp, grind =]
theorem kolmogorovPDFApprox_of_ge {x₀ : ℝ} (K : ℕ) {x : ℝ} (hx : 0 < x) (hx₀ : x₀ ≤ x) :
    kolmogorovPDFApprox x₀ K x =
      8 * x * ∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
  rw [kolmogorovPDFApprox_def]; split_ifs <;> first | rfl | linarith

/-! ### 2. Rigorous Truncation Error Bounds for `kolmogorovPDFApprox` -/

/-- **Upper-tail truncation error bound**: for `0 < x₀ ≤ x` and `1 / (x₀ * √2) ≤ K + 1`,
`|kolmogorovPDF x - kolmogorovPDFApprox x₀ K x|` is bounded by the first omitted Leibniz term. -/
theorem abs_kolmogorovPDF_sub_approx_ge {x₀ x : ℝ} {K : ℕ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hK : 1 / (x₀ * √2) ≤ (K : ℝ) + 1) :
    |kolmogorovPDF x - kolmogorovPDFApprox x₀ K x| ≤
      8 * x * ((K : ℝ) + 1) ^ 2 * Real.exp (-2 * ((K : ℝ) + 1) ^ 2 * x ^ 2) := by
  have hx_pos : 0 < x := hx₀.trans_le hx
  rw [kolmogorovPDF_def, kolmogorovPDF₁_of_pos hx_pos, kolmogorovPDFApprox_of_ge K hx_pos hx,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have h1_le : 1 / (x * √2) ≤ (K : ℝ) + 1 :=
    (one_div_le_one_div_of_le (mul_pos hx₀ (Real.sqrt_pos.mpr two_pos))
      (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg 2))).trans hK
  have ha_anti : Antitone (fun j : ℕ ↦ a (j + K)) := fun j₁ j₂ hj ↦ by
    have hj1 : 1 / (x * √2) ≤ ((j₁ + K : ℕ) : ℝ) + 1 :=
      h1_le.trans (by push_cast; linarith [(Nat.cast_nonneg j₁ : (0 : ℝ) ≤ j₁)])
    have hj2 : 1 / (x * √2) ≤ ((j₂ + K : ℕ) : ℝ) + 1 :=
      h1_le.trans (by push_cast; linarith [(Nat.cast_nonneg j₂ : (0 : ℝ) ≤ j₂)])
    exact (strictAntiOn_sq_mul_exp_neg_sq hx_pos).antitoneOn hj1 hj2
      (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right hj K) 1)
  have hbase := summable_pow_mul_exp_neg_sq 2 (c := 2 * x ^ 2) (by positivity)
  have ha_sum : Summable (fun j : ℕ ↦ a (j + K)) :=
    ((summable_nat_add_iff K).mpr hbase).congr fun j ↦ by dsimp only [a]; push_cast; ring_nf
  have hfull : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) := by
    refine hbase.of_norm_bounded fun k ↦ ?_
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    exact le_of_eq (by ring_nf)
  have hsplit : (∑' k : ℕ, (-1 : ℝ) ^ k * a k) - ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * a k =
      (-1 : ℝ) ^ K * ∑' j : ℕ, (-1 : ℝ) ^ j * a (j + K) := by
    rw [← hfull.sum_add_tsum_nat_add K, add_sub_cancel_left, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [add_comm j K, pow_add]; ring
  have htsum_eq : (∑' k : ℕ, (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 *
      Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) = ∑' k : ℕ, (-1 : ℝ) ^ k * a k :=
    tsum_congr fun k ↦ by dsimp only [a]; ring
  have hfin_eq : (∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 *
      Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) = ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * a k :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring
  rw [htsum_eq, hfin_eq, hsplit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hleib := alternating_series_error_bound (fun j ↦ a (j + K)) ha_anti ha_sum 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] at hleib
  exact (mul_le_mul_of_nonneg_left hleib (by positivity)).trans_eq (by dsimp only [a]; ring)

private lemma summable_kolmogorovPDF₂_terms {x : ℝ} (hx : 0 < x) :
    Summable fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  have h1 : Summable fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2)) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine ((summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).mul_left (Real.pi ^ 2 / (4 * x ^ 2))).congr fun _ ↦ ?_
    ring_nf
  have h2 : Summable fun k : ℕ ↦
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).congr fun _ ↦ ?_
    simp only [pow_zero, one_mul]; congr 1; ring
  exact (h1.sub h2).congr fun _ ↦ by ring

private lemma kolmogorovPDF₂_term_pos {x₀ x : ℝ} {K : ℕ}
    (hx : 0 < x) (hxx₀ : x < x₀) (hK : 2 * x₀ ≤ (2 * (K : ℝ) + 1) * Real.pi)
    {k : ℕ} (hk : K ≤ k) :
    0 < ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hlin : 2 * x < (2 * (k : ℝ) + 1) * Real.pi := by
    calc 2 * x < 2 * x₀ := by linarith
      _ ≤ (2 * (K : ℝ) + 1) * Real.pi := hK
      _ ≤ (2 * (k : ℝ) + 1) * Real.pi := mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
  have hs := sq_lt_sq' (by linarith) hlin
  have hsq : 4 * x ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
    linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring,
      show ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 by ring]
  exact mul_pos (by rw [sub_pos, one_lt_div (by positivity)]; exact hsq) (Real.exp_pos _)

/-- **Lower-tail monotonicity**: for `0 < x < x₀` and `K : ℕ`, `kolmogorovPDFApprox x₀ K x` never
exceeds `kolmogorovPDF x`. -/
theorem kolmogorovPDF_sub_approx_lt_nonneg {x₀ x : ℝ} (K : ℕ) (hx : 0 < x) (hxx₀ : x < x₀) :
    0 ≤ kolmogorovPDF x - kolmogorovPDFApprox x₀ K x := by
  rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_of_pos hx,
    kolmogorovPDFApprox_of_pos_lt K hx hxx₀]
  let g : ℕ → ℝ := fun k ↦
    ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  have hg : Summable g := summable_kolmogorovPDF₂_terms hx
  rcases le_or_gt (2 * x) ((2 * (K : ℝ) + 1) * Real.pi) with hle | hgt
  · rw [← mul_sub, ← hg.sum_add_tsum_nat_add K, add_sub_cancel_left]
    refine mul_nonneg (by positivity) (tsum_nonneg fun j ↦ ?_)
    have hj : 2 * x ≤ (2 * ((j + K : ℕ) : ℝ) + 1) * Real.pi := hle.trans
      (mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        Real.pi_pos.le)
    have hs := sq_le_sq' (by linarith) hj
    have hsq : 4 * x ^ 2 ≤ (2 * ((j + K : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
      linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring,
        show ((2 * ((j + K : ℕ) : ℝ) + 1) * Real.pi) ^ 2 =
          (2 * ((j + K : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 by ring]
    exact mul_nonneg (by rw [sub_nonneg, one_le_div (by positivity)]; exact hsq)
      (Real.exp_pos _).le
  · have hpos : 0 < kolmogorovPDF x := kolmogorovPDF_pos hx
    rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_of_pos hx] at hpos
    have hsum_nonpos : ∑ k ∈ Finset.range K, g k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hk_lt : (k : ℝ) < (K : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
      have hlin : (2 * (k : ℝ) + 1) * Real.pi < 2 * x :=
        (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos).trans hgt
      have hnn : 0 ≤ (2 * (k : ℝ) + 1) * Real.pi := by positivity
      have hs := sq_lt_sq' (by linarith) hlin
      have hsq : (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 < 4 * x ^ 2 := by
        linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring,
          show ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by rw [sub_nonpos, div_le_one (by positivity)]; exact hsq.le) (Real.exp_pos _).le
    have happrox_nonpos : √(2 * Real.pi) / x ^ 2 * ∑ k ∈ Finset.range K, g k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_nonpos
    change 0 ≤ √(2 * Real.pi) / x ^ 2 * ∑' k : ℕ, g k -
      √(2 * Real.pi) / x ^ 2 * ∑ k ∈ Finset.range K, g k
    linarith

private lemma exp_neg_sub_half_mul_le {δ : ℝ} : δ * Real.exp (-δ) ≤ 2 * Real.exp (-δ / 2) := by
  have hexp := Real.add_one_le_exp (δ / 2)
  have hmul := (mul_le_mul_of_nonneg_right (by linarith : δ / 2 ≤ Real.exp (δ / 2))
    (Real.exp_pos (-δ / 2)).le).trans_eq
    (by rw [← Real.exp_add, show δ / 2 + -δ / 2 = 0 by ring, Real.exp_zero])
  have hsplit : Real.exp (-δ) = Real.exp (-δ / 2) * Real.exp (-δ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma inv_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) :
    (1 - Real.exp (-a / 2))⁻¹ ≤ 1 + 2 / a := by
  have hexp_a := Real.add_one_le_exp (a / 2)
  have hneg : Real.exp (-a / 2) = (Real.exp (a / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hr_le : Real.exp (-a / 2) ≤ (1 + a / 2)⁻¹ :=
    hneg.le.trans (inv_anti₀ (by positivity) (by linarith))
  have hsub : 1 - (1 + a / 2)⁻¹ = (a / 2) / (1 + a / 2) := by
    rw [inv_eq_one_div, one_sub_div (by positivity)]; ring
  have h1r : (a / 2) / (1 + a / 2) ≤ 1 - Real.exp (-a / 2) := by linarith
  have hinv := inv_anti₀ (by positivity : 0 < (a / 2) / (1 + a / 2)) h1r
  have hsimp : ((a / 2) / (1 + a / 2))⁻¹ = 1 + 2 / a := by
    rw [inv_div, div_eq_iff (by positivity), add_mul, one_mul, div_mul_div_cancel₀ ha.ne',
      div_self two_ne_zero]
    ring
  exact hinv.trans_eq hsimp

/-- **Lower-tail truncation error bound**: for `0 < x < x₀` and `2 * x₀ ≤ (2 * K + 1) * π`
(every dropped term of `λ₂` is strictly positive), `|kolmogorovPDF x - kolmogorovPDFApprox
x₀ K x|` decays with leading exponent `-((2 * K + 1)² * π²) / (8 * x²)`. -/
theorem abs_kolmogorovPDF_sub_approx_lt {x₀ x : ℝ} {K : ℕ}
    (hx : 0 < x) (hxx₀ : x < x₀) (hK : 2 * x₀ ≤ (2 * (K : ℝ) + 1) * Real.pi) :
    |kolmogorovPDF x - kolmogorovPDFApprox x₀ K x| ≤
      √(2 * Real.pi) / x ^ 2 *
        ((2 * (K : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) + 4) *
        (1 + 4 * x ^ 2 / ((2 * (K : ℝ) + 1) * Real.pi ^ 2)) *
        Real.exp (-((2 * (K : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_of_pos hx,
    kolmogorovPDFApprox_of_pos_lt K hx hxx₀]
  let g : ℕ → ℝ := fun k ↦
    ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  have hg : Summable g := summable_kolmogorovPDF₂_terms hx
  have hdiff_eq : √(2 * Real.pi) / x ^ 2 * ∑' k : ℕ, g k -
      √(2 * Real.pi) / x ^ 2 * ∑ k ∈ Finset.range K, g k =
      √(2 * Real.pi) / x ^ 2 * ∑' m : ℕ, g (m + K) := by
    rw [← mul_sub, ← hg.sum_add_tsum_nat_add K, add_sub_cancel_left]
  rw [hdiff_eq, abs_of_nonneg (mul_nonneg (by positivity)
    (tsum_nonneg fun m ↦ (kolmogorovPDF₂_term_pos hx hxx₀ hK (Nat.le_add_left K m)).le))]
  let u₀ : ℝ := 2 * (K : ℝ) + 1
  let c : ℝ := Real.pi ^ 2 / (8 * x ^ 2)
  let t₀ : ℝ := u₀ ^ 2 * c
  let a : ℝ := u₀ * Real.pi ^ 2 / (2 * x ^ 2)
  let r : ℝ := Real.exp (-a / 2)
  have ha_pos : 0 < a := by positivity
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm_le : ∀ m : ℕ, g (m + K) ≤ (2 * t₀ + 4) * Real.exp (-t₀) * r ^ m := fun m ↦ by
    let δ : ℝ := (4 * u₀ * (m : ℝ) + 4 * (m : ℝ) ^ 2) * c
    have hδ_nn : 0 ≤ δ := by positivity
    have htm_eq : (2 * ((m + K : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x ^ 2) = t₀ + δ := by
      dsimp only [t₀, δ, u₀, c]; push_cast; ring
    have h2t_eq : (2 * ((m + K : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) =
        2 * (t₀ + δ) := by rw [← htm_eq]; ring
    have hg_le : g (m + K) ≤ 2 * (t₀ + δ) * (Real.exp (-t₀) * Real.exp (-δ)) := by
      dsimp only [g]
      rw [neg_div, htm_eq, h2t_eq, neg_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have h1 : Real.exp (-δ) ≤ Real.exp (-δ / 2) := Real.exp_le_exp.mpr (by linarith)
    have hma_le : (m : ℝ) * (a / 2) ≤ δ / 2 := by
      dsimp only [δ, a, c]
      have h4 : (m : ℝ) * (u₀ * Real.pi ^ 2 / (2 * x ^ 2)) =
          4 * u₀ * (m : ℝ) * (Real.pi ^ 2 / (8 * x ^ 2)) := by ring
      linarith [show 0 ≤ 4 * (m : ℝ) ^ 2 * (Real.pi ^ 2 / (8 * x ^ 2)) by positivity]
    have hexp_r : Real.exp (-δ / 2) ≤ r ^ m := by
      dsimp only [r]; rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr
        (by linarith [show (m : ℝ) * (-a / 2) = -((m : ℝ) * (a / 2)) by ring])
    calc g (m + K)
        ≤ Real.exp (-t₀) * (2 * t₀ * Real.exp (-δ) + 2 * (δ * Real.exp (-δ))) := by
          linarith [hg_le]
      _ ≤ Real.exp (-t₀) * (2 * t₀ * Real.exp (-δ / 2) + 2 * (2 * Real.exp (-δ / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left exp_neg_sub_half_mul_le zero_le_two)) (Real.exp_pos _).le
      _ = (2 * t₀ + 4) * Real.exp (-t₀) * Real.exp (-δ / 2) := by ring
      _ ≤ (2 * t₀ + 4) * Real.exp (-t₀) * r ^ m := mul_le_mul_of_nonneg_left hexp_r (by positivity)
  have htsum_le : (∑' m : ℕ, g (m + K)) ≤ (2 * t₀ + 4) * Real.exp (-t₀) * (1 - r)⁻¹ :=
    (((summable_nat_add_iff K).mpr hg).tsum_le_tsum hterm_le
      ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one])
  have hinv_le : (1 - r)⁻¹ ≤ 1 + 4 * x ^ 2 / ((2 * (K : ℝ) + 1) * Real.pi ^ 2) := by
    have h2a : 2 / a = 4 * x ^ 2 / ((2 * (K : ℝ) + 1) * Real.pi ^ 2) := by
      dsimp only [a, u₀]
      field_simp [Real.pi_pos.ne', show 2 * (K : ℝ) + 1 ≠ 0 by positivity]
      norm_num
    exact (inv_one_sub_exp_neg_le ha_pos).trans_eq (by rw [h2a])
  have hbound : √(2 * Real.pi) / x ^ 2 * (∑' m : ℕ, g (m + K)) ≤
      √(2 * Real.pi) / x ^ 2 *
        ((2 * t₀ + 4) * Real.exp (-t₀) * (1 + 4 * x ^ 2 / ((2 * (K : ℝ) + 1) * Real.pi ^ 2))) :=
    mul_le_mul_of_nonneg_left (htsum_le.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
      (by positivity)
  have hexp_eq :
      Real.exp (-t₀) = Real.exp (-((2 * (K : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    dsimp only [t₀, u₀, c]; congr 1; ring
  have h2t₀ : 2 * t₀ = (2 * (K : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) := by
    dsimp only [t₀, u₀, c]; ring
  refine hbound.trans_eq ?_
  rw [hexp_eq, h2t₀]
  ring_nf

/-! ### 3. Numerical Optimality at `xBar = 745.13`, Acceptance Rates, and Moments -/

private lemma kBar₁_745_13_eq_fifteen {x : ℝ} (hx : 0 < x)
    (hlo : 2 * (15 : ℝ) ^ 2 * x ^ 2 ≤ 74513 / 100)
    (hhi : 74513 / 100 < 2 * (16 : ℝ) ^ 2 * x ^ 2) :
    kBar₁ (74513 / 100) x = 15 := by
  have h15 : 15 ≤ kBar₁ (74513 / 100) x := (le_kBar₁_iff (by norm_num) hx 15).mpr hlo
  have h16 : ¬ 16 ≤ kBar₁ (74513 / 100) x := by
    rw [le_kBar₁_iff (by norm_num) hx 16]; exact not_le.mpr hhi
  omega

private lemma kBar₂_745_13_eq_fifteen {x : ℝ} (hx : 0 < x)
    (hlo : (2 * (15 : ℝ) - 1) ^ 2 * 3.15 ^ 2 / (8 * x ^ 2) ≤ 74513 / 100)
    (hhi : 74513 / 100 < (2 * (16 : ℝ) - 1) ^ 2 * 3.14 ^ 2 / (8 * x ^ 2)) :
    kBar₂ (74513 / 100) x = 15 := by
  have hpi_hi : Real.pi ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2
  have hpi_lo : 3.14 ^ 2 < Real.pi ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_gt_d2
  have h15 : 15 ≤ kBar₂ (74513 / 100) x := by
    rw [le_kBar₂_iff (by norm_num) hx (by norm_num), div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hlo; nlinarith
  have h16 : ¬ 16 ≤ kBar₂ (74513 / 100) x := by
    rw [le_kBar₂_iff (by norm_num) hx (by norm_num), not_le, lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hhi; nlinarith
  omega

/-- At `xBar = 745.13` and `x₀ = 1.207`, `kBar₁ (74513 / 100) (1207 / 1000) = 15`
(`main.tex:570-573`). -/
theorem kBar₁_745_13_at_1207 : kBar₁ (74513 / 100) (1207 / 1000) = 15 :=
  kBar₁_745_13_eq_fifteen (by norm_num) (by norm_num) (by norm_num)

/-- At `xBar = 745.13` and `x₀ = 1.207`, `kBar₂ (74513 / 100) (1207 / 1000) = 15`
(`main.tex:570-573`). -/
theorem kBar₂_745_13_at_1207 : kBar₂ (74513 / 100) (1207 / 1000) = 15 :=
  kBar₂_745_13_eq_fifteen (by norm_num) (by norm_num) (by norm_num)

/-- At `xBar = 745.13` and `x₀ = 1.207`, `kStar (74513 / 100) (1207 / 1000) = 15`
(`main.tex:570-573`). -/
theorem kStar_745_13_at_1207 : kStar (74513 / 100) (1207 / 1000) = 15 := by
  rw [kStar_def, kBar₁_745_13_at_1207, kBar₂_745_13_at_1207, max_self]

/-- **Global optimality of `k* = 15`**: for all `x₀ > 0`, `15 ≤ kStar (74513 / 100) x₀`
(`main.tex:572`). -/
theorem fifteen_le_kStar_745_13 (x₀ : ℝ) (hx₀ : 0 < x₀) :
    15 ≤ kStar (74513 / 100) x₀ := by
  by_contra hlt
  have h1 : ¬ 15 ≤ kBar₁ (74513 / 100) x₀ := fun h ↦ hlt (h.trans (le_max_left _ _))
  have h2 : ¬ 15 ≤ kBar₂ (74513 / 100) x₀ := fun h ↦ hlt (h.trans (le_max_right _ _))
  rw [le_kBar₁_iff (by norm_num) hx₀ 15] at h1
  rw [le_kBar₂_iff (by norm_num) hx₀ (by norm_num)] at h2
  have hb1 : (74513 / 100 : ℝ) < 2 * (15 : ℝ) ^ 2 * x₀ ^ 2 := not_le.mp h1
  have hb2 : (74513 / 100 : ℝ) * (8 * x₀ ^ 2) < (2 * (15 : ℝ) - 1) ^ 2 * Real.pi ^ 2 :=
    (lt_div_iff₀ (by positivity)).mp (not_le.mp h2)
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d2
  linarith

/-- Theoretical acceptance rate `1 / M` for the optimized inverse-Gamma proposal with `M = 1.05`
lies in `(0.9523, 0.9524)` (`main.tex:583-584`). -/
theorem invGamma_acceptance_rate_bounds :
    (9523 / 10000 : ℝ) < (105 / 100 : ℝ)⁻¹ ∧ (105 / 100 : ℝ)⁻¹ < 9524 / 10000 := by norm_num

/-- Theoretical acceptance rate `1 / M` for the optimized Gamma proposal with `M = 1.123` lies in
`(0.8904, 0.8905)` (`main.tex:583-584`). -/
theorem gamma_acceptance_rate_bounds :
    (8904 / 10000 : ℝ) < (1123 / 1000 : ℝ)⁻¹ ∧ (1123 / 1000 : ℝ)⁻¹ < 8905 / 10000 := by norm_num

/-- Marsaglia et al. (2003) theoretical mean of the Kolmogorov distribution (`main.tex:592`):
`μ = √(π / 2) * log 2`. -/
noncomputable def kolmogorovMeanFormula : ℝ := √(Real.pi / 2) * Real.log 2

/-- Unfolding lemma for `kolmogorovMeanFormula`. -/
theorem kolmogorovMeanFormula_def :
    kolmogorovMeanFormula = √(Real.pi / 2) * Real.log 2 := by rw [kolmogorovMeanFormula]

/-- Marsaglia et al. (2003) theoretical variance of the Kolmogorov distribution (`main.tex:592`):
`σ² = π² / 12 - μ²`. -/
noncomputable def kolmogorovVarFormula : ℝ := Real.pi ^ 2 / 12 - kolmogorovMeanFormula ^ 2

/-- Unfolding lemma for `kolmogorovVarFormula`. -/
theorem kolmogorovVarFormula_def :
    kolmogorovVarFormula = Real.pi ^ 2 / 12 - kolmogorovMeanFormula ^ 2 := by
  rw [kolmogorovVarFormula]

/-- Rigorous numerical bracket for `kolmogorovMeanFormula`, matching `8.687311 × 10⁻¹` in
`main.tex:592`. -/
theorem kolmogorovMeanFormula_bounds :
    (8687311 / 10000000 : ℝ) < kolmogorovMeanFormula ∧
      kolmogorovMeanFormula < 8687312 / 10000000 := by
  have hsqrt_lo : (1.25331413 : ℝ) < √(Real.pi / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d20]
  have hsqrt_hi : √(Real.pi / 2) < 1.25331414 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d20]
  rw [kolmogorovMeanFormula_def]
  exact ⟨(by norm_num : (8687311 / 10000000 : ℝ) < 1.25331413 * 0.6931471803).trans
      (mul_lt_mul' hsqrt_lo.le Real.log_two_gt_d9 (by norm_num) (by positivity)),
    (mul_lt_mul' hsqrt_hi.le Real.log_two_lt_d9 (Real.log_pos one_lt_two).le
      (by norm_num)).trans (by norm_num)⟩

/-- Rigorous numerical bracket for `kolmogorovVarFormula`, matching `6.777320 × 10⁻²` in
`main.tex:592`. -/
theorem kolmogorovVarFormula_bounds :
    (6777320 / 100000000 : ℝ) < kolmogorovVarFormula ∧
      kolmogorovVarFormula < 6777321 / 100000000 := by
  have hvar_eq : kolmogorovVarFormula = Real.pi ^ 2 / 12 - (Real.pi / 2) * Real.log 2 ^ 2 := by
    rw [kolmogorovVarFormula_def, kolmogorovMeanFormula_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hpi_sq_lo : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_gt_d20
  have hpi_sq_hi : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d20
  have hl2_sq_lo : (0.6931471803 : ℝ) ^ 2 < Real.log 2 ^ 2 :=
    sq_lt_sq' (by linarith [Real.log_pos one_lt_two]) Real.log_two_gt_d9
  have hl2_sq_hi : Real.log 2 ^ 2 < (0.6931471808 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [Real.log_pos one_lt_two]) Real.log_two_lt_d9
  have hprod_lo : (3.14159265358979323846 / 2 : ℝ) * 0.6931471803 ^ 2 <
      (Real.pi / 2) * Real.log 2 ^ 2 :=
    mul_lt_mul' (by linarith [Real.pi_gt_d20]) hl2_sq_lo (by norm_num) (by positivity)
  have hprod_hi : (Real.pi / 2) * Real.log 2 ^ 2 <
      (3.14159265358979323847 / 2 : ℝ) * 0.6931471808 ^ 2 :=
    mul_lt_mul' (by linarith [Real.pi_lt_d20]) hl2_sq_hi (sq_nonneg _) (by positivity)
  rw [hvar_eq]
  constructor <;> linarith

/-! ### 4. Source Discrepancy Disproofs and Sharp Repairs -/

/-- **Sharp repair of `main.tex:189`**: for `x > 0` and `1 / (x * √2) ≤ k`, the moduli
`|derivSeriesTerm₁ k x|` are strictly decreasing (`|derivSeriesTerm₁ (k + 1) x| <
|derivSeriesTerm₁ k x|`). -/
theorem abs_derivSeriesTerm₁_succ_lt {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 1 / (x * √2) ≤ (k : ℝ)) :
    |derivSeriesTerm₁ (k + 1) x| < |derivSeriesTerm₁ k x| := by
  have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hanti := (strictAntiOn_sq_mul_exp_neg_sq hx) hk (hk.trans hk_lt.le) hk_lt
  have habs : ∀ m : ℕ, |derivSeriesTerm₁ m x| =
      4 * x * ((m : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ) ^ 2 * x ^ 2)) := fun m ↦ by
    rw [derivSeriesTerm₁_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      abs_of_nonneg hx.le, abs_of_nonneg (Real.exp_pos _).le]
    ring
  rw [habs (k + 1), habs k]
  exact mul_lt_mul_of_pos_left hanti (by positivity)

/-- Explicit witness at `x = 1, k = 1` satisfying `1 / (1 * √2) < 1` while
`|derivSeriesTerm₁ 2 1| < |derivSeriesTerm₁ 1 1|`. -/
theorem derivSeriesTerm₁_abs_witness_at_one :
    1 / ((1 : ℝ) * √2) < 1 ∧ |derivSeriesTerm₁ 2 1| < |derivSeriesTerm₁ 1 1| := by
  have h1 : 1 / ((1 : ℝ) * √2) < 1 := by
    rw [one_mul, div_lt_one (Real.sqrt_pos.mpr two_pos), Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨h1, abs_derivSeriesTerm₁_succ_lt one_pos (by simpa using h1.le)⟩

/-- **Source erratum disproof (`main.tex:189`, `620`)**: refutes `a_k(x) < a_{k+1}(x)` for
`k > 1 / (x √2)` via `x₀ = 1, x = 1, k = 1`. -/
theorem not_derivSeriesTerm₁_abs_lt_succ :
    ¬ ∀ (x₀ x : ℝ), 0 < x₀ → x₀ ≤ x → ∀ (k : ℕ), 1 ≤ k → 1 / (x * √2) < (k : ℝ) →
      |derivSeriesTerm₁ k x| < |derivSeriesTerm₁ (k + 1) x| := by
  intro h
  obtain ⟨hw1, hw2⟩ := derivSeriesTerm₁_abs_witness_at_one
  exact lt_asymm hw2 (h 1 1 one_pos le_rfl 1 le_rfl (by simpa using hw1))

/-- **Counterexample to `x₀* = 1.207` (`main.tex:558, 572`)**: at `x₀ = 1.2065 < 1.207`,
`kStar (74513 / 100) (12065 / 10000) = 15`. -/
theorem kStar_745_13_at_12065 : kStar (74513 / 100) (12065 / 10000) = 15 := by
  rw [kStar_def, kBar₁_745_13_eq_fifteen (by norm_num) (by norm_num) (by norm_num),
    kBar₂_745_13_eq_fifteen (by norm_num) (by norm_num) (by norm_num), max_self]

/-- **Sharp lower bound on minimizers of `kStar 745.13`**: if `x₀ > 0` and
`kStar (74513 / 100) x₀ = 15`, then `√(2 * (74513 / 100)) / 32 < x₀`. -/
theorem sqrt_div_32_lt_of_kStar_745_13_eq_fifteen {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hk : kStar (74513 / 100) x₀ = 15) :
    √(2 * (74513 / 100)) / 32 < x₀ := by
  have hnot : ¬ 16 ≤ kBar₁ (74513 / 100) x₀ := fun hle ↦ by
    have hmax : 16 ≤ kStar (74513 / 100) x₀ := hle.trans (by rw [kStar_def]; exact le_max_left _ _)
    omega
  rw [le_kBar₁_iff (by norm_num) hx₀ 16] at hnot
  have hgt : (74513 / 100 : ℝ) < 2 * (16 : ℝ) ^ 2 * x₀ ^ 2 := by simpa using not_le.mp hnot
  have hlt : 2 * (74513 / 100 : ℝ) < (x₀ * 32) ^ 2 := by
    linarith [show (x₀ * 32) ^ 2 = 2 * (2 * (16 : ℝ) ^ 2 * x₀ ^ 2) by ring]
  exact (div_lt_iff₀ (by norm_num)).mpr ((Real.sqrt_lt' (by positivity)).mpr hlt)

/-- **Exact infimum characterization (`main.tex:558, 572`)**:
`sInf {x₀ > 0 | ∀ y > 0, kStar (74513 / 100) x₀ ≤ kStar (74513 / 100) y} = √(2 * 745.13) / 32`. -/
theorem sInf_argmin_kStar_745_13 :
    sInf {x₀ : ℝ | 0 < x₀ ∧ ∀ y : ℝ, 0 < y →
        kStar (74513 / 100) x₀ ≤ kStar (74513 / 100) y} =
      √(2 * (74513 / 100)) / 32 := by
  let S : Set ℝ :=
    {x₀ : ℝ | 0 < x₀ ∧ ∀ y : ℝ, 0 < y → kStar (74513 / 100) x₀ ≤ kStar (74513 / 100) y}
  let a : ℝ := √(2 * (74513 / 100)) / 32
  have ha_pos : 0 < a := by positivity
  have hS_ne : S.Nonempty := ⟨1207 / 1000, by norm_num, fun y hy ↦ by
    rw [kStar_745_13_at_1207]; exact fifteen_le_kStar_745_13 y hy⟩
  have ha_lb : ∀ x₀ ∈ S, a ≤ x₀ := fun x₀ hx₀ ↦ by
    have hk_le : kStar (74513 / 100) x₀ ≤ 15 := by
      simpa [kStar_745_13_at_1207] using hx₀.2 (1207 / 1000) (by norm_num)
    have hk_ge : 15 ≤ kStar (74513 / 100) x₀ := fifteen_le_kStar_745_13 x₀ hx₀.1
    exact (sqrt_div_32_lt_of_kStar_745_13_eq_fifteen hx₀.1 (by omega)).le
  have ha_lt_1207 : a < 1207 / 1000 := by
    dsimp only [a]; rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hS_ne ha_lb)
  let x₀ : ℝ := min (1207 / 1000) (a + ε / 2)
  have hx₀_pos : 0 < x₀ := ha_pos.trans (lt_min ha_lt_1207 (by linarith))
  have hk1 : kBar₁ (74513 / 100) x₀ ≤ 15 := by
    by_contra h16
    have hge : 16 ≤ kBar₁ (74513 / 100) x₀ := by omega
    rw [le_kBar₁_iff (by norm_num) hx₀_pos 16] at hge
    have hx₀_gt : a < x₀ := lt_min ha_lt_1207 (by linarith)
    have hsq : (32 * a) ^ 2 < (32 * x₀) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have ha_sq : (32 * a) ^ 2 = 2 * (74513 / 100 : ℝ) := by
      dsimp only [a]
      rw [show 32 * (√(2 * (74513 / 100)) / 32) = √(2 * (74513 / 100)) by ring,
        Real.sq_sqrt (by norm_num)]
    linarith [show (32 * x₀) ^ 2 = 2 * (2 * (16 : ℝ) ^ 2 * x₀ ^ 2) by ring]
  have hk2 : kBar₂ (74513 / 100) x₀ ≤ 15 :=
    (monotoneOn_kBar₂ (74513 / 100) hx₀_pos (by norm_num) (min_le_left _ _)).trans_eq
      kBar₂_745_13_at_1207
  have hx₀_mem : x₀ ∈ S := ⟨hx₀_pos, fun y hy ↦
    (by rw [kStar_def]; exact max_le hk1 hk2 : kStar (74513 / 100) x₀ ≤ 15).trans
      (fifteen_le_kStar_745_13 y hy)⟩
  exact (csInf_le ⟨a, fun x hx ↦ ha_lb x hx⟩ hx₀_mem).trans_lt
    ((min_le_right _ _).trans_lt (show a + ε / 2 < a + ε by linarith))

/-- **Source erratum disproof (`main.tex:558, 572`)**: `x₀* = 1.207` is not equal to
`sInf (argmin_{x₀ > 0} k*(x₀))`, since `1.2065 < 1.207` also achieves `k* = 15`. -/
theorem not_sInf_argmin_kStar_745_13_eq_1207 :
    sInf {x₀ : ℝ | 0 < x₀ ∧ ∀ y : ℝ, 0 < y →
        kStar (74513 / 100) x₀ ≤ kStar (74513 / 100) y} ≠ 1207 / 1000 := by
  intro heq
  have hle : sInf {x₀ : ℝ | 0 < x₀ ∧ ∀ y : ℝ, 0 < y →
      kStar (74513 / 100) x₀ ≤ kStar (74513 / 100) y} ≤ 12065 / 10000 :=
    csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨by norm_num, fun y hy ↦ by
      rw [kStar_745_13_at_12065]; exact fifteen_le_kStar_745_13 y hy⟩
  rw [heq] at hle
  norm_num at hle

end Papers.arxiv_2208_13598
