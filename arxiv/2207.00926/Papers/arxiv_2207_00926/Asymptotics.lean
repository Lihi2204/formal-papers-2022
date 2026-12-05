module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.AuxiliaryH
public import Papers.arxiv_2207_00926.Moments

import Papers.arxiv_2207_00926.FourthMomentsVariance
import Papers.arxiv_2207_00926.AsymptoticsBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-!
# Theorem 1 and Corollary 1: Asymptotic Expansion and Variance of FDP (`arXiv:2207.00926v1`)

This module formalizes the main asymptotic theorems of Section 3.1 of Mei, Yu, and Jiang
(*Asymptotic Uncertainty of False Discovery Proportion*, `arXiv:2207.00926v1`,
`FDP-JASA.tex:191-239`, `Supp.tex:835-896`):

1. **Remainder bounds & Theorem 1** (`rTerm_sq_le`, `rTerm_eq_zero_of_p0_eq_zero`,
   `rTerm_sq_le_refined`, `thm1`): establishes the linear asymptotic expansion
   $\mathrm{FDP}(t) = \mathbb{E}[\bar{V}]/\mathbb{E}[\bar{R}] + m(\bar{V},\bar{R}) +
   r(\bar{V},\bar{R})$ with $\mathbb{E}[m(\bar{V},\bar{R})] = 0$ and
   $\mathbb{E}[r^2(\bar{V},\bar{R})] = o(\mathrm{Var}(m(\bar{V},\bar{R})))$ directly from the
   hypotheses of Theorem 1 (without any lower-fraction assumption on $p_0 / p$).
2. **Corollary 1 (exact and equal-alternative forms)** (`corollary_asym_var_exact`,
   `corollary_asym_var_equal_alt`): proves $\mathrm{Var}(\mathrm{FDP}(t)) /
   (V_1^{\mathrm{exact}}(t) + V_2(t)) \to 1$ whenever $p_0 > 0$ eventually, and
   $\mathrm{Var}(\mathrm{FDP}(t)) / (V_1(t) + V_2(t)) \to 1$ under equal alternative rejection
   probabilities $\xi_j = \bar{\xi}$.

See `Papers.arxiv_2207_00926.AsymptoticsErratum` for the counterexample
`erratum_corollary_asym_var` showing that `Var(FDP(t)) / (V1(t) + V2(t)) → 1` fails in general
without equal alternative rejection probabilities.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Pointwise Quadratic Remainder Bounds and Theorem 1 -/

section Theorem1Section

private lemma expVBar_nonneg {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) : 0 ≤ expVBar t μ := by
  rw [expVBar_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1.le) (Nat.cast_nonneg _)

private lemma expSBar_nonneg {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) : 0 ≤ expSBar t μ := by
  rw [expSBar_def]
  by_cases hp1 : p1 μ = 0
  · simp [hp1]
  · exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (xiBar_pos ht (Nat.pos_of_ne_zero hp1)).le)
      (Nat.cast_nonneg _)

private lemma expVBar_le_expRBar {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) : expVBar t μ ≤ expRBar t μ := by
  rw [expRBar_eq_expVBar_add_expSBar]
  linarith [expSBar_nonneg ht μ]

private lemma VBar_nonneg {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ VBar t μ z :=
  div_nonneg (VCount_nonneg t μ z) (Nat.cast_nonneg _)

private lemma VBar_le_RBar {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    VBar t μ z ≤ RBar t z :=
  div_le_div_of_nonneg_right (VCount_le_RCount t μ z) (Nat.cast_nonneg _)

private lemma RBar_nonneg {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ RBar t z :=
  div_nonneg (RCount_nonneg t z) (Nat.cast_nonneg _)

private lemma RBar_le_one {p : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    RBar t z ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [RBar_def]
  · rw [RBar_def, div_le_one (Nat.cast_pos.mpr hp)]
    exact RCount_le_card t z

private lemma expRBar_le_one {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) : expRBar t μ ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [expRBar_def]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [expRBar_def, div_le_one hp_pos]
    have hsum : (p0 μ : ℝ) + (p1 μ : ℝ) = (p : ℝ) := by exact_mod_cast p0_add_p1 μ
    have hxi : xiBar t μ ≤ 1 := by
      by_cases hp1 : p1 μ = 0
      · simp [xiBar_def, hp1]
      · exact (xiBar_lt_one ht (Nat.pos_of_ne_zero hp1)).le
    calc (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ
        ≤ (p0 μ : ℝ) * 1 + (p1 μ : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hxi (Nat.cast_nonneg _))
      _ = (p : ℝ) := by linarith

/-- When `p0 μ = 0` (no true null hypotheses), `rTerm t μ z = 0` identically. -/
theorem rTerm_eq_zero_of_p0_eq_zero {p : ℕ} (t : ℝ) {μ : EuclideanSpace ℝ (Fin p)}
    (hp0 : p0 μ = 0) (z : EuclideanSpace ℝ (Fin p)) :
    rTerm t μ z = 0 := by
  have hH0 : H0 μ = ∅ := Finset.card_eq_zero.mp (p0_def μ ▸ hp0)
  have hV0 : VCount t μ z = 0 := by simp [VCount_def, hH0]
  have hVB0 : VBar t μ z = 0 := by simp [VBar_def, hV0]
  have hev0 : expVBar t μ = 0 := by simp [expVBar_def, hp0]
  have hfdp0 : fdpVal t μ z = 0 := by simp [fdpVal_def, hV0]
  simp [rTerm_def, mTerm_def, hfdp0, hVB0, hev0]

/-- Pointwise quadratic bound on the FDP linear-expansion remainder `rTerm`:
splitting at the threshold `RBar t z < t / 2` (matching `c = t / 2 ≤ 0.5 * E(RBar)` in
`Supp.tex:837`), `rTerm t μ z ^ 2 ≤ (36 / t ^ 4) * ((VBar - expVBar) ^ 4 + (RBar - expRBar) ^ 4)`.
-/
theorem rTerm_sq_le {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ z : EuclideanSpace ℝ (Fin p)) :
    rTerm t μ z ^ 2 ≤
      (36 / t ^ 4) * ((VBar t μ z - expVBar t μ) ^ 4 + (RBar t z - expRBar t μ) ^ 4) := by
  set v : ℝ := VBar t μ z
  set r : ℝ := RBar t z
  set ev : ℝ := expVBar t μ
  set er : ℝ := expRBar t μ
  have ht_pos : 0 < t := ht.1
  have hv_nn : 0 ≤ v := VBar_nonneg t μ z
  have hr_nn : 0 ≤ r := RBar_nonneg t z
  have hev_nn : 0 ≤ ev := expVBar_nonneg ht μ
  have hev_le_er : ev ≤ er := expVBar_le_expRBar ht μ
  have her_ge_t : t ≤ er := expRBar_ge_t hp ht μ
  have her_pos : 0 < er := lt_of_lt_of_le ht_pos her_ge_t
  by_cases hcut : r < t / 2
  · have hfdp_abs : |fdpVal t μ z - ev / er| ≤ 1 := by
      have hf0 := fdpVal_nonneg t μ z
      have hf1 := fdpVal_le_one t μ z
      have he0 : 0 ≤ ev / er := div_nonneg hev_nn her_pos.le
      have he1 : ev / er ≤ 1 := (div_le_one her_pos).mpr hev_le_er
      rw [abs_le]
      constructor <;> linarith
    have hm_abs : |mTerm t μ z| ≤ 1 / 2 := by
      rw [mTerm_def]
      have hvr_half : v / er ≤ 1 / 2 := by
        have hvr := VBar_le_RBar t μ z
        rw [div_le_iff₀ her_pos]
        linarith
      have hvr_nn : 0 ≤ v / er := div_nonneg hv_nn her_pos.le
      have hr_half : r / er ≤ 1 / 2 := by
        rw [div_le_iff₀ her_pos]
        linarith
      have hr_er_nn : 0 ≤ r / er := div_nonneg hr_nn her_pos.le
      have hev_le1 : ev / er ≤ 1 := (div_le_one her_pos).mpr hev_le_er
      have hev_nn' : 0 ≤ ev / er := div_nonneg hev_nn her_pos.le
      have h2_le : (ev / er ^ 2) * r ≤ 1 / 2 := by
        have hid : (ev / er ^ 2) * r = (ev / er) * (r / er) := by field_simp [her_pos.ne']
        rw [hid]
        nlinarith
      have h2_nn : 0 ≤ (ev / er ^ 2) * r := by positivity
      rw [abs_le]
      constructor <;> linarith
    have hr_abs : |rTerm t μ z| ≤ 3 / 2 := by
      rw [rTerm_def]
      exact (abs_sub _ _).trans (by linarith)
    have hr_sq : rTerm t μ z ^ 2 ≤ 9 / 4 := by
      have h1 : |rTerm t μ z| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
      rw [sq_abs] at h1
      linarith
    have hdiff : t / 2 ≤ er - r := by linarith
    have hpow4 : (t / 2) ^ 4 ≤ (r - er) ^ 4 := by
      have h1 : (t / 2) ^ 4 ≤ (er - r) ^ 4 := pow_le_pow_left₀ (by positivity) hdiff 4
      have h2 : (er - r) ^ 4 = (r - er) ^ 4 := by ring
      linarith
    have hrhs_ge : 9 / 4 ≤ (36 / t ^ 4) * ((v - ev) ^ 4 + (r - er) ^ 4) := by
      have hsum_ge : (t / 2) ^ 4 ≤ (v - ev) ^ 4 + (r - er) ^ 4 := by
        linarith [pow_nonneg (sq_nonneg (v - ev)) 2,
          show (v - ev) ^ 4 = ((v - ev) ^ 2) ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 36 / t ^ 4)
      have hid : (36 / t ^ 4) * (t / 2) ^ 4 = 9 / 4 := by
        field_simp [ht_pos.ne']
        norm_num
      linarith
    exact hr_sq.trans hrhs_ge
  · push Not at hcut
    have hr_pos : 0 < r := lt_of_lt_of_le (half_pos ht_pos) hcut
    have hfdp : fdpVal t μ z = v / r := fdpVal_eq_VBar_div_RBar hp hr_pos.ne'
    have hrem_eq : rTerm t μ z =
        ((v - ev) * er * (er - r) + ev * (er - r) ^ 2) / (r * er ^ 2) := by
      rw [rTerm_def, hfdp, mTerm_def]
      change v / r - ev / er - (v / er - (ev / er ^ 2) * r) = _
      field_simp [hr_pos.ne', her_pos.ne']
      ring
    have hnum_le : |(v - ev) * er * (er - r) + ev * (er - r) ^ 2| ≤
        er * (|v - ev| * |r - er| + (r - er) ^ 2) := by
      have htri := abs_add_le ((v - ev) * er * (er - r)) (ev * (er - r) ^ 2)
      have h1 : |(v - ev) * er * (er - r)| = er * (|v - ev| * |r - er|) := by
        rw [abs_mul, abs_mul, abs_of_pos her_pos, abs_sub_comm er r]
        ring
      have h2 : |ev * (er - r) ^ 2| ≤ er * (r - er) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hev_nn, abs_pow, sq_abs, show (er - r) ^ 2 = (r - er) ^ 2 by
          ring]
        exact mul_le_mul_of_nonneg_right hev_le_er (sq_nonneg _)
      linarith
    have habs_le : |rTerm t μ z| ≤ (|v - ev| * |r - er| + (r - er) ^ 2) / (r * er) := by
      rw [hrem_eq, abs_div, abs_of_pos (mul_pos hr_pos (sq_pos_of_pos her_pos))]
      calc |(v - ev) * er * (er - r) + ev * (er - r) ^ 2| / (r * er ^ 2)
          ≤ (er * (|v - ev| * |r - er| + (r - er) ^ 2)) / (r * er ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (|v - ev| * |r - er| + (r - er) ^ 2) / (r * er) := by
            field_simp [hr_pos.ne', her_pos.ne']
    have hsq_le : rTerm t μ z ^ 2 ≤
        (|v - ev| * |r - er| + (r - er) ^ 2) ^ 2 / (r * er) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      rwa [sq_abs, div_pow] at h1
    have hnum_sq : (|v - ev| * |r - er| + (r - er) ^ 2) ^ 2 ≤
        3 * ((v - ev) ^ 4 + (r - er) ^ 4) := by
      have h2ab : (|v - ev| * |r - er| + (r - er) ^ 2) ^ 2 ≤
          2 * ((|v - ev| * |r - er|) ^ 2 + ((r - er) ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (|v - ev| * |r - er| - (r - er) ^ 2)]
      have hcross : 2 * (|v - ev| * |r - er|) ^ 2 ≤ (v - ev) ^ 4 + (r - er) ^ 4 := by
        have hsq : (|v - ev| * |r - er|) ^ 2 = (v - ev) ^ 2 * (r - er) ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
        rw [hsq]
        nlinarith [sq_nonneg ((v - ev) ^ 2 - (r - er) ^ 2)]
      have h4a : (v - ev) ^ 4 = ((v - ev) ^ 2) ^ 2 := by ring
      have h4b : (r - er) ^ 4 = ((r - er) ^ 2) ^ 2 := by ring
      have hnn_v : 0 ≤ (v - ev) ^ 4 := by rw [h4a]; exact sq_nonneg _
      linarith
    have hden_ge : t ^ 4 / 4 ≤ (r * er) ^ 2 := by
      have hr_er : t ^ 2 / 2 ≤ r * er := by
        calc t ^ 2 / 2 = (t / 2) * t := by ring
          _ ≤ r * er := mul_le_mul hcut her_ge_t ht_pos.le (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hr_er 2
      linarith
    have hdiv_le : 3 * ((v - ev) ^ 4 + (r - er) ^ 4) / (r * er) ^ 2 ≤
        (12 / t ^ 4) * ((v - ev) ^ 4 + (r - er) ^ 4) := by
      rw [div_le_iff₀ (sq_pos_of_pos (mul_pos hr_pos her_pos))]
      have hid : (12 / t ^ 4) * ((v - ev) ^ 4 + (r - er) ^ 4) * (t ^ 4 / 4) =
          3 * ((v - ev) ^ 4 + (r - er) ^ 4) := by
        field_simp [ht_pos.ne']
        ring
      have hsum_nn : 0 ≤ (v - ev) ^ 4 + (r - er) ^ 4 := by
        have h4a : (v - ev) ^ 4 = ((v - ev) ^ 2) ^ 2 := by ring
        have h4b : (r - er) ^ 4 = ((r - er) ^ 2) ^ 2 := by ring
        rw [h4a, h4b]
        positivity
      have hmul' := mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (by positivity : 0 ≤ 12 / t ^ 4)
        hsum_nn)
      linarith
    have h12_le_36 : (12 / t ^ 4) * ((v - ev) ^ 4 + (r - er) ^ 4) ≤
        (36 / t ^ 4) * ((v - ev) ^ 4 + (r - er) ^ 4) := by
      have hsum_nn : 0 ≤ (v - ev) ^ 4 + (r - er) ^ 4 := by
        have h4a : (v - ev) ^ 4 = ((v - ev) ^ 2) ^ 2 := by ring
        have h4b : (r - er) ^ 4 = ((r - er) ^ 2) ^ 2 := by ring
        rw [h4a, h4b]
        positivity
      have hcoef : 12 / t ^ 4 ≤ 36 / t ^ 4 := by gcongr; norm_num
      exact mul_le_mul_of_nonneg_right hcoef hsum_nn
    exact hsq_le.trans ((div_le_div_of_nonneg_right hnum_sq (sq_nonneg _)).trans
      (hdiv_le.trans h12_le_36))

/-- Refined pointwise quadratic bound on `rTerm` avoiding any lower-fraction assumption on
`p0 / p`: vanishes when `p0 μ = 0`, is bounded by `9 / 4` on `{RBar < t / 2}`, and is bounded on
`{RBar ≥ t / 2}` by `(8 / t^4) * ((VBar - expVBar)^2 * (RBar - expRBar)^2 +
(p0 / p)^2 * (RBar - expRBar)^4)` using `expVBar / expRBar ≤ p0 / p`. -/
theorem rTerm_sq_le_refined {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ z : EuclideanSpace ℝ (Fin p)) :
    rTerm t μ z ^ 2 ≤
      (if p0 μ = 0 then 0 else if RBar t z < t / 2 then (9 / 4 : ℝ) else 0) +
        (8 / t ^ 4) * ((VBar t μ z - expVBar t μ) ^ 2 * (RBar t z - expRBar t μ) ^ 2 +
          ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (RBar t z - expRBar t μ) ^ 4) := by
  set v : ℝ := VBar t μ z
  set r : ℝ := RBar t z
  set ev : ℝ := expVBar t μ
  set er : ℝ := expRBar t μ
  have ht_pos : 0 < t := ht.1
  have hr4_nn : 0 ≤ (r - er) ^ 4 := by
    rw [show (r - er) ^ 4 = ((r - er) ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  have hsecond_nn : 0 ≤ (8 / t ^ 4) * ((v - ev) ^ 2 * (r - er) ^ 2 +
      ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (r - er) ^ 4) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) hr4_nn))
  by_cases hp0_zero : p0 μ = 0
  · rw [rTerm_eq_zero_of_p0_eq_zero t hp0_zero z, ite_eq_left hp0_zero, zero_add, sq, zero_mul]
    exact hsecond_nn
  · simp only [hp0_zero, ↓reduceIte]
    have hv_nn : 0 ≤ v := VBar_nonneg t μ z
    have hr_nn : 0 ≤ r := RBar_nonneg t z
    have hev_nn : 0 ≤ ev := expVBar_nonneg ht μ
    have hev_le_er : ev ≤ er := expVBar_le_expRBar ht μ
    have her_ge_t : t ≤ er := expRBar_ge_t hp ht μ
    have her_pos : 0 < er := lt_of_lt_of_le ht_pos her_ge_t
    by_cases hcut : r < t / 2
    · simp only [hcut, ↓reduceIte]
      have hfdp_abs : |fdpVal t μ z - ev / er| ≤ 1 := by
        have hf0 := fdpVal_nonneg t μ z
        have hf1 := fdpVal_le_one t μ z
        have he0 : 0 ≤ ev / er := div_nonneg hev_nn her_pos.le
        have he1 : ev / er ≤ 1 := (div_le_one her_pos).mpr hev_le_er
        rw [abs_le]
        constructor <;> linarith
      have hm_abs : |mTerm t μ z| ≤ 1 / 2 := by
        rw [mTerm_def]
        have hvr_half : v / er ≤ 1 / 2 := by
          have hvr := VBar_le_RBar t μ z
          rw [div_le_iff₀ her_pos]
          linarith
        have hvr_nn : 0 ≤ v / er := div_nonneg hv_nn her_pos.le
        have hr_half : r / er ≤ 1 / 2 := by
          rw [div_le_iff₀ her_pos]
          linarith
        have hr_er_nn : 0 ≤ r / er := div_nonneg hr_nn her_pos.le
        have hev_le1 : ev / er ≤ 1 := (div_le_one her_pos).mpr hev_le_er
        have hev_nn' : 0 ≤ ev / er := div_nonneg hev_nn her_pos.le
        have h2_le : (ev / er ^ 2) * r ≤ 1 / 2 := by
          have hid : (ev / er ^ 2) * r = (ev / er) * (r / er) := by field_simp [her_pos.ne']
          rw [hid]
          nlinarith
        have h2_nn : 0 ≤ (ev / er ^ 2) * r := by positivity
        rw [abs_le]
        constructor <;> linarith
      have hr_abs : |rTerm t μ z| ≤ 3 / 2 := by
        rw [rTerm_def]
        exact (abs_sub _ _).trans (by linarith)
      have hr_sq : rTerm t μ z ^ 2 ≤ 9 / 4 := by
        have h1 : |rTerm t μ z| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
        rw [sq_abs] at h1
        linarith
      linarith
    · simp only [hcut, ↓reduceIte, zero_add]
      push Not at hcut
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos ht_pos) hcut
      have hfdp : fdpVal t μ z = v / r := fdpVal_eq_VBar_div_RBar hp hr_pos.ne'
      have hrem_eq : rTerm t μ z =
          ((v - ev) * er * (er - r) + ev * (er - r) ^ 2) / (r * er ^ 2) := by
        rw [rTerm_def, hfdp, mTerm_def]
        change v / r - ev / er - (v / er - (ev / er ^ 2) * r) = _
        field_simp [hr_pos.ne', her_pos.ne']
        ring
      have hev_ratio : ev ≤ ((p0 μ : ℝ) / (p : ℝ)) * er := by
        have hev_eq : ev = ((p0 μ : ℝ) / (p : ℝ)) * t := by
          dsimp only [ev]
          rw [expVBar_def]
          ring
        rw [hev_eq]
        exact mul_le_mul_of_nonneg_left her_ge_t (by positivity)
      have hnum_le : |(v - ev) * er * (er - r) + ev * (er - r) ^ 2| ≤
          er * (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) := by
        have htri := abs_add_le ((v - ev) * er * (er - r)) (ev * (er - r) ^ 2)
        have h1 : |(v - ev) * er * (er - r)| = er * (|v - ev| * |r - er|) := by
          rw [abs_mul, abs_mul, abs_of_pos her_pos, abs_sub_comm er r]
          ring
        have h2 : |ev * (er - r) ^ 2| ≤ er * (((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) := by
          rw [abs_mul, abs_of_nonneg hev_nn, abs_pow, sq_abs,
            show (er - r) ^ 2 = (r - er) ^ 2 by ring, ← mul_assoc,
            mul_comm er ((p0 μ : ℝ) / (p : ℝ))]
          exact mul_le_mul_of_nonneg_right hev_ratio (sq_nonneg _)
        linarith
      have habs_le : |rTerm t μ z| ≤
          (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) / (r * er) := by
        rw [hrem_eq, abs_div, abs_of_pos (mul_pos hr_pos (sq_pos_of_pos her_pos))]
        calc |(v - ev) * er * (er - r) + ev * (er - r) ^ 2| / (r * er ^ 2)
            ≤ (er * (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2)) /
                (r * er ^ 2) := div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) / (r * er) := by
              field_simp [hr_pos.ne', her_pos.ne']
      have hsq_le : rTerm t μ z ^ 2 ≤
          (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) ^ 2 / (r * er) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        rwa [sq_abs, div_pow] at h1
      have hnum_sq : (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) ^ 2 ≤
          2 * ((v - ev) ^ 2 * (r - er) ^ 2 + ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (r - er) ^ 4) := by
        have h2ab : (|v - ev| * |r - er| + ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) ^ 2 ≤
            2 * ((|v - ev| * |r - er|) ^ 2 + (((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) ^ 2) := by
          nlinarith [sq_nonneg (|v - ev| * |r - er| - ((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2)]
        have hsq1 : (|v - ev| * |r - er|) ^ 2 = (v - ev) ^ 2 * (r - er) ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
        have hsq2 : (((p0 μ : ℝ) / (p : ℝ)) * (r - er) ^ 2) ^ 2 =
            ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (r - er) ^ 4 := by ring
        linarith
      have hden_ge : t ^ 4 / 4 ≤ (r * er) ^ 2 := by
        have hr_er : t ^ 2 / 2 ≤ r * er := by
          calc t ^ 2 / 2 = (t / 2) * t := by ring
            _ ≤ r * er := mul_le_mul hcut her_ge_t ht_pos.le (by positivity)
        have hsq := pow_le_pow_left₀ (by positivity) hr_er 2
        linarith
      have hdiv_le :
          2 * ((v - ev) ^ 2 * (r - er) ^ 2 + ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (r - er) ^ 4) /
              (r * er) ^ 2 ≤
            (8 / t ^ 4) *
              ((v - ev) ^ 2 * (r - er) ^ 2 + ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (r - er) ^ 4) := by
        rw [div_le_iff₀ (sq_pos_of_pos (mul_pos hr_pos her_pos))]
        set W : ℝ := (v - ev) ^ 2 * (r - er) ^ 2 + ((p0 μ : ℝ) / (p : ℝ)) ^ 2 * (r - er) ^ 4
        have hW_nn : 0 ≤ W := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) hr4_nn)
        have hid : (8 / t ^ 4) * W * (t ^ 4 / 4) = 2 * W := by
          field_simp [ht_pos.ne']
          ring
        have hmul' := mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (by positivity : 0 ≤ 8 / t ^ 4) hW_nn)
        linarith
      exact hsq_le.trans ((div_le_div_of_nonneg_right hnum_sq (sq_nonneg _)).trans hdiv_le)

private lemma measurable_rTerm {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin p) => rTerm t μ z) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin p) => mTerm t μ z) := by
    simp_rw [mTerm_def]
    exact ((measurable_VBar t μ).div_const _).sub ((measurable_RBar t).const_mul _)
  exact ((measurable_fdpVal t μ).sub_const _).sub hm

private lemma integrable_rTerm_sq_id {p : ℕ} {P : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure P] (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun z => rTerm t μ z ^ 2) P := by
  have her_ge_t : t ≤ expRBar t μ := expRBar_ge_t hp ht μ
  have her_pos : 0 < expRBar t μ := lt_of_lt_of_le ht.1 her_ge_t
  have hev_nn := expVBar_nonneg ht μ
  have hev_le_er : expVBar t μ ≤ expRBar t μ := expVBar_le_expRBar ht μ
  set B : ℝ := 2 + 2 / t
  refine Integrable.of_bound ((measurable_rTerm t μ).pow_const 2).aestronglyMeasurable (B ^ 2)
    (ae_of_all P fun z => ?_)
  have hB : |rTerm t μ z| ≤ B := by
    have hf0 := fdpVal_nonneg t μ z
    have hf1 := fdpVal_le_one t μ z
    have he0 : 0 ≤ expVBar t μ / expRBar t μ := div_nonneg hev_nn her_pos.le
    have he1 : expVBar t μ / expRBar t μ ≤ 1 := (div_le_one her_pos).mpr hev_le_er
    have hv0 := VBar_nonneg t μ z
    have hv1 : VBar t μ z ≤ 1 := (VBar_le_RBar t μ z).trans (RBar_le_one t z)
    have hr0 := RBar_nonneg t z
    have hr1 : RBar t z ≤ 1 := RBar_le_one t z
    have ht1 : VBar t μ z / expRBar t μ ≤ 1 / t :=
      (div_le_div_of_nonneg_right hv1 her_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one ht.1 her_ge_t)
    have ht2 : (expVBar t μ / expRBar t μ ^ 2) * RBar t z ≤ 1 / t := by
      have hid : (expVBar t μ / expRBar t μ ^ 2) * RBar t z =
          (expVBar t μ / expRBar t μ) * (RBar t z / expRBar t μ) := by
        field_simp [her_pos.ne']
      rw [hid]
      have hrr_nn : 0 ≤ RBar t z / expRBar t μ := div_nonneg hr0 her_pos.le
      have hrr : RBar t z / expRBar t μ ≤ 1 / t :=
        (div_le_div_of_nonneg_right hr1 her_pos.le).trans
          (div_le_div_of_nonneg_left zero_le_one ht.1 her_ge_t)
      nlinarith
    have ht1_nn : 0 ≤ VBar t μ z / expRBar t μ := div_nonneg hv0 her_pos.le
    have ht2_nn : 0 ≤ (expVBar t μ / expRBar t μ ^ 2) * RBar t z := by positivity
    rw [rTerm_def, mTerm_def, abs_le]
    dsimp only [B]
    rw [show (2 : ℝ) / t = 2 * (1 / t) by ring]
    constructor <;> linarith
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hB 2

/-- **Theorem 1** (`FDP-JASA.tex:191-207`, `Supp.tex:835-883`): under the assumptions of Theorem 1
(with standing `0 < p1 (μ p)` eventually so `xiBar` is well-defined), `fdpVal` decomposes as
`expVBar / expRBar + mTerm + rTerm` where `mTerm` has mean `0` and `E[rTerm^2] = o(Var[mTerm])`. -/
theorem thm1 {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ))
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond2 : ∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ))
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ))) :
    (∀ p z, fdpVal t (μ p) z =
        expVBar t (μ p) / expRBar t (μ p) + mTerm t (μ p) z + rTerm t (μ p) z) ∧
      (∀ p, ∫ ω, mTerm t (μ p) (Z p ω) ∂P p = 0) ∧
      ((fun p : ℕ => ∫ ω, rTerm t (μ p) (Z p ω) ^ 2 ∂P p) =o[atTop]
        fun p : ℕ => Var[fun ω => mTerm t (μ p) (Z p ω); P p]) := by
  refine ⟨fun p z => mTerm_add_rTerm t (μ p) z,
    fun p => integral_mTerm_eq_zero (hZ p) (hSigma p) (hdiag p) ht, ?_⟩
  let Q : ∀ p : ℕ, Measure (EuclideanSpace ℝ (Fin p)) := fun p =>
    multivariateGaussian (μ p) (Sigma p)
  have hZ_id : ∀ p, HasLaw (fun z : EuclideanSpace ℝ (Fin p) => z)
      (multivariateGaussian (μ p) (Sigma p)) (Q p) := fun _ => HasLaw.id
  have hcross_o := cross_VBar_RBar_sq_isLittleO ht hZ_id hSigma hdiag hp1_pos h_ratio hcond0
    hcond1 hcond2 hcond3
  have hR4_o := scaled_RBar_fourth_isLittleO ht hZ_id hSigma hdiag hp1_pos h_ratio hcond0 hcond1
    hcond2 hcond3
  have htail_tend := measureReal_RBar_lt_half_mul_p_sq_tendsto_zero ht hZ_id hSigma hdiag hcond0
  obtain ⟨c_low, hc_low, hvar_m⟩ :=
    var_mTerm_lower_unscaled ht hZ_id hSigma hdiag hp1_pos h_ratio hcond1 hcond3
  set TargetQ : ℕ → ℝ := fun p => Var[fun z => mTerm t (μ p) z; Q p]
  have htail_o : (fun p : ℕ =>
      if p0 (μ p) = 0 then (0 : ℝ) else (9 / 4 : ℝ) * (Q p).real {z | RBar t z < t / 2}) =o[atTop]
      TargetQ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ_pos : 0 < ε * c_low / (9 / 4) := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htail_tend (ε * c_low / (9 / 4)) hδ_pos
    filter_upwards [eventually_ge_atTop (max 1 N1), hvar_m] with p hp hvm
    have hp1 : 1 ≤ p := le_trans (le_max_left 1 N1) hp
    have ht_lt := hN1 p (le_trans (le_max_right 1 N1) hp)
    have hTQ_nn : 0 ≤ TargetQ p := variance_nonneg _ _
    rw [Real.norm_of_nonneg hTQ_nn]
    by_cases hp0_zero : p0 (μ p) = 0
    · rw [ite_eq_left hp0_zero, norm_zero]; positivity
    · simp only [hp0_zero, ↓reduceIte]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hp0_ge1 : (1 : ℝ) ≤ p0 (μ p) := by exact_mod_cast Nat.pos_of_ne_zero hp0_zero
      have hprod_nn : 0 ≤ (p : ℝ) ^ 2 * (Q p).real {z | RBar t z < t / 2} :=
        mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn] at ht_lt
      rw [Real.norm_of_nonneg (by positivity)]
      have hS0_nn : 0 ≤ ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hqs_nn : 0 ≤ (p0 (μ p) : ℝ) ^ 2 *
          Var[fun z => SCount t (μ p) z; Q p] / (p : ℝ) ^ 4 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (by positivity)
      have hinv_le : 1 / (p : ℝ) ^ 2 ≤ TargetQ p / c_low := by
        rw [le_div_iff₀ hc_low, mul_comm]
        have h1 : 1 / (p : ℝ) ^ 2 ≤
            ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
              (p0 (μ p) : ℝ)) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right hqs_nn)) hc_low.le
        exact h2.trans hvm
      calc (9 / 4 : ℝ) * (Q p).real {z | RBar t z < t / 2}
          = (9 / 4 : ℝ) * ((p : ℝ) ^ 2 * (Q p).real {z | RBar t z < t / 2}) *
              (1 / (p : ℝ) ^ 2) := by
            generalize (Q p).real {z | RBar t z < t / 2} = q_tail
            field_simp [hp_pos.ne']
        _ ≤ (9 / 4 : ℝ) * (ε * c_low / (9 / 4)) * (TargetQ p / c_low) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_lt.le (by norm_num)) hinv_le
              (by positivity) (by positivity)
        _ = ε * TargetQ p := by field_simp [hc_low.ne']
  have hsum_o := htail_o.add ((hcross_o.add hR4_o).const_mul_left (8 / t ^ 4))
  have hr2_Q_o : (fun p : ℕ => ∫ z, rTerm t (μ p) z ^ 2 ∂Q p) =o[atTop] TargetQ := by
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO hsum_o
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hint_r2 := integrable_rTerm_sq_id (P := Q p) (by omega) ht (μ p)
    have hmeas_cut : MeasurableSet {z : EuclideanSpace ℝ (Fin p) | RBar t z < t / 2} :=
      measurableSet_lt (measurable_RBar t) measurable_const
    have hint_ind : Integrable
        (fun z : EuclideanSpace ℝ (Fin p) =>
          if p0 (μ p) = 0 then (0 : ℝ) else if RBar t z < t / 2 then (9 / 4 : ℝ) else 0) (Q p) := by
      by_cases hp0_z : p0 (μ p) = 0
      · simp [hp0_z]
      · simp only [hp0_z, ↓reduceIte]
        have heq : (fun z : EuclideanSpace ℝ (Fin p) =>
            if RBar t z < t / 2 then (9 / 4 : ℝ) else 0) =
            {z | RBar t z < t / 2}.indicator (fun _ => (9 / 4 : ℝ)) := by
          ext z; simp [Set.indicator_apply]
        rw [heq]
        exact (integrable_const (9 / 4 : ℝ)).indicator hmeas_cut
    have her_nn : 0 ≤ expRBar t (μ p) :=
      (expVBar_nonneg ht (μ p)).trans (expVBar_le_expRBar ht (μ p))
    have hv_bdd : ∀ z : EuclideanSpace ℝ (Fin p), |VBar t (μ p) z - expVBar t (μ p)| ≤ 1 :=
      fun z => abs_le.mpr ⟨by linarith [VBar_nonneg t (μ p) z,
        (expVBar_le_expRBar ht (μ p)).trans (expRBar_le_one ht (μ p))],
        by linarith [(VBar_le_RBar t (μ p) z).trans (RBar_le_one t z), expVBar_nonneg ht (μ p)]⟩
    have hr_bdd : ∀ z : EuclideanSpace ℝ (Fin p), |RBar t z - expRBar t (μ p)| ≤ 1 :=
      fun z => abs_le.mpr ⟨by linarith [RBar_nonneg t z, expRBar_le_one ht (μ p)],
        by linarith [RBar_le_one t z, her_nn]⟩
    have hint_cross : Integrable (fun z =>
        (VBar t (μ p) z - expVBar t (μ p)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 2) (Q p) :=
      Integrable.of_bound
        ((((measurable_VBar t (μ p)).sub_const _).pow_const 2).mul
          (((measurable_RBar t).sub_const _).pow_const 2)).aestronglyMeasurable 1
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hv_bdd z) 2)
            (pow_le_pow_left₀ (abs_nonneg _) (hr_bdd z) 2) (by positivity)
            (by norm_num)).trans_eq (by norm_num))
    have hint_r4 : Integrable (fun z => (RBar t z - expRBar t (μ p)) ^ 4) (Q p) :=
      Integrable.of_bound (((measurable_RBar t).sub_const _).pow_const 4).aestronglyMeasurable 1
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hr_bdd z) 4).trans_eq (by norm_num))
    have hint_r4_sc : Integrable
        (fun z => ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 4) (Q p) :=
      hint_r4.const_mul (((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2)
    have hint_inner : Integrable (fun z =>
        (VBar t (μ p) z - expVBar t (μ p)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 2 +
          ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 4) (Q p) :=
      hint_cross.add hint_r4_sc
    have hint_sum : Integrable (fun z => (8 / t ^ 4) *
        ((VBar t (μ p) z - expVBar t (μ p)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 2 +
          ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 4)) (Q p) :=
      hint_inner.const_mul (8 / t ^ 4)
    have hint_rhs : Integrable (fun z =>
        (if p0 (μ p) = 0 then (0 : ℝ) else if RBar t z < t / 2 then (9 / 4 : ℝ) else 0) +
          (8 / t ^ 4) *
            ((VBar t (μ p) z - expVBar t (μ p)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 2 +
              ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * (RBar t z - expRBar t (μ p)) ^ 4)) (Q p) :=
      hint_ind.add hint_sum
    have hmono :=
      integral_mono hint_r2 hint_rhs (fun z => rTerm_sq_le_refined (by omega) ht (μ p) z)
    rw [integral_add hint_ind hint_sum, integral_const_mul,
      integral_add hint_cross hint_r4_sc, integral_const_mul] at hmono
    have hind_eq : ∫ z, (if p0 (μ p) = 0 then (0 : ℝ) else
          if RBar t z < t / 2 then (9 / 4 : ℝ) else 0) ∂Q p =
        if p0 (μ p) = 0 then 0 else (9 / 4 : ℝ) * (Q p).real {z | RBar t z < t / 2} := by
      by_cases hp0_z : p0 (μ p) = 0
      · simp [hp0_z]
      · simp only [hp0_z, ↓reduceIte]
        have heq : (fun z : EuclideanSpace ℝ (Fin p) =>
            if RBar t z < t / 2 then (9 / 4 : ℝ) else 0) =
            fun z => (9 / 4 : ℝ) * ({z | RBar t z < t / 2}.indicator 1 z) := by
          ext z; simp [Set.indicator_apply]
        rw [heq, integral_const_mul, integral_indicator_one hmeas_cut]
    rw [hind_eq] at hmono
    have hlhs_nn : 0 ≤ ∫ z, rTerm t (μ p) z ^ 2 ∂Q p := integral_nonneg fun _ => sq_nonneg _
    have hrhs_nn : 0 ≤ (if p0 (μ p) = 0 then 0 else
          (9 / 4 : ℝ) * (Q p).real {z | RBar t z < t / 2}) +
        (8 / t ^ 4) * ((∫ z, (VBar t (μ p) z - expVBar t (μ p)) ^ 2 *
          (RBar t z - expRBar t (μ p)) ^ 2 ∂Q p) +
          ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * ∫ z, (RBar t z - expRBar t (μ p)) ^ 4 ∂Q p) := by
      have hi_nn : 0 ≤ if p0 (μ p) = 0 then 0 else
          (9 / 4 : ℝ) * (Q p).real {z | RBar t z < t / 2} := by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg]
      have hc_nn : 0 ≤ ∫ z, (VBar t (μ p) z - expVBar t (μ p)) ^ 2 *
          (RBar t z - expRBar t (μ p)) ^ 2 ∂Q p :=
        integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hr_nn : 0 ≤ ∫ z, (RBar t z - expRBar t (μ p)) ^ 4 ∂Q p :=
        integral_nonneg fun _ => by positivity
      have ht_p : 0 < t := ht.1
      positivity
    rw [one_mul, Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
    exact hmono
  refine hr2_Q_o.congr' ?_ ?_
  · exact Eventually.of_forall fun p =>
      ((hZ p).integral_comp ((measurable_rTerm t (μ p)).pow_const 2).aestronglyMeasurable).symm
  · filter_upwards [eventually_ge_atTop 1] with p hp
    dsimp only [TargetQ]
    rw [variance_mTerm_eq_V1Exact_add_V2 (by omega) ht (hZ_id p) (hSigma p) (hdiag p),
      variance_mTerm_eq_V1Exact_add_V2 (by omega) ht (hZ p) (hSigma p) (hdiag p)]

end Theorem1Section

/-! ### Corollary 1: Asymptotic Variance Ratio -/

section Corollary1Section

private lemma abs_covariance_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  have hquad : ∀ r : ℝ, 0 ≤ Var[X; P] - 2 * r * cov[X, Y; P] + r ^ 2 * Var[Y; P] := fun r => by
    have h0 := variance_nonneg (fun ω => X ω - r * Y ω) P
    rw [variance_fun_sub hX (hY.const_mul r), variance_const_mul r,
      covariance_const_mul_right r] at h0
    linarith only [h0]
  by_cases hY0 : Var[Y; P] = 0
  · have hc0 : cov[X, Y; P] = 0 := by
      by_contra hne
      have h1 := hquad ((Var[X; P] + 1) / (2 * cov[X, Y; P]))
      rw [hY0, mul_zero, add_zero] at h1
      have hmul : 2 * ((Var[X; P] + 1) / (2 * cov[X, Y; P])) * cov[X, Y; P] =
          Var[X; P] + 1 := by
        field_simp [hne]
      linarith
    simp [hc0, hY0]
  · have hYpos : 0 < Var[Y; P] := lt_of_le_of_ne (variance_nonneg Y P) (Ne.symm hY0)
    have h1 := hquad (cov[X, Y; P] / Var[Y; P])
    have hcalc : Var[X; P] - 2 * (cov[X, Y; P] / Var[Y; P]) * cov[X, Y; P] +
        (cov[X, Y; P] / Var[Y; P]) ^ 2 * Var[Y; P] =
        (Var[X; P] * Var[Y; P] - cov[X, Y; P] ^ 2) / Var[Y; P] := by
      field_simp [hYpos.ne']
      ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma memLp_mTerm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} (t : ℝ) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : AEMeasurable Z P) (μ : EuclideanSpace ℝ (Fin p)) :
    MemLp (fun ω => mTerm t μ (Z ω)) 2 P := by
  have h1 : (fun ω => mTerm t μ (Z ω)) =
      fun ω => (expRBar t μ)⁻¹ * VBar t μ (Z ω) -
        (expVBar t μ / expRBar t μ ^ 2) * RBar t (Z ω) := by
    ext ω
    rw [mTerm_def, div_eq_inv_mul]
  rw [h1]
  exact ((memLp_VBar hZ t μ 2).const_mul _).sub ((memLp_RBar hZ t 2).const_mul _)

private lemma memLp_rTerm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} (t : ℝ) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : AEMeasurable Z P) (μ : EuclideanSpace ℝ (Fin p)) :
    MemLp (fun ω => rTerm t μ (Z ω)) 2 P := by
  have h1 : (fun ω => rTerm t μ (Z ω)) =
      fun ω => fdpVal t μ (Z ω) - expVBar t μ / expRBar t μ - mTerm t μ (Z ω) :=
    rfl
  rw [h1]
  exact ((memLp_fdpVal hZ t μ 2).sub (memLp_const _)).sub (memLp_mTerm_two t hZ μ)

/-- **Corollary 1 (repaired exact form)** (`FDP-JASA.tex:222-239`, `Supp.tex:886-896`):
under the hypotheses of `thm1` and `∀ᶠ p, 0 < p0 (μ p)` (so `V1Exact + V2 > 0` eventually),
$\mathrm{Var}(\mathrm{FDP}(t)) / (V_1^{\mathrm{exact}}(t) + V_2(t)) \to 1$ as $p \to \infty$. -/
theorem corollary_asym_var_exact {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)} {μ : ∀ p, EuclideanSpace ℝ (Fin p)}
    {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p0 (μ p))
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ))
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond2 : ∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ))
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ))) :
    Tendsto (fun p : ℕ =>
        Var[fun ω => fdpVal t (μ p) (Z p ω); P p] / (V1Exact t (μ p) + V2 t (μ p) (Sigma p)))
      atTop (𝓝 1) := by
  have hr2_o := (thm1 ht hZ hSigma hdiag hp1_pos h_ratio hcond0 hcond1 hcond2 hcond3).2.2
  obtain ⟨c_low, hc_low, hvar_m⟩ :=
    var_mTerm_lower_unscaled ht hZ hSigma hdiag hp1_pos h_ratio hcond1 hcond3
  have hvm_pos : ∀ᶠ p in atTop, 0 < Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
    filter_upwards [eventually_ge_atTop 1, hp0_pos, hvar_m] with p hp hp0 hvm
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp0_r : (0 : ℝ) < p0 (μ p) := Nat.cast_pos.mpr hp0
    have hS0_nn : 0 ≤ ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hq0_pos : 0 < ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
        (p0 (μ p) : ℝ)) / (p : ℝ) ^ 2 := div_pos (by linarith) (sq_pos_of_pos hp_pos)
    have hqs_nn : 0 ≤ (p0 (μ p) : ℝ) ^ 2 *
        Var[fun ω => SCount t (μ p) (Z p ω); P p] / (p : ℝ) ^ 4 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (by positivity)
    exact lt_of_lt_of_le (mul_pos hc_low (add_pos_of_pos_of_nonneg hq0_pos hqs_nn)) hvm
  have hu_tend : Tendsto (fun p : ℕ =>
      Var[fun ω => rTerm t (μ p) (Z p ω); P p] / Var[fun ω => mTerm t (μ p) (Z p ω); P p])
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hr2_o.bound (half_pos hε))
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp hvm_pos
    refine ⟨max N1 N2, fun p hp => ?_⟩
    have _instP : IsProbabilityMeasure (P p) := (hZ p).isProbabilityMeasure
    have hbd := hN1 p (le_trans (le_max_left N1 N2) hp)
    have hvp := hN2 p (le_trans (le_max_right N1 N2) hp)
    have hrm : AEStronglyMeasurable (fun ω => rTerm t (μ p) (Z p ω)) (P p) :=
      (memLp_rTerm_two t (hZ p).aemeasurable (μ p)).aestronglyMeasurable
    have hle_exp := variance_le_expectation_sq hrm
    have hr_nn : 0 ≤ Var[fun ω => rTerm t (μ p) (Z p ω); P p] := variance_nonneg _ _
    have hint_nn : 0 ≤ ∫ ω, rTerm t (μ p) (Z p ω) ^ 2 ∂P p :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg hvp.le] at hbd
    have hle_ratio : Var[fun ω => rTerm t (μ p) (Z p ω); P p] /
        Var[fun ω => mTerm t (μ p) (Z p ω); P p] ≤ ε / 2 := by
      rw [div_le_iff₀ hvp]
      exact hle_exp.trans hbd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hr_nn hvp.le)]
    linarith
  have hratio_m : Tendsto (fun p : ℕ =>
      Var[fun ω => fdpVal t (μ p) (Z p ω); P p] / Var[fun ω => mTerm t (μ p) (Z p ω); P p])
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hη_pos : 0 < min (ε / 2) ((ε / 4) ^ 2) := lt_min (half_pos hε) (by positivity)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hu_tend (min (ε / 2) ((ε / 4) ^ 2)) hη_pos
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp hvm_pos
    refine ⟨max N1 N2, fun p hp => ?_⟩
    have _instP : IsProbabilityMeasure (P p) := (hZ p).isProbabilityMeasure
    have hu_lt := hN1 p (le_trans (le_max_left N1 N2) hp)
    have hvp := hN2 p (le_trans (le_max_right N1 N2) hp)
    have hMemM := memLp_mTerm_two t (hZ p).aemeasurable (μ p)
    have hMemR := memLp_rTerm_two t (hZ p).aemeasurable (μ p)
    have hF_eq : (fun ω => fdpVal t (μ p) (Z p ω)) =
        fun ω => expVBar t (μ p) / expRBar t (μ p) + (mTerm t (μ p) (Z p ω) +
          rTerm t (μ p) (Z p ω)) := by
      ext ω
      rw [mTerm_add_rTerm, add_assoc]
    have hX_meas : AEStronglyMeasurable
        (fun ω => mTerm t (μ p) (Z p ω) + rTerm t (μ p) (Z p ω)) (P p) :=
      hMemM.aestronglyMeasurable.add hMemR.aestronglyMeasurable
    have hvarF : Var[fun ω => fdpVal t (μ p) (Z p ω); P p] =
        Var[fun ω => mTerm t (μ p) (Z p ω); P p] +
          2 * cov[fun ω => mTerm t (μ p) (Z p ω), fun ω => rTerm t (μ p) (Z p ω); P p] +
          Var[fun ω => rTerm t (μ p) (Z p ω); P p] := by
      rw [hF_eq, variance_const_add hX_meas, variance_fun_add hMemM hMemR]
    set vM := Var[fun ω => mTerm t (μ p) (Z p ω); P p]
    set vR := Var[fun ω => rTerm t (μ p) (Z p ω); P p]
    set cMR := cov[fun ω => mTerm t (μ p) (Z p ω), fun ω => rTerm t (μ p) (Z p ω); P p]
    have hsplit : Var[fun ω => fdpVal t (μ p) (Z p ω); P p] / vM - 1 =
        2 * (cMR / vM) + vR / vM := by
      rw [hvarF]
      field_simp [hvp.ne']
      ring
    have hu_nn : 0 ≤ vR / vM := div_nonneg (variance_nonneg _ _) hvp.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn] at hu_lt
    have hvR_lt : vR / vM < ε / 2 := hu_lt.trans_le (min_le_left _ _)
    have hcs_ratio : (cMR / vM) ^ 2 ≤ vR / vM := by
      have hcs := abs_covariance_sq_le hMemM hMemR
      have h1 : cMR ^ 2 / vM ^ 2 ≤ (vM * vR) / vM ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
      have h2 : (vM * vR) / vM ^ 2 = vR / vM := by field_simp [hvp.ne']
      rw [h2] at h1
      rw [div_pow]
      exact h1
    have hcMR_sq : (cMR / vM) ^ 2 < (ε / 4) ^ 2 :=
      hcs_ratio.trans_lt (hu_lt.trans_le (min_le_right _ _))
    have hcMR_abs : |cMR / vM| < ε / 4 := by
      rw [← sq_abs] at hcMR_sq
      by_contra hle
      push Not at hle
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ε / 4) hle 2
      linarith
    rw [Real.dist_eq, hsplit]
    calc |2 * (cMR / vM) + vR / vM| ≤ |2 * (cMR / vM)| + |vR / vM| := abs_add_le _ _
      _ = 2 * |cMR / vM| + vR / vM := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hu_nn]
      _ < 2 * (ε / 4) + ε / 2 := add_lt_add (by linarith) hvR_lt
      _ = ε := by ring
  refine hratio_m.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  rw [variance_mTerm_eq_V1Exact_add_V2 (by omega) ht (hZ p) (hSigma p) (hdiag p)]

/-- **Corollary 1 (equal-alternative-probability form)** (`FDP-JASA.tex:222-239`): when all
false-null hypotheses eventually share the same rejection probability `ξ_j = ξBar` (in particular,
when `|μ_j|` is constant over `j ∈ H1`), `Var(FDP(t)) / (V1(t) + V2(t)) → 1`. -/
theorem corollary_asym_var_equal_alt {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)} {μ : ∀ p, EuclideanSpace ℝ (Fin p)}
    {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p0 (μ p))
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ))
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond2 : ∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ))
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ)))
    (hxi : ∀ᶠ (p : ℕ) in atTop, ∀ j ∈ H1 (μ p), xiFun t (μ p j) = xiBar t (μ p)) :
    Tendsto (fun p : ℕ =>
        Var[fun ω => fdpVal t (μ p) (Z p ω); P p] / (V1 t (μ p) + V2 t (μ p) (Sigma p)))
      atTop (𝓝 1) := by
  have hex := corollary_asym_var_exact ht hZ hSigma hdiag hp0_pos hp1_pos h_ratio hcond0 hcond1
    hcond2 hcond3
  refine hex.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hxi] with p hp hxi_p
  rw [← variance_mTerm_eq_V1Exact_add_V2 (by omega) ht (hZ p) (hSigma p) (hdiag p),
    variance_mTerm_eq_V1_add_V2 (by omega) ht (hZ p) (hSigma p) (hdiag p) hxi_p]

end Corollary1Section

end Papers.arxiv_2207_00926

end
