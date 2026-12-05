module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_04622.SPFarey

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_04622.SPFareyTail

/-!
# Exact Asymptotic Density of `SPFarey(x)` and Section 3 Erratum (Section 3)

This module completes under standard Lean axioms the asymptotic analysis of `spFareyCard` from
Section 3 of `main.tex` (arXiv:2210.04622):

- **Exact limiting density** (`tendsto_spFareyCard_div`): combining Möbius inversion
  $2\,\mathrm{SPFarey}(x) = \sum_{d \le x} \mu(d)\, SP_d(x)^2$ from
  `Papers.arxiv_2210_04622.SPFarey` with the uniform tail bound for `spDivCount` in
  `Papers.arxiv_2210_04622.SPFareyTail`, we prove
  $$\frac{\mathrm{SPFarey}(x)}{(x / \log x)^2} \longrightarrow \frac{7}{4} - \frac{\pi^2}{6}
    \approx 0.10507.$$
- **Refutation of the heuristic constant** (`not_tendsto_spFareyCard_paper_formula`):
  the constant $\frac{(\zeta(2) - 1)^2}{2\zeta(2)} \approx 0.12643$ on lines 67–70 of `main.tex`
  (obtained by treating SP divisibility by $d$ as independent of primality and square factors)
  does not equal the limiting ratio of $\mathrm{SPFarey}(x) / (x / \log x)^2$.

## Main declarations

- `tendsto_spFareyCard_div`
- `not_tendsto_spFareyCard_paper_formula`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 3 (lines 66–71).

## Formalization Notes

- Lines 67–70 of `main.tex` state an asymptotic leading coefficient
  $\frac{(\zeta(2)-1)^2}{2\zeta(2)} \approx 0.12643$ for $\mathrm{SPFarey}(x)/(x/\log x)^2$,
  obtained by multiplying $\frac{1}{2} SP(x)^2$ by the naive coprimality probability $1/\zeta(2)$.
  Refuted by `not_tendsto_spFareyCard_paper_formula` and replaced by the true Möbius-inversion
  limit $\frac{7}{4} - \frac{\pi^2}{6} \approx 0.10507$ in `tendsto_spFareyCard_div`.
-/

public section

open Asymptotics Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2210_04622

/-! ### 1. Per-Divisor Asymptotic for `spDivCount x d` -/

private lemma tendsto_spDivCount_div {d : ℕ} (hd : Squarefree d) :
    Tendsto (fun x : ℝ ↦ (spDivCount x d : ℝ) / (x / Real.log x)) atTop
      (𝓝 (if d = 1 then Real.pi ^ 2 / 6 - 1 else (Real.pi ^ 2 / 6) / (d : ℝ) ^ 2)) := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simp only [ite_true]
    have h1 : ∀ x : ℝ, spDivCount x 1 = spCountLE x := fun x ↦ by
      rw [spDivCount_one]
    simpa [h1] using tendsto_spCountLE_div_div_log
  · have hd2 : 2 ≤ d := by
      have := Nat.pos_of_ne_zero hd.ne_zero
      omega
    simp only [hd1, ite_false]
    obtain ⟨C, hC_pos, hbd⟩ :=
      exists_abs_sum_primeCounting_div_sq_sub_le 1 le_rfl ((d : ℝ) ^ 2) (by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        nlinarith)
    have hsq_lim : Tendsto (fun x : ℝ ↦
        (((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) / (x / Real.log x))
        atTop (𝓝 ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2)) := by
      have hinv : Tendsto (fun x : ℝ ↦ C / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have herr : Tendsto (fun x : ℝ ↦
          (((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) / (x / Real.log x) -
            (Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hinv
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have hx_pos : 0 < x := by linarith
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
        have hden_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
        have h1 := hbd x hx
        rw [tsum_one_div_sq_from_one, ← spSqDivFinset_eq_sum hx_pos.le hd hd2] at h1
        rw [Real.norm_eq_abs]
        calc |(((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) / (x / Real.log x) -
                (Real.pi ^ 2 / 6) / (d : ℝ) ^ 2|
            = |(((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) -
                ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) * (x / Real.log x)| / (x / Real.log x) := by
              rw [← abs_of_pos hden_pos, ← abs_div, sub_div, abs_of_pos hden_pos,
                mul_div_cancel_right₀ _ hden_pos.ne']
          _ ≤ (C * (x / (Real.log x) ^ 2)) / (x / Real.log x) :=
              div_le_div_of_nonneg_right h1 hden_pos.le
          _ = C / Real.log x := by field_simp [hx_pos.ne', hlogx_pos.ne']
      have hadd := herr.add_const ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2)
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards with x
      ring
    have hbad_lim : Tendsto (fun x : ℝ ↦
        (((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) \
            (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) / (x / Real.log x))
        atTop (𝓝 0) := by
      have hdecay : Tendsto (fun x : ℝ ↦
          ((d.primeFactors.card : ℝ) / Real.sqrt (d : ℝ)) * (Real.log x / Real.sqrt x))
          atTop (𝓝 0) := by
        have hlog_sqrt : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
          have hl := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
          simpa [Real.sqrt_eq_rpow] using hl.tendsto_div_nhds_zero
        simpa using hlog_sqrt.const_mul ((d.primeFactors.card : ℝ) / Real.sqrt (d : ℝ))
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hden_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
      have hbad := spBadDivCount_le hx_pos.le hd
      rw [Real.sqrt_div hx_pos.le] at hbad
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)]
      calc (((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) \
              (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) / (x / Real.log x)
          ≤ ((d.primeFactors.card : ℝ) * (Real.sqrt x / Real.sqrt (d : ℝ))) /
              (x / Real.log x) := div_le_div_of_nonneg_right hbad hden_pos.le
        _ = ((d.primeFactors.card : ℝ) / Real.sqrt (d : ℝ)) * (Real.log x / Real.sqrt x) := by
            have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            have hsqx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
            have hsqrt_d_ne : Real.sqrt (d : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))).ne'
            calc ((d.primeFactors.card : ℝ) * (Real.sqrt x / Real.sqrt (d : ℝ))) /
                    (x / Real.log x)
                = ((d.primeFactors.card : ℝ) * (Real.sqrt x / Real.sqrt (d : ℝ))) /
                    ((Real.sqrt x * Real.sqrt x) / Real.log x) := by rw [hsqx]
              _ = ((d.primeFactors.card : ℝ) / Real.sqrt (d : ℝ)) *
                    (Real.log x / Real.sqrt x) := by
                  field_simp [hsqx_ne, hsqrt_d_ne, hlogx_pos.ne']
    have hadd := hsq_lim.add hbad_lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards with x
    have hsub : (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s) ⊆
        (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, dvd_trans (dvd_pow_self d (by decide)) hs.2⟩
    have hcard : spDivCount x d =
        ((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card +
        ((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) \
          (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card := by
      rw [spDivCount_def, add_comm, Finset.card_sdiff_add_card_eq_card hsub]
    rw [hcard, Nat.cast_add, add_div]

/-! ### 2. Main Asymptotic Limit and Refutation of Heuristic Constant -/

private noncomputable def spDivCoeff (d : ℕ) : ℝ :=
  if d = 1 then Real.pi ^ 2 / 6 - 1 else (Real.pi ^ 2 / 6) / (d : ℝ) ^ 2

private lemma summable_spDivCoeff_sq :
    Summable (fun d : ℕ ↦ if 1 ≤ d then (μ d : ℝ) * spDivCoeff d ^ 2 else 0) := by
  have hs4 := hasSum_zeta_four.summable
  have hbd_c : Summable (fun d : ℕ ↦ (Real.pi ^ 2 / 6) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 4)) :=
    hs4.mul_left _
  refine Summable.of_norm_bounded (g := fun d : ℕ ↦
      (Real.pi ^ 2 / 6) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 4) +
        (if d = 1 then (Real.pi ^ 2 / 6) ^ 2 else 0))
      (hbd_c.add (hasSum_ite_eq 1 ((Real.pi ^ 2 / 6) ^ 2)).summable) fun d ↦ ?_
  rw [Real.norm_eq_abs]
  have hmoeb : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rcases eq_or_ne d 1 with rfl | hd1
    · simp only [le_refl, ite_true, spDivCoeff, ArithmeticFunction.moebius_apply_one,
        Int.cast_one, one_mul, Nat.cast_one, one_pow, div_one, mul_one]
      have hpi0 := Real.pi_pos
      have hpi1 : 1 ≤ Real.pi ^ 2 / 6 := by
        have := Real.pi_gt_three; nlinarith
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · have hd1' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      simp only [hd1', ite_true, spDivCoeff, hd1, ite_false]
      rw [abs_mul, abs_of_nonneg (a := ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) ^ 2) (sq_nonneg _)]
      have hle1 : |(μ d : ℝ)| * ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) ^ 2 ≤
          1 * ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hmoeb (sq_nonneg _)
      calc |(μ d : ℝ)| * ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) ^ 2
          ≤ (Real.pi ^ 2 / 6) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 4) := by
            refine hle1.trans_eq ?_; ring
        _ ≤ _ := le_add_of_nonneg_right le_rfl

private lemma tsum_spDivCoeff_sq :
    (∑' d : ℕ, if 1 ≤ d then (μ d : ℝ) * spDivCoeff d ^ 2 else 0) = 7 / 2 - Real.pi ^ 2 / 3 := by
  have hs_m4 : Summable (fun d : ℕ ↦ (Real.pi ^ 2 / 6) ^ 2 * ((μ d : ℝ) / (d : ℝ) ^ 4)) := by
    have hs4 := hasSum_zeta_four.summable
    refine Summable.of_norm_bounded (hs4.mul_left ((Real.pi ^ 2 / 6) ^ 2)) fun d ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div,
      abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ 4)]
    have hmoeb : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmoeb (by positivity))
      (sq_nonneg _)
  have hdiff : (fun d : ℕ ↦ if 1 ≤ d then (μ d : ℝ) * spDivCoeff d ^ 2 else 0) =
      fun d : ℕ ↦ (Real.pi ^ 2 / 6) ^ 2 * ((μ d : ℝ) / (d : ℝ) ^ 4) +
        (if d = 1 then (Real.pi ^ 2 / 6 - 1) ^ 2 - (Real.pi ^ 2 / 6) ^ 2 else 0) := by
    funext d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rcases eq_or_ne d 1 with rfl | hd1
      · simp [spDivCoeff]
      · have hd1' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
        simp only [hd1', ite_true, spDivCoeff, hd1, ite_false]
        ring
  have hs_pt : Summable (fun d : ℕ ↦
      if d = 1 then (Real.pi ^ 2 / 6 - 1) ^ 2 - (Real.pi ^ 2 / 6) ^ 2 else 0) :=
    (hasSum_ite_eq 1 _).summable
  rw [hdiff, hs_m4.tsum_add hs_pt, tsum_mul_left, tsum_moebius_div_pow_four, tsum_ite_eq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]
  ring

/-- Exact limiting density of `SPFarey(x) / (x / log x)^2` via Möbius inversion:
`spFareyCard x / (x / Real.log x)^2 → 7 / 4 - Real.pi ^ 2 / 6 ≈ 0.10507`. -/
theorem tendsto_spFareyCard_div :
    Tendsto (fun x : ℝ ↦ (spFareyCard x : ℝ) / (x / Real.log x) ^ 2) atTop
      (𝓝 (7 / 4 - Real.pi ^ 2 / 6)) := by
  have h2lim : Tendsto (fun x : ℝ ↦ 2 * (spFareyCard x : ℝ) / (x / Real.log x) ^ 2) atTop
      (𝓝 (7 / 2 - Real.pi ^ 2 / 3)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpart_lim : Tendsto (fun D : ℕ ↦ ∑ d ∈ Finset.Icc 1 D, (μ d : ℝ) * spDivCoeff d ^ 2)
        atTop (𝓝 (7 / 2 - Real.pi ^ 2 / 3)) := by
      have ht := summable_spDivCoeff_sq.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      rw [tsum_spDivCoeff_sq] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with D hD
      have hsplit : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : 0 ∉ Finset.Icc 1 D := by simp
      simp only [Function.comp_apply, hsplit, Finset.sum_insert h0, show ¬ 1 ≤ 0 by omega,
        ite_false, zero_add]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      simp [hd.1]
    obtain ⟨D₀, hD₀⟩ := Metric.tendsto_atTop.mp hpart_lim (ε / 3) (by positivity)
    obtain ⟨D, hD1, hDtail⟩ := exists_tail_bound_spDivCount_sq (show 0 < ε / 3 by positivity)
    let Dstar : ℕ := max D₀ D
    have hDstar_lim :
        Tendsto (fun x : ℝ ↦
            (∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2) /
              (x / Real.log x) ^ 2)
          atTop (𝓝 (∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2)) := by
      have hsum := tendsto_finsetSum (Finset.Icc 1 Dstar) fun d _ ↦ by
        by_cases hsq : Squarefree d
        · have h1 := (tendsto_spDivCount_div hsq).pow 2
          have h2 := h1.const_mul (μ d : ℝ)
          exact h2.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp only [Int.cast_zero, zero_mul]
          exact tendsto_const_nhds
      refine hsum.congr' ?_
      filter_upwards with x
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    have hev_main : ∀ᶠ x : ℝ in atTop,
        |(∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2) /
            (x / Real.log x) ^ 2 -
          ∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2| < ε / 3 := by
      rw [eventually_atTop]
      simpa [Real.dist_eq] using Metric.tendsto_atTop.mp hDstar_lim (ε / 3) (by positivity)
    rw [← eventually_atTop]
    filter_upwards [eventually_ge_atTop (max 2 (Dstar : ℝ)), hDtail, hev_main] with
      x hx htail hmain
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxD : (Dstar : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hDx : Dstar ≤ ⌊x⌋₊ := Nat.le_floor hxD
    have hsplit_d : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 Dstar ∪ Finset.Icc (Dstar + 1) ⌊x⌋₊ := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_d : Disjoint (Finset.Icc 1 Dstar) (Finset.Icc (Dstar + 1) ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun d h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have htwo := two_mul_spFareyCard_eq_sum_moebius x
    rw [hsplit_d, Finset.sum_union hdisj_d] at htwo
    have htail_star :
        |(∑ d ∈ Finset.Icc (Dstar + 1) ⌊x⌋₊, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2) /
            (x / Real.log x) ^ 2| < ε / 3 := by
      have hsub_star : Finset.Icc (Dstar + 1) ⌊x⌋₊ ⊆ Finset.Icc (D + 1) ⌊x⌋₊ :=
        Finset.Icc_subset_Icc_left (by omega)
      have habs_le :
          |∑ d ∈ Finset.Icc (Dstar + 1) ⌊x⌋₊, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2| ≤
            ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2 := by
        calc |∑ d ∈ Finset.Icc (Dstar + 1) ⌊x⌋₊, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2|
            ≤ ∑ d ∈ Finset.Icc (Dstar + 1) ⌊x⌋₊, |(μ d : ℝ) * (spDivCount x d : ℝ) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ d ∈ Finset.Icc (Dstar + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (sq_nonneg ((spDivCount x d : ℝ)))]
          _ ≤ ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_star fun _ _ _ ↦ by positivity
      rw [abs_div, abs_of_nonneg (sq_nonneg (x / Real.log x))]
      exact (div_le_div_of_nonneg_right habs_le (sq_nonneg _)).trans_lt htail
    have hD_approx : |∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2 -
        (7 / 2 - Real.pi ^ 2 / 3)| < ε / 3 := by
      have h0 := hD₀ Dstar (le_max_left _ _)
      rw [Real.dist_eq] at h0
      exact h0
    rw [Real.dist_eq, htwo, add_div]
    have htri3 : ∀ u v w : ℝ, |u + v - w| ≤
        |u - (∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2)| +
        |(∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2) - w| + |v| := fun u v w ↦ by
      have hdecomp : u + v - w = (u - ∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2) +
          ((∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * spDivCoeff d ^ 2) - w) + v := by ring
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc |(∑ d ∈ Finset.Icc 1 Dstar, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2) /
              (x / Real.log x) ^ 2 +
            (∑ d ∈ Finset.Icc (Dstar + 1) ⌊x⌋₊, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2) /
              (x / Real.log x) ^ 2 - (7 / 2 - Real.pi ^ 2 / 3)|
        ≤ _ := htri3 _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hhalf := h2lim.const_mul (1 / 2 : ℝ)
  have hlim_eq : (1 / 2 : ℝ) * (7 / 2 - Real.pi ^ 2 / 3) = 7 / 4 - Real.pi ^ 2 / 6 := by ring
  rw [hlim_eq] at hhalf
  refine hhalf.congr' ?_
  filter_upwards with x
  ring

/-- Refutation of the heuristic asymptotic coefficient `(ζ(2) - 1)^2 / (2 * ζ(2))`
(`≈ 0.12643`) for `spFareyCard x / (x / log x)^2`, which differs strictly from the true
limit `7 / 4 - π^2 / 6 ≈ 0.10507`. -/
theorem not_tendsto_spFareyCard_paper_formula :
    ¬ Tendsto (fun x : ℝ ↦ (spFareyCard x : ℝ) / (x / Real.log x) ^ 2) atTop
      (𝓝 (((Real.pi ^ 2 / 6 - 1) ^ 2) / (2 * (Real.pi ^ 2 / 6)))) := by
  intro hlim
  have heq := tendsto_nhds_unique tendsto_spFareyCard_div hlim
  have hpi0 := Real.pi_pos
  have hden : 2 * (Real.pi ^ 2 / 6) ≠ 0 := by positivity
  have heq2 : (7 / 4 - Real.pi ^ 2 / 6) * (2 * (Real.pi ^ 2 / 6)) = (Real.pi ^ 2 / 6 - 1) ^ 2 :=
    (eq_div_iff hden).mp heq
  have hgt := Real.pi_gt_d4
  have hlt := Real.pi_lt_d4
  have hpi2_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  nlinarith

end Papers.arxiv_2210_04622
