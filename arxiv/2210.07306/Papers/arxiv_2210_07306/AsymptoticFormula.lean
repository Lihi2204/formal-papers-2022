module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Papers.arxiv_2210_07306.Defs

import PaperLib.Analysis.Fourier.DiracWalkFourier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2210_07306.AsymptoticNonstationary
import Papers.arxiv_2210_07306.AsymptoticStationary

/-!
# Feynman Checkers: Large-Time Asymptotic Formula Between the Peaks

This module proves §2, Proposition 4 (`\label{asymptotic-a1-proposition}`, `arXiv:2210.07306v1`,
citing `[Theorem 2]{SU-22}`) unconditionally under standard Lean axioms by gluing the
stationary rapidity-window estimate (`AsymptoticStationary`) with the non-stationary tail
estimates and endpoint boundary cancellations (`AsymptoticNonstationary`), then rescaling by `ε`
via Remark 2.

## Main declarations

- `Papers.arxiv_2210_07306.asymptotic_a1_proposition_eps1`
- `Papers.arxiv_2210_07306.asymptotic_a1_proposition`

## Source correspondence

- §2, Proposition 4: `asymptotic_a1_proposition` (and
  unit-step `ε = 1` specialization `asymptotic_a1_proposition_eps1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_07306

open MeasureTheory Set

private lemma integral_split_three {a p_m p_p b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ p in a..b, f p) =
      (∫ p in a..p_m, f p) + (∫ p in p_m..p_p, f p) + (∫ p in p_p..b, f p) := by
  have hi1 := hf.intervalIntegrable (μ := volume) a p_m
  have hi2 := hf.intervalIntegrable (μ := volume) p_m p_p
  have hi3 := hf.intervalIntegrable (μ := volume) p_p b
  have h12 : (∫ p in a..p_p, f p) = (∫ p in a..p_m, f p) + (∫ p in p_m..p_p, f p) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have h123 : (∫ p in a..b, f p) = (∫ p in a..p_p, f p) + (∫ p in p_p..b, f p) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a p_p) hi3).symm
  rw [h123, h12]

private lemma leading_term_im_eq {m : ℝ} {x : ℤ} {t : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hv : |(x : ℝ)| / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2)) :
    let T := (t : ℝ)
    let v := (x : ℝ) / T
    (((Real.sqrt (2 * m / (Real.pi * T)) *
          (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((T *
          (Real.arcsin (m / Real.sqrt ((1 + m ^ 2) * (1 - v ^ 2))) -
            v * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))) +
          Real.pi / 4 : ℝ) : ℂ))).im =
      Real.sqrt (2 * m / Real.pi) *
        ((t : ℝ) ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.sin (theta (x : ℝ) (t : ℝ) m 1) := by
  intro T v
  have hT_pos : 0 < T := Nat.cast_pos.mpr ht
  have hs_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hv_sq : v ^ 2 < 1 / (1 + m ^ 2) := by
    have hmul : |v| * Real.sqrt (1 + m ^ 2) < 1 := by
      have hv' : |v| < 1 / Real.sqrt (1 + m ^ 2) := by
        dsimp [v]; rwa [abs_div, abs_of_pos hT_pos]
      have h := mul_lt_mul_of_pos_right hv' hs_pos
      rwa [one_div_mul_cancel hs_pos.ne'] at h
    have hsq : (|v| * Real.sqrt (1 + m ^ 2)) ^ 2 < 1 ^ 2 := by
      have hnn : 0 ≤ |v| * Real.sqrt (1 + m ^ 2) := by positivity
      simpa only [sq, one_mul] using mul_self_lt_mul_self hnn hmul
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity), one_pow] at hsq
    exact (lt_div_iff₀ (by positivity : 0 < 1 + m ^ 2)).mpr (by linarith)
  have h1mv : 0 < 1 - (1 + m ^ 2) * v ^ 2 := by
    have := (lt_div_iff₀' (by positivity : 0 < 1 + m ^ 2)).mp hv_sq
    linarith
  have hdiff_pos : 0 < T ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2 := by
    have heq : T ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2 = T ^ 2 * (1 - (1 + m ^ 2) * v ^ 2) := by
      dsimp [v]; field_simp [hT_pos.ne']
    rw [heq]; positivity
  have htheta : T * (Real.arcsin (m / Real.sqrt ((1 + m ^ 2) * (1 - v ^ 2))) -
        v * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))) + Real.pi / 4 =
      theta (x : ℝ) (t : ℝ) m 1 := by
    simp only [theta_def, div_one, mul_one, one_pow]; rfl
  rw [htheta, Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  congr 1
  have hsq_eq : Real.sqrt (2 * m / (Real.pi * T)) * (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) =
      Real.sqrt (2 * m / Real.pi) *
        (T ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hsplit : (1 - (1 + m ^ 2) * v ^ 2) = (T ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2) / T ^ 2 := by
      dsimp [v]; field_simp [hT_pos.ne']
    have hT_rpow1 : (T ^ 2) ^ (-(1 / 4 : ℝ)) = T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
    have hT_sqrt : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    rw [hsplit, Real.div_rpow hdiff_pos.le (sq_nonneg T), hT_rpow1,
      show 2 * m / (Real.pi * T) = (2 * m / Real.pi) / T by ring,
      Real.sqrt_div (by positivity), hT_sqrt, Real.rpow_neg hT_pos.le]
    have hT_ne : T ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    field_simp [hT_ne]
  exact hsq_eq

/-- Unit-step (`ε = 1`) version of §2, Proposition 4:
for every `δ > 0`, there exist uniform constants `C₀, C > 0` depending only on `δ` such that for
all `0 < m ≤ 1`, `x : ℤ`, `t : ℕ` with `Odd (x + t)`, `|x| / t < 1 / √(1 + m²) - δ`, and
`C₀ / m < t`, `|ã_1(x, t, m, 1) - √(2m/π) (t² - (1 + m²)x²)^(-1/4) sin θ(x, t, m, 1)| ≤
C / (m^(1/2) t^(3/2))`. -/
theorem asymptotic_a1_proposition_eps1 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ > 0, ∃ C > 0, ∀ {x : ℤ} {t : ℕ} {m : ℝ},
      0 < m → m ≤ 1 → Odd (x + (t : ℤ)) →
      |(x : ℝ)| / (t : ℝ) < 1 / Real.sqrt (1 + m ^ 2) - δ → C₀ / m < (t : ℝ) →
      |tildeA1 (x : ℝ) (t : ℝ) m 1 -
        Real.sqrt (2 * m / Real.pi) *
          ((t : ℝ) ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.sin (theta (x : ℝ) (t : ℝ) m 1)| ≤
        C / (m ^ (1 / 2 : ℝ) * (t : ℝ) ^ (3 / 2 : ℝ)) := by
  by_cases hδ1 : δ < 1
  · obtain ⟨C₀', hC₀', C_sp, hC_sp, hstat⟩ := stationary_window_oscillatory_bound hδ hδ1
    obtain ⟨K, hK, hnonstat⟩ :=
      norm_oscillatory_nonstationary_tail_le (c := δ ^ 2 / 80) (by positivity)
    refine ⟨max C₀' 1, by positivity, C_sp + 2 * K, by positivity, ?_⟩
    intro x t m hm0 hm1 hodd hv ht_lo
    have hC₀_le : C₀' ≤ max C₀' 1 := le_max_left _ _
    have h1_le : 1 ≤ max C₀' 1 := le_max_right _ _
    have ht_sp : C₀' / m < (t : ℝ) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hC₀_le hm0.le) ht_lo
    have h1_div_m : 1 / m < (t : ℝ) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right h1_le hm0.le) ht_lo
    have h1_le_t_r : (1 : ℝ) < (t : ℝ) := lt_of_le_of_lt ((one_le_div hm0).mpr hm1) h1_div_m
    have ht1 : 1 ≤ t := by exact_mod_cast h1_le_t_r.le
    have hT_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have h1_le_mT : 1 ≤ m * (t : ℝ) := by
      have := (div_lt_iff₀ hm0).mp h1_div_m
      linarith
    set T : ℝ := (t : ℝ)
    set v : ℝ := (x : ℝ) / T
    have hv_abs : |v| < 1 / Real.sqrt (1 + m ^ 2) - δ := by
      dsimp [v]; rw [abs_div, abs_of_pos hT_pos]; exact hv
    obtain ⟨p_m, p_p, hpm_lo, hpm_lt_pp, hpp_hi, hdp_m, hdp_p, hwin⟩ :=
      hstat hm0 hm1 hv_abs ht_sp
    have hdp_m' : Real.sin p_m / Real.sqrt (m ^ 2 + Real.sin p_m ^ 2) - v ≤ -δ ^ 2 / 80 := by
      rwa [← asymptoticPhaseDeriv1_def]
    have hdp_p' : δ ^ 2 / 80 ≤ Real.sin p_p / Real.sqrt (m ^ 2 + Real.sin p_p ^ 2) - v := by
      rwa [← asymptoticPhaseDeriv1_def]
    have hmono := oscillatory_phaseDeriv_monotoneOn hm0 v
    have hpi2 : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hpm_mem : p_m ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨hpm_lo.le, hpm_lt_pp.le.trans hpp_hi.le⟩
    have hpp_mem : p_p ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨hpm_lo.le.trans hpm_lt_pp.le, hpp_hi.le⟩
    have htail_L := hnonstat (μ := m) (v := v) (a := -Real.pi / 2) (b := p_m) (T := T)
      hm0 hm1 le_rfl hpm_lo.le (hpm_lt_pp.le.trans hpp_hi.le) (fun p hp ↦ by
        have hpI : p ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨hp.1, hp.2.trans hpm_mem.2⟩
        have hle := (hmono hpI hpm_mem hp.2).trans hdp_m'
        rw [abs_of_neg (by linarith [sq_pos_of_pos hδ] :
          Real.sin p / Real.sqrt (m ^ 2 + Real.sin p ^ 2) - v < 0)]
        linarith) hT_pos
    have htail_R := hnonstat (μ := m) (v := v) (a := p_p) (b := Real.pi / 2) (T := T)
      hm0 hm1 (hpm_lo.le.trans hpm_lt_pp.le) hpp_hi.le le_rfl (fun p hp ↦ by
        have hpI : p ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨hpp_mem.1.trans hp.1, hp.2⟩
        have hge := hdp_p'.trans (hmono hpp_mem hpI hp.1)
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hge)]
        exact hge) hT_pos
    let F : ℝ → ℂ := fun p ↦ asymptoticAmp m p *
      Complex.exp (Complex.I * ((T * asymptoticPhase m v p : ℝ) : ℂ))
    have hF_cont : Continuous F := by
      have hω := Fourier.continuous_diracWalkDispersion m
      have hF_eq : F = fun p ↦
          ((m / (Real.pi * Real.sqrt (m ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((T * (Fourier.diracWalkDispersion m p - v * p) : ℝ) : ℂ)) := by
        ext p
        dsimp only [F]
        rw [asymptoticAmp_def, asymptoticPhase_def]
      rw [hF_eq]
      fun_prop (disch := intro p; positivity)
    have hsplit := integral_split_three (a := -Real.pi / 2) (p_m := p_m) (p_p := p_p)
      (b := Real.pi / 2) hF_cont
    let Lead : ℂ := ((Real.sqrt (2 * m / (Real.pi * T)) *
        (1 - (1 + m ^ 2) * v ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((T *
        (Real.arcsin (m / Real.sqrt ((1 + m ^ 2) * (1 - v ^ 2))) -
          v * Real.arcsin (m * v / Real.sqrt (1 - v ^ 2))) +
        Real.pi / 4 : ℝ) : ℂ))
    let B : ℝ → ℂ := asymptoticBoundaryTerm m v T
    have hF_rw : ∀ p : ℝ, F p =
        ((m / (Real.pi * Real.sqrt (m ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((T * (Fourier.diracWalkDispersion m p - v * p) : ℝ) : ℂ)) := fun p ↦ by
      dsimp only [F]; rw [asymptoticAmp_def, asymptoticPhase_def]
    have hB_rw : ∀ p : ℝ, B p =
        ((m / (Real.pi * Real.sqrt (m ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((T * (Fourier.diracWalkDispersion m p - v * p) : ℝ) : ℂ)) /
          (Complex.I * (T : ℂ) *
            ((Real.sin p / Real.sqrt (m ^ 2 + Real.sin p ^ 2) - v : ℝ) : ℂ)) := fun p ↦ by
      dsimp only [B]
      rw [asymptoticBoundaryTerm_def, asymptoticAmp_def, asymptoticPhase_def,
        asymptoticPhaseDeriv1_def]
    have htail_L' : ‖(∫ p in (-Real.pi / 2)..p_m, F p) - (B p_m - B (-Real.pi / 2))‖ ≤
        K / (m * T ^ 2) := by
      have h1 : (∫ p in (-Real.pi / 2)..p_m, F p) = ∫ p in (-Real.pi / 2)..p_m,
          ((m / (Real.pi * Real.sqrt (m ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((T * (Fourier.diracWalkDispersion m p - v * p) : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun p _ ↦ hF_rw p
      rw [h1, hB_rw p_m, hB_rw (-Real.pi / 2)]
      exact htail_L
    have htail_R' : ‖(∫ p in p_p..(Real.pi / 2), F p) - (B (Real.pi / 2) - B p_p)‖ ≤
        K / (m * T ^ 2) := by
      have h1 : (∫ p in p_p..(Real.pi / 2), F p) = ∫ p in p_p..(Real.pi / 2),
          ((m / (Real.pi * Real.sqrt (m ^ 2 + Real.sin p ^ 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((T * (Fourier.diracWalkDispersion m p - v * p) : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun p _ ↦ hF_rw p
      rw [h1, hB_rw (Real.pi / 2), hB_rw p_p]
      exact htail_R
    have hdiff_eq : (∫ p in (-Real.pi / 2)..(Real.pi / 2), F p) -
        (Lead + B (Real.pi / 2) - B (-Real.pi / 2)) =
        ((∫ p in (-Real.pi / 2)..p_m, F p) - (B p_m - B (-Real.pi / 2))) +
        ((∫ p in p_m..p_p, F p) - (Lead + B p_p - B p_m)) +
        ((∫ p in p_p..(Real.pi / 2), F p) - (B (Real.pi / 2) - B p_p)) := by
      rw [hsplit]; ring
    have hnorm_total : ‖(∫ p in (-Real.pi / 2)..(Real.pi / 2), F p) -
        (Lead + B (Real.pi / 2) - B (-Real.pi / 2))‖ ≤
        (C_sp + 2 * K) / (m ^ (1 / 2 : ℝ) * T ^ (3 / 2 : ℝ)) := by
      rw [hdiff_eq]
      have htri := ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add htail_L' hwin) htail_R')
      have hmT_sqrt : 1 ≤ Real.sqrt (m * T) := Real.one_le_sqrt.mpr h1_le_mT
      have hden_eq : Real.sqrt m * T ^ (3 / 2 : ℝ) * Real.sqrt (m * T) = m * T ^ 2 := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow hm0.le hT_pos.le]
        calc m ^ (1 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * (m ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ))
            = (m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ)) *
                (T ^ (3 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) := by ring
          _ = m * T ^ 2 := by
              rw [← Real.rpow_add hm0, ← Real.rpow_add hT_pos]
              norm_num [Real.rpow_one, Real.rpow_two]
      have htail_cmp : K / (m * T ^ 2) ≤ K / (Real.sqrt m * T ^ (3 / 2 : ℝ)) := by
        refine div_le_div_of_nonneg_left hK.le (by positivity) ?_
        rw [← hden_eq]
        exact le_mul_of_one_le_right (by positivity) hmT_sqrt
      have hrpow_sqrt : Real.sqrt m = m ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow m
      rw [← hrpow_sqrt]
      linarith [add_div C_sp (2 * K) (Real.sqrt m * T ^ (3 / 2 : ℝ)),
        mul_div_assoc' (2 : ℝ) K (Real.sqrt m * T ^ (3 / 2 : ℝ))]
    have him_int : (∫ p in (-Real.pi / 2)..(Real.pi / 2), F p).im = tildeA1 (x : ℝ) T m 1 := by
      rw [tildeA1_eps1_eq_im_oscillatory_integral hm0 ht1 hodd]
      congr 1
      refine intervalIntegral.integral_congr fun p _ ↦ ?_
      exact hF_rw p
    have him_B_hi : (B (Real.pi / 2)).im = 0 := by
      rw [hB_rw (Real.pi / 2)]
      exact im_oscillatory_boundary_pi_div_two ht1 hodd _
    have him_B_lo : (B (-Real.pi / 2)).im = 0 := by
      rw [hB_rw (-Real.pi / 2)]
      exact im_oscillatory_boundary_neg_pi_div_two ht1 hodd _
    have him_lead : Lead.im = Real.sqrt (2 * m / Real.pi) *
        (T ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.sin (theta (x : ℝ) T m 1) :=
      leading_term_im_eq hm0 ht1 (hv.trans (sub_lt_self _ hδ))
    have him_eq : ((∫ p in (-Real.pi / 2)..(Real.pi / 2), F p) -
        (Lead + B (Real.pi / 2) - B (-Real.pi / 2))).im =
        tildeA1 (x : ℝ) T m 1 - Real.sqrt (2 * m / Real.pi) *
          (T ^ 2 - (1 + m ^ 2) * (x : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.sin (theta (x : ℝ) T m 1) := by
      simp only [Complex.sub_im, Complex.add_im, him_int, him_lead, him_B_hi, him_B_lo]
      ring
    exact him_eq ▸ (Complex.abs_im_le_norm _).trans hnorm_total
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {x t m} hm0 _ _ hv ht ↦ ?_⟩
    have hδ_ge : 1 ≤ δ := not_lt.mp hδ1
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_trans (div_pos zero_lt_one hm0) ht
    have hs_gt : 1 < Real.sqrt (1 + m ^ 2) :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_pos hm0]))
    have hinv_lt : 1 / Real.sqrt (1 + m ^ 2) < 1 := (div_lt_one (by positivity)).mpr hs_gt
    have h0_le : 0 ≤ |(x : ℝ)| / (t : ℝ) := div_nonneg (abs_nonneg _) ht_pos.le
    linarith

/-- **Proposition 4** (`\label{asymptotic-a1-proposition}`, `main.tex:191-205`,
`[Theorem 2]{SU-22}`): for every `δ > 0`, there exist uniform constants `C₀, C > 0` depending only
on `δ` such that for all `m > 0`, `ε > 0`, `(x, t) ∈ ε ℤ²` with `(x + t) / ε` an odd integer,
`|x| / t < 1 / √(1 + m²ε²) - δ`, `ε ≤ 1 / m`, and `t > C₀ / m`,
`|ã_1(x, t, m, ε) - ε √(2m/π) (t² - (1 + m²ε²) x²)^(-1/4) sin θ(x, t, m, ε)| ≤
C ε / (m^(1/2) t^(3/2))`. -/
theorem asymptotic_a1_proposition {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ > 0, ∃ C > 0, ∀ {x t m ε : ℝ},
      0 < m → 0 < ε → InLattice ε (x, t) → (∃ k : ℤ, (x + t) / ε = 2 * k + 1) →
      |x| / t < 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2) - δ → ε ≤ 1 / m → C₀ / m < t →
      |tildeA1 x t m ε -
        ε * Real.sqrt (2 * m / Real.pi) *
          (t ^ 2 - (1 + m ^ 2 * ε ^ 2) * x ^ 2) ^ (-(1 / 4 : ℝ)) *
          Real.sin (theta x t m ε)| ≤
        C * (ε / (m ^ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ))) := by
  obtain ⟨C₀, hC₀, C, hC, heps1⟩ := asymptotic_a1_proposition_eps1 hδ
  refine ⟨C₀, hC₀, C, hC, fun {x t m ε} hm hε hlat hodd hv hεm ht ↦ ?_⟩
  obtain ⟨nx, nt_z, hxt⟩ := (inLattice_iff_exists_mul hε.ne').mp hlat
  rcases Prod.mk.inj hxt with ⟨rfl, rfl⟩
  have ht_pos : 0 < (nt_z : ℝ) * ε := lt_trans (div_pos hC₀ hm) ht
  have hnt_pos : 0 < nt_z := Int.cast_pos.mp (pos_of_mul_pos_left ht_pos hε.le)
  obtain ⟨nt, hnt_eq⟩ := Int.eq_ofNat_of_zero_le hnt_pos.le
  subst hnt_eq
  have hodd_int : Odd (nx + (nt : ℤ)) := by
    rcases hodd with ⟨k, hk⟩
    have hdiv : ((nx : ℝ) * ε + (((nt : ℕ) : ℤ) : ℝ) * ε) / ε =
        ((nx + (nt : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hε.ne']
    rw [hdiv] at hk
    have heq_z : nx + (nt : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    exact ⟨k, by omega⟩
  set μ : ℝ := m * ε
  have hμ0 : 0 < μ := mul_pos hm hε
  have hμ1 : μ ≤ 1 := (mul_le_mul_of_nonneg_left hεm hm.le).trans_eq (mul_one_div_cancel hm.ne')
  have hv1 : |(nx : ℝ)| / (nt : ℝ) < 1 / Real.sqrt (1 + μ ^ 2) - δ := by
    have h1 : |(nx : ℝ) * ε| / (((nt : ℕ) : ℝ) * ε) = |(nx : ℝ)| / (nt : ℝ) := by
      rw [abs_mul, abs_of_pos hε, mul_div_mul_right _ _ hε.ne']
    have h2 : 1 + m ^ 2 * ε ^ 2 = 1 + μ ^ 2 := by dsimp [μ]; ring
    rw [← h1, ← h2]
    exact hv
  have ht1 : C₀ / μ < (nt : ℝ) := by
    have heq1 : C₀ / μ = (C₀ / m) / ε := by dsimp [μ]; field_simp [hm.ne', hε.ne']
    have heq2 : (nt : ℝ) = (((nt : ℕ) : ℝ) * ε) / ε := (mul_div_cancel_right₀ _ hε.ne').symm
    rw [heq1, heq2]
    exact div_lt_div_of_pos_right ht hε
  have hbound := heps1 hμ0 hμ1 hodd_int hv1 ht1
  have hnt_pos_r : (0 : ℝ) < (nt : ℝ) := Int.cast_pos.mpr hnt_pos
  have hdiff_pos : 0 < (nt : ℝ) ^ 2 - (1 + μ ^ 2) * (nx : ℝ) ^ 2 := by
    have hv_lt : |(nx : ℝ)| / (nt : ℝ) < 1 / Real.sqrt (1 + μ ^ 2) := by linarith
    have hs_pos : 0 < Real.sqrt (1 + μ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hmul : |(nx : ℝ)| * Real.sqrt (1 + μ ^ 2) < (nt : ℝ) := by
      have h := mul_lt_mul_of_pos_right hv_lt hs_pos
      rw [one_div_mul_cancel hs_pos.ne', div_mul_eq_mul_div, div_lt_one hnt_pos_r] at h
      exact h
    have hsq1 : (|(nx : ℝ)| * Real.sqrt (1 + μ ^ 2)) ^ 2 < (nt : ℝ) ^ 2 := by
      have hnonneg : 0 ≤ |(nx : ℝ)| * Real.sqrt (1 + μ ^ 2) := by positivity
      simpa only [sq] using mul_self_lt_mul_self hnonneg hmul
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq1
    linarith
  have htilde : tildeA1 ((nx : ℝ) * ε) ((((nt : ℕ) : ℤ) : ℝ) * ε) m ε =
      tildeA1 (nx : ℝ) (nt : ℝ) μ 1 := by
    rw [tildeA1_eps_scaling hε, mul_div_cancel_right₀ _ hε.ne', mul_div_cancel_right₀ _ hε.ne']
    simp [μ]
  have htheta : theta ((nx : ℝ) * ε) ((((nt : ℕ) : ℤ) : ℝ) * ε) m ε =
      theta (nx : ℝ) (nt : ℝ) μ 1 := by
    rw [theta_eps_scaling hε, mul_div_cancel_right₀ _ hε.ne', mul_div_cancel_right₀ _ hε.ne']
    simp [μ]
  have hmain_eq : ε * Real.sqrt (2 * m / Real.pi) *
        ((((nt : ℕ) : ℝ) * ε) ^ 2 - (1 + m ^ 2 * ε ^ 2) * ((nx : ℝ) * ε) ^ 2) ^ (-(1 / 4 : ℝ)) =
      Real.sqrt (2 * μ / Real.pi) *
        ((nt : ℝ) ^ 2 - (1 + μ ^ 2) * (nx : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hpoly : (((nt : ℕ) : ℝ) * ε) ^ 2 - (1 + m ^ 2 * ε ^ 2) * ((nx : ℝ) * ε) ^ 2 =
        ε ^ 2 * ((nt : ℝ) ^ 2 - (1 + μ ^ 2) * (nx : ℝ) ^ 2) := by
      dsimp [μ]; ring
    have hsqrt_m : Real.sqrt (2 * m / Real.pi) =
        Real.sqrt (2 * μ / Real.pi) * ε ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 * m / Real.pi = (2 * μ / Real.pi) / ε by
          dsimp [μ]; field_simp [hε.ne', Real.pi_ne_zero],
        Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        div_eq_mul_inv, Real.rpow_neg hε.le]
    have hpow_eps : (ε ^ 2) ^ (-(1 / 4 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; congr 1; norm_num
    have heps_cancel : ε * ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ)) = 1 := by
      calc ε * ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ))
          = ε ^ (1 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ))) := by
              rw [Real.rpow_one]; ring
        _ = ε ^ (1 : ℝ) * ε ^ (-1 : ℝ) := by rw [← Real.rpow_add hε]; norm_num
        _ = 1 := by rw [← Real.rpow_add hε]; norm_num
    rw [hpoly, hsqrt_m, Real.mul_rpow (sq_nonneg ε) hdiff_pos.le, hpow_eps]
    calc ε * (Real.sqrt (2 * μ / Real.pi) * ε ^ (-(1 / 2 : ℝ))) *
          (ε ^ (-(1 / 2 : ℝ)) * ((nt : ℝ) ^ 2 - (1 + μ ^ 2) * (nx : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)))
        = (ε * ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ))) * (Real.sqrt (2 * μ / Real.pi) *
            ((nt : ℝ) ^ 2 - (1 + μ ^ 2) * (nx : ℝ) ^ 2) ^ (-(1 / 4 : ℝ))) := by ring
      _ = _ := by rw [heps_cancel, one_mul]
  have herr_eq : C / (μ ^ (1 / 2 : ℝ) * (nt : ℝ) ^ (3 / 2 : ℝ)) =
      C * (ε / (m ^ (1 / 2 : ℝ) * (((nt : ℕ) : ℝ) * ε) ^ (3 / 2 : ℝ))) := by
    have hden_eq : μ ^ (1 / 2 : ℝ) * (nt : ℝ) ^ (3 / 2 : ℝ) * ε =
        m ^ (1 / 2 : ℝ) * (((nt : ℕ) : ℝ) * ε) ^ (3 / 2 : ℝ) := by
      dsimp [μ]
      rw [Real.mul_rpow hm.le hε.le, Real.mul_rpow hnt_pos_r.le hε.le]
      have heps_pow : ε ^ (1 / 2 : ℝ) * ε = ε ^ (3 / 2 : ℝ) := by
        calc ε ^ (1 / 2 : ℝ) * ε = ε ^ (1 / 2 : ℝ) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ε ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hε]; norm_num
      calc m ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) * (nt : ℝ) ^ (3 / 2 : ℝ) * ε
          = m ^ (1 / 2 : ℝ) * ((nt : ℝ) ^ (3 / 2 : ℝ) * (ε ^ (1 / 2 : ℝ) * ε)) := by ring
        _ = m ^ (1 / 2 : ℝ) * ((nt : ℝ) ^ (3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ)) := by rw [heps_pow]
    rw [← hden_eq, mul_div_assoc']
    have hmul_div : C * ε / (μ ^ (1 / 2 : ℝ) * (nt : ℝ) ^ (3 / 2 : ℝ) * ε) =
        C / (μ ^ (1 / 2 : ℝ) * (nt : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_div_mul_right C (μ ^ (1 / 2 : ℝ) * (nt : ℝ) ^ (3 / 2 : ℝ)) hε.ne'
    exact hmul_div.symm
  push_cast at htilde htheta hmain_eq herr_eq ⊢
  rwa [htilde, htheta, hmain_eq, ← herr_eq]

end Papers.arxiv_2210_07306
