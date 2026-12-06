module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2209_12845.LandauOscillation
import Papers.arxiv_2209_12845.LandauSingularity
import Papers.arxiv_2209_12845.PrimePowerDecomposition
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Non-RH Oscillations for $-1 < k < 0$ (`arXiv:2209.12845`)

This module formalizes the non-Riemann Hypothesis case $-1 < k < 0$ (with $\theta_0 < 1$) of
Theorem 1 in Lawrence C. Washington, *"Sums of Powers of Primes II"* (`arXiv:2209.12845`):
assuming $\neg \mathrm{RiemannHypothesis}$ ($1/2 < \theta_0 < 1$), for every $-1 < k < 0$ and
$\epsilon > 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \Omega_{\pm}(x^{(k+1)(\theta_0 - \epsilon)})$$
as $x \to \infty$.

## Main declarations

- `Papers.arxiv_2209_12845.theorem1_non_rh_neg`: non-RH half of Theorem 1 for $-1 < k < 0$ and
  $\theta_0 < 1$.

## Source correspondence

- `main.tex` (lines 43 and 84, Theorem 1): `theorem1_non_rh_neg`.

## Formalization Notes

None in this module.
-/

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Mellin Transform Identities for $-1 < k < 0$ -/

private lemma integrableOn_Ioi_indicator_cpow_neg (c : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn ((Set.Ici c).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1))) (Set.Ioi 1) volume :=
  (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one).indicator measurableSet_Ici

private lemma setIntegral_Ioi_indicator_cpow_neg {c : ℝ} (hc1 : 1 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      (Set.Ici c).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) t) =
      (c : ℂ) ^ (-s) / s := by
  have hae : Set.Ioi (1 : ℝ) ∩ Set.Ici c =ᵐ[volume] Set.Ioi c := by
    rcases eq_or_lt_of_le hc1 with rfl | hgt
    · rw [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
    · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hgt)]; exact Ioi_ae_eq_Ici.symm
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae,
    integral_Ioi_cpow_of_lt (by simp; linarith) (by linarith : 0 < c), show -s - 1 + 1 = -s by ring]
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  field_simp [hs_ne]

private lemma mellin_sum_indicator_neg {a b : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (ha_nn : ∀ n : ℕ, 0 ≤ a n) (hb_ge1 : ∀ n : ℕ, 2 ≤ n → 1 ≤ b n)
    (hb_tendsto : Tendsto b atTop atTop) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable (fun n : ℕ ↦ a n * (b n) ^ (-s.re))) :
    (∫ t in Set.Ioi (1 : ℝ),
      ((∑' n : ℕ, if b n ≤ t then a n else 0 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (∑' n : ℕ, (a n : ℂ) * (b n : ℂ) ^ (-s)) / s := by
  let g : ℕ → ℝ → ℂ := fun n t ↦
    ((Set.Ici (b n)).indicator (fun _ ↦ (a n : ℂ)) t) * (t : ℂ) ^ (-s - 1)
  have hg_eq : ∀ n t, g n t = (a n : ℂ) *
      ((Set.Ici (b n)).indicator (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1)) t) := fun n t ↦ by
    dsimp only [g, Set.indicator]; split_ifs <;> ring
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi 1)) := fun n ↦
    ((integrableOn_Ioi_indicator_cpow_neg (b n) hs).const_mul (a n : ℂ)).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun t ↦ (hg_eq n t).symm)
  have hg_int_eq : ∀ n : ℕ, ∫ t in Set.Ioi (1 : ℝ), g n t = (a n : ℂ) * (b n : ℂ) ^ (-s) / s := by
    intro n; rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n <;> simp [hg_eq, ha0, ha1]
    · simp_rw [hg_eq n]
      rw [integral_const_mul, setIntegral_Ioi_indicator_cpow_neg (hb_ge1 n hn2) hs, mul_div_assoc]
  have hlint_lt : (∑' n : ℕ, ∫⁻ t in Set.Ioi (1 : ℝ), ‖g n t‖ₑ) < ⊤ := by
    have hterm : ∀ n : ℕ, ∫⁻ t in Set.Ioi (1 : ℝ), ‖g n t‖ₑ =
        ENNReal.ofReal (a n * (b n) ^ (-s.re) / s.re) := by
      intro n; rcases lt_or_ge n 2 with hn2 | hn2
      · interval_cases n <;> simp [hg_eq, ha0, ha1]
      · have hb1 := hb_ge1 n hn2
        have hint_r : IntegrableOn
            ((Set.Ici (b n)).indicator (fun u : ℝ ↦ a n * u ^ (-s.re - 1))) (Set.Ioi 1) volume :=
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul
            (a n)).indicator measurableSet_Ici
        have hae : Set.Ioi (1 : ℝ) ∩ Set.Ici (b n) =ᵐ[volume] Set.Ioi (b n) := by
          rcases eq_or_lt_of_le hb1 with h1 | hgt
          · rw [← h1, Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
          · rw [Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hgt)]; exact Ioi_ae_eq_Ici.symm
        have hval : (∫ t in Set.Ioi (1 : ℝ),
            (Set.Ici (b n)).indicator (fun u : ℝ ↦ a n * u ^ (-s.re - 1)) t) =
            a n * (b n) ^ (-s.re) / s.re := by
          rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae,
            integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) (by linarith),
            show -s.re - 1 + 1 = -s.re by ring]; field_simp [hs.ne']
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_r
          (Filter.Eventually.of_forall fun t ↦ Set.indicator_nonneg
            (fun u (hu : b n ≤ u) ↦
              mul_nonneg (ha_nn n) (Real.rpow_nonneg (by linarith) _)) t)]
        refine lintegral_congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
        rw [hg_eq n t, ← ofReal_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (ha_nn n), ENNReal.ofReal_mul (ha_nn n)]
        dsimp only [Set.indicator]; split_ifs
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
            show (-s - 1).re = -s.re - 1 by simp, ← ENNReal.ofReal_mul (ha_nn n)]
        · simp
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
        rcases lt_or_ge n 2 with hn2 | hn2
        · interval_cases n <;> simp [ha0, ha1]
        · exact div_nonneg
            (mul_nonneg (ha_nn n) (Real.rpow_nonneg (by linarith [hb_ge1 n hn2]) _)) hs.le)
      (hsum.div_const s.re)]
    exact ENNReal.ofReal_lt_top
  have htsum_pt : ∀ t : ℝ, 1 < t →
      ((∑' n : ℕ, if b n ≤ t then a n else 0 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
        ∑' n : ℕ, g n t := by
    intro t _
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb_tendsto.eventually_gt_atTop t)
    have hfin : Summable (fun n : ℕ ↦ if b n ≤ t then a n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn; simp [not_le.mpr (hN n hn)]
    rw [Complex.ofReal_tsum, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
    by_cases hbt : b n ≤ t <;> simp [g, Set.indicator, hbt]
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt,
    MeasureTheory.integral_tsum hg_meas hlint_lt.ne]
  simp_rw [hg_int_eq, tsum_div_const]

private lemma mellin_primePowerCountingPow_comp_any {k c : ℝ} (hc : 0 < c)
    {s : ℂ} (hs : max 0 ((k + 1) / c) < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      (primePowerCountingPow k (t ^ (1 / c)) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      logZetaSeries ((c : ℂ) * s - (k : ℂ)) / s := by
  have hs_pos : 0 < s.re := (le_max_left _ _).trans_lt hs
  have hs_div : (k + 1) / c < s.re := (le_max_right _ _).trans_lt hs
  let a : ℕ → ℝ := fun n ↦ Λ n * (n : ℝ) ^ k / Real.log n
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ c
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by simp [a]
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n <;> simp [a]
    · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le
  have hsum : Summable (fun n : ℕ ↦ a n * (b n) ^ (-s.re)) := by
    have hgt1 : 1 < c * s.re - k := by
      rw [lt_sub_iff_add_lt]; have := (div_lt_iff₀ hc).mp hs_div; linarith
    refine (Real.summable_nat_rpow_inv.mpr hgt1).of_nonneg_of_le
      (fun n ↦ mul_nonneg (ha_nn n) (by positivity)) fun n ↦ ?_
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simpa [a] using Real.rpow_nonneg le_rfl _
      · simp [a]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hbpow : (b n) ^ (-s.re) = (n : ℝ) ^ (-(c * s.re)) := by
        dsimp only [b]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [hbpow]
      calc a n * (n : ℝ) ^ (-(c * s.re))
          = (Λ n / Real.log n) * (n : ℝ) ^ k * (n : ℝ) ^ (-(c * s.re)) := by dsimp only [a]; ring
        _ ≤ 1 * (n : ℝ) ^ k * (n : ℝ) ^ (-(c * s.re)) := by
            gcongr; exact (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log
        _ = ((n : ℝ) ^ (c * s.re - k))⁻¹ := by
            rw [one_mul, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 2; ring
  have h_eq_fn : ∀ t ∈ Set.Ioi (1 : ℝ),
      (primePowerCountingPow k (t ^ (1 / c)) : ℂ) * (t : ℂ) ^ (-s - 1) =
      ((∑' n : ℕ, if b n ≤ t then a n else 0 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro t ht; have ht_pos : 0 < t := zero_lt_one.trans ht; congr 2
    have hsum_eq : (∑' n : ℕ, if b n ≤ t then a n else 0) =
        ∑ n ∈ Finset.Icc 2 ⌊t ^ (1 / c)⌋₊, a n := by
      rw [tsum_eq_sum]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hfl : (n : ℝ) ≤ t ^ (1 / c) :=
          (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
        have hle : b n ≤ t := by
          dsimp only [b]
          calc (n : ℝ) ^ c ≤ (t ^ (1 / c)) ^ c :=
                Real.rpow_le_rpow (Nat.cast_nonneg n) hfl hc.le
            _ = t ^ ((1 / c) * c) := by rw [← Real.rpow_mul ht_pos.le]
            _ = t := by rw [one_div_mul_cancel hc.ne', Real.rpow_one]
        simp [hle]
      · intro n hn; simp only [Finset.mem_Icc, not_and, not_le] at hn
        rcases lt_or_ge n 2 with hn2 | hn2
        · interval_cases n <;> simp [a]
        · have hgt : t < b n := by
            dsimp only [b]
            have hfl : t ^ (1 / c) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (hn hn2)
            calc t = t ^ ((1 / c) * c) := by rw [one_div_mul_cancel hc.ne', Real.rpow_one]
              _ = (t ^ (1 / c)) ^ c := by rw [Real.rpow_mul ht_pos.le]
              _ < (n : ℝ) ^ c := Real.rpow_lt_rpow (by positivity) hfl hc
          simp [not_le.mpr hgt]
    rw [primePowerCountingPow_def, hsum_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq_fn,
    mellin_sum_indicator_neg ha0 ha1 ha_nn
      (fun n hn ↦ Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hc.le)
      ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop) hs_pos hsum]
  congr 1; rw [logZetaSeries_def, LSeries_def₀ (by simp)]; refine tsum_congr fun n ↦ ?_
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> simp [a]
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simp only [a]; push_cast
    rw [Complex.ofReal_cpow hn_pos.le, ← Complex.cpow_mul_ofReal_nonneg hn_pos.le c (-s),
      Complex.ofReal_natCast, div_mul_eq_mul_div, mul_assoc (Λ n : ℂ), ← Complex.cpow_add _ _ hn0,
      show (k : ℂ) + (c : ℂ) * (-s) = -((c : ℂ) * s - (k : ℂ)) by ring,
      Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv]
    ring

private lemma mellin_primePowerCountingPow_sub_neg {k : ℝ} (hk0 : -1 < k) (hk1 : k < 0)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ),
      ((primePowerCountingPow k t - primePowerCountingPow 0 (t ^ (k + 1)) : ℝ) : ℂ) *
        (t : ℂ) ^ (-s - 1)) =
      (logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ))) / s := by
  have hk_pos : 0 < k + 1 := by linarith
  have hm1 : Measurable (primePowerCountingPow k) := (primePowerCountingPow_mono_right k).measurable
  have hm2 : Measurable (fun t : ℝ ↦ primePowerCountingPow 0 (t ^ (k + 1))) :=
    (primePowerCountingPow_mono_right 0).measurable.comp (Measurable.pow_const measurable_id _)
  have hbig1 : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |primePowerCountingPow k t| ≤ C * t ^ (1 : ℝ) := by
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [one_mul, Real.rpow_one, abs_of_nonneg (primePowerCountingPow_nonneg k t)]
    have hle0 : primePowerCountingPow k t ≤ primePowerCountingPow 0 t := by
      rw [primePowerCountingPow_def, primePowerCountingPow_def]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hlogn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega))
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        ArithmeticFunction.vonMangoldt_nonneg) hlogn
      rw [Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega)) hk1.le
    calc primePowerCountingPow k t ≤ primePowerCountingPow 0 t := hle0
      _ = |primePowerCountingPow 0 t| := (abs_of_nonneg (primePowerCountingPow_nonneg 0 t)).symm
      _ ≤ t ^ ((0 : ℝ) + 1) := abs_primePowerCountingPow_le_rpow le_rfl ht
      _ = t := by simp
  have hbig2 : ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |primePowerCountingPow 0 (t ^ (k + 1))| ≤ C * t ^ (1 : ℝ) := by
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have h1 := abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow ht hk_pos.le)
    rw [zero_add, Real.rpow_one] at h1
    rw [one_mul, Real.rpow_one]
    exact h1.trans (Real.rpow_le_self_of_one_le ht (by linarith))
  have hint1 : IntegrableOn (fun t : ℝ ↦ (primePowerCountingPow k t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by simpa using integrableOn_mellin_of_isBigO hm1 hbig1 hs 0
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (primePowerCountingPow 0 (t ^ (k + 1)) : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi 1) volume := by simpa using integrableOn_mellin_of_isBigO hm2 hbig2 hs 0
  have hcongr : (∫ t in Set.Ioi (1 : ℝ),
      ((primePowerCountingPow k t - primePowerCountingPow 0 (t ^ (k + 1)) : ℝ) : ℂ) *
        (t : ℂ) ^ (-s - 1)) =
      ∫ t in Set.Ioi (1 : ℝ),
        ((primePowerCountingPow k t : ℂ) * (t : ℂ) ^ (-s - 1) -
          (primePowerCountingPow 0 (t ^ (k + 1)) : ℂ) * (t : ℂ) ^ (-s - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  have hpart1 : (∫ t in Set.Ioi (1 : ℝ), (primePowerCountingPow k t : ℂ) * (t : ℂ) ^ (-s - 1)) =
      logZetaSeries (s - (k : ℂ)) / s := by
    have h := mellin_primePowerCountingPow_comp_any (k := k) (c := 1) zero_lt_one
      (max_lt (by linarith) (by simp; linarith))
    simpa using h
  have hpart2 : (∫ t in Set.Ioi (1 : ℝ),
      (primePowerCountingPow 0 (t ^ (k + 1)) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      logZetaSeries (s / ((k + 1 : ℝ) : ℂ)) / s := by
    have h := mellin_primePowerCountingPow_comp_any (k := 0) (c := 1 / (k + 1)) (by positivity)
      (max_lt (by linarith) (by simp; linarith))
    simpa [one_div, div_eq_inv_mul] using h
  rw [hcongr, integral_sub hint1 hint2, hpart1, hpart2, sub_div]

/-! ### 2. Analytic Continuation near the Real Ray for $-1 < k < 0$ -/

private lemma logZetaSeries_ofReal_im (u : ℝ) : (logZetaSeries (u : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [logZetaSeries_def, LSeries_def₀ (by simp), Complex.conj_tsum]; refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  · simp only [Complex.ofReal_div, map_div₀]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]

private lemma riemannZeta₁_ofReal_pos_neg {u : ℝ} (hu : 0 < u) :
    0 < (riemannZeta₁ (u : ℂ)).re ∧ (riemannZeta₁ (u : ℂ)).im = 0 := by
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have h1 : (u : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
    have hζ_im : (riemannZeta (u : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [← riemannZeta_conj, conj_ofReal])
    have hζ_re : (riemannZeta (u : ℂ)).re < 0 := by
      simpa using (Complex.lt_def.mp (TauCeti.riemannZeta_lt_zero hu hlt)).1
    have heq : riemannZeta₁ (u : ℂ) = ((u : ℂ) - 1) * riemannZeta (u : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul h1, mul_inv_cancel_left₀ (sub_ne_zero.mpr h1)]
    rw [heq]; refine ⟨by simp [hζ_im]; nlinarith, by simp [hζ_im]⟩
  · simp [riemannZeta₁_one]
  · have h1 : (u : ℂ) ≠ 1 := by exact_mod_cast hgt.ne'
    have hlog_im := logZetaSeries_ofReal_im u
    have hζ_eq : riemannZeta (u : ℂ) = ((Real.exp (logZetaSeries (u : ℂ)).re : ℝ) : ℂ) := by
      rw [← exp_logZetaSeries (by simpa using hgt), Complex.ofReal_exp,
        ← (Complex.ext rfl (by simp [hlog_im]) :
          logZetaSeries (u : ℂ) = ((logZetaSeries (u : ℂ)).re : ℂ))]
    have heq : riemannZeta₁ (u : ℂ) = ((u : ℂ) - 1) * riemannZeta (u : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul h1, mul_inv_cancel_left₀ (sub_ne_zero.mpr h1)]
    rw [heq, hζ_eq]; refine ⟨?_, by simp⟩
    simp only [mul_re, sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_self,
      mul_zero, sub_zero]
    exact mul_pos (by linarith) (Real.exp_pos _)

private lemma exists_holomorphic_logZeta_diff_near_ray_neg {k α : ℝ}
    (hk0 : -1 < k) (hk1 : k < 0) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (V : Set ℂ) (R : ℂ → ℂ), IsOpen V ∧ (∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V) ∧
      DifferentiableOn ℂ R V ∧
      ∀ᶠ s in 𝓝 ((2 : ℝ) : ℂ),
        R s = logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ)) := by
  have hk_pos : 0 < k + 1 := by linarith
  have hk_ne : ((k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  let V : Set ℂ := {s : ℂ | riemannZeta₁ (s - (k : ℂ)) ∈ Complex.slitPlane ∧
    (((k + 1 : ℝ) : ℂ) * riemannZeta₁ (s / ((k + 1 : ℝ) : ℂ))) ∈ Complex.slitPlane}
  let R : ℂ → ℂ := fun s ↦ Complex.log (riemannZeta₁ (s - (k : ℂ))) -
    Complex.log (((k + 1 : ℝ) : ℂ) * riemannZeta₁ (s / ((k + 1 : ℝ) : ℂ)))
  have hVopen : IsOpen V :=
    (Complex.isOpen_slitPlane.preimage (differentiable_riemannZeta₁.continuous.comp
      (continuous_id.sub continuous_const))).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.mul
        (differentiable_riemannZeta₁.continuous.comp (continuous_id.div_const _))))
  have hVray : ∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V := fun x hx ↦ by
    have h1 := riemannZeta₁_ofReal_pos_neg (by linarith : 0 < x - k)
    have h2 := riemannZeta₁_ofReal_pos_neg (div_pos (by linarith : 0 < x) hk_pos)
    have h1' : 0 < (riemannZeta₁ ((x : ℂ) - (k : ℂ))).re := by
      have heq1 : (x : ℂ) - (k : ℂ) = (((x - k : ℝ) : ℂ)) := by push_cast; ring
      rw [heq1]; exact h1.1
    refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl h1'),
      Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
    have heq : ((k + 1 : ℝ) : ℂ) * riemannZeta₁ ((x : ℂ) / ((k + 1 : ℝ) : ℂ)) =
        ((k + 1 : ℝ) : ℂ) * riemannZeta₁ (((x / (k + 1) : ℝ) : ℂ)) := by
      congr 2; push_cast; ring
    rw [heq]; simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hk_pos h2.1
  have hRdiff : DifferentiableOn ℂ R V := fun s hs ↦
    (((Complex.differentiableAt_log hs.1).comp s ((differentiable_riemannZeta₁ _).comp s
      ((differentiableAt_id (𝕜 := ℂ)).sub_const _))).sub
      ((Complex.differentiableAt_log hs.2).comp s
        (((differentiableAt_id (𝕜 := ℂ)).div_const _ |>
          (differentiable_riemannZeta₁ _).comp s).const_mul _))).differentiableWithinAt
  refine ⟨V, R, hVopen, hVray, hRdiff, ?_⟩
  let L_diff : ℂ → ℂ := fun z ↦
    logZetaSeries (z - (k : ℂ)) - logZetaSeries (z / ((k + 1 : ℝ) : ℂ))
  have hopen_gt : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hVopen.inter hopen_gt) _
    ⟨hVray 2 (by linarith), by simp⟩
  have heq_ball : Set.EqOn R L_diff (Metric.ball ((2 : ℝ) : ℂ) r) := by
    refine ((hRdiff.mono (hr_sub.trans Set.inter_subset_left)).analyticOnNhd
      Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (DifferentiableOn.analyticOnNhd (fun z hz ↦ by
        have hz_gt : 1 < z.re := (hr_sub hz).2
        have hz_div : 1 < (z / ((k + 1 : ℝ) : ℂ)).re := by
          rw [Complex.div_ofReal_re, lt_div_iff₀ hk_pos]; linarith
        exact (((hasDerivAt_logZetaSeries (by simp; linarith)).differentiableAt.comp z
          ((differentiableAt_id (𝕜 := ℂ)).sub_const _)).sub
          ((hasDerivAt_logZetaSeries hz_div).differentiableAt.comp z
            ((differentiableAt_id (𝕜 := ℂ)).div_const _))).differentiableWithinAt)
        Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr_pos) ?_
    have hreal_eq : ∀ x : ℝ, 1 < x → R (x : ℂ) = L_diff (x : ℂ) := fun x hx ↦ by
      have hx_div1 : 1 < x / (k + 1) := (lt_div_iff₀ hk_pos).mpr (by linarith)
      have hp1 := riemannZeta₁_ofReal_pos_neg (by linarith : 0 < x - k)
      have hp2 := riemannZeta₁_ofReal_pos_neg (by linarith : 0 < x / (k + 1))
      have heq1 : riemannZeta₁ ((x : ℂ) - (k : ℂ)) = riemannZeta₁ (((x - k : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      have heq2 : ((k + 1 : ℝ) : ℂ) * riemannZeta₁ ((x : ℂ) / ((k + 1 : ℝ) : ℂ)) =
          ((k + 1 : ℝ) : ℂ) * riemannZeta₁ (((x / (k + 1) : ℝ) : ℂ)) := by
        congr 2; push_cast; ring
      have h1_slit : riemannZeta₁ ((x : ℂ) - (k : ℂ)) ∈ Complex.slitPlane := by
        rw [heq1]; exact Complex.mem_slitPlane_iff.mpr (Or.inl hp1.1)
      have h2_slit :
          (((k + 1 : ℝ) : ℂ) * riemannZeta₁ ((x : ℂ) / ((k + 1 : ℝ) : ℂ))) ∈
            Complex.slitPlane := by
        rw [heq2]; refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact mul_pos hk_pos hp2.1
      have hexp_eq : Complex.exp (R (x : ℂ)) = Complex.exp (L_diff (x : ℂ)) := by
        dsimp only [R, L_diff]
        rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero h1_slit),
          Complex.exp_log (Complex.slitPlane_ne_zero h2_slit),
          Complex.exp_sub, exp_logZetaSeries (by simp; linarith),
          exp_logZetaSeries (by rw [Complex.div_ofReal_re]; simpa using hx_div1)]
        have hne1 : (x : ℂ) - (k : ℂ) ≠ 1 := fun h1 ↦ by
          have := congrArg Complex.re h1; simp at this; linarith
        have hne2 : (x : ℂ) / ((k + 1 : ℝ) : ℂ) ≠ 1 := fun h1 ↦ by
          have := congrArg Complex.re h1
          rw [Complex.div_ofReal_re, one_re, div_eq_one_iff_eq hk_pos.ne'] at this
          simp at this; linarith
        rw [riemannZeta_eq_inv_sub_mul hne1, riemannZeta_eq_inv_sub_mul hne2]
        have h1' : (x : ℂ) - (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne1
        have h2' : (x : ℂ) / ((k + 1 : ℝ) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne2
        field_simp [hk_ne, h1', h2']; push_cast; ring
      have hR_im : (R (x : ℂ)).im = 0 := by
        dsimp only [R]; rw [sub_im, Complex.log_im, Complex.log_im, heq1, heq2]
        have harg1 : (riemannZeta₁ (((x - k : ℝ) : ℂ))).arg = 0 :=
          Complex.arg_eq_zero_iff.mpr ⟨hp1.1.le, hp1.2⟩
        have harg2 : (((k + 1 : ℝ) : ℂ) * riemannZeta₁ (((x / (k + 1) : ℝ) : ℂ))).arg = 0 :=
          Complex.arg_eq_zero_iff.mpr
            ⟨by simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero];
                exact mul_nonneg hk_pos.le hp2.1.le,
             by simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hp2.2, mul_zero]⟩
        rw [harg1, harg2, sub_self]
      have hL_im : (L_diff (x : ℂ)).im = 0 := by
        dsimp only [L_diff]
        have h1 : (logZetaSeries ((x : ℂ) - (k : ℂ))).im = 0 := by
          have heq : (x : ℂ) - (k : ℂ) = (((x - k : ℝ) : ℂ)) := by push_cast; ring
          rw [heq]; exact logZetaSeries_ofReal_im (x - k)
        have h2 : (logZetaSeries ((x : ℂ) / ((k + 1 : ℝ) : ℂ))).im = 0 := by
          have heq : (x : ℂ) / ((k + 1 : ℝ) : ℂ) = (((x / (k + 1) : ℝ) : ℂ)) := by
            push_cast; ring
          rw [heq]; exact logZetaSeries_ofReal_im (x / (k + 1))
        rw [sub_im, h1, h2, sub_self]
      have hre_exp := congrArg Complex.re hexp_eq
      rw [Complex.exp_re, Complex.exp_re, hR_im, hL_im,
        Real.cos_zero, mul_one, mul_one] at hre_exp
      exact Complex.ext (Real.exp_injective hre_exp) (by rw [hR_im, hL_im])
    have hseq_lim : Tendsto (fun n : ℕ ↦ ((2 + r / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop
        (𝓝 ((2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
    rw [Metric.nhdsWithin_basis_ball.frequently_iff]; intro δ' hδ'
    obtain ⟨n, hn⟩ := (hseq_lim.eventually (Metric.ball_mem_nhds _ (lt_min hr_pos hδ'))).exists
    have hq_pos : 0 < r / ((n + 2 : ℕ) : ℝ) := div_pos hr_pos (by positivity)
    refine ⟨((2 + r / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ),
      ⟨Metric.ball_subset_ball (min_le_right _ _) hn, fun h0 ↦ ?_⟩, hreal_eq _ (by linarith)⟩
    rw [Set.mem_singleton_iff, Complex.ofReal_inj] at h0; linarith
  exact Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hr_pos) heq_ball

/-! ### 3. Non-RH Half of Theorem 1 for $-1 < k < 0$ (`main.tex:43, 84`) -/

private lemma mellin_rpow_sub_mul_neg {g : ℝ → ℝ} (hm : Measurable g)
    {C_g α : ℝ} (hCg : 0 < C_g) (hbd : ∀ t : ℝ, 1 ≤ t → |g t| ≤ C_g * t ^ (1 : ℝ))
    (c : ℝ) {s : ℂ} (hα : α < s.re) (hs1 : 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ), ((t ^ α - c * g t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (s - (α : ℂ))⁻¹ - (c : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hint1 :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_cpow_of_lt (a := (α : ℂ) + (-s - 1))
      (by simp; linarith) zero_lt_one).congr_fun
      (fun t ht ↦ by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')])
      measurableSet_Ioi
  have hint2 :
      IntegrableOn (fun t : ℝ ↦ ((c * g t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) volume := by
    have hbig : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |c * g t| ≤ C * t ^ (1 : ℝ) :=
      ⟨(|c| + 1) * C_g, by positivity, fun t ht ↦ by
        have h1 : |c| * |g t| ≤ |c| * (C_g * t ^ (1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbd t ht) (abs_nonneg c)
        have hpow_nn : 0 ≤ C_g * t ^ (1 : ℝ) := by positivity
        rw [abs_mul]; linarith⟩
    simpa using integrableOn_mellin_of_isBigO (measurable_const.mul hm) hbig hs1 0
  have hcongr : (∫ t in Set.Ioi (1 : ℝ), ((t ^ α - c * g t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) -
        ∫ t in Set.Ioi (1 : ℝ), ((c * g t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← integral_sub hint1 hint2]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    push_cast; rw [Complex.ofReal_cpow (zero_lt_one.trans ht).le]; ring
  have hval1 :
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) = (s - (α : ℂ))⁻¹ := by
    have hc : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (α : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((α : ℂ) + (-s - 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')).symm
    rw [hc, integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow, show (α : ℂ) + (-s - 1) + 1 = -(s - (α : ℂ)) by ring,
      neg_div, one_div, inv_neg, neg_neg]
  have hval2 : (∫ t in Set.Ioi (1 : ℝ), ((c * g t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
      (c : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  rw [hcongr, hval1, hval2]

private lemma integrableOn_Ioc_of_abs_le_rpow_one {f : ℝ → ℝ} (hm : Measurable f)
    {C b : ℝ} (hC : 0 ≤ C) (hbd : ∀ t : ℝ, 1 ≤ t → |f t| ≤ C * t ^ (1 : ℝ)) :
    IntegrableOn f (Set.Ioc 1 b) volume := by
  refine ((integrableOn_const (C := C * b ^ (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_)
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
  exact (hbd t ht.1.le).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 zero_le_one) hC)

/-- **First half of Theorem 1 for $-1 < k < 0$** (`main.tex:43, 84`): assuming
$\neg \mathrm{RiemannHypothesis}$ and $\theta_0 = \mathrm{zetaZeroSupRe} < 1$, for every
$-1 < k < 0$ and $\epsilon > 0$,
$$\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+) = \Omega_{\pm}(x^{(k+1)(\theta_0 - \epsilon)})$$
as $x \to \infty$. -/
theorem theorem1_non_rh_neg (hNRH : ¬ RiemannHypothesis) {k ε : ℝ}
    (hk0 : -1 < k) (hk1 : k < 0) (hθ : zetaZeroSupRe < 1) (hε : 0 < ε) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ ((k + 1) * (zetaZeroSupRe - ε))) := by
  have hθ_lo : 1 / 2 < zetaZeroSupRe := not_riemannHypothesis_iff_half_lt_zetaZeroSupRe.mp hNRH
  have hk_pos : 0 < k + 1 := by linarith
  have hk_lt1 : k + 1 < 1 := by linarith
  have hk_ne : ((k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  let ε' : ℝ :=
    min ε (min ((zetaZeroSupRe - 1 / 2) / 2) ((-k) * (1 - zetaZeroSupRe) / (2 * (k + 1))))
  have hε'_pos : 0 < ε' :=
    lt_min hε (lt_min (by linarith) (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)))
  have hε'_le_eps : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ (zetaZeroSupRe - 1 / 2) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_shift : ε' ≤ (-k) * (1 - zetaZeroSupRe) / (2 * (k + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let α : ℝ := (k + 1) * (zetaZeroSupRe - ε')
  have hα_gt_half : (k + 1) / 2 < α := by
    have : 1 / 2 < zetaZeroSupRe - ε' := by linarith
    dsimp only [α]; nlinarith
  have hα_gt_khalf : k + 1 / 2 < α := by linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by
    have : zetaZeroSupRe - ε' < 1 := by linarith
    dsimp only [α]; nlinarith
  have hα_shift : zetaZeroSupRe < α - k := by
    have hmul : (k + 1) * ε' ≤ (-k) * (1 - zetaZeroSupRe) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hε'_le_shift hk_pos.le
      have h2 : (k + 1) * ((-k) * (1 - zetaZeroSupRe) / (2 * (k + 1))) =
          (-k) * (1 - zetaZeroSupRe) / 2 := by field_simp [hk_pos.ne']
      linarith
    have hprod : 0 < (-k) * (1 - zetaZeroSupRe) := mul_pos (by linarith) (by linarith)
    dsimp only [α]; nlinarith
  obtain ⟨ρ₁, hre0, hre1, hζ₁, hgt₁⟩ :=
    exists_zero_lt_re_of_lt_zetaZeroSupRe (by linarith : zetaZeroSupRe - ε' < zetaZeroSupRe)
  have him_ne : ρ₁.im ≠ 0 := fun h0 ↦ by
    have hlt := (Complex.lt_def.mp (TauCeti.riemannZeta_lt_zero hre0 hre1)).1
    have heq : (ρ₁.re : ℂ) = ρ₁ := Complex.ext rfl (by simp [h0])
    rw [heq, hζ₁, zero_re] at hlt; exact lt_irrefl _ hlt
  obtain ⟨ρ, hρ_re0, hρ_re1, hρ_ζ, hρ_gt, hρ_im⟩ :
      ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧
        zetaZeroSupRe - ε' < ρ.re ∧ 0 < ρ.im := by
    rcases lt_or_gt_of_ne him_ne with hneg | hpos
    · refine ⟨conj ρ₁, by simpa using hre0, by simpa using hre1, ?_, by simpa using hgt₁,
        by simpa using hneg⟩
      rw [riemannZeta_conj, hζ₁, map_zero]
    · exact ⟨ρ₁, hre0, hre1, hζ₁, hgt₁, hpos⟩
  let g : ℝ → ℝ := fun t ↦ primePowerCountingPow k t - primePowerCountingPow 0 (t ^ (k + 1))
  have hm1 : Measurable (primePowerCountingPow k) := (primePowerCountingPow_mono_right k).measurable
  have hm2 : Measurable (fun t : ℝ ↦ primePowerCountingPow 0 (t ^ (k + 1))) :=
    (primePowerCountingPow_mono_right 0).measurable.comp (Measurable.pow_const measurable_id _)
  have hg_meas : Measurable g := hm1.sub hm2
  have hg_bd : ∀ t : ℝ, 1 ≤ t → |g t| ≤ 2 * t ^ (1 : ℝ) := fun t ht ↦ by
    have hle0 : primePowerCountingPow k t ≤ primePowerCountingPow 0 t := by
      rw [primePowerCountingPow_def, primePowerCountingPow_def]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hlogn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega))
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        ArithmeticFunction.vonMangoldt_nonneg) hlogn
      rw [Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega)) hk1.le
    have h1 : |primePowerCountingPow k t| ≤ t ^ (1 : ℝ) := by
      rw [Real.rpow_one, abs_of_nonneg (primePowerCountingPow_nonneg k t)]
      calc primePowerCountingPow k t ≤ primePowerCountingPow 0 t := hle0
        _ = |primePowerCountingPow 0 t| := (abs_of_nonneg (primePowerCountingPow_nonneg 0 t)).symm
        _ ≤ t ^ ((0 : ℝ) + 1) := abs_primePowerCountingPow_le_rpow le_rfl ht
        _ = t := by simp
    have h2 : |primePowerCountingPow 0 (t ^ (k + 1))| ≤ t ^ (1 : ℝ) := by
      have hb := abs_primePowerCountingPow_le_rpow le_rfl (Real.one_le_rpow ht hk_pos.le)
      rw [zero_add, Real.rpow_one] at hb
      rw [Real.rpow_one]
      exact hb.trans (Real.rpow_le_self_of_one_le ht (by linarith))
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨V₀, R₀, hV₀_open, hV₀_ray, hR₀_diff, hR₀_eq⟩ :=
    exists_holomorphic_logZeta_diff_near_ray_neg hk0 hk1 hα_pos hα_lt1
  let V : Set ℂ := {s : ℂ | s ∈ V₀ ∧ s ≠ (α : ℂ) ∧ s ≠ 0}
  have hVopen : IsOpen V := hV₀_open.inter (isOpen_ne.inter isOpen_ne)
  have hVray : ∀ x : ℝ, α < x → ((x : ℝ) : ℂ) ∈ V := fun x hx ↦
    ⟨hV₀_ray x hx, fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith,
      Complex.ofReal_ne_zero.mpr (by linarith : 0 < x).ne'⟩
  have h_one_side : ∀ c : ℝ, c = 1 ∨ c = -1 → ¬ (∀ᶠ t in atTop, 0 ≤ t ^ α - c * g t) := by
    intro c hc hnn
    let H : ℝ → ℝ := fun t ↦ t ^ α - c * g t
    have hH_meas : Measurable H :=
      (Measurable.pow_const measurable_id _).sub (measurable_const.mul hg_meas)
    have hH_loc : ∀ b : ℝ, 1 ≤ b → IntegrableOn H (Set.Ioc 1 b) volume := fun b _ ↦
      (((ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (by linarith [ht.1] : 0 < t).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).sub
        ((integrableOn_Ioc_of_abs_le_rpow_one hg_meas two_pos.le hg_bd).const_mul c))
    have hH_bigO : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → |H t| ≤ C * t ^ (1 : ℝ) :=
      ⟨|c| * 2 + 2, by positivity, fun t ht ↦ (abs_sub _ _).trans (by
        have h1 : t ^ α ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hα_lt1.le
        have h2 : |c| * |g t| ≤ |c| * (2 * t ^ (1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hg_bd t ht) (abs_nonneg c)
        have hpow_nn : 0 ≤ t ^ (1 : ℝ) := by positivity
        calc |t ^ α| + |c * g t|
            = t ^ α + |c| * |g t| := by
                rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) α), abs_mul]
          _ ≤ t ^ (1 : ℝ) + |c| * (2 * t ^ (1 : ℝ)) := add_le_add h1 h2
          _ ≤ 2 * t ^ (1 : ℝ) + |c| * (2 * t ^ (1 : ℝ)) :=
                add_le_add_left (le_mul_of_one_le_left hpow_nn one_le_two) _
          _ = (|c| * 2 + 2) * t ^ (1 : ℝ) := by ring)⟩
    let R : ℂ → ℂ := fun s ↦ (s - (α : ℂ))⁻¹ - (c : ℂ) * (R₀ s / s)
    have hRdiff : DifferentiableOn ℂ R V := fun s hs ↦
      ((((differentiableAt_id (𝕜 := ℂ)).sub_const (α : ℂ)).inv (sub_ne_zero.mpr hs.2.1)).sub
        ((differentiableAt_const (c := (c : ℂ))).mul
          (((hR₀_diff.analyticOnNhd hV₀_open _ hs.1).differentiableAt).div
            (differentiableAt_id (𝕜 := ℂ)) hs.2.2))).differentiableWithinAt
    have hReq : ∀ᶠ s in 𝓝 (((1 + 1 : ℝ) : ℂ)),
        R s = ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      have hopen_gt : IsOpen {s : ℂ | 1 < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hshift : (𝓝 (((1 + 1 : ℝ) : ℂ))) = (𝓝 (((2 : ℝ) : ℂ))) := by
        congr 2; ring
      rw [hshift] at *
      filter_upwards [hR₀_eq, hopen_gt.mem_nhds (by simp : (1 : ℝ) < (((2 : ℝ) : ℂ)).re)] with
        s hs_eq hs_gt
      have hs_gt' : 1 < s.re := hs_gt
      dsimp only [H, R]
      rw [mellin_rpow_sub_mul_neg hg_meas two_pos hg_bd c (by linarith : α < s.re) hs_gt',
        mellin_primePowerCountingPow_sub_neg hk0 hk1 hs_gt', hs_eq]
    obtain ⟨_, hM_diff⟩ :=
      landau_mellin_continuation hH_meas hH_loc hα_lt1 hH_bigO hVopen hVray hRdiff hReq hnn
    let W : Set ℂ := {s : ℂ | α < s.re}
    let R_ext : ℂ → ℂ := fun s ↦ (c : ℂ) * s * ((s - (α : ℂ))⁻¹ -
      ∫ t in Set.Ioi (1 : ℝ), (H t : ℂ) * (t : ℂ) ^ (-s - 1))
    have hc2 : (c : ℂ) * (c : ℂ) = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hR_ext_diff : DifferentiableOn ℂ R_ext W := fun s hs ↦ by
      have hs_gt : α < s.re := hs
      have hne_α : s - (α : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      exact (((differentiableAt_const (c := (c : ℂ))).mul (differentiableAt_id (𝕜 := ℂ))).mul
        ((((differentiableAt_id (𝕜 := ℂ)).sub_const (α : ℂ)).inv hne_α).sub
          ((hM_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _
            hs_gt).differentiableAt))).differentiableWithinAt
    let Q : Set ℂ := {s : ℂ | α < s.re ∧ 0 < s.im}
    have hQ_open : IsOpen Q :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hQ_pre : IsPreconnected Q :=
      ((convex_halfSpace_re_gt α).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hLHS_an : AnalyticOnNhd ℂ
        (fun s : ℂ ↦ Complex.exp (R_ext s) * riemannZeta (s / ((k + 1 : ℝ) : ℂ))) Q :=
      DifferentiableOn.analyticOnNhd (fun s hs ↦ by
        have hne_div : s / ((k + 1 : ℝ) : ℂ) ≠ 1 := fun h1 ↦ by
          have him := congrArg Complex.im h1
          rw [Complex.div_ofReal_im, one_im, div_eq_zero_iff] at him
          linarith [hs.2, him.resolve_right hk_pos.ne']
        exact (((hR_ext_diff.analyticOnNhd
          (isOpen_lt continuous_const Complex.continuous_re) _ hs.1).differentiableAt.cexp).mul
          ((differentiableAt_riemannZeta hne_div).comp s
            ((differentiableAt_id (𝕜 := ℂ)).div_const _))).differentiableWithinAt) hQ_open
    have hRHS_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta (s - (k : ℂ))) Q :=
      DifferentiableOn.analyticOnNhd (fun s hs ↦ by
        have hne_sub : s - (k : ℂ) ≠ 1 := fun h1 ↦ by
          have him := congrArg Complex.im h1; simp at him; linarith [hs.2]
        exact ((differentiableAt_riemannZeta hne_sub).comp s
          ((differentiableAt_id (𝕜 := ℂ)).sub_const _)).differentiableWithinAt) hQ_open
    let s₀ : ℂ := ((k + 1 : ℝ) : ℂ) * ρ
    have hs₀_mem : s₀ ∈ Q := by
      refine ⟨?_, ?_⟩
      · simp only [s₀, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        dsimp only [α]; nlinarith
      · simp only [s₀, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_pos hk_pos hρ_im
    have h2I_mem : (2 + I : ℂ) ∈ Q := ⟨by simp; linarith, by simp⟩
    have heq_Q : Set.EqOn
        (fun s : ℂ ↦ Complex.exp (R_ext s) * riemannZeta (s / ((k + 1 : ℝ) : ℂ)))
        (fun s : ℂ ↦ riemannZeta (s - (k : ℂ))) Q := by
      refine hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hQ_pre h2I_mem ?_
      have hopen1 : IsOpen {s : ℂ | 1 < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      refine (Filter.eventuallyEq_of_mem
        (hopen1.mem_nhds (by simp : (1 : ℝ) < (2 + I : ℂ).re))
        fun s hs ↦ ?_).filter_mono nhdsWithin_le_nhds |>.frequently
      have hs1 : 1 < s.re := hs
      have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs1; linarith
      have hR_val : R_ext s =
          logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ)) := by
        dsimp only [R_ext, H]
        rw [mellin_rpow_sub_mul_neg hg_meas two_pos hg_bd c (by linarith : α < s.re) hs1,
          mellin_primePowerCountingPow_sub_neg hk0 hk1 hs1]
        calc (c : ℂ) * s * ((s - (α : ℂ))⁻¹ - ((s - (α : ℂ))⁻¹ -
              (c : ℂ) * ((logZetaSeries (s - (k : ℂ)) -
                logZetaSeries (s / ((k + 1 : ℝ) : ℂ))) / s)))
            = ((c : ℂ) * (c : ℂ)) * (s * ((logZetaSeries (s - (k : ℂ)) -
                logZetaSeries (s / ((k + 1 : ℝ) : ℂ))) / s)) := by ring
          _ = logZetaSeries (s - (k : ℂ)) - logZetaSeries (s / ((k + 1 : ℝ) : ℂ)) := by
              rw [hc2, one_mul, mul_div_cancel₀ _ hs0]
      have hsub_gt1 : 1 < (s - (k : ℂ)).re := by simp; linarith
      have hdiv_gt1 : 1 < (s / ((k + 1 : ℝ) : ℂ)).re := by
        rw [Complex.div_ofReal_re, lt_div_iff₀ hk_pos]; linarith
      rw [hR_val, Complex.exp_sub, exp_logZetaSeries hsub_gt1, exp_logZetaSeries hdiv_gt1]
      exact div_mul_cancel₀ _ (riemannZeta_ne_zero_of_one_le_re hdiv_gt1.le)
    have h_at_s₀ : Complex.exp (R_ext s₀) * riemannZeta (s₀ / ((k + 1 : ℝ) : ℂ)) =
        riemannZeta (s₀ - (k : ℂ)) := heq_Q hs₀_mem
    have hs₀_div : s₀ / ((k + 1 : ℝ) : ℂ) = ρ := mul_div_cancel_left₀ ρ hk_ne
    rw [hs₀_div, hρ_ζ, mul_zero] at h_at_s₀
    have hs₀_sub_re : zetaZeroSupRe < (s₀ - (k : ℂ)).re := by
      have : α < s₀.re := hs₀_mem.1
      simp only [sub_re, ofReal_re]; linarith
    have hs₀_sub_pos : 0 < (s₀ - (k : ℂ)).re := by linarith
    by_cases hs₀_sub_lt1 : (s₀ - (k : ℂ)).re < 1
    · exact not_le_of_gt hs₀_sub_re
        (quasiRiemannHypothesis_zetaZeroSupRe (s₀ - (k : ℂ))
          hs₀_sub_pos hs₀_sub_lt1 h_at_s₀.symm)
    · push Not at hs₀_sub_lt1
      exact riemannZeta_ne_zero_of_one_le_re hs₀_sub_lt1 h_at_s₀.symm
  have hom_g : IsOmegaPlusMinus g (fun x : ℝ ↦ x ^ α) := by
    refine (isOmegaPlusMinus_iff_of_nonneg
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_nonneg hx _)).mpr
      ⟨1, zero_lt_one, ?_, ?_⟩
    · by_contra hnot; rw [Filter.not_frequently] at hnot
      exact h_one_side 1 (Or.inl rfl) (hnot.mono fun t ht ↦ by linarith [not_lt.mp ht])
    · by_contra hnot; rw [Filter.not_frequently] at hnot
      exact h_one_side (-1) (Or.inr rfl) (hnot.mono fun t ht ↦ by linarith [not_lt.mp ht])
  have ho1 : (fun x : ℝ ↦ primePowerCountingPow k x - piPow k x) =o[atTop]
      fun x : ℝ ↦ x ^ α := by
    have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ α := by
      simpa using isLittleO_log_rpow_rpow_atTop 1 hα_pos
    have hdiv_o : (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) / Real.log x) =o[atTop] fun x : ℝ ↦ x ^ α := by
      refine (IsBigO.of_bound 1 ?_).trans_isLittleO (isLittleO_rpow_atTop_of_lt hα_gt_khalf)
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1)
          ((Real.exp_one_lt_d9.le).trans (by norm_num at hx ⊢; linarith))
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)),
        Real.norm_of_nonneg (by positivity), one_mul]
      exact div_le_self (by positivity) hlog1
    exact (lemma1_part2 hk0).trans_isLittleO (hdiv_o.add hlog_o)
  have ho2 : (fun x : ℝ ↦ primePowerCountingPow 0 (x ^ (k + 1)) -
      (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ α := by
    have h0 := (lemma1_part2 (by norm_num : (-1 : ℝ) < 0)).trans
      (isBigO_rpow_half_div_log_add_log le_rfl)
    have hcomp : (fun x : ℝ ↦ primePowerCountingPow 0 (x ^ (k + 1)) -
        (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) =O[atTop]
        fun x : ℝ ↦ x ^ ((k + 1) / 2 : ℝ) := by
      refine ((h0.comp_tendsto (tendsto_rpow_atTop hk_pos)).congr' ?_ EventuallyEq.rfl).trans
        (IsBigO.of_bound 1 ?_)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp only [Function.comp_def]
        rw [piPow_zero_eq_primeCounting (Real.rpow_nonneg (by linarith) _)]
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp only [Function.comp_def]
        rw [← Real.rpow_mul (by linarith), Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), one_mul]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    exact hcomp.trans_isLittleO (isLittleO_rpow_atTop_of_lt hα_gt_half)
  have ho : (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) - g x) =o[atTop]
      fun x : ℝ ↦ x ^ α := by
    refine ((ho1.sub ho2).neg_left.congr' ?_ EventuallyEq.rfl)
    filter_upwards with x; dsimp only [g]; ring
  have hpos : ∀ᶠ x in atTop, (0 : ℝ) < x ^ α :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
  have hle_exp : (k + 1) * (zetaZeroSupRe - ε) ≤ α := by
    dsimp only [α]; nlinarith
  exact (hom_g.congr_of_isLittleO hpos ho).rpow_mono hle_exp

end

end Papers.arxiv_2209_12845
