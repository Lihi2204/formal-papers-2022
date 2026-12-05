module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Turán's Second Main Theorem for Power Sums (`arXiv:2202.07961`)

This module proves Turán's Second Main Theorem (`turan_second_main_theorem`) in a completely
self-contained, multiplicity-tolerant form via a single Cauchy contour integral on a radius
`r ∈ (K / (K + M), 1)` selected by logarithmic averaging. It serves as the common power-sum
engine for both Deuring–Heilbronn zero repulsion and Gallagher's log-free zero-density theorem
used in the unconditional proof of Theorem `th:prime_density` (Part 2) of `arXiv:2202.07961`.

## Main results

- `turan_second_main_theorem`: for `M ≥ 1`, `K : ℕ`, `z : Fin M → ℂ` with `‖z j‖ ≤ 1` and
  `∃ j₀, ‖z j₀‖ = 1`, and `b : Fin M → ℝ` with `∀ j, 1 ≤ b j`, there exists
  `k ∈ Finset.Icc (K + 1) (K + M)` such that
  `(M / (12 * exp 2 * (K + M))) ^ M ≤ ‖∑ j : Fin M, (b j : ℂ) * z j ^ k‖`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real Polynomial
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

/-! ### 1. Logarithmic averaging and good radius selection -/

/-- Elementary entropy inequality: `u log u + v log v ≥ (u + v) log((u + v) / 2)` for `u, v ≥ 0`. -/
private lemma mul_log_add_mul_log_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    (u + v) * Real.log ((u + v) / 2) ≤ u * Real.log u + v * Real.log v := by
  set m : ℝ := (u + v) / 2
  have hm_pos : 0 < m := half_pos huv
  have hterm : ∀ t : ℝ, 0 ≤ t → t - m ≤ t * Real.log t - t * Real.log m := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp; linarith
    · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht_pos hm_pos)
      rw [Real.log_div ht_pos.ne' hm_pos.ne', inv_div] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
      have heq : t * (1 - m / t) = t - m := by field_simp [ht_pos.ne']
      linarith
  have h1 := hterm u hu
  have h2 := hterm v hv
  have hsum : (u - m) + (v - m) = 0 := by dsimp only [m]; ring
  have hmul : u * Real.log m + v * Real.log m = (u + v) * Real.log m := by ring
  linarith

/-- Lower bound on `∫_a^b log |r - c| dr`: for every `a < b` and `c ∈ ℝ`,
`(b - a) * Real.log ((b - a) / (2 * Real.exp 1)) ≤ ∫ r in a..b, Real.log |r - c|`. -/
private lemma integral_log_abs_sub_ge {a b : ℝ} (hab : a < b) (c : ℝ) :
    IntervalIntegrable (fun r : ℝ => Real.log |r - c|) volume a b ∧
    (b - a) * Real.log ((b - a) / (2 * Real.exp 1)) ≤ ∫ r in a..b, Real.log |r - c| := by
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hint_shift : ∀ (d : ℝ), IntervalIntegrable (fun r : ℝ => Real.log |r - d|) volume a b := by
    intro d
    have h1 : IntervalIntegrable (fun u : ℝ => Real.log |u|) volume (a - d) (b - d) := by
      have hlog : IntervalIntegrable Real.log volume (a - d) (b - d) :=
        intervalIntegral.intervalIntegrable_log'
      refine hlog.congr_ae ?_
      filter_upwards with u
      exact (Real.log_abs u).symm
    have h2 := h1.comp_sub_right d
    simpa only [Function.comp_def, sub_add_cancel] using h2
  have hval : (∫ r in a..b, Real.log |r - c|) =
      ((b - c) * Real.log |b - c| - (b - c)) - ((a - c) * Real.log |a - c| - (a - c)) := by
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ => Real.log u) c (a :=
      a) (b := b)
    have hlog_abs : ∀ r : ℝ, Real.log |r - c| = Real.log (r - c) := fun r => Real.log_abs (r - c)
    simp_rw [hlog_abs]
    rw [hcomp, integral_log, ← Real.log_abs (b - c), ← Real.log_abs (a - c)]
    ring
  refine ⟨hint_shift c, ?_⟩
  rw [hval]
  have hlog_div : Real.log (L / (2 * Real.exp 1)) = Real.log (L / 2) - 1 := by
    rw [show L / (2 * Real.exp 1) = (L / 2) / Real.exp 1 by ring,
      Real.log_div (half_pos hL_pos).ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog_div]
  have hL_sub : (b - c) - (a - c) = L := by dsimp only [L]; ring
  by_cases hca : c ≤ a
  · have hu : 0 ≤ a - c := sub_nonneg.mpr hca
    have hv : 0 < b - c := by linarith
    have hmono : ∀ t : ℝ, 0 ≤ t → t * Real.log t - t ≤ (t + L) * Real.log (t + L) - (t + L) -
        (L * Real.log L - L) := by
      intro t ht
      have h1 : L * Real.log L ≤ (t + L) * Real.log (t + L) - t * Real.log t := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp
        · have hlog1 : Real.log L ≤ Real.log (t + L) := Real.log_le_log hL_pos (by linarith)
          have hlog2 : Real.log t ≤ Real.log (t + L) := Real.log_le_log ht_pos (by linarith)
          nlinarith
      linarith
    have h1 := hmono (a - c) hu
    have hbc : a - c + L = b - c := by dsimp only [L]; ring
    rw [hbc] at h1
    rw [abs_of_pos hv, abs_of_nonneg hu]
    have hlog_half : Real.log (L / 2) ≤ Real.log L :=
      Real.log_le_log (half_pos hL_pos) (by linarith)
    nlinarith
  · by_cases hbc : b ≤ c
    · have hu : 0 ≤ c - b := sub_nonneg.mpr hbc
      have hv : 0 < c - a := by linarith
      have h1 : L * Real.log L ≤ (c - a) * Real.log (c - a) - (c - b) * Real.log (c - b) := by
        rcases eq_or_lt_of_le hu with h0 | hu_pos
        · have hcb : c - b = 0 := h0.symm
          have hca' : c - a = L := by dsimp only [L]; linarith
          rw [hcb, hca']; simp
        · have hlog1 : Real.log L ≤ Real.log (c - a) :=
          Real.log_le_log hL_pos (by dsimp only [L]; linarith)
          have hlog2 : Real.log (c - b) ≤ Real.log (c - a) := Real.log_le_log hu_pos (by linarith)
          have heq : (c - a) = (c - b) + L := by dsimp only [L]; ring
          nlinarith
      rw [abs_of_nonpos (sub_nonpos.mpr hbc), abs_of_neg (by linarith : a - c < 0)]
      have hneg1 : -(b - c) = c - b := by ring
      have hneg2 : -(a - c) = c - a := by ring
      rw [hneg1, hneg2]
      have hlog_half : Real.log (L / 2) ≤ Real.log L :=
        Real.log_le_log (half_pos hL_pos) (by linarith)
      nlinarith
    · push Not at hca hbc
      have hu : 0 ≤ c - a := by linarith
      have hv : 0 ≤ b - c := by linarith
      have huv : (c - a) + (b - c) = L := by dsimp only [L]; ring
      have hent := mul_log_add_mul_log_ge hu hv (by linarith)
      rw [huv] at hent
      rw [abs_of_pos (by linarith : 0 < b - c), abs_of_neg (by linarith : a - c < 0)]
      have hneg : -(a - c) = c - a := by ring
      rw [hneg]
      linarith

/-- There exists a radius `r ∈ (K / (K + M), 1)` distinct from all `‖z j‖` such that
`∏ j, |r - ‖z j‖| ≥ (M / (3 * exp 1 * (K + M))) ^ M` and `(r⁻¹) ^ K ≤ exp M`. -/
private lemma exists_good_radius {M : ℕ} (hM : 0 < M) (K : ℕ) (z : Fin M → ℂ) :
    ∃ r : ℝ, (K : ℝ) / ((K : ℝ) + M) < r ∧ r < 1 ∧ (∀ j : Fin M, r ≠ ‖z j‖) ∧
      ((M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M))) ^ M ≤ ∏ j : Fin M, |r - ‖z j‖| ∧
      (r⁻¹) ^ K ≤ Real.exp (M : ℝ) := by
  set a : ℝ := (K : ℝ) / ((K : ℝ) + M)
  set L : ℝ := (M : ℝ) / ((K : ℝ) + M)
  have hKM_pos : (0 : ℝ) < (K : ℝ) + M := by positivity
  have hL_pos : 0 < L := div_pos (Nat.cast_pos.mpr hM) hKM_pos
  have ha_lt1 : a < 1 := by
    rw [div_lt_one hKM_pos]; linarith [Nat.cast_pos (α := ℝ).mpr hM]
  have hL_eq : 1 - a = L := by dsimp only [a, L]; field_simp [hKM_pos.ne']; ring
  have hsum_int_aux : ∀ s : Finset (Fin M),
      IntervalIntegrable (fun r : ℝ => ∑ j ∈ s, Real.log |r - ‖z j‖|) volume a 1 ∧
      (∫ r in a..1, ∑ j ∈ s, Real.log |r - ‖z j‖|) =
        ∑ j ∈ s, ∫ r in a..1, Real.log |r - ‖z j‖| := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | insert j s hj ih =>
        have hj_int := (integral_log_abs_sub_ge ha_lt1 ‖z j‖).1
        have hsum_eq : (fun r : ℝ => ∑ i ∈ insert j s, Real.log |r - ‖z i‖|) =
            fun r => Real.log |r - ‖z j‖| + ∑ i ∈ s, Real.log |r - ‖z i‖| := by
          funext r; exact Finset.sum_insert hj
        rw [hsum_eq]
        refine ⟨hj_int.add ih.1, ?_⟩
        rw [intervalIntegral.integral_add hj_int ih.1, ih.2, Finset.sum_insert hj]
  have hsum_int : IntervalIntegrable (fun r : ℝ => ∑ j : Fin M, Real.log |r - ‖z j‖|) volume a 1 :=
    (hsum_int_aux Finset.univ).1
  have hint_ge : L * ((M : ℝ) * Real.log (L / (2 * Real.exp 1))) ≤
      ∫ r in a..1, ∑ j : Fin M, Real.log |r - ‖z j‖| := by
    rw [(hsum_int_aux Finset.univ).2]
    calc L * ((M : ℝ) * Real.log (L / (2 * Real.exp 1)))
        = ∑ _j : Fin M, (1 - a) * Real.log ((1 - a) / (2 * Real.exp 1)) := by
            rw [hL_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin M, ∫ r in a..1, Real.log |r - ‖z j‖| :=
            Finset.sum_le_sum fun j _ => (integral_log_abs_sub_ge ha_lt1 ‖z j‖).2
  have hexists : ∃ r ∈ Set.Ioo a 1, (∀ j : Fin M, r ≠ ‖z j‖) ∧
      (M : ℝ) * Real.log (L / (3 * Real.exp 1)) ≤ ∑ j : Fin M, Real.log |r - ‖z j‖| := by
    by_contra hall
    push Not at hall
    let bad : Set ℝ := {a, 1} ∪ Set.range (fun j : Fin M => ‖z j‖)
    have hbad_meas : volume bad = 0 :=
      (Set.Finite.union ((Set.finite_singleton 1).insert a) (Set.finite_range _)).measure_zero _
    have hnot_bad : ∀ᵐ r ∂volume, r ∉ bad := by
      rw [ae_iff]; simpa using hbad_meas
    have hle := intervalIntegral.integral_mono_ae_restrict ha_lt1.le hsum_int
      intervalIntegrable_const
      (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hnot_bad] with r hr_nb hmem
        have ha_lt : a < r := lt_of_le_of_ne hmem.1 (fun h => hr_nb (Or.inl (by simp [h])))
        have hr1 : r < 1 := lt_of_le_of_ne hmem.2 (fun h => hr_nb (Or.inl (by simp [h])))
        have hr_ne : ∀ j : Fin M, r ≠ ‖z j‖ := fun j h => hr_nb (Or.inr ⟨j, h.symm⟩)
        exact (hall r ⟨ha_lt, hr1⟩ hr_ne).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, hL_eq] at hle
    have hlt_log : Real.log (L / (3 * Real.exp 1)) < Real.log (L / (2 * Real.exp 1)) :=
      Real.log_lt_log (by positivity)
        (div_lt_div_of_pos_left hL_pos (by positivity) (by nlinarith [Real.exp_pos 1]))
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hmul : L * ((M : ℝ) * Real.log (L / (3 * Real.exp 1))) <
        L * ((M : ℝ) * Real.log (L / (2 * Real.exp 1))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt_log hM_pos) hL_pos
    linarith
  obtain ⟨r, ⟨har, hr1⟩, hne, hlog_ge⟩ := hexists
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) har
  have hprod_ge : ((M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M))) ^ M ≤ ∏ j : Fin M, |r - ‖z j‖| := by
    have hL3 : L / (3 * Real.exp 1) = (M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M)) := by
      dsimp only [L]; field_simp [hKM_pos.ne']
    have hpos_j : ∀ j : Fin M, 0 < |r - ‖z j‖| := fun j => abs_pos.mpr (sub_ne_zero.mpr (hne j))
    have hlog_lhs : Real.log (((M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M))) ^ M) =
        (M : ℝ) * Real.log (L / (3 * Real.exp 1)) := by
      rw [Real.log_pow, hL3]
    have hlog_rhs : Real.log (∏ j : Fin M, |r - ‖z j‖|) = ∑ j : Fin M, Real.log |r - ‖z j‖| :=
      Real.log_prod fun j _ => (hpos_j j).ne'
    have hprod_pos : 0 < ∏ j : Fin M, |r - ‖z j‖| := Finset.prod_pos fun j _ => hpos_j j
    have hbase_pos : 0 < ((M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M))) ^ M := by positivity
    rw [← Real.exp_log hbase_pos, ← Real.exp_log hprod_pos]
    exact Real.exp_le_exp.mpr (by rw [hlog_lhs, hlog_rhs]; exact hlog_ge)
  have hrK_le : (r⁻¹) ^ K ≤ Real.exp (M : ℝ) := by
    cases K with
    | zero => simp
    | succ k' =>
        set K' : ℕ := k' + 1
        have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k')
        have ha_pos : 0 < a := div_pos hK'_pos hKM_pos
        have hr_inv : r⁻¹ ≤ 1 + (M : ℝ) / (K' : ℝ) := by
          calc r⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos har.le
            _ = ((K' : ℝ) + M) / K' := by dsimp only [a]; rw [inv_div]
            _ = 1 + (M : ℝ) / K' := by field_simp [hK'_pos.ne']
        calc (r⁻¹) ^ K' ≤ (1 + (M : ℝ) / K') ^ K' := pow_le_pow_left₀ (by positivity) hr_inv K'
          _ ≤ (Real.exp ((M : ℝ) / K')) ^ K' :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((M : ℝ) / K')]) K'
          _ = Real.exp ((K' : ℝ) * ((M : ℝ) / K')) := (Real.exp_nat_mul _ K').symm
          _ = Real.exp (M : ℝ) := by congr 1; field_simp [hK'_pos.ne']
  exact ⟨r, har, hr1, hne, hprod_ge, hrK_le⟩

/-! ### 2. Polynomial identities and coefficient-norm bounds -/

/-- For any finite set `S` and points `w : ι → ℂ`, `∏ j ∈ S, (1 - w j * u)` equals the reversed
polynomial `∑ i ∈ Finset.range (S.card +
  1), (∏ j ∈ S, (X - C (w j))).coeff i * u ^ (S.card - i)`. -/
private lemma prod_one_sub_mul_eq_sum_coeff {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (u : ℂ) :
    ∏ j ∈ S, (1 - w j * u) =
      ∑ i ∈ Finset.range (S.card + 1),
        (∏ j ∈ S, (Polynomial.X - Polynomial.C (w j))).coeff i * u ^ (S.card - i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih, Finset.prod_insert ha]
      set P : Polynomial ℂ := ∏ j ∈ s, (Polynomial.X - Polynomial.C (w j))
      have hdegP : P.natDegree = s.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp
      have hcoeff_gt : ∀ i, s.card < i → P.coeff i = 0 := fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hmul_coeff : ∀ i : ℕ, ((Polynomial.X - Polynomial.C (w a)) * P).coeff i =
          (if i = 0 then 0 else P.coeff (i - 1)) - w a * P.coeff i := by
        intro i
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases i with
        | zero => simp
        | succ k => simp
      simp_rw [hmul_coeff, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i ∈ Finset.range (s.card + 1 + 1),
            (if i = 0 then 0 else P.coeff (i - 1)) * u ^ (s.card + 1 - i) =
          ∑ i ∈ Finset.range (s.card + 1), P.coeff i * u ^ (s.card - i) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; omega
      have h2 : ∑ i ∈ Finset.range (s.card + 1 + 1),
            w a * P.coeff i * u ^ (s.card + 1 - i) =
          w a * u * ∑ i ∈ Finset.range (s.card + 1), P.coeff i * u ^ (s.card - i) := by
        rw [Finset.sum_range_succ, hcoeff_gt (s.card + 1) (by omega), mul_zero, zero_mul, add_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : u ^ (s.card + 1 - i) = u * u ^ (s.card - i) := by
          rw [show s.card + 1 - i = (s.card - i) + 1 by omega, pow_succ']
        rw [hpow]; ring
      rw [h1, h2]; ring

/-- Coefficient norm sum bound for a product of linear factors `∏ j ∈ S, (X - C (w j))` with
`‖w j‖ ≤ 1`: `∑ i ∈ range (S.card + 1), ‖P.coeff i‖ ≤ 2 ^ S.card`. -/
private lemma sum_norm_coeff_prod_X_sub_C_le {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (hw : ∀ j ∈ S, ‖w j‖ ≤ 1) :
    ∑ i ∈ Finset.range (S.card + 1), ‖(∏ j ∈ S, (Polynomial.X - Polynomial.C (w j))).coeff i‖ ≤
      (2 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      set P : Polynomial ℂ := ∏ j ∈ s, (Polynomial.X - Polynomial.C (w j))
      have hdegP : P.natDegree = s.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp
      have hcoeff_gt : ∀ i, s.card < i → P.coeff i = 0 := fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hstep : ∀ i : ℕ, ‖((Polynomial.X - Polynomial.C (w a)) * P).coeff i‖ ≤
          (if i = 0 then 0 else ‖P.coeff (i - 1)‖) + ‖P.coeff i‖ := by
        intro i
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have h1 := norm_sub_le ((Polynomial.X * P).coeff i) (w a * P.coeff i)
        have h2 : ‖w a‖ * ‖P.coeff i‖ ≤ ‖P.coeff i‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hw a (Finset.mem_insert_self a s))
        cases i with
        | zero => simp at h1 ⊢; linarith
        | succ k => simp at h1 ⊢; linarith
      calc ∑ i ∈ Finset.range (s.card + 1 + 1), ‖((Polynomial.X - Polynomial.C (w a)) * P).coeff i‖
          ≤ ∑ i ∈ Finset.range (s.card + 1 + 1),
              ((if i = 0 then 0 else ‖P.coeff (i - 1)‖) + ‖P.coeff i‖) :=
            Finset.sum_le_sum fun i _ => hstep i
        _ = (∑ i ∈ Finset.range (s.card + 1 + 1), if i = 0 then 0 else ‖P.coeff (i - 1)‖) +
            (∑ i ∈ Finset.range (s.card + 1 + 1), ‖P.coeff i‖) := Finset.sum_add_distrib
        _ = (∑ i ∈ Finset.range (s.card + 1), ‖P.coeff i‖) +
            (∑ i ∈ Finset.range (s.card + 1), ‖P.coeff i‖) := by
            congr 1
            · rw [Finset.sum_range_succ']; simp
            · rw [Finset.sum_range_succ, hcoeff_gt (s.card + 1) (by omega), norm_zero, add_zero]
        _ ≤ (2 : ℝ) ^ s.card + (2 : ℝ) ^ s.card := by
            have hih := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
            linarith
        _ = (2 : ℝ) ^ (s.card + 1) := by rw [pow_succ]; ring

/-- Telescoping bivariate polynomial identity: for `c : ℕ → ℂ` and `m : ℕ`,
`(1 - z * u) * ∑ ℓ ∈ range m, z^ℓ * ∑ i ∈ Icc (ℓ + 1) m, c i * u^(m - i + ℓ)`
`= (∑ i ∈ range (m + 1), c i * u^(m - i)) - u^m * (∑ i ∈ range (m + 1), c i * z^i)`. -/
private lemma one_sub_mul_bivar_eq (c : ℕ → ℂ) (m : ℕ) (u z : ℂ) :
    (1 - z * u) *
        (∑ ℓ ∈ Finset.range m, z ^ ℓ * ∑ i ∈ Finset.Icc (ℓ + 1) m, c i * u ^ (m - i + ℓ)) =
      (∑ i ∈ Finset.range (m + 1), c i * u ^ (m - i)) -
        u ^ m * (∑ i ∈ Finset.range (m + 1), c i * z ^ i) := by
  -- Rewrite the double sum as a sum over `i ∈ range (m + 1)` and `ℓ ∈ range i`.
  have hswap : ∀ f : ℕ → ℕ → ℂ,
      (∑ ℓ ∈ Finset.range m, ∑ i ∈ Finset.Icc (ℓ + 1) m, f ℓ i) =
      ∑ i ∈ Finset.range (m + 1), ∑ ℓ ∈ Finset.range i, f ℓ i := by
    intro f
    have hL : ∑ ℓ ∈ Finset.range m, ∑ i ∈ Finset.Icc (ℓ + 1) m, f ℓ i =
        ∑ ℓ ∈ Finset.range m, ∑ i ∈ Finset.range (m + 1), if ℓ < i then f ℓ i else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    have hR : ∑ i ∈ Finset.range (m + 1), ∑ ℓ ∈ Finset.range i, f ℓ i =
        ∑ i ∈ Finset.range (m + 1), ∑ ℓ ∈ Finset.range m, if ℓ < i then f ℓ i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hL, hR, Finset.sum_comm]
  have h1 : (1 - z * u) *
      (∑ ℓ ∈ Finset.range m, z ^ ℓ * ∑ i ∈ Finset.Icc (ℓ + 1) m, c i * u ^ (m - i + ℓ)) =
      ∑ ℓ ∈ Finset.range m, ∑ i ∈ Finset.Icc (ℓ + 1) m,
        (c i * (z ^ ℓ * u ^ (m - i + ℓ)) - c i * (z ^ (ℓ + 1) * u ^ (m - i + (ℓ + 1)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ z ℓ, show m - i + (ℓ + 1) = (m - i + ℓ) + 1 by omega, pow_succ u (m - i + ℓ)]
    ring
  rw [h1, hswap]
  have htel : ∀ i ∈ Finset.range (m + 1),
      (∑ ℓ ∈ Finset.range i,
        (c i * (z ^ ℓ * u ^ (m - i + ℓ)) - c i * (z ^ (ℓ + 1) * u ^ (m - i + (ℓ + 1))))) =
      c i * u ^ (m - i) - u ^ m * (c i * z ^ i) := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have ht := Finset.sum_range_sub' (fun ℓ => c i * (z ^ ℓ * u ^ (m - i + ℓ))) i
    simp only [pow_zero, one_mul, add_zero, show m - i + i = m by omega] at ht
    rw [ht]; ring
  rw [Finset.sum_congr rfl htel, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-! ### 3. Turán's Second Main Theorem -/

/-- **Turán's Second Main Theorem for power sums**: for every `M ≥ 1`, `K : ℕ`, complex numbers
`z : Fin M → ℂ` with `∀ j, ‖z j‖ ≤ 1` and `∃ j₀, ‖z j₀‖ = 1`, and real weights `b : Fin M → ℝ`
with `∀ j, 1 ≤ b j`, there exists an exponent `k ∈ Finset.Icc (K + 1) (K + M)` satisfying
`(M / (12 * exp 2 * (K + M))) ^ M ≤ ‖∑ j : Fin M, (b j : ℂ) * z j ^ k‖`. -/
theorem turan_second_main_theorem {M : ℕ} (hM : 0 < M) (K : ℕ)
    (z : Fin M → ℂ) (b : Fin M → ℝ) (hz_le : ∀ j, ‖z j‖ ≤ 1) (hz0 : ∃ j₀, ‖z j₀‖ = 1)
    (hb : ∀ j, 1 ≤ b j) :
    ∃ k ∈ Finset.Icc (K + 1) (K + M),
      ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M ≤
        ‖∑ j : Fin M, (b j : ℂ) * z j ^ k‖ := by
  classical
  obtain ⟨r, har, hr1, hr_ne, hprod_ge, hrK_le⟩ := exists_good_radius hM K z
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) har
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hrinv_ge1 : (1 : ℝ) ≤ r⁻¹ := one_le_inv₀ hr_pos |>.mpr hr1.le
  set S_gt : Finset (Fin M) := Finset.univ.filter (fun j => r < ‖z j‖)
  set S_lt : Finset (Fin M) := Finset.univ.filter (fun j => ¬ r < ‖z j‖)
  set m : ℕ := S_gt.card
  obtain ⟨j₀, hj₀⟩ := hz0
  have hj₀_mem : j₀ ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by rw [hj₀]; exact hr1⟩
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨j₀, hj₀_mem⟩
  have hm_le_M : m ≤ M := by simpa [Fintype.card_fin] using Finset.card_le_univ S_gt
  have hSlt_card : S_lt.card = M - m := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun j => r < ‖z j‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    change m + S_lt.card = M at hadd
    omega
  set Pm : Polynomial ℂ := ∏ j ∈ S_gt, (Polynomial.X - Polynomial.C (z j))
  set Qm : Polynomial ℂ := ∏ j ∈ S_lt, (Polynomial.X - Polynomial.C (z j))
  let Ptilde : ℂ → ℂ := fun u => ∏ j ∈ S_gt, (1 - z j * u)
  let Qtilde : ℂ → ℂ := fun u => ∏ j ∈ S_lt, (1 - z j * u)
  have hPm_deg : Pm.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp [m]
  have hQm_deg : Qm.natDegree = M - m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp [hSlt_card]
  have hQtilde_ne_ball : ∀ u ∈ Metric.closedBall (0 : ℂ) r⁻¹, Qtilde u ≠ 0 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : ‖z j‖ < r := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hj).2) (hr_ne j).symm
    have hmul : ‖z j * u‖ < 1 := by
      rw [norm_mul]
      calc ‖z j‖ * ‖u‖ ≤ ‖z j‖ * r⁻¹ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < r * r⁻¹ := mul_lt_mul_of_pos_right hlt hrinv_pos
        _ = 1 := mul_inv_cancel₀ hr_pos.ne'
    intro h0
    have h1 : z j * u = 1 := by linear_combination -h0
    rw [h1, norm_one] at hmul
    exact lt_irrefl 1 hmul
  have hPtilde_ne_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) r⁻¹, Ptilde u ≠ 0 := by
    intro u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hgt : r < ‖z j‖ := (Finset.mem_filter.mp hj).2
    have hmul : 1 < ‖z j * u‖ := by
      rw [norm_mul, hu]
      calc (1 : ℝ) = r * r⁻¹ := (mul_inv_cancel₀ hr_pos.ne').symm
        _ < ‖z j‖ * r⁻¹ := mul_lt_mul_of_pos_right hgt hrinv_pos
    intro h0
    have h1 : z j * u = 1 := by linear_combination -h0
    rw [h1, norm_one] at hmul
    exact lt_irrefl 1 hmul
  let Hcoeff : ℕ → ℂ → ℂ := fun ℓ u =>
    ∑ i ∈ Finset.Icc (ℓ + 1) m, Pm.coeff i * u ^ (m - i + ℓ)
  let aCoeff : ℕ → ℂ := fun ℓ =>
    -((2 * Real.pi * I : ℂ)⁻¹) *
      ∮ u in C(0, r⁻¹), u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u)
  let A : ℂ → ℂ := fun w => ∑ ℓ ∈ Finset.range m, aCoeff ℓ * w ^ ℓ
  let R : ℂ → ℂ := fun w => w ^ (K + 1) * Qm.eval w * A w
  -- Evaluate `R (z j)` for every `j : Fin M`: `1` on `S_gt`, `0` on `S_lt`.
  have hR_eval : ∀ j : Fin M, R (z j) = if j ∈ S_gt then 1 else 0 := by
    intro j
    by_cases hj : j ∈ S_gt
    · simp only [hj, ↓reduceIte]
      have hzj_gt : r < ‖z j‖ := (Finset.mem_filter.mp hj).2
      have hzj_ne : z j ≠ 0 := norm_pos_iff.mp (lt_trans hr_pos hzj_gt)
      have hPm_zero : Pm.eval (z j) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hj (by simp)
      have hPm_sum : Pm.eval (z j) = ∑ i ∈ Finset.range (m + 1), Pm.coeff i * (z j) ^ i := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPm_deg.le)]
      have hH_id : ∀ u : ℂ, (1 - z j * u) * (∑ ℓ ∈ Finset.range m, (z j) ^ ℓ * Hcoeff ℓ u) =
          Ptilde u := by
        intro u
        have h := one_sub_mul_bivar_eq (fun i => Pm.coeff i) m u (z j)
        rw [← prod_one_sub_mul_eq_sum_coeff S_gt z u, ← hPm_sum, hPm_zero, mul_zero, sub_zero] at h
        exact h
      have hint_term : ∀ ℓ ∈ Finset.range m,
          CircleIntegrable
            (fun u => (z j) ^ ℓ * (u ^ (K +
              M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u))) 0 r⁻¹ := by
        intro ℓ _
        refine ContinuousOn.circleIntegrable hrinv_pos.le ?_
        intro u hu
        have hu_sp : u ∈ Metric.sphere (0 : ℂ) r⁻¹ := by
          simpa [abs_of_pos hrinv_pos] using hu
        have hu_ball : u ∈ Metric.closedBall (0 : ℂ) r⁻¹ := Metric.sphere_subset_closedBall hu_sp
        have hQne := hQtilde_ne_ball u hu_ball
        have hPne := hPtilde_ne_sphere u hu_sp
        have hcont_H : ContinuousAt (Hcoeff ℓ) u := by
          dsimp only [Hcoeff]; fun_prop
        have hcont_Q : ContinuousAt Qtilde u := by dsimp only [Qtilde]; fun_prop
        have hcont_P : ContinuousAt Ptilde u := by dsimp only [Ptilde]; fun_prop
        exact (continuousAt_const.mul (((continuousAt_id.pow _).mul hcont_H).div
          (hcont_Q.mul hcont_P) (mul_ne_zero hQne hPne))).continuousWithinAt
      have hA_eq : A (z j) = (z j)⁻¹ *
          ((2 * Real.pi * I : ℂ)⁻¹ *
            ∮ u in C(0, r⁻¹), (u - (z j)⁻¹)⁻¹ • (u ^ (K + M - m) / Qtilde u)) := by
        dsimp only [A, aCoeff]
        have h1 : ∑ ℓ ∈ Finset.range m,
            (-((2 * Real.pi * I : ℂ)⁻¹) *
              ∮ u in C(0, r⁻¹), u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u)) * (z j) ^ ℓ =
            -((2 * Real.pi * I : ℂ)⁻¹) *
              ∑ ℓ ∈ Finset.range m,
                ∮ u in C(0, r⁻¹),
                  (z j) ^ ℓ * (u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [circleIntegral.integral_const_mul]; ring
        rw [h1, ← circleIntegral.integral_fun_sum hint_term]
        have hcongr : ∀ u ∈ Metric.sphere (0 : ℂ) r⁻¹,
            (∑ ℓ ∈ Finset.range m,
              (z j) ^ ℓ * (u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u))) =
            -(z j)⁻¹ * ((u - (z j)⁻¹)⁻¹ • (u ^ (K + M - m) / Qtilde u)) := by
          intro u hu
          have hPne := hPtilde_ne_sphere u hu
          have hQne := hQtilde_ne_ball u (Metric.sphere_subset_closedBall hu)
          have h1zu_ne : 1 - z j * u ≠ 0 := by
            intro h0; exact hPne (by rw [← hH_id u, h0, zero_mul])
          have hsum_eq : ∑ ℓ ∈ Finset.range m,
                (z j) ^ ℓ * (u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u)) =
              u ^ (K + M - m) * (∑ ℓ ∈ Finset.range m, (z j) ^ ℓ * Hcoeff ℓ u) /
                (Qtilde u * Ptilde u) := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun ℓ _ => by ring
          rw [hsum_eq]
          have hH_val : (∑ ℓ ∈ Finset.range m, (z j) ^ ℓ * Hcoeff ℓ u) =
              Ptilde u / (1 - z j * u) := eq_div_of_mul_eq h1zu_ne (by rw [mul_comm]; exact hH_id u)
          have hsub_eq : -(z j)⁻¹ * (u - (z j)⁻¹)⁻¹ = (1 - z j * u)⁻¹ := by
            have hmul : -(z j) * (u - (z j)⁻¹) = 1 - z j * u := by
              field_simp [hzj_ne]; ring
            rw [← hmul, mul_inv, neg_inv]
          rw [hH_val, smul_eq_mul, ← mul_assoc, hsub_eq]
          field_simp [hPne, hQne, h1zu_ne]
        rw [circleIntegral.integral_congr hrinv_pos.le hcongr, circleIntegral.integral_const_mul]
        ring
      have hdiff_f : DifferentiableOn ℂ (fun u : ℂ => u ^ (K + M - m) / Qtilde u)
          (Metric.closedBall 0 r⁻¹) := by
        intro u hu
        have hQne := hQtilde_ne_ball u hu
        have hQdiff : DifferentiableAt ℂ Qtilde u := by
          dsimp only [Qtilde]; fun_prop
        exact ((differentiableAt_id.pow _).div hQdiff hQne).differentiableWithinAt
      have hzinv_ball : (z j)⁻¹ ∈ Metric.ball (0 : ℂ) r⁻¹ := by
        rw [Metric.mem_ball, dist_zero_right, norm_inv]
        exact inv_strictAnti₀ hr_pos hzj_gt
      have hcauchy := hdiff_f.circleIntegral_sub_inv_smul hzinv_ball
      have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      dsimp only [R]
      rw [hA_eq, hcauchy, smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne]
      have hQtilde_eval : Qtilde (z j)⁻¹ = ((z j)⁻¹) ^ (M - m) * Qm.eval (z j) := by
        dsimp only [Qtilde]
        rw [Polynomial.eval_prod, ← hSlt_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hzj_ne]
      have hQm_ne : Qm.eval (z j) ≠ 0 := by
        intro h0
        have hQ0 : Qtilde (z j)⁻¹ = 0 := by rw [hQtilde_eval, h0, mul_zero]
        exact hQtilde_ne_ball (z j)⁻¹ (Metric.ball_subset_closedBall hzinv_ball) hQ0
      rw [hQtilde_eval]
      have hexp : ((z j)⁻¹) ^ (K + M - m) = ((z j)⁻¹) ^ K * ((z j)⁻¹) ^ (M - m) := by
        rw [← pow_add, show K + (M - m) = K + M - m by omega]
      rw [hexp]
      have hpow_ne : ((z j)⁻¹) ^ (M - m) ≠ 0 := pow_ne_zero _ (inv_ne_zero hzj_ne)
      field_simp [hzj_ne, hQm_ne, hpow_ne]
      rw [one_div, inv_pow, pow_succ, mul_assoc, mul_comm (z j), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hzj_ne), one_mul]
    · simp only [hj, ↓reduceIte]
      have hj_lt : j ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
      have hQm0 : Qm.eval (z j) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hj_lt (by simp)
      simp [R, hQm0]
  -- Bound each `‖aCoeff ℓ‖` on the circle `‖u‖ = r⁻¹`.
  have ha_bound : ∀ ℓ ∈ Finset.range m,
      ‖aCoeff ℓ‖ ≤ (2 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖| := by
    intro ℓ hℓ
    have hℓ_lt : ℓ < m := Finset.mem_range.mp hℓ
    have hprod_pos : 0 < ∏ j : Fin M, |r - ‖z j‖| :=
      Finset.prod_pos fun j _ => abs_pos.mpr (sub_ne_zero.mpr (hr_ne j))
    have hnorm_on : ∀ u ∈ Metric.sphere (0 : ℂ) r⁻¹,
        ‖u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u)‖ ≤
          (2 : ℝ) ^ m * (r⁻¹) ^ K * r / ∏ j : Fin M, |r - ‖z j‖| := by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      have hH_le : ‖Hcoeff ℓ u‖ ≤ (2 : ℝ) ^ m * (r⁻¹) ^ (m - 1) := by
        dsimp only [Hcoeff]
        calc ‖∑ i ∈ Finset.Icc (ℓ + 1) m, Pm.coeff i * u ^ (m - i + ℓ)‖
            ≤ ∑ i ∈ Finset.Icc (ℓ + 1) m, ‖Pm.coeff i * u ^ (m - i + ℓ)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.Icc (ℓ + 1) m, ‖Pm.coeff i‖ * (r⁻¹) ^ (m - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_mul, norm_pow, hu]
              have hi' := Finset.mem_Icc.mp hi
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hrinv_ge1 (by omega)) (norm_nonneg _)
          _ = (∑ i ∈ Finset.Icc (ℓ + 1) m, ‖Pm.coeff i‖) * (r⁻¹) ^ (m - 1) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i ∈ Finset.range (m + 1), ‖Pm.coeff i‖) * (r⁻¹) ^ (m - 1) := by
              refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
                fun _ _ _ => norm_nonneg _) (by positivity)
              intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
          _ ≤ (2 : ℝ) ^ m * (r⁻¹) ^ (m - 1) :=
              mul_le_mul_of_nonneg_right
                (sum_norm_coeff_prod_X_sub_C_le S_gt z (fun j _ => hz_le j)) (by positivity)
      have hQP_ge : (r⁻¹) ^ M * ∏ j : Fin M, |r - ‖z j‖| ≤ ‖Qtilde u * Ptilde u‖ := by
        have hprod_all : Qtilde u * Ptilde u = ∏ j : Fin M, (1 - z j * u) := by
          dsimp only [Qtilde, Ptilde]
          rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
        rw [hprod_all, norm_prod]
        have hfac : ∀ j : Fin M, r⁻¹ * |r - ‖z j‖| ≤ ‖1 - z j * u‖ := fun j => by
          have h1 : |1 - ‖z j * u‖| ≤ ‖1 - z j * u‖ := by
            simpa [norm_one] using abs_norm_sub_norm_le (1 : ℂ) (z j * u)
          have h2 : |1 - ‖z j * u‖| = r⁻¹ * |r - ‖z j‖| := by
            calc |1 - ‖z j * u‖| = |r⁻¹ * (r - ‖z j‖)| := by
                  rw [norm_mul, hu]; congr 1; field_simp [hr_pos.ne']
              _ = r⁻¹ * |r - ‖z j‖| := by rw [abs_mul, abs_of_pos hrinv_pos]
          linarith
        calc (r⁻¹) ^ M * ∏ j : Fin M, |r - ‖z j‖|
            = ∏ j : Fin M, (r⁻¹ * |r - ‖z j‖|) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin M, ‖1 - z j * u‖ :=
              Finset.prod_le_prod₀ (fun j _ => mul_nonneg hrinv_pos.le (abs_nonneg _))
                (fun j _ => hfac j)
      rw [norm_div, norm_mul, norm_pow, hu]
      have hnum : (r⁻¹) ^ (K + M - m) * ‖Hcoeff ℓ u‖ ≤
          (2 : ℝ) ^ m * (r⁻¹) ^ (K + M - 1) := by
        calc (r⁻¹) ^ (K + M - m) * ‖Hcoeff ℓ u‖
            ≤ (r⁻¹) ^ (K + M - m) * ((2 : ℝ) ^ m * (r⁻¹) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
          _ = (2 : ℝ) ^ m * ((r⁻¹) ^ (K + M - m) * (r⁻¹) ^ (m - 1)) := by ring
          _ = (2 : ℝ) ^ m * (r⁻¹) ^ (K + M - 1) := by
              rw [← pow_add, show K + M - m + (m - 1) = K + M - 1 by omega]
      calc (r⁻¹) ^ (K + M - m) * ‖Hcoeff ℓ u‖ / ‖Qtilde u * Ptilde u‖
          ≤ ((2 : ℝ) ^ m * (r⁻¹) ^ (K + M - 1)) / ((r⁻¹) ^ M * ∏ j : Fin M, |r - ‖z j‖|) :=
            div_le_div₀ (by positivity) hnum (by positivity) hQP_ge
        _ = (2 : ℝ) ^ m * (r⁻¹) ^ K * r / ∏ j : Fin M, |r - ‖z j‖| := by
            have hpow : (r⁻¹) ^ (K + M - 1) = (r⁻¹) ^ K * (r⁻¹) ^ M * r := by
              have h1 : (r⁻¹) ^ M = (r⁻¹) ^ (M - 1) * r⁻¹ := by
                rw [← pow_succ, Nat.sub_add_cancel hM]
              rw [h1, mul_assoc, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one, ← pow_add,
                show K + (M - 1) = K + M - 1 by omega]
            rw [hpow]
            field_simp [hrinv_pos.ne', hr_pos.ne', hprod_pos.ne']
    dsimp only [aCoeff]
    rw [norm_mul, norm_neg, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hci := circleIntegral.norm_integral_le_of_norm_le_const hrinv_pos.le
      (C := (2 : ℝ) ^ m * (r⁻¹) ^ K * r / ∏ j : Fin M, |r - ‖z j‖|)
      hnorm_on
    calc (2 * Real.pi)⁻¹ * ‖∮ u in C(0, r⁻¹),
            u ^ (K + M - m) * Hcoeff ℓ u / (Qtilde u * Ptilde u)‖
        ≤ (2 * Real.pi)⁻¹ *
            (2 * Real.pi * r⁻¹ * ((2 : ℝ) ^ m * (r⁻¹) ^ K * r / ∏ j : Fin M, |r - ‖z j‖|)) :=
          mul_le_mul_of_nonneg_left hci (by positivity)
      _ = (2 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖| := by
          field_simp [Real.pi_ne_zero, hr_pos.ne', hprod_pos.ne']
  -- Express `∑_{j ∈ S_gt} b j` as a linear combination of `∑_j b_j z_j^k` for `k ∈ [K+1, K+M]`.
  let S_pow : ℕ → ℂ := fun k => ∑ j : Fin M, (b j : ℂ) * z j ^ k
  have hnonempty : (Finset.Icc (K + 1) (K + M)).Nonempty :=
    ⟨K + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k_max, hk_mem, hk_max⟩ :=
    Finset.exists_max_image (Finset.Icc (K + 1) (K + M)) (fun k => ‖S_pow k‖) hnonempty
  refine ⟨k_max, hk_mem, ?_⟩
  have hsum_R : ((∑ j ∈ S_gt, b j : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.range m, ∑ p ∈ Finset.range (M - m + 1),
        aCoeff ℓ * Qm.coeff p * S_pow (K + 1 + ℓ + p) := by
    have h1 : ((∑ j ∈ S_gt, b j : ℝ) : ℂ) = ∑ j : Fin M, (b j : ℂ) * R (z j) := by
      push_cast
      have hr : ∑ j : Fin M, (b j : ℂ) * R (z j) =
          ∑ j ∈ Finset.univ, if j ∈ S_gt then (b j : ℂ) else 0 :=
        Finset.sum_congr rfl fun j _ => by rw [hR_eval j]; split_ifs <;> simp
      rw [hr, ← Finset.sum_filter]
      congr 1; ext j; simp
    rw [h1]
    have h2 : ∀ j : Fin M, (b j : ℂ) * R (z j) =
        ∑ ℓ ∈ Finset.range m, ∑ p ∈ Finset.range (M - m + 1),
          aCoeff ℓ * Qm.coeff p * ((b j : ℂ) * z j ^ (K + 1 + ℓ + p)) := by
      intro j
      dsimp only [R, A]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQm_deg.le), Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pow_add, pow_add]
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
  have hsum_b_ge1 : (1 : ℝ) ≤ ∑ j ∈ S_gt, b j :=
    (hb j₀).trans (Finset.single_le_sum (fun j _ => by linarith [hb j]) hj₀_mem)
  have hnorm_ge : (1 : ℝ) ≤
      (∑ ℓ ∈ Finset.range m, ‖aCoeff ℓ‖) * (∑ p ∈ Finset.range (M - m + 1), ‖Qm.coeff p‖) *
        ‖S_pow k_max‖ := by
    have hnorm_eq : ‖((∑ j ∈ S_gt, b j : ℝ) : ℂ)‖ = ∑ j ∈ S_gt, b j := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    calc (1 : ℝ) ≤ ∑ j ∈ S_gt, b j := hsum_b_ge1
      _ = ‖∑ ℓ ∈ Finset.range m, ∑ p ∈ Finset.range (M - m + 1),
            aCoeff ℓ * Qm.coeff p * S_pow (K + 1 + ℓ + p)‖ := by rw [← hsum_R, hnorm_eq]
      _ ≤ ∑ ℓ ∈ Finset.range m, ∑ p ∈ Finset.range (M - m + 1),
            ‖aCoeff ℓ * Qm.coeff p * S_pow (K + 1 + ℓ + p)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ ℓ ∈ Finset.range m, ∑ p ∈ Finset.range (M - m + 1),
            ‖aCoeff ℓ‖ * ‖Qm.coeff p‖ * ‖S_pow k_max‖ := by
          refine Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul, norm_mul]
          have hℓ' : ℓ < m := Finset.mem_range.mp hℓ
          have hp' : p ≤ M - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          exact mul_le_mul_of_nonneg_left
            (hk_max (K + 1 + ℓ + p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (by positivity)
      _ = (∑ ℓ ∈ Finset.range m, ‖aCoeff ℓ‖) * (∑ p ∈ Finset.range (M - m + 1), ‖Qm.coeff p‖) *
            ‖S_pow k_max‖ := by
          symm
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  -- Combine coefficient bounds.
  have hprod_pos : 0 < ∏ j : Fin M, |r - ‖z j‖| :=
    Finset.prod_pos fun j _ => abs_pos.mpr (sub_ne_zero.mpr (hr_ne j))
  have hsum_a_le : ∑ ℓ ∈ Finset.range m, ‖aCoeff ℓ‖ ≤
      (4 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖| := by
    have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    calc ∑ ℓ ∈ Finset.range m, ‖aCoeff ℓ‖
        ≤ ∑ _ℓ ∈ Finset.range m, (2 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖| :=
          Finset.sum_le_sum ha_bound
      _ = (m : ℝ) * ((2 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖|) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖|) :=
          mul_le_mul_of_nonneg_right hm_le_2m (by positivity)
      _ = (4 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖| := by
          rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m by
            rw [← mul_pow]; norm_num]
          ring
  have hsum_q_le : ∑ p ∈ Finset.range (M - m + 1), ‖Qm.coeff p‖ ≤ (4 : ℝ) ^ (M - m) := by
    have h1 := sum_norm_coeff_prod_X_sub_C_le S_lt z (fun j _ => hz_le j)
    rw [hSlt_card] at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have htotal_le : (∑ ℓ ∈ Finset.range m, ‖aCoeff ℓ‖) *
        (∑ p ∈ Finset.range (M - m + 1), ‖Qm.coeff p‖) ≤
      (12 * Real.exp 2 * ((K : ℝ) + M) / M) ^ M := by
    have h4M : (4 : ℝ) ^ m * (4 : ℝ) ^ (M - m) = (4 : ℝ) ^ M := by
      rw [← pow_add, Nat.add_sub_of_le hm_le_M]
    have hexp_M : Real.exp (M : ℝ) = (Real.exp 1) ^ M := by
      rw [← Real.exp_nat_mul, mul_one]
    have hbase_pos : 0 < (M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M)) := by positivity
    calc (∑ ℓ ∈ Finset.range m, ‖aCoeff ℓ‖) * (∑ p ∈ Finset.range (M - m + 1), ‖Qm.coeff p‖)
        ≤ ((4 : ℝ) ^ m * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖|) * (4 : ℝ) ^ (M - m) :=
          mul_le_mul hsum_a_le hsum_q_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (by positivity)
      _ = (4 : ℝ) ^ M * (r⁻¹) ^ K / ∏ j : Fin M, |r - ‖z j‖| := by
          rw [← h4M]; ring
      _ ≤ (4 : ℝ) ^ M * Real.exp (M : ℝ) /
            ((M : ℝ) / (3 * Real.exp 1 * ((K : ℝ) + M))) ^ M :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrK_le (by positivity))
            (by positivity) hprod_ge
      _ = (12 * Real.exp 2 * ((K : ℝ) + M) / M) ^ M := by
          rw [hexp_M, ← mul_pow, ← div_pow]
          congr 1
          have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          rw [hexp2]
          field_simp [(Nat.cast_pos.mpr hM).ne', (Real.exp_pos 1).ne']
          ring
  have h1_le : (1 : ℝ) ≤ (12 * Real.exp 2 * ((K : ℝ) + M) / M) ^ M * ‖S_pow k_max‖ :=
    hnorm_ge.trans (mul_le_mul_of_nonneg_right htotal_le (norm_nonneg _))
  have hinv_eq : ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M =
      ((12 * Real.exp 2 * ((K : ℝ) + M) / M) ^ M)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv_eq]
  exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1_le

end Papers.arxiv_2202_07961

end
