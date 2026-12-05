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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2202_07961.LandauPage

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2202_07961.PrimeDensityGRH

/-!
# Derivative and Prime-Sum Bounds for Linnik's Method (`arXiv:2202.07961`)

This module provides reusable `L`-series derivative identities, integral and Turán weight
estimates, non-prime power tail bounds, and dyadic quadratic prime-sum bounds used in both
Deuring–Heilbronn zero repulsion (`LinnikDeuringHeilbronn.lean`) and log-free zero density
(`LinnikDensity.lean`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex Filter Topology MeasureTheory ArithmeticFunction
open scoped BigOperators Real

namespace Papers.arxiv_2202_07961

/-! ### 1. Elementary `L`-series derivatives, integrals, and Turán monotonicity -/

/-- Explicit formula for the `k`-fold iterate of `LSeries.logMul`. -/
lemma logMul_iterate_apply (f : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] f) n = (Complex.log (n : ℂ)) ^ k * f n := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih, LSeries.logMul, pow_succ']
      ring

/-- Any sequence `f : ℕ → ℂ` bounded by `C * Λ n` has `LSeries.abscissaOfAbsConv f ≤ 1`. -/
lemma abscissaOfAbsConv_le_one_of_norm_le_mul_vonMangoldt {f : ℕ → ℂ} {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ n : ℕ, ‖f n‖ ≤ C * Λ n) :
    LSeries.abscissaOfAbsConv f ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx => ?_
  have hx1 : 1 < x := by exact_mod_cast hx
  have hΛ : LSeriesSummable (fun n => (Λ n : ℂ)) (x : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; exact hx1)
  refine Summable.of_norm_bounded (hΛ.norm.mul_left C) fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact hf n

/-- On `Re s > 1`, `((-1)^k / k!) * (negLogDerivL L.data)^(k)(s)` equals `(1 / k!)` times the
`L`-series of `log^k * L.vonMangoldtCoeff`. -/
lemma iteratedDeriv_negLogDerivL_eq_LSeries (L : StandardLData) (k : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k (negLogDerivL L.data) s =
      (k.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[k] L.vonMangoldtCoeff) s := by
  have hev : negLogDerivL L.data =ᶠ[𝓝 s] LSeries L.vonMangoldtCoeff := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact L.negLogDerivL_eq_LSeries z hz
  have habs : LSeries.abscissaOfAbsConv L.vonMangoldtCoeff < s.re := by
    have hle := abscissaOfAbsConv_le_one_of_norm_le_mul_vonMangoldt
      (Nat.cast_nonneg (α := ℝ) L.data.degree) L.norm_vonMangoldtCoeff_le
    exact lt_of_le_of_lt hle (by exact_mod_cast hs)
  rw [hev.iteratedDeriv_eq k, LSeries_iteratedDeriv k habs]
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] L.vonMangoldtCoeff) s)
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          ((k.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[k] L.vonMangoldtCoeff) s) := by ring
    _ = _ := by rw [hsq, one_mul]

/-- Inductive integral bound `∫_1^B (log t)^m * t^{-(1 + η)} dt ≤ m! / η^{m + 1}` for `η > 0`
and `B ≥ 1`, proved directly by integration by parts with no change of variables. -/
lemma integral_log_pow_mul_rpow_le (m : ℕ) {η B : ℝ} (hη : 0 < η) (hB : 1 ≤ B) :
    ∫ t in (1 : ℝ)..B, (Real.log t) ^ m * t ^ (-(1 + η)) ≤ (m.factorial : ℝ) / η ^ (m + 1) := by
  have hint : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => (Real.log t) ^ n * t ^ (-(1 + η)))
      volume 1 B := fun n => by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hB] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact (((Real.continuousAt_log ht0.ne').pow n).mul
      (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
  induction m with
  | zero =>
      have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) B,
          HasDerivAt (fun u : ℝ => -(u ^ (-η) / η)) (t ^ (-(1 + η))) t := by
        intro t ht
        rw [Set.uIcc_of_le hB] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 := ((Real.hasDerivAt_rpow_const (p := -η) (Or.inl ht0.ne')).div_const η).neg
        convert h1 using 1
        have hexp : -η - 1 = -(1 + η) := by ring
        rw [hexp]; field_simp [hη.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
        simpa using hint 0)
      have h1 : (1 : ℝ) ^ (-η) = 1 := Real.one_rpow _
      have hB_nn : 0 ≤ B ^ (-η) / η := by positivity
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      rw [hftc, h1]
      linarith
  | succ m ih =>
      let F : ℝ → ℝ := fun u => -((Real.log u) ^ (m + 1) * u ^ (-η) / η)
      have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) B,
          HasDerivAt F ((Real.log t) ^ (m + 1) * t ^ (-(1 + η)) -
            ((m + 1 : ℝ) / η) * ((Real.log t) ^ m * t ^ (-(1 + η)))) t := by
        intro t ht
        rw [Set.uIcc_of_le hB] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hd_log : HasDerivAt (fun u : ℝ => (Real.log u) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (Real.log t) ^ m * t⁻¹) t := by
          have := (Real.hasDerivAt_log ht0.ne').pow (m + 1)
          rw [Nat.add_sub_cancel] at this
          exact this
        have hd_pow : HasDerivAt (fun u : ℝ => u ^ (-η)) (-η * t ^ (-η - 1)) t :=
          Real.hasDerivAt_rpow_const (p := -η) (Or.inl ht0.ne')
        have hd_mul := ((hd_log.mul hd_pow).div_const η).neg
        convert hd_mul using 1
        have hpow_eq : t⁻¹ * t ^ (-η) = t ^ (-(1 + η)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
        have hexp : -η - 1 = -(1 + η) := by ring
        rw [hexp]
        push_cast
        have h1 : (((m + 1 : ℝ) * Real.log t ^ m * t⁻¹) * t ^ (-η)) =
            (m + 1 : ℝ) * Real.log t ^ m * (t⁻¹ * t ^ (-η)) := by ring
        rw [h1, hpow_eq]
        field_simp [hη.ne']
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hint (m + 1)).sub ((hint m).const_mul ((m + 1 : ℝ) / η)))
      rw [intervalIntegral.integral_sub (hint (m + 1)) ((hint m).const_mul _),
        intervalIntegral.integral_const_mul] at hftc
      have hF1 : F 1 = 0 := by simp [F]
      have hFB : F B ≤ 0 := by
        dsimp only [F]
        have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
        have : 0 ≤ (Real.log B) ^ (m + 1) * B ^ (-η) / η := by positivity
        linarith
      have hle : ∫ t in (1 : ℝ)..B, (Real.log t) ^ (m + 1) * t ^ (-(1 + η)) ≤
          ((m + 1 : ℝ) / η) * ∫ t in (1 : ℝ)..B, (Real.log t) ^ m * t ^ (-(1 + η)) := by
        linarith
      calc ∫ t in (1 : ℝ)..B, (Real.log t) ^ (m + 1) * t ^ (-(1 + η))
          ≤ ((m + 1 : ℝ) / η) * ((m.factorial : ℝ) / η ^ (m + 1)) :=
            hle.trans (mul_le_mul_of_nonneg_left ih (by positivity))
        _ = ((m + 1).factorial : ℝ) / η ^ (m + 2) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
            ring

/-- Monotonicity of the Turán factor `m ↦ (m / (12 * exp 2 * (K + m))) ^ m` for `1 ≤ m ≤ M`. -/
lemma turan_factor_antitone {K m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M ≤
      ((m : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + m))) ^ m := by
  induction M, hM using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      refine le_trans ?_ ih
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hstep1 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']
        rw [h1]
        calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
          _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp 1 := by congr 1; field_simp [hn_pos.ne']
      have hstep2 : (((K : ℝ) + n) / ((K : ℝ) + (n + 1 : ℕ))) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by push_cast; linarith))
      have hstep3 : ((n + 1 : ℕ) : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + (n + 1 : ℕ))) ≤
          1 / (12 * Real.exp 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((n + 1 : ℕ) : ℝ) ≤ (K : ℝ) + ((n + 1 : ℕ) : ℝ) := by linarith
        nlinarith [Real.exp_pos 2]
      have hprod_le : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n *
          (((K : ℝ) + n) / ((K : ℝ) + (n + 1 : ℕ))) ^ n *
          (((n + 1 : ℕ) : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + (n + 1 : ℕ)))) ≤ 1 := by
        calc _ ≤ Real.exp 1 * 1 * (1 / (12 * Real.exp 2)) :=
              mul_le_mul (mul_le_mul hstep1 hstep2 (by positivity) hexp1_pos.le) hstep3
                (by positivity) (by positivity)
          _ = 1 / (12 * Real.exp 1) := by rw [hexp2]; field_simp [hexp1_pos.ne']
          _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have heq : (((n + 1 : ℕ) : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + (n + 1 : ℕ)))) ^ (n + 1) =
          (((n : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + n))) ^ n) *
            ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n *
              (((K : ℝ) + n) / ((K : ℝ) + (n + 1 : ℕ))) ^ n *
              (((n + 1 : ℕ) : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + (n + 1 : ℕ))))) := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, ← mul_pow]
        congr 1
        congr 1
        field_simp [hn_pos.ne', (show (0 : ℝ) < (K : ℝ) + n by linarith).ne',
          (show (0 : ℝ) < (K : ℝ) + (n + 1 : ℕ) by positivity).ne', (Real.exp_pos 2).ne']
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) hprod_le

/-! ### 2. Tail, small-`m`, higher-prime-power, and large-prime derivative bounds -/

/-- Elementary bound `u ^ k / k! ≤ (1 / 10) ^ k` whenever `0 ≤ u ≤ k / 30` and `1 ≤ k`. -/
lemma pow_div_factorial_le_one_tenth_pow {u : ℝ} {k : ℕ} (hu : 0 ≤ u) (hk : 1 ≤ k)
    (hle : u ≤ (k : ℝ) / 30) :
    u ^ k / (k.factorial : ℝ) ≤ (1 / 10 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstirling : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
  have h1 : u ^ k / (k.factorial : ℝ) = (u / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]; field_simp [hk_pos.ne']
  rw [h1]
  have h2 : u / (k : ℝ) ≤ 1 / 30 := (div_le_iff₀ hk_pos).mpr (by linarith)
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc (u / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))
      ≤ (1 / 30 : ℝ) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h2 k) hstirling (by positivity) (by positivity)
    _ ≤ (1 / 30 : ℝ) ^ k * (3 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le he3 k) (by positivity)
    _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num

/-- Elementary bound `((η * log m)^k / k!) * m^(-1/4) ≤ (1/10)^k` for `0 < η ≤ 1/40`, `m ≥ 1`. -/
lemma mul_log_pow_div_factorial_mul_rpow_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 40)
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ) * (m : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      (1 / 10 : ℝ) ^ k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  set t : ℝ := (1 / 4 : ℝ) * Real.log (m : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hexp_t : Real.exp t = (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hm_pos]; congr 1; dsimp only [t]; ring
  have hterm : t ^ k / (k.factorial : ℝ) * (m : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hm_pos.le, ← hexp_t, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
    exact Real.pow_div_factorial_le_exp t ht_nn k
  have hscale : (η * Real.log (m : ℝ)) ^ k = (4 * η) ^ k * t ^ k := by
    rw [← mul_pow]; congr 1; dsimp only [t]; ring
  rw [hscale, mul_div_assoc, mul_assoc]
  calc (4 * η) ^ k * (t ^ k / (k.factorial : ℝ) * (m : ℝ) ^ (-(1 / 4 : ℝ)))
      ≤ (4 * η) ^ k * 1 := mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (4 * η) ^ k := mul_one _
    _ ≤ (1 / 10 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k

/-- Higher prime powers `m = p^j` (`j ≥ 2`) contribute at most `20 * (1/10)^k` to the normalized
`k`-th derivative Dirichlet series for `0 < η ≤ 1 / 40`. -/
lemma tsum_nonprime_deriv_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 40) (k : ℕ) :
    Summable (fun m : ℕ => if m.Prime then (0 : ℝ)
      else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
        (m : ℝ) ^ (-(1 + η)))) ∧
    (∑' m : ℕ, if m.Prime then (0 : ℝ)
      else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
        (m : ℝ) ^ (-(1 + η)))) ≤ 20 * (1 / 10 : ℝ) ^ k := by
  classical
  -- Majorize by `η * (1/10)^k * (if ¬m.Prime then Λ m * m^(-3/4) else 0)`.
  let g : ℕ → ℝ := fun m => if m.Prime then 0 else Λ m * (m : ℝ) ^ (-(3 / 4 : ℝ))
  have hsum_maj : Summable g ∧ ∑' m : ℕ, g m ≤ 200 := by
    -- Bound every finite partial sum of `g` by `∑_{p prime, j ≥ 2} (log p) * p^(-3j/4) ≤ 200`.
    have hfin : ∀ F : Finset ℕ, ∑ m ∈ F, g m ≤ 200 := by
      intro F
      let P : Finset ℕ := (Finset.Icc 2 (F.sup id + 2)).filter Nat.Prime
      let J : ℕ := F.sup id + 2
      have hsub : ∀ m ∈ F, g m ≤ ∑ p ∈ P,
          if ∃ j ≥ 2, m = p ^ j then Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) else 0 := by
        intro m hmF
        dsimp only [g]
        by_cases hmp : m.Prime
        · simp only [hmp, ↓reduceIte]
          exact Finset.sum_nonneg fun p hp => by
            split_ifs
            · exact mul_nonneg
                (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
                (by positivity)
            · exact le_rfl
        · simp only [hmp, ↓reduceIte]
          by_cases hpp : IsPrimePow m
          · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
            have hj2 : 2 ≤ j := by
              by_contra hlt; have hj1 : j = 1 := by omega
              rw [hj1, pow_one] at hmp; exact hmp hp
            have hp_le : p ≤ F.sup id + 2 := by
              have h1 : p ≤ p ^ j := Nat.le_self_pow hj.ne' p
              have h2 : p ^ j ≤ F.sup id := Finset.le_sup (f := id) hmF
              omega
            have hp_mem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩
            rw [vonMangoldt_apply_pow hj.ne', vonMangoldt_apply_prime hp]
            have hsing := Finset.single_le_sum (f := fun q =>
                if ∃ r ≥ 2, p ^ j = q ^ r then
                  Real.log (q : ℝ) * ((p ^ j : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) else 0)
              (fun q hq => by
                split_ifs
                · exact mul_nonneg
                    (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le))
                    (by positivity)
                · exact le_rfl) hp_mem
            have hex : ∃ r ≥ 2, p ^ j = p ^ r := ⟨j, hj2, rfl⟩
            simpa [hex] using hsing
          · rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
            exact Finset.sum_nonneg fun q hq => by
              split_ifs
              · exact mul_nonneg
                  (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le))
                  (by positivity)
              · exact le_rfl
      have hgeom_p : ∀ p ∈ P, ∑ m ∈ F,
          (if ∃ j ≥ 2, m = p ^ j then Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) else 0) ≤
          4 * Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        intro p hp
        have hp_p : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hsub_img : F.filter (fun m => ∃ j ≥ 2, m = p ^ j) ⊆
            (Finset.Icc 2 J).image (fun j => p ^ j) := by
          intro m hm
          obtain ⟨hmF, j, hj2, rfl⟩ := Finset.mem_filter.mp hm
          refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj2, ?_⟩, rfl⟩
          have h1 : j ≤ p ^ j := Nat.le_of_lt (Nat.lt_pow_self hp_p.one_lt)
          have h2 : p ^ j ≤ F.sup id := Finset.le_sup (f := id) hmF
          omega
        set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
        have hr_pos : 0 < r := by positivity
        have hr_le : r ≤ 3 / 4 := by
          have hpow4 : r ^ 4 = ((p : ℝ) ^ 3)⁻¹ := by
            dsimp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
              show -(3 / 4 : ℝ) * (4 : ℕ) = -3 by norm_num, Real.rpow_neg hp0.le,
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h34 : ((p : ℝ) ^ 3)⁻¹ ≤ (3 / 4 : ℝ) ^ 4 := by
            have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
              calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
                _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
            have hinv : ((p : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) hp3
            linarith [show (1 / 8 : ℝ) ≤ (3 / 4 : ℝ) ^ 4 by norm_num]
          by_contra hgt; push Not at hgt
          have : (3 / 4 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          linarith
        have hr_sq : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; norm_num
        calc ∑ m ∈ F,
              (if ∃ j ≥ 2, m = p ^ j then Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) else 0)
            = ∑ m ∈ F.filter (fun m => ∃ j ≥ 2, m = p ^ j),
                Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) := (Finset.sum_filter _ _).symm
          _ ≤ ∑ m ∈ (Finset.Icc 2 J).image (fun j => p ^ j),
                Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
                mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
          _ = ∑ j ∈ Finset.Icc 2 J, Real.log (p : ℝ) * r ^ j := by
              rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp_p.two_le h)]
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
                mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
          _ = Real.log (p : ℝ) * ∑ j ∈ Finset.Icc 2 J, r ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ Real.log (p : ℝ) * (r ^ 2 / (1 - r)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
              have hshift : ∑ j ∈ Finset.Icc 2 J, r ^ j ≤
                  r ^ 2 * ∑ j ∈ Finset.range (J + 1), r ^ j := by
                have h1 : ∑ j ∈ Finset.Icc 2 J, r ^ j =
                    ∑ j ∈ Finset.range (J + 1 - 2), r ^ (j + 2) := by
                  refine Finset.sum_bij (fun j _ => j - 2)
                    (fun j hj => Finset.mem_range.mpr (by
                      have := Finset.mem_Icc.mp hj; omega))
                    (fun a ha b hb h => by
                      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
                    (fun b hb => ⟨b + 2, Finset.mem_Icc.mpr ⟨by omega, by
                      have := Finset.mem_range.mp hb; omega⟩, by omega⟩)
                    (fun j hj => by have := Finset.mem_Icc.mp hj; congr 1; omega)
                rw [h1]
                calc ∑ j ∈ Finset.range (J + 1 - 2), r ^ (j + 2)
                    = r ^ 2 * ∑ j ∈ Finset.range (J + 1 - 2), r ^ j := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                        rw [pow_add]; ring
                  _ ≤ r ^ 2 * ∑ j ∈ Finset.range (J + 1), r ^ j :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg
                          (Finset.range_mono (by omega)) fun _ _ _ => by positivity)
                        (by positivity)
              have hgs : ∑ j ∈ Finset.range (J + 1), r ^ j ≤ (1 - r)⁻¹ := by
                rw [geom_sum_eq (by linarith)]
                have : (r ^ (J + 1) - 1) / (r - 1) = (1 - r ^ (J + 1)) / (1 - r) := by
                  field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
                rw [this, div_eq_mul_inv]
                exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
                  (by linarith [pow_nonneg hr_pos.le (J + 1)])
              calc ∑ j ∈ Finset.Icc 2 J, r ^ j ≤ r ^ 2 * (1 - r)⁻¹ :=
                    hshift.trans (mul_le_mul_of_nonneg_left hgs (by positivity))
                _ = r ^ 2 / (1 - r) := by rw [div_eq_mul_inv]
          _ ≤ Real.log (p : ℝ) * (4 * r ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
              rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg r]
          _ = 4 * Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hr_sq]; ring
      -- Bound `∑_{p ∈ P} log p * p^(-3/2) ≤ 4 * ∑_{n ∈ Icc 1 M} n^(-5/4) ≤ 40`.
      have hlog_le : ∀ n : ℕ, 1 ≤ n → Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        intro n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
        rw [Real.log_rpow hn0] at h1
        linarith
      have hp_sum : ∑ p ∈ P, 4 * Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 200 := by
        have h1 : ∑ p ∈ P, 4 * Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            16 * ∑ n ∈ Finset.Icc 1 (F.sup id + 2), (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun p hp => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp =>
              Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_le,
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩) fun _ _ _ => by positivity)
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
          calc 4 * Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ))
              ≤ 4 * (4 * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hlog_le p (Finset.mem_filter.mp hp).2.one_le)
                    (by norm_num)) (by positivity)
            _ = 16 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
            _ = 16 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
                rw [← Real.rpow_add hp_pos]; congr 2; norm_num
        -- Elementary telescoping upper bound: `∑_{n=1}^M n^(-5/4) ≤ 1 + 4 = 5`.
        have htel : ∀ M : ℕ, 1 ≤ M →
            ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 5 := by
          intro M hM
          have hstep : ∀ n : ℕ, 2 ≤ n →
              (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
                4 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            intro n hn2
            have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
            have hderiv : ∀ t ∈ Set.uIcc (((n - 1 : ℕ) : ℝ)) (n : ℝ),
                HasDerivAt (fun u : ℝ => -(4 * u ^ (-(1 / 4 : ℝ)))) (t ^ (-(5 / 4 : ℝ))) t := by
              intro t ht
              rw [Set.uIcc_of_le hle] at ht
              have ht0 : 0 < t := lt_of_lt_of_le hn1 ht.1
              have h1 := ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ))
                (Or.inl ht0.ne')).const_mul 4).neg
              convert h1 using 1
              rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring
            have hint_n : IntervalIntegrable (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) volume
                ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
              refine ContinuousOn.intervalIntegrable fun t ht => ?_
              rw [Set.uIcc_of_le hle] at ht
              have ht0 : t ≠ 0 := (lt_of_lt_of_le hn1 ht.1).ne'
              exact (Real.continuousAt_rpow_const t _ (Or.inl ht0)).continuousWithinAt
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_n
            have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_n
              fun t ht => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1 ht.1) ht.2 (by norm_num)
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by
                rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp,
              one_mul, hftc] at hmono
            linarith
          have hsplit : ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(5 / 4 : ℝ)) =
              1 + ∑ n ∈ Finset.Icc 2 M, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
            have hun : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hun, Finset.sum_insert (by simp)]
            simp
          rw [hsplit]
          have hsum2 : ∑ n ∈ Finset.Icc 2 M, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 := by
            have hle_sum : ∑ n ∈ Finset.Icc 2 M, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
                ∑ n ∈ Finset.Icc 2 M,
                  (4 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) :=
              Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.mp hn).1
            have htel_eq : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 2 N,
                (4 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
                4 - 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
              intro N hN
              induction N, hN using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                  have hun : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hun, Finset.sum_insert (by simp), ih]
                  simp only [Nat.add_sub_cancel]; ring
            have hnn : 0 ≤ 4 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
            linarith [htel_eq M hM]
          linarith
        have := htel (F.sup id + 2) (by omega)
        linarith
      calc ∑ m ∈ F, g m
          ≤ ∑ m ∈ F, ∑ p ∈ P,
              if ∃ j ≥ 2, m = p ^ j then Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) else 0 :=
            Finset.sum_le_sum hsub
        _ = ∑ p ∈ P, ∑ m ∈ F,
              if ∃ j ≥ 2, m = p ^ j then Real.log (p : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) else 0 :=
            Finset.sum_comm
        _ ≤ ∑ p ∈ P, 4 * Real.log (p : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Finset.sum_le_sum hgeom_p
        _ ≤ 200 := hp_sum
    have hsum : Summable g :=
      summable_of_sum_le (fun m => by dsimp only [g]; split_ifs <;> positivity) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  have hpt : ∀ m : ℕ,
      (if m.Prime then (0 : ℝ)
        else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
          (m : ℝ) ^ (-(1 + η)))) ≤
      (η * (1 / 10 : ℝ) ^ k) * g m := by
    intro m
    dsimp only [g]
    by_cases hmp : m.Prime
    · simp [hmp]
    · simp only [hmp, ↓reduceIte]
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hrpow_le : (m : ℝ) ^ (-(1 + η)) ≤
          (m : ℝ) ^ (-(1 / 4 : ℝ)) * (m : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_add hm_pos, show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm1) (by linarith)
        have hfac := mul_log_pow_div_factorial_mul_rpow_le hη hη_le k hm1
        calc η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) * (m : ℝ) ^ (-(1 +
          η)))
            ≤ η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                ((m : ℝ) ^ (-(1 / 4 : ℝ)) * (m : ℝ) ^ (-(3 / 4 : ℝ)))) := by
              have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm1)
              have hΛ_nn : 0 ≤ Λ m := vonMangoldt_nonneg
              gcongr
          _ = η * (((η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ) * (m : ℝ) ^ (-(1 / 4 : ℝ))) *
                (Λ m * (m : ℝ) ^ (-(3 / 4 : ℝ)))) := by
              rw [pow_succ', mul_pow]; ring
          _ ≤ η * ((1 / 10 : ℝ) ^ k * (Λ m * (m : ℝ) ^ (-(3 / 4 : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hfac (mul_nonneg vonMangoldt_nonneg (by positivity)))
                hη.le
          _ = (η * (1 / 10 : ℝ) ^ k) * (Λ m * (m : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
  have hnn : ∀ m : ℕ, 0 ≤ if m.Prime then (0 : ℝ)
      else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
        (m : ℝ) ^ (-(1 + η))) := fun m => by
    split_ifs
    · exact le_rfl
    · by_cases hm0 : m = 0
      · simp [hm0]
      · have hlog := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0))
        positivity
  have hsum : Summable (fun m : ℕ => if m.Prime then (0 : ℝ)
      else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
        (m : ℝ) ^ (-(1 + η)))) :=
    Summable.of_nonneg_of_le hnn hpt (hsum_maj.1.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℕ, _
      ≤ ∑' m : ℕ, (η * (1 / 10 : ℝ) ^ k) * g m :=
        Summable.tsum_le_tsum hpt hsum (hsum_maj.1.mul_left _)
    _ = (η * (1 / 10 : ℝ) ^ k) * ∑' m : ℕ, g m := tsum_mul_left
    _ ≤ (η * (1 / 10 : ℝ) ^ k) * 200 := mul_le_mul_of_nonneg_left hsum_maj.2 (by positivity)
    _ ≤ 20 * (1 / 10 : ℝ) ^ k := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) k]

/-- Large-prime bound for an exceptional primitive quadratic character `χ₁` modulo `q₁` with real
zero `β₁ ∈ [3/4, 1)`: summing over all primes `p > C_sel * q₁ ^ 32` gives at most
`16 * (1 - β₁) * (k + 1) / η`. -/
lemma tsum_large_prime_quad_le {C_sel : ℝ} (hCsel1 : 1 ≤ C_sel)
    (hSel : ∀ {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁)
      (_hprim : χ₁.IsPrimitive) (_hq : χ₁.IsQuadratic) (_hne : χ₁ ≠ 1)
      {β₁ : ℝ}, 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
      ∀ {X : ℝ}, C_sel * (q₁ : ℝ) ^ 32 ≤ X →
        ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (1 + (χ₁ p).re) ≤
          4 * (1 - β₁) * X)
    {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁)
    (hprim : χ₁.IsPrimitive) (hq : χ₁.IsQuadratic) (hne : χ₁ ≠ 1)
    {β₁ : ℝ} (hβ_lo : 3 / 4 ≤ β₁) (hβ_hi : β₁ < 1) (hβ_zero : χ₁.LFunction (β₁ : ℂ) = 0)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 40) (k : ℕ) :
    let Y₀ : ℝ := C_sel * (q₁ : ℝ) ^ 32
    Summable (fun p : ℕ => if p.Prime ∧ ⌊Y₀⌋₊ < p then
        η ^ (k + 1) * (Λ p * (1 + (χ₁ p).re) * ((Real.log (p : ℝ)) ^ k / (k.factorial : ℝ)) *
          (p : ℝ) ^ (-(1 + η)))
      else 0) ∧
    (∑' p : ℕ, if p.Prime ∧ ⌊Y₀⌋₊ < p then
        η ^ (k + 1) * (Λ p * (1 + (χ₁ p).re) * ((Real.log (p : ℝ)) ^ k / (k.factorial : ℝ)) *
          (p : ℝ) ^ (-(1 + η)))
      else 0) ≤ 16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by
  intro Y₀
  have hq1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hY₀_ge1 : (1 : ℝ) ≤ Y₀ := by
    dsimp only [Y₀]; nlinarith [one_le_pow₀ hq1 (n := 32)]
  have hY₀_pos : 0 < Y₀ := by linarith
  let term : ℕ → ℝ := fun p => if p.Prime ∧ ⌊Y₀⌋₊ < p then
      η ^ (k + 1) * (Λ p * (1 + (χ₁ p).re) * ((Real.log (p : ℝ)) ^ k / (k.factorial : ℝ)) *
        (p : ℝ) ^ (-(1 + η)))
    else 0
  have h1_add_nn : ∀ p : ℕ, 0 ≤ 1 + (χ₁ p).re := fun p => by
    have := (Complex.abs_re_le_norm (χ₁ p)).trans (DirichletCharacter.norm_le_one χ₁ p)
    linarith [neg_abs_le (χ₁ p).re]
  have hterm_nn : ∀ p : ℕ, 0 ≤ term p := fun p => by
    dsimp only [term]; split_ifs with h
    · have := h1_add_nn p
      have hlog := Real.log_nonneg (Nat.one_le_cast.mpr h.1.one_le)
      positivity
    · exact le_rfl
  -- Bound every finite partial sum of `term` by covering `F` with dyadic shells `[2^r Y₀, 2^{r+1}
  -- Y₀]`.
  have hfin : ∀ F : Finset ℕ, ∑ p ∈ F, term p ≤ 16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by
    intro F
    set R : ℕ := F.sup id + 1
    let shell : ℕ → Finset ℕ := fun r =>
      (Finset.Ioc ⌊(2 : ℝ) ^ r * Y₀⌋₊ ⌊2 * ((2 : ℝ) ^ r * Y₀)⌋₊).filter Nat.Prime
    have hcover : F.filter (fun p => p.Prime ∧ ⌊Y₀⌋₊ < p) ⊆ (Finset.range R).biUnion shell := by
      intro p hp
      obtain ⟨hpF, hp_p, hp_gt⟩ := Finset.mem_filter.mp hp
      have hp_le_R : (p : ℝ) ≤ (2 : ℝ) ^ R * Y₀ := by
        have h1 : p ≤ F.sup id := Finset.le_sup (f := id) hpF
        have h2 : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : p ≤ R)
        have h3 : (R : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast Nat.lt_two_pow_self.le
        nlinarith
      have hfloor_R : p ≤ ⌊(2 : ℝ) ^ R * Y₀⌋₊ := Nat.le_floor hp_le_R
      have hex : ∀ n : ℕ, ⌊Y₀⌋₊ < p → p ≤ ⌊(2 : ℝ) ^ n * Y₀⌋₊ →
          ∃ r < n, ⌊(2 : ℝ) ^ r * Y₀⌋₊ < p ∧ p ≤ ⌊2 * ((2 : ℝ) ^ r * Y₀)⌋₊ := by
        intro n; induction n with
        | zero => intro h1 h2; simp at h2; omega
        | succ m ih =>
            intro h1 h2
            by_cases hmid : p ≤ ⌊(2 : ℝ) ^ m * Y₀⌋₊
            · obtain ⟨r, hr, ha, hb⟩ := ih h1 hmid; exact ⟨r, by omega, ha, hb⟩
            · push Not at hmid
              refine ⟨m, Nat.lt_succ_self m, hmid, ?_⟩
              rwa [show 2 * ((2 : ℝ) ^ m * Y₀) = (2 : ℝ) ^ (m + 1) * Y₀ by rw [pow_succ']; ring]
      obtain ⟨r, hr, ha, hb⟩ := hex R hp_gt hfloor_R
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ha, hb⟩, hp_p⟩⟩
    have hshell_le : ∀ r : ℕ,
        ∑ p ∈ shell r, term p ≤
          16 * (1 - β₁) * (η ^ (k + 1) / (k.factorial : ℝ)) *
            ∫ t in (2 * ((2 : ℝ) ^ r * Y₀))..(4 * ((2 : ℝ) ^ r * Y₀)),
              (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) := by
      intro r
      set Xr : ℝ := (2 : ℝ) ^ r * Y₀
      have hXr_ge : Y₀ ≤ Xr := by
        dsimp only [Xr]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)]
      have hXr_pos : 0 < Xr := lt_of_lt_of_le hY₀_pos hXr_ge
      have h2Xr_ge1 : (1 : ℝ) ≤ 2 * Xr := by linarith
      have hint_r : IntervalIntegrable (fun t : ℝ => (Real.log t) ^ (k + 1) * t ^ (-(1 + η)))
          volume (2 * Xr) (4 * Xr) := by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (((Real.continuousAt_log ht0.ne').pow (k + 1)).mul
          (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
      have hpt_p : ∀ p ∈ shell r,
          term p ≤ (1 + (χ₁ p).re) * (η ^ (k + 1) / (k.factorial : ℝ)) *
            ((8 / (2 * Xr)) * ∫ t in (2 * Xr)..(4 * Xr),
              (Real.log t) ^ (k + 1) * t ^ (-(1 + η))) := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_p : p.Prime := hp_mem.2
        have hp_gt : Xr < (p : ℝ) := (Nat.floor_lt hXr_pos.le).mp (Finset.mem_Ioc.mp hp_mem.1).1
        have hp_le : (p : ℝ) ≤ 2 * Xr :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp_mem.1).2).trans (Nat.floor_le (by positivity))
        have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_p.pos
        have hconst_le : ∀ t ∈ Set.Icc (2 * Xr) (4 * Xr),
            (Real.log (p : ℝ)) ^ (k + 1) * (p : ℝ) ^ (-(1 + η)) ≤
              8 * ((Real.log t) ^ (k + 1) * t ^ (-(1 + η))) := by
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hlog_le : Real.log (p : ℝ) ≤ Real.log t := Real.log_le_log hp0 (hp_le.trans ht.1)
          have hlog_pow : (Real.log (p : ℝ)) ^ (k + 1) ≤ (Real.log t) ^ (k + 1) :=
            pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.mpr hp_p.one_le)) hlog_le _
          have ht_le4p : t ≤ 4 * (p : ℝ) := by linarith [ht.2]
          have h4pow : (4 : ℝ) ^ (1 + η) ≤ 8 := by
            have h1 : (4 : ℝ) ^ (1 + η) ≤ (4 : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have h2 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          have hrpow_le : (p : ℝ) ^ (-(1 + η)) ≤ 8 * t ^ (-(1 + η)) := by
            have h1 : t ^ (1 + η) ≤ (4 * (p : ℝ)) ^ (1 + η) :=
              Real.rpow_le_rpow ht0.le ht_le4p (by linarith)
            rw [Real.mul_rpow (by norm_num) hp0.le] at h1
            have h2 : t ^ (1 + η) ≤ 8 * (p : ℝ) ^ (1 + η) :=
              h1.trans (mul_le_mul_of_nonneg_right h4pow (by positivity))
            rw [Real.rpow_neg hp0.le, Real.rpow_neg ht0.le, ← one_div, ← div_eq_mul_inv,
              div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            exact h2
          calc (Real.log (p : ℝ)) ^ (k + 1) * (p : ℝ) ^ (-(1 + η))
              ≤ (Real.log t) ^ (k + 1) * (8 * t ^ (-(1 + η))) :=
                mul_le_mul hlog_pow hrpow_le (by positivity)
                  (pow_nonneg (Real.log_nonneg (by linarith [ht.1])) _)
            _ = 8 * ((Real.log t) ^ (k + 1) * t ^ (-(1 + η))) := by ring
        have hint_le : (2 * Xr) * ((Real.log (p : ℝ)) ^ (k + 1) * (p : ℝ) ^ (-(1 + η))) ≤
            8 * ∫ t in (2 * Xr)..(4 * Xr), (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) := by
          have hmono := intervalIntegral.integral_mono_on (by linarith : 2 * Xr ≤ 4 * Xr)
            intervalIntegrable_const (hint_r.const_mul 8) hconst_le
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show 4 * Xr - 2 * Xr = 2 * Xr by ring, intervalIntegral.integral_const_mul] at hmono
          exact hmono
        have hdiv_le : (Real.log (p : ℝ)) ^ (k + 1) * (p : ℝ) ^ (-(1 + η)) ≤
            (8 / (2 * Xr)) * ∫ t in (2 * Xr)..(4 * Xr), (Real.log t) ^ (k + 1) * t ^ (-(1 +
              η)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        dsimp only [term]
        split_ifs with hcond
        · rw [vonMangoldt_apply_prime hp_p]
          have hrew : η ^ (k + 1) * (Real.log (p : ℝ) * (1 + (χ₁ p).re) *
              ((Real.log (p : ℝ)) ^ k / (k.factorial : ℝ)) * (p : ℝ) ^ (-(1 + η))) =
              (1 + (χ₁ p).re) * (η ^ (k + 1) / (k.factorial : ℝ)) *
                ((Real.log (p : ℝ)) ^ (k + 1) * (p : ℝ) ^ (-(1 + η))) := by
            rw [pow_succ']; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hdiv_le (by have := h1_add_nn p; positivity)
        · have hI_nn : 0 ≤ ∫ t in (2 * Xr)..(4 * Xr),
              (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) :=
            intervalIntegral.integral_nonneg (by linarith) fun t ht =>
              mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith [ht.1])) _)
                (Real.rpow_nonneg (by linarith [ht.1]) _)
          have := h1_add_nn p
          positivity
      have hsel_r := hSel χ₁ hprim hq hne hβ_lo hβ_hi hβ_zero hXr_ge
      have hI_nn : 0 ≤ ∫ t in (2 * Xr)..(4 * Xr), (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht =>
          mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith [ht.1])) _)
            (Real.rpow_nonneg (by linarith [ht.1]) _)
      calc ∑ p ∈ shell r, term p
          ≤ ∑ p ∈ shell r, (1 + (χ₁ p).re) * (η ^ (k + 1) / (k.factorial : ℝ)) *
              ((8 / (2 * Xr)) * ∫ t in (2 * Xr)..(4 * Xr),
                (Real.log t) ^ (k + 1) * t ^ (-(1 + η))) := Finset.sum_le_sum hpt_p
        _ = (∑ p ∈ shell r, (1 + (χ₁ p).re)) * ((η ^ (k + 1) / (k.factorial : ℝ)) *
              ((8 / (2 * Xr)) * ∫ t in (2 * Xr)..(4 * Xr),
                (Real.log t) ^ (k + 1) * t ^ (-(1 + η)))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (4 * (1 - β₁) * Xr) * ((η ^ (k + 1) / (k.factorial : ℝ)) *
              ((8 / (2 * Xr)) * ∫ t in (2 * Xr)..(4 * Xr),
                (Real.log t) ^ (k + 1) * t ^ (-(1 + η)))) :=
            mul_le_mul_of_nonneg_right hsel_r (by positivity)
        _ = 16 * (1 - β₁) * (η ^ (k + 1) / (k.factorial : ℝ)) *
              ∫ t in (2 * Xr)..(4 * Xr), (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) := by
            field_simp [hXr_pos.ne']; ring
    have hbiUnion_le : ∀ s : Finset ℕ, ∑ p ∈ s.biUnion shell, term p ≤
        ∑ r ∈ s, ∑ p ∈ shell r, term p := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have h1 := Finset.sum_union_inter (s₁ := shell a) (s₂ := s.biUnion shell) (f := term)
          have hnn : 0 ≤ ∑ p ∈ shell a ∩ s.biUnion shell, term p :=
            Finset.sum_nonneg fun p _ => hterm_nn p
          linarith
    have hint_sum : ∑ r ∈ Finset.range R,
          ∫ t in (2 * ((2 : ℝ) ^ r * Y₀))..(4 * ((2 : ℝ) ^ r * Y₀)),
            (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) =
        ∫ t in (2 * Y₀)..((2 : ℝ) ^ (R + 1) * Y₀),
          (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) := by
      have hint_all : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
          IntervalIntegrable (fun t : ℝ => (Real.log t) ^ (k + 1) * t ^ (-(1 + η))) volume a b := by
        intro a b ha hab
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [Set.uIcc_of_le hab] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (((Real.continuousAt_log ht0.ne').pow (k + 1)).mul
          (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
      induction R with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : 2 * ((2 : ℝ) ^ m * Y₀) = (2 : ℝ) ^ (m + 1) * Y₀ := by rw [pow_succ']; ring
          have h2 : 4 * ((2 : ℝ) ^ m * Y₀) = (2 : ℝ) ^ (m + 2) * Y₀ := by
            rw [pow_succ', pow_succ']; ring
          rw [h1, h2]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_all _ _ (by linarith) (by
              have : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
                rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
              nlinarith))
            (hint_all _ _ (by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
              nlinarith)
              (by
                have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 2) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith))
    have hB_ge : 2 * Y₀ ≤ (2 : ℝ) ^ (R + 1) * Y₀ := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (R + 1) := by
        rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := R)]
      nlinarith
    have hint_le_one : ∫ t in (2 * Y₀)..((2 : ℝ) ^ (R + 1) * Y₀),
          (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) ≤
        ((k + 1).factorial : ℝ) / η ^ (k + 2) := by
      have hint_1B : IntervalIntegrable (fun t : ℝ => (Real.log t) ^ (k + 1) * t ^ (-(1 + η)))
          volume 1 ((2 : ℝ) ^ (R + 1) * Y₀) := by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (((Real.continuousAt_log ht0.ne').pow (k + 1)).mul
          (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
      have h2Y_mem : 2 * Y₀ ∈ Set.uIcc (1 : ℝ) ((2 : ℝ) ^ (R + 1) * Y₀) := by
        rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hB_ge⟩
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint_1B.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h2Y_mem))
        (hint_1B.mono_set (Set.uIcc_subset_uIcc h2Y_mem Set.right_mem_uIcc))).symm
      have hleft_nn : 0 ≤ ∫ t in (1 : ℝ)..(2 * Y₀), (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht =>
          mul_nonneg (pow_nonneg (Real.log_nonneg ht.1) _) (Real.rpow_nonneg (by linarith [ht.1]) _)
      linarith [integral_log_pow_mul_rpow_le (k + 1) hη (by linarith : (1 : ℝ) ≤
        (2 : ℝ) ^ (R + 1) * Y₀)]
    have hF_eq : ∑ p ∈ F, term p = ∑ p ∈ F.filter (fun p => p.Prime ∧ ⌊Y₀⌋₊ < p), term p := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by
        dsimp only [term]; split_ifs <;> rfl
    calc ∑ p ∈ F, term p
        = ∑ p ∈ F.filter (fun p => p.Prime ∧ ⌊Y₀⌋₊ < p), term p := hF_eq
      _ ≤ ∑ p ∈ (Finset.range R).biUnion shell, term p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ => hterm_nn p
      _ ≤ ∑ r ∈ Finset.range R, ∑ p ∈ shell r, term p := hbiUnion_le _
      _ ≤ ∑ r ∈ Finset.range R, 16 * (1 - β₁) * (η ^ (k + 1) / (k.factorial : ℝ)) *
            ∫ t in (2 * ((2 : ℝ) ^ r * Y₀))..(4 * ((2 : ℝ) ^ r * Y₀)),
              (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) :=
          Finset.sum_le_sum fun r _ => hshell_le r
      _ = 16 * (1 - β₁) * (η ^ (k + 1) / (k.factorial : ℝ)) *
            ∫ t in (2 * Y₀)..((2 : ℝ) ^ (R + 1) * Y₀),
              (Real.log t) ^ (k + 1) * t ^ (-(1 + η)) := by rw [← Finset.mul_sum, hint_sum]
      _ ≤ 16 * (1 - β₁) * (η ^ (k + 1) / (k.factorial : ℝ)) *
            (((k + 1).factorial : ℝ) / η ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left hint_le_one (by
            have h1mβ₁_nn : 0 ≤ 1 - β₁ := by linarith
            positivity)
      _ = 16 * (1 - β₁) * ((k + 1 : ℕ) : ℝ) / η := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          field_simp [hη.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
          ring
  have hsum : Summable term := summable_of_sum_le hterm_nn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end Papers.arxiv_2202_07961

end
