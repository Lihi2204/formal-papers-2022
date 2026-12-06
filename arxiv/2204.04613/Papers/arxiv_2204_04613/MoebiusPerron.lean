module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On an exponential sum related
   to the M\"{o}bius function", arXiv:2204.04613 (v2), https://arxiv.org/abs/2204.04613.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Truncated Perron Formula for Möbius-Character Dirichlet Series (`arXiv:2204.04613v2`)

This module develops the truncated Perron formula for the Möbius-twisted Dirichlet series
`∑_{n=1}^∞ μ(n) χ(n) n^{-s} = (χ.LFunction s)⁻¹`, establishing both a sharp pointwise error
estimate at half-integers `y = N + 1 / 2` and an `L¹`-averaged error estimate over `u ∈ [1, y]`,
uniformly in the modulus `q` and Dirichlet character `χ`.

## Main declarations

* `Papers.«arxiv-2204.04613».LSeriesSummable_moebius_mul_dirichletCharacter`,
  `Papers.«arxiv-2204.04613».LSeries_moebius_mul_dirichletCharacter_eq_inv`: absolute convergence
  and `(χ.LFunction s)⁻¹` identity for `∑ μ(n) χ(n) n^{-s}` on `Re s > 1`.
* `Papers.«arxiv-2204.04613».exists_norm_moebius_sum_sub_perron_le`,
  `Papers.«arxiv-2204.04613».exists_norm_moebius_sum_sub_perron_half_int_le`: sharp half-integer
  (`y = N + 1/2`) truncated Perron error bounds `O(y ^ c * (1 / (c - 1) + log (2 * y)) / T)` and
  `O(y * log (2 * y) / T)`.
* `Papers.«arxiv-2204.04613».intervalIntegrable_moebius_sum_sub_perron`,
  `Papers.«arxiv-2204.04613».exists_integral_norm_moebius_sum_sub_perron_le`: interval
  integrability and `L¹`-averaged error bound `O(y ^ 2 * (log (2 * y * T)) ^ 2 / T)` on `[1, y]`.

## Source correspondence

* `main.tex` (`arXiv:2204.04613v2`, Section 2, supporting Lemmas 2.1 and 2.2): truncated Perron
  representation of `∑_{1 ≤ m ≤ u} μ(m) χ(m)`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2204_04613

/-! ### Section 1: L-series of the Möbius-twisted Dirichlet character -/

private lemma norm_moebius_mul_dirichletCharacter_le_one {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_intCast]
  have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  exact (mul_le_mul hμ (χ.norm_le_one n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- For any Dirichlet character `χ` modulo `q` and any `s : ℂ` with `1 < s.re`, the Dirichlet
series `∑_{n=1}^∞ μ(n) χ(n) n^{-s}` converges absolutely. -/
theorem LSeriesSummable_moebius_mul_dirichletCharacter
    {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ) * χ n) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
    (fun n _ ↦ norm_moebius_mul_dirichletCharacter_le_one χ n) hs

/-- For any Dirichlet character `χ` modulo `q ≠ 0` and any `s : ℂ` with `1 < s.re`, the
Möbius-character Dirichlet series equals `(χ.LFunction s)⁻¹`. -/
theorem LSeries_moebius_mul_dirichletCharacter_eq_inv
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ) * χ n) s = (χ.LFunction s)⁻¹ := by
  have hmul : L ↗χ s * L (↗χ * ↗(ArithmeticFunction.moebius)) s = 1 :=
    DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hcongr : L (↗χ * ↗(ArithmeticFunction.moebius)) s =
      LSeries (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ) * χ n) s :=
    LSeries_congr (fun {_} _ ↦ by simp [Pi.mul_apply, mul_comm]) s
  rw [← χ.LFunction_eq_LSeries hs, hcongr] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma perron_integral_eq_truncatedPerron {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c T : ℝ} (hc : 1 < c) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        LSeries (fun m : ℕ ↦ (ArithmeticFunction.moebius m : ℂ) * χ m) ((c : ℂ) + (t : ℂ) * I) *
          TauCeti.perronIntegrand x c t := by
  rw [show (1 / (2 * (Real.pi : ℂ))) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by
    rw [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [LSeries_moebius_mul_dirichletCharacter_eq_inv χ (by simp [hc]), TauCeti.perronIntegrand_def,
    mul_div_assoc]

/-! ### Section 2: Elementary analytic and Perron-kernel bounds -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  simpa only [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))

private lemma log_two_le_abs_log_div {x m : ℝ} (hx : 0 < x) (hm : 2 * x ≤ m) :
    Real.log 2 ≤ |Real.log (x / m)| := by
  have h2 : 2 ≤ m / x := (le_div_iff₀ hx).mpr hm
  rw [show Real.log (x / m) = -Real.log (m / x) by rw [← Real.log_inv, inv_div],
    abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact Real.log_le_log (by norm_num) h2

private lemma rpow_one_add_inv_log_two_mul_le {y : ℝ} (hy : 1 ≤ y) :
    y ^ (1 + 1 / Real.log (2 * y)) ≤ Real.exp 1 * y := by
  have hy_pos : 0 < y := by linarith
  have hlog : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  rw [Real.rpow_add hy_pos, Real.rpow_one, mul_comm y]
  refine mul_le_mul_of_nonneg_right ?_ hy_pos.le
  exact (Real.rpow_le_rpow hy_pos.le (by linarith : y ≤ 2 * y) (by positivity)).trans_eq
    (by rw [Real.rpow_def_of_pos (by linarith), mul_one_div_cancel hlog.ne'])

private lemma sum_one_div_Icc_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]).le.trans h

private lemma tsum_one_div_nat_rpow_ge_two_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ c else 0) ≤ 1 / (c - 1) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-c)) (Set.Ici ((1 : ℕ) : ℝ)) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (by simpa using hx)) hxy (by linarith)
  have hle : ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-c) ≤ ∫ x in Set.Ioi (1 : ℝ), x ^ (-c) := by
    have hint_on : IntegrableOn (fun x : ℝ ↦ x ^ (-c)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
      have h := integrableOn_Ioi_rpow_of_lt (a := -c) (by linarith) zero_lt_one
      simpa only [Nat.cast_one] using h
    simpa only [Nat.cast_one] using hanti.tsum_comp_add_le_integral 1 hint_on
      (fun x hx ↦ Real.rpow_nonneg (lt_trans zero_lt_one (by simpa using hx)).le _)
  have hint : ∫ x in Set.Ioi (1 : ℝ), x ^ (-c) = 1 / (c - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    field_simp [(by linarith : (-c + 1 : ℝ) ≠ 0), (by linarith : (c - 1 : ℝ) ≠ 0)]; ring
  have hp : Summable fun n : ℕ ↦ if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ c else 0 :=
    (Real.summable_one_div_nat_rpow.mpr hc).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  rw [← hp.sum_add_tsum_nat_add 2, Finset.sum_eq_zero fun n hn ↦ by
    rw [Finset.mem_range] at hn; simp only [show ¬ 2 ≤ n by omega, ↓reduceIte], zero_add,
    show (∑' n : ℕ, if 2 ≤ n + 2 then (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ c else 0) =
      ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-c) from tsum_congr fun n ↦ by
        simp only [show 2 ≤ n + 2 by omega, ↓reduceIte, one_div]
        rw [Real.rpow_neg (Nat.cast_nonneg _)]]
  exact hle.trans_eq hint

private lemma summable_and_tsum_le_sum_Icc_add_tail {a : ℕ → ℝ} (ha_nn : ∀ m, 0 ≤ a m)
    (ha0 : a 0 = 0) (M : ℕ) {K c : ℝ} (hK : 0 ≤ K) (hc : 1 < c)
    (htail : ∀ m, M < m → a m ≤ K * (if 2 ≤ m then (1 : ℝ) / (m : ℝ) ^ c else 0)) :
    Summable a ∧ ∑' m : ℕ, a m ≤ (∑ m ∈ Finset.Icc 1 M, a m) + K / (c - 1) := by
  have hp : Summable fun m : ℕ ↦ if 2 ≤ m then (1 : ℝ) / (m : ℝ) ^ c else 0 :=
    (Real.summable_one_div_nat_rpow.mpr hc).of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hfin : Summable fun m : ℕ ↦ if m ∈ Finset.Icc 1 M then a m else 0 :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 M) fun m hm ↦ by simp [hm]
  have hdom : ∀ m, (if m ∈ Finset.Icc 1 M then 0 else a m) ≤
      K * (if 2 ≤ m then (1 : ℝ) / (m : ℝ) ^ c else 0) := fun m ↦ by
    by_cases hm : m ∈ Finset.Icc 1 M
    · simp only [hm, ↓reduceIte]; split_ifs <;> positivity
    · simp only [hm, ↓reduceIte]
      rcases Nat.eq_zero_or_pos m with rfl | _
      · rw [ha0]; split_ifs <;> positivity
      · exact htail m (by simp only [Finset.mem_Icc] at hm; omega)
  have hcomp : Summable fun m : ℕ ↦ if m ∈ Finset.Icc 1 M then 0 else a m :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact le_rfl; exact ha_nn m]) hdom
      (hp.mul_left K)
  have ha_sum : Summable a := (hfin.add hcomp).congr fun m ↦ by
    by_cases hm : m ∈ Finset.Icc 1 M <;> simp [hm]
  have hsplit : ∑' m : ℕ, a m =
      (∑ m ∈ Finset.Icc 1 M, a m) + ∑' m : ℕ, (if m ∈ Finset.Icc 1 M then 0 else a m) := by
    rw [show ∑ m ∈ Finset.Icc 1 M, a m = ∑' m : ℕ, if m ∈ Finset.Icc 1 M then a m else 0 by
      rw [tsum_eq_sum (s := Finset.Icc 1 M) (fun m hm ↦ by simp [hm])]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [hm], ← hfin.tsum_add hcomp]
    exact tsum_congr fun m ↦ by by_cases hm : m ∈ Finset.Icc 1 M <;> simp [hm]
  have htail_bd : ∑' m : ℕ, (if m ∈ Finset.Icc 1 M then 0 else a m) ≤ K / (c - 1) := by
    refine (hcomp.tsum_le_tsum hdom (hp.mul_left K)).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (tsum_one_div_nat_rpow_ge_two_le hc) hK).trans_eq (by ring)
  exact ⟨ha_sum, by rw [hsplit]; linarith⟩

private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy); rw [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hle))]
    exact (div_le_div_of_nonneg_left (by linarith) hx (by linarith)).trans
      (by rwa [show (x - y) / x = 1 - y / x by field_simp])
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx); rw [inv_div] at h
    rw [abs_of_neg (by linarith), show Real.log (x / y) = -Real.log (y / x) by
        rw [← Real.log_inv, inv_div], abs_neg,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hgt.le)),
      show -(x - y) / (2 * x) = (y - x) / (2 * x) by ring]
    exact (div_le_div_of_nonneg_left (by linarith) hy hhi).trans
      (by rwa [show (y - x) / y = 1 - x / y by field_simp])

private lemma norm_truncatedPerronKernel_sub_step_le_universal {y c T : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤ 2 * y ^ c + 1 := by
  by_cases hbig : 1 ≤ T * |Real.log y|
  · have hy1 : y ≠ 1 := fun h1 ↦ by rw [h1, Real.log_one, abs_zero, mul_zero] at hbig; linarith
    have hbd := TauCeti.norm_truncatedPerronKernel_sub_step_le hy hy1 hc hT
    linarith [div_le_self (Real.rpow_nonneg hy.le c)
      (by nlinarith [Real.two_le_pi] : (1 : ℝ) ≤ π * T * |Real.log y|), Real.rpow_nonneg hy.le c]
  · push Not at hbig
    have hdiff : TauCeti.truncatedPerronKernel y c T -
        ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T =
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          ((y ^ c : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
            ((c : ℂ) + (t : ℂ) * I) := by
      rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def, mul_left_comm,
        ← mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc.ne' _ _)
          ((TauCeti.intervalIntegrable_perronIntegrand one_ne_zero hc.ne' _ _).const_mul _)]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one,
        Complex.cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_cpow hy.le,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le,
        show ((Real.log y : ℝ) : ℂ) * ((t : ℂ) * I) = ((t * Real.log y : ℝ) : ℂ) * I by
          push_cast; ring, inv_eq_one_div]
      ring
    have hexp_lip : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := fun θ ↦ by
      rw [show Complex.exp ((θ : ℂ) * I) - 1 = ∫ u in (0 : ℝ)..θ, I * Complex.exp ((u : ℂ) * I) by
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
          (f := fun u : ℝ ↦ Complex.exp ((u : ℂ) * I))
          (f' := fun u : ℝ ↦ I * Complex.exp ((u : ℂ) * I))
          (fun u _ ↦ by
            have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I
            simpa [mul_comm] using hd.cexp)
          (Continuous.intervalIntegrable (by fun_prop) 0 θ)).symm]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := 1)
        (f := fun u : ℝ ↦ I * Complex.exp ((u : ℂ) * I))
        (fun u _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])
    have hpt : ∀ t ∈ Set.uIoc (-T) T,
        ‖((y ^ c : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
          ((c : ℂ) + (t : ℂ) * I)‖ ≤ y ^ c * |Real.log y| := fun t _ ↦ by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hy.le c)]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [zero_mul, ofReal_zero, Complex.exp_zero, sub_self, norm_zero, mul_zero,
          add_zero, zero_div]; positivity
      · have habs_t : 0 < |t| := abs_pos.mpr ht0
        have hexp := hexp_lip (t * Real.log y); rw [abs_mul] at hexp
        exact (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hy.le c)) habs_t
          (by simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I))).trans_eq
          (by field_simp [habs_t.ne'])
    have hint_bd : ‖TauCeti.truncatedPerronKernel y c T -
        ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤ y ^ c := by
      rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * π)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [show |T - (-T)| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at h1
      refine ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (show (2 * π)⁻¹ * (y ^ c * |Real.log y| * (2 * T)) = y ^ c * (T * |Real.log y|) / π by
          field_simp [Real.pi_ne_zero])).trans ?_
      exact (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hbig.le (Real.rpow_nonneg hy.le c)) zero_lt_one
        (by linarith [Real.two_le_pi])).trans_eq (by ring)
    have hK1 : ‖((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤ y ^ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.le c)]
      exact (mul_le_mul_of_nonneg_left (TauCeti.norm_truncatedPerronKernel_one_le hc.ne' T)
        (Real.rpow_nonneg hy.le c)).trans_eq (mul_one _)
    have htri := norm_add_le (TauCeti.truncatedPerronKernel y c T -
      ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T)
      (((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T)
    rw [sub_add_cancel] at htri
    linarith [norm_sub_le (TauCeti.truncatedPerronKernel y c T) (TauCeti.perronStep y),
      TauCeti.norm_perronStep_le_one y]

/-! ### Section 3: Pointwise truncated Perron formula at half-integers -/

private lemma half_int_ne_natCast (N m : ℕ) : (N : ℝ) + 1 / 2 ≠ (m : ℝ) := fun heq ↦ by
  rcases le_or_gt m N with hle | hgt
  · have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    linarith
  · have : ((N + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
    push_cast at this; linarith

private lemma sum_half_int_kernel_error_le {N : ℕ} (hN : 1 ≤ N) {c T : ℝ}
    (hc : 1 < c) (hT : 0 < T) :
    let y : ℝ := (N : ℝ) + 1 / 2
    ∑ m ∈ Finset.Icc 1 (2 * N),
        (y / (m : ℝ)) ^ c / (π * T * |Real.log (y / (m : ℝ))|) ≤
      (20 / π) * y ^ c * Real.log (2 * y) / T := by
  intro y
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hlog3_gt1 : 1 < Real.log (2 * y) := one_lt_log_of_three_le (by dsimp only [y]; linarith)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * y) :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (by dsimp only [y]; linarith)
  have hterm : ∀ m ∈ Finset.Icc 1 (2 * N), (y / (m : ℝ)) ^ c / (π * T * |Real.log (y / (m : ℝ))|) ≤
      (2 * y ^ c / (π * T)) * (y / ((m : ℝ) * |y - (m : ℝ)|)) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
    have hm_le : (m : ℝ) ≤ 2 * y := by
      have : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm.2
      dsimp only [y]; linarith
    have hdist_pos : 0 < |y - (m : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (half_int_ne_natCast N m))
    have hlog := abs_sub_div_le_abs_log_div hy_pos hm_pos hm_le
    have hmc : (m : ℝ) ≤ (m : ℝ) ^ c := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.1 : (1 : ℝ) ≤ m) hc.le
    rw [Real.div_rpow hy_pos.le hm_pos.le]
    exact (div_le_div₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hm_pos hmc)
      (by positivity) (mul_le_mul_of_nonneg_left hlog (by positivity))).trans_eq (by field_simp)
  have hsplit : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hleft : ∑ m ∈ Finset.Icc 1 N, y / ((m : ℝ) * |y - (m : ℝ)|) ≤
      3 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    have hpart : ∑ m ∈ Finset.Icc 1 N, y / ((m : ℝ) * |y - (m : ℝ)|) =
        (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) +
        ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (y - (m : ℝ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
      have hmn : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
      have hdiff_pos : 0 < y - (m : ℝ) := by dsimp only [y]; linarith
      rw [abs_of_pos hdiff_pos]; field_simp [hm_pos.ne', hdiff_pos.ne']; ring
    have hbij : ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) / ((N + 1 - m : ℕ) : ℝ) =
        2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_nbij (fun m ↦ N + 1 - m) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ hm₁ _ hm₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; dsimp at h; omega)
        (fun k hk ↦ ⟨N + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          (by rw [Finset.mem_coe, Finset.mem_Icc] at hk; omega)),
          by rw [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩) (fun _ _ ↦ by ring)
    have hrev : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (y - (m : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) / ((N + 1 - m : ℕ) : ℝ) := Finset.sum_le_sum fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; set k : ℕ := N + 1 - m
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hcast : (k : ℝ) = (N : ℝ) + 1 - (m : ℝ) := by
        dsimp only [k]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      exact (div_le_div_of_nonneg_left zero_le_one (by linarith)
        (by dsimp only [y]; linarith : (k : ℝ) / 2 ≤ y - (m : ℝ))).trans_eq (by ring)
    linarith
  have hright : ∑ m ∈ Finset.Icc (N + 1) (2 * N), y / ((m : ℝ) * |y - (m : ℝ)|) ≤
      2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    have hbij : ∑ m ∈ Finset.Icc (N + 1) (2 * N), (2 : ℝ) / ((m - N : ℕ) : ℝ) =
        2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_nbij (fun m ↦ m - N) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ hm₁ _ hm₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; dsimp at h; omega)
        (fun k hk ↦ ⟨k + N, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          (by rw [Finset.mem_coe, Finset.mem_Icc] at hk; omega)),
          by rw [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩) (fun _ _ ↦ by ring)
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans hbij.le
    rw [Finset.mem_Icc] at hm; set k : ℕ := m - N
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hcast : (k : ℝ) = (m : ℝ) - (N : ℝ) := by dsimp only [k]; rw [Nat.cast_sub (by omega)]
    have hmy : y < (m : ℝ) := by dsimp only [y]; linarith
    rw [abs_of_neg (by linarith), show -(y - (m : ℝ)) = (m : ℝ) - y by ring]
    calc y / ((m : ℝ) * ((m : ℝ) - y)) ≤ (m : ℝ) / ((m : ℝ) * ((m : ℝ) - y)) := by gcongr
      _ = 1 / ((m : ℝ) - y) := by field_simp [(by linarith : (0 : ℝ) < (m : ℝ)).ne']
      _ ≤ 1 / ((k : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by dsimp only [y]; linarith)
      _ = (2 : ℝ) / (k : ℝ) := by ring
  calc ∑ m ∈ Finset.Icc 1 (2 * N), (y / (m : ℝ)) ^ c / (π * T * |Real.log (y / (m : ℝ))|)
      ≤ (2 * y ^ c / (π * T)) * ∑ m ∈ Finset.Icc 1 (2 * N), y / ((m : ℝ) * |y - (m : ℝ)|) :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * y ^ c / (π * T)) * (10 * Real.log (2 * y)) :=
        mul_le_mul_of_nonneg_left
          (by rw [hsplit, Finset.sum_union hdisj]; linarith [sum_one_div_Icc_le N]) (by positivity)
    _ = (20 / π) * y ^ c * Real.log (2 * y) / T := by ring

/-- **Pointwise truncated Perron formula at half-integers** for the Möbius-character partial sum
`∑_{1 ≤ m ≤ N} μ(m) χ(m)`: uniformly in `q`, `χ`, `N ≥ 1`, `c > 1`, and `T > 0`, the truncation
error at `y = N + 1 / 2` is bounded by `C * y ^ c * (1 / (c - 1) + log (2 * y)) / T`. -/
theorem exists_norm_moebius_sum_sub_perron_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) {c T : ℝ},
      1 ≤ N → 1 < c → 0 < T →
      let y : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℂ) * χ m) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
              (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        C * y ^ c * (1 / (c - 1) + Real.log (2 * y)) / T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max (20 / π) (1 / (π * Real.log 2))
  refine ⟨C, by dsimp only [C]; positivity, fun {q} _ χ N {c T} hN hc hT ↦ ?_⟩
  set y : ℝ := (N : ℝ) + 1 / 2; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hc_pos : 0 < c := by linarith
  have hceil : ⌈y⌉₊ = N + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero N)).mpr
    ⟨by rw [Nat.succ_sub_one]; dsimp only [y]; linarith, by dsimp only [y]; push_cast; linarith⟩
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le hy_pos hc_pos hT
    (fun m _ ↦ half_int_ne_natCast N m)
    (LSeriesSummable_moebius_mul_dirichletCharacter χ (s := (c : ℂ)) (by simpa))
  rw [show Finset.Ico 1 ⌈y⌉₊ = Finset.Icc 1 N by
      rw [hceil]; ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
    norm_sub_rev, ← perron_integral_eq_truncatedPerron χ hc] at hperron
  set a : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else (y / (m : ℝ)) ^ c / (π * T * |Real.log (y / (m : ℝ))|)
  have htail_le : ∀ m : ℕ, 2 * N < m → a m ≤ (y ^ c / (π * T * Real.log 2)) *
      (if 2 ≤ m then (1 : ℝ) / (m : ℝ) ^ c else 0) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2y_le : 2 * y ≤ (m : ℝ) := by
      have : ((2 * N + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast at this; dsimp only [y]; linarith
    dsimp only [a]; simp only [show m ≠ 0 by omega, show 2 ≤ m by omega, ↓reduceIte]
    rw [Real.div_rpow hy_pos.le hm_pos.le]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (log_two_le_abs_log_div hy_pos h2y_le) (by positivity))).trans_eq
      (by ring)
  obtain ⟨ha_sum, ha_bd⟩ := summable_and_tsum_le_sum_Icc_add_tail
    (a := a) (fun m ↦ by dsimp only [a]; split_ifs <;> positivity) (by simp [a])
    (2 * N) (by positivity) hc htail_le
  have hstep_le : ∀ m : ℕ, ‖(ArithmeticFunction.moebius m : ℂ) * χ m‖ *
      ((y / (m : ℝ)) ^ c / (π * T * |Real.log (y / (m : ℝ))|)) ≤ a m := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [ArithmeticFunction.map_zero, a]
    · dsimp only [a]; simp only [hm0, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right (norm_moebius_mul_dirichletCharacter_le_one χ m)
        (by positivity)).trans_eq (one_mul _)
  have hstep_sum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hstep_le ha_sum
  have hhead_bd : ∑ m ∈ Finset.Icc 1 (2 * N), a m ≤ (20 / π) * y ^ c * Real.log (2 * y) / T := by
    have hcongr : ∑ m ∈ Finset.Icc 1 (2 * N), a m =
        ∑ m ∈ Finset.Icc 1 (2 * N), (y / (m : ℝ)) ^ c / (π * T * |Real.log (y / (m : ℝ))|) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_Icc] at hm; dsimp only [a]; simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [hcongr]; exact sum_half_int_kernel_error_le hN hc hT
  have hlog2y_nn : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by dsimp only [y]; linarith)
  have hc1_pos : 0 < c - 1 := by linarith
  refine (hperron.trans (hstep_sum.tsum_le_tsum hstep_le ha_sum)).trans ?_
  refine (ha_bd.trans ?_).trans_eq (show C * (y ^ c * Real.log (2 * y) / T) +
      C * (y ^ c * (1 / (c - 1)) / T) = C * y ^ c * (1 / (c - 1) + Real.log (2 * y)) / T by ring)
  refine (add_le_add hhead_bd le_rfl).trans ?_
  rw [show (20 / π) * y ^ c * Real.log (2 * y) / T =
      (20 / π) * (y ^ c * Real.log (2 * y) / T) by ring,
    show (y ^ c / (π * T * Real.log 2)) / (c - 1) =
      (1 / (π * Real.log 2)) * (y ^ c * (1 / (c - 1)) / T) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Half-integer truncated Perron formula at optimal abscissa** `c = 1 + 1 / log (2 * y)`:
uniformly in `q`, `χ`, `N ≥ 1`, and `T > 0`, the truncation error at `y = N + 1 / 2` is bounded
by `C * y * log (2 * y) / T`. -/
theorem exists_norm_moebius_sum_sub_perron_half_int_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) {T : ℝ},
      1 ≤ N → 0 < T →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log (2 * y)
      ‖(∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius m : ℂ) * χ m) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
              (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        C * y * Real.log (2 * y) / T := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_norm_moebius_sum_sub_perron_le
  refine ⟨2 * Real.exp 1 * C₀, by positivity, fun {q} _ χ N {T} hN hT ↦ ?_⟩
  set y : ℝ := (N : ℝ) + 1 / 2; set c : ℝ := 1 + 1 / Real.log (2 * y)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hy_ge1 : 1 ≤ y := by dsimp only [y]; linarith
  have hlog_pos : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog_pos]
  have hinv : 1 / (c - 1) = Real.log (2 * y) := by
    dsimp only [c]; rw [add_sub_cancel_left, one_div_one_div]
  have hyc_le : y ^ c ≤ Real.exp 1 * y := rpow_one_add_inv_log_two_mul_le hy_ge1
  have hbase := hbound χ N hN hc_gt1 hT; dsimp only at hbase ⊢
  refine (hbase.trans_eq (by rw [hinv]; ring : C₀ * y ^ c * (1 / (c - 1) + Real.log (2 * y)) / T =
      C₀ * y ^ c * (2 * Real.log (2 * y)) / T)).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hyc_le hC₀.le) (by positivity)) hT.le).trans_eq (by ring)

/-! ### Section 4: Interval integrability and `L¹`-averaged Perron error on `[1, y]` -/

/-- The truncated Perron difference `u ↦ ∑_{1 ≤ m ≤ ⌊u⌋₊} μ(m) χ(m) - P(u)` is interval
integrable on `[1, y]` for all `1 ≤ y`, `1 < c`, and `0 ≤ T`. -/
theorem intervalIntegrable_moebius_sum_sub_perron
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {y c T : ℝ}
    (hy : 1 ≤ y) (hc : 1 < c) (hT : 0 ≤ T) :
    IntervalIntegrable (fun u : ℝ ↦
      (∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * χ m) -
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
          (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
            (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))
      volume 1 y := by
  have hsum_int : IntervalIntegrable
      (fun u : ℝ ↦ ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * χ m)
      volume 1 y := by
    have hfin : IntegrableOn (fun u : ℝ ↦ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
        (Set.Ici (m : ℝ)).indicator (fun _ ↦ (ArithmeticFunction.moebius m : ℂ) * χ m) u)
        (Set.Ioc 1 y) volume :=
      integrable_finsetSum (Finset.Icc 1 ⌊y⌋₊) fun m _ ↦
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    refine hfin.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    have hu_nn : 0 ≤ u := by linarith [hu.1]
    have hfl_le : ⌊u⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hu.2
    dsimp only; simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ici, ← Nat.le_floor_iff hu_nn]
    omega
  have hperron_cont : ContinuousOn (fun u : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
      (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
        (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) (Set.Icc 1 y) := by
    refine continuousOn_const.mul ?_
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hLsum := LSeriesSummable_moebius_mul_dirichletCharacter χ (s := (c : ℂ)) (by simpa)
    have hline : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont_L : Continuous fun t : ℝ ↦ (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ := by
      refine Continuous.inv₀ (continuous_iff_continuousAt.mpr fun t ↦ ?_) fun t ↦ ?_
      · exact ((χ.differentiableAt_LFunction _ (Or.inl fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith)).continuousAt).comp_of_eq
          hline.continuousAt rfl
      · have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
        rw [χ.LFunction_eq_LSeries hre]; exact χ.LSeries_ne_zero_of_one_lt_re hre
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ ↦ (∑' n : ℕ, ‖LSeries.term
        (fun m : ℕ ↦ (ArithmeticFunction.moebius m : ℂ) * χ m) (c : ℂ) n‖) * (y ^ c / c))
      (hF_meas := fun u hu ↦ ?_) (h_bound := fun u hu ↦ .of_forall fun t ↦ ?_)
      (bound_integrable := integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (h_cont := .of_forall fun t u hu ↦ ?_)
    · have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
      exact ((hcont_L.mul ((continuous_iff_continuousAt.mpr fun _ ↦
        continuousAt_const_cpow hu0).comp hline)).div hline fun t h ↦ by
          have := congrArg Complex.re h; simp at this; linarith).aestronglyMeasurable
    · have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
      have hu_pos : 0 < u := by linarith [hu.1]
      have hns := (LSeriesSummable_moebius_mul_dirichletCharacter χ hre).norm
      have hL_bd : ‖(χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹‖ ≤
          ∑' n : ℕ, ‖LSeries.term
            (fun m : ℕ ↦ (ArithmeticFunction.moebius m : ℂ) * χ m) (c : ℂ) n‖ := by
        rw [← LSeries_moebius_mul_dirichletCharacter_eq_inv χ hre, LSeries]
        exact (norm_tsum_le_tsum_norm hns).trans
          (hns.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re _ (by simp) n) hLsum.norm)
      have hperron_bd : ‖(u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
          y ^ c / c := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
          show ((c : ℂ) + (t : ℂ) * I).re = c by simp]
        exact div_le_div₀ (by positivity) (Real.rpow_le_rpow hu_pos.le hu.2 (by linarith))
          (by linarith) (by simpa [abs_of_pos (by linarith : 0 < c)] using
            Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I))
      rw [mul_div_assoc, norm_mul]
      exact mul_le_mul hL_bd hperron_bd (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    · exact ((continuousAt_const.mul ((continuousAt_cpow_const
        (Or.inl (by simp; linarith [hu.1]))).comp Complex.continuous_ofReal.continuousAt)).div_const
        _).continuousWithinAt
  exact hsum_int.sub (hperron_cont.intervalIntegrable_of_Icc hy)

private noncomputable def perronMajorant (y T : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  (Set.Icc ((m : ℝ) - (m : ℝ) / T) ((m : ℝ) + (m : ℝ) / T)).indicator (fun _ ↦ (9 : ℝ)) u +
    3 * y ^ 2 / (π * T * (m : ℝ) * max ((m : ℝ) / T) |u - (m : ℝ)|)

private lemma intervalIntegrable_and_integral_perronMajorant {y T : ℝ} (hy : 2 ≤ y) (hT : 2 ≤ T)
    {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable (perronMajorant y T m) volume 1 y ∧
      ∫ u in (1 : ℝ)..y, perronMajorant y T m u ≤
        18 * (m : ℝ) / T + 12 * y ^ 2 * Real.log (2 * y * T) / (π * T * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hT_pos : 0 < T := by linarith
  have hL_gt1 : 1 < Real.log (2 * y * T) := one_lt_log_of_three_le (by nlinarith)
  set d : ℝ := (m : ℝ) / T
  have hd_pos : 0 < d := div_pos hm_pos hT_pos
  set s : Set ℝ := Set.Icc ((m : ℝ) - d) ((m : ℝ) + d)
  set K : ℝ := 3 * y ^ 2 / (π * T * (m : ℝ))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hmid : IntervalIntegrable (s.indicator fun _ ↦ (9 : ℝ)) volume 1 y ∧
      ∫ u in (1 : ℝ)..y, s.indicator (fun _ ↦ (9 : ℝ)) u ≤ 18 * (m : ℝ) / T := by
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc), ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul]
    have hmeas : volume.real (Set.Ioc 1 y ∩ s) ≤ volume.real s :=
      ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)
    have hs_real : volume.real s = 2 * (m : ℝ) / T := by
      dsimp only [s, d]; rw [Measure.real, Real.volume_Icc,
        show (m : ℝ) + (m : ℝ) / T - ((m : ℝ) - (m : ℝ) / T) = 2 * (m : ℝ) / T by ring,
        ENNReal.toReal_ofReal (by positivity)]
    exact (mul_le_mul_of_nonneg_right hmeas (by norm_num)).trans_eq (by rw [hs_real]; ring)
  set g : ℝ → ℝ := fun u ↦ 3 * y ^ 2 / (π * T * (m : ℝ) * max d |u - (m : ℝ)|)
  have hg_cont : Continuous g := by
    refine continuous_const.div (continuous_const.mul (continuous_const.max
      (continuous_id.sub continuous_const).abs)) fun u ↦ ?_
    have : 0 < max d |u - (m : ℝ)| := lt_of_lt_of_le hd_pos (le_max_left _ _)
    positivity
  have hdom : ∀ u : ℝ, g u ≤ 2 * K * (1 / (|u - (m : ℝ)| + d)) := fun u ↦ by
    dsimp only [g, K]
    have hsum_le : |u - (m : ℝ)| + d ≤ 2 * max d |u - (m : ℝ)| := by
      linarith [le_max_left d |u - (m : ℝ)|, le_max_right d |u - (m : ℝ)|]
    have hmax_pos : 0 < max d |u - (m : ℝ)| := lt_of_lt_of_le hd_pos (le_max_left _ _)
    rw [show 3 * y ^ 2 / (π * T * (m : ℝ) * max d |u - (m : ℝ)|) =
        (3 * y ^ 2 / (π * T * (m : ℝ))) * (2 / (2 * max d |u - (m : ℝ)|)) by field_simp,
      show 2 * (3 * y ^ 2 / (π * T * (m : ℝ))) * (1 / (|u - (m : ℝ)| + d)) =
        (3 * y ^ 2 / (π * T * (m : ℝ))) * (2 / (|u - (m : ℝ)| + d)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_two
      (by positivity) hsum_le) (by positivity)
  have hg_bd : ∫ u in (1 : ℝ)..y, g u ≤ 4 * K * Real.log (2 * y * T) := by
    set B : ℝ := max (m : ℝ) y
    have hB_pos : 0 < B := lt_of_lt_of_le hm_pos (le_max_left _ _)
    have hy_le_B : y ≤ B := le_max_right _ _
    have hm_le_B : (m : ℝ) ≤ B := le_max_left _ _
    have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
      dsimp only [g]
      have : 0 < max d |u - (m : ℝ)| := lt_of_lt_of_le hd_pos (le_max_left _ _)
      positivity
    have hmaj_cont : Continuous fun v : ℝ ↦ (1 : ℝ) / (|v| + d) :=
      continuous_const.div (continuous_abs.add continuous_const)
        fun v ↦ (add_pos_of_nonneg_of_pos (abs_nonneg v) hd_pos).ne'
    have hsub_B : ∫ u in (1 : ℝ)..y, g u ≤
        ∫ u in ((m : ℝ) - B)..((m : ℝ) + B), 2 * K * (1 / (|u - (m : ℝ)| + d)) := by
      have hsub : Set.Ioc (1 : ℝ) y ⊆ Set.Ioc ((m : ℝ) - B) ((m : ℝ) + B) := fun u hu ↦
        ⟨by linarith [hu.1, hy_le_B], by linarith [hu.2, hy_le_B]⟩
      have hmc : Continuous fun u : ℝ ↦ 2 * K * (1 / (|u - (m : ℝ)| + d)) :=
        continuous_const.mul (hmaj_cont.comp (continuous_id.sub continuous_const))
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact (setIntegral_mono_set hmc.integrableOn_Ioc (.of_forall fun u ↦ by
        have := add_pos_of_nonneg_of_pos (abs_nonneg (u - (m : ℝ))) hd_pos; positivity)
        hsub.eventuallySubset).trans' (setIntegral_mono_on hg_cont.integrableOn_Ioc
          hmc.integrableOn_Ioc measurableSet_Ioc fun u _ ↦ hdom u)
    have hshift : ∫ u in ((m : ℝ) - B)..((m : ℝ) + B), 2 * K * (1 / (|u - (m : ℝ)| + d)) =
        4 * K * Real.log ((B + d) / d) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ (1 : ℝ) / (|v| + d)) (m : ℝ),
        show (m : ℝ) - B - (m : ℝ) = -B by ring, show (m : ℝ) + B - (m : ℝ) = B by ring,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hmaj_cont.intervalIntegrable (-B) 0) (hmaj_cont.intervalIntegrable 0 B)]
      have hneg : ∫ v in (-B)..(0 : ℝ), (1 : ℝ) / (|v| + d) = Real.log ((B + d) / d) := by
        rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ (1 : ℝ) / (d - v)) fun v hv ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hv
          rw [abs_of_nonpos hv.2]; ring,
          intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ (1 : ℝ) / w) d,
          show d - 0 = d by ring, show d - -B = B + d by ring,
          integral_one_div_of_pos hd_pos (by linarith)]
      have hpos : ∫ v in (0 : ℝ)..B, (1 : ℝ) / (|v| + d) = Real.log ((B + d) / d) := by
        rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦ (1 : ℝ) / (v + d)) fun v hv ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hv
          rw [abs_of_nonneg hv.1],
          intervalIntegral.integral_comp_add_right (fun w : ℝ ↦ (1 : ℝ) / w) d,
          zero_add, integral_one_div_of_pos hd_pos (by linarith)]
      rw [hneg, hpos]; ring
    rw [hshift] at hsub_B
    refine hsub_B.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      ((div_le_iff₀ hd_pos).mpr ?_)) (by positivity))
    have hTd : T * d = (m : ℝ) := by dsimp only [d]; exact mul_div_cancel₀ _ hT_pos.ne'
    rcases le_or_gt y (m : ℝ) with hym | hmy
    · have hB : B = (m : ℝ) := max_eq_left hym
      nlinarith
    · have hB : B = y := max_eq_right hmy.le
      nlinarith
  have hg_int : IntervalIntegrable g volume 1 y := hg_cont.intervalIntegrable 1 y
  refine ⟨hmid.1.add hg_int, ?_⟩
  change ∫ u in (1 : ℝ)..y, (_ + _) ≤ _
  rw [intervalIntegral.integral_add hmid.1 hg_int]
  linarith [hmid.2, hg_bd, show 4 * K * Real.log (2 * y * T) =
    12 * y ^ 2 * Real.log (2 * y * T) / (π * T * (m : ℝ)) by dsimp only [K]; ring]

private lemma norm_kernel_sub_step_le_perronMajorant {y T u : ℝ} (hy : 2 ≤ y) (hT : 2 ≤ T)
    (hu : u ∈ Set.Ioc 1 y) {m : ℕ} (hm : 1 ≤ m) (hm_hi : (m : ℝ) ≤ 2 * y + 2)
    (hne : u ≠ (m : ℝ)) :
    let c : ℝ := 1 + 1 / Real.log (2 * y)
    ‖TauCeti.truncatedPerronKernel (u / (m : ℝ)) c T - TauCeti.perronStep (u / (m : ℝ))‖ ≤
      perronMajorant y T m u := by
  intro c
  have hu_pos : 0 < u := by linarith [hu.1]
  have hT_pos : 0 < T := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2y_gt1 : 1 < Real.log (2 * y) := one_lt_log_of_three_le (by linarith)
  have hlog2y_pos : 0 < Real.log (2 * y) := by linarith
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog2y_pos]
  have hc_lt2 : c < 2 := by dsimp only [c]; linarith [(div_lt_one hlog2y_pos).mpr hlog2y_gt1]
  have hc_pos : 0 < c := by linarith
  have hum_pos : 0 < u / (m : ℝ) := div_pos hu_pos hm_pos
  have hum_ne : u / (m : ℝ) ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hm_pos.ne').mp h1)
  have huc_le : u ^ c ≤ 3 * y := ((Real.rpow_le_rpow hu_pos.le hu.2 hc_pos.le).trans
    (rpow_one_add_inv_log_two_mul_le (by linarith))).trans (by nlinarith [Real.exp_one_lt_d9])
  set s : Set ℝ := Set.Icc ((m : ℝ) - (m : ℝ) / T) ((m : ℝ) + (m : ℝ) / T)
  have hmax_pos : 0 < max ((m : ℝ) / T) |u - (m : ℝ)| :=
    lt_of_lt_of_le (div_pos hm_pos hT_pos) (le_max_left _ _)
  dsimp only [perronMajorant]
  by_cases hs : u ∈ s
  · rw [Set.indicator_of_mem hs]
    have hum_le2 : u / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr
      (by linarith [hs.2, div_le_self hm_pos.le (by linarith : (1 : ℝ) ≤ T)])
    have hpow_le4 : (u / (m : ℝ)) ^ c ≤ 4 :=
      ((Real.rpow_le_rpow hum_pos.le hum_le2 hc_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two hc_lt2.le)).trans_eq (by norm_num)
    have hnn : 0 ≤ 3 * y ^ 2 / (π * T * (m : ℝ) * max ((m : ℝ) / T) |u - (m : ℝ)|) := by positivity
    linarith [norm_truncatedPerronKernel_sub_step_le_universal hum_pos hc_pos hT_pos]
  · rw [Set.indicator_of_notMem hs, zero_add]
    have hgt_d : (m : ℝ) / T < |u - (m : ℝ)| := by
      rw [lt_abs]
      by_contra! hle
      exact hs ⟨by linarith [hle.2], by linarith [hle.1]⟩
    rw [max_eq_right hgt_d.le]
    have hmc : (m : ℝ) ≤ (m : ℝ) ^ c := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm_ge1 hc_gt1.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlog : ((m : ℝ) - u) / (m : ℝ) ≤ |Real.log (u / (m : ℝ))| := by
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hu_pos)
        rw [inv_div, show 1 - u / (m : ℝ) = ((m : ℝ) - u) / (m : ℝ) by field_simp] at h
        rwa [show Real.log (u / (m : ℝ)) = -Real.log ((m : ℝ) / u) by rw [← Real.log_inv, inv_div],
          abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hu_pos).mpr hlt.le))]
      have hpow : (u / (m : ℝ)) ^ c ≤ u / (m : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hum_pos ((div_lt_one hm_pos).mpr hlt).le hc_gt1.le
      have hmu_eq : |u - (m : ℝ)| = (m : ℝ) - u := by rw [abs_of_neg (by linarith)]; ring
      have hmu_pos : 0 < (m : ℝ) - u := by linarith
      refine ((TauCeti.norm_truncatedPerronKernel_sub_step_le hum_pos hum_ne hc_pos hT_pos).trans
        (div_le_div₀ (by positivity) hpow (by positivity)
          (mul_le_mul_of_nonneg_left hlog (by positivity)))).trans ?_
      rw [show (u / (m : ℝ)) / (π * T * (((m : ℝ) - u) / (m : ℝ))) =
          (m : ℝ) * u / (π * T * (m : ℝ) * |u - (m : ℝ)|) by
        rw [hmu_eq]; field_simp [hm_pos.ne', hmu_pos.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [hu.2]) (by rw [hmu_eq]; positivity)
    · have hum_eq : |u - (m : ℝ)| = u - (m : ℝ) := abs_of_pos (by linarith)
      have hum_pos' : 0 < u - (m : ℝ) := by linarith
      have hlog : (u - (m : ℝ)) / u ≤ |Real.log (u / (m : ℝ))| := by
        have h := Real.one_sub_inv_le_log_of_pos hum_pos
        rw [inv_div, show 1 - (m : ℝ) / u = (u - (m : ℝ)) / u by field_simp] at h
        rwa [abs_of_nonneg (Real.log_nonneg ((one_le_div hm_pos).mpr hgt.le))]
      have h1 := TauCeti.norm_truncatedPerronKernel_sub_step_le hum_pos hum_ne hc_pos hT_pos
      rw [Real.div_rpow hu_pos.le hm_pos.le] at h1
      refine (h1.trans (div_le_div₀ (by positivity) (div_le_div₀ (by positivity) huc_le hm_pos hmc)
        (by positivity) (mul_le_mul_of_nonneg_left hlog (by positivity)))).trans ?_
      rw [show (3 * y) / (m : ℝ) / (π * T * ((u - (m : ℝ)) / u)) =
          3 * y * u / (π * T * (m : ℝ) * |u - (m : ℝ)|) by
        rw [hum_eq]; field_simp [hm_pos.ne', hu_pos.ne', hum_pos'.ne']]
      exact (div_le_div_of_nonneg_right (by nlinarith [hu.2] : 3 * y * u ≤ 3 * y * y)
        (by rw [hum_eq]; positivity)).trans_eq (by ring)

private lemma norm_moebius_sum_sub_perron_le_split {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {y T u : ℝ} (hy : 2 ≤ y) (hT : 2 ≤ T)
    (hu : u ∈ Set.Ioc 1 y) (hnotNat : ∀ n : ℕ, u ≠ (n : ℝ)) :
    let c : ℝ := 1 + 1 / Real.log (2 * y)
    let M : ℕ := 2 * ⌈y⌉₊
    ‖(∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * χ m) -
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
          (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
            (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (∑ m ∈ Finset.Icc 1 M, perronMajorant y T m u) +
        Real.exp 1 * y * Real.log (2 * y) / (π * T * Real.log 2) := by
  intro c M
  have hu_pos : 0 < u := by linarith [hu.1]
  have hT_pos : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2y_pos : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog2y_pos]
  have hc_pos : 0 < c := by linarith
  have huc_le : u ^ c ≤ Real.exp 1 * y :=
    (Real.rpow_le_rpow hu_pos.le hu.2 hc_pos.le).trans
      (rpow_one_add_inv_log_two_mul_le (by linarith))
  have hM_ge : 2 * y ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith [Nat.le_ceil y]
  have hM_le : (M : ℝ) ≤ 2 * y + 2 := by
    dsimp only [M]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)]
  set f : ℕ → ℂ := fun m ↦ (ArithmeticFunction.moebius m : ℂ) * χ m
  set D : ℕ → ℂ := fun m ↦
    f m * TauCeti.truncatedPerronKernel (u / (m : ℝ)) c T - f m * TauCeti.perronStep (u / (m : ℝ))
  have htail_D : ∀ m : ℕ, M < m → ‖D m‖ ≤ (Real.exp 1 * y / (π * T * Real.log 2)) *
      (if 2 ≤ m then (1 : ℝ) / (m : ℝ) ^ c else 0) := fun m hm ↦ by
    have hM4 : 4 ≤ M := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (M : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2u_le : 2 * u ≤ (m : ℝ) := by
      have : (M : ℝ) < (m : ℝ) := by exact_mod_cast hm
      linarith [hu.2]
    dsimp only [D]; rw [← mul_sub, norm_mul]; simp only [show 2 ≤ m by omega, ↓reduceIte]
    have h1 := mul_le_mul (norm_moebius_mul_dirichletCharacter_le_one χ m)
      (TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos hu_pos hm_pos)
        (fun h1 ↦ hnotNat m ((div_eq_one_iff_eq hm_pos.ne').mp h1)) hc_pos hT_pos)
      (norm_nonneg _) zero_le_one
    rw [one_mul, Real.div_rpow hu_pos.le hm_pos.le] at h1
    exact (h1.trans (div_le_div₀ (by positivity) (div_le_div_of_nonneg_right huc_le (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left (log_two_le_abs_log_div hu_pos h2u_le)
        (by positivity)))).trans_eq (by ring)
  obtain ⟨hD_norm_sum, hD_tsum_bd⟩ := summable_and_tsum_le_sum_Icc_add_tail
    (a := fun m ↦ ‖D m‖) (fun _ ↦ norm_nonneg _)
    (by dsimp only [D, f]; simp [ArithmeticFunction.map_zero]) M (by positivity) hc_gt1 htail_D
  have hceil : ⌈u⌉₊ = ⌊u⌋₊ + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
    ⟨lt_of_le_of_ne (Nat.floor_le hu_pos.le) (hnotNat ⌊u⌋₊).symm,
      by push_cast; exact (Nat.lt_floor_add_one u).le⟩
  have hstep_sum : Summable fun m : ℕ ↦ f m * TauCeti.perronStep (u / (m : ℝ)) :=
    summable_of_ne_finset_zero (s := Finset.Ico 1 ⌈u⌉₊) fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · dsimp only [f]; simp [ArithmeticFunction.map_zero]
      · rw [TauCeti.perronStep_of_lt_one ((div_lt_one (Nat.cast_pos.mpr hm_pos)).mpr
          (lt_of_le_of_ne (Nat.ceil_le.mp (by simp only [Finset.mem_Ico] at hm; omega))
            (hnotNat m))), mul_zero]
  have hK_sum : Summable fun m : ℕ ↦ f m * TauCeti.truncatedPerronKernel (u / (m : ℝ)) c T := by
    simpa only [D, sub_add_cancel] using (Summable.of_norm hD_norm_sum).add hstep_sum
  rw [norm_sub_rev, perron_integral_eq_truncatedPerron χ hc_gt1,
    TauCeti.truncatedPerron_LSeries hu_pos hc_pos hT_pos.le
      (LSeriesSummable_moebius_mul_dirichletCharacter χ (s := (c : ℂ)) (by simpa)),
    show Finset.Icc 1 ⌊u⌋₊ = Finset.Ico 1 ⌈u⌉₊ by
      rw [hceil]; ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    ← TauCeti.tsum_mul_perronStep_div f (fun m _ ↦ hnotNat m), ← hK_sum.tsum_sub hstep_sum]
  have hhead_le : ∀ m ∈ Finset.Icc 1 M, ‖D m‖ ≤ perronMajorant y T m u := fun m hm ↦ by
    dsimp only [D]; rw [← mul_sub, norm_mul]
    exact ((mul_le_mul_of_nonneg_right (norm_moebius_mul_dirichletCharacter_le_one χ m)
      (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_kernel_sub_step_le_perronMajorant hy hT hu (Finset.mem_Icc.mp hm).1
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hM_le) (hnotNat m))
  have hinv : (c - 1)⁻¹ = Real.log (2 * y) := by
    dsimp only [c]; rw [add_sub_cancel_left, one_div, inv_inv]
  exact ((norm_tsum_le_tsum_norm hD_norm_sum).trans hD_tsum_bd).trans
    (by rw [div_eq_mul_inv, hinv, show (Real.exp 1 * y / (π * T * Real.log 2)) * Real.log (2 * y) =
      Real.exp 1 * y * Real.log (2 * y) / (π * T * Real.log 2) by ring]
        exact add_le_add (Finset.sum_le_sum hhead_le) le_rfl)

/-- **`L¹`-averaged truncated Perron error bound on `[1, y]`** for the Möbius-character partial
sum `∑_{1 ≤ m ≤ ⌊u⌋₊} μ(m) χ(m)`: uniformly in `q`, `χ`, `y ≥ 2`, and `T ≥ 2`, at abscissa
`c = 1 + 1 / log (2 * y)`, the `L¹` norm over `u ∈ [1, y]` is at most
`C * y ^ 2 * (log (2 * y * T)) ^ 2 / T`. -/
theorem exists_integral_norm_moebius_sum_sub_perron_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {y T : ℝ},
      2 ≤ y → 2 ≤ T →
      let c : ℝ := 1 + 1 / Real.log (2 * y)
      ∫ u in (1 : ℝ)..y,
        ‖(∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * χ m) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
              (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        C * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 162 + 24 / π + Real.exp 1 / (π * Real.log 2)
  refine ⟨C, by dsimp only [C]; positivity, fun {q} _ χ {y T} hy hT ↦ ?_⟩
  set c : ℝ := 1 + 1 / Real.log (2 * y); set M : ℕ := 2 * ⌈y⌉₊
  have hy_pos : 0 < y := by linarith
  have hT_pos : 0 < T := by linarith
  have hlog2y_pos : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog2y_pos]
  have hL_gt1 : 1 < Real.log (2 * y * T) := one_lt_log_of_three_le (by nlinarith)
  have h1_le_L2 : 1 ≤ (Real.log (2 * y * T)) ^ 2 := by nlinarith
  have hlog2y_le_L2 : Real.log (2 * y) ≤ (Real.log (2 * y * T)) ^ 2 := by
    nlinarith [Real.log_le_log (by linarith : 0 < 2 * y) (by nlinarith : 2 * y ≤ 2 * y * T)]
  have hM_le : (M : ℝ) ≤ 3 * y := by
    dsimp only [M]; push_cast; linarith [Nat.ceil_lt_add_one hy_pos.le]
  set B_tail : ℝ := Real.exp 1 * y * Real.log (2 * y) / (π * T * Real.log 2)
  have hg_int : ∀ m ∈ Finset.Icc 1 M, IntervalIntegrable (perronMajorant y T m) volume 1 y :=
    fun m hm ↦ (intervalIntegrable_and_integral_perronMajorant hy hT (Finset.mem_Icc.mp hm).1).1
  have hg_bd : ∀ m ∈ Finset.Icc 1 M, ∫ u in (1 : ℝ)..y, perronMajorant y T m u ≤
      18 * (m : ℝ) / T + 12 * y ^ 2 * Real.log (2 * y * T) / (π * T * (m : ℝ)) :=
    fun m hm ↦ (intervalIntegrable_and_integral_perronMajorant hy hT (Finset.mem_Icc.mp hm).1).2
  have hE_int := (intervalIntegrable_moebius_sum_sub_perron χ (by linarith : (1 : ℝ) ≤ y)
    hc_gt1 hT_pos.le).norm
  have hG_sum_int : IntervalIntegrable
      (fun u : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, perronMajorant y T m u) volume 1 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (integrable_finsetSum (Finset.Icc 1 M) fun m hm ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hg_int m hm))
  have hae_notNat : ∀ᵐ u ∂volume, ∀ n : ℕ, u ≠ (n : ℝ) := by
    rw [ae_iff, show {u : ℝ | ¬ ∀ n : ℕ, u ≠ (n : ℝ)} = Set.range ((↑) : ℕ → ℝ) by
      ext u; simp [Set.mem_range, eq_comm]]
    exact (Set.countable_range _).measure_zero volume
  have hmono : ∫ u in (1 : ℝ)..y,
        ‖(∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius m : ℂ) * χ m) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            (χ.LFunction ((c : ℂ) + (t : ℂ) * I))⁻¹ *
              (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (∑ m ∈ Finset.Icc 1 M, ∫ u in (1 : ℝ)..y, perronMajorant y T m u) + (y - 1) * B_tail := by
    refine (?_ : _ ≤ ∫ u in (1 : ℝ)..y,
      ((∑ m ∈ Finset.Icc 1 M, perronMajorant y T m u) + B_tail)).trans_eq ?_
    · rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_ae_restrict
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hE_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (hG_sum_int.add intervalIntegrable_const)) ?_
      filter_upwards [ae_restrict_of_ae hae_notNat, ae_restrict_mem measurableSet_Ioc]
        with u huN huI
      exact norm_moebius_sum_sub_perron_le_split χ hy hT huI huN
    · rw [intervalIntegral.integral_add hG_sum_int intervalIntegrable_const,
        intervalIntegral.integral_finsetSum hg_int, intervalIntegral.integral_const, smul_eq_mul]
  have hsum_m : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ≤ 9 * y ^ 2 := by
    refine ((Finset.sum_le_sum (g := fun _ ↦ (M : ℝ)) fun m hm ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp)).trans
      ((mul_le_mul hM_le hM_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
    exact_mod_cast (Finset.mem_Icc.mp hm).2
  have hsum_inv : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.log (2 * y * T) := by
    have hM_pos : 0 < (M : ℝ) := by dsimp only [M]; push_cast; linarith [Nat.le_ceil y]
    linarith [sum_one_div_Icc_le M, Real.log_le_log hM_pos (by nlinarith : (M : ℝ) ≤ 2 * y * T)]
  have h1 := Finset.sum_le_sum hg_bd; rw [Finset.sum_add_distrib] at h1
  have hB : ∑ m ∈ Finset.Icc 1 M, 18 * (m : ℝ) / T ≤
      162 * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T := by
    rw [show ∑ m ∈ Finset.Icc 1 M, 18 * (m : ℝ) / T =
      (18 / T) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact ((mul_le_mul_of_nonneg_left hsum_m (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) h1_le_L2)).trans_eq (by ring)
  have hC : ∑ m ∈ Finset.Icc 1 M, 12 * y ^ 2 * Real.log (2 * y * T) / (π * T * (m : ℝ)) ≤
      (24 / π) * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T := by
    rw [show ∑ m ∈ Finset.Icc 1 M, 12 * y ^ 2 * Real.log (2 * y * T) / (π * T * (m : ℝ)) =
      (12 * y ^ 2 * Real.log (2 * y * T) / (π * T)) *
        ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left hsum_inv (by positivity)).trans_eq (by ring)
  have htail_int_bd : (y - 1) * B_tail ≤
      (Real.exp 1 / (π * Real.log 2)) * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T := by
    dsimp only [B_tail]
    exact (mul_le_mul (by linarith : y - 1 ≤ y) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog2y_le_L2 (by positivity)) (by positivity))
      (by positivity) hy_pos.le).trans_eq (by ring)
  dsimp only [C]
  linarith [show 162 * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T +
    (24 / π) * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T +
    (Real.exp 1 / (π * Real.log 2)) * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T =
    (162 + 24 / π + Real.exp 1 / (π * Real.log 2)) * y ^ 2 * (Real.log (2 * y * T)) ^ 2 / T by ring]

end Papers.arxiv_2204_04613
