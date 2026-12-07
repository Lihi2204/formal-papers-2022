module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2210_02280.ThetaModular

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Level-3 Modular Identities, Cusp Asymptotics, and Fourier Linear Independence

This module proves Section 11's explicit $S$- and $T$-transformation formulas for $\theta_{j,3}$,
the $i\infty$ cusp asymptotics of $\theta_{j,3}(\tau, 0) / \eta(\tau)$, and the Fourier linear
independence of $\{\theta_{k,m}(\tau, z) + \theta_{-k,m}(\tau, z)\}_{0 \le k \le m}$ used in
Propositions 9.3, 9.4, and 10.1 of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v2`).

## Main declarations

- `thetaPlus_three_S_zero`, `thetaPlus_three_S_one`, `thetaPlus_three_S_two`,
  `thetaPlus_three_S_three`, `thetaPlus_three_T`: Section 11 modular transformations of
  $\theta_{j,3}$.
- `tendsto_qinv24_mul_eta_tprod_sub_one_atImInfty`,
  `tendsto_thetaPlus_zero_three_div_eta_sub_atImInfty`,
  `tendsto_thetaPlus_three_div_eta_atImInfty`: $i\infty$ cusp asymptotics for $\theta_{j,3} / \eta$.
- `eq_zero_of_sum_thetaPlus_symm_eq_zero`: Fourier linear independence of
  $\{[\theta_{k,m} + \theta_{-k,m}](\tau, \cdot)\}_{0 \le k \le m}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`):
- Sections 9--10, uniqueness by comparing coefficients of $[\theta_{k,m} + \theta_{-k,m}](\tau, z)$
  in Propositions 9.3, 9.4, and 10.1.
- Section 11, $\theta_{j,3}(\tau, 0)$ $S$-transformations and leading cusp asymptotics
  (lines 5830--5880).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory
open scoped BigOperators Real UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Section 11 modular transformations of $\theta_{j,3}$ -/

private lemma thetaPlus_three_even (τ : ℂ) (j : ℝ) : thetaPlus (-j) 3 τ 0 = thetaPlus j 3 τ 0 := by
  rw [thetaPlus_neg_index, neg_zero]

private lemma sqrt_two_div_three_div_two :
    Real.sqrt (2 / 3 : ℝ) / 2 = 1 / Real.sqrt 6 := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num

/-- Section 11 $S$-transformation of $\theta_{0,3}(\tau, 0)$. -/
theorem thetaPlus_three_S_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaPlus 0 3 (-1 / τ) 0 =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt 6 : ℂ) *
        (thetaPlus 0 3 τ 0 + 2 * thetaPlus 1 3 τ 0 + 2 * thetaPlus 2 3 τ 0 +
          thetaPlus 3 3 τ 0) := by
  have h := thetaPlus_nat_zero_S_transform (m := 3) (by norm_num) hτ 0
  rw [zero_div, show Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at h
  push_cast at h
  rw [thetaPlus_three_even τ 1, thetaPlus_three_even τ 2] at h
  rw [h, show (2 : ℝ) * 3 = 6 by norm_num, zero_pow two_ne_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one]
  ring

/-- Section 11 $S$-transformation of $\theta_{1,3}(\tau, 0)$. -/
theorem thetaPlus_three_S_one {τ : ℂ} (hτ : 0 < τ.im) :
    thetaPlus 1 3 (-1 / τ) 0 =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt 6 : ℂ) *
        (thetaPlus 0 3 τ 0 + thetaPlus 1 3 τ 0 - thetaPlus 2 3 τ 0 - thetaPlus 3 3 τ 0) := by
  have h := thetaPlus_nat_symm_S_transform (m := 3) (by norm_num) 1 hτ 0
  rw [zero_div, show Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at h
  push_cast at h
  rw [thetaPlus_three_even τ 1, thetaPlus_three_even τ 2,
    thetaPlus_three_even (-1 / τ) 1] at h
  have hcos1 : Complex.cos (π * 1 * 1 / 3) = 1 / 2 := by
    rw [show (π : ℂ) * 1 * 1 / 3 = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
      Real.cos_pi_div_three]
    push_cast; ring
  have hcos2 : Complex.cos (π * 2 * 1 / 3) = -(1 / 2) := by
    rw [show (π : ℂ) * 2 * 1 / 3 = ((π - π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast; ring
  rw [hcos1, hcos2, zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at h
  have hR : (Real.sqrt (2 / 3 : ℝ) : ℂ) / 2 = 1 / (Real.sqrt 6 : ℂ) := by
    exact_mod_cast sqrt_two_div_three_div_two
  have hhalf : thetaPlus 1 3 (-1 / τ) 0 =
      (thetaPlus 1 3 (-1 / τ) 0 + thetaPlus 1 3 (-1 / τ) 0) / 2 := by ring
  rw [hhalf, h]
  linear_combination
    ((-I * τ) ^ (1 / 2 : ℂ) *
      (thetaPlus 0 3 τ 0 + thetaPlus 1 3 τ 0 - thetaPlus 2 3 τ 0 - thetaPlus 3 3 τ 0)) * hR

/-- Section 11 $S$-transformation of $\theta_{2,3}(\tau, 0)$. -/
theorem thetaPlus_three_S_two {τ : ℂ} (hτ : 0 < τ.im) :
    thetaPlus 2 3 (-1 / τ) 0 =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt 6 : ℂ) *
        (thetaPlus 0 3 τ 0 - thetaPlus 1 3 τ 0 - thetaPlus 2 3 τ 0 + thetaPlus 3 3 τ 0) := by
  have h := thetaPlus_nat_symm_S_transform (m := 3) (by norm_num) 2 hτ 0
  rw [zero_div, show Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at h
  push_cast at h
  rw [thetaPlus_three_even τ 1, thetaPlus_three_even τ 2,
    thetaPlus_three_even (-1 / τ) 2] at h
  have hcos1 : Complex.cos (π * 1 * 2 / 3) = -(1 / 2) := by
    rw [show (π : ℂ) * 1 * 2 / 3 = ((π - π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast; ring
  have hcos2 : Complex.cos (π * 2 * 2 / 3) = -(1 / 2) := by
    rw [show (π : ℂ) * 2 * 2 / 3 = ((2 * π - (π - π / 3) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast; ring
  have hm1_sq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hcos1, hcos2, hm1_sq, zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero,
    mul_one] at h
  have hR : (Real.sqrt (2 / 3 : ℝ) : ℂ) / 2 = 1 / (Real.sqrt 6 : ℂ) := by
    exact_mod_cast sqrt_two_div_three_div_two
  have hhalf : thetaPlus 2 3 (-1 / τ) 0 =
      (thetaPlus 2 3 (-1 / τ) 0 + thetaPlus 2 3 (-1 / τ) 0) / 2 := by ring
  rw [hhalf, h]
  linear_combination
    ((-I * τ) ^ (1 / 2 : ℂ) *
      (thetaPlus 0 3 τ 0 - thetaPlus 1 3 τ 0 - thetaPlus 2 3 τ 0 + thetaPlus 3 3 τ 0)) * hR

/-- Section 11 $S$-transformation of $\theta_{3,3}(\tau, 0)$. -/
theorem thetaPlus_three_S_three {τ : ℂ} (hτ : 0 < τ.im) :
    thetaPlus 3 3 (-1 / τ) 0 =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt 6 : ℂ) *
        (thetaPlus 0 3 τ 0 - 2 * thetaPlus 1 3 τ 0 + 2 * thetaPlus 2 3 τ 0 -
          thetaPlus 3 3 τ 0) := by
  have h := thetaPlus_nat_self_S_transform (m := 3) (by norm_num) hτ 0
  rw [zero_div, show Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at h
  push_cast at h
  rw [thetaPlus_three_even τ 1, thetaPlus_three_even τ 2] at h
  rw [h, show (2 : ℝ) * 3 = 6 by norm_num, zero_pow two_ne_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one]
  ring

/-- Section 11 $T$-transformation of $\theta_{j,3}(\tau, z)$. -/
theorem thetaPlus_three_T (j : ℤ) (τ z : ℂ) :
    thetaPlus (j : ℝ) 3 (τ + 1) z = cexp (π * I * j ^ 2 / 6) * thetaPlus (j : ℝ) 3 τ z := by
  have h := thetaPlus_nat_add_one_tau (m := 3) (by norm_num) j τ z
  push_cast at h ⊢
  rw [h]
  congr 2
  ring

/-! ### Cusp decay estimates at $i\infty$ for Section 11 ($\theta_{j,3} / \eta$) -/

private lemma summable_exp_neg_quad {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbound : Summable fun n : ℤ ↦ (Real.exp (-c)) ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨summable_geometric_of_lt_one (Real.exp_pos _).le hr,
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun n ↦ by simp⟩
  refine hbound.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h1 : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnat : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [h1]
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | hpos
    · have hn0 : n = 0 := Int.natAbs_eq_zero.mp h0
      simp [hn0]
    · have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← h1]; exact_mod_cast hpos
      nlinarith [sq_abs (n : ℝ)]
  nlinarith

/-- Cusp decay of the Dedekind eta product correction:
$q^{-1/24} \big(\prod_{n \ge 1}(1 - q^n) - 1\big) \to 0$ as $\tau \to i\infty$. -/
theorem tendsto_qinv24_mul_eta_tprod_sub_one_atImInfty :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) / 24) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1))
      UpperHalfPlane.atImInfty (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  have hdecay : Filter.Tendsto (fun τ : ℍ ↦ 4 * Real.exp (-(23 / 12 : ℝ) * π * τ.im))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
      Filter.tendsto_comap
    have harg : Filter.Tendsto (fun τ : ℍ ↦ -(23 / 12 : ℝ) * π * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      him.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 4
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
  filter_upwards [hev] with τ hτ1
  have hnorm_q : ‖cexp (2 * π * I * (τ : ℂ))‖ = Real.exp (-2 * π * τ.im) := by
    rw [Complex.norm_exp, show 2 * π * I * (τ : ℂ) = (((2 * π : ℝ) : ℂ) * (τ : ℂ)) * I by
        push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]
    ring_nf
  have hnorm_qinv : ‖cexp (-2 * π * I * (τ : ℂ) / 24)‖ = Real.exp (π / 12 * τ.im) := by
    rw [Complex.norm_exp, show -2 * π * I * (τ : ℂ) / 24 =
        (((-(π / 12 : ℝ) : ℝ) : ℂ) * (τ : ℂ)) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]
    ring_nf
  have hq_lt : ‖cexp (2 * π * I * (τ : ℂ))‖ ≤ Real.exp (-2 * π) := by
    rw [hnorm_q, Real.exp_le_exp]; nlinarith [Real.pi_pos]
  have hq_quarter : ‖cexp (2 * π * I * (τ : ℂ))‖ < 1 / 4 := by
    have hexp_lt : Real.exp (-2 * π) < 1 / 4 := by
      have hgt : (4 : ℝ) < Real.exp (2 * π) := by
        have h1 : (1 : ℝ) + 2 * π ≤ Real.exp (2 * π) := by
          have := Real.add_one_le_exp (2 * π); linarith
        linarith [Real.two_le_pi]
      rw [show (-2 * π : ℝ) = -(2 * π) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hgt
    exact hq_lt.trans_lt hexp_lt
  have hq_lt1 : ‖cexp (2 * π * I * (τ : ℂ))‖ < 1 := hq_quarter.trans (by norm_num)
  have hprod := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq_lt1 (1 : ℂ)
  simp only [mul_one, norm_one] at hprod
  set r : ℝ := ‖cexp (2 * π * I * (τ : ℂ))‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hy_nonneg : 0 ≤ r / (1 - r) := div_nonneg hr0 (by linarith)
  have hy_half : r / (1 - r) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hy_lt : r / (1 - r) < 1 := by linarith
  have hexp_bound : Real.exp (r / (1 - r)) - 1 ≤ 2 * (r / (1 - r)) := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hy_nonneg hy_lt
    have hr1 : 1 - r ≠ 0 := by linarith
    have hr2 : 1 - 2 * r ≠ 0 := by linarith
    have h2 : 1 / (1 - r / (1 - r)) - 1 = (r / (1 - r)) / (1 - r / (1 - r)) := by
      rw [show 1 - r / (1 - r) = (1 - 2 * r) / (1 - r) by field_simp [hr1]; ring]
      field_simp [hr1, hr2]
      ring
    have hdiv : (r / (1 - r)) / (1 - r / (1 - r)) ≤ 2 * (r / (1 - r)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h4r : 2 * (r / (1 - r)) ≤ 4 * r := by
    have : r / (1 - r) ≤ 2 * r := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [norm_mul, hnorm_qinv]
  calc
    Real.exp (π / 12 * τ.im) * ‖(∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1‖
      ≤ Real.exp (π / 12 * τ.im) * (4 * r) := by gcongr; linarith
    _ = 4 * (Real.exp (π / 12 * τ.im) * Real.exp (-2 * π * τ.im)) := by
        rw [show r = Real.exp (-2 * π * τ.im) from hnorm_q]; ring
    _ = 4 * Real.exp (-(23 / 12 : ℝ) * π * τ.im) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma tendsto_thetaPlus_sub_zero_term {j m : ℝ} (hm : 0 < m) (hj : |j| ≤ m) (c : ℝ)
    (hc : c < (2 * m - |j|) ^ 2 / (4 * m)) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * c) *
          (thetaPlus j m (τ : ℂ) 0 - cexp (2 * π * I * (τ : ℂ) * (j ^ 2 / (4 * m)))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hc_lt : 0 < (2 * m - |j|) ^ 2 / (4 * m) - c := sub_pos.mpr hc
  let d : ℝ := (2 * m - |j|) ^ 2 / (4 * m) - c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  let C : ℝ := ∑' n : ℤ, if n = 0 then 0 else
    Real.exp (-2 * π * (m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m)))
  have hsum_C : Summable fun n : ℤ ↦ if n = 0 then (0 : ℝ) else
      Real.exp (-2 * π * (m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m))) := by
    have hquad : Summable fun n : ℤ ↦
        Real.exp (-π * m * (n : ℝ) ^ 2) * Real.exp (2 * π * |j| * |(n : ℝ)|) := by
      refine ((summable_exp_neg_quad (c := π * m / 2) (by positivity)).mul_left
        (Real.exp (2 * π * |j| ^ 2 / m))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hsq : 0 ≤ (m * |(n : ℝ)| - 2 * |j|) ^ 2 := sq_nonneg _
      have hmul : 2 * |j| * |(n : ℝ)| ≤ 2 * |j| ^ 2 / m + m / 2 * (n : ℝ) ^ 2 := by
        rw [← sub_nonneg, ← sq_abs (n : ℝ),
          show 2 * |j| ^ 2 / m + m / 2 * |(n : ℝ)| ^ 2 - 2 * |j| * |(n : ℝ)| =
            (m * |(n : ℝ)| - 2 * |j|) ^ 2 / (2 * m) by field_simp [hm.ne']; ring]
        positivity
      have hmul_pi : 2 * π * |j| * |(n : ℝ)| ≤ 2 * π * |j| ^ 2 / m + π * m / 2 * (n : ℝ) ^ 2 := by
        rw [show 2 * π * |j| * |(n : ℝ)| = π * (2 * |j| * |(n : ℝ)|) by ring,
          show 2 * π * |j| ^ 2 / m + π * m / 2 * (n : ℝ) ^ 2 =
            π * (2 * |j| ^ 2 / m + m / 2 * (n : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      linarith
    have h0 : Summable fun n : ℤ ↦
        Real.exp ((2 * π * ((2 * m - |j|) ^ 2 / (4 * m))) + 2 * π * m * (j / (2 * m)) ^ 2) *
          (Real.exp (-π * m * (n : ℝ) ^ 2) * Real.exp (2 * π * |j| * |(n : ℝ)|)) :=
      hquad.mul_left _
    have hsplit : ∀ n : ℤ, Real.exp (-2 * π * (m * ((n : ℝ) + j / (2 * m)) ^ 2 -
        (2 * m - |j|) ^ 2 / (4 * m))) ≤
        Real.exp ((2 * π * ((2 * m - |j|) ^ 2 / (4 * m))) + 2 * π * m * (j / (2 * m)) ^ 2) *
          (Real.exp (-π * m * (n : ℝ) ^ 2) * Real.exp (2 * π * |j| * |(n : ℝ)|)) := by
      intro n
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h1 : -(n : ℝ) * j ≤ |(n : ℝ)| * |j| := by
        rw [show -(n : ℝ) * j = -((n : ℝ) * j) by ring, ← abs_mul]
        exact neg_le_abs _
      have h2 : m * ((n : ℝ) + j / (2 * m)) ^ 2 =
          m * (n : ℝ) ^ 2 + (n : ℝ) * j + m * (j / (2 * m)) ^ 2 := by
        field_simp [hm.ne']; ring
      have h3 : -2 * π * m * (j / (2 * m)) ^ 2 ≤ 2 * π * m * (j / (2 * m)) ^ 2 := by
        have : 0 ≤ 2 * π * m * (j / (2 * m)) ^ 2 := by positivity
        linarith
      have h4 : -2 * π * m * (n : ℝ) ^ 2 ≤ -π * m * (n : ℝ) ^ 2 := by
        have : 0 ≤ π * m * (n : ℝ) ^ 2 := by positivity
        linarith
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π)]
    refine h0.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
    split_ifs
    · positivity
    · exact hsplit n
  have hdecay : Filter.Tendsto (fun τ : ℍ ↦ C * Real.exp (-2 * π * d * τ.im))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
      Filter.tendsto_comap
    have harg : Filter.Tendsto (fun τ : ℍ ↦ -2 * π * d * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      him.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
  filter_upwards [hev] with τ hτ1
  have hs := summable_thetaPlus_term j hm τ.im_pos 0
  have h0val : thetaPlusTerm j m (τ : ℂ) 0 0 =
      cexp (2 * π * I * (τ : ℂ) * (j ^ 2 / (4 * m))) := by
    rw [thetaPlusTerm_def]; congr 1; push_cast; field_simp [hm.ne']; ring
  have hsplit_sum : thetaPlus j m (τ : ℂ) 0 - cexp (2 * π * I * (τ : ℂ) * (j ^ 2 / (4 * m))) =
      ∑' n : ℤ, if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n := by
    rw [thetaPlus_def, hs.tsum_eq_add_tsum_ite 0, h0val]; ring
  rw [hsplit_sum, norm_mul]
  have hnorm_qinv : ‖cexp (-2 * π * I * (τ : ℂ) * c)‖ = Real.exp (2 * π * c * τ.im) := by
    rw [Complex.norm_exp, show -2 * π * I * (τ : ℂ) * c =
        (((-(2 * π * c) : ℝ) : ℂ) * (τ : ℂ)) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]
    ring_nf
  have hnorm_term : ∀ n : ℤ,
      ‖if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n‖ ≤
        Real.exp (-2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im) *
          if n = 0 then (0 : ℝ) else
            Real.exp (-2 * π *
              (m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m))) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false, norm_thetaPlusTerm, Complex.zero_im, mul_zero, sub_zero,
        UpperHalfPlane.coe_im]
      have hge : (2 * m - |j|) ^ 2 / (4 * m) ≤ m * ((n : ℝ) + j / (2 * m)) ^ 2 := by
        have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have htri : 1 - |j| / (2 * m) ≤ |(n : ℝ) + j / (2 * m)| := by
          have h1 : |(n : ℝ)| - |j / (2 * m)| ≤ |(n : ℝ) + j / (2 * m)| :=
            abs_sub_abs_le_abs_add _ _
          have h2 : |j / (2 * m)| = |j| / (2 * m) := by
            rw [abs_div, abs_of_pos (mul_pos zero_lt_two hm)]
          linarith
        have hnonneg : 0 ≤ 1 - |j| / (2 * m) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        have hsq := pow_le_pow_left₀ hnonneg htri 2
        rw [sq_abs] at hsq
        calc
          (2 * m - |j|) ^ 2 / (4 * m) = m * (1 - |j| / (2 * m)) ^ 2 := by
            field_simp [hm.ne']; ring
          _ ≤ m * ((n : ℝ) + j / (2 * m)) ^ 2 := mul_le_mul_of_nonneg_left hsq hm.le
      have hdiff_nn : 0 ≤ m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m) :=
        sub_nonneg.mpr hge
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg,
        show -2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im +
            -2 * π * (m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m)) -
            (-2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2) =
          2 * π * (τ.im - 1) * (m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m))
        by ring]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hdiff_nn
  have hsumm_lhs : Summable fun n : ℤ ↦
      ‖if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n‖ :=
    (hsum_C.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_term
  have hle : ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n‖ ≤
      C * Real.exp (-2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im) := by
    calc
      ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n‖
        ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n‖ :=
          norm_tsum_le_tsum_norm hsumm_lhs
      _ ≤ ∑' n : ℤ, Real.exp (-2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im) *
            if n = 0 then (0 : ℝ) else
              Real.exp (-2 * π * (m * ((n : ℝ) + j / (2 * m)) ^ 2 - (2 * m - |j|) ^ 2 / (4 * m))) :=
          Summable.tsum_le_tsum hnorm_term hsumm_lhs (hsum_C.mul_left _)
      _ = C * Real.exp (-2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im) := by
          rw [tsum_mul_left]; dsimp only [C]; ring
  rw [hnorm_qinv]
  calc
    Real.exp (2 * π * c * τ.im) *
        ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else thetaPlusTerm j m (τ : ℂ) 0 n‖
      ≤ Real.exp (2 * π * c * τ.im) *
          (C * Real.exp (-2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im)) := by gcongr
    _ = C * (Real.exp (2 * π * c * τ.im) *
          Real.exp (-2 * π * ((2 * m - |j|) ^ 2 / (4 * m)) * τ.im)) := by ring
    _ = C * Real.exp (-2 * π * d * τ.im) := by
        rw [← Real.exp_add]; congr 2; dsimp only [d]; ring

/-- Cusp asymptotic for $\theta_{0,3}(\tau, 0) / \eta(\tau) - q^{-1/24} \to 0$ at $i\infty$. -/
theorem tendsto_thetaPlus_zero_three_div_eta_sub_atImInfty :
    Filter.Tendsto (fun τ : ℍ ↦
        thetaPlus 0 3 (τ : ℂ) 0 / ModularForm.eta (τ : ℂ) - cexp (-2 * π * I * (τ : ℂ) / 24))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hP_lim : Filter.Tendsto
      (fun τ : ℍ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)))
      UpperHalfPlane.atImInfty (nhds 1) := by
    have hq0 : Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ)))
        UpperHalfPlane.atImInfty (nhds 0) := by
      simpa [Function.Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
    simpa using
      TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq0 (by simpa using hq0)
  have hth_sub : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) / 24) * (thetaPlus 0 3 (τ : ℂ) 0 - 1))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have h := tendsto_thetaPlus_sub_zero_term (j := 0) (m := 3) (by norm_num) (by norm_num)
      (1 / 24 : ℝ) (by norm_num)
    refine h.congr fun τ ↦ ?_
    have hexp0 :
        cexp (2 * π * I * (τ : ℂ) * (((0 : ℝ) : ℂ) ^ 2 / (4 * ((3 : ℝ) : ℂ)))) = 1 := by
      simp
    rw [hexp0]
    congr 2; push_cast; ring
  have hnum : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) / 24) * (thetaPlus 0 3 (τ : ℂ) 0 - 1) -
        cexp (-2 * π * I * (τ : ℂ) / 24) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa using hth_sub.sub tendsto_qinv24_mul_eta_tprod_sub_one_atImInfty
  have hquot : Filter.Tendsto (fun τ : ℍ ↦
      (cexp (-2 * π * I * (τ : ℂ) / 24) * (thetaPlus 0 3 (τ : ℂ) 0 - 1) -
        cexp (-2 * π * I * (τ : ℂ) / 24) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1)) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa only [zero_div] using
      (show Filter.Tendsto (fun τ : ℍ ↦
        (cexp (-2 * π * I * (τ : ℂ) / 24) * (thetaPlus 0 3 (τ : ℂ) 0 - 1) -
          cexp (-2 * π * I * (τ : ℂ) / 24) *
            ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1)) /
          (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))))
        UpperHalfPlane.atImInfty (nhds ((0 : ℂ) / 1)) from hnum.div hP_lim one_ne_zero)
  refine hquot.congr fun τ ↦ ?_
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hP_ne : (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  have hexp_inv : cexp (-2 * π * I * (τ : ℂ) / 24) = (cexp (2 * π * I * (τ : ℂ) / 24))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hexp_ne : cexp (2 * π * I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [hexp_inv]
  field_simp [hP_ne, hexp_ne]
  ring

/-- Cusp decay for $\theta_{j,3}(\tau, 0) / \eta(\tau) \to 0$ at $i\infty$ for
$j \in \{1, 2, 3\}$. -/
theorem tendsto_thetaPlus_three_div_eta_atImInfty {j : ℝ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    Filter.Tendsto (fun τ : ℍ ↦ thetaPlus j 3 (τ : ℂ) 0 / ModularForm.eta (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hP_lim : Filter.Tendsto
      (fun τ : ℍ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)))
      UpperHalfPlane.atImInfty (nhds 1) := by
    have hq0 : Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ)))
        UpperHalfPlane.atImInfty (nhds 0) := by
      simpa [Function.Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
    simpa using
      TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq0 (by simpa using hq0)
  have hj_abs : |j| ≤ 3 := abs_le.mpr ⟨by linarith, hj3⟩
  have h_sub : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) / 24) *
        (thetaPlus j 3 (τ : ℂ) 0 - cexp (2 * π * I * (τ : ℂ) * (j ^ 2 / 12))))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hc : (1 / 24 : ℝ) < (2 * (3 : ℝ) - |j|) ^ 2 / (4 * 3) := by
      rw [abs_of_nonneg (by linarith)]; nlinarith
    have h := tendsto_thetaPlus_sub_zero_term (j := j) (m := 3) (by norm_num) hj_abs (1 / 24) hc
    refine h.congr fun τ ↦ ?_
    congr 2
    · push_cast; ring
    · congr 2; congr 1; push_cast; ring
  have hlead : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) / 24) * cexp (2 * π * I * (τ : ℂ) * (j ^ 2 / 12)))
      UpperHalfPlane.atImInfty (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hpow : 0 < j ^ 2 / 12 - 1 / 24 := by nlinarith
    have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
      Filter.tendsto_comap
    have harg : Filter.Tendsto (fun τ : ℍ ↦ -2 * π * (j ^ 2 / 12 - 1 / 24) * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      him.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    refine (Real.tendsto_exp_atBot.comp harg).congr fun τ ↦ ?_
    rw [← Complex.exp_add, Complex.norm_exp]
    dsimp only [Function.comp_def]
    congr 1
    rw [show -2 * π * I * (τ : ℂ) / 24 + 2 * π * I * (τ : ℂ) * ((j : ℂ) ^ 2 / 12) =
        (((2 * π * (j ^ 2 / 12 - 1 / 24) : ℝ) : ℂ) * (τ : ℂ)) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]
    ring
  have hnum : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) / 24) * thetaPlus j 3 (τ : ℂ) 0)
      UpperHalfPlane.atImInfty (nhds 0) := by
    have h := h_sub.add hlead
    simpa [mul_sub] using h
  have hquot : Filter.Tendsto (fun τ : ℍ ↦
      (cexp (-2 * π * I * (τ : ℂ) / 24) * thetaPlus j 3 (τ : ℂ) 0) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa only [zero_div] using
      (show Filter.Tendsto (fun τ : ℍ ↦
        (cexp (-2 * π * I * (τ : ℂ) / 24) * thetaPlus j 3 (τ : ℂ) 0) /
          (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))))
        UpperHalfPlane.atImInfty (nhds ((0 : ℂ) / 1)) from hnum.div hP_lim one_ne_zero)
  refine hquot.congr fun τ ↦ ?_
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hexp_inv : cexp (-2 * π * I * (τ : ℂ) / 24) = (cexp (2 * π * I * (τ : ℂ) / 24))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hexp_ne : cexp (2 * π * I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  rw [hexp_inv]
  field_simp [hexp_ne]

/-! ### Fourier linear independence of `\{\theta_{k,m} + \theta_{-k,m}\}_{0 \le k \le m}` -/

private lemma integral_thetaPlus_fourier (j : ℤ) {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (k : ℕ) (hdiff_lo : -(2 * (m : ℤ)) < j - k) (hdiff_hi : j - k < 2 * (m : ℤ)) :
    ∫ θ in -Real.pi..Real.pi,
        thetaPlus (j : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k : ℂ) * θ) =
      if j = (k : ℤ) then (2 * π : ℂ) * cexp (π * I * τ * (k : ℂ) ^ 2 / (2 * m)) else 0 := by
  have hm_R : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let f : ℤ → C(ℝ, ℂ) := fun n ↦
    ⟨fun θ : ℝ ↦
        cexp (2 * π * I * τ * m * ((n : ℂ) + (j : ℂ) / (2 * m)) ^ 2 +
          2 * π * I * m * ((n : ℂ) + (j : ℂ) / (2 * m)) * ((θ : ℂ) / π)) *
          cexp (-I * (k : ℂ) * θ),
      by fun_prop⟩
  have hf_term : ∀ n : ℤ, ∀ θ : ℝ, f n θ =
      thetaPlusTerm (j : ℝ) m τ ((θ : ℂ) / π) n * cexp (-I * (k : ℂ) * θ) := by
    intro n θ
    dsimp [f]; rw [thetaPlusTerm_def]; push_cast; rfl
  have hnorm : ∀ n : ℤ,
      ‖(f n).restrict (⟨Set.uIcc (-π) π, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ ≤
        ‖thetaPlusTerm (j : ℝ) m τ 0 n‖ := by
    intro n
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro ⟨θ, _⟩
    change ‖f n θ‖ ≤ _
    rw [hf_term n θ, norm_mul, norm_thetaPlusTerm, norm_thetaPlusTerm]
    have hre1 : (-I * (k : ℂ) * (θ : ℂ)).re = 0 := by
      rw [show -I * (k : ℂ) * (θ : ℂ) = (((-(k * θ) : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre1, Real.exp_zero, mul_one]
    have him : ((θ : ℂ) / π).im = 0 := by rw [← Complex.ofReal_div, Complex.ofReal_im]
    simp [him]
  have hsum_norm : Summable fun n : ℤ ↦
      ‖(f n).restrict (⟨Set.uIcc (-π) π, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    (summable_norm_thetaPlusTerm j hm_R hτ 0).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
  have h_eq : (fun θ : ℝ ↦
      thetaPlus (j : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k : ℂ) * θ)) =
      fun θ : ℝ ↦ ∑' n : ℤ, f n θ := by
    ext θ; rw [thetaPlus_def, ← tsum_mul_right]; exact tsum_congr fun n ↦ (hf_term n θ).symm
  rw [h_eq, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_norm]
  have hterm : ∀ n : ℤ, ∫ θ in -Real.pi..Real.pi, f n θ =
      if 2 * (m : ℤ) * n + j - k = 0 then
        (2 * π : ℂ) * cexp (2 * π * I * τ * m * (n + (j : ℂ) / (2 * m)) ^ 2)
      else 0 := by
    intro n
    have hfn : (fun θ : ℝ ↦ f n θ) = fun θ : ℝ ↦
        cexp (2 * π * I * τ * m * (n + (j : ℂ) / (2 * m)) ^ 2) *
          cexp (((2 * (m : ℤ) * n + j - k : ℤ) : ℂ) * (θ : ℂ) * I) := by
      ext θ; rw [hf_term n θ, thetaPlusTerm_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast
      field_simp [hpi, show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne']; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      TauCeti.integral_cexp_intCast_mul_mul_I (2 * (m : ℤ) * n + j - k), mul_ite, mul_zero]
    exact if_congr Iff.rfl (by ring) rfl
  simp_rw [hterm]
  by_cases hjk : j = (k : ℤ)
  · have huniq : ∀ n : ℤ, (2 * (m : ℤ) * n + j - k = 0 ↔ n = 0) := fun n ↦ by
      have hm0 : (m : ℤ) ≠ 0 := by omega
      constructor
      · intro h
        have hmul : (2 * (m : ℤ)) * n = 0 := by linarith [show j = (k : ℤ) from hjk]
        exact (mul_eq_zero.mp hmul).resolve_left (by omega)
      · rintro rfl; linarith [show j = (k : ℤ) from hjk]
    simp_rw [huniq]
    rw [tsum_eq_single (0 : ℤ) (fun n hn ↦ by simp [hn])]
    simp only [hjk, ↓reduceIte, Int.cast_zero, zero_add]
    congr 2
    field_simp [show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne']
    push_cast
    ring
  · simp only [hjk, ↓reduceIte]
    have hzero : ∀ n : ℤ, 2 * (m : ℤ) * n + j - k ≠ 0 := fun n h ↦ by
      have hdiff : j - k = -(2 * (m : ℤ) * n) := by linarith
      have hn0 : n = 0 := by
        rcases le_or_gt n (-1) with hn1 | hn1
        · nlinarith
        · rcases le_or_gt 1 n with hn2 | hn2
          · nlinarith
          · omega
      rw [hn0, mul_zero, neg_zero] at hdiff
      exact hjk (sub_eq_zero.mp hdiff)
    simp [hzero]

private lemma integral_thetaPlus_symm_fourier {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (k k₀ : Fin (m + 1)) :
    (∫ θ in -Real.pi..Real.pi,
        thetaPlus (k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ)) +
      ∫ θ in -Real.pi..Real.pi,
        thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ) =
      if k = k₀ then
        (if k₀.1 = 0 ∨ k₀.1 = m then (4 * π : ℂ) else (2 * π : ℂ)) *
          cexp (π * I * τ * (k₀.1 : ℂ) ^ 2 / (2 * m))
      else 0 := by
  have hm_R : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
  have hk0_le : k₀.1 ≤ m := Nat.lt_succ_iff.mp k₀.2
  have h1 := integral_thetaPlus_fourier (k.1 : ℤ) hm hτ k₀.1 (by omega) (by omega)
  have h2_m (hkm : k.1 = m) : thetaPlus (-k : ℝ) m τ = thetaPlus (m : ℝ) m τ := by
    ext w
    rw [hkm, show (-(m : ℝ)) = (m : ℝ) + 2 * ((-1 : ℤ) : ℝ) * m by push_cast; ring]
    exact thetaPlus_shift_index (m : ℝ) hm_R.ne' (-1) τ w
  by_cases hkk0 : k = k₀
  · subst hkk0
    simp only [↓reduceIte]
    by_cases hk00 : k.1 = 0
    · simp only [hk00, Nat.cast_zero, Int.cast_zero, neg_zero, ↓reduceIte, true_or] at h1 ⊢
      rw [h1]; ring
    · by_cases hkm : k.1 = m
      · rw [h2_m hkm]
        have h1' := integral_thetaPlus_fourier (m : ℤ) hm hτ m (by omega) (by omega)
        simp only [Int.cast_natCast, ↓reduceIte] at h1'
        simp only [hkm, ↓reduceIte, or_true]
        rw [h1']; ring
      · have h2 : ∫ θ in -Real.pi..Real.pi,
            thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k.1 : ℂ) * θ) =
            if (-(k.1 : ℤ) : ℤ) = (k.1 : ℤ) then
              (2 * π : ℂ) * cexp (π * I * τ * (k.1 : ℂ) ^ 2 / (2 * m)) else 0 := by
          simpa using integral_thetaPlus_fourier (-(k.1 : ℤ)) hm hτ k.1 (by omega) (by omega)
        have hne_neg : -(k.1 : ℤ) ≠ (k.1 : ℤ) := by omega
        simp only [Int.cast_natCast, ↓reduceIte] at h1
        simp only [hne_neg, ↓reduceIte] at h2
        simp only [hk00, hkm, or_self, ↓reduceIte]
        rw [h1, h2, add_zero]
  · simp only [hkk0, ↓reduceIte]
    have hne1 : (k.1 : ℤ) ≠ (k₀.1 : ℤ) := fun h ↦ hkk0 (Fin.ext (by exact_mod_cast h))
    simp only [Int.cast_natCast, hne1, ↓reduceIte] at h1
    by_cases hkm : k.1 = m
    · have hne_m : (m : ℤ) ≠ (k₀.1 : ℤ) := by omega
      rw [h2_m hkm]
      have h1' := integral_thetaPlus_fourier (m : ℤ) hm hτ k₀.1 (by omega) (by omega)
      simp only [Int.cast_natCast, hne_m, ↓reduceIte] at h1'
      rw [hkm, h1', zero_add]
    · have h2 : ∫ θ in -Real.pi..Real.pi,
          thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ) =
          if (-(k.1 : ℤ) : ℤ) = (k₀.1 : ℤ) then
            (2 * π : ℂ) * cexp (π * I * τ * (k₀.1 : ℂ) ^ 2 / (2 * m)) else 0 := by
        simpa using integral_thetaPlus_fourier (-(k.1 : ℤ)) hm hτ k₀.1 (by omega) (by omega)
      have hne2 : -(k.1 : ℤ) ≠ (k₀.1 : ℤ) := by omega
      simp only [hne2, ↓reduceIte] at h2
      rw [h1, h2, add_zero]

/-- Fourier linear independence of $\{[\theta_{k,m} + \theta_{-k,m}](\tau, \cdot)\}_{0 \le k \le m}$
for $m \in \mathbb{N}_+$ and $\mathrm{Im}\,\tau > 0$. -/
theorem eq_zero_of_sum_thetaPlus_symm_eq_zero {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (c : Fin (m + 1) → ℂ)
    (hc : ∀ z : ℂ,
      ∑ k : Fin (m + 1), c k * (thetaPlus (k : ℝ) m τ z + thetaPlus (-k : ℝ) m τ z) = 0) :
    ∀ k : Fin (m + 1), c k = 0 := by
  have hm_R : (0 : ℝ) < m := by exact_mod_cast hm
  intro k₀
  have hint0 : ∫ θ in -Real.pi..Real.pi,
      (∑ k : Fin (m + 1), c k * (thetaPlus (k : ℝ) m τ ((θ : ℂ) / π) +
        thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π))) * cexp (-I * (k₀.1 : ℂ) * θ) = 0 := by
    simp [hc]
  have hint_sum : ∫ θ in -Real.pi..Real.pi,
      (∑ k : Fin (m + 1), c k * (thetaPlus (k : ℝ) m τ ((θ : ℂ) / π) +
        thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π))) * cexp (-I * (k₀.1 : ℂ) * θ) =
      ∑ k : Fin (m + 1), c k *
        ((∫ θ in -Real.pi..Real.pi,
            thetaPlus (k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ)) +
          ∫ θ in -Real.pi..Real.pi,
            thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ)) := by
    have hrewrite : (fun θ : ℝ ↦ (∑ k : Fin (m + 1), c k *
        (thetaPlus (k : ℝ) m τ ((θ : ℂ) / π) + thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π))) *
        cexp (-I * (k₀.1 : ℂ) * θ)) =
        fun θ : ℝ ↦ ∑ k : Fin (m + 1), c k *
          (thetaPlus (k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ) +
            thetaPlus (-k : ℝ) m τ ((θ : ℂ) / π) * cexp (-I * (k₀.1 : ℂ) * θ)) := by
      ext θ; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrewrite, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
      · exact ((Continuous.mul ((differentiable_thetaPlus_z _ hm_R.ne' hτ).continuous.comp
            (by fun_prop)) (by fun_prop)).intervalIntegrable _ _)
      · exact ((Continuous.mul ((differentiable_thetaPlus_z _ hm_R.ne' hτ).continuous.comp
            (by fun_prop)) (by fun_prop)).intervalIntegrable _ _)
    · intro k _
      exact ((Continuous.mul continuous_const (Continuous.add
        (Continuous.mul ((differentiable_thetaPlus_z _ hm_R.ne' hτ).continuous.comp
          (by fun_prop)) (by fun_prop))
        (Continuous.mul ((differentiable_thetaPlus_z _ hm_R.ne' hτ).continuous.comp
          (by fun_prop)) (by fun_prop)))).intervalIntegrable _ _)
  rw [hint_sum] at hint0
  simp_rw [integral_thetaPlus_symm_fourier hm hτ _ k₀] at hint0
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    at hint0
  simp only [↓reduceIte] at hint0
  have hfac_ne : (if k₀.1 = 0 ∨ k₀.1 = m then (4 * π : ℂ) else (2 * π : ℂ)) *
      cexp (π * I * τ * (k₀.1 : ℂ) ^ 2 / (2 * m)) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    split_ifs <;> simp [Real.pi_ne_zero]
  exact (mul_eq_zero.mp hint0).resolve_right hfac_ne

end Papers.arxiv_2210_02280
