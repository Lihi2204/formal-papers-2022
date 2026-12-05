module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A New Proof For
   The Transformation Laws of Theta Functions", arXiv:2207.12806,
   https://arxiv.org/abs/2207.12806. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Jacobi Theta Functions: Definitions, Shift Bridges, and Inversion Laws

This module defines the four classical Jacobi theta functions $\theta_1, \theta_2, \theta_3,
\theta_4$ as bilateral series on $\mathbb{C} \times \mathbb{C}$, bridges $\theta_3$ to
Mathlib's `jacobiTheta₂` and $-\theta_1$ to `UpperHalfPlane.jacobiOddTheta`, establishes their
half-period shift identities, summability on the upper half-plane, the sine series and
periodicity/inversion laws (1) and (2) for $\theta_1$, and the quasi-periodicity and inversion
identity `(*)` for $\theta_3$.

## Main declarations

- `theta1`, `theta2`, `theta3`, `theta4`: the four Jacobi theta functions, with `theta3` as an
  abbreviation for `jacobiTheta₂`.
- `theta4_eq_shift_theta3`, `theta2_eq_shift_theta3`, `theta1_eq_shift_theta3`,
  `theta1_eq_neg_jacobiOddTheta`: exact shift bridges to `theta3` and
  `UpperHalfPlane.jacobiOddTheta`.
- `summable_theta1_term`, `hasSum_theta1`, `summable_theta2_term`, `hasSum_theta2`,
  `summable_theta4_term`, `hasSum_theta4`: summability and `HasSum` statements for
  $\mathrm{Im}\,\tau > 0$.
- `theta1_eq_two_mul_tsum_sin`, `theta1_neg_left`, `theta1_zero`, `theta1_add_right_int`,
  `theta1_inv_tau`: sine series, oddness, horizontal integer shift law (1), and inversion law (2)
  for $\theta_1$.
- `theta3_neg_left`, `theta3_add_right_two`, `theta3_add_right_two_mul`, `theta3_add_left_one`,
  `theta3_add_left_int_tau_add_int`, `theta3_inv_tau`: periodicity, lattice quasi-periodicity, and
  inversion formula `(*)` for $\theta_3$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_12806

open Complex
open scoped Real UpperHalfPlane

/-! ### Definitions and Series Expansions -/

/-- The first Jacobi theta function $\theta_1(z, \tau)$, defined by
$-i \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i (n + 1/2)^2 \tau + (2n + 1)\pi i z}$. -/
def theta1 (z τ : ℂ) : ℂ :=
  -Complex.I * ∑' n : ℤ, (-1 : ℂ) ^ n *
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      (2 * (n : ℂ) + 1) * π * Complex.I * z)

/-- Defining series expansion of `theta1`. -/
theorem theta1_def (z τ : ℂ) :
    theta1 z τ = -Complex.I * ∑' n : ℤ, (-1 : ℂ) ^ n *
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (n : ℂ) + 1) * π * Complex.I * z) := by
  rfl

/-- The second Jacobi theta function $\theta_2(z, \tau)$, defined by
$\sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau + (2n + 1)\pi i z}$. -/
def theta2 (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
    (2 * (n : ℂ) + 1) * π * Complex.I * z)

/-- Defining series expansion of `theta2`. -/
theorem theta2_def (z τ : ℂ) :
    theta2 z τ = ∑' n : ℤ, cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      (2 * (n : ℂ) + 1) * π * Complex.I * z) := by
  rfl

/-- The third Jacobi theta function $\theta_3(z, \tau)$, identified with Mathlib's
`jacobiTheta₂ z τ`. -/
abbrev theta3 (z τ : ℂ) : ℂ := jacobiTheta₂ z τ

/-- Series expansion of `theta3`:
$\theta_3(z, \tau) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 \tau + 2n\pi i z}$. -/
theorem theta3_eq_series (z τ : ℂ) :
    theta3 z τ = ∑' n : ℤ,
      cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z) := by
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term]
  congr 1
  ring

/-- The fourth Jacobi theta function $\theta_4(z, \tau)$, defined by
$\sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 \tau + 2n\pi i z}$. -/
def theta4 (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n *
    cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z)

/-- Defining series expansion of `theta4`. -/
theorem theta4_def (z τ : ℂ) :
    theta4 z τ = ∑' n : ℤ, (-1 : ℂ) ^ n *
      cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z) := by
  rfl

/-! ### Exact Shift Bridges and Summability -/

private lemma neg_one_zpow_eq_cexp (n : ℤ) :
    (-1 : ℂ) ^ n = cexp ((n : ℂ) * (π * Complex.I)) := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Bridge relating $\theta_4$ to a half-period shift of $\theta_3$:
$\theta_4(z, \tau) = \theta_3(z + 1/2, \tau)$. -/
theorem theta4_eq_shift_theta3 (z τ : ℂ) :
    theta4 z τ = theta3 (z + 1 / 2) τ := by
  rw [theta4_def, theta3_eq_series]
  refine tsum_congr fun n ↦ ?_
  rw [neg_one_zpow_eq_cexp, ← Complex.exp_add]
  congr 1
  ring

/-- Bridge relating $\theta_2$ to a half-period shift of $\theta_3$:
$\theta_2(z, \tau) = e^{\pi i \tau / 4 + \pi i z} \theta_3(z + \tau/2, \tau)$. -/
theorem theta2_eq_shift_theta3 (z τ : ℂ) :
    theta2 z τ = cexp (π * Complex.I * τ / 4 + π * Complex.I * z) * theta3 (z + τ / 2) τ := by
  rw [theta2_def, theta3_eq_series, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Bridge relating $\theta_1$ to a half-period shift of $\theta_3$:
$\theta_1(z, \tau) = -i e^{\pi i \tau / 4 + \pi i z} \theta_3(z + (\tau + 1)/2, \tau)$. -/
theorem theta1_eq_shift_theta3 (z τ : ℂ) :
    theta1 z τ =
      -Complex.I * cexp (π * Complex.I * τ / 4 + π * Complex.I * z) *
        theta3 (z + (τ + 1) / 2) τ := by
  rw [theta1_def, theta3_eq_series, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp_rw [neg_one_zpow_eq_cexp, ← Complex.exp_add]
  congr 1
  ring

/-- Bridge identifying $\theta_1(z, \tau)$ with $-\vartheta(\tau, z)$ for $\tau \in \mathbb{H}$,
where $\vartheta$ is `UpperHalfPlane.jacobiOddTheta`. -/
theorem theta1_eq_neg_jacobiOddTheta (z : ℂ) (τ : ℍ) :
    theta1 z (τ : ℂ) = -τ.jacobiOddTheta z := by
  rw [theta1_eq_shift_theta3, UpperHalfPlane.jacobiOddTheta_def]
  have hexp :
      cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) =
        Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) := by
    have hadd :
        π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2) =
          π / 2 * Complex.I + (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) := by
      ring
    rw [hadd, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have harg : z + (1 + (τ : ℂ)) / 2 = z + ((τ : ℂ) + 1) / 2 := by ring
  rw [hexp, harg]
  ring

private lemma summable_theta1_term_iff (z τ : ℂ) :
    Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n *
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (n : ℂ) + 1) * π * Complex.I * z)) ↔ 0 < τ.im := by
  have hterm :
      (fun n : ℤ ↦ (-1 : ℂ) ^ n *
        cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          (2 * (n : ℂ) + 1) * π * Complex.I * z)) =
        fun n : ℤ ↦ cexp (π * Complex.I * τ / 4 + π * Complex.I * z) *
          jacobiTheta₂_term n (z + (τ + 1) / 2) τ := by
    ext n
    simp_rw [jacobiTheta₂_term, neg_one_zpow_eq_cexp, ← Complex.exp_add]
    congr 1
    ring
  rw [hterm, summable_mul_left_iff (Complex.exp_ne_zero _), summable_jacobiTheta₂_term_iff]

/-- Summability of the bilateral series defining `theta1` when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta1_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n *
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (n : ℂ) + 1) * π * Complex.I * z) :=
  (summable_theta1_term_iff z τ).mpr hτ

/-- `HasSum` representation of `theta1 z τ` for $\mathrm{Im}\,\tau > 0$. -/
theorem hasSum_theta1 (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ -Complex.I * ((-1 : ℂ) ^ n *
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (n : ℂ) + 1) * π * Complex.I * z))) (theta1 z τ) := by
  rw [theta1_def]
  exact (summable_theta1_term z hτ).hasSum.mul_left (-Complex.I)

/-- Summability of the bilateral series defining `theta2` when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta2_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      (2 * (n : ℂ) + 1) * π * Complex.I * z) := by
  have hterm :
      (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (n : ℂ) + 1) * π * Complex.I * z)) =
        fun n : ℤ ↦ cexp (π * Complex.I * τ / 4 + π * Complex.I * z) *
          jacobiTheta₂_term n (z + τ / 2) τ := by
    ext n
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    ring
  rw [hterm, summable_mul_left_iff (Complex.exp_ne_zero _), summable_jacobiTheta₂_term_iff]
  exact hτ

/-- `HasSum` representation of `theta2 z τ` for $\mathrm{Im}\,\tau > 0$. -/
theorem hasSum_theta2 (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      (2 * (n : ℂ) + 1) * π * Complex.I * z)) (theta2 z τ) := by
  rw [theta2_def]
  exact (summable_theta2_term z hτ).hasSum

/-- Summability of the bilateral series defining `theta4` when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_theta4_term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n *
      cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z) := by
  have hterm :
      (fun n : ℤ ↦ (-1 : ℂ) ^ n *
        cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z)) =
        fun n : ℤ ↦ jacobiTheta₂_term n (z + 1 / 2) τ := by
    ext n
    rw [jacobiTheta₂_term, neg_one_zpow_eq_cexp, ← Complex.exp_add]
    congr 1
    ring
  rw [hterm, summable_jacobiTheta₂_term_iff]
  exact hτ

/-- `HasSum` representation of `theta4 z τ` for $\mathrm{Im}\,\tau > 0$. -/
theorem hasSum_theta4 (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n *
      cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z)) (theta4 z τ) := by
  rw [theta4_def]
  exact (summable_theta4_term z hτ).hasSum

/-! ### Properties of $\theta_1$ -/

private lemma theta1_pair_term (z τ : ℂ) (m : ℕ) :
    (-Complex.I * ((-1 : ℂ) ^ (m : ℤ) *
      cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (m : ℂ) + 1) * π * Complex.I * z))) +
    (-Complex.I * ((-1 : ℂ) ^ (-((m : ℤ) + 1)) *
      cexp (π * Complex.I * ((-((m : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * τ +
        (2 * (-((m : ℤ) + 1) : ℂ) + 1) * π * Complex.I * z))) =
      2 * ((-1 : ℂ) ^ m * cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ) *
        Complex.sin ((2 * (m : ℂ) + 1) * π * z)) := by
  have hneg_pow : (-1 : ℂ) ^ (-((m : ℤ) + 1)) = -((-1 : ℂ) ^ m) := by
    rw [zpow_neg, zpow_add₀ (by norm_num), zpow_one, zpow_natCast, mul_neg_one, inv_neg,
      ← inv_pow, inv_neg, inv_one]
  have hsq : ((-((m : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 = ((m : ℂ) + 1 / 2) ^ 2 := by
    push_cast
    ring
  have hlin : (2 * (-((m : ℤ) + 1) : ℂ) + 1) * π * Complex.I * z =
      -((2 * (m : ℂ) + 1) * π * Complex.I * z) := by
    push_cast
    ring
  have hexp_pos :
      cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ + (2 * (m : ℂ) + 1) * π * Complex.I * z) =
        cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ) *
          cexp ((2 * (m : ℂ) + 1) * π * Complex.I * z) :=
    Complex.exp_add _ _
  have hexp_neg :
      cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ - (2 * (m : ℂ) + 1) * π * Complex.I * z) =
        cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ) *
          cexp (-((2 * (m : ℂ) + 1) * π * Complex.I * z)) := by
    rw [sub_eq_add_neg, Complex.exp_add]
  rw [zpow_natCast, hneg_pow, hsq, hlin, ← sub_eq_add_neg, hexp_pos, hexp_neg, Complex.sin]
  have ha1 : -((2 * (m : ℂ) + 1) * π * z) * Complex.I =
      -((2 * (m : ℂ) + 1) * π * Complex.I * z) := by ring
  have ha2 : (2 * (m : ℂ) + 1) * π * z * Complex.I =
      (2 * (m : ℂ) + 1) * π * Complex.I * z := by ring
  rw [ha1, ha2]
  ring

/-- Sine-series expansion of $\theta_1(z, \tau)$ for $\mathrm{Im}\,\tau > 0$:
$\theta_1(z, \tau) = 2 \sum_{m=0}^{\infty} (-1)^m q^{(m+1/2)^2} \sin((2m+1)\pi z)$. -/
theorem theta1_eq_two_mul_tsum_sin (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 z τ = 2 * ∑' m : ℕ, (-1 : ℂ) ^ m *
      cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ) *
      Complex.sin ((2 * (m : ℂ) + 1) * π * z) := by
  have hpair := (hasSum_theta1 z hτ).nat_add_neg_add_one
  have hsum : HasSum (fun m : ℕ ↦
        -Complex.I * ((-1 : ℂ) ^ (m : ℤ) *
          cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
            (2 * (m : ℂ) + 1) * π * Complex.I * z)) +
        -Complex.I * ((-1 : ℂ) ^ (-((m : ℤ) + 1)) *
          cexp (π * Complex.I * ((-((m : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * τ +
            (2 * (-((m : ℤ) + 1) : ℂ) + 1) * π * Complex.I * z))) (theta1 z τ) := by
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one] using hpair
  have hcongr :
      (fun m : ℕ ↦
        -Complex.I * ((-1 : ℂ) ^ (m : ℤ) *
          cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
            (2 * (m : ℂ) + 1) * π * Complex.I * z)) +
        -Complex.I * ((-1 : ℂ) ^ (-((m : ℤ) + 1)) *
          cexp (π * Complex.I * ((-((m : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * τ +
            (2 * (-((m : ℤ) + 1) : ℂ) + 1) * π * Complex.I * z))) =
        fun m : ℕ ↦ 2 * ((-1 : ℂ) ^ m *
          cexp (π * Complex.I * ((m : ℂ) + 1 / 2) ^ 2 * τ) *
          Complex.sin ((2 * (m : ℂ) + 1) * π * z)) :=
    funext (theta1_pair_term z τ)
  rw [← hsum.tsum_eq, hcongr, tsum_mul_left]

/-- Oddness of $\theta_1$ in $z$: $\theta_1(-z, \tau) = -\theta_1(z, \tau)$. -/
@[simp]
theorem theta1_neg_left (z τ : ℂ) : theta1 (-z) τ = -theta1 z τ := by
  rw [theta1_def, theta1_def, ← mul_neg, ← tsum_neg,
    ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hneg : (-1 : ℂ) ^ (-1 - n : ℤ) = -((-1 : ℂ) ^ n) := by
    rw [show (-1 - n : ℤ) = -(1 + n) by ring, zpow_neg, zpow_add₀ (by norm_num), zpow_one,
      neg_one_mul, inv_neg, ← inv_zpow, inv_neg, inv_one]
  rw [Equiv.subLeft_apply, hneg, neg_mul]
  congr 2
  push_cast
  ring

/-- Vanishing of $\theta_1$ at $z = 0$: $\theta_1(0, \tau) = 0$. -/
@[simp]
theorem theta1_zero (τ : ℂ) : theta1 0 τ = 0 :=
  CharZero.eq_neg_self_iff.mp (by simpa using theta1_neg_left 0 τ)

/-- Equation (1) for $\theta_1$: $\theta_1(z, \tau + m) = e^{\pi i m / 4} \theta_1(z, \tau)$ for
all $m \in \mathbb{Z}$. -/
theorem theta1_add_right_int (z τ : ℂ) (m : ℤ) :
    theta1 z (τ + m) = cexp (π * Complex.I * m / 4) * theta1 z τ := by
  rw [theta1_def, theta1_def, mul_left_comm _ (-Complex.I)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have heven : ∃ t : ℤ, n ^ 2 + n = 2 * t := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  rcases heven with ⟨t, ht⟩
  have hunit : cexp (π * Complex.I * (((n : ℂ) ^ 2 + (n : ℂ)) * (m : ℂ))) = 1 := by
    have hcast : ((n : ℂ) ^ 2 + (n : ℂ)) * (m : ℂ) = 2 * ((t * m : ℤ) : ℂ) := by
      exact_mod_cast (by rw [ht]; ring : (n ^ 2 + n) * m = 2 * (t * m))
    rw [hcast, show π * Complex.I * (2 * ((t * m : ℤ) : ℂ)) =
        ((t * m : ℤ) : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hexp :
      cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + (m : ℂ)) +
        (2 * (n : ℂ) + 1) * π * Complex.I * z) =
      cexp (π * Complex.I * (((n : ℂ) ^ 2 + (n : ℂ)) * (m : ℂ))) *
        cexp (π * Complex.I * (m : ℂ) / 4 +
          (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
            (2 * (n : ℂ) + 1) * π * Complex.I * z)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp, hunit, one_mul, Complex.exp_add, mul_left_comm ((-1 : ℂ) ^ n)]

/-- Equation (2) for $\theta_1$: for $\tau \in \mathbb{H}$ and $z \in \mathbb{C}$,
$\theta_1(z/\tau, -1/\tau) = -i(-i\tau)^{1/2} e^{\pi i z^2/\tau} \theta_1(z, \tau)$. -/
theorem theta1_inv_tau (z : ℂ) (τ : ℍ) :
    theta1 (z / τ) (-1 / (τ : ℂ)) =
      -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) * theta1 z (τ : ℂ) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ))
  let w : ℂ := z + ((τ : ℂ) + 1) / 2
  have hfe :
      jacobiTheta₂ (w / τ) (-1 / (τ : ℂ)) =
        (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
          jacobiTheta₂ w τ := by
    have h := jacobiTheta₂_functional_equation w (τ : ℂ)
    rw [one_div, mul_assoc] at h
    have he := congrArg (fun x ↦ (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
      cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) * x) h
    have hinv_pow :
        (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ hpow
    have hinv_exp :
        cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
          cexp (-π * Complex.I * w ^ 2 / (τ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : π * Complex.I * w ^ 2 / (τ : ℂ) + -π * Complex.I * w ^ 2 / (τ : ℂ) = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    calc
      jacobiTheta₂ (w / τ) (-1 / (τ : ℂ))
          = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
              ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
              (cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
                cexp (-π * Complex.I * w ^ 2 / (τ : ℂ))) *
              jacobiTheta₂ (w / τ) (-1 / (τ : ℂ)) := by
            rw [hinv_pow, hinv_exp, mul_one, one_mul]
      _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
            (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
              (cexp (-π * Complex.I * w ^ 2 / (τ : ℂ)) *
                jacobiTheta₂ (w / τ) (-1 / (τ : ℂ)))) := by ring
      _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
            jacobiTheta₂ w τ := by rw [← he]
  have hshift : z / τ + (-1 / (τ : ℂ) + 1) / 2 = w / τ + (-1 / (τ : ℂ)) := by
    dsimp [w]
    field_simp
    ring
  rw [theta1_eq_shift_theta3, theta1_eq_shift_theta3]
  change
    -Complex.I * cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (z / τ)) *
        jacobiTheta₂ (z / τ + (-1 / (τ : ℂ) + 1) / 2) (-1 / (τ : ℂ)) =
      -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        (-Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) *
          jacobiTheta₂ w τ)
  rw [hshift, jacobiTheta₂_add_left', hfe]
  have hexp_id :
      cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (z / τ)) *
          (cexp (-π * Complex.I * (-1 / (τ : ℂ) + 2 * (w / τ))) *
            cexp (π * Complex.I * w ^ 2 / (τ : ℂ))) =
        (-Complex.I) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
          cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) := by
    have hmi : -Complex.I = cexp (-(π / 2 * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hmi, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [w]
    field_simp
    ring
  calc
    -Complex.I * cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (z / τ)) *
        (cexp (-π * Complex.I * (-1 / (τ : ℂ) + 2 * (w / τ))) *
          ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * w ^ 2 / (τ : ℂ)) *
            jacobiTheta₂ w τ))
        = -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            (cexp (π * Complex.I * (-1 / (τ : ℂ)) / 4 + π * Complex.I * (z / τ)) *
              (cexp (-π * Complex.I * (-1 / (τ : ℂ) + 2 * (w / τ))) *
                cexp (π * Complex.I * w ^ 2 / (τ : ℂ)))) * jacobiTheta₂ w τ := by ring
    _ = -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          ((-Complex.I) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
            cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z)) * jacobiTheta₂ w τ := by
          rw [hexp_id]
    _ = -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
          (-Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * z) *
            jacobiTheta₂ w τ) := by ring

/-! ### Properties of $\theta_3$ -/

/-- Evenness of $\theta_3$ in $z$: $\theta_3(-z, \tau) = \theta_3(z, \tau)$. -/
theorem theta3_neg_left (z τ : ℂ) : theta3 (-z) τ = theta3 z τ :=
  jacobiTheta₂_neg_left z τ

/-- Periodicity of $\theta_3$ in $\tau$ with period $2$:
$\theta_3(z, \tau + 2) = \theta_3(z, \tau)$. -/
theorem theta3_add_right_two (z τ : ℂ) : theta3 z (τ + 2) = theta3 z τ :=
  jacobiTheta₂_add_right z τ

/-- Periodicity of $\theta_3$ in $\tau$ under even integer shifts:
$\theta_3(z, \tau + 2m) = \theta_3(z, \tau)$ for all $m \in \mathbb{Z}$. -/
theorem theta3_add_right_two_mul (z τ : ℂ) (m : ℤ) :
    theta3 z (τ + 2 * (m : ℂ)) = theta3 z τ := by
  rw [theta3_eq_series, theta3_eq_series]
  refine tsum_congr fun n ↦ ?_
  have hunit : cexp (π * Complex.I * (n : ℂ) ^ 2 * (2 * (m : ℂ))) = 1 := by
    have harg : π * Complex.I * (n : ℂ) ^ 2 * (2 * (m : ℂ)) =
        ((n ^ 2 * m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hexp :
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ + 2 * (m : ℂ)) + 2 * (n : ℂ) * π * Complex.I * z) =
        cexp (π * Complex.I * (n : ℂ) ^ 2 * (2 * (m : ℂ))) *
          cexp (π * Complex.I * (n : ℂ) ^ 2 * τ + 2 * (n : ℂ) * π * Complex.I * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp, hunit, one_mul]

/-- Periodicity of $\theta_3$ in $z$ with period $1$:
$\theta_3(z + 1, \tau) = \theta_3(z, \tau)$. -/
theorem theta3_add_left_one (z τ : ℂ) : theta3 (z + 1) τ = theta3 z τ :=
  jacobiTheta₂_add_left z τ

/-- Lattice quasi-periodicity of $\theta_3$ in $z$:
$\theta_3(z + m\tau + n, \tau) = e^{-\pi i m^2 \tau - 2\pi i m z} \theta_3(z, \tau)$ for all
$m, n \in \mathbb{Z}$. -/
theorem theta3_add_left_int_tau_add_int (z τ : ℂ) (m n : ℤ) :
    theta3 (z + m * τ + n) τ =
      cexp (-π * Complex.I * (m : ℂ) ^ 2 * τ - 2 * π * Complex.I * (m : ℂ) * z) *
        theta3 z τ := by
  rw [theta3_eq_series, theta3_eq_series]
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hunit : cexp (2 * (k : ℂ) * π * Complex.I * (n : ℂ)) = 1 := by
    have harg : 2 * (k : ℂ) * π * Complex.I * (n : ℂ) =
        ((k * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [Equiv.coe_addRight, ← Complex.exp_add]
  have hexp :
      cexp (π * Complex.I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * π * Complex.I * (z + m * τ + n)) =
        cexp (2 * (k : ℂ) * π * Complex.I * (n : ℂ)) *
          cexp (-π * Complex.I * (m : ℂ) ^ 2 * τ - 2 * π * Complex.I * (m : ℂ) * z +
            (π * Complex.I * (((k + m : ℤ) : ℂ) ^ 2) * τ +
              2 * ((k + m : ℤ) : ℂ) * π * Complex.I * z)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, hunit, one_mul]

/-- Equation `(*)` for $\theta_3$: for $\tau \in \mathbb{H}$ and $z \in \mathbb{C}$,
$\theta_3(z/\tau, -1/\tau) = (-i\tau)^{1/2} e^{\pi i z^2/\tau} \theta_3(z, \tau)$. -/
theorem theta3_inv_tau (z : ℂ) (τ : ℍ) :
    theta3 (z / τ) (-1 / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 z (τ : ℂ) := by
  have hpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero))
  have h := jacobiTheta₂_functional_equation z (τ : ℂ)
  change
    theta3 z (τ : ℂ) =
      1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (-π * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 (z / τ) (-1 / (τ : ℂ)) at h
  have he := congrArg (fun x ↦ (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
    cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) * x) h
  have hinv_pow :
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ hpow
  have hinv_exp :
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        cexp (-π * Complex.I * z ^ 2 / (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : π * Complex.I * z ^ 2 / (τ : ℂ) + -π * Complex.I * z ^ 2 / (τ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc
    theta3 (z / τ) (-1 / (τ : ℂ))
        = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
            (cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
              cexp (-π * Complex.I * z ^ 2 / (τ : ℂ))) *
            theta3 (z / τ) (-1 / (τ : ℂ)) := by
          rw [hinv_pow, hinv_exp, mul_one, one_mul]
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
          (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            cexp (-π * Complex.I * z ^ 2 / (τ : ℂ)) *
              theta3 (z / τ) (-1 / (τ : ℂ))) := by
          rw [one_div]
          ring
    _ = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 z (τ : ℂ) := by
          rw [← he]

end Papers.arxiv_2207_12806

end
