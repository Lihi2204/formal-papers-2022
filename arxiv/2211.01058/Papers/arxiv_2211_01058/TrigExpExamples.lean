module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Brier, David Naccache, Ofer
   Yifrach-Stav, "A Note on the Ramanujan Machine", arXiv:2211.01058,
   https://arxiv.org/abs/2211.01058. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_01058.Preamble
public import Papers.arxiv_2211_01058.SeriesEngine

import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trigonometric, Hyperbolic, and Exponential Continued-Fraction Identities

This file formalizes all 27 trigonometric/hyperbolic (`cot`, `coth`, `tan`, `tanh`),
exponential-logarithmic/`artanh`, and exponential-cancellation zeta/Catalan continued-fraction
identities from Section 3 of Brier, Naccache, and Yifrach-Stav, *A Note on the Ramanujan Machine*
(`arXiv:2211.01058v1`), under standard Lean axioms.

For the 24 identities satisfying Section 3's initial-condition assumption `f(0) = 0`, we prove
`HasSum (ramanujanTerm f g) L`, `ramanujanLimit f g = L`, convergence of `(ramanujanRealGCF f
g).dens n / (ramanujanRealGCF f g).nums n` to `L`, and convergence of `(ramanujanRealGCF f g).convs`
to `L⁻¹` (`L ≠ 0`). For the 3 exponential-decay entries with `f(0) ≠ 0` and `g(0) = e⁰ = 1`, we
prove `HasSum` and `ramanujanLimit f g = L`, convergence of the normalized `b₀ = f(1) g(1)`
continued fraction `ramanujanPreambleGCF` to `L⁻¹` (reciprocal convergents to `L`), and the exact
`L⁻¹ + f(0) e⁻¹` shifted limits of `ramanujanRealGCF f g`.

## Main declarations

* **Quadratic `g(v) = c (v² + v) + d` identities (8)**:
  `ramanujan_tanh_pow_two_sqrt_two_quad_add_one`, `ramanujan_tan_pow_four_one_sub_sqrt_two_quad`,
  `ramanujan_tan_pow_six_twenty_nine_quad_add_one`, `ramanujan_tanh_pow_four_sqrt_two_quad_add_two`,
  `ramanujan_tanh_pow_six_sqrt_two_quad_add_two`, `ramanujan_tanh_pow_eight_sqrt_two_quad_add_two`,
  `ramanujan_tan_pow_ten_one_sub_sqrt_two_quad`, `ramanujan_tanh_pow_twelve_sqrt_two_quad_add_two`.
* **Linear-denominator and single-quadratic `cot` / `coth` / `tanh` identities (5)**:
  `ramanujan_coth_pi_cubic_add_four`, `ramanujan_cot_sqrt_two_pi_cubic_add_three`,
  `ramanujan_coth_sqrt_two_pi_even_cubic_add_two`, `ramanujan_coth_sqrt_two_pi_monic_cubic_add_two`,
  `ramanujan_tanh_sqrt_seven_pi_cubic_add_three`.
* **Exponential-logarithmic and `artanh` identities (5)**:
  `ramanujan_exp_neg_quad_two_three_one`, `ramanujan_exp_neg_linear_two_add_one`,
  `ramanujan_exp_neg_linear_two_add_three`, `ramanujan_exp_neg_quad_two_add_one`,
  `ramanujan_exp_neg_nine_mul_id`.
* **Exponential-cancellation Riemann zeta and Catalan identities (9)**:
  `ramanujan_exp_two_neg_eight_pow_three`, `ramanujan_exp_two_neg_eight_quad_sq`,
  `ramanujan_exp_two_neg_two_add_one_sq`, `ramanujan_exp_two_neg_add_two_sq`,
  `ramanujan_exp_two_neg_two_four_mul_add_one_sq`, `ramanujan_exp_two_neg_quad_one_one_sq`,
  `ramanujan_exp_two_neg_add_one_fourth`, `ramanujan_exp_two_neg_two_quad_two_one_sq`,
  `ramanujan_exp_two_neg_quad_four_three_sq`.

## Source correspondence

* Section 3 displayed output list (`main.tex`):
  lines 365, 367, 403, 429, 431, 433, 435, 437 (Section 1); lines 369, 371, 373, 393, 395
  (Section 2); lines 385, 397, 399, 401, 425 (Section 3); lines 407, 409, 411, 413, 415, 417, 419,
  421, 423 (Section 4).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2211_01058

/-! ### Private Convergence Bridges and Shared Algebraic/Analytic Helpers -/

private theorem full_ramanujan_bridge {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0) (hg : ∀ n : ℕ, g n ≠ 0)
    (hS : HasSum (ramanujanTerm f g) L) (hL : L ≠ 0) :
    HasSum (ramanujanTerm f g) L ∧
      ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  obtain ⟨hlim, htend, hconv⟩ := hasSum_ramanujanTerm_bridge hf0 hf hg hS
  exact ⟨hS, hlim, htend, hconv hL⟩

private theorem pos_ramanujan_bridge {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, 0 < f ((n : ℝ) + 1)) (hg : ∀ n : ℕ, 0 < g n)
    (hS : HasSum (ramanujanTerm f g) L) :
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have hterm_pos : ∀ n : ℕ, 0 < ramanujanTerm f g n := fun n ↦ by
    rw [ramanujanTerm_def]
    have hg0 : 0 < g 0 := by simpa using hg 0
    have hgn : 0 < g n := hg n
    have hgn1 : 0 < g ((n : ℝ) + 1) := by simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
    have hfn1 : 0 < f ((n : ℝ) + 1) := hf n
    positivity
  have hle : ∑ i ∈ Finset.range 1, ramanujanTerm f g i ≤ L := by
    rw [← hS.tsum_eq]
    exact hS.summable.sum_le_tsum (Finset.range 1) fun i _ ↦ (hterm_pos i).le
  rw [Finset.sum_range_one] at hle
  have hL_pos : 0 < L := lt_of_lt_of_le (hterm_pos 0) hle
  exact full_ramanujan_bridge hf0 (fun n ↦ (hf n).ne') (fun n ↦ (hg n).ne') hS hL_pos.ne'

private theorem rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

private theorem rpow_five_halves {x : ℝ} (hx : 0 < x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rw [show ((5 : ℝ) / 2) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_natCast,
    Real.sqrt_eq_rpow]

private theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

private theorem log_eight_eq : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num

private theorem log_sixteen_eq : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num

private theorem sqrt_two_powers :
    (Real.sqrt 2) ^ 2 = 2 ∧ (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 4 = 4 ∧ (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 6 = 8 ∧ (Real.sqrt 2) ^ 7 = 8 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 8 = 16 ∧ (Real.sqrt 2) ^ 9 = 16 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 10 = 32 ∧ (Real.sqrt 2) ^ 11 = 32 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 12 = 64 ∧ (Real.sqrt 2) ^ 13 = 64 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 14 = 128 ∧ (Real.sqrt 2) ^ 15 = 128 * Real.sqrt 2 ∧
      (Real.sqrt 2) ^ 16 = 256 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h2
  have h4 : (Real.sqrt 2) ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * h2
  have h5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h4
  have h6 : (Real.sqrt 2) ^ 6 = 8 := by linear_combination 4 * h2 + Real.sqrt 2 ^ 2 * h4
  have h7 : (Real.sqrt 2) ^ 7 = 8 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h6
  have h8 : (Real.sqrt 2) ^ 8 = 16 := by linear_combination 8 * h2 + Real.sqrt 2 ^ 2 * h6
  have h9 : (Real.sqrt 2) ^ 9 = 16 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h8
  have h10 : (Real.sqrt 2) ^ 10 = 32 := by linear_combination 16 * h2 + Real.sqrt 2 ^ 2 * h8
  have h11 : (Real.sqrt 2) ^ 11 = 32 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h10
  have h12 : (Real.sqrt 2) ^ 12 = 64 := by linear_combination 32 * h2 + Real.sqrt 2 ^ 2 * h10
  have h13 : (Real.sqrt 2) ^ 13 = 64 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h12
  have h14 : (Real.sqrt 2) ^ 14 = 128 := by linear_combination 64 * h2 + Real.sqrt 2 ^ 2 * h12
  have h15 : (Real.sqrt 2) ^ 15 = 128 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h14
  have h16 : (Real.sqrt 2) ^ 16 = 256 := by linear_combination 128 * h2 + Real.sqrt 2 ^ 2 * h14
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

private theorem sqrt_two_ne_int (k : ℤ) : Real.sqrt 2 ≠ (k : ℝ) := by
  intro hk
  have hsqR : (k : ℝ) ^ 2 = 2 := by rw [← hk, Real.sq_sqrt (by norm_num)]
  have hsq : k ^ 2 = 2 := by exact_mod_cast hsqR
  rcases le_or_gt k 1 with h1 | h1
  · rcases le_or_gt (-1) k with h2 | h2
    · nlinarith
    · have hm : k ≤ -2 := by omega
      nlinarith
  · have hp : 2 ≤ k := by omega
    nlinarith

/-! ### Private Simple-Pole Difference Series -/

private theorem hasSum_inv_nat_add_sub_succ {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + s) - 1 / ((n : ℝ) + (s + 1))) (1 / s) := by
  have hs1 : ∀ m : ℕ, s ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs2 : ∀ m : ℕ, s + 1 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  convert hasSum_inv_add_sub_inv_add hs1 hs2 using 1
  rw [real_digamma_add_one_of_pos hs]; ring

private theorem hasSum_inv_nat_add_one_sub_add_two :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
  convert hasSum_inv_nat_add_sub_succ (s := 1) zero_lt_one using 1
  · ext n; norm_num
  · norm_num

private theorem hasSum_inv_nat_add_one_sub_add_three :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3)) (3 / 2) := by
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) (1 / 2) := by
    convert hasSum_inv_nat_add_sub_succ (s := 2) (by norm_num) using 1
    ext n; norm_num
  convert hasSum_inv_nat_add_one_sub_add_two.add h2 using 1
  · ext n; ring
  · norm_num

private theorem hasSum_inv_nat_add_one_sub_add_four :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 4)) (11 / 6) := by
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) (1 / 3) := by
    convert hasSum_inv_nat_add_sub_succ (s := 3) (by norm_num) using 1
    ext n; norm_num
  convert hasSum_inv_nat_add_one_sub_add_three.add h2 using 1
  · ext n; ring
  · norm_num

private theorem hasSum_inv_nat_add_one_sub_scaled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - a / (a * (n : ℝ) + b))
      (Real.digamma (b / a) + Real.eulerMascheroniConstant) := by
  have hs1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs2 : ∀ m : ℕ, b / a ≠ -(m : ℝ) := fun m ↦ by
    have hpos : 0 < b / a := div_pos hb ha
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 := real_digamma_nat_add_one 0
  simp only [Nat.cast_zero, zero_add, harmonic_zero, Rat.cast_zero, zero_sub] at hd1
  convert hasSum_inv_add_sub_inv_add hs1 hs2 using 1
  · ext n
    have hda : a ≠ 0 := ha.ne'
    have hdb : a * (n : ℝ) + b ≠ 0 := by positivity
    have hdc : (n : ℝ) + b / a ≠ 0 := by positivity
    field_simp
  · rw [hd1]; ring

private theorem hasSum_inv_nat_add_one_sub_two_div_two_mul_add_three :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 2 / (2 * (n : ℝ) + 3)) (2 - 2 * Real.log 2) := by
  convert hasSum_inv_nat_add_one_sub_scaled (a := 2) (b := 3) (by norm_num) (by norm_num) using 1
  rw [real_digamma_three_halves]; ring

private theorem hasSum_inv_nat_add_one_sub_four_div_four_mul_add_five :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 4 / (4 * (n : ℝ) + 5))
      (4 - Real.pi / 2 - 3 * Real.log 2) := by
  convert hasSum_inv_nat_add_one_sub_scaled (a := 4) (b := 5) (by norm_num) (by norm_num) using 1
  rw [real_digamma_five_quarters]; ring

private theorem hasSum_inv_nat_add_one_sub_four_div_four_mul_add_seven :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 4 / (4 * (n : ℝ) + 7))
      (4 / 3 + Real.pi / 2 - 3 * Real.log 2) := by
  convert hasSum_inv_nat_add_one_sub_scaled (a := 4) (b := 7) (by norm_num) (by norm_num) using 1
  rw [real_digamma_seven_quarters]; ring

/-! ### Section 1. Eight Quadratic `g(v) = c (v² + v) + d` Identities -/

private def quadG (c d v : ℝ) : ℝ :=
  c * (v ^ 2 + v) + d

private theorem hasSum_quadG_base {c d S : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ n : ℕ, quadG c d n ≠ 0) (hS : HasSum (fun n : ℕ ↦ 1 / quadG c d n) S) :
    HasSum (fun n : ℕ ↦
        1 / (((n : ℝ) + 1) ^ (2 * 0) * quadG c d n * quadG c d ((n : ℝ) + 1)))
      ((S - 1 / d) / (2 * d)) ∧
      HasSum (fun n : ℕ ↦
          1 / (((n : ℝ) + 1) ^ 2 * quadG c d n * quadG c d ((n : ℝ) + 1)))
        ((realZeta 2 - c * (2 * d - c) * ((S - 1 / d) / (2 * d)) - c ^ 2 * (S / (2 * c))) /
          d ^ 2) := by
  have htel_raw := (hasSum_half_shift_linear_quad_sub (d / c - 1 / 4)).div_const c
  have htel :
      HasSum (fun n : ℕ ↦
          (c * ((n : ℝ) + 1) ^ 2 - d) / (quadG c d n * quadG c d ((n : ℝ) + 1)))
        (1 / (2 * d)) := by
    convert htel_raw using 1
    · ext n
      have hgn : quadG c d n ≠ 0 := hg n
      have hgn1 : quadG c d ((n : ℝ) + 1) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
      have hq0 : ((n : ℝ) + 1 / 2) ^ 2 + (d / c - 1 / 4) = quadG c d n / c := by
        dsimp only [quadG]; field_simp [hc]; ring
      have hq1 : ((n : ℝ) + 3 / 2) ^ 2 + (d / c - 1 / 4) = quadG c d ((n : ℝ) + 1) / c := by
        dsimp only [quadG]; field_simp [hc]; ring
      rw [hq0, hq1]; field_simp [hc, hgn, hgn1]; dsimp only [quadG]; ring
    · rw [show (1 / 2 : ℝ) ^ 2 + (d / c - 1 / 4) = d / c by ring]; field_simp [hc, hd]
  have hshift : HasSum (fun n : ℕ ↦ 1 / quadG c d ((n : ℝ) + 1)) (S - 1 / d) := by
    convert (hasSum_nat_add_iff' 1).mpr hS using 1
    · ext n; push_cast; rfl
    · simp [quadG]
  have havg :
      HasSum (fun n : ℕ ↦
          (c * ((n : ℝ) + 1) ^ 2 + d) / (quadG c d n * quadG c d ((n : ℝ) + 1)))
        (S - 1 / (2 * d)) := by
    convert (hS.add hshift).div_const 2 using 1
    · ext n
      have hgn : quadG c d n ≠ 0 := hg n
      have hgn1 : quadG c d ((n : ℝ) + 1) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
      field_simp [hgn, hgn1]; dsimp only [quadG]; ring
    · field_simp [hd]; ring
  have hJ0 :
      HasSum (fun n : ℕ ↦
          1 / (((n : ℝ) + 1) ^ (2 * 0) * quadG c d n * quadG c d ((n : ℝ) + 1)))
        ((S - 1 / d) / (2 * d)) := by
    convert (havg.sub htel).div_const (2 * d) using 1
    · ext n
      have hgn : quadG c d n ≠ 0 := hg n
      have hgn1 : quadG c d ((n : ℝ) + 1) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
      simp only [Nat.mul_zero, pow_zero, one_mul]; field_simp [hd, hgn, hgn1]; ring
    · field_simp [hd]; ring
  have hJneg1 :
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (quadG c d n * quadG c d ((n : ℝ) + 1)))
        (S / (2 * c)) := by
    convert (havg.add htel).div_const (2 * c) using 1
    · ext n
      have hgn : quadG c d n ≠ 0 := hg n
      have hgn1 : quadG c d ((n : ℝ) + 1) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
      field_simp [hc, hgn, hgn1]; ring
    · ring
  refine ⟨hJ0, ?_⟩
  have hz2 := hasSum_realZeta (k := 2) (by decide)
  convert ((hz2.sub (hJ0.mul_left (c * (2 * d - c)))).sub (hJneg1.mul_left (c ^ 2))).div_const
      (d ^ 2) using 1
  ext n
  have hu : (n : ℝ) + 1 ≠ 0 := by positivity
  have hgn : quadG c d n ≠ 0 := hg n
  have hgn1 : quadG c d ((n : ℝ) + 1) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
  simp only [Nat.mul_zero, pow_zero, one_mul]
  field_simp [hu, hgn, hgn1, hd]; dsimp only [quadG]; ring

private theorem hasSum_quadG_step {c d J₂ J₁ : ℝ} (m : ℕ) (hd : d ≠ 0)
    (hg : ∀ n : ℕ, quadG c d n ≠ 0)
    (h₂ : HasSum (fun n : ℕ ↦
        1 / (((n : ℝ) + 1) ^ (2 * m) * quadG c d n * quadG c d ((n : ℝ) + 1))) J₂)
    (h₁ : HasSum (fun n : ℕ ↦
        1 / (((n : ℝ) + 1) ^ (2 * (m + 1)) * quadG c d n * quadG c d ((n : ℝ) + 1))) J₁) :
    HasSum (fun n : ℕ ↦
        1 / (((n : ℝ) + 1) ^ (2 * (m + 2)) * quadG c d n * quadG c d ((n : ℝ) + 1)))
      ((realZeta (2 * (m + 2)) - c * (2 * d - c) * J₁ - c ^ 2 * J₂) / d ^ 2) := by
  have hz := hasSum_realZeta (k := 2 * (m + 2)) (by omega)
  convert ((hz.sub (h₁.mul_left (c * (2 * d - c)))).sub (h₂.mul_left (c ^ 2))).div_const
      (d ^ 2) using 1
  ext n
  let u : ℝ := (n : ℝ) + 1
  have hu : u ≠ 0 := by positivity
  have hw : u ^ (2 * m) ≠ 0 := by positivity
  have hgn : quadG c d n ≠ 0 := hg n
  have hgn1 : quadG c d u ≠ 0 := by simpa [u, Nat.cast_add, Nat.cast_one] using hg (n + 1)
  change 1 / (u ^ (2 * (m + 2)) * quadG c d n * quadG c d u) =
    (1 / u ^ (2 * (m + 2)) -
        c * (2 * d - c) * (1 / (u ^ (2 * (m + 1)) * quadG c d n * quadG c d u)) -
      c ^ 2 * (1 / (u ^ (2 * m) * quadG c d n * quadG c d u))) / d ^ 2
  rw [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
    pow_add u (2 * m) 4, pow_add u (2 * m) 2]
  field_simp [hu, hw, hgn, hgn1, hd]; dsimp only [u, quadG]; ring

private theorem hasSum_ramanujanTerm_quadG {c d J L : ℝ} (m : ℕ)
    (hJ : HasSum (fun n : ℕ ↦
        1 / (((n : ℝ) + 1) ^ (2 * m) * quadG c d n * quadG c d ((n : ℝ) + 1))) J)
    (hL : d ^ 2 * J = L) :
    HasSum (ramanujanTerm (fun v ↦ v ^ (2 * m)) (fun v ↦ c * (v ^ 2 + v) + d)) L := by
  rw [← hL]
  convert hJ.mul_left (d ^ 2) using 1
  ext n; rw [ramanujanTerm_def]; dsimp only [quadG]; ring

private theorem neg_sqrt_two_quad_bridge {k : ℕ} {L : ℝ} (hk : 4 ≤ k)
    (hS : HasSum (ramanujanTerm (fun v ↦ v ^ k)
      (fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v))) L) :
    let f : ℝ → ℝ := fun v ↦ v ^ k
    let g : ℝ → ℝ := fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  let f : ℝ → ℝ := fun v ↦ v ^ k
  let g : ℝ → ℝ := fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : 7 / 5 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), hs2]
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), hs2]
  have hg_neg_succ : ∀ m : ℕ, g ((m : ℝ) + 1) ≤ -(2 * Real.sqrt 2 - 1) := fun m ↦ by
    dsimp only [g]
    have hquad : 2 ≤ ((m : ℝ) + 1) ^ 2 + ((m : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have hg_ne : ∀ n : ℕ, g n ≠ 0 := fun n ↦ by
    cases n with
    | zero => dsimp [g]; norm_num
    | succ m => have hle := hg_neg_succ m; rw [Nat.cast_add, Nat.cast_one]; linarith
  have hshift := (hasSum_nat_add_iff' 1).mpr hS
  rw [Finset.sum_range_one] at hshift
  have hdom := (hasSum_inv_nat_add_two_pow (k := 2) (by decide)).mul_left (1 / 12)
  have htail_le : L - ramanujanTerm f g 0 ≤ 1 / 12 * (realZeta 2 - 1) := by
    rw [← hshift.tsum_eq, ← hdom.tsum_eq]
    refine hshift.summable.tsum_le_tsum (fun m ↦ ?_) hdom.summable
    rw [ramanujanTerm_def]
    have hg0 : g 0 ^ 2 = 1 := by dsimp [g]; norm_num
    have hc1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hg0, hc1, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    have hg1 := hg_neg_succ m
    have hg2 : g ((m : ℝ) + 2) ≤ -(2 * Real.sqrt 2 - 1) := by
      simpa [add_assoc, one_add_one_eq_two] using hg_neg_succ (m + 1)
    have hprod_ge : 3 ≤ g ((m : ℝ) + 1) * g ((m : ℝ) + 2) := by
      have hmul : (2 * Real.sqrt 2 - 1) ^ 2 ≤ g ((m : ℝ) + 1) * g ((m : ℝ) + 2) := by nlinarith
      nlinarith
    have hpow_ge : 4 * ((m : ℝ) + 2) ^ 2 ≤ f ((m : ℝ) + 2) := by
      dsimp only [f]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (by nlinarith : 4 * ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 2) ^ 4).trans
        (pow_le_pow_right₀ (by linarith) hk)
    have hden_pos : 0 < f ((m : ℝ) + 2) * g ((m : ℝ) + 1) * g ((m : ℝ) + 2) := by
      have hfpos : 0 < f ((m : ℝ) + 2) := lt_of_lt_of_le (by positivity) hpow_ge
      nlinarith
    rw [mul_one_div, div_le_div_iff₀ hden_pos (by positivity)]
    have hmul_den :
        12 * ((m : ℝ) + 2) ^ 2 ≤ f ((m : ℝ) + 2) * (g ((m : ℝ) + 1) * g ((m : ℝ) + 2)) := by
      nlinarith [sq_nonneg ((m : ℝ) + 2)]
    nlinarith
  have hterm0 : ramanujanTerm f g 0 < -1 / 2 := by
    have hd_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith
    have ht0 : ramanujanTerm f g 0 = -1 / (2 * Real.sqrt 2 - 1) := by
      rw [ramanujanTerm_def]; dsimp only [f, g]
      rw [show ((0 : ℕ) : ℝ) = 0 by norm_num, zero_add, one_pow,
        show (1 - Real.sqrt 2 * (0 ^ 2 + 0)) ^ 2 = (1 : ℝ) by ring,
        show (1 : ℝ) * (1 - Real.sqrt 2 * (0 ^ 2 + 0)) * (1 - Real.sqrt 2 * (1 ^ 2 + 1)) =
          -(2 * Real.sqrt 2 - 1) by ring]
      field_simp [hd_pos.ne']
    rw [ht0, div_lt_div_iff₀ hd_pos (by norm_num)]; linarith
  rw [realZeta_two] at htail_le
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  exact full_ramanujan_bridge (zero_pow (by omega)) (fun n ↦ by dsimp [f]; positivity) hg_ne hS
    (by linarith : L < 0).ne

/-- Continued-fraction and infinite-series evaluation for `f(v) = v²` and
`g(v) = √2 (v² + v) + 1`. -/
theorem ramanujan_tanh_pow_two_sqrt_two_quad_add_one :
    let f : ℝ → ℝ := fun v ↦ v ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.sqrt 2 * (v ^ 2 + v) + 1
    let L : ℝ :=
      (Real.pi ^ 2 * (Real.sqrt 2 - 4) - 30 * Real.sqrt 2 + 36 +
          3 * Real.pi * (3 * Real.sqrt 2 - 2) * Real.sqrt (2 * Real.sqrt 2 - 1) *
            Real.tanh (1 / 2 * Real.sqrt (2 * Real.sqrt 2 - 1) * Real.pi)) /
        (6 * (Real.sqrt 2 - 4))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  dsimp only
  obtain ⟨hs2, hs3, hs4, _⟩ := sqrt_two_powers
  have hrad_pos : 0 < 2 * Real.sqrt 2 - 1 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), hs2]
  let b : ℝ := Real.sqrt (2 * Real.sqrt 2 - 1) / 2
  have hb : b ≠ 0 := by positivity
  have hbsq : b ^ 2 = (2 * Real.sqrt 2 - 1) / 4 := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt hrad_pos.le]; norm_num
  have hg_pos : ∀ n : ℕ, 0 < Real.sqrt 2 * ((n : ℝ) ^ 2 + (n : ℝ)) + 1 := fun n ↦ by positivity
  have hc : Real.sqrt 2 ≠ 0 := by positivity
  have hden : Real.sqrt 2 - 4 ≠ 0 := by nlinarith [hs2]
  have h4 : 4 - Real.sqrt 2 ≠ 0 := by nlinarith [hs2]
  have hS_inv :
      HasSum (fun n : ℕ ↦ 1 / quadG (Real.sqrt 2) 1 n)
        (Real.pi * Real.sqrt (2 * Real.sqrt 2 - 1) *
          Real.tanh (1 / 2 * Real.sqrt (2 * Real.sqrt 2 - 1) * Real.pi) / (4 - Real.sqrt 2)) := by
    convert (hasSum_inv_nat_add_half_sq_add_sq hb).div_const (Real.sqrt 2) using 1
    · ext n; dsimp only [quadG]
      have hq : ((n : ℝ) + 1 / 2) ^ 2 + b ^ 2 =
          (Real.sqrt 2 * ((n : ℝ) ^ 2 + (n : ℝ)) + 1) / Real.sqrt 2 := by
        rw [hbsq]; field_simp [hc]; ring_nf; rw [hs2]; ring
      rw [hq]; field_simp [hc, (hg_pos n).ne']
    · dsimp only [b]
      rw [show Real.pi * (Real.sqrt (2 * Real.sqrt 2 - 1) / 2) =
        1 / 2 * Real.sqrt (2 * Real.sqrt 2 - 1) * Real.pi by ring]
      field_simp [h4, hc, (by positivity : Real.sqrt (2 * Real.sqrt 2 - 1) ≠ 0)]
      rw [Real.sq_sqrt hrad_pos.le]; ring_nf; rw [hs2]; ring
  obtain ⟨_, hJ1⟩ := hasSum_quadG_base hc one_ne_zero (fun n ↦ (hg_pos n).ne') hS_inv
  refine pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) hg_pos
    (hasSum_ramanujanTerm_quadG 1 hJ1 ?_)
  rw [realZeta_two]
  field_simp [hden, h4, hc]; ring_nf; rw [hs2, hs3, hs4]; ring

private theorem quadG_neg_sqrt_two_ne_zero (n : ℕ) :
    quadG (-Real.sqrt 2) 1 n ≠ 0 := by
  dsimp only [quadG]
  cases n with
  | zero => norm_num
  | succ m =>
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : 1 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), hs2]
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith

private theorem hasSum_inv_quadG_neg_sqrt_two_one :
    HasSum (fun n : ℕ ↦ 1 / quadG (-Real.sqrt 2) 1 n)
      (-(Real.pi * Real.tan (1 / 2 * Real.sqrt (2 * Real.sqrt 2 + 1) * Real.pi)) /
        (Real.sqrt 2 * Real.sqrt (2 * Real.sqrt 2 + 1))) := by
  let b : ℝ := Real.sqrt (2 * Real.sqrt 2 + 1) / 2
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hrad_pos : 0 < 2 * Real.sqrt 2 + 1 := by positivity
  have hb : b ≠ 0 := by positivity
  have hbZ : ∀ k : ℤ, b ≠ (k : ℝ) + 1 / 2 := by
    intro k hk
    have hgt1 : 1 < Real.sqrt (2 * Real.sqrt 2 + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (2 * Real.sqrt 2 + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hlt3 : Real.sqrt (2 * Real.sqrt 2 + 1) < 3 := by
      have h9 : 2 * Real.sqrt 2 + 1 < 9 := by nlinarith
      calc Real.sqrt (2 * Real.sqrt 2 + 1) < Real.sqrt (3 ^ 2) :=
            Real.sqrt_lt_sqrt hrad_pos.le (by linarith)
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hb_gt : 1 / 2 < b := by dsimp [b]; linarith
    have hb_lt : b < 3 / 2 := by dsimp [b]; linarith
    have hkZ0 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have hkZ1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hbsq : b ^ 2 = (2 * Real.sqrt 2 + 1) / 4 := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt hrad_pos.le]; norm_num
  convert (hasSum_inv_nat_add_half_sq_sub_sq hb hbZ).div_const (-Real.sqrt 2) using 1
  · ext n
    have hc : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
    have hgn : quadG (-Real.sqrt 2) 1 n ≠ 0 := quadG_neg_sqrt_two_ne_zero n
    dsimp only [quadG] at hgn ⊢
    have hq : ((n : ℝ) + 1 / 2) ^ 2 - b ^ 2 =
        (-Real.sqrt 2 * ((n : ℝ) ^ 2 + (n : ℝ)) + 1) / (-Real.sqrt 2) := by
      rw [hbsq]; field_simp [hc]; ring_nf; rw [hs2]; ring
    rw [hq]; field_simp [hc, hgn]
  · rw [show Real.pi * b = 1 / 2 * Real.sqrt (2 * Real.sqrt 2 + 1) * Real.pi by dsimp [b]; ring]
    dsimp only [b]
    field_simp [hs2_pos.ne', (by positivity : Real.sqrt (2 * Real.sqrt 2 + 1) ≠ 0)]

/-- Continued-fraction and infinite-series evaluation for `f(v) = v⁴` and
`g(v) = 1 - √2 (v² + v)`. -/
theorem ramanujan_tan_pow_four_one_sub_sqrt_two_quad :
    let f : ℝ → ℝ := fun v ↦ v ^ 4
    let g : ℝ → ℝ := fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v)
    let L : ℝ :=
      -4 * Real.sqrt 2 + Real.pi ^ 4 / 90 +
        Real.pi ^ 2 * (3 * Real.sqrt 2 + 5) / (6 * Real.sqrt 2 + 3) - 5 -
        (27 * Real.sqrt 2 + 38) * Real.pi *
            Real.tan (1 / 2 * Real.sqrt (2 * Real.sqrt 2 + 1) * Real.pi) /
          (2 * (2 * Real.sqrt 2 + 1) ^ ((3 : ℝ) / 2))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  dsimp only
  obtain ⟨hs2, hs3, hs4, hs5, hs6, _⟩ := sqrt_two_powers
  obtain ⟨hJ0, hJ1⟩ := hasSum_quadG_base (neg_ne_zero.mpr (by positivity)) one_ne_zero
    quadG_neg_sqrt_two_ne_zero hasSum_inv_quadG_neg_sqrt_two_one
  have hJ2 := hasSum_quadG_step 0 one_ne_zero quadG_neg_sqrt_two_ne_zero hJ0 hJ1
  refine neg_sqrt_two_quad_bridge (by decide) ?_
  rw [show ramanujanTerm (fun v ↦ v ^ 4) (fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v)) =
      ramanujanTerm (fun v ↦ v ^ (2 * 2)) (fun v ↦ -Real.sqrt 2 * (v ^ 2 + v) + 1) by
    ext n; rw [ramanujanTerm_def, ramanujanTerm_def]; ring]
  refine hasSum_ramanujanTerm_quadG 2 hJ2 ?_
  rw [realZeta_two, realZeta_four, rpow_three_halves (by positivity)]
  field_simp [(by positivity : 6 * Real.sqrt 2 + 3 ≠ 0),
    (by positivity : 2 * Real.sqrt 2 + 1 ≠ 0),
    (by positivity : Real.sqrt (2 * Real.sqrt 2 + 1) ≠ 0),
    (by positivity : Real.sqrt 2 ≠ 0)]
  ring_nf; simp only [hs2, hs3, hs4, hs5, hs6]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v⁶` and
`g(v) = 29 (v² + v) + 1`. -/
theorem ramanujan_tan_pow_six_twenty_nine_quad_add_one :
    let f : ℝ → ℝ := fun v ↦ v ^ 6
    let g : ℝ → ℝ := fun v ↦ 29 * (v ^ 2 + v) + 1
    let L : ℝ :=
      Real.pi ^ 6 / 945 + 87 * Real.pi ^ 4 / 10 + 306124 * Real.pi ^ 2 / 3 - 478731681 / 2 +
        15895741 / 10 * Real.pi * Real.sqrt 29 * Real.tan (5 * Real.pi / (2 * Real.sqrt 29))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  dsimp only
  have hs29 : (Real.sqrt 29) ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  let b : ℝ := 5 / (2 * Real.sqrt 29)
  have hb : b ≠ 0 := by positivity
  have hbZ : ∀ k : ℤ, b ≠ (k : ℝ) + 1 / 2 := by
    intro k hk
    have h5 : (5 : ℝ) < Real.sqrt 29 := by
      calc (5 : ℝ) = Real.sqrt (5 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 29 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hb_pos : 0 < b := by positivity
    have hb_lt : b < 1 / 2 := by dsimp [b]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hkZ1 : -1 < 2 * k := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (k : ℝ))
    have hkZ2 : 2 * k < 0 := by exact_mod_cast (by linarith : 2 * (k : ℝ) < 0)
    omega
  have hbsq : b ^ 2 = 25 / 116 := by dsimp [b]; rw [div_pow, mul_pow, hs29]; norm_num
  have hg_pos : ∀ n : ℕ, 0 < 29 * ((n : ℝ) ^ 2 + (n : ℝ)) + 1 := fun n ↦ by positivity
  have hS_inv :
      HasSum (fun n : ℕ ↦ 1 / quadG 29 1 n)
        ((Real.pi * Real.tan (Real.pi * b) / (2 * b)) / 29) := by
    convert (hasSum_inv_nat_add_half_sq_sub_sq hb hbZ).div_const 29 using 1
    ext n; dsimp only [quadG]
    rw [show ((n : ℝ) + 1 / 2) ^ 2 - b ^ 2 = (29 * ((n : ℝ) ^ 2 + (n : ℝ)) + 1) / 29 by
      rw [hbsq]; ring]
    field_simp [(hg_pos n).ne']
  obtain ⟨hJ0, hJ1⟩ := hasSum_quadG_base (by norm_num) one_ne_zero
    (fun n ↦ (hg_pos n).ne') hS_inv
  have hJ2 := hasSum_quadG_step 0 one_ne_zero (fun n ↦ (hg_pos n).ne') hJ0 hJ1
  have hJ3 := hasSum_quadG_step 1 one_ne_zero (fun n ↦ (hg_pos n).ne') hJ1 hJ2
  refine pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) hg_pos
    (hasSum_ramanujanTerm_quadG 3 hJ3 ?_)
  rw [realZeta_two, realZeta_four, realZeta_six,
    show Real.pi * b = 5 * Real.pi / (2 * Real.sqrt 29) by dsimp [b]; ring]
  dsimp only [b]
  field_simp [(by positivity : Real.sqrt 29 ≠ 0)]; ring

private theorem quadG_sqrt_two_two_pos (n : ℕ) :
    0 < Real.sqrt 2 * ((n : ℝ) ^ 2 + (n : ℝ)) + 2 := by positivity

private theorem hasSum_inv_quadG_sqrt_two_two :
    HasSum (fun n : ℕ ↦ 1 / quadG (Real.sqrt 2) 2 n)
      (Real.pi * Real.sqrt (4 * Real.sqrt 2 - 1) *
        Real.tanh (1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi) / (8 - Real.sqrt 2)) := by
  let b : ℝ := Real.sqrt (4 * Real.sqrt 2 - 1) / 2
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 2 ≠ 0 := by positivity
  have h8 : 8 - Real.sqrt 2 ≠ 0 := by nlinarith [hs2]
  have hrad_pos : 0 < 4 * Real.sqrt 2 - 1 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), hs2]
  have hb : b ≠ 0 := by positivity
  have hbsq : b ^ 2 = (4 * Real.sqrt 2 - 1) / 4 := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt hrad_pos.le]; norm_num
  convert (hasSum_inv_nat_add_half_sq_add_sq hb).div_const (Real.sqrt 2) using 1
  · ext n; dsimp only [quadG]
    have hq : ((n : ℝ) + 1 / 2) ^ 2 + b ^ 2 =
        (Real.sqrt 2 * ((n : ℝ) ^ 2 + (n : ℝ)) + 2) / Real.sqrt 2 := by
      rw [hbsq]; field_simp [hc]; ring_nf; rw [hs2]; ring
    rw [hq]; field_simp [hc, (quadG_sqrt_two_two_pos n).ne']
  · dsimp only [b]
    rw [show Real.pi * (Real.sqrt (4 * Real.sqrt 2 - 1) / 2) =
      1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi by ring]
    field_simp [h8, hc, (by positivity : Real.sqrt (4 * Real.sqrt 2 - 1) ≠ 0)]
    rw [Real.sq_sqrt hrad_pos.le]; ring_nf; rw [hs2]; ring

private noncomputable def quadRecVal (c d S : ℝ) : ℕ → ℝ
  | 0 => (S - 1 / d) / (2 * d)
  | 1 => (realZeta 2 - c * (2 * d - c) * ((S - 1 / d) / (2 * d)) - c ^ 2 * (S / (2 * c))) / d ^ 2
  | m + 2 =>
      (realZeta (2 * (m + 2)) - c * (2 * d - c) * quadRecVal c d S (m + 1) -
          c ^ 2 * quadRecVal c d S m) / d ^ 2

private theorem hasSum_quadRecVal {c d S : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ n : ℕ, quadG c d n ≠ 0) (hS : HasSum (fun n : ℕ ↦ 1 / quadG c d n) S) (m : ℕ) :
    HasSum (fun n : ℕ ↦
        1 / (((n : ℝ) + 1) ^ (2 * m) * quadG c d n * quadG c d ((n : ℝ) + 1)))
      (quadRecVal c d S m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact (hasSum_quadG_base hc hd hg hS).1
    | 1 => exact (hasSum_quadG_base hc hd hg hS).2
    | k + 2 => exact hasSum_quadG_step k hd hg (ih k (by omega)) (ih (k + 1) (by omega))

private theorem sqrt_two_two_bridge {L : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hL : (2 : ℝ) ^ 2 * quadRecVal (Real.sqrt 2) 2
      (Real.pi * Real.sqrt (4 * Real.sqrt 2 - 1) *
        Real.tanh (1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi) / (8 - Real.sqrt 2)) m = L) :
    let f : ℝ → ℝ := fun v ↦ v ^ (2 * m)
    let g : ℝ → ℝ := fun v ↦ Real.sqrt 2 * (v ^ 2 + v) + 2
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) :=
  pos_ramanujan_bridge (zero_pow (by omega)) (fun n ↦ by positivity) quadG_sqrt_two_two_pos
    (hasSum_ramanujanTerm_quadG m
      (hasSum_quadRecVal (by positivity) two_ne_zero (fun n ↦ (quadG_sqrt_two_two_pos n).ne')
        hasSum_inv_quadG_sqrt_two_two m) hL)

/-- Continued-fraction and infinite-series evaluation for `f(v) = v⁴` and
`g(v) = √2 (v² + v) + 2`. -/
theorem ramanujan_tanh_pow_four_sqrt_two_quad_add_two :
    let f : ℝ → ℝ := fun v ↦ v ^ 4
    let g : ℝ → ℝ := fun v ↦ Real.sqrt 2 * (v ^ 2 + v) + 2
    let L : ℝ :=
      (4 * Real.pi ^ 4 * (Real.sqrt 2 - 8) + 30 * Real.pi ^ 2 * (17 * Real.sqrt 2 - 12) +
          45 * (64 - 39 * Real.sqrt 2) +
          90 * Real.pi * (5 * Real.sqrt 2 - 11) * Real.sqrt (4 * Real.sqrt 2 - 1) *
            Real.tanh (1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi)) /
        (360 * (Real.sqrt 2 - 8))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  obtain ⟨hs2, hs3, hs4, hs5, hs6, _⟩ := sqrt_two_powers
  refine sqrt_two_two_bridge 2 (by decide) ?_
  dsimp only [quadRecVal]; rw [realZeta_two, realZeta_four]
  field_simp [(by nlinarith [hs2] : Real.sqrt 2 - 8 ≠ 0),
    (by nlinarith [hs2] : 8 - Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 2 ≠ 0)]
  ring_nf; rw [hs2, hs3, hs4, hs5, hs6]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v⁶` and
`g(v) = √2 (v² + v) + 2`. -/
theorem ramanujan_tanh_pow_six_sqrt_two_quad_add_two :
    let f : ℝ → ℝ := fun v ↦ v ^ 6
    let g : ℝ → ℝ := fun v ↦ Real.sqrt 2 * (v ^ 2 + v) + 2
    let L : ℝ :=
      (16 * Real.pi ^ 6 * (Real.sqrt 2 - 8) + 84 * Real.pi ^ 4 * (17 * Real.sqrt 2 - 12) -
          6615 * (19 * Real.sqrt 2 - 28) + 630 * Real.pi ^ 2 * (39 * Real.sqrt 2 - 64) +
          1890 * Real.pi * (21 * Real.sqrt 2 - 29) * Real.sqrt (4 * Real.sqrt 2 - 1) *
            Real.tanh (1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi)) /
        (15120 * (Real.sqrt 2 - 8))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  obtain ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, _⟩ := sqrt_two_powers
  refine sqrt_two_two_bridge 3 (by decide) ?_
  dsimp only [quadRecVal]; rw [realZeta_two, realZeta_four, realZeta_six]
  field_simp [(by nlinarith [hs2] : Real.sqrt 2 - 8 ≠ 0),
    (by nlinarith [hs2] : 8 - Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 2 ≠ 0)]
  ring_nf; rw [hs2, hs3, hs4, hs5, hs6, hs7, hs8]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v⁸` and
`g(v) = √2 (v² + v) + 2`. -/
theorem ramanujan_tanh_pow_eight_sqrt_two_quad_add_two :
    let f : ℝ → ℝ := fun v ↦ v ^ 8
    let g : ℝ → ℝ := fun v ↦ Real.sqrt 2 * (v ^ 2 + v) + 2
    let L : ℝ :=
      (16 * Real.pi ^ 8 * (Real.sqrt 2 - 8) + 80 * Real.pi ^ 6 * (17 * Real.sqrt 2 - 12) +
          22050 * Real.pi ^ 2 * (19 * Real.sqrt 2 - 28) +
          420 * Real.pi ^ 4 * (39 * Real.sqrt 2 - 64) -
          14175 * (149 * Real.sqrt 2 - 200) +
          9450 * Real.pi * (69 * Real.sqrt 2 - 91) * Real.sqrt (4 * Real.sqrt 2 - 1) *
            Real.tanh (1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi)) /
        (151200 * (Real.sqrt 2 - 8))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  obtain ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, _⟩ := sqrt_two_powers
  refine sqrt_two_two_bridge 4 (by decide) ?_
  dsimp only [quadRecVal]; rw [realZeta_two, realZeta_four, realZeta_six, realZeta_eight]
  field_simp [(by nlinarith [hs2] : Real.sqrt 2 - 8 ≠ 0),
    (by nlinarith [hs2] : 8 - Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 2 ≠ 0)]
  ring_nf; rw [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v¹⁰` and
`g(v) = 1 - √2 (v² + v)`. -/
theorem ramanujan_tan_pow_ten_one_sub_sqrt_two_quad :
    let f : ℝ → ℝ := fun v ↦ v ^ 10
    let g : ℝ → ℝ := fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v)
    let L : ℝ :=
      2 * Real.pi ^ 6 * (8 * Real.sqrt 2 + 11) / (135 * (4 * Real.sqrt 2 + 9)) +
        Real.pi ^ 10 / 93555 +
        Real.pi ^ 8 * (13 * Real.sqrt 2 + 17) / (4725 * (4 * Real.sqrt 2 + 9)) +
        8 * Real.pi ^ 4 * (30 * Real.sqrt 2 + 43) / (45 * (4 * Real.sqrt 2 + 9)) -
        4 * (79 * Real.sqrt 2 + 111) +
        2 * Real.pi ^ 2 * (176 * Real.sqrt 2 + 249) / (4 * Real.sqrt 2 + 9) -
        2 * (2159 * Real.sqrt 2 + 3057) * Real.pi *
            Real.tan (1 / 2 * Real.sqrt (2 * Real.sqrt 2 + 1) * Real.pi) /
          (2 * Real.sqrt 2 + 1) ^ ((5 : ℝ) / 2)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  dsimp only
  obtain ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, _⟩ := sqrt_two_powers
  refine neg_sqrt_two_quad_bridge (by decide) ?_
  rw [show ramanujanTerm (fun v ↦ v ^ 10) (fun v ↦ 1 - Real.sqrt 2 * (v ^ 2 + v)) =
      ramanujanTerm (fun v ↦ v ^ (2 * 5)) (fun v ↦ -Real.sqrt 2 * (v ^ 2 + v) + 1) by
    ext n; rw [ramanujanTerm_def, ramanujanTerm_def]; ring]
  refine hasSum_ramanujanTerm_quadG 5
    (hasSum_quadRecVal (neg_ne_zero.mpr (by positivity)) one_ne_zero quadG_neg_sqrt_two_ne_zero
      hasSum_inv_quadG_neg_sqrt_two_one 5) ?_
  dsimp only [quadRecVal]
  rw [realZeta_two, realZeta_four, realZeta_six, realZeta_eight, realZeta_ten,
    rpow_five_halves (by positivity)]
  field_simp [(by positivity : 4 * Real.sqrt 2 + 9 ≠ 0),
    (by positivity : 2 * Real.sqrt 2 + 1 ≠ 0),
    (by positivity : Real.sqrt (2 * Real.sqrt 2 + 1) ≠ 0),
    (by positivity : Real.sqrt 2 ≠ 0)]
  ring_nf; simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v¹²` and
`g(v) = √2 (v² + v) + 2`. -/
theorem ramanujan_tanh_pow_twelve_sqrt_two_quad_add_two :
    let f : ℝ → ℝ := fun v ↦ v ^ 12
    let g : ℝ → ℝ := fun v ↦ Real.sqrt 2 * (v ^ 2 + v) + 2
    let L : ℝ :=
      (88448 * Real.pi ^ 12 * (Real.sqrt 2 - 8) +
          436800 * Real.pi ^ 10 * (17 * Real.sqrt 2 - 12) +
          75675600 * Real.pi ^ 6 * (19 * Real.sqrt 2 - 28) +
          2162160 * Real.pi ^ 8 * (39 * Real.sqrt 2 - 64) +
          170270100 * Real.pi ^ 4 * (149 * Real.sqrt 2 - 200) +
          425675250 * Real.pi ^ 2 * (1381 * Real.sqrt 2 - 1996) -
          638512875 * (4479 * Real.sqrt 2 - 6320) +
          1277025750 * Real.pi * (689 * Real.sqrt 2 - 963) * Real.sqrt (4 * Real.sqrt 2 - 1) *
            Real.tanh (1 / 2 * Real.sqrt (4 * Real.sqrt 2 - 1) * Real.pi)) /
        (81729648000 * (Real.sqrt 2 - 8))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  obtain ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, _⟩ :=
    sqrt_two_powers
  refine sqrt_two_two_bridge 6 (by decide) ?_
  dsimp only [quadRecVal]
  rw [realZeta_two, realZeta_four, realZeta_six, realZeta_eight, realZeta_ten, realZeta_twelve]
  field_simp [(by nlinarith [hs2] : Real.sqrt 2 - 8 ≠ 0),
    (by nlinarith [hs2] : 8 - Real.sqrt 2 ≠ 0), (by positivity : Real.sqrt 2 ≠ 0)]
  ring_nf; rw [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]; ring

/-! ### Section 2. Five Linear-Denominator + Single-Quadratic Identities -/

/-- Continued-fraction and infinite-series evaluation for `f(v) = v (v² + 2 v + 2)` and
`g(v) = v + 4`. -/
theorem ramanujan_coth_pi_cubic_add_four :
    let f : ℝ → ℝ := fun v ↦ v * (v ^ 2 + 2 * v + 2)
    let g : ℝ → ℝ := fun v ↦ v + 4
    let L : ℝ := 49 / 18 - 4 / 5 * Real.pi * Real.coth Real.pi
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  refine pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity) ?_
  have h1 := hasSum_inv_nat_add_one_sub_add_four.mul_left (2 / 3)
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 4) - 1 / ((n : ℝ) + 5)) (1 / 4) := by
    convert hasSum_inv_nat_add_sub_succ (s := 4) (by norm_num) using 1
    ext n; norm_num
  have h3 := (hasSum_inv_nat_add_sq_add_sq 1 (a := 1) one_ne_zero).mul_left (8 / 5)
  convert (h1.sub (h2.mul_left (2 / 5))).sub h3 using 1
  · ext n; rw [ramanujanTerm_def]
    rw [show ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 2 = ((n : ℝ) + 1 + 1) ^ 2 + 1 ^ 2 by ring]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 4 ≠ 0),
      (by positivity : (n : ℝ) + 5 ≠ 0), (by positivity : ((n : ℝ) + 1 + 1) ^ 2 + 1 ^ 2 ≠ 0)]
    ring
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, mul_one]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v (v² + 4 v + 2)` and
`g(v) = v + 3`. -/
theorem ramanujan_cot_sqrt_two_pi_cubic_add_three :
    let f : ℝ → ℝ := fun v ↦ v * (v ^ 2 + 4 * v + 2)
    let g : ℝ → ℝ := fun v ↦ v + 3
    let L : ℝ := 1 / 8 * (9 * Real.sqrt 2 * Real.pi * Real.cot (Real.sqrt 2 * Real.pi) - 10)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha0 : Real.sqrt 2 ≠ 0 := by positivity
  refine pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity) ?_
  have h1 := hasSum_inv_nat_add_one_sub_add_four.mul_left (3 / 4)
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) (1 / 3) := by
    convert hasSum_inv_nat_add_sub_succ (s := 3) (by norm_num) using 1
    ext n; norm_num
  have h3 := (hasSum_inv_nat_add_sq_sub_sq 2 ha0 sqrt_two_ne_int).mul_left (9 / 2)
  convert (h1.add (h2.mul_left (9 / 4))).sub h3 using 1
  · ext n; rw [ramanujanTerm_def]
    rw [show ((n : ℝ) + (2 : ℕ) + 1) ^ 2 - (Real.sqrt 2) ^ 2 =
        ((n : ℝ) + 1) ^ 2 + 4 * ((n : ℝ) + 1) + 2 by rw [hs2]; push_cast; ring]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 3 ≠ 0),
      (by positivity : (n : ℝ) + 4 ≠ 0),
      (by positivity : ((n : ℝ) + 1) ^ 2 + 4 * ((n : ℝ) + 1) + 2 ≠ 0)]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, hs2]
    rw [show Real.pi * Real.sqrt 2 = Real.sqrt 2 * Real.pi by ring]
    field_simp [ha0]; ring_nf; rw [hs2]; ring

private theorem hasSum_coth_sqrt_two_pi_even_cubic :
    HasSum (ramanujanTerm (fun v ↦ v * (2 * v ^ 2 + 4)) (fun v ↦ v + 2))
      (1 / 12 * (6 - Real.sqrt 2 * Real.pi * Real.coth (Real.sqrt 2 * Real.pi))) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha0 : Real.sqrt 2 ≠ 0 := by positivity
  have h1 := hasSum_inv_nat_add_one_sub_add_two.mul_left (1 / 2)
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) (1 / 2) := by
    convert hasSum_inv_nat_add_sub_succ (s := 2) (by norm_num) using 1
    ext n; norm_num
  have h3 := (hasSum_inv_nat_add_one_sq_add_sq ha0).mul_left (1 / 3)
  convert (h1.sub (h2.mul_left (1 / 6))).sub h3 using 1
  · ext n; rw [ramanujanTerm_def, hs2,
      show 2 * ((n : ℝ) + 1) ^ 2 + 4 = 2 * (((n : ℝ) + 1) ^ 2 + 2) by ring]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0),
      (by positivity : (n : ℝ) + 3 ≠ 0), (by positivity : ((n : ℝ) + 1) ^ 2 + 2 ≠ 0)]
    ring
  · rw [hs2, show Real.pi * Real.sqrt 2 = Real.sqrt 2 * Real.pi by ring]
    field_simp [ha0]; ring_nf; rw [hs2]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v (2 v² + 4)` and
`g(v) = v + 2`. -/
theorem ramanujan_coth_sqrt_two_pi_even_cubic_add_two :
    let f : ℝ → ℝ := fun v ↦ v * (2 * v ^ 2 + 4)
    let g : ℝ → ℝ := fun v ↦ v + 2
    let L : ℝ := 1 / 12 * (6 - Real.sqrt 2 * Real.pi * Real.coth (Real.sqrt 2 * Real.pi))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) :=
  pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_coth_sqrt_two_pi_even_cubic

/-- Continued-fraction and infinite-series evaluation for `f(v) = v (v² + 2)` and
`g(v) = v + 2`. -/
theorem ramanujan_coth_sqrt_two_pi_monic_cubic_add_two :
    let f : ℝ → ℝ := fun v ↦ v * (v ^ 2 + 2)
    let g : ℝ → ℝ := fun v ↦ v + 2
    let L : ℝ := 1 - Real.pi * Real.coth (Real.sqrt 2 * Real.pi) / (3 * Real.sqrt 2)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha0 : Real.sqrt 2 ≠ 0 := by positivity
  refine pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity) ?_
  convert hasSum_coth_sqrt_two_pi_even_cubic.mul_left 2 using 1
  · ext n; rw [ramanujanTerm_def, ramanujanTerm_def,
      show 2 * ((n : ℝ) + 1) ^ 2 + 4 = 2 * (((n : ℝ) + 1) ^ 2 + 2) by ring]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0),
      (by positivity : (n : ℝ) + 2 + 1 ≠ 0), (by positivity : ((n : ℝ) + 1) ^ 2 + 2 ≠ 0)]
  · field_simp [ha0]; ring_nf; rw [hs2]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = v (v² + v + 2)` and
`g(v) = v + 3`. -/
theorem ramanujan_tanh_sqrt_seven_pi_cubic_add_three :
    let f : ℝ → ℝ := fun v ↦ v * (v ^ 2 + v + 2)
    let g : ℝ → ℝ := fun v ↦ v + 3
    let L : ℝ := 25 / 16 - 9 * Real.pi * Real.tanh (Real.sqrt 7 * Real.pi / 2) / (8 * Real.sqrt 7)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have hs7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 7 / 2 ≠ 0 := by positivity
  refine pos_ramanujan_bridge (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity) ?_
  have h1 := hasSum_inv_nat_add_one_sub_add_three.mul_left (3 / 4)
  have h2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 3) - 1 / ((n : ℝ) + 4)) (1 / 3) := by
    convert hasSum_inv_nat_add_sub_succ (s := 3) (by norm_num) using 1
    ext n; norm_num
  have h3 := (hasSum_inv_nat_add_three_halves_sq_add_sq hb).mul_left (9 / 8)
  convert (h1.sub (h2.mul_left (3 / 8))).sub h3 using 1
  · ext n; rw [ramanujanTerm_def, show ((n : ℝ) + 3 / 2) ^ 2 + (Real.sqrt 7 / 2) ^ 2 =
        ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) + 2 by rw [div_pow, hs7]; ring]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 3 ≠ 0),
      (by positivity : (n : ℝ) + 4 ≠ 0),
      (by positivity : ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) + 2 ≠ 0)]
    ring
  · rw [div_pow (Real.sqrt 7) 2 2, hs7,
      show Real.pi * (Real.sqrt 7 / 2) = Real.sqrt 7 * Real.pi / 2 by ring]
    field_simp [(by positivity : Real.sqrt 7 ≠ 0)]; ring

/-! ### Section 3. Five Exponential-Logarithmic and `artanh` Identities -/

private theorem dens_ramanujanBaseGCF_eq (b₀ b₀' : ℝ) (f g : ℤ → ℝ) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).dens n = (ramanujanBaseGCF b₀' f g).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [dens_ramanujanBaseGCF_one, dens_ramanujanBaseGCF_one]
    | m + 2 =>
      rw [dens_ramanujanBaseGCF_add_two, dens_ramanujanBaseGCF_add_two, ih m (by omega),
        ih (m + 1) (by omega)]

private theorem nums_ramanujanBaseGCF_shift (b₀ b₀' : ℝ) (f g : ℤ → ℝ) (n : ℕ) :
    (ramanujanBaseGCF b₀ f g).nums n =
      (ramanujanBaseGCF b₀' f g).nums n + (b₀ - b₀') * (ramanujanBaseGCF b₀' f g).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [nums_ramanujanBaseGCF_zero, nums_ramanujanBaseGCF_zero, dens_ramanujanBaseGCF_zero]
      ring
    | 1 =>
      rw [nums_ramanujanBaseGCF_one, nums_ramanujanBaseGCF_one, dens_ramanujanBaseGCF_one]; ring
    | m + 2 =>
      rw [nums_ramanujanBaseGCF_add_two, nums_ramanujanBaseGCF_add_two,
        dens_ramanujanBaseGCF_add_two, ih m (by omega), ih (m + 1) (by omega)]; ring

private theorem hasSum_ramanujanTerm_exp_decay {P : ℝ → ℝ} {L : ℝ}
    (hPpos : ∀ n : ℕ, 0 < P ((n : ℝ) + 1))
    (hS : HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / P ((n : ℝ) + 1)) L) :
    HasSum (ramanujanTerm (fun v ↦ Real.exp (-v) * P v) (fun v ↦ Real.exp v)) L := by
  refine hS.congr_fun fun n ↦ ?_
  rw [ramanujanTerm_def, Real.exp_zero, one_pow]
  have hexp_prod :
      Real.exp (-((n : ℝ) + 1)) * P ((n : ℝ) + 1) * Real.exp (n : ℝ) * Real.exp ((n : ℝ) + 1) =
        Real.exp (n : ℝ) * P ((n : ℝ) + 1) := by
    calc Real.exp (-((n : ℝ) + 1)) * P ((n : ℝ) + 1) * Real.exp (n : ℝ) * Real.exp ((n : ℝ) + 1)
        = (Real.exp (-((n : ℝ) + 1)) * Real.exp ((n : ℝ) + 1)) *
            (Real.exp (n : ℝ) * P ((n : ℝ) + 1)) := by ring
      _ = Real.exp (n : ℝ) * P ((n : ℝ) + 1) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_prod, Real.exp_neg]
  field_simp [(Real.exp_pos (n : ℝ)).ne', (hPpos n).ne']

private theorem exp_decay_ramanujan_bridge {P : ℝ → ℝ} {L : ℝ} (hP0 : P 0 = 0)
    (hPpos : ∀ n : ℕ, 0 < P ((n : ℝ) + 1))
    (hS : HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / P ((n : ℝ) + 1)) L) :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * P v
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) :=
  pos_ramanujan_bridge (by simp [hP0]) (fun n ↦ mul_pos (Real.exp_pos _) (hPpos n))
    (fun n ↦ Real.exp_pos _) (hasSum_ramanujanTerm_exp_decay hPpos hS)

private theorem exp_decay_nonzero_f0_bridge {P : ℝ → ℝ} {L δ : ℝ} (hP0 : 0 < P 0)
    (hδ : P 0 * Real.exp (-1) = δ) (hPpos : ∀ n : ℕ, 0 < P ((n : ℝ) + 1))
    (hS : HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / P ((n : ℝ) + 1)) L) :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * P v
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let G₀ : GenContFract ℝ := ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ G₀.dens n / G₀.nums n) atTop (nhds L) ∧
      Tendsto G₀.convs atTop (nhds L⁻¹) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds (L⁻¹ + δ)) ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds (L⁻¹ + δ)⁻¹) ∧
      ¬Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      ¬Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * P v
  let g : ℝ → ℝ := fun v ↦ Real.exp v
  let fZ : ℤ → ℝ := fun z ↦ f z
  let gZ : ℤ → ℝ := fun z ↦ g z
  let G₀ : GenContFract ℝ := ramanujanPreambleGCF fZ gZ
  have hS_term : HasSum (ramanujanTerm f g) L := hasSum_ramanujanTerm_exp_decay hPpos hS
  have hterm_pos : ∀ n : ℕ, 0 < ramanujanTerm f g n := fun n ↦ by
    rw [ramanujanTerm_def]; have hp := hPpos n; positivity
  have hle : ∑ i ∈ Finset.range 1, ramanujanTerm f g i ≤ L := by
    rw [← hS_term.tsum_eq]
    exact hS_term.summable.sum_le_tsum (Finset.range 1) fun i _ ↦ (hterm_pos i).le
  rw [Finset.sum_range_one] at hle
  have hL_pos : 0 < L := lt_of_lt_of_le (hterm_pos 0) hle
  have hg0 : g 0 = 1 := Real.exp_zero
  have hf_ne : ∀ n : ℕ, f ((n : ℝ) + 1) ≠ 0 := fun n ↦
    (mul_pos (Real.exp_pos _) (hPpos n)).ne'
  have hg_succ_ne : ∀ n : ℕ, g ((n : ℝ) + 1) ≠ 0 := fun n ↦ (Real.exp_pos _).ne'
  have hS_unscaled : HasSum (fun n : ℕ ↦ 1 / (f ((n : ℝ) + 1) * g n * g ((n : ℝ) + 1))) L :=
    hS_term.congr_fun fun n ↦ by rw [ramanujanTerm_def, hg0, one_pow]
  obtain ⟨htend_pre, hconv_pre_fn⟩ :=
    tendsto_convs_ramanujanPreambleGCF hg0 hf_ne hg_succ_ne hS_unscaled
  have hconv_pre : Tendsto G₀.convs atTop (nhds L⁻¹) := hconv_pre_fn hL_pos.ne'
  have hf0_eq : f 0 = P 0 := by dsimp [f]; rw [neg_zero, Real.exp_zero, one_mul]
  have hδ_pos : 0 < δ := by rw [← hδ]; positivity
  have hconvs_shift : ∀ n : ℕ, (ramanujanRealGCF f g).convs n = G₀.convs n + δ := by
    intro n
    have hsum_pos : 0 < ∑ i ∈ Finset.range (n + 1),
        1 / (fZ ((i : ℤ) + 1) * gZ i * gZ ((i : ℤ) + 1)) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
      dsimp only [fZ, gZ, f, g]
      have hpi : 0 < P ((i : ℝ) + 1) := hPpos i
      rw [show (((i : ℤ) + 1 : ℤ) : ℝ) = (i : ℝ) + 1 by push_cast; ring]; positivity
    have hratio := dens_div_nums_ramanujanPreambleGCF (f := fZ) (g := gZ) (by simpa [gZ] using hg0)
      (fun k ↦ by simpa [fZ] using hf_ne k) (fun k ↦ by simpa [gZ] using hg_succ_ne k) n
    have hdens_ne : G₀.dens n ≠ 0 := fun hd0 ↦ by
      change G₀.dens n / G₀.nums n = _ at hratio
      rw [hd0, zero_div] at hratio; linarith
    rw [ramanujanRealGCF_def, ramanujanGCF_def, GenContFract.conv_eq_num_div_den,
      dens_ramanujanBaseGCF_eq _ (fZ 1 * gZ 1), nums_ramanujanBaseGCF_shift _ (fZ 1 * gZ 1)]
    change (G₀.nums n + ((fZ 1 * gZ 1 + fZ 0 * gZ (-1)) / gZ 0 - fZ 1 * gZ 1) * G₀.dens n) /
        G₀.dens n = G₀.convs n + δ
    rw [GenContFract.conv_eq_num_div_den, show gZ 0 = 1 by simpa [gZ] using hg0,
      show gZ (-1) = Real.exp (-1) by dsimp [gZ, g]; push_cast; rfl,
      show fZ 0 = P 0 by dsimp [fZ]; push_cast; exact hf0_eq, ← hδ]
    field_simp [hdens_ne]; ring
  have htend_convs : Tendsto (ramanujanRealGCF f g).convs atTop (nhds (L⁻¹ + δ)) :=
    (hconv_pre.add_const δ).congr fun n ↦ (hconvs_shift n).symm
  have hshift_pos : 0 < L⁻¹ + δ := by positivity
  have htend_rec :
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds (L⁻¹ + δ)⁻¹) :=
    (htend_convs.inv₀ hshift_pos.ne').congr fun n ↦ by
      rw [GenContFract.conv_eq_num_div_den, inv_div]
  refine ⟨hS_term, ramanujanLimit_eq_of_hasSum hS_term, htend_pre, hconv_pre, htend_convs,
    htend_rec, fun hr ↦ ?_, fun hc ↦ by linarith [tendsto_nhds_unique htend_convs hc]⟩
  have hinv_eq := congrArg Inv.inv (tendsto_nhds_unique htend_rec hr)
  rw [inv_inv] at hinv_eq; linarith

/-- Infinite-series and continued-fraction evaluation for `f(v) = e⁻ᵛ (2 v² + 3 v + 1)` and
`g(v) = eᵛ` (`f(0) = 1`, `g(0) = 1`), giving both the `L⁻¹` limit of `ramanujanPreambleGCF` and
the `L⁻¹ + e⁻¹`-shifted limit of `ramanujanRealGCF`. -/
theorem ramanujan_exp_neg_quad_two_three_one :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * (2 * v ^ 2 + 3 * v + 1)
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let G₀ : GenContFract ℝ := ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)
    let L : ℝ :=
      Real.exp 1 * (-1 + Real.exp 1 * (Real.log (Real.exp 1 - 1) - 1) +
        2 * Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1)))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ G₀.dens n / G₀.nums n) atTop (nhds L) ∧
      Tendsto G₀.convs atTop (nhds L⁻¹) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds (L⁻¹ + Real.exp (-1))) ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds (L⁻¹ + Real.exp (-1))⁻¹) ∧
      ¬Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      ¬Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  refine exp_decay_nonzero_f0_bridge (P := fun v ↦ 2 * v ^ 2 + 3 * v + 1) (by norm_num)
    (by ring) (fun n ↦ by positivity) ?_
  convert (hasSum_exp_neg_div_two_mul_add_three.mul_left 2).sub
      hasSum_exp_neg_div_nat_add_two using 1
  · ext n
    rw [show 2 * ((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1 =
        (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) by ring]
    field_simp [(by positivity : 2 * (n : ℝ) + 3 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]; ring
  · ring

/-- Infinite-series and continued-fraction evaluation for `f(v) = e⁻ᵛ (2 v + 1)` and `g(v) = eᵛ`
(`f(0) = 1`, `g(0) = 1`), giving both the `L⁻¹` limit of `ramanujanPreambleGCF` and the
`L⁻¹ + e⁻¹`-shifted limit of `ramanujanRealGCF`. -/
theorem ramanujan_exp_neg_linear_two_add_one :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * (2 * v + 1)
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let G₀ : GenContFract ℝ := ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)
    let L : ℝ :=
      Real.exp 1 * (Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1)) - 1)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ G₀.dens n / G₀.nums n) atTop (nhds L) ∧
      Tendsto G₀.convs atTop (nhds L⁻¹) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds (L⁻¹ + Real.exp (-1))) ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds (L⁻¹ + Real.exp (-1))⁻¹) ∧
      ¬Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      ¬Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  refine exp_decay_nonzero_f0_bridge (P := fun v ↦ 2 * v + 1) (by norm_num) (by ring)
    (fun n ↦ by positivity) ?_
  convert hasSum_exp_neg_div_two_mul_add_three using 1
  ext n; ring_nf

/-- Infinite-series and continued-fraction evaluation for `f(v) = e⁻ᵛ (2 v + 3)` and `g(v) = eᵛ`
(`f(0) = 3`, `g(0) = 1`), giving both the `L⁻¹` limit of `ramanujanPreambleGCF` and the
`L⁻¹ + 3 e⁻¹`-shifted limit of `ramanujanRealGCF`. -/
theorem ramanujan_exp_neg_linear_two_add_three :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * (2 * v + 3)
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let G₀ : GenContFract ℝ := ramanujanPreambleGCF (fun z : ℤ ↦ f z) (fun z : ℤ ↦ g z)
    let L : ℝ :=
      1 / 3 * Real.exp 1 *
        (-3 * Real.exp 1 - 1 +
          3 * Real.exp 1 ^ ((3 : ℝ) / 2) * Real.artanh (1 / Real.sqrt (Real.exp 1)))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ G₀.dens n / G₀.nums n) atTop (nhds L) ∧
      Tendsto G₀.convs atTop (nhds L⁻¹) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds (L⁻¹ + 3 * Real.exp (-1))) ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds (L⁻¹ + 3 * Real.exp (-1))⁻¹) ∧
      ¬Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      ¬Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  refine exp_decay_nonzero_f0_bridge (P := fun v ↦ 2 * v + 3) (by norm_num) (by ring)
    (fun n ↦ by positivity) ?_
  convert hasSum_exp_neg_div_two_mul_add_five using 1
  · ext n; ring_nf
  · rw [rpow_three_halves (Real.exp_pos 1)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻ᵛ (2 v² + v)` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_neg_quad_two_add_one :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-v) * (2 * v ^ 2 + v)
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ :=
      -Real.exp 1 * (-3 + Real.log (Real.exp 1 - 1) +
        2 * Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1)))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  refine exp_decay_ramanujan_bridge (P := fun v ↦ 2 * v ^ 2 + v) (by norm_num)
    (fun n ↦ by positivity) ?_
  convert hasSum_exp_neg_div_nat_add_one.sub
      (hasSum_exp_neg_div_two_mul_add_three.mul_left 2) using 1
  · ext n
    rw [show 2 * ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) = ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) by ring]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : 2 * (n : ℝ) + 3 ≠ 0)]; ring
  · ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = 9 e⁻ᵛ v` and `g(v) = eᵛ`. -/
theorem ramanujan_exp_neg_nine_mul_id :
    let f : ℝ → ℝ := fun v ↦ 9 * Real.exp (-v) * v
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := 1 / 9 * (Real.exp 1 - Real.exp 1 * Real.log (Real.exp 1 - 1))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  dsimp only
  rw [show (fun v : ℝ ↦ 9 * Real.exp (-v) * v) = fun v ↦ Real.exp (-v) * (9 * v) by ext v; ring]
  refine exp_decay_ramanujan_bridge (P := fun v ↦ 9 * v) (by norm_num) (fun n ↦ by positivity) ?_
  convert hasSum_exp_neg_div_nat_add_one.div_const 9 using 1
  · ext n; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  · ring

/-! ### Section 4. Nine Exponential-Cancellation Zeta and Catalan Identities -/

private theorem exp_cancel_bridge {f Q : ℝ → ℝ} {S L : ℝ} (m : ℕ)
    (hf : ∀ v : ℝ, f v = Real.exp (-2 * v - (m : ℝ)) * Q v) (hQ0 : Q 0 = 0)
    (hQpos : ∀ n : ℕ, 0 < Q ((n : ℝ) + 1))
    (hS : HasSum (fun n : ℕ ↦ 1 / Q ((n : ℝ) + 1)) S)
    (hL : Real.exp 1 ^ (m + 1) * S = L) :
    HasSum (ramanujanTerm f (fun v ↦ Real.exp v)) L ∧
      ramanujanLimit f (fun v ↦ Real.exp v) = L ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF f (fun v ↦ Real.exp v)).dens n /
          (ramanujanRealGCF f (fun v ↦ Real.exp v)).nums n) atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f (fun v ↦ Real.exp v)).convs atTop (nhds L⁻¹) := by
  refine pos_ramanujan_bridge (by rw [hf 0, hQ0, mul_zero])
    (fun n ↦ by rw [hf]; exact mul_pos (Real.exp_pos _) (hQpos n))
    (fun n ↦ Real.exp_pos _) ?_
  rw [← hL]
  refine (hS.mul_left (Real.exp 1 ^ (m + 1))).congr_fun fun n ↦ ?_
  rw [ramanujanTerm_def, Real.exp_zero, one_pow, hf ((n : ℝ) + 1)]
  have hexp_pow : Real.exp 1 ^ (m + 1) = Real.exp ((m : ℝ) + 1) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hexp_prod :
      Real.exp (-2 * ((n : ℝ) + 1) - (m : ℝ)) * Q ((n : ℝ) + 1) * Real.exp (n : ℝ) *
          Real.exp ((n : ℝ) + 1) =
        Real.exp (-((m : ℝ) + 1)) * Q ((n : ℝ) + 1) := by
    calc Real.exp (-2 * ((n : ℝ) + 1) - (m : ℝ)) * Q ((n : ℝ) + 1) * Real.exp (n : ℝ) *
          Real.exp ((n : ℝ) + 1)
        = (Real.exp (-2 * ((n : ℝ) + 1) - (m : ℝ)) * Real.exp (n : ℝ) *
            Real.exp ((n : ℝ) + 1)) * Q ((n : ℝ) + 1) := by ring
      _ = Real.exp (-((m : ℝ) + 1)) * Q ((n : ℝ) + 1) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rw [hexp_prod, hexp_pow, Real.exp_neg]
  field_simp [(Real.exp_pos ((m : ℝ) + 1)).ne', (hQpos n).ne']

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ⁻⁸ v³` and `g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_eight_pow_three :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v - 8) * v ^ 3
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := Real.exp 1 ^ 9 * realZeta 3
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) :=
  exp_cancel_bridge 8 (Q := fun v ↦ v ^ 3) (fun v ↦ by norm_num) (by norm_num)
    (fun n ↦ by positivity) (hasSum_realZeta (k := 3) (by decide)) rfl

/-- Continued-fraction and infinite-series evaluation for
`f(v) = e⁻²ᵛ⁻⁸ v (2 v² + 5 v + 2)²` and `g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_eight_quad_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v - 8) * v * (2 * v ^ 2 + 5 * v + 2) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := -(1 / 108) * Real.exp 1 ^ 9 * (13 * Real.pi ^ 2 + 8 * (Real.log 16 - 19))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_two_div_two_mul_add_three.mul_left (4 / 27)
  have h2 := hasSum_inv_nat_add_one_sub_add_three.mul_left (11 / 108)
  have h3 := (hasSum_inv_two_mul_add_three_pow (k := 2) (by decide)).mul_left (8 / 9)
  have h4 := (hasSum_inv_nat_add_three_pow (k := 2) (by decide)).mul_left (1 / 18)
  refine exp_cancel_bridge 8 (Q := fun v ↦ v * (2 * v ^ 2 + 5 * v + 2) ^ 2)
    (fun v ↦ by norm_num; ring) (by norm_num) (fun n ↦ by positivity)
    (((h1.add h2).sub h3).sub h4 |>.congr_fun ?_) (by rw [realZeta_two, log_sixteen_eq]; ring)
  intro n
  rw [show 2 * ((n : ℝ) + 1) ^ 2 + 5 * ((n : ℝ) + 1) + 2 =
      (2 * (n : ℝ) + 3) * ((n : ℝ) + 3) by ring, mul_pow]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : 2 * (n : ℝ) + 3 ≠ 0),
    (by positivity : (n : ℝ) + 3 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ⁻² v (v + 1)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_two_add_one_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v - 2) * v * (v + 1) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := -(1 / 6) * Real.exp 1 ^ 3 * (Real.pi ^ 2 - 12)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_add_two
  have h2 := hasSum_inv_nat_add_two_pow (k := 2) (by decide)
  refine exp_cancel_bridge 2 (Q := fun v ↦ v * (v + 1) ^ 2) (fun v ↦ by norm_num; ring)
    (by norm_num) (fun n ↦ by positivity) ((h1.sub h2).congr_fun ?_) (by rw [realZeta_two]; ring)
  intro n
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ v (v + 2)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_add_two_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v) * v * (v + 2) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := Real.exp 1 - Real.exp 1 * Real.pi ^ 2 / 12
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_add_three.mul_left (1 / 4)
  have h2 := (hasSum_inv_nat_add_three_pow (k := 2) (by decide)).mul_left (1 / 2)
  refine exp_cancel_bridge 0 (Q := fun v ↦ v * (v + 2) ^ 2) (fun v ↦ by simp [mul_assoc])
    (by norm_num) (fun n ↦ by positivity) ((h1.sub h2).congr_fun ?_) (by rw [realZeta_two]; ring)
  intro n
  rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 3 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ⁻² v (4 v + 1)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_two_four_mul_add_one_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v - 2) * v * (4 * v + 1) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ :=
      -(1 / 4) * Real.exp 1 ^ 3 *
        (8 * catalanConstant + Real.pi ^ 2 + 2 * Real.pi + 4 * (Real.log 8 - 8))
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_four_div_four_mul_add_five
  have h2 := hasSum_inv_four_mul_add_five_sq.mul_left 4
  refine exp_cancel_bridge 2 (Q := fun v ↦ v * (4 * v + 1) ^ 2) (fun v ↦ by norm_num; ring)
    (by norm_num) (fun n ↦ by positivity) ((h1.sub h2).congr_fun ?_) (by rw [log_eight_eq]; ring)
  intro n
  rw [show 4 * ((n : ℝ) + 1) + 1 = 4 * (n : ℝ) + 5 by ring]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : 4 * (n : ℝ) + 5 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ v (v² + v)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_quad_one_one_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v) * v * (v ^ 2 + v) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := Real.exp 1 * (realZeta 3 - Real.pi ^ 2 / 2 + 4)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_add_two.mul_left 3
  have h2 := (hasSum_realZeta (k := 2) (by decide)).mul_left 2
  have h3 := hasSum_inv_nat_add_two_pow (k := 2) (by decide)
  have h4 := hasSum_realZeta (k := 3) (by decide)
  refine exp_cancel_bridge 0 (Q := fun v ↦ v * (v ^ 2 + v) ^ 2) (fun v ↦ by simp [mul_assoc])
    (by norm_num) (fun n ↦ by positivity) ((((h1.sub h2).sub h3).add h4).congr_fun ?_)
    (by rw [realZeta_two]; ring)
  intro n
  rw [show ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) = ((n : ℝ) + 1) * ((n : ℝ) + 2) by ring, mul_pow]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ v (v² + 2 v + 1)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_add_one_fourth :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v) * v * (v ^ 2 + 2 * v + 1) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ := -(1 / 90) * Real.exp 1 * (90 * (realZeta 3 - 4) + Real.pi ^ 4 + 15 * Real.pi ^ 2)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_add_two
  have h2 := hasSum_inv_nat_add_two_pow (k := 2) (by decide)
  have h3 := hasSum_inv_nat_add_two_pow (k := 3) (by decide)
  have h4 := hasSum_inv_nat_add_two_pow (k := 4) (by decide)
  refine exp_cancel_bridge 0 (Q := fun v ↦ v * (v ^ 2 + 2 * v + 1) ^ 2)
    (fun v ↦ by simp [mul_assoc]) (by norm_num) (fun n ↦ by positivity)
    ((((h1.sub h2).sub h3).sub h4).congr_fun ?_) (by rw [realZeta_two, realZeta_four]; ring)
  intro n
  rw [show (((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1) ^ 2 = ((n : ℝ) + 2) ^ 4 by ring]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ⁻² v (2 v² + v)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_two_quad_two_one_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v - 2) * v * (2 * v ^ 2 + v) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ :=
      -(1 / 3) * Real.exp 1 ^ 3 * (-3 * (realZeta 3 + 32) + 5 * Real.pi ^ 2 + 36 * Real.log 4)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_two_div_two_mul_add_three.mul_left 12
  have h2 := (hasSum_realZeta (k := 2) (by decide)).mul_left 4
  have h3 := (hasSum_inv_two_mul_add_three_pow (k := 2) (by decide)).mul_left 8
  have h4 := hasSum_realZeta (k := 3) (by decide)
  refine exp_cancel_bridge 2 (Q := fun v ↦ v * (2 * v ^ 2 + v) ^ 2) (fun v ↦ by norm_num; ring)
    (by norm_num) (fun n ↦ by positivity) ((((h1.sub h2).sub h3).add h4).congr_fun ?_)
    (by rw [realZeta_two, log_four_eq]; ring)
  intro n
  rw [show 2 * ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) = ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) by ring,
    mul_pow]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : 2 * (n : ℝ) + 3 ≠ 0)]; ring

/-- Continued-fraction and infinite-series evaluation for `f(v) = e⁻²ᵛ v (4 v² + 3 v)²` and
`g(v) = eᵛ`. -/
theorem ramanujan_exp_two_neg_quad_four_three_sq :
    let f : ℝ → ℝ := fun v ↦ Real.exp (-2 * v) * v * (4 * v ^ 2 + 3 * v) ^ 2
    let g : ℝ → ℝ := fun v ↦ Real.exp v
    let L : ℝ :=
      -(1 / 243) * Real.exp 1 *
        (-288 * catalanConstant - 27 * realZeta 3 + 48 * Real.pi ^ 2 - 72 * Real.pi - 256 +
          144 * Real.log 8)
    HasSum (ramanujanTerm f g) L ∧ ramanujanLimit f g = L ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have h1 := hasSum_inv_nat_add_one_sub_four_div_four_mul_add_seven.mul_left (16 / 27)
  have h2 := (hasSum_realZeta (k := 2) (by decide)).mul_left (8 / 27)
  have h3 := hasSum_inv_four_mul_add_seven_sq.mul_left (64 / 27)
  have h4 := (hasSum_realZeta (k := 3) (by decide)).mul_left (1 / 9)
  refine exp_cancel_bridge 0 (Q := fun v ↦ v * (4 * v ^ 2 + 3 * v) ^ 2)
    (fun v ↦ by simp [mul_assoc]) (by norm_num) (fun n ↦ by positivity)
    ((((h1.sub h2).sub h3).add h4).congr_fun ?_) (by rw [realZeta_two, log_eight_eq]; ring)
  intro n
  rw [show 4 * ((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) =
      ((n : ℝ) + 1) * (4 * (n : ℝ) + 7) by ring, mul_pow]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : 4 * (n : ℝ) + 7 ≠ 0)]; ring

end Papers.arxiv_2211_01058
