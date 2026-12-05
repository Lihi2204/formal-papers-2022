module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Gauss Hypergeometric Arcsine Identities and Sine Parameter Counterexample

This module formalizes the two Gauss hypergeometric identities for $\cos(\lambda \arcsin x)$ and
$\sin(\lambda \arcsin x)$ on the closed interval $[-1, 1]$ stated on Mathlib's canonical
`ordinaryHypergeometric` (`₂F₁`) carrier over both `ℝ` and `ℂ`, together with a formal
counterexample refuting the misprinted third parameter $c = 1/2$ in the source sine formula.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Cosine hypergeometric identity on $[-1, 1]$**:
  - `Papers.arxiv_2201_09262.complex_summable_cos_arcsin_hypergeometric`,
  - `Papers.arxiv_2201_09262.summable_cos_arcsin_hypergeometric`,
  - `Papers.arxiv_2201_09262.complex_cos_mul_arcsin_eq_ordinaryHypergeometric`,
  - `Papers.arxiv_2201_09262.cos_mul_arcsin_eq_ordinaryHypergeometric`.
* **Sine hypergeometric identity on $[-1, 1]$ (repaired third parameter $c = 3/2$)**:
  - `Papers.arxiv_2201_09262.complex_summable_sin_arcsin_hypergeometric`,
  - `Papers.arxiv_2201_09262.summable_sin_arcsin_hypergeometric`,
  - `Papers.arxiv_2201_09262.complex_sin_mul_arcsin_eq_ordinaryHypergeometric`,
  - `Papers.arxiv_2201_09262.sin_mul_arcsin_eq_ordinaryHypergeometric`.
* **Counterexample to the printed source sine formula with $c = 1/2$**:
  - `Papers.arxiv_2201_09262.sin_mul_arcsin_source_hypergeometric_ne_at_three_half`,
  - `Papers.arxiv_2201_09262.sin_mul_arcsin_source_hypergeometric_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
* Section 3 (line 280):
  $\cos(\lambda \arcsin x) = {}_2F_1(\lambda/2, -\lambda/2; 1/2; x^2)$ for $x \in [-1, 1]$.
* Section 4 (line 443): the printed display states
  $\sin(\lambda \arcsin x) = \lambda x \cdot {}_2F_1((1+\lambda)/2, (1-\lambda)/2; 1/2; x^2)$,
  which fails at $\lambda = 3, x = 1/2$ (`1 ≠ 0`); replacing the third parameter by $c = 3/2$
  yields the valid identity on $[-1, 1]$.

## Formalization Notes

2. **Line 443 (third parameter of ${}_2F_1$ in the sine identity)**: The source prints third
   parameter $c = 1/2$ in place of $c = 3/2$, refuted at $\lambda = 3, x = 1/2$ by
   `sin_mul_arcsin_source_hypergeometric_ne_at_three_half` and
   `sin_mul_arcsin_source_hypergeometric_counterexample`, and repaired in
   `complex_sin_mul_arcsin_eq_ordinaryHypergeometric` and
   `sin_mul_arcsin_eq_ordinaryHypergeometric`.
-/

public section

namespace Papers.arxiv_2201_09262

open scoped Topology

/-! ### Pochhammer casts and hypergeometric coefficient recurrences -/

private lemma ascPochhammer_eval_ofReal (n : ℕ) (a : ℝ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

private lemma ordinaryHypergeometricCoefficient_ofReal (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n =
      ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_ofReal]; push_cast; rfl

private lemma ordinaryHypergeometric_ofReal (a b c x : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometric a b c x : ℝ) : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, ascPochhammer_eval_ofReal]; push_cast; rfl

private lemma ordinaryHypergeometricCoefficient_zero (a b c : ℂ) :
    ordinaryHypergeometricCoefficient a b c 0 = 1 := by
  simp [ordinaryHypergeometricCoefficient]

private lemma ordinaryHypergeometricCoefficient_succ (a b c : ℂ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b c n *
        ((a + n) * (b + n) * (c + n)⁻¹ * ((n : ℂ) + 1)⁻¹) := by
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ascPochhammer_succ_eval, mul_inv]
  ring

private lemma pos_add_natCast_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) : (r : ℂ) + (n : ℂ) ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre; linarith

private lemma cos_coeff_recurrence (lam : ℂ) (n : ℕ) :
    (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1) *
        ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℂ) (n + 1) =
      ((2 * (n : ℂ)) ^ 2 - lam ^ 2) *
        ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℂ) n := by
  rw [ordinaryHypergeometricCoefficient_succ]
  generalize ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℂ) n = v
  have h1 : (1 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
    simpa using pos_add_natCast_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) n
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1) *
          (v * ((lam / 2 + (n : ℂ)) * (-(lam / 2) + (n : ℂ)) *
            ((1 / 2 : ℂ) + (n : ℂ))⁻¹ * ((n : ℂ) + 1)⁻¹))
      = 4 * v * (lam / 2 + (n : ℂ)) * (-(lam / 2) + (n : ℂ)) *
          (((1 / 2 : ℂ) + (n : ℂ)) * ((1 / 2 : ℂ) + (n : ℂ))⁻¹) *
          (((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹) := by ring
    _ = ((2 * (n : ℂ)) ^ 2 - lam ^ 2) * v := by
        rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]; ring

private lemma sin_coeff_recurrence (lam : ℂ) (n : ℕ) :
    (2 * (n : ℂ) + 3) * (2 * (n : ℂ) + 2) *
        ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ) (n + 1) =
      ((2 * (n : ℂ) + 1) ^ 2 - lam ^ 2) *
        ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ) n := by
  rw [ordinaryHypergeometricCoefficient_succ]
  generalize ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ) n = v
  have h1 : (3 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
    simpa using pos_add_natCast_ne_zero (by norm_num : (0 : ℝ) < 3 / 2) n
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc (2 * (n : ℂ) + 3) * (2 * (n : ℂ) + 2) *
          (v * (((1 + lam) / 2 + (n : ℂ)) * ((1 - lam) / 2 + (n : ℂ)) *
            ((3 / 2 : ℂ) + (n : ℂ))⁻¹ * ((n : ℂ) + 1)⁻¹))
      = 4 * v * ((1 + lam) / 2 + (n : ℂ)) * ((1 - lam) / 2 + (n : ℂ)) *
          (((3 / 2 : ℂ) + (n : ℂ)) * ((3 / 2 : ℂ) + (n : ℂ))⁻¹) *
          (((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹) := by ring
    _ = ((2 * (n : ℂ) + 1) ^ 2 - lam ^ 2) * v := by
        rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]; ring

/-! ### Coefficient decay $O((n+1)^{-5/4})$ and uniform summability on $[-1, 1]$ -/

private lemma one_add_pow_five_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (1 + t) ^ 5 ≤ (1 + 11 / 8 * t) ^ 4 := by
  have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ht4 : t ^ 4 ≤ t ^ 2 / 9 := by nlinarith [sq_nonneg t]
  have ht5 : t ^ 5 ≤ t ^ 2 / 27 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hdiff : (1 + 11 / 8 * t) ^ 4 - (1 + t) ^ 5 =
      1 / 2 * t + 43 / 32 * t ^ 2 + 51 / 128 * t ^ 3 - 5839 / 4096 * t ^ 4 - t ^ 5 := by ring
  linarith [sq_nonneg t]

private lemma norm_le_div_rpow_five_fourths {u : ℕ → ℂ} {N : ℕ} (hN : 2 ≤ N)
    (hstep : ∀ n : ℕ, N ≤ n →
      ‖u (n + 1)‖ * (8 * (n : ℝ) + 19) ≤ ‖u n‖ * (8 * (n : ℝ) + 8)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖u n‖ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := by
  have hmono : ∀ n : ℕ, N ≤ n →
      ‖u (n + 1)‖ ^ 4 * ((n : ℝ) + 2) ^ 5 ≤ ‖u n‖ ^ 4 * ((n : ℝ) + 1) ^ 5 := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
    have hpos : 0 < (n : ℝ) + 1 := by linarith
    have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have hpow := one_add_pow_five_le (by positivity) ht1
    rw [show 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) by field_simp [hpos.ne']; ring,
      show 1 + 11 / 8 * (1 / ((n : ℝ) + 1)) = (8 * (n : ℝ) + 19) / (8 * (n : ℝ) + 8) by
        field_simp [hpos.ne']; ring,
      div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hpow
    have hpow4 : ‖u (n + 1)‖ ^ 4 * (8 * (n : ℝ) + 19) ^ 4 ≤
        ‖u n‖ ^ 4 * (8 * (n : ℝ) + 8) ^ 4 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hstep n hn) 4
    have hmul : ‖u (n + 1)‖ ^ 4 * ((n : ℝ) + 2) ^ 5 * (8 * (n : ℝ) + 8) ^ 4 ≤
        ‖u n‖ ^ 4 * ((n : ℝ) + 1) ^ 5 * (8 * (n : ℝ) + 8) ^ 4 :=
      calc ‖u (n + 1)‖ ^ 4 * ((n : ℝ) + 2) ^ 5 * (8 * (n : ℝ) + 8) ^ 4
          = ‖u (n + 1)‖ ^ 4 * (((n : ℝ) + 2) ^ 5 * (8 * (n : ℝ) + 8) ^ 4) := by ring
        _ ≤ ‖u (n + 1)‖ ^ 4 * ((8 * (n : ℝ) + 19) ^ 4 * ((n : ℝ) + 1) ^ 5) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (‖u (n + 1)‖ ^ 4 * (8 * (n : ℝ) + 19) ^ 4) * ((n : ℝ) + 1) ^ 5 := by ring
        _ ≤ (‖u n‖ ^ 4 * (8 * (n : ℝ) + 8) ^ 4) * ((n : ℝ) + 1) ^ 5 :=
            mul_le_mul_of_nonneg_right hpow4 (by positivity)
        _ = ‖u n‖ ^ 4 * ((n : ℝ) + 1) ^ 5 * (8 * (n : ℝ) + 8) ^ 4 := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have htail : ∀ k : ℕ, ‖u (N + k)‖ ^ 4 * ((N + k : ℕ) + 1 : ℝ) ^ 5 ≤
      ‖u N‖ ^ 4 * ((N : ℝ) + 1) ^ 5 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle := hmono (N + k) (Nat.le_add_right N k)
      rw [show N + (k + 1) = N + k + 1 by omega,
        show (((N + k + 1 : ℕ) : ℝ) + 1) = (((N + k : ℕ) : ℝ) + 2) by push_cast; ring]
      exact hle.trans ih
  let B : ℝ := ∑ k ∈ Finset.range (N + 1), ‖u k‖ ^ 4 * ((k : ℝ) + 1) ^ 5
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨B ^ (1 / 4 : ℝ), Real.rpow_nonneg hB0 _, fun n ↦ ?_⟩
  have hleB : ‖u n‖ ^ 4 * ((n : ℝ) + 1) ^ 5 ≤ B := by
    by_cases hn : n ≤ N
    · exact Finset.single_le_sum (f := fun k ↦ ‖u k‖ ^ 4 * ((k : ℝ) + 1) ^ 5)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ n)
      exact (htail k).trans <| Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 4 * ((j : ℝ) + 1) ^ 5)
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity)
    ((le_div_iff₀ (by positivity)).mpr hleB) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (‖u n‖ ^ 4) ^ (1 / 4 : ℝ) = ‖u n‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hrhs : (B / ((n : ℝ) + 1) ^ 5) ^ (1 / 4 : ℝ) =
      B ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := by
    rw [Real.div_rpow hB0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  rwa [hlhs, hrhs] at hrpow

private lemma coeff_decay_of_shift {a b : ℂ} {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hM : 0 ≤ M)
    (hnum : ∀ n : ℕ, ‖(a + (n : ℂ)) * (b + (n : ℂ))‖ ≤ ((n : ℝ) + s) ^ 2 + M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖ordinaryHypergeometricCoefficient a b ((2 * s + 1 / 2 : ℝ) : ℂ) n‖ ≤
        C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := by
  let c : ℝ := 2 * s + 1 / 2
  let N : ℕ := max 2 (Nat.ceil (27 * M + 20) + 1)
  refine norm_le_div_rpow_five_fourths (N := N) (le_max_left _ _) fun n hn ↦ ?_
  rw [ordinaryHypergeometricCoefficient_succ]
  have hden1 : ‖((c : ℂ) + (n : ℂ))‖ = (n : ℝ) + c := by
    rw [show (c : ℂ) + (n : ℂ) = (((n : ℝ) + c : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hNle : 27 * M + 20 ≤ (n : ℝ) := by
    have h2 : (Nat.ceil (27 * M + 20) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right 2 _).trans hn)
    exact (Nat.le_ceil _).trans h2
  have hpoly : (((n : ℝ) + s) ^ 2 + M) * (8 * (n : ℝ) + 19) ≤
      ((n : ℝ) + c) * ((n : ℝ) + 1) * (8 * (n : ℝ) + 8) := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hdiff : ((n : ℝ) + c) * ((n : ℝ) + 1) * (8 * (n : ℝ) + 8) -
        (((n : ℝ) + s) ^ 2 + M) * (8 * (n : ℝ) + 19) =
        (n : ℝ) ^ 2 + (16 - 6 * s - 8 * s ^ 2 - 8 * M) * (n : ℝ) +
          (4 + 16 * s - 19 * s ^ 2 - 19 * M) := by dsimp [c]; ring
    nlinarith
  have hdpos : 0 < ((n : ℝ) + c) * ((n : ℝ) + 1) := by positivity
  have hfac : ‖(a + (n : ℂ)) * (b + (n : ℂ)) * ((c : ℂ) + (n : ℂ))⁻¹ * ((n : ℂ) + 1)⁻¹‖ *
      (8 * (n : ℝ) + 19) ≤ 8 * (n : ℝ) + 8 := by
    simp only [norm_mul, norm_inv, hden1, hden2]
    rw [show ‖a + (n : ℂ)‖ * ‖b + (n : ℂ)‖ * ((n : ℝ) + c)⁻¹ * ((n : ℝ) + 1)⁻¹ *
          (8 * (n : ℝ) + 19) =
        (‖(a + (n : ℂ)) * (b + (n : ℂ))‖ * (8 * (n : ℝ) + 19)) /
          (((n : ℝ) + c) * ((n : ℝ) + 1)) by
      rw [norm_mul, div_eq_mul_inv, mul_inv]; ring, div_le_iff₀ hdpos]
    calc ‖(a + (n : ℂ)) * (b + (n : ℂ))‖ * (8 * (n : ℝ) + 19)
        ≤ (((n : ℝ) + s) ^ 2 + M) * (8 * (n : ℝ) + 19) :=
          mul_le_mul_of_nonneg_right (hnum n) (by positivity)
      _ ≤ (8 * (n : ℝ) + 8) * (((n : ℝ) + c) * ((n : ℝ) + 1)) := by linarith
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfac (norm_nonneg _)

private lemma cos_coeff_decay (lam : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℂ) n‖ ≤
        C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := by
  simpa using coeff_decay_of_shift (a := lam / 2) (b := -(lam / 2)) (s := 0) (M := ‖lam‖ ^ 2 / 4)
    (by norm_num) (by norm_num) (by positivity) fun n ↦ by
      rw [show (lam / 2 + (n : ℂ)) * (-(lam / 2) + (n : ℂ)) = (n : ℂ) ^ 2 - lam ^ 2 / 4 by ring,
        add_zero]
      exact (norm_sub_le _ _).trans_eq (by simp [norm_pow])

private lemma sin_coeff_decay (lam : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ) n‖ ≤
        C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := by
  have h := coeff_decay_of_shift (a := (1 + lam) / 2) (b := (1 - lam) / 2) (s := 1 / 2)
    (M := ‖lam‖ ^ 2 / 4) (by norm_num) (by norm_num) (by positivity) fun n ↦ by
      rw [show ((1 + lam) / 2 + (n : ℂ)) * ((1 - lam) / 2 + (n : ℂ)) =
          (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 - lam ^ 2 / 4 by push_cast; ring]
      have hpos : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
      exact (norm_sub_le _ _).trans_eq <| by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos, norm_div, norm_pow,
          Complex.norm_ofNat]
  have hc : ((2 * (1 / 2 : ℝ) + 1 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; norm_num
  rwa [hc] at h

private lemma summable_div_rpow_five_fourths (C : ℝ) :
    Summable (fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ)) := by
  have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num))
  refine (hshift.mul_left C).congr fun n ↦ ?_
  push_cast; ring

private lemma summable_of_decay_Icc {u : ℕ → ℂ} {C : ℝ}
    (hu : ∀ n : ℕ, ‖u n‖ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ u n * ((x ^ 2 : ℝ) : ℂ) ^ n) := by
  refine Summable.of_norm_bounded (summable_div_rpow_five_fourths C) fun n ↦ ?_
  have hx2_le : x ^ 2 ≤ 1 := by
    have habs : |x| ≤ 1 := abs_le.mpr hx
    nlinarith [sq_abs x, abs_nonneg x]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x)]
  calc ‖u n‖ * (x ^ 2) ^ n ≤ ‖u n‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (sq_nonneg x) hx2_le) (norm_nonneg _)
    _ = ‖u n‖ := mul_one _
    _ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := hu n

/-- Unconditional summability on $[-1, 1]$ of the complex-parameter Gauss hypergeometric series
for $\cos(\lambda \arcsin x)$. -/
theorem complex_summable_cos_arcsin_hypergeometric (lam : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℂ) n *
        ((x ^ 2 : ℝ) : ℂ) ^ n) := by
  obtain ⟨C, _, hC⟩ := cos_coeff_decay lam
  exact summable_of_decay_Icc hC hx

/-- Unconditional summability on $[-1, 1]$ of the real-parameter Gauss hypergeometric series
for $\cos(\lambda \arcsin x)$. -/
theorem summable_cos_arcsin_hypergeometric (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℝ) n * (x ^ 2) ^ n) := by
  rw [← Complex.summable_ofReal]
  refine (complex_summable_cos_arcsin_hypergeometric (lam : ℂ) hx).congr fun n ↦ ?_
  have hc := ordinaryHypergeometricCoefficient_ofReal (lam / 2) (-(lam / 2)) (1 / 2 : ℝ) n
  push_cast at hc ⊢; rw [hc]

/-- Unconditional summability on $[-1, 1]$ of the complex-parameter Gauss hypergeometric series
for $\sin(\lambda \arcsin x)$ with third parameter $c = 3/2$. -/
theorem complex_summable_sin_arcsin_hypergeometric (lam : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ) n *
        ((x ^ 2 : ℝ) : ℂ) ^ n) := by
  obtain ⟨C, _, hC⟩ := sin_coeff_decay lam
  exact summable_of_decay_Icc hC hx

/-- Unconditional summability on $[-1, 1]$ of the real-parameter Gauss hypergeometric series
for $\sin(\lambda \arcsin x)$ with third parameter $c = 3/2$. -/
theorem summable_sin_arcsin_hypergeometric (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℝ) n *
        (x ^ 2) ^ n) := by
  rw [← Complex.summable_ofReal]
  refine (complex_summable_sin_arcsin_hypergeometric (lam : ℂ) hx).congr fun n ↦ ?_
  have hc :=
    ordinaryHypergeometricCoefficient_ofReal ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℝ) n
  push_cast at hc ⊢; rw [hc]

/-! ### Even and odd power series and term-by-term differentiation on $(-1, 1)$ -/

private noncomputable def evenSeries (u : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, u n * (x : ℂ) ^ (2 * n)

private noncomputable def oddSeries (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, v n * (x : ℂ) ^ (2 * n + 1)

private lemma evenSeries_zero (u : ℕ → ℂ) : evenSeries u 0 = u 0 := by
  unfold evenSeries; rw [tsum_eq_single 0]; · simp
  · intro n hn; simp [hn]

private lemma oddSeries_zero (v : ℕ → ℂ) : oddSeries v 0 = 0 := by simp [oddSeries]

private lemma ordinaryHypergeometric_sq_eq_evenSeries (a b c : ℂ) (x : ℝ) :
    ordinaryHypergeometric a b c ((x ^ 2 : ℝ) : ℂ) =
      evenSeries (ordinaryHypergeometricCoefficient a b c) x := by
  rw [ordinaryHypergeometric_eq_tsum, evenSeries]
  exact tsum_congr fun n ↦ by simp only [smul_eq_mul, Complex.ofReal_pow, ← pow_mul]

private lemma continuousOn_evenSeries_of_decay {u : ℕ → ℂ} {C : ℝ}
    (hu : ∀ n : ℕ, ‖u n‖ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ)) :
    ContinuousOn (evenSeries u) (Set.Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum (fun n ↦ ?_) (summable_div_rpow_five_fourths C) fun n x hx ↦ ?_
  · exact (continuous_const.mul (Complex.continuous_ofReal.pow (2 * n))).continuousOn
  · rw [norm_mul, norm_pow, Complex.norm_real]
    calc ‖u n‖ * ‖x‖ ^ (2 * n) ≤ ‖u n‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg x) (abs_le.mpr hx)) (norm_nonneg _)
      _ = ‖u n‖ := mul_one _
      _ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := hu n

private lemma norm_two_mul_add_one_le (n : ℕ) : ‖2 * (n : ℂ) + 1‖ ≤ 2 * ((n : ℝ) + 1) := by
  rw [show 2 * (n : ℂ) + 1 = (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

private lemma norm_two_mul_add_two (n : ℕ) : ‖2 * (n : ℂ) + 2‖ = 2 * ((n : ℝ) + 1) := by
  rw [show 2 * (n : ℂ) + 2 = (((2 * ((n : ℝ) + 1) : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma summable_poly_mul_pow (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * r ^ (2 * n)) := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg r)]; nlinarith
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (r ^ 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr2
  have h2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * (r ^ 2) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr h1
  refine (h2.mul_right (r ^ 2)⁻¹).congr fun n ↦ ?_
  push_cast
  rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), mul_one, ← pow_mul]

private lemma norm_le_const_of_decay {u : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, ‖u n‖ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ)) :
    ∀ n : ℕ, ‖u n‖ ≤ C * ((n : ℝ) + 1) ^ 0 := fun n ↦ by
  have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (5 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  calc ‖u n‖ ≤ C / ((n : ℝ) + 1) ^ (5 / 4 : ℝ) := hu n
    _ ≤ C / 1 := div_le_div_of_nonneg_left hC (by norm_num) hge1
    _ = C * ((n : ℝ) + 1) ^ 0 := by simp

private lemma summable_evenSeries_of_poly {u : ℕ → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, ‖u n‖ ≤ C * ((n : ℝ) + 1) ^ k) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ u n * (x : ℂ) ^ (2 * n)) := by
  let r : ℝ := (|x| + 1) / 2
  have habs : |x| < 1 := abs_lt.mpr hx
  have hr0 : 0 < r := by positivity
  refine Summable.of_norm_bounded
    ((summable_poly_mul_pow k hr0 (by dsimp [r]; linarith)).mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real]
  calc ‖u n‖ * ‖x‖ ^ (2 * n) ≤ (C * ((n : ℝ) + 1) ^ k) * r ^ (2 * n) :=
        mul_le_mul (hu n) (pow_le_pow_left₀ (norm_nonneg x) (by dsimp [r]; linarith) _)
          (by positivity) (by positivity)
    _ = C * (((n : ℝ) + 1) ^ k * r ^ (2 * n)) := by ring

private lemma summable_oddSeries_of_poly {v : ℕ → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hv : ∀ n : ℕ, ‖v n‖ ≤ C * ((n : ℝ) + 1) ^ k) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ v n * (x : ℂ) ^ (2 * n + 1)) :=
  ((summable_evenSeries_of_poly hC hv hx).mul_right (x : ℂ)).congr fun n ↦ by rw [pow_succ]; ring

private lemma hasDerivAt_evenSeries {u : ℕ → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, ‖u n‖ ≤ C * ((n : ℝ) + 1) ^ k) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (evenSeries u)
      (oddSeries (fun n ↦ (2 * (n : ℂ) + 2) * u (n + 1)) x) x := by
  let r : ℝ := (|x| + 1) / 2
  have habs : |x| < 1 := abs_lt.mpr hx
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : x ∈ Set.Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  have h0r : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  let g : ℕ → ℝ → ℂ := fun n y ↦ u n * (y : ℂ) ^ (2 * n)
  let g' : ℕ → ℝ → ℂ := fun n y ↦ u n * ((2 * n : ℕ) : ℂ) * (y : ℂ) ^ (2 * n - 1)
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      ‖g' n y‖ ≤ (2 * C * r⁻¹) * (((n : ℝ) + 1) ^ (k + 1) * r ^ (2 * n)) := by
    intro n y hy
    cases n with
    | zero => simp only [g', Nat.cast_zero, mul_zero, zero_mul, norm_zero]; positivity
    | succ m =>
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      have hpow : ‖(y : ℂ) ^ (2 * (m + 1) - 1)‖ ≤ r ^ (2 * (m + 1)) * r⁻¹ := by
        rw [norm_pow, Complex.norm_real, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        calc ‖y‖ ^ (2 * m + 1) ≤ r ^ (2 * m + 1) := pow_le_pow_left₀ (norm_nonneg y) hyr _
          _ = r ^ (2 * (m + 1)) * r⁻¹ := by
              rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ r (2 * m + 1),
                mul_assoc, mul_inv_cancel₀ hr0.ne', mul_one]
      have hcoef : ‖((2 * (m + 1) : ℕ) : ℂ)‖ ≤ 2 * (((m + 1 : ℕ) : ℝ) + 1) := by
        rw [Complex.norm_natCast]; push_cast; linarith
      simp only [g', norm_mul]
      calc ‖u (m + 1)‖ * ‖((2 * (m + 1) : ℕ) : ℂ)‖ * ‖(y : ℂ) ^ (2 * (m + 1) - 1)‖
          ≤ (C * (((m + 1 : ℕ) : ℝ) + 1) ^ k) * (2 * (((m + 1 : ℕ) : ℝ) + 1)) *
              (r ^ (2 * (m + 1)) * r⁻¹) :=
            mul_le_mul (mul_le_mul (hu (m + 1)) hcoef (norm_nonneg _) (by positivity))
              hpow (norm_nonneg _) (by positivity)
        _ = (2 * C * r⁻¹) * ((((m + 1 : ℕ) : ℝ) + 1) ^ (k + 1) * r ^ (2 * (m + 1))) := by
            rw [pow_succ]; ring
  have hsum_u : Summable (fun n : ℕ ↦ (2 * C * r⁻¹) * (((n : ℝ) + 1) ^ (k + 1) * r ^ (2 * n))) :=
    (summable_poly_mul_pow (k + 1) hr0 hr1).mul_left (2 * C * r⁻¹)
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    simpa [g, g', mul_assoc] using ((hasDerivAt_pow (2 * n) (y : ℂ)).comp_ofReal).const_mul (u n)
  have hg0 : Summable (fun n : ℕ ↦ g n 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [g, hn0]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo
    hg_deriv hbound h0r hg0 hxr
  have hg'_sum : Summable (fun n : ℕ ↦ g' n x) :=
    Summable.of_norm_bounded hsum_u fun n ↦ hbound n x hxr
  have htsum_eq : (∑' n : ℕ, g' n x) =
      oddSeries (fun n ↦ (2 * (n : ℂ) + 2) * u (n + 1)) x := by
    rw [hg'_sum.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, mul_zero, zero_mul, zero_add, oddSeries]
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; push_cast; ring
  rwa [htsum_eq] at hderiv

private lemma hasDerivAt_oddSeries {v : ℕ → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hv : ∀ n : ℕ, ‖v n‖ ≤ C * ((n : ℝ) + 1) ^ k) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (oddSeries v)
      (evenSeries (fun n ↦ (2 * (n : ℂ) + 1) * v n) x) x := by
  let r : ℝ := (|x| + 1) / 2
  have habs : |x| < 1 := abs_lt.mpr hx
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : x ∈ Set.Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  have h0r : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  let g : ℕ → ℝ → ℂ := fun n y ↦ v n * (y : ℂ) ^ (2 * n + 1)
  let g' : ℕ → ℝ → ℂ := fun n y ↦ (2 * (n : ℂ) + 1) * v n * (y : ℂ) ^ (2 * n)
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      ‖g' n y‖ ≤ (2 * C) * (((n : ℝ) + 1) ^ (k + 1) * r ^ (2 * n)) := by
    intro n y hy
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    have hpow : ‖(y : ℂ) ^ (2 * n)‖ ≤ r ^ (2 * n) := by
      rw [norm_pow, Complex.norm_real]; exact pow_le_pow_left₀ (norm_nonneg y) hyr _
    simp only [g', norm_mul]
    calc ‖2 * (n : ℂ) + 1‖ * ‖v n‖ * ‖(y : ℂ) ^ (2 * n)‖
        ≤ (2 * ((n : ℝ) + 1)) * (C * ((n : ℝ) + 1) ^ k) * r ^ (2 * n) := by
          have h1 := mul_le_mul (norm_two_mul_add_one_le n) (hv n) (norm_nonneg _) (by positivity)
          exact mul_le_mul h1 hpow (norm_nonneg _) (by positivity)
      _ = (2 * C) * (((n : ℝ) + 1) ^ (k + 1) * r ^ (2 * n)) := by rw [pow_succ]; ring
  have hsum_u : Summable (fun n : ℕ ↦ (2 * C) * (((n : ℝ) + 1) ^ (k + 1) * r ^ (2 * n))) :=
    (summable_poly_mul_pow (k + 1) hr0 hr1).mul_left (2 * C)
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have hpow : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ (2 * n + 1))
        (((2 * n + 1 : ℕ) : ℂ) * (y : ℂ) ^ (2 * n)) y := by
      simpa using (hasDerivAt_pow (2 * n + 1) (y : ℂ)).comp_ofReal
    convert hpow.const_mul (v n) using 1; push_cast; ring
  exact hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo
    hg_deriv hbound h0r (by simp [g]) hxr

/-! ### ODE uniqueness, pullback along $\sin$, and closure extension -/

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t := by
  have hlin : HasDerivAt (fun s : ℂ ↦ c * s) c (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul c
  simpa [mul_comm] using (Complex.hasDerivAt_exp _ |>.comp (t : ℂ) hlin).comp_ofReal

private lemma hasDerivAt_ccos_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (c * (s : ℂ))) (-c * Complex.sin (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℂ ↦ c * s) c (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul c
  simpa [mul_comm] using (Complex.hasDerivAt_cos _ |>.comp (t : ℂ) hlin).comp_ofReal

private lemma hasDerivAt_csin_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (c * (s : ℂ))) (c * Complex.cos (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℂ ↦ c * s) c (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul c
  simpa [mul_comm] using (Complex.hasDerivAt_sin _ |>.comp (t : ℂ) hlin).comp_ofReal

private lemma ode_eq_zero_of_second_deriv {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b) (lam : ℂ)
    {u u' : ℝ → ℂ} (hu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Ioo a b, HasDerivAt u' (-lam ^ 2 * u t) t)
    (h0u : u 0 = 0) (h0u' : u' 0 = 0) :
    ∀ t ∈ Set.Ioo a b, u t = 0 := by
  by_cases hlam : lam = 0
  · have hu'_const : ∀ t ∈ Set.Ioo a b, u' t = 0 := fun t ht ↦ by
      have heq := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun s hs ↦ (hu' s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hu' s hs).deriv, hlam]; simp) ht h0
      rw [heq, h0u']
    intro t ht
    have heq := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun s hs ↦ (hu s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hu s hs).deriv, hu'_const s hs]; rfl) ht h0
    rw [heq, h0u]
  · have hlin_zero : ∀ σ : ℂ, σ ^ 2 = -1 → ∀ t ∈ Set.Ioo a b, u' t + σ * lam * u t = 0 := by
      intro σ hσ
      let v : ℝ → ℂ := fun t ↦ Complex.exp (-σ * lam * (t : ℂ)) * (u' t + σ * lam * u t)
      have hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v 0 t := by
        intro t ht
        have hfac : HasDerivAt (fun s : ℝ ↦ u' s + σ * lam * u s)
            (-lam ^ 2 * u t + σ * lam * u' t) t :=
          (hu' t ht).add ((hu t ht).const_mul (σ * lam))
        convert (hasDerivAt_cexp_mul (-σ * lam) t).mul hfac using 1
        linear_combination (Complex.exp (-σ * lam * (t : ℂ)) * lam ^ 2 * u t) * hσ
      intro t ht
      have heq := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun s hs ↦ (hv_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hv_deriv s hs).deriv) ht h0
      have hv0 : v t = 0 := by simpa [v, h0u, h0u'] using heq
      exact (mul_eq_zero.mp hv0).resolve_left (Complex.exp_ne_zero _)
    intro t ht
    have h1 := hlin_zero Complex.I Complex.I_sq t ht
    have h2 := hlin_zero (-Complex.I) (by simp [Complex.I_sq]) t ht
    have hsub : 2 * Complex.I * lam * u t = 0 := by linear_combination h1 - h2
    have hcoef : (2 : ℂ) * Complex.I * lam ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hlam
    exact (mul_eq_zero.mp hsub).resolve_left hcoef

private lemma eq_of_hypergeometric_ode (lam : ℂ) {f f' f'' target target' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hode : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - (x : ℂ) ^ 2) * f'' x - (x : ℂ) * f' x + lam ^ 2 * f x = 0)
    (htarget : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt target (target' t) t)
    (htarget' : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt target' (-lam ^ 2 * target t) t)
    (h0 : f 0 = target 0) (h0' : f' 0 = target' 0) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, f x = target (Real.arcsin x) := by
  let I : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hsin_mem : ∀ t ∈ I, Real.sin t ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨by rw [← Real.sin_pi_div_two, ← Real.sin_neg]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (le_of_lt ht.2) ht.1,
     by rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_of_lt ht.1) le_rfl ht.2⟩
  let u : ℝ → ℂ := fun t ↦ f (Real.sin t) - target t
  let u' : ℝ → ℂ := fun t ↦ (Real.cos t : ℂ) * f' (Real.sin t) - target' t
  have hu : ∀ t ∈ I, HasDerivAt u (u' t) t := fun t ht ↦ by
    have h := (hf _ (hsin_mem t ht)).scomp t (Real.hasDerivAt_sin t)
    rw [Complex.real_smul] at h
    exact h.sub (htarget t ht)
  have hu' : ∀ t ∈ I, HasDerivAt u' (-lam ^ 2 * u t) t := fun t ht ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
        (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
    have hf'_comp : HasDerivAt (fun s : ℝ ↦ f' (Real.sin s))
        ((Real.cos t : ℂ) * f'' (Real.sin t)) t := by
      have h := (hf' _ (hsin_mem t ht)).scomp t (Real.hasDerivAt_sin t)
      rw [Complex.real_smul] at h
      exact h
    convert (hcos.mul hf'_comp).sub (htarget' t ht) using 1
    have hcs : (Real.cos t : ℂ) ^ 2 = 1 - (Real.sin t : ℂ) ^ 2 := by exact_mod_cast Real.cos_sq' t
    have hode_t := hode _ (hsin_mem t ht)
    dsimp [u]
    linear_combination -hode_t - f'' (Real.sin t) * hcs
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hzero := ode_eq_zero_of_second_deriv h0I lam hu hu' (by simp [u, h0]) (by simp [u', h0'])
  intro x hx
  have hsub := hzero (Real.arcsin x)
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr hx.1, Real.arcsin_lt_pi_div_two.mpr hx.2⟩
  dsimp [u] at hsub
  rw [Real.sin_arcsin hx.1.le hx.2.le] at hsub
  exact sub_eq_zero.mp hsub

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (heq : Set.EqOn f g (Set.Ioo (-1 : ℝ) 1)) :
    Set.EqOn f g (Set.Icc (-1 : ℝ) 1) := by
  intro x hx
  have hmem : x ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact hx
  have : (𝓝[Set.Ioo (-1 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have htf : Filter.Tendsto f (𝓝[Set.Ioo (-1 : ℝ) 1] x) (𝓝 (f x)) :=
    (hf.continuousWithinAt hx).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
  have htg : Filter.Tendsto g (𝓝[Set.Ioo (-1 : ℝ) 1] x) (𝓝 (g x)) :=
    (hg.continuousWithinAt hx).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
  exact tendsto_nhds_unique
    (htf.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ heq hy)) htg

/-! ### Cosine and sine hypergeometric arcsine identities -/

/-- Complex-parameter Gauss hypergeometric representation of $\cos(\lambda \arcsin x)$ on
$[-1, 1]$. -/
theorem complex_cos_mul_arcsin_eq_ordinaryHypergeometric (lam : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Complex.cos (lam * (Real.arcsin x : ℂ)) =
      ordinaryHypergeometric (lam / 2) (-(lam / 2)) (1 / 2 : ℂ) ((x ^ 2 : ℝ) : ℂ) := by
  let c : ℕ → ℂ := ordinaryHypergeometricCoefficient (lam / 2) (-(lam / 2)) (1 / 2 : ℂ)
  obtain ⟨C, hC0, hC⟩ := cos_coeff_decay lam
  have hc0 : ∀ n : ℕ, ‖c n‖ ≤ C * ((n : ℝ) + 1) ^ 0 := norm_le_const_of_decay hC0 hC
  let c₁ : ℕ → ℂ := fun n ↦ (2 * (n : ℂ) + 2) * c (n + 1)
  let c₂ : ℕ → ℂ := fun n ↦ (2 * (n : ℂ) + 1) * c₁ n
  have hc₁ : ∀ n : ℕ, ‖c₁ n‖ ≤ (2 * C) * ((n : ℝ) + 1) ^ 1 := fun n ↦ by
    simp only [c₁, norm_mul, norm_two_mul_add_two, pow_one]
    calc 2 * ((n : ℝ) + 1) * ‖c (n + 1)‖
        ≤ 2 * ((n : ℝ) + 1) * (C * (((n + 1 : ℕ) : ℝ) + 1) ^ 0) :=
          mul_le_mul_of_nonneg_left (hc0 (n + 1)) (by positivity)
      _ = 2 * C * ((n : ℝ) + 1) := by simp; ring
  have hc₂ : ∀ n : ℕ, ‖c₂ n‖ ≤ (4 * C) * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    simp only [c₂, norm_mul]
    calc ‖2 * (n : ℂ) + 1‖ * ‖c₁ n‖
        ≤ (2 * ((n : ℝ) + 1)) * ((2 * C) * ((n : ℝ) + 1) ^ 1) :=
          mul_le_mul (norm_two_mul_add_one_le n) (hc₁ n) (norm_nonneg _) (by positivity)
      _ = 4 * C * ((n : ℝ) + 1) ^ 2 := by ring
  have hode : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - (y : ℂ) ^ 2) * evenSeries c₂ y - (y : ℂ) * oddSeries c₁ y +
        lam ^ 2 * evenSeries c y = 0 := by
    intro y hy
    have hs0 := summable_evenSeries_of_poly hC0 hc0 hy
    have hs1 := summable_oddSeries_of_poly (by positivity) hc₁ hy
    have hs2 := summable_evenSeries_of_poly (by positivity) hc₂ hy
    have hsum_a : Summable
        (fun n : ℕ ↦ (2 * (n : ℂ)) * (2 * (n : ℂ) - 1) * c n * (y : ℂ) ^ (2 * n)) := by
      rw [← summable_nat_add_iff 1]
      refine (hs2.mul_left ((y : ℂ) ^ 2)).congr fun n ↦ ?_
      simp only [c₂, c₁, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; push_cast; ring
    have hsum_b : Summable (fun n : ℕ ↦ (2 * (n : ℂ)) * c n * (y : ℂ) ^ (2 * n)) := by
      rw [← summable_nat_add_iff 1]
      refine (hs1.mul_left (y : ℂ)).congr fun n ↦ ?_
      simp only [c₁, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]; push_cast; ring
    have hsum_c : Summable (fun n : ℕ ↦ lam ^ 2 * c n * (y : ℂ) ^ (2 * n)) :=
      (hs0.mul_left (lam ^ 2)).congr fun n ↦ by ring
    have hshift2 : (y : ℂ) ^ 2 * evenSeries c₂ y =
        ∑' n : ℕ, (2 * (n : ℂ)) * (2 * (n : ℂ) - 1) * c n * (y : ℂ) ^ (2 * n) := by
      rw [hsum_a.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, evenSeries, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [c₂, c₁, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; push_cast; ring
    have hshift1 : (y : ℂ) * oddSeries c₁ y =
        ∑' n : ℕ, (2 * (n : ℂ)) * c n * (y : ℂ) ^ (2 * n) := by
      rw [hsum_b.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, oddSeries, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [c₁, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]; push_cast; ring
    have hlam_eq : lam ^ 2 * evenSeries c y = ∑' n : ℕ, lam ^ 2 * c n * (y : ℂ) ^ (2 * n) := by
      rw [evenSeries, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    calc (1 - (y : ℂ) ^ 2) * evenSeries c₂ y - (y : ℂ) * oddSeries c₁ y +
            lam ^ 2 * evenSeries c y
        = evenSeries c₂ y - (y : ℂ) ^ 2 * evenSeries c₂ y - (y : ℂ) * oddSeries c₁ y +
            lam ^ 2 * evenSeries c y := by ring
      _ = ∑' n : ℕ, (c₂ n - (2 * (n : ℂ)) * (2 * (n : ℂ) - 1) * c n -
            (2 * (n : ℂ)) * c n + lam ^ 2 * c n) * (y : ℂ) ^ (2 * n) := by
          rw [hshift2, hshift1, hlam_eq]
          change (∑' n : ℕ, c₂ n * (y : ℂ) ^ (2 * n)) - _ - _ + _ = _
          rw [← hs2.tsum_sub hsum_a, ← (hs2.sub hsum_a).tsum_sub hsum_b,
            ← ((hs2.sub hsum_a).sub hsum_b).tsum_add hsum_c]
          exact tsum_congr fun n ↦ by ring
      _ = 0 := by
          rw [tsum_congr fun n ↦ ?_, tsum_zero]
          have hrec := cos_coeff_recurrence lam n
          have hzero : c₂ n - (2 * (n : ℂ)) * (2 * (n : ℂ) - 1) * c n -
              (2 * (n : ℂ)) * c n + lam ^ 2 * c n = 0 := by
            dsimp [c₂, c₁, c]; linear_combination hrec
          rw [hzero, zero_mul]
  have hIoo : Set.EqOn (evenSeries c) (fun y : ℝ ↦ Complex.cos (lam * (Real.arcsin y : ℂ)))
      (Set.Ioo (-1 : ℝ) 1) := fun y hy ↦
    eq_of_hypergeometric_ode lam
      (fun z hz ↦ hasDerivAt_evenSeries hC0 hc0 hz)
      (fun z hz ↦ hasDerivAt_oddSeries (by positivity) hc₁ hz)
      hode (fun t _ ↦ hasDerivAt_ccos_mul lam t)
      (fun t _ ↦ by convert (hasDerivAt_csin_mul lam t).const_mul (-lam) using 1; ring)
      (by simp [evenSeries_zero, c, ordinaryHypergeometricCoefficient_zero])
      (by simp [oddSeries_zero]) y hy
  have hcont_rhs : ContinuousOn (fun y : ℝ ↦ Complex.cos (lam * (Real.arcsin y : ℂ)))
      (Set.Icc (-1 : ℝ) 1) :=
    (Complex.continuous_cos.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_arcsin))).continuousOn
  have hIcc := eqOn_Icc_of_eqOn_Ioo (continuousOn_evenSeries_of_decay hC) hcont_rhs hIoo hx
  rw [ordinaryHypergeometric_sq_eq_evenSeries]
  exact hIcc.symm

/-- Real-parameter Gauss hypergeometric representation of $\cos(\lambda \arcsin x)$ on
$[-1, 1]$. -/
theorem cos_mul_arcsin_eq_ordinaryHypergeometric (lam : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.cos (lam * Real.arcsin x) =
      ordinaryHypergeometric (lam / 2) (-(lam / 2)) (1 / 2 : ℝ) (x ^ 2) := by
  apply Complex.ofReal_injective
  have hc := complex_cos_mul_arcsin_eq_ordinaryHypergeometric (lam : ℂ) hx
  rw [Complex.ofReal_cos, Complex.ofReal_mul, hc, Complex.ofReal_pow]
  have hr := ordinaryHypergeometric_ofReal (lam / 2) (-(lam / 2)) (1 / 2 : ℝ) (x ^ 2)
  push_cast at hr; exact hr

/-- Complex-parameter Gauss hypergeometric representation of $\sin(\lambda \arcsin x)$ on
$[-1, 1]$ with third parameter $c = 3/2$. -/
theorem complex_sin_mul_arcsin_eq_ordinaryHypergeometric (lam : ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Complex.sin (lam * (Real.arcsin x : ℂ)) =
      lam * (x : ℂ) *
        ordinaryHypergeometric ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ) ((x ^ 2 : ℝ) : ℂ) := by
  let d : ℕ → ℂ := ordinaryHypergeometricCoefficient ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℂ)
  obtain ⟨C, hC0, hC⟩ := sin_coeff_decay lam
  have hd0 : ∀ n : ℕ, ‖d n‖ ≤ C * ((n : ℝ) + 1) ^ 0 := norm_le_const_of_decay hC0 hC
  let d₁ : ℕ → ℂ := fun n ↦ (2 * (n : ℂ) + 1) * d n
  let d₂ : ℕ → ℂ := fun n ↦ (2 * (n : ℂ) + 2) * d₁ (n + 1)
  have hd₁ : ∀ n : ℕ, ‖d₁ n‖ ≤ (2 * C) * ((n : ℝ) + 1) ^ 1 := fun n ↦ by
    simp only [d₁, norm_mul]
    calc ‖2 * (n : ℂ) + 1‖ * ‖d n‖
        ≤ (2 * ((n : ℝ) + 1)) * (C * ((n : ℝ) + 1) ^ 0) :=
          mul_le_mul (norm_two_mul_add_one_le n) (hd0 n) (norm_nonneg _) (by positivity)
      _ = 2 * C * ((n : ℝ) + 1) ^ 1 := by simp; ring
  have hd₂ : ∀ n : ℕ, ‖d₂ n‖ ≤ (12 * C) * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have h3 : ‖2 * ((n + 1 : ℕ) : ℂ) + 1‖ ≤ 6 * ((n : ℝ) + 1) :=
      (norm_two_mul_add_one_le (n + 1)).trans <| by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [d₂, d₁, norm_mul, norm_two_mul_add_two]
    calc 2 * ((n : ℝ) + 1) * (‖2 * ((n + 1 : ℕ) : ℂ) + 1‖ * ‖d (n + 1)‖)
        ≤ 2 * ((n : ℝ) + 1) * ((6 * ((n : ℝ) + 1)) * (C * (((n + 1 : ℕ) : ℝ) + 1) ^ 0)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h3 (hd0 (n + 1)) (norm_nonneg _) (by positivity)) (by positivity)
      _ = 12 * C * ((n : ℝ) + 1) ^ 2 := by simp; ring
  have hode_d : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - (y : ℂ) ^ 2) * oddSeries d₂ y - (y : ℂ) * evenSeries d₁ y +
        lam ^ 2 * oddSeries d y = 0 := by
    intro y hy
    have hs0 := summable_oddSeries_of_poly hC0 hd0 hy
    have hs1 := summable_evenSeries_of_poly (by positivity) hd₁ hy
    have hs2 := summable_oddSeries_of_poly (by positivity) hd₂ hy
    have hsum_a : Summable
        (fun n : ℕ ↦ (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * d n * (y : ℂ) ^ (2 * n + 1)) := by
      rw [← summable_nat_add_iff 1]
      refine (hs2.mul_left ((y : ℂ) ^ 2)).congr fun n ↦ ?_
      simp only [d₂, d₁, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      push_cast; ring
    have hsum_b : Summable (fun n : ℕ ↦ (2 * (n : ℂ) + 1) * d n * (y : ℂ) ^ (2 * n + 1)) :=
      (hs1.mul_left (y : ℂ)).congr fun n ↦ by simp only [d₁, pow_succ]; ring
    have hsum_c : Summable (fun n : ℕ ↦ lam ^ 2 * d n * (y : ℂ) ^ (2 * n + 1)) :=
      (hs0.mul_left (lam ^ 2)).congr fun n ↦ by ring
    have hshift2 : (y : ℂ) ^ 2 * oddSeries d₂ y =
        ∑' n : ℕ, (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * d n * (y : ℂ) ^ (2 * n + 1) := by
      rw [hsum_a.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, oddSeries, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [d₂, d₁, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
        push_cast; ring
    have hshift1 : (y : ℂ) * evenSeries d₁ y =
        ∑' n : ℕ, (2 * (n : ℂ) + 1) * d n * (y : ℂ) ^ (2 * n + 1) := by
      rw [evenSeries, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp only [d₁, pow_succ]; ring
    have hlam_eq : lam ^ 2 * oddSeries d y =
        ∑' n : ℕ, lam ^ 2 * d n * (y : ℂ) ^ (2 * n + 1) := by
      rw [oddSeries, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    calc (1 - (y : ℂ) ^ 2) * oddSeries d₂ y - (y : ℂ) * evenSeries d₁ y +
            lam ^ 2 * oddSeries d y
        = oddSeries d₂ y - (y : ℂ) ^ 2 * oddSeries d₂ y - (y : ℂ) * evenSeries d₁ y +
            lam ^ 2 * oddSeries d y := by ring
      _ = ∑' n : ℕ, (d₂ n - (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * d n -
            (2 * (n : ℂ) + 1) * d n + lam ^ 2 * d n) * (y : ℂ) ^ (2 * n + 1) := by
          rw [hshift2, hshift1, hlam_eq]
          change (∑' n : ℕ, d₂ n * (y : ℂ) ^ (2 * n + 1)) - _ - _ + _ = _
          rw [← hs2.tsum_sub hsum_a, ← (hs2.sub hsum_a).tsum_sub hsum_b,
            ← ((hs2.sub hsum_a).sub hsum_b).tsum_add hsum_c]
          exact tsum_congr fun n ↦ by ring
      _ = 0 := by
          rw [tsum_congr fun n ↦ ?_, tsum_zero]
          have hrec := sin_coeff_recurrence lam n
          have hzero : d₂ n - (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * d n -
              (2 * (n : ℂ) + 1) * d n + lam ^ 2 * d n = 0 := by
            dsimp [d₂, d₁, d]; push_cast; linear_combination hrec
          rw [hzero, zero_mul]
  have hIoo : Set.EqOn (fun y : ℝ ↦ lam * (y : ℂ) * evenSeries d y)
      (fun y : ℝ ↦ Complex.sin (lam * (Real.arcsin y : ℂ))) (Set.Ioo (-1 : ℝ) 1) := fun y hy ↦ by
    have hodd : lam * oddSeries d y = lam * (y : ℂ) * evenSeries d y := by
      rw [oddSeries, evenSeries, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_succ]; ring
    dsimp only; rw [← hodd]
    exact eq_of_hypergeometric_ode lam
      (fun z hz ↦ (hasDerivAt_oddSeries hC0 hd0 hz).const_mul lam)
      (fun z hz ↦ (hasDerivAt_evenSeries (by positivity) hd₁ hz).const_mul lam)
      (fun z hz ↦ by have h := hode_d z hz; linear_combination lam * h)
      (fun t _ ↦ hasDerivAt_csin_mul lam t)
      (fun t _ ↦ by convert (hasDerivAt_ccos_mul lam t).const_mul lam using 1; ring)
      (by simp [oddSeries_zero])
      (by simp [evenSeries_zero, d, ordinaryHypergeometricCoefficient_zero]) y hy
  have hcont_lhs : ContinuousOn (fun y : ℝ ↦ lam * (y : ℂ) * evenSeries d y)
      (Set.Icc (-1 : ℝ) 1) :=
    (continuous_const.mul Complex.continuous_ofReal).continuousOn.mul
      (continuousOn_evenSeries_of_decay hC)
  have hcont_rhs : ContinuousOn (fun y : ℝ ↦ Complex.sin (lam * (Real.arcsin y : ℂ)))
      (Set.Icc (-1 : ℝ) 1) :=
    (Complex.continuous_sin.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_arcsin))).continuousOn
  have hIcc := eqOn_Icc_of_eqOn_Ioo hcont_lhs hcont_rhs hIoo hx
  rw [ordinaryHypergeometric_sq_eq_evenSeries]
  exact hIcc.symm

/-- Real-parameter Gauss hypergeometric representation of $\sin(\lambda \arcsin x)$ on $[-1, 1]$
with third parameter $c = 3/2$. -/
theorem sin_mul_arcsin_eq_ordinaryHypergeometric (lam : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sin (lam * Real.arcsin x) =
      lam * x * ordinaryHypergeometric ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℝ) (x ^ 2) := by
  apply Complex.ofReal_injective
  have hs := complex_sin_mul_arcsin_eq_ordinaryHypergeometric (lam : ℂ) hx
  rw [Complex.ofReal_sin, Complex.ofReal_mul, hs]
  have hr := ordinaryHypergeometric_ofReal ((1 + lam) / 2) ((1 - lam) / 2) (3 / 2 : ℝ) (x ^ 2)
  push_cast at hr ⊢; rw [hr]

/-! ### Counterexample to the printed source sine formula with $c = 1/2$ -/

/-- Explicit counterexample at $\lambda = 3$, $x = 1/2$ refuting the sine hypergeometric formula
with misprinted third parameter $c = 1/2$: the left-hand side is $\sin(3 \arcsin(1/2)) = 1$, while
the terminating hypergeometric series evaluates to $1 + 2 \cdot (-1) / (1/2) \cdot (1/4) = 0$. -/
theorem sin_mul_arcsin_source_hypergeometric_ne_at_three_half :
    Real.sin (3 * Real.arcsin (1 / 2 : ℝ)) ≠
      3 * (1 / 2 : ℝ) *
        ordinaryHypergeometric ((1 + 3) / 2) ((1 - 3) / 2) (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) := by
  have harcsin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlhs : Real.sin (3 * Real.arcsin (1 / 2 : ℝ)) = 1 := by
    rw [harcsin, show (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hF : ordinaryHypergeometric ((1 + 3) / 2) ((1 - 3) / 2) (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) =
      0 := by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
        ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one]
      norm_num
    · intro n hn
      have h1lt : 1 < n := by simp only [Finset.mem_range, not_lt] at hn; omega
      have hpoch : (ascPochhammer ℝ n).eval ((1 - 3) / 2 : ℝ) = 0 :=
        (ascPochhammer_eval_eq_zero_iff n _).mpr ⟨1, h1lt, by norm_num⟩
      simp [hpoch]
  rw [hlhs, hF]; norm_num

/-- Existential counterexample refuting the sine hypergeometric formula with misprinted third
parameter $c = 1/2$ on $(-1, 1)$. -/
theorem sin_mul_arcsin_source_hypergeometric_counterexample :
    ∃ (lam x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Real.sin (lam * Real.arcsin x) ≠
        lam * x * ordinaryHypergeometric ((1 + lam) / 2) ((1 - lam) / 2) (1 / 2 : ℝ) (x ^ 2) :=
  ⟨3, 1 / 2, by norm_num, sin_mul_arcsin_source_hypergeometric_ne_at_three_half⟩

end Papers.arxiv_2201_09262
