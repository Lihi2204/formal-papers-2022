module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hyekyung Kim (Hye Kyung Kim),
   and Taekyun Kim, "Some identities on generalized harmonic numbers and generalized harmonic
   functions", arXiv:2212.14850 (v1), https://arxiv.org/abs/2212.14850.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel

/-!
# Preliminaries on Zeta Functions, Bernoulli Numbers, Harmonic Numbers, and Binomial Inversion

Foundational definitions and classical identities covering Section 1 (`\eqref{1}`–`\eqref{10}` and
Theorem 1.1) of Dae San Kim, Hyekyung Kim, and Taekyun Kim, *Some identities on generalized
harmonic numbers and generalized harmonic functions*, `arXiv:2212.14850v1`
(`main.tex`).

## Main declarations

- **Hurwitz zeta series**: `Papers.arxiv_2212_14850.hurwitzZetaSeries`,
  `Papers.arxiv_2212_14850.hurwitzZetaSeries_def`, `Papers.arxiv_2212_14850.hurwitzZetaReal`,
  `Papers.arxiv_2212_14850.hurwitzZetaReal_def`,
  `Papers.arxiv_2212_14850.summable_hurwitzZetaSeries`,
  `Papers.arxiv_2212_14850.hasSum_hurwitzZetaSeries`,
  `Papers.arxiv_2212_14850.summable_hurwitzZetaReal`,
  `Papers.arxiv_2212_14850.hasSum_hurwitzZetaReal`,
  `Papers.arxiv_2212_14850.hurwitzZetaSeries_natCast_eq_hurwitzZetaNat`,
  `Papers.arxiv_2212_14850.hurwitzZetaReal_eq_re_hurwitzZetaSeries`,
  `Papers.arxiv_2212_14850.hurwitzZetaSeries_mem_Ioc_eq_hurwitzZeta`,
  `Papers.arxiv_2212_14850.hurwitzZetaSeries_one_eq_riemannZeta`,
  `Papers.arxiv_2212_14850.hurwitzZetaReal_one_eq_re_riemannZeta`.
- **Riemann zeta & Bernoulli background**: `Papers.arxiv_2212_14850.riemannZeta_eq_tsum_pnat`,
  `Papers.arxiv_2212_14850.riemannZeta_two_mul_nat_eq`,
  `Papers.arxiv_2212_14850.hasSum_bernoulli_generating_complex`,
  `Papers.arxiv_2212_14850.bernoulli_values_small`,
  `Papers.arxiv_2212_14850.riemannZeta_special_values_re`,
  `Papers.arxiv_2212_14850.riemannZeta_special_values_complex`.
- **Harmonic generating function**: `Papers.arxiv_2212_14850.hasSum_harmonic_mul_pow`,
  `Papers.arxiv_2212_14850.tsum_harmonic_mul_pow`.
- **Gamma & Beta relations**: `Papers.arxiv_2212_14850.gamma_integral_and_functional`,
  `Papers.arxiv_2212_14850.betaIntegral_eq_gamma_mul_div_gamma`.
- **Binomial inversion**: `Papers.arxiv_2212_14850.binomial_inversion_of_eq`,
  `Papers.arxiv_2212_14850.binomial_inversion_le_iff`,
  `Papers.arxiv_2212_14850.binomial_inversion_forall_iff`.

## Source correspondence

- `main.tex`, Section 1:
  - Displayed Riemann zeta Dirichlet series: `Papers.arxiv_2212_14850.riemannZeta_eq_tsum_pnat`.
  - `\eqref{1}`: `Papers.arxiv_2212_14850.riemannZeta_two_mul_nat_eq`.
  - `\eqref{2}`: `Papers.arxiv_2212_14850.hasSum_bernoulli_generating_complex`,
    `Papers.arxiv_2212_14850.bernoulli_values_small`.
  - `\eqref{3}`: `Papers.arxiv_2212_14850.riemannZeta_special_values_re`,
    `Papers.arxiv_2212_14850.riemannZeta_special_values_complex`.
  - `\eqref{4}`: `Papers.arxiv_2212_14850.hurwitzZetaSeries`,
    `Papers.arxiv_2212_14850.hurwitzZetaSeries_def`, `Papers.arxiv_2212_14850.hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.hurwitzZetaReal_def`,
    `Papers.arxiv_2212_14850.summable_hurwitzZetaSeries`,
    `Papers.arxiv_2212_14850.hasSum_hurwitzZetaSeries`,
    `Papers.arxiv_2212_14850.summable_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.hasSum_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.hurwitzZetaSeries_natCast_eq_hurwitzZetaNat`,
    `Papers.arxiv_2212_14850.hurwitzZetaReal_eq_re_hurwitzZetaSeries`,
    `Papers.arxiv_2212_14850.hurwitzZetaSeries_mem_Ioc_eq_hurwitzZeta`,
    `Papers.arxiv_2212_14850.hurwitzZetaSeries_one_eq_riemannZeta`,
    `Papers.arxiv_2212_14850.hurwitzZetaReal_one_eq_re_riemannZeta`.
  - `\eqref{5}`–`\eqref{7}`: Mathlib's `harmonic` (`harmonic_zero`, `harmonic_succ`),
    `Papers.arxiv_2212_14850.hasSum_harmonic_mul_pow`,
    `Papers.arxiv_2212_14850.tsum_harmonic_mul_pow`.
  - `\eqref{8}`–`\eqref{10}`: `Papers.arxiv_2212_14850.gamma_integral_and_functional`,
    `Papers.arxiv_2212_14850.betaIntegral_eq_gamma_mul_div_gamma`.
  - Theorem 1.1: `Papers.arxiv_2212_14850.binomial_inversion_of_eq`,
    `Papers.arxiv_2212_14850.binomial_inversion_le_iff`,
    `Papers.arxiv_2212_14850.binomial_inversion_forall_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14850

section HurwitzZeta

/-- Complex Hurwitz zeta series $\zeta(x, s) = \sum_{n=0}^\infty \frac{1}{(n + x)^s}$. -/
noncomputable def hurwitzZetaSeries (x : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / ((n : ℂ) + (x : ℂ)) ^ s

/-- Definitional unfolding of `Papers.arxiv_2212_14850.hurwitzZetaSeries`. -/
theorem hurwitzZetaSeries_def (x : ℝ) (s : ℂ) :
    hurwitzZetaSeries x s = ∑' n : ℕ, 1 / ((n : ℂ) + (x : ℂ)) ^ s := by rfl

/-- Real integer-order Hurwitz zeta series
$\zeta(x, r) = \sum_{n=0}^\infty \frac{1}{(n + x)^r}$. -/
noncomputable def hurwitzZetaReal (x : ℝ) (r : ℕ) : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ r

/-- Definitional unfolding of `Papers.arxiv_2212_14850.hurwitzZetaReal`. -/
theorem hurwitzZetaReal_def (x : ℝ) (r : ℕ) :
    hurwitzZetaReal x r = ∑' n : ℕ, 1 / ((n : ℝ) + x) ^ r := by rfl

/-- The complex Hurwitz zeta series `Papers.arxiv_2212_14850.hurwitzZetaSeries x s` is summable
for `0 < x` and `1 < s.re`. -/
theorem summable_hurwitzZetaSeries {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ 1 / ((n : ℂ) + (x : ℂ)) ^ s := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  refine Summable.of_norm_bounded hp fun n ↦ ?_
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + x := by positivity
  have hcast : (((n + 1 : ℕ) : ℂ) + (x : ℂ)) = ((((n + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) := by
    push_cast; rfl
  rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos s]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

/-- For `0 < x` and `1 < s.re`, the Dirichlet terms `1 / (n + x) ^ s` sum to
`Papers.arxiv_2212_14850.hurwitzZetaSeries x s`. -/
theorem hasSum_hurwitzZetaSeries {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (x : ℂ)) ^ s) (hurwitzZetaSeries x s) :=
  (summable_hurwitzZetaSeries hx hs).hasSum

/-- The real integer-order Hurwitz zeta series `Papers.arxiv_2212_14850.hurwitzZetaReal x r` is
summable for `0 < x` and `2 ≤ r`. -/
theorem summable_hurwitzZetaReal {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 2 ≤ r) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + x) ^ r := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ r :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith) r

/-- For `0 < x` and `2 ≤ r`, the terms `1 / (n + x) ^ r` sum to
`Papers.arxiv_2212_14850.hurwitzZetaReal x r`. -/
theorem hasSum_hurwitzZetaReal {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 2 ≤ r) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + x) ^ r) (hurwitzZetaReal x r) :=
  (summable_hurwitzZetaReal hx hr).hasSum

/-- Agreement of `Papers.arxiv_2212_14850.hurwitzZetaSeries x (r : ℂ)` with
`SelbergClass.hurwitzZetaNat r x` for `2 ≤ r`. -/
theorem hurwitzZetaSeries_natCast_eq_hurwitzZetaNat {x : ℝ} {r : ℕ} (hr : 2 ≤ r) :
    hurwitzZetaSeries x (r : ℂ) = SelbergClass.hurwitzZetaNat r (x : ℂ) := by
  rw [hurwitzZetaSeries_def]
  simp_rw [Complex.cpow_natCast]
  exact (SelbergClass.hasSum_hurwitzZetaNat hr (x : ℂ)).tsum_eq

/-- Real integer-order Hurwitz zeta equals the real part of
`Papers.arxiv_2212_14850.hurwitzZetaSeries x r` for `0 < x` and `2 ≤ r`. -/
theorem hurwitzZetaReal_eq_re_hurwitzZetaSeries {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 2 ≤ r) :
    hurwitzZetaReal x r = (hurwitzZetaSeries x (r : ℂ)).re := by
  have hs : 1 < (r : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < r)
  have hre := Complex.hasSum_re (hasSum_hurwitzZetaSeries hx hs)
  refine (hasSum_hurwitzZetaReal hx hr).unique ?_
  refine hre.congr_fun fun n ↦ ?_
  have hcast : 1 / ((n : ℂ) + (x : ℂ)) ^ (r : ℂ) = (((1 / ((n : ℝ) + x) ^ r : ℝ)) : ℂ) := by
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- For `x ∈ Set.Ioc 0 1` and `1 < s.re`, `Papers.arxiv_2212_14850.hurwitzZetaSeries x s` agrees
with Mathlib's `HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s`. -/
theorem hurwitzZetaSeries_mem_Ioc_eq_hurwitzZeta {x : ℝ} (hx : x ∈ Set.Ioc 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZetaSeries x s = HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s := by
  rw [hurwitzZetaSeries_def]
  have hsum := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (Set.Ioc_subset_Icc_self hx) hs
  exact hsum.tsum_eq

/-- At `x = 1` and `1 < s.re`, `Papers.arxiv_2212_14850.hurwitzZetaSeries 1 s` equals
`riemannZeta s`. -/
theorem hurwitzZetaSeries_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    hurwitzZetaSeries 1 s = riemannZeta s := by
  rw [hurwitzZetaSeries_def, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- At `x = 1` and `2 ≤ r`, `Papers.arxiv_2212_14850.hurwitzZetaReal 1 r` equals
`(riemannZeta r).re`. -/
theorem hurwitzZetaReal_one_eq_re_riemannZeta {r : ℕ} (hr : 2 ≤ r) :
    hurwitzZetaReal 1 r = (riemannZeta (r : ℂ)).re := by
  have hs : 1 < (r : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < r)
  rw [hurwitzZetaReal_eq_re_hurwitzZetaSeries zero_lt_one hr,
    hurwitzZetaSeries_one_eq_riemannZeta hs]

end HurwitzZeta

section RiemannZetaAndBernoulli

/-- Dirichlet series representation of `riemannZeta s` over `ℕ+` for `1 < s.re`. -/
theorem riemannZeta_eq_tsum_pnat {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ+, 1 / (n : ℂ) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  symm
  refine (tsum_pnat_eq_tsum_succ (f := fun n ↦ 1 / (n : ℂ) ^ s)).trans ?_
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- Euler's formula for `riemannZeta (2 * n)` in terms of `bernoulli (2 * n)` for `1 ≤ n`. -/
theorem riemannZeta_two_mul_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    riemannZeta (2 * (n : ℂ)) =
      (-1 : ℂ) ^ (n + 1) * bernoulli (2 * n) / (2 * ((2 * n).factorial : ℂ)) *
        (2 * Real.pi) ^ (2 * n) := by
  have hn0 : n ≠ 0 := by omega
  have h := riemannZeta_two_mul_nat hn0
  rw [show (2 : ℂ) * (n : ℕ) = 2 * (n : ℂ) by rfl] at h
  rw [h]
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [mul_pow, hpow]
  have hfac : ((2 * n).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  field_simp [hfac]

/-- Complex exponential generating series for `bernoulli n` on `0 < ‖t‖ < 2 * π`. -/
theorem hasSum_bernoulli_generating_complex {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) * t ^ n / (n.factorial : ℂ))
      (t / (Complex.exp t - 1)) := by
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) ht
  rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 ht0, zero_mul, Complex.exp_zero, mul_one] at h
  refine h.congr_fun fun n ↦ ?_
  have h0 : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) = (bernoulli n : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_zero_map,
      Polynomial.bernoulli_eval_zero, eq_ratCast]
  rw [h0]

/-- Explicit values of `bernoulli n` for `n = 0, 1, 2, 4, 6, 8`. -/
theorem bernoulli_values_small :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧
      bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 := by
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 1 / 6 := by rw [bernoulli_two]; norm_num
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    exact bernoulli'_four
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h6 : bernoulli 6 = 1 / 42 := by
    have hsum := sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
      at hsum
    norm_num [Nat.choose] at hsum
    linarith
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h8 : bernoulli 8 = -1 / 30 := by
    have hsum := sum_bernoulli 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5,
      h6, h7] at hsum
    norm_num [Nat.choose] at hsum
    linarith
  exact ⟨h0, h1, h2, h4, h6, h8⟩

/-- Special values of `riemannZeta` at `2, 4, 6, 8` in `ℂ`. -/
theorem riemannZeta_special_values_complex :
    riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 ∧
      riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 ∧
      riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 ∧
      riemannZeta 8 = (Real.pi : ℂ) ^ 8 / 9450 := by
  rcases bernoulli_values_small with ⟨_, _, h2, h4, h6, h8⟩
  have hz2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    have h := riemannZeta_two_mul_nat_eq (n := 1) le_rfl
    norm_num [Nat.factorial, h2] at h
    rw [h]
    ring
  have hz4 : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
    have h := riemannZeta_two_mul_nat_eq (n := 2) (by decide)
    norm_num [Nat.factorial, h4] at h
    rw [h]
    ring
  have hz6 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat_eq (n := 3) (by decide)
    norm_num [Nat.factorial, h6] at h
    rw [h]
    ring
  have hz8 : riemannZeta 8 = (Real.pi : ℂ) ^ 8 / 9450 := by
    have h := riemannZeta_two_mul_nat_eq (n := 4) (by decide)
    norm_num [Nat.factorial, h8] at h
    rw [h]
    ring
  exact ⟨hz2, hz4, hz6, hz8⟩

/-- Real parts of `riemannZeta` at `2, 4, 6, 8`. -/
theorem riemannZeta_special_values_re :
    (riemannZeta 2).re = Real.pi ^ 2 / 6 ∧
      (riemannZeta 4).re = Real.pi ^ 4 / 90 ∧
      (riemannZeta 6).re = Real.pi ^ 6 / 945 ∧
      (riemannZeta 8).re = Real.pi ^ 8 / 9450 := by
  rcases riemannZeta_special_values_complex with ⟨hz2, hz4, hz6, hz8⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Complex.div_ofNat, ← Complex.ofReal_pow] using congrArg Complex.re hz2
  · simpa [Complex.div_ofNat, ← Complex.ofReal_pow] using congrArg Complex.re hz4
  · simpa [Complex.div_ofNat, ← Complex.ofReal_pow] using congrArg Complex.re hz6
  · simpa [Complex.div_ofNat, ← Complex.ofReal_pow] using congrArg Complex.re hz8

end RiemannZetaAndBernoulli

section HarmonicGenerating

private lemma harmonic_cast_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i + 1 : ℝ)⁻¹) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Finset.sum_range_succ, Rat.cast_add, ih]
    push_cast
    rfl

private lemma hasSum_harmonic_mul_pow_nat {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * x ^ n) (-Real.log (1 - x) / (1 - x)) := by
  let f : ℕ → ℝ := fun k ↦ x ^ k / (k : ℝ)
  let g : ℕ → ℝ := fun k ↦ x ^ k
  have hf_norm : Summable fun k : ℕ ↦ ‖f k‖ := by
    refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    cases k with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      exact div_le_self (pow_nonneg (abs_nonneg x) _) hm
  have hg_norm : Summable fun k : ℕ ↦ ‖g k‖ := by
    simpa [g, Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg x) hx
  have hf_hasSum : HasSum f (-Real.log (1 - x)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [f] using Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hg_hasSum : HasSum g (1 - x)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hx
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_hasSum.tsum_eq, hg_hasSum.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [Finset.sum_range_succ']
  have h0 : f 0 * g (n - 0) = 0 := by simp [f]
  rw [h0, add_zero, harmonic_cast_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i + 1 ≤ n := Finset.mem_range.mp hi
  dsimp only [f, g]
  rw [Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' hi_lt]
  ring

/-- Power series generating function of the harmonic numbers on `|x| < 1`. -/
theorem hasSum_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * x ^ (n + 1)) (-Real.log (1 - x) / (1 - x)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_harmonic_mul_pow_nat hx)
  simpa [harmonic_zero] using h

/-- Value of the harmonic generating series `∑' n, harmonic n * x ^ n` on `|x| < 1`. -/
theorem tsum_harmonic_mul_pow {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (harmonic n : ℝ) * x ^ n) = -Real.log (1 - x) / (1 - x) :=
  (hasSum_harmonic_mul_pow_nat hx).tsum_eq

end HarmonicGenerating

section GammaAndBeta

/-- Integral representation, functional equation, and unit normalization of `Complex.Gamma` for
`0 < s.re`. -/
theorem gamma_integral_and_functional {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-t) * (t : ℂ) ^ (s - 1)) ∧
      Complex.Gamma (s + 1) = s * Complex.Gamma s ∧ Complex.Gamma 1 = 1 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  refine ⟨?_, Complex.Gamma_add_one s hs0, Complex.Gamma_one⟩
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg]

/-- Euler Beta-Gamma identity `B(α, β) = Γ(α) Γ(β) / Γ(α + β)` for `0 < α.re` and
`0 < β.re`. -/
theorem betaIntegral_eq_gamma_mul_div_gamma {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    Complex.betaIntegral α β = Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) :=
  Complex.betaIntegral_eq_Gamma_mul_div α β hα hβ

end GammaAndBeta

section BinomialInversion

private lemma sum_range_choose_mul_neg_one_pow {R : Type*} [CommRing R] (m : ℕ) :
    (∑ t ∈ Finset.range (m + 1), (m.choose t : R) * (-1 : R) ^ t) = if m = 0 then 1 else 0 := by
  have h := (add_pow (-1 : R) 1 m).symm
  rw [neg_add_cancel, zero_pow_eq] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) h
  rw [one_pow, mul_one, mul_comm]

/-- Single-direction binomial inversion: if `b k = ∑ j ≤ k, C(k, j) * (-1)^j * a j` for all
`k ≤ n`, then `a n = ∑ k ≤ n, C(n, k) * (-1)^k * b k`. -/
theorem binomial_inversion_of_eq {R : Type*} [CommRing R] {a b : ℕ → R} {n : ℕ}
    (h : ∀ k ≤ n, b k = ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (-1 : R) ^ j * a j) :
    a n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (-1 : R) ^ k * b k := by
  have hsub :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (-1 : R) ^ k * b k =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((n.choose k * k.choose j : ℕ) : R) * (-1 : R) ^ (k + j) * a j := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [h k hk_le, Finset.mul_sum]
    have hext :
        ∑ j ∈ Finset.range (k + 1),
          (n.choose k : R) * (-1 : R) ^ k * ((k.choose j : R) * (-1 : R) ^ j * a j) =
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose k * k.choose j : ℕ) : R) * (-1 : R) ^ (k + j) * a j := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk_le 1)) fun j _ hjk ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        rw [pow_add]
        ring
      · have hkj : k < j := by
          rw [Finset.mem_range, not_lt] at hjk
          omega
        simp [Nat.choose_eq_zero_of_lt hkj]
    exact hext
  rw [hsub, Finset.sum_comm]
  have hcol (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k * k.choose j : ℕ) : R) * (-1 : R) ^ (k + j) * a j =
      if j = n then a n else 0 := by
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), ((n.choose k * k.choose j : ℕ) : R) * (-1 : R) ^ (k + j) =
          ∑ k ∈ Finset.Ico j (n + 1),
            ((n.choose k * k.choose j : ℕ) : R) * (-1 : R) ^ (k + j) := by
      refine (Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le j) |>.trans
        (by intro x hx; simpa using Finset.mem_Ico.mp hx |>.2)) fun k hk hkj ↦ ?_).symm
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico, not_and] at hkj
      have hkj_lt : k < j := by
        by_contra hge
        exact hkj (not_lt.mp hge) hk
      simp [Nat.choose_eq_zero_of_lt hkj_lt]
    rw [hsplit, Finset.sum_Ico_eq_sum_range]
    have hterm :
        ∑ t ∈ Finset.range (n + 1 - j),
          ((n.choose (j + t) * (j + t).choose j : ℕ) : R) * (-1 : R) ^ (j + t + j) =
        (n.choose j : R) *
          ∑ t ∈ Finset.range (n - j + 1), ((n - j).choose t : R) * (-1 : R) ^ t := by
      rw [show n + 1 - j = n - j + 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Nat.choose_mul (Nat.le_add_right j t), Nat.add_sub_cancel_left]
      have hpow : (-1 : R) ^ (j + t + j) = (-1 : R) ^ t := by
        rw [show j + t + j = 2 * j + t by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      push_cast
      rw [hpow]
      ring
    rw [hterm, sum_range_choose_mul_neg_one_pow]
    by_cases hjn : j = n
    · subst hjn; simp
    · have hnj : n - j ≠ 0 := by omega
      simp [hnj, hjn]
  rw [Finset.sum_congr rfl hcol]
  simp

/-- Bounded-prefix binomial inversion theorem: the alternating binomial transform is an involution
on initial segments `m ≤ n`. -/
theorem binomial_inversion_le_iff {R : Type*} [CommRing R] (a b : ℕ → R) (n : ℕ) :
    (∀ m ≤ n, b m = ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * (-1 : R) ^ k * a k) ↔
      (∀ m ≤ n, a m = ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * (-1 : R) ^ k * b k) :=
  ⟨fun h m hm ↦ binomial_inversion_of_eq (n := m) fun k hk ↦ h k (hk.trans hm),
    fun h m hm ↦ binomial_inversion_of_eq (n := m) fun k hk ↦ h k (hk.trans hm)⟩

/-- Global binomial inversion theorem for sequences `ℕ → R`. -/
theorem binomial_inversion_forall_iff {R : Type*} [CommRing R] (a b : ℕ → R) :
    (∀ n, b n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (-1 : R) ^ k * a k) ↔
      (∀ n, a n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (-1 : R) ^ k * b k) :=
  ⟨fun h n ↦ binomial_inversion_of_eq (n := n) fun k _ ↦ h k,
    fun h n ↦ binomial_inversion_of_eq (n := n) fun k _ ↦ h k⟩

end BinomialInversion

end Papers.arxiv_2212_14850
