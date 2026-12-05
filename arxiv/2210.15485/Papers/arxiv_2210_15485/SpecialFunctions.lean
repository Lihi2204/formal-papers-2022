module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Special-Function Identities for the Double Chebyshev Series

Foundational special-function identities for `arXiv:2210.15485v1` (*A Double Chebyshev Series:
Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer), proved on the canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers imported by `Papers.«arxiv-2210.15485».Defs`.

## Main results

* `Papers.«arxiv-2210.15485».chebyshevDoubleProd_zero_zero`, `_one_one`, `_cos`, `_neg_sub_self` —
  boundary, trigonometric, and parity identities for `T_{n,p}(α, β) = T_n(α) T_p(β)`.
* `Papers.«arxiv-2210.15485».one_div_bilateralPochhammer_one_sub_eq_prod`,
  `one_div_bilateralPochhammer_one`, `one_div_bilateralPochhammer_zero`,
  `one_div_bilateralPochhammer_one_sub_succ`, `one_div_bilateralPochhammer_nat_succ_eq_zero`,
  `one_div_bilateralPochhammer_nat_succ_of_le` — reciprocal and finite-truncation identities for
  `Hypergeometric.bilateralPochhammer`.
* `Papers.«arxiv-2210.15485».incompleteGamma_one_half`, `_three_halves`, `_neg_one_half` —
  half-integer specializations of `Complex.incompleteGamma` in terms of `Complex.erfc`.
* `Papers.«arxiv-2210.15485».complexLowerGamma_add_incompleteGamma`,
  `complexLowerGamma_add_incompleteGamma_of_re_pos`, `lowerIncompleteGammaLog_log`,
  `lowerIncompleteGammaLog_log_add_two_pi_I_mul`, `incompleteGammaLog_log_add_two_pi_I_mul`,
  `tricomiIncompleteGamma_eq_div_mul_complexLowerGamma`, `differentiable_tricomiIncompleteGamma`,
  `differentiable_tricomiIncompleteGamma_left`, `differentiable_incompleteGamma_left`,
  `complexLowerGamma_eq_lowerIncompleteGamma`, `complexLowerGamma_eq_integral`,
  `complexLowerGamma_eq_cpow_mul_integral`, `incompleteGamma_eq_integral_Ioi`,
  `complexLowerGamma_residue_neg_nat` — Section 3 complementary, logarithmic-cover monodromy
  (`eq:7`), integral, entireness, and simple-pole residue identities.
* `Papers.«arxiv-2210.15485».chebyDoubleSeriesTerm_nat_succ_eq_zero`,
  `summable_chebyDoubleSeriesTerm_nat_succ`, `chebyDoubleSeries_nat_succ_eq_sum`,
  `ofReal_pos_mul_cpow`, `chebyClosedForm_eq_reduced` — finite truncation at `k = N + 1` and
  16-term to 4-term reduction of Theorem 5.1.
-/

public section

noncomputable section

open Complex Finset Filter
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2210_15485

/-! ### Bivariate Chebyshev polynomial products -/

/-- At `(0, 0)`, `chebyshevDoubleProd α β 0 0 = 1`. -/
@[simp]
theorem chebyshevDoubleProd_zero_zero (α β : ℂ) :
    chebyshevDoubleProd α β 0 0 = 1 := by
  simp [chebyshevDoubleProd_def]

/-- At `(1, 1)`, `chebyshevDoubleProd 1 1 n p = 1`. -/
@[simp]
theorem chebyshevDoubleProd_one_one (n p : ℕ) :
    chebyshevDoubleProd 1 1 n p = 1 := by
  simp [chebyshevDoubleProd_def]

/-- Trigonometric evaluation `T_{n,p}(cos θ, cos ψ) = cos (n θ) cos (p ψ)`. -/
@[simp]
theorem chebyshevDoubleProd_cos (θ ψ : ℂ) (n p : ℕ) :
    chebyshevDoubleProd (Complex.cos θ) (Complex.cos ψ) n p =
      Complex.cos ((n : ℂ) * θ) * Complex.cos ((p : ℂ) * ψ) := by
  simp only [chebyshevDoubleProd_def]
  have hn := Polynomial.Chebyshev.T_complex_cos (θ := θ) (n : ℤ)
  have hp := Polynomial.Chebyshev.T_complex_cos (θ := ψ) (p : ℤ)
  simp only [Int.cast_natCast] at hn hp
  rw [hn, hp]

/-- Parity relation `T_{n,p}(-α, -β) - T_{n,p}(α, β) = (-1 + (-1)^(n + p)) T_{n,p}(α, β)`. -/
theorem chebyshevDoubleProd_neg_sub_self (α β : ℂ) (n p : ℕ) :
    chebyshevDoubleProd (-α) (-β) n p - chebyshevDoubleProd α β n p =
      (-1 + (-1 : ℂ) ^ (n + p)) * chebyshevDoubleProd α β n p := by
  simp only [chebyshevDoubleProd_def, Polynomial.Chebyshev.T_eval_neg, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [pow_add]
  ring

/-! ### Bilateral Pochhammer reciprocal and truncation helpers -/

private lemma neg_one_pow_mul_ascPochhammer_one_sub (k : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 - k) = ∏ j ∈ Finset.Icc 1 m, (k - (j : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ← ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, pow_succ]
    push_cast; ring

/-- Reciprocal bilateral Pochhammer product formula
`1 / (k)_{1 - (m + 1)} = ∏ j ∈ Icc 1 m, (k - j)` for `k : ℂ` and `m : ℕ`. -/
theorem one_div_bilateralPochhammer_one_sub_eq_prod (k : ℂ) (m : ℕ) :
    1 / Hypergeometric.bilateralPochhammer k (1 - ((m + 1 : ℕ) : ℤ)) =
      ∏ j ∈ Finset.Icc 1 m, (k - (j : ℂ)) := by
  have hidx : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by omega
  rw [hidx, Hypergeometric.bilateralPochhammer_neg_natCast, one_div_div, div_eq_mul_inv,
    ← inv_pow, inv_neg, inv_one, mul_comm, neg_one_pow_mul_ascPochhammer_one_sub]

/-- At `m = 1`, `1 / (k)_1 = 1 / k` for `k : ℂ`. -/
theorem one_div_bilateralPochhammer_one (k : ℂ) :
    1 / Hypergeometric.bilateralPochhammer k 1 = 1 / k := by
  rw [Hypergeometric.bilateralPochhammer_one]

/-- At `m = 0`, `1 / (k)_0 = 1` for `k : ℂ`. -/
theorem one_div_bilateralPochhammer_zero (k : ℂ) :
    1 / Hypergeometric.bilateralPochhammer k 0 = 1 := by
  rw [Hypergeometric.bilateralPochhammer_zero, div_one]

/-- Step relation `1 / (k)_{1 - (m + 1)} = (k - m) / (k)_{1 - m}` for `m = 0 → k ≠ 0`. -/
theorem one_div_bilateralPochhammer_one_sub_succ (k : ℂ) (m : ℕ) (hkm : m = 0 → k ≠ 0) :
    1 / Hypergeometric.bilateralPochhammer k (1 - ((m + 1 : ℕ) : ℤ)) =
      (k - m) * (1 / Hypergeometric.bilateralPochhammer k (1 - (m : ℤ))) := by
  cases m with
  | zero =>
    have hk0 : k ≠ 0 := hkm rfl
    have h0 : (1 : ℤ) - ((0 + 1 : ℕ) : ℤ) = 0 := by omega
    have h1 : (1 : ℤ) - ((0 : ℕ) : ℤ) = 1 := by omega
    rw [h0, h1, one_div_bilateralPochhammer_zero, one_div_bilateralPochhammer_one, Nat.cast_zero,
      sub_zero, one_div]
    exact (mul_inv_cancel₀ hk0).symm
  | succ n =>
    rw [one_div_bilateralPochhammer_one_sub_eq_prod k (n + 1),
      one_div_bilateralPochhammer_one_sub_eq_prod k n]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]

/-- For `k = N + 1` (`N : ℕ`) and `m ≥ N + 2`, `1 / (N + 1)_{1 - m} = 0`. -/
theorem one_div_bilateralPochhammer_nat_succ_eq_zero (N m : ℕ) (hm : N + 2 ≤ m) :
    1 / Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - (m : ℤ)) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  subst hr
  rw [one_div_bilateralPochhammer_one_sub_eq_prod]
  refine Finset.prod_eq_zero (i := N + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
  push_cast; ring

private lemma prod_Icc_nat_succ_sub_mul_factorial (N r : ℕ) (hr : r ≤ N) :
    (∏ j ∈ Finset.Icc 1 r, ((N : ℂ) + 1 - (j : ℂ))) * ((N - r).factorial : ℂ) =
      (N.factorial : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hfac : N - r = (N - (r + 1)) + 1 := by omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have ih' := ih (by omega)
    rw [hfac, Nat.factorial_succ, Nat.cast_mul] at ih'
    have hsub : (N : ℂ) + 1 - ((r + 1 : ℕ) : ℂ) = (((N - (r + 1) + 1 : ℕ)) : ℂ) := by
      have hcast : ((N - (r + 1) + 1 : ℕ) : ℂ) = ((N - (r + 1) : ℕ) : ℂ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]; linear_combination ih'

/-- For `k = N + 1` (`N : ℕ`) and `m ≤ N + 1`,
`1 / (N + 1)_{1 - m} = N! / (N + 1 - m)!`. -/
theorem one_div_bilateralPochhammer_nat_succ_of_le (N m : ℕ) (hm : m ≤ N + 1) :
    1 / Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - (m : ℤ)) =
      ((N.factorial : ℂ) / ((N + 1 - m).factorial : ℂ)) := by
  cases m with
  | zero =>
    have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, one_div_bilateralPochhammer_one]
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hN1, hNfac]
  | succ r =>
    rw [one_div_bilateralPochhammer_one_sub_eq_prod]
    have hsub : N + 1 - (r + 1) = N - r := by omega
    have hfac : ((N - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsub, eq_div_iff hfac]
    exact prod_Icc_nat_succ_sub_mul_factorial N r (by omega)

/-! ### Half-integer specializations of `Complex.incompleteGamma` -/

private lemma ofReal_pi_cpow_half :
    ((Real.pi : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt Real.pi : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]; push_cast; rfl

/-- Half-integer identity `Γ(1/2, w^2) = √π erfc w` (DLMF 8.4.1) whenever `(w^2)^(1/2) = w`. -/
theorem incompleteGamma_one_half {w : ℂ} (hsqrt : (w ^ 2) ^ ((1 : ℂ) / 2) = w) :
    Complex.incompleteGamma ((1 : ℂ) / 2) (w ^ 2) =
      (Real.sqrt Real.pi : ℂ) * Complex.erfc w := by
  by_cases hw : w = 0
  · subst hw
    have hre : 0 < ((1 : ℂ) / 2).re := by norm_num
    rw [sq, mul_zero, Complex.incompleteGamma_zero_right_of_re_pos hre,
      Complex.Gamma_one_half_eq, ofReal_pi_cpow_half, Complex.erfc_zero, mul_one]
  · have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have hne : ∀ n : ℕ, ((1 : ℂ) / 2) ≠ -(n : ℂ) := fun n h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.incompleteGamma_of_ne_neg_nat hw2 hne, Complex.Gamma_one_half_eq,
      ofReal_pi_cpow_half, hsqrt, Complex.erfc_def]
    suffices h : w * Complex.tricomiIncompleteGamma ((1 : ℂ) / 2) (w ^ 2) = Complex.erf w by
      rw [h]
    refine ((Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast hne (w ^ 2)).mul_left w).unique
      ((Complex.hasSum_erf w).congr_fun fun n ↦ ?_)
    rw [Complex.Gamma_one_half_eq, ofReal_pi_cpow_half]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hhalf : ((1 : ℂ) / 2 + (n : ℂ)) = ((2 * n + 1 : ℂ) / 2) := by ring
    have hpow : (-w ^ 2) ^ n = (-1 : ℂ) ^ n * w ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hhalf, hpow]; field_simp [hpi]; ring

/-- Three-halves parameter identity `Γ(3/2, w^2) = (√π / 2) erfc w + w exp (-w^2)` (DLMF 8.4.6)
whenever `(w^2)^(1/2) = w` and `w ≠ 0`. -/
theorem incompleteGamma_three_halves {w : ℂ} (hw : w ≠ 0)
    (hsqrt : (w ^ 2) ^ ((1 : ℂ) / 2) = w) :
    Complex.incompleteGamma ((3 : ℂ) / 2) (w ^ 2) =
      ((Real.sqrt Real.pi : ℂ) / 2) * Complex.erfc w + w * Complex.exp (-w ^ 2) := by
  have h32 : ((3 : ℂ) / 2) = ((1 : ℂ) / 2) + 1 := by ring
  rw [h32, Complex.incompleteGamma_add_one _ (pow_ne_zero 2 hw),
    incompleteGamma_one_half hsqrt, hsqrt]; ring

/-- Negative half-integer parameter identity
`Γ(-1/2, w^2) = -2 √π erfc w + (2 / w) exp (-w^2)` whenever `(w^2)^(1/2) = w`
and `(w^2)^(-1/2) = w⁻¹` with `w ≠ 0`. -/
theorem incompleteGamma_neg_one_half {w : ℂ} (hw : w ≠ 0)
    (hsqrt : (w ^ 2) ^ ((1 : ℂ) / 2) = w)
    (hinv : (w ^ 2) ^ (-((1 : ℂ) / 2)) = w⁻¹) :
    Complex.incompleteGamma (-((1 : ℂ) / 2)) (w ^ 2) =
      -2 * (Real.sqrt Real.pi : ℂ) * Complex.erfc w + (2 / w) * Complex.exp (-w ^ 2) := by
  have hrec := Complex.incompleteGamma_add_one (-((1 : ℂ) / 2)) (pow_ne_zero 2 hw)
  have h12 : (-((1 : ℂ) / 2)) + 1 = (1 : ℂ) / 2 := by ring
  rw [h12, incompleteGamma_one_half hsqrt, hinv] at hrec
  calc Complex.incompleteGamma (-((1 : ℂ) / 2)) (w ^ 2)
        = -2 * (-((1 : ℂ) / 2) * Complex.incompleteGamma (-((1 : ℂ) / 2)) (w ^ 2) +
            w⁻¹ * Complex.exp (-w ^ 2)) + (2 / w) * Complex.exp (-w ^ 2) := by ring
    _ = -2 * ((Real.sqrt Real.pi : ℂ) * Complex.erfc w) +
          (2 / w) * Complex.exp (-w ^ 2) := by rw [← hrec]
    _ = -2 * (Real.sqrt Real.pi : ℂ) * Complex.erfc w +
          (2 / w) * Complex.exp (-w ^ 2) := by ring

/-! ### Complementary, logarithmic-cover, integral, and residue identities (Section 3) -/

/-- Complementary decomposition `γ(s, z) + Γ(s, z) = Γ(s)` (DLMF 8.2.3, `main.tex:157`) for
`z ≠ 0` whenever `Γ(s) ≠ 0`. -/
theorem complexLowerGamma_add_incompleteGamma {s z : ℂ}
    (hz : z ≠ 0) (hGs : Complex.Gamma s ≠ 0) :
    complexLowerGamma s z + Complex.incompleteGamma s z = Complex.Gamma s := by
  have hne : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    rw [hn, Complex.Gamma_neg_nat_eq_zero] at hGs
    exact hGs rfl
  rw [complexLowerGamma_def, Complex.incompleteGamma_of_ne_neg_nat hz hne]
  ring

/-- Global complementary decomposition `γ(s, z) + Γ(s, z) = Γ(s)` (DLMF 8.2.3, `main.tex:157`)
for `0 < s.re` and all `z : ℂ`. -/
theorem complexLowerGamma_add_incompleteGamma_of_re_pos {s : ℂ} (hs : 0 < s.re) (z : ℂ) :
    complexLowerGamma s z + Complex.incompleteGamma s z = Complex.Gamma s := by
  by_cases hz : z = 0
  · subst hz
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    rw [complexLowerGamma_def, Complex.zero_cpow hs0, mul_zero, zero_mul, zero_add,
      Complex.incompleteGamma_zero_right_of_re_pos hs]
  · exact complexLowerGamma_add_incompleteGamma hz (Complex.Gamma_ne_zero_of_re_pos hs)

/-- On the principal sheet `w = Complex.log z` (`z ≠ 0`), `Complex.lowerIncompleteGammaLog` agrees
with `complexLowerGamma`. -/
theorem lowerIncompleteGammaLog_log (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Complex.lowerIncompleteGammaLog s (Complex.log z) = complexLowerGamma s z := by
  rw [Complex.lowerIncompleteGammaLog_def, complexLowerGamma_def, Complex.exp_log hz,
    Complex.cpow_def_of_ne_zero hz, mul_comm s (Complex.log z)]

/-- Monodromy of the lower incomplete gamma function on the logarithmic cover (`main.tex:161`):
`γ(a, z e^{2 m π i}) = e^{2 π m i a} γ(a, z)` for `z ≠ 0` and `m : ℤ`. -/
theorem lowerIncompleteGammaLog_log_add_two_pi_I_mul (a : ℂ) {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    Complex.lowerIncompleteGammaLog a (Complex.log z + 2 * Real.pi * Complex.I * (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * a) * complexLowerGamma a z := by
  rw [Complex.lowerIncompleteGammaLog_add_two_pi_I_mul, lowerIncompleteGammaLog_log a hz]

/-- Monodromy of the upper incomplete gamma function on the logarithmic cover (`eq:7`,
`main.tex:165`): `Γ(a, z e^{2 m π i}) = e^{2 π m i a} Γ(a, z) + (1 - e^{2 π m i a}) Γ(a)` for
`z ≠ 0`, `a ∉ -ℕ`, and `m : ℤ`. -/
theorem incompleteGammaLog_log_add_two_pi_I_mul {a z : ℂ} (hz : z ≠ 0)
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (m : ℤ) :
    Complex.incompleteGammaLog a (Complex.log z + 2 * Real.pi * Complex.I * (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * a) * Complex.incompleteGamma a z +
        (1 - Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * a)) * Complex.Gamma a := by
  rw [Complex.incompleteGammaLog_add_two_pi_I_mul, Complex.incompleteGammaLog_log_eq hz ha]

/-- Tricomi normalization `γ*(a, z) = z^(-a) γ(a, z) / Γ(a)` (`main.tex:167`) for `z ≠ 0` and
`Γ(a) ≠ 0`. -/
theorem tricomiIncompleteGamma_eq_div_mul_complexLowerGamma {a z : ℂ} (hz : z ≠ 0)
    (hGa : Complex.Gamma a ≠ 0) :
    Complex.tricomiIncompleteGamma a z =
      (z ^ (-a) / Complex.Gamma a) * complexLowerGamma a z := by
  have hzpow : z ^ a ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz]
    exact Complex.exp_ne_zero _
  rw [complexLowerGamma_def, Complex.cpow_neg]
  field_simp [hGa, hzpow]

/-- `γ*(a, z)` is entire in `z : ℂ` (`main.tex:167`). -/
theorem differentiable_tricomiIncompleteGamma (a : ℂ) :
    Differentiable ℂ (Complex.tricomiIncompleteGamma a) :=
  Complex.differentiable_tricomiIncompleteGamma a

/-- `γ*(a, z)` is entire in `a : ℂ` (`main.tex:167`). -/
theorem differentiable_tricomiIncompleteGamma_left (z : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ Complex.tricomiIncompleteGamma a z) :=
  Complex.differentiable_tricomiIncompleteGamma_left z

/-- When `z ≠ 0`, `Γ(a, z)` is entire in `a : ℂ` (`main.tex:167`). -/
theorem differentiable_incompleteGamma_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun a : ℂ ↦ Complex.incompleteGamma a z) :=
  Complex.differentiable_incompleteGamma_left hz

/-- Compatibility of `complexLowerGamma` with `Complex.lowerIncompleteGamma` for `0 < s.re`
and `0 ≤ x`. -/
theorem complexLowerGamma_eq_lowerIncompleteGamma {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    complexLowerGamma s (x : ℂ) = Complex.lowerIncompleteGamma s x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    rw [Complex.ofReal_zero, complexLowerGamma_def, Complex.zero_cpow hs0, mul_zero, zero_mul,
      Complex.lowerIncompleteGamma_zero_right]
  · have h1 := complexLowerGamma_add_incompleteGamma_of_re_pos hs (x : ℂ)
    have h2 := Complex.lowerIncompleteGamma_add_upperIncompleteGamma hs hx
    rw [Complex.incompleteGamma_eq_upperIncompleteGamma s hx_pos] at h1
    linear_combination h1 - h2

/-- Integral representation of the lower incomplete gamma function for `0 < s.re` and `0 ≤ x`
(`main.tex:149`). -/
theorem complexLowerGamma_eq_integral {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    complexLowerGamma s (x : ℂ) = ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rw [complexLowerGamma_eq_lowerIncompleteGamma hs hx,
    Complex.lowerIncompleteGamma_eq_partialGamma hs hx, Complex.partialGamma]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_comm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

/-- Parametric integral representation `γ(s, z) = z^s ∫₀¹ t^{s - 1} e^{-z t} dt` (DLMF 8.2.7,
`main.tex:149`) for `0 < s.re` and any `z : ℂ`. -/
theorem complexLowerGamma_eq_cpow_mul_integral {s : ℂ} (hs : 0 < s.re) (z : ℂ) :
    complexLowerGamma s z =
      z ^ s * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ)) := by
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  rw [complexLowerGamma_def, Complex.tricomiIncompleteGamma_eq_integral hs z]
  have hmul : Complex.Gamma s * z ^ s *
      ((Complex.Gamma s)⁻¹ *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * Complex.exp (-(z * (t : ℂ)))) =
      z ^ s * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * Complex.exp (-(z * (t : ℂ))) := by
    field_simp [hGs]
  rw [hmul]
  simp_rw [neg_mul]

/-- Integral representation of the upper incomplete gamma function for `0 < s.re` and `0 < x`
(`main.tex:153`). -/
theorem incompleteGamma_eq_integral_Ioi {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    Complex.incompleteGamma s (x : ℂ) =
      ∫ t in Set.Ioi x, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rw [Complex.incompleteGamma_eq_upperIncompleteGamma s hx,
    Complex.upperIncompleteGamma_eq_integral hx.le (Or.inl hs)]

private lemma tendsto_add_nat_mul_Gamma (n : ℕ) :
    Tendsto (fun a : ℂ ↦ (a + (n : ℂ)) * Complex.Gamma a) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  induction n with
  | zero =>
    simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have hne0 : -((n + 1 : ℕ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have ht_shift :
        Tendsto (fun a : ℂ ↦ a + 1) (𝓝[≠] (-((n + 1 : ℕ) : ℂ))) (𝓝[≠] (-(n : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun a : ℂ ↦ a + 1) (-((n + 1 : ℕ) : ℂ)) :=
          continuousAt_id.add continuousAt_const
        have heq : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
        have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := { -((n + 1 : ℕ) : ℂ) }ᶜ))
        rwa [heq] at ht
      · filter_upwards [self_mem_nhdsWithin] with a ha hEq
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hEq
        apply ha
        push_cast at hEq ⊢
        linear_combination hEq
    have ht_num :
        Tendsto (fun a : ℂ ↦ (a + ((n + 1 : ℕ) : ℂ)) * Complex.Gamma (a + 1))
          (𝓝[≠] (-((n + 1 : ℕ) : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
      refine (ih.comp ht_shift).congr (fun a ↦ ?_)
      dsimp only [Function.comp_apply]
      push_cast; ring
    have ht_inv :
        Tendsto (fun a : ℂ ↦ a⁻¹) (𝓝[≠] (-((n + 1 : ℕ) : ℂ)))
          (𝓝 ((-((n + 1 : ℕ) : ℂ))⁻¹)) :=
      (continuousAt_inv₀ hne0).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := ht_inv.mul ht_num
    have hev :
        (fun a : ℂ ↦ a⁻¹ * ((a + ((n + 1 : ℕ) : ℂ)) * Complex.Gamma (a + 1))) =ᶠ[
          𝓝[≠] (-((n + 1 : ℕ) : ℂ))]
          fun a : ℂ ↦ (a + ((n + 1 : ℕ) : ℂ)) * Complex.Gamma a := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne0)] with a (ha0 : a ≠ 0)
      rw [Complex.Gamma_add_one a ha0]
      field_simp [ha0]
    have hlim :
        (-((n + 1 : ℕ) : ℂ))⁻¹ * ((-1 : ℂ) ^ n / (n.factorial : ℂ)) =
          (-1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hne0, hfac]
    rw [hlim] at hprod
    exact hprod.congr' hev

/-- Simple-pole residue of `complexLowerGamma` at `a = -n` (`n : ℕ`) for `z ≠ 0` (`main.tex:167`):
`(a + n) * γ(a, z) → (-1)^n / n!` as `a → -n` (`a ≠ -n`). -/
theorem complexLowerGamma_residue_neg_nat (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a : ℂ ↦ (a + (n : ℂ)) * complexLowerGamma a z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have hcpow : Tendsto (fun a : ℂ ↦ z ^ a) (𝓝[≠] (-(n : ℂ))) (𝓝 (z ^ (-(n : ℂ)))) :=
    ((Complex.hasStrictDerivAt_const_cpow (Or.inl hz)).hasDerivAt.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have htric :
      Tendsto (fun a : ℂ ↦ Complex.tricomiIncompleteGamma a z) (𝓝[≠] (-(n : ℂ)))
        (𝓝 (Complex.tricomiIncompleteGamma (-(n : ℂ)) z)) :=
    (Complex.differentiable_tricomiIncompleteGamma_left z (-(n : ℂ))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod := ((tendsto_add_nat_mul_Gamma n).mul hcpow).mul htric
  have hlim :
      ((-1 : ℂ) ^ n / (n.factorial : ℂ)) * z ^ (-(n : ℂ)) *
          Complex.tricomiIncompleteGamma (-(n : ℂ)) z =
        (-1 : ℂ) ^ n / (n.factorial : ℂ) := by
    rw [Complex.tricomiIncompleteGamma_neg_natCast, Complex.cpow_neg, Complex.cpow_natCast,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hz), mul_one]
  rw [hlim] at hprod
  refine hprod.congr (fun a ↦ ?_)
  rw [complexLowerGamma_def]
  ring

/-! ### Double Chebyshev series terms and finite truncation at `k = N + 1` -/

/-- For `k = N + 1` (`N : ℕ`), all terms with `p.1 + p.2 ≥ N + 2` vanish identically. -/
theorem chebyDoubleSeriesTerm_nat_succ_eq_zero (a α β : ℂ) (N : ℕ) (p : ℕ × ℕ)
    (hp : N + 2 ≤ p.1 + p.2) :
    chebyDoubleSeriesTerm a ((N : ℂ) + 1) α β p = 0 := by
  rw [chebyDoubleSeriesTerm_def, div_eq_mul_inv, mul_inv,
    ← one_div (Hypergeometric.bilateralPochhammer _ _),
    one_div_bilateralPochhammer_nat_succ_eq_zero N (p.1 + p.2) hp]; ring

/-- For `k = N + 1` (`N : ℕ`), `chebyDoubleSeriesTerm` has finite support inside
`Finset.range (N + 2) ×ˢ Finset.range (N + 2)` and is unconditionally `Summable` in `ℂ`. -/
theorem summable_chebyDoubleSeriesTerm_nat_succ (a α β : ℂ) (N : ℕ) :
    Summable (chebyDoubleSeriesTerm a ((N : ℂ) + 1) α β) := by
  refine summable_of_ne_finset_zero (s :=
    Finset.range (N + 2) ×ˢ Finset.range (N + 2)) fun p hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
  apply chebyDoubleSeriesTerm_nat_succ_eq_zero; rcases hp with h1 | h2 <;> omega

/-- At `k = N + 1` (`N : ℕ`), `chebyDoubleSeries` reduces to the finite antidiagonal sum
over `m ∈ Finset.range (N + 2)`. -/
theorem chebyDoubleSeries_nat_succ_eq_sum (a α β : ℂ) (N : ℕ) :
    chebyDoubleSeries a ((N : ℂ) + 1) α β =
      ∑ m ∈ Finset.range (N + 2),
        (((N.factorial : ℂ) / ((N + 1 - m).factorial : ℂ)) /
          (a * (Real.pi : ℂ)) ^ m) *
          ∑ p ∈ Finset.antidiagonal m, chebyshevDoubleProd α β p.1 p.2 := by
  rw [chebyDoubleSeries_def,
    tsum_eq_sum (s := Finset.range (N + 2) ×ˢ Finset.range (N + 2))]
  · have hpart : ∀ x ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
        (if x.1 + x.2 < N + 2 then chebyDoubleSeriesTerm a ((N : ℂ) + 1) α β x else 0) =
          chebyDoubleSeriesTerm a ((N : ℂ) + 1) α β x := fun x _ ↦ by
      split_ifs with hlt
      · rfl
      · exact (chebyDoubleSeriesTerm_nat_succ_eq_zero a α β N x (by omega)).symm
    rw [← Finset.sum_congr rfl hpart, ← Finset.sum_filter]
    have hbij :
        (Finset.filter (fun x : ℕ × ℕ ↦ x.1 + x.2 < N + 2)
          (Finset.range (N + 2) ×ˢ Finset.range (N + 2))) =
        (Finset.range (N + 2)).biUnion Finset.antidiagonal := by
      ext ⟨n, q⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_antidiagonal]
      exact ⟨fun ⟨_, hlt⟩ ↦ ⟨n + q, hlt, rfl⟩,
        fun ⟨m, hm, hmq⟩ ↦ ⟨⟨by omega, by omega⟩, hmq ▸ hm⟩⟩
    rw [hbij, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_range] at hm
      rw [chebyDoubleSeriesTerm_def, hp, div_eq_mul_inv, mul_inv,
        ← one_div (Hypergeometric.bilateralPochhammer _ _),
        one_div_bilateralPochhammer_nat_succ_of_le N m (by omega)]; ring
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hne ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    apply chebyDoubleSeriesTerm_nat_succ_eq_zero; rcases hp with h1 | h2 <;> omega

/-! ### Branch-aligned powers and 16-term to 4-term reduction of Theorem 5.1 -/

/-- For positive real `r > 0` and any `w : ℂ`, `((r : ℂ) * w) ^ k = (r : ℂ) ^ k * w ^ k`
without branch-cut ambiguity. -/
theorem ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) (w k : ℂ) :
    ((r : ℂ) * w) ^ k = (r : ℂ) ^ k * w ^ k := by
  by_cases hw : w = 0
  · by_cases hk : k = 0 <;> simp [hw, hk, Complex.zero_cpow]
  · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have harg_r : ((r : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hr.le
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hw),
      Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hw,
      ← Complex.exp_add, ← add_mul]
    congr 1; rw [Complex.log_mul hr0 hw]
    exact Set.mem_Ioc.mpr ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩

private abbrev gammaBlock (ap w k α β : ℂ) : ℂ :=
  Complex.exp (ap * w) *
    (w ^ (-k - 2) * Complex.incompleteGamma (k + 2) (ap * w)
      - (k + 1) * (α + β) * w ^ (-k - 1) * Complex.incompleteGamma (k + 1) (ap * w)
      + k * (k + 1) * α * β * w ^ (-k) * Complex.incompleteGamma k (ap * w))

private abbrev gammaTerm (ap w k γ : ℂ) : ℂ :=
  ((1 - γ * w) / w) * Complex.exp (ap * w) * w ^ (-k) * Complex.incompleteGamma k (ap * w)

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma single_root_block_reduction {ap w k : ℂ} (α β : ℂ)
    (hap : ap ≠ 0) (hw : w ≠ 0) (hbranch : (ap * w) ^ k = ap ^ k * w ^ k) :
    gammaBlock ap w k α β =
      k * (k + 1) * Complex.exp (ap * w) * w ^ (-k - 2) * (1 - α * w) * (1 - β * w) *
          Complex.incompleteGamma k (ap * w) +
        ap ^ k * (ap / w + (k + 1) / w ^ 2 - (k + 1) * (α + β) / w) := by
  dsimp only [gammaBlock]
  have hzw : ap * w ≠ 0 := mul_ne_zero hap hw
  have hg1 := Complex.incompleteGamma_add_one k hzw
  have hg2 := Complex.incompleteGamma_add_one (k + 1) hzw
  have hk2 : k + 2 = (k + 1) + 1 := by ring
  rw [hg1] at hg2; rw [hk2, hg2, hg1]
  have hzk1 : (ap * w) ^ (k + 1) = ap ^ k * w ^ k * (ap * w) := by
    rw [Complex.cpow_add _ _ hzw, Complex.cpow_one, hbranch]
  rw [hzk1, hbranch]
  have hw_k2 : w ^ (-k - 2) = w ^ (-k) * (w ^ 2)⁻¹ := by
    have hsub : -k - 2 = -k - (2 : ℂ) := by ring
    rw [hsub, Complex.cpow_sub _ _ hw, Complex.cpow_two, div_eq_mul_inv]
  have hw_k1 : w ^ (-k - 1) = w ^ (-k) * w⁻¹ := by
    rw [Complex.cpow_sub _ _ hw, Complex.cpow_one, div_eq_mul_inv]
  have hwk_inv : w ^ k * w ^ (-k) = 1 := by
    rw [← Complex.cpow_add _ _ hw, add_neg_cancel, Complex.cpow_zero]
  have hexp_inv : Complex.exp (ap * w) * Complex.exp (-(ap * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hw_k2, hw_k1]; field_simp [hw]
  linear_combination
    (ap ^ k * w ^ k * w ^ (-k) *
      (ap * w - w * k * α - w * k * β - w * α - w * β + k + 1)) * hexp_inv +
    (ap ^ k * (ap * w - w * k * α - w * k * β - w * α - w * β + k + 1)) * hwk_inv

private lemma root_pair_reduction {ap k α β s : ℂ}
    (hap : ap ≠ 0) (hs : s ≠ 0) (hs2 : s ^ 2 = 1 - α ^ 2)
    (hb_pos : (ap * (α + Complex.I * s)) ^ k = ap ^ k * (α + Complex.I * s) ^ k)
    (hb_neg : (ap * (α - Complex.I * s)) ^ k = ap ^ k * (α - Complex.I * s) ^ k) :
    gammaBlock ap (α - Complex.I * s) k α β - gammaBlock ap (α + Complex.I * s) k α β =
      Complex.I * k * (k + 1) * s *
          (gammaTerm ap (α + Complex.I * s) k β + gammaTerm ap (α - Complex.I * s) k β) +
        ap ^ k * (ap * (2 * Complex.I * s) + (k + 1) * (4 * Complex.I * α * s) -
          (k + 1) * (α + β) * (2 * Complex.I * s)) := by
  set wp : ℂ := α + Complex.I * s; set wm : ℂ := α - Complex.I * s
  have hw12 : wp * wm = 1 := by
    calc wp * wm = α ^ 2 - Complex.I ^ 2 * s ^ 2 := by dsimp [wp, wm]; ring
      _ = 1 := by rw [Complex.I_sq, hs2]; ring
  have hwp : wp ≠ 0 := left_ne_zero_of_mul_eq_one hw12
  have hwm : wm ≠ 0 := right_ne_zero_of_mul_eq_one hw12
  have h1_wp : 1 / wp = wm := (div_eq_iff hwp).mpr (by rw [mul_comm]; exact hw12.symm)
  have h1_wm : 1 / wm = wp := (div_eq_iff hwm).mpr hw12.symm
  have hrelp : wp ^ (-k - 2) * (1 - α * wp) = wp ^ (-k) * (-Complex.I * s) / wp := by
    have hsub : -k - 2 = -k - (2 : ℂ) := by ring
    have hfac : 1 - α * wp = -Complex.I * s * wp := by
      dsimp [wp]
      calc 1 - α * (α + Complex.I * s) = s ^ 2 - Complex.I * α * s := by rw [hs2]; ring
        _ = -Complex.I ^ 2 * s ^ 2 - Complex.I * α * s := by rw [Complex.I_sq]; ring
        _ = -Complex.I * s * (α + Complex.I * s) := by ring
    rw [hsub, Complex.cpow_sub _ _ hwp, Complex.cpow_two, hfac]; field_simp [hwp]
  have hrelm : wm ^ (-k - 2) * (1 - α * wm) = wm ^ (-k) * (Complex.I * s) / wm := by
    have hsub : -k - 2 = -k - (2 : ℂ) := by ring
    have hfac : 1 - α * wm = Complex.I * s * wm := by
      dsimp [wm]
      calc 1 - α * (α - Complex.I * s) = s ^ 2 + Complex.I * α * s := by rw [hs2]; ring
        _ = -Complex.I ^ 2 * s ^ 2 + Complex.I * α * s := by rw [Complex.I_sq]; ring
        _ = Complex.I * s * (α - Complex.I * s) := by ring
    rw [hsub, Complex.cpow_sub _ _ hwm, Complex.cpow_two, hfac]; field_simp [hwm]
  rw [single_root_block_reduction α β hap hwm hb_neg,
    single_root_block_reduction α β hap hwp hb_pos]
  have hgp :
      k * (k + 1) * Complex.exp (ap * wp) * wp ^ (-k - 2) * (1 - α * wp) * (1 - β * wp) *
        Complex.incompleteGamma k (ap * wp) =
        -Complex.I * k * (k + 1) * s * gammaTerm ap wp k β := by
    calc _ = k * (k + 1) * Complex.exp (ap * wp) * (wp ^ (-k - 2) * (1 - α * wp)) *
              (1 - β * wp) * Complex.incompleteGamma k (ap * wp) := by ring
      _ = _ := by rw [hrelp]; ring
  have hgm :
      k * (k + 1) * Complex.exp (ap * wm) * wm ^ (-k - 2) * (1 - α * wm) * (1 - β * wm) *
        Complex.incompleteGamma k (ap * wm) =
        Complex.I * k * (k + 1) * s * gammaTerm ap wm k β := by
    calc _ = k * (k + 1) * Complex.exp (ap * wm) * (wm ^ (-k - 2) * (1 - α * wm)) *
              (1 - β * wm) * Complex.incompleteGamma k (ap * wm) := by ring
      _ = _ := by rw [hrelm]; ring
  rw [hgm, hgp]
  have hdiff1 : 1 / wm - 1 / wp = 2 * Complex.I * s := by
    rw [h1_wm, h1_wp]; dsimp [wp, wm]; ring
  have hdiff2 : 1 / wm ^ 2 - 1 / wp ^ 2 = 4 * Complex.I * α * s := by
    rw [← one_div_pow, ← one_div_pow, h1_wm, h1_wp]; dsimp [wp, wm]; ring
  calc _ = Complex.I * k * (k + 1) * s * (gammaTerm ap wp k β + gammaTerm ap wm k β) +
          ap ^ k * (ap * (1 / wm - 1 / wp) + (k + 1) * (1 / wm ^ 2 - 1 / wp ^ 2) -
            (k + 1) * (α + β) * (1 / wm - 1 / wp)) := by ring
    _ = _ := by rw [hdiff1, hdiff2]

/-- Reduction of the 16-term `chebyClosedForm` to the 4-term `chebyClosedFormReduced`
under non-degeneracy (`a ≠ 0`, `k ≠ 0`, `k + 1 ≠ 0`, `α ≠ β`, `α^2 ≠ 1`, `β^2 ≠ 1`) and principal
branch alignment `(a * π * w_j)^k = (a * π)^k * w_j^k` at the four roots `w_1, w_2, w_3, w_4`. -/
theorem chebyClosedForm_eq_reduced {a k α β : ℂ}
    (ha : a ≠ 0) (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0)
    (hαβ : α ≠ β) (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1)
    (hbranch :
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let ap : ℂ := a * (Real.pi : ℂ)
      (ap * (α + Complex.I * sa)) ^ k = ap ^ k * (α + Complex.I * sa) ^ k ∧
      (ap * (α - Complex.I * sa)) ^ k = ap ^ k * (α - Complex.I * sa) ^ k ∧
      (ap * (β + Complex.I * sb)) ^ k = ap ^ k * (β + Complex.I * sb) ^ k ∧
      (ap * (β - Complex.I * sb)) ^ k = ap ^ k * (β - Complex.I * sb) ^ k) :
    chebyClosedForm a k α β = chebyClosedFormReduced a k α β := by
  rw [chebyClosedForm_def, chebyClosedFormReduced_def]
  rcases hbranch with ⟨hb1, hb2, hb3, hb4⟩
  set sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  set w1 : ℂ := α + Complex.I * sa; set w2 : ℂ := α - Complex.I * sa
  set w3 : ℂ := β + Complex.I * sb; set w4 : ℂ := β - Complex.I * sb
  set ap : ℂ := a * (Real.pi : ℂ)
  have hsa2 : sa ^ 2 = 1 - α ^ 2 := cpow_half_sq (1 - α ^ 2)
  have hsb2 : sb ^ 2 = 1 - β ^ 2 := cpow_half_sq (1 - β ^ 2)
  have hsa : sa ≠ 0 := fun h ↦ by
    rw [h, sq, zero_mul] at hsa2; exact hα1 (by linear_combination hsa2)
  have hsb : sb ≠ 0 := fun h ↦ by
    rw [h, sq, zero_mul] at hsb2; exact hβ1 (by linear_combination hsb2)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hap : ap ≠ 0 := mul_ne_zero ha hpi
  have hapk : ap ^ k ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hap]; exact Complex.exp_ne_zero _
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hpair_a := root_pair_reduction (β := β) hap hsa hsa2 hb1 hb2
  have hpair_b := root_pair_reduction (β := α) hap hsb hsb2 hb3 hb4
  dsimp only [gammaBlock] at hpair_b
  have hcomm : k * (k + 1) * β * α = k * (k + 1) * α * β := by ring
  rw [hcomm, add_comm β α] at hpair_b
  calc _ = (1 / (4 * Complex.I * k * (k + 1) * ap ^ k * sa * (α - β) * sb)) *
          (sb * (gammaBlock ap w2 k α β - gammaBlock ap w1 k α β) -
            sa * (gammaBlock ap w4 k α β - gammaBlock ap w3 k α β)) := by ring
    _ = _ := by
      dsimp only [gammaBlock]
      rw [hpair_a, hpair_b]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI, hk0, hk1, hapk, hsa, hab, hsb]
      ring

end Papers.arxiv_2210_15485

end

end
