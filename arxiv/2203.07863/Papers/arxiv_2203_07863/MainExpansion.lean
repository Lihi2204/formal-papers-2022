module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "An asymptotic approximation for
   the Riemann zeta function revisited", arXiv:2203.07863 (v2), https://arxiv.org/abs/2203.07863.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07863.TemmeAsymptotics
public import PaperLib.NumberTheory.LFunctions.ParisCang

import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Smoothed Incomplete-Gamma and Uniform `modifiedErfc` Expansions for Hardy's $Z$-Function

This module formalizes Sections 1, 2, and 5 of R. B. Paris, "An asymptotic approximation for the
Riemann zeta function revisited" (`arXiv:2203.07863v2`) under standard Lean axioms, combining
the boundary Paris--Cang representation of Hardy's $Z$-function
(`PaperLib.NumberTheory.LFunctions.ParisCang`) with the Temme parameter and coefficient
machinery (`Papers.arxiv_2203_07863.TemmeAsymptotics`):

1. **Paris--Cang representation of $Z(t)$**: derives the critical-line representation in terms of
   `Complex.regularizedUpperGamma` at `shapeParam t = critS t / 2` and `π (n + 1)^2 i` together
   with the Gamma polar term.
2. **Temme uniform expansions and Stirling remainder**: defines the concrete Temme remainder
   `temmeGammaRemainder m a z` and reciprocal-Gamma Stirling remainder
   `recipGammaStirlingRemainder m a`, proves both uniform incomplete-Gamma identities (in terms of
   `Complex.modifiedErfc` and `Complex.erfc` / `temmeC`), establishes the reciprocal-Gamma Stirling
   identity, and proves `recipGammaStirlingRemainder m (shapeParam t) =O[atTop] (fun _ ↦ 1)` from
   `Complex.exists_norm_one_div_Gamma_sub_stirling_le`.
3. **Transition-axis limit and absolute summability**: defines `erfcArg t n`, proves
   `erfcArg t (n + 1) / (n + 1) → √(π / 2) * (1 + i)` as `n → ∞`, and deduces absolute
   summability of the `Complex.modifiedErfc m` series and the alternating `temmeGammaRemainder`
   series for every `m ≥ 1` and every `t : ℝ`.
4. **Main asymptotic expansion of $Z(t)$**: defines the concrete combined remainders
   `hatRemainder26` and `hatRemainder28` (where `hatRemainder28` rescales `hatRemainder26` by
   `(π / i)^m * ω^{-2}` to match the `ω^{-2m+1}` prefactor), establishes the exact square-root
   and principal-power branch identities `√(π s) = √(2i) ω` and
   `(π e^{1/2} / ω)^s = e^{π i s / 4} (2π e / s)^{s/2}`, and proves both forms of the main
   expansion unconditionally for all `t : ℝ` and `m ≥ 1`.
5. **Non-singularity across Riemann--Siegel cutoff jumps**: proves `(omega t).im → 0` as
   `t → +∞` and verifies that even at jump discontinuities `t = 2π k^2` (`k ≥ 1`) of `cutOffN`,
   `sin (omega t) ≠ 0` because `(omega t).im < 0`.

## Main declarations

* `Papers.arxiv_2203_07863.hardyZ_eq_one_one`: critical-line Paris--Cang identity for `hardyZ t`.
* `Papers.arxiv_2203_07863.temmeGammaRemainder`,
  `Papers.arxiv_2203_07863.regularizedUpperGamma_eq_temme_modifiedErfc`,
  `Papers.arxiv_2203_07863.regularizedUpperGamma_eq_temme_erfc`: Temme uniform remainder and
  both incomplete-Gamma expansions.
* `Papers.arxiv_2203_07863.recipGammaStirlingRemainder`,
  `Papers.arxiv_2203_07863.one_div_Gamma_eq_stirling`,
  `Papers.arxiv_2203_07863.isBigO_recipGammaStirlingRemainder`: reciprocal-Gamma Stirling
  expansion and `O(1)` bound along `shapeParam t = 1/4 + i t / 2`.
* `Papers.arxiv_2203_07863.erfcArg`, `Papers.arxiv_2203_07863.tendsto_erfcArg_div_atTop`,
  `Papers.arxiv_2203_07863.summable_norm_modifiedErfc_term`,
  `Papers.arxiv_2203_07863.summable_modifiedErfc_term`,
  `Papers.arxiv_2203_07863.summable_temmeGammaRemainder_term`: `erfc` argument limit and
  absolute summability for `1 ≤ m`.
* `Papers.arxiv_2203_07863.hatRemainder26`, `Papers.arxiv_2203_07863.hatRemainder28`,
  `Papers.arxiv_2203_07863.sqrt_pi_mul_critS`,
  `Papers.arxiv_2203_07863.pi_mul_exp_half_div_omega_cpow_critS`,
  `Papers.arxiv_2203_07863.hardyZ_eq_two_six`, `Papers.arxiv_2203_07863.hardyZ_eq_two_eight`:
  branch identifications and main expansions of `hardyZ t`.
* `Papers.arxiv_2203_07863.tendsto_im_omega_atTop`,
  `Papers.arxiv_2203_07863.omega_cutOff_nonsingular`: asymptotic vanishing of `Im (omega t)` and
  non-singularity at cutoff jumps `t = 2π k^2`.

## Source correspondence

* `main.tex` (Sections 1, 2, and 5):
  - Eq. `(1.1)`: `hardyZ_eq_one_one`.
  - Eq. `(2.1)`: `regularizedUpperGamma_eq_temme_erfc`.
  - Eq. `(2.4)`: `temmeGammaRemainder`, `regularizedUpperGamma_eq_temme_modifiedErfc`.
  - Unnumbered Stirling expansion (Section 2, line 132): `recipGammaStirlingRemainder`,
    `one_div_Gamma_eq_stirling`, `isBigO_recipGammaStirlingRemainder`.
  - Eq. `(2.6)`: `hatRemainder26`, `hardyZ_eq_two_six`.
  - Theorem 1, Eq. `(2.8)`: `hatRemainder28`, `sqrt_pi_mul_critS`,
    `pi_mul_exp_half_div_omega_cpow_critS`, `hardyZ_eq_two_eight`.
  - Section 5 non-singularity (lines 375–377): `tendsto_im_omega_atTop`,
    `omega_cutOff_nonsingular`.

## Formalization Notes

* In `main.tex` (Section 2, line 133), the listed reciprocal-Gamma Stirling coefficients are
  printed with shifted/duplicated labels `γ₁ = 1, γ₂ = -1/12, γ₂ = 1/288, γ₃ = 139/51840` rather
  than `γ₀ = 1, γ₁ = -1/12, γ₂ = 1/288, γ₃ = 139/51840`.
-/

@[expose] public section

noncomputable section

open Complex (I)
open Filter
open scoped Topology

namespace Papers.arxiv_2203_07863

private lemma sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [Real.norm_of_nonneg hx, ← two_mul]

private lemma complex_sqrt_ne_zero {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ≠ 0 := by
  intro h
  apply hw
  rw [← Complex.sq_sqrt w, h]
  ring

private lemma complex_sqrt_two_mul_pi_mul_eq (a : ℂ) :
    Complex.sqrt (2 * (Real.pi : ℂ) * a) =
      2 * (Real.sqrt Real.pi : ℂ) * Complex.sqrt (a / 2) := by
  have hrew : 2 * (Real.pi : ℂ) * a = ((4 * Real.pi : ℝ) : ℂ) * (a / 2) := by push_cast; ring
  have h4pi_nn : 0 ≤ 4 * Real.pi := by positivity
  have hsplit : Complex.sqrt (((4 * Real.pi : ℝ) : ℂ) * (a / 2)) =
      Complex.sqrt ((4 * Real.pi : ℝ) : ℂ) * Complex.sqrt (a / 2) := by
    simp only [Complex.sqrt]
    exact TauCeti.ofReal_mul_cpow h4pi_nn (a / 2) (2⁻¹ : ℂ)
  have hreal : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [hrew, hsplit, sqrt_ofReal_of_nonneg h4pi_nn, hreal]
  push_cast
  rfl

/-! ### 1. Paris--Cang representation of Hardy's Z-function -/

/-- Critical-line Paris--Cang representation of `_root_.hardyZ t` in terms of
`Complex.regularizedUpperGamma`. -/
theorem hardyZ_eq_one_one (t : ℝ) :
    _root_.hardyZ t =
      2 * (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
        ((∑' n : ℕ, (n + 1 : ℂ) ^ (-critS t) *
            Complex.regularizedUpperGamma (shapeParam t)
              ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)) -
          (Real.pi : ℂ) ^ (critS t / 2) * Complex.exp ((Real.pi : ℂ) * I * critS t / 4) /
            (critS t * Complex.Gamma (shapeParam t)))).re := by
  let s : ℂ := critS t
  let S₁ : ℂ := ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
    Complex.regularizedUpperGamma (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ_ne : Complex.Gamma (shapeParam t) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [shapeParam_re]; norm_num)
  have hphase : Complex.exp (I * (RiemannSiegel.theta t : ℂ)) =
      Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ) := by
    simpa [s, critS_def] using (RiemannSiegel.Gammaℝ_criticalLine_div_norm t).symm
  have hI_pow : I ^ (s / 2) = Complex.exp ((Real.pi : ℂ) * I * s / 4) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; ring
  have hpi_pow : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hpi_ne, show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hpolar :
      Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
          ((Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) /
            (s * Complex.Gamma (shapeParam t))) =
        (I ^ (s / 2) / s) / (‖Complex.Gammaℝ s‖ : ℂ) := by
    rw [hphase, Complex.Gammaℝ_def, ← shapeParam_def, ← hI_pow]
    calc
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (shapeParam t) / (‖Complex.Gammaℝ s‖ : ℂ)) *
          ((Real.pi : ℂ) ^ (s / 2) * I ^ (s / 2) / (s * Complex.Gamma (shapeParam t)))
          = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2)) *
              (Complex.Gamma (shapeParam t) / Complex.Gamma (shapeParam t)) *
              ((I ^ (s / 2) / s) / (‖Complex.Gammaℝ s‖ : ℂ)) := by ring
      _ = (I ^ (s / 2) / s) / (‖Complex.Gammaℝ s‖ : ℂ) := by
          rw [hpi_pow, div_self hΓ_ne, one_mul, one_mul]
  have hre_polar :
      ((I ^ (s / 2) / s) / (‖Complex.Gammaℝ s‖ : ℂ)).re =
        (I ^ (s / 2) / s).re / ‖Complex.Gammaℝ s‖ := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, mul_comm,
      ← div_eq_mul_inv]
  have hbase := RiemannSiegel.hardyZ_eq_parisCang_real t
  change _root_.hardyZ t =
      2 * (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) * S₁).re +
        (-2 * (I ^ (s / 2) / s).re) / ‖Complex.Gammaℝ s‖ at hbase
  rw [hbase]
  change _ = 2 * (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
      (S₁ - (Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) /
        (s * Complex.Gamma (shapeParam t)))).re
  rw [mul_sub, Complex.sub_re, hpolar, hre_polar]
  ring

/-! ### 2. Temme uniform expansions and Stirling remainder -/

/-- Remainder term in the uniform asymptotic expansion of `Complex.regularizedUpperGamma a z`
truncated at order `m`. -/
def temmeGammaRemainder (m : ℕ) (a z : ℂ) : ℂ :=
  a ^ m *
    (Complex.sqrt (2 * Real.pi * a) *
        Complex.exp ((1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) *
        (Complex.regularizedUpperGamma a z -
          (1 / 2 : ℂ) *
            Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2))) -
      ∑ k ∈ Finset.range m,
        (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (z / a - 1) /
          (z / a - 1) ^ (2 * k + 1) * a ^ (-(k : ℤ)))

/-- Definitional unfolding lemma for `temmeGammaRemainder`. -/
theorem temmeGammaRemainder_def (m : ℕ) (a z : ℂ) :
    temmeGammaRemainder m a z =
      a ^ m *
        (Complex.sqrt (2 * Real.pi * a) *
            Complex.exp ((1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) *
            (Complex.regularizedUpperGamma a z -
              (1 / 2 : ℂ) *
                Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2))) -
          ∑ k ∈ Finset.range m,
            (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (z / a - 1) /
              (z / a - 1) ^ (2 * k + 1) * a ^ (-(k : ℤ))) :=
  rfl

/-- Uniform expansion of `Complex.regularizedUpperGamma a z` in terms of `Complex.modifiedErfc m`,
the Temme polynomials `temmePolyW k`, and `temmeGammaRemainder m a z`, valid for all `a ≠ 0`
(on the non-degenerate domain `z / a ≠ 1`, `temmeEta (z / a) ≠ 0`, no division-by-zero
totalization occurs). -/
theorem regularizedUpperGamma_eq_temme_modifiedErfc (m : ℕ) {a z : ℂ} (ha : a ≠ 0) :
    Complex.regularizedUpperGamma a z =
      (1 / 2 : ℂ) * Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2)) +
        Complex.exp (-(1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) /
            Complex.sqrt (2 * Real.pi * a) *
          ((∑ k ∈ Finset.range m,
              (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (z / a - 1) /
                (z / a - 1) ^ (2 * k + 1) * a ^ (-(k : ℤ))) +
            a ^ (-(m : ℤ)) * temmeGammaRemainder m a z) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : Complex.sqrt (2 * (Real.pi : ℂ) * a) ≠ 0 :=
    complex_sqrt_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) ha)
  have hexp_mul :
      Complex.exp (-(1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) *
          Complex.exp ((1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  have hapow : a ^ (-(m : ℤ)) * a ^ m = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m ha)]
  rw [temmeGammaRemainder_def, ← mul_assoc (a ^ (-(m : ℤ))), hapow, one_mul]
  have hrest :
      (∑ k ∈ Finset.range m,
          (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (z / a - 1) /
            (z / a - 1) ^ (2 * k + 1) * a ^ (-(k : ℤ))) +
        (Complex.sqrt (2 * Real.pi * a) *
            Complex.exp ((1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) *
            (Complex.regularizedUpperGamma a z -
              (1 / 2 : ℂ) *
                Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2))) -
          ∑ k ∈ Finset.range m,
            (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (z / a - 1) /
              (z / a - 1) ^ (2 * k + 1) * a ^ (-(k : ℤ))) =
        Complex.sqrt (2 * Real.pi * a) *
          Complex.exp ((1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) *
          (Complex.regularizedUpperGamma a z -
            (1 / 2 : ℂ) *
              Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2))) := by ring
  rw [hrest]
  calc
    Complex.regularizedUpperGamma a z
        = (1 / 2 : ℂ) * Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2)) +
            (Complex.exp (-(1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) *
                Complex.exp ((1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2)) *
              (Complex.sqrt (2 * Real.pi * a) / Complex.sqrt (2 * Real.pi * a)) *
              (Complex.regularizedUpperGamma a z -
                (1 / 2 : ℂ) *
                  Complex.modifiedErfc m (temmeEta (z / a) * Complex.sqrt (a / 2))) := by
          rw [hexp_mul, div_self hsqrt_ne, mul_one, one_mul]; ring
    _ = _ := by ring

/-- Uniform expansion of `Complex.regularizedUpperGamma a z` in terms of `Complex.erfc`, the
Temme coefficients `temmeC k (z / a)`, and `temmeGammaRemainder m a z`, valid for `a ≠ 0` and
`temmeEta (z / a) ≠ 0` (which automatically implies `z / a ≠ 1`). -/
theorem regularizedUpperGamma_eq_temme_erfc (m : ℕ) {a z : ℂ}
    (ha : a ≠ 0) (hη : temmeEta (z / a) ≠ 0) :
    Complex.regularizedUpperGamma a z =
      (1 / 2 : ℂ) * Complex.erfc (temmeEta (z / a) * Complex.sqrt (a / 2)) +
        Complex.exp (-(1 / 2 : ℂ) * a * temmeEta (z / a) ^ 2) /
            Complex.sqrt (2 * Real.pi * a) *
          ((∑ k ∈ Finset.range m, temmeC k (z / a) * a ^ (-(k : ℤ))) +
            a ^ (-(m : ℤ)) * temmeGammaRemainder m a z) := by
  let η : ℂ := temmeEta (z / a)
  let w : ℂ := η * Complex.sqrt (a / 2)
  have hsqrt_a2_ne : Complex.sqrt (a / 2) ≠ 0 :=
    complex_sqrt_ne_zero (div_ne_zero ha two_ne_zero)
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hw2 : w ^ 2 = (1 / 2 : ℂ) * a * η ^ 2 := by
    dsimp [w]; rw [mul_pow, Complex.sq_sqrt (a / 2)]; ring
  have hterm (k : ℕ) :
      (1 / 2 : ℂ) * (Complex.exp (-w ^ 2) / Real.sqrt Real.pi *
          ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / w ^ (2 * k + 1))) =
        Complex.exp (-(1 / 2 : ℂ) * a * η ^ 2) / Complex.sqrt (2 * Real.pi * a) *
          ((-2 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / η ^ (2 * k + 1) *
            a ^ (-(k : ℤ))) := by
    have hpow_w : w ^ (2 * k + 1) = η ^ (2 * k + 1) * (a / 2) ^ k * Complex.sqrt (a / 2) := by
      dsimp [w]
      rw [mul_pow, pow_add, pow_one, pow_add, pow_one,
        pow_mul (Complex.sqrt (a / 2)) 2 k, Complex.sq_sqrt (a / 2)]
      ring
    have hsqrt_eq := complex_sqrt_two_mul_pi_mul_eq a
    have hηk : η ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hη
    have hak : a ^ k ≠ 0 := pow_ne_zero k ha
    have hneg2 : (-2 : ℂ) ^ k = (-1 : ℂ) ^ k * (2 : ℂ) ^ k := by
      rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow]
    rw [hw2, hpow_w, hsqrt_eq, zpow_neg, zpow_natCast, hneg2,
      show -(1 / 2 : ℂ) * a * η ^ 2 = -((1 / 2 : ℂ) * a * η ^ 2) by ring, div_pow]
    field_simp [hsqrt_pi_ne, hsqrt_a2_ne, hηk, hak]
  have hmod :
      (1 / 2 : ℂ) * Complex.modifiedErfc m w =
        (1 / 2 : ℂ) * Complex.erfc w -
          Complex.exp (-(1 / 2 : ℂ) * a * η ^ 2) / Complex.sqrt (2 * Real.pi * a) *
            ∑ k ∈ Finset.range m,
              (-2 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / η ^ (2 * k + 1) *
                a ^ (-(k : ℤ)) := by
    rw [Complex.modifiedErfc_def, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [mul_assoc] using hterm k
  rw [regularizedUpperGamma_eq_temme_modifiedErfc m ha]
  change (1 / 2 : ℂ) * Complex.modifiedErfc m w + _ = _
  rw [hmod]
  have hdiff :
      (∑ k ∈ Finset.range m,
          (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (z / a - 1) /
            (z / a - 1) ^ (2 * k + 1) * a ^ (-(k : ℤ))) -
        ∑ k ∈ Finset.range m,
          (-2 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / η ^ (2 * k + 1) *
            a ^ (-(k : ℤ)) =
        ∑ k ∈ Finset.range m, temmeC k (z / a) * a ^ (-(k : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [temmeC_def, temmeCEtaMu_def]
    dsimp [η]; ring
  rw [← hdiff]
  ring

/-- Remainder term in the reciprocal-Gamma Stirling asymptotic expansion truncated at order `m`. -/
def recipGammaStirlingRemainder (m : ℕ) (a : ℂ) : ℂ :=
  a ^ m *
    ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * a ^ (a - 1 / 2) * Complex.exp (-a) *
        (Complex.Gamma a)⁻¹ -
      ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ)))

/-- Definitional unfolding lemma for `recipGammaStirlingRemainder`. -/
theorem recipGammaStirlingRemainder_def (m : ℕ) (a : ℂ) :
    recipGammaStirlingRemainder m a =
      a ^ m *
        ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * a ^ (a - 1 / 2) * Complex.exp (-a) *
            (Complex.Gamma a)⁻¹ -
          ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ))) :=
  rfl

/-- Stirling asymptotic expansion of `(Complex.Gamma a)⁻¹` with explicit remainder
`recipGammaStirlingRemainder m a`. -/
theorem one_div_Gamma_eq_stirling (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (Complex.Gamma a)⁻¹ =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a *
        ((∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ))) +
          a ^ (-(m : ℤ)) * recipGammaStirlingRemainder m a) := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hpi_pow : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ h2pi_ne, neg_add_cancel, Complex.cpow_zero]
  have ha_pow : a ^ (1 / 2 - a) * a ^ (a - 1 / 2) = 1 := by
    rw [← Complex.cpow_add _ _ ha, show (1 / 2 - a) + (a - 1 / 2) = 0 by ring, Complex.cpow_zero]
  have hexp_mul : Complex.exp a * Complex.exp (-a) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hapow : a ^ (-(m : ℤ)) * a ^ m = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m ha)]
  rw [recipGammaStirlingRemainder_def, ← mul_assoc (a ^ (-(m : ℤ))), hapow, one_mul,
    add_sub_cancel]
  calc
    (Complex.Gamma a)⁻¹
        = ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
            (a ^ (1 / 2 - a) * a ^ (a - 1 / 2)) * (Complex.exp a * Complex.exp (-a)) *
            (Complex.Gamma a)⁻¹ := by
          rw [hpi_pow, ha_pow, hexp_mul, one_mul, one_mul, one_mul]
    _ = _ := by ring

/-- Uniform `O(1)` remainder bound for `recipGammaStirlingRemainder m (shapeParam t)` as
`t → +∞`, deduced from `Complex.exists_norm_one_div_Gamma_sub_stirling_le`. -/
theorem isBigO_recipGammaStirlingRemainder (m : ℕ) :
    (fun t : ℝ ↦ recipGammaStirlingRemainder m (shapeParam t)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, R₀, hR₀_ge1, hbound⟩ :=
    Complex.exists_norm_one_div_Gamma_sub_stirling_le m (δ := Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos])
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * R₀)] with t ht
  let a : ℂ := shapeParam t
  have ha0 : a ≠ 0 := shapeParam_ne_zero t
  have ha_re : 0 < a.re := by rw [shapeParam_re]; norm_num
  have harg : |a.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha_re)]
  have hnorm_a : R₀ ≤ ‖a‖ := by
    have him : |a.im| ≤ ‖a‖ := Complex.abs_im_le_norm a
    have hle : t / 2 ≤ |a.im| := by rw [shapeParam_im t, abs_of_nonneg (by linarith)]
    linarith
  have hnorm_pos : 0 < ‖a‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR₀_ge1) hnorm_a
  have hst := hbound a harg hnorm_a
  let L : ℂ := (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a
  let Linv : ℂ := (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * a ^ (a - 1 / 2) * Complex.exp (-a)
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hLLinv : Linv * L = 1 := by
    have h1 : (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ h2pi_ne, add_neg_cancel, Complex.cpow_zero]
    have h2 : a ^ (a - 1 / 2) * a ^ (1 / 2 - a) = 1 := by
      rw [← Complex.cpow_add _ _ ha0, show (a - 1 / 2) + (1 / 2 - a) = 0 by ring, Complex.cpow_zero]
    have h3 : Complex.exp (-a) * Complex.exp a = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    dsimp [Linv, L]
    calc
      ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * a ^ (a - 1 / 2) * Complex.exp (-a)) *
          ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a)
          = ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
              (a ^ (a - 1 / 2) * a ^ (1 / 2 - a)) * (Complex.exp (-a) * Complex.exp a) := by ring
      _ = 1 := by rw [h1, h2, h3, mul_one, mul_one]
  have hrem_eq :
      recipGammaStirlingRemainder m a =
        a ^ m * Linv * ((Complex.Gamma a)⁻¹ -
          L * ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r) := by
    rw [recipGammaStirlingRemainder_def]
    have hsum_eq :
        ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ)) =
          ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hsum_eq]
    change a ^ m * (Linv * (Complex.Gamma a)⁻¹ -
        ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r) = _
    calc
      a ^ m * (Linv * (Complex.Gamma a)⁻¹ -
          ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r)
          = a ^ m * (Linv * (Complex.Gamma a)⁻¹ -
              (Linv * L) *
                ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r) := by
            rw [hLLinv, one_mul]
      _ = a ^ m * Linv * ((Complex.Gamma a)⁻¹ -
              L * ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r) := by
            ring
  have hnorm_prod : ‖Linv‖ * ‖L‖ = 1 := by rw [← norm_mul, hLLinv, norm_one]
  have hapow_ne : ‖a‖ ^ m ≠ 0 := pow_ne_zero m hnorm_pos.ne'
  simp only [norm_one, mul_one]
  change ‖recipGammaStirlingRemainder m a‖ ≤ C
  rw [hrem_eq, norm_mul, norm_mul, norm_pow]
  calc
    ‖a‖ ^ m * ‖Linv‖ *
        ‖(Complex.Gamma a)⁻¹ -
          L * ∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) / a ^ r‖
        ≤ ‖a‖ ^ m * ‖Linv‖ * (C * ‖L‖ / ‖a‖ ^ m) := by gcongr
    _ = C * (‖Linv‖ * ‖L‖) * (‖a‖ ^ m / ‖a‖ ^ m) := by ring
    _ = C := by rw [hnorm_prod, div_self hapow_ne, mul_one, mul_one]

/-! ### 3. Transition-axis limit and absolute summability of the `modifiedErfc` series -/

/-- The smoothed `modifiedErfc` argument `(1 / 2) * η_n * √s`. -/
def erfcArg (t : ℝ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t)

/-- Definitional unfolding lemma for `erfcArg`. -/
theorem erfcArg_def (t : ℝ) (n : ℕ) :
    erfcArg t n = (1 / 2 : ℂ) * temmeEta (lambdaParam t n) * Complex.sqrt (critS t) :=
  rfl

/-- Agreement between `erfcArg t n` and `temmeEta (lambdaParam t n) * √(shapeParam t / 2)`. -/
theorem erfcArg_eq_temmeEta_mul_sqrt (t : ℝ) (n : ℕ) :
    temmeEta (lambdaParam t n) * Complex.sqrt (shapeParam t / 2) = erfcArg t n := by
  have hrew : shapeParam t / 2 = ((1 / 4 : ℝ) : ℂ) * critS t := by
    rw [shapeParam_def]; push_cast; ring
  have hsplit : Complex.sqrt (((1 / 4 : ℝ) : ℂ) * critS t) =
      Complex.sqrt ((1 / 4 : ℝ) : ℂ) * Complex.sqrt (critS t) := by
    simp only [Complex.sqrt]
    exact TauCeti.ofReal_mul_cpow (by norm_num) (critS t) (2⁻¹ : ℂ)
  have hhalf : Complex.sqrt ((1 / 4 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [sqrt_ofReal_of_nonneg (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [erfcArg_def, hrew, hsplit, hhalf]
  ring

/-- Squaring identity `erfcArg t n ^ 2 = (1 / 2) * shapeParam t * temmeEta (lambdaParam t n) ^ 2`.
-/
theorem sq_erfcArg (t : ℝ) (n : ℕ) :
    erfcArg t n ^ 2 = (1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t n) ^ 2 := by
  rw [erfcArg_def, mul_pow, mul_pow, Complex.sq_sqrt (critS t), shapeParam_def]
  ring

private lemma tendsto_complex_log_div_of_norm_atTop {f : ℕ → ℂ}
    (hf : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop atTop) :
    Tendsto (fun n : ℕ ↦ Complex.log (f n) / f n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd0 : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt ‖f n‖ + Real.pi / ‖f n‖) atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (2 : ℝ)).div_atTop (Real.tendsto_sqrt_atTop.comp hf)
    have h2 := tendsto_const_nhds (x := Real.pi).div_atTop hf
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd0
  filter_upwards [hf.eventually_ge_atTop 1] with n hn1
  have hfn_pos : 0 < ‖f n‖ := lt_of_lt_of_le zero_lt_one hn1
  have hsqrt_pos : 0 < Real.sqrt ‖f n‖ := Real.sqrt_pos.mpr hfn_pos
  have hlog_le : Real.log ‖f n‖ ≤ 2 * Real.sqrt ‖f n‖ := by
    have hsq : ‖f n‖ = Real.sqrt ‖f n‖ * Real.sqrt ‖f n‖ := (Real.mul_self_sqrt hfn_pos.le).symm
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log ‖f n‖ = 2 * Real.log (Real.sqrt ‖f n‖) := by
      conv_lhs => rw [hsq]
      rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']; ring
    linarith
  have hnorm_log : ‖Complex.log (f n)‖ ≤ 2 * Real.sqrt ‖f n‖ + Real.pi := by
    have hreim := Complex.norm_le_abs_re_add_abs_im (Complex.log (f n))
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hn1)] at hreim
    linarith [Complex.abs_arg_le_pi (f n)]
  rw [norm_div]
  calc
    ‖Complex.log (f n)‖ / ‖f n‖
        ≤ (2 * Real.sqrt ‖f n‖ + Real.pi) / ‖f n‖ :=
          div_le_div_of_nonneg_right hnorm_log hfn_pos.le
    _ = 2 * Real.sqrt ‖f n‖ / (Real.sqrt ‖f n‖ * Real.sqrt ‖f n‖) + Real.pi / ‖f n‖ := by
        rw [add_div]; congr 1; rw [Real.mul_self_sqrt hfn_pos.le]
    _ = 2 / Real.sqrt ‖f n‖ + Real.pi / ‖f n‖ := by
        congr 1; field_simp [hsqrt_pos.ne']

/-- Asymptotic transition-axis limit:
`erfcArg t (n + 1) / (n + 1) → √(π / 2) * (1 + i)` as `n → ∞`. -/
theorem tendsto_erfcArg_div_atTop (t : ℝ) :
    Tendsto (fun n : ℕ ↦ erfcArg t (n + 1) / (n + 1 : ℂ)) atTop
      (𝓝 ((Real.sqrt (Real.pi / 2) : ℂ) * (1 + I))) := by
  let s : ℂ := critS t
  let c : ℂ := 2 * (Real.pi : ℂ) * I / s
  have hs0 : s ≠ 0 := critS_ne_zero t
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero) hs0
  let lam : ℕ → ℂ := fun n ↦ lambdaParam t (n + 1)
  have hlam_eq (n : ℕ) : lam n = c * (n + 1 : ℂ) ^ 2 := by
    dsimp [lam, c]; rw [lambdaParam_def]; push_cast; ring
  have hrew (n : ℕ) :
      erfcArg t (n + 1) / (n + 1 : ℂ) =
        ((1 / 2 : ℂ) * ((lam n - 1) / (n + 1 : ℂ) ^ 2)) *
          Complex.sqrt
            ((2 / c) * ((1 - (lam n)⁻¹ - Complex.log (lam n) / lam n) /
              (1 - (lam n)⁻¹) ^ 2)) *
          Complex.sqrt s := by
    have hn1_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hlam0 : lam n ≠ 0 := lambdaParam_ne_zero t (by omega)
    have hlam1 : lam n ≠ 1 := lambdaParam_ne_one t (n + 1)
    have hlam_sub1 : lam n - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    have hn_sq_nn : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
    have hpull :
        (n + 1 : ℂ) *
            Complex.sqrt (2 * (lam n - 1 - Complex.log (lam n)) / (lam n - 1) ^ 2) =
          Complex.sqrt ((n + 1 : ℂ) ^ 2 *
            (2 * (lam n - 1 - Complex.log (lam n)) / (lam n - 1) ^ 2)) := by
      have hn_sqrt : (n + 1 : ℂ) = Complex.sqrt ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
        rw [sqrt_ofReal_of_nonneg hn_sq_nn, Real.sqrt_sq (by positivity)]; push_cast; rfl
      conv_lhs => enter [1]; rw [hn_sqrt]
      simp only [Complex.sqrt]
      rw [← TauCeti.ofReal_mul_cpow hn_sq_nn _ (2⁻¹ : ℂ)]
      push_cast; rfl
    have harg_eq :
        (n + 1 : ℂ) ^ 2 * (2 * (lam n - 1 - Complex.log (lam n)) / (lam n - 1) ^ 2) =
          (2 / c) * ((1 - (lam n)⁻¹ - Complex.log (lam n) / lam n) / (1 - (lam n)⁻¹) ^ 2) := by
      have hsub_inv : 1 - (lam n)⁻¹ ≠ 0 := fun h ↦
        hlam_sub1 (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h).symm))
      have hnsq_eq : (n + 1 : ℂ) ^ 2 = lam n / c := by rw [hlam_eq n]; field_simp [hc0]
      rw [hnsq_eq]
      field_simp [hc0, hlam0, hlam_sub1, hsub_inv]
    rw [erfcArg_def, temmeEta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlam1)]
    change (1 / 2 : ℂ) * ((lam n - 1) *
        Complex.sqrt (2 * (lam n - 1 - Complex.log (lam n)) / (lam n - 1) ^ 2)) *
        Complex.sqrt s / (n + 1 : ℂ) = _
    calc
      (1 / 2 : ℂ) * ((lam n - 1) *
          Complex.sqrt (2 * (lam n - 1 - Complex.log (lam n)) / (lam n - 1) ^ 2)) *
          Complex.sqrt s / (n + 1 : ℂ)
          = ((1 / 2 : ℂ) * ((lam n - 1) / (n + 1 : ℂ) ^ 2)) *
              ((n + 1 : ℂ) *
                Complex.sqrt (2 * (lam n - 1 - Complex.log (lam n)) / (lam n - 1) ^ 2)) *
              Complex.sqrt s := by field_simp [hn1_ne]
      _ = _ := by rw [hpull, harg_eq]
  have hnorm_lam : Tendsto (fun n : ℕ ↦ ‖lam n‖) atTop atTop := by
    have hnorm_n : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have heq : (fun n : ℕ ↦ ‖lam n‖) = fun n : ℕ ↦ ‖c‖ * ((n : ℝ) + 1) ^ 2 := by
      ext n
      rw [hlam_eq n, norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [heq]
    exact hnorm_n.const_mul_atTop (norm_pos_iff.mpr hc0)
  have hinv_lam : Tendsto (fun n : ℕ ↦ (lam n)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm_lam
  have hlog_lam : Tendsto (fun n : ℕ ↦ Complex.log (lam n) / lam n) atTop (𝓝 0) :=
    tendsto_complex_log_div_of_norm_atTop hnorm_lam
  have hinv_n : Tendsto (fun n : ℕ ↦ ((n + 1 : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hnorm_n : Tendsto (fun n : ℕ ↦ ‖(n + 1 : ℂ) ^ 2‖) atTop atTop := by
      have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine hpow.congr fun n ↦ ?_
      rw [norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm_n
  have hquot (n : ℕ) : (lam n - 1) / (n + 1 : ℂ) ^ 2 = c - ((n + 1 : ℂ) ^ 2)⁻¹ := by
    have hn1_ne : (n + 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (Nat.succ_ne_zero n)
    rw [hlam_eq n]; field_simp [hn1_ne]
  have hlim1 :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℂ) * ((lam n - 1) / (n + 1 : ℂ) ^ 2)) atTop
        (𝓝 ((1 / 2 : ℂ) * c)) := by
    simp_rw [hquot]
    have ht := ((tendsto_const_nhds (x := c)).sub hinv_n).const_mul (1 / 2 : ℂ)
    rw [sub_zero] at ht
    exact ht
  have hlim1' :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℂ) * ((lam n - 1) / (n + 1 : ℂ) ^ 2)) atTop
        (𝓝 ((Real.pi : ℂ) * I / s)) := by
    rwa [show (1 / 2 : ℂ) * c = (Real.pi : ℂ) * I / s by dsimp [c]; ring] at hlim1
  have h2c : 2 / c = s / ((Real.pi : ℂ) * I) := by
    dsimp [c]; field_simp [hpi_ne, Complex.I_ne_zero, hs0]
  have harg_tend :
      Tendsto (fun n : ℕ ↦
        (2 / c) * ((1 - (lam n)⁻¹ - Complex.log (lam n) / lam n) / (1 - (lam n)⁻¹) ^ 2))
        atTop (𝓝 (s / ((Real.pi : ℂ) * I))) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 - (lam n)⁻¹ - Complex.log (lam n) / lam n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hinv_lam).sub hlog_lam
    have hden : Tendsto (fun n : ℕ ↦ (1 - (lam n)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hinv_lam).pow 2
    have hq : Tendsto (fun n : ℕ ↦
        (2 / c) * ((1 - (lam n)⁻¹ - Complex.log (lam n) / lam n) / (1 - (lam n)⁻¹) ^ 2))
        atTop (𝓝 ((2 / c) * (1 / 1))) :=
      (hnum.div hden one_ne_zero).const_mul (2 / c)
    simpa [div_one, mul_one, h2c] using hq
  have hslit : s / ((Real.pi : ℂ) * I) ∈ Complex.slitPlane := by
    have hrew : s / ((Real.pi : ℂ) * I) =
        ((t / Real.pi : ℝ) : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) * I := by
      dsimp [s]; rw [critS_def]; push_cast
      field_simp [hpi_ne, Complex.I_ne_zero]
      rw [show I * (2 * (t : ℂ) - I) = 2 * (t : ℂ) * I - I ^ 2 by ring, Complex.I_sq]
      ring
    have him : (s / ((Real.pi : ℂ) * I)).im = -(1 / (2 * Real.pi)) := by rw [hrew]; simp
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
      rw [him]; exact neg_ne_zero.mpr (div_ne_zero one_ne_zero
        (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
  have hsqrt_cont : ContinuousAt Complex.sqrt (s / ((Real.pi : ℂ) * I)) := by
    change ContinuousAt (fun z : ℂ ↦ z ^ (2⁻¹ : ℂ)) (s / ((Real.pi : ℂ) * I))
    exact _root_.continuousAt_cpow_const hslit
  have hprod :
      Tendsto (fun n : ℕ ↦ erfcArg t (n + 1) / (n + 1 : ℂ)) atTop
        (𝓝 ((Real.pi : ℂ) * I / s * Complex.sqrt (s / ((Real.pi : ℂ) * I)) *
          Complex.sqrt s)) :=
    ((hlim1'.mul (hsqrt_cont.tendsto.comp harg_tend)).mul tendsto_const_nhds).congr
      fun n ↦ (hrew n).symm
  have hval :
      (Real.pi : ℂ) * I / s * Complex.sqrt (s / ((Real.pi : ℂ) * I)) * Complex.sqrt s =
        (Real.sqrt (Real.pi / 2) : ℂ) * (1 + I) := by
    have hsplit : Complex.sqrt (s / ((Real.pi : ℂ) * I)) =
        Complex.sqrt s * Complex.sqrt (-I / (Real.pi : ℂ)) := by
      have hmul_eq : s / ((Real.pi : ℂ) * I) = s * (-I / (Real.pi : ℂ)) := by
        field_simp [hpi_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hs_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (by rw [show s.re = 1 / 2 from critS_re t]; norm_num)))
      have hnegI_arg : (-I / (Real.pi : ℂ)).arg = -(Real.pi / 2) := by
        rw [show -I / (Real.pi : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) * (-I) by
          push_cast; rw [div_eq_mul_inv, mul_comm],
          Complex.arg_real_mul (-I) (inv_pos.mpr Real.pi_pos), Complex.arg_neg_I]
      rw [hmul_eq]
      simp only [Complex.sqrt]
      refine TauCeti.mul_cpow_of_arg_add_mem ?_ (2⁻¹ : ℂ)
      rw [hnegI_arg]
      exact ⟨by linarith, by linarith⟩
    have hsqrt_negI_pi :
        Complex.sqrt (-I / (Real.pi : ℂ)) =
          (Real.sqrt Real.pi⁻¹ : ℂ) * Complex.sqrt (-I) := by
      rw [show -I / (Real.pi : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) * (-I) by
        push_cast; rw [div_eq_mul_inv, mul_comm]]
      simp only [Complex.sqrt]
      rw [TauCeti.ofReal_mul_cpow (inv_pos.mpr Real.pi_pos).le (-I) (2⁻¹ : ℂ)]
      congr 1
      exact sqrt_ofReal_of_nonneg (inv_pos.mpr Real.pi_pos).le
    have hsqrt_negI : Complex.sqrt (-I) = (Real.sqrt (1 / 2) : ℂ) * (1 - I) := by
      rw [Complex.sqrt_eq_real_add_ite]
      simp [show ¬ (0 : ℝ) ≤ -1 by norm_num]
      ring
    have hreal_coeff : Real.pi * Real.sqrt Real.pi⁻¹ * Real.sqrt (1 / 2) =
        Real.sqrt (Real.pi / 2) := by
      calc
        Real.pi * Real.sqrt Real.pi⁻¹ * Real.sqrt (1 / 2)
            = Real.sqrt (Real.pi ^ 2) * Real.sqrt Real.pi⁻¹ * Real.sqrt (1 / 2) := by
              rw [Real.sqrt_sq Real.pi_pos.le]
        _ = Real.sqrt (Real.pi ^ 2 * Real.pi⁻¹ * (1 / 2)) := by
            rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (Real.pi / 2) := by congr 1; field_simp [Real.pi_ne_zero]
    rw [hsplit, hsqrt_negI_pi, hsqrt_negI]
    calc
      (Real.pi : ℂ) * I / s * (Complex.sqrt s * ((Real.sqrt Real.pi⁻¹ : ℂ) *
          ((Real.sqrt (1 / 2) : ℂ) * (1 - I)))) * Complex.sqrt s
          = ((Real.pi : ℂ) * I / s) * (Complex.sqrt s ^ 2) *
              (((Real.sqrt Real.pi⁻¹ : ℂ) * (Real.sqrt (1 / 2) : ℂ)) * (1 - I)) := by ring
      _ = ((Real.pi * Real.sqrt Real.pi⁻¹ * Real.sqrt (1 / 2) : ℝ) : ℂ) * (I * (1 - I)) := by
          rw [Complex.sq_sqrt s]; field_simp [hs0]; push_cast; ring
      _ = (Real.sqrt (Real.pi / 2) : ℂ) * (1 + I) := by
          rw [hreal_coeff]
          calc
            (Real.sqrt (Real.pi / 2) : ℂ) * (I * (1 - I))
                = (Real.sqrt (Real.pi / 2) : ℂ) * (I - I * I) := by ring
            _ = (Real.sqrt (Real.pi / 2) : ℂ) * (1 + I) := by rw [Complex.I_mul_I]; ring
  rwa [hval] at hprod

/-- Absolute summability of the `Complex.modifiedErfc m` series in the main expansion for
`1 ≤ m` and all `t : ℝ`. (For `m = 0`, `‖(n + 1)^(-s) * erfc (erfcArg t (n + 1))‖` decays only
like `1 / (n + 1)` and is not unconditionally summable.) -/
theorem summable_norm_modifiedErfc_term {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Summable fun n : ℕ ↦
      ‖(n + 1 : ℂ) ^ (-critS t) * Complex.modifiedErfc m (erfcArg t (n + 1))‖ := by
  let L₀ : ℂ := (Real.sqrt (Real.pi / 2) : ℂ) * (1 + I)
  have hL₀_re : 0 < L₀.re := by
    dsimp [L₀]
    rw [show ((Real.sqrt (Real.pi / 2) : ℂ) * (1 + I)).re = Real.sqrt (Real.pi / 2) by simp]
    exact Real.sqrt_pos.mpr (by positivity)
  have hL₀_norm : 0 < ‖L₀‖ := norm_pos_iff.mpr fun h ↦ hL₀_re.ne' (by rw [h, Complex.zero_re])
  have htend := tendsto_erfcArg_div_atTop t
  have hev_re : ∀ᶠ n : ℕ in atTop, 0 < (erfcArg t (n + 1) / (n + 1 : ℂ)).re :=
    ((Complex.continuous_re.tendsto L₀).comp htend).eventually (isOpen_Ioi.mem_nhds hL₀_re)
  have hev_norm : ∀ᶠ n : ℕ in atTop, ‖L₀‖ / 2 ≤ ‖erfcArg t (n + 1) / (n + 1 : ℂ)‖ :=
    ((htend.norm).eventually (isOpen_Ioi.mem_nhds (by linarith : ‖L₀‖ / 2 < ‖L₀‖))).mono
      fun _ h ↦ h.le
  obtain ⟨C₀, _, hC₀⟩ := Complex.exists_norm_modifiedErfc_le m (δ := Real.pi / 4) (by positivity)
  let K_t : ℝ := ‖Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
    (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2)‖
  let B : ℝ := C₀ * K_t / (‖L₀‖ / 2) ^ (2 * m + 1)
  have htail : Summable fun n : ℕ ↦ B * ((n + 1 : ℝ) ^ (2 * m + 1))⁻¹ := by
    have hpow : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (2 * m + 1))⁻¹ := by
      simpa [one_div] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * m + 1))
    exact hpow.mul_left B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_re.and hev_norm)
  rw [← summable_nat_add_iff N]
  refine (htail.comp_injective (add_left_injective N)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  set n : ℕ := k + N
  obtain ⟨hn_re, hn_norm⟩ := hN n (Nat.le_add_left N k)
  dsimp only [Function.comp_apply]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_c : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hz_re_pos : 0 < (erfcArg t (n + 1)).re := by
    have hmul : erfcArg t (n + 1) = ((n : ℝ) + 1 : ℝ) * (erfcArg t (n + 1) / (n + 1 : ℂ)) := by
      push_cast; field_simp [hn1_c]
    rw [hmul, Complex.re_ofReal_mul]
    exact mul_pos hn1_pos hn_re
  have hz_ne : erfcArg t (n + 1) ≠ 0 := fun h ↦ hz_re_pos.ne' (by rw [h, Complex.zero_re])
  have hz_arg : |(erfcArg t (n + 1)).arg| ≤ 3 * Real.pi / 4 - Real.pi / 4 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re_pos)]
  have hz_norm_ge : (‖L₀‖ / 2) * ((n : ℝ) + 1) ≤ ‖erfcArg t (n + 1)‖ := by
    rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg hn1_pos.le, le_div_iff₀ hn1_pos] at hn_norm
    exact hn_norm
  have hmod_le := hC₀ (erfcArg t (n + 1)) hz_ne hz_arg
  have hexp_sq :
      (n + 1 : ℂ) ^ (-critS t) * Complex.exp (-(erfcArg t (n + 1)) ^ 2) =
        (-1 : ℂ) ^ (n + 1) *
          (Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
            (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2)) := by
    rw [sq_erfcArg, show -((1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t (n + 1)) ^ 2) =
        -(1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t (n + 1)) ^ 2 by ring,
      exp_neg_half_shapeParam_mul_sq_temmeEta t (by omega : 1 ≤ n + 1)]
    have hcancel : (n + 1 : ℂ) ^ (-critS t) * (n + 1 : ℂ) ^ critS t = 1 := by
      rw [← Complex.cpow_add _ _ hn1_c, neg_add_cancel, Complex.cpow_zero]
    push_cast
    calc
      (n + 1 : ℂ) ^ (-critS t) *
          ((-1 : ℂ) ^ (n + 1) * (n + 1 : ℂ) ^ critS t *
            Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
            (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2))
          = ((n + 1 : ℂ) ^ (-critS t) * (n + 1 : ℂ) ^ critS t) * (-1 : ℂ) ^ (n + 1) *
              (Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
                (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hnorm_exp :
      ‖(n + 1 : ℂ) ^ (-critS t)‖ * ‖Complex.exp (-(erfcArg t (n + 1)) ^ 2)‖ = K_t := by
    rw [← norm_mul, hexp_sq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hden_pos : 0 < ((‖L₀‖ / 2) * ((n : ℝ) + 1)) ^ (2 * m + 1) :=
    pow_pos (mul_pos (half_pos hL₀_norm) hn1_pos) _
  have hden_le :
      ((‖L₀‖ / 2) * ((n : ℝ) + 1)) ^ (2 * m + 1) ≤ ‖erfcArg t (n + 1)‖ ^ (2 * m + 1) :=
    pow_le_pow_left₀ (by positivity) hz_norm_ge (2 * m + 1)
  rw [norm_mul]
  calc
    ‖(n + 1 : ℂ) ^ (-critS t)‖ * ‖Complex.modifiedErfc m (erfcArg t (n + 1))‖
        ≤ ‖(n + 1 : ℂ) ^ (-critS t)‖ *
            (C₀ * ‖Complex.exp (-(erfcArg t (n + 1)) ^ 2)‖ /
              ‖erfcArg t (n + 1)‖ ^ (2 * m + 1)) := by gcongr
    _ = C₀ * K_t / ‖erfcArg t (n + 1)‖ ^ (2 * m + 1) := by
          rw [← hnorm_exp]; ring
    _ ≤ C₀ * K_t / ((‖L₀‖ / 2) * ((n : ℝ) + 1)) ^ (2 * m + 1) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ = B * ((n + 1 : ℝ) ^ (2 * m + 1))⁻¹ := by
          dsimp [B]
          rw [mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
          ring

/-- Summability of the `Complex.modifiedErfc m` series for `1 ≤ m` and all `t : ℝ`. -/
theorem summable_modifiedErfc_term {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Summable fun n : ℕ ↦
      (n + 1 : ℂ) ^ (-critS t) * Complex.modifiedErfc m (erfcArg t (n + 1)) :=
  (summable_norm_modifiedErfc_term hm t).of_norm

private lemma summable_norm_coeffA_nat_term (k : ℕ) (t : ℝ) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ (n + 1) *
          ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
        muParam t (n + 1) ^ (2 * k + 1)‖ := by
  let g : ℕ → ℤ := fun n ↦ ((n + 1 : ℕ) : ℤ)
  have hbase := (summable_norm_coeffA_term k t).comp_injective
    (fun a b h ↦ by simp only [g] at h; omega : Function.Injective g)
  refine hbase.congr fun n ↦ ?_
  have hmu : ((Real.pi : ℂ) * (g n : ℂ) / omega t) ^ 2 - 1 = muParam t (n + 1) := by
    rw [muParam_eq_pi_mul_div_omega_sq_sub_one]; dsimp [g]; push_cast; rfl
  have hsign : (-1 : ℂ) ^ (g n - 1) = -((-1 : ℂ) ^ (n + 1)) := by
    rw [show g n - 1 = (n : ℤ) by dsimp [g]; omega, zpow_natCast, pow_succ (-1 : ℂ) n]; ring
  simp only [Function.comp_apply]
  rw [hmu, hsign]
  rw [show -((-1 : ℂ) ^ (n + 1)) *
      ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
      muParam t (n + 1) ^ (2 * k + 1) =
    -((-1 : ℂ) ^ (n + 1) *
      ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
      muParam t (n + 1) ^ (2 * k + 1)) by ring, norm_neg]

private lemma neg_one_pow_mul_temmeGammaRemainder_eq (m : ℕ) (t : ℝ) (n : ℕ) :
    (-1 : ℂ) ^ (n + 1) *
        temmeGammaRemainder m (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) =
      shapeParam t ^ m *
        (Complex.sqrt (2 * Real.pi * shapeParam t) *
            (Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
              (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2))⁻¹ *
            ((n + 1 : ℂ) ^ (-critS t) *
                Complex.regularizedUpperGamma (shapeParam t)
                  ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) -
              (1 / 2 : ℂ) *
                ((n + 1 : ℂ) ^ (-critS t) *
                  Complex.modifiedErfc m (erfcArg t (n + 1)))) -
          ∑ k ∈ Finset.range m,
            shapeParam t ^ (-(k : ℤ)) * (-1 : ℂ) ^ k *
              ((-1 : ℂ) ^ (n + 1) *
                ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                muParam t (n + 1) ^ (2 * k + 1))) := by
  let z : ℂ := (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I
  let K : ℂ := Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
    (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2)
  have hs0 : critS t ≠ 0 := critS_ne_zero t
  have hlam : z / shapeParam t = lambdaParam t (n + 1) := by
    dsimp [z]; rw [shapeParam_def, lambdaParam_def]; push_cast; field_simp [hs0]
  have hmu : z / shapeParam t - 1 = muParam t (n + 1) := by rw [hlam, muParam_def]
  have hexp_pos :
      Complex.exp ((1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t (n + 1)) ^ 2) =
        ((-1 : ℂ) ^ (n + 1))⁻¹ * (n + 1 : ℂ) ^ (-critS t) * K⁻¹ := by
    have hneg_exp := exp_neg_half_shapeParam_mul_sq_temmeEta t (by omega : 1 ≤ n + 1)
    have heq_neg :
        Complex.exp ((1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t (n + 1)) ^ 2) =
          (Complex.exp (-(1 / 2 : ℂ) * shapeParam t * temmeEta (lambdaParam t (n + 1)) ^ 2))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [heq_neg, hneg_exp]
    push_cast
    rw [mul_inv, mul_inv, mul_inv, Complex.cpow_neg]
    dsimp [K]
    ring
  have hsign_sq : (-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ (n + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [temmeGammaRemainder_def]
  change (-1 : ℂ) ^ (n + 1) * (shapeParam t ^ m * _) = _
  rw [hmu, hlam, erfcArg_eq_temmeEta_mul_sqrt t (n + 1), hexp_pos]
  calc
    (-1 : ℂ) ^ (n + 1) * (shapeParam t ^ m *
        (Complex.sqrt (2 * Real.pi * shapeParam t) *
            (((-1 : ℂ) ^ (n + 1))⁻¹ * (n + 1 : ℂ) ^ (-critS t) * K⁻¹) *
            (Complex.regularizedUpperGamma (shapeParam t) z -
              (1 / 2 : ℂ) * Complex.modifiedErfc m (erfcArg t (n + 1))) -
          ∑ k ∈ Finset.range m,
            (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
              muParam t (n + 1) ^ (2 * k + 1) * shapeParam t ^ (-(k : ℤ))))
        = shapeParam t ^ m *
            (Complex.sqrt (2 * Real.pi * shapeParam t) *
                (((-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ (n + 1))⁻¹) * K⁻¹) *
                ((n + 1 : ℂ) ^ (-critS t) * Complex.regularizedUpperGamma (shapeParam t) z -
                  (1 / 2 : ℂ) * ((n + 1 : ℂ) ^ (-critS t) *
                    Complex.modifiedErfc m (erfcArg t (n + 1)))) -
              (-1 : ℂ) ^ (n + 1) *
                ∑ k ∈ Finset.range m,
                  (-1 : ℂ) ^ k * ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                    muParam t (n + 1) ^ (2 * k + 1) * shapeParam t ^ (-(k : ℤ))) := by ring
    _ = _ := by
          rw [hsign_sq, one_mul, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring

/-- Absolute summability of the alternating `temmeGammaRemainder` series for `1 ≤ m` and all
`t : ℝ`. -/
theorem summable_norm_temmeGammaRemainder_term {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ (n + 1) *
        temmeGammaRemainder m (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)‖ := by
  have hQ : Summable fun n : ℕ ↦
      ‖(n + 1 : ℂ) ^ (-critS t) *
        Complex.regularizedUpperGamma (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)‖ :=
    Complex.summable_norm_parisCang_regularizedUpperGamma_term (critS t) (by simp) Complex.I_ne_zero
  have hE : Summable fun n : ℕ ↦
      ‖(n + 1 : ℂ) ^ (-critS t) * Complex.modifiedErfc m (erfcArg t (n + 1))‖ :=
    summable_norm_modifiedErfc_term hm t
  have hW : Summable fun n : ℕ ↦
      ∑ k ∈ Finset.range m,
        ‖shapeParam t ^ (-(k : ℤ)) * (-1 : ℂ) ^ k‖ *
          ‖(-1 : ℂ) ^ (n + 1) *
            ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
            muParam t (n + 1) ^ (2 * k + 1)‖ :=
    summable_sum fun k _ ↦ (summable_norm_coeffA_nat_term k t).mul_left _
  let C₁ : ℝ := ‖shapeParam t ^ m *
    (Complex.sqrt (2 * Real.pi * shapeParam t) *
      (Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
        (2 * (Real.pi : ℂ) * Complex.exp 1 / critS t) ^ (critS t / 2))⁻¹)‖
  have hmaj : Summable fun n : ℕ ↦
      C₁ * (‖(n + 1 : ℂ) ^ (-critS t) *
          Complex.regularizedUpperGamma (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)‖ +
        (1 / 2 : ℝ) *
          ‖(n + 1 : ℂ) ^ (-critS t) * Complex.modifiedErfc m (erfcArg t (n + 1))‖) +
      ‖shapeParam t ^ m‖ *
        ∑ k ∈ Finset.range m,
          ‖shapeParam t ^ (-(k : ℤ)) * (-1 : ℂ) ^ k‖ *
            ‖(-1 : ℂ) ^ (n + 1) *
              ((temmePolyW k).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
              muParam t (n + 1) ^ (2 * k + 1)‖ :=
    ((hQ.add (hE.mul_left _)).mul_left C₁).add (hW.mul_left _)
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [neg_one_pow_mul_temmeGammaRemainder_eq m t n, mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← mul_assoc, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    simp_rw [norm_mul]
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul]

/-- Summability of the alternating `temmeGammaRemainder` series for `1 ≤ m` and all `t : ℝ`. -/
theorem summable_temmeGammaRemainder_term {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 1) *
        temmeGammaRemainder m (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) :=
  (summable_norm_temmeGammaRemainder_term hm t).of_norm

/-! ### 4. Main asymptotic expansions of `hardyZ t` -/

/-- Combined remainder term in the `shapeParam t`-scaled `modifiedErfc` expansion of
`_root_.hardyZ t`, built directly from `recipGammaStirlingRemainder` and
`temmeGammaRemainder`. -/
def hatRemainder26 (m : ℕ) (t : ℝ) : ℂ :=
  recipGammaStirlingRemainder m (shapeParam t) -
    2 * ∑' n : ℕ,
      (-1 : ℂ) ^ (n + 1) *
        temmeGammaRemainder m (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)

/-- Definitional unfolding lemma for `hatRemainder26`. -/
theorem hatRemainder26_def (m : ℕ) (t : ℝ) :
    hatRemainder26 m t =
      recipGammaStirlingRemainder m (shapeParam t) -
        2 * ∑' n : ℕ,
          (-1 : ℂ) ^ (n + 1) *
            temmeGammaRemainder m (shapeParam t) ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) :=
  rfl

/-- Combined remainder term in the `omega t`-scaled `modifiedErfc` expansion of `_root_.hardyZ t`.
It rescales `hatRemainder26 m t` by `(π / i)^m * ω^{-2}` so that
`ω^{-2m + 1} * hatRemainder28 m t = (π / i)^m * ω^{-2m - 1} * hatRemainder26 m t`, matching the
algebraic conversion of `(s / 2)^{-m} / √(π s) * hatRemainder26 m t`. -/
def hatRemainder28 (m : ℕ) (t : ℝ) : ℂ :=
  ((Real.pi : ℂ) / I) ^ m * omega t ^ (-2 : ℤ) * hatRemainder26 m t

/-- Definitional unfolding lemma for `hatRemainder28`. -/
theorem hatRemainder28_def (m : ℕ) (t : ℝ) :
    hatRemainder28 m t =
      ((Real.pi : ℂ) / I) ^ m * omega t ^ (-2 : ℤ) * hatRemainder26 m t :=
  rfl

/-- Principal square-root branch identity `√(π * critS t) = √(2i) * omega t` for all `t : ℝ`. -/
theorem sqrt_pi_mul_critS (t : ℝ) :
    Complex.sqrt ((Real.pi : ℂ) * critS t) = Complex.sqrt (2 * I) * omega t := by
  let x : ℂ := 2 * I
  let y : ℂ := (Real.pi : ℂ) * critS t / (2 * I)
  have hx_arg : x.arg = Real.pi / 2 := by
    dsimp [x]
    rw [show (2 : ℂ) * I = ((2 : ℝ) : ℂ) * I by norm_num,
      Complex.arg_real_mul I (by norm_num : (0 : ℝ) < 2), Complex.arg_I]
  have hy_im : y.im < 0 := by
    have heq : y = ((Real.pi * t / 2 : ℝ) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * I := by
      have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      dsimp [y]; rw [critS_def]; field_simp [h2I]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [heq]; simp; linarith [Real.pi_pos]
  have hxy : x * y = (Real.pi : ℂ) * critS t := by
    dsimp [x, y]; field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
  rw [omega_def]
  conv_lhs => rw [← hxy]
  change (x * y) ^ (2⁻¹ : ℂ) = x ^ (2⁻¹ : ℂ) * y ^ (2⁻¹ : ℂ)
  refine TauCeti.mul_cpow_of_arg_add_mem ?_ (2⁻¹ : ℂ)
  rw [hx_arg]
  exact ⟨by linarith [Complex.neg_pi_lt_arg y, Real.pi_pos],
    by linarith [Complex.arg_neg_iff.mpr hy_im, Real.pi_pos]⟩

/-- Principal-power branch identity
`(π * exp (1 / 2) / omega t) ^ critS t =
  exp (π * i * critS t / 4) * (2π e / critS t) ^ (critS t / 2)` for all `t : ℝ`. -/
theorem pi_mul_exp_half_div_omega_cpow_critS (t : ℝ) :
    ((Real.pi : ℂ) * (Real.exp (1 / 2) : ℝ) / omega t) ^ critS t =
      Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
        (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) := by
  let s : ℂ := critS t
  let u : ℂ := (Real.pi : ℂ) * (Real.exp (1 / 2) : ℝ) / omega t
  have hs0 : s ≠ 0 := critS_ne_zero t
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hω0 : omega t ≠ 0 := omega_ne_zero t
  have hu0 : u ≠ 0 :=
    div_ne_zero (mul_ne_zero hpi_ne (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')) hω0
  have hsq_u : u ^ 2 / I = 2 * (Real.pi : ℂ) * Real.exp 1 / s := by
    have hexp1 : (Real.exp (1 / 2) : ℂ) ^ 2 = (Real.exp 1 : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; norm_num
    dsimp [u, s]
    rw [div_pow, mul_pow, hexp1, sq_omega]
    field_simp [hpi_ne, hs0, mul_ne_zero two_ne_zero Complex.I_ne_zero, Complex.I_ne_zero]
  have hrew : u = ((Real.pi * Real.exp (1 / 2) : ℝ) : ℂ) * (omega t)⁻¹ := by
    dsimp [u]; push_cast; rw [div_eq_mul_inv]
  have hu_re : 0 < u.re := by
    rw [hrew, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos (mul_pos Real.pi_pos (Real.exp_pos _))
      (div_pos (re_omega_pos t) (Complex.normSq_pos.mpr hω0))
  have hu_im : 0 < u.im := by
    rw [hrew, Complex.im_ofReal_mul, Complex.inv_im]
    exact mul_pos (mul_pos Real.pi_pos (Real.exp_pos _))
      (div_pos (neg_pos.mpr (im_omega_neg t)) (Complex.normSq_pos.mpr hω0))
  have hu_arg_pos : 0 < u.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu_im.le)
      (fun h ↦ hu_im.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have hu_arg_lt : u.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re))).2
  let z : ℂ := 2 * Complex.log u - (Real.pi : ℂ) * I / 2
  have hz_im : z.im = 2 * u.arg - Real.pi / 2 := by dsimp [z]; simp [Complex.log_im]
  have hlog_eq : Complex.log (2 * (Real.pi : ℂ) * Real.exp 1 / s) = z := by
    have hexp_z : Complex.exp z = 2 * (Real.pi : ℂ) * Real.exp 1 / s := by
      dsimp [z]
      rw [Complex.exp_sub, show 2 * Complex.log u = (2 : ℕ) * Complex.log u by norm_num,
        Complex.exp_nat_mul, Complex.exp_log hu0,
        show (Real.pi : ℂ) * I / 2 = (((Real.pi / 2 : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [hsq_u]
    rw [← hexp_z]
    exact Complex.log_exp (by rw [hz_im]; linarith) (by rw [hz_im]; linarith [Real.pi_pos])
  have hbase2 : 2 * (Real.pi : ℂ) * Real.exp 1 / s ≠ 0 := by
    rw [← hsq_u]; exact div_ne_zero (pow_ne_zero 2 hu0) Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.cpow_def_of_ne_zero hbase2, hlog_eq,
    ← Complex.exp_add]
  congr 1; dsimp [z]; ring

/-- Main expansion of `_root_.hardyZ t` in `shapeParam t = critS t / 2` and `coeffA r t`, valid
unconditionally for all `1 ≤ m` and all `t : ℝ`. -/
theorem hardyZ_eq_two_six {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    _root_.hardyZ t =
      (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
        ((∑' n : ℕ, (n + 1 : ℂ) ^ (-critS t) *
            Complex.modifiedErfc m (erfcArg t (n + 1))) -
          Complex.exp ((Real.pi : ℂ) * I * critS t / 4) /
              Complex.sqrt ((Real.pi : ℂ) * critS t) *
            (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) *
            ((∑ r ∈ Finset.range m,
                (-1 : ℂ) ^ r * coeffA r t * shapeParam t ^ (-(r : ℤ))) +
              shapeParam t ^ (-(m : ℤ)) * hatRemainder26 m t))).re := by
  let s : ℂ := critS t
  let a : ℂ := shapeParam t
  let P : ℂ := Complex.exp ((Real.pi : ℂ) * I * s / 4) /
      Complex.sqrt ((Real.pi : ℂ) * s) *
    (2 * (Real.pi : ℂ) * Real.exp 1 / s) ^ (s / 2)
  have hs0 : s ≠ 0 := critS_ne_zero t
  have ha0 : a ≠ 0 := shapeParam_ne_zero t
  have h2pia : 2 * (Real.pi : ℂ) * a = (Real.pi : ℂ) * s := by
    dsimp [a, s]; rw [shapeParam_def]; ring
  have hsum_term (n : ℕ) :
      2 * ((n + 1 : ℂ) ^ (-s) *
          Complex.regularizedUpperGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)) =
        (n + 1 : ℂ) ^ (-s) * Complex.modifiedErfc m (erfcArg t (n + 1)) +
          P * (2 * ∑ r ∈ Finset.range m,
              (-1 : ℂ) ^ r *
                ((-1 : ℂ) ^ (n + 1) *
                  ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                  muParam t (n + 1) ^ (2 * r + 1)) * a ^ (-(r : ℤ)) +
            2 * a ^ (-(m : ℤ)) * ((-1 : ℂ) ^ (n + 1) *
              temmeGammaRemainder m a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I))) := by
    let z : ℂ := (Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I
    have hz_div : z / a = lambdaParam t (n + 1) := by
      dsimp [z, a, s]; rw [shapeParam_def, lambdaParam_def]; push_cast; field_simp [hs0]
    have hmu : z / a - 1 = muParam t (n + 1) := by rw [hz_div, muParam_def]
    have hQ := regularizedUpperGamma_eq_temme_modifiedErfc m (z := z) ha0
    rw [hz_div, erfcArg_eq_temmeEta_mul_sqrt t (n + 1), ← hz_div, hmu] at hQ
    have hn1_c : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hcancel : (n + 1 : ℂ) ^ (-s) * (n + 1 : ℂ) ^ s = 1 := by
      rw [← Complex.cpow_add _ _ hn1_c, neg_add_cancel, Complex.cpow_zero]
    have hpref :
        2 * (n + 1 : ℂ) ^ (-s) *
            (Complex.exp (-(1 / 2 : ℂ) * a * temmeEta (lambdaParam t (n + 1)) ^ 2) /
              Complex.sqrt (2 * Real.pi * a)) =
          2 * (-1 : ℂ) ^ (n + 1) * P := by
      rw [exp_neg_half_shapeParam_mul_sq_temmeEta t (by omega : 1 ≤ n + 1), h2pia,
        Nat.cast_add_one]
      dsimp [P, s]
      calc
        2 * (n + 1 : ℂ) ^ (-critS t) *
            ((-1 : ℂ) ^ (n + 1) * (n + 1 : ℂ) ^ critS t *
              Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
              (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) /
              Complex.sqrt ((Real.pi : ℂ) * critS t))
            = 2 * (-1 : ℂ) ^ (n + 1) * ((n + 1 : ℂ) ^ (-critS t) * (n + 1 : ℂ) ^ critS t) *
                (Complex.exp ((Real.pi : ℂ) * I * critS t / 4) /
                    Complex.sqrt ((Real.pi : ℂ) * critS t) *
                  (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [← mul_assoc (2 : ℂ), hQ, mul_add]
    have hfirst :
        2 * (n + 1 : ℂ) ^ (-s) * ((1 / 2 : ℂ) * Complex.modifiedErfc m (erfcArg t (n + 1))) =
          (n + 1 : ℂ) ^ (-s) * Complex.modifiedErfc m (erfcArg t (n + 1)) := by ring
    rw [hfirst, ← mul_assoc, hz_div, hpref]
    congr 1
    rw [mul_add, mul_add P]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    · dsimp [z]
      ring
  have hS_Q :
      2 * ∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
          Complex.regularizedUpperGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I) =
        (∑' n : ℕ, (n + 1 : ℂ) ^ (-s) * Complex.modifiedErfc m (erfcArg t (n + 1))) +
          P * (2 * (∑ r ∈ Finset.range m,
              (-1 : ℂ) ^ r *
                (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
                  ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                  muParam t (n + 1) ^ (2 * r + 1)) * a ^ (-(r : ℤ))) +
            2 * a ^ (-(m : ℤ)) * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
              temmeGammaRemainder m a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)) := by
    have hE_sum := summable_modifiedErfc_term hm t
    have hW_piece (r : ℕ) : Summable fun n : ℕ ↦
        (-1 : ℂ) ^ r *
          ((-1 : ℂ) ^ (n + 1) *
            ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
            muParam t (n + 1) ^ (2 * r + 1)) * a ^ (-(r : ℤ)) :=
      (((summable_norm_coeffA_nat_term r t).of_norm).mul_left ((-1 : ℂ) ^ r)).mul_right _
    have hW_sum : Summable fun n : ℕ ↦
        2 * ∑ r ∈ Finset.range m,
          (-1 : ℂ) ^ r *
            ((-1 : ℂ) ^ (n + 1) *
              ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
              muParam t (n + 1) ^ (2 * r + 1)) * a ^ (-(r : ℤ)) :=
      (summable_sum fun r _ ↦ hW_piece r).mul_left 2
    have hR_sum : Summable fun n : ℕ ↦
        2 * a ^ (-(m : ℤ)) * ((-1 : ℂ) ^ (n + 1) *
          temmeGammaRemainder m a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)) :=
      (summable_temmeGammaRemainder_term hm t).mul_left _
    rw [← tsum_mul_left, tsum_congr hsum_term,
      Summable.tsum_add hE_sum ((hW_sum.add hR_sum).mul_left P),
      tsum_mul_left, Summable.tsum_add hW_sum hR_sum, tsum_mul_left,
      Summable.tsum_finsetSum fun r _ ↦ hW_piece r, tsum_mul_left]
    congr 2; congr 1
    · congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [tsum_mul_right, tsum_mul_left]
  have hGamma_term :
      2 * ((Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) /
          (s * Complex.Gamma a)) =
        P * ((∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ))) +
          a ^ (-(m : ℤ)) * recipGammaStirlingRemainder m a) := by
    have hst := one_div_Gamma_eq_stirling m ha0
    have hpref :
        2 * (Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) / s *
            ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * a ^ (1 / 2 - a) * Complex.exp a) = P := by
      have ha_split : a ^ (1 / 2 - a) = a ^ (1 / 2 : ℂ) * a ^ (-a) := by
        rw [← Complex.cpow_add _ _ ha0, sub_eq_add_neg]
      have hinv_sqrt :
          (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (a ^ (1 / 2 : ℂ) * a⁻¹) =
            (Complex.sqrt ((Real.pi : ℂ) * s))⁻¹ := by
        have hsqrt_prod :
            Complex.sqrt ((Real.pi : ℂ) * s) =
              (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * a ^ (1 / 2 : ℂ) := by
          rw [← h2pia, show 2 * (Real.pi : ℂ) * a = ((2 * Real.pi : ℝ) : ℂ) * a by
            push_cast; rfl]
          simp only [Complex.sqrt, one_div]
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            TauCeti.ofReal_mul_cpow (by positivity : 0 ≤ 2 * Real.pi) a (2⁻¹ : ℂ)
        have ha_inv_sqrt : a ^ (1 / 2 : ℂ) * a⁻¹ = (a ^ (1 / 2 : ℂ))⁻¹ := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ha0,
            show (1 / 2 : ℂ) + -1 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
        rw [ha_inv_sqrt, Complex.cpow_neg, hsqrt_prod, mul_inv]
      have hpow_part :
          (Real.pi : ℂ) ^ (s / 2) * a ^ (-a) * Complex.exp a =
            (2 * (Real.pi : ℂ) * Real.exp 1 / s) ^ (s / 2) := by
        have ha_re : 0 < a.re := by dsimp [a]; rw [shapeParam_re]; norm_num
        have ha_arg : a.arg ≠ Real.pi :=
          (lt_of_lt_of_le (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha_re))).2
            (by linarith [Real.pi_pos])).ne
        have hinv_a : a⁻¹ ^ (s / 2) = a ^ (-a) := by
          rw [Complex.inv_cpow a (s / 2) ha_arg, ← Complex.cpow_neg,
            show -(s / 2) = -a by dsimp [a, s]; rw [shapeParam_def]]
        have hexp_a : Complex.exp a = (Real.exp 1 : ℂ) ^ (s / 2) := by
          rw [TauCeti.ofReal_exp_cpow 1 (s / 2), Complex.ofReal_one, one_mul]
          dsimp [a, s]; rw [shapeParam_def]
        have h2pie : 2 * (Real.pi : ℂ) * Real.exp 1 / s =
            ((Real.pi * Real.exp 1 : ℝ) : ℂ) * a⁻¹ := by
          dsimp [a, s]; rw [shapeParam_def]; push_cast; field_simp [hs0]
        rw [h2pie, TauCeti.ofReal_mul_cpow (by positivity) a⁻¹ (s / 2),
          show ((Real.pi * Real.exp 1 : ℝ) : ℂ) = (Real.pi : ℂ) * (Real.exp 1 : ℂ) by
            push_cast; rfl,
          TauCeti.ofReal_mul_cpow (by positivity) (Real.exp 1 : ℂ) (s / 2), hinv_a, ← hexp_a]
        ring
      have h2s : 2 / s = a⁻¹ := by dsimp [a, s]; rw [shapeParam_def]; field_simp [hs0]
      rw [ha_split]
      calc
        2 * (Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) / s *
            ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (a ^ (1 / 2 : ℂ) * a ^ (-a)) * Complex.exp a)
            = Complex.exp ((Real.pi : ℂ) * I * s / 4) *
                ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (a ^ (1 / 2 : ℂ) * (2 / s))) *
                ((Real.pi : ℂ) ^ (s / 2) * a ^ (-a) * Complex.exp a) := by ring
        _ = P := by rw [h2s, hinv_sqrt, hpow_part]; dsimp [P]; ring
    calc
      2 * ((Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) /
          (s * Complex.Gamma a))
          = (2 * (Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) / s) *
              (Complex.Gamma a)⁻¹ := by ring
      _ = _ := by rw [hst, ← hpref]; ring
  have hcombine :
      2 * ((∑' n : ℕ, (n + 1 : ℂ) ^ (-s) *
          Complex.regularizedUpperGamma a ((Real.pi : ℂ) * (n + 1 : ℂ) ^ 2 * I)) -
          (Real.pi : ℂ) ^ (s / 2) * Complex.exp ((Real.pi : ℂ) * I * s / 4) /
            (s * Complex.Gamma a)) =
        (∑' n : ℕ, (n + 1 : ℂ) ^ (-s) * Complex.modifiedErfc m (erfcArg t (n + 1))) -
          P * ((∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * coeffA r t * a ^ (-(r : ℤ))) +
            a ^ (-(m : ℤ)) * hatRemainder26 m t) := by
    rw [mul_sub, hS_Q, hGamma_term]
    have hcoeffA :
        (∑ r ∈ Finset.range m, (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ))) -
          2 * ∑ r ∈ Finset.range m,
            (-1 : ℂ) ^ r *
              (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
                ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                muParam t (n + 1) ^ (2 * r + 1)) * a ^ (-(r : ℤ)) =
          ∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * coeffA r t * a ^ (-(r : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [coeffA_eq_stirling_sub_two_mul_tsum r t]
      calc
        (Complex.recipGammaStirlingCoeff r : ℂ) * a ^ (-(r : ℤ)) -
            2 * ((-1 : ℂ) ^ r *
              (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
                ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                muParam t (n + 1) ^ (2 * r + 1)) * a ^ (-(r : ℤ)))
            = (((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (Complex.recipGammaStirlingCoeff r : ℂ) -
                (-1 : ℂ) ^ r * (2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
                  ((temmePolyW r).map (algebraMap ℚ ℂ)).eval (muParam t (n + 1)) /
                  muParam t (n + 1) ^ (2 * r + 1))) * a ^ (-(r : ℤ)) := by
              rw [hsq]; ring
        _ = _ := by ring
    rw [hatRemainder26_def]
    dsimp [a]
    linear_combination -P * hcoeffA
  rw [hardyZ_eq_one_one t]
  change 2 * (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) * _).re = _
  rw [← Complex.re_ofReal_mul (r := (2 : ℝ)), show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
    mul_left_comm, hcombine]

/-- Main uniform asymptotic expansion of `_root_.hardyZ t` in terms of
`Complex.modifiedErfc m (erfcArg t (n + 1))`, the correction series `corrT m (omega t)`, and
`hatRemainder28 m t` (which rescales `hatRemainder26 m t` by `(π / i)^m * ω^{-2}` to match the
`ω^{-2m + 1}` prefactor), valid unconditionally for all `1 ≤ m` and all `t : ℝ`. -/
theorem hardyZ_eq_two_eight {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    _root_.hardyZ t =
      (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
        ((∑' n : ℕ, (n + 1 : ℂ) ^ (-critS t) *
            Complex.modifiedErfc m (erfcArg t (n + 1))) -
          (1 / Complex.sqrt (2 * I)) *
            ((Real.pi : ℂ) * (Real.exp (1 / 2) : ℝ) / omega t) ^ critS t *
            (corrT m (omega t) + omega t ^ (-(2 * (m : ℤ)) + 1) * hatRemainder28 m t))).re := by
  have hω0 : omega t ≠ 0 := omega_ne_zero t
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hshape : shapeParam t = I * omega t ^ 2 / (Real.pi : ℂ) := by
    rw [shapeParam_def, sq_omega]
    field_simp [hpi_ne, mul_ne_zero two_ne_zero Complex.I_ne_zero]
  have hshape_zpow (k : ℕ) :
      shapeParam t ^ (-(k : ℤ)) =
        ((Real.pi : ℂ) / I) ^ k * omega t ^ (-(2 * (k : ℤ))) := by
    rw [hshape, zpow_neg, zpow_natCast, div_pow, mul_pow, inv_div, ← pow_mul, div_pow,
      div_mul_eq_div_div, div_eq_mul_inv ((Real.pi : ℂ) ^ k / I ^ k)]
    congr 1
    rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  have hcorr :
      (omega t)⁻¹ * ∑ r ∈ Finset.range m,
          (-1 : ℂ) ^ r * coeffA r t * shapeParam t ^ (-(r : ℤ)) =
        corrT m (omega t) := by
    rw [Finset.mul_sum, corrT_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coeffA_eq_coeffB r t, hshape_zpow r]
    have h2pow : (2 : ℂ) ^ (-(2 * r : ℤ)) = ((4 : ℂ) ^ r)⁻¹ := by
      rw [zpow_neg, show (2 * r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]
    have hω_pow :
        (omega t)⁻¹ * (omega t ^ (2 * r + 1) * omega t ^ (-(2 * (r : ℤ)))) = 1 := by
      rw [pow_succ', zpow_neg, show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast]
      field_simp [hω0]
    have hI_fac : (-1 : ℂ) ^ r * ((Real.pi : ℂ) / I) ^ r * ((4 : ℂ) ^ r)⁻¹ =
        ((Real.pi : ℂ) * I / 4) ^ r := by
      rw [← mul_pow, ← inv_pow, ← mul_pow]
      congr 1; field_simp [Complex.I_ne_zero]; exact Complex.I_sq.symm
    rw [h2pow]
    calc
      (omega t)⁻¹ * ((-1 : ℂ) ^ r *
          (((4 : ℂ) ^ r)⁻¹ * omega t ^ (2 * r + 1) * coeffB r (omega t)) *
          (((Real.pi : ℂ) / I) ^ r * omega t ^ (-(2 * (r : ℤ)))))
          = (((-1 : ℂ) ^ r * ((Real.pi : ℂ) / I) ^ r * ((4 : ℂ) ^ r)⁻¹) *
              ((omega t)⁻¹ * (omega t ^ (2 * r + 1) * omega t ^ (-(2 * (r : ℤ)))))) *
              coeffB r (omega t) := by ring
      _ = ((Real.pi : ℂ) * I / 4) ^ r * coeffB r (omega t) := by rw [hω_pow, hI_fac, mul_one]
  have hrem_eq :
      (omega t)⁻¹ * (shapeParam t ^ (-(m : ℤ)) * hatRemainder26 m t) =
        omega t ^ (-(2 * (m : ℤ)) + 1) * hatRemainder28 m t := by
    rw [hatRemainder28_def, hshape_zpow m]
    have hω_exp :
        (omega t)⁻¹ * omega t ^ (-(2 * (m : ℤ))) =
          omega t ^ (-(2 * (m : ℤ)) + 1) * omega t ^ (-2 : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hω0, ← zpow_add₀ hω0]; congr 1; ring
    calc
      (omega t)⁻¹ * (((Real.pi : ℂ) / I) ^ m * omega t ^ (-(2 * (m : ℤ))) * hatRemainder26 m t)
          = ((Real.pi : ℂ) / I) ^ m * ((omega t)⁻¹ * omega t ^ (-(2 * (m : ℤ)))) *
              hatRemainder26 m t := by ring
      _ = _ := by rw [hω_exp]; ring
  have hmain :
      Complex.exp ((Real.pi : ℂ) * I * critS t / 4) /
          Complex.sqrt ((Real.pi : ℂ) * critS t) *
        (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) *
        ((∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * coeffA r t * shapeParam t ^ (-(r : ℤ))) +
          shapeParam t ^ (-(m : ℤ)) * hatRemainder26 m t) =
        (1 / Complex.sqrt (2 * I)) *
          ((Real.pi : ℂ) * (Real.exp (1 / 2) : ℝ) / omega t) ^ critS t *
          (corrT m (omega t) + omega t ^ (-(2 * (m : ℤ)) + 1) * hatRemainder28 m t) := by
    rw [sqrt_pi_mul_critS t, pi_mul_exp_half_div_omega_cpow_critS t]
    calc
      Complex.exp ((Real.pi : ℂ) * I * critS t / 4) / (Complex.sqrt (2 * I) * omega t) *
          (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2) *
          ((∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * coeffA r t * shapeParam t ^ (-(r : ℤ))) +
            shapeParam t ^ (-(m : ℤ)) * hatRemainder26 m t)
          = (1 / Complex.sqrt (2 * I)) *
              (Complex.exp ((Real.pi : ℂ) * I * critS t / 4) *
                (2 * (Real.pi : ℂ) * Real.exp 1 / critS t) ^ (critS t / 2)) *
              ((omega t)⁻¹ *
                (∑ r ∈ Finset.range m, (-1 : ℂ) ^ r * coeffA r t * shapeParam t ^ (-(r : ℤ))) +
                (omega t)⁻¹ * (shapeParam t ^ (-(m : ℤ)) * hatRemainder26 m t)) := by ring
      _ = _ := by rw [hcorr, hrem_eq]
  rw [hardyZ_eq_two_six hm t, hmain]

/-! ### 5. Non-singularity at cutoff jumps and large-`t` vanishing of `Im (omega t)` -/

/-- For all `t : ℝ`, `(omega t).re ≥ √(π * t / 2)`. -/
theorem sqrt_le_re_omega (t : ℝ) :
    Real.sqrt (Real.pi * t / 2) ≤ (omega t).re := by
  have hsq : (omega t).re ^ 2 - (omega t).im ^ 2 = Real.pi * t / 2 := by
    have hre := congrArg Complex.re (sq_omega_eq t)
    rw [pow_two, Complex.mul_re] at hre
    simpa [pow_two] using hre
  have hle : Real.pi * t / 2 ≤ (omega t).re ^ 2 := by linarith [sq_nonneg (omega t).im]
  calc
    Real.sqrt (Real.pi * t / 2) ≤ Real.sqrt ((omega t).re ^ 2) := Real.sqrt_le_sqrt hle
    _ = (omega t).re := Real.sqrt_sq (re_omega_pos t).le

/-- `(omega t).re → +∞` as `t → +∞`. -/
theorem tendsto_re_omega_atTop :
    Tendsto (fun t : ℝ ↦ (omega t).re) atTop atTop := by
  refine tendsto_atTop_mono sqrt_le_re_omega ?_
  have hlin : Tendsto (fun t : ℝ ↦ Real.pi * t / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by positivity : 0 < Real.pi / 2)).congr fun t ↦ by
      simp only [id_eq]; ring
  exact Real.tendsto_sqrt_atTop.comp hlin

/-- `2 * (omega t).re * (omega t).im = -(π / 4)` for all `t : ℝ`. -/
theorem two_mul_re_omega_mul_im_omega (t : ℝ) :
    2 * (omega t).re * (omega t).im = -(Real.pi / 4) := by
  have him := congrArg Complex.im (sq_omega_eq t)
  rw [pow_two, Complex.mul_im] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_sub]
    at him
  linarith

/-- `(omega t).im → 0` as `t → +∞`, showing why `csc (omega t)` and `cot (omega t)` grow near
cutoff transitions without ever hitting a real pole. -/
theorem tendsto_im_omega_atTop :
    Tendsto (fun t : ℝ ↦ (omega t).im) atTop (𝓝 0) := by
  have him_eq : (fun t : ℝ ↦ (omega t).im) = fun t : ℝ ↦ -(Real.pi / 8) / (omega t).re := by
    ext t
    have hre_pos : (omega t).re ≠ 0 := (re_omega_pos t).ne'
    have hprod := two_mul_re_omega_mul_im_omega t
    field_simp [hre_pos]
    linarith
  rw [him_eq]
  exact tendsto_const_nhds.div_atTop tendsto_re_omega_atTop

/-- At the Riemann--Siegel jump points `t = 2π k^2`, `cutOffN t = k`. -/
theorem cutOffN_two_pi_mul_sq (k : ℕ) :
    cutOffN (2 * Real.pi * (k : ℝ) ^ 2) = k := by
  have hdiv : 2 * Real.pi * (k : ℝ) ^ 2 / (2 * Real.pi) = (k : ℝ) ^ 2 := by
    field_simp [Real.pi_ne_zero]
  rw [cutOffN_def, hdiv, Real.sqrt_sq (Nat.cast_nonneg k), Nat.floor_natCast]

/-- Even at jump discontinuities `t = 2π k^2` (`k ≥ 1`) of `cutOffN` (where `cutOffN t` jumps
from `k - 1` on `[2π (k - 1)^2, 2π k^2)` to `k`), `Complex.sin (omega t)` never vanishes
because `(omega t).im < 0`. -/
theorem omega_cutOff_nonsingular {k : ℕ} (hk : 1 ≤ k) :
    (∀ t ∈ Set.Ico (2 * Real.pi * ((k : ℝ) - 1) ^ 2) (2 * Real.pi * (k : ℝ) ^ 2),
      cutOffN t = k - 1) ∧
      cutOffN (2 * Real.pi * (k : ℝ) ^ 2) = k ∧
      Complex.sin (omega (2 * Real.pi * (k : ℝ) ^ 2)) ≠ 0 ∧
      (omega (2 * Real.pi * (k : ℝ) ^ 2)).im < 0 := by
  refine ⟨fun t ht ↦ ?_, cutOffN_two_pi_mul_sq k, sin_omega_ne_zero _, im_omega_neg _⟩
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hlo : (((k - 1 : ℕ) : ℝ) ^ 2) ≤ t / (2 * Real.pi) := by
    rw [hcast, le_div_iff₀ (by positivity), mul_comm]
    exact ht.1
  have hhi : t / (2 * Real.pi) < (((k - 1 : ℕ) : ℝ) + 1) ^ 2 := by
    rw [hcast, sub_add_cancel, div_lt_iff₀ (by positivity), mul_comm]
    exact ht.2
  rw [cutOffN_def, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  exact ⟨Real.le_sqrt_of_sq_le hlo, (Real.sqrt_lt' (by positivity)).mpr hhi⟩

end Papers.arxiv_2203_07863

end
