module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.Defs

import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Compiled-TeX Statement Discrepancies, Counterexamples, and Sharp Repairs

Formal counterexamples on genuine mathematical carriers satisfying the standing and local
assumptions of R. B. Paris, *On the $\nu$-zeros of the Bessel functions of purely imaginary order*
(`arXiv:2204.09306v1`), together with the sharp repaired statements, covering the four verified
discrepancies in the compiled preprint (`main.tex`, lines 1–388):

1. **Missing denominator factor `i` in `G_{i\nu}(x)` (, line 89)**: the literal
   formula `besselGImagLiteral` has zero real part for all `x ≥ 0`, has nonzero imaginary part at
   some `x > 0` for `ν = 1` (so it is not real-valued), and is repaired by restoring the factor
   `i` in the denominator (`besselGImag`).
2. **Wrong sign on `\nu \log (x / 2)` in `\Phi` (, line 142)**: the literal
   expanded formula `phaseFnLiteral` differs from `phaseFn` by `2 * ν * Real.log (x / 2)` for
   `ν ≠ 0` and `x > 0` (so at `(ν, x) = (1, 4)` they differ by `2 * Real.log 2 > 0`), agreeing iff
   `ν = 0 ∨ x = 2`.
3. **Swapped numerator terms in `b_1` (line 199)**: the literal formula `asympSubCoeffB1Literal`
   with numerator `A_0 - A_1 b_0 - b_0^2 / 2` differs from `asympSubCoeffB1` on the Section 2
   Bessel asymptotic coefficients at `x = 1`, `n = 1` (`m = mPlus 1`), whereas `asympSubCoeffB1`
   matches the scaled coefficient `B_1` in  (line 211).
4. **Swapped indices in `\hat{a}_k` (line 263)**: the literal sum `hatBesselAsympCoeffLiteral`
   with summand `\gamma_k C_{r-k}(-\chi)` differs from `besselAsympCoeff k (-chi)` at `k = 2`,
   `\chi = 1 / 4` (corresponding to `x = 1`) by `-1 / 48`.

## Main declarations

* `Papers.arxiv_2204_09306.besselGImagLiteral_re_eq_zero`,
  `Papers.arxiv_2204_09306.exists_pos_besselGImagLiteral_im_ne_zero`,
  `Papers.arxiv_2204_09306.besselGImag_repaired_real`: pure-imaginary property, positive-`x`
  non-real counterexample at `ν = 1`, and repaired real identity for `G_{i\nu}(x)`.
* `Papers.arxiv_2204_09306.phaseFnLiteral_sub_phaseFn`,
  `Papers.arxiv_2204_09306.phaseFnLiteral_one_four_sub_phaseFn`,
  `Papers.arxiv_2204_09306.phaseFnLiteral_one_four_ne_phaseFn`,
  `Papers.arxiv_2204_09306.phaseFnLiteral_eq_phaseFn_iff`,
  `Papers.arxiv_2204_09306.phaseFn_repaired`: sign discrepancy difference, `(1, 4)`
  counterexample, equality characterization, and repaired logarithmic expansion of `\Phi(\nu, x)`.
* `Papers.arxiv_2204_09306.asympSubCoeffB1Literal_sub_asympSubCoeffB1`,
  `Papers.arxiv_2204_09306.asympSubCoeffB1Literal_bessel_one_ne`,
  `Papers.arxiv_2204_09306.asympSubCoeffB1_eq_repaired`: exact discrepancy formula, Section 2
  counterexample at `x = 1` and `m = mPlus 1`, and repaired `b_1 / \xi^3 = B_1 / m^3` bridge.
* `Papers.arxiv_2204_09306.hatBesselAsympCoeffLiteral_two_sub`,
  `Papers.arxiv_2204_09306.hatBesselAsympCoeffLiteral_two_ne`,
  `Papers.arxiv_2204_09306.hatBesselAsympCoeff_repaired`: `k = 2`, `\chi = 1 / 4` counterexample
  and repaired Cauchy-product decomposition for `\hat{a}_k`.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 1 (, line 89): `besselGImagLiteral_re_eq_zero`,
    `exists_pos_besselGImagLiteral_im_ne_zero`, `besselGImag_repaired_real`.
  - Section 2 (, line 142): `phaseFnLiteral_sub_phaseFn`,
    `phaseFnLiteral_one_four_sub_phaseFn`, `phaseFnLiteral_one_four_ne_phaseFn`,
    `phaseFnLiteral_eq_phaseFn_iff`, `phaseFn_repaired`.
  - Section 2.1 (line 199 and , line 211):
    `asympSubCoeffB1Literal_sub_asympSubCoeffB1`, `asympSubCoeffB1Literal_bessel_one_ne`,
    `asympSubCoeffB1_eq_repaired`.
  - Section 3 (, line 258, and unnumbered `\hat{a}_k` display, line 263):
    `hatBesselAsympCoeffLiteral_two_sub`, `hatBesselAsympCoeffLiteral_two_ne`,
    `hatBesselAsympCoeff_repaired`.

## Formalization Notes

Four statement discrepancies in `arXiv:2204.09306v1` are witnessed and repaired in this module:

1.  (line 89): `G_{i\nu}(x)` omits `i` in the denominator (`besselGImagLiteral`),
   rendering it purely imaginary rather than real for `x ≥ 0` and `ν ≠ 0`.
2.  (line 142): `\Phi` prints `+\nu \log(\frac{1}{2}x)` instead of
   `-\nu \log(\frac{1}{2}x)` (`phaseFnLiteral`).
3. Line 199: `b_1` swaps `A_0 b_0` and `-A_1` in the numerator, printing
   `(A_0 - A_1 b_0 - \frac{1}{2}b_0^2)/(1 + \log\lambda\xi)` (`asympSubCoeffB1Literal`) instead
   of `(A_0 b_0 - A_1 - \frac{1}{2}b_0^2)/(1 + \log\lambda\xi)` (`asympSubCoeffB1`).
4. Line 263: `\hat{a}_k` prints `\gamma_k C_{r-k}(-\chi)` instead of `\gamma_r C_{k-r}(-\chi)`
   (`hatBesselAsympCoeffLiteral`).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Erratum 1: Missing factor `i` in `G_{iν}(x)` -/

/-- For every `ν : ℝ` and `0 ≤ x`, the literal formula `besselGImagLiteral ν x` (without the
denominator factor `i`) has zero real part. -/
theorem besselGImagLiteral_re_eq_zero {ν x : ℝ} (hx : 0 ≤ x) :
    (besselGImagLiteral ν x).re = 0 := by
  rw [besselGImagLiteral_eq_I_mul ν hx, Complex.I_mul, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma besselJ_I_of_pos_exp (t : ℝ) :
    Complex.besselJ Complex.I ((2 * Real.exp t : ℝ) : ℂ) =
      Complex.exp ((t : ℂ) * Complex.I) *
        Complex.regularizedHGFun 0 {Complex.I + 1} (-((Real.exp t : ℝ) : ℂ) ^ 2) := by
  have hhalf : ((2 * Real.exp t : ℝ) : ℂ) / 2 = ((Real.exp t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.besselJ_def]
  dsimp only
  rw [hhalf, TauCeti.ofReal_exp_cpow]

/-- For `ν = 1` (satisfying `ν ≠ 0`), there exists `x > 0` at which `besselGImagLiteral 1 x` has
nonzero imaginary part and hence is not real. -/
theorem exists_pos_besselGImagLiteral_im_ne_zero :
    ∃ x > (0 : ℝ),
      (besselGImagLiteral 1 x).im ≠ 0 ∧ (∀ r : ℝ, besselGImagLiteral 1 x ≠ (r : ℂ)) := by
  let f : ℂ → ℂ := Complex.regularizedHGFun 0 {Complex.I + 1}
  let c : ℂ := f 0
  have hc_eq : c = (Complex.Gamma (Complex.I + 1))⁻¹ := by
    simp [c, f]
  have hgam_ne : Complex.Gamma (Complex.I + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hc_ne : c ≠ 0 := by
    rw [hc_eq]
    exact inv_ne_zero hgam_ne
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hcont : ContinuousAt f 0 := (Complex.analyticAt_regularizedHGFun_zero 0).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont (‖c‖ / 4) (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ (Real.exp (-(2 * Real.pi * (n : ℝ)))) ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -(2 * Real.pi * (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    simpa [zero_pow two_ne_zero] using (Real.tendsto_exp_atBot.comp hmul).pow 2
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  let t1 : ℝ := -(2 * Real.pi * (n : ℝ))
  let t2 : ℝ := -(2 * Real.pi * (n : ℝ) + Real.pi / 2)
  let x1 : ℝ := 2 * Real.exp t1
  let x2 : ℝ := 2 * Real.exp t2
  have hx1_pos : 0 < x1 := by positivity
  have hx2_pos : 0 < x2 := by positivity
  have hdist_exp (t : ℝ) : dist (-((Real.exp t : ℝ) : ℂ) ^ 2) 0 = (Real.exp t) ^ 2 := by
    rw [dist_zero_right, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos t).le]
  have hw1_dist : dist (-((Real.exp t1 : ℝ) : ℂ) ^ 2) 0 < δ := by
    rw [hdist_exp]
    exact hn
  have ht2_le : Real.exp t2 ≤ Real.exp t1 := by
    refine Real.exp_le_exp.mpr ?_
    dsimp [t1, t2]
    linarith [Real.pi_pos]
  have hw2_dist : dist (-((Real.exp t2 : ℝ) : ℂ) ^ 2) 0 < δ := by
    rw [hdist_exp]
    have hsq : (Real.exp t2) ^ 2 ≤ (Real.exp t1) ^ 2 := by gcongr
    exact hsq.trans_lt hn
  have hf1 : ‖f (-((Real.exp t1 : ℝ) : ℂ) ^ 2) - c‖ < ‖c‖ / 4 := by
    rw [← dist_eq_norm]
    exact hδ hw1_dist
  have hf2 : ‖f (-((Real.exp t2 : ℝ) : ℂ) ^ 2) - c‖ < ‖c‖ / 4 := by
    rw [← dist_eq_norm]
    exact hδ hw2_dist
  have hexp1 : Complex.exp ((t1 : ℂ) * Complex.I) = 1 := by
    have ht1c : (t1 : ℂ) * Complex.I = -((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      dsimp [t1]
      push_cast
      ring
    rw [ht1c, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  have hexp2 : Complex.exp ((t2 : ℂ) * Complex.I) = -Complex.I := by
    have ht2c : (t2 : ℂ) * Complex.I =
        -((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + (-(Real.pi / 2 : ℂ) * Complex.I) := by
      dsimp [t2]
      push_cast
      ring
    rw [ht2c, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one,
      one_mul, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hb1 : Complex.besselJ (Complex.I * (1 : ℝ)) (x1 : ℂ) =
      f (-((Real.exp t1 : ℝ) : ℂ) ^ 2) := by
    rw [Complex.ofReal_one, mul_one]
    change Complex.besselJ Complex.I ((2 * Real.exp t1 : ℝ) : ℂ) = _
    rw [besselJ_I_of_pos_exp, hexp1, one_mul]
  have hb2 : Complex.besselJ (Complex.I * (1 : ℝ)) (x2 : ℂ) =
      -Complex.I * f (-((Real.exp t2 : ℝ) : ℂ) ^ 2) := by
    rw [Complex.ofReal_one, mul_one]
    change Complex.besselJ Complex.I ((2 * Real.exp t2 : ℝ) : ℂ) = _
    rw [besselJ_I_of_pos_exp, hexp2]
  have him_ne : (Complex.besselJ (Complex.I * (1 : ℝ)) (x1 : ℂ)).im ≠ 0 ∨
      (Complex.besselJ (Complex.I * (1 : ℝ)) (x2 : ℂ)).im ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    have hre1 : |(f (-((Real.exp t1 : ℝ) : ℂ) ^ 2) - c).im| < ‖c‖ / 4 :=
      (Complex.abs_im_le_norm _).trans_lt hf1
    have him1 : (f (-((Real.exp t1 : ℝ) : ℂ) ^ 2)).im = 0 := by
      rw [← hb1]
      exact hboth.1
    have hcim : |c.im| < ‖c‖ / 4 := by
      have hsub : (f (-((Real.exp t1 : ℝ) : ℂ) ^ 2) - c).im = -c.im := by
        rw [Complex.sub_im, him1, zero_sub]
      rwa [hsub, abs_neg] at hre1
    have hre2 : |(f (-((Real.exp t2 : ℝ) : ℂ) ^ 2) - c).re| < ‖c‖ / 4 :=
      (Complex.abs_re_le_norm _).trans_lt hf2
    have him2 : (f (-((Real.exp t2 : ℝ) : ℂ) ^ 2)).re = 0 := by
      have h2 : (-Complex.I * f (-((Real.exp t2 : ℝ) : ℂ) ^ 2)).im = 0 := by
        rw [← hb2]
        exact hboth.2
      rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h2
      linarith
    have hcre : |c.re| < ‖c‖ / 4 := by
      have hsub : (f (-((Real.exp t2 : ℝ) : ℂ) ^ 2) - c).re = -c.re := by
        rw [Complex.sub_re, him2, zero_sub]
      rwa [hsub, abs_neg] at hre2
    have hle : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
    linarith
  have hsinh_pos : 0 < Real.sinh (Real.pi * 1 / 2) := by
    rw [Real.sinh_eq]
    have hexp_lt : Real.exp (-(Real.pi * 1 / 2)) < Real.exp (Real.pi * 1 / 2) :=
      Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
    linarith
  have hbranch : ∀ x > (0 : ℝ), (Complex.besselJ (Complex.I * (1 : ℝ)) (x : ℂ)).im ≠ 0 →
      (besselGImagLiteral 1 x).im ≠ 0 ∧ (∀ r : ℝ, besselGImagLiteral 1 x ≠ (r : ℂ)) := by
    intro x hx him
    have hIm : (besselGImagLiteral 1 x).im =
        (Complex.besselJ (Complex.I * (1 : ℝ)) (x : ℂ)).im / Real.sinh (Real.pi * 1 / 2) := by
      rw [besselGImagLiteral_eq_I_mul 1 hx.le, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
        besselGImag_eq_im_div 1 hx.le]
    have hne : (besselGImagLiteral 1 x).im ≠ 0 := by
      rw [hIm]
      exact div_ne_zero him hsinh_pos.ne'
    refine ⟨hne, fun r hr ↦ hne ?_⟩
    rw [hr, Complex.ofReal_im]
  rcases him_ne with h1 | h2
  · exact ⟨x1, hx1_pos, hbranch x1 hx1_pos h1⟩
  · exact ⟨x2, hx2_pos, hbranch x2 hx2_pos h2⟩

/-- Repaired identity for `G_{iν}(x)`: restoring the factor `i` in the denominator yields the real
function `(besselGImag ν x : ℂ)` for all `ν ≠ 0` and `0 ≤ x`. -/
theorem besselGImag_repaired_real {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 ≤ x) :
    (1 / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (ν : ℂ) / 2))) * besselGNum (ν : ℂ) x =
      (besselGImag ν x : ℂ) :=
  (ofReal_besselGImag hν hx).symm

/-! ### Erratum 2: Wrong sign on `ν log (x / 2)` in `Φ(ν, x)` -/

/-- Exact discrepancy between the literal expanded phase expression `phaseFnLiteral` and the phase
function `phaseFn` for `ν ≠ 0` and `0 < x`. -/
theorem phaseFnLiteral_sub_phaseFn {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 < x) :
    phaseFnLiteral ν x - phaseFn ν x = 2 * ν * Real.log (x / 2) := by
  rw [phaseFnLiteral_def, phaseFn_def, phaseParam_def]
  have hx2 : 0 < x / 2 := half_pos hx
  have hrew : 2 / (Real.exp 1 * x) * ν = ν / (Real.exp 1 * (x / 2)) := by
    field_simp [hx.ne', (Real.exp_pos 1).ne']
  rw [hrew, Real.log_div hν (mul_pos (Real.exp_pos 1) hx2).ne',
    Real.log_mul (Real.exp_pos 1).ne' hx2.ne', Real.log_exp]
  ring

/-- Explicit difference `phaseFnLiteral 1 4 - phaseFn 1 4 = 2 * Real.log 2` at `(ν, x) = (1, 4)`. -/
theorem phaseFnLiteral_one_four_sub_phaseFn :
    phaseFnLiteral 1 4 - phaseFn 1 4 = 2 * Real.log 2 := by
  have hsub := phaseFnLiteral_sub_phaseFn (ν := 1) (x := 4) one_ne_zero (by norm_num)
  norm_num at hsub
  exact hsub

/-- Counterexample at `ν = 1 > 0` and `x = 4 > 0`: `phaseFnLiteral 1 4 ≠ phaseFn 1 4`. -/
theorem phaseFnLiteral_one_four_ne_phaseFn : phaseFnLiteral 1 4 ≠ phaseFn 1 4 := by
  have hpos : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos one_lt_two)
  intro heq
  have hzero : phaseFnLiteral 1 4 - phaseFn 1 4 = 0 := sub_eq_zero.mpr heq
  rw [phaseFnLiteral_one_four_sub_phaseFn] at hzero
  exact hpos.ne' hzero

/-- Sharp characterization of when `phaseFnLiteral` coincides with `phaseFn` for `0 < x`. -/
theorem phaseFnLiteral_eq_phaseFn_iff {ν x : ℝ} (hx : 0 < x) :
    phaseFnLiteral ν x = phaseFn ν x ↔ ν = 0 ∨ x = 2 := by
  by_cases hν : ν = 0
  · subst hν
    simp [phaseFnLiteral_def, phaseFn_def]
  · constructor
    · intro heq
      right
      have hdiff : 2 * ν * Real.log (x / 2) = 0 := by
        rw [← phaseFnLiteral_sub_phaseFn hν hx, sub_eq_zero.mpr heq]
      have hlog : Real.log (x / 2) = 0 := by
        rcases mul_eq_zero.mp hdiff with h2ν | hlog
        · exact absurd h2ν (mul_ne_zero two_ne_zero hν)
        · exact hlog
      have hx2_pos : 0 < x / 2 := half_pos hx
      have hx2_eq : x / 2 = 1 := by
        rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
        · exact absurd h0 hx2_pos.ne'
        · exact h1
        · linarith
      linarith
    · rintro (rfl | rfl)
      · exact absurd rfl hν
      · have hdiff := phaseFnLiteral_sub_phaseFn hν hx
        norm_num at hdiff
        exact sub_eq_zero.mp hdiff

/-- Repaired logarithmic expansion `Φ(ν, x) = ν log ν - ν - ν log (x / 2) + π / 4` for `0 < ν`
and `0 < x`. -/
theorem phaseFn_repaired {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    phaseFn ν x = ν * Real.log ν - ν - ν * Real.log (x / 2) + Real.pi / 4 :=
  phaseFn_eq_sub hν hx

/-! ### Erratum 3: Swapped numerator terms in `b_1` -/

/-- Exact discrepancy formula between the literal expression `asympSubCoeffB1Literal` and the
repaired recursive coefficient `asympSubCoeffB1`. -/
theorem asympSubCoeffB1Literal_sub_asympSubCoeffB1 (A0 A1 x m : ℝ) :
    asympSubCoeffB1Literal A0 A1 x m - asympSubCoeffB1 A0 A1 x m =
      (A0 + A1) * (1 - asympSubCoeffB0 A0 x m) /
        (1 + Real.log (phaseParam x * asympBaseXi x m)) := by
  rw [asympSubCoeffB1Literal_def, asympSubCoeffB1_def]
  ring

private lemma besselAsympCoeff_three_quarter :
    besselAsympCoeff 3 (1 / 4 : ℝ) = 2341 / 12960 := by
  rw [besselAsympCoeff_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.reduceSub, stirlingInvCoeff_zero, stirlingInvCoeff_one, stirlingInvCoeff_two,
    stirlingInvCoeff_three, hypergeomAsympCoeff_zero, hypergeomAsympCoeff_one,
    hypergeomAsympCoeff_two, hypergeomAsympCoeff_three]
  norm_num

/-- Counterexample on the Section 2 Bessel asymptotic coefficients at `x = 1 > 0` and
`m = mPlus 1 > 0` (`n = 1 ≥ 1`, `u = x^2 / 4 = 1 / 4`): `asympSubCoeffB1Literal` differs from
`asympSubCoeffB1`. -/
theorem asympSubCoeffB1Literal_bessel_one_ne :
    asympSubCoeffB1Literal (tanInvCoeffA0 (fun k ↦ besselAsympCoeff k (1 / 4)))
        (tanInvCoeffA1 (fun k ↦ besselAsympCoeff k (1 / 4))) 1 (mPlus 1) ≠
      asympSubCoeffB1 (tanInvCoeffA0 (fun k ↦ besselAsympCoeff k (1 / 4)))
        (tanInvCoeffA1 (fun k ↦ besselAsympCoeff k (1 / 4))) 1 (mPlus 1) := by
  set a : ℕ → ℝ := fun k ↦ besselAsympCoeff k (1 / 4)
  set A0 : ℝ := tanInvCoeffA0 a
  set A1 : ℝ := tanInvCoeffA1 a
  have ha1 : a 1 = 1 / 6 := by
    dsimp [a]
    rw [besselAsympCoeff_one_eq]
    norm_num
  have ha2 : a 2 = -17 / 72 := by
    dsimp [a]
    rw [besselAsympCoeff_two_eq]
    norm_num
  have ha3 : a 3 = 2341 / 12960 := besselAsympCoeff_three_quarter
  have hA0 : A0 = 1 / 6 := by
    rw [show A0 = tanInvCoeffA0 a from rfl, tanInvCoeffA0_def, ha1]
  have hA1 : A1 = -319 / 1440 := by
    rw [show A1 = tanInvCoeffA1 a from rfl, tanInvCoeffA1_def, ha1, ha2, ha3]
    norm_num
  have hsum : A0 + A1 ≠ 0 := by
    rw [hA0, hA1]
    norm_num
  have hx : (0 : ℝ) < 1 := one_pos
  have hm : 0 < mPlus 1 := mPlus_pos 1
  have hden_pos : 0 < 1 + Real.log (phaseParam 1 * asympBaseXi 1 (mPlus 1)) :=
    one_add_log_phaseParam_mul_asympBaseXi_pos hx hm
  have hb0_neg : asympSubCoeffB0 A0 1 (mPlus 1) < 0 := by
    rw [asympSubCoeffB0_def, hA0]
    exact div_neg_of_neg_of_pos (by norm_num) hden_pos
  have h1mb0_ne : 1 - asympSubCoeffB0 A0 1 (mPlus 1) ≠ 0 := by linarith
  intro heq
  have hdiff : asympSubCoeffB1Literal A0 A1 1 (mPlus 1) - asympSubCoeffB1 A0 A1 1 (mPlus 1) = 0 :=
    sub_eq_zero.mpr heq
  rw [asympSubCoeffB1Literal_sub_asympSubCoeffB1] at hdiff
  exact div_ne_zero (mul_ne_zero hsum h1mb0_ne) hden_pos.ne' hdiff

/-- Repaired scaling relation `b_1 / ξ^3 = B_1 / m^3` for `0 < x` and `0 < m`, matching `B_1`
in the `m`-expansion. -/
theorem asympSubCoeffB1_eq_repaired (A0 A1 : ℝ) {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    asympSubCoeffB1 A0 A1 x m / asympBaseXi x m ^ 3 = asympCoeffB1 A0 A1 x m / m ^ 3 :=
  asympSubCoeffB1_div_asympBaseXi_pow_three_eq A0 A1 hx hm

/-! ### Erratum 4: Swapped indices in `\hat{a}_k` -/

/-- Exact discrepancy
`hatBesselAsympCoeffLiteral 2 (1 / 4) - besselAsympCoeff 2 (-(1 / 4)) = -(1 / 48)` at `k = 2` and
`χ = 1 / 4` (corresponding to `x = 1 > 0`). -/
theorem hatBesselAsympCoeffLiteral_two_sub :
    hatBesselAsympCoeffLiteral 2 (1 / 4) - besselAsympCoeff 2 (-(1 / 4)) = -(1 / 48) := by
  rw [hatBesselAsympCoeffLiteral_def, besselAsympCoeff_two_eq]
  have hsum : ∑ r ∈ Finset.Icc 1 2,
      stirlingInvCoeff 2 * (if 2 ≤ r then hypergeomAsympCoeff (r - 2) (-(1 / 4)) else 0) =
      1 / 288 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp
  rw [hsum]
  simp only [hypergeomAsympCoeff_two]
  norm_num

/-- Counterexample at `k = 2` and `χ = 1 / 4` (`x = 1 > 0`):
`hatBesselAsympCoeffLiteral 2 (1 / 4)` differs from `besselAsympCoeff 2 (-(1 / 4))`. -/
theorem hatBesselAsympCoeffLiteral_two_ne :
    hatBesselAsympCoeffLiteral 2 (1 / 4) ≠ besselAsympCoeff 2 (-(1 / 4)) := by
  intro heq
  have hzero : hatBesselAsympCoeffLiteral 2 (1 / 4) - besselAsympCoeff 2 (-(1 / 4)) = 0 :=
    sub_eq_zero.mpr heq
  rw [hatBesselAsympCoeffLiteral_two_sub] at hzero
  norm_num at hzero

/-- Repaired general formula for `\hat{a}_k = a_k(-\chi)` with summand `γ_r C_{k-r}(-χ)`. -/
theorem hatBesselAsympCoeff_repaired (k : ℕ) (chi : ℝ) :
    besselAsympCoeff k (-chi) =
      hypergeomAsympCoeff k (-chi) +
        ∑ r ∈ Finset.Icc 1 k, stirlingInvCoeff r * hypergeomAsympCoeff (k - r) (-chi) :=
  besselAsympCoeff_eq_add_sum_Icc k (-chi)

end Papers.arxiv_2204_09306

end
