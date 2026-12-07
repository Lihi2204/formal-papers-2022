module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v4),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00707.SphericalBesselY
public import Papers.arxiv_2207_00707.SphericalBesselJ
public import Papers.arxiv_2207_00707.ModifiedSphericalBesselI
public import Papers.arxiv_2207_00707.ModifiedSphericalBesselK

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compiled Source Discrepancy Counterexamples and Repaired Statements

Formal verification of statement discrepancies identified in compiled `arXiv:2207.00707v4`
(`GeneralizedLambertWAndDottie3.tex`):

1. **Table 3, row `n = 3` (L760)**: the `sin x` Laurent coefficient in the expansion of `j_3(x)`
   is printed as `-15 / x^4 + 6 / x^2` instead of `15 / x^4 - 6 / x^2`.
2. **Table 5, row `n = 3` (L1038)**: the `cosh x` Laurent coefficient in the expansion of `i_3(x)`
   is printed as `-15 / x^3 + 1 / x` instead of `15 / x^3 + 1 / x`.
3. **Equation (17) (, L1172)**: the recurrence for the rational
   factors `q_n(x)` multiplying `e^{-x}` in `k_n(x)` is printed as
   `q_n(x) = q_{n-1}(x) + ((2n - 1) / x) q_{n-2}(x)` instead of
   `q_n(x) = q_{n-2}(x) + ((2n - 1) / x) q_{n-1}(x)`.
4. **Equations (19)–(21) and displays at L1267–1288**: the correspondence between `inverse_b(k_0)`
   and Lambert `W_0, W_{-1}` writes `1 / W_b(x)` (and domain `-1/e ≤ x < 0`) instead of
   `W_b(1 / x)` (and domain `x ≤ -e`).
5. **Section 2, bullet 5 (L395–396)**: the large-`|x|` asymptotic for `y_n(x)` prints
   `(cos x) / (-x)^{n+1}` for even `n` and `(sin x) / (-x)^n` for odd `n` instead of the
   `O(1 / x)` leading terms `(-1)^{m+1} cos x / x` (`n = 2m`) and `(-1)^{m+1} sin x / x`
   (`n = 2m + 1`).
6. **Section 2 cylindrical Bessel relation (L324–329)**: the display prints
   `y_n(x) = √(π / (2x)) J_{n + 1/2}(x)` while the accompanying prose describes it as the
   cylindrical Bessel function of the second kind (`Y_{n + 1/2}`, not `J_{n + 1/2}`).

## Main declarations

* `erratum_table3_j3_counterexample`, `erratum_table3_j3_repaired`.
* `erratum_table5_i3_counterexample`, `erratum_table5_i3_repaired`.
* `erratum_eq17_recurrence_counterexample`, `erratum_eq17_recurrence_repaired`.
* `erratum_eq19_lambertW_counterexample`, `erratum_eq20_lambertW_counterexample`,
  `erratum_eq19_to_21_repaired`.
* `erratum_sec2_yn_asymptotic_even_counterexample`,
  `erratum_sec2_yn_asymptotic_odd_counterexample`, `erratum_sec2_yn_asymptotic_repaired`.
* `erratum_sec2_cylindrical_bessel_symbol_counterexample`,
  `erratum_sec2_cylindrical_bessel_symbol_repaired`.

## Source correspondence

* `GeneralizedLambertWAndDottie3.tex` (`arXiv:2207.00707v4`):
  - Table 3, row `n = 3` (L760): `erratum_table3_j3_*`.
  - Table 5, row `n = 3` (L1038): `erratum_table5_i3_*`.
  - Equation (17) (, L1172): `erratum_eq17_recurrence_*`.
  - Equations (19)–(21) and L1279–1288: `erratum_eq19_*`, `erratum_eq20_*`.
  - Section 2, bullet 5 (L395–396): `erratum_sec2_yn_asymptotic_*`.
  - Section 2, cylindrical Bessel identity (L324–329): `erratum_sec2_cylindrical_bessel_symbol_*`.

See `Papers/arxiv_2207_00707/README.md` (`## Formalization Notes`) for the mathematical discussion.
-/

public section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2207_00707

/-! ### Erratum 1: Sign of `15 / x^4 - 6 / x^2` in Table 3 (`n = 3`, L760) -/

/-- **Counterexample to printed Table 3, row `n = 3` (L760)**: at `x = 1`, the printed formula
`(-15 / x^4 + 6 / x^2) sin x + (-15 / x^3 + 1 / x) cos x` evaluates to `-9 sin 1 - 14 cos 1`,
whereas `j_3(1) = 9 sin 1 - 14 cos 1` from the recurrence and Rayleigh formula. -/
theorem erratum_table3_j3_counterexample :
    (-15 / (1 : ℝ) ^ 4 + 6 / (1 : ℝ) ^ 2) * Real.sin 1 +
        (-15 / (1 : ℝ) ^ 3 + 1 / (1 : ℝ)) * Real.cos 1 ≠
      Real.sphericalBesselJ 3 1 := by
  rw [sphericalBesselJ_three_closed_form one_ne_zero]
  norm_num
  have hsin : 0 < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (zero_lt_one : (0 : ℝ) < 1)
    linarith
  linarith

/-- **Repaired Table 3, row `n = 3`**: for every `x ≠ 0`,
`j_3(x) = (15 / x^4 - 6 / x^2) sin x + (-15 / x^3 + 1 / x) cos x`. -/
theorem erratum_table3_j3_repaired {x : ℝ} (hx : x ≠ 0) :
    Real.sphericalBesselJ 3 x =
      (15 / x ^ 4 - 6 / x ^ 2) * Real.sin x + (-15 / x ^ 3 + 1 / x) * Real.cos x :=
  sphericalBesselJ_three_closed_form hx

/-! ### Erratum 2: Sign of `15 / x^3` in Table 5 (`n = 3`, L1038) -/

/-- **Counterexample to printed Table 5, row `n = 3` (L1038)**: at `x = 1`, the printed formula
`(-15 / x^4 - 6 / x^2) sinh x + (-15 / x^3 + 1 / x) cosh x` evaluates to `-21 sinh 1 - 14 cosh 1`,
whereas `i_3(1) = -21 sinh 1 + 16 cosh 1` from the recurrence and Rayleigh formula. -/
theorem erratum_table5_i3_counterexample :
    (-15 / (1 : ℝ) ^ 4 - 6 / (1 : ℝ) ^ 2) * Real.sinh 1 +
        (-15 / (1 : ℝ) ^ 3 + 1 / (1 : ℝ)) * Real.cosh 1 ≠
      modifiedSphericalBesselI 3 1 := by
  rw [modifiedSphericalBesselI_three_eq one_ne_zero]
  norm_num
  have hcosh : 0 < Real.cosh 1 := Real.cosh_pos 1
  linarith

/-- **Repaired Table 5, row `n = 3`**: for every `x ≠ 0`,
`i_3(x) = (-15 / x^4 - 6 / x^2) sinh x + (15 / x^3 + 1 / x) cosh x`. -/
theorem erratum_table5_i3_repaired {x : ℝ} (hx : x ≠ 0) :
    modifiedSphericalBesselI 3 x =
      (-15 / x ^ 4 - 6 / x ^ 2) * Real.sinh x + (15 / x ^ 3 + 1 / x) * Real.cosh x :=
  modifiedSphericalBesselI_three_eq hx

/-! ### Erratum 3: Recurrence index swap in Equation (17) (L1172) -/

/-- **Counterexample to printed Equation (17) (, L1172)**:
at `n = 2` and `x = 1`, the printed formula `q_1(x) + ((2*2 - 1)/x) * q_0(x)` evaluates to `5`,
disagreeing with `q_2(1) = 7` from Table 6 and Rayleigh's formula. -/
theorem erratum_eq17_recurrence_counterexample :
    evalLaurentReal (modifiedSphericalBesselKPoly 1) 1 +
        ((2 * (2 : ℕ) - 1 : ℕ) : ℝ) / 1 *
          evalLaurentReal (modifiedSphericalBesselKPoly 0) 1 ≠
      evalLaurentReal (modifiedSphericalBesselKPoly 2) 1 := by
  have h0 : evalLaurentReal (modifiedSphericalBesselKPoly 0) 1 = 1 := by
    rw [modifiedSphericalBesselKPoly_zero, evalLaurentReal_T]
    norm_num
  have h1 : evalLaurentReal (modifiedSphericalBesselKPoly 1) 1 = 2 := by
    rw [modifiedSphericalBesselKPoly_one, evalLaurentReal_add, evalLaurentReal_T,
      evalLaurentReal_T]
    norm_num
  have h2 : evalLaurentReal (modifiedSphericalBesselKPoly 2) 1 = 7 := by
    rw [modifiedSphericalBesselKPoly_add_two 0, evalLaurentReal_add, evalLaurentReal_C_mul,
      evalLaurentReal_T_neg_one_mul _ one_ne_zero, h0, h1]
    norm_num
  rw [h0, h1, h2]
  norm_num

/-- **Repaired Equation (17)**: for every `m : ℕ` (representing `n = m + 2 ≥ 2`) and `x ≠ 0`,
`q_{m+2}(x) = q_m(x) + ((2(m+2) - 1) / x) q_{m+1}(x)`. -/
theorem erratum_eq17_recurrence_repaired (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (modifiedSphericalBesselKPoly (m + 2)) x =
      evalLaurentReal (modifiedSphericalBesselKPoly m) x +
        ((2 * (m + 2 : ℕ) - 1 : ℕ) : ℝ) / x *
          evalLaurentReal (modifiedSphericalBesselKPoly (m + 1)) x := by
  rw [modifiedSphericalBesselKPoly_add_two m, evalLaurentReal_add, evalLaurentReal_C_mul,
    evalLaurentReal_T_neg_one_mul _ hx]
  have hnat : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  rw [hnat]
  push_cast
  ring

/-! ### Erratum 4: Reciprocal placement in Equations (19)–(21) and L1279–1288 -/

/-- **Counterexample to printed Equation (19) (, L1268)**: at `y = e > 0`,
the printed right-hand side `(Real.lambertW y)⁻¹ = 1` does not satisfy `k_0(x) = e` (since
`k_0(1) = e⁻¹ ≠ e`), and differs from `branchInverse (modifiedSphericalBesselK 0) (Ioi 0) e`. -/
theorem erratum_eq19_lambertW_counterexample :
    modifiedSphericalBesselK 0 ((Real.lambertW (Real.exp 1))⁻¹) ≠ Real.exp 1 ∧
      branchInverse (modifiedSphericalBesselK 0) (Ioi 0) (Real.exp 1) ≠
        (Real.lambertW (Real.exp 1))⁻¹ := by
  have hW1 : Real.lambertW (Real.exp 1) = 1 := Real.lambertW_exp_one
  rw [hW1, inv_one, modifiedSphericalBesselK_zero_eq, div_one, one_mul,
    branchInverse_k0_Ioi_eq_lambertW (Real.exp_pos 1), ← Real.exp_neg 1]
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨hlt.ne, ?_⟩
  have hW_lt : Real.lambertW (Real.exp (-1)) < Real.lambertW (Real.exp 1) :=
    Real.lambertW_strictMonoOn
      (neg_le_self (Real.exp_pos (-1)).le)
      ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos 1).le)
      hlt
  rw [hW1] at hW_lt
  exact hW_lt.ne

/-- **Counterexample to printed Equation (20) (, L1269)**: at
`y = -e⁻¹ ∈ [-e⁻¹, 0)`, the printed right-hand side `(Real.lambertW (-e⁻¹))⁻¹ = -1` solves
`k_0(-1) = -e ≠ -e⁻¹`, showing that branch `0` of `k_0⁻¹` is defined on `y ≤ -e` and equals
`W_0(y⁻¹)`. -/
theorem erratum_eq20_lambertW_counterexample :
    modifiedSphericalBesselK 0 ((Real.lambertW (-Real.exp (-1)))⁻¹) ≠ -Real.exp (-1) := by
  rw [Real.lambertW_neg_exp_neg_one, inv_neg, inv_one, modifiedSphericalBesselK_zero_eq]
  norm_num

/-- **Repaired Equations (19)–(21) and displays at L1279–1288**: complete bidirectional
correspondence between `branchInverse (modifiedSphericalBesselK 0)` on branches `1` (`(0, ∞)`),
`0` (`[-1, 0)`), and `-1` (`(-∞, -1)`) and the real Lambert `W` branches `Real.lambertW` ($W_0$)
and `Real.lambertWNeg` ($W_{-1}$). -/
theorem erratum_eq19_to_21_repaired :
    (∀ {y : ℝ}, 0 < y →
      branchInverse (modifiedSphericalBesselK 0) (Ioi 0) y = Real.lambertW (y⁻¹)) ∧
    (∀ {y : ℝ}, y ≤ -Real.exp 1 →
      branchInverse (modifiedSphericalBesselK 0) (Ico (-1) 0) y = Real.lambertW (y⁻¹)) ∧
    (∀ {y : ℝ}, y < -Real.exp 1 →
      branchInverse (modifiedSphericalBesselK 0) (Iio (-1)) y = Real.lambertWNeg (y⁻¹)) ∧
    (∀ {x : ℝ}, 0 < x →
      Real.lambertW x = branchInverse (modifiedSphericalBesselK 0) (Ioi 0) x⁻¹) ∧
    (∀ {x : ℝ}, -Real.exp (-1) ≤ x → x < 0 →
      Real.lambertW x = branchInverse (modifiedSphericalBesselK 0) (Ico (-1) 0) x⁻¹) ∧
    (∀ {x : ℝ}, -Real.exp (-1) < x → x < 0 →
      Real.lambertWNeg x = branchInverse (modifiedSphericalBesselK 0) (Iio (-1)) x⁻¹) :=
  ⟨fun hy ↦ branchInverse_k0_Ioi_eq_lambertW hy,
   fun hy ↦ branchInverse_k0_Ico_eq_lambertW hy,
   fun hy ↦ branchInverse_k0_Iio_eq_lambertWNeg hy,
   fun hx ↦ lambertW_eq_branchInverse_k0_of_pos hx,
   fun hx₁ hx₂ ↦ lambertW_eq_branchInverse_k0_of_neg hx₁ hx₂,
   fun hx₁ hx₂ ↦ lambertWNeg_eq_branchInverse_k0 hx₁ hx₂⟩

/-! ### Note 5: Large-`|x|` asymptotic exponent of `y_n(x)` (Section 2, bullet 5, L395–396) -/

/-- **Counterexample to printed Section 2, bullet 5 (even order, L395–396)**: for `n = 2` at
`x_k = 2 * (k + 1) * π`, the ratio `y_2(x_k) / (cos x_k / (-x_k)^3)` equals `3 - x_k^2`, which
diverges to `-∞` rather than tending to `1` (the true dominant term is `+cos x / x`, not
`cos x / (-x)^3`). -/
theorem erratum_sec2_yn_asymptotic_even_counterexample :
    (∀ k : ℕ,
      let x : ℝ := 2 * ((k : ℝ) + 1) * Real.pi
      realSphericalBesselY 2 x / (Real.cos x / (-x) ^ 3) = 3 - x ^ 2) ∧
    Tendsto
      (fun k : ℕ ↦
        let x : ℝ := 2 * ((k : ℝ) + 1) * Real.pi
        realSphericalBesselY 2 x / (Real.cos x / (-x) ^ 3))
      atTop atBot := by
  have hformula : ∀ k : ℕ,
      let x : ℝ := 2 * ((k : ℝ) + 1) * Real.pi
      realSphericalBesselY 2 x / (Real.cos x / (-x) ^ 3) = 3 - x ^ 2 := by
    intro k
    dsimp only
    set x : ℝ := 2 * ((k : ℝ) + 1) * Real.pi
    have hx_pos : 0 < x := by positivity
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hx_nat : x = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [x]; push_cast; ring
    have hcos : Real.cos x = 1 := by rw [hx_nat, Real.cos_nat_mul_two_pi]
    have hsin : Real.sin x = 0 := by
      have hx_pi : x = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi := by
        dsimp only [x]; push_cast; ring
      rw [hx_pi, Real.sin_nat_mul_pi]
    rw [realSphericalBesselY_two hx_ne, hcos, hsin]
    field_simp [hx_ne]
    ring
  refine ⟨hformula, ?_⟩
  have hx_top : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) * Real.pi) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ (2 * Real.pi) * ((k : ℝ) + 1)) atTop atTop :=
      h1.const_mul_atTop (by positivity)
    exact h2.congr fun k ↦ by ring
  have hsq_top : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1) * Real.pi) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hx_top
  have hneg_bot : Tendsto (fun k : ℕ ↦ 3 - (2 * ((k : ℝ) + 1) * Real.pi) ^ 2) atTop atBot := by
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq_top)
  exact hneg_bot.congr fun k ↦ (hformula k).symm

/-- **Counterexample to printed Section 2, bullet 5 (odd order, L395–396)**: for `n = 3` at
`x_k = (2 * (k + 1) + 1 / 2) * π`, the ratio `y_3(x_k) / (sin x_k / (-x_k)^3)` equals
`15 - x_k^2`, which diverges to `-∞` rather than tending to `1` (the true dominant term is
`+sin x / x`, not `sin x / (-x)^3`). -/
theorem erratum_sec2_yn_asymptotic_odd_counterexample :
    (∀ k : ℕ,
      let x : ℝ := (2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi
      realSphericalBesselY 3 x / (Real.sin x / (-x) ^ 3) = 15 - x ^ 2) ∧
    Tendsto
      (fun k : ℕ ↦
        let x : ℝ := (2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi
        realSphericalBesselY 3 x / (Real.sin x / (-x) ^ 3))
      atTop atBot := by
  have hformula : ∀ k : ℕ,
      let x : ℝ := (2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi
      realSphericalBesselY 3 x / (Real.sin x / (-x) ^ 3) = 15 - x ^ 2 := by
    intro k
    dsimp only
    set x : ℝ := (2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi
    have hx_pos : 0 < x := by positivity
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hx_split : x = Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [x]; push_cast; ring
    have hcos : Real.cos x = 0 := by
      rw [hx_split, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hsin : Real.sin x = 1 := by
      rw [hx_split, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [realSphericalBesselY_three hx_ne, hcos, hsin]
    field_simp [hx_ne]
    ring
  refine ⟨hformula, ?_⟩
  have hx_top : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) + 1 / 2) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num)).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ Real.pi * (2 * ((k : ℝ) + 1) + 1 / 2)) atTop atTop :=
      h1.const_mul_atTop Real.pi_pos
    exact h2.congr fun k ↦ by ring
  have hsq_top : Tendsto (fun k : ℕ ↦ ((2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi) ^ 2)
      atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hx_top
  have hneg_bot :
      Tendsto (fun k : ℕ ↦ 15 - ((2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi) ^ 2) atTop atBot := by
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq_top)
  exact hneg_bot.congr fun k ↦ (hformula k).symm

/-- **Repaired Section 2, bullet 5 (L395–396)**: as `x → ±∞`, `x * y_{2m}(x) - (-1)^{m+1} cos x → 0`
and `x * y_{2m+1}(x) - (-1)^{m+1} sin x → 0`. -/
theorem erratum_sec2_yn_asymptotic_repaired (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m) x - (-1 : ℝ) ^ (m + 1) * Real.cos x)
      atTop (𝓝 0) ∧
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m + 1) x - (-1 : ℝ) ^ (m + 1) * Real.sin x)
      atTop (𝓝 0) ∧
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m) x - (-1 : ℝ) ^ (m + 1) * Real.cos x)
      atBot (𝓝 0) ∧
    Tendsto
      (fun x : ℝ ↦ x * realSphericalBesselY (2 * m + 1) x - (-1 : ℝ) ^ (m + 1) * Real.sin x)
      atBot (𝓝 0) :=
  ⟨tendsto_mul_realSphericalBesselY_even_sub_cos m,
   tendsto_mul_realSphericalBesselY_odd_sub_sin m,
   tendsto_mul_realSphericalBesselY_even_sub_cos_atBot m,
   tendsto_mul_realSphericalBesselY_odd_sub_sin_atBot m⟩

/-! ### Note 6: Cylindrical Bessel symbol in Section 2 (`J_{n+1/2}` vs. `Y_{n+1/2}`, L324–329) -/

/-- **Counterexample to printed Section 2 display (L326)**: using the cylindrical Bessel function
of the first kind `Real.besselJ` gives `√(π / 2) * J_{1/2}(1) = sin 1 > 0`, whereas
`y_0(1) = -cos 1 < 0` (the prose at L328 intends the Bessel function of the second kind
`Real.besselY`). -/
theorem erratum_sec2_cylindrical_bessel_symbol_counterexample :
    Real.sqrt (Real.pi / (2 * (1 : ℝ))) * Real.besselJ ((0 : ℕ) + 1 / 2) 1 ≠
      realSphericalBesselY 0 1 := by
  rw [← Real.sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half 0 zero_lt_one,
    Real.sphericalBesselJ_zero_eq one_ne_zero, realSphericalBesselY_zero, div_one, div_one]
  have hsin : 0 < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (zero_lt_one : (0 : ℝ) < 1)
    linarith
  have hcos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  linarith

/-- **Repaired Section 2 cylindrical Bessel identity (L324–329)**: for every `n : ℕ` and `x > 0`,
`y_n(x) = √(π / (2x)) * Y_{n + 1/2}(x)`. -/
theorem erratum_sec2_cylindrical_bessel_symbol_repaired (n : ℕ) {x : ℝ} (hx : 0 < x) :
    realSphericalBesselY n x =
      Real.sqrt (Real.pi / (2 * x)) * Real.besselY ((n : ℝ) + 1 / 2) x :=
  realSphericalBesselY_eq_sqrt_mul_besselY_nat_add_half n hx

end Papers.arxiv_2207_00707
