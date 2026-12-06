module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Maclaurin Integration: A
   Weapon Against Infamous Integrals", arXiv:2201.12717 (v1), https://arxiv.org/abs/2201.12717.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2201_12717.Formula

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Monoid

/-!
# Applications of Maclaurin Integration

This module formalizes Section 3 of Bruda (arXiv:2201.12717v1), applying Maclaurin Integration
on `(0, 2)` to:

1. **The Gamma function** (Subsection 3.1): Weierstrass's infinite product representation of
   `Complex.Gamma` on `ℂ \ ℤ_{≤0}` and `Real.Gamma` on `(0, ∞)` via
   `Real.eulerMascheroniConstant`, and the resulting Maclaurin series for `∫ Γ(x) dx` on `(0, 2)`.
2. **Non-elementary special integrals** (Subsection 3.2): Maclaurin Integration series and
   antiderivative identities for `∫ exp(x^2) dx` (Eq. 3.2.1), `∫ exp(-x^2) dx`,
   `∫ sin(x^2) dx`, and `∫ cos(x^2) dx` on `(0, 2)`.
3. **Rational integrand and truncated numerical behavior** (Subsection 3.3): Maclaurin
   Integration of `x^5 / (x^7 + 1)` (Eq. 3.3.1), convergence of the doubly truncated
   approximation `M_{p, K}(x)`, exact/rounded verification of all seven partial-sum rows
   `p = 0, ..., 6` (`K = 10`) in the numerical table, and rigorous enclosure
   `|∫_{1/2}^{3/2} x^5 / (x^7 + 1) dx - 0.3698| < 0.001`.

## Main declarations

* `Papers.arxiv_2201_12717.weierstrassGammaFactor` and
  `Papers.arxiv_2201_12717.weierstrassComplexGammaFactor`: the `(n + 1)`-st Weierstrass factor
  `(1 + z / (n + 1))⁻¹ * exp(z / (n + 1))` on `ℝ` and `ℂ`.
* `Papers.arxiv_2201_12717.gamma_nat_eq_factorial`,
  `Papers.arxiv_2201_12717.weierstrass_gamma_tendsto`,
  `Papers.arxiv_2201_12717.weierstrass_gamma_hasProd`,
  `Papers.arxiv_2201_12717.gamma_eq_weierstrass_tprod`,
  `Papers.arxiv_2201_12717.complex_gamma_nat_eq_factorial`,
  `Papers.arxiv_2201_12717.weierstrass_complex_gamma_tendsto`,
  `Papers.arxiv_2201_12717.weierstrass_complex_gamma_hasProd`, and
  `Papers.arxiv_2201_12717.complex_gamma_eq_weierstrass_tprod`: factorial specialization and
  Weierstrass infinite product representation of `Real.Gamma` on `(0, ∞)` and `Complex.Gamma`
  on `ℂ \ ℤ_{≤0}`.
* `Papers.arxiv_2201_12717.maclaurin_integral_gamma` and
  `Papers.arxiv_2201_12717.maclaurin_integral_gamma_weierstrass`: Maclaurin Integration of
  `Real.Gamma` on `(0, 2)`.
* `Papers.arxiv_2201_12717.maclaurin_integral_exp_sq`,
  `Papers.arxiv_2201_12717.maclaurin_integral_exp_neg_sq`,
  `Papers.arxiv_2201_12717.maclaurin_integral_sin_sq`,
  `Papers.arxiv_2201_12717.maclaurin_integral_cos_sq`, and
  `Papers.arxiv_2201_12717.hasDerivAt_maclaurinSeries_special_integrals`: Maclaurin
  Integration formulas and antiderivative identities for the four special integrals.
* `Papers.arxiv_2201_12717.rationalExampleIntegrand`,
  `Papers.arxiv_2201_12717.maclaurin_integral_rationalExample`,
  `Papers.arxiv_2201_12717.truncatedMaclaurinApprox`,
  `Papers.arxiv_2201_12717.tendsto_truncatedMaclaurinApprox_inner`,
  `Papers.arxiv_2201_12717.tendsto_truncatedMaclaurinApprox_diff`,
  `Papers.arxiv_2201_12717.truncatedMaclaurinApprox_table_exact`,
  `Papers.arxiv_2201_12717.truncatedMaclaurinApprox_table`, and
  `Papers.arxiv_2201_12717.integral_rationalExample_bounds`: Maclaurin Integration of
  `x^5 / (x^7 + 1)`, convergence of truncated approximations `M_{p, K}`, all seven rows of the
  numerical table (`p = 0, ..., 6`, `K = 10`), and definite integral accuracy bound on `[1/2, 3/2]`.

## Source correspondence

* `main.tex` (arXiv:2201.12717v1):
  * Subsection 3.1, lines 314–333 (Weierstrass definition on `ℂ \ ℤ_{≤0}` and Gamma series).
  * Subsection 3.2, Eq. (3.2.1) and lines 367–382 (four special integrals).
  * Subsection 3.3, Eq. (3.3.1) and lines 393–445 (rational example, `M(x)`, and numerical table).
-/

public section

open Filter Set Topology
open scoped Nat ENNReal

namespace Papers.arxiv_2201_12717

/-! ### Subsection 3.1: The Gamma Function and Weierstrass Product -/

/-- The `(n + 1)`-st factor `(1 + x / (n + 1))⁻¹ * exp(x / (n + 1))` in Weierstrass's
infinite product for the Gamma function. -/
@[expose] noncomputable def weierstrassGammaFactor (x : ℝ) (n : ℕ) : ℝ :=
  (1 + x / ((n + 1 : ℕ) : ℝ))⁻¹ * Real.exp (x / ((n + 1 : ℕ) : ℝ))

/-- Positive-integer factorial specialization `Γ(n + 1) = n!` (Section 3.1, line 314). -/
theorem gamma_nat_eq_factorial (n : ℕ) : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n ! : ℝ) := by
  exact_mod_cast Real.Gamma_nat_eq_factorial n

/-- Finite product identity relating the `N`-th partial Weierstrass product to `Real.GammaSeq`
and the `N`-th harmonic number for `x > 0` and `N ≥ 1`. -/
private lemma weierstrass_gamma_partial_eq {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    (Real.exp (-Real.eulerMascheroniConstant * x) / x) *
        ∏ n ∈ Finset.range N, weierstrassGammaFactor x n =
      Real.exp (x * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant)) *
        Real.GammaSeq x N := by
  have hx0 : x ≠ 0 := hx.ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_den :
      (∏ n ∈ Finset.range N, (1 + x / ((n + 1 : ℕ) : ℝ))) =
        (∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ))) / (N ! : ℝ) := by
    clear hN hN_pos
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((N ! : ℝ)) ≠ 0 := by positivity
      have h1 : 1 + x / ((N + 1 : ℕ) : ℝ) =
          (x + ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
        field_simp [hN1]
        ring
      rw [h1, div_mul_div_comm, mul_comm ((N + 1 : ℕ) : ℝ) (N ! : ℝ)]
  have hprod_exp :
      (∏ n ∈ Finset.range N, Real.exp (x / ((n + 1 : ℕ) : ℝ))) =
        Real.exp (x * (harmonic N : ℝ)) := by
    clear hN hN_pos hprod_den
    induction N with
    | zero => simp [harmonic_zero]
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        mul_add, Real.exp_add, div_eq_mul_inv]
  have hprod_split :
      (∏ n ∈ Finset.range N, weierstrassGammaFactor x n) =
        (∏ n ∈ Finset.range N, (1 + x / ((n + 1 : ℕ) : ℝ)))⁻¹ *
          ∏ n ∈ Finset.range N, Real.exp (x / ((n + 1 : ℕ) : ℝ)) := by
    simp only [weierstrassGammaFactor, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hGammaSeq_prod :
      (∏ j ∈ Finset.range (N + 1), (x + (j : ℝ))) =
        x * ∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  have hgamma_ne : (∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun n _ ↦ ?_
    positivity
  have hfac_ne : ((N ! : ℝ)) ≠ 0 := by positivity
  rw [hprod_split, hprod_den, hprod_exp, Real.GammaSeq, hGammaSeq_prod,
    Real.rpow_def_of_pos hN_pos, inv_div]
  calc
    (Real.exp (-Real.eulerMascheroniConstant * x) / x) *
        (((N ! : ℝ) / ∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ))) *
          Real.exp (x * (harmonic N : ℝ))) =
      (Real.exp (-Real.eulerMascheroniConstant * x) * Real.exp (x * (harmonic N : ℝ))) *
        ((N ! : ℝ) / (x * ∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ)))) := by
      field_simp [hx0, hfac_ne, hgamma_ne]
    _ = (Real.exp (x * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant)) *
          Real.exp (Real.log N * x)) *
        ((N ! : ℝ) / (x * ∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ = Real.exp (x * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant)) *
        (Real.exp (Real.log N * x) * (N ! : ℝ) /
          (x * ∏ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ)))) := by
      ring

/-- Partial-product convergence of Weierstrass's definition of `Γ(x)` for `x > 0`
(Section 3.1, line 326). -/
theorem weierstrass_gamma_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun N : ℕ ↦
        (Real.exp (-Real.eulerMascheroniConstant * x) / x) *
          ∏ n ∈ Finset.range N, weierstrassGammaFactor x n)
      atTop (𝓝 (Real.Gamma x)) := by
  have hharm : Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) - Real.log N) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hexp_lim :
      Tendsto
        (fun N : ℕ ↦ Real.exp (x * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant)))
        atTop (𝓝 1) := by
    have h1 : Tendsto
        (fun N : ℕ ↦ x * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant))
        atTop (𝓝 (x * (Real.eulerMascheroniConstant - Real.eulerMascheroniConstant))) :=
      tendsto_const_nhds.mul (hharm.sub tendsto_const_nhds)
    rw [sub_self, mul_zero] at h1
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
  have hlim :
      Tendsto
        (fun N : ℕ ↦
          Real.exp (x * ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant)) *
            Real.GammaSeq x N)
        atTop (𝓝 (1 * Real.Gamma x)) :=
    hexp_lim.mul (Real.GammaSeq_tendsto_Gamma x)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (weierstrass_gamma_partial_eq hx hN).symm

/-- Unconditional infinite-product convergence (`HasProd`) of the Weierstrass Gamma product
for `x > 0`. -/
theorem weierstrass_gamma_hasProd {x : ℝ} (hx : 0 < x) :
    HasProd (weierstrassGammaFactor x)
      (x * Real.exp (Real.eulerMascheroniConstant * x) * Real.Gamma x) := by
  have hx0 : x ≠ 0 := hx.ne'
  set L : ℝ := x * Real.exp (Real.eulerMascheroniConstant * x) * Real.Gamma x
  have hL_pos : 0 < L := mul_pos (mul_pos hx (Real.exp_pos _)) (Real.Gamma_pos_of_pos hx)
  have hfactor_ge_one : ∀ n : ℕ, 1 ≤ weierstrassGammaFactor x n := by
    intro n
    dsimp [weierstrassGammaFactor]
    have hden_pos : 0 < 1 + x / ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (1 + x / ((n + 1 : ℕ) : ℝ)) ≤ x / ((n + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hden_pos
      linarith
    have hexp_ge : 1 + x / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (x / ((n + 1 : ℕ) : ℝ)) :=
      (Real.log_le_iff_le_exp hden_pos).mp hlog_le
    rw [← div_eq_inv_mul, one_le_div hden_pos]
    exact hexp_ge
  have hfactor_pos : ∀ n : ℕ, 0 < weierstrassGammaFactor x n :=
    fun n ↦ lt_of_lt_of_le zero_lt_one (hfactor_ge_one n)
  have hprod_tendsto :
      Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, weierstrassGammaFactor x n) atTop (𝓝 L) := by
    have h1 := (weierstrass_gamma_tendsto hx).const_mul
      (x * Real.exp (Real.eulerMascheroniConstant * x))
    refine h1.congr fun N ↦ ?_
    have hexp_cancel :
        Real.exp (Real.eulerMascheroniConstant * x) *
          Real.exp (-Real.eulerMascheroniConstant * x) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc
      (x * Real.exp (Real.eulerMascheroniConstant * x)) *
          ((Real.exp (-Real.eulerMascheroniConstant * x) / x) *
            ∏ n ∈ Finset.range N, weierstrassGammaFactor x n) =
        (x * x⁻¹) * (Real.exp (Real.eulerMascheroniConstant * x) *
          Real.exp (-Real.eulerMascheroniConstant * x)) *
          ∏ n ∈ Finset.range N, weierstrassGammaFactor x n := by
        rw [div_eq_mul_inv]
        ring
      _ = ∏ n ∈ Finset.range N, weierstrassGammaFactor x n := by
        rw [mul_inv_cancel₀ hx0, hexp_cancel, one_mul, one_mul]
  have hlog_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.log (weierstrassGammaFactor x n))
        atTop (𝓝 (Real.log L)) := by
    have hcomp := (Real.continuousAt_log hL_pos.ne').tendsto.comp hprod_tendsto
    refine hcomp.congr fun N ↦ ?_
    exact Real.log_prod (fun n _ ↦ (hfactor_pos n).ne')
  have hlog_hasSum :
      HasSum (fun n : ℕ ↦ Real.log (weierstrassGammaFactor x n)) (Real.log L) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ Real.log_nonneg (hfactor_ge_one n)) (Real.log L)).mpr hlog_tendsto
  have hexp_hasProd :
      HasProd (fun n : ℕ ↦ Real.exp (Real.log (weierstrassGammaFactor x n)))
        (Real.exp (Real.log L)) := by
    rw [HasProd]
    have hcomp := (Real.continuous_exp.tendsto (Real.log L)).comp hlog_hasSum
    refine hcomp.congr fun s ↦ ?_
    exact Real.exp_sum s (fun n ↦ Real.log (weierstrassGammaFactor x n))
  rw [Real.exp_log hL_pos] at hexp_hasProd
  exact hexp_hasProd.congr_fun fun n ↦ (Real.exp_log (hfactor_pos n)).symm

/-- Weierstrass infinite product formula for `Γ(x)` for all `x > 0` (Section 3.1, line 326):
`Γ(x) = (exp(-γ x) / x) * ∏' n, ((1 + x / (n + 1))⁻¹ * exp(x / (n + 1)))`. -/
theorem gamma_eq_weierstrass_tprod {x : ℝ} (hx : 0 < x) :
    Real.Gamma x =
      (Real.exp (-Real.eulerMascheroniConstant * x) / x) *
        ∏' n : ℕ, weierstrassGammaFactor x n := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [(weierstrass_gamma_hasProd hx).tprod_eq]
  have hexp_cancel :
      Real.exp (-Real.eulerMascheroniConstant * x) *
        Real.exp (Real.eulerMascheroniConstant * x) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    Real.Gamma x =
        (x * x⁻¹) * (Real.exp (-Real.eulerMascheroniConstant * x) *
          Real.exp (Real.eulerMascheroniConstant * x)) * Real.Gamma x := by
      rw [mul_inv_cancel₀ hx0, hexp_cancel, one_mul, one_mul]
    _ = (Real.exp (-Real.eulerMascheroniConstant * x) / x) *
          (x * Real.exp (Real.eulerMascheroniConstant * x) * Real.Gamma x) := by
      rw [div_eq_mul_inv]
      ring

/-- The `(n + 1)`-st factor `(1 + z / (n + 1))⁻¹ * exp(z / (n + 1))` in Weierstrass's
infinite product for the complex Gamma function. -/
@[expose] noncomputable def weierstrassComplexGammaFactor (z : ℂ) (n : ℕ) : ℂ :=
  (1 + z / ((n + 1 : ℕ) : ℂ))⁻¹ * Complex.exp (z / ((n + 1 : ℕ) : ℂ))

/-- Positive-integer factorial specialization `Complex.Gamma (n + 1) = n!`
(Section 3.1, line 314). -/
theorem complex_gamma_nat_eq_factorial (n : ℕ) :
    Complex.Gamma ((n + 1 : ℕ) : ℂ) = (n ! : ℂ) := by
  exact_mod_cast Complex.Gamma_nat_eq_factorial n

/-- Finite product identity relating the `N`-th partial Weierstrass product to
`Complex.GammaSeq` and the `N`-th harmonic number for `z ∈ ℂ \ ℤ_{≤0}` and `N ≥ 1`. -/
private lemma weierstrass_complex_gamma_partial_eq {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ))
    {N : ℕ} (hN : 1 ≤ N) :
    (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / z) *
        ∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n =
      Complex.exp (z * (((harmonic N : ℝ) : ℂ) - (Real.log N : ℂ) -
          (Real.eulerMascheroniConstant : ℂ))) *
        Complex.GammaSeq z N := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_den :
      (∏ n ∈ Finset.range N, (1 + z / ((n + 1 : ℕ) : ℂ))) =
        (∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ))) / (N ! : ℂ) := by
    clear hN hN_pos hN_ne
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : 1 + z / ((N + 1 : ℕ) : ℂ) =
          (z + ((N + 1 : ℕ) : ℂ)) / ((N + 1 : ℕ) : ℂ) := by
        field_simp [hN1]
        ring
      rw [h1, div_mul_div_comm, mul_comm ((N + 1 : ℕ) : ℂ) (N ! : ℂ)]
  have hprod_exp :
      (∏ n ∈ Finset.range N, Complex.exp (z / ((n + 1 : ℕ) : ℂ))) =
        Complex.exp (z * ((harmonic N : ℝ) : ℂ)) := by
    clear hN hN_pos hN_ne hprod_den
    induction N with
    | zero => simp [harmonic_zero]
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_natCast, mul_add, Complex.exp_add,
        div_eq_mul_inv]
  have hprod_split :
      (∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n) =
        (∏ n ∈ Finset.range N, (1 + z / ((n + 1 : ℕ) : ℂ)))⁻¹ *
          ∏ n ∈ Finset.range N, Complex.exp (z / ((n + 1 : ℕ) : ℂ)) := by
    simp only [weierstrassComplexGammaFactor, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hGammaSeq_prod :
      (∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))) =
        z * ∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ)) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  have hgamma_ne : (∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun n _ hzn ↦ ?_
    exact hz (n + 1) (eq_neg_of_add_eq_zero_left hzn)
  have hfac_ne : ((N ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hcpow : (N : ℂ) ^ z = Complex.exp ((Real.log N : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hN_ne, ← Complex.ofReal_natCast, Complex.ofReal_log hN_pos.le]
  rw [hprod_split, hprod_den, hprod_exp, Complex.GammaSeq, hGammaSeq_prod, hcpow, inv_div]
  calc
    (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / z) *
        (((N ! : ℂ) / ∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (z * ((harmonic N : ℝ) : ℂ))) =
      (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) *
          Complex.exp (z * ((harmonic N : ℝ) : ℂ))) *
        ((N ! : ℂ) / (z * ∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ)))) := by
      field_simp [hz0, hfac_ne, hgamma_ne]
    _ = (Complex.exp (z * (((harmonic N : ℝ) : ℂ) - (Real.log N : ℂ) -
            (Real.eulerMascheroniConstant : ℂ))) *
          Complex.exp ((Real.log N : ℂ) * z)) *
        ((N ! : ℂ) / (z * ∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ)))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring
    _ = Complex.exp (z * (((harmonic N : ℝ) : ℂ) - (Real.log N : ℂ) -
            (Real.eulerMascheroniConstant : ℂ))) *
        (Complex.exp ((Real.log N : ℂ) * z) * (N ! : ℂ) /
          (z * ∏ n ∈ Finset.range N, (z + ((n + 1 : ℕ) : ℂ)))) := by
      ring

/-- Partial-product convergence of Weierstrass's definition of `Γ(z)` for all `z ∈ ℂ \ ℤ_{≤0}`
(Section 3.1, lines 311 and 326). -/
theorem weierstrass_complex_gamma_tendsto {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Tendsto
      (fun N : ℕ ↦
        (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / z) *
          ∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n)
      atTop (𝓝 (Complex.Gamma z)) := by
  have hharm : Tendsto (fun N : ℕ ↦ (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto Real.eulerMascheroniConstant).comp
      Real.tendsto_harmonic_sub_log
  have hexp_lim :
      Tendsto (fun N : ℕ ↦ Complex.exp (z * (((harmonic N : ℝ) : ℂ) - (Real.log N : ℂ) -
        (Real.eulerMascheroniConstant : ℂ)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ z * (((harmonic N : ℝ) : ℂ) - (Real.log N : ℂ) -
        (Real.eulerMascheroniConstant : ℂ))) atTop
        (𝓝 (z * ((Real.eulerMascheroniConstant : ℂ) - (Real.eulerMascheroniConstant : ℂ)))) :=
      tendsto_const_nhds.mul
        ((hharm.sub tendsto_const_nhds).congr fun N ↦ by rw [Complex.ofReal_sub])
    rw [sub_self, mul_zero] at h1
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp h1
  have hlim := hexp_lim.mul (Complex.GammaSeq_tendsto_Gamma z)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (weierstrass_complex_gamma_partial_eq hz hN).symm

/-- Unconditional infinite-product convergence (`HasProd`) of the Weierstrass Gamma product
for all `z ∈ ℂ \ ℤ_{≤0}` (Section 3.1, lines 311 and 326). -/
theorem weierstrass_complex_gamma_hasProd {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasProd (weierstrassComplexGammaFactor z)
      (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) * Complex.Gamma z) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  set L : ℂ := z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) * Complex.Gamma z
  have hprod_tendsto :
      Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n)
        atTop (𝓝 L) := by
    refine ((weierstrass_complex_gamma_tendsto hz).const_mul
      (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))).congr fun N ↦ ?_
    have hexp_cancel : Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) *
        Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    calc
      (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)) *
          ((Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / z) *
            ∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n) =
        (z * z⁻¹) * (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) *
          Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z)) *
          ∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n := by rw [div_eq_mul_inv]; ring
      _ = ∏ n ∈ Finset.range N, weierstrassComplexGammaFactor z n := by
        rw [mul_inv_cancel₀ hz0, hexp_cancel, one_mul, one_mul]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖z‖)
  let w : ℕ → ℂ := fun n ↦ z / ((n + 1 : ℕ) : ℂ)
  have hw_le : ∀ n : ℕ, N₀ ≤ n → ‖w n‖ ≤ 1 / 2 := by
    intro n hn; dsimp [w]; rw [norm_div, Complex.norm_natCast]
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + 1)
    rw [div_le_iff₀ hn1]; linarith
  let g : ℕ → ℂ := fun n ↦ if n < N₀ then 0 else w n - Complex.log (1 + w n)
  have hg_bound : ∀ n : ℕ, ‖g n‖ ≤ ‖z‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro n
    by_cases hn : n < N₀
    · simp only [g, hn, ↓reduceIte, norm_zero]
      positivity
    · have hge : N₀ ≤ n := Nat.le_of_not_lt hn
      have hw_half : ‖w n‖ ≤ 1 / 2 := hw_le n hge
      have hw_lt : ‖w n‖ < 1 := by linarith
      have h1sub : (1 - ‖w n‖)⁻¹ ≤ 2 := by
        have hpos : 0 < 1 - ‖w n‖ := by linarith
        rw [← one_div, div_le_iff₀ hpos]
        linarith
      have hlog := Complex.norm_log_one_add_sub_self_le hw_lt
      have hlog2 : ‖Complex.log (1 + w n) - w n‖ ≤ ‖w n‖ ^ 2 := by
        calc
          ‖Complex.log (1 + w n) - w n‖ ≤ ‖w n‖ ^ 2 * (1 - ‖w n‖)⁻¹ / 2 := hlog
          _ ≤ ‖w n‖ ^ 2 * 2 / 2 := by
            gcongr
          _ = ‖w n‖ ^ 2 := by ring
      have hw_norm_sq : ‖w n‖ ^ 2 = ‖z‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        dsimp [w]
        rw [norm_div, Complex.norm_natCast, div_pow, div_eq_mul_inv]
      simp only [g, hn, ↓reduceIte]
      rw [norm_sub_rev, ← hw_norm_sq]
      exact hlog2
  have hp2 : Summable (fun n : ℕ ↦ ‖z‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      simpa using (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).2 hbase
    exact hshift.mul_left (‖z‖ ^ 2)
  have hg_summ : Summable g := Summable.of_norm_bounded hp2 hg_bound
  have hexp_hasProd :
      HasProd (fun n : ℕ ↦ Complex.exp (g n)) (Complex.exp (∑' n : ℕ, g n)) := by
    rw [HasProd]
    have hcomp := (Complex.continuous_exp.tendsto (∑' n : ℕ, g n)).comp hg_summ.hasSum
    refine hcomp.congr fun s ↦ ?_
    exact Complex.exp_sum s g
  have hcongr := hexp_hasProd.congr_cofinite₀ (g := weierstrassComplexGammaFactor z)
    (s := Finset.range N₀)
    (fun n _ ↦ Complex.exp_ne_zero _)
    (fun n hn ↦ by
      have hge : N₀ ≤ n := by simpa [Finset.mem_range] using hn
      have hnotlt : ¬ n < N₀ := by omega
      have hw_half : ‖w n‖ ≤ 1 / 2 := hw_le n hge
      have h1w_ne : 1 + w n ≠ 0 := by
        intro hzero
        have heq : w n = -1 := eq_neg_of_add_eq_zero_right hzero
        have hnorm : ‖w n‖ = 1 := by simp [heq]
        linarith
      simp only [g, hnotlt, ↓reduceIte, weierstrassComplexGammaFactor]
      change Complex.exp (w n - Complex.log (1 + w n)) = (1 + w n)⁻¹ * Complex.exp (w n)
      rw [Complex.exp_sub, Complex.exp_log h1w_ne, div_eq_inv_mul])
  have hc_eq :
      (Complex.exp (∑' n : ℕ, g n) *
        ((∏ i ∈ Finset.range N₀, weierstrassComplexGammaFactor z i) /
          ∏ i ∈ Finset.range N₀, Complex.exp (g i))) = L :=
    tendsto_nhds_unique hcongr.tendsto_prod_nat hprod_tendsto
  rwa [hc_eq] at hcongr

/-- Weierstrass infinite product formula for `Complex.Gamma z` for all `z ∈ ℂ \ ℤ_{≤0}`
(Section 3.1, lines 311 and 326):
`Γ(z) = (exp(-γ z) / z) * ∏' n, ((1 + z / (n + 1))⁻¹ * exp(z / (n + 1)))`. -/
theorem complex_gamma_eq_weierstrass_tprod {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.Gamma z =
      (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / z) *
        ∏' n : ℕ, weierstrassComplexGammaFactor z n := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  rw [(weierstrass_complex_gamma_hasProd hz).tprod_eq]
  have hexp_cancel :
      Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) *
        Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  calc
    Complex.Gamma z =
        (z * z⁻¹) * (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) *
          Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)) * Complex.Gamma z := by
      rw [mul_inv_cancel₀ hz0, hexp_cancel, one_mul, one_mul]
    _ = (Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * z) / z) *
          (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) * Complex.Gamma z) := by
      rw [div_eq_mul_inv]
      ring

/-- Real restriction of a complex formal multilinear series on `ℂ`. -/
private noncomputable def realPartSeriesApp (P : FormalMultilinearSeries ℂ ℂ ℂ) :
    FormalMultilinearSeries ℝ ℝ ℝ :=
  fun k ↦
    { toFun := fun v ↦ (P k (fun i ↦ (v i : ℂ))).re
      map_update_add' := fun m i a b ↦ by
        have : (fun j ↦ ((Function.update m i (a + b) j : ℝ) : ℂ)) =
            Function.update (fun j ↦ (m j : ℂ)) i ((a : ℂ) + (b : ℂ)) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [this, (P k).map_update_add, Complex.add_re]
        congr 2 <;> (congr 1; funext j; by_cases hj : j = i <;> simp [hj])
      map_update_smul' := fun m i c a ↦ by
        have : (fun j ↦ ((Function.update m i (c • a) j : ℝ) : ℂ)) =
            Function.update (fun j ↦ (m j : ℂ)) i ((c : ℂ) • (a : ℂ)) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [this, (P k).map_update_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        refine congrArg (fun z : ℂ ↦ c * z.re) (congrArg (P k) ?_)
        funext j
        by_cases hj : j = i <;> simp [hj]
      cont := by
        have h1 : Continuous fun v : Fin k → ℝ ↦ (fun i ↦ (v i : ℂ)) :=
          continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
        exact Complex.continuous_re.comp ((P k).cont.comp h1) }

/-- Helper: if `G : ℂ → ℂ` is differentiable on `Metric.closedBall (x : ℂ) R` (`0 < R`) and
`t ↦ (G t).re` agrees with `t ↦ t * f t` on `(0, 2)` with `|1 - x| < R`,
then the Maclaurin Integration series for `f` converges to `∫ t in 1..x, f t` on `(0, 2)`. -/
private lemma maclaurin_integration_of_complex_closedBall (f : ℝ → ℝ) (G : ℂ → ℂ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    {R : NNReal} (hR_pos : 0 < R) (hR_gt : |1 - x| < (R : ℝ))
    (hG : DifferentiableOn ℂ G (Metric.closedBall (x : ℂ) R))
    (hGU : EqOn (fun t : ℝ ↦ (G (t : ℂ)).re) (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2)) :
    HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) ∧
      maclaurinSeries f x = ∫ t in (1 : ℝ)..x, f t := by
  let Q : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries G (x : ℂ) R
  have hpC : HasFPowerSeriesOnBall G Q (x : ℂ) R := hG.hasFPowerSeriesOnBall hR_pos
  have hrad : (R : ℝ≥0∞) ≤ (realPartSeriesApp Q).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨w, hw1, hw2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hw_lt_Q : (w : ℝ≥0∞) < Q.radius := hw2.trans_le hpC.r_le
    obtain ⟨C, -, hC⟩ := Q.norm_mul_pow_le_of_lt_radius hw_lt_Q
    refine le_trans hw1.le ?_
    refine (realPartSeriesApp Q).le_radius_of_bound C fun k ↦ ?_
    have hnorm_le : ‖realPartSeriesApp Q k‖ ≤ ‖Q k‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (Q k)) fun v ↦ ?_
      change |(Q k (fun i ↦ (v i : ℂ))).re| ≤ ‖Q k‖ * ∏ i : Fin k, ‖v i‖
      calc
        |(Q k (fun i ↦ (v i : ℂ))).re| ≤ ‖Q k (fun i ↦ (v i : ℂ))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Q k‖ * ∏ i : Fin k, ‖(v i : ℂ)‖ := (Q k).le_opNorm _
        _ = ‖Q k‖ * ∏ i : Fin k, ‖v i‖ := by simp
    exact (mul_le_mul_of_nonneg_right hnorm_le (pow_nonneg w.coe_nonneg k)).trans (hC k)
  have hp_re : HasFPowerSeriesOnBall (fun t : ℝ ↦ (G (t : ℂ)).re)
      (realPartSeriesApp Q) x R := by
    refine ⟨hrad, ENNReal.coe_pos.mpr hR_pos, fun {y} hy ↦ ?_⟩
    have hyC : (y : ℂ) ∈ Metric.eball (0 : ℂ) R := by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hy
    have hsC := Complex.reCLM.hasSum (hpC.hasSum hyC)
    change HasSum (fun b ↦ Complex.reCLM ((Q b) fun _ ↦ ↑y))
      ((G ((x : ℂ) + (y : ℂ))).re) at hsC
    rw [← Complex.ofReal_add] at hsC
    exact hsC
  have hR_enn : ENNReal.ofReal |1 - x| < (R : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hR_pos)).mpr hR_gt
  exact maclaurin_integration_of_hasFPowerSeriesOnBall_of_eqOn f
    (fun t : ℝ ↦ (G (t : ℂ)).re) hx hf hGU hp_re hR_enn

/-- Maclaurin Integration of `Real.Gamma` on `(0, 2)` (Section 3.1, line 332). -/
theorem maclaurin_integral_gamma {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun u : ℕ ↦ maclaurinTerm Real.Gamma u x) (∫ t in (1 : ℝ)..x, Real.Gamma t) ∧
      maclaurinSeries Real.Gamma x = ∫ t in (1 : ℝ)..x, Real.Gamma t := by
  have h1x_lt : |1 - x| < x + 1 := by
    have h1 := abs_one_sub_lt_one hx
    linarith [hx.1]
  let R_real : ℝ := (|1 - x| + (x + 1)) / 2
  have hR_gt : |1 - x| < R_real := by dsimp [R_real]; linarith
  have hR_lt : R_real < x + 1 := by dsimp [R_real]; linarith
  have hR_pos : 0 < R_real := lt_of_le_of_lt (abs_nonneg _) hR_gt
  let R : NNReal := ⟨R_real, hR_pos.le⟩
  have hG_diff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1))
      (Metric.closedBall (x : ℂ) R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_sub : |z.re - x| ≤ R_real := by
      have h1 : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (z - (x : ℂ))
      exact h1.trans hz
    have hre_pos : 0 < (z + 1).re := by
      rw [Complex.add_re, Complex.one_re]
      have := (abs_le.mp hre_sub).1
      linarith
    have hne_neg_nat : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := by
      intro m hm
      have hre_eq := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre_eq
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1)) z :=
      (Complex.differentiableAt_Gamma (z + 1) hne_neg_nat).comp z
        (differentiableAt_id.add_const (1 : ℂ))
    exact hdiff_at.differentiableWithinAt
  have hcont_gamma : ContinuousOn Real.Gamma (Ioo (0 : ℝ) 2) := by
    intro t ht
    have hne : ∀ m : ℕ, t ≠ -(m : ℝ) := by
      intro m hm
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [ht.1]
    exact (Real.differentiableAt_Gamma hne).continuousAt.continuousWithinAt
  refine maclaurin_integration_of_complex_closedBall (R := R) Real.Gamma
    (fun z : ℂ ↦ Complex.Gamma (z + 1)) hx hcont_gamma hR_pos hR_gt hG_diff ?_
  intro t ht
  dsimp only
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1 : Complex.Gamma ((t : ℂ) + 1) = (Real.Gamma (t + 1) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [h1, Complex.ofReal_re, Real.Gamma_add_one ht0, mul_comm]

/-- Weierstrass-product form of the Maclaurin series for `∫ Γ(x) dx` on `(0, 2)`
(Section 3.1, line 332):
`∫ t in 1..x, Γ(t) = -∑' u, (d^u/dx^u (exp(-γ x) * ∏' n, weierstrassGammaFactor x n)) * S_u(x)`. -/
theorem maclaurin_integral_gamma_weierstrass {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    (∫ t in (1 : ℝ)..x, Real.Gamma t) =
      -∑' u : ℕ,
        iteratedDeriv u
          (fun t : ℝ ↦
            Real.exp (-Real.eulerMascheroniConstant * t) * ∏' n : ℕ, weierstrassGammaFactor t n)
          x * maclaurinKernel u x := by
  have hcongr_g :
      (fun t : ℝ ↦ t * Real.Gamma t) =ᶠ[𝓝 x]
        fun t : ℝ ↦
          Real.exp (-Real.eulerMascheroniConstant * t) * ∏' n : ℕ, weierstrassGammaFactor t n := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    rw [gamma_eq_weierstrass_tprod ht.1, div_eq_mul_inv]
    calc
      t * (Real.exp (-Real.eulerMascheroniConstant * t) * t⁻¹ *
          ∏' n : ℕ, weierstrassGammaFactor t n) =
        (t * t⁻¹) * Real.exp (-Real.eulerMascheroniConstant * t) *
          ∏' n : ℕ, weierstrassGammaFactor t n := by ring
      _ = Real.exp (-Real.eulerMascheroniConstant * t) *
          ∏' n : ℕ, weierstrassGammaFactor t n := by rw [mul_inv_cancel₀ ht0, one_mul]
  rw [← (maclaurin_integral_gamma hx).2, maclaurinSeries_def, ← tsum_neg]
  refine tsum_congr fun u ↦ ?_
  rw [maclaurinTerm_def, hcongr_g.iteratedDeriv_eq u]

/-! ### Subsection 3.2: Four Special Integrals -/

/-- Maclaurin Integration of `exp(x^2)` on `(0, 2)` (Section 3.2, Eq. 3.2.1). -/
theorem maclaurin_integral_exp_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun u : ℕ ↦ maclaurinTerm (fun t : ℝ ↦ Real.exp (t ^ 2)) u x)
      (∫ t in (1 : ℝ)..x, Real.exp (t ^ 2)) ∧
      maclaurinSeries (fun t : ℝ ↦ Real.exp (t ^ 2)) x =
        ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) := by
  refine maclaurin_integration_of_entire (fun t : ℝ ↦ Real.exp (t ^ 2))
    (fun z : ℂ ↦ z * Complex.exp (z ^ 2)) ?_ ?_ hx (by fun_prop)
  · fun_prop
  · intro t
    push_cast
    rfl

/-- Maclaurin Integration of `exp(-x^2)` on `(0, 2)` (Section 3.2, item 2). -/
theorem maclaurin_integral_exp_neg_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun u : ℕ ↦ maclaurinTerm (fun t : ℝ ↦ Real.exp (-(t ^ 2))) u x)
      (∫ t in (1 : ℝ)..x, Real.exp (-(t ^ 2))) ∧
      maclaurinSeries (fun t : ℝ ↦ Real.exp (-(t ^ 2))) x =
        ∫ t in (1 : ℝ)..x, Real.exp (-(t ^ 2)) := by
  refine maclaurin_integration_of_entire (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
    (fun z : ℂ ↦ z * Complex.exp (-(z ^ 2))) ?_ ?_ hx (by fun_prop)
  · fun_prop
  · intro t
    push_cast
    rfl

/-- Maclaurin Integration of `sin(x^2)` on `(0, 2)` (Section 3.2, item 3). -/
theorem maclaurin_integral_sin_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun u : ℕ ↦ maclaurinTerm (fun t : ℝ ↦ Real.sin (t ^ 2)) u x)
      (∫ t in (1 : ℝ)..x, Real.sin (t ^ 2)) ∧
      maclaurinSeries (fun t : ℝ ↦ Real.sin (t ^ 2)) x =
        ∫ t in (1 : ℝ)..x, Real.sin (t ^ 2) := by
  refine maclaurin_integration_of_entire (fun t : ℝ ↦ Real.sin (t ^ 2))
    (fun z : ℂ ↦ z * Complex.sin (z ^ 2)) ?_ ?_ hx (by fun_prop)
  · fun_prop
  · intro t
    push_cast
    rfl

/-- Maclaurin Integration of `cos(x^2)` on `(0, 2)` (Section 3.2, item 4). -/
theorem maclaurin_integral_cos_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun u : ℕ ↦ maclaurinTerm (fun t : ℝ ↦ Real.cos (t ^ 2)) u x)
      (∫ t in (1 : ℝ)..x, Real.cos (t ^ 2)) ∧
      maclaurinSeries (fun t : ℝ ↦ Real.cos (t ^ 2)) x =
        ∫ t in (1 : ℝ)..x, Real.cos (t ^ 2) := by
  refine maclaurin_integration_of_entire (fun t : ℝ ↦ Real.cos (t ^ 2))
    (fun z : ℂ ↦ z * Complex.cos (z ^ 2)) ?_ ?_ hx (by fun_prop)
  · fun_prop
  · intro t
    push_cast
    rfl

/-- Antiderivative `+ C` identities on `(0, 2)` for all four special integrals in Subsection 3.2. -/
theorem hasDerivAt_maclaurinSeries_special_integrals (C : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ maclaurinSeries (fun t : ℝ ↦ Real.exp (t ^ 2)) y + C)
        (Real.exp (x ^ 2)) x ∧
      HasDerivAt (fun y : ℝ ↦ maclaurinSeries (fun t : ℝ ↦ Real.exp (-(t ^ 2))) y + C)
        (Real.exp (-(x ^ 2))) x ∧
      HasDerivAt (fun y : ℝ ↦ maclaurinSeries (fun t : ℝ ↦ Real.sin (t ^ 2)) y + C)
        (Real.sin (x ^ 2)) x ∧
      HasDerivAt (fun y : ℝ ↦ maclaurinSeries (fun t : ℝ ↦ Real.cos (t ^ 2)) y + C)
        (Real.cos (x ^ 2)) x :=
  ⟨hasDerivAt_maclaurinSeries_add_const _ C (by fun_prop)
      (fun _ hy ↦ (maclaurin_integral_exp_sq hy).2) hx,
    hasDerivAt_maclaurinSeries_add_const _ C (by fun_prop)
      (fun _ hy ↦ (maclaurin_integral_exp_neg_sq hy).2) hx,
    hasDerivAt_maclaurinSeries_add_const _ C (by fun_prop)
      (fun _ hy ↦ (maclaurin_integral_sin_sq hy).2) hx,
    hasDerivAt_maclaurinSeries_add_const _ C (by fun_prop)
      (fun _ hy ↦ (maclaurin_integral_cos_sq hy).2) hx⟩

/-! ### Subsection 3.3: Rational Example `x^5 / (x^7 + 1)` and Truncated Behavior -/

/-- The rational integrand `f(x) = x^5 / (x^7 + 1)` studied in Subsection 3.3 (Eq. 3.3.1). -/
@[expose] noncomputable def rationalExampleIntegrand (x : ℝ) : ℝ :=
  x ^ 5 / (x ^ 7 + 1)

/-- Continuity of `rationalExampleIntegrand` at any positive real `t`. -/
private lemma continuousAt_rationalExampleIntegrand {t : ℝ} (ht : 0 < t) :
    ContinuousAt rationalExampleIntegrand t := by
  unfold rationalExampleIntegrand
  fun_prop (disch := positivity)

/-- The doubly truncated Maclaurin approximation
`M_{p, K}(x) = -∑_{u=0}^p (d^u/dx^u (x * f(x))) * S_{u, K}(x)`
for `f(x) = x^5 / (x^7 + 1)` (Section 3.3, lines 402 and 416; the paper sets `K = 10` in the
numerical table and `p = 6` in the plot). -/
@[expose] noncomputable def truncatedMaclaurinApprox (p K : ℕ) (x : ℝ) : ℝ :=
  -∑ u ∈ Finset.range (p + 1),
    iteratedDeriv u (fun t : ℝ ↦ t * rationalExampleIntegrand t) x * maclaurinKernelTrunc u K x

/-- Pole separation bound: for any `x ∈ (0, 2)`, every complex root `z` of `z^7 + 1 = 0`
satisfies `|1 - x|^2 + 4 * x / 49 ≤ ‖z - x‖^2`. -/
private lemma complex_pow_seven_add_one_ne_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) {z : ℂ}
    (hz : ‖z - (x : ℂ)‖ ^ 2 < |1 - x| ^ 2 + 4 * x / 49) : z ^ 7 + 1 ≠ 0 := by
  intro hroot
  have hz7 : z ^ 7 = -1 := eq_neg_of_add_eq_zero_left hroot
  have hnorm7 : ‖z‖ ^ 7 = 1 := by
    rw [← norm_pow, hz7, norm_neg, norm_one]
  have hnorm1 : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : 7 ≠ 0)).mp hnorm7
  have hre_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hnsq := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow] at hnsq
    linarith
  have hgeom_sum : (z - 1) * (∑ k ∈ Finset.range 7, z ^ k) = z ^ 7 - 1 :=
    mul_geom_sum z 7
  have hsum_norm : ‖∑ k ∈ Finset.range 7, z ^ k‖ ≤ 7 := by
    calc
      ‖∑ k ∈ Finset.range 7, z ^ k‖ ≤ ∑ k ∈ Finset.range 7, ‖z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range 7, (1 : ℝ) := by simp [norm_pow, hnorm1]
      _ = 7 := by norm_num
  have hz1_ge : (2 / 7 : ℝ) ≤ ‖z - 1‖ := by
    have h2 : (2 : ℝ) = ‖z - 1‖ * ‖∑ k ∈ Finset.range 7, z ^ k‖ := by
      have hsub : z ^ 7 - 1 = (-2 : ℂ) := by rw [hz7]; norm_num
      have := congrArg norm hgeom_sum
      rw [norm_mul, hsub, norm_neg, Complex.norm_ofNat] at this
      exact this.symm
    nlinarith [norm_nonneg (z - 1)]
  have hz1_sq : (4 / 49 : ℝ) ≤ ‖z - 1‖ ^ 2 := by
    nlinarith [norm_nonneg (z - 1)]
  have hre_le : 2 / 49 ≤ 1 - z.re := by
    have hnsq1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    linarith
  have hzx_sq : ‖z - (x : ℂ)‖ ^ 2 = |1 - x| ^ 2 + 2 * x * (1 - z.re) := by
    have hnsqx : ‖z - (x : ℂ)‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [hnsqx, sq_abs]
    linarith
  nlinarith [hx.1]

/-- Maclaurin Integration of `x^5 / (x^7 + 1)` on `(0, 2)` (Section 3.3, Eq. 3.3.1). -/
theorem maclaurin_integral_rationalExample {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun u : ℕ ↦ maclaurinTerm rationalExampleIntegrand u x)
        (∫ t in (1 : ℝ)..x, rationalExampleIntegrand t) ∧
      maclaurinSeries rationalExampleIntegrand x =
        ∫ t in (1 : ℝ)..x, rationalExampleIntegrand t := by
  let R_sq : ℝ := |1 - x| ^ 2 + 2 * x / 49
  have hR_sq_gt : |1 - x| ^ 2 < R_sq := by dsimp [R_sq]; linarith [hx.1]
  have hR_sq_pos : 0 < R_sq := lt_of_le_of_lt (sq_nonneg _) hR_sq_gt
  let R_real : ℝ := Real.sqrt R_sq
  have hR_gt : |1 - x| < R_real := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hR_sq_gt
  have hR_pos : 0 < R_real := lt_of_le_of_lt (abs_nonneg _) hR_gt
  let R : NNReal := ⟨R_real, hR_pos.le⟩
  have hG_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 6 / (z ^ 7 + 1))
      (Metric.closedBall (x : ℂ) R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_sq : ‖z - (x : ℂ)‖ ^ 2 < |1 - x| ^ 2 + 4 * x / 49 := by
      have h1 : ‖z - (x : ℂ)‖ ^ 2 ≤ R_real ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      have h2 : R_real ^ 2 = R_sq := Real.sq_sqrt hR_sq_pos.le
      dsimp [R_sq] at h2
      linarith [hx.1]
    have hden_ne : z ^ 7 + 1 ≠ 0 := complex_pow_seven_add_one_ne_zero hx hz_sq
    have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 6 / (w ^ 7 + 1)) z := by
      fun_prop (disch := assumption)
    exact hdiff_at.differentiableWithinAt
  have hcont_f : ContinuousOn rationalExampleIntegrand (Ioo (0 : ℝ) 2) :=
    fun t ht ↦ (continuousAt_rationalExampleIntegrand ht.1).continuousWithinAt
  refine maclaurin_integration_of_complex_closedBall (R := R) rationalExampleIntegrand
    (fun z : ℂ ↦ z ^ 6 / (z ^ 7 + 1)) hx hcont_f hR_pos hR_gt hG_diff ?_
  intro t _
  dsimp [rationalExampleIntegrand]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

/-- Inner-series limit: for fixed outer order `p` and `x ∈ (0, 2)`, `truncatedMaclaurinApprox p K x`
converges as `K → ∞` to the `p`-th Maclaurin partial sum
`∑ u ∈ Finset.range (p + 1), maclaurinTerm rationalExampleIntegrand u x`. -/
theorem tendsto_truncatedMaclaurinApprox_inner (p : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun K : ℕ ↦ truncatedMaclaurinApprox p K x) atTop
      (𝓝 (∑ u ∈ Finset.range (p + 1), maclaurinTerm rationalExampleIntegrand u x)) := by
  have hsum :
      Tendsto
        (fun K : ℕ ↦
          ∑ u ∈ Finset.range (p + 1),
            iteratedDeriv u (fun t : ℝ ↦ t * rationalExampleIntegrand t) x *
              maclaurinKernelTrunc u K x)
        atTop
        (𝓝 (∑ u ∈ Finset.range (p + 1),
          iteratedDeriv u (fun t : ℝ ↦ t * rationalExampleIntegrand t) x *
            maclaurinKernel u x)) := by
    induction (Finset.range (p + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (tendsto_const_nhds.mul (tendsto_maclaurinKernelTrunc a hx)).add ih
  have hneg := hsum.neg
  simpa [truncatedMaclaurinApprox, maclaurinTerm_def, Finset.sum_neg_distrib] using hneg

/-- Iterated convergence of the doubly truncated difference `M_{p, K}(3 / 2) - M_{p, K}(1 / 2)`
to `∫_{1/2}^{3/2} x^5 / (x^7 + 1) dx` as `K → ∞` and then `p → ∞` (Section 3.3, line 418). -/
theorem tendsto_truncatedMaclaurinApprox_diff :
    (∀ p : ℕ,
      Tendsto
        (fun K : ℕ ↦ truncatedMaclaurinApprox p K (3 / 2) - truncatedMaclaurinApprox p K (1 / 2))
        atTop
        (𝓝 ((∑ u ∈ Finset.range (p + 1), maclaurinTerm rationalExampleIntegrand u (3 / 2)) -
          (∑ u ∈ Finset.range (p + 1), maclaurinTerm rationalExampleIntegrand u (1 / 2))))) ∧
    Tendsto
      (fun p : ℕ ↦
        (∑ u ∈ Finset.range (p + 1), maclaurinTerm rationalExampleIntegrand u (3 / 2)) -
          (∑ u ∈ Finset.range (p + 1), maclaurinTerm rationalExampleIntegrand u (1 / 2)))
      atTop
      (𝓝 (∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t)) := by
  have hx1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hx3 : (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun p ↦ (tendsto_truncatedMaclaurinApprox_inner p hx3).sub
    (tendsto_truncatedMaclaurinApprox_inner p hx1), ?_⟩
  have hs1 := (maclaurin_integral_rationalExample hx1).1.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hs3 := (maclaurin_integral_rationalExample hx3).1.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hdiff := hs3.sub hs1
  have hcont_f : ContinuousOn rationalExampleIntegrand (Icc (1 / 2 : ℝ) (3 / 2)) :=
    fun t ht ↦
      (continuousAt_rationalExampleIntegrand (lt_of_lt_of_le (by norm_num) ht.1)).continuousWithinAt
  have hint_split :
      (∫ t in (1 : ℝ)..(3 / 2), rationalExampleIntegrand t) -
        (∫ t in (1 : ℝ)..(1 / 2), rationalExampleIntegrand t) =
      ∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t := by
    have hsub1 : uIcc (1 / 2 : ℝ) 1 ⊆ Icc (1 / 2 : ℝ) (3 / 2) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      exact ⟨ht.1, by linarith [ht.2]⟩
    have hsub2 : uIcc (1 : ℝ) (3 / 2) ⊆ Icc (1 / 2 : ℝ) (3 / 2) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have h1 : IntervalIntegrable rationalExampleIntegrand MeasureTheory.volume (1 / 2) 1 :=
      (hcont_f.mono hsub1).intervalIntegrable
    have h2 : IntervalIntegrable rationalExampleIntegrand MeasureTheory.volume 1 (3 / 2) :=
      (hcont_f.mono hsub2).intervalIntegrable
    rw [intervalIntegral.integral_symm (1 / 2) 1, sub_neg_eq_add, add_comm,
      intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [hint_split] at hdiff
  exact hdiff

/-- First and second derivative identities for `rationalExampleIntegrand`. -/
private lemma hasDerivAt_rationalExample_and_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt rationalExampleIntegrand
        ((5 * t ^ 4 - 2 * t ^ 11) / (t ^ 7 + 1) ^ 2) t ∧
      HasDerivAt (fun s : ℝ ↦ (5 * s ^ 4 - 2 * s ^ 11) / (s ^ 7 + 1) ^ 2)
        ((20 * t ^ 3 - 72 * t ^ 10 + 6 * t ^ 17) / (t ^ 7 + 1) ^ 3) t := by
  have hden1 : t ^ 7 + 1 ≠ 0 := by positivity
  have hden2 : (t ^ 7 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  refine ⟨?_, ?_⟩
  · have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * t ^ 4) t := by
      simpa using hasDerivAt_pow 5 t
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 7 + 1) (7 * t ^ 6) t := by
      simpa using (hasDerivAt_pow 7 t).add_const (1 : ℝ)
    refine (hnum.div hden hden1).congr_deriv ?_
    field_simp [hden1]
    ring
  · have hnum : HasDerivAt (fun s : ℝ ↦ 5 * s ^ 4 - 2 * s ^ 11)
        (20 * t ^ 3 - 22 * t ^ 10) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 5 * s ^ 4) (5 * (4 * t ^ 3)) t :=
        (hasDerivAt_pow 4 t).const_mul 5
      have hb : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 11) (2 * (11 * t ^ 10)) t :=
        (hasDerivAt_pow 11 t).const_mul 2
      convert ha.sub hb using 1
      ring
    have hden : HasDerivAt (fun s : ℝ ↦ (s ^ 7 + 1) ^ 2)
        (2 * (t ^ 7 + 1) * (7 * t ^ 6)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 7 + 1) (7 * t ^ 6) t := by
        simpa using (hasDerivAt_pow 7 t).add_const (1 : ℝ)
      convert hd1.pow 2 using 1
      ring
    convert hnum.div hden hden2 using 1
    field_simp [hden1]
    ring

/-- Uniform second-derivative bound `|f''(t)| ≤ 98` on `[1/2, 3/2]` for
`f(t) = t^5 / (t^7 + 1)`. -/
private lemma abs_secondDeriv_rationalExample_le {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    |(20 * t ^ 3 - 72 * t ^ 10 + 6 * t ^ 17) / (t ^ 7 + 1) ^ 3| ≤ 98 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hden_pos : 0 < (t ^ 7 + 1) ^ 3 := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  by_cases ht1 : t ≤ 1
  · have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht1
    have ht10 : t ^ 10 ≤ 1 := pow_le_one₀ ht_pos.le ht1
    have ht17 : t ^ 17 ≤ 1 := pow_le_one₀ ht_pos.le ht1
    have h1 : (1 : ℝ) ≤ (t ^ 7 + 1) ^ 3 :=
      one_le_pow₀ (by linarith [pow_nonneg ht_pos.le 7])
    have habs : |20 * t ^ 3 - 72 * t ^ 10 + 6 * t ^ 17| ≤ 98 := by
      rw [abs_le]
      constructor <;>
        linarith [pow_nonneg ht_pos.le 3, pow_nonneg ht_pos.le 10, pow_nonneg ht_pos.le 17]
    linarith
  · push Not at ht1
    have ht_ge1 : 1 ≤ t := ht1.le
    have ht21_le : t ^ 21 ≤ (t ^ 7 + 1) ^ 3 := by
      have : (t ^ 7) ^ 3 ≤ (t ^ 7 + 1) ^ 3 := by gcongr; linarith
      calc
        t ^ 21 = (t ^ 7) ^ 3 := by ring
        _ ≤ (t ^ 7 + 1) ^ 3 := this
    have h3 : t ^ 3 ≤ t ^ 21 := pow_le_pow_right₀ ht_ge1 (by omega)
    have h10 : t ^ 10 ≤ t ^ 21 := pow_le_pow_right₀ ht_ge1 (by omega)
    have h17 : t ^ 17 ≤ t ^ 21 := pow_le_pow_right₀ ht_ge1 (by omega)
    have hnum_le : |20 * t ^ 3 - 72 * t ^ 10 + 6 * t ^ 17| ≤ 98 * t ^ 21 := by
      rw [abs_le]
      constructor <;>
        linarith [pow_nonneg ht_pos.le 3, pow_nonneg ht_pos.le 10, pow_nonneg ht_pos.le 17]
    linarith

/-- Symmetric-endpoint Mean Value Theorem on `uIcc a b`. -/
private lemma exists_hasDerivAt_eq_slope_uIcc (g g' : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b)
    (hcont : ContinuousOn g (uIcc a b))
    (hderiv : ∀ x ∈ interior (uIcc a b), HasDerivAt g (g' x) x) :
    ∃ c ∈ interior (uIcc a b), g' c = (g b - g a) / (b - a) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hu : uIcc a b = Icc a b := uIcc_of_le hlt.le
    rw [hu, interior_Icc] at hderiv ⊢
    rw [hu] at hcont
    exact exists_hasDerivAt_eq_slope g g' hlt hcont hderiv
  · exact (hab rfl).elim
  · have hu : uIcc a b = Icc b a := uIcc_of_ge hgt.le
    rw [hu, interior_Icc] at hderiv ⊢
    rw [hu] at hcont
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont hderiv
    refine ⟨c, hc, ?_⟩
    rw [hslope, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Midpoint-rule error bound `|∫_a^b f(t) dt - (b - a) * f((a + b) / 2)| ≤ 98 * (b - a)^3 / 12`
on any subinterval `[a, b] ⊆ [1/2, 3/2]`. -/
private lemma midpoint_error_rationalExample {a b : ℝ} (hab : a ≤ b)
    (ha : 1 / 2 ≤ a) (hb : b ≤ 3 / 2) :
    |(∫ t in a..b, rationalExampleIntegrand t) -
        (b - a) * rationalExampleIntegrand ((a + b) / 2)| ≤
      (49 / 6 : ℝ) * (b - a) ^ 3 := by
  let f := rationalExampleIntegrand
  let f' : ℝ → ℝ := fun s ↦ (5 * s ^ 4 - 2 * s ^ 11) / (s ^ 7 + 1) ^ 2
  let m : ℝ := (a + b) / 2
  have hm_mem : m ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hpoint : ∀ t ∈ Icc a b, |f t - f m - f' m * (t - m)| ≤ 98 * (t - m) ^ 2 := by
    intro t ht
    by_cases htm : t = m
    · simp [htm]
    · have hsub_Icc : uIcc m t ⊆ Icc (1 / 2 : ℝ) (3 / 2) := by
        intro s hs
        rw [mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [hm_mem.1], by linarith [ht.2]⟩
        · exact ⟨by linarith [ht.1], by linarith [hm_mem.2]⟩
      let g1 : ℝ → ℝ := fun s ↦ f s - f' m * s
      have hg1_deriv : ∀ s ∈ uIcc m t, HasDerivAt g1 (f' s - f' m) s := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (hsub_Icc hs).1
        refine ((hasDerivAt_rationalExample_and_deriv hs_pos).1.sub
          ((hasDerivAt_id' s).const_mul (f' m))).congr_deriv ?_
        ring
      have hcont1 : ContinuousOn g1 (uIcc m t) :=
        fun s hs ↦ (hg1_deriv s hs).continuousAt.continuousWithinAt
      have hhas1 : ∀ s ∈ interior (uIcc m t), HasDerivAt g1 (f' s - f' m) s :=
        fun s hs ↦ hg1_deriv s (interior_subset hs)
      obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope_uIcc g1 (fun s ↦ f' s - f' m)
        (Ne.symm htm) hcont1 hhas1
      have hc₁_uIcc : c₁ ∈ uIcc m t := interior_subset hc₁_mem
      have hc₁_bound : |c₁ - m| ≤ |t - m| := by
        rw [mem_uIcc] at hc₁_uIcc
        rcases hc₁_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hg1_slope : f t - f m - f' m * (t - m) = (f' c₁ - f' m) * (t - m) := by
        have h1 : g1 t - g1 m = (f' c₁ - f' m) * (t - m) :=
          (div_eq_iff (sub_ne_zero.mpr htm)).mp hc₁_eq.symm
        dsimp [g1] at h1
        linarith
      by_cases hc₁m : c₁ = m
      · rw [hg1_slope, hc₁m, sub_self, zero_mul, abs_zero]
        positivity
      · have hsub2_Icc : uIcc m c₁ ⊆ Icc (1 / 2 : ℝ) (3 / 2) := by
          intro s hs
          have hs_uIcc : s ∈ uIcc m t := by
            rw [mem_uIcc] at hs hc₁_uIcc ⊢
            rcases hc₁_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
              · exact Or.inl ⟨by linarith, by linarith⟩
              · exact Or.inl ⟨by linarith, by linarith⟩
            · rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
              · exact Or.inr ⟨by linarith, by linarith⟩
              · exact Or.inr ⟨by linarith, by linarith⟩
          exact hsub_Icc hs_uIcc
        let f'' : ℝ → ℝ := fun s ↦ (20 * s ^ 3 - 72 * s ^ 10 + 6 * s ^ 17) / (s ^ 7 + 1) ^ 3
        have hf'_deriv : ∀ s ∈ uIcc m c₁, HasDerivAt f' (f'' s) s := by
          intro s hs
          have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (hsub2_Icc hs).1
          exact (hasDerivAt_rationalExample_and_deriv hs_pos).2
        have hcont2 : ContinuousOn f' (uIcc m c₁) :=
          fun s hs ↦ (hf'_deriv s hs).continuousAt.continuousWithinAt
        have hhas2 : ∀ s ∈ interior (uIcc m c₁), HasDerivAt f' (f'' s) s :=
          fun s hs ↦ hf'_deriv s (interior_subset hs)
        obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope_uIcc f' f''
          (Ne.symm hc₁m) hcont2 hhas2
        have hc₂_Icc : c₂ ∈ Icc (1 / 2 : ℝ) (3 / 2) := hsub2_Icc (interior_subset hc₂_mem)
        have hf'_slope : f' c₁ - f' m = f'' c₂ * (c₁ - m) :=
          (div_eq_iff (sub_ne_zero.mpr hc₁m)).mp hc₂_eq.symm
        rw [hg1_slope, hf'_slope, abs_mul, abs_mul]
        calc
          |f'' c₂| * |c₁ - m| * |t - m| ≤ 98 * |t - m| * |t - m| := by
            gcongr
            exact abs_secondDeriv_rationalExample_le hc₂_Icc
          _ = 98 * (t - m) ^ 2 := by
            rw [mul_assoc, ← sq, sq_abs]
  have hf_int : IntervalIntegrable f MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (ha.trans ht.1)
    exact (continuousAt_rationalExampleIntegrand ht_pos).continuousWithinAt
  have hlin_int : IntervalIntegrable (fun t : ℝ ↦ f m + f' m * (t - m))
      MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hlin_val : (∫ t in a..b, (f m + f' m * (t - m))) = (b - a) * f m := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ f m * s + f' m * ((s - m) ^ 2 / 2))
          (f m + f' m * (t - m)) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ f m * s) (f m) t := by
        simpa using (hasDerivAt_id t).const_mul (f m)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f' m * ((s - m) ^ 2 / 2)) (f' m * (t - m)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ (s - m) ^ 2) (2 * (t - m)) t := by
          convert (((hasDerivAt_id' t).sub_const m).fun_pow 2) using 1
          norm_num
        convert (hp.div_const 2).const_mul (f' m) using 1
        ring
      exact hd1.add hd2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int
    rw [hftc]
    dsimp [m]
    ring
  have hdom_int : IntervalIntegrable (fun t : ℝ ↦ 98 * (t - m) ^ 2) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hdom_val : (∫ t in a..b, 98 * (t - m) ^ 2) = (49 / 6 : ℝ) * (b - a) ^ 3 := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ (98 / 3 : ℝ) * (s - m) ^ 3) (98 * (t - m) ^ 2) t := by
      intro t _
      have hp : HasDerivAt (fun s : ℝ ↦ (s - m) ^ 3) (3 * (t - m) ^ 2) t := by
        convert (((hasDerivAt_id' t).sub_const m).fun_pow 3) using 1
        norm_num
      convert hp.const_mul (98 / 3 : ℝ) using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hdom_int
    rw [hftc]
    dsimp [m]
    ring
  rw [← hlin_val, ← intervalIntegral.integral_sub hf_int hlin_int]
  have hnorm_le :
      ‖∫ t in a..b, (f t - (f m + f' m * (t - m)))‖ ≤ ∫ t in a..b, 98 * (t - m) ^ 2 :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun t ht ↦ ?_) hdom_int
  · rw [Real.norm_eq_abs, hdom_val] at hnorm_le
    exact hnorm_le
  · rw [Real.norm_eq_abs]
    have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hsub := hpoint t ht_Icc
    simpa [sub_sub] using hsub

/-- Quantitative accuracy of the definite integral `∫_{1/2}^{3/2} x^5 / (x^7 + 1) dx ≈ 0.3698`
reported in Subsection 3.3 (line 412). -/
theorem integral_rationalExample_bounds :
    |(∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t) - 0.3698| < 0.001 := by
  let N : ℕ := 100
  let step : ℝ := 1 / (N : ℝ)
  let pt : ℕ → ℝ := fun k ↦ 1 / 2 + (k : ℝ) * step
  let mid : ℕ → ℝ := fun k ↦ (pt k + pt (k + 1)) / 2
  let term : ℕ → ℝ := fun k ↦ step * rationalExampleIntegrand (mid k)
  let approx : ℝ := ∑ k ∈ Finset.range N, term k
  have hsplit :
      (∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t) =
        ∑ k ∈ Finset.range N, ∫ t in pt k..pt (k + 1), rationalExampleIntegrand t := by
    have htele :
        ∀ m : ℕ,
          (∑ k ∈ Finset.range m, ∫ t in pt k..pt (k + 1), rationalExampleIntegrand t) =
            ∫ t in pt 0..pt m, rationalExampleIntegrand t := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have hi1 :
            IntervalIntegrable rationalExampleIntegrand MeasureTheory.volume (pt 0) (pt m) := by
          have hp0m : pt 0 ≤ pt m := by
            dsimp [pt, step]
            linarith [show (0 : ℝ) ≤ (m : ℝ) * (1 / (N : ℝ)) by positivity]
          refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
          rw [uIcc_of_le hp0m] at ht
          have ht_pos : 0 < t := by dsimp [pt] at ht; linarith [ht.1]
          exact (continuousAt_rationalExampleIntegrand ht_pos).continuousWithinAt
        have hi2 : IntervalIntegrable rationalExampleIntegrand MeasureTheory.volume
            (pt m) (pt (m + 1)) := by
          have hpm_le : pt m ≤ pt (m + 1) := by
            dsimp [pt, step]
            push_cast
            linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
          refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
          rw [uIcc_of_le hpm_le] at ht
          have ht_pos : 0 < t := by
            dsimp [pt, step] at ht
            have : 0 ≤ (m : ℝ) * (1 / (N : ℝ)) := by positivity
            linarith [ht.1]
          exact (continuousAt_rationalExampleIntegrand ht_pos).continuousWithinAt
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h0 : pt 0 = 1 / 2 := by simp [pt]
    have hN_eq : pt N = 3 / 2 := by
      dsimp [pt, step, N]
      norm_num
    rw [← h0, ← hN_eq, htele N]
  have herr_sum :
      |(∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t) - approx| ≤
        (N : ℝ) * ((49 / 6 : ℝ) * step ^ 3) := by
    rw [hsplit]
    dsimp [approx, term]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range N,
          ((∫ t in pt k..pt (k + 1), rationalExampleIntegrand t) -
            step * rationalExampleIntegrand (mid k))| ≤
          ∑ k ∈ Finset.range N,
            |(∫ t in pt k..pt (k + 1), rationalExampleIntegrand t) -
              step * rationalExampleIntegrand (mid k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (49 / 6 : ℝ) * step ^ 3 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hdiff_pt : pt (k + 1) - pt k = step := by
            dsimp [pt]
            push_cast
            ring
          have hab : pt k ≤ pt (k + 1) := by
            dsimp [pt, step]
            push_cast
            linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
          have ha : 1 / 2 ≤ pt k := by
            dsimp [pt, step]
            linarith [show (0 : ℝ) ≤ (k : ℝ) * (1 / (N : ℝ)) by positivity]
          have hb : pt (k + 1) ≤ 3 / 2 := by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_lt
            have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; norm_num
            have hdiv : ((k + 1 : ℕ) : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
              rw [mul_one_div, div_le_one hN_pos]
              exact hk1
            dsimp [pt, step]
            linarith
          have hm_err := midpoint_error_rationalExample hab ha hb
          rwa [hdiff_pt] at hm_err
      _ = (N : ℝ) * ((49 / 6 : ℝ) * step ^ 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hchunk : ∀ b : ℕ,
      (∑ k ∈ Finset.range (b + 10), term k) =
        (∑ k ∈ Finset.range b, term k) + ∑ j ∈ Finset.range 10, term (b + j) :=
    fun b ↦ Finset.sum_range_add term b 10
  have happrox_num : |approx - 0.3698| < 0.0001 := by
    dsimp [approx]
    change |∑ k ∈ Finset.range 100, term k - 0.3698| < 0.0001
    rw [show (100 : ℕ) = 90 + 10 from rfl, hchunk 90,
      show (90 : ℕ) = 80 + 10 from rfl, hchunk 80,
      show (80 : ℕ) = 70 + 10 from rfl, hchunk 70,
      show (70 : ℕ) = 60 + 10 from rfl, hchunk 60,
      show (60 : ℕ) = 50 + 10 from rfl, hchunk 50,
      show (50 : ℕ) = 40 + 10 from rfl, hchunk 40,
      show (40 : ℕ) = 30 + 10 from rfl, hchunk 30,
      show (30 : ℕ) = 20 + 10 from rfl, hchunk 20,
      show (20 : ℕ) = 10 + 10 from rfl, hchunk 10]
    dsimp [term, mid, pt, step, rationalExampleIntegrand, N]
    rw [abs_lt]
    constructor <;> norm_num [Finset.sum_range_succ]
  have herr_num : (N : ℝ) * ((49 / 6 : ℝ) * step ^ 3) < 0.0009 := by
    dsimp [step, N]
    norm_num
  have htri := abs_add_le ((∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t) - approx)
    (approx - 0.3698)
  have hsub_eq :
      ((∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t) - approx) + (approx - 0.3698) =
        (∫ t in (1 / 2 : ℝ)..(3 / 2), rationalExampleIntegrand t) - 0.3698 := by ring
  rw [hsub_eq] at htri
  linarith

/-- Recursive sum over `0, ..., n - 1` in `ℚ`, agreeing with `Finset.sum (Finset.range n)`. -/
private def sumRangeQ : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumRangeQ n f + f n

private lemma sumRangeQ_eq_sum (n : ℕ) (f : ℕ → ℚ) :
    (sumRangeQ n f : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumRangeQ]
  | succ n ih => simp [sumRangeQ, ih, Finset.sum_range_succ]

private lemma sumRangeQ_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i < n, f i = g i) :
    sumRangeQ n f = sumRangeQ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumRangeQ, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Recursive rising product `∏_{v=1}^{u+1} (n + v)` in `ℚ`. -/
private def risingProdQ (n : ℕ) : ℕ → ℚ
  | 0 => ((n + 1 : ℕ) : ℚ)
  | u + 1 => risingProdQ n u * ((n + u + 2 : ℕ) : ℚ)

private lemma risingProdQ_eq_prod (n u : ℕ) :
    (risingProdQ n u : ℝ) = ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) := by
  induction u with
  | zero => simp [risingProdQ]
  | succ u ih =>
    conv_rhs => rw [Finset.prod_Icc_succ_top (by omega)]
    rw [risingProdQ, Rat.cast_mul, ih]; push_cast; ring

/-- Structurally recursive exact rational table for
`iteratedDeriv j (fun t ↦ t ^ 6 / (t ^ 7 + 1)) x` for `j ≤ m`. -/
private def ratExDerivAux (x : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => x ^ 6 / (x ^ 7 + 1)
  | m + 1, j =>
      if j ≤ m then ratExDerivAux x m j
      else
        (((6 : ℕ).descFactorial (m + 1) : ℚ) * x ^ (6 - (m + 1)) -
          sumRangeQ (m + 1) fun i ↦
            ((m + 1).choose i : ℚ) * ratExDerivAux x m i *
              (((7 : ℕ).descFactorial (m + 1 - i) : ℚ) * x ^ (7 - (m + 1 - i)))) /
          (x ^ 7 + 1)

private lemma ratExDerivAux_stable (x : ℚ) {m j : ℕ} (hjm : j ≤ m) :
    ratExDerivAux x m j = ratExDerivAux x j j := by
  induction m with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjm; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · rfl
    · have hle : j ≤ m := Nat.lt_succ_iff.mp hlt
      simp only [ratExDerivAux, hle, ↓reduceIte]; exact ih hle

/-- Exact rational formula for `iteratedDeriv k (fun t ↦ t ^ 6 / (t ^ 7 + 1)) x`. -/
private def ratExDerivQ (x : ℚ) (k : ℕ) : ℚ :=
  ratExDerivAux x k k

private lemma ratExDerivQ_succ (x : ℚ) (m : ℕ) :
    ratExDerivQ x (m + 1) =
      (((6 : ℕ).descFactorial (m + 1) : ℚ) * x ^ (6 - (m + 1)) -
        sumRangeQ (m + 1) fun i ↦
          ((m + 1).choose i : ℚ) * ratExDerivQ x i *
            (((7 : ℕ).descFactorial (m + 1 - i) : ℚ) * x ^ (7 - (m + 1 - i)))) /
        (x ^ 7 + 1) := by
  have hnot : ¬ (m + 1 ≤ m) := by omega
  dsimp [ratExDerivQ]
  simp only [ratExDerivAux, hnot, ↓reduceIte]
  congr 2
  exact sumRangeQ_congr fun i hi ↦ by rw [ratExDerivAux_stable x (Nat.lt_succ_iff.mp hi)]

private lemma iteratedDeriv_ratEx_eq_cast {x : ℚ} (hx : 0 < x) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t * rationalExampleIntegrand t) (x : ℝ) =
      (ratExDerivQ x k : ℝ) := by
  have hfn_eq : (fun t : ℝ ↦ t * rationalExampleIntegrand t) = fun t : ℝ ↦ t ^ 6 / (t ^ 7 + 1) := by
    funext t; dsimp [rationalExampleIntegrand]; ring
  rw [hfn_eq]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp only [iteratedDeriv_zero, ratExDerivQ, ratExDerivAux]; push_cast; rfl
    | succ m =>
      let g : ℝ → ℝ := fun t ↦ t ^ 6 / (t ^ 7 + 1)
      let q : ℝ → ℝ := fun t ↦ t ^ 7 + 1
      let n : ℝ → ℝ := fun t ↦ t ^ 6
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hq_ne : q (x : ℝ) ≠ 0 := by dsimp [q]; positivity
      have hg_cd : ContDiffAt ℝ (m + 1 : ℕ) g (x : ℝ) := by
        dsimp [g]; fun_prop (disch := positivity)
      have hq_cd : ContDiffAt ℝ (m + 1 : ℕ) q (x : ℝ) := by dsimp [q]; fun_prop
      have hev : (fun t ↦ g t * q t) =ᶠ[𝓝 (x : ℝ)] n := by
        filter_upwards [ContinuousAt.eventually_ne (by fun_prop) hq_ne] with t ht
        exact div_mul_cancel₀ _ ht
      have hmul := hev.iteratedDeriv_eq (m + 1)
      rw [iteratedDeriv_fun_mul hg_cd hq_cd, Finset.sum_range_succ, Nat.choose_self,
        Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hmul
      have hn_deriv :
          iteratedDeriv (m + 1) n (x : ℝ) =
            ((6 - m : ℕ) * (6 : ℕ).descFactorial m : ℝ) * (x : ℝ) ^ (6 - (m + 1)) := by
        dsimp [n]; rw [iteratedDeriv_pow, Nat.descFactorial_succ]; push_cast; rfl
      have hsum_eq :
          (∑ i ∈ Finset.range (m + 1),
              (((m + 1).choose i : ℝ) * iteratedDeriv i g (x : ℝ) *
                iteratedDeriv (m + 1 - i) q (x : ℝ))) =
            (sumRangeQ (m + 1) (fun i ↦
              ((m + 1).choose i : ℚ) * ratExDerivQ x i *
                (((7 : ℕ).descFactorial (m + 1 - i) : ℚ) * x ^ (7 - (m + 1 - i)))) : ℝ) := by
        rw [sumRangeQ_eq_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m + 1 := Finset.mem_range.mp hi
        have hq_i :
            iteratedDeriv (m + 1 - i) q (x : ℝ) =
              ((7 : ℕ).descFactorial (m + 1 - i) : ℝ) * (x : ℝ) ^ (7 - (m + 1 - i)) := by
          have hq_shift : q = fun t : ℝ ↦ 1 + t ^ 7 := by funext t; dsimp [q]; ring
          rw [hq_shift, iteratedDeriv_const_add (by omega : 0 < m + 1 - i) (1 : ℝ),
            iteratedDeriv_pow]
        rw [ih i him, hq_i]; push_cast; ring
      have hsolve :
          iteratedDeriv (m + 1) g (x : ℝ) * q (x : ℝ) =
            iteratedDeriv (m + 1) n (x : ℝ) -
              ∑ i ∈ Finset.range (m + 1),
                (((m + 1).choose i : ℝ) * iteratedDeriv i g (x : ℝ) *
                  iteratedDeriv (m + 1 - i) q (x : ℝ)) := by linarith [hmul]
      rw [eq_div_of_mul_eq hq_ne hsolve, hn_deriv, hsum_eq, ratExDerivQ_succ]
      dsimp [q]; push_cast; rfl

/-- Exact rational formula for `maclaurinKernelTrunc u K x`. -/
private def maclaurinKernelTruncQ (u K : ℕ) (x : ℚ) : ℚ :=
  sumRangeQ (K + 1) fun n ↦ (1 - x) ^ (n + u + 1) / risingProdQ n u

/-- Exact rational formula for `truncatedMaclaurinApprox p K x`. -/
private def truncatedMaclaurinApproxQ (p K : ℕ) (x : ℚ) : ℚ :=
  -sumRangeQ (p + 1) fun u ↦ ratExDerivQ x u * maclaurinKernelTruncQ u K x

private lemma truncatedMaclaurinApprox_eq_cast (p K : ℕ) {x : ℚ} (hx : 0 < x) :
    truncatedMaclaurinApprox p K (x : ℝ) = (truncatedMaclaurinApproxQ p K x : ℝ) := by
  rw [truncatedMaclaurinApprox, truncatedMaclaurinApproxQ, Rat.cast_neg, sumRangeQ_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Rat.cast_mul, iteratedDeriv_ratEx_eq_cast hx u, maclaurinKernelTrunc_def,
    maclaurinKernelTruncQ, sumRangeQ_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, risingProdQ_eq_prod]

/-- Exact rational values of the seven partial-sum difference rows `M_{p, 10}(3/2) - M_{p, 10}(1/2)`
for `p = 0, ..., 6` in the numerical table of Subsection 3.3 (`main.tex:419-439`). -/
theorem truncatedMaclaurinApprox_table_exact :
    (truncatedMaclaurinApprox 0 10 (3 / 2) - truncatedMaclaurinApprox 0 10 (1 / 2) =
        ((35247600643 / 132450595200 : ℚ) : ℝ)) ∧
      (truncatedMaclaurinApprox 1 10 (3 / 2) - truncatedMaclaurinApprox 1 10 (1 / 2) =
        ((50985781744779227 / 158217533990208000 : ℚ) : ℝ)) ∧
      (truncatedMaclaurinApprox 2 10 (3 / 2) - truncatedMaclaurinApprox 2 10 (1 / 2) =
        ((439201729910845109582687 / 1228481624842309918080000 : ℚ) : ℝ)) ∧
      (truncatedMaclaurinApprox 3 10 (3 / 2) - truncatedMaclaurinApprox 3 10 (1 / 2) =
        ((169830746364200068828958701 / 440946646676422142290650000 : ℚ) : ℝ)) ∧
      (truncatedMaclaurinApprox 4 10 (3 / 2) - truncatedMaclaurinApprox 4 10 (1 / 2) =
        ((431852472976047524363259974720993 /
          1095595087227374876171895946080000 : ℚ) : ℝ)) ∧
      (truncatedMaclaurinApprox 5 10 (3 / 2) - truncatedMaclaurinApprox 5 10 (1 / 2) =
        ((722129917332902738607439505720504013673 /
          1869617364995126263689109404900576000000 : ℚ) : ℝ)) ∧
      (truncatedMaclaurinApprox 6 10 (3 / 2) - truncatedMaclaurinApprox 6 10 (1 / 2) =
        ((2917878512955685025831067184993889446257420601 /
          7816664545134473444595160619854769192640000000 : ℚ) : ℝ)) := by
  have hd0a : ratExDerivQ (1 / 2) 0 = 2 / 129 := by norm_num [ratExDerivQ, ratExDerivAux]
  have hd1a : ratExDerivQ (1 / 2) 1 = 3068 / 16641 := by
    rw [ratExDerivQ_succ]; norm_num [sumRangeQ, hd0a, Nat.descFactorial_succ]
  have hd2a : ratExDerivQ (1 / 2) 2 = 3864592 / 2146689 := by
    rw [ratExDerivQ_succ]; norm_num [sumRangeQ, hd0a, hd1a, Nat.descFactorial_succ]
  have hd3a : ratExDerivQ (1 / 2) 3 = 1234649056 / 92307627 := by
    rw [ratExDerivQ_succ]; norm_num [sumRangeQ, hd0a, hd1a, hd2a, Nat.descFactorial_succ]
  have hd4a : ratExDerivQ (1 / 2) 4 = 693140029696 / 11907683883 := by
    rw [ratExDerivQ_succ]
    norm_num [sumRangeQ, hd0a, hd1a, hd2a, hd3a, Nat.descFactorial_succ, Nat.choose]
  have hd5a : ratExDerivQ (1 / 2) 5 = -289941366376960 / 1536091220907 := by
    rw [ratExDerivQ_succ]
    norm_num [sumRangeQ, hd0a, hd1a, hd2a, hd3a, hd4a, Nat.descFactorial_succ, Nat.choose]
  have hd6a : ratExDerivQ (1 / 2) 6 = -483981696262461440 / 66051922499001 := by
    rw [ratExDerivQ_succ]
    norm_num [sumRangeQ, hd0a, hd1a, hd2a, hd3a, hd4a, hd5a, Nat.descFactorial_succ, Nat.choose]
  have hd0b : ratExDerivQ (3 / 2) 0 = 1458 / 2315 := by norm_num [ratExDerivQ, ratExDerivAux]
  have hd1b : ratExDerivQ (3 / 2) 1 = -1379268 / 5359225 := by
    rw [ratExDerivQ_succ]; norm_num [sumRangeQ, hd0b, Nat.descFactorial_succ]
  have hd2b : ratExDerivQ (3 / 2) 2 = -5455070064 / 12406605875 := by
    rw [ratExDerivQ_succ]; norm_num [sumRangeQ, hd0b, hd1b, Nat.descFactorial_succ]
  have hd3b : ratExDerivQ (3 / 2) 3 = 137940436773792 / 28721292600625 := by
    rw [ratExDerivQ_succ]; norm_num [sumRangeQ, hd0b, hd1b, hd2b, Nat.descFactorial_succ]
  have hd4b : ratExDerivQ (3 / 2) 4 = -2100751047611405568 / 66489792370446875 := by
    rw [ratExDerivQ_succ]
    norm_num [sumRangeQ, hd0b, hd1b, hd2b, hd3b, Nat.descFactorial_succ, Nat.choose]
  have hd5b : ratExDerivQ (3 / 2) 5 = 5293611674845067155968 / 30784773867516903125 := by
    rw [ratExDerivQ_succ]
    norm_num [sumRangeQ, hd0b, hd1b, hd2b, hd3b, hd4b, Nat.descFactorial_succ, Nat.choose]
  have hd6b : ratExDerivQ (3 / 2) 6 = -38685767334428541662558208 / 71266751503301630734375 := by
    rw [ratExDerivQ_succ]
    norm_num [sumRangeQ, hd0b, hd1b, hd2b, hd3b, hd4b, hd5b, Nat.descFactorial_succ, Nat.choose]
  have hcast : ∀ p : ℕ,
      truncatedMaclaurinApprox p 10 (3 / 2 : ℝ) - truncatedMaclaurinApprox p 10 (1 / 2 : ℝ) =
        ((truncatedMaclaurinApproxQ p 10 (3 / 2) -
          truncatedMaclaurinApproxQ p 10 (1 / 2) : ℚ) : ℝ) := by
    intro p
    rw [show (3 / 2 : ℝ) = ((3 / 2 : ℚ) : ℝ) by norm_num,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
      truncatedMaclaurinApprox_eq_cast p 10 (by norm_num),
      truncatedMaclaurinApprox_eq_cast p 10 (by norm_num), ← Rat.cast_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hcast]; congr 1
      norm_num [truncatedMaclaurinApproxQ, sumRangeQ, maclaurinKernelTruncQ, risingProdQ,
        hd0a, hd1a, hd2a, hd3a, hd4a, hd5a, hd6a, hd0b, hd1b, hd2b, hd3b, hd4b, hd5b, hd6b]

/-- Rounded 4-decimal-place verification of all seven partial-sum rows `p = 0, ..., 6`
(`K = 10`) in the numerical table of Subsection 3.3 (`main.tex:419-439`). Note that at `p = 1` the
exact value `≈ 0.32225115` rounds to `0.3223` (whereas `main.tex:426` prints `0.3222`). -/
theorem truncatedMaclaurinApprox_table :
    |(truncatedMaclaurinApprox 0 10 (3/2) - truncatedMaclaurinApprox 0 10 (1/2)) - 0.2661| < 5e-5 ∧
    |(truncatedMaclaurinApprox 1 10 (3/2) - truncatedMaclaurinApprox 1 10 (1/2)) - 0.3223| < 5e-5 ∧
    |(truncatedMaclaurinApprox 2 10 (3/2) - truncatedMaclaurinApprox 2 10 (1/2)) - 0.3575| < 5e-5 ∧
    |(truncatedMaclaurinApprox 3 10 (3/2) - truncatedMaclaurinApprox 3 10 (1/2)) - 0.3852| < 5e-5 ∧
    |(truncatedMaclaurinApprox 4 10 (3/2) - truncatedMaclaurinApprox 4 10 (1/2)) - 0.3942| < 5e-5 ∧
    |(truncatedMaclaurinApprox 5 10 (3/2) - truncatedMaclaurinApprox 5 10 (1/2)) - 0.3862| < 5e-5 ∧
    |(truncatedMaclaurinApprox 6 10 (3/2) - truncatedMaclaurinApprox 6 10 (1/2)) - 0.3733| < 5e-5 :=
  by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := truncatedMaclaurinApprox_table_exact
  rw [h0, h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2201_12717
