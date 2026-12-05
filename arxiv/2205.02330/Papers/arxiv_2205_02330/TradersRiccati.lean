module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riccati System and Expectation ODEs for the Linear-Quadratic Trader's MFCG

This module formalizes the deterministic Riccati equations, characteristic roots, expectation
ODEs, decoupling shift, integrating factor, and benchmark parameter witness for the finite-horizon
linear-quadratic Trader's Problem from Section 5.2 and Appendix B.2 of Angiuli, Detering, Fouque,
Laurière, and Lin (`arXiv:2205.02330v1`):

1. **Parameters and Riccati constants**: `TraderLQParams` (`cAlpha`, `cX`, `cH`, `cG`, `σ`, `T`),
   Riccati auxiliary constants `traderB`, `traderC`, `traderD`, `traderR`, `traderDeltaPlus`,
   `traderDeltaMinus`, and their positivity and Vieta identities.
2. **Expectation Riccati ODE and coupled mean system**: the explicit closed-form Riccati solution
   `traderEtaBar` (with denominator negativity, terminal value, nonnegativity, and exact ODE),
   together with `traderMeanX` and `traderMeanY` solving the coupled expectation ODE system.
3. **Centered Riccati, decoupling shift, and integrating factor**: `traderEta`, `traderPsi`,
   `traderPhi`, their exact ODEs, closed-form log-integral identity, and variation-of-constants
   formula.
4. **Benchmark parameter witness**: `benchmarkTraderLQParams` instantiating the numerical benchmark
   `(c_α = 1, c_X = 0.75, c_h = 1.25, c_g = 1, σ = 0.75, T = 1)` and verifying all positivity and
   nondegeneracy conditions simultaneously.

## Main declarations

* `Papers.arxiv_2205_02330.TraderLQParams`, `traderB`, `traderC`, `traderD`, `traderR`,
  `traderDeltaPlus`, `traderDeltaMinus`, `traderR_pos`, `traderDeltaPlus_pos`,
  `traderDeltaMinus_neg`, `traderDeltaPlus_add_traderDeltaMinus`,
  `traderDeltaPlus_mul_traderDeltaMinus`
* `Papers.arxiv_2205_02330.traderEtaBarNum`, `traderEtaBarDen`, `traderEtaBar`,
  `traderEtaBarDen_neg`, `traderEtaBar_terminal`, `traderEtaBar_nonneg`,
  `hasDerivAt_traderEtaBar`, `continuousOn_traderEtaBar`, `traderMeanX`, `traderMeanY`,
  `traderMeanX_zero`, `traderMeanY_terminal`, `hasDerivAt_traderMeanX`, `hasDerivAt_traderMeanY`
* `Papers.arxiv_2205_02330.traderEta`, `traderPsi`, `traderPhi`, `traderEta_denom_pos`,
  `traderEta_terminal`, `traderEta_nonneg`, `hasDerivAt_traderEta`, `traderPsi_terminal`,
  `hasDerivAt_traderPsi`, `traderPhi_zero`, `traderPhi_pos`, `hasDerivAt_traderPhi`,
  `intervalIntegral_traderEta_div_eq_log`, `traderPhi_div_eq_exp_neg_integral`,
  `traderMeanX_eq_variation_of_constants`
* `Papers.arxiv_2205_02330.benchmarkTraderLQParams`, `benchmarkTraderLQParams_traderR`,
  `benchmarkTraderLQParams_pos`, `benchmarkTraderLQParams_traderEtaBarDen_neg`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v1`):
  *  (Section 5.2): LQ parameters (`TraderLQParams`) and benchmark parameters
    (`benchmarkTraderLQParams`).
  *  (Appendix B.2): Riccati constants, `traderEtaBar`, coupled mean
    ODE `(traderMeanX, traderMeanY)`, centered Riccati `traderEta`, shift `traderPsi`, and
    integrating factor `traderPhi`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02330

open MeasureTheory Filter Set
open scoped Topology

/-! ### 1. Parameters and Riccati / ODE Constants -/

/-- Parameters for the finite-horizon linear-quadratic trader's mixed mean field control game:
control cost `cAlpha`, group-inventory running penalty `cX`, permanent price impact `cH`, terminal
liquidation penalty `cG`, inventory volatility `σ`, and time horizon `T`. -/
@[ext]
structure TraderLQParams where
  /-- Quadratic trading-rate cost coefficient `c_α`. -/
  cAlpha : ℝ
  /-- Quadratic group-mean inventory penalty coefficient `c_X`. -/
  cX : ℝ
  /-- Linear permanent price-impact coefficient `c_h`. -/
  cH : ℝ
  /-- Quadratic terminal inventory penalty coefficient `c_g`. -/
  cG : ℝ
  /-- Inventory diffusion volatility `σ`. -/
  σ : ℝ
  /-- Finite time horizon `T`. -/
  T : ℝ

/-- Riccati quadratic coefficient `B = 1 / c_α`. -/
def traderB (p : TraderLQParams) : ℝ := 1 / p.cAlpha
theorem traderB_def (p : TraderLQParams) : traderB p = 1 / p.cAlpha := rfl

/-- Riccati constant term `C = c_X`. -/
def traderC (p : TraderLQParams) : ℝ := p.cX
theorem traderC_def (p : TraderLQParams) : traderC p = p.cX := rfl

/-- Half-linear Riccati coefficient `D = -c_h / (2 c_α)`. -/
def traderD (p : TraderLQParams) : ℝ := -p.cH / (2 * p.cAlpha)
theorem traderD_def (p : TraderLQParams) : traderD p = -p.cH / (2 * p.cAlpha) := rfl

/-- Riccati discriminant `R = D² + B C`. -/
def traderR (p : TraderLQParams) : ℝ := (traderD p) ^ 2 + traderB p * traderC p
theorem traderR_def (p : TraderLQParams) :
    traderR p = (traderD p) ^ 2 + traderB p * traderC p := rfl

/-- Positive characteristic root `δ⁺ = -D + √R`. -/
def traderDeltaPlus (p : TraderLQParams) : ℝ := -traderD p + Real.sqrt (traderR p)
theorem traderDeltaPlus_def (p : TraderLQParams) :
    traderDeltaPlus p = -traderD p + Real.sqrt (traderR p) := rfl

/-- Negative characteristic root `δ⁻ = -D - √R`. -/
def traderDeltaMinus (p : TraderLQParams) : ℝ := -traderD p - Real.sqrt (traderR p)
theorem traderDeltaMinus_def (p : TraderLQParams) :
    traderDeltaMinus p = -traderD p - Real.sqrt (traderR p) := rfl

/-- When `c_α > 0` and `c_X > 0`, the Riccati discriminant `R = D² + B C` is strictly positive. -/
theorem traderR_pos {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) : 0 < traderR p := by
  rw [traderR_def, traderB_def, traderC_def]
  have h1 : 0 ≤ (traderD p) ^ 2 := sq_nonneg _
  have h2 : 0 < 1 / p.cAlpha * p.cX := by positivity
  linarith

private lemma abs_traderD_lt_sqrt_traderR {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) : |traderD p| < Real.sqrt (traderR p) := by
  have hBC : 0 < traderB p * traderC p := by rw [traderB_def, traderC_def]; positivity
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [traderR_def]; linarith)

/-- When `c_α > 0` and `c_X > 0`, the larger root `δ⁺` is strictly positive. -/
theorem traderDeltaPlus_pos {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) :
    0 < traderDeltaPlus p := by
  rw [traderDeltaPlus_def]
  have hlt := abs_traderD_lt_sqrt_traderR hα hX
  linarith [(abs_lt.mp hlt).2]

/-- When `c_α > 0` and `c_X > 0`, the smaller root `δ⁻` is strictly negative. -/
theorem traderDeltaMinus_neg {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) :
    traderDeltaMinus p < 0 := by
  rw [traderDeltaMinus_def]
  have hlt := abs_traderD_lt_sqrt_traderR hα hX
  linarith [(abs_lt.mp hlt).1]

/-- Vieta sum identity: `δ⁺ + δ⁻ = c_h / c_α` for `c_α ≠ 0`. -/
theorem traderDeltaPlus_add_traderDeltaMinus {p : TraderLQParams} (hα : p.cAlpha ≠ 0) :
    traderDeltaPlus p + traderDeltaMinus p = p.cH / p.cAlpha := by
  rw [traderDeltaPlus_def, traderDeltaMinus_def, traderD_def]; field_simp; ring

/-- Vieta product identity: `δ⁺ * δ⁻ = -c_X / c_α` when `c_α > 0` and `c_X > 0`. -/
theorem traderDeltaPlus_mul_traderDeltaMinus {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) :
    traderDeltaPlus p * traderDeltaMinus p = -p.cX / p.cAlpha := by
  rw [traderDeltaPlus_def, traderDeltaMinus_def]
  have hsq : Real.sqrt (traderR p) * Real.sqrt (traderR p) = traderR p :=
    Real.mul_self_sqrt (traderR_pos hα hX).le
  calc (-traderD p + Real.sqrt (traderR p)) * (-traderD p - Real.sqrt (traderR p))
      = (traderD p) ^ 2 - Real.sqrt (traderR p) * Real.sqrt (traderR p) := by ring
    _ = (traderD p) ^ 2 - traderR p := by rw [hsq]
    _ = -(traderB p * traderC p) := by rw [traderR_def]; ring
    _ = -p.cX / p.cAlpha := by rw [traderB_def, traderC_def]; field_simp

/-! ### 2. Expectation Riccati Function `traderEtaBar` and Coupled Mean ODE -/

/-- Numerator of the closed-form expectation Riccati solution `η̄(t)`. -/
def traderEtaBarNum (p : TraderLQParams) (t : ℝ) : ℝ :=
  -traderC p * (Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - 1) -
    p.cG * (traderDeltaPlus p * Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) -
      traderDeltaMinus p)

theorem traderEtaBarNum_def (p : TraderLQParams) (t : ℝ) :
    traderEtaBarNum p t =
      -traderC p * (Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - 1) -
        p.cG * (traderDeltaPlus p *
          Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) -
          traderDeltaMinus p) := rfl

/-- Denominator of the closed-form expectation Riccati solution `η̄(t)`. -/
def traderEtaBarDen (p : TraderLQParams) (t : ℝ) : ℝ :=
  (traderDeltaMinus p * Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) -
      traderDeltaPlus p) -
    p.cG * traderB p * (Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - 1)

theorem traderEtaBarDen_def (p : TraderLQParams) (t : ℝ) :
    traderEtaBarDen p t =
      (traderDeltaMinus p * Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) -
          traderDeltaPlus p) -
        p.cG * traderB p *
          (Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - 1) := rfl

/-- Closed-form expectation Riccati coefficient `η̄(t)` solving
`η̄'(t) = (1 / c_α) η̄(t)² - (c_h / c_α) η̄(t) - c_X` with `η̄(T) = c_g`. -/
def traderEtaBar (p : TraderLQParams) (t : ℝ) : ℝ := traderEtaBarNum p t / traderEtaBarDen p t
theorem traderEtaBar_def (p : TraderLQParams) (t : ℝ) :
    traderEtaBar p t = traderEtaBarNum p t / traderEtaBarDen p t := rfl

/-- For `c_α > 0`, `c_X > 0`, `c_g ≥ 0`, and `t ≤ T`, the denominator `traderEtaBarDen p t` is
strictly negative (in particular, nowhere vanishing on `(-∞, T]`). -/
theorem traderEtaBarDen_neg {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) {t : ℝ} (ht : t ≤ p.T) : traderEtaBarDen p t < 0 := by
  rw [traderEtaBarDen_def]
  have hdp := traderDeltaPlus_pos hα hX
  have hdm := traderDeltaMinus_neg hα hX
  have hexp_ge : 1 ≤ Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr ht))
  have hB : 0 < traderB p := by rw [traderB_def]; positivity
  have hterm1 : traderDeltaMinus p *
      Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) < 0 :=
    mul_neg_of_neg_of_pos hdm (Real.exp_pos _)
  have hterm2 : 0 ≤ p.cG * traderB p *
      (Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - 1) :=
    mul_nonneg (mul_nonneg hg hB.le) (sub_nonneg.mpr hexp_ge)
  linarith

/-- Terminal value of the expectation Riccati function: `η̄(T) = c_g`. -/
theorem traderEtaBar_terminal {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) :
    traderEtaBar p p.T = p.cG := by
  rw [traderEtaBar_def, traderEtaBarNum_def, traderEtaBarDen_def]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  have hne : traderDeltaMinus p - traderDeltaPlus p ≠ 0 := by
    linarith [traderDeltaPlus_pos hα hX, traderDeltaMinus_neg hα hX]
  rw [zero_sub, show -(p.cG * (traderDeltaPlus p - traderDeltaMinus p)) =
      p.cG * (traderDeltaMinus p - traderDeltaPlus p) by ring, mul_div_cancel_right₀ _ hne]

/-- Nonnegativity of `traderEtaBar p t` for `c_α > 0`, `c_X > 0`, `c_g ≥ 0`, and `t ≤ T`. -/
theorem traderEtaBar_nonneg {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) {t : ℝ} (ht : t ≤ p.T) : 0 ≤ traderEtaBar p t := by
  rw [traderEtaBar_def]
  have hden := traderEtaBarDen_neg hα hX hg ht
  have hnum : traderEtaBarNum p t ≤ 0 := by
    rw [traderEtaBarNum_def, traderC_def]
    have hdp := traderDeltaPlus_pos hα hX
    have hdm := traderDeltaMinus_neg hα hX
    have hexp_ge : 1 ≤ Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr ht))
    have h1 : 0 ≤ p.cX * (Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - 1) :=
      mul_nonneg hX.le (sub_nonneg.mpr hexp_ge)
    have h2 : 0 ≤ traderDeltaPlus p *
        Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) - traderDeltaMinus p := by
      have : 0 < traderDeltaPlus p *
          Real.exp ((traderDeltaPlus p - traderDeltaMinus p) * (p.T - t)) :=
        mul_pos hdp (Real.exp_pos _)
      linarith
    linarith [mul_nonneg hg h2]
  exact div_nonneg_of_nonpos hnum hden.le

/-- Exact Riccati differential equation for `traderEtaBar`:
`η̄'(t) = (1 / c_α) η̄(t)² - (c_h / c_α) η̄(t) - c_X` for every `t ≤ T`. -/
theorem hasDerivAt_traderEtaBar {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) {t : ℝ} (ht : t ≤ p.T) :
    HasDerivAt (traderEtaBar p)
      ((1 / p.cAlpha) * (traderEtaBar p t) ^ 2 -
        (p.cH / p.cAlpha) * traderEtaBar p t - p.cX) t := by
  set δp := traderDeltaPlus p
  set δm := traderDeltaMinus p
  set γ := δp - δm
  set E : ℝ → ℝ := fun s ↦ Real.exp (γ * (p.T - s))
  have hE_deriv : HasDerivAt E (-γ * E t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ γ * (p.T - s)) (-γ) t := by
      simpa using ((hasDerivAt_const t p.T).sub (hasDerivAt_id t)).const_mul γ
    simpa [E, mul_comm] using hlin.exp
  have hnum_d : HasDerivAt (traderEtaBarNum p) ((-traderC p - p.cG * δp) * (-γ * E t)) t := by
    rw [show traderEtaBarNum p = fun s ↦ -traderC p * (E s - 1) - p.cG * (δp * E s - δm) from
      funext fun _ ↦ rfl]
    exact (((hE_deriv.sub_const 1).const_mul (-traderC p)).sub
      (((hE_deriv.const_mul δp).sub_const δm).const_mul p.cG)).congr_deriv (by ring)
  have hden_d : HasDerivAt (traderEtaBarDen p) ((δm - p.cG * traderB p) * (-γ * E t)) t := by
    rw [show traderEtaBarDen p = fun s ↦ (δm * E s - δp) - p.cG * traderB p * (E s - 1) from
      funext fun _ ↦ rfl]
    exact (((hE_deriv.const_mul δm).sub_const δp).sub
      ((hE_deriv.sub_const 1).const_mul (p.cG * traderB p))).congr_deriv (by ring)
  have hden_ne : traderEtaBarDen p t ≠ 0 := (traderEtaBarDen_neg hα hX hg ht).ne
  refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
  have hα_ne : p.cAlpha ≠ 0 := hα.ne'
  have hsum' : p.cH = p.cAlpha * (δp + δm) := by
    rw [traderDeltaPlus_add_traderDeltaMinus hα_ne]; field_simp
  have hprod' : p.cX = -(p.cAlpha * (δp * δm)) := by
    rw [traderDeltaPlus_mul_traderDeltaMinus hα hX]; field_simp
  set N := traderEtaBarNum p t
  set D := traderEtaBarDen p t
  have hN_eq : N = p.cAlpha * (δp * δm) * (E t - 1) - p.cG * (δp * E t - δm) := by
    dsimp only [N]; rw [traderEtaBarNum_def, traderC_def, hprod']; ring
  have hD_eq : D = (δm * E t - δp) - p.cG / p.cAlpha * (E t - 1) := by
    dsimp only [D]; rw [traderEtaBarDen_def, traderB_def]; ring
  have hkey : p.cAlpha * ((-traderC p - p.cG * δp) * (-γ * E t) * D -
      N * ((δm - p.cG * traderB p) * (-γ * E t))) =
      N ^ 2 - p.cH * N * D - p.cAlpha * p.cX * D ^ 2 := by
    rw [traderC_def, traderB_def, hprod', hsum', hN_eq, hD_eq]
    dsimp only [γ]; field_simp [hα_ne]; ring
  change ((-traderC p - p.cG * δp) * (-γ * E t) * D -
      N * ((δm - p.cG * traderB p) * (-γ * E t))) / D ^ 2 =
    (1 / p.cAlpha) * (N / D) ^ 2 - (p.cH / p.cAlpha) * (N / D) - p.cX
  field_simp [hden_ne, hα_ne]
  linarith [hkey]

/-- Continuity of `traderEtaBar p` on `Set.Iic p.T`. -/
theorem continuousOn_traderEtaBar {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) : ContinuousOn (traderEtaBar p) (Set.Iic p.T) :=
  fun _ ht ↦ (hasDerivAt_traderEtaBar hα hX hg ht).continuousAt.continuousWithinAt

/-- Optimal expected state trajectory `m(t) = x₀ exp(-∫₀ᵗ (η̄(s) / c_α) ds)`. -/
def traderMeanX (p : TraderLQParams) (x₀ t : ℝ) : ℝ :=
  x₀ * Real.exp (-(∫ s in (0 : ℝ)..t, traderEtaBar p s / p.cAlpha))

theorem traderMeanX_def (p : TraderLQParams) (x₀ t : ℝ) :
    traderMeanX p x₀ t = x₀ * Real.exp (-(∫ s in (0 : ℝ)..t, traderEtaBar p s / p.cAlpha)) := rfl

/-- Optimal expected adjoint trajectory `E[Y_t] = η̄(t) E[X_t]`. -/
def traderMeanY (p : TraderLQParams) (x₀ t : ℝ) : ℝ := traderEtaBar p t * traderMeanX p x₀ t

theorem traderMeanY_def (p : TraderLQParams) (x₀ t : ℝ) :
    traderMeanY p x₀ t = traderEtaBar p t * traderMeanX p x₀ t := rfl

/-- Initial condition for `traderMeanX`: `E[X_0] = x₀`. -/
@[simp, grind =]
theorem traderMeanX_zero (p : TraderLQParams) (x₀ : ℝ) : traderMeanX p x₀ 0 = x₀ := by
  simp [traderMeanX_def]

/-- Terminal condition for `traderMeanY`: `E[Y_T] = c_g E[X_T]`. -/
theorem traderMeanY_terminal {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (x₀ : ℝ) :
    traderMeanY p x₀ p.T = p.cG * traderMeanX p x₀ p.T := by
  rw [traderMeanY_def, traderEtaBar_terminal hα hX]

private lemma intervalIntegrable_traderEtaBar {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hX : 0 < p.cX) (hg : 0 ≤ p.cG) {a b : ℝ} (ha : a ≤ p.T) (hb : b ≤ p.T) :
    IntervalIntegrable (traderEtaBar p) volume a b := by
  refine ((continuousOn_traderEtaBar hα hX hg).mono ?_).intervalIntegrable
  intro s hs
  exact hs.2.trans (max_le ha hb)

private lemma continuous_traderEtaBar_nhds {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hX : 0 < p.cX) (hg : 0 ≤ p.cG) {t : ℝ} (htT : t ≤ p.T) :
    ∃ r > 0, ContinuousOn (traderEtaBar p) (Metric.ball t r) := by
  have hden_cont : Continuous (traderEtaBarDen p) := by unfold traderEtaBarDen; fun_prop
  have hnum_cont : Continuous (traderEtaBarNum p) := by unfold traderEtaBarNum; fun_prop
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hden_cont continuous_const) t (traderEtaBarDen_neg hα hX hg htT)
  exact ⟨r, hr, fun s hs ↦
    (hnum_cont.continuousAt.div hden_cont.continuousAt (hball hs).ne).continuousWithinAt⟩

/-- Forward expectation ODE for `t ≤ T` with `0 ≤ T`: `(E[X_t])' = -(1 / c_α) E[Y_t]`. -/
theorem hasDerivAt_traderMeanX {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (x₀ : ℝ) {t : ℝ} (htT : t ≤ p.T) :
    HasDerivAt (traderMeanX p x₀) (-(1 / p.cAlpha) * traderMeanY p x₀ t) t := by
  have hint : IntervalIntegrable (fun s ↦ traderEtaBar p s / p.cAlpha) volume 0 t :=
    (intervalIntegrable_traderEtaBar hα hX hg hT htT).div_const p.cAlpha
  have hcont_at : ContinuousAt (fun s ↦ traderEtaBar p s / p.cAlpha) t :=
    (hasDerivAt_traderEtaBar hα hX hg htT).continuousAt.div_const p.cAlpha
  obtain ⟨r, hr, hcont_ball⟩ := continuous_traderEtaBar_nhds hα hX hg htT
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ traderEtaBar p s / p.cAlpha) (𝓝 t) volume :=
    (hcont_ball.div_const p.cAlpha).stronglyMeasurableAtFilter Metric.isOpen_ball t
      (Metric.mem_ball_self hr)
  have hint_deriv := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  refine ((hint_deriv.neg.exp).const_mul x₀).congr_deriv ?_
  simp only [Pi.neg_apply, traderMeanY_def, traderMeanX_def, div_eq_mul_inv,
    mul_comm _ p.cAlpha⁻¹]
  ring

/-- Backward expectation ODE for `t ≤ T` with `0 ≤ T`:
`(E[Y_t])' = -((c_h / c_α) E[Y_t] + c_X E[X_t])`. -/
theorem hasDerivAt_traderMeanY {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (x₀ : ℝ) {t : ℝ} (htT : t ≤ p.T) :
    HasDerivAt (traderMeanY p x₀)
      (-((p.cH / p.cAlpha) * traderMeanY p x₀ t + p.cX * traderMeanX p x₀ t)) t := by
  have hd_prod :=
    (hasDerivAt_traderEtaBar hα hX hg htT).mul (hasDerivAt_traderMeanX hα hX hg hT x₀ htT)
  refine hd_prod.congr_deriv ?_
  rw [traderMeanY_def]; ring

/-! ### 3. Centered Riccati `traderEta`, Shift `traderPsi`, and Integrating Factor `traderPhi` -/

/-- Centered Riccati function `η(t) = (c_α c_g) / (c_α + c_g (T - t))`. -/
def traderEta (p : TraderLQParams) (t : ℝ) : ℝ :=
  (p.cAlpha * p.cG) / (p.cAlpha + p.cG * (p.T - t))
theorem traderEta_def (p : TraderLQParams) (t : ℝ) :
    traderEta p t = (p.cAlpha * p.cG) / (p.cAlpha + p.cG * (p.T - t)) := rfl

/-- Decoupling shift `ψ(t) = (η̄(t) - η(t)) E[X_t]` in the FBSDE ansatz `Y_t = η(t) X_t + ψ(t)`. -/
def traderPsi (p : TraderLQParams) (x₀ t : ℝ) : ℝ :=
  (traderEtaBar p t - traderEta p t) * traderMeanX p x₀ t
theorem traderPsi_def (p : TraderLQParams) (x₀ t : ℝ) :
    traderPsi p x₀ t = (traderEtaBar p t - traderEta p t) * traderMeanX p x₀ t := rfl

/-- Closed-form integrating factor `Φ(t) = (c_α + c_g (T - t)) / (c_α + c_g T)` satisfying
`Φ(0) = 1` and `Φ'(t) = -(η(t) / c_α) Φ(t)`. -/
def traderPhi (p : TraderLQParams) (t : ℝ) : ℝ :=
  (p.cAlpha + p.cG * (p.T - t)) / (p.cAlpha + p.cG * p.T)
theorem traderPhi_def (p : TraderLQParams) (t : ℝ) :
    traderPhi p t = (p.cAlpha + p.cG * (p.T - t)) / (p.cAlpha + p.cG * p.T) := rfl

/-- Positivity of the denominator `c_α + c_g (T - t)` for `c_α > 0`, `c_g ≥ 0`, and `t ≤ T`. -/
theorem traderEta_denom_pos {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG)
    {t : ℝ} (ht : t ≤ p.T) : 0 < p.cAlpha + p.cG * (p.T - t) := by
  linarith [mul_nonneg hg (sub_nonneg.mpr ht)]

/-- Terminal value of the centered Riccati coefficient: `η(T) = c_g`. -/
theorem traderEta_terminal {p : TraderLQParams} (hα : 0 < p.cAlpha) : traderEta p p.T = p.cG := by
  rw [traderEta_def]; simp only [sub_self, mul_zero, add_zero]
  exact mul_div_cancel_left₀ p.cG hα.ne'

/-- Nonnegativity of `traderEta p t` for `c_α > 0`, `c_g ≥ 0`, and `t ≤ T`. -/
theorem traderEta_nonneg {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG)
    {t : ℝ} (ht : t ≤ p.T) : 0 ≤ traderEta p t := by
  rw [traderEta_def]; exact div_nonneg (mul_nonneg hα.le hg) (traderEta_denom_pos hα hg ht).le

/-- Exact Riccati ODE for `traderEta`: `η'(t) = (1 / c_α) η(t)²` for all `t ≤ T`. -/
theorem hasDerivAt_traderEta {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG)
    {t : ℝ} (ht : t ≤ p.T) :
    HasDerivAt (traderEta p) ((1 / p.cAlpha) * (traderEta p t) ^ 2) t := by
  have hden_pos := traderEta_denom_pos hα hg ht
  have hden_d : HasDerivAt (fun s : ℝ ↦ p.cAlpha + p.cG * (p.T - s)) (-p.cG) t := by
    simpa using (((hasDerivAt_const t p.T).sub (hasDerivAt_id t)).const_mul p.cG).const_add p.cAlpha
  refine ((hasDerivAt_const t (p.cAlpha * p.cG)).div hden_d hden_pos.ne').congr_deriv ?_
  rw [traderEta_def]
  have hα_ne := hα.ne'
  have hden_ne := hden_pos.ne'
  field_simp [hα_ne, hden_ne]; ring

/-- Terminal value of the decoupling shift: `ψ(T) = 0`. -/
theorem traderPsi_terminal {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (x₀ : ℝ) :
    traderPsi p x₀ p.T = 0 := by
  rw [traderPsi_def, traderEtaBar_terminal hα hX, traderEta_terminal hα, sub_self, zero_mul]

/-- Exact linear ODE for the decoupling shift `ψ` for `t ≤ T` with `0 ≤ T`:
`ψ'(t) = (1 / c_α) η(t) ψ(t) - (c_h / c_α) E[Y_t] - c_X E[X_t]`. -/
theorem hasDerivAt_traderPsi {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX)
    (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (x₀ : ℝ) {t : ℝ} (htT : t ≤ p.T) :
    HasDerivAt (traderPsi p x₀)
      ((1 / p.cAlpha) * traderEta p t * traderPsi p x₀ t -
        (p.cH / p.cAlpha) * traderMeanY p x₀ t - p.cX * traderMeanX p x₀ t) t := by
  have hd_prod :=
    ((hasDerivAt_traderEtaBar hα hX hg htT).sub (hasDerivAt_traderEta hα hg htT)).mul
      (hasDerivAt_traderMeanX hα hX hg hT x₀ htT)
  refine hd_prod.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [traderPsi_def, traderMeanY_def]; ring

/-- Initial value of the integrating factor: `Φ(0) = 1`. -/
theorem traderPhi_zero {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) :
    traderPhi p 0 = 1 := by
  rw [traderPhi_def, sub_zero]; exact div_self (by nlinarith [mul_nonneg hg hT])

/-- Positivity of `traderPhi p t` for `c_α > 0`, `c_g ≥ 0`, `0 ≤ T`, and `t ≤ T`. -/
theorem traderPhi_pos {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {t : ℝ} (ht : t ≤ p.T) : 0 < traderPhi p t := by
  rw [traderPhi_def]
  exact div_pos (traderEta_denom_pos hα hg ht)
    (by simpa only [sub_zero] using traderEta_denom_pos hα hg hT)

/-- Exact ODE for the integrating factor `Φ`: `Φ'(t) = -(traderEta p t / c_α) * Φ(t)` for
`t ≤ T`. -/
theorem hasDerivAt_traderPhi {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG)
    (hT : 0 ≤ p.T) {t : ℝ} (ht : t ≤ p.T) :
    HasDerivAt (traderPhi p) (-(traderEta p t / p.cAlpha) * traderPhi p t) t := by
  have hden0 : 0 < p.cAlpha + p.cG * p.T := by
    simpa only [sub_zero] using traderEta_denom_pos hα hg hT
  have hnum : HasDerivAt (fun s : ℝ ↦ p.cAlpha + p.cG * (p.T - s)) (-p.cG) t := by
    simpa using (((hasDerivAt_const t p.T).sub (hasDerivAt_id t)).const_mul p.cG).const_add p.cAlpha
  refine (hnum.div_const (p.cAlpha + p.cG * p.T)).congr_deriv ?_
  rw [traderEta_def, traderPhi_def]
  have hα_ne := hα.ne'
  have hden_ne := (traderEta_denom_pos hα hg ht).ne'
  have hden0_ne := hden0.ne'
  field_simp [hα_ne, hden_ne, hden0_ne]

/-- Exact closed-form exponential integral of `η / c_α`:
`exp (-(1 / c_α) ∫_s^t η(u) du) = (c_α + c_g (T - t)) / (c_α + c_g (T - s))`
for `s ≤ t ≤ T`. -/
theorem intervalIntegral_traderEta_div_eq_log {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hg : 0 ≤ p.cG) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ p.T) :
    Real.exp (-(1 / p.cAlpha) * ∫ u in s..t, traderEta p u) =
      (p.cAlpha + p.cG * (p.T - t)) / (p.cAlpha + p.cG * (p.T - s)) := by
  let F : ℝ → ℝ := fun u ↦ -Real.log (p.cAlpha + p.cG * (p.T - u))
  have hF_deriv : ∀ u ∈ Set.uIcc s t, HasDerivAt F (traderEta p u / p.cAlpha) u := by
    intro u hu
    rw [Set.uIcc_of_le hst] at hu
    have hden_pos := traderEta_denom_pos hα hg (hu.2.trans ht)
    have hlin : HasDerivAt (fun r : ℝ ↦ p.cAlpha + p.cG * (p.T - r)) (-p.cG) u := by
      simpa using (((hasDerivAt_const u p.T).sub (hasDerivAt_id u)).const_mul p.cG).const_add
        p.cAlpha
    refine (hlin.log hden_pos.ne').neg.congr_deriv ?_
    rw [traderEta_def]
    have hα_ne := hα.ne'
    have hden_ne := hden_pos.ne'
    field_simp [hα_ne, hden_ne]
  have hcont : ContinuousOn (fun u ↦ traderEta p u / p.cAlpha) (Set.uIcc s t) := by
    rw [Set.uIcc_of_le hst]
    exact fun u hu ↦ ((hasDerivAt_traderEta hα hg (hu.2.trans ht)).continuousAt.div_const
      p.cAlpha).continuousWithinAt
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  have hdiv : (∫ u in s..t, traderEta p u / p.cAlpha) =
      (∫ u in s..t, traderEta p u) / p.cAlpha := intervalIntegral.integral_div p.cAlpha _
  rw [hdiv] at hint_eq
  have hmul_eq : -(1 / p.cAlpha) * (∫ u in s..t, traderEta p u) =
      Real.log (p.cAlpha + p.cG * (p.T - t)) - Real.log (p.cAlpha + p.cG * (p.T - s)) := by
    dsimp only [F] at hint_eq
    linarith [show -(1 / p.cAlpha) * ∫ u in s..t, traderEta p u =
      -((∫ u in s..t, traderEta p u) / p.cAlpha) by ring]
  rw [hmul_eq, Real.exp_sub, Real.exp_log (traderEta_denom_pos hα hg ht),
    Real.exp_log (traderEta_denom_pos hα hg (hst.trans ht))]

/-- Ratio form of the integrating factor: `Φ(t) / Φ(s) = exp (-(1 / c_α) ∫_s^t η(u) du)` for
`s ≤ t ≤ T`. -/
theorem traderPhi_div_eq_exp_neg_integral {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ p.T) :
    traderPhi p t / traderPhi p s = Real.exp (-(1 / p.cAlpha) * ∫ u in s..t, traderEta p u) := by
  rw [intervalIntegral_traderEta_div_eq_log hα hg hst ht, traderPhi_def, traderPhi_def]
  have hden0 : p.cAlpha + p.cG * p.T ≠ 0 := by
    simpa only [sub_zero] using (traderEta_denom_pos hα hg hT).ne'
  have hdens := (traderEta_denom_pos hα hg (hst.trans ht)).ne'
  field_simp [hden0, hdens]

private lemma continuousOn_traderPsi_div_phi {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (x₀ : ℝ) :
    ContinuousOn (fun s : ℝ ↦ traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) (Set.Icc 0 p.T) :=
  fun _ hs ↦ ((hasDerivAt_traderPsi hα hX hg hT x₀ hs.2).continuousAt.continuousWithinAt).div
    (continuousWithinAt_const.mul
      (hasDerivAt_traderPhi hα hg hT hs.2).continuousAt.continuousWithinAt)
    (mul_ne_zero hα.ne' (traderPhi_pos hα hg hT hs.2).ne')

/-- Closed-form deterministic integral identity relating `traderMeanX`, `traderPhi`, and
`traderPsi`: for all `t ∈ [0, T]`,
`traderPhi p t * x₀ - traderPhi p t * ∫₀ᵗ (ψ(s) / (c_α Φ(s))) ds = traderMeanX p x₀ t`. -/
theorem traderMeanX_eq_variation_of_constants {p : TraderLQParams} (hα : 0 < p.cAlpha)
    (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (x₀ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ p.T) :
    traderPhi p t * x₀ -
      traderPhi p t * (∫ s in (0 : ℝ)..t, traderPsi p x₀ s / (p.cAlpha * traderPhi p s)) =
      traderMeanX p x₀ t := by
  let g : ℝ → ℝ := fun s ↦ traderMeanX p x₀ s / traderPhi p s
  have hg_deriv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt g (-(traderPsi p x₀ s / (p.cAlpha * traderPhi p s))) s := by
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    have hsT := hs.2.trans htT
    have hphi_ne := (traderPhi_pos hα hg hT hsT).ne'
    refine ((hasDerivAt_traderMeanX hα hX hg hT x₀ hsT).div
      (hasDerivAt_traderPhi hα hg hT hsT) hphi_ne).congr_deriv ?_
    rw [traderMeanY_def, traderPsi_def]
    have hα_ne := hα.ne'
    field_simp [hα_ne, hphi_ne]; ring
  have hcont : ContinuousOn (fun s ↦ -(traderPsi p x₀ s / (p.cAlpha * traderPhi p s)))
      (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht0]
    exact ((continuousOn_traderPsi_div_phi hα hX hg hT x₀).mono (Set.Icc_subset_Icc_right htT)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  have hg0 : g 0 = x₀ := by simp [g, traderMeanX_zero, traderPhi_zero hα hg hT]
  rw [hg0] at hftc
  have hphi_ne := (traderPhi_pos hα hg hT htT).ne'
  dsimp only [g] at hftc
  rw [show ∫ s in (0 : ℝ)..t, traderPsi p x₀ s / (p.cAlpha * traderPhi p s) =
    x₀ - traderMeanX p x₀ t / traderPhi p t by linarith]
  field_simp [hphi_ne]; ring

/-! ### 4. Benchmark Parameters Witness -/

/-- Benchmark parameter instantiation for the trader's LQ problem:
`c_α = 1`, `c_X = 3/4`, `c_h = 5/4`, `c_g = 1`, `σ = 3/4`, `T = 1`. -/
def benchmarkTraderLQParams : TraderLQParams where
  cAlpha := 1
  cX := 3 / 4
  cH := 5 / 4
  cG := 1
  σ := 3 / 4
  T := 1

theorem benchmarkTraderLQParams_def :
    benchmarkTraderLQParams =
      ({ cAlpha := 1, cX := 3 / 4, cH := 5 / 4, cG := 1, σ := 3 / 4, T := 1 } :
        TraderLQParams) :=
  rfl

/-- Exact Riccati discriminant for `benchmarkTraderLQParams`: `R = 73 / 64 > 0`. -/
theorem benchmarkTraderLQParams_traderR : traderR benchmarkTraderLQParams = 73 / 64 := by
  rw [traderR_def, traderD_def, traderB_def, traderC_def, benchmarkTraderLQParams_def]
  dsimp only
  norm_num

/-- Positivity and nondegeneracy witness for `benchmarkTraderLQParams`: all standing parameter
hypotheses (`0 < c_α`, `0 < c_X`, `0 ≤ c_g`, `0 ≤ T`, `0 < R`, `0 < δ⁺`, `δ⁻ < 0`) hold
simultaneously. -/
theorem benchmarkTraderLQParams_pos :
    0 < benchmarkTraderLQParams.cAlpha ∧
    0 < benchmarkTraderLQParams.cX ∧
    0 ≤ benchmarkTraderLQParams.cG ∧
    0 ≤ benchmarkTraderLQParams.T ∧
    0 < traderR benchmarkTraderLQParams ∧
    0 < traderDeltaPlus benchmarkTraderLQParams ∧
    traderDeltaMinus benchmarkTraderLQParams < 0 := by
  have hα : 0 < benchmarkTraderLQParams.cAlpha := by rw [benchmarkTraderLQParams_def]; norm_num
  have hX : 0 < benchmarkTraderLQParams.cX := by rw [benchmarkTraderLQParams_def]; norm_num
  have hg : 0 ≤ benchmarkTraderLQParams.cG := by rw [benchmarkTraderLQParams_def]; norm_num
  have hT : 0 ≤ benchmarkTraderLQParams.T := by rw [benchmarkTraderLQParams_def]; norm_num
  exact ⟨hα, hX, hg, hT, traderR_pos hα hX, traderDeltaPlus_pos hα hX,
    traderDeltaMinus_neg hα hX⟩

/-- Strict denominator negativity `traderEtaBarDen benchmarkTraderLQParams t < 0` on `(-∞, 1]`. -/
theorem benchmarkTraderLQParams_traderEtaBarDen_neg {t : ℝ} (ht : t ≤ 1) :
    traderEtaBarDen benchmarkTraderLQParams t < 0 := by
  obtain ⟨hα, hX, hg, -, -, -, -⟩ := benchmarkTraderLQParams_pos
  exact traderEtaBarDen_neg hα hX hg (by simpa [benchmarkTraderLQParams_def] using ht)

end Papers.arxiv_2205_02330

end
end
