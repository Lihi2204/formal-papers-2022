module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v1), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.StarExponential
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2211_07192.AlgebraicCoeffs
public import Papers.arxiv_2211_07192.StarProduct

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noncommutative Seiberg–Witten Maps, Gauge Transformations, and Asymptotics

Building on `Papers.arxiv_2211_07192.StarProduct` (`SmoothPlane`, `ncPlaneStarCoeffs`) and
`Papers.arxiv_2211_07192.AlgebraicCoeffs`, this module formalizes the noncommutative `U(1)`
gauge fields, Seiberg–Witten maps, infinitesimal-to-finite gauge transformation bridge, Appendix
derivation, `(3.38)–(3.39)` unit-inverse obstruction, and `O(\vartheta^2)` asymptotics of
Chowdhury and Chowdhury (`arXiv:2211.07192`, Sections 3, 4, and Appendix Section 6):
- `ncThetaMatrix`, `swFieldStrengthMatrix`, commutative and noncommutative gauge fields on
  `SmoothPlane` and in `FormalStarSeries (ncPlaneStarCoeffs r)`, and field-strength /
  covariant-momentum identities `(3.20)–(3.21)` and `(4.9)–(4.20)`;
- the finite `U(1)_⋆` gauge phase `ncGaugePhase` in
  `PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r))`, equivalence `(4.5) ↔ (4.8)` via
  `PowerSeries.coeff_one_gaugeTransform_formalExp`, full `x`- and `y`-component Appendix
  verifications `(6.4)–(6.5)`, `(6.8)–(6.12)`, and the counterexample showing `U⁻¹ *^{r'} U ≠ 1`
  at order `\vartheta^3` when `r ≠ r'`;
- analytic `O(\vartheta^2)` expansions via `Asymptotics.IsBigO` in `𝓝 (0 : ℝ)` for `(4.10)`,
  `(4.14)`, `(4.19)`, `(4.20)`, `(6.1)–(6.2)`, and `(6.10)–(6.11)`.

## Main declarations

* `Papers.arxiv_2211_07192.ncThetaMatrix`, `Papers.arxiv_2211_07192.swFieldStrengthMatrix`,
  `Papers.arxiv_2211_07192.swCommGaugeX`, `Papers.arxiv_2211_07192.swCommGaugeY`,
  `Papers.arxiv_2211_07192.ncGaugePlaneX`, `Papers.arxiv_2211_07192.ncGaugePlaneY`,
  `Papers.arxiv_2211_07192.ncGaugePlane_fieldStrength_eq`,
  `Papers.arxiv_2211_07192.ncGaugePlane_kinMom_comm_eq`,
  `Papers.arxiv_2211_07192.ncGaugeSeriesX`, `Papers.arxiv_2211_07192.ncGaugeSeriesY`,
  `Papers.arxiv_2211_07192.ncGaugeSeries_kinMom_comm_coeff_zero_one`,
  `Papers.arxiv_2211_07192.swGaugeSeriesX`, `Papers.arxiv_2211_07192.swGaugeSeriesY`.
* `Papers.arxiv_2211_07192.ncLambdaSeries`, `Papers.arxiv_2211_07192.ncGaugePhase`,
  `Papers.arxiv_2211_07192.finiteGaugeTransform_coeff_one_eq_infinitesimal`,
  `Papers.arxiv_2211_07192.appendix_gaugeVar_x`, `Papers.arxiv_2211_07192.appendix_gaugeVar_y`,
  `Papers.arxiv_2211_07192.starExp_inv_mul_rPrime_coeff_three`.
* `Papers.arxiv_2211_07192.bBar_isBigO_sq`, `Papers.arxiv_2211_07192.swMagField_isBigO_sq`,
  `Papers.arxiv_2211_07192.ncFieldCoeffX_isBigO_sq`,
  `Papers.arxiv_2211_07192.ncFieldCoeffY_isBigO_sq`,
  `Papers.arxiv_2211_07192.ncFieldCoeffX_sw_isBigO_sq`,
  `Papers.arxiv_2211_07192.ncFieldCoeffY_sw_isBigO_sq`,
  `Papers.arxiv_2211_07192.magField_sw_isBigO_sq`,
  `Papers.arxiv_2211_07192.ncGaugePlane_sw_half_isBigO_sq`,
  `Papers.arxiv_2211_07192.ncTildeB_isBigO_sq`.

## Source correspondence

From `main.tex`:
* `(3.20)–(3.21)`, `(4.1)–(4.4)`, `(4.9)–(4.20)`: `ncThetaMatrix`, `swFieldStrengthMatrix`,
  `swCommGaugeX`, `swCommGaugeY`, `swFieldStrength_eq`, `ncGaugePlaneX`, `ncGaugePlaneY`,
  `ncGaugePlane_curl_eq_bBar`, `ncGaugePlane_fieldStrength_eq`, `ncGaugePlane_kinMom_comm_eq`,
  `ncGaugeSeriesX`, `ncGaugeSeriesY`, `ncGaugeSeries_kinMom_comm_coeff_zero_one`,
  `swGaugeSeriesX`, `swGaugeSeriesY`, and `O(\vartheta^2)` asymptotics.
* `(3.38)–(3.39)`: `starExp_inv_mul_rPrime_coeff_three`,
  `starExp_inv_mul_rPrime_ne_one`.
* `(4.5)–(4.8)`, `(6.1)–(6.12)`: `ncLambdaSeries`, `ncGaugePhase`,
  `finiteGaugeTransform_coeff_one_eq_infinitesimal`, `appendix_gaugeVar_x`,
  `appendix_gaugeVar_y`, `ncTildeB`, and analytic `O(\vartheta^2)` asymptotics.

## Formalization Notes

* Between `(3.38)` and `(3.39)` (`main.tex` lines 527–534), for a `*ʳ`-unit `U`, the derivation uses
  `U⁻¹ *^{r'} U = \mathbb{I}` where `U⁻¹` is the `*ʳ`-inverse of `U`. When `r ≠ r'`, this fails:
  for `U = starExp (formalParam _ * constLinear _ (coordX * coordY))`, `U⁻¹ *^{r'} U - 1`
  vanishes at orders `0, 1, 2` and has `coeff 3 = -2 i (r - r') x y ≠ 0`.
* In `(6.8)` (, `main.tex` line 743),
  `\widetilde{B} \epsilon x y` has a stray `x`; the next line `\widetilde{B}[\cdots] \epsilon y`
  and final formula `(6.11)` are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open scoped Asymptotics Matrix Nat Topology
open scoped Papers.arxiv_2211_07192

section GaugeFieldsAndStrength

/-- Antisymmetric noncommutativity matrix `θ = [[0, ϑ], [-ϑ, 0]]` in equation `(4.11)`. -/
def ncThetaMatrix (ϑ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then ϑ else if i = 1 ∧ j = 0 then -ϑ else 0

theorem ncThetaMatrix_def (ϑ : ℝ) : ncThetaMatrix ϑ =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then ϑ else if i = 1 ∧ j = 0 then -ϑ else 0 := rfl

@[simp] theorem ncThetaMatrix_zero_zero (ϑ : ℝ) : ncThetaMatrix ϑ 0 0 = 0 := rfl
@[simp] theorem ncThetaMatrix_zero_one (ϑ : ℝ) : ncThetaMatrix ϑ 0 1 = ϑ := rfl
@[simp] theorem ncThetaMatrix_one_zero (ϑ : ℝ) : ncThetaMatrix ϑ 1 0 = -ϑ := rfl
@[simp] theorem ncThetaMatrix_one_one (ϑ : ℝ) : ncThetaMatrix ϑ 1 1 = 0 := rfl

/-- Skew-symmetry `(ncThetaMatrix ϑ)ᵀ = -ncThetaMatrix ϑ`. -/
theorem ncThetaMatrix_transpose (ϑ : ℝ) : (ncThetaMatrix ϑ)ᵀ = -ncThetaMatrix ϑ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Commutative Seiberg–Witten field strength matrix `F = [[0, 𝔅], [-𝔅, 0]]` `(4.13)`. -/
noncomputable def swFieldStrengthMatrix (r e ħ ϑ B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then swMagField r e ħ ϑ B
    else if i = 1 ∧ j = 0 then -swMagField r e ħ ϑ B else 0

theorem swFieldStrengthMatrix_def (r e ħ ϑ B : ℝ) :
    swFieldStrengthMatrix r e ħ ϑ B =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then swMagField r e ħ ϑ B
        else if i = 1 ∧ j = 0 then -swMagField r e ħ ϑ B else 0 := rfl

@[simp] theorem swFieldStrengthMatrix_zero_zero (r e ħ ϑ B : ℝ) :
    swFieldStrengthMatrix r e ħ ϑ B 0 0 = 0 := rfl
@[simp] theorem swFieldStrengthMatrix_zero_one (r e ħ ϑ B : ℝ) :
    swFieldStrengthMatrix r e ħ ϑ B 0 1 = swMagField r e ħ ϑ B := rfl
@[simp] theorem swFieldStrengthMatrix_one_zero (r e ħ ϑ B : ℝ) :
    swFieldStrengthMatrix r e ħ ϑ B 1 0 = -swMagField r e ħ ϑ B := rfl
@[simp] theorem swFieldStrengthMatrix_one_one (r e ħ ϑ B : ℝ) :
    swFieldStrengthMatrix r e ħ ϑ B 1 1 = 0 := rfl

/-- Skew-symmetry `(swFieldStrengthMatrix r e ħ ϑ B)ᵀ = -swFieldStrengthMatrix r e ħ ϑ B`. -/
theorem swFieldStrengthMatrix_transpose (r e ħ ϑ B : ℝ) :
    (swFieldStrengthMatrix r e ħ ϑ B)ᵀ = -swFieldStrengthMatrix r e ħ ϑ B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Commutative Seiberg–Witten vector potential `A_x = (r - 1) 𝔅 y` `(4.2)` on `SmoothPlane`. -/
noncomputable def swCommGaugeX (r e ħ ϑ B : ℝ) : SmoothPlane :=
  (((r - 1) * swMagField r e ħ ϑ B : ℝ) : ℂ) • coordY
theorem swCommGaugeX_def (r e ħ ϑ B : ℝ) :
    swCommGaugeX r e ħ ϑ B = (((r - 1) * swMagField r e ħ ϑ B : ℝ) : ℂ) • coordY := rfl
@[simp] theorem swCommGaugeX_apply (r e ħ ϑ B : ℝ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    swCommGaugeX r e ħ ϑ B p = (((r - 1) * swMagField r e ħ ϑ B : ℝ) : ℂ) * (p.1 1 : ℂ) := rfl

/-- Commutative Seiberg–Witten vector potential `A_y = r 𝔅 x` `(4.2)` on `SmoothPlane`. -/
noncomputable def swCommGaugeY (r e ħ ϑ B : ℝ) : SmoothPlane :=
  ((r * swMagField r e ħ ϑ B : ℝ) : ℂ) • coordX
theorem swCommGaugeY_def (r e ħ ϑ B : ℝ) :
    swCommGaugeY r e ħ ϑ B = ((r * swMagField r e ħ ϑ B : ℝ) : ℂ) • coordX := rfl
@[simp] theorem swCommGaugeY_apply (r e ħ ϑ B : ℝ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    swCommGaugeY r e ħ ϑ B p = ((r * swMagField r e ħ ϑ B : ℝ) : ℂ) * (p.1 0 : ℂ) := rfl

@[simp] theorem smoothPartialX_swCommGaugeX (r e ħ ϑ B : ℝ) :
    smoothPartialX (swCommGaugeX r e ħ ϑ B) = 0 := by
  rw [swCommGaugeX_def, smoothPartialX.map_smul, smoothPartialX_coordY, smul_zero]

@[simp] theorem smoothPartialY_swCommGaugeX (r e ħ ϑ B : ℝ) :
    smoothPartialY (swCommGaugeX r e ħ ϑ B) =
      (((r - 1) * swMagField r e ħ ϑ B : ℝ) : ℂ) • (1 : SmoothPlane) := by
  rw [swCommGaugeX_def, smoothPartialY.map_smul, smoothPartialY_coordY]

@[simp] theorem smoothPartialX_swCommGaugeY (r e ħ ϑ B : ℝ) :
    smoothPartialX (swCommGaugeY r e ħ ϑ B) =
      ((r * swMagField r e ħ ϑ B : ℝ) : ℂ) • (1 : SmoothPlane) := by
  rw [swCommGaugeY_def, smoothPartialX.map_smul, smoothPartialX_coordX]

@[simp] theorem smoothPartialY_swCommGaugeY (r e ħ ϑ B : ℝ) :
    smoothPartialY (swCommGaugeY r e ħ ϑ B) = 0 := by
  rw [swCommGaugeY_def, smoothPartialY.map_smul, smoothPartialY_coordX, smul_zero]

/-- Commutative Seiberg–Witten field strength `(4.12)`: `∂_x A_y - ∂_y A_x = 𝔅 \mathbb{I}`. -/
theorem swFieldStrength_eq (r e ħ ϑ B : ℝ) :
    smoothPartialX (swCommGaugeY r e ħ ϑ B) - smoothPartialY (swCommGaugeX r e ħ ϑ B) =
      (swMagField r e ħ ϑ B : ℂ) • (1 : SmoothPlane) := by
  ext p; simp; ring

/-- Noncommutative `U(1)` gauge field `x`-component `A^{nc}_x = ncFieldCoeffX • y`. -/
noncomputable def ncGaugePlaneX (r e ħ ϑ B : ℝ) : SmoothPlane :=
  (ncFieldCoeffX r e ħ ϑ B : ℂ) • coordY
theorem ncGaugePlaneX_def (r e ħ ϑ B : ℝ) :
    ncGaugePlaneX r e ħ ϑ B = (ncFieldCoeffX r e ħ ϑ B : ℂ) • coordY := rfl
@[simp] theorem ncGaugePlaneX_apply (r e ħ ϑ B : ℝ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    ncGaugePlaneX r e ħ ϑ B p = (ncFieldCoeffX r e ħ ϑ B : ℂ) * (p.1 1 : ℂ) := rfl

/-- Noncommutative `U(1)` gauge field `y`-component `A^{nc}_y = ncFieldCoeffY • x`. -/
noncomputable def ncGaugePlaneY (r e ħ ϑ B : ℝ) : SmoothPlane :=
  (ncFieldCoeffY r e ħ ϑ B : ℂ) • coordX
theorem ncGaugePlaneY_def (r e ħ ϑ B : ℝ) :
    ncGaugePlaneY r e ħ ϑ B = (ncFieldCoeffY r e ħ ϑ B : ℂ) • coordX := rfl
@[simp] theorem ncGaugePlaneY_apply (r e ħ ϑ B : ℝ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    ncGaugePlaneY r e ħ ϑ B p = (ncFieldCoeffY r e ħ ϑ B : ℂ) * (p.1 0 : ℂ) := rfl

@[simp] theorem smoothPartialX_ncGaugePlaneX (r e ħ ϑ B : ℝ) :
    smoothPartialX (ncGaugePlaneX r e ħ ϑ B) = 0 := by
  rw [ncGaugePlaneX_def, smoothPartialX.map_smul, smoothPartialX_coordY, smul_zero]

@[simp] theorem smoothPartialY_ncGaugePlaneX (r e ħ ϑ B : ℝ) :
    smoothPartialY (ncGaugePlaneX r e ħ ϑ B) =
      (ncFieldCoeffX r e ħ ϑ B : ℂ) • (1 : SmoothPlane) := by
  rw [ncGaugePlaneX_def, smoothPartialY.map_smul, smoothPartialY_coordY]

@[simp] theorem smoothPartialX_ncGaugePlaneY (r e ħ ϑ B : ℝ) :
    smoothPartialX (ncGaugePlaneY r e ħ ϑ B) =
      (ncFieldCoeffY r e ħ ϑ B : ℂ) • (1 : SmoothPlane) := by
  rw [ncGaugePlaneY_def, smoothPartialX.map_smul, smoothPartialX_coordX]

@[simp] theorem smoothPartialY_ncGaugePlaneY (r e ħ ϑ B : ℝ) :
    smoothPartialY (ncGaugePlaneY r e ħ ϑ B) = 0 := by
  rw [ncGaugePlaneY_def, smoothPartialY.map_smul, smoothPartialY_coordX, smul_zero]

/-- Equation `(3.20)`: `∂_x A^{nc}_y - ∂_y A^{nc}_x = \bar{B}(r, \vartheta) \mathbb{I}`. -/
theorem ncGaugePlane_curl_eq_bBar (r e ħ ϑ B : ℝ) :
    smoothPartialX (ncGaugePlaneY r e ħ ϑ B) - smoothPartialY (ncGaugePlaneX r e ħ ϑ B) =
      (bBar r e ħ ϑ B : ℂ) • (1 : SmoothPlane) := by
  rw [smoothPartialX_ncGaugePlaneY, smoothPartialY_ncGaugePlaneX,
    ncFieldCoeffY_eq_mul_bBar, ncFieldCoeffX_eq_mul_bBar]
  ext p; simp; ring

private theorem starPoissonBracket_ncPlane (r : ℝ) (a b : SmoothPlane) :
    FormalStarSeries.starPoissonBracket (ncPlaneStarCoeffs r) a b =
      Complex.I • (smoothPartialX a * smoothPartialY b - smoothPartialY a * smoothPartialX b) := by
  rw [ncPlaneStarCoeffs_def, ncStarCoeffs_def,
    FormalStarSeries.starPoissonBracket_expBidiffCoeffs,
    ncStarWeightLeft_sub_ncStarWeightRight]

/-- First-order star bracket of `(ncGaugePlaneX, ncGaugePlaneY)` in `ncPlaneStarCoeffs r`. -/
theorem ncGaugePlane_bracket_eq (r e ħ ϑ B : ℝ) :
    ncPlaneStarCoeffs r 1 (ncGaugePlaneX r e ħ ϑ B) (ncGaugePlaneY r e ħ ϑ B) -
      ncPlaneStarCoeffs r 1 (ncGaugePlaneY r e ħ ϑ B) (ncGaugePlaneX r e ħ ϑ B) =
      (-Complex.I * ((r * (r - 1) * bBar r e ħ ϑ B ^ 2 : ℝ) : ℂ)) • (1 : SmoothPlane) := by
  rw [← FormalStarSeries.starPoissonBracket_apply, starPoissonBracket_ncPlane,
    smoothPartialX_ncGaugePlaneX, smoothPartialY_ncGaugePlaneY, smoothPartialY_ncGaugePlaneX,
    smoothPartialX_ncGaugePlaneY, ncFieldCoeffX_eq_mul_bBar, ncFieldCoeffY_eq_mul_bBar]
  ext p; simp; ring

/-- Noncommutative Yang–Mills field strength `(3.21)` / `(4.15)`:
`∂_x A^{nc}_y - ∂_y A^{nc}_x - (i e / ħ) \vartheta [A^{nc}_x, A^{nc}_y]_{c_1} = B \mathbb{I}`. -/
theorem ncGaugePlane_fieldStrength_eq {r e ħ ϑ B : ℝ} (hħ : 0 < ħ)
    (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    smoothPartialX (ncGaugePlaneY r e ħ ϑ B) - smoothPartialY (ncGaugePlaneX r e ħ ϑ B) -
      (Complex.I * (e : ℂ) / (ħ : ℂ) * (ϑ : ℂ)) •
        (ncPlaneStarCoeffs r 1 (ncGaugePlaneX r e ħ ϑ B) (ncGaugePlaneY r e ħ ϑ B) -
          ncPlaneStarCoeffs r 1 (ncGaugePlaneY r e ħ ϑ B) (ncGaugePlaneX r e ħ ϑ B)) =
      (B : ℂ) • (1 : SmoothPlane) := by
  rw [ncGaugePlane_curl_eq_bBar, ncGaugePlane_bracket_eq]
  have hmag : B = (1 - r * (r - 1) * e * ϑ * bBar r e ħ ϑ B / ħ) * bBar r e ħ ϑ B :=
    magField_eq_mul_bBar hħ.ne' hdisc (ncDenom_ne_zero hħ)
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hcoef : (bBar r e ħ ϑ B : ℂ) - Complex.I * (e : ℂ) / (ħ : ℂ) * (ϑ : ℂ) *
      (-Complex.I * ((r * (r - 1) * bBar r e ħ ϑ B ^ 2 : ℝ) : ℂ)) = (B : ℂ) := by
    conv_rhs => rw [hmag]
    push_cast; field_simp [hħc]; simp only [Complex.I_sq]; ring
  ext p
  simp only [Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, neg_mul, neg_smul, smul_neg, sub_neg_eq_add, add_apply, smul_apply,
    one_apply, Complex.real_smul, mul_one, smul_eq_mul]
  simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one] using
    hcoef

/-- Noncommutative covariant-momentum star commutator `(4.9)`:
`i ħ (e ∂_x A^{nc}_y - e ∂_y A^{nc}_x) + e^2 ϑ [A^{nc}_x, A^{nc}_y]_{c_1} = i e ħ B \mathbb{I}`. -/
theorem ncGaugePlane_kinMom_comm_eq {r e ħ ϑ B : ℝ} (hħ : 0 < ħ)
    (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    (Complex.I * (ħ : ℂ)) •
        ((e : ℂ) • smoothPartialX (ncGaugePlaneY r e ħ ϑ B) -
          (e : ℂ) • smoothPartialY (ncGaugePlaneX r e ħ ϑ B)) +
      ((e ^ 2 * ϑ : ℝ) : ℂ) •
        (ncPlaneStarCoeffs r 1 (ncGaugePlaneX r e ħ ϑ B) (ncGaugePlaneY r e ħ ϑ B) -
          ncPlaneStarCoeffs r 1 (ncGaugePlaneY r e ħ ϑ B) (ncGaugePlaneX r e ħ ϑ B)) =
      (Complex.I * ((e * ħ * B : ℝ) : ℂ)) • (1 : SmoothPlane) := by
  have hfs := congrArg ((Complex.I * (e : ℂ) * (ħ : ℂ)) • ·)
    (ncGaugePlane_fieldStrength_eq (r := r) (e := e) (ϑ := ϑ) (B := B) hħ hdisc)
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  ext p
  have hp := congrArg (fun f : SmoothPlane ↦ f p) hfs
  simp only [add_apply, smul_apply, sub_apply, one_apply, smul_eq_mul] at hp ⊢
  linear_combination (norm := (push_cast; field_simp [hħc]; ring_nf; rw [Complex.I_sq]; ring)) hp

/-- First-order formal star series expansion `(6.1)` of `A^{nc}_x` in terms of `B`. -/
noncomputable def ncGaugeSeriesX (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((((r - 1) * B : ℝ) : ℂ) • coordY) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        (((r * (r - 1) ^ 2 * e * B ^ 2 / ħ : ℝ) : ℂ) • coordY)

theorem ncGaugeSeriesX_def (r e ħ B : ℝ) :
    ncGaugeSeriesX r e ħ B =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((((r - 1) * B : ℝ) : ℂ) • coordY) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            (((r * (r - 1) ^ 2 * e * B ^ 2 / ħ : ℝ) : ℂ) • coordY) := rfl

@[simp] theorem coeff_zero_ncGaugeSeriesX (r e ħ B : ℝ) :
    (ncGaugeSeriesX r e ħ B).coeff 0 = (((r - 1) * B : ℝ) : ℂ) • coordY := by
  rw [ncGaugeSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_ncGaugeSeriesX (r e ħ B : ℝ) :
    (ncGaugeSeriesX r e ħ B).coeff 1 =
      (((r * (r - 1) ^ 2 * e * B ^ 2 / ħ : ℝ) : ℂ)) • coordY := by
  rw [ncGaugeSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

@[simp] theorem coeff_add_two_ncGaugeSeriesX (r e ħ B : ℝ) (n : ℕ) :
    (ncGaugeSeriesX r e ħ B).coeff (n + 2) = 0 := by
  rw [ncGaugeSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_succ_constLinear]

/-- First-order formal star series expansion `(6.2)` of `A^{nc}_y` in terms of `B`. -/
noncomputable def ncGaugeSeriesY (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (((r * B : ℝ) : ℂ) • coordX) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        (((r ^ 2 * (r - 1) * e * B ^ 2 / ħ : ℝ) : ℂ) • coordX)

theorem ncGaugeSeriesY_def (r e ħ B : ℝ) :
    ncGaugeSeriesY r e ħ B =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (((r * B : ℝ) : ℂ) • coordX) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            (((r ^ 2 * (r - 1) * e * B ^ 2 / ħ : ℝ) : ℂ) • coordX) := rfl

@[simp] theorem coeff_zero_ncGaugeSeriesY (r e ħ B : ℝ) :
    (ncGaugeSeriesY r e ħ B).coeff 0 = ((r * B : ℝ) : ℂ) • coordX := by
  rw [ncGaugeSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_ncGaugeSeriesY (r e ħ B : ℝ) :
    (ncGaugeSeriesY r e ħ B).coeff 1 =
      (((r ^ 2 * (r - 1) * e * B ^ 2 / ħ : ℝ) : ℂ)) • coordX := by
  rw [ncGaugeSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

@[simp] theorem coeff_add_two_ncGaugeSeriesY (r e ħ B : ℝ) (n : ℕ) :
    (ncGaugeSeriesY r e ħ B).coeff (n + 2) = 0 := by
  rw [ncGaugeSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_succ_constLinear]

/-- First-order formal star series expansion `(4.10)` of `A^{nc}_x` in terms of `swMagField`
(`frakB`). -/
noncomputable def swGaugeSeriesX (r e ħ frakB : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((((r - 1) * frakB : ℝ) : ℂ) • coordY) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        (((-(3 * r * (r - 1) ^ 2 * e * frakB ^ 2 / ħ) : ℝ) : ℂ) • coordY)

theorem swGaugeSeriesX_def (r e ħ frakB : ℝ) :
    swGaugeSeriesX r e ħ frakB =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((((r - 1) * frakB : ℝ) : ℂ) • coordY) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            (((-(3 * r * (r - 1) ^ 2 * e * frakB ^ 2 / ħ) : ℝ) : ℂ) • coordY) := rfl

@[simp] theorem coeff_zero_swGaugeSeriesX (r e ħ frakB : ℝ) :
    (swGaugeSeriesX r e ħ frakB).coeff 0 = (((r - 1) * frakB : ℝ) : ℂ) • coordY := by
  rw [swGaugeSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_swGaugeSeriesX (r e ħ frakB : ℝ) :
    (swGaugeSeriesX r e ħ frakB).coeff 1 =
      (((-(3 * r * (r - 1) ^ 2 * e * frakB ^ 2 / ħ) : ℝ) : ℂ)) • coordY := by
  rw [swGaugeSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

/-- First-order formal star series expansion `(4.14)` of `A^{nc}_y` in terms of `swMagField`
(`frakB`). -/
noncomputable def swGaugeSeriesY (r e ħ frakB : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (((r * frakB : ℝ) : ℂ) • coordX) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        (((3 * r ^ 2 * (1 - r) * e * frakB ^ 2 / ħ : ℝ) : ℂ) • coordX)

theorem swGaugeSeriesY_def (r e ħ frakB : ℝ) :
    swGaugeSeriesY r e ħ frakB =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (((r * frakB : ℝ) : ℂ) • coordX) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            (((3 * r ^ 2 * (1 - r) * e * frakB ^ 2 / ħ : ℝ) : ℂ) • coordX) := rfl

@[simp] theorem coeff_zero_swGaugeSeriesY (r e ħ frakB : ℝ) :
    (swGaugeSeriesY r e ħ frakB).coeff 0 = ((r * frakB : ℝ) : ℂ) • coordX := by
  rw [swGaugeSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_swGaugeSeriesY (r e ħ frakB : ℝ) :
    (swGaugeSeriesY r e ħ frakB).coeff 1 =
      (((3 * r ^ 2 * (1 - r) * e * frakB ^ 2 / ħ : ℝ) : ℂ)) • coordX := by
  rw [swGaugeSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

/-- Coefficient-`1` tensor formula `(4.10)` expressing `(swGaugeSeriesX).coeff 1` via `A_x`,
`∂_y A_x`, `θ^{xy}`, and `F_{yx}`. -/
theorem coeff_one_swGaugeSeriesX_eq_tensor (r e ħ ϑ B : ℝ) :
    (ϑ : ℂ) • (swGaugeSeriesX r e ħ (swMagField r e ħ ϑ B)).coeff 1 =
      -(((e / ħ * ncThetaMatrix ϑ 0 1 : ℝ) : ℂ)) •
        (swCommGaugeX r e ħ ϑ B *
          (((3 * r - 1 : ℝ) : ℂ) • smoothPartialY (swCommGaugeX r e ħ ϑ B) +
            ((1 - r : ℝ) : ℂ) •
              ((swFieldStrengthMatrix r e ħ ϑ B 1 0 : ℂ) • (1 : SmoothPlane)))) := by
  rw [coeff_one_swGaugeSeriesX, ncThetaMatrix_zero_one, swFieldStrengthMatrix_one_zero,
    smoothPartialY_swCommGaugeX, swCommGaugeX_def]
  ext p; simp; ring

/-- Coefficient-`1` tensor formula `(4.14)` expressing `(swGaugeSeriesY).coeff 1` via `A_y`,
`∂_x A_y`, `θ^{yx}`, and `F_{xy}`. -/
theorem coeff_one_swGaugeSeriesY_eq_tensor (r e ħ ϑ B : ℝ) :
    (ϑ : ℂ) • (swGaugeSeriesY r e ħ (swMagField r e ħ ϑ B)).coeff 1 =
      -(((e / ħ * ncThetaMatrix ϑ 1 0 : ℝ) : ℂ)) •
        (swCommGaugeY r e ħ ϑ B *
          (((2 - 3 * r : ℝ) : ℂ) • smoothPartialX (swCommGaugeY r e ħ ϑ B) +
            (r : ℂ) • ((swFieldStrengthMatrix r e ħ ϑ B 0 1 : ℂ) • (1 : SmoothPlane)))) := by
  rw [coeff_one_swGaugeSeriesY, ncThetaMatrix_one_zero, swFieldStrengthMatrix_zero_one,
    smoothPartialX_swCommGaugeY, swCommGaugeY_def]
  ext p; simp; ring

/-- Symmetric-gauge (`r = 1/2`) tensor formulas `(4.20)` at order `ϑ⁰` and `ϑ¹`. -/
theorem coeff_swGaugeSeries_half (e ħ ϑ B : ℝ) :
    (swGaugeSeriesX (1 / 2) e ħ (swMagField (1 / 2) e ħ ϑ B)).coeff 0 =
        swCommGaugeX (1 / 2) e ħ ϑ B ∧
      (ϑ : ℂ) • (swGaugeSeriesX (1 / 2) e ħ (swMagField (1 / 2) e ħ ϑ B)).coeff 1 =
        -(((e / (2 * ħ) * ncThetaMatrix ϑ 0 1 : ℝ) : ℂ)) •
          (swCommGaugeX (1 / 2) e ħ ϑ B *
            (smoothPartialY (swCommGaugeX (1 / 2) e ħ ϑ B) +
              ((swFieldStrengthMatrix (1 / 2) e ħ ϑ B 1 0 : ℂ) • (1 : SmoothPlane)))) ∧
      (swGaugeSeriesY (1 / 2) e ħ (swMagField (1 / 2) e ħ ϑ B)).coeff 0 =
        swCommGaugeY (1 / 2) e ħ ϑ B ∧
      (ϑ : ℂ) • (swGaugeSeriesY (1 / 2) e ħ (swMagField (1 / 2) e ħ ϑ B)).coeff 1 =
        -(((e / (2 * ħ) * ncThetaMatrix ϑ 1 0 : ℝ) : ℂ)) •
          (swCommGaugeY (1 / 2) e ħ ϑ B *
            (smoothPartialX (swCommGaugeY (1 / 2) e ħ ϑ B) +
              ((swFieldStrengthMatrix (1 / 2) e ħ ϑ B 0 1 : ℂ) • (1 : SmoothPlane)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_zero_swGaugeSeriesX, swCommGaugeX_def]
  · rw [coeff_one_swGaugeSeriesX_eq_tensor]; ext p; simp; ring
  · rw [coeff_zero_swGaugeSeriesY, swCommGaugeY_def]
  · rw [coeff_one_swGaugeSeriesY_eq_tensor]; ext p; simp; ring

end GaugeFieldsAndStrength

section GaugeTransformationAndAppendix

/-- Rational algebra structure on `FormalStarSeries (ncPlaneStarCoeffs r)` via `ℚ ↪ ℂ`. -/
noncomputable scoped instance instAlgebraRatFormalStarNcPlane (r : ℝ) :
    Algebra ℚ (FormalStarSeries (ncPlaneStarCoeffs r)) :=
  RingHom.toAlgebra'
    ((algebraMap ℂ (FormalStarSeries (ncPlaneStarCoeffs r))).comp (algebraMap ℚ ℂ))
    fun q f ↦ Algebra.commutes (algebraMap ℚ ℂ q) f

/-- Lift of `∂_x` to an associative derivation on `FormalStarSeries (ncPlaneStarCoeffs r)`. -/
noncomputable def ncStarDerivX (r : ℝ) :
    TauCeti.derivationLieAlgebra ℂ (FormalStarSeries (ncPlaneStarCoeffs r)) :=
  FormalStarSeries.mapDeriv (ncPlaneStarCoeffs r) smoothPartialX (ncPlaneStarCoeffs_deriv_left r)

theorem ncStarDerivX_def (r : ℝ) :
    ncStarDerivX r =
      FormalStarSeries.mapDeriv (ncPlaneStarCoeffs r) smoothPartialX
        (ncPlaneStarCoeffs_deriv_left r) := rfl

@[simp] theorem coeff_ncStarDerivX (r : ℝ) (n : ℕ) (f : FormalStarSeries (ncPlaneStarCoeffs r)) :
    ((ncStarDerivX r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r))) f).coeff n =
      smoothPartialX (f.coeff n) :=
  FormalStarSeries.coeff_mapDeriv smoothPartialX _ n f

/-- Lift of `∂_y` to an associative derivation on `FormalStarSeries (ncPlaneStarCoeffs r)`. -/
noncomputable def ncStarDerivY (r : ℝ) :
    TauCeti.derivationLieAlgebra ℂ (FormalStarSeries (ncPlaneStarCoeffs r)) :=
  FormalStarSeries.mapDeriv (ncPlaneStarCoeffs r) smoothPartialY (ncPlaneStarCoeffs_deriv_right r)

theorem ncStarDerivY_def (r : ℝ) :
    ncStarDerivY r =
      FormalStarSeries.mapDeriv (ncPlaneStarCoeffs r) smoothPartialY
        (ncPlaneStarCoeffs_deriv_right r) := rfl

@[simp] theorem coeff_ncStarDerivY (r : ℝ) (n : ℕ) (f : FormalStarSeries (ncPlaneStarCoeffs r)) :
    ((ncStarDerivY r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r))) f).coeff n =
      smoothPartialY (f.coeff n) :=
  FormalStarSeries.coeff_mapDeriv smoothPartialY _ n f

private theorem starPoissonBracket_eq_coeff_one_comm {P : Type*} [CommRing P] [Algebra ℂ P]
    {c : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    (f g : FormalStarSeries c) :
    (f * g).coeff 1 - (g * f).coeff 1 =
      FormalStarSeries.starPoissonBracket c (f.coeff 0) (g.coeff 0) := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have hmul : ∀ u v : FormalStarSeries c,
      (u * v).coeff 1 =
        u.coeff 0 * v.coeff 1 + u.coeff 1 * v.coeff 0 + c 1 (u.coeff 0) (v.coeff 0) := fun u v ↦ by
    rw [FormalStarSeries.coeff_mul, ha1, Finset.sum_pair (by decide)]
    dsimp only; rw [ha1, ha0, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp [hc.coeff_zero_apply]
  rw [hmul f g, hmul g f, FormalStarSeries.starPoissonBracket_apply]; ring

/-- Formal field-strength check `(4.15)` at orders `0` and `1` for `(ncGaugeSeriesX,
ncGaugeSeriesY)`. -/
theorem ncGaugeSeries_fieldStrength_coeff_zero_one (r e ħ B : ℝ) (hħ : ħ ≠ 0) :
    let Fx : FormalStarSeries (ncPlaneStarCoeffs r) :=
      (ncStarDerivX r : Module.End ℂ _) (ncGaugeSeriesY r e ħ B) -
        (ncStarDerivY r : Module.End ℂ _) (ncGaugeSeriesX r e ħ B) -
        (Complex.I * (e : ℂ) / (ħ : ℂ)) •
          (ncGaugeSeriesX r e ħ B * ncGaugeSeriesY r e ħ B -
            ncGaugeSeriesY r e ħ B * ncGaugeSeriesX r e ħ B)
    Fx.coeff 0 = (B : ℂ) • (1 : SmoothPlane) ∧ Fx.coeff 1 = 0 := by
  intro Fx
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  refine ⟨?_, ?_⟩
  · simp only [Fx, FormalStarSeries.coeff_sub, coeff_ncStarDerivX, coeff_ncStarDerivY,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_zero_mul, coeff_zero_ncGaugeSeriesX,
      coeff_zero_ncGaugeSeriesY, Derivation.map_smul, smoothPartialX_coordX, smoothPartialY_coordY]
    ext p; simp; ring
  · simp only [Fx, FormalStarSeries.coeff_sub, coeff_ncStarDerivX, coeff_ncStarDerivY,
      FormalStarSeries.coeff_smul]
    rw [starPoissonBracket_eq_coeff_one_comm, starPoissonBracket_ncPlane, coeff_one_ncGaugeSeriesY,
      coeff_one_ncGaugeSeriesX, coeff_zero_ncGaugeSeriesX, coeff_zero_ncGaugeSeriesY]
    ext p; simp; field_simp [hħc]; simp only [Complex.I_sq]; ring

/-- Formal covariant-momentum star commutator `(4.9)` at orders `0` and `1` for
`(ncGaugeSeriesX, ncGaugeSeriesY)`. -/
theorem ncGaugeSeries_kinMom_comm_coeff_zero_one (r e ħ B : ℝ) (hħ : ħ ≠ 0) :
    let K : FormalStarSeries (ncPlaneStarCoeffs r) :=
      (Complex.I * (ħ : ℂ)) •
          ((e : ℂ) • (ncStarDerivX r : Module.End ℂ _) (ncGaugeSeriesY r e ħ B) -
            (e : ℂ) • (ncStarDerivY r : Module.End ℂ _) (ncGaugeSeriesX r e ħ B)) +
        ((e ^ 2 : ℝ) : ℂ) •
          (ncGaugeSeriesX r e ħ B * ncGaugeSeriesY r e ħ B -
            ncGaugeSeriesY r e ħ B * ncGaugeSeriesX r e ħ B)
    K.coeff 0 = (Complex.I * ((e * ħ * B : ℝ) : ℂ)) • (1 : SmoothPlane) ∧
      K.coeff 1 = 0 := by
  intro K
  obtain ⟨h0, h1⟩ := ncGaugeSeries_fieldStrength_coeff_zero_one r e ħ B hħ
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hK : K = (Complex.I * (e : ℂ) * (ħ : ℂ)) •
      ((ncStarDerivX r : Module.End ℂ _) (ncGaugeSeriesY r e ħ B) -
        (ncStarDerivY r : Module.End ℂ _) (ncGaugeSeriesX r e ħ B) -
        (Complex.I * (e : ℂ) / (ħ : ℂ)) •
          (ncGaugeSeriesX r e ħ B * ncGaugeSeriesY r e ħ B -
            ncGaugeSeriesY r e ħ B * ncGaugeSeriesX r e ħ B)) := by
    have hc : -((Complex.I * (e : ℂ) * (ħ : ℂ)) * (Complex.I * (e : ℂ) / (ħ : ℂ))) =
        ((e ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hħc]; rw [Complex.I_sq]; ring
    dsimp only [K]; rw [← hc]
    simp only [smul_add, smul_smul, smul_neg, neg_smul, neg_add, neg_neg, sub_eq_add_neg,
      mul_right_comm Complex.I (ħ : ℂ) (e : ℂ)]
  rw [hK, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_smul, h0, h1, smul_zero]
  refine ⟨?_, rfl⟩
  ext p; simp only [smul_apply, one_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- Formal field-strength expansion `(4.19)` / `(4.20)` at orders `0` and `1` for
`(swGaugeSeriesX, swGaugeSeriesY)`. -/
theorem swGaugeSeries_fieldStrength_coeff_zero_one (r e ħ frakB : ℝ) (hħ : ħ ≠ 0) :
    let Fsw : FormalStarSeries (ncPlaneStarCoeffs r) :=
      (ncStarDerivX r : Module.End ℂ _) (swGaugeSeriesY r e ħ frakB) -
        (ncStarDerivY r : Module.End ℂ _) (swGaugeSeriesX r e ħ frakB) -
        (Complex.I * (e : ℂ) / (ħ : ℂ)) •
          (swGaugeSeriesX r e ħ frakB * swGaugeSeriesY r e ħ frakB -
            swGaugeSeriesY r e ħ frakB * swGaugeSeriesX r e ħ frakB)
    Fsw.coeff 0 = (frakB : ℂ) • (1 : SmoothPlane) ∧
      Fsw.coeff 1 = ((4 * r * (1 - r) * e * frakB ^ 2 / ħ : ℝ) : ℂ) • (1 : SmoothPlane) := by
  intro Fsw
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  refine ⟨?_, ?_⟩
  · simp only [Fsw, FormalStarSeries.coeff_sub, coeff_ncStarDerivX, coeff_ncStarDerivY,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_zero_mul, coeff_zero_swGaugeSeriesX,
      coeff_zero_swGaugeSeriesY, Derivation.map_smul, smoothPartialX_coordX, smoothPartialY_coordY]
    ext p; simp; ring
  · simp only [Fsw, FormalStarSeries.coeff_sub, coeff_ncStarDerivX, coeff_ncStarDerivY,
      FormalStarSeries.coeff_smul]
    rw [starPoissonBracket_eq_coeff_one_comm, starPoissonBracket_ncPlane, coeff_one_swGaugeSeriesY,
      coeff_one_swGaugeSeriesX, coeff_zero_swGaugeSeriesX, coeff_zero_swGaugeSeriesY]
    ext p; simp; field_simp [hħc]; simp only [Complex.I_sq]; ring

/-- First-order noncommutative gauge function `λ^{nc}` `(4.6)` / `(6.11)` (divided by `ε`). -/
noncomputable def ncLambdaSeries (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((B : ℂ) • (coordX * coordY)) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        (((3 * e * r * (r - 1) * B ^ 2 / ħ : ℝ) : ℂ) • (coordX * coordY))

theorem ncLambdaSeries_def (r e ħ B : ℝ) :
    ncLambdaSeries r e ħ B =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((B : ℂ) • (coordX * coordY)) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            (((3 * e * r * (r - 1) * B ^ 2 / ħ : ℝ) : ℂ) • (coordX * coordY)) := rfl

@[simp] theorem coeff_zero_ncLambdaSeries (r e ħ B : ℝ) :
    (ncLambdaSeries r e ħ B).coeff 0 = (B : ℂ) • (coordX * coordY) := by
  rw [ncLambdaSeries_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_ncLambdaSeries (r e ħ B : ℝ) :
    (ncLambdaSeries r e ħ B).coeff 1 =
      (((3 * e * r * (r - 1) * B ^ 2 / ħ : ℝ) : ℂ)) • (coordX * coordY) := by
  rw [ncLambdaSeries_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

@[simp] theorem coeff_add_two_ncLambdaSeries (r e ħ B : ℝ) (n : ℕ) :
    (ncLambdaSeries r e ħ B).coeff (n + 2) = 0 := by
  rw [ncLambdaSeries_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_succ_constLinear]

/-- Finite `U(1)_⋆` gauge phase `U = exp((i e / ħ) ε λ^{nc})` `(4.7)`–`(4.8)` in
`PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r))`, where `PowerSeries.X` is `ε = r' - r`. -/
noncomputable def ncGaugePhase (r e ħ B : ℝ) :
    PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) :=
  PowerSeries.formalExp
    (PowerSeries.X * PowerSeries.C ((Complex.I * (e : ℂ) / (ħ : ℂ)) • ncLambdaSeries r e ħ B))

theorem ncGaugePhase_def (r e ħ B : ℝ) :
    ncGaugePhase r e ħ B =
      PowerSeries.formalExp
        (PowerSeries.X *
          PowerSeries.C ((Complex.I * (e : ℂ) / (ħ : ℂ)) • ncLambdaSeries r e ħ B)) := rfl

/-- `ncGaugePhase r e ħ B` is a unit in `PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r))`. -/
theorem isUnit_ncGaugePhase (r e ħ B : ℝ) : IsUnit (ncGaugePhase r e ħ B) :=
  PowerSeries.isUnit_formalExp _

/-- Equivalence `(4.5) ↔ (4.8)`: the `ε¹`-coefficient of the finite `U(1)_⋆` gauge transform
`U * a * U⁻¹ + (i ħ / e) * U * D(U⁻¹)` equals `D lam + (i e / ħ)[lam, a]_{*^r}`. -/
theorem finiteGaugeTransform_coeff_one_eq_infinitesimal {r e ħ : ℝ} (he : e ≠ 0) (hħ : ħ ≠ 0)
    (D : TauCeti.derivationLieAlgebra ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
    (lam a : FormalStarSeries (ncPlaneStarCoeffs r)) :
    let g : FormalStarSeries (ncPlaneStarCoeffs r) := (Complex.I * (e : ℂ) / (ħ : ℂ)) • lam
    let U : PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) :=
      PowerSeries.formalExp (PowerSeries.X * PowerSeries.C g)
    let Uinv : PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) :=
      ((PowerSeries.isUnit_formalExp (PowerSeries.X * PowerSeries.C g)).unit⁻¹ :
        Units (PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)))).val
    let γ : FormalStarSeries (ncPlaneStarCoeffs r) :=
      ((Complex.I * (ħ : ℂ) / (e : ℂ)) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)))
    PowerSeries.coeff 1
        (U * PowerSeries.C a * Uinv +
          PowerSeries.C γ *
            (U * (PowerSeries.mapDerivation D :
              Module.End ℂ (PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)))) Uinv)) =
      (D : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r))) lam +
        (Complex.I * (e : ℂ) / (ħ : ℂ)) • (lam * a - a * lam) := by
  intro g U Uinv γ
  have hconst : PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C g) = 0 := by simp
  have hUinv : Uinv = PowerSeries.formalExp (-(PowerSeries.X * PowerSeries.C g)) :=
    PowerSeries.formalExp_inv_eq_formalExp_neg hconst
  rw [hUinv, PowerSeries.coeff_one_gaugeTransform_formalExp]
  have hec : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hcomm_part : g * a - a * g = (Complex.I * (e : ℂ) / (ħ : ℂ)) • (lam * a - a * lam) := by
    simp only [g, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hderiv_part :
      -(γ * (D : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r))) g) =
        (D : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r))) lam := by
    simp only [γ, g, map_smul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    have hc : -(Complex.I * (e : ℂ) / (ħ : ℂ) * (Complex.I * (ħ : ℂ) / (e : ℂ))) = 1 := by
      field_simp [hec, hħc]; simp [Complex.I_sq]
    rw [← neg_smul, hc, one_smul]
  rw [hcomm_part, sub_eq_add_neg, hderiv_part, add_comm]

/-- First-order `r`-variation `(6.4)` of `ncGaugeSeriesX` as a formal star series. -/
noncomputable def ncGaugeVarSeriesX (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((B : ℂ) • coordY) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        ((((3 * r ^ 2 - 4 * r + 1) * e * B ^ 2 / ħ : ℝ) : ℂ) • coordY)

theorem ncGaugeVarSeriesX_def (r e ħ B : ℝ) :
    ncGaugeVarSeriesX r e ħ B =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((B : ℂ) • coordY) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            ((((3 * r ^ 2 - 4 * r + 1) * e * B ^ 2 / ħ : ℝ) : ℂ) • coordY) := rfl

@[simp] theorem coeff_zero_ncGaugeVarSeriesX (r e ħ B : ℝ) :
    (ncGaugeVarSeriesX r e ħ B).coeff 0 = (B : ℂ) • coordY := by
  rw [ncGaugeVarSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_ncGaugeVarSeriesX (r e ħ B : ℝ) :
    (ncGaugeVarSeriesX r e ħ B).coeff 1 =
      ((((3 * r ^ 2 - 4 * r + 1) * e * B ^ 2 / ħ : ℝ) : ℂ)) • coordY := by
  rw [ncGaugeVarSeriesX_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

/-- First-order `r`-variation `(6.5)` of `ncGaugeSeriesY` as a formal star series. -/
noncomputable def ncGaugeVarSeriesY (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) :=
  FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((B : ℂ) • coordX) +
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
        ((((3 * r ^ 2 - 2 * r) * e * B ^ 2 / ħ : ℝ) : ℂ) • coordX)

theorem ncGaugeVarSeriesY_def (r e ħ B : ℝ) :
    ncGaugeVarSeriesY r e ħ B =
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) ((B : ℂ) • coordX) +
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
          FormalStarSeries.constLinear (ncPlaneStarCoeffs r)
            ((((3 * r ^ 2 - 2 * r) * e * B ^ 2 / ħ : ℝ) : ℂ) • coordX) := rfl

@[simp] theorem coeff_zero_ncGaugeVarSeriesY (r e ħ B : ℝ) :
    (ncGaugeVarSeriesY r e ħ B).coeff 0 = (B : ℂ) • coordX := by
  rw [ncGaugeVarSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_zero_constLinear,
    FormalStarSeries.coeff_zero_formalParam_mul, add_zero]

@[simp] theorem coeff_one_ncGaugeVarSeriesY (r e ħ B : ℝ) :
    (ncGaugeVarSeriesY r e ħ B).coeff 1 =
      ((((3 * r ^ 2 - 2 * r) * e * B ^ 2 / ħ : ℝ) : ℂ)) • coordX := by
  rw [ncGaugeVarSeriesY_def, FormalStarSeries.coeff_add, FormalStarSeries.coeff_succ_constLinear,
    zero_add, FormalStarSeries.coeff_succ_formalParam_mul, FormalStarSeries.coeff_zero_constLinear]

/-- Derivative and `ε = r' - r` polynomial expansions `(6.1)–(6.5)` justifying
`ncGaugeVarSeriesX` and `ncGaugeVarSeriesY`. -/
theorem ncGaugeVarSeries_eq_deriv_and_diff (r ε e ħ B : ℝ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    HasDerivAt (fun r' : ℝ ↦ ((r' - 1) * B : ℝ) * p.1 1) (B * p.1 1) r ∧
      HasDerivAt (fun r' : ℝ ↦ (r' * (r' - 1) ^ 2 * e * B ^ 2 / ħ : ℝ) * p.1 1)
        (((3 * r ^ 2 - 4 * r + 1) * e * B ^ 2 / ħ) * p.1 1) r ∧
      HasDerivAt (fun r' : ℝ ↦ (r' * B : ℝ) * p.1 0) (B * p.1 0) r ∧
      HasDerivAt (fun r' : ℝ ↦ (r' ^ 2 * (r' - 1) * e * B ^ 2 / ħ : ℝ) * p.1 0)
        (((3 * r ^ 2 - 2 * r) * e * B ^ 2 / ħ) * p.1 0) r ∧
      ((r + ε) * (r + ε - 1) ^ 2 - r * (r - 1) ^ 2 =
        (3 * r ^ 2 - 4 * r + 1) * ε + (3 * r - 2) * ε ^ 2 + ε ^ 3) ∧
      ((r + ε) ^ 2 * (r + ε - 1) - r ^ 2 * (r - 1) =
        (3 * r ^ 2 - 2 * r) * ε + (3 * r - 1) * ε ^ 2 + ε ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, by ring, by ring⟩
  · simpa only [one_mul] using
      (((hasDerivAt_id' r).sub_const 1).mul_const B).mul_const (p.1 1)
  · have hmul := (hasDerivAt_id' r).mul (((hasDerivAt_id' r).sub_const 1).pow 2)
    refine (((hmul.mul_const e).mul_const (B ^ 2)).div_const ħ |>.mul_const (p.1 1)).congr_deriv
      ?_
    simp only [Pi.pow_apply]; ring
  · simpa only [one_mul] using ((hasDerivAt_id' r).mul_const B).mul_const (p.1 0)
  · have hmul := ((hasDerivAt_id' r).pow 2).mul ((hasDerivAt_id' r).sub_const 1)
    refine (((hmul.mul_const e).mul_const (B ^ 2)).div_const ħ |>.mul_const (p.1 0)).congr_deriv
      ?_
    simp only [Pi.pow_apply]; ring

/-- Exact Appendix `x`-component verification `(6.4)` / `(6.8)–(6.11)` at orders `ϑ⁰` and `ϑ¹`. -/
theorem appendix_gaugeVar_x {r e ħ B : ℝ} (he : e ≠ 0) (hħ : ħ ≠ 0) :
    let γ : FormalStarSeries (ncPlaneStarCoeffs r) :=
      ((Complex.I * (ħ : ℂ) / (e : ℂ)) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)))
    let U : PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) := ncGaugePhase r e ħ B
    let Uinv : PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) :=
      ((isUnit_ncGaugePhase r e ħ B).unit⁻¹ :
        Units (PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)))).val
    let lhs := PowerSeries.coeff 1
      (U * PowerSeries.C (ncGaugeSeriesX r e ħ B) * Uinv +
        PowerSeries.C γ *
          (U * (PowerSeries.mapDerivation (ncStarDerivX r) :
            Module.End ℂ (PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)))) Uinv))
    lhs.coeff 0 = (ncGaugeVarSeriesX r e ħ B).coeff 0 ∧
      lhs.coeff 1 = (ncGaugeVarSeriesX r e ħ B).coeff 1 := by
  intro γ U Uinv lhs
  have hlhs : lhs = (ncStarDerivX r : Module.End ℂ _) (ncLambdaSeries r e ħ B) +
      (Complex.I * (e : ℂ) / (ħ : ℂ)) •
        (ncLambdaSeries r e ħ B * ncGaugeSeriesX r e ħ B -
          ncGaugeSeriesX r e ħ B * ncLambdaSeries r e ħ B) :=
    finiteGaugeTransform_coeff_one_eq_infinitesimal he hħ (ncStarDerivX r) _ _
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  refine ⟨?_, ?_⟩
  · rw [hlhs, FormalStarSeries.coeff_add, coeff_ncStarDerivX, coeff_zero_ncLambdaSeries,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_zero_mul,
      FormalStarSeries.coeff_zero_mul, mul_comm ((ncLambdaSeries r e ħ B).coeff 0), sub_self,
      smul_zero, add_zero, coeff_zero_ncGaugeVarSeriesX]
    ext p; simp [Derivation.leibniz]
  · rw [hlhs, FormalStarSeries.coeff_add, coeff_ncStarDerivX, coeff_one_ncLambdaSeries,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, starPoissonBracket_eq_coeff_one_comm,
      starPoissonBracket_ncPlane, coeff_zero_ncLambdaSeries, coeff_zero_ncGaugeSeriesX,
      coeff_one_ncGaugeVarSeriesX]
    ext p; simp [Derivation.leibniz]; field_simp [hħc]; simp only [Complex.I_sq]; ring

/-- Exact Appendix `y`-component verification `(6.5)` / `(6.12)` at orders `ϑ⁰` and `ϑ¹`. -/
theorem appendix_gaugeVar_y {r e ħ B : ℝ} (he : e ≠ 0) (hħ : ħ ≠ 0) :
    let γ : FormalStarSeries (ncPlaneStarCoeffs r) :=
      ((Complex.I * (ħ : ℂ) / (e : ℂ)) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)))
    let U : PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) := ncGaugePhase r e ħ B
    let Uinv : PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)) :=
      ((isUnit_ncGaugePhase r e ħ B).unit⁻¹ :
        Units (PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)))).val
    let lhs := PowerSeries.coeff 1
      (U * PowerSeries.C (ncGaugeSeriesY r e ħ B) * Uinv +
        PowerSeries.C γ *
          (U * (PowerSeries.mapDerivation (ncStarDerivY r) :
            Module.End ℂ (PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r)))) Uinv))
    lhs.coeff 0 = (ncGaugeVarSeriesY r e ħ B).coeff 0 ∧
      lhs.coeff 1 = (ncGaugeVarSeriesY r e ħ B).coeff 1 := by
  intro γ U Uinv lhs
  have hlhs : lhs = (ncStarDerivY r : Module.End ℂ _) (ncLambdaSeries r e ħ B) +
      (Complex.I * (e : ℂ) / (ħ : ℂ)) •
        (ncLambdaSeries r e ħ B * ncGaugeSeriesY r e ħ B -
          ncGaugeSeriesY r e ħ B * ncLambdaSeries r e ħ B) :=
    finiteGaugeTransform_coeff_one_eq_infinitesimal he hħ (ncStarDerivY r) _ _
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  refine ⟨?_, ?_⟩
  · rw [hlhs, FormalStarSeries.coeff_add, coeff_ncStarDerivY, coeff_zero_ncLambdaSeries,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_zero_mul,
      FormalStarSeries.coeff_zero_mul, mul_comm ((ncLambdaSeries r e ħ B).coeff 0), sub_self,
      smul_zero, add_zero, coeff_zero_ncGaugeVarSeriesY]
    ext p; simp [Derivation.leibniz]
  · rw [hlhs, FormalStarSeries.coeff_add, coeff_ncStarDerivY, coeff_one_ncLambdaSeries,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, starPoissonBracket_eq_coeff_one_comm,
      starPoissonBracket_ncPlane, coeff_zero_ncLambdaSeries, coeff_zero_ncGaugeSeriesY,
      coeff_one_ncGaugeVarSeriesY]
    ext p; simp [Derivation.leibniz]; field_simp [hħc]; simp only [Complex.I_sq]; ring

private theorem coeff_two_mul_of_coeff_zero_one {P : Type*} [CommRing P] [Algebra ℂ P]
    {c : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    (u v : FormalStarSeries c) (hu0 : u.coeff 0 = 1) (hv0 : v.coeff 0 = 1) :
    (u * v).coeff 2 = v.coeff 2 + u.coeff 1 * v.coeff 1 + u.coeff 2 := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [FormalStarSeries.coeff_mul, ha2, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [ha2, ha1, ha0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  dsimp only; simp [hu0, hv0, hc.coeff_zero_apply, hc.one_left_succ, hc.one_right_succ]; ring

private theorem coeff_three_mul_of_coeff_zero_one {P : Type*} [CommRing P] [Algebra ℂ P]
    {c : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P} [Fact (LinearMap.IsStarProductCoeffs c)]
    (u v : FormalStarSeries c) (hu0 : u.coeff 0 = 1) (hv0 : v.coeff 0 = 1) :
    (u * v).coeff 3 =
      v.coeff 3 + u.coeff 1 * v.coeff 2 + u.coeff 2 * v.coeff 1 + u.coeff 3 +
        c 1 (u.coeff 1) (v.coeff 1) := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [FormalStarSeries.coeff_mul, ha3, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only; rw [ha3, ha2, ha1, ha0]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  dsimp only; simp [hu0, hv0, hc.coeff_zero_apply, hc.one_left_succ, hc.one_right_succ]; ring

private theorem starExp_formalParam_constLinear_coeffs (r : ℝ) (g : SmoothPlane) :
    (FormalStarSeries.starExp (FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) g)).coeff 0 = 1 ∧
      (FormalStarSeries.starExp (FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) g)).coeff 1 = g ∧
      (FormalStarSeries.starExp (FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) g)).coeff 2 =
        algebraMap ℚ ℂ (2 ! : ℚ)⁻¹ • (g * g) ∧
      (FormalStarSeries.starExp (FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) g)).coeff 3 =
        algebraMap ℚ ℂ (2 ! : ℚ)⁻¹ • ncPlaneStarCoeffs r 1 g g +
          algebraMap ℚ ℂ (3 ! : ℚ)⁻¹ • (g * g * g) := by
  let f : FormalStarSeries (ncPlaneStarCoeffs r) :=
    FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) g
  change (FormalStarSeries.starExp f).coeff 0 = 1 ∧
    (FormalStarSeries.starExp f).coeff 1 = g ∧
    (FormalStarSeries.starExp f).coeff 2 = algebraMap ℚ ℂ (2 ! : ℚ)⁻¹ • (g * g) ∧
    (FormalStarSeries.starExp f).coeff 3 =
      algebraMap ℚ ℂ (2 ! : ℚ)⁻¹ • ncPlaneStarCoeffs r 1 g g +
        algebraMap ℚ ℂ (3 ! : ℚ)⁻¹ • (g * g * g)
  have hc0 : LinearMap.IsStarProductCoeffs (ncPlaneStarCoeffs r) := Fact.out
  have hf0 : f.coeff 0 = 0 := FormalStarSeries.coeff_zero_formalParam_mul _
  have hf1 : f.coeff 1 = g := by simp [f]
  have hf2 : f.coeff 2 = 0 := by simp [f]
  have hf3 : f.coeff 3 = 0 := by simp [f]
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have hff0 : (f * f).coeff 0 = 0 := by simp [hf0]
  have hff1 : (f * f).coeff 1 = 0 := by
    rw [FormalStarSeries.coeff_mul, ha1, Finset.sum_pair (by decide)]
    dsimp only; rw [ha1, ha0, Finset.sum_pair (by decide), Finset.sum_singleton]; simp [hf0]
  have hff2 : (f * f).coeff 2 = g * g := by
    rw [FormalStarSeries.coeff_mul, ha2, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; rw [ha2, ha1, ha0, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_singleton]
    dsimp only; simp [hf0, hf1, hf2, hc0.coeff_zero_apply]
  have hff3 : (f * f).coeff 3 = ncPlaneStarCoeffs r 1 g g := by
    rw [FormalStarSeries.coeff_mul, ha3, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; rw [ha3, ha2, ha1, ha0]
    repeat rw [Finset.sum_insert (by decide)]
    repeat rw [Finset.sum_singleton]
    dsimp only; simp [hf0, hf1, hf2, hf3, hc0.coeff_zero_apply]
  have hfff3 : (f ^ 3).coeff 3 = g * g * g := by
    rw [pow_succ', FormalStarSeries.coeff_mul, ha3, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; rw [ha3, ha2, ha1, ha0]
    repeat rw [Finset.sum_insert (by decide)]
    repeat rw [Finset.sum_singleton]
    dsimp only; simp [pow_two, hf0, hf1, hf2, hf3, hff0, hff1, hff2, hc0.coeff_zero_apply]; ring
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  refine ⟨FormalStarSeries.coeff_zero_starExp f, (FormalStarSeries.coeff_one_starExp f).trans hf1,
    ?_, ?_⟩
  · rw [FormalStarSeries.coeff_starExp_of_le hf0 (n := 2) (m := 2) le_rfl, hr3,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      pow_zero, pow_one, pow_two]
    simp [hf2, hff2]
  · rw [FormalStarSeries.coeff_starExp_of_le hf0 (n := 3) (m := 3) le_rfl, hr4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, pow_zero, pow_one, pow_two]
    simp [hf3, hff3, hfff3]

private theorem ncPlaneStarCoeffs_one_coordXY_self (r : ℝ) :
    ncPlaneStarCoeffs r 1 (coordX * coordY) (coordX * coordY) =
      (-Complex.I * ((2 * r - 1 : ℝ) : ℂ)) • (coordX * coordY) := by
  rw [ncPlaneStarCoeffs_def, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_one_apply_apply,
    ncStarWeightLeft_def, ncStarWeightRight_def]
  ext p; simp [Derivation.leibniz]; ring

/-- Counterexample to the claim `U⁻¹ *^{r'} U = 1` between `(3.38)` and `(3.39)`: for the
`*ʳ`-unit `U = starExp (formalParam _ * constLinear _ (coordX * coordY))` with `*ʳ`-inverse
`U⁻¹ = starExp (-(formalParam _ * constLinear _ (coordX * coordY)))`, evaluating `U⁻¹ *^{r'} U`
gives `coeff 0 = 1`, `coeff 1 = 0`, `coeff 2 = 0`, and
`coeff 3 = (-2 i (r - r')) • (coordX * coordY)`. -/
theorem starExp_inv_mul_rPrime_coeff_three (r r' : ℝ) :
    let f : FormalStarSeries (ncPlaneStarCoeffs r) :=
      FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (coordX * coordY)
    let U : FormalStarSeries (ncPlaneStarCoeffs r) := FormalStarSeries.starExp f
    let Uinv : FormalStarSeries (ncPlaneStarCoeffs r) := FormalStarSeries.starExp (-f)
    let U' : FormalStarSeries (ncPlaneStarCoeffs r') := ⟨U.toPowerSeries⟩
    let Uinv' : FormalStarSeries (ncPlaneStarCoeffs r') := ⟨Uinv.toPowerSeries⟩
    Uinv * U = 1 ∧
      (Uinv' * U').coeff 0 = 1 ∧
      (Uinv' * U').coeff 1 = 0 ∧
      (Uinv' * U').coeff 2 = 0 ∧
      (Uinv' * U').coeff 3 = (-2 * Complex.I * ((r - r' : ℝ) : ℂ)) • (coordX * coordY) := by
  intro f U Uinv U' Uinv'
  obtain ⟨hU0, hU1, hU2, hU3⟩ := starExp_formalParam_constLinear_coeffs r (coordX * coordY)
  change U.coeff 0 = 1 at hU0
  change U.coeff 1 = coordX * coordY at hU1
  change U.coeff 2 = algebraMap ℚ ℂ (2 ! : ℚ)⁻¹ • ((coordX * coordY) * (coordX * coordY)) at hU2
  change U.coeff 3 = algebraMap ℚ ℂ (2 ! : ℚ)⁻¹ •
      ncPlaneStarCoeffs r 1 (coordX * coordY) (coordX * coordY) +
    algebraMap ℚ ℂ (3 ! : ℚ)⁻¹ •
      ((coordX * coordY) * (coordX * coordY) * (coordX * coordY)) at hU3
  have hneg : -f = FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (-(coordX * coordY)) := by
    simp only [f, map_neg, mul_neg]
  have hUinv_eq : Uinv = FormalStarSeries.starExp
      (FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (-(coordX * coordY))) :=
    congrArg FormalStarSeries.starExp hneg
  obtain ⟨hV0, hV1, hV2, hV3⟩ := starExp_formalParam_constLinear_coeffs r (-(coordX * coordY))
  rw [← hUinv_eq] at hV0 hV1 hV2 hV3
  have hU' : ∀ k, U'.coeff k = U.coeff k := fun k ↦
    (FormalStarSeries.coeff_mk k U.toPowerSeries).trans (FormalStarSeries.coeff_def k U).symm
  have hV' : ∀ k, Uinv'.coeff k = Uinv.coeff k := fun k ↦
    (FormalStarSeries.coeff_mk k Uinv.toPowerSeries).trans (FormalStarSeries.coeff_def k Uinv).symm
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have hc' : LinearMap.IsStarProductCoeffs (ncPlaneStarCoeffs r') := Fact.out
  refine ⟨FormalStarSeries.starExp_neg_mul (FormalStarSeries.coeff_zero_formalParam_mul _),
    ?_, ?_, ?_, ?_⟩
  · rw [FormalStarSeries.coeff_zero_mul, hV', hU', hV0, hU0, one_mul]
  · rw [FormalStarSeries.coeff_mul, ha1, Finset.sum_pair (by decide)]
    dsimp only; rw [ha1, ha0, Finset.sum_pair (by decide), Finset.sum_singleton]
    dsimp only; simp [hV', hU', hV0, hU0, hV1, hU1, hc'.coeff_zero_apply, hc'.one_left_succ]
  · rw [coeff_two_mul_of_coeff_zero_one Uinv' U' (hV' 0 ▸ hV0) (hU' 0 ▸ hU0),
      hV', hU', hV', hU', hV1, hV2, hU1, hU2]
    ext p; simp; norm_num; ring
  · rw [coeff_three_mul_of_coeff_zero_one Uinv' U' (hV' 0 ▸ hV0) (hU' 0 ▸ hU0),
      hV', hU', hV', hU', hV', hU', hV1, hV2, hV3, hU1, hU2, hU3]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [ncPlaneStarCoeffs_one_coordXY_self r, ncPlaneStarCoeffs_one_coordXY_self r']
    ext p; simp; norm_num; ring

/-- Whenever `r ≠ r'`, `U⁻¹ *^{r'} U ≠ 1` for the `*ʳ`-unit
`U = starExp (formalParam _ * constLinear _ (coordX * coordY))`. -/
theorem starExp_inv_mul_rPrime_ne_one {r r' : ℝ} (hrr' : r ≠ r') :
    let f : FormalStarSeries (ncPlaneStarCoeffs r) :=
      FormalStarSeries.formalParam (ncPlaneStarCoeffs r) *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) (coordX * coordY)
    let U : FormalStarSeries (ncPlaneStarCoeffs r) := FormalStarSeries.starExp f
    let Uinv : FormalStarSeries (ncPlaneStarCoeffs r) := FormalStarSeries.starExp (-f)
    let U' : FormalStarSeries (ncPlaneStarCoeffs r') := ⟨U.toPowerSeries⟩
    let Uinv' : FormalStarSeries (ncPlaneStarCoeffs r') := ⟨Uinv.toPowerSeries⟩
    Uinv' * U' ≠ 1 := by
  intro f U Uinv U' Uinv' hEq
  have h3 := congrArg (FormalStarSeries.coeff 3) hEq
  rw [(starExp_inv_mul_rPrime_coeff_three r r').2.2.2.2, FormalStarSeries.coeff_succ_one] at h3
  have hpt := congrArg (fun (f0 : SmoothPlane) ↦ f0 ⟨EuclideanSpace.single 0 1 +
    EuclideanSpace.single 1 1, Set.mem_univ _⟩) h3
  suffices h : r = r' from hrr' h
  simpa [EuclideanSpace.single, Complex.I_ne_zero, sub_eq_zero] using hpt

end GaugeTransformationAndAppendix

section Asymptotics

private theorem eventually_abs_linear_le_half (c : ℝ) :
    ∀ᶠ ϑ : ℝ in 𝓝 (0 : ℝ), |c * ϑ| ≤ 1 / 2 := by
  have hcont : Continuous (fun ϑ : ℝ ↦ |c * ϑ|) := (continuous_const.mul continuous_id).abs
  exact ((hcont.tendsto 0).eventually (Iio_mem_nhds (by norm_num : |c * (0 : ℝ)| < 1 / 2))).mono
    fun _ hϑ ↦ hϑ.le

private theorem abs_two_div_one_add_sqrt_sub_le (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |2 / (1 + Real.sqrt (1 + u)) - (1 - u / 4)| ≤ u ^ 2 := by
  have hu_le : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  set s : ℝ := Real.sqrt (1 + u)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have h1s0 : 1 + s ≠ 0 := by linarith
  have hconj_ge : (7 / 8 : ℝ) ≤ (1 + u / 4) + s * (1 - u / 4) := by
    have h1 : (7 / 8 : ℝ) ≤ 1 + u / 4 := by linarith
    have h2 : 0 ≤ s * (1 - u / 4) := mul_nonneg hs0 (by linarith)
    linarith
  have hden_ge : (7 / 8 : ℝ) ≤ (1 + s) * ((1 + u / 4) + s * (1 - u / 4)) := by
    have h1s_ge : (1 : ℝ) ≤ 1 + s := by linarith
    nlinarith
  have hden_pos : 0 < (1 + s) * ((1 + u / 4) + s * (1 - u / 4)) := by
    have h1 : 0 < 1 + s := by linarith
    have h2 : 0 < (1 + u / 4) + s * (1 - u / 4) := by linarith
    exact mul_pos h1 h2
  have hprod_eq :
      (2 - (1 + s) * (1 - u / 4)) * ((1 + s) * ((1 + u / 4) + s * (1 - u / 4))) =
        u ^ 2 * (1 / 2 - u / 16) * (1 + s) := by
    calc
      (2 - (1 + s) * (1 - u / 4)) * ((1 + s) * ((1 + u / 4) + s * (1 - u / 4)))
          = (1 + s) * (((1 + u / 4) ^ 2 - s ^ 2 * (1 - u / 4) ^ 2)) := by ring
      _ = (1 + s) * (((1 + u / 4) ^ 2 - (1 + u) * (1 - u / 4) ^ 2)) := by rw [hs_sq]
      _ = u ^ 2 * (1 / 2 - u / 16) * (1 + s) := by ring
  have hdiff : 2 / (1 + s) - (1 - u / 4) =
      u ^ 2 * (1 / 2 - u / 16) / ((1 + s) * ((1 + u / 4) + s * (1 - u / 4))) := by
    rw [div_sub' h1s0, div_eq_div_iff h1s0 hden_pos.ne']; exact hprod_eq
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hnum_le : |u ^ 2 * (1 / 2 - u / 16)| ≤ (7 / 8 : ℝ) * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    have hlin : |1 / 2 - u / 16| ≤ 7 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_nonneg u]
  rw [div_le_iff₀ hden_pos]
  exact (hnum_le.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hden_ge (sq_nonneg u))

private theorem abs_inv_one_sub_sub_one_add_le (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |(1 - u)⁻¹ - (1 + u)| ≤ 2 * u ^ 2 := by
  have hu_le : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  have hdiff : (1 - u)⁻¹ - (1 + u) = u ^ 2 / (1 - u) := by
    field_simp [show 1 - u ≠ 0 by linarith]; ring
  rw [hdiff, abs_div, abs_of_nonneg (sq_nonneg u), abs_of_pos (by linarith),
    div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg u]

private theorem isBigO_sq_of_bound (c : ℝ) {f : ℝ → ℝ}
    (hf : ∀ᶠ ϑ : ℝ in 𝓝 (0 : ℝ), |f ϑ| ≤ c * ϑ ^ 2) :
    f =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) :=
  Asymptotics.IsBigO.of_bound c <| hf.mono fun ϑ hϑ ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ϑ)] using hϑ

private theorem isBigO_ofReal_mul_const {f g : ℝ → ℝ} (c : ℂ) (h : f =O[𝓝 (0 : ℝ)] g) :
    (fun ϑ : ℝ ↦ (f ϑ : ℂ) * c) =O[𝓝 (0 : ℝ)] g := by
  obtain ⟨C, hC⟩ := h.bound
  exact Asymptotics.IsBigO.of_bound (C * ‖c‖) (hC.mono fun ϑ hϑ ↦ by
    simp only [Complex.norm_mul, Complex.norm_real]
    calc
      ‖f ϑ‖ * ‖c‖ ≤ C * ‖g ϑ‖ * ‖c‖ := mul_le_mul_of_nonneg_right hϑ (norm_nonneg c)
      _ = C * ‖c‖ * ‖g ϑ‖ := by ring)

private theorem isBigO_id_of_isBigO_sq {f : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2)) :
    f =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  refine (eventually_abs_linear_le_half 1).mono fun ϑ hϑ ↦ ?_
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, pow_two, abs_mul]
  exact (mul_le_mul_of_nonneg_right (by simpa using hϑ.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    (abs_nonneg ϑ)).trans_eq (one_mul |ϑ|)

private theorem isBigO_sq_mul_linear_of_sub {g : ℝ → ℝ} {L c₁ : ℝ}
    (hg : (fun ϑ : ℝ ↦ g ϑ - (L + c₁ * ϑ)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2)) :
    (fun ϑ : ℝ ↦ ϑ * (g ϑ ^ 2 - L ^ 2)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  have hcm : (fun ϑ : ℝ ↦ c₁ * ϑ) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ) :=
    Asymptotics.IsBigO.of_bound |c₁| <| Filter.Eventually.of_forall fun ϑ ↦ by
      simp [Real.norm_eq_abs]
  have hsub : (fun ϑ : ℝ ↦ g ϑ - L) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ) :=
    ((isBigO_id_of_isBigO_sq hg).add hcm).congr_left fun _ ↦ by ring
  have hadd : (fun ϑ : ℝ ↦ g ϑ + L) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := hsub.bound
    refine Asymptotics.IsBigO.of_bound (1 + 2 * |L|)
      ((hC.and (eventually_abs_linear_le_half (|C| + 1))).mono fun ϑ ⟨h1, h2⟩ ↦ ?_)
    rw [Real.norm_eq_abs, norm_one, mul_one]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hbd1 : |g ϑ - L| ≤ 1 := by
      have hC_le : C * |ϑ| ≤ (|C| + 1) * |ϑ| :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (abs_nonneg ϑ)
      have hhalf : (|C| + 1) * |ϑ| ≤ 1 / 2 := by
        rwa [abs_mul, abs_of_pos (by positivity : 0 < |C| + 1)] at h2
      linarith
    have htri : |g ϑ + L| = |(g ϑ - L) + 2 * L| := by ring_nf
    rw [htri]
    calc
      |(g ϑ - L) + 2 * L| ≤ |g ϑ - L| + |2 * L| := abs_add_le _ _
      _ ≤ 1 + 2 * |L| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsq : (fun ϑ : ℝ ↦ g ϑ ^ 2 - L ^ 2) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ) :=
    (hsub.mul hadd).congr (fun _ ↦ by ring) (fun _ ↦ mul_one _)
  simpa only [pow_two] using
    (Asymptotics.isBigO_refl (fun ϑ : ℝ ↦ ϑ) (𝓝 (0 : ℝ))).mul hsq

/-- Asymptotic expansion `bBar r e ħ ϑ B = B + r (r - 1) e ϑ B² / ħ + O(ϑ²)` as `ϑ → 0`. -/
theorem bBar_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ bBar r e ħ ϑ B - (B + r * (r - 1) * e * ϑ * B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  let k : ℝ := -4 * r * (r - 1) * e * B / ħ
  refine isBigO_sq_of_bound (|B| * k ^ 2) ((eventually_abs_linear_le_half k).mono fun ϑ hϑ ↦ ?_)
  set u : ℝ := k * ϑ
  have hdisc_eq : ncDisc r e ħ ϑ B = ħ ^ 2 * (1 + u) := by
    rw [ncDisc_def]; dsimp only [u, k]; field_simp [hħ.ne']; ring
  have hs_eq : Real.sqrt (ncDisc r e ħ ϑ B) = ħ * Real.sqrt (1 + u) := by
    rw [hdisc_eq, Real.sqrt_mul (sq_nonneg ħ), Real.sqrt_sq hħ.le]
  have hbBar_eq : bBar r e ħ ϑ B = B * (2 / (1 + Real.sqrt (1 + u))) := by
    rw [bBar_def, ncDenom_def, hs_eq]
    have h1s0 : 1 + Real.sqrt (1 + u) ≠ 0 := by linarith [Real.sqrt_nonneg (1 + u)]
    field_simp [hħ.ne', h1s0]
  have hlin_eq : B + r * (r - 1) * e * ϑ * B ^ 2 / ħ = B * (1 - u / 4) := by
    dsimp only [u, k]; field_simp [hħ.ne']; ring
  rw [hbBar_eq, hlin_eq, ← mul_sub, abs_mul]
  calc
    |B| * |2 / (1 + Real.sqrt (1 + u)) - (1 - u / 4)| ≤ |B| * u ^ 2 :=
      mul_le_mul_of_nonneg_left (abs_two_div_one_add_sqrt_sub_le u hϑ) (abs_nonneg B)
    _ = |B| * k ^ 2 * ϑ ^ 2 := by dsimp only [u]; ring

/-- Asymptotic expansion `(4.1)`:
`\mathfrak{B} = B + 4 r (r - 1) e \vartheta B^2 / \hbar + O(\vartheta^2)` as `\vartheta → 0`. -/
theorem swMagField_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ swMagField r e ħ ϑ B - (B + 4 * r * (r - 1) * e * ϑ * B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  let k : ℝ := 4 * r * (r - 1) * e * B / ħ
  refine isBigO_sq_of_bound (2 * |B| * k ^ 2)
    ((eventually_abs_linear_le_half k).mono fun ϑ hϑ ↦ ?_)
  set u : ℝ := k * ϑ
  have hsw_eq : swMagField r e ħ ϑ B = B * (1 - u)⁻¹ := by
    rw [swMagField_def]
    have hrem0 : ħ - 4 * r * (r - 1) * e * ϑ * B ≠ 0 := by
      have hdiv : 4 * r * (r - 1) * e * ϑ * B / ħ ≤ 1 / 2 := by
        rw [show 4 * r * (r - 1) * e * ϑ * B / ħ = u from by dsimp only [u, k]; ring]
        exact (abs_le.mp hϑ).2
      rw [div_le_iff₀ hħ] at hdiv; linarith
    dsimp only [u, k]; field_simp [hħ.ne', hrem0]
  have hlin_eq : B + 4 * r * (r - 1) * e * ϑ * B ^ 2 / ħ = B * (1 + u) := by
    dsimp only [u, k]; field_simp [hħ.ne']
  rw [hsw_eq, hlin_eq, ← mul_sub, abs_mul]
  calc
    |B| * |(1 - u)⁻¹ - (1 + u)| ≤ |B| * (2 * u ^ 2) :=
      mul_le_mul_of_nonneg_left (abs_inv_one_sub_sub_one_add_le u hϑ) (abs_nonneg B)
    _ = 2 * |B| * k ^ 2 * ϑ ^ 2 := by dsimp only [u]; ring

/-- Asymptotic expansion `(6.1)`: `ncFieldCoeffX` expanded in `B` to `O(\vartheta^2)`. -/
theorem ncFieldCoeffX_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ncFieldCoeffX r e ħ ϑ B -
        ((r - 1) * B + r * (r - 1) ^ 2 * e * ϑ * B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) :=
  ((bBar_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left (r - 1)).congr_left fun ϑ ↦ by
    rw [ncFieldCoeffX_eq_mul_bBar]; ring

/-- Asymptotic expansion `(6.2)`: `ncFieldCoeffY` expanded in `B` to `O(\vartheta^2)`. -/
theorem ncFieldCoeffY_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ncFieldCoeffY r e ħ ϑ B -
        (r * B + r ^ 2 * (r - 1) * e * ϑ * B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) :=
  ((bBar_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left r).congr_left fun ϑ ↦ by
    rw [ncFieldCoeffY_eq_mul_bBar]; ring

/-- Pointwise `SmoothPlane` asymptotic expansion `(6.1)` for `ncGaugePlaneX`. -/
theorem ncGaugePlaneX_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    (fun ϑ : ℝ ↦ ncGaugePlaneX r e ħ ϑ B p -
        (((r - 1) * B + r * (r - 1) ^ 2 * e * ϑ * B ^ 2 / ħ : ℝ) : ℂ) * coordY p)
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  refine (isBigO_ofReal_mul_const (coordY p)
    (ncFieldCoeffX_isBigO_sq (r := r) (e := e) (B := B) hħ)).congr_left fun ϑ ↦ ?_
  simp [ncGaugePlaneX_apply]; ring

/-- Pointwise `SmoothPlane` asymptotic expansion `(6.2)` for `ncGaugePlaneY`. -/
theorem ncGaugePlaneY_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    (fun ϑ : ℝ ↦ ncGaugePlaneY r e ħ ϑ B p -
        (((r * B + r ^ 2 * (r - 1) * e * ϑ * B ^ 2 / ħ : ℝ) : ℂ)) * coordX p)
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  refine (isBigO_ofReal_mul_const (coordX p)
    (ncFieldCoeffY_isBigO_sq (r := r) (e := e) (B := B) hħ)).congr_left fun ϑ ↦ ?_
  simp [ncGaugePlaneY_apply]; ring

private theorem swMagField_sq_linear_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ϑ * (swMagField r e ħ ϑ B ^ 2 - B ^ 2)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) :=
  isBigO_sq_mul_linear_of_sub (L := B) (c₁ := 4 * r * (r - 1) * e * B ^ 2 / ħ)
    ((swMagField_isBigO_sq (r := r) (e := e) (B := B) hħ).congr_left fun _ ↦ by ring)

/-- Asymptotic Seiberg–Witten map `(4.10)`: `ncFieldCoeffX` in terms of `swMagField`
(`\mathfrak{B}`) up to `O(\vartheta^2)`. -/
theorem ncFieldCoeffX_sw_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ncFieldCoeffX r e ħ ϑ B -
        ((r - 1) * swMagField r e ħ ϑ B -
          3 * r * (r - 1) ^ 2 * e * ϑ * swMagField r e ħ ϑ B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  have h1 := ncFieldCoeffX_isBigO_sq (r := r) (e := e) (B := B) hħ
  have h2 := (swMagField_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left (-(r - 1))
  have h3 := (swMagField_sq_linear_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left
    (3 * r * (r - 1) ^ 2 * e / ħ)
  exact ((h1.add h2).add h3).congr_left fun _ ↦ by ring

/-- Asymptotic Seiberg–Witten map `(4.14)`: `ncFieldCoeffY` in terms of `swMagField`
(`\mathfrak{B}`) up to `O(\vartheta^2)`. -/
theorem ncFieldCoeffY_sw_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ncFieldCoeffY r e ħ ϑ B -
        (r * swMagField r e ħ ϑ B +
          3 * r ^ 2 * (1 - r) * e * ϑ * swMagField r e ħ ϑ B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  have h1 := ncFieldCoeffY_isBigO_sq (r := r) (e := e) (B := B) hħ
  have h2 := (swMagField_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left (-r)
  have h3 := (swMagField_sq_linear_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left
    (-3 * r ^ 2 * (1 - r) * e / ħ)
  exact ((h1.add h2).add h3).congr_left fun _ ↦ by ring

/-- Asymptotic Seiberg–Witten field strength `(4.19)`:
`B = \mathfrak{B} + 4 r (1 - r) e \vartheta \mathfrak{B}^2 / \hbar + O(\vartheta^2)` as
`\vartheta → 0`. -/
theorem magField_sw_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ B - (swMagField r e ħ ϑ B +
        4 * r * (1 - r) * e * ϑ * swMagField r e ħ ϑ B ^ 2 / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  have h1 := (swMagField_isBigO_sq (r := r) (e := e) (B := B) hħ).neg_left
  have h2 := (swMagField_sq_linear_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left
    (-4 * r * (1 - r) * e / ħ)
  exact (h1.add h2).congr_left fun _ ↦ by ring

/-- Pointwise `SmoothPlane` tensor Seiberg–Witten asymptotics `(4.10)`, `(4.14)`, `(4.19)` at any
point `p`. -/
theorem ncGaugePlane_sw_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    (fun ϑ : ℝ ↦ ncGaugePlaneX r e ħ ϑ B p -
        (swCommGaugeX r e ħ ϑ B -
          (((e / ħ * ncThetaMatrix ϑ 0 1 : ℝ) : ℂ)) •
            (swCommGaugeX r e ħ ϑ B *
              (((3 * r - 1 : ℝ) : ℂ) • smoothPartialY (swCommGaugeX r e ħ ϑ B) +
                ((1 - r : ℝ) : ℂ) •
                  ((swFieldStrengthMatrix r e ħ ϑ B 1 0 : ℂ) • (1 : SmoothPlane))))) p)
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) ∧
      (fun ϑ : ℝ ↦ ncGaugePlaneY r e ħ ϑ B p -
        (swCommGaugeY r e ħ ϑ B -
          (((e / ħ * ncThetaMatrix ϑ 1 0 : ℝ) : ℂ)) •
            (swCommGaugeY r e ħ ϑ B *
              (((2 - 3 * r : ℝ) : ℂ) • smoothPartialX (swCommGaugeY r e ħ ϑ B) +
                (r : ℂ) •
                  ((swFieldStrengthMatrix r e ħ ϑ B 0 1 : ℂ) • (1 : SmoothPlane))))) p)
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) ∧
      (fun ϑ : ℝ ↦ ((B : ℂ) • (1 : SmoothPlane)) p -
        (((swFieldStrengthMatrix r e ħ ϑ B 0 1 : ℂ) • (1 : SmoothPlane) +
          ((4 * e * r * (1 - r) / ħ * ncThetaMatrix ϑ 1 0 *
            swFieldStrengthMatrix r e ħ ϑ B 0 1 * swFieldStrengthMatrix r e ħ ϑ B 1 0 : ℝ) : ℂ) •
            (1 : SmoothPlane)) p))
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (isBigO_ofReal_mul_const (coordY p)
      (ncFieldCoeffX_sw_isBigO_sq (r := r) (e := e) (B := B) hħ)).congr_left fun ϑ ↦ ?_
    simp [ncGaugePlaneX_apply, swCommGaugeX_def, ncThetaMatrix_zero_one,
      swFieldStrengthMatrix_one_zero]; ring
  · refine (isBigO_ofReal_mul_const (coordX p)
      (ncFieldCoeffY_sw_isBigO_sq (r := r) (e := e) (B := B) hħ)).congr_left fun ϑ ↦ ?_
    simp [ncGaugePlaneY_apply, swCommGaugeY_def, ncThetaMatrix_one_zero,
      swFieldStrengthMatrix_zero_one]; ring
  · refine (isBigO_ofReal_mul_const (1 : ℂ)
      (magField_sw_isBigO_sq (r := r) (e := e) (B := B) hħ)).congr_left fun ϑ ↦ ?_
    simp [ncThetaMatrix_one_zero, swFieldStrengthMatrix_zero_one, swFieldStrengthMatrix_one_zero]
    ring

/-- Symmetric-gauge (`r = 1/2`) asymptotic Seiberg–Witten expansions `(4.20)` as `ϑ → 0`. -/
theorem sw_half_isBigO_sq {e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ncFieldCoeffX (1 / 2) e ħ ϑ B -
        (-(1 / 2) * swMagField (1 / 2) e ħ ϑ B -
          3 / 8 * e * ϑ * swMagField (1 / 2) e ħ ϑ B ^ 2 / ħ))
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) ∧
      (fun ϑ : ℝ ↦ ncFieldCoeffY (1 / 2) e ħ ϑ B -
        (1 / 2 * swMagField (1 / 2) e ħ ϑ B +
          3 / 8 * e * ϑ * swMagField (1 / 2) e ħ ϑ B ^ 2 / ħ))
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) ∧
      (fun ϑ : ℝ ↦ B - (swMagField (1 / 2) e ħ ϑ B +
        e * ϑ * swMagField (1 / 2) e ħ ϑ B ^ 2 / ħ))
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) :=
  ⟨(ncFieldCoeffX_sw_isBigO_sq (r := 1 / 2) (e := e) (B := B) hħ).congr_left fun _ ↦ by ring,
    (ncFieldCoeffY_sw_isBigO_sq (r := 1 / 2) (e := e) (B := B) hħ).congr_left fun _ ↦ by ring,
    (magField_sw_isBigO_sq (r := 1 / 2) (e := e) (B := B) hħ).congr_left fun _ ↦ by ring⟩

/-- Symmetric-gauge (`r = 1/2`) tensor Seiberg–Witten asymptotics `(4.20)` at any point `p`:
`A^{nc}_x = A_x - (e / (2 ħ)) θ^{xy} A_x (∂_y A_x + F_{yx}) + O(ϑ²)`,
`A^{nc}_y = A_y - (e / (2 ħ)) θ^{yx} A_y (∂_x A_y + F_{xy}) + O(ϑ²)`,
`F^{nc}_{xy} = F_{xy} + (e / ħ) θ^{yx} F_{xy} F_{yx} + O(ϑ²)`. -/
theorem ncGaugePlane_sw_half_isBigO_sq {e ħ B : ℝ} (hħ : 0 < ħ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    (fun ϑ : ℝ ↦ ncGaugePlaneX (1 / 2) e ħ ϑ B p -
        (swCommGaugeX (1 / 2) e ħ ϑ B -
          (((e / (2 * ħ) * ncThetaMatrix ϑ 0 1 : ℝ) : ℂ)) •
            (swCommGaugeX (1 / 2) e ħ ϑ B *
              (smoothPartialY (swCommGaugeX (1 / 2) e ħ ϑ B) +
                ((swFieldStrengthMatrix (1 / 2) e ħ ϑ B 1 0 : ℂ) • (1 : SmoothPlane))))) p)
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) ∧
      (fun ϑ : ℝ ↦ ncGaugePlaneY (1 / 2) e ħ ϑ B p -
        (swCommGaugeY (1 / 2) e ħ ϑ B -
          (((e / (2 * ħ) * ncThetaMatrix ϑ 1 0 : ℝ) : ℂ)) •
            (swCommGaugeY (1 / 2) e ħ ϑ B *
              (smoothPartialX (swCommGaugeY (1 / 2) e ħ ϑ B) +
                ((swFieldStrengthMatrix (1 / 2) e ħ ϑ B 0 1 : ℂ) • (1 : SmoothPlane))))) p)
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) ∧
      (fun ϑ : ℝ ↦ ((B : ℂ) • (1 : SmoothPlane)) p -
        (((swFieldStrengthMatrix (1 / 2) e ħ ϑ B 0 1 : ℂ) • (1 : SmoothPlane) +
          ((e / ħ * ncThetaMatrix ϑ 1 0 *
            swFieldStrengthMatrix (1 / 2) e ħ ϑ B 0 1 *
            swFieldStrengthMatrix (1 / 2) e ħ ϑ B 1 0 : ℝ) : ℂ) •
            (1 : SmoothPlane)) p))
        =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  obtain ⟨hX, hY, hF⟩ := ncGaugePlane_sw_isBigO_sq (r := 1 / 2) (e := e) (B := B) hħ p
  refine ⟨hX.congr_left fun ϑ ↦ ?_, hY.congr_left fun ϑ ↦ ?_, hF.congr_left fun ϑ ↦ ?_⟩
  · simp; ring
  · simp; ring
  · rw [show 4 * e * (1 / 2) * (1 - 1 / 2) / ħ = e / ħ by ring]

/-- Auxiliary scalar `\widetilde{B}` from equation `(6.10)` in the Appendix. -/
noncomputable def ncTildeB (r e ħ ϑ B : ℝ) : ℝ :=
  (B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1))) *
    (1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B)⁻¹

theorem ncTildeB_def (r e ħ ϑ B : ℝ) :
    ncTildeB r e ħ ϑ B =
      (B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1))) *
        (1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B)⁻¹ := rfl

/-- Consistency `(6.10)`: `ncTildeB` solves `(6.9)` when `1 + 2 e (1 - r) B ϑ / ncDenom ≠ 0`. -/
theorem ncTildeB_mul_eq {r e ħ ϑ B : ℝ}
    (hden : 1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B ≠ 0) :
    ncTildeB r e ħ ϑ B * (1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B) =
      B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1)) := by
  rw [ncTildeB_def, mul_assoc, inv_mul_cancel₀ hden, mul_one]

private theorem inv_ncDenom_sub_isBigO_id {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ 1 / ncDenom r e ħ ϑ B - 1 / (2 * ħ)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ) := by
  let k : ℝ := -4 * r * (r - 1) * e * B / ħ
  refine Asymptotics.IsBigO.of_bound (|k| / (2 * ħ))
    ((eventually_abs_linear_le_half k).mono fun ϑ hϑ ↦ ?_)
  have hdisc_eq : ncDisc r e ħ ϑ B = ħ ^ 2 * (1 + k * ϑ) := by
    rw [ncDisc_def]; dsimp only [k]; field_simp [hħ.ne']; ring
  have h1u : 0 < 1 + k * ϑ := by linarith [(abs_le.mp hϑ).1]
  have hs_eq : Real.sqrt (ncDisc r e ħ ϑ B) = ħ * Real.sqrt (1 + k * ϑ) := by
    rw [hdisc_eq, Real.sqrt_mul (sq_nonneg ħ), Real.sqrt_sq hħ.le]
  set s : ℝ := Real.sqrt (1 + k * ϑ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + k * ϑ := Real.sq_sqrt h1u.le
  have h1s0 : 1 + s ≠ 0 := by linarith
  have hdiff : 1 / ncDenom r e ħ ϑ B - 1 / (2 * ħ) = -(k * ϑ) / (2 * ħ * (1 + s) ^ 2) := by
    rw [ncDenom_def, hs_eq]; field_simp [hħ.ne', h1s0]; linear_combination -hs2
  have hden_ge : 2 * ħ ≤ 2 * ħ * (1 + s) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ (1 + s) ^ 2 by nlinarith]
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * ħ * (1 + s) ^ 2)]
  calc
    |k| * |ϑ| / (2 * ħ * (1 + s) ^ 2) ≤ |k| * |ϑ| / (2 * ħ) :=
      div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg k) (abs_nonneg ϑ)) (by positivity) hden_ge
    _ = |k| / (2 * ħ) * |ϑ| := by ring

/-- Asymptotic expansion `(6.10)`:
`\widetilde{B} = B + 3 e r (r - 1) B^2 \vartheta / \hbar + O(\vartheta^2)` as `\vartheta → 0`. -/
theorem ncTildeB_isBigO_sq {r e ħ B : ℝ} (hħ : 0 < ħ) :
    (fun ϑ : ℝ ↦ ncTildeB r e ħ ϑ B - (B + 3 * e * r * (r - 1) * B ^ 2 * ϑ / ħ))
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  let m : ℝ := e * (1 - r) * B / ħ
  have hden_o1 : (fun ϑ : ℝ ↦ (1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B)⁻¹ -
      (1 - e * (1 - r) * B * ϑ / ħ)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
    have hinv_diff :
        (fun ϑ : ℝ ↦ (1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B)⁻¹ -
          (1 - 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B))
          =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
      refine isBigO_sq_of_bound (2 * (2 * m) ^ 2)
        ((eventually_abs_linear_le_half (2 * m)).mono fun ϑ h2m ↦ ?_)
      set κ : ℝ := 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B
      have hκ_le : |κ| ≤ |2 * m * ϑ| := by
        rw [show κ = (ħ * (2 * m * ϑ)) / ncDenom r e ħ ϑ B by
          dsimp only [κ, m]; field_simp [hħ.ne']]
        rw [abs_div, abs_mul, abs_of_pos hħ, abs_of_pos (ncDenom_pos hħ),
          div_le_iff₀ (ncDenom_pos hħ)]
        calc
          ħ * |2 * m * ϑ| = |2 * m * ϑ| * ħ := mul_comm _ _
          _ ≤ |2 * m * ϑ| * ncDenom r e ħ ϑ B :=
            mul_le_mul_of_nonneg_left (le_ncDenom r e ħ ϑ B) (abs_nonneg _)
      have hbd := abs_inv_one_sub_sub_one_add_le (-κ) (by rw [abs_neg]; exact hκ_le.trans h2m)
      have hκ_sq : κ ^ 2 ≤ (2 * m * ϑ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg κ) hκ_le 2
      calc
        |(1 + κ)⁻¹ - (1 - κ)| = |(1 - (-κ))⁻¹ - (1 + (-κ))| := by ring_nf
        _ ≤ 2 * (-κ) ^ 2 := hbd
        _ ≤ 2 * (2 * m) ^ 2 * ϑ ^ 2 := by nlinarith
    have hden_lin :
        (fun ϑ : ℝ ↦ 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B -
          e * (1 - r) * B * ϑ / ħ) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) :=
      ((((Asymptotics.isBigO_refl (fun ϑ : ℝ ↦ ϑ) (𝓝 (0 : ℝ))).mul
        (inv_ncDenom_sub_isBigO_id (r := r) (e := e) (B := B) hħ)).const_mul_left
        (2 * e * (1 - r) * B))).congr (fun _ ↦ by ring) (fun ϑ ↦ by ring)
    exact (hinv_diff.sub hden_lin).congr_left fun _ ↦ by ring
  have hlin_diff :
      (fun ϑ : ℝ ↦ (B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1))) *
          (1 + 2 * e * (1 - r) * B * ϑ / ncDenom r e ħ ϑ B)⁻¹ -
        (B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1))) *
          (1 - e * (1 - r) * B * ϑ / ħ)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
    have h1 := hden_o1.const_mul_left B
    have h2 := (((Asymptotics.isBigO_refl (fun ϑ : ℝ ↦ ϑ) (𝓝 (0 : ℝ))).mul
      (isBigO_id_of_isBigO_sq hden_o1)).const_mul_left
      (e * B ^ 2 / ħ * ((r - 1) * (3 * r - 1)))).congr_right fun ϑ ↦ (pow_two ϑ).symm
    exact (h1.add h2).congr_left fun _ ↦ by ring
  have hquad :
      (fun ϑ : ℝ ↦ (B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1))) *
          (1 - e * (1 - r) * B * ϑ / ħ) -
        (B + 3 * e * r * (r - 1) * B ^ 2 * ϑ / ħ)) =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
    refine isBigO_sq_of_bound (|e ^ 2 * (1 - r) * B ^ 3 * ((r - 1) * (3 * r - 1)) / ħ ^ 2|)
      (Filter.Eventually.of_forall fun ϑ ↦ ?_)
    have heq : (B + e * B ^ 2 * ϑ / ħ * ((r - 1) * (3 * r - 1))) *
          (1 - e * (1 - r) * B * ϑ / ħ) - (B + 3 * e * r * (r - 1) * B ^ 2 * ϑ / ħ) =
        -(e ^ 2 * (1 - r) * B ^ 3 * ((r - 1) * (3 * r - 1)) / ħ ^ 2) * ϑ ^ 2 := by
      field_simp [hħ.ne']; ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ϑ)]
  exact (hlin_diff.add hquad).congr_left fun ϑ ↦ by rw [ncTildeB_def]; ring

/-- Pointwise `SmoothPlane` asymptotic expansion `(6.11)` for the noncommutative gauge function
`λ^{nc} = ε B x y + 3 e ε r (r - 1) ϑ B² x y / ħ + O(ϑ²)`. -/
theorem ncLambdaPlane_isBigO_sq {r e ħ B ε : ℝ} (hħ : 0 < ħ)
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    (fun ϑ : ℝ ↦
        (((ε * ncTildeB r e ħ ϑ B : ℝ) : ℂ) • (coordX * coordY)) p -
          (((ε * B : ℝ) : ℂ) • (coordX * coordY) +
            ((3 * e * ε * r * (r - 1) * ϑ * B ^ 2 / ħ : ℝ) : ℂ) • (coordX * coordY)) p)
      =O[𝓝 (0 : ℝ)] (fun ϑ : ℝ ↦ ϑ ^ 2) := by
  refine (isBigO_ofReal_mul_const ((coordX * coordY) p)
    ((ncTildeB_isBigO_sq (r := r) (e := e) (B := B) hħ).const_mul_left ε)).congr_left fun ϑ ↦ ?_
  simp; ring

end Asymptotics

end Papers.arxiv_2211_07192
