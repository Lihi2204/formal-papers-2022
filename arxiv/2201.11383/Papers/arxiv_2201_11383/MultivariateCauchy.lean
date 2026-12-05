module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v3), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.StudentT.Basic

/-!
# Multivariate Cauchy Distributions, Characteristic Functions, and Addition Closure

Formalization of the univariate, $p$-variate, and bivariate Cauchy probability density functions,
convolution closure for independent univariate and isotropic bivariate Cauchy variables, linear
projections, and characteristic functions from Yen-Chi Lee and Min-Hsiu Hsieh, *On the Capacity of
Zero-Drift First Arrival Position Channels in Diffusive Molecular Communication*
(`arXiv:2201.11383v3`, <https://arxiv.org/abs/2201.11383>).

## Main declarations

* `Papers.arxiv_2201_11383.univariateCauchyPDF_eq`,
  `Papers.arxiv_2201_11383.univariateCauchyPDF_eq'`,
  `Papers.arxiv_2201_11383.symmetricCauchyPDF_eq`,
  `Papers.arxiv_2201_11383.symmetricCauchyPDF_eq'`,
  `Papers.arxiv_2201_11383.multivariateCauchyPDF_eq`,
  `Papers.arxiv_2201_11383.bivariateCauchyPDF_eq`,
  `Papers.arxiv_2201_11383.bivariateIsoCauchyPDF_eq`,
  `Papers.arxiv_2201_11383.bivariateIsoCauchyPDF_zero_eq`: closed-form univariate, symmetric,
  $p$-variate, general bivariate, and central isotropic bivariate Cauchy densities.
* `Papers.arxiv_2201_11383.hasLaw_add_cauchyMeasure_zero`: closure of symmetric univariate
  Cauchy random variables under independent addition.
* `Papers.arxiv_2201_11383.map_inner_multivariateCauchy`,
  `Papers.arxiv_2201_11383.hasLaw_inner_multivariateCauchy`,
  `Papers.arxiv_2201_11383.charFun_multivariateCauchy`,
  `Papers.arxiv_2201_11383.charFun_bivariateIsoCauchy`,
  `Papers.arxiv_2201_11383.not_map_inner_multivariateCauchy_without_sqrt`: linear projections
  of multivariate Cauchy vectors onto univariate Cauchy laws with scale `√(vᵀ Σ v)`, characteristic
  functions of multivariate and isotropic bivariate Cauchy laws, and a `2`-dimensional
  counterexample showing the square root on the scale parameter cannot be omitted.
* `Papers.arxiv_2201_11383.conv_bivariateIsoCauchy`,
  `Papers.arxiv_2201_11383.hasLaw_add_bivariateIsoCauchy`,
  `Papers.arxiv_2201_11383.hasLaw_add_bivariateDiagCauchy`: convolution closure of isotropic
  bivariate Cauchy laws under independent addition.

## Source correspondence

`arXiv:2201.11383v3`:

* Appendix A (`Appendix-A.tex`, Eqs. (29)–(35)):
  `univariateCauchyPDF_eq`, `univariateCauchyPDF_eq'`, `symmetricCauchyPDF_eq`,
  `symmetricCauchyPDF_eq'`, `multivariateCauchyPDF_eq`, `bivariateCauchyPDF_eq`,
  `bivariateIsoCauchyPDF_eq`, and `bivariateIsoCauchyPDF_zero_eq`.
* Appendix C (`recap-B.tex`, Lemmas 1–3):
  `hasLaw_add_cauchyMeasure_zero`, `conv_bivariateIsoCauchy`, `hasLaw_add_bivariateIsoCauchy`,
  `hasLaw_add_bivariateDiagCauchy`, `map_inner_multivariateCauchy`,
  `hasLaw_inner_multivariateCauchy`, `charFun_multivariateCauchy`, `charFun_bivariateIsoCauchy`,
  and `not_map_inner_multivariateCauchy_without_sqrt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

/-! ### Univariate, $p$-variate, and bivariate Cauchy PDFs -/

/-- Closed-form univariate Cauchy probability density function with location `x₀` and positive
scale `γ`. -/
theorem univariateCauchyPDF_eq (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDFReal x₀ (NNReal.mk γ hγ.le) x =
      (Real.pi * γ)⁻¹ * (γ ^ 2 / ((x - x₀) ^ 2 + γ ^ 2)) := by
  rw [cauchyPDFReal_def x₀ (NNReal.mk γ hγ.le) x]
  simp only [NNReal.coe_mk]
  field_simp [Real.pi_ne_zero, hγ.ne', (by positivity : (x - x₀) ^ 2 + γ ^ 2 ≠ 0)]

/-- Quotient form of the univariate Cauchy probability density function with location `x₀` and
positive scale `γ`. -/
theorem univariateCauchyPDF_eq' (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDFReal x₀ (NNReal.mk γ hγ.le) x =
      (Real.pi * γ)⁻¹ * (1 + ((x - x₀) / γ) ^ 2)⁻¹ := by
  rw [cauchyPDFReal_def' x₀ (NNReal.mk γ hγ.le) x]
  simp only [NNReal.coe_inv, NNReal.coe_mk, mul_inv]

/-- Closed-form symmetric (zero-location) univariate Cauchy probability density function with
positive scale `γ`. -/
theorem symmetricCauchyPDF_eq {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDFReal 0 (NNReal.mk γ hγ.le) x = (γ / Real.pi) * (x ^ 2 + γ ^ 2)⁻¹ := by
  rw [cauchyPDFReal_def 0 (NNReal.mk γ hγ.le) x]
  simp only [sub_zero, NNReal.coe_mk]
  ring

/-- Quotient form of the symmetric (zero-location) univariate Cauchy probability density function
with positive scale `γ`. -/
theorem symmetricCauchyPDF_eq' {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    cauchyPDFReal 0 (NNReal.mk γ hγ.le) x = (Real.pi * γ)⁻¹ * (1 + (x / γ) ^ 2)⁻¹ := by
  simpa only [sub_zero] using univariateCauchyPDF_eq' 0 hγ x

/-- Closed-form $p$-variate Cauchy probability density function (`1` degree of freedom
multivariate $t$ density) with location `m` and positive-definite scale matrix `S`. -/
theorem multivariateCauchyPDF_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateTPDFReal m S 1 x =
      Real.Gamma ((1 + (Fintype.card ι : ℝ)) / 2) /
        (Real.Gamma (1 / 2) * Real.pi ^ ((Fintype.card ι : ℝ) / 2) * √S.det *
          (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) ^ ((1 + (Fintype.card ι : ℝ)) / 2)) := by
  have hq : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - m)
  rw [multivariateTPDFReal_of_posDef m zero_lt_one hS, one_mul, div_one,
    Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]

/-- Closed-form general bivariate Cauchy probability density function with location `m` and
positive-definite `2 × 2` scale matrix `S`. -/
theorem bivariateCauchyPDF_eq (m : EuclideanSpace ℝ (Fin 2))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin 2)) :
    multivariateTPDFReal m S 1 x =
      Real.Gamma (3 / 2) /
        (Real.pi ^ ((3 : ℝ) / 2) * √S.det *
          (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) ^ ((3 : ℝ) / 2)) := by
  rw [multivariateCauchyPDF_eq m hS x]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hpi : Real.Gamma (1 / 2) * Real.pi ^ ((2 : ℝ) / 2) = Real.pi ^ ((3 : ℝ) / 2) := by
    rw [div_self two_ne_zero, Real.rpow_one, Real.Gamma_one_half_eq,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    ring
  rw [hpi]
  norm_num

private lemma diagonal_fin2_eq_smul_one (c : ℝ) :
    Matrix.diagonal ![c, c] = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma posDef_smul_one_fin2 {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hγ)

private lemma inner_inv_smul_one_fin2 {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x⟫ =
      (x 0 ^ 2 + x 1 ^ 2) / γ ^ 2 := by
  have hinv : (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (γ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hγ).ne', one_smul]
  rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, sq, div_eq_inv_mul]

/-- Closed-form isotropic bivariate Cauchy probability density function centered at `m` with
positive scale `γ`. -/
theorem bivariateIsoCauchyPDF_eq (m : EuclideanSpace ℝ (Fin 2)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    multivariateTPDFReal m (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 x =
      (2 * Real.pi)⁻¹ *
        (γ / ((x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 + γ ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [bivariateCauchyPDF_eq m (posDef_smul_one_fin2 hγ) x, inner_inv_smul_one_fin2 hγ (x - m)]
  have hdet : √(γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = γ ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.sqrt_sq (sq_nonneg γ)]
  have hgamma : Real.Gamma (3 / 2) = 1 / 2 * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hxm0 : (x - m) 0 = x 0 - m 0 := rfl
  have hxm1 : (x - m) 1 = x 1 - m 1 := rfl
  have hbase : 1 + ((x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2) / γ ^ 2 =
      ((x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 + γ ^ 2) / γ ^ 2 := by
    field_simp [hγ.ne']
    ring
  have hpow : (((x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 + γ ^ 2) / γ ^ 2) ^ ((3 : ℝ) / 2) =
      ((x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 + γ ^ 2) ^ ((3 : ℝ) / 2) / γ ^ 3 := by
    rw [Real.div_rpow (by positivity) (sq_nonneg γ), ← Real.rpow_natCast_mul hγ.le]
    norm_num
  have hsum_pos : 0 < (x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 + γ ^ 2 := by positivity
  rw [hdet, hgamma, hpi, hxm0, hxm1, hbase, hpow]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne', hγ.ne',
    (Real.rpow_pos_of_pos hsum_pos _).ne']

/-- Closed-form central isotropic bivariate Cauchy probability density function with positive
scale `γ`. -/
theorem bivariateIsoCauchyPDF_zero_eq {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    multivariateTPDFReal 0 (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 x =
      (2 * Real.pi)⁻¹ * (γ / (x 0 ^ 2 + x 1 ^ 2 + γ ^ 2) ^ ((3 : ℝ) / 2)) := by
  simpa using bivariateIsoCauchyPDF_eq 0 hγ x

/-! ### Independent addition of univariate Cauchy variables -/

/-- Independent sum of symmetric univariate Cauchy random variables adds their scales. -/
theorem hasLaw_add_cauchyMeasure_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {σ τ : ℝ≥0} (hUV : IndepFun U V P)
    (hU : HasLaw U (cauchyMeasure 0 σ) P) (hV : HasLaw V (cauchyMeasure 0 τ) P) :
    HasLaw (U + V) (cauchyMeasure 0 (σ + τ)) P := by
  simpa only [zero_add] using hUV.hasLaw_add_cauchyMeasure hU hV

/-! ### Linear projections, characteristic functions, and bivariate convolution -/

/-- Any real linear projection `x ↦ ⟪v, x⟫` of a multivariate Cauchy vector with location `m`
and positive-semidefinite scale matrix `S` has the univariate Cauchy law with location `⟪v, m⟫`
and scale `√⟪v, S v⟫`. -/
theorem map_inner_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m v : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateTMeasure m S 1).map (fun x ↦ ⟪v, x⟫) =
      cauchyMeasure ⟪v, m⟫ (NNReal.mk √⟪v, S.toEuclideanLin v⟫ (Real.sqrt_nonneg _)) := by
  have haff := cauchyMeasure_map_affine 0 1 ⟪v, m⟫ √⟪v, S.toEuclideanLin v⟫
  have hnn : ‖√⟪v, S.toEuclideanLin v⟫‖₊ * (1 : ℝ≥0) =
      NNReal.mk √⟪v, S.toEuclideanLin v⟫ (Real.sqrt_nonneg _) := by
    ext
    simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [map_inner_multivariateTMeasure m v hS 1, studentTMeasure_one, haff, mul_zero, add_zero, hnn]

/-- Random-variable formulation of `map_inner_multivariateCauchy`. -/
theorem hasLaw_inner_multivariateCauchy {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateTMeasure m S 1) P) (v : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪v, X ω⟫)
      (cauchyMeasure ⟪v, m⟫ (NNReal.mk √⟪v, S.toEuclideanLin v⟫ (Real.sqrt_nonneg _))) P :=
  (HasLaw.mk (by fun_prop) (map_inner_multivariateCauchy m v hS)).fun_comp hX

/-- Counterexample in dimension `2` showing that the univariate Cauchy scale of `vᵀ X` is
`√(vᵀ Σ v)` rather than `vᵀ Σ v`: taking `μ = 0`, `Σ = 4 I₂`, and `v = (1, 0)ᵀ` gives
`Cauchy(0, 2) ≠ Cauchy(0, 4)`. -/
theorem not_map_inner_multivariateCauchy_without_sqrt :
    ∃ (m v : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧
        (multivariateTMeasure m S 1).map (fun x ↦ ⟪v, x⟫) ≠
          cauchyMeasure ⟪v, m⟫ (Real.toNNReal ⟪v, S.toEuclideanLin v⟫) := by
  let m : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hv : ⟪v, S.toEuclideanLin v⟫ = 4 := by
    dsimp only [S]
    rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_smul_right]
    simp [v]
  refine ⟨m, v, S, hS, ?_⟩
  rw [map_inner_multivariateCauchy m v hS.posSemidef, hv]
  let γ₁ : ℝ≥0 := NNReal.mk √(4 : ℝ) (Real.sqrt_nonneg 4)
  let γ₂ : ℝ≥0 := Real.toNNReal (4 : ℝ)
  change cauchyMeasure ⟪v, m⟫ γ₁ ≠ cauchyMeasure ⟪v, m⟫ γ₂
  intro heq
  have hcf := congrArg (fun μ ↦ charFun μ (1 : ℝ)) heq
  rw [charFun_cauchyMeasure ⟪v, m⟫ γ₁ 1, charFun_cauchyMeasure ⟪v, m⟫ γ₂ 1] at hcf
  have hγ₁ : (γ₁ : ℝ) = 2 := by
    rw [NNReal.coe_mk, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hγ₂ : (γ₂ : ℝ) = 4 := Real.coe_toNNReal 4 (by norm_num)
  rw [hγ₁, hγ₂] at hcf
  simp only [m, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, abs_one,
    Complex.ofReal_one, mul_one, zero_sub] at hcf
  have hnorm := congrArg norm hcf
  simp only [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hnorm
  linarith [Real.exp_injective hnorm]

/-- Characteristic function of a multivariate Cauchy law with location `m` and
positive-semidefinite scale matrix `S`. -/
theorem charFun_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (θ : EuclideanSpace ℝ ι) :
    charFun (multivariateTMeasure m S 1) θ =
      Complex.exp ((⟪θ, m⟫ : ℂ) * Complex.I - (√⟪θ, S.toEuclideanLin θ⟫ : ℂ)) := by
  have hmap : charFun (multivariateTMeasure m S 1) θ =
      charFun ((multivariateTMeasure m S 1).map (fun x ↦ ⟪θ, x⟫)) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm, Complex.ofReal_one, one_mul]
  let γ : ℝ≥0 := NNReal.mk √⟪θ, S.toEuclideanLin θ⟫ (Real.sqrt_nonneg _)
  rw [hmap, map_inner_multivariateCauchy m θ hS, charFun_cauchyMeasure ⟪θ, m⟫ γ 1]
  simp only [γ, NNReal.coe_mk, Complex.ofReal_one, one_mul, abs_one, mul_one]

/-- Characteristic function of an isotropic bivariate Cauchy law with location `m` and
nonnegative scale `γ`. -/
theorem charFun_bivariateIsoCauchy (m : EuclideanSpace ℝ (Fin 2)) {γ : ℝ} (hγ : 0 ≤ γ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    charFun (multivariateTMeasure m (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) θ =
      Complex.exp ((⟪θ, m⟫ : ℂ) * Complex.I - (γ : ℂ) * (‖θ‖ : ℂ)) := by
  have hS : (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg γ)
  rw [charFun_multivariateCauchy m hS θ]
  congr 2
  have hquad :
      ⟪θ, (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin θ⟫ = (γ * ‖θ‖) ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hquad, Real.sqrt_sq (mul_nonneg hγ (norm_nonneg θ)), Complex.ofReal_mul]

/-- Convolution of two isotropic bivariate Cauchy laws adds their locations and linear scales. -/
theorem conv_bivariateIsoCauchy (m₁ m₂ : EuclideanSpace ℝ (Fin 2)) {σ τ : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    multivariateTMeasure m₁ (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ∗
      multivariateTMeasure m₂ (τ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
      multivariateTMeasure (m₁ + m₂) ((σ + τ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have hS₁ : (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hS₂ : (τ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  have hS₃ : ((σ + τ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg (σ + τ))
  have _ := isProbabilityMeasure_multivariateTMeasure m₁ zero_lt_one hS₁
  have _ := isProbabilityMeasure_multivariateTMeasure m₂ zero_lt_one hS₂
  have _ := isProbabilityMeasure_multivariateTMeasure (m₁ + m₂) zero_lt_one hS₃
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [charFun_conv, charFun_bivariateIsoCauchy m₁ hσ θ, charFun_bivariateIsoCauchy m₂ hτ θ,
    charFun_bivariateIsoCauchy (m₁ + m₂) (add_nonneg hσ hτ) θ, ← Complex.exp_add]
  congr 1
  rw [inner_add_right, Complex.ofReal_add, Complex.ofReal_add]
  ring

/-- Independent sum of central isotropic bivariate Cauchy random vectors adds their scales. -/
theorem hasLaw_add_bivariateIsoCauchy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → EuclideanSpace ℝ (Fin 2)} {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hUV : IndepFun U V P)
    (hU : HasLaw U (multivariateTMeasure 0 (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) P)
    (hV : HasLaw V (multivariateTMeasure 0 (τ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) P) :
    HasLaw (U + V)
      (multivariateTMeasure 0 ((σ + τ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) P := by
  have hS₁ : (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hS₂ : (τ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  have _ := isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one hS₁
  have _ := isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one hS₂
  have hconv := conv_bivariateIsoCauchy 0 0 hσ hτ
  rw [zero_add] at hconv
  rw [← hconv]
  exact hUV.hasLaw_add hU hV

/-- Diagonal-matrix formulation of `hasLaw_add_bivariateIsoCauchy` matching `diag(σ², σ²)`. -/
theorem hasLaw_add_bivariateDiagCauchy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → EuclideanSpace ℝ (Fin 2)} {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hUV : IndepFun U V P)
    (hU : HasLaw U (multivariateTMeasure 0 (Matrix.diagonal ![σ ^ 2, σ ^ 2]) 1) P)
    (hV : HasLaw V (multivariateTMeasure 0 (Matrix.diagonal ![τ ^ 2, τ ^ 2]) 1) P) :
    HasLaw (U + V)
      (multivariateTMeasure 0 (Matrix.diagonal ![(σ + τ) ^ 2, (σ + τ) ^ 2]) 1) P := by
  rw [diagonal_fin2_eq_smul_one] at hU hV ⊢
  exact hasLaw_add_bivariateIsoCauchy hσ hτ hUV hU hV

end Papers.arxiv_2201_11383
