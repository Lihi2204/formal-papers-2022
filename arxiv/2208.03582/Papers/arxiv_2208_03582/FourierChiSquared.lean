module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction

import PaperLib.Analysis.Bochner.KolmogorovInversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Characteristic Functions of Chi-Squared Sums and Gil-Pelaez Inversion

This module formalizes the characteristic-function formulas and Gil-Pelaez cumulative distribution
function (CDF) Fourier inversion theorem used in the theoretical outage probability analysis of
reconfigurable intelligent surface (RIS) enabled over-the-air uplink non-orthogonal multiple
access (`arXiv:2208.03582v1`).

## Main declarations

* `Papers.arxiv_2208_03582.charFun_sum_sq_gaussianReal`: characteristic function of a finite sum
  of squared independent real Gaussian random variables with common variance `σ ^ 2`.
* `Papers.arxiv_2208_03582.charFun_sq_gaussianReal`: specialization to a single squared real
  Gaussian random variable (`ι = Unit`).
* `Papers.arxiv_2208_03582.noncentralCentralSumCF` and
  `Papers.arxiv_2208_03582.noncentralCentralSumCF_def`: repaired characteristic function for the
  sum of an independent `1`-degree-of-freedom noncentral chi-squared random variable and an
  `n`-degree-of-freedom central chi-squared random variable.
* `Papers.arxiv_2208_03582.charFun_sq_add_sum_sq_gaussianReal`: characteristic function identity
  for `X1 ^ 2 + ∑ k : Fin n, Y k ^ 2` with `X1 ~ N(μ1, σ1 ^ 2)` and `Y k ~ N(0, σ2 ^ 2)`.
* `Papers.arxiv_2208_03582.paperEq8LiteralCF` and
  `Papers.arxiv_2208_03582.paperEq8LiteralCF_def`: literal expression from the source preprint
  omitting the `1 / 2` power on `1 - 2 * I * ω * σ1Sq`.
* `Papers.arxiv_2208_03582.counterexample_paperEq8LiteralCF`: explicit counterexample on
  `Fin 2 → ℝ` refuting `paperEq8LiteralCF` at `n = 1`, `μ1 = 0`, `σ1 = 1`, `σ2 = 1`, `ω = 1`.
* `Papers.arxiv_2208_03582.charFun_add_indepFun`,
  `Papers.arxiv_2208_03582.charFun_sub_indepFun`,
  `Papers.arxiv_2208_03582.charFun_sub_sub_indep`, and
  `Papers.arxiv_2208_03582.charFun_sub_sub_of_indepFun`: characteristic-function factorizations
  for sums and differences of independent real random variables.
* `Papers.arxiv_2208_03582.cdf_gaussianReal_zero_one_eq_gilPelaez`: Gil-Pelaez Fourier inversion
  identity for the standard Gaussian distribution `gaussianReal 0 1`.
* `Papers.arxiv_2208_03582.gilPelaez_cdf_inversion`: Gil-Pelaez CDF inversion formula for an
  atomless Borel probability measure on `ℝ` via `MeasureTheory.cdf_sub_cdf_eq_neg_re_integral`.
* `Papers.arxiv_2208_03582.integrableOn_charFun_sub_gaussian_of_integrable`: sufficient
  condition for the Gil-Pelaez difference integrability hypothesis from finite first moment and
  high-frequency `‖charFun μ ω‖ / ω` integrability.

## Source correspondence

Corresponds to `main.tex`, Section III ("Theoretical Outage
Probability Analysis"):
* Eq.: `charFun_sum_sq_gaussianReal`, `charFun_sq_gaussianReal`.
* Eq.: `noncentralCentralSumCF`, `charFun_sq_add_sum_sq_gaussianReal`,
  `paperEq8LiteralCF`, `counterexample_paperEq8LiteralCF`.
* Eq.: `charFun_add_indepFun`, `charFun_sub_indepFun`, `charFun_sub_sub_indep`,
  `charFun_sub_sub_of_indepFun`.
* Eq.: `cdf_gaussianReal_zero_one_eq_gilPelaez`, `gilPelaez_cdf_inversion`,
  `integrableOn_charFun_sub_gaussian_of_integrable`.

## Formalization Notes

* In `arXiv:2208.03582v1`, Section III, Eq., the denominator factor
  `(1 - 2jωσ₁²)` is missing its square-root exponent `1/2`. `noncentralCentralSumCF` supplies the
  repaired formula proved in `charFun_sq_add_sum_sq_gaussianReal`, while `paperEq8LiteralCF` and
  `counterexample_paperEq8LiteralCF` establish that the literal expression fails even for two
  independent standard Gaussian coordinates.
* In `arXiv:2208.03582v1`, Section III, Eq., the multiplicative factorization of
  the characteristic function of `T₁ - T₂ - T₃` requires independence of the three summands;
  `charFun_sub_sub_indep` and `charFun_sub_sub_of_indepFun` formalize the exact factorization under
  explicit independence hypotheses.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_03582

/-! ### Noncentral and central chi-squared characteristic functions -/

/-- Characteristic function of a finite sum `∑ i, X i ^ 2` of squared independent real Gaussian
random variables `X i ~ N(μ i, σ ^ 2)` with positive common standard deviation `σ`. -/
theorem charFun_sum_sq_gaussianReal {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {μ : ι → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) (σ ^ 2).toNNReal) P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ ∑ i, X i ω' ^ 2)) ω =
      (1 - 2 * Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ)) ^ (-(Fintype.card ι : ℂ) / 2) *
        Complex.exp (Complex.I * (ω : ℂ) * ((∑ i, μ i ^ 2 : ℝ) : ℂ) /
          (1 - 2 * Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ))) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Z : ι → Ω → ℝ := fun i ω' ↦ σ⁻¹ * X i ω'
  let m : ι → ℝ := fun i ↦ σ⁻¹ * μ i
  have hvar : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * (σ ^ 2).toNNReal = 1 := by
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg σ), hσ.ne']
  have hlawZ : ∀ i, HasLaw (Z i) (gaussianReal (m i) 1) P := fun i ↦ by
    have hmul := gaussianReal_const_mul (hlaw i) σ⁻¹
    rw [hvar] at hmul
    exact hmul
  have hindepZ : iIndepFun Z P := by
    simpa only [Z, Function.comp_def] using
      hindep.comp (fun (_ : ι) (x : ℝ) ↦ σ⁻¹ * x) (fun _ ↦ by fun_prop)
  have hnc :
      HasLaw (fun ω' ↦ ∑ i, Z i ω' ^ 2)
        (noncentralChiSquaredMeasure (Fintype.card ι) (∑ i, ‖m i‖₊ ^ 2)) P :=
    hindepZ.hasLaw_sum_sq_gaussianReal_noncentral hlawZ
  have hsum_eq : (fun ω' ↦ ∑ i, X i ω' ^ 2) = fun ω' ↦ σ ^ 2 * ∑ i, Z i ω' ^ 2 := by
    ext ω'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Z]
    field_simp [hσ.ne']
  rw [hsum_eq, charFun_map_mul_comp hnc.aemeasurable (σ ^ 2) ω, hnc.map_eq,
    charFun_noncentralChiSquaredMeasure (Nat.cast_nonneg _)]
  have hl_real : ((∑ i, ‖m i‖₊ ^ 2 : ℝ≥0) : ℝ) * (σ ^ 2 * ω) = ω * ∑ i, μ i ^ 2 := by
    simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, m]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ.ne']
  have hl_coe :
      (((∑ i, ‖m i‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) * Complex.I * ((σ ^ 2 * ω : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) * ((∑ i, μ i ^ 2 : ℝ) : ℂ) := by
    calc (((∑ i, ‖m i‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) * Complex.I * ((σ ^ 2 * ω : ℝ) : ℂ)
      _ = Complex.I * ((((∑ i, ‖m i‖₊ ^ 2 : ℝ≥0) : ℝ) * (σ ^ 2 * ω) : ℝ) : ℂ) := by
          push_cast
          ring
      _ = Complex.I * ((ω * ∑ i, μ i ^ 2 : ℝ) : ℂ) := by rw [hl_real]
      _ = Complex.I * (ω : ℂ) * ((∑ i, μ i ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
  have hbase :
      1 - 2 * Complex.I * ((σ ^ 2 * ω : ℝ) : ℂ) =
        1 - 2 * Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ) := by
    push_cast
    ring
  have hexp :
      -((Fintype.card ι : ℝ) : ℂ) / 2 = -(Fintype.card ι : ℂ) / 2 := by
    push_cast
    ring
  rw [hbase, hexp, hl_coe]

/-- Characteristic function of the square `X ^ 2` of a real Gaussian random variable
`X ~ N(μ, σ ^ 2)` with positive standard deviation `σ`. -/
theorem charFun_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ (σ ^ 2).toNNReal) P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ X ω' ^ 2)) ω =
      (1 - 2 * Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (μ ^ 2 : ℂ) /
          (1 - 2 * Complex.I * (ω : ℂ) * (σ ^ 2 : ℂ))) := by
  have hindep : iIndepFun (fun _ : Unit ↦ X) P := iIndepFun.of_subsingleton
  have h := charFun_sum_sq_gaussianReal hσ hindep (fun _ : Unit ↦ hX) ω
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Fintype.card_unit,
    Nat.cast_one, Complex.ofReal_pow, neg_div] at h
  exact h

/-! ### Independent-sum characteristic function factorization -/

/-- Characteristic function of the sum `U + V` of two independent real random variables factors as
the product of their individual characteristic functions. -/
theorem charFun_add_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hUV : IndepFun U V P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ U ω' + V ω')) ω =
      charFun (P.map U) ω * charFun (P.map V) ω := by
  rw [hUV.charFun_map_fun_add_eq_mul hU hV, Pi.mul_apply]

/-- Characteristic function of the difference `U - V` of two independent real random variables
equals `charFun (P.map U) ω * charFun (P.map V) (-ω)`. -/
theorem charFun_sub_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hUV : IndepFun U V P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ U ω' - V ω')) ω =
      charFun (P.map U) ω * charFun (P.map V) (-ω) := by
  have hneg : IndepFun U (fun ω' ↦ (-1 : ℝ) * V ω') P :=
    hUV.comp measurable_id (measurable_const_mul (-1))
  have hsub : (fun ω' ↦ U ω' - V ω') = fun ω' ↦ U ω' + (-1 : ℝ) * V ω' := by
    ext ω'
    ring
  rw [hsub, charFun_add_indepFun hneg hU (hV.const_mul (-1)) ω,
    charFun_map_mul_comp hV (-1) ω, neg_one_mul]

/-- Characteristic function of `T1 - T2 - T3` for mutually independent real random variables
`T1`, `T2`, `T3` factors into
`charFun (P.map T1) ω * charFun (P.map T2) (-ω) * charFun (P.map T3) (-ω)`. -/
theorem charFun_sub_sub_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T1 T2 T3 : Ω → ℝ} (hindep : iIndepFun ![T1, T2, T3] P)
    (h1 : AEMeasurable T1 P) (h2 : AEMeasurable T2 P) (h3 : AEMeasurable T3 P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ T1 ω' - T2 ω' - T3 ω')) ω =
      charFun (P.map T1) ω * charFun (P.map T2) (-ω) * charFun (P.map T3) (-ω) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let g : Fin 3 → ℝ → ℝ := fun i x ↦ if i = 0 then x else (-1 : ℝ) * x
  have hg_meas : ∀ i : Fin 3, Measurable (g i) := fun i ↦ by
    dsimp only [g]
    split_ifs <;> fun_prop
  have hindep' : iIndepFun (fun i ω' ↦ g i (![T1, T2, T3] i ω')) P :=
    hindep.comp g hg_meas
  have hmeas' : ∀ i : Fin 3, AEMeasurable (fun ω' ↦ g i (![T1, T2, T3] i ω')) P := fun i ↦ by
    fin_cases i
    · simpa [g] using h1
    · simpa [g] using h2.const_mul (-1)
    · simpa [g] using h3.const_mul (-1)
  have hcf := congrFun (hindep'.charFun_map_fun_sum_eq_prod hmeas') ω
  simp only [Finset.prod_apply] at hcf
  have hsum :
      (fun ω' ↦ ∑ i : Fin 3, g i (![T1, T2, T3] i ω')) =
        fun ω' ↦ T1 ω' - T2 ω' - T3 ω' := by
    ext ω'
    rw [Fin.sum_univ_three]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      Fin.reduceEq]
    ring
  rw [hsum, Fin.prod_univ_three] at hcf
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
    Fin.reduceEq] at hcf
  rw [charFun_map_mul_comp h2 (-1) ω, charFun_map_mul_comp h3 (-1) ω, neg_one_mul] at hcf
  exact hcf

/-- Sequential pairwise-independence variant of `charFun_sub_sub_indep` assuming `IndepFun T1 T2 P`
and `IndepFun (fun ω' ↦ T1 ω' - T2 ω') T3 P`. -/
theorem charFun_sub_sub_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T1 T2 T3 : Ω → ℝ}
    (h12 : IndepFun T1 T2 P) (h123 : IndepFun (fun ω' ↦ T1 ω' - T2 ω') T3 P)
    (h1 : AEMeasurable T1 P) (h2 : AEMeasurable T2 P) (h3 : AEMeasurable T3 P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ T1 ω' - T2 ω' - T3 ω')) ω =
      charFun (P.map T1) ω * charFun (P.map T2) (-ω) * charFun (P.map T3) (-ω) := by
  rw [charFun_sub_indepFun h123 (h1.sub h2) h3 ω, charFun_sub_indepFun h12 h1 h2 ω]

/-! ### Repaired noncentral + central chi-squared CF and counterexample -/

/-- Repaired characteristic function for the sum of an independent `1`-degree-of-freedom
noncentral chi-squared random variable (mean parameter `μ1`, variance parameter `σ1Sq`) and an
`n`-degree-of-freedom central chi-squared random variable (variance parameter `σ2Sq`). -/
noncomputable def noncentralCentralSumCF (μ1 σ1Sq σ2Sq : ℝ) (n : ℕ) (ω : ℝ) : ℂ :=
  ((1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ)) ^ (-(1 / 2 : ℂ)) *
    (1 - 2 * Complex.I * (ω : ℂ) * (σ2Sq : ℂ)) ^ (-(n : ℂ) / 2)) *
    Complex.exp (Complex.I * (ω : ℂ) * (μ1 ^ 2 : ℂ) /
      (1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ)))

/-- Explicit formula for `noncentralCentralSumCF`. -/
theorem noncentralCentralSumCF_def (μ1 σ1Sq σ2Sq : ℝ) (n : ℕ) (ω : ℝ) :
    noncentralCentralSumCF μ1 σ1Sq σ2Sq n ω =
      ((1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (1 - 2 * Complex.I * (ω : ℂ) * (σ2Sq : ℂ)) ^ (-(n : ℂ) / 2)) *
        Complex.exp (Complex.I * (ω : ℂ) * (μ1 ^ 2 : ℂ) /
          (1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ))) := rfl

/-- Characteristic function of `X1 ^ 2 + ∑ k : Fin n, Y k ^ 2`, where `X1 ~ N(μ1, σ1 ^ 2)` is
independent of the sum of squares of the i.i.d. centered Gaussians `Y k ~ N(0, σ2 ^ 2)`. -/
theorem charFun_sq_add_sum_sq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X1 : Ω → ℝ} {Y : Fin n → Ω → ℝ} {μ1 σ1 σ2 : ℝ}
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2)
    (hX1 : HasLaw X1 (gaussianReal μ1 (σ1 ^ 2).toNNReal) P)
    (hY : ∀ k, HasLaw (Y k) (gaussianReal 0 (σ2 ^ 2).toNNReal) P)
    (hindepXY : IndepFun X1 (fun ω' ↦ ∑ k, Y k ω' ^ 2) P)
    (hindepY : iIndepFun Y P) (ω : ℝ) :
    charFun (P.map (fun ω' ↦ X1 ω' ^ 2 + ∑ k : Fin n, Y k ω' ^ 2)) ω =
      noncentralCentralSumCF μ1 (σ1 ^ 2) (σ2 ^ 2) n ω := by
  have hindepSq : IndepFun (fun ω' ↦ X1 ω' ^ 2) (fun ω' ↦ ∑ k, Y k ω' ^ 2) P :=
    hindepXY.comp (φ := fun x : ℝ ↦ x ^ 2) (ψ := id) (by fun_prop) measurable_id
  have hm1 : AEMeasurable (fun ω' ↦ X1 ω' ^ 2) P := hX1.aemeasurable.pow_const 2
  have hm2 : AEMeasurable (fun ω' ↦ ∑ k, Y k ω' ^ 2) P := by
    have hsum : (fun ω' ↦ ∑ k, Y k ω' ^ 2) = ∑ k : Fin n, fun ω' ↦ Y k ω' ^ 2 := by
      ext ω'
      simp
    rw [hsum]
    exact Finset.aemeasurable_sum Finset.univ fun k _ ↦ (hY k).aemeasurable.pow_const 2
  rw [charFun_add_indepFun hindepSq hm1 hm2 ω, charFun_sq_gaussianReal hσ1 hX1 ω,
    charFun_sum_sq_gaussianReal hσ2 hindepY hY ω, noncentralCentralSumCF_def]
  simp only [Fintype.card_fin, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    Complex.ofReal_pow]
  ring

/-- Literal characteristic-function expression written in the source paper, omitting the `1 / 2`
exponent on the factor `1 - 2 * I * ω * σ1Sq`. -/
noncomputable def paperEq8LiteralCF (μ1 σ1Sq σ2Sq : ℝ) (n : ℕ) (ω : ℝ) : ℂ :=
  ((1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ)) *
    (1 - 2 * Complex.I * (ω : ℂ) * (σ2Sq : ℂ)) ^ ((n : ℂ) / 2))⁻¹ *
    Complex.exp (Complex.I * (ω : ℂ) * (μ1 ^ 2 : ℂ) /
      (1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ)))

/-- Explicit formula for `paperEq8LiteralCF`. -/
theorem paperEq8LiteralCF_def (μ1 σ1Sq σ2Sq : ℝ) (n : ℕ) (ω : ℝ) :
    paperEq8LiteralCF μ1 σ1Sq σ2Sq n ω =
      ((1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ)) *
        (1 - 2 * Complex.I * (ω : ℂ) * (σ2Sq : ℂ)) ^ ((n : ℂ) / 2))⁻¹ *
        Complex.exp (Complex.I * (ω : ℂ) * (μ1 ^ 2 : ℂ) /
          (1 - 2 * Complex.I * (ω : ℂ) * (σ1Sq : ℂ))) := rfl

/-- Counterexample refuting `paperEq8LiteralCF` on `Fin 2 → ℝ` equipped with the product of two
standard Gaussian laws (`n = 1`, `μ1 = 0`, `σ1 = 1`, `σ2 = 1`, `ω = 1`). -/
theorem counterexample_paperEq8LiteralCF :
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    let X1 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    let Y : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ x 1
    HasLaw X1 (gaussianReal 0 1) P ∧
      HasLaw (Y 0) (gaussianReal 0 1) P ∧
      IndepFun X1 (fun x ↦ (Y 0 x) ^ 2) P ∧
      charFun (P.map (fun x ↦ X1 x ^ 2 + ∑ k : Fin 1, Y k x ^ 2)) 1 ≠
        paperEq8LiteralCF 0 1 1 1 1 := by
  intro P X1 Y
  have hX1 : HasLaw X1 (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval _ 0).map_eq⟩
  have hY0 : HasLaw (Y 0) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply 1).aemeasurable, (measurePreserving_eval _ 1).map_eq⟩
  have hindepPi : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hindep01 : IndepFun X1 (Y 0) P := hindepPi.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hindepSq : IndepFun X1 (fun x ↦ (Y 0 x) ^ 2) P :=
    hindep01.comp (φ := id) (ψ := fun y : ℝ ↦ y ^ 2) measurable_id (by fun_prop)
  refine ⟨hX1, hY0, hindepSq, ?_⟩
  have hvar : ((1 : ℝ) ^ 2).toNNReal = 1 := by norm_num
  have hX1' : HasLaw X1 (gaussianReal 0 ((1 : ℝ) ^ 2).toNNReal) P := by
    simpa only [hvar] using hX1
  have hY' : ∀ k : Fin 1, HasLaw (Y k) (gaussianReal 0 ((1 : ℝ) ^ 2).toNNReal) P := fun k ↦ by
    fin_cases k
    simpa only [hvar] using hY0
  have hindepXY : IndepFun X1 (fun x ↦ ∑ k : Fin 1, Y k x ^ 2) P := by
    simpa only [Fin.sum_univ_one] using hindepSq
  have hindepY : iIndepFun Y P := iIndepFun.of_subsingleton
  rw [charFun_sq_add_sum_sq_gaussianReal one_pos one_pos hX1' hY' hindepXY hindepY 1,
    noncentralCentralSumCF_def, paperEq8LiteralCF_def]
  push_cast
  let z : ℂ := 1 - 2 * Complex.I
  have hz : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [z] at hre
  have hbase : 1 - 2 * Complex.I * 1 * 1 ^ 2 = z := by
    norm_num [z]
  have hbase' : 1 - 2 * Complex.I * 1 * 1 = z := by
    norm_num [z]
  have hzero : Complex.I * 1 * 0 ^ 2 / z = 0 := by
    simp
  rw [hbase, hbase', hzero, Complex.exp_zero, mul_one, mul_one]
  have hlhs : z ^ (-(1 / 2 : ℂ)) * z ^ (-(1 : ℂ) / 2) = z⁻¹ := by
    rw [← Complex.cpow_add _ _ hz]
    have hexp : -(1 / 2 : ℂ) + -(1 : ℂ) / 2 = -1 := by norm_num
    rw [hexp, Complex.cpow_neg_one]
  rw [hlhs]
  intro hEq
  have hmul : z = z * z ^ ((1 : ℂ) / 2) := inv_inj.mp hEq
  have hsqrt : z ^ ((1 : ℂ) / 2) = 1 := by
    apply mul_left_cancel₀ hz
    simpa only [mul_one] using hmul.symm
  have hsq : (z ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) = z := by
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z := by
      push_cast
      ring
    rw [harg, Complex.exp_log hz]
  rw [hsqrt, one_pow] at hsq
  have him := congrArg Complex.im hsq
  simp [z] at him

/-! ### Gil-Pelaez CDF Fourier inversion formula -/

private lemma charFun_gaussianReal_zero_one (ω : ℝ) :
    charFun (gaussianReal 0 1) ω = ((Real.exp (-(ω ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal]
  have harg : (ω : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((1 : ℝ≥0) : ℂ) * (ω : ℂ) ^ 2 / 2 =
      ((-(ω ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.ofReal_exp]

private lemma im_exp_mul_charFun_gaussianReal_zero_one (x ω : ℝ) :
    (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * charFun (gaussianReal 0 1) ω).im =
      -Real.sin (x * ω) * Real.exp (-(ω ^ 2 / 2)) := by
  rw [charFun_gaussianReal_zero_one]
  have harg : -Complex.I * (ω : ℂ) * (x : ℂ) = (((-(x * ω) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Real.sin_neg]
  ring

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun ω : ℝ ↦ Real.exp (-(ω ^ 2 / 2))) := by
  have heq : (fun ω : ℝ ↦ Real.exp (-(ω ^ 2 / 2))) =
      fun ω : ℝ ↦ Real.exp (-(1 / 2) * ω ^ 2) := by
    ext ω
    ring_nf
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_Ioi_cos_mul_exp_neg_sq_div_two (x : ℝ) :
    ∫ ω in Set.Ioi (0 : ℝ), Real.cos (x * ω) * Real.exp (-(ω ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) / 2 * Real.exp (-(x ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun ω ↦ Real.cos (x * ω) * Real.exp (-(ω ^ 2 / 2))
  have hf_int : Integrable f := by
    refine integrable_exp_neg_sq_div_two.mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hf_even : ∀ ω : ℝ, f (-ω) = f ω := fun ω ↦ by
    simp [f, mul_neg, Real.cos_neg]
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext ω
    simp
  have hsplit : ∫ ω : ℝ, f ω = (∫ ω in Set.Iio (0 : ℝ), f ω) + ∫ ω in Set.Ioi (0 : ℝ), f ω := by
    have h1 : ∫ ω : ℝ, f ω = ∫ ω in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), f ω := by
      rw [hcompl, restrict_compl_singleton]
    rw [h1, setIntegral_union (disjoint_left.mpr fun ω h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  have hIio : ∫ ω in Set.Iio (0 : ℝ), f ω = ∫ ω in Set.Ioi (0 : ℝ), f ω := by
    have hpre : (fun ω : ℝ ↦ -ω) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext ω
      simp
    calc ∫ ω in Set.Iio (0 : ℝ), f ω
      _ = ∫ ω in Set.Iio (0 : ℝ), f (-ω) :=
          setIntegral_congr_fun measurableSet_Iio fun ω _ ↦ (hf_even ω).symm
      _ = ∫ ω in (fun ω : ℝ ↦ -ω) ⁻¹' Set.Ioi (0 : ℝ), f (-ω) := by rw [hpre]
      _ = ∫ ω in Set.Ioi (0 : ℝ), f ω :=
          (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi 0)
  let g : ℝ → ℂ := fun ω ↦
    Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (ω : ℂ) ^ 2)
  have hg_re : ∀ ω : ℝ, (g ω).re = f ω := fun ω ↦ by
    dsimp only [g, f]
    have h1 : Complex.I * (x : ℂ) * (ω : ℂ) = (((x * ω : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    have h2 : -(1 / 2 : ℂ) * (ω : ℂ) ^ 2 = ((-(ω ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hg_int : Integrable g := by
    refine integrable_exp_neg_sq_div_two.mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]
    have h1 : Complex.I * (x : ℂ) * (ω : ℂ) = (((x * ω : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    have h2 : -(1 / 2 : ℂ) * (ω : ℂ) ^ 2 = ((-(ω ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hfull : ∫ ω : ℝ, f ω = Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2)) := by
    calc ∫ ω : ℝ, f ω
      _ = ∫ ω : ℝ, RCLike.re (g ω) :=
          integral_congr_ae (ae_of_all _ fun ω ↦ (hg_re ω).symm)
      _ = RCLike.re (∫ ω : ℝ, g ω) := integral_re hg_int
      _ = (∫ ω : ℝ, g ω).re := rfl
      _ = (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-(x : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)))).re := by
          rw [fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (x : ℂ)]
      _ = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)).re := by
          have hc1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
              ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
            have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
              push_cast
              ring
            have hexp : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
            rw [hdiv, hexp, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
          have hc2 : Complex.exp (-(x : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) =
              ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
            have harg : -(x : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = ((-(x ^ 2 / 2) : ℝ) : ℂ) := by
              push_cast
              ring
            rw [harg, Complex.ofReal_exp]
          rw [hc1, hc2]
      _ = Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← Complex.ofReal_mul, Complex.ofReal_re]
  change ∫ ω in Set.Ioi (0 : ℝ), f ω = _
  linarith

/-- Gil-Pelaez Fourier inversion formula for the standard Gaussian cumulative distribution
function `ProbabilityTheory.cdf (gaussianReal 0 1)`. -/
theorem cdf_gaussianReal_zero_one_eq_gilPelaez (x : ℝ) :
    ProbabilityTheory.cdf (gaussianReal 0 1) x =
      1 / 2 - ∫ ω in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
          charFun (gaussianReal 0 1) ω).im / (ω * Real.pi) := by
  let F : ℝ → ℝ → ℝ := fun u ω ↦ (Real.sin (u * ω) / ω) * Real.exp (-(ω ^ 2 / 2))
  let I : ℝ → ℝ := fun u ↦ ∫ ω in Set.Ioi (0 : ℝ), F u ω
  have hI_deriv : ∀ u : ℝ,
      HasDerivAt I (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-(u ^ 2 / 2))) u := by
    intro u
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := F) (F' := fun u' ω ↦ Real.cos (u' * ω) * Real.exp (-(ω ^ 2 / 2)))
      (bound := fun ω ↦ Real.exp (-(ω ^ 2 / 2)))
      Filter.univ_mem
      (Eventually.of_forall fun u' ↦ (by fun_prop : Measurable (F u')).aestronglyMeasurable)
      ?_
      (by fun_prop : Continuous fun ω ↦
        Real.cos (u * ω) * Real.exp (-(ω ^ 2 / 2))).aestronglyMeasurable
      ?_
      ?_
      ?_
    · rw [integral_Ioi_cos_mul_exp_neg_sq_div_two] at hdom
      exact hdom.2
    · refine (integrable_exp_neg_sq_div_two.const_mul |u|).integrableOn.mono'
        (by fun_prop : Measurable (F u)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      have hω_pos : (0 : ℝ) < ω := hω
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hω_pos, abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin (u * ω)| ≤ |u| * ω := by
        simpa [abs_mul, abs_of_pos hω_pos] using Real.abs_sin_le_abs (x := u * ω)
      have hdiv : |Real.sin (u * ω)| / ω ≤ |u| :=
        (div_le_iff₀ hω_pos).mpr hsin
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    · filter_upwards with ω u' _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · exact integrable_exp_neg_sq_div_two.integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω u' _
      have hω_ne : ω ≠ 0 := ne_of_gt hω
      have hlin : HasDerivAt (fun v : ℝ ↦ v * ω) ω u' := by
        simpa using (hasDerivAt_id u').mul_const ω
      have hsin : HasDerivAt (fun v : ℝ ↦ Real.sin (v * ω)) (Real.cos (u' * ω) * ω) u' :=
        (Real.hasDerivAt_sin (u' * ω)).comp_of_eq u' hlin rfl
      have hmul := (hsin.div_const ω).mul_const (Real.exp (-(ω ^ 2 / 2)))
      refine hmul.congr_deriv ?_
      field_simp [hω_ne]
  let G : ℝ → ℝ := fun u ↦ 1 / 2 + Real.pi⁻¹ * I u
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (gaussianPDFReal 0 1 u) u := by
    intro u
    have h1 := ((hI_deriv u).const_mul Real.pi⁻¹).const_add (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    rw [gaussianPDFReal_zero_one]
    have hsq : Real.sqrt (Real.pi * 2) ^ 2 = Real.pi * 2 := Real.sq_sqrt (by positivity)
    have hpos : Real.sqrt (Real.pi * 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcoeff : Real.pi⁻¹ * (Real.sqrt (2 * Real.pi) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [mul_comm (2 : ℝ) Real.pi]
      field_simp [Real.pi_ne_zero, hpos]
      rw [sq] at hsq
      linarith
    calc Real.pi⁻¹ * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-(u ^ 2 / 2)))
      _ = (Real.pi⁻¹ * (Real.sqrt (2 * Real.pi) / 2)) * Real.exp (-(u ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by rw [hcoeff]
  have hdiff_deriv : ∀ u : ℝ,
      HasDerivAt (⇑(ProbabilityTheory.cdf (gaussianReal 0 1)) - G) 0 u := by
    intro u
    simpa only [sub_self] using (hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).sub (hG_deriv u)
  have hconst : ProbabilityTheory.cdf (gaussianReal 0 1) x - G x =
      ProbabilityTheory.cdf (gaussianReal 0 1) 0 - G 0 := by
    have h := is_const_of_deriv_eq_zero
      (fun u ↦ (hdiff_deriv u).differentiableAt)
      (fun u ↦ (hdiff_deriv u).deriv)
      x 0
    simpa only [Pi.sub_apply] using h
  have hI0 : I 0 = 0 := by
    simp [I, F]
  have hG0 : G 0 = 1 / 2 := by
    simp [G, hI0]
  have hcdf0 : ProbabilityTheory.cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    cdf_gaussianReal_self 0 one_ne_zero
  rw [hG0, hcdf0, sub_self, sub_eq_zero] at hconst
  have hcdfx : ProbabilityTheory.cdf (gaussianReal 0 1) x = 1 / 2 + Real.pi⁻¹ * I x := hconst
  have hint_eq :
      (fun ω : ℝ ↦ (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        charFun (gaussianReal 0 1) ω).im / (ω * Real.pi)) =
      fun ω : ℝ ↦ -(Real.pi⁻¹ * F x ω) := by
    ext ω
    rw [im_exp_mul_charFun_gaussianReal_zero_one]
    dsimp only [F]
    ring
  rw [hint_eq, integral_neg, integral_const_mul, hcdfx]
  ring

private lemma integrableOn_gilPelaez_gaussian (g : ℝ) :
    IntegrableOn
      (fun ω : ℝ ↦ (Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) *
        charFun (gaussianReal 0 1) ω).im / (ω * Real.pi))
      (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun ω : ℝ ↦ (Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) *
        charFun (gaussianReal 0 1) ω).im / (ω * Real.pi)) volume :=
    (Complex.measurable_im.comp ((by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ))).measurable.mul
      measurable_charFun)).div (by fun_prop) |>.aestronglyMeasurable
  refine (integrable_exp_neg_sq_div_two.const_mul (Real.pi⁻¹ * |g|)).integrableOn.mono'
    hmeas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
  have hω_pos : (0 : ℝ) < ω := hω
  rw [im_exp_mul_charFun_gaussianReal_zero_one, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos hω_pos Real.pi_pos)]
  have hsin : |Real.sin (g * ω)| ≤ |g| * ω := by
    simpa [abs_mul, abs_of_pos hω_pos] using Real.abs_sin_le_abs (x := g * ω)
  calc |Real.sin (g * ω)| * Real.exp (-(ω ^ 2 / 2)) / (ω * Real.pi)
    _ ≤ (|g| * ω) * Real.exp (-(ω ^ 2 / 2)) / (ω * Real.pi) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le)
          (mul_pos hω_pos Real.pi_pos).le
    _ = Real.pi⁻¹ * |g| * Real.exp (-(ω ^ 2 / 2)) := by
        field_simp [hω_pos.ne', Real.pi_ne_zero]

/-- **Gil-Pelaez CDF Fourier inversion formula**: for any atomless Borel probability measure `μ` on
`ℝ` satisfying
`IntegrableOn (fun ω ↦ ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω) (Set.Ioi 0)`,
the cumulative distribution function `cdf μ g` equals
`1 / 2 - ∫ ω in Set.Ioi 0, (exp (-I * ω * g) * charFun μ ω).im / (ω * π)`. -/
theorem gilPelaez_cdf_inversion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ]
    (hInt : IntegrableOn
      (fun ω : ℝ ↦ ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω) (Set.Ioi 0))
    (g : ℝ) :
    ProbabilityTheory.cdf μ g =
      1 / 2 - ∫ ω in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) * charFun μ ω).im /
          (ω * Real.pi) := by
  have hnull01 : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hdiff := MeasureTheory.cdf_sub_cdf_eq_neg_re_integral μ (gaussianReal 0 1) hInt g
  let F : ℝ → ℂ := fun t ↦
    Complex.exp (-((t : ℂ) * (g : ℂ) * Complex.I)) *
      ((charFun μ t - charFun (gaussianReal 0 1) t) / (Complex.I * (t : ℂ)))
  have hq_int := integrable_charFun_sub_div_I_mul μ (gaussianReal 0 1) hInt
  have hF_int : Integrable F := by
    refine hq_int.norm.mono'
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-((t : ℂ) * (g : ℂ) * Complex.I))).aestronglyMeasurable.mul
        hq_int.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    dsimp only [F]
    have harg : -((t : ℂ) * (g : ℂ) * Complex.I) = (((-(t * g) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF_neg : ∀ t : ℝ, F (-t) = starRingEnd ℂ (F t) := fun t ↦ by
    dsimp only [F]
    rw [map_mul, map_div₀, map_sub, charFun_neg, charFun_neg, ← Complex.exp_conj]
    congr 1
    · congr 1
      simp [Complex.conj_ofReal]
    · congr 1
      simp [Complex.conj_ofReal]
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext t
    simp
  have hsplit : ∫ t : ℝ, F t = (∫ t in Set.Iio (0 : ℝ), F t) + ∫ t in Set.Ioi (0 : ℝ), F t := by
    have h1 : ∫ t : ℝ, F t = ∫ t in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), F t := by
      rw [hcompl, restrict_compl_singleton]
    rw [h1, setIntegral_union (disjoint_left.mpr fun t h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn]
  have hIio : ∫ t in Set.Iio (0 : ℝ), F t = starRingEnd ℂ (∫ t in Set.Ioi (0 : ℝ), F t) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t
      simp
    have hconj_eq : ∀ t : ℝ, F t = starRingEnd ℂ (F (-t)) := fun t ↦ by
      have h := congrArg (starRingEnd ℂ) (hF_neg t)
      simpa using h.symm
    calc ∫ t in Set.Iio (0 : ℝ), F t
      _ = ∫ t in Set.Iio (0 : ℝ), starRingEnd ℂ (F (-t)) :=
          setIntegral_congr_fun measurableSet_Iio fun t _ ↦ hconj_eq t
      _ = ∫ t in (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (0 : ℝ), starRingEnd ℂ (F (-t)) := by rw [hpre]
      _ = ∫ t in Set.Ioi (0 : ℝ), starRingEnd ℂ (F t) :=
          (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦ starRingEnd ℂ (F t)) (Set.Ioi 0)
      _ = starRingEnd ℂ (∫ t in Set.Ioi (0 : ℝ), F t) := integral_conj
  have hre_full :
      ((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, F t).re =
        ∫ ω in Set.Ioi (0 : ℝ), (((Real.pi⁻¹ : ℝ) : ℂ) * F ω).re := by
    let J : ℂ := ∫ t in Set.Ioi (0 : ℝ), F t
    have hJ_int : IntegrableOn (fun ω : ℝ ↦ ((Real.pi⁻¹ : ℝ) : ℂ) * F ω) (Set.Ioi 0) :=
      hF_int.integrableOn.const_mul _
    have hsum : ∫ t : ℝ, F t = starRingEnd ℂ J + J := by
      rw [hsplit, hIio]
    have h2pi : (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsum, h2pi, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
    calc (2 * Real.pi)⁻¹ * (J.re + J.re)
      _ = Real.pi⁻¹ * J.re := by
          field_simp [Real.pi_ne_zero]
          ring
      _ = (((Real.pi⁻¹ : ℝ) : ℂ) * J).re := by
          rw [Complex.re_ofReal_mul]
      _ = (∫ ω in Set.Ioi (0 : ℝ), ((Real.pi⁻¹ : ℝ) : ℂ) * F ω).re := by
          rw [integral_const_mul]
      _ = ∫ ω in Set.Ioi (0 : ℝ), (((Real.pi⁻¹ : ℝ) : ℂ) * F ω).re :=
          (integral_re hJ_int).symm
  have hdiv_re : ∀ (Z : ℂ) {ω : ℝ}, ω ≠ 0 → (Z / (Complex.I * (ω : ℂ))).re = Z.im / ω := by
    intro Z ω hω
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, zero_add,
      Complex.normSq_apply]
    field_simp [hω]
    ring
  let f1 : ℝ → ℝ := fun ω ↦
    (Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) * charFun μ ω).im / (ω * Real.pi)
  let f2 : ℝ → ℝ := fun ω ↦
    (Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) * charFun (gaussianReal 0 1) ω).im /
      (ω * Real.pi)
  have hpt : Set.EqOn (fun ω : ℝ ↦ (((Real.pi⁻¹ : ℝ) : ℂ) * F ω).re) (fun ω ↦ f1 ω - f2 ω)
      (Set.Ioi 0) := by
    intro ω hω
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    let Z : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) *
      (charFun μ ω - charFun (gaussianReal 0 1) ω)
    have hFω : F ω = Z / (Complex.I * (ω : ℂ)) := by
      dsimp only [F, Z]
      have hexp : -((ω : ℂ) * (g : ℂ) * Complex.I) = -Complex.I * (ω : ℂ) * (g : ℂ) := by ring
      rw [hexp, mul_div_assoc]
    dsimp only
    rw [hFω, Complex.re_ofReal_mul, hdiv_re Z hω_ne]
    have hZ : Z = Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) * charFun μ ω -
        Complex.exp (-Complex.I * (ω : ℂ) * (g : ℂ)) * charFun (gaussianReal 0 1) ω := by
      dsimp only [Z]
      ring
    rw [hZ, Complex.sub_im]
    dsimp only [f1, f2]
    ring
  have hint_diff : IntegrableOn (fun ω : ℝ ↦ (((Real.pi⁻¹ : ℝ) : ℂ) * F ω).re) (Set.Ioi 0) :=
    (hF_int.integrableOn.const_mul _).re
  have hint_f2 : IntegrableOn f2 (Set.Ioi 0) := integrableOn_gilPelaez_gaussian g
  have hint_f1 : IntegrableOn f1 (Set.Ioi 0) := by
    refine (hint_diff.add hint_f2).congr_fun (fun ω hω ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]
    have hptω := hpt hω
    dsimp only at hptω
    rw [hptω, sub_add_cancel]
  have hint_eq :
      ∫ ω in Set.Ioi (0 : ℝ), (((Real.pi⁻¹ : ℝ) : ℂ) * F ω).re =
        (∫ ω in Set.Ioi (0 : ℝ), f1 ω) - ∫ ω in Set.Ioi (0 : ℝ), f2 ω := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub hint_f1 hint_f2]
  have hcdf01 := cdf_gaussianReal_zero_one_eq_gilPelaez g
  change ProbabilityTheory.cdf (gaussianReal 0 1) g = 1 / 2 - ∫ ω in Set.Ioi (0 : ℝ), f2 ω at hcdf01
  change ProbabilityTheory.cdf μ g = 1 / 2 - ∫ ω in Set.Ioi (0 : ℝ), f1 ω
  change ProbabilityTheory.cdf μ g - ProbabilityTheory.cdf (gaussianReal 0 1) g =
    -((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, F t).re at hdiff
  rw [hre_full, hint_eq] at hdiff
  linarith

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, mul_one, Complex.one_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      linarith
    have hsin2 : Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      rw [h, mul_pow, mul_pow, Real.cos_sq']
      simp only [div_eq_mul_inv]
      ring
    calc (Real.cos θ - 1) * (Real.cos θ - 1) + (0 + Real.sin θ) * (0 + Real.sin θ)
      _ = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by ring
      _ = (-2 * Real.sin (θ / 2) ^ 2) ^ 2 +
            4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by
          rw [hcos, hsin2]
          ring
      _ = (2 * Real.sin (θ / 2)) ^ 2 := by ring
  have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |2 * Real.sin (θ / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
    _ ≤ |2 * Real.sin (θ / 2)| := hle
    _ = 2 * |Real.sin (θ / 2)| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := θ / 2)) zero_le_two
    _ = |θ| := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring

private lemma norm_charFun_sub_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMean : Integrable (id : ℝ → ℝ) μ) {ω : ℝ} (hω : 0 < ω) :
    ‖charFun μ ω - 1‖ ≤ ω * ∫ x : ℝ, |x| ∂μ := by
  have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    have harg : (ω : ℂ) * (x : ℂ) * Complex.I = (((ω * x : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsub : charFun μ ω - 1 =
      ∫ x : ℝ, (Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I) - 1) ∂μ := by
    have hone : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by simp
    rw [charFun_apply_real]
    conv_lhs =>
      rhs
      rw [hone]
    rw [← integral_sub hint_exp (integrable_const 1)]
  rw [hsub]
  calc ‖∫ x : ℝ, (Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I) - 1) ∂μ‖
    _ ≤ ∫ x : ℝ, ‖Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I) - 1‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, ω * |x| ∂μ := by
        refine integral_mono (hint_exp.sub (integrable_const 1)).norm (hMean.norm.const_mul ω)
          fun x ↦ ?_
        have harg : (ω : ℂ) * (x : ℂ) * Complex.I = (((ω * x : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg]
        calc ‖Complex.exp (((ω * x : ℝ) : ℂ) * Complex.I) - 1‖
          _ ≤ |ω * x| := norm_exp_ofReal_mul_I_sub_one_le (ω * x)
          _ = ω * |x| := by rw [abs_mul, abs_of_pos hω]
    _ = ω * ∫ x : ℝ, |x| ∂μ := integral_const_mul ω _

/-- A Borel probability measure on `ℝ` with finite first moment and integrable high-frequency
characteristic-function tail `ω ↦ ‖charFun μ ω‖ / ω` on `(1, ∞)` satisfies the one-sided
logarithmic integrability condition relative to `gaussianReal 0 1` on `(0, ∞)`. -/
theorem integrableOn_charFun_sub_gaussian_of_integrable (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hMean : Integrable (id : ℝ → ℝ) μ)
    (hTail : IntegrableOn (fun ω : ℝ ↦ ‖charFun μ ω‖ / ω) (Set.Ioi 1)) :
    IntegrableOn (fun ω : ℝ ↦ ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun ω ↦ ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω
  have hf_meas : AEStronglyMeasurable f volume :=
    ((stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.div
      stronglyMeasurable_id).aestronglyMeasurable
  have hMean01 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  let C : ℝ := (∫ x : ℝ, |x| ∂μ) + ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hIoc : IntegrableOn f (Set.Ioc 0 1) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioc (0 : ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    refine hconst.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
    have hω_pos : 0 < ω := hω.1
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hω_pos.le)]
    have h1 := norm_charFun_sub_one_le μ hMean hω_pos
    have h2 := norm_charFun_sub_one_le (gaussianReal 0 1) hMean01 hω_pos
    have htri : ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ ≤ ω * C := by
      calc ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖
        _ = ‖(charFun μ ω - 1) - (charFun (gaussianReal 0 1) ω - 1)‖ := by ring_nf
        _ ≤ ‖charFun μ ω - 1‖ + ‖charFun (gaussianReal 0 1) ω - 1‖ := norm_sub_le _ _
        _ ≤ ω * (∫ x : ℝ, |x| ∂μ) + ω * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := add_le_add h1 h2
        _ = ω * C := by dsimp only [C]; ring
    exact (div_le_iff₀ hω_pos).mpr (by simpa only [mul_comm C ω] using htri)
  have hIoi : IntegrableOn f (Set.Ioi 1) := by
    let g : ℝ → ℝ := fun ω ↦ ‖charFun μ ω‖ / ω + Real.exp (-(ω ^ 2 / 2))
    have hg_int : IntegrableOn g (Set.Ioi 1) :=
      hTail.add integrable_exp_neg_sq_div_two.integrableOn
    refine hg_int.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    have hω1 : (1 : ℝ) < ω := hω
    have hω_pos : 0 < ω := zero_lt_one.trans hω1
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hω_pos.le)]
    have h01 : ‖charFun (gaussianReal 0 1) ω‖ / ω ≤ Real.exp (-(ω ^ 2 / 2)) := by
      rw [charFun_gaussianReal_zero_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact div_le_self (Real.exp_pos _).le hω1.le
    calc ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω
      _ ≤ (‖charFun μ ω‖ + ‖charFun (gaussianReal 0 1) ω‖) / ω :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) hω_pos.le
      _ = ‖charFun μ ω‖ / ω + ‖charFun (gaussianReal 0 1) ω‖ / ω := add_div _ _ _
      _ ≤ ‖charFun μ ω‖ / ω + Real.exp (-(ω ^ 2 / 2)) := add_le_add_right h01 _
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

end Papers.arxiv_2208_03582
