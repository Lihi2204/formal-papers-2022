/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Papers.arxiv_2204_10748.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub

import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Rescaled Quantum Harmonic Oscillator and Ornstein–Uhlenbeck Conjugation

This module formalizes the limiting harmonic oscillator operator $\mathcal{H}$, its spectral
properties, its Hermite eigenfunctions, its identification on compactly supported smooth
functions $C_c^\infty(\mathbb{R})$ (`ContDiff ℝ ∞`), its conjugation to the Ornstein–Uhlenbeck
generator $\mathcal{L}_{\mathrm{OU}}$, and the weak-eigenvalue criterion on
$C_c^\infty(\mathbb{R})$ from Section 3.1 of Chazottes–Collet–Méléard (`arXiv:2204.10748`).

## Main declarations

* `Papers.«arxiv-2204.10748».integrable_exp_neg_mul_abs`,
  `Papers.«arxiv-2204.10748».memLp_exp_neg_mul_abs`: $L^1$ and $L^2$ membership of $e^{-a|x|}$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.hoScale`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.dilationEquiv`: scaling parameter
  $\alpha = \sqrt{(d'(x_*) - b'(x_*)) / (2 b(x_*))} > 0$ and unitary $L^2$-dilation.
* `Papers.«arxiv-2204.10748».BirthDeathRates.hoHilbertBasis`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.hoEigenfun`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.hoEigenfunLp`: rescaled Hermite eigenfunctions and
  Hilbert basis of $L^2(\mathbb{R}; \mathbb{C})$, with smoothness and exponential decay of
  derivatives up to order $3$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.opHO`: self-adjoint realization of the limiting
  harmonic oscillator operator, with self-adjointness, compact resolvent, exact spectrum $-S_1$,
  and simple eigenvalues (`opHO_eigenspace_finrank_le_one`).
* `Papers.«arxiv-2204.10748».BirthDeathRates.diffHO`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.diffOU`: differential expressions for $\mathcal{H}$
  and $\mathcal{L}_{\mathrm{OU}}$, identification on $C_c^\infty(\mathbb{R})$, conjugation
  $\psi_0^{-1} \mathcal{H}(\psi_0 f) = \mathcal{L}_{\mathrm{OU}} f$, and weak-eigenvalue
  criterion `BirthDeathRates.opHO_eigenpair_of_weak_compactSupport`.

## Source correspondence

* `\label{harm}`: `BirthDeathRates.diffHO`, `BirthDeathRates.opHO`,
  `BirthDeathRates.opHO_apply_of_contDiff_hasCompactSupport`.
* `\label{rem:OUHO}`, `\label{def-OU-generator}`: `BirthDeathRates.diffOU`,
  `BirthDeathRates.diffHO_conj_hoEigenfun_zero`.
* `\label{eigenstates-HO}`: `BirthDeathRates.hoEigenfun`, `BirthDeathRates.hoEigenfunLp`,
  `BirthDeathRates.opHO_hoEigenfunLp`, `BirthDeathRates.opHO_spectrum_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2204_10748

/-- Exponentially decaying functions $x \mapsto e^{-a |x|}$ ($a > 0$) are integrable on
$\mathbb{R}$. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x|)) (volume : Measure ℝ) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using h1.union h2

/-- Exponentially decaying functions $x \mapsto e^{-a |x|}$ ($a > 0$) lie in $L^2(\mathbb{R})$. -/
theorem memLp_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : ℝ ↦ Real.exp (-a * |x|)) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have hsq : (fun x : ℝ ↦ Real.exp (-a * |x|) ^ 2) = fun x : ℝ ↦ Real.exp (-(2 * a) * |x|) := by
    ext x; rw [← Real.exp_nat_mul]; congr 1; ring
  exact hsq ▸ integrable_exp_neg_mul_abs (by positivity)

private lemma deriv_deriv_mul_of_differentiable {a b : ℝ → ℂ} {x : ℝ}
    (ha : ∀ y, DifferentiableAt ℝ a y) (hb : ∀ y, DifferentiableAt ℝ b y)
    (ha' : DifferentiableAt ℝ (deriv a) x) (hb' : DifferentiableAt ℝ (deriv b) x) :
    deriv (deriv fun y ↦ a y * b y) x =
      deriv (deriv a) x * b x + 2 * deriv a x * deriv b x + a x * deriv (deriv b) x := by
  have hd1 : deriv (fun y ↦ a y * b y) = deriv a * b + a * deriv b :=
    funext fun y ↦ ((ha y).hasDerivAt.mul (hb y).hasDerivAt).deriv
  have hd2 := ((ha'.hasDerivAt.mul (hb x).hasDerivAt).add
    ((ha x).hasDerivAt.mul hb'.hasDerivAt)).deriv
  rw [hd1, hd2]
  ring

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 1. Spatial Scaling Factor and Unitary Dilation on $L^2(\mathbb{R}; \mathbb{C})$ -/

section Dilation

/-- Spatial scaling parameter $\alpha = \sqrt{(d'(x_*) - b'(x_*)) / (2 b(x_*))} > 0$ matching
the harmonic oscillator to the standard quantum harmonic oscillator. -/
def hoScale : ℝ := Real.sqrt (R.rate1 / (2 * R.b R.xStar))

lemma hoScale_def : R.hoScale = Real.sqrt (R.rate1 / (2 * R.b R.xStar)) := by rfl

lemma hoScale_pos : 0 < R.hoScale :=
  Real.sqrt_pos.mpr (div_pos R.rate1_pos (mul_pos two_pos (R.b_pos R.xStar_pos)))

lemma hoScale_ne_zero : R.hoScale ≠ 0 := R.hoScale_pos.ne'

@[simp, grind =]
lemma hoScale_sq : R.hoScale ^ 2 = R.rate1 / (2 * R.b R.xStar) :=
  Real.sq_sqrt (div_pos R.rate1_pos (mul_pos two_pos (R.b_pos R.xStar_pos))).le

private lemma measurePreserving_mul_left_smul {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : ℝ ↦ c * x) (volume : Measure ℝ)
      (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)) :=
  ⟨measurable_const_mul c, by rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]⟩

private lemma quasiMeasurePreserving_mul_left {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun x : ℝ ↦ c * x) (volume : Measure ℝ) (volume : Measure ℝ) :=
  ⟨(measurable_const_mul c).aemeasurable, by
    rw [Real.map_volume_mul_left hc.ne']; exact Measure.smul_absolutelyContinuous⟩

private lemma eLpNorm_dilation_eq {c : ℝ} (hc : 0 < c) (g : l2Fun) :
    eLpNorm (fun x : ℝ ↦ (Real.sqrt c : ℂ) * (g : ℝ → ℂ) (c * x)) 2 (volume : Measure ℝ) =
      eLpNorm (g : ℝ → ℂ) 2 (volume : Measure ℝ) := by
  have h1 :
      eLpNorm (fun x : ℝ ↦ (Real.sqrt c : ℂ) * (g : ℝ → ℂ) (c * x)) 2 (volume : Measure ℝ) =
        ‖(Real.sqrt c : ℂ)‖ₑ *
          eLpNorm (fun x : ℝ ↦ (g : ℝ → ℂ) (c * x)) 2 (volume : Measure ℝ) :=
    eLpNorm_const_smul (Real.sqrt c : ℂ) (fun x : ℝ ↦ (g : ℝ → ℂ) (c * x)) 2 volume
  have h2 :
      eLpNorm (fun x : ℝ ↦ (g : ℝ → ℂ) (c * x)) 2 (volume : Measure ℝ) =
        eLpNorm (g : ℝ → ℂ) 2 (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)) :=
    eLpNorm_comp_measurePreserving
      ((Lp.aestronglyMeasurable g).mono_ac Measure.smul_absolutelyContinuous)
      (measurePreserving_mul_left_smul hc)
  have h3 :
      eLpNorm (g : ℝ → ℂ) 2 (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)) =
        (ENNReal.ofReal c⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (g : ℝ → ℂ) 2 (volume : Measure ℝ) :=
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne' _ _ _
  rw [h1, h2, h3, ← mul_assoc]
  have hconst : ‖(Real.sqrt c : ℂ)‖ₑ * (ENNReal.ofReal c⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ← ofReal_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc.le) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg c), ← Real.sqrt_eq_rpow, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', ENNReal.ofReal_one]
  rw [hconst, one_mul]

/-- Rescaling an $L^2(\mathbb{R}; \mathbb{C})$ function by $x \mapsto \sqrt{c}\, g(c x)$ preserves
square-integrability. -/
lemma memLp_dilation {c : ℝ} (hc : 0 < c) (g : l2Fun) :
    MemLp (fun x : ℝ ↦ (Real.sqrt c : ℂ) * (g : ℝ → ℂ) (c * x)) 2 (volume : Measure ℝ) := by
  rw [MemLp, eLpNorm_dilation_eq hc g]
  exact (Lp.memLp g).eLpNorm_lt_top

private lemma dilation_comp_inv {c : ℝ} (hc : 0 < c) (g : l2Fun) :
    (memLp_dilation (inv_pos.mpr hc)
      ((memLp_dilation hc g).toLp fun x ↦ (Real.sqrt c : ℂ) * (g : ℝ → ℂ) (c * x))).toLp
        (fun x ↦ (Real.sqrt c⁻¹ : ℂ) *
          (((memLp_dilation hc g).toLp fun y ↦ (Real.sqrt c : ℂ) * (g : ℝ → ℂ) (c * y)) :
            ℝ → ℂ) (c⁻¹ * x)) = g := by
  apply Lp.ext
  have hq := quasiMeasurePreserving_mul_left (inv_pos.mpr hc)
  filter_upwards [(memLp_dilation (inv_pos.mpr hc) _).coeFn_toLp,
    hq.ae_eq_comp (memLp_dilation hc g).coeFn_toLp] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, Real.sqrt_inv,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one, one_mul,
    mul_inv_cancel_left₀ hc.ne']

/-- Unitary dilation $U_\alpha : L^2(\mathbb{R}; \mathbb{C}) \simeq_{\ell i}
L^2(\mathbb{R}; \mathbb{C})$ mapping $g$ to $x \mapsto \sqrt{\alpha}\, g(\alpha x)$. -/
def dilationEquiv : l2Fun ≃ₗᵢ[ℂ] l2Fun where
  toFun g := (memLp_dilation R.hoScale_pos g).toLp
    fun x ↦ (Real.sqrt R.hoScale : ℂ) * (g : ℝ → ℂ) (R.hoScale * x)
  invFun f := (memLp_dilation (inv_pos.mpr R.hoScale_pos) f).toLp
    fun y ↦ (Real.sqrt R.hoScale⁻¹ : ℂ) * (f : ℝ → ℂ) (R.hoScale⁻¹ * y)
  left_inv g := dilation_comp_inv R.hoScale_pos g
  right_inv f := by simpa only [inv_inv] using dilation_comp_inv (inv_pos.mpr R.hoScale_pos) f
  map_add' g h := by
    apply Lp.ext
    have hq := quasiMeasurePreserving_mul_left R.hoScale_pos
    filter_upwards [(memLp_dilation R.hoScale_pos (g + h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_dilation R.hoScale_pos g).toLp _)
        ((memLp_dilation R.hoScale_pos h).toLp _),
      (memLp_dilation R.hoScale_pos g).coeFn_toLp, (memLp_dilation R.hoScale_pos h).coeFn_toLp,
      hq.ae_eq_comp (Lp.coeFn_add g h)] with x hgh hadd hg hh hcomp
    simp only [Function.comp_apply, Pi.add_apply] at hadd hcomp
    rw [hgh, hadd, hg, hh, hcomp, mul_add]
  map_smul' a g := by
    apply Lp.ext
    have hq := quasiMeasurePreserving_mul_left R.hoScale_pos
    filter_upwards [(memLp_dilation R.hoScale_pos (a • g)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_dilation R.hoScale_pos g).toLp _),
      (memLp_dilation R.hoScale_pos g).coeFn_toLp,
      hq.ae_eq_comp (Lp.coeFn_smul a g)] with x hag hsmul hg hcomp
    simp only [RingHom.id_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hsmul hcomp ⊢
    rw [hag, hsmul, hg, hcomp]; ring
  norm_map' g := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (memLp_dilation R.hoScale_pos g).coeFn_toLp).trans
      (eLpNorm_dilation_eq R.hoScale_pos g)

lemma dilationEquiv_apply (g : l2Fun) :
    R.dilationEquiv g = (memLp_dilation R.hoScale_pos g).toLp
      fun x ↦ (Real.sqrt R.hoScale : ℂ) * (g : ℝ → ℂ) (R.hoScale * x) := by rfl

lemma dilationEquiv_symm_apply (f : l2Fun) :
    R.dilationEquiv.symm f = (memLp_dilation (inv_pos.mpr R.hoScale_pos) f).toLp
      fun y ↦ (Real.sqrt R.hoScale⁻¹ : ℂ) * (f : ℝ → ℂ) (R.hoScale⁻¹ * y) := by rfl

/-- Almost-everywhere action of `dilationEquiv`: `(dilationEquiv g) x = √α * g (α * x)`. -/
theorem coeFn_dilationEquiv_ae (g : l2Fun) :
    (R.dilationEquiv g : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (Real.sqrt R.hoScale : ℂ) * (g : ℝ → ℂ) (R.hoScale * x) :=
  (memLp_dilation R.hoScale_pos g).coeFn_toLp

/-- Almost-everywhere action of `dilationEquiv.symm`:
`(dilationEquiv.symm f) y = √(α⁻¹) * f (α⁻¹ * y)`. -/
theorem coeFn_dilationEquiv_symm_ae (f : l2Fun) :
    (R.dilationEquiv.symm f : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ (Real.sqrt R.hoScale⁻¹ : ℂ) * (f : ℝ → ℂ) (R.hoScale⁻¹ * y) :=
  (memLp_dilation (inv_pos.mpr R.hoScale_pos) f).coeFn_toLp

end Dilation

/-! ### 2. Rescaled Hermite Eigenfunctions and Hilbert Basis -/

section Eigenfunctions

/-- Rescaled Hermite Hilbert basis of $L^2(\mathbb{R}; \mathbb{C})$. -/
def hoHilbertBasis : HilbertBasis ℕ ℂ l2Fun :=
  (TauCeti.hermiteHilbertBasis ℂ).mapₗᵢ R.dilationEquiv

lemma hoHilbertBasis_def :
    R.hoHilbertBasis = (TauCeti.hermiteHilbertBasis ℂ).mapₗᵢ R.dilationEquiv := by rfl

/-- Pointwise $n$-th eigenfunction $\psi_n(x) = \sqrt{\alpha}\, h_n(\alpha x)$ of the limiting
harmonic oscillator (`eigenstates-HO`). -/
def hoEigenfun (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt R.hoScale * TauCeti.hermiteFunction n (R.hoScale * x)

lemma hoEigenfun_def (n : ℕ) (x : ℝ) :
    R.hoEigenfun n x = Real.sqrt R.hoScale * TauCeti.hermiteFunction n (R.hoScale * x) := by rfl

/-- The $n$-th eigenfunction of `opHO` as a unit vector in $L^2(\mathbb{R}; \mathbb{C})$. -/
def hoEigenfunLp (n : ℕ) : l2Fun := R.hoHilbertBasis n

lemma hoEigenfunLp_def (n : ℕ) : R.hoEigenfunLp n = R.hoHilbertBasis n := by rfl

@[simp, grind =]
lemma hoHilbertBasis_apply (n : ℕ) : R.hoHilbertBasis n = R.hoEigenfunLp n := by rfl

lemma hoEigenfunLp_eq_dilationEquiv (n : ℕ) :
    R.hoEigenfunLp n = R.dilationEquiv (TauCeti.hermiteFunctionLp ℂ n) := by
  rw [R.hoEigenfunLp_def, R.hoHilbertBasis_def, HilbertBasis.mapₗᵢ_apply,
    TauCeti.coe_hermiteHilbertBasis]

/-- Pointwise a.e. identification of `hoEigenfunLp n` with `hoEigenfun n`. -/
theorem coeFn_hoEigenfunLp_ae (n : ℕ) :
    (R.hoEigenfunLp n : ℝ → ℂ) =ᵐ[volume] fun x ↦ (R.hoEigenfun n x : ℂ) := by
  rw [R.hoEigenfunLp_eq_dilationEquiv]
  have hq := quasiMeasurePreserving_mul_left R.hoScale_pos
  filter_upwards [R.coeFn_dilationEquiv_ae (TauCeti.hermiteFunctionLp ℂ n),
    hq.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n)] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, R.hoEigenfun_def]; push_cast; rfl

/-- Every rescaled Hermite eigenfunction is smooth (in fact real-analytic). -/
theorem hoEigenfun_contDiff (n : ℕ) : ContDiff ℝ ⊤ (R.hoEigenfun n) :=
  show ContDiff ℝ ⊤ fun x ↦ Real.sqrt R.hoScale * TauCeti.hermiteFunction n (R.hoScale * x) from
    contDiff_const.mul ((TauCeti.contDiff_hermiteFunction n).comp (contDiff_const.mul contDiff_id))

lemma hoEigenfun_zero_pos (x : ℝ) : 0 < R.hoEigenfun 0 x := by
  rw [R.hoEigenfun_def, TauCeti.hermiteFunction_zero]
  exact mul_pos (Real.sqrt_pos.mpr R.hoScale_pos)
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)))

private lemma exists_hermiteFunction_exp_bound (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, |TauCeti.hermiteFunction m x| ≤ C * Real.exp (-|x|) := by
  have hcont : Continuous (fun x : ℝ ↦ TauCeti.hermiteFunction m x * Real.exp (x ^ 2 / 4)) :=
    (TauCeti.continuous_hermiteFunction m).mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 4))
  have htend : Tendsto (fun x : ℝ ↦ TauCeti.hermiteFunction m x * Real.exp (x ^ 2 / 4))
      (cocompact ℝ) (𝓝 0) := by
    have hpoly : ∀ p : Polynomial ℝ,
        Tendsto (fun x : ℝ ↦ p.eval x * Real.exp (-(x ^ 2 / 4))) (cocompact ℝ) (𝓝 0) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add, add_mul, zero_add] using hp.add hq
      | monomial k c =>
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 4 : ℝ))
          (by norm_num) (s := (k : ℝ))
        convert (by simpa only [mul_zero] using h.const_mul ‖c‖) using 1
        ext x
        simp only [Polynomial.eval_monomial, norm_mul, norm_pow, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Real.rpow_natCast]
        ring_nf
    have hfn : (fun x : ℝ ↦ TauCeti.hermiteFunction m x * Real.exp (x ^ 2 / 4)) =
        fun x : ℝ ↦ ((Polynomial.C (Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
          TauCeti.hermiteDilated m).eval x) * Real.exp (-(x ^ 2 / 4)) := by
      ext x
      rw [TauCeti.hermiteFunction_def, Polynomial.eval_mul, Polynomial.eval_C,
        TauCeti.eval_hermiteDilated, div_mul_eq_mul_div, mul_assoc,
        show Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 4) = Real.exp (-(x ^ 2 / 4)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    exact hfn ▸ hpoly _
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp <|
    (htend.isCompact_insert_range_of_cocompact hcont).isBounded.subset (Set.subset_insert 0 _)
  refine ⟨(max M 0 + 1) * Real.exp 1, by positivity, fun x ↦ ?_⟩
  have hxM : |TauCeti.hermiteFunction m x| * Real.exp (x ^ 2 / 4) ≤ max M 0 + 1 := by
    have h1 := hM _ ⟨x, rfl⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
    linarith [le_max_left M 0]
  have hquad : -(x ^ 2 / 4) ≤ 1 - |x| := by
    have hsq : 0 ≤ (|x| / 2 - 1) ^ 2 := sq_nonneg _
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  calc |TauCeti.hermiteFunction m x|
      = (|TauCeti.hermiteFunction m x| * Real.exp (x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (max M 0 + 1) * Real.exp (1 - |x|) :=
        mul_le_mul hxM (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le (by positivity)
    _ = (max M 0 + 1) * Real.exp 1 * Real.exp (-|x|) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc]

private lemma exists_iteratedDeriv_hermiteFunction_exp_bound :
    ∀ (j m : ℕ), ∃ C > 0, ∀ x : ℝ,
      |iteratedDeriv j (TauCeti.hermiteFunction m) x| ≤ C * Real.exp (-|x|) := by
  intro j
  induction j with
  | zero => intro m; simpa only [iteratedDeriv_zero] using exists_hermiteFunction_exp_bound m
  | succ j ih =>
    intro m
    obtain ⟨C₁, _, h₁⟩ := ih (m - 1)
    obtain ⟨C₂, _, h₂⟩ := ih (m + 1)
    refine ⟨Real.sqrt ((m : ℝ) / 2) * C₁ + Real.sqrt (((m : ℝ) + 1) / 2) * C₂ + 1,
      by positivity, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ',
      show deriv (TauCeti.hermiteFunction m) =
        Real.sqrt ((m : ℝ) / 2) • TauCeti.hermiteFunction (m - 1) -
          Real.sqrt (((m : ℝ) + 1) / 2) • TauCeti.hermiteFunction (m + 1) from
        funext (TauCeti.deriv_hermiteFunction m)]
    have hcd1 : ContDiff ℝ j (Real.sqrt ((m : ℝ) / 2) • TauCeti.hermiteFunction (m - 1)) := by
      change ContDiff ℝ j fun y ↦ Real.sqrt ((m : ℝ) / 2) • TauCeti.hermiteFunction (m - 1) y
      exact ((TauCeti.contDiff_hermiteFunction (m - 1)).of_le le_top).const_smul _
    have hcd2 : ContDiff ℝ j (Real.sqrt (((m : ℝ) + 1) / 2) • TauCeti.hermiteFunction (m + 1)) := by
      change ContDiff ℝ j fun y ↦ Real.sqrt (((m : ℝ) + 1) / 2) • TauCeti.hermiteFunction (m + 1) y
      exact ((TauCeti.contDiff_hermiteFunction (m + 1)).of_le le_top).const_smul _
    rw [iteratedDeriv_sub hcd1.contDiffAt hcd2.contDiffAt,
      iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field]
    have htri : |Real.sqrt ((m : ℝ) / 2) * iteratedDeriv j (TauCeti.hermiteFunction (m - 1)) x -
          Real.sqrt (((m : ℝ) + 1) / 2) * iteratedDeriv j (TauCeti.hermiteFunction (m + 1)) x| ≤
        Real.sqrt ((m : ℝ) / 2) * |iteratedDeriv j (TauCeti.hermiteFunction (m - 1)) x| +
          Real.sqrt (((m : ℝ) + 1) / 2) *
            |iteratedDeriv j (TauCeti.hermiteFunction (m + 1)) x| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hb1 := mul_le_mul_of_nonneg_left (h₁ x) (Real.sqrt_nonneg ((m : ℝ) / 2))
    have hb2 := mul_le_mul_of_nonneg_left (h₂ x) (Real.sqrt_nonneg (((m : ℝ) + 1) / 2))
    simp only [smul_eq_mul]
    nlinarith [Real.exp_pos (-|x|)]

private lemma iteratedDeriv_comp_mul_left_real (g : ℝ → ℝ) (c : ℝ) :
    ∀ (j : ℕ) (x : ℝ),
      iteratedDeriv j (fun y ↦ g (c * y)) x = c ^ j * iteratedDeriv j g (c * x) := by
  intro j
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv j (fun y ↦ g (c * y)) = fun y ↦ c ^ j * iteratedDeriv j g (c * y) from
        funext ih, deriv_const_mul_field']
    dsimp only
    rw [deriv_comp_mul_left, smul_eq_mul, pow_succ]; ring

private lemma iteratedDeriv_ofReal_eq (g : ℝ → ℝ) :
    ∀ (j : ℕ) (x : ℝ),
      iteratedDeriv j (fun y ↦ (g y : ℂ)) x = ((iteratedDeriv j g x : ℝ) : ℂ) := by
  intro j
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv j (fun y ↦ (g y : ℂ)) = fun y ↦ ((iteratedDeriv j g y : ℝ) : ℂ) from
        funext ih]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv j g) x
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ ((iteratedDeriv j g y : ℝ) : ℂ)) x := fun hcd ↦
        hd (by simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
          Complex.reCLM.differentiableAt.comp x hcd)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
        Complex.ofReal_zero]

/-- Exponential decay of `hoEigenfun n` and its derivatives up to order 3 (used in Lemma `isomQP`
and Proposition `convS`). -/
theorem exists_exp_decay_hoEigenfun (n : ℕ) :
    ∃ a > 0, ∃ A > 0, ∀ x : ℝ,
      ∑ j ∈ Finset.range 4, ‖iteratedDeriv j (fun y ↦ (R.hoEigenfun n y : ℂ)) x‖ ≤
        A * Real.exp (-a * |x|) := by
  choose C hCpos hC using fun j ↦ exists_iteratedDeriv_hermiteFunction_exp_bound j n
  let M : ℝ := ∑ j ∈ Finset.range 4, Real.sqrt R.hoScale * R.hoScale ^ j * C j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg R.hoScale_pos.le _)) (hCpos j).le
  refine ⟨R.hoScale, R.hoScale_pos, M + 1, by linarith, fun x ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.range 4,
      ‖iteratedDeriv j (fun y ↦ (R.hoEigenfun n y : ℂ)) x‖ ≤
        (Real.sqrt R.hoScale * R.hoScale ^ j * C j) * Real.exp (-R.hoScale * |x|) := by
    intro j _
    rw [iteratedDeriv_ofReal_eq, Complex.norm_real, Real.norm_eq_abs,
      show R.hoEigenfun n = fun y ↦ Real.sqrt R.hoScale *
        TauCeti.hermiteFunction n (R.hoScale * y) from funext (R.hoEigenfun_def n),
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_mul_left_real, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (pow_nonneg R.hoScale_pos.le _),
      ← mul_assoc]
    have hb := hC j (R.hoScale * x)
    rw [abs_mul, abs_of_pos R.hoScale_pos] at hb
    rw [neg_mul]
    exact (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg R.hoScale_pos.le _))).trans_eq (by ring)
  calc ∑ j ∈ Finset.range 4, ‖iteratedDeriv j (fun y ↦ (R.hoEigenfun n y : ℂ)) x‖
      ≤ M * Real.exp (-R.hoScale * |x|) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
    _ ≤ (M + 1) * Real.exp (-R.hoScale * |x|) := by nlinarith [Real.exp_pos (-R.hoScale * |x|)]

end Eigenfunctions

/-! ### 3. Self-Adjoint Rescaled Harmonic Oscillator `opHO` -/

section OperatorHO

/-- Self-adjoint limiting harmonic oscillator operator $\mathcal{H}$ on
$L^2(\mathbb{R}; \mathbb{C})$, diagonalized in the rescaled Hermite Hilbert basis
`hoHilbertBasis` with eigenvalues $-n (d'(x_*) - b'(x_*))$ (`harm`). -/
def opHO : l2Fun →ₗ.[ℂ] l2Fun :=
  LinearPMap.unitaryConj R.hoHilbertBasis.repr.symm
    (MeasureTheory.lpDiagonalOp fun n : ℕ ↦ ((-(n : ℝ) * R.rate1 : ℝ) : ℂ))

lemma opHO_def :
    R.opHO = LinearPMap.unitaryConj R.hoHilbertBasis.repr.symm
      (MeasureTheory.lpDiagonalOp fun n : ℕ ↦ ((-(n : ℝ) * R.rate1 : ℝ) : ℂ)) := by rfl

/-- The limiting harmonic oscillator `opHO` is self-adjoint on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem isSelfAdjoint_opHO : IsSelfAdjoint R.opHO :=
  (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff R.hoHilbertBasis _).mpr
    fun _ ↦ Complex.ofReal_im _

/-- Every rescaled Hermite eigenfunction belongs to the domain of `opHO`. -/
theorem hoEigenfunLp_mem_opHO_domain (n : ℕ) : R.hoEigenfunLp n ∈ R.opHO.domain := by
  rw [R.opHO_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    R.hoEigenfunLp_def, HilbertBasis.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem _ n 1

/-- Action of `opHO` on its $n$-th eigenfunction:
$\mathcal{H} \psi_n = -n (d'(x_*) - b'(x_*)) \psi_n$. -/
@[simp, grind =]
theorem opHO_hoEigenfunLp (n : ℕ) :
    R.opHO ⟨R.hoEigenfunLp n, R.hoEigenfunLp_mem_opHO_domain n⟩ =
      (-(n : ℝ) * R.rate1 : ℂ) • R.hoEigenfunLp n := by
  change LinearPMap.unitaryConj R.hoHilbertBasis.repr.symm
      (MeasureTheory.lpDiagonalOp fun k : ℕ ↦ ((-(k : ℝ) * R.rate1 : ℝ) : ℂ))
      ⟨R.hoEigenfunLp n, R.hoEigenfunLp_mem_opHO_domain n⟩ = _
  rw [LinearPMap.unitaryConj_apply]
  have harg :
      (⟨(R.hoHilbertBasis.repr.symm).symm (R.hoEigenfunLp n),
          LinearPMap.mem_unitaryConj_domain_iff.mp (R.hoEigenfunLp_mem_opHO_domain n)⟩ :
        (MeasureTheory.lpDiagonalOp fun k : ℕ ↦ ((-(k : ℝ) * R.rate1 : ℝ) : ℂ)).domain) =
      ⟨lp.single 2 n (1 : ℂ), MeasureTheory.lpDiagonalOp_single_mem _ n 1⟩ :=
    Subtype.ext (by
      simpa only [LinearIsometryEquiv.symm_symm, R.hoEigenfunLp_def] using
        R.hoHilbertBasis.repr_self n)
  rw [harg, MeasureTheory.lpDiagonalOp_single, map_smul, R.hoEigenfunLp_def,
    ← R.hoHilbertBasis.repr_self n, LinearIsometryEquiv.symm_apply_apply]
  push_cast; rfl

/-- Coordinate formula for `opHO` in the rescaled Hermite basis. -/
theorem inner_hoEigenfunLp_opHO (f : R.opHO.domain) (n : ℕ) :
    ⟪R.hoEigenfunLp n, R.opHO f⟫_ℂ =
      (-(n : ℝ) * R.rate1 : ℂ) * ⟪R.hoEigenfunLp n, (f : l2Fun)⟫_ℂ := by
  have hsym := R.isSelfAdjoint_opHO.isFormalAdjoint
    ⟨R.hoEigenfunLp n, R.hoEigenfunLp_mem_opHO_domain n⟩ f
  rw [← hsym, R.opHO_hoEigenfunLp, inner_smul_left]
  have hconj : (starRingEnd ℂ) (-(n : ℝ) * R.rate1 : ℂ) = (-(n : ℝ) * R.rate1 : ℂ) := by
    norm_cast; simp
  rw [hconj]

/-- Summability characterization of the domain of `opHO`. -/
theorem mem_opHO_domain_iff_summable (f : l2Fun) :
    f ∈ R.opHO.domain ↔
      Summable fun n : ℕ ↦ ((n : ℝ) * R.rate1) ^ 2 * ‖⟪R.hoEigenfunLp n, f⟫_ℂ‖ ^ 2 := by
  rw [R.opHO_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  refine summable_congr fun n ↦ ?_
  rw [R.hoEigenfunLp_def, HilbertBasis.repr_apply_apply, Complex.norm_real, Real.norm_eq_abs,
    neg_mul, abs_neg, sq_abs]

/-- The limiting harmonic oscillator `opHO` has compact resolvent. -/
theorem hasCompactResolvent_opHO : R.opHO.HasCompactResolvent := by
  let Λ : ℕ → ℂ := fun n ↦ ((-(n : ℝ) * R.rate1 : ℝ) : ℂ)
  have hreal : ∀ n, (Λ n).im = 0 := fun _ ↦ Complex.ofReal_im _
  have hI : Complex.I ∈ (MeasureTheory.lpDiagonalOp Λ).resolventSet :=
    MeasureTheory.lpDiagonalOp_mem_resolventSet hreal (by simp)
  rw [R.isSelfAdjoint_opHO.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I)
    (by simp)]
  have hres : R.opHO.resolvent Complex.I =
      (R.hoHilbertBasis.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] l2Fun) ∘L
        (MeasureTheory.lpDiagonalOp Λ).resolvent Complex.I ∘L
        (R.hoHilbertBasis.repr : l2Fun →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa only [R.opHO_def, LinearIsometryEquiv.symm_symm] using
      LinearPMap.resolvent_unitaryConj R.hoHilbertBasis.repr.symm hI
  rw [hres]
  let d : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
    ⟨fun n ↦ (Complex.I - Λ n)⁻¹, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_inv]
      exact inv_le_one_of_one_le₀ (by simpa [Λ] using Complex.abs_im_le_norm (Complex.I - Λ n))⟩⟩
  have hdiag : (MeasureTheory.lpDiagonalOp Λ).resolvent Complex.I = lp.diagonalCLM d := by
    ext u n
    rw [MeasureTheory.lpDiagonalOp_resolvent_apply hreal (z := Complex.I) (by simp),
      lp.diagonalCLM_apply]
  have hd_tend : Tendsto (fun n : ℕ ↦ ‖d n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ ((n : ℝ) * R.rate1)⁻¹) ?_
      (tendsto_inv_atTop_zero.comp
        (Tendsto.atTop_mul_const R.rate1_pos tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_norm]; dsimp only [d]; rw [norm_inv]
    have hpos : 0 < (n : ℝ) * R.rate1 := mul_pos (Nat.cast_pos.mpr hn) R.rate1_pos
    exact inv_anti₀ hpos
      (by simpa [Λ, abs_of_pos hpos] using Complex.abs_re_le_norm (Complex.I - Λ n))
  have hcomp_diag : IsCompactOperator ((MeasureTheory.lpDiagonalOp Λ).resolvent Complex.I) :=
    hdiag ▸ lp.isCompactOperator_diagonalCLM d hd_tend
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hcomp_diag.comp_clm _).clm_comp _

/-- Exact spectrum of `opHO`: $\sigma(\mathcal{H}) = -S_1 = \{ -n(d'(x_*) - b'(x_*)) : n \ge 0 \}$.
-/
theorem opHO_spectrum_eq : R.opHO.spectrum = (fun x : ℝ ↦ (-x : ℂ)) '' R.setS1 := by
  let Λ : ℕ → ℂ := fun n ↦ ((-(n : ℝ) * R.rate1 : ℝ) : ℂ)
  rw [R.opHO_def, LinearPMap.spectrum_unitaryConj]
  ext z
  simp only [LinearPMap.mem_spectrum_iff, Set.mem_image, R.mem_setS1]
  constructor
  · intro hz
    by_contra hnot
    have hne : ∀ n : ℕ, z ≠ Λ n := fun n hEq ↦ hnot ⟨(n : ℝ) * R.rate1, ⟨n, rfl⟩, by
      rw [hEq]; dsimp only [Λ]; push_cast; ring⟩
    obtain ⟨N, hN⟩ := exists_nat_ge ((|z.re| + 1) / R.rate1)
    let C : ℝ := max 1 (∑ k ∈ Finset.range N, ‖(z - Λ k)⁻¹‖)
    have hC : ∀ n : ℕ, ‖(z - Λ n)⁻¹‖ ≤ C := fun n ↦ by
      by_cases hn : n < N
      · exact (Finset.single_le_sum (f := fun k ↦ ‖(z - Λ k)⁻¹‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have hre_ge : |z.re| + 1 ≤ (n : ℝ) * R.rate1 :=
          (div_le_iff₀ R.rate1_pos).mp (hN.trans (Nat.cast_le.mpr (Nat.le_of_not_lt hn)))
        have hre_eq : (z - Λ n).re = z.re + (n : ℝ) * R.rate1 := by
          dsimp only [Λ]; simp [sub_eq_add_neg]
        have h1 : (1 : ℝ) ≤ ‖z - Λ n‖ :=
          (by linarith [neg_abs_le z.re] : (1 : ℝ) ≤ (z - Λ n).re).trans
            ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        rw [norm_inv]; exact (inv_le_one_of_one_le₀ h1).trans (le_max_left _ _)
    let d : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
      ⟨fun n ↦ (z - Λ n)⁻¹, memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩
    have hres : LinearPMap.IsResolventAt (MeasureTheory.lpDiagonalOp Λ) z (lp.diagonalCLM d) := by
      have hmem : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
          lp.diagonalCLM d y ∈ (MeasureTheory.lpDiagonalOp Λ).domain := fun y ↦ by
        rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
        have hfun : (fun n ↦ Λ n * lp.diagonalCLM d y n) =
            (fun n ↦ z * lp.diagonalCLM d y n - y n) := by
          ext n; rw [lp.diagonalCLM_apply]
          change Λ n * ((z - Λ n)⁻¹ * y n) = z * ((z - Λ n)⁻¹ * y n) - y n
          field_simp [sub_ne_zero.mpr (hne n)]; ring
        exact hfun ▸ ((lp.memℓp (lp.diagonalCLM d y)).const_smul z).sub (lp.memℓp y)
      refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
      · ext n; simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          MeasureTheory.lpDiagonalOp_apply, lp.diagonalCLM_apply]
        change z * ((z - Λ n)⁻¹ * y n) - Λ n * ((z - Λ n)⁻¹ * y n) = y n
        field_simp [sub_ne_zero.mpr (hne n)]
      · ext n; simp only [lp.diagonalCLM_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, MeasureTheory.lpDiagonalOp_apply]
        change (z - Λ n)⁻¹ * (z * (x : lp (fun _ : ℕ ↦ ℂ) 2) n -
          Λ n * (x : lp (fun _ : ℕ ↦ ℂ) 2) n) = (x : lp (fun _ : ℕ ↦ ℂ) 2) n
        field_simp [sub_ne_zero.mpr (hne n)]
    exact hz hres.mem_resolventSet
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩ hres
    have hval : (-(((n : ℝ) * R.rate1 : ℝ) : ℂ)) = Λ n := by dsimp only [Λ]; push_cast; ring
    rw [hval] at hres
    have h0 := congrArg (fun v : (MeasureTheory.lpDiagonalOp Λ).domain ↦
      ((v : lp (fun _ : ℕ ↦ ℂ) 2) n))
      (LinearPMap.eq_zero_of_apply_eq_smul hres _ (MeasureTheory.lpDiagonalOp_single Λ n (1 : ℂ)))
    simp [lp.single_apply] at h0

/-- Every eigenspace of `opHO` has dimension at most 1 (all eigenvalues of $\mathcal{H}$ are
simple). -/
theorem opHO_eigenspace_finrank_le_one (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (R.opHO.smulSub μ)) ≤ 1 := by
  have hker_coord : ∀ (x : R.opHO.domain), x ∈ LinearMap.ker (R.opHO.smulSub μ) →
      ∀ n : ℕ, ((-(n : ℝ) * R.rate1 : ℂ) - μ) * ⟪R.hoEigenfunLp n, (x : l2Fun)⟫_ℂ = 0 := by
    intro x hx n
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, sub_eq_zero] at hx
    have hin := R.inner_hoEigenfunLp_opHO x n
    rw [← hx, inner_smul_right] at hin
    linear_combination -hin
  by_cases hex : ∃ n₀ : ℕ, (-(n₀ : ℝ) * R.rate1 : ℂ) = μ
  · obtain ⟨n₀, hn₀⟩ := hex
    let v₀ : R.opHO.domain := ⟨R.hoEigenfunLp n₀, R.hoEigenfunLp_mem_opHO_domain n₀⟩
    have hle : LinearMap.ker (R.opHO.smulSub μ) ≤ Submodule.span ℂ {v₀} := by
      intro x hx
      have hcoord : ∀ n : ℕ, n ≠ n₀ → R.hoHilbertBasis.repr (x : l2Fun) n = 0 := by
        intro n hne
        have hdiff : (-(n : ℝ) * R.rate1 : ℂ) - μ ≠ 0 := by
          rw [← hn₀]; intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
          exact hne (Nat.cast_injective (by nlinarith [R.rate1_pos] : (n : ℝ) = (n₀ : ℝ)))
        simpa only [HilbertBasis.repr_apply_apply, R.hoEigenfunLp_def] using
          (mul_eq_zero.mp (hker_coord x hx n)).resolve_left hdiff
      have hx_eq : x = (R.hoHilbertBasis.repr (x : l2Fun) n₀) • v₀ := by
        apply Subtype.ext; apply R.hoHilbertBasis.repr.injective; ext n
        rw [Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change R.hoHilbertBasis.repr (x : l2Fun) n =
          R.hoHilbertBasis.repr (x : l2Fun) n₀ * R.hoHilbertBasis.repr (R.hoHilbertBasis n₀) n
        rw [HilbertBasis.repr_self, lp.single_apply]
        by_cases hnn : n = n₀
        · subst hnn; simp
        · simp [hnn, hcoord n hnn]
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({v₀} : Set _)).trans (by simp))
  · have hbot : LinearMap.ker (R.opHO.smulSub μ) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      apply Subtype.ext; apply R.hoHilbertBasis.repr.injective; ext n
      rw [ZeroMemClass.coe_zero, map_zero, lp.coeFn_zero, Pi.zero_apply,
        HilbertBasis.repr_apply_apply]
      exact (mul_eq_zero.mp (hker_coord x hx n)).resolve_left (sub_ne_zero.mpr fun h ↦ hex ⟨n, h⟩)
    rw [hbot, finrank_bot]; exact Nat.zero_le 1

end OperatorHO

/-! ### 4. Differential Form `diffHO`, Identification on $C_c^\infty$, and OU Conjugation -/

section DifferentialForm

/-- Differential expression for the limiting harmonic oscillator (`harm`):
$(\mathcal{H} f)(x) = b(x_*) f''(x) - \frac{(d'(x_*) - b'(x_*))^2}{4 b(x_*)} x^2 f(x) +
\frac{d'(x_*) - b'(x_*)}{2} f(x)$. -/
def diffHO (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (R.b R.xStar : ℂ) * deriv (deriv f) x -
    ((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) * f x +
    ((R.rate1 / 2 : ℝ) : ℂ) * f x

lemma diffHO_def (f : ℝ → ℂ) (x : ℝ) :
    R.diffHO f x =
      (R.b R.xStar : ℂ) * deriv (deriv f) x -
        ((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) * f x +
        ((R.rate1 / 2 : ℝ) : ℂ) * f x := by rfl

/-- Differential expression for the Ornstein–Uhlenbeck generator (`def-OU-generator`):
$(\mathcal{L}_{\mathrm{OU}} f)(x) = b(x_*) f''(x) + (b'(x_*) - d'(x_*)) x f'(x)$. -/
def diffOU (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (R.b R.xStar : ℂ) * deriv (deriv f) x +
    (((deriv R.b R.xStar - deriv R.d R.xStar) * x : ℝ) : ℂ) * deriv f x

lemma diffOU_def (f : ℝ → ℂ) (x : ℝ) :
    R.diffOU f x =
      (R.b R.xStar : ℂ) * deriv (deriv f) x +
        (((deriv R.b R.xStar - deriv R.d R.xStar) * x : ℝ) : ℂ) * deriv f x := by rfl

/-- Pointwise differential eigen-equation for the rescaled Hermite eigenfunctions. -/
theorem diffHO_hoEigenfun (n : ℕ) (x : ℝ) :
    R.diffHO (fun y ↦ (R.hoEigenfun n y : ℂ)) x =
      (-(n : ℝ) * R.rate1 : ℂ) * (R.hoEigenfun n x : ℂ) := by
  rw [R.diffHO_def]
  have hd2 : deriv (deriv (fun y ↦ (R.hoEigenfun n y : ℂ))) x =
      ((deriv (deriv (R.hoEigenfun n)) x : ℝ) : ℂ) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      iteratedDeriv_ofReal_eq (R.hoEigenfun n) 2 x
  have hreal2 : deriv (deriv (R.hoEigenfun n)) x =
      R.hoScale ^ 2 * ((R.hoScale * x) ^ 2 - (2 * n + 1)) * R.hoEigenfun n x := by
    rw [show R.hoEigenfun n = fun y ↦ Real.sqrt R.hoScale *
        TauCeti.hermiteFunction n (R.hoScale * y) from funext (R.hoEigenfun_def n),
      show deriv (fun y ↦ Real.sqrt R.hoScale * TauCeti.hermiteFunction n (R.hoScale * y)) =
        fun y ↦ Real.sqrt R.hoScale * deriv (fun z ↦ TauCeti.hermiteFunction n (R.hoScale * z)) y
        from deriv_const_mul_field' _, deriv_const_mul_field']
    dsimp only
    rw [TauCeti.deriv_deriv_hermiteFunction_comp_mul]; ring
  rw [hd2, hreal2]
  have hreal :
      R.b R.xStar * (R.hoScale ^ 2 * ((R.hoScale * x) ^ 2 - (2 * n + 1)) * R.hoEigenfun n x) -
        (R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2) * R.hoEigenfun n x +
        (R.rate1 / 2) * R.hoEigenfun n x =
      (-(n : ℝ) * R.rate1) * R.hoEigenfun n x := by
    rw [mul_pow, R.hoScale_sq]; field_simp [(R.b_pos R.xStar_pos).ne']; ring
  exact_mod_cast hreal

/-- Remark `rem:OUHO`: conjugation of `diffHO` by the ground state $\psi_0$ yields the
Ornstein–Uhlenbeck generator `diffOU` for any $C^2$ function $f : \mathbb{R} \to \mathbb{C}$. -/
theorem diffHO_conj_hoEigenfun_zero {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    (R.hoEigenfun 0 x : ℂ)⁻¹ * R.diffHO (fun y ↦ (R.hoEigenfun 0 y : ℂ) * f y) x =
      R.diffOU f x := by
  let ψ : ℝ → ℂ := fun y ↦ (R.hoEigenfun 0 y : ℂ)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp (R.hoEigenfun_contDiff 0)).of_le le_top
  have hd2 := deriv_deriv_mul_of_differentiable
    (fun y ↦ hψ_cd.differentiable (by simp) y) (fun y ↦ hf.differentiable (by norm_num) y)
    ((hψ_cd.of_le (by simp) |>.deriv' (n := ∞)).differentiable (by simp) x)
    ((hf.deriv' (n := 1)).differentiable one_ne_zero x)
  have hψ0_deriv : deriv ψ x = ((-(R.hoScale ^ 2 * x) : ℝ) : ℂ) * ψ x := by
    have hr : deriv (R.hoEigenfun 0) x = -(R.hoScale ^ 2 * x) * R.hoEigenfun 0 x := by
      rw [show R.hoEigenfun 0 = fun y ↦ Real.sqrt R.hoScale *
          (Real.exp (-((R.hoScale * y) ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) from
        funext fun y ↦ by rw [R.hoEigenfun_def, TauCeti.hermiteFunction_zero]]
      have h1 : HasDerivAt (fun y : ℝ ↦ R.hoScale * y) R.hoScale x := by
        simpa using (hasDerivAt_id x).const_mul R.hoScale
      have hpoly : HasDerivAt (fun y : ℝ ↦ -((R.hoScale * y) ^ 2 / 2))
          (-(R.hoScale ^ 2 * x)) x := (((h1.pow 2).div_const 2).neg).congr_deriv (by ring)
      rw [((hpoly.exp.div_const (Real.sqrt (Real.sqrt Real.pi))).const_mul
        (Real.sqrt R.hoScale)).deriv]; ring
    have hc : deriv ψ x = ((deriv (R.hoEigenfun 0) x : ℝ) : ℂ) := by
      simpa only [iteratedDeriv_one] using iteratedDeriv_ofReal_eq (R.hoEigenfun 0) 1 x
    rw [hc, hr]; push_cast; rfl
  have hψ0_ho : R.diffHO ψ x = 0 := by simpa [ψ] using R.diffHO_hoEigenfun 0 x
  have hψ_ne : ψ x ≠ 0 := Complex.ofReal_ne_zero.mpr (R.hoEigenfun_zero_pos x).ne'
  have hcomb : R.diffHO (fun y ↦ ψ y * f y) x =
      R.diffHO ψ x * f x + (R.b R.xStar : ℂ) * (2 * deriv ψ x * deriv f x +
        ψ x * deriv (deriv f) x) := by
    rw [R.diffHO_def, R.diffHO_def, hd2]; ring
  rw [show (fun y ↦ (R.hoEigenfun 0 y : ℂ) * f y) = fun y ↦ ψ y * f y from rfl, hcomb, hψ0_ho,
    zero_mul, zero_add, hψ0_deriv, R.diffOU_def]
  have hcoeff : (R.b R.xStar : ℂ) * (2 * ((-(R.hoScale ^ 2 * x) : ℝ) : ℂ)) =
      (((deriv R.b R.xStar - deriv R.d R.xStar) * x : ℝ) : ℂ) := by
    have hr : R.b R.xStar * (2 * -(R.hoScale ^ 2 * x)) =
        (deriv R.b R.xStar - deriv R.d R.xStar) * x := by
      rw [R.hoScale_sq, R.rate1_def]; field_simp [(R.b_pos R.xStar_pos).ne']; ring
    exact_mod_cast hr
  have hstep : (R.b R.xStar : ℂ) * (2 * (((-(R.hoScale ^ 2 * x) : ℝ) : ℂ) * ψ x) * deriv f x +
      ψ x * deriv (deriv f) x) =
      ψ x * ((R.b R.xStar : ℂ) * deriv (deriv f) x +
        (((deriv R.b R.xStar - deriv R.d R.xStar) * x : ℝ) : ℂ) * deriv f x) := by
    linear_combination (ψ x * deriv f x) * hcoeff
  rw [hstep, ← mul_assoc, inv_mul_cancel₀ hψ_ne, one_mul]

private lemma inner_hoEigenfunLp_eq_hermite (n : ℕ) (f : l2Fun) :
    ⟪R.hoEigenfunLp n, f⟫_ℂ = ⟪TauCeti.hermiteFunctionLp ℂ n, R.dilationEquiv.symm f⟫_ℂ := by
  rw [R.hoEigenfunLp_eq_dilationEquiv]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (R.dilationEquiv.symm.inner_map_map (R.dilationEquiv (TauCeti.hermiteFunctionLp ℂ n)) f).symm

private lemma mem_opHO_domain_iff_mem_harmonicOscillator1D_domain (f : l2Fun) :
    f ∈ R.opHO.domain ↔ R.dilationEquiv.symm f ∈ TauCeti.harmonicOscillator1D.domain := by
  rw [R.mem_opHO_domain_iff_summable, TauCeti.mem_harmonicOscillator1D_domain_iff_summable]
  simp_rw [R.inner_hoEigenfunLp_eq_hermite]
  have hbase := TauCeti.summable_norm_sq_inner_hermiteFunctionLp (R.dilationEquiv.symm f)
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((h.mul_left (8 / R.rate1 ^ 2)).add (hbase.mul_left 2))
    have hsq : (2 * (n : ℝ) + 1) ^ 2 ≤ 8 * (n : ℝ) ^ 2 + 2 := by
      have h0 : 0 ≤ (2 * (n : ℝ) - 1) ^ 2 := sq_nonneg _; nlinarith
    have h1 : 8 * (n : ℝ) ^ 2 = (8 / R.rate1 ^ 2) * ((n : ℝ) * R.rate1) ^ 2 := by
      field_simp [R.rate1_pos.ne']
    rw [h1] at hsq
    nlinarith [sq_nonneg ‖⟪TauCeti.hermiteFunctionLp ℂ n, R.dilationEquiv.symm f⟫_ℂ‖]
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (h.mul_left (R.rate1 ^ 2))
    have hsq : (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    have hmul : ((n : ℝ) * R.rate1) ^ 2 ≤ R.rate1 ^ 2 * (2 * (n : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_comm ((n : ℝ) ^ 2)]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg R.rate1)
    nlinarith [sq_nonneg ‖⟪TauCeti.hermiteFunctionLp ℂ n, R.dilationEquiv.symm f⟫_ℂ‖]

private lemma opHO_apply_eq_sub_harmonicOscillator1D (f : R.opHO.domain) :
    R.opHO f =
      ((R.rate1 / 2 : ℝ) : ℂ) • ((f : l2Fun) -
        R.dilationEquiv (TauCeti.harmonicOscillator1D
          ⟨R.dilationEquiv.symm (f : l2Fun),
            (R.mem_opHO_domain_iff_mem_harmonicOscillator1D_domain (f : l2Fun)).mp f.2⟩)) := by
  apply R.hoHilbertBasis.repr.injective; ext n
  rw [HilbertBasis.repr_apply_apply, R.hoHilbertBasis_apply, R.inner_hoEigenfunLp_opHO,
    HilbertBasis.repr_apply_apply, R.hoHilbertBasis_apply, inner_smul_right, inner_sub_right,
    R.inner_hoEigenfunLp_eq_hermite]
  have hinner2 :
      ⟪R.hoEigenfunLp n, R.dilationEquiv (TauCeti.harmonicOscillator1D
        ⟨R.dilationEquiv.symm (f : l2Fun),
          (R.mem_opHO_domain_iff_mem_harmonicOscillator1D_domain (f : l2Fun)).mp f.2⟩)⟫_ℂ =
      ((2 * n + 1 : ℝ) : ℂ) *
        ⟪TauCeti.hermiteFunctionLp ℂ n, R.dilationEquiv.symm (f : l2Fun)⟫_ℂ := by
    rw [R.hoEigenfunLp_eq_dilationEquiv, R.dilationEquiv.inner_map_map,
      TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D]
  rw [hinner2]; push_cast; ring

private lemma rescaled_compact_h2 {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u) :
    let uLp : l2Fun := (hu.continuous.memLp_of_hasCompactSupport hsupp).toLp u
    let v : ℝ → ℂ := fun y ↦ (Real.sqrt R.hoScale⁻¹ : ℂ) * u (R.hoScale⁻¹ * y)
    ∃ M : ℝ, (R.dilationEquiv.symm uLp : ℝ → ℂ) =ᵐ[volume] v ∧
      (∀ y, y ∉ Set.Icc (-M) M → v y = 0) ∧ (∀ y, y ∉ Set.Icc (-M) M → deriv v y = 0) ∧
      (∀ y, HasDerivAt v (deriv v y) y) ∧ Continuous (deriv v) ∧
      MemLp (deriv (deriv v)) 2 (volume : Measure ℝ) ∧
      (∀ x y, deriv v y - deriv v x = ∫ t in x..y, deriv (deriv v) t) := by
  intro uLp v
  have hv_cd : ContDiff ℝ ∞ v := contDiff_const.mul (hu.comp (contDiff_const.mul contDiff_id))
  have hv'_cd : ContDiff ℝ ∞ (deriv v) := (hv_cd.of_le (by simp)).deriv' (n := ∞)
  have hv''_cd : ContDiff ℝ ∞ (deriv (deriv v)) := (hv'_cd.of_le (by simp)).deriv' (n := ∞)
  have hv_supp : HasCompactSupport v :=
    (hsupp.comp_homeomorph (Homeomorph.mulLeft₀ R.hoScale⁻¹
      (inv_ne_zero R.hoScale_ne_zero))).mul_left
  obtain ⟨M, hM⟩ := hv_supp.isBounded.subset_closedBall (0 : ℝ)
  have hv_zero : ∀ y, y ∉ Set.Icc (-M) M → v y = 0 := fun y hy ↦ by
    by_contra hne
    have hmem := hM (subset_tsupport v hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
    exact hy hmem
  have hv'_zero : ∀ y, y ∉ Set.Icc (-M) M → deriv v y = 0 := fun y hy ↦ by
    have hev : v =ᶠ[𝓝 y] (0 : ℝ → ℂ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz; exact hv_zero z hz
    simpa only [Pi.zero_def, deriv_const'] using hev.deriv_eq
  have hv_ae : (R.dilationEquiv.symm uLp : ℝ → ℂ) =ᵐ[volume] v := by
    have hq := quasiMeasurePreserving_mul_left (inv_pos.mpr R.hoScale_pos)
    filter_upwards [R.coeFn_dilationEquiv_symm_ae uLp,
      hq.ae_eq_comp (hu.continuous.memLp_of_hasCompactSupport hsupp).coeFn_toLp] with y h1 h2
    simp only [Function.comp_apply] at h2; rw [h1, h2]
  exact ⟨M, hv_ae, hv_zero, hv'_zero,
    fun y ↦ (hv_cd.differentiable (by simp) y).hasDerivAt, hv'_cd.continuous,
    hv''_cd.continuous.memLp_of_hasCompactSupport hv_supp.deriv.deriv,
    fun x y ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hv'_cd.differentiable (by simp) t).hasDerivAt)
      (hv''_cd.continuous.intervalIntegrable x y)).symm⟩

/-- Compactly supported smooth functions ($C_c^\infty(\mathbb{R})$) belong to the domain of
`opHO`. -/
theorem mem_opHO_domain_of_contDiff_hasCompactSupport {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) :
    (hu.continuous.memLp_of_hasCompactSupport hsupp).toLp u ∈ R.opHO.domain := by
  rw [R.mem_opHO_domain_iff_mem_harmonicOscillator1D_domain]
  obtain ⟨M, hae, hz, hz', hd, hc, hm, hftc⟩ := R.rescaled_compact_h2 hu hsupp
  exact TauCeti.mem_harmonicOscillator1D_domain_of_compact_h2 hae hz hz' hd hc hm hftc

/-- Differential-operator identification (`harm`): on any compactly supported smooth function
$u \in C_c^\infty(\mathbb{R})$, `opHO` acts almost everywhere as `diffHO u`. -/
theorem opHO_apply_of_contDiff_hasCompactSupport {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) :
    (R.opHO ⟨(hu.continuous.memLp_of_hasCompactSupport hsupp).toLp u,
        R.mem_opHO_domain_of_contDiff_hasCompactSupport hu hsupp⟩ : ℝ → ℂ) =ᵐ[volume]
      R.diffHO u := by
  let uLp : l2Fun := (hu.continuous.memLp_of_hasCompactSupport hsupp).toLp u
  have hu_dom := R.mem_opHO_domain_of_contDiff_hasCompactSupport hu hsupp
  let v : ℝ → ℂ := fun y ↦ (Real.sqrt R.hoScale⁻¹ : ℂ) * u (R.hoScale⁻¹ * y)
  obtain ⟨M, hae, hz, hz', hd, hc, hm, hftc⟩ := R.rescaled_compact_h2 hu hsupp
  have hv_dom := (R.mem_opHO_domain_iff_mem_harmonicOscillator1D_domain uLp).mp hu_dom
  have hH := TauCeti.harmonicOscillator1D_apply_of_compact_h2 hae hz hz' hd hc hm hftc hv_dom
  let w : l2Fun := uLp - R.dilationEquiv (TauCeti.harmonicOscillator1D
    ⟨R.dilationEquiv.symm uLp, hv_dom⟩)
  rw [R.opHO_apply_eq_sub_harmonicOscillator1D ⟨uLp, hu_dom⟩]
  have hq := quasiMeasurePreserving_mul_left R.hoScale_pos
  filter_upwards [Lp.coeFn_smul ((R.rate1 / 2 : ℝ) : ℂ) w,
    Lp.coeFn_sub uLp (R.dilationEquiv (TauCeti.harmonicOscillator1D
      ⟨R.dilationEquiv.symm uLp, hv_dom⟩)),
    (hu.continuous.memLp_of_hasCompactSupport hsupp).coeFn_toLp,
    R.coeFn_dilationEquiv_ae (TauCeti.harmonicOscillator1D ⟨R.dilationEquiv.symm uLp, hv_dom⟩),
    hq.ae_eq_comp hH] with x hsm hsub hu_x hdil hH_x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Function.comp_apply] at hsm hsub hH_x
  rw [hsm, hsub, hu_x, hdil, hH_x]
  have hu'_cd : ContDiff ℝ ∞ (deriv u) := (hu.of_le (by simp)).deriv' (n := ∞)
  have hv''_eval : deriv (deriv v) (R.hoScale * x) =
      (Real.sqrt R.hoScale⁻¹ : ℂ) * ((R.hoScale⁻¹ ^ 2 : ℝ) : ℂ) * deriv (deriv u) x := by
    have hd1 : deriv v = fun y ↦ (Real.sqrt R.hoScale⁻¹ : ℂ) *
        ((R.hoScale⁻¹ : ℝ) : ℂ) * deriv u (R.hoScale⁻¹ * y) := funext fun y ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ R.hoScale⁻¹ * z) R.hoScale⁻¹ y := by
        simpa using (hasDerivAt_id y).const_mul R.hoScale⁻¹
      have h1 : HasDerivAt (fun z : ℝ ↦ u (R.hoScale⁻¹ * z))
          ((R.hoScale⁻¹ : ℝ) • deriv u (R.hoScale⁻¹ * y)) y :=
        (hu.differentiable (by simp) (R.hoScale⁻¹ * y)).hasDerivAt.scomp y hlin
      rw [(h1.const_mul (Real.sqrt R.hoScale⁻¹ : ℂ)).deriv, Complex.real_smul]; ring
    rw [hd1]
    have hlin : HasDerivAt (fun z : ℝ ↦ R.hoScale⁻¹ * z) R.hoScale⁻¹ (R.hoScale * x) := by
      simpa using (hasDerivAt_id (R.hoScale * x)).const_mul R.hoScale⁻¹
    have h3 : HasDerivAt (fun y : ℝ ↦ deriv u (R.hoScale⁻¹ * y))
        ((R.hoScale⁻¹ : ℝ) • deriv (deriv u) (R.hoScale⁻¹ * (R.hoScale * x))) (R.hoScale * x) :=
      (hu'_cd.differentiable (by simp) _).hasDerivAt.scomp (R.hoScale * x) hlin
    rw [(h3.const_mul ((Real.sqrt R.hoScale⁻¹ : ℂ) * ((R.hoScale⁻¹ : ℝ) : ℂ))).deriv,
      inv_mul_cancel_left₀ R.hoScale_ne_zero, Complex.real_smul]
    push_cast; ring
  rw [hv''_eval, R.diffHO_def, inv_mul_cancel_left₀ R.hoScale_ne_zero]
  have hsqrt : (Real.sqrt R.hoScale : ℂ) * (Real.sqrt R.hoScale⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr R.hoScale_pos).ne', Complex.ofReal_one]
  have hmul1 : ((R.rate1 / 2 : ℝ) : ℂ) * ((Real.sqrt R.hoScale : ℂ) *
      ((Real.sqrt R.hoScale⁻¹ : ℂ) * ((R.hoScale⁻¹ ^ 2 : ℝ) : ℂ))) = (R.b R.xStar : ℂ) := by
    rw [← mul_assoc (Real.sqrt R.hoScale : ℂ), hsqrt, one_mul, inv_pow, R.hoScale_sq, inv_div]
    exact_mod_cast (by field_simp [R.rate1_pos.ne'] :
      (R.rate1 / 2) * (2 * R.b R.xStar / R.rate1) = R.b R.xStar)
  have hmul2 : ((R.rate1 / 2 : ℝ) : ℂ) * ((Real.sqrt R.hoScale : ℂ) *
      ((((R.hoScale * x) ^ 2 : ℝ) : ℂ) * (Real.sqrt R.hoScale⁻¹ : ℂ))) =
      ((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) := by
    rw [show (Real.sqrt R.hoScale : ℂ) * ((((R.hoScale * x) ^ 2 : ℝ) : ℂ) *
        (Real.sqrt R.hoScale⁻¹ : ℂ)) =
        ((Real.sqrt R.hoScale : ℂ) * (Real.sqrt R.hoScale⁻¹ : ℂ)) *
          (((R.hoScale * x) ^ 2 : ℝ) : ℂ) by ring, hsqrt, one_mul]
    exact_mod_cast (by rw [mul_pow, R.hoScale_sq]; field_simp [(R.b_pos R.xStar_pos).ne']; ring :
      (R.rate1 / 2) * (R.hoScale * x) ^ 2 = R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2)
  linear_combination deriv (deriv u) x * hmul1 - u x * hmul2

end DifferentialForm

/-! ### 5. Weak-Eigenvalue Criterion on $C_c^\infty(\mathbb{R})$ -/

section WeakEigenvalue

/-- Weak-eigenvalue criterion for `opHO` (used in Lemma `convergenceS1`): if `ψ ∈ L²(ℝ; ℂ)`
satisfies `⟪opHO u, ψ⟫ = μ * ⟪u, ψ⟫` for every compactly supported smooth function
$u \in C_c^\infty(\mathbb{R})$, then `ψ ∈ opHO.domain` and `opHO ψ = μ • ψ`. -/
theorem opHO_eigenpair_of_weak_compactSupport {ψ : l2Fun} {μ : ℂ}
    (hweak : ∀ (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u),
      ⟪R.opHO ⟨(hu.continuous.memLp_of_hasCompactSupport hsupp).toLp u,
          R.mem_opHO_domain_of_contDiff_hasCompactSupport hu hsupp⟩, ψ⟫_ℂ =
        μ * ⟪(hu.continuous.memLp_of_hasCompactSupport hsupp).toLp u, ψ⟫_ℂ) :
    ∃ hψ : ψ ∈ R.opHO.domain, R.opHO ⟨ψ, hψ⟩ = μ • ψ := by
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ₀_cd : ContDiff ℝ ∞ (χ₀ : ℝ → ℝ) := χ₀.contDiff
  have hχ₀_d1_cd : ContDiff ℝ ∞ (deriv (χ₀ : ℝ → ℝ)) := (hχ₀_cd.of_le (by simp)).deriv' (n := ∞)
  have hχ₀_d2_cd : ContDiff ℝ ∞ (deriv (deriv (χ₀ : ℝ → ℝ))) :=
    (hχ₀_d1_cd.of_le (by simp)).deriv' (n := ∞)
  obtain ⟨M₁, hM₁⟩ :=
    hχ₀_d1_cd.continuous.bounded_above_of_compact_support χ₀.hasCompactSupport.deriv
  obtain ⟨M₂, hM₂⟩ :=
    hχ₀_d2_cd.continuous.bounded_above_of_compact_support χ₀.hasCompactSupport.deriv.deriv
  have hcoord : ∀ n : ℕ,
      (-(n : ℝ) * R.rate1 : ℂ) * ⟪R.hoEigenfunLp n, ψ⟫_ℂ = μ * ⟪R.hoEigenfunLp n, ψ⟫_ℂ := by
    intro n
    let φ : ℝ → ℂ := fun x ↦ (R.hoEigenfun n x : ℂ)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (Complex.ofRealCLM.contDiff.comp (R.hoEigenfun_contDiff n)).of_le le_top
    have hφ'_cd : ContDiff ℝ ∞ (deriv φ) := (hφ_cd.of_le (by simp)).deriv' (n := ∞)
    obtain ⟨a, ha, A, hA, hdec⟩ := R.exists_exp_decay_hoEigenfun n
    have hφ_j : ∀ j ∈ Finset.range 4, ∀ x : ℝ, ‖iteratedDeriv j φ x‖ ≤ A * Real.exp (-a * |x|) :=
      fun j hj x ↦ (Finset.single_le_sum (f := fun i ↦ ‖iteratedDeriv i φ x‖)
        (fun _ _ ↦ norm_nonneg _) hj).trans (hdec x)
    have hφ_bound : ∀ x, ‖φ x‖ ≤ A * Real.exp (-a * |x|) := fun x ↦ by
      simpa using hφ_j 0 (by decide) x
    have hφ'_bound : ∀ x, ‖deriv φ x‖ ≤ A * Real.exp (-a * |x|) := fun x ↦ by
      simpa [iteratedDeriv_one] using hφ_j 1 (by decide) x
    let cut : ℕ → ℝ → ℝ := fun k x ↦ χ₀ (((k : ℝ) + 1)⁻¹ * x)
    let u : ℕ → ℝ → ℂ := fun k x ↦ (cut k x : ℂ) * φ x
    have hcut_cd : ∀ k, ContDiff ℝ ∞ (cut k) := fun k ↦
      hχ₀_cd.comp (contDiff_const.mul contDiff_id)
    have hu_cd : ∀ k, ContDiff ℝ ∞ (u k) := fun k ↦
      ((Complex.ofRealCLM.contDiff.of_le le_top).comp (hcut_cd k)).mul hφ_cd
    have hu_supp : ∀ k, HasCompactSupport (u k) := fun k ↦
      ((χ₀.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulLeft₀ (((k : ℝ) + 1)⁻¹) (by positivity))).comp_left
        Complex.ofReal_zero).mul_right
    let uLp : ℕ → l2Fun := fun k ↦
      ((hu_cd k).continuous.memLp_of_hasCompactSupport (hu_supp k)).toLp (u k)
    have hcut_sub : ∀ k x, |cut k x - 1| ≤ 1 := fun k x ↦ by
      rw [abs_le]; exact ⟨by linarith [χ₀.nonneg (x := ((k : ℝ) + 1)⁻¹ * x)],
        by linarith [χ₀.le_one (x := ((k : ℝ) + 1)⁻¹ * x)]⟩
    have hu_tend : Tendsto uLp atTop (𝓝 (R.hoEigenfunLp n)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hlim : Tendsto (fun k : ℕ ↦ eLpNorm (u k - φ) 2 (volume : Measure ℝ)) atTop (𝓝 0) := by
        refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
          (Eventually.of_forall fun k ↦ (hu_cd k).continuous.aestronglyMeasurable)
          ((memLp_exp_neg_mul_abs ha).const_mul A) (C := 1) ?_ ?_
        · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_
          rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show u k x - φ x = (((cut k x - 1 : ℝ) : ℂ)) * φ x by dsimp only [u]; push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (mul_pos hA (Real.exp_pos _))]
          exact (mul_le_mul (hcut_sub k x) (hφ_bound x) (norm_nonneg _) zero_le_one).trans (by simp)
        · refine Eventually.of_forall fun x ↦ ?_
          obtain ⟨K, hK⟩ := exists_nat_ge |x|
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K] with k hk
          have hball : ((k : ℝ) + 1)⁻¹ * x ∈ Metric.closedBall (0 : ℝ) χ₀.rIn := by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
            change ((k : ℝ) + 1)⁻¹ * |x| ≤ 1
            rw [inv_mul_le_iff₀ (by positivity)]
            have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
          simp [u, cut, χ₀.one_of_mem_closedBall hball]
      exact hlim.congr fun k ↦ eLpNorm_congr_ae
        (((hu_cd k).continuous.memLp_of_hasCompactSupport (hu_supp k)).coeFn_toLp.sub
          (R.coeFn_hoEigenfunLp_ae n)).symm
    have hOp_tend :
        Tendsto (fun k : ℕ ↦
            R.opHO ⟨uLp k, R.mem_opHO_domain_of_contDiff_hasCompactSupport (hu_cd k) (hu_supp k)⟩)
          atTop (𝓝 ((-(n : ℝ) * R.rate1 : ℂ) • R.hoEigenfunLp n)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      let g : ℕ → ℝ → ℂ := fun k ↦ R.diffHO (u k)
      let g0 : ℝ → ℂ := fun x ↦ (-(n : ℝ) * R.rate1 : ℂ) * φ x
      have hg_eq : ∀ k x, g k x = (cut k x : ℂ) * g0 x +
          (R.b R.xStar : ℂ) * ((((deriv (deriv (cut k)) x : ℝ) : ℂ) * φ x) +
            2 * ((deriv (cut k) x : ℝ) : ℂ) * deriv φ x) := fun k x ↦ by
        have hc_cd : ContDiff ℝ ∞ (fun y ↦ (cut k y : ℂ)) :=
          (Complex.ofRealCLM.contDiff.of_le le_top).comp (hcut_cd k)
        have hd2 := deriv_deriv_mul_of_differentiable
          (fun y ↦ hc_cd.differentiable (by simp) y) (fun y ↦ hφ_cd.differentiable (by simp) y)
          ((hc_cd.of_le (by simp) |>.deriv' (n := ∞)).differentiable (by simp) x)
          (hφ'_cd.differentiable (by simp) x)
        have hcd1 : deriv (fun z ↦ (cut k z : ℂ)) x = ((deriv (cut k) x : ℝ) : ℂ) := by
          simpa only [iteratedDeriv_one] using iteratedDeriv_ofReal_eq (cut k) 1 x
        have hcd2 : deriv (deriv (fun z ↦ (cut k z : ℂ))) x =
            ((deriv (deriv (cut k)) x : ℝ) : ℂ) := by
          simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
            iteratedDeriv_ofReal_eq (cut k) 2 x
        dsimp only [g, g0, u, φ]
        rw [R.diffHO_def, hd2, hcd1, hcd2, ← R.diffHO_hoEigenfun n x, R.diffHO_def]; ring
      have hcut_d1 : ∀ k x, deriv (cut k) x =
          ((k : ℝ) + 1)⁻¹ * deriv (χ₀ : ℝ → ℝ) (((k : ℝ) + 1)⁻¹ * x) := fun k x ↦ by
        dsimp only [cut]; rw [deriv_comp_mul_left, smul_eq_mul]
      have hcut_d2 : ∀ k x, deriv (deriv (cut k)) x =
          (((k : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv (χ₀ : ℝ → ℝ)) (((k : ℝ) + 1)⁻¹ * x) := fun k x ↦ by
        rw [show deriv (cut k) = fun y ↦ ((k : ℝ) + 1)⁻¹ *
            deriv (χ₀ : ℝ → ℝ) (((k : ℝ) + 1)⁻¹ * y) from funext (hcut_d1 k),
          deriv_const_mul_field']
        dsimp only; rw [deriv_comp_mul_left, smul_eq_mul, sq]; ring
      let B : ℝ := (n : ℝ) * R.rate1 * A + R.b R.xStar * (max M₂ 0 * A + 2 * max M₁ 0 * A)
      have hB_nonneg : 0 ≤ B := by
        have hb0 := (R.b_pos R.xStar_pos).le; have hr0 := R.rate1_pos.le; positivity
      have hlim : Tendsto (fun k : ℕ ↦ eLpNorm (g k - g0) 2 (volume : Measure ℝ)) atTop (𝓝 0) := by
        refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
          (Eventually.of_forall fun k ↦ by
            have hu1 : ContDiff ℝ ∞ (deriv (u k)) := ((hu_cd k).of_le (by simp)).deriv' (n := ∞)
            have hu2 : ContDiff ℝ ∞ (deriv (deriv (u k))) := (hu1.of_le (by simp)).deriv' (n := ∞)
            exact (((continuous_const.mul hu2.continuous).sub
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_id.pow 2))).mul (hu_cd k).continuous)).add
              (continuous_const.mul (hu_cd k).continuous)).aestronglyMeasurable)
          ((memLp_exp_neg_mul_abs ha).const_mul B) (C := 1) ?_ ?_
        · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_
          rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hinv_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have hd1_le : |deriv (cut k) x| ≤ max M₁ 0 := by
            rw [hcut_d1, abs_mul, abs_of_pos hinv_pos]
            exact (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)).trans
              (by rw [one_mul]; exact (Real.norm_eq_abs _ ▸ hM₁ _).trans (le_max_left _ _))
          have hd2_le : |deriv (deriv (cut k)) x| ≤ max M₂ 0 := by
            rw [hcut_d2, abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact (mul_le_mul_of_nonneg_right (by nlinarith : (((k : ℝ) + 1)⁻¹) ^ 2 ≤ 1)
              (abs_nonneg _)).trans
              (by rw [one_mul]; exact (Real.norm_eq_abs _ ▸ hM₂ _).trans (le_max_left _ _))
          have hnorm_ev : ‖(-(n : ℝ) * R.rate1 : ℂ)‖ = (n : ℝ) * R.rate1 := by
            rw [show (-(n : ℝ) * R.rate1 : ℂ) = (((-(n : ℝ) * R.rate1 : ℝ)) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
              abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) R.rate1_pos.le)]
          have h1 : ‖(((cut k x - 1 : ℝ) : ℂ)) * g0 x‖ ≤
              (n : ℝ) * R.rate1 * A * Real.exp (-a * |x|) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hg0 : ‖g0 x‖ ≤ (n : ℝ) * R.rate1 * A * Real.exp (-a * |x|) := by
              dsimp only [g0]; rw [norm_mul, hnorm_ev]
              exact (mul_le_mul_of_nonneg_left (hφ_bound x)
                (mul_nonneg (Nat.cast_nonneg n) R.rate1_pos.le)).trans_eq (by ring)
            exact (mul_le_mul (hcut_sub k x) hg0 (norm_nonneg _) zero_le_one).trans (by simp)
          have hbpos := (R.b_pos R.xStar_pos).le
          have h2 : ‖(R.b R.xStar : ℂ) * ((((deriv (deriv (cut k)) x : ℝ) : ℂ) * φ x) +
              2 * ((deriv (cut k) x : ℝ) : ℂ) * deriv φ x)‖ ≤
              R.b R.xStar * (max M₂ 0 * A + 2 * max M₁ 0 * A) * Real.exp (-a * |x|) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbpos]
            have ha1 : ‖((deriv (deriv (cut k)) x : ℝ) : ℂ) * φ x‖ ≤
                max M₂ 0 * (A * Real.exp (-a * |x|)) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul hd2_le (hφ_bound x) (norm_nonneg _) (le_max_right _ _)
            have ha2 : ‖2 * ((deriv (cut k) x : ℝ) : ℂ) * deriv φ x‖ ≤
                2 * max M₁ 0 * (A * Real.exp (-a * |x|)) := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show ‖(2 : ℂ)‖ = 2 by norm_num]
              exact mul_le_mul (by linarith) (hφ'_bound x) (norm_nonneg _)
                (by linarith [le_max_right M₁ 0])
            have htri := (norm_add_le _ _).trans (add_le_add ha1 ha2)
            exact (mul_le_mul_of_nonneg_left htri hbpos).trans_eq (by ring)
          rw [show g k x - g0 x = (((cut k x - 1 : ℝ) : ℂ)) * g0 x +
              (R.b R.xStar : ℂ) * ((((deriv (deriv (cut k)) x : ℝ) : ℂ) * φ x) +
                2 * ((deriv (cut k) x : ℝ) : ℂ) * deriv φ x) by rw [hg_eq]; push_cast; ring,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB_nonneg (Real.exp_pos _).le)]
          exact (norm_add_le _ _).trans (by dsimp only [B]; linarith)
        · refine Eventually.of_forall fun x ↦ ?_
          obtain ⟨K, hK⟩ := exists_nat_ge (|x| + 1)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K] with k hk
          have hball : ((k : ℝ) + 1)⁻¹ * x ∈ Metric.ball (0 : ℝ) χ₀.rIn := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
            change ((k : ℝ) + 1)⁻¹ * |x| < 1
            rw [inv_mul_lt_iff₀ (by positivity)]
            have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
          have hev1 : cut k =ᶠ[𝓝 x] (1 : ℝ → ℝ) :=
            (continuous_const.mul continuous_id).continuousAt.eventually
              (χ₀.eventuallyEq_one_of_mem_ball hball)
          have hd1z : deriv (cut k) x = 0 := by
            simpa only [Pi.one_def, deriv_const'] using hev1.deriv_eq
          have hd2z : deriv (deriv (cut k)) x = 0 := by
            have hev_d : deriv (cut k) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
              filter_upwards [hev1.eventuallyEq_nhds] with y hy
              simpa only [Pi.one_def, Pi.zero_def, deriv_const'] using hy.deriv_eq
            simpa only [Pi.zero_def, deriv_const'] using hev_d.deriv_eq
          rw [hg_eq, hev1.self_of_nhds, hd1z, hd2z]; simp
      refine hlim.congr fun k ↦ eLpNorm_congr_ae ?_
      have hsm : (((-(n : ℝ) * R.rate1 : ℂ) • R.hoEigenfunLp n : l2Fun) : ℝ → ℂ) =ᵐ[volume] g0 := by
        filter_upwards [Lp.coeFn_smul (-(n : ℝ) * R.rate1 : ℂ) (R.hoEigenfunLp n),
          R.coeFn_hoEigenfunLp_ae n] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      exact ((R.opHO_apply_of_contDiff_hasCompactSupport (hu_cd k) (hu_supp k)).sub hsm).symm
    have hlhs : Tendsto (fun k : ℕ ↦
        ⟪R.opHO ⟨uLp k, R.mem_opHO_domain_of_contDiff_hasCompactSupport (hu_cd k) (hu_supp k)⟩,
          ψ⟫_ℂ) atTop (𝓝 ((-(n : ℝ) * R.rate1 : ℂ) * ⟪R.hoEigenfunLp n, ψ⟫_ℂ)) := by
      have h := ((Continuous.inner (𝕜 := ℂ) continuous_id
        (continuous_const (y := ψ))).tendsto _).comp hOp_tend
      have hconj : (starRingEnd ℂ) (-(n : ℝ) * R.rate1 : ℂ) = (-(n : ℝ) * R.rate1 : ℂ) := by
        norm_cast; simp
      simpa only [Function.comp_def, id_eq, inner_smul_left, hconj] using h
    have hrhs : Tendsto (fun k : ℕ ↦ μ * ⟪uLp k, ψ⟫_ℂ) atTop (𝓝 (μ * ⟪R.hoEigenfunLp n, ψ⟫_ℂ)) :=
      ((continuous_const.mul (Continuous.inner (𝕜 := ℂ) continuous_id
        (continuous_const (y := ψ)))).tendsto _).comp hu_tend
    rw [show (fun k : ℕ ↦
        ⟪R.opHO ⟨uLp k, R.mem_opHO_domain_of_contDiff_hasCompactSupport (hu_cd k) (hu_supp k)⟩,
          ψ⟫_ℂ) = fun k : ℕ ↦ μ * ⟪uLp k, ψ⟫_ℂ from
      funext fun k ↦ hweak (u k) (hu_cd k) (hu_supp k)] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hψ_dom : ψ ∈ R.opHO.domain := by
    rw [R.mem_opHO_domain_iff_summable]
    have hbase : Summable fun n : ℕ ↦ ‖⟪R.hoEigenfunLp n, ψ⟫_ℂ‖ ^ 2 := by
      simpa only [R.hoEigenfunLp_def] using R.hoHilbertBasis.summable_norm_sq_inner ψ
    refine (hbase.mul_left (‖μ‖ ^ 2)).congr fun n ↦ ?_
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hcoord n)
    rw [norm_mul (-(n : ℝ) * R.rate1 : ℂ), mul_pow, norm_mul μ, mul_pow] at hnorm
    have hreal_norm : ‖(-(n : ℝ) * R.rate1 : ℂ)‖ ^ 2 = ((n : ℝ) * R.rate1) ^ 2 := by
      rw [show (-(n : ℝ) * R.rate1 : ℂ) = (((-(n : ℝ) * R.rate1 : ℝ)) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg, sq_abs]
    rw [hreal_norm] at hnorm
    exact hnorm.symm
  refine ⟨hψ_dom, ?_⟩
  apply R.hoHilbertBasis.repr.injective; ext n
  rw [HilbertBasis.repr_apply_apply, R.hoHilbertBasis_apply, R.inner_hoEigenfunLp_opHO,
    hcoord n, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_apply_apply, R.hoHilbertBasis_apply]

end WeakEigenvalue

end BirthDeathRates

end Papers.arxiv_2204_10748

end
