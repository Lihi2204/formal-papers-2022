module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TemperedFourier
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Oscillatory Gaussian Fourier Transforms (Appendix B, Lemma B.3)

This module formalizes Lemma B.3 (`LemFourierTransformOfQuadraticExponent`) from Appendix B of
Klyuev and Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus Zero*,
`arXiv:2212.06932`:

* The oscillatory quadratic exponentials `quadExpEC` on `ℂ` and `quadExpE` on
  `EuclideanSpace ℂ (Fin n)`, their unit-modulus, continuity, measurability, temperate-growth, and
  tempered-distribution APIs.
* Lemma B.3 Part 1 (`lemFourierTransform_cexp_I_sq`): the distributional paper Fourier transform
  of `x ↦ exp(i x^2)` on `ℝ` is represented by `fresnelConst1 * exp(-i y^2 / 4)`.
* Complex symmetric matrix congruence (`exists_transpose_mul_self_eq_of_isSymm_of_isUnit_det`):
  every invertible symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` factors as `A = Pᵀ * P` with
  invertible `P`, and multiplication by `P` on `EuclideanSpace ℂ (Fin n)` has real Jacobian
  determinant `‖P.det‖ ^ 2`.
* Lemma B.3 Part 2 in `n` dimensions and 1 complex dimension under both the complex-bilinear
  Fourier convention (`lemFourierTransform_quadExpE_complexBilin`,
  `lemFourierTransform_quadExpEC_complexBilin`) and the real-inner-product paper Fourier convention
  (`lemFourierTransform_quadExpE_paper_complex`, `lemFourierTransform_quadExpE_paper_real`,
  `lemFourierTransform_quadExpEC_paper`).
* Counterexamples documenting the missing symmetry hypothesis in Lemma B.3 Part 2
  (`lemFourierTransform_quadExpE_not_symm_counterexample`) and the conjugate required under the
  real-inner-product convention (`lemFourierTransform_quadExpE_paper_conj_counterexample`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution Matrix
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal

/-! ### Part 1: Quadratic Oscillatory Exponentials -/

section QuadExp

private lemma norm_exp_sub_conj (w : ℂ) : ‖Complex.exp (w - starRingEnd ℂ w)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma sub_conj_eq_two_im_mul_I (w : ℂ) :
    w - starRingEnd ℂ w = ((2 * w.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp; ring

/-- One-dimensional complex quadratic oscillatory exponential
`E(a, z) = exp(a z^2 - conj(a z^2))`. -/
noncomputable def quadExpEC (a z : ℂ) : ℂ :=
  Complex.exp (a * z ^ 2 - starRingEnd ℂ (a * z ^ 2))

theorem quadExpEC_def :
    quadExpEC = fun a z => Complex.exp (a * z ^ 2 - starRingEnd ℂ (a * z ^ 2)) := by rfl

theorem quadExpEC_apply (a z : ℂ) :
    quadExpEC a z = Complex.exp (a * z ^ 2 - starRingEnd ℂ (a * z ^ 2)) := by rfl

@[simp]
theorem quadExpEC_zero_right (a : ℂ) : quadExpEC a 0 = 1 := by simp [quadExpEC_apply]

theorem quadExpEC_neg_right (a z : ℂ) : quadExpEC a (-z) = quadExpEC a z := by
  simp [quadExpEC_apply]

@[simp]
theorem norm_quadExpEC (a z : ℂ) : ‖quadExpEC a z‖ = 1 := norm_exp_sub_conj (a * z ^ 2)

theorem continuous_quadExpEC (a : ℂ) : Continuous (quadExpEC a) := by
  rw [quadExpEC_def]
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (continuous_id.pow 2)).sub
      (Complex.continuous_conj.comp (continuous_const.mul (continuous_id.pow 2))))

theorem measurable_quadExpEC (a : ℂ) : Measurable (quadExpEC a) :=
  (continuous_quadExpEC a).measurable

theorem hasTemperateGrowth_quadExpEC (a : ℂ) : (quadExpEC a).HasTemperateGrowth := by
  have hfn : quadExpEC a =
      (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) ∘ (fun z : ℂ => 2 * (a * z ^ 2).im) := by
    ext z; rw [quadExpEC_apply, Function.comp_apply, sub_conj_eq_two_im_mul_I]
  rw [hfn]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (2 : ℝ)).mul
      (Complex.hasTemperateGrowth_im.comp
        ((Function.HasTemperateGrowth.const a).mul (Function.HasTemperateGrowth.id'.pow 2))))

/-- Tempered distribution on `ℂ` associated to `quadExpEC a`. -/
noncomputable def quadExpECDist (a : ℂ) : 𝓢'(ℂ, ℂ) :=
  boundedToDist (quadExpEC a) (continuous_quadExpEC a).aestronglyMeasurable
    ⟨1, fun z => by rw [norm_quadExpEC]⟩

theorem quadExpECDist_eq_boundedToDist (a : ℂ)
    (hf : AEStronglyMeasurable (quadExpEC a) volume)
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, ‖quadExpEC a z‖ ≤ C) :
    quadExpECDist a = boundedToDist (quadExpEC a) hf hbdd := by rfl

theorem isRepresentedBy_quadExpECDist (a : ℂ) :
    IsRepresentedBy (quadExpECDist a) (quadExpEC a) :=
  isRepresentedBy_boundedToDist _ _ _

/-- `n`-dimensional complex quadratic oscillatory exponential
`E(A, z) = exp((z, A z) - conj(z, A z))`. -/
noncomputable def quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.exp
    ((∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j) -
      starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j))

theorem quadExpE_def {n : ℕ} :
    quadExpE (n := n) = fun A z =>
      Complex.exp
        ((∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j) -
          starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j)) := by rfl

theorem quadExpE_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    quadExpE A z =
      Complex.exp
        ((∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j) -
          starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j)) := by rfl

@[simp]
theorem quadExpE_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : quadExpE A 0 = 1 := by
  simp [quadExpE_apply]

theorem quadExpE_neg_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : quadExpE A (-z) = quadExpE A z := by
  rw [quadExpE_apply, quadExpE_apply]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (-z) i * A i j * (-z) j) =
      ∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [PiLp.neg_apply]; ring
  rw [hsum]

theorem quadExpE_sub_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) : quadExpE A (y - x) = quadExpE A (x - y) := by
  rw [← neg_sub x y, quadExpE_neg_right]

theorem quadExpE_neg_inv_symm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) : quadExpE (-A⁻¹) (y - x) = quadExpE (-A⁻¹) (x - y) :=
  quadExpE_sub_comm (-A⁻¹) x y

@[simp]
theorem norm_quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ‖quadExpE A z‖ = 1 := norm_exp_sub_conj _

theorem continuous_quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (quadExpE A) := by
  have hq : Continuous (fun z : EuclideanSpace ℂ (Fin n) =>
      ∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j) := by fun_prop
  change Continuous (fun z : EuclideanSpace ℂ (Fin n) =>
    Complex.exp ((∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j) -
      starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j)))
  exact Complex.continuous_exp.comp (hq.sub (Complex.continuous_conj.comp hq))

theorem measurable_quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Measurable (quadExpE A) := (continuous_quadExpE A).measurable

theorem hasTemperateGrowth_quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (quadExpE A).HasTemperateGrowth := by
  have hfn : quadExpE A =
      (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) ∘
        (fun z : EuclideanSpace ℂ (Fin n) =>
          2 * (∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j).im) := by
    ext z; rw [quadExpE_apply, Function.comp_apply, sub_conj_eq_two_im_mul_I]
  rw [hfn]
  refine Complex.hasTemperateGrowth_exp_mul_I.comp ?_
  have hq : (fun z : EuclideanSpace ℂ (Fin n) =>
      ∑ i : Fin n, ∑ j : Fin n, z i * A i j * z j).HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.sum fun j _ => ?_
    have hproj : ∀ k : Fin n, (fun z : EuclideanSpace ℂ (Fin n) => z k).HasTemperateGrowth :=
      fun k => ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ
        ).hasTemperateGrowth
    exact ((hproj i).mul (Function.HasTemperateGrowth.const (A i j))).mul (hproj j)
  exact (Function.HasTemperateGrowth.const (2 : ℝ)).mul (Complex.hasTemperateGrowth_im.comp hq)

/-- Tempered distribution on `EuclideanSpace ℂ (Fin n)` associated to `quadExpE A`. -/
noncomputable def quadExpEDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  boundedToDist (quadExpE A) (continuous_quadExpE A).aestronglyMeasurable
    ⟨1, fun z => by rw [norm_quadExpE]⟩

theorem quadExpEDist_eq_boundedToDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hf : AEStronglyMeasurable (quadExpE A) volume)
    (hbdd : ∃ C : ℝ, ∀ z : EuclideanSpace ℂ (Fin n), ‖quadExpE A z‖ ≤ C) :
    quadExpEDist A = boundedToDist (quadExpE A) hf hbdd := by rfl

theorem isRepresentedBy_quadExpEDist {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsRepresentedBy (quadExpEDist A) (quadExpE A) :=
  isRepresentedBy_boundedToDist _ _ _

end QuadExp

/-! ### Part 2: Complex Square-Root Helpers and Lemma B.3 Part 1 (1D Real Fresnel) -/

section Fresnel1D

private lemma sqrt_div_two_eq (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt (r / 2) = Real.sqrt r * (Real.sqrt 2 / 2) := by
  rw [Real.sqrt_div hr, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)),
    mul_assoc, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
  ring

private lemma cpow_half_ofReal_mul_sign_I {r : ℝ} (hr : 0 < r) (b : Bool) :
    ((r : ℂ) * (if b then Complex.I else -Complex.I)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (r / 2) : ℂ) * (1 + if b then Complex.I else -Complex.I) := by
  have hw_ne : (r : ℂ) * (if b then Complex.I else -Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (by cases b <;> simp [Complex.I_ne_zero])
  have hnorm : ‖(r : ℂ) * (if b then Complex.I else -Complex.I)‖ = r := by
    cases b <;> simp [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have harg : Complex.arg ((r : ℂ) * (if b then Complex.I else -Complex.I)) =
      if b then Real.pi / 2 else -(Real.pi / 2) := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [Complex.arg_real_mul (-Complex.I) hr, Complex.arg_neg_I]
    · rw [Complex.arg_real_mul Complex.I hr, Complex.arg_I]
  have hlog : Complex.log ((r : ℂ) * (if b then Complex.I else -Complex.I)) =
      (Real.log r : ℂ) + ((if b then Real.pi / 2 else -(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, hnorm]; simp
    · rw [Complex.log_im, harg]; simp
  rw [Complex.cpow_def_of_ne_zero hw_ne, hlog]
  have hr2 : Real.exp (Real.log r / 2) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show ((Real.log r : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log r / 2 : ℝ) : ℂ) + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      hr2, sqrt_div_two_eq r hr.le]; push_cast; ring
  · rw [show ((Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log r / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      hr2, sqrt_div_two_eq r hr.le]; push_cast; ring

private lemma norm_cpow_half_pi_div_le {b : ℂ} {c : ℝ} (hc : 0 < c) (hb : c ≤ ‖b‖) :
    ‖((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (Real.pi / c) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact div_le_div_of_nonneg_left Real.pi_pos.le hc hb

private lemma norm_exp_neg_sq_div_le_one (r : ℝ) {b : ℂ} (hb : 0 < b.re) :
    ‖Complex.exp (-((r ^ 2 : ℝ) : ℂ) / (4 * b))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.div_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, zero_div, add_zero,
    show (4 * b).re = 4 * b.re by simp]
  have hnn : 0 ≤ r ^ 2 * (4 * b.re) / Complex.normSq (4 * b) := by
    have := Complex.normSq_nonneg (4 * b); positivity
  linarith [show (-r ^ 2) * (4 * b.re) / Complex.normSq (4 * b) =
      -(r ^ 2 * (4 * b.re) / Complex.normSq (4 * b)) by ring]

/-- The Fresnel constant `C₁ = √(π / 2) (1 + i)` appearing in Lemma B.3 Part 1. -/
noncomputable def fresnelConst1 : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (1 + Complex.I)

theorem fresnelConst1_def :
    fresnelConst1 = ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (1 + Complex.I) := by rfl

theorem fresnelConst1_eq_sqrt_mul :
    fresnelConst1 = (Real.sqrt (Real.pi / 2) : ℂ) * (1 + Complex.I) := by
  rw [fresnelConst1_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / 2), ← Real.sqrt_eq_rpow]

theorem fresnelConst1_eq_cpow :
    fresnelConst1 = ((Real.pi : ℂ) / (-Complex.I)) ^ (1 / 2 : ℂ) := by
  rw [show (Real.pi : ℂ) / (-Complex.I) = (Real.pi : ℂ) * Complex.I by
      rw [div_eq_mul_inv, inv_neg, Complex.inv_I, neg_neg],
    fresnelConst1_eq_sqrt_mul]
  simpa using (cpow_half_ofReal_mul_sign_I Real.pi_pos true).symm

theorem fresnelConst1_sq : fresnelConst1 ^ 2 = (Real.pi : ℂ) * Complex.I := by
  rw [fresnelConst1_eq_sqrt_mul, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)]
  have h : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  rw [h]; push_cast; ring

theorem fresnelConst1_ne_zero : fresnelConst1 ≠ 0 := fun h => by
  have hsq : fresnelConst1 ^ 2 = 0 := by rw [h]; ring
  rw [fresnelConst1_sq] at hsq
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero hsq

theorem cexp_I_sq_aestronglyMeasurable :
    AEStronglyMeasurable (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2)) volume :=
  (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable

/-- Lemma B.3 Part 1 (`LemFourierTransformOfQuadraticExponent`, part 1): the distributional paper
Fourier transform of `x ↦ exp(i x^2)` on `ℝ` is represented by `fresnelConst1 * exp(-i y^2 / 4)`. -/
theorem lemFourierTransform_cexp_I_sq
    (hf : AEStronglyMeasurable (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2)) volume :=
      cexp_I_sq_aestronglyMeasurable)
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ) ^ 2)‖ ≤ C :=
      ⟨1, fun x => by rw [Complex.norm_exp]; simp [Complex.mul_re, sq]⟩) :
    IsRepresentedBy
      (paperFourierDist (boundedToDist (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2))
        hf hbdd))
      (fun y : ℝ => fresnelConst1 * Complex.exp (-Complex.I * (1 / 4 : ℝ) * (y : ℂ) ^ 2)) := by
  set g : ℝ → ℂ :=
    fun y => fresnelConst1 * Complex.exp (-Complex.I * (1 / 4 : ℝ) * (y : ℂ) ^ 2)
  have hg_cont : Continuous g :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.pow 2)))
  have hg_norm : ∀ y : ℝ, ‖g y‖ = ‖fresnelConst1‖ := fun y => by
    dsimp [g]; rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_pow, mul_assoc,
      ← Complex.ofReal_mul, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_im]
    simp
  rw [isRepresentedBy_iff]
  refine ⟨hg_cont.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
    hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => (hg_norm y).le), ?_⟩
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let fε : ℕ → ℝ → ℂ := fun k x => Complex.exp (-((ε k : ℂ) - Complex.I) * (x : ℂ) ^ 2)
  have hb_re : ∀ k, 0 < ((ε k : ℂ) - Complex.I).re := fun k => by simp [hε_pos k]
  have hfε_int : ∀ k, Integrable (fε k) volume := fun k => integrable_cexp_neg_mul_sq (hb_re k)
  have hfε_four : ∀ k (y : ℝ),
      paperFourierFun (fε k) y =
        ((Real.pi : ℂ) / ((ε k : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) *
          Complex.exp (-((y ^ 2 : ℝ) : ℂ) / (4 * ((ε k : ℂ) - Complex.I))) := fun k y => by
    rw [paperFourierFun_eq_integral]
    have heq : (fun x : ℝ => Complex.exp (Complex.I * (⟪x, y⟫_ℝ : ℂ)) * fε k x) =
        fun x : ℝ => Complex.exp (Complex.I * (y : ℂ) * (x : ℂ)) *
          Complex.exp (-((ε k : ℂ) - Complex.I) * (x : ℂ) ^ 2) := by
      ext x; dsimp [fε]
      change Complex.exp (Complex.I * ((y * x : ℝ) : ℂ)) * _ = _; push_cast; ring_nf
    rw [heq]; simpa [Complex.ofReal_pow] using fourierIntegral_gaussian (hb_re k) (y : ℂ)
  have hfub : ∀ k,
      ∫ x : ℝ, fε k x * paperFourierSchwartz h x = ∫ y : ℝ, paperFourierFun (fε k) y * h y :=
    fun k => by
      have h1 := (isRepresentedBy_paperFourierDist_of_integrable (hfε_int k)
        (isRepresentedBy_integrableToDist (fε k) (hfε_int k))).2.apply_eq h
      rw [paperFourierDist_apply,
        (isRepresentedBy_integrableToDist (fε k) (hfε_int k)).apply_eq] at h1
      exact h1
  have hlim_lhs :
      Tendsto (fun k => ∫ x : ℝ, fε k x * paperFourierSchwartz h x) atTop
        (𝓝 (paperFourierDist (boundedToDist
          (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2)) hf hbdd) h)) := by
    rw [paperFourierDist_apply, (isRepresentedBy_boundedToDist _ hf hbdd).apply_eq]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x => ‖paperFourierSchwartz h x‖)
      (fun k => (hfε_int k).aestronglyMeasurable.mul
        (paperFourierSchwartz h).continuous.aestronglyMeasurable)
      ((paperFourierSchwartz h).integrable (μ := volume)).norm
      (fun k => Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_cexp_neg_mul_sq]
        have hle : Real.exp (-((ε k : ℂ) - Complex.I).re * x ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re,
            sub_zero]; nlinarith [hε_pos k, sq_nonneg x]
        simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg (paperFourierSchwartz h x)))
      (Filter.Eventually.of_forall fun x => by
        have hexp : Tendsto (fun k => -((ε k : ℂ) - Complex.I) * (x : ℂ) ^ 2) atTop
            (𝓝 (Complex.I * (x : ℂ) ^ 2)) := by
          simpa using (((Complex.continuous_ofReal.tendsto 0).comp hε_lim).sub
            tendsto_const_nhds).neg.mul_const ((x : ℂ) ^ 2)
        exact ((Complex.continuous_exp.tendsto _).comp hexp).mul_const _)
  have hlim_rhs :
      Tendsto (fun k => ∫ y : ℝ, paperFourierFun (fε k) y * h y) atTop
        (𝓝 (∫ y : ℝ, g y * h y)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun y => Real.sqrt Real.pi * ‖h y‖)
      (fun k => (isRepresentedBy_paperFourierDist_of_integrable (hfε_int k)
        (isRepresentedBy_integrableToDist (fε k) (hfε_int k))).1.aestronglyMeasurable.mul
        h.continuous.aestronglyMeasurable)
      ((h.integrable (μ := volume)).norm.const_mul (Real.sqrt Real.pi))
      (fun k => Filter.Eventually.of_forall fun y => by
        rw [norm_mul, hfε_four k y, norm_mul]
        have h1 : ‖((Real.pi : ℂ) / ((ε k : ℂ) - Complex.I)) ^ (1 / 2 : ℂ)‖ ≤
            Real.sqrt Real.pi := by
          simpa using norm_cpow_half_pi_div_le zero_lt_one
            (by simpa using Complex.abs_im_le_norm ((ε k : ℂ) - Complex.I))
        have h12 : ‖((Real.pi : ℂ) / ((ε k : ℂ) - Complex.I)) ^ (1 / 2 : ℂ)‖ *
            ‖Complex.exp (-((y ^ 2 : ℝ) : ℂ) / (4 * ((ε k : ℂ) - Complex.I)))‖ ≤
            Real.sqrt Real.pi := by
          simpa using mul_le_mul h1 (norm_exp_neg_sq_div_le_one y (hb_re k))
            (norm_nonneg _) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _))
      (Filter.Eventually.of_forall fun y => by
        simp_rw [hfε_four]
        have hden : Tendsto (fun k => (ε k : ℂ) - Complex.I) atTop (𝓝 (-Complex.I)) := by
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_lim).sub tendsto_const_nhds
        have hnegI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
        have him_ne : ((Real.pi : ℂ) / (-Complex.I)).im ≠ 0 := by
          rw [div_eq_mul_inv, inv_neg, Complex.inv_I, neg_neg]; simp [Real.pi_ne_zero]
        have hcpow : Tendsto (fun k => ((Real.pi : ℂ) / ((ε k : ℂ) - Complex.I)) ^ (1 / 2 : ℂ))
            atTop (𝓝 fresnelConst1) := by
          rw [fresnelConst1_eq_cpow]
          exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inr him_ne)
            (by norm_num)).tendsto.comp (tendsto_const_nhds.div hden hnegI_ne)
        have hexp_lim :
            Tendsto (fun k => Complex.exp (-((y ^ 2 : ℝ) : ℂ) / (4 * ((ε k : ℂ) - Complex.I))))
              atTop (𝓝 (Complex.exp (-Complex.I * (1 / 4 : ℝ) * (y : ℂ) ^ 2))) := by
          rw [← show -((y ^ 2 : ℝ) : ℂ) / (4 * (-Complex.I)) =
              -Complex.I * ((1 / 4 : ℝ) : ℂ) * (y : ℂ) ^ 2 by
            push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring]
          exact (Complex.continuous_exp.tendsto _).comp
            (tendsto_const_nhds.div (tendsto_const_nhds.mul hden)
              (mul_ne_zero (by norm_num) hnegI_ne))
        exact (hcpow.mul hexp_lim).mul_const (h y))
  simp_rw [hfub] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Existential statement of Lemma B.3 Part 1 matching the paper's formulation. -/
theorem lemFourierTransform_cexp_I_sq_exists
    (hf : AEStronglyMeasurable (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2)) volume :=
      cexp_I_sq_aestronglyMeasurable)
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ) ^ 2)‖ ≤ C :=
      ⟨1, fun x => by rw [Complex.norm_exp]; simp [Complex.mul_re, sq]⟩) :
    ∃ C₁ : ℂ, C₁ ≠ 0 ∧
      IsRepresentedBy
        (paperFourierDist (boundedToDist (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2))
          hf hbdd))
        (fun y : ℝ => C₁ * Complex.exp (-Complex.I * (1 / 4 : ℝ) * (y : ℂ) ^ 2)) :=
  ⟨fresnelConst1, fresnelConst1_ne_zero, lemFourierTransform_cexp_I_sq hf hbdd⟩

end Fresnel1D

/-! ### Part 3: Complex Symmetric Congruence and Real Jacobian Determinant -/

section SymmetricCongruence

private def blockOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : ℂ) (fun j' => M i' j') j) i

private lemma det_blockOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : (blockOne M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin n, (-1 : ℂ) ^ ((j.succ : Fin (n + 1)) : ℕ) * blockOne M 0 j.succ *
      ((blockOne M).submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by have h0 : blockOne M 0 j.succ = 0 := rfl; simp [h0]
  have hsub : (blockOne M).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = M := by
    ext i j; simp [blockOne]
  have h00 : blockOne M 0 0 = 1 := rfl
  rw [hrest, add_zero, h00, hsub]; simp

private lemma transpose_mul_self_blockOne {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (blockOne Q)ᵀ * blockOne Q = blockOne (Qᵀ * Q) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blockOne, Matrix.mul_apply]

private lemma exists_transpose_mul_self_step_nz {n : ℕ}
    (ih : ∀ S : Matrix (Fin n) (Fin n) ℂ, S.IsSymm → IsUnit S.det →
      ∃ Q : Matrix (Fin n) (Fin n) ℂ, IsUnit Q.det ∧ S = Qᵀ * Q)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hSymm : A.IsSymm) (hDet : IsUnit A.det)
    (h00 : A 0 0 ≠ 0) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsUnit P.det ∧ A = Pᵀ * P := by
  let α : ℂ := Complex.exp (Complex.log (A 0 0) / 2)
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hα_sq : α * α = A 0 0 := by
    dsimp [α]; rw [← Complex.exp_add, add_halves, Complex.exp_log h00]
  have hα_inv_sq : α⁻¹ * α⁻¹ = (A 0 0)⁻¹ := by rw [← mul_inv, hα_sq]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then α else α⁻¹ * A 0 j) else if i = j then 1 else 0
  have hU_det : U.det = α := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (-1 : ℂ) ^ ((i.succ : Fin (n + 1)) : ℕ) * U i.succ 0 *
        (U.submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [U]
    have hsub : U.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = 1 := by
      ext i j; simp [U, Matrix.one_apply, Fin.succ_inj]
    rw [hrest, add_zero, hsub, Matrix.det_one]; simp [U]
  let S : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => A i.succ j.succ - (A 0 0)⁻¹ * A 0 i.succ * A 0 j.succ
  have hUDA : Uᵀ * blockOne S * U = A := by
    ext r c; rw [Matrix.mul_apply]
    have hrow : ∀ k : Fin (n + 1), (Uᵀ * blockOne S) r k =
        Fin.cases (U 0 r) (fun k' => ∑ i' : Fin n, U i'.succ r * S i' k') k := fun k => by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun k' => ?_) k <;> simp [blockOne]
    simp_rw [hrow]; rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c
    · rw [Finset.sum_eq_zero fun i _ => by simp [U], add_zero]; simp [U, hα_sq]
    · rw [Finset.sum_eq_zero fun i _ => by
        rw [Finset.sum_eq_zero fun i' _ => by simp [U], zero_mul], add_zero]
      simp [U, mul_inv_cancel_left₀ hα_ne]
    · have hsym : A r'.succ 0 = A 0 r'.succ := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm.eq 0) r'.succ
      rw [Finset.sum_eq_zero fun i _ => by simp [U], add_zero, hsym]
      simp only [U, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      rw [mul_assoc, mul_comm (A 0 r'.succ) α, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    · have hinner : ∀ i : Fin n, ∑ i' : Fin n, U i'.succ r'.succ * S i' i = S r' i := fun i => by
        rw [Finset.sum_eq_single r'] <;> simp +contextual [U, Fin.succ_inj]
      simp_rw [hinner]
      rw [Finset.sum_eq_single c']
      · simp only [U, Fin.succ_ne_zero, ↓reduceIte, S, Matrix.of_apply, mul_one]
        linear_combination (A 0 r'.succ * A 0 c'.succ) * hα_inv_sq
      · intro b _ hb; simp [U, Fin.succ_inj, hb]
      · intro hm; exact (hm (Finset.mem_univ c')).elim
  have hS_symm : S.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, S, Matrix.of_apply]
    have hsym : A j.succ i.succ = A i.succ j.succ := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm.eq i.succ) j.succ
    rw [hsym]; ring
  have hS_det : IsUnit S.det := by
    have hA_det : A.det = α * S.det * α := by
      rw [← hUDA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_blockOne, hU_det]
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, mul_zero, zero_mul] at hA_det
    exact (isUnit_iff_ne_zero.mp hDet) hA_det
  obtain ⟨Q, hQ_det, hQ_eq⟩ := ih S hS_symm hS_det
  refine ⟨blockOne Q * U, ?_, ?_⟩
  · rw [Matrix.det_mul, det_blockOne, hU_det]; exact hQ_det.mul (isUnit_iff_ne_zero.mpr hα_ne)
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (blockOne Q)ᵀ (blockOne Q) U,
      transpose_mul_self_blockOne, ← hQ_eq, ← Matrix.mul_assoc, hUDA]

private def shearMat {n : ℕ} (k : Fin (n + 1)) (c : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) + (if i = k ∧ j = 0 then c else 0)

private lemma shearMat_det {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ 0) (c : ℂ) :
    (shearMat k c).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin n, (-1 : ℂ) ^ ((j.succ : Fin (n + 1)) : ℕ) * shearMat k c 0 j.succ *
      ((shearMat k c).submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [shearMat, hk.symm, (Fin.succ_ne_zero j).symm]
  have hsub : (shearMat k c).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = 1 := by
    ext i j; simp [shearMat, Matrix.one_apply, Fin.succ_inj]
  rw [hrest, add_zero, hsub, Matrix.det_one]; simp [shearMat, hk.symm]

private lemma shearMat_mul_neg {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ 0) (c : ℂ) :
    shearMat k c * shearMat k (-c) = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ m : Fin (n + 1), shearMat k c i m * shearMat k (-c) m j =
      (if m = i then shearMat k (-c) m j else 0) +
      (if m = 0 then (if i = k then c * shearMat k (-c) m j else 0) else 0) := fun m => by
    have hrow : shearMat k c i m =
        (if m = i then (1 : ℂ) else 0) + (if m = 0 then (if i = k then c else 0) else 0) := by
      simp only [shearMat, Matrix.of_apply, show (i = m) ↔ (m = i) from eq_comm]
      by_cases h2 : i = k <;> by_cases h3 : m = 0 <;> simp [h2, h3]
    rw [hrow]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hik : i = k
  · subst hik
    by_cases hj0 : j = 0
    · subst hj0; simp [shearMat, hk, hk.symm]
    · simp [shearMat, hj0, Ne.symm hj0, hk.symm]
  · simp [shearMat, hik]

/-- Every invertible symmetric complex matrix `A` factors as `A = Pᵀ * P` for some invertible
complex matrix `P`. -/
theorem exists_transpose_mul_self_eq_of_isSymm_of_isUnit_det :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.IsSymm → IsUnit A.det →
      ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ A = Pᵀ * P
  | 0, A, _, _ => ⟨1, by simp, by ext i; exact i.elim0⟩
  | n + 1, A, hSymm, hDet => by
    by_cases h00 : A 0 0 ≠ 0
    · exact exists_transpose_mul_self_step_nz
        (fun S hS hSd => exists_transpose_mul_self_eq_of_isSymm_of_isUnit_det S hS hSd)
        A hSymm hDet h00
    · push Not at h00
      have hrow_ne : ∃ k : Fin (n + 1), A 0 k ≠ 0 := by
        by_contra hall; push Not at hall
        exact (isUnit_iff_ne_zero.mp hDet)
          (Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (n + 1)) hall)
      obtain ⟨k, hk_val⟩ := hrow_ne
      have hk : k ≠ 0 := fun h => hk_val (h ▸ h00)
      let c : ℂ := if 2 * A 0 k + A k k ≠ 0 then 1 else -1
      let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (shearMat k c)ᵀ * A * shearMat k c
      have hA'_symm : A'.IsSymm := by
        dsimp [A', Matrix.IsSymm]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSymm.eq,
          Matrix.mul_assoc]
      have hA'_det : IsUnit A'.det := by
        dsimp [A']
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, shearMat_det k hk c]
        simpa using hDet
      have hA'_00 : A' 0 0 ≠ 0 := by
        have hcol : ∀ r, shearMat k c r 0 = (if r = 0 then (1 : ℂ) else 0) +
            (if r = k then c else 0) := fun r => by simp [shearMat]
        have hcalc : A' 0 0 = c * (2 * A 0 k + c * A k k) := by
          dsimp [A']; rw [Matrix.mul_apply]
          have h1 : ∀ j, ((shearMat k c)ᵀ * A) 0 j = A 0 j + c * A k j := fun j => by
            rw [Matrix.mul_apply]
            simp_rw [Matrix.transpose_apply, hcol, show ∀ i,
                ((if i = 0 then (1 : ℂ) else 0) + (if i = k then c else 0)) * A i j =
                (if i = 0 then A i j else 0) + (if i = k then c * A i j else 0) by
              intro i; split_ifs <;> ring, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
          simp_rw [h1, hcol, show ∀ j, (A 0 j + c * A k j) *
              ((if j = 0 then (1 : ℂ) else 0) + (if j = k then c else 0)) =
              (if j = 0 then A 0 j + c * A k j else 0) +
              (if j = k then c * (A 0 j + c * A k j) else 0) by
            intro j; split_ifs <;> ring, Finset.sum_add_distrib, Finset.sum_ite_eq']
          have hsym : A k 0 = A 0 k := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm.eq 0) k
          simp only [Finset.mem_univ, ↓reduceIte, h00, zero_add, hsym]; ring
        rw [hcalc]; dsimp only [c]; split_ifs with h2
        · simpa using h2
        · push Not at h2
          rw [eq_neg_of_add_eq_zero_right h2,
            show (-1 : ℂ) * (2 * A 0 k + (-1 : ℂ) * -(2 * A 0 k)) = -4 * A 0 k by ring]
          exact mul_ne_zero (by norm_num) hk_val
      obtain ⟨P', hP'_det, hP'_eq⟩ := exists_transpose_mul_self_step_nz
        (fun S hS hSd => exists_transpose_mul_self_eq_of_isSymm_of_isUnit_det S hS hSd)
        A' hA'_symm hA'_det hA'_00
      refine ⟨P' * shearMat k (-c), ?_, ?_⟩
      · rw [Matrix.det_mul, shearMat_det k hk (-c), mul_one]; exact hP'_det
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P'ᵀ P' (shearMat k (-c)),
          ← hP'_eq]
        dsimp [A']
        calc A = 1ᵀ * A * 1 := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          _ = (shearMat k c * shearMat k (-c))ᵀ * A * (shearMat k c * shearMat k (-c)) := by
              rw [shearMat_mul_neg k hk c]
          _ = (shearMat k (-c))ᵀ * ((shearMat k c)ᵀ * A * shearMat k c * shearMat k (-c)) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Matrix multiplication `z ↦ P z` as a `ℂ`-linear map on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def mulVecLin {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
    ((Matrix.toLin' P).comp (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap)

@[simp]
theorem mulVecLin_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    mulVecLin P z i = ∑ j : Fin n, P i j * z j := by
  change (P.mulVec (WithLp.ofLp z)) i = _; rw [Matrix.mulVec, dotProduct]

/-- Real-linear continuous equivalence `z ↦ P z` on `EuclideanSpace ℂ (Fin n)` for an invertible
complex matrix `P`. -/
noncomputable def mulVecCLE {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0) :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  { (mulVecLin P).restrictScalars ℝ with
    invFun := (mulVecLin P⁻¹).restrictScalars ℝ
    left_inv := fun z => by
      ext i; change ((P⁻¹).mulVec (P.mulVec (WithLp.ofLp z))) i = z i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mulVec]
    right_inv := fun z => by
      ext i; change (P.mulVec ((P⁻¹).mulVec (WithLp.ofLp z))) i = z i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mulVec]
    continuous_toFun := ((mulVecLin P).restrictScalars ℝ).continuous_of_finiteDimensional
    continuous_invFun := ((mulVecLin P⁻¹).restrictScalars ℝ).continuous_of_finiteDimensional }

@[simp]
theorem mulVecCLE_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    mulVecCLE P hP z i = ∑ j : Fin n, P i j * z j := mulVecLin_apply P z i

@[simp]
theorem mulVecCLE_symm_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (mulVecCLE P hP).symm z i = ∑ j : Fin n, P⁻¹ i j * z j := mulVecLin_apply P⁻¹ z i

/-- The real Jacobian determinant of `z ↦ P z` on `EuclideanSpace ℂ (Fin n)` equals
`‖P.det‖ ^ 2`. -/
theorem abs_realDet_mulVec_complex {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0) :
    |LinearMap.det (mulVecCLE P hP :
      EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n))| = ‖P.det‖ ^ 2 := by
  have hlin : (mulVecCLE P hP : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n)) =
      (mulVecLin P).restrictScalars ℝ := rfl
  rw [hlin, LinearMap.det_restrictScalars_eq_normSq]
  have hdet : LinearMap.det (mulVecLin P) = P.det := by
    let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
    have hconj : mulVecLin P = (e : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ
        Matrix.toLin' P ∘ₗ (e.symm : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin n → ℂ)) := rfl
    rw [hconj, LinearMap.det_conj, LinearMap.det_toLin']
  rw [hdet, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

end SymmetricCongruence

/-! ### Part 4: `n`-Dimensional Oscillatory Gaussian Fourier Transform (Lemma B.3 Part 2) -/

section OscillatoryGaussianND

/-- Orthogonal 45-degree coordinate equivalence `EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ]
EuclideanSpace ℂ (Fin n)` sending `(p_i, q_i) ↦ ((p_i + q_i)/√2) + i ((p_i - q_i)/√2)`. -/
private noncomputable def rotCoordEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun v := WithLp.toLp 2 fun i : Fin n =>
    (⟨(v (i, 0) + v (i, 1)) / Real.sqrt 2, (v (i, 0) - v (i, 1)) / Real.sqrt 2⟩ : ℂ)
  map_add' _ _ := by ext i; apply Complex.ext <;> simp [add_div] <;> ring
  map_smul' _ _ := by ext i; apply Complex.ext <;> simp <;> ring
  invFun z := WithLp.toLp 2 fun p : Fin n × Fin 2 =>
    if p.2 = 0 then ((z p.1).re + (z p.1).im) / Real.sqrt 2
    else ((z p.1).re - (z p.1).im) / Real.sqrt 2
  left_inv v := by
    ext ⟨i, k⟩
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      field_simp [h2ne] <;> rw [h2] <;> ring
  right_inv z := by
    ext i
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    apply Complex.ext <;> simp only [Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      field_simp [h2ne] <;> rw [h2] <;> ring
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    change ‖(⟨(v (i, 0) + v (i, 1)) / Real.sqrt 2,
      (v (i, 0) - v (i, 1)) / Real.sqrt 2⟩ : ℂ)‖ ^ 2 = ‖v (i, 0)‖ ^ 2 + ‖v (i, 1)‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    field_simp [h2ne]; nlinarith [h2]

private lemma isRepresentedBy_complexBilinFourierDist_of_integrable {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : Integrable f volume) :
    Continuous (complexBilinFourierFun f) ∧
      IsRepresentedBy (complexBilinFourierDist n (integrableToDist f hf))
        (complexBilinFourierFun f) := by
  obtain ⟨hcont_p, hrep_p⟩ :=
    isRepresentedBy_paperFourierDist_of_integrable hf (isRepresentedBy_integrableToDist f hf)
  refine ⟨?_, (isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist _ _).mpr ?_⟩
  · rw [show complexBilinFourierFun f = fun w => paperFourierFun f ((4 : ℝ) • swapReImVec n w) from
      funext (complexBilinFourierFun_eq_paperFourierFun f)]
    exact hcont_p.comp ((continuous_const_smul (4 : ℝ)).comp (swapReImVec n).continuous)
  · rwa [show (fun y => complexBilinFourierFun f ((4 : ℝ)⁻¹ • swapReImVec n y)) =
      paperFourierFun f from funext fun y => by
        rw [complexBilinFourierFun_eq_paperFourierFun, map_smul, swapReImVec_swapReImVec,
          smul_smul]; norm_num]

private lemma lemFourierTransform_quadExpE_one_complexBilin (n : ℕ) :
    IsRepresentedBy (complexBilinFourierDist n (quadExpEDist (1 : Matrix (Fin n) (Fin n) ℂ)))
      (fun w : EuclideanSpace ℂ (Fin n) =>
        ((Real.pi / 2 : ℝ) ^ n : ℂ) * quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) w) := by
  set g : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun w => ((Real.pi / 2 : ℝ) ^ n : ℂ) * quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) w
  have hg_cont : Continuous g := continuous_const.mul (continuous_quadExpE (-1))
  have hg_norm : ∀ w, ‖g w‖ = (Real.pi / 2) ^ n := fun w => by
    dsimp [g]; rw [norm_mul, norm_quadExpE, mul_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [isRepresentedBy_iff]
  refine ⟨hg_cont.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
    hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => (hg_norm w).le), ?_⟩
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let fε : ℕ → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun k z => Complex.exp (-(ε k : ℂ) * (‖z‖ : ℂ) ^ 2) * quadExpE 1 z
  let e_meas : ((Fin n × Fin 2) → ℝ) ≃ᵐ EuclideanSpace ℂ (Fin n) :=
    (MeasurableEquiv.toLp 2 ((Fin n × Fin 2) → ℝ)).trans (rotCoordEquiv n).toMeasurableEquiv
  have he_mp : MeasurePreserving e_meas volume volume :=
    (rotCoordEquiv n).measurePreserving.comp (PiLp.volume_preserving_toLp (ι := Fin n × Fin 2))
  let b : ℕ → (Fin n × Fin 2) → ℂ :=
    fun k p => if p.2 = 0 then (ε k : ℂ) - 2 * Complex.I else (ε k : ℂ) + 2 * Complex.I
  have hb_re : ∀ k p, 0 < (b k p).re := fun k p => by dsimp [b]; split_ifs <;> simp [hε_pos k]
  let rCoeff : EuclideanSpace ℂ (Fin n) → (Fin n × Fin 2) → ℝ := fun w p =>
    if p.2 = 0 then 2 * Real.sqrt 2 * ((w p.1).im + (w p.1).re)
    else 2 * Real.sqrt 2 * ((w p.1).im - (w p.1).re)
  let c : EuclideanSpace ℂ (Fin n) → (Fin n × Fin 2) → ℂ := fun w p => Complex.I * (rCoeff w p : ℂ)
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hcomp_eq : ∀ k (w : EuclideanSpace ℂ (Fin n)) (v : (Fin n × Fin 2) → ℝ),
      Complex.exp (2 * (∑ i : Fin n, e_meas v i * w i) -
          2 * (∑ i : Fin n, starRingEnd ℂ (e_meas v i * w i))) * fε k (e_meas v) =
        Complex.exp (-∑ p : Fin n × Fin 2, b k p * (v p : ℂ) ^ 2 +
          ∑ p : Fin n × Fin 2, c w p * (v p : ℂ)) := by
    intro k w v; dsimp only [fε]; rw [quadExpE_apply, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsq2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2ne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hnorm_v : ((‖e_meas v‖ : ℂ) ^ 2) =
        ∑ i : Fin n, ((v (i, 0) : ℂ) ^ 2 + (v (i, 1) : ℂ) ^ 2) := by
      have h1 : ‖e_meas v‖ = ‖WithLp.toLp 2 v‖ := (rotCoordEquiv n).norm_map _
      rw [h1, EuclideanSpace.norm_eq, ← Complex.ofReal_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
      rw [show ∑ i : Fin n, ∑ j : Fin 2, ‖WithLp.toLp 2 v (i, j)‖ ^ 2 =
          ∑ i : Fin n, (v (i, 0) ^ 2 + v (i, 1) ^ 2) from Finset.sum_congr rfl fun i _ => by
            rw [Fin.sum_univ_two]; change |v (i, 0)| ^ 2 + |v (i, 1)| ^ 2 = _; rw [sq_abs, sq_abs]]
      push_cast; rfl
    have hquad_v : (∑ i : Fin n, ∑ j : Fin n,
          e_meas v i * (1 : Matrix (Fin n) (Fin n) ℂ) i j * e_meas v j) -
        starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n,
          e_meas v i * (1 : Matrix (Fin n) (Fin n) ℂ) i j * e_meas v j) =
        ∑ i : Fin n, 2 * Complex.I * ((v (i, 0) : ℂ) ^ 2 - (v (i, 1) : ℂ) ^ 2) := by
      have hdiag : (∑ i : Fin n, ∑ j : Fin n,
            e_meas v i * (1 : Matrix (Fin n) (Fin n) ℂ) i j * e_meas v j) =
          ∑ i : Fin n, (e_meas v i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single i] <;> simp +contextual [sq, eq_comm]
      rw [hdiag, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_conj_eq_two_im_mul_I, show ((e_meas v i) ^ 2).im = v (i, 0) ^ 2 - v (i, 1) ^ 2 by
        change ((⟨(v (i, 0) + v (i, 1)) / Real.sqrt 2,
          (v (i, 0) - v (i, 1)) / Real.sqrt 2⟩ : ℂ) ^ 2).im = _
        rw [sq, Complex.mul_im]; dsimp only; field_simp [h2ne]; nlinarith [hsq2]]
      push_cast; ring
    have hlin_v : 2 * (∑ i : Fin n, e_meas v i * w i) -
          2 * (∑ i : Fin n, starRingEnd ℂ (e_meas v i * w i)) =
        ∑ p : Fin n × Fin 2, c w p * (v p : ℂ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, sub_conj_eq_two_im_mul_I]
      have him : (e_meas v i * w i).im =
          (v (i, 0) * ((w i).im + (w i).re) + v (i, 1) * ((w i).im - (w i).re)) / Real.sqrt 2 := by
        change ((⟨(v (i, 0) + v (i, 1)) / Real.sqrt 2,
          (v (i, 0) - v (i, 1)) / Real.sqrt 2⟩ : ℂ) * w i).im = _
        rw [Complex.mul_im]; dsimp only; ring
      rw [him]; dsimp only [c, rCoeff]; simp only [↓reduceIte, h1ne0]
      have h4 : (4 : ℂ) / (Real.sqrt 2 : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
        rw [div_eq_iff (Complex.ofReal_ne_zero.mpr h2ne)]; norm_cast; linarith [hsq2]
      rw [show 2 * (((2 * ((v (i, 0) * ((w i).im + (w i).re) +
            v (i, 1) * ((w i).im - (w i).re)) / Real.sqrt 2) : ℝ) : ℂ) * Complex.I) =
          ((4 : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I *
            ((v (i, 0) : ℂ) * ((w i).im + (w i).re) + (v (i, 1) : ℂ) * ((w i).im - (w i).re)) by
        push_cast; ring, h4]; push_cast; ring
    have hsum_b : ∑ p : Fin n × Fin 2, b k p * (v p : ℂ) ^ 2 =
        ∑ i : Fin n, (((ε k : ℂ) - 2 * Complex.I) * (v (i, 0) : ℂ) ^ 2 +
          ((ε k : ℂ) + 2 * Complex.I) * (v (i, 1) : ℂ) ^ 2) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_two]; simp [b]
    rw [hnorm_v, hquad_v, hlin_v, hsum_b, Finset.mul_sum, ← Finset.sum_add_distrib,
      show ∑ i : Fin n, (-(ε k : ℂ) * ((v (i, 0) : ℂ) ^ 2 + (v (i, 1) : ℂ) ^ 2) +
          2 * Complex.I * ((v (i, 0) : ℂ) ^ 2 - (v (i, 1) : ℂ) ^ 2)) =
        -(∑ i : Fin n, (((ε k : ℂ) - 2 * Complex.I) * (v (i, 0) : ℂ) ^ 2 +
          ((ε k : ℂ) + 2 * Complex.I) * (v (i, 1) : ℂ) ^ 2)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  have hfε_int : ∀ k, Integrable (fε k) volume := fun k => by
    rw [← he_mp.integrable_comp_emb e_meas.measurableEmbedding,
      show fε k ∘ e_meas = fun v => Complex.exp (-∑ p : Fin n × Fin 2, b k p * (v p : ℂ) ^ 2 +
          ∑ p : Fin n × Fin 2, c 0 p * (v p : ℂ)) from
        funext fun v => by simpa using hcomp_eq k 0 v]
    exact GaussianFourier.integrable_cexp_neg_sum_mul_add (hb_re k) (c 0)
  have hfε_four : ∀ k (w : EuclideanSpace ℂ (Fin n)),
      complexBilinFourierFun (fε k) w =
        ∏ p : Fin n × Fin 2,
          ((Real.pi : ℂ) / b k p) ^ (1 / 2 : ℂ) * Complex.exp (c w p ^ 2 / (4 * b k p)) :=
    fun k w => by
      rw [complexBilinFourierFun_def]; dsimp only
      rw [← he_mp.integral_comp']; simp_rw [hcomp_eq k w]
      exact GaussianFourier.integral_cexp_neg_sum_mul_add (hb_re k) (c w)
  have hfub : ∀ k,
      ∫ z : EuclideanSpace ℂ (Fin n), fε k z * complexBilinFourierSchwartz n h z =
        ∫ w : EuclideanSpace ℂ (Fin n), complexBilinFourierFun (fε k) w * h w := fun k => by
    have h1 := (isRepresentedBy_complexBilinFourierDist_of_integrable (hfε_int k)).2.apply_eq h
    rwa [complexBilinFourierDist_apply,
      (isRepresentedBy_integrableToDist (fε k) (hfε_int k)).apply_eq] at h1
  have hlim_lhs :
      Tendsto (fun k => ∫ z : EuclideanSpace ℂ (Fin n),
          fε k z * complexBilinFourierSchwartz n h z) atTop
        (𝓝 (complexBilinFourierDist n (quadExpEDist (1 : Matrix (Fin n) (Fin n) ℂ)) h)) := by
    rw [complexBilinFourierDist_apply, (isRepresentedBy_quadExpEDist 1).apply_eq]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun z => ‖complexBilinFourierSchwartz n h z‖)
      (fun k => (hfε_int k).aestronglyMeasurable.mul
        (complexBilinFourierSchwartz n h).continuous.aestronglyMeasurable)
      ((complexBilinFourierSchwartz n h).integrable (μ := volume)).norm ?_ ?_
    · refine fun k => Filter.Eventually.of_forall fun z => ?_
      dsimp only [fε]; rw [norm_mul, norm_mul, norm_quadExpE, mul_one, Complex.norm_exp,
        show (-(ε k : ℂ) * (‖z‖ : ℂ) ^ 2).re = -(ε k * ‖z‖ ^ 2) by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring]
      have hle : Real.exp (-(ε k * ‖z‖ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hε_pos k, sq_nonneg ‖z‖]
      simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg (complexBilinFourierSchwartz n h z))
    · refine Filter.Eventually.of_forall fun z => ?_
      dsimp only [fε]
      have h0 : Tendsto (fun k => -(ε k : ℂ) * (‖z‖ : ℂ) ^ 2) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hε_lim).neg.mul_const
          ((‖z‖ : ℂ) ^ 2)
      have hexp : Tendsto (fun k => Complex.exp (-(ε k : ℂ) * (‖z‖ : ℂ) ^ 2)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.exp_zero] using
          (Complex.continuous_exp.tendsto 0).comp h0
      simpa using (hexp.mul_const (quadExpE 1 z)).mul_const (complexBilinFourierSchwartz n h z)
  have hlim_rhs :
      Tendsto (fun k => ∫ w : EuclideanSpace ℂ (Fin n),
          complexBilinFourierFun (fε k) w * h w) atTop
        (𝓝 (∫ w : EuclideanSpace ℂ (Fin n), g w * h w)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun w => (Real.pi / 2) ^ n * ‖h w‖)
      (fun k => (isRepresentedBy_complexBilinFourierDist_of_integrable
        (hfε_int k)).1.aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
      ((h.integrable (μ := volume)).norm.const_mul ((Real.pi / 2) ^ n)) ?_ ?_
    · refine fun k => Filter.Eventually.of_forall fun w => ?_
      rw [norm_mul, hfε_four k w, norm_prod]
      have hfac : ∀ p : Fin n × Fin 2,
          ‖((Real.pi : ℂ) / b k p) ^ (1 / 2 : ℂ) * Complex.exp (c w p ^ 2 / (4 * b k p))‖ ≤
            Real.sqrt (Real.pi / 2) := fun p => by
        rw [norm_mul]
        have h1 : ‖((Real.pi : ℂ) / b k p) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (Real.pi / 2) :=
          norm_cpow_half_pi_div_le two_pos (by
            have := Complex.abs_im_le_norm (b k p)
            dsimp [b] at this ⊢; split_ifs at this ⊢ <;> norm_num at this ⊢ <;> linarith)
        have h2 : ‖Complex.exp (c w p ^ 2 / (4 * b k p))‖ ≤ 1 := by
          rw [show c w p ^ 2 = -((rCoeff w p ^ 2 : ℝ) : ℂ) by
            dsimp [c]; rw [mul_pow, Complex.I_sq]; push_cast; ring]
          exact norm_exp_neg_sq_div_le_one (rCoeff w p) (hb_re k p)
        simpa using mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
      have hprod_le : ∏ p : Fin n × Fin 2,
            ‖((Real.pi : ℂ) / b k p) ^ (1 / 2 : ℂ) * Complex.exp (c w p ^ 2 / (4 * b k p))‖ ≤
          (Real.pi / 2) ^ n :=
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hfac p)).trans_eq <| by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun w => ?_
      simp_rw [hfε_four]
      have h0 : Tendsto (fun k => (ε k : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp hε_lim
      let bLim : Fin n × Fin 2 → ℂ := fun p => if p.2 = 0 then -2 * Complex.I else 2 * Complex.I
      have hb_lim : ∀ p, Tendsto (fun k => b k p) atTop (𝓝 (bLim p)) := fun p => by
        dsimp [b, bLim]; split_ifs
        · simpa using h0.sub tendsto_const_nhds
        · simpa using h0.add tendsto_const_nhds
      have hb_lim_ne : ∀ p, bLim p ≠ 0 := fun p => by
        dsimp [bLim]; split_ifs <;> simp [Complex.I_ne_zero]
      have hdiv_neg : (Real.pi : ℂ) / (-2 * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
      have hdiv_pos : (Real.pi : ℂ) / (2 * Complex.I) =
          ((Real.pi / 2 : ℝ) : ℂ) * (-Complex.I) := by
        push_cast; field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
      have him_ne : ∀ p, ((Real.pi : ℂ) / bLim p).im ≠ 0 := fun p => by
        dsimp [bLim]; split_ifs
        · rw [hdiv_neg]; simp [Real.pi_ne_zero]
        · rw [hdiv_pos]; simp [Real.pi_ne_zero]
      have hterm_lim : ∀ p : Fin n × Fin 2,
          Tendsto (fun k => ((Real.pi : ℂ) / b k p) ^ (1 / 2 : ℂ) *
              Complex.exp (c w p ^ 2 / (4 * b k p))) atTop
            (𝓝 (((Real.pi : ℂ) / bLim p) ^ (1 / 2 : ℂ) *
              Complex.exp (c w p ^ 2 / (4 * bLim p)))) := fun p =>
        ((Complex.continuousAt_cpow_const_of_re_pos (Or.inr (him_ne p)) (by norm_num)).tendsto.comp
          (tendsto_const_nhds.div (hb_lim p) (hb_lim_ne p))).mul
        ((Complex.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.div (tendsto_const_nhds.mul (hb_lim p))
            (mul_ne_zero (by norm_num) (hb_lim_ne p))))
      have hprod_lim : Tendsto (fun k => ∏ p : Fin n × Fin 2,
            ((Real.pi : ℂ) / b k p) ^ (1 / 2 : ℂ) * Complex.exp (c w p ^ 2 / (4 * b k p)))
          atTop (𝓝 (∏ p : Fin n × Fin 2,
            ((Real.pi : ℂ) / bLim p) ^ (1 / 2 : ℂ) * Complex.exp (c w p ^ 2 / (4 * bLim p)))) := by
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin n × Fin 2)) (by simp) ?_
        intro a s ha ih; simp_rw [Finset.prod_insert ha]; exact (hterm_lim a).mul ih
      have hlim_eq : (∏ p : Fin n × Fin 2,
            ((Real.pi : ℂ) / bLim p) ^ (1 / 2 : ℂ) * Complex.exp (c w p ^ 2 / (4 * bLim p))) =
          g w := by
        rw [Fintype.prod_prod_type]
        have hpair : ∀ i : Fin n,
            ∏ j : Fin 2, ((Real.pi : ℂ) / bLim (i, j)) ^ (1 / 2 : ℂ) *
                Complex.exp (c w (i, j) ^ 2 / (4 * bLim (i, j))) =
              ((Real.pi / 2 : ℝ) : ℂ) *
                Complex.exp (-((w i) ^ 2 - starRingEnd ℂ ((w i) ^ 2))) := fun i => by
          rw [Fin.prod_univ_two]; dsimp only [bLim, c, rCoeff]; simp only [↓reduceIte, h1ne0]
          have hcp1 := cpow_half_ofReal_mul_sign_I (r := Real.pi / 2) (by positivity) true
          have hcp2 := cpow_half_ofReal_mul_sign_I (r := Real.pi / 2) (by positivity) false
          simp only [↓reduceIte, Bool.false_eq_true] at hcp1 hcp2
          rw [hdiv_neg, hdiv_pos, hcp1, hcp2, mul_mul_mul_comm, ← Complex.exp_add]
          have hpref : (Real.sqrt (Real.pi / 2 / 2) : ℂ) * (1 + Complex.I) *
              ((Real.sqrt (Real.pi / 2 / 2) : ℂ) * (1 + -Complex.I)) =
              ((Real.pi / 2 : ℝ) : ℂ) := by
            have hsq : (Real.sqrt (Real.pi / 2 / 2) : ℂ) * (Real.sqrt (Real.pi / 2 / 2) : ℂ) =
                (Real.pi : ℂ) / 4 := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
            have h1i : (1 + Complex.I) * (1 + -Complex.I) = 2 := by
              ring_nf; rw [Complex.I_sq]; ring
            push_cast
            linear_combination (1 + Complex.I) * (1 + -Complex.I) * hsq + ((Real.pi : ℂ) / 4) * h1i
          have hexp_sum :
              (Complex.I * ((2 * Real.sqrt 2 * ((w i).im + (w i).re) : ℝ) : ℂ)) ^ 2 /
                  (4 * (-2 * Complex.I)) +
                (Complex.I * ((2 * Real.sqrt 2 * ((w i).im - (w i).re) : ℝ) : ℂ)) ^ 2 /
                  (4 * (2 * Complex.I)) =
              -((w i) ^ 2 - starRingEnd ℂ ((w i) ^ 2)) := by
            have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
              rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
            have hsq_term : ∀ x : ℝ, (Complex.I * ((2 * Real.sqrt 2 * x : ℝ) : ℂ)) ^ 2 =
                -8 * (x : ℂ) ^ 2 := fun x => by
              push_cast; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq, hsq2]; ring
            rw [hsq_term, hsq_term, sub_conj_eq_two_im_mul_I,
              show ((w i) ^ 2).im = 2 * (w i).re * (w i).im by rw [sq, Complex.mul_im]; ring]
            push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
          rw [hpref, hexp_sum]
        simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Complex.exp_sum]
        dsimp only [g]; rw [quadExpE_apply]; congr 1; congr 1
        have hdiag : (∑ i : Fin n, ∑ j : Fin n,
              w i * (-1 : Matrix (Fin n) (Fin n) ℂ) i j * w j) = -(∑ i : Fin n, (w i) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [Matrix.neg_apply, Matrix.one_apply_eq]; ring
          · intro j _ hji; rw [Matrix.neg_apply, Matrix.one_apply_ne (Ne.symm hji)]; ring
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        rw [hdiag, map_neg, map_sum, sub_neg_eq_add, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlim_eq] at hprod_lim
      exact hprod_lim.mul_const (h w)
  simp_rw [hfub] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma integral_comp_cle_euclid {n : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n))
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    ∫ z : EuclideanSpace ℂ (Fin n), f (L z) =
      |LinearMap.det (L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n))|⁻¹ •
        ∫ y : EuclideanSpace ℂ (Fin n), f y := by
  have hdet : LinearMap.det (L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n)) ≠ 0 := by
    rw [← LinearEquiv.coe_det L.toLinearEquiv]; exact Units.ne_zero _
  have hmap : Measure.map L (volume : Measure (EuclideanSpace ℂ (Fin n))) =
      ENNReal.ofReal |(LinearMap.det
        (L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n)))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
  have heq := MeasureTheory.integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℂ (Fin n))))
    L.toHomeomorph.toMeasurableEquiv f
  change ∫ y, f y ∂Measure.map L volume = ∫ z, f (L z) at heq
  rw [← heq, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

private lemma sum_quad_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, z i * M i j * z j) =
      dotProduct (WithLp.ofLp z) (M.mulVec (WithLp.ofLp z)) := by
  rw [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Lemma B.3 Part 2 (`LemFourierTransformOfQuadraticExponent`, part 2) under the complex-bilinear
Fourier convention: for any symmetric invertible `A : Matrix (Fin n) (Fin n) ℂ`,
`complexBilinFourierDist n (quadExpEDist A)` is represented by
`((π / 2)^n / ‖A.det‖) * quadExpE (-A⁻¹)`. -/
theorem lemFourierTransform_quadExpE_complexBilin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hSymm : A.IsSymm) (hDet : A.det ≠ 0) :
    IsRepresentedBy (complexBilinFourierDist n (quadExpEDist A))
      (fun w : EuclideanSpace ℂ (Fin n) =>
        (((Real.pi / 2 : ℝ) ^ n / ‖A.det‖ : ℝ) : ℂ) * quadExpE (-A⁻¹) w) := by
  obtain ⟨P, hP_unit, hAP⟩ :=
    exists_transpose_mul_self_eq_of_isSymm_of_isUnit_det A hSymm (isUnit_iff_ne_zero.mpr hDet)
  have hP : P.det ≠ 0 := isUnit_iff_ne_zero.mp hP_unit
  have hPT : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
  let L : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n) := mulVecCLE P hP
  let LT : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℂ (Fin n) := mulVecCLE Pᵀ hPT
  have hdetL : |LinearMap.det (L : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n))| =
      ‖P.det‖ ^ 2 := abs_realDet_mulVec_complex P hP
  have hdetLT : |LinearMap.det (LT : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n))| =
      ‖P.det‖ ^ 2 := by
    have := abs_realDet_mulVec_complex Pᵀ hPT; rw [Matrix.det_transpose] at this; exact this
  have hnormA : ‖A.det‖ = ‖P.det‖ ^ 2 := by
    rw [hAP, Matrix.det_mul, Matrix.det_transpose, norm_mul, sq]
  have hP_pos : 0 < ‖P.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hP)
  have hquad_A : ∀ z : EuclideanSpace ℂ (Fin n), quadExpE A z = quadExpE 1 (L z) := fun z => by
    rw [quadExpE_apply, quadExpE_apply, sum_quad_eq_dotProduct, sum_quad_eq_dotProduct]
    have hL_ofLp : WithLp.ofLp (L z) = P.mulVec (WithLp.ofLp z) := rfl
    rw [show dotProduct (WithLp.ofLp z) (A.mulVec (WithLp.ofLp z)) =
        dotProduct (WithLp.ofLp (L z))
          ((1 : Matrix (Fin n) (Fin n) ℂ).mulVec (WithLp.ofLp (L z))) by
      rw [hAP, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.one_mulVec, hL_ofLp]]
  have hquad_inv : ∀ w : EuclideanSpace ℂ (Fin n),
      quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) (LT.symm w) = quadExpE (-A⁻¹) w := fun w => by
    rw [quadExpE_apply, quadExpE_apply, sum_quad_eq_dotProduct, sum_quad_eq_dotProduct]
    have hAinv : A⁻¹ = P⁻¹ * (Pᵀ)⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [hAP, Matrix.mul_assoc, ← Matrix.mul_assoc P P⁻¹ (Pᵀ)⁻¹,
        Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul,
        Matrix.mul_nonsing_inv Pᵀ (isUnit_iff_ne_zero.mpr hPT)]
    have hPTinv_T : ((Pᵀ)⁻¹)ᵀ = P⁻¹ := (Matrix.inv_eq_right_inv <| by
      have h1 := congrArg Matrix.transpose
        (Matrix.nonsing_inv_mul Pᵀ (isUnit_iff_ne_zero.mpr hPT))
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h1).symm
    have hLT_ofLp : WithLp.ofLp (LT.symm w) = (Pᵀ)⁻¹.mulVec (WithLp.ofLp w) := rfl
    rw [show dotProduct (WithLp.ofLp (LT.symm w))
          ((-1 : Matrix (Fin n) (Fin n) ℂ).mulVec (WithLp.ofLp (LT.symm w))) =
        dotProduct (WithLp.ofLp w) ((-A⁻¹).mulVec (WithLp.ofLp w)) by
      rw [hLT_ofLp, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg,
        Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
        hPTinv_T, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← hAinv,
        Matrix.dotProduct_mulVec, Matrix.vecMul_neg, neg_dotProduct]]
  set g : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun w => (((Real.pi / 2 : ℝ) ^ n / ‖A.det‖ : ℝ) : ℂ) * quadExpE (-A⁻¹) w
  have hg_cont : Continuous g := continuous_const.mul (continuous_quadExpE (-A⁻¹))
  have hg_bdd : ∀ w, ‖g w‖ ≤ (Real.pi / 2) ^ n / ‖A.det‖ := fun w => by
    dsimp [g]; rw [norm_mul, norm_quadExpE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [isRepresentedBy_iff]
  refine ⟨hg_cont.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
    hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bdd), ?_⟩
  let h₁ : 𝓢(EuclideanSpace ℂ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ LT h
  have hfour_cv : ∀ z' : EuclideanSpace ℂ (Fin n),
      complexBilinFourierSchwartz n h (L.symm z') =
        (‖P.det‖ ^ 2 : ℝ) • complexBilinFourierSchwartz n h₁ z' := fun z' => by
    rw [complexBilinFourierSchwartz_apply, complexBilinFourierSchwartz_apply,
      complexBilinFourierFun_def]; dsimp only
    have hch := integral_comp_cle_euclid LT (fun w =>
      Complex.exp (2 * (∑ i : Fin n, w i * L.symm z' i) -
        2 * (∑ i : Fin n, starRingEnd ℂ (w i * L.symm z' i))) * h w)
    rw [hdetLT] at hch
    rw [show ∫ w : EuclideanSpace ℂ (Fin n),
          Complex.exp (2 * (∑ i : Fin n, w i * L.symm z' i) -
            2 * (∑ i : Fin n, starRingEnd ℂ (w i * L.symm z' i))) * h w =
        (‖P.det‖ ^ 2 : ℝ) • ∫ w' : EuclideanSpace ℂ (Fin n),
          Complex.exp (2 * (∑ i : Fin n, LT w' i * L.symm z' i) -
            2 * (∑ i : Fin n, starRingEnd ℂ (LT w' i * L.symm z' i))) * h (LT w') by
      rw [hch, smul_smul, mul_inv_cancel₀ hP_pos.ne', one_smul]]
    congr 1; congr 1; ext w'
    have hbilin : (∑ i : Fin n, LT w' i * L.symm z' i) = ∑ k : Fin n, w' k * z' k := by
      change dotProduct (Pᵀ.mulVec (WithLp.ofLp w')) (P⁻¹.mulVec (WithLp.ofLp z')) =
        dotProduct (WithLp.ofLp w') (WithLp.ofLp z')
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        ← Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv P hP_unit, Matrix.vecMul_one]
    have hconj : (∑ i : Fin n, starRingEnd ℂ (LT w' i * L.symm z' i)) =
        ∑ k : Fin n, starRingEnd ℂ (w' k * z' k) := by rw [← map_sum, ← map_sum, hbilin]
    rw [hbilin, hconj]; rfl
  calc complexBilinFourierDist n (quadExpEDist A) h
      = ∫ z : EuclideanSpace ℂ (Fin n), quadExpE A z * complexBilinFourierSchwartz n h z := by
        rw [complexBilinFourierDist_apply, (isRepresentedBy_quadExpEDist A).apply_eq]
    _ = ∫ z : EuclideanSpace ℂ (Fin n),
          quadExpE 1 (L z) * complexBilinFourierSchwartz n h (L.symm (L z)) := by
        congr 1; ext z; rw [hquad_A z, L.symm_apply_apply]
    _ = (‖P.det‖ ^ 2 : ℝ)⁻¹ • ∫ z' : EuclideanSpace ℂ (Fin n),
          quadExpE 1 z' * complexBilinFourierSchwartz n h (L.symm z') := by
        simpa [hdetL] using integral_comp_cle_euclid L (fun z' =>
          quadExpE 1 z' * complexBilinFourierSchwartz n h (L.symm z'))
    _ = ∫ z' : EuclideanSpace ℂ (Fin n), quadExpE 1 z' * complexBilinFourierSchwartz n h₁ z' := by
        simp_rw [hfour_cv, mul_smul_comm, integral_smul, smul_smul,
          inv_mul_cancel₀ hP_pos.ne', one_smul]
    _ = complexBilinFourierDist n (quadExpEDist (1 : Matrix (Fin n) (Fin n) ℂ)) h₁ := by
        rw [complexBilinFourierDist_apply, (isRepresentedBy_quadExpEDist 1).apply_eq]
    _ = ∫ w' : EuclideanSpace ℂ (Fin n),
          ((Real.pi / 2 : ℝ) ^ n : ℂ) * quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) w' * h₁ w' :=
        (lemFourierTransform_quadExpE_one_complexBilin n).apply_eq h₁
    _ = ∫ w' : EuclideanSpace ℂ (Fin n),
          ((Real.pi / 2 : ℝ) ^ n : ℂ) *
            quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) (LT.symm (LT w')) * h (LT w') := by
        congr 1; ext w'; rw [LT.symm_apply_apply]; rfl
    _ = (‖P.det‖ ^ 2 : ℝ)⁻¹ • ∫ w : EuclideanSpace ℂ (Fin n),
          ((Real.pi / 2 : ℝ) ^ n : ℂ) *
            quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) (LT.symm w) * h w := by
        simpa [hdetLT] using integral_comp_cle_euclid LT (fun w =>
          ((Real.pi / 2 : ℝ) ^ n : ℂ) *
            quadExpE (-1 : Matrix (Fin n) (Fin n) ℂ) (LT.symm w) * h w)
    _ = ∫ w : EuclideanSpace ℂ (Fin n), g w * h w := by
        rw [← integral_smul]; congr 1; ext w
        rw [hquad_inv w, Complex.real_smul]; dsimp only [g]; rw [hnormA]; push_cast; ring

/-- Existential statement of Lemma B.3 Part 2 under `complexBilinFourierDist`: a single nonzero
constant `C₂` (depending only on `n`) works for every symmetric invertible `A`. -/
theorem lemFourierTransform_quadExpE_complexBilin_exists (n : ℕ) :
    ∃ C₂ : ℂ, C₂ ≠ 0 ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.IsSymm → A.det ≠ 0 →
        IsRepresentedBy (complexBilinFourierDist n (quadExpEDist A))
          (fun w : EuclideanSpace ℂ (Fin n) => (C₂ / (‖A.det‖ : ℂ)) * quadExpE (-A⁻¹) w) :=
  ⟨((Real.pi / 2 : ℝ) ^ n : ℂ),
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr (div_pos Real.pi_pos two_pos).ne'),
    fun A hSymm hDet => by
      simpa [Complex.ofReal_div] using lemFourierTransform_quadExpE_complexBilin A hSymm hDet⟩

private lemma swapReIm_eq_I_mul_conj (z : ℂ) : swapReIm z = Complex.I * starRingEnd ℂ z := by
  apply Complex.ext <;> simp

private lemma quadExpE_four_inv_swapReImVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hDet : A.det ≠ 0) (y : EuclideanSpace ℂ (Fin n)) :
    quadExpE (-A⁻¹) ((4 : ℝ)⁻¹ • swapReImVec n y) =
      quadExpE (-(1 / 16 : ℂ) • (A.map (starRingEnd ℂ))⁻¹) y := by
  have hmap_inv : (A.map (starRingEnd ℂ))⁻¹ = (A⁻¹).map (starRingEnd ℂ) :=
    Matrix.inv_eq_right_inv <| by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hDet),
        Matrix.map_one _ (map_zero _) (map_one _)]
  rw [quadExpE_apply, quadExpE_apply, hmap_inv]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
          ((4 : ℝ)⁻¹ • swapReImVec n y) i * (-A⁻¹) i j * ((4 : ℝ)⁻¹ • swapReImVec n y) j) =
        starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin n,
          y i * ((1 / 16 : ℂ) • (A⁻¹).map (starRingEnd ℂ)) i j * y j) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, swapReImVec_apply, swapReIm_eq_I_mul_conj, Complex.real_smul,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, one_div, map_inv₀, map_ofNat]
    push_cast
    linear_combination
      ((1 / 16 : ℂ) * starRingEnd ℂ (y i) * (-A⁻¹ i j) * starRingEnd ℂ (y j)) * Complex.I_sq
  have hneg : (∑ i : Fin n, ∑ j : Fin n,
        y i * (-(1 / 16 : ℂ) • (A⁻¹).map (starRingEnd ℂ)) i j * y j) =
      -(∑ i : Fin n, ∑ j : Fin n,
        y i * ((1 / 16 : ℂ) • (A⁻¹).map (starRingEnd ℂ)) i j * y j) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsum, hneg, map_neg, Complex.conj_conj]; congr 1; ring

/-- Lemma B.3 Part 2 under the real-inner-product `paperFourierDist` for general complex symmetric
invertible `A`: the exponent picks up a `1/16` rescaling and entrywise conjugation of `A`. -/
theorem lemFourierTransform_quadExpE_paper_complex {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hSymm : A.IsSymm) (hDet : A.det ≠ 0) :
    IsRepresentedBy (paperFourierDist (quadExpEDist A))
      (fun w : EuclideanSpace ℂ (Fin n) =>
        (((Real.pi / 2 : ℝ) ^ n / ‖A.det‖ : ℝ) : ℂ) *
          quadExpE (-(1 / 16 : ℂ) • (A.map (starRingEnd ℂ))⁻¹) w) := by
  have h := (isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist
    (quadExpEDist A) _).mp (lemFourierTransform_quadExpE_complexBilin A hSymm hDet)
  have heq : (fun y : EuclideanSpace ℂ (Fin n) =>
        (((Real.pi / 2 : ℝ) ^ n / ‖A.det‖ : ℝ) : ℂ) *
          quadExpE (-A⁻¹) ((4 : ℝ)⁻¹ • swapReImVec n y)) =
      fun w : EuclideanSpace ℂ (Fin n) =>
        (((Real.pi / 2 : ℝ) ^ n / ‖A.det‖ : ℝ) : ℂ) *
          quadExpE (-(1 / 16 : ℂ) • (A.map (starRingEnd ℂ))⁻¹) w := by
    ext w; rw [quadExpE_four_inv_swapReImVec A hDet w]
  rwa [heq] at h

/-- Lemma B.3 Part 2 under `paperFourierDist` for real symmetric invertible `A`, where entrywise
conjugation is trivial. -/
theorem lemFourierTransform_quadExpE_paper_real {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hSymm : A.IsSymm) (hDet : A.det ≠ 0) :
    IsRepresentedBy (paperFourierDist (quadExpEDist (A.map Complex.ofReal)))
      (fun w : EuclideanSpace ℂ (Fin n) =>
        (((Real.pi / 2 : ℝ) ^ n / |A.det| : ℝ) : ℂ) *
          quadExpE (-(1 / 16 : ℂ) • (A.map Complex.ofReal)⁻¹) w) := by
  have hSymmC : (A.map Complex.ofReal).IsSymm := by
    ext i j; simp [show A j i = A i j by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm.eq i) j]
  have hdetC : (A.map Complex.ofReal).det = (A.det : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) A).symm
  have hDetC : (A.map Complex.ofReal).det ≠ 0 := by
    rw [hdetC]; exact Complex.ofReal_ne_zero.mpr hDet
  have hnorm : ‖(A.map Complex.ofReal).det‖ = |A.det| := by
    rw [hdetC, Complex.norm_real, Real.norm_eq_abs]
  have hconj : (A.map Complex.ofReal).map (starRingEnd ℂ) = A.map Complex.ofReal := by
    ext i j; simp
  have h := lemFourierTransform_quadExpE_paper_complex (A.map Complex.ofReal) hSymmC hDetC
  rwa [hnorm, hconj] at h

end OscillatoryGaussianND

/-! ### Part 5: One-Dimensional Complex Case (`ℂ`) -/

section OscillatoryGaussian1DC

private noncomputable def equivEuclidOne : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) where
  toFun z := WithLp.toLp 2 (fun _ : Fin 1 => z)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; exact Real.sqrt_sq (norm_nonneg z)

/-- Lemma B.3 Part 2 in 1D (`ℂ`) under `complexBilinFourierDistC`. -/
theorem lemFourierTransform_quadExpEC_complexBilin (a : ℂ) (ha : a ≠ 0) :
    IsRepresentedBy (complexBilinFourierDistC (quadExpECDist a))
      (fun w : ℂ => (((Real.pi / 2 : ℝ) / ‖a‖ : ℝ) : ℂ) * quadExpEC (-a⁻¹) w) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => a
  have hSymm : A.IsSymm := by ext i j; rfl
  have hDet : A.det ≠ 0 := by rw [Matrix.det_fin_one]; exact ha
  have hAinv : A⁻¹ = Matrix.of fun _ _ => a⁻¹ := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j
    simp only [A, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      mul_inv_cancel₀ ha]
  have h1d := lemFourierTransform_quadExpE_complexBilin A hSymm hDet
  have hE_eq : ∀ z : ℂ, quadExpE A (equivEuclidOne z) = quadExpEC a z := fun z => by
    rw [quadExpE_apply, quadExpEC_apply, show (∑ i : Fin 1, ∑ j : Fin 1,
      equivEuclidOne z i * A i j * equivEuclidOne z j) = a * z ^ 2 by
        simp only [Fin.sum_univ_one, A, Matrix.of_apply]; change z * a * z = a * z ^ 2; ring]
  have hE_inv : ∀ w : ℂ, quadExpE (-A⁻¹) (equivEuclidOne w) = quadExpEC (-a⁻¹) w := fun w => by
    rw [quadExpE_apply, quadExpEC_apply, hAinv, show (∑ i : Fin 1, ∑ j : Fin 1,
      equivEuclidOne w i * (-Matrix.of (fun _ _ : Fin 1 => a⁻¹)) i j * equivEuclidOne w j) =
        -a⁻¹ * w ^ 2 by
      simp only [Fin.sum_univ_one, Matrix.neg_apply, Matrix.of_apply]
      change w * -a⁻¹ * w = -a⁻¹ * w ^ 2; ring]
  set g : ℂ → ℂ := fun w => (((Real.pi / 2 : ℝ) / ‖a‖ : ℝ) : ℂ) * quadExpEC (-a⁻¹) w
  have hg_cont : Continuous g := continuous_const.mul (continuous_quadExpEC (-a⁻¹))
  have hg_bdd : ∀ w, ‖g w‖ ≤ (Real.pi / 2) / ‖a‖ := fun w => by
    dsimp [g]; rw [norm_mul, norm_quadExpEC, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [isRepresentedBy_iff]
  refine ⟨hg_cont.locallyIntegrable, fun h => ?_⟩
  refine ⟨MeasureTheory.Integrable.bdd_mul (h.integrable (μ := volume))
    hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bdd), ?_⟩
  let h₁ : 𝓢(EuclideanSpace ℂ (Fin 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ equivEuclidOne.symm.toContinuousLinearEquiv h
  have hmp : MeasurePreserving equivEuclidOne.toMeasurableEquiv volume volume :=
    equivEuclidOne.measurePreserving
  have hh1_app : ∀ w : ℂ, h₁ (equivEuclidOne w) = h w := fun w => by
    change h (equivEuclidOne.symm (equivEuclidOne w)) = h w; rw [equivEuclidOne.symm_apply_apply]
  have hfour_eq : ∀ z : ℂ,
      complexBilinFourierSchwartz 1 h₁ (equivEuclidOne z) = complexBilinFourierSchwartzC h z :=
    fun z => by
      rw [complexBilinFourierSchwartz_apply, complexBilinFourierSchwartzC_apply,
        complexBilinFourierFun_def, complexBilinFourierFunC_def]; dsimp only
      rw [← hmp.integral_comp']; congr 1; ext w
      change Complex.exp (2 * ∑ i : Fin 1, equivEuclidOne w i * equivEuclidOne z i -
          2 * ∑ i : Fin 1, starRingEnd ℂ (equivEuclidOne w i * equivEuclidOne z i)) *
          h₁ (equivEuclidOne w) = _
      rw [hh1_app w]; simp only [Fin.sum_univ_one]; rfl
  have hdetA : ‖A.det‖ = ‖a‖ := by rw [Matrix.det_fin_one]; rfl
  calc complexBilinFourierDistC (quadExpECDist a) h
      = ∫ z : ℂ, quadExpEC a z * complexBilinFourierSchwartzC h z := by
        rw [complexBilinFourierDistC_apply, (isRepresentedBy_quadExpECDist a).apply_eq]
    _ = ∫ z : ℂ, quadExpE A (equivEuclidOne z) *
          complexBilinFourierSchwartz 1 h₁ (equivEuclidOne z) := by
        congr 1; ext z; rw [hE_eq z, hfour_eq z]
    _ = ∫ v : EuclideanSpace ℂ (Fin 1), quadExpE A v * complexBilinFourierSchwartz 1 h₁ v :=
        hmp.integral_comp' (g := fun v => quadExpE A v * complexBilinFourierSchwartz 1 h₁ v)
    _ = complexBilinFourierDist 1 (quadExpEDist A) h₁ := by
        rw [complexBilinFourierDist_apply, (isRepresentedBy_quadExpEDist A).apply_eq]
    _ = ∫ v : EuclideanSpace ℂ (Fin 1),
          (((Real.pi / 2 : ℝ) ^ 1 / ‖A.det‖ : ℝ) : ℂ) * quadExpE (-A⁻¹) v * h₁ v :=
        h1d.apply_eq h₁
    _ = ∫ w : ℂ, (((Real.pi / 2 : ℝ) ^ 1 / ‖A.det‖ : ℝ) : ℂ) *
          quadExpE (-A⁻¹) (equivEuclidOne w) * h₁ (equivEuclidOne w) :=
        (hmp.integral_comp' (g := fun v =>
          (((Real.pi / 2 : ℝ) ^ 1 / ‖A.det‖ : ℝ) : ℂ) * quadExpE (-A⁻¹) v * h₁ v)).symm
    _ = ∫ w : ℂ, g w * h w := by congr 1; ext w; rw [pow_one, hdetA, hE_inv w, hh1_app w]

/-- Lemma B.3 Part 2 in 1D (`ℂ`) under `paperFourierDist`. -/
theorem lemFourierTransform_quadExpEC_paper (a : ℂ) (ha : a ≠ 0) :
    IsRepresentedBy (paperFourierDist (quadExpECDist a))
      (fun w : ℂ => (((Real.pi / 2 : ℝ) / ‖a‖ : ℝ) : ℂ) *
        quadExpEC (-(1 / 16 : ℂ) * (starRingEnd ℂ a)⁻¹) w) := by
  have h := (isRepresentedBy_complexBilinFourierDistC_iff_paperFourierDist
    (quadExpECDist a) _).mp (lemFourierTransform_quadExpEC_complexBilin a ha)
  have heq : (fun y : ℂ => (((Real.pi / 2 : ℝ) / ‖a‖ : ℝ) : ℂ) *
        quadExpEC (-a⁻¹) ((4 : ℝ)⁻¹ • swapReIm y)) =
      fun w : ℂ => (((Real.pi / 2 : ℝ) / ‖a‖ : ℝ) : ℂ) *
        quadExpEC (-(1 / 16 : ℂ) * (starRingEnd ℂ a)⁻¹) w := by
    ext w; congr 1
    rw [quadExpEC_apply, quadExpEC_apply, swapReIm_eq_I_mul_conj, Complex.real_smul,
      show (-a⁻¹) * ((((4 : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ w)) ^ 2 =
          starRingEnd ℂ ((1 / 16 : ℂ) * (starRingEnd ℂ a)⁻¹ * w ^ 2) by
        simp only [map_mul, map_inv₀, map_pow, Complex.conj_conj, one_div, map_ofNat, mul_pow,
          Complex.I_sq]; push_cast; ring,
      Complex.conj_conj, show -(1 / 16 : ℂ) * (starRingEnd ℂ a)⁻¹ * w ^ 2 =
        -((1 / 16 : ℂ) * (starRingEnd ℂ a)⁻¹ * w ^ 2) by ring, map_neg]
    congr 1; ring
  rwa [heq] at h

end OscillatoryGaussian1DC

/-! ### Part 6: Erratum Counterexamples for Lemma B.3 Part 2 -/

section Counterexamples

/-- Erratum counterexample for the missing symmetry hypothesis in Lemma B.3 Part 2:
for the invertible skew-symmetric matrix `A = !![0, 1; -1, 0]`, `quadExpE A = 1`, whose Fourier
transform is a Dirac delta at `0` and cannot be represented by `C₂ * quadExpE (-A⁻¹)` for any
`C₂ : ℂ`, under either `complexBilinFourierDist` or `paperFourierDist`. -/
theorem lemFourierTransform_quadExpE_not_symm_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    A.det ≠ 0 ∧ ¬ A.IsSymm ∧ (∀ z, quadExpE A z = 1) ∧
      (¬ ∃ C₂ : ℂ, IsRepresentedBy (complexBilinFourierDist 2 (quadExpEDist A))
        (fun w => C₂ * quadExpE (-A⁻¹) w)) ∧
      (¬ ∃ C₂ : ℂ, IsRepresentedBy (paperFourierDist (quadExpEDist A))
        (fun w => C₂ * quadExpE (-A⁻¹) w)) := by
  intro A
  have hDet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two]
  have hNotSymm : ¬ A.IsSymm := fun h => by
    have h01 := congrFun (congrFun h.eq 0) 1; simp [A] at h01; norm_num at h01
  have hA_one : ∀ z : EuclideanSpace ℂ (Fin 2), quadExpE A z = 1 := fun z => by
    rw [quadExpE_apply, show (∑ i : Fin 2, ∑ j : Fin 2, z i * A i j * z j) = 0 by
      simp [A, Fin.sum_univ_two]; ring]; simp
  have hAinv : -A⁻¹ = A := by
    have hinv : A⁻¹ = -A := Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv, neg_neg]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [← (rotCoordEquiv 2).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
      Fintype.card_prod, Fintype.card_fin]
  have hgauss_int : ∀ (b : ℂ) (hb : 0 < b.re),
      ∫ w : EuclideanSpace ℂ (Fin 2),
        (SchwartzMap.gaussian (V := EuclideanSpace ℂ (Fin 2)) hb) w =
          ((Real.pi : ℂ) / b) ^ 2 := fun b hb => by
    rw [SchwartzMap.coe_gaussian hb, GaussianFourier.integral_cexp_neg_mul_sq_norm hb, hfinrank]
    norm_num
  have hpaper_eval : ∀ h : 𝓢(EuclideanSpace ℂ (Fin 2), ℂ),
      paperFourierDist (quadExpEDist A) h = ((2 * Real.pi : ℝ) ^ 4 : ℝ) • h 0 := fun h => by
    rw [paperFourierDist_apply, (isRepresentedBy_quadExpEDist A).apply_eq]
    simp_rw [hA_one, one_mul]
    rw [← paperFourierSchwartz_zero_apply, paperFourierSchwartz_paperFourierSchwartz_apply,
      hfinrank, neg_zero]
  have hno_paper : ¬ ∃ C₂ : ℂ, IsRepresentedBy (paperFourierDist (quadExpEDist A))
      (fun w => C₂ * quadExpE (-A⁻¹) w) := by
    rintro ⟨C₂, hrep⟩
    let h₁ : 𝓢(EuclideanSpace ℂ (Fin 2), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℂ (Fin 2)) (b := 1) (by norm_num)
    let h₂ : 𝓢(EuclideanSpace ℂ (Fin 2), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℂ (Fin 2)) (b := 2) (by norm_num)
    have he1 := hrep.apply_eq h₁; have he2 := hrep.apply_eq h₂
    rw [hpaper_eval h₁, show h₁ 0 = 1 by simp [h₁, SchwartzMap.gaussian_apply]] at he1
    rw [hpaper_eval h₂, show h₂ 0 = 1 by simp [h₂, SchwartzMap.gaussian_apply]] at he2
    simp_rw [hAinv, hA_one, mul_one, integral_const_mul] at he1 he2
    rw [hgauss_int 1 (by norm_num), div_one] at he1; rw [hgauss_int 2 (by norm_num)] at he2
    have hC0 : C₂ = 0 := by
      have hdiff : C₂ * ((3 / 4 : ℂ) * (Real.pi : ℂ) ^ 2) = 0 := by
        linear_combination he1.symm.trans he2
      exact (mul_eq_zero.mp hdiff).resolve_right
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    rw [hC0, zero_mul, Complex.real_smul, mul_one] at he1
    exact Complex.ofReal_ne_zero.mpr (pow_pos Real.two_pi_pos 4).ne' he1
  have hno_cb : ¬ ∃ C₂ : ℂ, IsRepresentedBy (complexBilinFourierDist 2 (quadExpEDist A))
      (fun w => C₂ * quadExpE (-A⁻¹) w) := by
    rintro ⟨C₂, hrep⟩
    have hrep_p := (isRepresentedBy_complexBilinFourierDist_iff_paperFourierDist
      (quadExpEDist A) _).mp hrep
    exact hno_paper ⟨C₂, by convert hrep_p using 1; ext y; rw [hAinv, hA_one, hA_one]⟩
  exact ⟨hDet, hNotSymm, hA_one, hno_cb, hno_paper⟩

/-- Erratum counterexample for the real-inner-product convention `paperFourierDist` without
conjugation: for `n = 1` and `A = !![Complex.I]` (`A.IsSymm`, `A.det = i ≠ 0`),
`paperFourierDist (quadExpEDist A)` is represented with `-(1/16) • (conj A)⁻¹` and NOT by
`C₂ * quadExpE (-(1/16) • A⁻¹)` for any `C₂ : ℂ`. -/
theorem lemFourierTransform_quadExpE_paper_conj_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    A.IsSymm ∧ A.det ≠ 0 ∧
      ¬ ∃ C₂ : ℂ, IsRepresentedBy (paperFourierDist (quadExpEDist A))
        (fun w => C₂ * quadExpE (-(1 / 16 : ℂ) • A⁻¹) w) := by
  intro A
  have hSymm : A.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hDet : A.det ≠ 0 := by simp [A, Complex.I_ne_zero]
  refine ⟨hSymm, hDet, ?_⟩
  rintro ⟨C₂, hrep₂⟩
  have hrep₁ := lemFourierTransform_quadExpE_paper_complex A hSymm hDet
  have hAinv : A⁻¹ = !![-Complex.I] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hAconj_inv : (A.map (starRingEnd ℂ))⁻¹ = !![Complex.I] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hc₁ : Continuous (fun w : EuclideanSpace ℂ (Fin 1) =>
      (((Real.pi / 2 : ℝ) ^ 1 / ‖A.det‖ : ℝ) : ℂ) *
        quadExpE (-(1 / 16 : ℂ) • (A.map (starRingEnd ℂ))⁻¹) w) :=
    continuous_const.mul (continuous_quadExpE _)
  have hc₂ : Continuous (fun w : EuclideanSpace ℂ (Fin 1) =>
      C₂ * quadExpE (-(1 / 16 : ℂ) • A⁻¹) w) :=
    continuous_const.mul (continuous_quadExpE _)
  have hdet_norm : ‖A.det‖ = 1 := by simp [A]
  have h0 := hrep₁.eq_at_of_continuousAt hrep₂
    (hc₁.continuousAt (x := 0)) (hc₂.continuousAt (x := 0))
  simp only [quadExpE_zero_right, mul_one, pow_one, hdet_norm, div_one] at h0
  let w₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℂ))
  have h1 := hrep₁.eq_at_of_continuousAt hrep₂
    (hc₁.continuousAt (x := w₁)) (hc₂.continuousAt (x := w₁))
  simp only [pow_one, hdet_norm, div_one, ← h0] at h1
  have hexp_eq : quadExpE (-(1 / 16 : ℂ) • (A.map (starRingEnd ℂ))⁻¹) w₁ =
      quadExpE (-(1 / 16 : ℂ) • A⁻¹) w₁ :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < Real.pi / 2).ne') h1
  have hw1 : w₁ 0 = 1 := rfl
  have hlhs : quadExpE (-(1 / 16 : ℂ) • (A.map (starRingEnd ℂ))⁻¹) w₁ =
      Complex.exp (((-(1 / 8 : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [quadExpE_apply, hAconj_inv]; congr 1
    simp only [Fin.sum_univ_one, hw1, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, smul_eq_mul, one_mul, mul_one, map_mul, map_neg, one_div,
      map_inv₀, map_ofNat, Complex.conj_I]; push_cast; ring
  have hrhs : quadExpE (-(1 / 16 : ℂ) • A⁻¹) w₁ =
      Complex.exp (((1 / 8 : ℝ) : ℂ) * Complex.I) := by
    rw [quadExpE_apply, hAinv]; congr 1
    simp only [Fin.sum_univ_one, hw1, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, smul_eq_mul, one_mul, mul_one, map_mul, map_neg, one_div,
      map_inv₀, map_ofNat, Complex.conj_I]; push_cast; ring
  rw [hlhs, hrhs] at hexp_eq
  have him := congrArg Complex.im hexp_eq
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 8)
    (by linarith [Real.pi_gt_three])]

end Counterexamples

end Papers.arxiv_2212_06932
